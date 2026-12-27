import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (lf 88859811120682653817520134) (lf 5436416071) (lf 9150666052579048063176)) (node (node (lf 43433863553039) (lf 102265185058846) (lf 43433863553039) (lf 43433863553039)) (lf 8707709976289488486540) (lf 14027448525) (lf 139104933028021)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 7852171285) (lf 119311441748167) (lf 3522841)) (node (node (lf 102815008776331) (lf 14630559834) (lf 102815008776331) (lf 102815008776331)) (lf 4094124061) (lf 16980353181) (lf 3211601))) (node (node (node (lf 1543626759) (lf 9664544784) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 58829979607051) (lf 68726792478797)) (node (node (lf 113811198697611) (lf 12214255651) (lf 113811198697611) (lf 113811198697611)) (lf 96768768655502) (lf 8855378520966094717072) (lf 136904835801273)) (node (node (lf 118208171548823) (lf 15369453626) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957911) (lf 136903762043093) (lf 3162407)) (node (node (lf 17044242358287) (lf 16643981413) (lf 17044242358287) (lf 17044242358287)) (lf 4094107697) (lf 13060754226330580041762) (lf 3277149))) (node (node (node (lf 900812294652502150) (lf 119856968712216) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831877675) (lf 15906480331) (lf 1657386792527921200)) (node (node (lf 14027202705) (lf 1876131) (lf 14027202705) (lf 14027202705)) (lf 97318524493969) (lf 8929206034056162730178) (lf 1711436585663037532)) (node (node (lf 48929945329673) (lf 1876163) (lf 48929945329673) (lf 48929945329673)) (lf 8120639541) (lf 51133398278219) (lf 3277107)) (node (node (lf 1286297) (lf 16644980856) (lf 1286297) (lf 1286297)) (lf 598083) (lf 1612345848116297766) (lf 3539307))) (node (node (node (lf 24740957921293) (lf 13087506460) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 114912858267791) (lf 134706483585203)) (node (node (lf 14161436819) (lf 13087653934) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 14295916693) (lf 3260675)) (node (node (lf 32437539397643) (lf 15369617486) (lf 32437539397643) (lf 32437539397643)) (lf 1531963) (lf 990912328639266970) (lf 3440961)) (node (lf 1482915) (lf 56630151028807) (lf 66527500754985) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 9663963152) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 7047028745) (lf 9150666052578913616040)) (node (node (lf 43432789794823) (lf 117658348077086) (lf 43432789794823) (lf 43432789794823)) (lf 26941189316623) (lf 132505178595529) (lf 9298262528114529304756)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 118761685926086) (lf 3359007)) (node (node (lf 8043618172539944263826) (lf 131956025983066) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723570860061) (lf 6376087639) (lf 3342675))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 89464347826477860678582280) (lf 120410282221707) (lf 62129722466349)) (node (node (lf 113811198828687) (lf 548899) (lf 113811198828687) (lf 113811198828687)) (lf 3288719401) (lf 12470386349580669698066) (lf 1121530463204868280)) (node (node (lf 118208171532435) (lf 16241868858) (lf 118208171532435) (lf 118208171532435)) (lf 101167352135830) (lf 136903762043081) (lf 3162411)) (node (node (lf 1288081172555055118) (lf 15435907174) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 21475328048) (lf 1876069) (lf 3309923))) (node (node (node (lf 2885902347) (lf 10201415704) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 15906611405) (lf 132507057856689)) (node (node (lf 3422724115) (lf 1335402) (lf 3422724115) (lf 3422724115)) (lf 132503030800529) (lf 1744981) (lf 14020088509751603462204)) (node (node (lf 10330573028832560971784) (lf 1597546) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 66524279021593) (lf 12765570287955625000986) (lf 3359031)) (node (lf 1335331) (lf 1646787) (lf 128108608643239) (lf 3375473))) (node (node (node (lf 112710479093899) (lf 10469810204) (lf 112710479093899) (lf 112710479093899)) (lf 7315234859) (lf 114363102478478) (lf 133605898215603)) (node (node (lf 29139004497941) (lf 11677769774) (lf 29139004497941) (lf 29139004497941)) (lf 133602945163411) (lf 16443482325) (lf 3350935)) (node (node (lf 32437673615371) (lf 16242032718) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272303001626) (lf 68725718605853) (lf 3547567)) (node (lf 1482925) (lf 113812943986823) (lf 108807456308923179341512744) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 13490512009) (lf 1630362445917470794)) (node (node (lf 96216999387275) (lf 126454441230366) (lf 96216999387275) (lf 96216999387275)) (lf 1360112928808026126) (lf 132505178595473) (lf 66527500640313)) (node (node (lf 47830836371463) (lf 136351656640566) (lf 47830836371463) (lf 47830836371463)) (lf 16443187381) (lf 1777753) (lf 3490079)) (node (node (lf 1286173) (lf 15435874405) (lf 1286173) (lf 1286173)) (lf 8389107757) (lf 6376054815) (lf 3424599))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 981896882577490058) (lf 139104396091565)) (node (node (lf 1187857) (lf 13825064995) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 118211795902611) (lf 2072795)) (node (node (lf 118209782210711) (lf 13826023502) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 136903762026649) (lf 3359023)) (node (node (lf 10671546511) (lf 138553901154406) (lf 10671546511) (lf 10671546511)) (lf 581699) (lf 958565) (lf 3457383))) (node (node (node (lf 11476787339) (lf 138548666662936) (lf 11476787339) (lf 11476787339)) (lf 102816082665643) (lf 1695823) (lf 132506990739632)) (node (node (lf 3422773267) (lf 1982627) (lf 3422773267) (lf 3422773267)) (lf 1080961229026295952) (lf 6241853525) (lf 139104664527069)) (node (node (lf 14564139161) (lf 1982659) (lf 14564139161) (lf 14564139161)) (lf 136901614297241) (lf 121510733439179) (lf 3391803)) (node (lf 811043) (lf 1745097) (lf 127558852821158) (lf 3482023))) (node (node (node (lf 17043571204107) (lf 131951865233436) (lf 17043571204107) (lf 17043571204107)) (lf 90673421238059478307651596) (lf 62127843434573) (lf 68727597867061)) (node (node (lf 810733705035423890) (lf 131953073193006) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825639475) (lf 1761367) (lf 3547567)) (node (node (lf 102815008792731) (lf 14362124374) (lf 102815008792731) (lf 102815008792731)) (lf 102816351084699) (lf 14832853205) (lf 3260741)) (node (lf 1368103) (lf 118211393151111) (lf 132506789404873) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 119856431841296) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 15638012041) (lf 1941613)) (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 96218744414351) (lf 16174948553) (lf 1693419987324829752)) (node (node (lf 100615582834835) (lf 113262180548666) (lf 100615582834835) (lf 100615582834835)) (lf 1396146674501828646) (lf 48934106505241) (lf 3227941)) (node (node (lf 10478164998020038606860) (lf 16107044965) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 851282596235411612) (lf 1810641) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (lf 15637749897) (lf 7315628109) (lf 1080994217999302828)) (node (node (lf 10035389090457605750796) (lf 14630469667) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7583703057) (lf 133605361377491) (lf 1794235)) (node (node (lf 7896026202252887867526) (lf 14631329882) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120639543) (lf 136903761928345) (lf 3506479)) (node (node (lf 1302685) (lf 16912449642) (lf 1302685) (lf 1302685)) (lf 1630403) (lf 2007269) (lf 3391851))) (node (node (node (lf 13624500363) (lf 95667980976156) (lf 13624500363) (lf 13624500363)) (lf 837765199746654370) (lf 12322848423588720590862) (lf 16443662563)) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 102762974726248130400632852) (lf 3162371)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 1116994424628740264) (lf 121510733373595) (lf 3277117)) (node (lf 1859747) (lf 1876181) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 25839664226311) (lf 10603487262) (lf 25839664226311) (lf 25839664226311)) (lf 12685025453) (lf 62127843434513) (lf 136905641320629)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 12617996333166656897046) (lf 3211543)) (node (node (lf 120407060603019) (lf 131955757547606) (lf 120407060603019) (lf 120407060603019)) (lf 846779546229620890) (lf 16980353237) (lf 3359055)) (node (lf 30239724199943) (lf 8486430125394151096454) (lf 136905372803273) (lf 3408255))))) (node (node (node (node (node (lf 548871) (lf 83572547584016) (lf 548871) (lf 548871)) (lf 100617059377319) (lf 7047028807) (lf 9150666052579048063144)) (node (node (lf 25840603750411) (lf 10603749406) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 132505178595533) (lf 136905641074869)) (node (node (lf 47830836387863) (lf 119858981978166) (lf 47830836387863) (lf 47830836387863)) (lf 93091568025198314593337364) (lf 119311441748119) (lf 3375389)) (node (node (lf 120407194820747) (lf 15369715802) (lf 120407194820747) (lf 120407194820747)) (lf 8389107771) (lf 139103053717661) (lf 3244369))) (node (node (node (lf 2617368583) (lf 131951059927056) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 99739700883462732043010058) (lf 68726792478765)) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (lf 96218677297294) (lf 1728595) (lf 136905574121688)) (node (node (lf 100615582834823) (lf 126456320278586) (lf 100615582834823) (lf 100615582834823)) (lf 101717107859607) (lf 14564384969) (lf 3211559)) (node (node (lf 1288046537603203086) (lf 16644874360) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 175925887434800) (lf 13060772240729089523746) (lf 3318163))) (node (node (node (lf 1138699) (lf 10201374744) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 13758980237) (lf 1657386792527724592)) (node (node (lf 7674638247921714299016) (lf 15435874339) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 8043744303020015894674) (lf 1711436585663037500)) (node (node (lf 10330428896601853558792) (lf 15435874371) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825541145) (lf 51133398278171) (lf 3309875)) (node (node (lf 1286289) (lf 16913416316) (lf 1286289) (lf 1286289)) (lf 630851) (lf 1612345848116068390) (lf 3244397))) (node (node (node (lf 42333143965709) (lf 113260167282716) (lf 42333143965709) (lf 42333143965709)) (lf 3288703019) (lf 113813078204559) (lf 16309313747)) (node (node (lf 7748434236364146507923) (lf 113261375242286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945179827) (lf 14832836821) (lf 3285391)) (node (node (lf 50031738724379) (lf 126457662455886) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487963) (lf 1810525) (lf 3473729)) (node (lf 1417385) (lf 56630687948871) (lf 66528037642313) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 14027399367) (lf 59930565173291)) (node (node (lf 43433863667727) (lf 119857371365406) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899417126) (lf 114912858284177) (lf 9298276040562678857908)) (node (node (lf 30238650327059) (lf 12214681654) (lf 30238650327059) (lf 30238650327059)) (lf 16443154611) (lf 118761685926038) (lf 3408159)) (node (node (lf 8043618172539944263818) (lf 16242131034) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 4094074909) (lf 6376087631) (lf 3391829))) (node (node (node (lf 10134610055) (lf 85772107743256) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 120410416439435) (lf 110016382146554406048989228)) (node (node (lf 6420178585566483398790) (lf 1597475) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288719377) (lf 12470404363979179180050) (lf 136904768684216)) (node (node (lf 118209782145171) (lf 136351925076026) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 136903762043033) (lf 3244331)) (node (node (lf 1288081172555022350) (lf 131956831289446) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 21475295280) (lf 827491) (lf 3342691))) (node (node (node (lf 11476770955) (lf 131951596797976) (lf 11476770955) (lf 11476770955)) (lf 90067113590792198824411146) (lf 14832738445) (lf 132507057660081)) (node (node (lf 1812127763) (lf 16107044899) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 5973385299) (lf 16980549869)) (node (node (lf 10268893333) (lf 16107044931) (lf 10268893333) (lf 10268893333)) (lf 101717107974297) (lf 12765570287955624935450) (lf 3424567)) (node (lf 319523) (lf 1679555) (lf 128108608413863) (lf 3408241))) (node (node (node (lf 918820095555379338) (lf 15369207836) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094042157) (lf 114363102445710) (lf 1099011914909499570)) (node (node (lf 46731190542357) (lf 15369355310) (lf 46731190542357) (lf 46731190542357)) (lf 6863008549520194945170) (lf 14832803989) (lf 3449251)) (node (node (lf 50029859659787) (lf 136353267253326) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272302936090) (lf 68725718556701) (lf 3178821)) (node (lf 1876141) (lf 127008023060679) (lf 108807751456828358694338600) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 13087408144) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 14564335817) (lf 1630362445917470762)) (node (node (lf 113809185431691) (lf 10604068894) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510375) (lf 16174948557) (lf 1693419988130267224)) (node (node (lf 47832447049751) (lf 138550679928886) (lf 47832447049751) (lf 47832447049751)) (lf 9002857885867424759956) (lf 66526426882133) (lf 3522847)) (node (node (lf 51129237069845) (lf 15436914790) (lf 51129237069845) (lf 51129237069845)) (lf 8389107741) (lf 6375989279) (lf 3490135))) (node (node (node (lf 13355901063) (lf 95667712540696) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 1679437) (lf 132507057627309)) (node (node (lf 44531361898509) (lf 13825761358) (lf 44531361898509) (lf 44531361898509)) (lf 7583703085) (lf 133605361361107) (lf 2072763)) (node (node (lf 118209782145159) (lf 14362001475) (lf 118209782145159) (lf 118209782145159)) (lf 3825655861) (lf 16711885001) (lf 3408175)) (node (node (lf 87421510402190) (lf 16107044970) (lf 87421510402190) (lf 87421510402190)) (lf 614467) (lf 1876195) (lf 3211625))) (node (node (node (lf 13624270987) (lf 86871887822876) (lf 13624270987) (lf 13624270987)) (lf 96218878664843) (lf 12322848423588720623686) (lf 132506990543024)) (node (node (lf 5570453523) (lf 16643981347) (lf 5570453523) (lf 5570453523)) (lf 1080961228892078224) (lf 5973385237) (lf 139104664395965)) (node (node (lf 7969822186296669536392) (lf 16643981379) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 14832853203) (lf 3473723)) (node (lf 1368227) (lf 1876169) (lf 127558852591782) (lf 3539313))) (node (node (node (lf 25839664226315) (lf 16241623068) (lf 25839664226315) (lf 25839664226315)) (lf 11879686315) (lf 44535523155985) (lf 13724918087123332661300)) (node (node (lf 954848893111279762) (lf 16241770542) (lf 954848893111279762) (lf 954848893111279762)) (lf 4094074931) (lf 52232775720983) (lf 3383707)) (node (node (lf 102814874558611) (lf 15369683030) (lf 102814874558611) (lf 102814874558611)) (lf 12550824107) (lf 14832853197) (lf 3293509)) (node (lf 30239724216359) (lf 127007486173319) (lf 132506789404841) (lf 3539325)))) (node (node (node (node (lf 873787397950750854) (lf 9664503824) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288670247) (lf 8560262142083443769480) (lf 68727060930667)) (node (node (lf 113811198713999) (lf 138549069316126) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 14027399313) (lf 136905641238745)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (lf 1396146674501828630) (lf 66526426882073) (lf 3260709)) (node (node (lf 10478164998020038557708) (lf 16108003440) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1135011022429913260) (lf 1777873) (lf 3473755))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 7315496973) (lf 1135037413527748780)) (node (node (lf 10035389090457605734408) (lf 14631067738) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 91882494582086001678942224) (lf 120410953375891) (lf 138554707230906)) (node (node (lf 7896026205551422750854) (lf 827459) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136297) (lf 9150562459341049888920) (lf 3522863)) (node (node (lf 1302681) (lf 16242311280) (lf 1302681) (lf 1302681)) (lf 1663171) (lf 1892455) (lf 3441003))) (node (node (node (lf 7453250302387237781643) (lf 100066027552796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 783720904639398026) (lf 12322848423038629232654) (lf 16443662547)) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (lf 11289650596080848748562) (lf 14564368595) (lf 3187075)) (node (node (lf 50029859676187) (lf 117661569302606) (lf 50029859676187) (lf 50029859676187)) (lf 1116994424628740248) (lf 14698569931) (lf 3350935)) (node (lf 434217) (lf 1026937276964864194) (lf 62129454243913) (lf 3375481))) (node (node (node (lf 43431850270727) (lf 10940039198) (lf 43431850270727) (lf 43431850270727)) (lf 11879686285) (lf 62127843418129) (lf 139104664576213)) (node (node (lf 17044108140563) (lf 12214362166) (lf 17044108140563) (lf 17044108140563)) (lf 7852204085) (lf 12617969311018801217558) (lf 3375385)) (node (node (lf 120409073885339) (lf 16242098262) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 14832803997) (lf 3408207)) (node (lf 56628540203047) (lf 8486466154191170060422) (lf 136905372803241) (lf 3441023))))) (node (node (node (node (node (lf 548875) (lf 85771570872336) (lf 548875) (lf 548875)) (lf 127005338443943) (lf 5973352521) (lf 8855486620552901755048)) (node (node (lf 43432789794827) (lf 13087522846) (lf 43432789794827) (lf 43432789794827)) (lf 26941189349415) (lf 114912858316945) (lf 139104664330421)) (node (node (lf 30238247673863) (lf 12214640694) (lf 30238247673863) (lf 30238247673863)) (lf 12416622771) (lf 119311441649815) (lf 3391773)) (node (node (lf 120409073901723) (lf 126458467762266) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 139103053652125) (lf 3162451))) (node (node (node (lf 2617434119) (lf 16241524752) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 120410416455883) (lf 68727060930637)) (node (node (lf 113810124955783) (lf 12482723875) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 118209782161559) (lf 12483117114) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 16711885015) (lf 3309863)) (node (node (lf 10551960965571011592206) (lf 16912449637) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 175925887434800) (lf 1035953273856082082) (lf 3514795))) (node (node (node (lf 1812062219) (lf 15369175064) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 14832771277) (lf 1657386792259289136)) (node (node (lf 1204243) (lf 15436374118) (lf 1204243) (lf 1204243)) (lf 132503030849681) (lf 8929188018558074372242) (lf 1711436585662906428)) (node (node (lf 10330573028832560988180) (lf 15436636262) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8120639529) (lf 50033349713947) (lf 3326259)) (node (node (lf 1253521) (lf 138555109113976) (lf 1253521) (lf 1253521)) (lf 630857) (lf 1612345298024710182) (lf 3260781))) (node (node (node (lf 95117487743115) (lf 117658213859356) (lf 95117487743115) (lf 95117487743115)) (lf 4094009387) (lf 114363102478534) (lf 16309313715)) (node (node (lf 1220629) (lf 117659421818926) (lf 1220629) (lf 1220629)) (lf 102816619585683) (lf 16443449557) (lf 3293443)) (node (node (lf 32437673615379) (lf 13825294414) (lf 32437673615379) (lf 32437673615379)) (lf 33539064422427) (lf 68725718605909) (lf 3506497)) (node (lf 1482921) (lf 118211393167559) (lf 66528037642281) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 95667175669776) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 14564270279) (lf 59930564976683)) (node (node (lf 81605370723237347941498886) (lf 10604027934) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899417102) (lf 16174948559) (lf 2039929)) (node (node (lf 47830836371475) (lf 131953610063926) (lf 47830836371475) (lf 47830836371475)) (lf 12685090997) (lf 118761685827734) (lf 3440927)) (node (node (lf 8043618171440365453450) (lf 136354072559706) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8389107765) (lf 6376087583) (lf 3359063))) (node (node (node (lf 11208351879) (lf 86871619387416) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 981897982156300482) (lf 110016824868412175078228012)) (node (node (lf 7600770206283894702214) (lf 1335363) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7583703087) (lf 120410953392339) (lf 1121530463204868280)) (node (node (lf 100615985488007) (lf 138550948364346) (lf 100615985488007) (lf 100615985488007)) (lf 101167352037526) (lf 16711885013) (lf 3326251)) (node (node (lf 10671579287) (lf 16242229350) (lf 10671579287) (lf 10671579287)) (lf 175925887434800) (lf 860261) (lf 3359079))) (node (node (node (lf 13624254603) (lf 16241590296) (lf 13624254603) (lf 13624254603)) (lf 90068884478223274941366282) (lf 15906480269) (lf 132506789224625)) (node (node (lf 3422740499) (lf 16107462768) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328744) (lf 6241820755) (lf 16980549853)) (node (node (lf 12416393367) (lf 16107724912) (lf 12416393367) (lf 12416393367)) (lf 136901614297269) (lf 12765561280206010400794) (lf 3522871)) (node (lf 352291) (lf 1745091) (lf 127008828350631) (lf 3441009))) (node (node (node (lf 918828892453732493) (lf 126454307012636) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315365933) (lf 113813011087502) (lf 2007157)) (node (node (lf 99516071190675) (lf 126455514972206) (lf 99516071190675) (lf 99516071190675)) (lf 8929061900174174208146) (lf 16443416725) (lf 3482023)) (node (node (lf 50031738740763) (lf 138552290541646) (lf 50031738740763) (lf 50031738740763)) (lf 1414162721943142426) (lf 68725718491165) (lf 3195205)) (node (lf 1876149) (lf 118210990497927) (lf 108807751488355205353373736) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 113259361976336) (lf 1597579) (lf 1597579)) (lf 8486285992611741450374) (lf 15638077641) (lf 1630362445917274154)) (node (node (lf 113809185431687) (lf 131951999451166) (lf 113809185431687) (lf 113809185431687)) (lf 97318524510351) (lf 14027432081) (lf 1693419988130267192)) (node (node (lf 84023517546404981246148614) (lf 12482797626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1499191) (lf 48934106603545) (lf 3178789)) (node (node (lf 51129237020685) (lf 868453) (lf 51129237020685) (lf 51129237020685)) (lf 95509714816837451367415836) (lf 14832836817) (lf 3539287))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 6241787981) (lf 1135039063399366860)) (node (node (lf 44533509398543) (lf 14362001443) (lf 44533509398543) (lf 44533509398543)) (lf 3288670225) (lf 120410819158163) (lf 1990875)) (node (node (lf 6715326495144419672198) (lf 14362894422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825655849) (lf 14564270233) (lf 3440943)) (node (node (lf 10671595673) (lf 1982570) (lf 10671595673) (lf 10671595673)) (lf 680003) (lf 1908965) (lf 3342697))) (node (node (node (lf 11476885643) (lf 10469269532) (lf 11476885643) (lf 11476885643)) (lf 102815948431499) (lf 12322785372643846045710) (lf 132506722107568)) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 121510733439131) (lf 3506491)) (node (lf 1400995) (lf 1745101) (lf 127008761233574) (lf 3309941))) (node (node (node (lf 43431850270731) (lf 136349911810076) (lf 43431850270731) (lf 43431850270731)) (lf 11611234445) (lf 62127843434569) (lf 139104933028083)) (node (node (lf 954862087250813074) (lf 136351119769646) (lf 954862087250813074) (lf 954862087250813074)) (lf 3557187605) (lf 52232641470487) (lf 3244303)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 12550824091) (lf 16980353243) (lf 3342661)) (node (lf 30239321546759) (lf 127008023044231) (lf 136904835915977) (lf 3359103)))) (node (node (node (node (lf 1105927) (lf 15369109520) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 1663051) (lf 62129722712141)) (node (node (lf 96217938911371) (lf 11677319203) (lf 96217938911371) (lf 96217938911371)) (lf 96768768688294) (lf 132505178546321) (lf 136905641238713)) (node (node (lf 87421443301511) (lf 119859250413626) (lf 87421443301511) (lf 87421443301511)) (lf 1396146674501730326) (lf 66526426767385) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 1982565) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1135011022429913244) (lf 14765719760) (lf 3490139))) (node (node (node (lf 756688309946753158) (lf 113259898847256) (lf 756688309946753158) (lf 756688309946753158)) (lf 32438747504683) (lf 14027432139) (lf 1974385)) (node (node (lf 11879456911) (lf 1876003) (lf 11879456911) (lf 11879456911)) (lf 97318524526737) (lf 133605092909203) (lf 2072701)) (node (node (lf 1253401) (lf 1876035) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 1794139) (lf 3211569)) (node (node (lf 1302673) (lf 136355548954736) (lf 1302673) (lf 1302673)) (lf 1728707) (lf 57731273482311) (lf 3457387))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (lf 837764100167843978) (lf 114912858300615) (lf 16443662515)) (node (node (lf 12013756563) (lf 102266258800686) (lf 12013756563) (lf 12013756563)) (lf 11289668610479358230546) (lf 14832804051) (lf 3195139)) (node (node (lf 32437539397651) (lf 119860592590926) (lf 32437539397651) (lf 32437539397651)) (lf 1116994424628641944) (lf 14698569883) (lf 3375425)) (node (lf 10773348927599370633250) (lf 1630279) (lf 62129454243881) (lf 3408249))) (node (node (node (lf 25840603766799) (lf 95668115193886) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 12396716465226540220488) (lf 134706483601589)) (node (node (lf 47830433718291) (lf 13087719478) (lf 47830433718291) (lf 47830433718291)) (lf 4094074901) (lf 12617996333166656798742) (lf 3424537)) (node (node (lf 102815008776339) (lf 136353804124246) (lf 102815008776339) (lf 102815008776339)) (lf 4094124085) (lf 16980353229) (lf 3457359)) (node (lf 56628540137479) (lf 8486466157489704943750) (lf 132506789159081) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871082516496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 7047094345) (lf 9150634525732254580904)) (node (node (lf 25840603750407) (lf 113260301500446) (lf 25840603750407) (lf 25840603750407)) (lf 26941189349391) (lf 14027448521) (lf 9150688575524852891828)) (node (node (lf 47830433718279) (lf 15369420854) (lf 47830433718279) (lf 47830433718279)) (lf 12685058227) (lf 118211661586583) (lf 3522845)) (node (node (lf 6862900449933387776138) (lf 14630600794) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860077) (lf 9298154428528259072156) (lf 3277139))) (node (node (node (lf 9597689991) (lf 136349106503696) (lf 9597689991) (lf 9597689991)) (lf 7046766601) (lf 113813212455051) (lf 68727060930605)) (node (node (lf 113811198697607) (lf 12483584058) (lf 113811198697607) (lf 113811198697607)) (lf 3288719405) (lf 50033618214931) (lf 136905573990584)) (node (node (lf 100615985488019) (lf 131953878499386) (lf 100615985488019) (lf 100615985488019)) (lf 101167352135846) (lf 14564384921) (lf 3424553)) (node (node (lf 1288081172555055126) (lf 16913309820) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 21475328056) (lf 1089996469384528034) (lf 3162467))) (node (node (node (lf 2885804043) (lf 126454038577176) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 15906513101) (lf 132507057856721)) (node (node (lf 1812111379) (lf 868387) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 8929206032956583854226) (lf 1711436585126035516)) (node (node (lf 10330573028832560988168) (lf 868419) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8120639513) (lf 12765570287955625001034) (lf 3391797)) (node (lf 86871888822416) (lf 11953940565911115726914) (lf 128108608643271) (lf 3285391))) (node (node (node (lf 95118293049483) (lf 119857237147676) (lf 95118293049483) (lf 95118293049483)) (lf 3020251149) (lf 936862535504150670) (lf 16309182643)) (node (node (lf 15944596496403) (lf 119858445107246) (lf 15944596496403) (lf 15944596496403)) (lf 133603213631667) (lf 14564368533) (lf 3326211)) (node (node (lf 50029859659795) (lf 131955220676686) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272303001642) (lf 68725718605901) (lf 3522881)) (node (lf 1876137) (lf 127007486189767) (lf 62129453998121) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 15638012103) (lf 58830516477995)) (node (node (lf 87420906365067) (lf 15369224222) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899384334) (lf 14027448465) (lf 66528306077753)) (node (node (lf 30238650327047) (lf 16241836086) (lf 30238650327047) (lf 30238650327047)) (lf 12416622741) (lf 118211594469526) (lf 3473695)) (node (node (lf 8043618172539877081226) (lf 138553095848026) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4094009373) (lf 6376054863) (lf 3408215))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 927853687049044106) (lf 139104396091597)) (node (node (lf 7600842263877932630150) (lf 1597603) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62125695688721) (lf 133605092925651) (lf 2072819)) (node (node (lf 118208171532423) (lf 13825065027) (lf 118208171532423) (lf 118208171532423)) (lf 100617260679318) (lf 14564368537) (lf 3391789)) (node (node (lf 10671579279) (lf 136354877866086) (lf 10671579279) (lf 10671579279)) (lf 1597507) (lf 893029) (lf 3424615))) (node (node (node (lf 10403045515) (lf 136349643374616) (lf 10403045515) (lf 10403045515)) (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 132506990739664)) (node (node (lf 5570224147) (lf 1982499) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328720) (lf 7852433491) (lf 16980484317)) (node (node (lf 14563877015) (lf 1982531) (lf 14563877015) (lf 14563877015)) (lf 136901614297257) (lf 12765570287405265141786) (lf 3359035)) (node (lf 417827) (lf 1679561) (lf 127558852821190) (lf 3457393))) (node (node (node (lf 1171471) (lf 10469851164) (lf 1171471) (lf 1171471)) (lf 7315234829) (lf 1712209) (lf 68727597867093)) (node (node (lf 99516339658901) (lf 11677810734) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 9003002018649834406036) (lf 3514795)) (node (node (lf 87421711769739) (lf 119861129461846) (lf 87421711769739) (lf 87421711769739)) (lf 12685107379) (lf 12839492372788570325020) (lf 3227973)) (node (lf 1026919682631073954) (lf 127008023109831) (lf 136905372803303) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 15638143177) (lf 1630361895557480490)) (node (node (lf 96217938927759) (lf 16241639454) (lf 96217938927759) (lf 96217938927759)) (lf 97318524477583) (lf 132505178579089) (lf 1693419988130136120)) (node (node (lf 87421443301523) (lf 13087752250) (lf 87421443301523) (lf 87421443301523)) (lf 31339772796951) (lf 66526426882121) (lf 3195173)) (node (node (lf 10478164998020038606868) (lf 1876074) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139100905971869) (lf 1810649) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 102264782405656) (lf 13745036271623) (lf 13745036271623)) (lf 15637881001) (lf 7315529805) (lf 1135039063399366828)) (node (node (lf 44531361882121) (lf 14362632278) (lf 44531361882121) (lf 44531361882121)) (lf 7583703081) (lf 133604958691475) (lf 1990843)) (node (node (lf 7895918115861830975622) (lf 14630469699) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825655833) (lf 16711884953) (lf 3457327)) (node (node (lf 10671595665) (lf 16643981418) (lf 10671595665) (lf 10671595665)) (lf 811075) (lf 1941733) (lf 3359083))) (node (node (node (lf 13624369291) (lf 10940022812) (lf 13624369291) (lf 13624369291)) (lf 102816082649227) (lf 12322848423588720623630) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 16912449571) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 7852433429) (lf 3129438)) (node (node (lf 17044376608779) (lf 16912449603) (lf 17044376608779) (lf 17044376608779)) (lf 833265998702641304) (lf 14832853195) (lf 3522875)) (node (lf 1466531) (lf 1876173) (lf 1908841) (lf 3342709))) (node (node (node (lf 17043571204103) (lf 138548935098396) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 44535523123217) (lf 136905641320661)) (node (node (lf 954862087519248530) (lf 138550143057966) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171315) (lf 12617996333166656897094) (lf 3457297)) (node (node (lf 102814874558603) (lf 14362165334) (lf 102814874558603) (lf 102814874558603)) (lf 12550758555) (lf 14832853149) (lf 3260747)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 136904835915945) (lf 3383707)))) (node (node (node (node (lf 1006706695) (lf 126453501706256) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 58829979639883) (lf 62129722712109)) (node (node (lf 113810124955787) (lf 11678277678) (lf 113810124955787) (lf 113810124955787)) (lf 96768768688270) (lf 16174948497) (lf 136905641107641)) (node (node (lf 100615985504407) (lf 12483076154) (lf 100615985504407) (lf 100615985504407)) (lf 1396146124410372118) (lf 14564384981) (lf 3326245)) (node (node (lf 1302559) (lf 1982693) (lf 1302559) (lf 1302559)) (lf 1135011022429847708) (lf 1859683) (lf 3539291))) (node (node (node (lf 900812294115631238) (lf 117657945423896) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026571307) (lf 14832738507) (lf 1657386792527921232)) (node (node (lf 14026940559) (lf 1335397) (lf 14026940559) (lf 14026940559)) (lf 132503030849709) (lf 133605361344659) (lf 68727329235005)) (node (node (lf 48929945346069) (lf 1597541) (lf 48929945346069) (lf 48929945346069)) (lf 3825639449) (lf 52233044189211) (lf 3162419)) (node (node (lf 10537345169) (lf 138554572243056) (lf 10537345169) (lf 10537345169)) (lf 1859779) (lf 1612345848116297798) (lf 3506539))) (node (node (node (lf 15944059559947) (lf 10469531676) (lf 15944059559947) (lf 15944059559947)) (lf 837765199679471754) (lf 114912858300559) (lf 134706483716275)) (node (node (lf 14161240211) (lf 11677491246) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 16443416787) (lf 3227907)) (node (node (lf 50029725442067) (lf 13825253454) (lf 50029725442067) (lf 50029725442067)) (lf 1116994424494424216) (lf 14698504347) (lf 3408193)) (node (lf 1384611) (lf 47834058006599) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 43432789811215) (lf 100066161770526) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 12396576851988690042896) (lf 139104933028053)) (node (node (lf 17044108140551) (lf 113261912113206) (lf 17044108140551) (lf 17044108140551)) (lf 7852236853) (lf 12617996332616565440534) (lf 3490073)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 4094124077) (lf 14832738461) (lf 3490127)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 136904835670185) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20324e3c4b90a11 0x16fa4e4c2b9055a 0x17024e5c3b1076e 0xf6a4e6c1cb03a2) (w 0x102c23449cf8826 0x272432249d188da 0x27563fb87ac93a7 0x1d744ebc7f70e11)) (q (w 0x1cd24edc1a713b3 0x1d7239ac7af0fc2 0x27641d449dd8fee 0x26c242846893bf) (w 0x1d9e378876693c3 0x1c441d586ef0ec9 0x27963f087de93c7 0x1f843e649e78ec2))) (q (q (w 0xae41d547df8fbe 0x27ae3fb873093d3 0x1b5a4f6c5d90d25 0x1f6a4f7c6f30fea) (w 0x1fdc3fa49f18fee 0x27d64ea87da93e7 0x1ec24fbc7f70e9d 0x27cc3ed47b18dda)) (q (w 0x277439849f38dae 0x27c64f887488e63 0x18224fcc3310651 0xac23549fb845e) (w 0x27fe21e89ce93fb 0x1fdc3e44a0188d6 0xf6a502c7f51407 0x1c4a242c4850916)))) (q (q (q (w 0x1f643e1448b8de2 0x1f22316c62d0e32 0x281e14587c393d6 0x1b5a504c2ad0755) (w 0x1bc44004a0b8ffe 0x1c3a389c7130dae 0x21c2506c7370fa2 0xe044334a0f8702)) (q (w 0x3e41944a11874e 0x285605482a09427 0x11b250bc16d0351 0x17644e94a019402) (w 0x2866122828c93a7 0x11aa348c6910c89 0x1f9439f4a1b891e 0x1cfe0ee82db0e2a))) (q (q (w 0xc6250ec1310365 0x172c3034a1f8672 0x109c2324a21881e 0x28961c183a49447) (w 0x1b0a513c3110d15 0x1942514c671070a 0x1eb2515c655088e 0x170c31f87ad9406)) (q (w 0x1902516c61b0bb2 0x186c2ec86990fbe 0xbae18282ea8fbf 0x1942517c9f70eb9) (w 0x12343274a318bde 0x1dbe3ec876e9467 0x6aa51ac20d0ba1 0x6a51bc3a913b2))))) (q (q (q (q (w 0x6a51cc935116e 0x236c47e88a3013a 0x28f637987e89477 0x1ff43bec7d10ef9) (w 0x29063d2877e947f 0x1c22375c6eb0e95 0x1fb43af474b947a 0x290e1d48a3d8fd6)) (q (w 0x6a522c5891115 0x1e5a523c17502f2 0x1bbc3aa4a498fee 0x29363f687509497) (w 0x292c3ce4a4f8e16 0x229c523891c9497 0x22ec00d4a47922e 0x5cc0bb88bb9272))) (q (q (w 0x1fa20b9ca4702f6 0x16244bf417b9492 0x256400d4a47931e 0x229c00d4a5191b2) (w 0x1ba43ba48a7922e 0xf6a529c71f078e 0xfbc2324a55890e 0x29562b98a5494af)) (q (w 0xf6a3fdc7fb0dad 0x257252cc57d0af2 0x25ba52dc8e70152 0x1cda52ec58b0b1e) (w 0x1d8c1478a5f8dda 0x298e4f587e894c3 0x6260c580110311 0x25fa0c5c48107b5)))) (q (q (q (w 0x256a532c89b0b22 0x2222533c8870b22 0x299e53385930b1e 0x29a648085891205) (w 0x29ae4b985891305 0x1d22460c8c10035 0x279c34b47498fee 0x29be3a4875c94db)) (q (w 0x1f843c84a71863a 0x29ce27e870d0f23 0x1f6c53ac7f70f19 0x1c26501870894ef) (w 0x6a53cc6eb0e19 0x1ff2451c8fd1146 0xa3c36b87370fa2 0x1cee378873a94f7))) (q (q (w 0x8341974a7d851e 0x2a063f687ea94ff 0x1a9a388c6ef0e21 0x8bc0f74a838a56) (w 0x1e364ee878c950b 0x1d02543c0a9053d 0x1b8e38d82dd0dc6 0x22de4b988b703dd)) (q (w 0x7ba544c76b078d 0x1c7a46cc9a711b2 0x1a9a374c1dd0dd2 0x19e4542471f8cea) (w 0x74c35386ab0b72 0x2a2e25d850a950b 0x2a360e981d7065d 0x6140c0817d1175)))))) (q (q (q (q (q (w 0x2a4604e81b2951f 0x2a4e1dc83bd0a1d 0x77254ac0a90365 0x29841d4462d8c5a) (w 0x2a663fb8778952f 0x68a54dc7ed0f31 0x124c2ce4a9d94f2 0x19fc2fc8a5907b6)) (q (w 0x68a54fc6a70d56 0x12344df4aa18916 0x11644434aa392da 0x2a9e3be870e954b) (w 0x2a92554c62f0ca5 0x1bbc387877f0356 0x1bbe39b87390dda 0x1cde43e859111c9))) (q (q (w 0x11ac23280530155 0x1dfe1dc83fa8e73 0x2a96447859112e5 0x21f44728a730355) (w 0x15cc0c4805a94e7 0x164c43e4aab887e 0x29144444aad91c6 0x16442c6896e948b)) (q (w 0x8342e94a45948a 0x22142c88934955f 0x2ace10682a29563 0x11ac23483fb00b2) (w 0xe0443b4ab58142 0x27743fa4ab78706 0xe4c4eec6d70752 0x248c1c0886c9573)))) (q (q (q (w 0x21cc1c089289577 0x21641c988f6957b 0xee41df85d4957f 0x194c13b829c9583) (w 0x2632561c48d057e 0x170a562c8990b1a 0x164c4b54ac78bb2 0x278c0d54ac99132)) (q (w 0x227c470801a9597 0x2a4c546801a913f 0x24c4459801a951b 0x3de18480f69167) (w 0x284566c257053d 0x8560e98214959f 0x194c32884150c0d 0xc2c32e82ec95a3))) (q (q (w 0x22440ac886c8cbb 0x1e943ff4ad39246 0x2b5638981aa8fff 0x2b5e2da85b90d49) (w 0x195256cc2e50651 0x1f3a56dc413082e 0x1fdc3db4add8dda 0x2b7e1f9846a8f6f)) (q (w 0x2b861c4824506d5 0xd6e1ae81e506b5 0xeaa1aec2ab0755 0x2b8e1558a6194c2) (w 0xe9a572c2310595 0x7ec5714ae7947a 0x2bae3ed869895d3 0x1f72576c5b70c75))))) (q (q (q (q (w 0x1f7634a86c11502 0xe9c577ca2f06d1 0x2bce3f286d895e3 0x2bd60ee80070e2a) (w 0x204257bc23f048e 0x2be648c88810132 0xa4257dc2a50ca5 0xe4c1d44afd848a)) (q (w 0xa3439883a895ff 0x2c0e15583831603 0x1b6636d86d9000d 0x1f2a36dc40b0efd) (w 0xcc2354b059502 0xc744f88698960f 0x11b436d846893e3 0xea2584c42b0db7))) (q (q (w 0x9cc12e4b0b945e 0x1d443f68732961b 0xcdc19c884e8e67 0x2c3e517836a8ea3) (w 0x2c4e1c18b11874e 0x2c56495824511e9 0xf6a58bc33911b5 0x1bc43ab4b198912)) (q (w 0x1d5e30c86c68de3 0x6ca58dc3890d89 0x27dc3f44b1d81f2 0x1d3c11d836a963f) (w 0xeaa3a7c6f30546 0x176434c4b218672 0x1de650187789647 0xa8a376c6ed0ec5)))) (q (q (q (w 0xe045784a038476 0x1bb637687ce964b 0xce44aa47cf8756 0x2ca62728686964f) (w 0x2cae1d38a6f0635 0xcf40808a9d0635 0x2cb63e887bc953b 0x1852597c22b053d)) (q (w 0x1fb43dc4b31848a 0x2cce26f84c48f73 0x18e259ac48908d5 0x1bc41b3464b8c96) (w 0x1f0e3e1828c966f 0x1e1259cc6190c9d 0x29523c2c76b0fca 0x12342ce4a558ae2))) (q (q (w 0x294054889e9677 0x23c41558822967b 0x2d0628d8698967f 0x2d0e14182ad167d) (w 0xc7259fc9c9167d 0x186c3634b4583e2 0x29401881b2968f 0xf9428f83da9693)) (q (w 0x14325a5c50f0a16 0x14325a6c52307ca 0x136c26e859d08ba 0x2d3e5a68b4b07b6) (w 0x1eba5a8c61b0c85 0x8b419447af8fc2 0xfbc2364b53842a 0x2d5e027846896ab))))))) (q (q (q (q (q (q (w 0x143a5acc57307b5 0xf6a5adc031006a 0x2a42344b5d89c6 0x2d861f2846496bf) (w 0x181a5b1c1e905a5 0x2d9632786530466 0x2d9e28f852307b5 0xf6a5b4c3f10a1d)) (q (w 0x1674286843d0816 0x2db6246865296d7 0x2bea5b7c53307b5 0x78c1af4afb8c32) (w 0x2dce5b3850c96e3 0x1a225bac4dd07b5 0x2dde35186ab0622 0x1f8a5bcc57116b1))) (q (q (w 0x78c1674a7d94fa 0x175c35542cf85a2 0x1a9c11b860485a3 0x1eb42e14b7b8d46) (w 0x8cc35547ad8c8a 0xa8c12982d30462 0x2cb430a4b7d8542 0x62e243818a96ff)) (q (w 0xabc12287c30c85 0x245c0378b3d0c36 0x1ae423689591292 0x1234409894d0d62) (w 0xee4232846f091e 0x1b1a3e1c0150032 0x91430d828d14c6 0x123c04c846694c7)))) (q (q (q (w 0x2e0e054846c9703 0x2c8a5c2c48d08c9 0x84a53ec1fb14fa 0x251456085cf045e) (w 0x20ec4aa833d14fa 0x484288852511fa 0x22bc54985090262 0x6444f83bf0772)) (q (w 0x11b4037800f002a 0x227c5c2894d055e 0x24d45c088131706 0x641dc89390b12) (w 0x28e253ec00f002a 0xcba5c0c8bb0b12 0x20c400d4b8796a6 0xef453e48319076))) (q (q (w 0x162c4c14a7d8776 0x1fa43634b8992c2 0x2bcc3b546f38de6 0xdc3b5c3c7000e) (w 0x51c07580e70076 0xb6457a4af3828a 0x162c4c64b8b85ae 0x77c00d4b8d92d6)) (q (w 0x22ec2c588b283bf 0x2e4624c83da971f 0x2e4e481858b11fd 0x2e5641e858b1081) (w 0x256a5cbc2e7065d 0x2e6652e895d0b12 0x24c2529ca5303b9 0x25da5cdc9350b1e))))) (q (q (q (q (w 0x20525cec9650b1e 0x23925cfc8170b1e 0x259a5d0c8e30b1e 0x24725d1c9790b1e) (w 0x21925d2c91b0b12 0x23ca5d3c96f02c6 0x1f0c53e4ba983f6 0x16244c247c38776)) (q (w 0x16244734a7d92ea 0x16244204bab91ca 0xcdc4194bad907e 0x15a43634baf91b6) (w 0x16244c44bb18c36 0x16cc2d24bb392f2 0x2ed620683f68b4b 0xea25dbc4b90a15))) (q (q (w 0x8dc3534bb995de 0x29bc1d54bbb8d46 0x1b8c0ee4a6f8636 0x111422580c28dc7) (w 0x10ec1378a52977b 0x1b1c1a0834509ae 0xe9c0cb81990d8a 0x9be3ae87030fd2)) (q (w 0x2efe2c88103034d 0x1fe25e0c7ed0e15 0x1b5c2a38bc39536 0xe41a48146978b) (w 0x293e527836a8693 0x142a5e3c159177e 0x29e40d54bc98a4a 0xe4c1d34a798636)))) (q (q (q (w 0x29b653683a69797 0xf442ce81c30941 0x112431d4bcd87aa 0x151c37987968c77) (w 0x1e5e30d86108de7 0x104601484110081 0x17bc32a4235846a 0x2f460b681a6979f)) (q (w 0x2f443cccbc10f31 0x1e0a5e0c16d0a96 0x11fe23f83c70ede 0x129625384a50ed5) (w 0x1dbe29a852f07b5 0x1a6415285d70ca9 0x2f4e1a383ab0f07 0x2e425b7c52d16dd))) (q (q (w 0x56c2a54b918926 0x9f431d4bd5883e 0x1e6a5ebc6550c9e 0x185c2a387bd0fa2) (w 0x6c12981ee8f7b 0x69a5ecc20f040a 0xfbc2874bdb82b2 0x2cbe59782a297bb)) (q (w 0x2f7e235802d0e71 0xeaa5abc05716ad 0x2642354be19392 0x8242f985d097c7) (w 0x2f9e115821497cb 0x13f436b87ff0f25 0x2fa63fc86d68fff 0x1fae3f587ed0ff1)))))) (q (q (q (q (q (w 0x1b0a3bac775078d 0x28f436347f98fd2 0x1e4e3d28792947b 0x1fae36b87eb0d8d) (w 0x20023ffc1130ffd 0x1b5c1b68beb8de2 0x1d363b4874c97db 0x2fbe36b831b1002)) (q (w 0x2fc628480330a15 0x2fce234802f08c9 0x2fca5fac38906d1 0x6f41654bf7891a) (w 0x2fc41fc850897f3 0x11945f983fa97f7 0x2ff62928b7a87f7 0x21f25ffc5250b39))) (q (q (w 0x27b2600c8590372 0xc410a49f393e6 0x21f2601c3270652 0x44c0d34c058376) (w 0x1124223859c980f 0x2dbc26f8b7a9813 0x281436b4c0b87b6 0x30360e28832940b)) (q (w 0x190434c89c9068e 0x20ca607c7c90fb6 0x17642df4c05980a 0x304e06d83289823) (w 0x17dc2e8822d0d55 0x305e10485d0982b 0x173c2e8803507ed 0x306e1f985d49833)))) (q (q (q (w 0x27ee2e789fb0ba9 0xdb260ec5ef0d45 0x1abc47b436d82da 0x30861178604983f) (w 0x308e23c81c31019 0xf1a612c16d0a95 0xd1c41947738ee6 0x30a61a383a6984f)) (q (w 0xf1a615c52517f5 0x14c435347858f0a 0x1e763d2879c985b 0xc6a5f5cbeb0dad) (w 0x27cc4784c2f8226 0x1f244e94c3191da 0x23b436b87f50fee 0x2afc53647f591e2))) (q (q (w 0x714419851b068e 0x16741ea8bcd0942 0x274e2468b648fef 0xda2619c51f17f5) (w 0x11bc3224beb97d6 0x1b5c5e18548986b 0x30de1f184529787 0x193a61cc3ef0a11)) (q (w 0x28fc36b4c3b8bde 0x30f603f81a8947f 0x169206ac0d501ed 0x75c17640f783b2) (w 0x84e0e9821285db 0x1a1a261c3bd0985 0x16e434445a58b72 0x169e0ec85a68d0f))))) (q (q (q (q (w 0xfda1fec3b907f9 0xef426343f78772 0x9660ea8258898f 0x96a12ec1d504b9) (w 0xef4260425b83aa 0x13161de84c48983 0x288210bc1d3042d 0xee41fc46898b6a)) (q (w 0x28862dc8a2687f3 0x97a345c5b90d15 0xeec218425f83aa 0x18e62db86388863) (w 0x10b2217c3bb085d 0xeec4ff442d8776 0x180e2da860293ff 0x1812300c5b50c01))) (q (q (w 0x16d430446058b6a 0x18d62db86348c13 0x181a31bc5b70c6d 0x75c17546078b6a) (w 0x19760eb865c85d7 0x2cca513c09f1679 0x16e45944b33877a 0x2c360ea8b0c9653)) (q (w 0x93259ec3b91769 0x16b42f4424d839a 0x108e1d984228bd3 0x17aa127c1cd049d) (w 0x16b42f645eb8b5a 0x19ce2d886728bdb 0xb6a16ec1cf05b9 0x16bc31542db839e)))) (q (q (q (w 0x12ae1da84aa8c57 0x92a254c3b50951 0x72c100424b839a 0x7fe0e581fe8403) (w 0x168a2d0c1d10b41 0x16dc32545a383a2 0x2ed62c68bd08c97 0x2f3239fc1cf0e7d)) (q (w 0x7545ec4bcd8af6 0x2aae2bf8aaa97a3 0x2d2a55ac0151569 0x73457b4b4b9526) (w 0x12961da84a495ef 0x2d3a54fcad7153d 0x1cdc5394b4f9526 0x2df604e8b7c94e7))) (q (q (w 0x1a372c6e5000d 0x1b7400346e78dce 0x1b7e36f80068dbb 0x772003c6e1000d) (w 0x1c5c0ee46e18e2a 0x1c5e38c81dc8e2b 0x77238cc71b03b9 0x1c9c11441dd8e3a)) (q (w 0x9c639782708453 0xf1a181c7470605 0x1dc41e3471b8eda 0x13663c584d8878f) (w 0x1b5a38ec8010dad 0x1fb438246d78ffa 0x9c63f682708e0b 0x1362181c7ed0605)))))))) (q (q (q (q (q (q (q (w 0x1f8437e44d98fda 0x8a63f082288dfb 0x1bfa37bc7d10ded 0x1da438046ff8f4a) (w 0x1c1e3b487068e03 0x1c82393c7e50f4d 0x1f9439447218fca 0x1b763f386dc8e53)) (q (w 0x1c6a38ac7e70e29 0x1f6436f471b8fce 0x1c5e3ec87168dbf 0x1f12397c7c70eed) (w 0x1f1c00347478f8e 0x1c663e38718800f 0x1b921e3c7c7078d 0x1e8c3b946e58f46))) (q (q (w 0x1cb63ad872c8ed3 0x1b9a3a2c75b0e89 0x74c00d46e78eb6 0x7860f0801a83a7) (w 0x6a0ecc1d90035 0x75400d41c98392 0x75e0eb801a83ab 0x6a3adc8ad0035)) (q (w 0x21ec00d476d917e 0x1dce462801a8ee3 0x6a3bbc8d10035 0x215c00d478b919a) (w 0x1e9646a801a8f47 0x6a3d3c8c90035 0x340f7401b9016 0x4e00981ee801b)))) (q (q (q (w 0x7ba00bc01703dd 0xedc2d041ef915e 0x168e1db85a28b43 0x168a2d0c5ab0b41) (w 0x250446045a38b56 0x1f1e1df80f68f8b 0x1a222d3c5b30b4d 0xefc0ec4689845e)) (q (w 0x72645581c883b3 0x1db23adc3af0eb5 0x25040f7476d927e 0x192e223864a83df) (w 0x1dca3b8c8850ee1 0x25443bb4773928a 0x1e2e4a6878a8eef 0x1e923d1c8610f45))) (q (q (w 0x25243d347a592aa 0x6e409801a8f4f 0x2f023e8c591180d 0x112c55547d98b1a) (w 0x1f960048ab48fc3 0x1da23f3c5910ffd 0x30da3f6c5170a26 0x186c60f47fd883e)) (q (w 0x1ffe47785d90c7e 0x20064788c0b11ea 0x21640b1838917d5 0x303a405c2d50af6) (w 0x186c237859d0a22 0x215e47787ff0bb2 0x11bc24687fd11c5 0x78c303865490f7))))) (q (q (q (q (w 0x2d94456caed04fa 0x215c478887b115f 0x1b5c4f7877d15ba 0x23ac1ed88f51016) (w 0x23dc47788e711c2 0x23b44728bab11ba 0x215e0b18bf49017 0x21ec2ce857b10b2)) (q (w 0x1b5c5f4877d149a 0x2eac405852d16f6 0x23ac1ed88ed11ca 0xb5447788e711c2) (w 0x274a405c8dd11ee 0x2ec436388f10c32 0xe241b489f70fd2 0x158c2bd885902c6))) (q (q (w 0x122c5da48bf91d6 0x6e43ff887d0fa6 0x52c18480f111e2 0x16742778b3b08de) (w 0x23b447788f5117e 0x3c606c80f905aa 0x1a9c0a5c32105d5 0x142c5fd80d901e2)) (q (w 0x23ac1ed880b0a3e 0x1abc47b866b11ce 0x238407b86b711ba 0x1fdc24787f481e3) (w 0x2eac36b877d10f6 0x11bc47688e711ca 0x4c458b43098b3a 0x27942c6869510fa)))) (q (q (q (w 0x18fc3e487cd13de 0x2cec47885d90c36 0x11bc184850b17f6 0x13a447b88f50b3a) (w 0x19b4272867b0cee 0x23ac1ed88ed01e2 0x3c647788e711c2 0x1df456e887b1001)) (q (w 0x12bc47288ef0dae 0x23b447088eb07b6 0x1374473859d08de 0x3c42578bab09b6) (w 0x1ad447088eb07b6 0x4c00681d681e3 0x21f40b68bbe8613 0x13be0e081b91066))) (q (q (w 0x11bc24987ff11e1 0x215c27788588cf7 0x282c5f48711149a 0x239c3fbc8e51756) (w 0x21f42c68ad48fff 0x109c234806f0362 0x3e406c889f0902 0x23842858bf117f6)) (q (w 0xe0c59f83a89003 0x215c42c81c317a6 0x27bc52687670fb6 0x2c92405cbe90e3a) (w 0x216443dc34702c6 0x202c2c6887d0372 0x144429388330b36 0x23dc46e87ff1002)))))) (q (q (q (q (q (w 0x19ac35786b705aa 0x239c07888e101ee 0x107c23388e28fff 0x6a42a7806f083a) (w 0xe041d3480182da 0x15240b188589017 0x21f245fc5630afe 0x13dc0dd83dd1002)) (q (w 0x230628888e50a76 0x6e442c83471795 0x149c400883310fa 0x22fc2ce88c10a02) (w 0x1e4c3ce87670cf6 0x282c38e8add0e22 0x23d447783d50dae 0x10fc5b5467b8946))) (q (q (w 0x11ac23485010a0e 0x12f443e8481144e 0x162c5d5858d11c6 0x1adc47b88dd0cf6) (w 0x238447a87ff0d5e 0x3c41ea88ed11d6 0xe24585467b91ce 0x194c42c82a510ae)) (q (w 0x124c2ce84490afe 0x1fda3ffc8eb16f6 0x23dc46e87ff0a4a 0x19ac35786b705aa) (w 0x239c07888e101ee 0x183436340f78cf6 0x2924540836b0a9a 0xea43ae875f13ee)))) (q (q (q (w 0x2374152838902c6 0x216447b86b70ca6 0x158c224857f14b2 0x23ac5bd84930b3a) (w 0x128c47780f111c2 0x4245c388da8fef 0x384505879309f2 0x130c419800b01b6)) (q (w 0x149429b88e51756 0x3dc25187f70a22 0x239c07883d50cf6 0x19ee224865281ef) (w 0x99c110840514a5 0x190434a869309a6 0x65c0cc836b0c7e 0x1c1c3788add13ca))) (q (q (w 0x1b143f987f10fde 0xe240b185d90c36 0x11145eb885911e2 0x23a447585630afe) (w 0x23bc219889d11be 0x162c3fa440591ee 0x1254249848111c6 0x181c202859d08de)) (q (w 0x1a2c46e81e505de 0xf5447686af0d6e 0x101647a866d01e2 0x1204618858b11c5) (w 0xd1c1d544d38926 0x20cc0de89c90fdf 0x1f8c293887d0ece 0x30c44f68bab0b1a))))) (q (q (q (q (w 0x144447388ed11e2 0x177c2f08a528fe3 0x1a4c1c385650feb 0x2a043ed86c30d82) (w 0x21f21c3cbe913de 0x18641c3858d17f2 0x134c3f88b651456 0x7940f482ef0c0e)) (q (w 0x1adc47b868b11ba 0x23d420285110d5e 0x227446f88e911d6 0x3c421983d511da) (w 0xe1e07b866d11ce 0x162c4728a3f0ff9 0x11bc24088e317f6 0x6c423444058b3a))) (q (q (w 0x1634471850b10fa 0x1fa44f7858b1756 0x111442c83890d8a 0x239c2b1843f0afe) (w 0x3c447688e1080a 0x23dc33688ef11ce 0x237407b83870cea 0x15a458d40f18d6e)) (q (w 0x1fa438884ef10b2 0x23945d589ef1416 0x1adc46e80f10a4a 0x239c1c3867511ee) (w 0x2e1a078c0f70cda 0x3c21c3c00b01b6 0x1d72078c0f70cb6 0x1d9c1d440f793de)))) (q (q (q (w 0x134e5028642880b 0xdac2a5860d0d91 0x1a4e5268a9b1502 0xfea364c6e50e85) (w 0x1ad407847f1884a 0x1fde0ad87d081e3 0x6a23ffc62f16c9 0x14c2184801954e)) (q (w 0x22fe235846510af 0x2bb2460cc3911c5 0x2316327865504fa 0x23c43cb8b2d0dad) (w 0x12bc5d548c991de 0x272432148cd8966 0x1ba2468c46f091e 0x2afc1d448d58722))) (q (q (w 0x2a6c5f449419392 0x58c555c54b13a7 0x23742b1857b10b2 0x5ec2a54ab5883e) (w 0xe242b481630d8e 0x114c1ee89fa82f7 0x282c4648a410b3e 0x308c5e68b6f11d6)) (q (w 0x23c430d817b10b2 0x239c471841f11ba 0x1adc35788f70d6a 0x3c447088eb07b6) (w 0x58c13748c991de 0x114c42c83df0ad2 0x27bc3888a4109de 0x237c47488f51416))))))) (q (q (q (q (q (q (w 0x9be4728383113a 0x114a1efc6771839 0x12bc28483dd147e 0x167423783df04de) (w 0x1f6c2cd8bd284df 0x23d44f78a3f8eba 0x14442978b6f1066 0x107c55a88c904de)) (q (w 0xf6c07888ef11c6 0x1abc47b88e111d6 0x1ad447386b711ba 0x23c430d87ea84df) (w 0x2ad647783891193 0x171c33582d517d5 0x2ad42468b85118a 0x13742748563083a))) (q (q (w 0x21640b188f70712 0xa941d44ab58af6 0x1d9c24686531617 0x186430d879f11e2) (w 0x58c55a817b0a96 0x158c2bd88590712 0x1b1a55ac8f711de 0x1bb41d4474b8e96)) (q (w 0x27244688b178706 0x12bc61c4b1b891e 0x23c430d8b1a964b 0x23bc55a859d1676) (w 0xe0c6144ab591ee 0x1abc47b89ef0eba 0x20cc47a86b711ba 0x9bc55a852f16de)))) (q (q (q (w 0x238447583db01e2 0x239c35b88dd0d5e 0x147c460426f8d6a 0x9bc4668bab0b16) (w 0xf6c07886b511ce 0x2f52137c8e111d6 0x2b74321452f8ad2 0xf742cf89fa9183)) (q (w 0x2a643db84530c22 0x12544e486430f92 0x2afc3f548cd88de 0x1fae35e85630afe) (w 0x216255aca3d0751 0x36c2614b1b9846 0x2f0613e8ae496d7 0x1b0a5ecc6e70f55))) (q (q (w 0x3dc1d54bf5960a 0x107c52b88e297f3 0x11d42524c07883a 0x1cfa605c0850112) (w 0xbdc16d4c0f8442 0xe0c1b487430d26 0x15142a088dd0dca 0x13dc35b810d0222)) (q (w 0x1f9c526879309fa 0x227446f8be91416 0x238c23283dd0842 0x21f4472841d083e) (w 0xeac4f386988843 0x193c15285d70a83 0x1b9c3c445458ca6 0x7c42e946938952))))) (q (q (q (q (w 0x200422b4c1f8bae 0x308e098850c9003 0x2002618c00b0319 0x294a400c07f08f2) (w 0x23244774c378482 0x2934306836a9193 0x21641c48be90fd6 0x2c7c1b547eb8afe)) (q (w 0x58c3f54c3f8d8e 0x158c555857f10b2 0x9bc2bf885902c6 0x237435788f711de) (w 0x5b440047eb8d6e 0x186c20f88cc9557 0x124c24088f111c6 0x23bc13780f111d6))) (q (q (w 0x1082466c6af11ee 0x23bc603853b0376 0x23dc13783d501e2 0x23342ce85110d5e) (w 0xa9420244218fd6 0x101630c86530f3e 0x15a40bd88c90a96 0x21f442c8abf02da)) (q (w 0x23dc29d81bb0382 0x1c03b81a89193 0x6e43c3880d10fa 0x34c42c84a90386) (w 0x153c12485650ad2 0x237c1b583690a96 0x58c600489d913a 0x27dc524889d02da)))) (q (q (q (w 0xd1c1d3875d13ae 0x13c429388330706 0x23342ce84211192 0xf5447788f50fd6) (w 0x237435788f704de 0x49c19444218d6e 0x2aac43e47eb85d2 0x107c0bd88590372)) (q (w 0x203447888e30c36 0x23bc24a84930902 0x1abc35b88dd11ee 0x18343a5489d84de) (w 0x1d2e1c48bc70352 0xea2464c5ef17ad 0x21f404c880d0572 0x238c234806f0e96))) (q (q (w 0x1fcc3b38163083e 0x1d2e1c4861b0d8e 0x122c3a581a91809 0xe2430d86c70fe6) (w 0x232442c88f102c6 0x23dc47585630afe 0x11a40378c0711ca 0x1074477841f11c6)) (q (w 0x2f1e16a89f8919b 0x239443e810314e5 0x2ad2539c83300de 0x193c32a8619054a) (w 0x1d2c4784ab58bde 0x21641c18569156a 0x14dc4198a730372 0xf74466859d0a22)))))) (q (q (q (q (q (w 0x238c472846908ca 0x23bc20e841f180e 0x186c0bd474b91ee 0x15fc464885911e2) (w 0x233647b88ef11d6 0x5ec55a861b11e1 0x1cfa539c3830ad2 0x129c19b833f0686)) (q (w 0xda42a783a70482 0x293454d875d06d6 0x21f438589d702da 0x29cc42c81b909de) (w 0x14dc47288330706 0x1d2c466859d17fe 0x23dc46e8421113a 0x23bc47486af0d6e))) (q (q (w 0x134a210c26f01e2 0x1ad447344a78c36 0x143a210c42109a7 0x289c094874b897a) (w 0x21f424083ef08d6 0x2eac2c5858d11c6 0xfd4287489d91ce 0x108435a889c919b)) (q (w 0xf7a078c0f104de 0x1c440d3426f8a5a 0x1d9c1d344219416 0x23a607b83a6913b) (w 0xeb2513c0f111e5 0x11aa1d6c7f30ece 0x14c0048a738efe 0xfec600c431156b)))) (q (q (q (w 0x301e52186c4980b 0x74a620c0f90a19 0xb545094c43805a 0x17a437387b49427) (w 0x27943ae8bd28bd3 0x294a622c70d13ae 0x29b2313c6270c4a 0x18fa623c3470706)) (q (w 0x2f043274c49940a 0x312e251850a9783 0x1912626c66d0d4d 0x2ec2627c3ab0dda) (w 0x1522521c3931486 0xe1a628c15b0ad2 0x1fbc419438781c2 0x1fbe0e181c11392))) (q (q (w 0x12a2629c02f0a1d 0x107c5e247858f0a 0x160c2c283da978b 0x161635788f28b07) (w 0x131a62ac61b0d81 0x315e286850901b6 0x173a62cc5d71671 0x186c4774c5b87d6)) (q (w 0x103c205864e98bb 0x194c20a865098bf 0x318e35a88f298c3 0x1432466c1331199) (w 0x1ba43da4c6587ba 0x35606a815298cf 0x31a62ea840f0ba1 0xf6a635c3f50a19))))) (q (q (q (q (w 0x1d741d54c6d87da 0x31c606e832898df 0x2cfa639c4171189 0xe9c1d48347181a) (w 0x173a63ac8f50706 0x309c1d34c7787ba 0x2e442ce85350706 0xf4447a88eb11c2)) (q (w 0x309e1c189dc8a6b 0x23dc29a84ef0b0d 0x239c1e788dd11ca 0x23cc07883d118c6) (w 0x13be38e848b0ece 0x13bc38e876718e9 0x23cc35b88f711ba 0x303455f8c2889df))) (q (q (w 0xadc1d245359282 0x19c43378627068a 0x14d24a0c6c70d8a 0x1adc47945358fde) (w 0x11c4312863e8fdf 0x167424c8a26957f 0xf442058c56981b 0xf441f58c569853)) (q (w 0x23c407b853498eb 0x3c429188f5181a 0x231229ac4ef11e6 0x312a63cc3cf0be2) (w 0x2b545e28c4b81f2 0x203443e807f11de 0x239c2c381c30372 0x148c1e883cf18c6)))) (q (q (q (w 0x158c27788f301e2 0xb9c19344ef8a6a 0x13be2c284ee8a6b 0x93638b872b0499) (w 0x2dda38bc12f0a19 0xd4109472b881e 0xbb263dc5d10b9e 0x31f6197832d060a)) (q (w 0x27fa63fc12d0422 0xcc43524c8189b6 0x32162fc83da9907 0x1486294852107b5) (w 0x31aa62dc5f518b5 0x103460c4c878266 0x14c41ed4c898b9e 0x13a45bb45318a72))) (q (q (w 0x138c22289ce8a73 0xf442fc8b76939f 0x32361c183a69917 0x1a92647c3830751) (w 0x2dda648c681069a 0x92a649c3d1082a 0x2b2a125c6e10e52 0xb94197472980fe)) (q (w 0x325e1a686a6992b 0x1aaa64cc67f0d45 0x289a64dc5f7069e 0x10fc5ff4c9d87a2) (w 0x2c5c3224c9f887a 0x18140f28686962f 0x2c6e2b48b1a9943 0x1b1264bc679192d))))))))) (q (q (q (q (q (q (q (q (w 0x4040d34ca395ce 0x329e07c850e994b 0x70c43e8aab1019 0x23bc2c3841f0372) (w 0xf3c35b859d11ba 0x105464e853d01e2 0x13bc47980f10a66 0x1b02269c8f309a6)) (q (w 0x19b44f787e918ba 0x3c429984d30d46 0x134e47b84ef11e6 0x2e44406c5f91189) (w 0x23ac47084d311e2 0x23cc07883cf193a 0x10542ce44d389de 0x13bc47980f10a66))) (q (q (w 0x167424d8be09557 0x1d8c4e488c097c3 0x186c2ce8be10936 0x2aac355833111de) (w 0x158c27785331636 0x23dc47388f301e2 0x14cc6064aab89a6 0x1ad45554b1b81e2)) (q (w 0x134c2b18b1b11e2 0x1b82269c4ef11e6 0x134a277c5a30e4e 0x173a269c8f30d5e) (w 0x10341fd4aab87de 0x1c5439e4b1b88ca 0x27f428642bb8576 0x19fc5bd473d87e2)))) (q (q (q (w 0x24c44f49fd87a2 0x17bc10a489f812a 0x19fc1ed4be18bf6 0xcc0148152981b) (w 0xf9462b40298efe 0x1442344c5d87a2 0x32ae0958bdc9953 0x32b615982b70dd1)) (q (w 0x1cfa657c1130355 0x10742344cb185e2 0x1da43ea86729967 0x32d621f8b5c8fab) (w 0x119260fcc1f0d31 0x4ac2854cb7881e 0x11043274cb9897a 0x32f628084649977))) (q (q (w 0x203258cc4831631 0x2d82406c3db0912 0x12f42854b618912 0x1adc06c82ea997f) (w 0x330628586a70cd6 0x11aa661c2310ca9 0x215e1f78a5710ae 0x2ed260fcc1f0639)) (q (w 0xf9445f4cc58226 0x22b2664c3cf198f 0x32ec46248ad8882 0x22b64568b649977) (w 0x103c4624ccb87f6 0x12241e786b5117e 0x333e21f8b74999b 0x334628784630ac1))))) (q (q (q (q (w 0x334e2b084630365 0x174a60dc2111835 0x131a66ac21107e6 0x36c61c4cd789b6) (w 0x27ea66cc3ef0a1a 0x1aaa66dc5cf082e 0x84a1aac5f706aa 0xd3c3524cdd8456)) (q (w 0xbfc34a4cdf8bee 0x1fbc46e42ff874e 0x14223f7c1030fb2 0x22fa670c3e5097a) (w 0x3c41e78ce3881a 0x238c64e818b11e6 0x318c47088eb09a6 0x238c64e818b0b3a))) (q (q (w 0x318e47088eb09a6 0x10741f287ef11c9 0x32740c5846908d6 0x238447584d311c6) (w 0x1ce23f7c833144e 0x2b52672c3e50e7a 0x1bc67288e50206 0x70443e88330fde)) (q (w 0x289c47385970372 0x62c63185630aee 0x23ac26988e3193a 0xdaa3f7c1c311c2) (w 0x338c2ce4a4b9496 0x238c64e818b0b0e 0x1fbc47088eb09a6 0x1ad447980f1079e)))) (q (q (q (w 0x1a9a269c58511e6 0x1bc41b545858d02 0x23862408b6e8fdf 0x1a1a631c6b516ed) (w 0x8cc3044ce389ca 0x19bc3134ce5882e 0x31343624ce78ce2 0xc406d81d2989b)) (q (w 0x33ae1f8850c99d3 0x2442676c5270a19 0xe243634cef868e 0x33ce11d829e99e3) (w 0x2d4267aca3d191d 0x2842344cf78dda 0x5940b486e699f3 0xd041c683a699f7))) (q (q (w 0xe9c17d86c499fb 0xaa43704cff871a 0x2c3c6474d01854e 0x15ec1ed4d038706) (w 0x341e2ce8d058afe 0x34261be833f074d 0x241c00b80131145 0xb414b8cdc9a17)) (q (w 0x342e0068d0a99bb 0xa7a686c2c5053d 0x1ad44874d0f857e 0x2842364d119206) (w 0x345624684689a27 0xa8a68bc4db0985 0x1cfa68ccb2f042e 0x138c5ac4d1b81a6)))))) (q (q (q (q (q (w 0xa8458682a296b3 0x347612e829c961b 0x347e48786af1225 0x1742690c6b304b9) (w 0x2a42354d23840a 0x2dae26d8b6a9a4b 0x342a693c43d0861 0x17642a04d0b920e)) (q (w 0x170a694c2ad0a83 0x17644fac69913ea 0x8bc10b4d2b868e 0x34be102829c9a5b) (w 0x2b82698c44916c9 0x16340d44d3382c6 0x2c7c5a34d3582b6 0x11aa58fc38915c2))) (q (q (w 0x22b269bc3f1012a 0x13c2b04c7398e6 0x10ac232846d139e 0x14e629c86a29a73) (w 0x32865bb8ca116f5 0x34ee2848ce90a19 0x17542eb81f113e1 0xcdc57449f18b9e)) (q (w 0x4a40bf81b29a7b 0x350658783a89a7f 0xe04595c3371655 0x29be19b8a6e9a87) (w 0x14326a2ca710755 0xfc45b48cd799ae 0x352606c81d69a8f 0x346410b81e304b9)))) (q (q (q (w 0x352e68c8055161a 0x2e0c693cd2708d5 0xa8c02a8b0c9a9b 0x11ac640850c9a9f) (w 0x29c653883a69903 0xfe26a8c381066e 0x354e287850b081a 0x99457a4d558976)) (q (w 0xae467b8c8e9aaf 0x356e106832c9ab3 0x25ea538c75114e1 0x74c1514d5d8d6a) (w 0xeec5c14d5f83aa 0xfbc5c14d618772 0xa7c1168059042e 0x34625c1c0a90542))) (q (q (w 0x11ac23483ef00b2 0x351619b8d449ac7 0x359609781291175 0x173c2ea822f0425) (w 0x3345ec85a28427 0x171412282430042 0xa2c147831d0632 0x1d744f5874913aa)) (q (w 0xdaa2d1c1fb0756 0xe041d44bd98e66 0x2da426d850c9acf 0xaac2d14d6987e2) (w 0x29456f45a3866e 0x35b60848d509ad7 0x1752399c73306cd 0xfbc1094d6f87de))))) (q (q (q (q (w 0x8b417683288427 0x35c663e821503ca 0x19026b9c3e51941 0x1a9c2eb866d17ea) (w 0x1ad44264bf58d56 0x35de39d828a9aeb 0x16cc2da8aab1325 0x2d546408bdc9af3)) (q (w 0x14045004c8187de 0x1cc41454d7b89b6 0x35f621384688e63 0x35fe1db85ab15e9) (w 0x248a6c0c3ef0ba5 0x193c4cd4d8383f6 0x14326c2c5b50b6e 0x361e3278c5f082e))) (q (q (w 0x362620b840f0a19 0x16a6c5c23b1625 0x31f213fc27704fe 0xa426c6cd71005a) (w 0x144463247338e66 0xb401785d498cb 0x2c0e1228b029b1f 0x26fa6c8c2ab191d)) (q (w 0x208c47889b31606 0x49c51c4d93924e 0x4409c4d95825a 0x36540d94d978012) (w 0xc9c0968d489b33 0x3a40a44d9b865a 0x2cd61f48b349b3b 0x1224462840f08d5)))) (q (q (q (w 0x36862f785d09b3f 0xe1616b838506cd 0xaac6d1c1091a89 0x6f40dd8819175a) (w 0x2e926d2c589148a 0x108a6d3c2450d6e 0x1e1c03986210e5e 0x12ac58086130c2e)) (q (w 0x167c4c384fb15ee 0x175c2e985d107ba 0x1a5c34c86710cde 0x162449b89810a36) (w 0x27943ae87b714ea 0x108e15583ab0ec2 0x2ecc26b803b0c4d 0x14442f78145028e))) (q (q (w 0x19b417b86a70d4a 0x1cbe49b88b91302 0x189c38d878108f9 0x65401d80730172) (w 0x15ac0a2814715e6 0x189c5d940b98ada 0x2e428885191676 0x22e44c08b9914ba)) (q (w 0x15ac2b18589126e 0x65635b898a8173 0x1e0616b847d974a 0x162439780b90d89) (w 0x17bc3208bb28173 0x19b4352872f8bae 0x26343c080b90d86 0x162452e83930846))))))) (q (q (q (q (q (q (w 0x1d7c540810914de 0x1bdc56e87610dfa 0xaac19b83ab0ec6 0x108e357898a8173) (w 0xb6423e47818b12 0x29bc3c0898f0172 0x20645d682ab0212 0x6e40de81bb10ce)) (q (w 0x7ec0fc81f314fa 0x16245228da503e2 0x2a5e1558a968173 0x6e440c88670702) (w 0x2e940d9806f0132 0x49c19482e501ba 0x63257bca451732 0x2d2419481b906ea))) (q (q (w 0x7c457b88bb0062 0x291405c89031b36 0x2e62c489391732 0x291409681271701) (w 0x2d26122898695ef 0x261a6d2c24508f9 0x1a8c33f898f16a2 0x12345d986450bae)) (q (w 0xcc41d5876315ba 0x2064155846f0172 0x24e40c58a45037a 0x36a65358b990b12) (w 0x11a46d5c43f0861 0x261c6d2828d00de 0x2e646d4859d13d6 0x206415583ab0eba)))) (q (q (q (w 0x291405c8331037a 0x369c4c34da58b12 0x1d744f5828d1316 0xaac05c83310756) (w 0x29142c481bd1032 0x7c45a4828a9b4f 0x3740be832f174a 0x3e408489030366)) (q (w 0x369c037807315e6 0x219c49b88b91302 0x27ac0dd8bad0372 0xeac3b086fd0eba) (w 0xcc40de88190556 0x10cc2888a450172 0x24e45358da516de 0x6540c64da78b12))) (q (q (w 0x260457980f90366 0x162443389371172 0x1cc123828c832b 0x22ec0528987032a) (w 0x14445b784331b4e 0x24e45cc8a6b1b4a 0x27ac0dd8bad0372 0xeac3b086fd0eba)) (q (w 0x16240de88190556 0x65652280b90662 0x91e2468bc10ca9 0xfcc5c082e91315) (w 0x2e6457b85d3065e 0x8f45d24bc186b6 0x6cc36c817d0dc2 0x1bc039807905de))))) (q (q (q (q (w 0xa3c145835f018a 0x8440f8822d1702 0x34a453e8bc10bca 0x1a642eb82471766) (w 0x26341ad851b15ee 0x1d844f589e5032a 0x2eb415583ab0eba 0xcc40de81bb1032)) (q (w 0x26045cc8a450172 0xa0c2c489371172 0x5545a4836a80e7 0x1b6431486e08173) (w 0xdc07480e70c86 0x2bcc0a3814508f6 0x2e941c080b8832b 0x65407c81b3151e))) (q (q (w 0x26044c6851b0bca 0x10c00489371172 0x6e44338073013e 0x1d744fb81bb175a) (w 0x1d8c56e87610dfa 0x206415583310756 0x2e645228589037a 0x10246ce81dc8173)) (q (w 0x1ed400985eb04c2 0x1b9c372834d069e 0x42407e81071206 0x24dc45c8981032a) (w 0x1a3419880430b12 0x18c23d80ba81fb 0x41c204c6e70eea 0x5240a380eb01ce)))) (q (q (q (w 0x260407e82270bce 0x10c2c489371172 0x1e420440fd8662 0x87c0a1828f01ce) (w 0xe2c0cd4107844e 0x10e431481410e2a 0x18c23d86430176 0x41c2f587b30e36)) (q (w 0x3f428a851909e6 0x29ac2dd80b90d1a 0x10c49b88b91302 0x2eb40dc886700e6) (w 0x1c143ae89eb0376 0x2b743b086fd0ebe 0xcc41d587630dee 0x16240de88190556))) (q (q (w 0x187c1384063948a 0xaac1c7823f00c2 0x109c3bf84668173 0x245358b6f0a66) (w 0x2ee5cc8a45013e 0x1b9c14780250285 0x65c06880b3016e 0x3a41c583030336)) (q (w 0x1c143ae89eb0dd2 0xeac3b086fd0ebe 0x13d40ca40b38556 0x1dd4075851509b2) (w 0x167433685630166 0x234423d80bb0d46 0x24dc45c89810c86 0x2eb402182831272)))))) (q (q (q (q (q (w 0x2b743b086fd0376 0x1cc4c380b90ec6 0xaac1d5875f1732 0x6e443381bd1032) (w 0x291a059c589148a 0x2cc05bc61b0846 0x17742ed898d130e 0xcc40318a7d0bb2)) (q (w 0x6f41238bb30b12 0x18e5cc8283148a 0x14445b786991319 0x186c5238a590b3a) (w 0x11a41f38427130e 0x27c49c8a6b08d6 0x261a059cb99148a 0x2ecc0318641016e))) (q (q (w 0x2b745cc8283048e 0xaac19883ab0ec6 0x29142c481bd1032 0x2de05b864080c7) (w 0xcc41d5876315ba 0x175c0de88190556 0x29142c4898700c6 0x11ac2078ab48173)) (q (w 0x2e45d9848d0db6 0x1cc04f80090b76 0x2e60318b99148a 0x1cbc5d98c350165) (w 0x2d044c680b38bde 0x18c2eb80b914fa 0x1d843b189e515ba 0x2eb403983310756)))) (q (q (q (w 0x6f440c82ab0376 0x2ca031ca450b12 0x162405b40b38bae 0x12342fc8a72816f) (w 0x261c05b8bb30173 0x2b745a0898d0166 0xeac3b0876313ca 0x2e64039809f0012)) (q (w 0x206415581bb175a 0x175c5228589037a 0x2de207877e8167 0x1b4c34082810025) (w 0xf6c2c385ff0da2 0x119c2138059009a 0x2ec2ce86a709d2 0x2e64522809f14d6))) (q (q (w 0x1b0a05dc009016e 0x19b454083930c36 0x27f45bd87cb131e 0x62c243859b0c8a) (w 0x2ecc16780bb08de 0x24e453589870172 0x6f45cc809f0012 0x175c52281b910ce)) (q (w 0x1d9c57f898e8173 0x191435387d30cfe 0x24e4237818b0b36 0x1a9c274859c8177) (w 0x11a421383db16de 0x17bc2fa8bb30176 0x2cc1a3898d0172 0xa0c49c8a6b0bae))))) (q (q (q (q (w 0x219c5cc8073013e 0xaac0dd8bad0372 0x29142c481bd1032 0x35f45b740b380c6) (w 0x29ac35580b98b36 0x1cc04f85891272 0x2cc0318b99148a 0x39c01b85e88177)) (q (w 0x5140a38195078a 0x2d5c58e834915e6 0x24dc45c89810b76 0x146c04f80430b12) (w 0x184411f8d7e81d7 0x39c01b8b390c2a 0x2c740a2814701d2 0x2ecc36d8b57083a))) (q (q (w 0x29f42ec85e1130e 0x10c00488b901d6 0x219c5cc8073013e 0x1edc28d80b30372) (w 0x1d8c56e86fd0eba 0xeac3b089e51682 0xd1c0de88190556 0x2eb42c480bb131a)) (q (w 0xbb201bca450376 0x1abc36a8329060e 0x2c745238903151e 0x186467380f90212) (w 0x17942f188d1032a 0xdc24685991766 0x2b745a086970cda 0x1d843b189e50dfa)))) (q (q (q (w 0x263428d83470756 0x2eb415580630176 0x6f40dd88671032 0x24dc45c89810372) (w 0x4400482830b12 0x2914039809f0086 0x10343bf40379732 0x2ecc61d853a80c7)) (q (w 0x110430d877f0b3a 0x18541e783d5087e 0xa8c11d89870862 0x1d243db831d03e2) (w 0x11a420e8bcb0eba 0x2bdc534833701f2 0x2e645d5846b0066 0x2eb452e803714b6))) (q (q (w 0x29140dc88670376 0x1e0452340738b12 0x1d3c3ae407380e6 0xe046b683a703e2) (w 0x6e4433847d066e 0x6cc0aa81bb175a 0x29742c48a5b00e6 0x2ce52280371756)) (q (w 0xd405dc3770545 0x3ae0d9846b151e 0x2e941c089f9074d 0x3ac0c680dd10ce) (w 0x6e45cc80b31206 0x162452d80730366 0x291401b8bab14ba 0x41e1e7843081fb)))))))) (q (q (q (q (q (q (q (w 0x8ec151820d0efe 0x3f43ae89f706d6 0x2e940c683810016 0x554059890301d6) (w 0x6e443380730366 0x2e645d5846b08d2 0x1624522803714b6 0x34ac5d9407394ba)) (q (w 0x1b3c4c68c5f0a36 0x10342ce86ab0b0e 0x1f9453e80b707a2 0x365c0f88323041a) (w 0x109c02c81b30546 0xf74039800900ae 0x297452d846908d6 0x6e45cc80371756))) (q (q (w 0x29140dd8bad0b12 0xd1c28d854080e7 0x3ae33b898a8167 0x29f4059898d0d46) (w 0x240c101820d0c0a 0xdc5d581f11b46 0x166c24381bb175a 0xae453589390316)) (q (w 0x2e64039848d1766 0x29142c481bd1032 0x62c07586ac81fb 0x8c42cd8a6b1272) (w 0xa8c13982d30466 0xa84039848d037a 0x296c5cc8bab01fa 0x29742c48a45006e)))) (q (q (q (w 0x1b54359839881d7 0x19b430c8ce7148e 0x2d0434b86430bc6 0x1d843b189e515ba) (w 0x26341a3851b0756 0xb4c0f2821901d6 0x3f415182a104e6 0x12342cc8bb30572)) (q (w 0x20645d6807308de 0x296c0dc81bd0376 0x22e449b80371756 0x297452285891302) (w 0x18457a40379732 0x39c0cb405f80be 0x22c403407382be 0x1f440a40eb8102))) (q (q (w 0x134a075c0eb110e 0x149453340fd955a 0x57e23c86448283 0x218a0cac08b15a9) (w 0x66e48c888702b2 0x249c44a815910e1 0x87e59b871c8433 0x267c009800d0eed)) (q (w 0x340ea829c844f 0x340e981ef0026 0x34453423f8026 0x8fa123c9210026) (w 0x13c621423f83de 0x91a181c29f053a 0x5c11f4247802e 0xd2626e84c6847f))))) (q (q (q (q (w 0x4c3b843778aaa 0x115a1c7c88f001a 0x5c1c743c58ef2 0xeb45a3438f911e) (w 0x2bb21d6c3930ad2 0x10263288655088e 0x108e04e80a303c1 0xa8412980a303a9)) (q (w 0xfda21cc2bf053a 0x8b414e446798d2 0x1374261447b8462 0x136628684c288fb) (w 0x13ce118822d0535 0xd7a27ac20b0545 0x83405745158a4a 0x155620f817a8a83))) (q (q (w 0x1a8a2f3c5630b39 0x181a2f4cbfd1b12 0x2e4432a461f9b12 0x24b435789288c53) (w 0x1ba43d585a08d5b 0x1b4e20f84528da3 0x1bde5ad803519ad 0xcba38dc1311519)) (q (w 0x12c41ed472f8416 0x1e061b9832e8e9f 0x1ece1e783d10b0d 0x4d23e5c61b1125) (w 0xa82468c50b17e2 0x29766c789f9841e 0x29a624a849b07b5 0x29ae01580310541)))) (q (q (q (w 0x29ce16182bf071d 0x1a9435384171841 0xf4461086aa94fb 0x2a3e53e868709ca) (w 0x1dc257fc293064d 0x97258ec093012a 0x78c23d82a100a2 0x190223dc231045a)) (q (w 0x2ce61568b378bb2 0x2d2616382c9071d 0xf441e48b9118f1 0x2e962e385089703) (w 0x16725d5c5fb1985 0x1abc44b4bc19722 0x310e20f888a986b 0xf6a661c41f0a95))) (q (q (w 0x29c6a4449d893a 0xa84193832d0142 0x34ae2cd86a699cf 0x131c62b800b07f1) (w 0x312630d8c489adb 0x8dc6bec4170c11 0x76c16d4d7f8d42 0x1b9439287430402)) (q (w 0xd9c1b5802301a2 0x27ac4fb828b051a 0x76e12283a50eba 0x27dc146804506d5) (w 0x76c3ae8d9d93d6 0x36720edc245074a 0x9143094d9d848a 0x123c04d84689b47)))))) (q (q (q (q (q (w 0xe740f4839e9b4b 0x1dfc21f88be873b 0x146c41b439f87f6 0xd469d4da79256) (w 0x36b620a86089b53 0xbb26d7c5530a11 0xc2c3308db181c2 0x36ce19282a28cc3)) (q (w 0x1054302864d053d 0xf441ea84a09b6b 0x2ddc6dcc59d1b6f 0x60c0e94dbb8a72) (w 0x107c4dc4dbd82fe 0x370618583269b7f 0x15826e1ca8d1471 0x2fea6e2c5730852))) (q (q (w 0xa726e3c509081e 0x364176405180a2 0x16726e4c32d064e 0x2846b14dcb88de) (w 0x14602882a09ac7 0xdbe6e4836f064d 0x3736119822f0541 0x28740c0817d1b85)) (q (w 0x36d42354dcf8262 0xf3c6cf4db5816e 0xf3c21889d09b3f 0x374e2fd84089ba3) (w 0x3756284840f0d55 0x2b3256cc12715b1 0x19b41894dd7813a 0xda436280e505aa)))) (q (q (q (w 0x1c145268a81032e 0xefc2d34dd98712 0xde27880368b4f 0x33a2325c27d0c95) (w 0x140c5b54ce9877a 0xdde06f837696d7 0x308231dc5b70c75 0x26c44f4c218b6a)) (q (w 0x36560988d94913f 0x333a65ac3bb1969 0x26458e4ccf877a 0x30962c68c24963b) (w 0x1cba184c0170611 0x162c5ea472f8266 0x1ff62c587fc97ab 0x30f2628c58d18a1))) (q (q (w 0x162c2974c3d8b26 0x30a62098c288a5f 0x322a50bc58d142d 0x16446574c8b87a6) (w 0x366650e8d98995f 0x1e126eac5291ba9 0xf644fe4785876a 0x31fe0058c7e93fb)) (q (w 0x2e0a3eac5b10fa9 0x246b14b838012 0x35ee1de8d7a9ac7 0x374a53ecad714f9) (w 0xf3c3f84dd383c6 0x20062c988008fe3 0x34e2313c5af0c4d 0x16b43fa4d39802a))))) (q (q (q (q (w 0x14560a885148feb 0x3172184c1ef0611 0x1ac463145298a52 0x2f162c58bc498c7) (w 0xeb26a6c0a91a99 0x2cbc6da43ad8572 0x376e1c089dc9b6b 0x2326eec2770c71)) (q (w 0x10c2046c6df0dea 0x91a2acc0570ab2 0xac62942479242 0x1bd61058c7c8dbf) (w 0x61e004800b030d 0x328a629c2c50c51 0x246184ddf8726 0x378630e8a529863))) (q (q (w 0xd46f1c5cb1a59 0x379e13b825c9bcb 0x1446f34de980b2 0x1ad44454de7853a) (w 0x37b605b84649bd7 0x170a6f7c3cf15d9 0x2c10a4df187c6 0x16dc328421585da)) (q (w 0xf8c4d84df38b6a 0xfe42864df592da 0x37e6015832c9bef 0x2d1a6f7cdef0c0d) (w 0x83453e4dfb9502 0x37fe6e8877e9bfb 0x16436d4d4d9a9a 0x37f66fe832c9c03)))) (q (q (q (w 0x31a62e88c690c11 0x380e4d885d91389 0x11b44e88a1d0efd 0x16724e8c05900aa) (w 0xf441ea84dd0942 0x37ae6f588969c0b 0x174a2f5cc670bd5 0x82c0e94c6787ba)) (q (w 0x4b46af4e079b36 0x2843b84e09824e 0x29c5834e0b814e 0x1a9418583289c1b) (w 0x26b42ec89c09c1f 0x384e00b8d5e9c23 0x3400980170f49 0x119c2ea4e159346))) (q (q (w 0x31c60938c7088cf 0x2a47038e09152a 0x36545494e099ac2 0xb4a70bc00f1472) (w 0x19345af4e19837a 0x185a70dc5d108ce 0x19f43354e1d883e 0x38862468d249c3f)) (q (w 0x142a711c66d0cd5 0x10640204e2589be 0xa84344846a8083 0x11942ab8b3a8833) (w 0x38a609283289c4f 0x89a715c57f16cd 0xa02716c99f002e 0xe7a035c63500d6))))))) (q (q (q (q (q (q (w 0x38b2140c59d0a16 0x5c0ec46358d6e 0x38be2d9800d0026 0xc22718c20d18d1) (w 0x5c0e94e3385be 0x38de26f86869c6b 0x38e6412847912d1 0x38ee43a85691319)) (q (w 0x38f643985691315 0x1d62132c2650495 0x13a465047598e32 0x181420a8cb69c7f) (w 0x2c6c1dc8464996f 0x1a52720c59b1637 0x1cb43ba4e438bb2 0x39c074805e8e5b))) (q (q (w 0x2fc202fc199032e 0xb9c44b40e78972 0x2d1c5828b5081d3 0x1f2e3e58894960b) (w 0xca2722c0330659 0x14d617385350062 0x81c723ce330651 0x169c2ea4e498062)) (q (w 0x3936128829c9c97 0x143c549840d16b9 0xb46fc4b5d8a16 0x105420986aa9bf3) (w 0xb9c16f86869c9f 0x394631986528d0f 0x201a729c1251059 0x37bc2044e55855e)))) (q (q (q (w 0x395e09583289bdf 0x1aaa72cc20d064d 0x356a72dc6a519c6 0x16470d4e5d8262) (w 0x2a455982a1161a 0x169c63f820d08ce 0xd341a78e2e9c37 0x39862ab84649cbf)) (q (w 0x186c4244e6387ce 0x1864327884b1ccb 0xea43af8a810d8e 0x26440183930556) (w 0x11942348833081e 0x20ac2b1855716be 0x21142b883db0aee 0x15d442885731076))) (q (q (w 0x399e41f8591105a 0x1546284855108c9 0x2d9c1f289c71099 0x15c42b983db1cce) (w 0x290a733c83b108a 0x1adc41b4e698572 0xea43ae89f71a66 0x358a735c3930556)) (q (w 0x10fc2ac8431143a 0x39ac41980a916be 0x200c0dc882b109a 0x16344168bad037a) (w 0x15664248e671082 0x148c23581b10a19 0x2964736c3e51cd7 0x1634416855910a2))))) (q (q (q (q (w 0x21147338841175a 0x2e522acc5991076 0x10622acc5591aea 0x340ea44198152) (w 0x1cd41474bad802e 0x35d60ac88668e6b 0x31ea733c1a9142e 0x1abc1134e6f8bde)) (q (w 0x5b46ba4227802e 0x39c620f87d89aeb 0x89a739c6af0eed 0x267a113c5b70c62) (w 0x2dd45f846318d5e 0x2044b44b75801e 0x44c080883e9ceb 0x23e4122890a9cef))) (q (q (w 0x240078da89cf3 0x39ee12e829e9b53 0x39f60b1816d10a5 0x39fe2c5858d110d) (w 0x246a740c15b10b9 0x3a0e41b88810206 0x39dc41a81031201 0xa345068a169d0b)) (q (w 0x3a26009801a9d0f 0x4c00b800d0ee5 0x1f44124e8b9326 0x3a3e03e8e869d1b) (w 0x1c72748c16310e5 0x124432a4d779aee 0x102c20989c69d27 0xf8c045845a9d2b)))) (q (q (q (w 0x3a66089831c9d2f 0x2ce274dc1591949 0x28823e7c2ad0f9e 0xab41d444e589ca) (w 0x3a7e19b83a69d3b 0xb6c33987450fad 0x16d435142f785ee 0x107c4d447458b72)) (q (w 0x3a8622c845707c6 0x286448581fb1351 0x28944dc4ea3851e 0x28f651e8a249d4b) (w 0x381a753c33917f1 0x366a56ccdd715b2 0x25c6864ea980a2 0x3ab61f184589d57))) (q (q (w 0x129a5b8c1e916e1 0x292c2a54eaf88f2 0x5b403e81a89497 0x3a3e1228e8e9d63) (w 0x13ba759c07d1111 0xe3446a44ef8ce2 0x9d613a825c91ab 0xbec3398cad0fad)) (q (w 0x1b0c33886d09d6b 0x3ade2f187748da3 0xa2c14680230401 0x7fe01281fe9d73) (w 0x1c8637087211d71 0x32ca75cc09515bd 0x2445664cb380de 0x3aee5968612959b)))))) (q (q (q (q (q (w 0x2c3275ec0a1053d 0x82c1504ebf814e 0x3b0e2158ce89d83 0x1b62762c42b08d1) (w 0x17bc3524ec782d2 0x181424986529d93 0x1a943538b6f0a66 0x3b2e29b86a68d4b)) (q (w 0x2bee3638afb0751 0x3b3651882770811 0x3aee30d8ebb0dad 0x205c767c49f0ca5) (w 0x1fbe3f7871c9da3 0x3b4e16182bf116d 0x108276ac38311d1 0x5b476a8beb062e))) (q (q (w 0x240435a896f148a 0x246c4bd88890706 0x3b5e0dc8ba69dab 0x20fa76cc2b902bd) (w 0x27ba76dc3370376 0x19ca76ec0a91732 0x4fc24686190a8a 0x25e436286c709ae)) (q (w 0x2ec42b481970fae 0x6e408288650dce 0x7c418e81bb107e 0x92416b82d90546) (w 0x3b5c58983690476 0x22d449989ef1732 0x1d744fb874912de 0xe9c3af8a810e0a)))) (q (q (q (w 0x18342a5413f8706 0x6e44324edf8d8e 0x3b7409f4ee18ad2 0xe0c48083a70eba) (w 0x25dc35a89011db6 0x4fe4bd8ed51236 0x33ca76ac26f1721 0x33ce0d4836b00de)) (q (w 0x1fc276ec06f0541 0x1bc46794ee38902 0x43c36c4ee58916 0x3ba635a8a449dcf) (w 0x3bae4eb89f719e5 0x4fe09f86af12fd 0x2fba776c02d1a59 0x1672777c42106c6))) (q (q (w 0x3dc74f4ef18316 0x20fc19b8e851dde 0x1bc14f4eef9202 0x4fe09f897a9de7) (w 0x18a277ac6af12f5 0x1ac45224ef78bf2 0x1c4e3898c3c9df3 0x3bbc15581c5102d)) (q (w 0x23944bf8889184e 0x2912777c13f1236 0x3bbe7778efb9aba 0x17042e284030bd9) (w 0x17163988a248807 0x194c56d844907b5 0xaac0de88168bdb 0x188c2d08da29dfb))))) (q (q (q (q (w 0x1b6437286e10f52 0x36741b3838505b2 0x7e40f989f70f6e 0xe0c51285c50eba) (w 0x3b6c2e24d9d848a 0x7ec76d8d9c8b8b 0x25dc1228efd0b8a 0x22d44b889331dde)) (q (w 0x25fc09f88e51202 0x594763413f9236 0x25e26cec6e10b8b 0x2db630c861b16da) (w 0x2e2a763c10b1dcd 0x8f412181f903e6 0x87e122821e83f3 0x2c6209fcef5027d))) (q (q (w 0x20c37242438cfe 0x3a144444edb810e 0x138e27185ec9dcf 0xa322f6c48d0ca9) (w 0x3b7c1b54a0d941a 0x1d7c4fb8a491502 0x107c6124eef8eba 0x5b477289770f3e)) (q (w 0x18cc6424eff9236 0x1272642c6530caa 0x19aa24bcc85092e 0xd9a24ec32516d6) (w 0x3446584f01848a 0x2ed2658c36b06ce 0x29ac6a44f0381f2 0x8346ad832700a2)))) (q (q (q (w 0x29f41858a8e9e0b 0x2ed450983689e0f 0xea43ae89d713ee 0x14468e4f0982da) (w 0x3c2e1bd86d49a3b 0x32c260bc237182d 0x76c3ae834513ee 0x2772786c2450752)) (q (w 0x28143224f0f855a 0x5b46794a058bb2 0x33cc0dd888899e7 0x25ec48d86b512de) (w 0x29341d38347107e 0x2fa4152875d0e22 0xe0c61389ef1416 0x33ce4be891b12fe))) (q (q (w 0xe9c15283311e09 0xcba788c383191e 0x6ec5224f138cca 0x12346668cca9e2b) (w 0x24d44b986b51732 0x3c5e679897b1997 0xa7c56e82a5166d 0x2c4c1d3823b0ec6)) (q (w 0x2a441f8ed7068e 0xe0c5228b991e2a 0x25e430d8d5d1236 0x25fc4ba89771e2e) (w 0x3c5e4728cf312fa 0x3b5c55983471b15 0x2e6478a80a9107e 0x357409f891b148a)))))))))) (q (q (q (w 0x25fc4728cf31e2e 0x13bc2e04cf392fa 0x1b0c6588245050a 0x194c32a86190bae) (w 0xe9c4bc8817093e 0xaac15482a70f5e 0x1fa437882a5055a 0x1c7461387fb0eba)) (q (w 0x22d44b8897513de 0x246c1c1813f062a 0x3b5c44444ef92fa 0x246c35a896f02da) (w 0xa941558ed08b83 0x24cc30c86231e1a 0x4fc18a88b512e2 0x368a6c5c91b0706))) (q (w 0xa9c59687e90da2 0x340c3a989f70552 0x1704122838306d6 0x3c3c4bc86d19b16) (w 0xe0c45a897112ee 0x13bc2dd897d1236 0x277c97f19e6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(20,569517707961641409315949715604),(27,14630510679),(32,1049431082355728518),(40,96768768655499),(47,3166841946425577600608726120151796729356886022),(49,1035947225669755014),(53,41875550150666088433361839619449159818),(57,85837127803408787347546131),(70,1582191371073917348503010435743750),(89,4464621029226292051993),(91,1049465171377447046),(92,75264044963703209294151819),(93,842269348727054478),(106,534854176828931903333271257224),(115,1094495120471548039),(116,842273747646005278),(117,927828394320977935),(120,133604085973038),(123,2629726),(126,113261375897646),(131,119860392173706),(159,117660227911766),(160,1121515618052587615),(165,837771247530205330),(175,13577312602188029493265),(185,707150362641645626),(189,37782916783065480691146781),(195,837756402579759239),(196,981886983952629915),(197,1026937277300465858),(202,423381798836494358),(205,7600896314770914394139),(228,80273610948643),(233,873790146729820294),(234,873792345753075846),(235,873796743799586950),(236,124804368777350),(237,17780493412829043520404109742081171490),(238,14905419600110310195234),(239,873791246241448070),(240,873797843311214726),(247,107214464712872),(252,2028404386284037923464322595741730),(255,10847144907794660253719),(256,10847144912192706764806),(265,69823804979453883109982342),(266,599232499111751435999570624679),(267,1035927981128999046),(268,8855274911783164182555),(271,3948026603128125538351),(275,1139543212782157992),(276,127243279689435022388150280),(282,109413823348873),(287,8412526042313250930856),(289,626472924550663518751311913154),(291,837768498281513018),(293,2028384577127457100133599765872650),(294,2150183021712667094620374800023562),(295,10994736881380184383498),(300,102266259734699),(301,95669055742090),(302,102266125508746),(303,102266259726474),(306,2028392006581302911773276692037642),(311,1121529914053157077),(312,126034501461787381667807244),(314,102266058154122),(319,8744666513181148037259),(320,38219726978963500661728810022156288134),(349,2271877479334687806636249575604240),(359,131953275027600),(360,136903694680169),(365,1378131176279400466),(366,1378133375302656018),(373,837771247731761298),(374,1089973376486105234),(379,4427745545029807398930),(383,13873392761837774635061),(385,7158129430352400441490),(388,1026919683100868776),(420,1089992620489990290),(426,1121523315305160857),(429,136351858475160),(430,175925618925585),(438,11584965138294637936671),(439,8929075413172348158118),(443,133055739748507),(450,11585118260682304167978),(451,1035943925054292115),(455,810742502202261534),(462,138551150198940),(463,4665501444231601647912746288169094),(470,37783101309053011734274065),(482,13614120508748389236750),(483,14794739153262386675778),(495,9187573055923462799573),(507,963883583378350214),(508,1035941177416278150),(509,69521130771167260737863874),(510,1035945575865442438),(513,891425031574052344718489354278),(514,1562881575808245820),(516,1135039612819210412),(520,109412682498185),(524,74961997935707891241967775),(528,51679127093270),(529,7158151948349799022735),(534,119860593524939),(535,113263389532298),(536,119860459298954),(540,72844938756707060769087634),(563,8523413693231168536710),(573,102266997956777),(574,995415378779332754),(575,247613398288011824690650169360),(578,8412670175645416308881),(581,3547423),(587,616566985757421325704538464401),(590,604188189753717388217914024087),(594,2028466291749516060052333485178886),(595,4612194984015461744688),(596,1522263958689046546),(597,1522266157712302098),(608,1089990970954121427),(609,981902380739747986),(610,1089988771796639890),(611,1089990970819895442),(617,11677712430),(620,65894427117316265315844242),(625,72846193342493847952310448),(626,1135043461982658745),(631,76171477315274567622312022),(633,833262149740863630),(634,824254950485901447),(650,977399329055998120),(656,9187505488733838868674),(660,9187568539678377894089),(663,104576695564619044209549341),(664,9187505488733100589209),(666,1094477526137757831),(668,76171514204269013838307544),(672,571990564581816351695794421894),(674,8892393607397393498168),(680,66801232180508277658476742),(682,309517654766501283884396142621),(684,121506236194840),(705,9335079443521531822237),(706,1139547609419415733),(720,23757373539),(721,2089261520731074994070952180129809),(722,1117027414004367540),(723,1982691),(736,1094492369678155803),(738,117570471193471488694116358),(755,14497218653),(756,616567892894588977933123772566),(757,2434149150677748454006948261855266),(758,132506722099376),(768,1117024664621465800),(769,1117024664621465768),(770,1080992019110232232),(771,1117020816129196200),(772,1117024664621220008),(783,9150634525731381903510),(787,2535581007851665260734022372622370),(788,8892375604000108069040),(789,13429734148749316948012),(790,2515288693821595256373964144181282),(792,2072805),(794,102816418201768),(795,138554573168812),(796,131957301805228),(797,138554371711148),(805,15906513073),(814,134702658117778),(816,134704335896755),(825,1675405039931916340),(829,1085489020191482032),(835,9298262511619103187123),(836,136355079839911),(837,1135043461982617780),(840,111225640025567413313937456),(841,212951077261754086999415930886),(850,5050924177383547087601424062087336),(854,12483264570),(868,11326598117525976858630),(872,22199243648072124181133156758119205873875920740386),(873,100949253964441708053258310),(875,3473502),(876,14351864145614343323654),(877,8486466158039661658246),(878,14499438098204019736582),(879,118211594018951),(880,14315123789751604543522),(881,247605539200151558541587791890),(882,14942159955973048975366),(883,15089733908562725388294),(884,15089887040847405711394),(885,3449143),(886,3023169),(887,750253929316245109633720696846),(888,3547451),(889,309517654286876930768894509116),(890,73146875099735434166681735),(891,73148055835466941607329927),(894,3449113),(895,3514649),(896,3547417),(898,3416349),(899,3547421),(900,3023135),(904,3514655),(905,423381797762711569),(906,14499591230488700059682),(907,972895730300870791),(908,14794739135668052885538),(909,7932924197847889428614),(910,3539038),(911,1139547611231617208),(912,411078048925814595148352666896638757109794),(915,3187043),(916,28412671598735401207119889),(917,623997044361353740367232049351),(918,11031603362225638146114),(919,968374537145409671),(920,1445681871819456550),(921,18136064235225958058344462),(922,1616818657659502606),(923,963865988372881454),(924,62871780463815627174445190),(925,3547439),(926,972895730972352647),(927,30225137972940911122120722),(930,16711983320),(931,3285357),(932,3383607),(933,1094492920239800467),(934,3547447),(935,68916704768357243050016915),(936,136349642858551),(939,1711498158918041660),(940,11695686131284848214050),(941,80273610948675),(947,3547457),(948,14942313105852063088706),(949,2028448957264014187361744988487686),(950,80273610948709),(951,1026940025743884441),(952,711649014735487006),(953,1035908187906162790),(954,15052993570294320398402),(955,133050705985670),(956,3023183),(958,3481935),(959,1035945575462789254),(960,842273747109200022),(961,113647919311233919278841905),(962,30226318708694410943070226),(965,1080944184179867760),(966,2810177),(968,3449175),(969,3514711),(971,13356005721448725102666),(972,2842911),(974,3514715),(977,702641815480746012),(978,1116972981198831736),(979,80273610948714),(982,34155991790795352554471462),(983,3449191),(984,3481959),(985,1135028616763613340),(987,3383659),(988,3416427),(990,264948790558054204299589271594),(993,113812541005919),(994,125903880405126),(995,1884387),(997,1080950780377014302),(999,4464621031976144928815),(1000,1288077325875011610),(1002,36272091504896278249619508),(1004,3394610777814538117142),(1006,37783396497499936804012088),(1007,309521583996834513706558095408),(1008,66800715536541482602315915),(1010,64685206127272410331078795),(1011,396364600662482975),(1013,1094475876803010707),(1014,122408203798455938494070850),(1015,423371354281426970),(1016,69521315265630145689002178),(1018,2454431560583041301546289728946210),(1019,10551947485560401289245),(1020,1855551773738893372),(1021,3440734),(1022,100949254004974105169363023),(1023,626472622171585122908373622984),(1024,4169319985712931749905),(1029,175925820325917),(1030,623997044324460250020454170818),(1048,684627416971264024),(1067,8523377664984039940300),(1085,4464521925842750906393),(1102,29058629688),(1103,932325396946477102),(1105,819735405792378934),(1107,837749804301860922),(1110,623996742093014362358575358152),(1111,623996742093014362358575366344),(1113,927821796849270862),(1115,963869287847886934),(1117,981864992377716826),(1119,981899081869263046),(1120,1914091971287842864),(1122,1135039612819472588),(1124,76171514199764864455123152),(1126,1040449725516931207),(1128,65289927304997658451706002),(1130,15089999657227509891106),(1132,1135006073687965820),(1136,9187505488733436240066),(1140,6308724792),(1184,517282369375258677201055587897399556145186),(1251,1094495120471548102),(1252,95667176218673),(1253,196819561537603),(1254,196819561537571),(1255,1026942225639678146),(1256,569514986734718517448069439622),(1257,2842718),(1258,3383655),(1259,3383583),(1260,2629919),(1261,1445707159513022486),(1262,6308724784),(1263,19260735536),(1264,932357836364963985),(1265,19260702768),(1266,3449209),(1267,3088705),(1268,175929444204561),(1269,3383599),(1270,13872496542763753201752),(1271,3383390),(1272,571996609764109550677930729494),(1273,4464634545523806421080),(1274,36573843430029008950460454),(1275,3383611),(1276,1040428282691043463),(1277,74962256293719262832951494),(1278,9335174029561080512725),(1279,1026940026280878283),(1280,68916778559838786648817806),(1281,96218408665131),(1282,4464621029226762076208),(1283,1661854653933240358),(1284,175929444204591),(1285,3506270),(1286,1292559484488859662),(1287,1080949679992578107),(1288,11806898077660827050040),(1289,101167351095319),(1290,932341891634348191),(1291,1288079525166702606),(1292,11142315338119512449038),(1293,113812742217870),(1294,968374535870169230),(1295,1396182408629731366),(1296,1135043461982617785),(1297,936862535705477259),(1298,1441220604195176496),(1299,13423198254),(1300,14020088512500382261301),(1301,132506722082992),(1302,309521583996834513706021339174),(1303,2629947),(1304,1121528814205984944),(1305,132506990739663),(1306,1044962122311065775),(1307,3468258128225397555214),(1308,963850593868234838),(1309,55011991514685236757053486),(1310,37782916774041237999517744),(1311,15201202603551999328281),(1312,3514703),(1313,4612194984015260155933),(1314,119861130018911),(1315,1135026967227105375),(1316,3383643),(1317,232760536037143348928926007322),(1318,3416379),(1319,1292566082363932698),(1320,1134987379708313724),(1321,2028448957264014187371642338213922),(1322,8412710713539755106498),(1323,1040449725382910154),(1324,1139536064882999490),(1325,8043496567099238236206),(1326,1040455770549117063),(1327,3481903),(1328,252227970566242318),(1329,2535581007247497444784843050573838),(1330,1135024764445753439),(1331,117661569892447),(1332,1026937277300359313),(1333,96768768532615),(1334,544999332492312632),(1335,247725470517501974),(1336,9150269640692338049046),(1337,8892141388779454971934),(1338,3383639),(1339,3088727),(1340,28411823044005510452002830),(1341,423364756406321166),(1342,9187577558973266985127),(1343,1040432131183337622),(1344,3416445),(1345,1121530462063755417),(1346,9187573042176412975271),(1347,932341891634380959),(1348,14315123807345938333762),(1349,986407080079573139),(1350,7932924192900087103622),(1351,5111783787408652626005323712725159),(1352,788217356300238987),(1353,14430003350),(1354,932341340804694166),(1355,270241818715758606),(1356,3383631),(1357,3416411),(1358,36572035410387666129330190),(1359,9335174030109896622264),(1360,1950075682826665998),(1361,1135022013384884302),(1362,125908443971679),(1363,2744607),(1364,1139543210836205744),(1365,1044962122311327951),(1366,927837191353917486),(1367,1044962120432017583),(1368,117660831694943),(1369,1040432130981970062),(1370,69521130771167260804972683),(1371,138548934582331),(1372,68725785362461),(1373,1035930179346415677),(1374,133053390487613),(1375,13577366650333038239821),(1376,15503745190),(1377,1085481321395232934),(1378,1117012564959494239),(1379,13208413754460270542886),(1380,1117005967889727583),(1381,3468240113826888073230),(1382,842269899086766219),(1383,932347939015483531),(1384,74962293209726508034556072),(1385,8486340030308973068315),(1386,51679127060494),(1387,16711983288),(1388,58639802162356030908260511),(1389,132505715417264),(1390,3481969),(1391,1040445877024571527),(1392,94905289007684416478355482),(1393,252227420206276622),(1394,833263249520951440),(1395,25568968760),(1396,3800281511003024400398),(1397,1855549573910167608),(1398,138554371571884),(1399,1445688469694595098),(1400,270248416993755162),(1401,3122240455364105195389349438561857214248787978),(1402,2028404384168011861222355525255174),(1403,8043744287073070301279),(1404,6862832853051513225232),(1405,114859759865078813505060924),(1406,11142315338119445266446),(1407,6789226075725338370219),(1408,270242369075757070),(1409,4612167936026263822350),(1410,37783101309053563100954672),(1411,936862532081139847),(1412,69521315265629591570571398),(1413,21476286524),(1414,837765749099577482),(1415,1445688469694529562),(1416,270248416993689626),(1417,562982392772771866),(1418,9150422825756194070571),(1419,4612194982365254606896),(1420,8892357580805304344770),(1421,8486479672687237652682),(1422,932325396946477086),(1423,309519165923766777377276010522),(1424,175929981067312),(1425,13872496541113814548536),(1426,8966158070098450620623),(1427,136352528539703),(1428,1117027414004408500),(1429,270246217567641622),(1430,3481963),(1431,96218677321870),(1432,13355929156954310008879),(1433,1103514963975757970),(1434,1085481323139809415),(1435,13577348635934797389872),(1436,13577348635934797389871),(1437,132505916866767),(1438,977398780709625990),(1439,131953073455153),(1440,13872496536164938219545),(1441,131951059410991),(1442,1396207697464320022),(1443,14020088508102268911676),(1444,8892141388778314014750),(1445,8412683686994054316182),(1446,118211393167510),(1447,8412683685344585539734),(1448,13577366650333239574576),(1449,69519986937908557633470598),(1450,1040449725315760270),(1451,114363102093451),(1452,8412710713540291920066),(1453,118211594215559),(1454,8412710711340798935190),(1455,936862535503962271),(1456,1085485721589465289),(1457,1080963428250878096),(1458,74962293209726508034818248),(1459,1026940026482163906),(1460,968389382498336903),(1461,119861331779735),(1462,64685169094131437810835542),(1463,1121521666105114818),(1464,136351858401432),(1465,8412683683694915371158),(1466,68916926151810173283926151),(1467,76171514204269013838266580),(1468,1026942225773822146),(1469,75264635363109006095352008),(1470,616566683083077915697698963595),(1471,1914089222441615402),(1472,1135039612752527561),(1473,532376785629993634439898587275),(1474,132505044336838),(1475,8486326530506415587462),(1476,125908712800351),(1477,16616688732438838669006218255830958086),(1478,1117012568180719711),(1479,8043708237934213775455),(1480,1085492868750647490),(1481,981897980679020598),(1482,981897978665754648),(1483,1094477526070509718),(1484,119861130412127),(1485,117661570195551),(1486,117661569466463),(1487,963883579619401744),(1488,963883581632667694),(1489,1080981572138434655),(1490,8597223194671640666322),(1491,8043744272225300602907),(1492,1089966774247940135),(1493,1121528812326559913),(1494,68915929865476964667949194),(1495,819750799894061102),(1496,114852565058373786857340957),(1497,1080983771698561119),(1498,1288079525166702614),(1499,1094495120471548054),(1500,270248416591085594),(1501,136905573990569),(1502,8154384215269987958920),(1503,1288077324264357913),(1504,8892357585203820658882),(1505,423388948615282714),(1506,481935743771099215),(1507,100615380738099),(1508,136903627784342),(1509,175930249510941),(1510,1080982672120594589),(1511,1121528813870252208),(1512,571997214079711165617330774162),(1513,113650834045464184061886489),(1514,104576031414278396255133725),(1515,9298244508218461757648),(1516,1364623676401860634),(1517,10551960980964509982742),(1518,1040449725517127830),(1519,62871780463815627778539664),(1520,9187564044322335940742),(1521,936862535235395729),(1522,1085494518957400233),(1523,1035925232752582790),(1524,3407966),(1525,423371354281492506),(1526,423370803921633306),(1527,423369154989801494),(1528,118761685926023),(1529,114363102478471),(1530,616559428347343398083389521968),(1531,132505044336775),(1532,6308692016),(1533,69521204589670402503540930),(1534,75264635363109006095343816),(1535,136903963369680),(1536,569518312424587249826945130696),(1537,8486331036855090659496),(1538,569518312424587249826945106114),(1539,563013731270230064),(1540,15906570445),(1541,153824247044126197521193770264095659122703),(1542,76473745672681269380055234),(1543,247605237042488138627654451218),(1544,13208413754460270772294),(1545,950360688727310483),(1546,1121523315976634537),(1547,1040455771153162409),(1548,70126220951341723301773506),(1549,1040455772629557383),(1550,1121530463808970968),(1551,7626953603620156553556564944281622),(1552,1080992019110232231),(1553,972895730301067423),(1554,12765561280205473407007),(1555,68725785452592),(1556,1089990971021205705),(1557,75264118741673954950840514),(1558,1121530461929537689),(1559,11437373169657520209951),(1560,981886983818403975),(1561,69521167687175055829696706),(1562,16979836958),(1563,145657470096019569166547312004427082432546),(1564,1040450275608510671),(1565,1121528814205984976),(1566,1288072926217846801),(1567,37782916774041237999403034),(1568,118761685827607),(1569,8043492043707663343646),(1570,10589516580176809099289),(1571,4612231017759880208409),(1572,4612194984016132948048),(1573,118761684885527),(1574,114857140314817161924935740),(1575,508963937866678320),(1576,12765709898993713274909),(1577,72846340947968885301567633),(1578,14020088509751939129436),(1579,8929206035155875692742),(1580,132505110683753),(1581,1121523315976626377),(1582,8929206035155875651785),(1583,132506990485703),(1584,132506990485680),(1585,9187523509179930837204),(1586,118207567044679),(1587,127558852329543),(1588,9150666051479267508390),(1589,1040450275608019079),(1590,68916704772860842610278535),(1591,27649310768),(1592,828762947421692051),(1593,5111781311225973656446397471883467),(1594,8929264583050610270409),(1595,127558852821063),(1596,1135039612752363721),(1597,8560329705972183711912),(1598,8929061901822569136274),(1599,8929264565456209174663),(1600,8523422700980246069390),(1601,136905574121529),(1602,616566985757421333402327842989),(1603,1040450275608289415),(1604,70126220951343373106135234),(1605,9298280542513911234761),(1606,175930249535544),(1607,175930249535536),(1608,1139547610493149365),(1609,76171514204266814009647305),(1610,842273746773524627),(1611,1121529912375042229),(1612,1139547610493419733),(1613,1121523315305275561),(1614,14295613486),(1615,136903627743435),(1616,5111783787408652626005325860470984),(1617,563013731270230072),(1618,10551960978765486702617),(1619,118211594469399),(1620,936862535503929483),(1621,8523364151436311453843),(1622,15089945614031377539106),(1623,1288077325875011598),(1624,6368924221690545855929420603539496),(1625,114363101437967),(1626,1026942225639629000),(1627,8855486620551492485288),(1628,1094493471136735379),(1629,1135039612819472587),(1630,8006855317922267128010),(1631,1094493471136465043),(1632,616567893005251421379734683830),(1633,104576031423286146071388186),(1634,10551947485560669921311),(1635,8043748804420351656137),(1636,981902930227093705),(1637,623996742166850879349228036182),(1638,1135040712935071945),(1639,1026942225236975816),(1640,544759813907237043329574289551),(1641,544759813722756087395885727894),(1642,1044962121035997319),(1643,73148055835491134084399250),(1644,1040450275608486035),(1645,74962256293719262833090758),(1646,100067437764751),(1647,1121530463137489065),(1648,8966090515553747280019),(1649,1135041812513890484),(1650,1117024664621359281),(1651,62569069330520607659778214),(1652,116009685147786),(1653,972895730904776839),(1654,118210788794518),(1655,1116992766971658265),(1656,14020088505352482938909),(1657,9298276023517429022766),(1658,4612172457768705810480),(1659,11843372707404541722672),(1660,936862535503962251),(1661,123615100291544634567647238),(1662,175930250043445),(1663,1711543788650594357),(1664,14315123789751940145186),(1665,562982392235900954),(1666,1026942224498704541),(1667,8412688189493700214941),(1668,175925820301337),(1669,819754099772031030),(1670,1085463728873414798),(1671,1085463729074946190),(1672,12214550582),(1673,932356186829086859),(1674,132505044336782),(1675,981904030141407378),(1676,8486322025257252274310),(1677,30226207893104935756464168),(1678,837766299459616934),(1679,12214829110),(1680,139099765039242),(1681,1044962122311000233),(1682,936862535235526815),(1683,8043712772873949134986),(1684,4464621029226359226415),(1685,136905573933240),(1686,1049465169229701254),(1687,1040428282691272873),(1688,614091105752709613889171071176),(1689,94905289007702009469853725),(1690,1288079523287638030),(1691,968388282986668167),(1692,68916852369334729495330955),(1693,7969961822627082592394),(1694,3800277003003874123790),(1695,986406526565638286),(1696,270248416456818714),(1697,2176963526166969524246),(1698,247724370334785558),(1699,73148055835488931839885447),(1700,873796744135131270),(1701,69520097636387947350704262),(1702,4665494015382181712954255909929094),(1703,837765749099683982),(1704,2176963519569899757590),(1705,8486470663288824971398),(1706,69521315270132641979064454),(1707,16616688737389691836617105506075492358),(1708,4612194984014522048529),(1709,1040432681274695830),(1710,14698594390),(1711,7158124910807975280774),(1712,113812541137055),(1713,7933036814229268979851),(1714,8043748777478558138458),(1715,175925820260381),(1716,968391031765778567),(1717,1040445877024710791),(1718,4908912642396202648349303235002568),(1719,1040455773166624934),(1720,599232499111764944048062873734),(1721,343046002986612181501834276447680315646151),(1722,981870484633411611),(1723,423364756406353958),(1724,125908511481958),(1725,8412692696942356586638),(1726,1117024664621359272),(1727,131957033476281),(1728,1044962121573064870),(1729,8486339975326613233703),(1730,15369633904),(1731,8892393611251523592342),(1732,128107534688406),(1734,599232499111764944048062873743),(1735,127008760782983),(1736,1441220604195102737),(1737,76171181910642216458387470),(1738,824246153117778006),(1739,963870386017198219),(1740,6752224487990373728342),(1741,7158165463547197513866),(1742,16616688732437931716369072554770653190),(1743,1135039611141693582),(1744,1121528813870399654),(1745,13355929156955920621615),(1746,113813010899089),(1747,9150422813659485626426),(1748,118761685573767),(1749,121510666264714),(1750,1117024664621293736),(1751,995415928669397190),(1752,1089987120784113843),(1753,6752314571529672384654),(1754,576949579437753854169768378502),(1755,1080981022584717456),(1756,8855428066060157960336),(1757,5111783787408652635012525115162768),(1758,8080547694432385982598),(1759,1134975281925840971),(1760,1103483076057931942),(1761,6752183951195412414550),(1762,986403780873633931),(1763,70428415467721786926940354),(1764,8929061902373466046630),(1765,14765719633),(1766,128104850071694),(1767,64986662710816038026526806),(1768,981898531710288010),(1769,1135044011469701289),(1770,1121514518809747640),(1771,842269899086880907),(1772,8458230325794783856397525666996250),(1773,51681006321693),(1774,131957301805227),(1775,563013731270197277),(1776,153825742750172195952898288667683769876514),(1777,1049448126799470726),(1778,128106460790951),(1779,1067455378080784550),(1780,130305752514731),(1781,10603937822),(1782,70428415458710739180142726),(1783,623996742093045888653330841768),(1784,13208337187767973437478),(1785,16175112368),(1786,9298194954321929101383),(1787,69521204589668203077222534),(1788,101167351849095),(1789,15385147569556775731260),(1790,75264635363083714307678358),(1791,569518312424582741825109966982),(1792,69521130766643865874161798),(1793,9298276032309361516649),(1794,8855410050012246818960),(1795,58639691477383589835980938),(1796,7637780809464249835658),(1797,7637740263321761865758),(1798,936862533691826311),(1799,9187523484988258820246),(1800,1117025763930808425),(1801,4624869764775942602002249773301894),(1802,1116991675178483832),(1803,7195054434899507363926),(1804,1080961228892078239),(1805,599235825318115469099886043295),(1806,13355924648408021327914),(1807,8966135550450710519986),(1808,1085481322938753183),(1809,1094498968359288949),(1810,1103500670391722134),(1811,8892317050607614156998),(1812,968375087236792473),(1813,8412710712440646025373),(1814,133052987965608),(1815,124806650757288),(1816,74962256293718160435437736),(1817,8412557571359201657000),(1818,564559297457987292910505246854),(1819,1135041812513841332),(1820,1089984369185923153),(1821,9150566931049000927325),(1822,1089990967061094493),(1823,41875732793879927379801613684080050376),(1824,1035947225669820618),(1825,13872496542763753201720),(1826,896317493198766215),(1827,68915671629080378624770198),(1828,68915671629080378624761991),(1829,133056410730662),(1830,842269899086995622),(1831,136903225057464),(1832,1085481873164337325),(1833,7932924197298468274200),(1834,5829819707764255350814),(1835,968375087236792467),(1836,1040432681274720431),(1837,9298280542513306992820),(1838,8523364137141049614495),(1839,1121521114201645228),(1840,995415928132460742),(1841,8523391177981945307337),(1842,684615870421245976),(1843,86446239585475346231975950),(1844,4612194984015260000273),(1845,7933036814230544236703),(1846,968388282987126943),(1847,75264524642109965081100456),(1848,32342160285471893740576790),(1849,139098019938438),(1850,1089984362675576847),(1851,963853886832238615),(1852,837769589873303595),(1853,6862981525173181726858),(1854,711654509138894875),(1855,113260301639771),(1856,6862891406993494630427),(1857,7896044219949998620695),(1858,963870386016215063),(1859,27505239328232134907518990),(1860,564555065922452710034360025104),(1861,1035926881885814886),(1862,1089950277815230479),(1863,32342123247851515010080785),(1864,1089956877838016539),(1865,1085495067438088337),(1866,1094495120404390089),(1867,826975079550868842794516340767),(1868,11437373169657520111647),(1869,86441664356074460052430873),(1870,175929444237359),(1871,175925887426585),(1872,827013462945659626067772170254),(1873,91282385702865980080119822),(1874,11807051172558286553136),(1875,66526762164272),(1876,58639691477384140665700511),(1877,1085463728873529489),(1878,100949106390486919353589774),(1879,37783101309054662545375249),(1880,86441664500191848225300497),(1881,7895918079570966880271),(1882,297140974678129560683559657506),(1883,1010195646232350740450671951938),(1884,1040445877024596103),(1885,4612194984015730294826),(1886,932341891634380939),(1887,7637789812264853913735),(1888,824255500577259655),(1889,8080624277619236724887),(1890,986402681496125579),(1891,117570471175457090184601610),(1892,1121530463808970936),(1893,136905573728409),(1894,76171514199765414411894955),(1895,132506990280849),(1897,8892294512816187367510),(1898,75264598474125008059375810),(1899,8043744273874568044571),(1900,1657386792259280913),(1901,122406174417886809864421391),(1902,96768768655375),(1903,63145347823023719496319548222385512474),(1904,7895922604614158606422),(1905,8486488679886425268418),(1906,1072109273213986158898953052186),(1907,7896026205551489368087),(1908,133605025366111),(1909,1022591671642570947902988083226),(1910,1049465169229701263),(1911,6510963000124241628114177787125786),(1912,8412706208291061620930),(1913,96768768688143),(1914,16980295766),(1915,75264524628591470892826800),(1916,139102583504991),(1917,117658348150870),(1918,963857737203458095),(1919,291312614205362721688288926914874582728735),(1920,11585037196439035723823),(1921,1288112512663248927),(1922,8523269561548874842287),(1923,5111783787408652626005323712716967),(1924,55617339620464475131740191),(1925,1139544861982818365),(1927,62128715694127),(1928,96722588838731332558233659),(1929,1094499516303065238),(1930,119861129977951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ea3a9c2ad184d 0x1bb459c44ef89de 0x25e4156861b191e 0x25fc48d89751996) (w 0x25dc2778cf312fa 0x22d44b886d089df 0x170468146d19236 0x16ec3688979055a)) (q (w 0x25fc4bb824509de 0x25ec679897d1236 0x1b460458a1689df 0x1bb675881c3102d) (w 0x1b0c769861b12f1 0x33478482f7069a 0x15945da8369054a 0x275c4fb8eeb1502))) (q (q (w 0xc543ae875f1dde 0x5b409f868d0706 0x11041fd49759236 0x1a9c5b7853311c2) (w 0x1b0c101866d0d4a 0x24d44b98b6d19ce 0x25f61788d1a8d4b 0x2db61b583690482)) (q (w 0x21404480cf0d25 0x1d543888a17176a 0x3bfc2a7856516da 0x1e7c352895b083e) (w 0x8847758ee50fd2 0xe9c78882a50662 0x24cc0b68975191e 0xc5449a88b512e2)))) (q (q (q (w 0x13bc48d897f0706 0x246a349c13f12ee 0x3b8477746a59dae 0x19e424e48b58706) (w 0x15445b8a850366 0x80c04e829f04a6 0x1f1c3f58ea91c0e 0xe9c78882a50662)) (q (w 0x222435288b5191e 0xe0c49a86bb0d26 0x4fc277891b12fe 0x1d5a24ec96f12ee) (w 0x127c43286530ad2 0x1fa44bc88170dda 0xa9415682ab0e22 0xdac681875513ee))) (q (q (w 0x1aea349c38302da 0x222477e8d030b82 0x127447282450d26 0x25dc4bf891b12de) (w 0x67c77d449d9aba 0x135c17b45c1893a 0xda403981970d8a 0x1d7c4fb87051502)) (q (w 0x274217bc5690eba 0xa8414f8e090416 0xe9c78882a50662 0x20fc43282f7191e) (w 0x3c5435280a90372 0xc5449a896f1732 0x1a3448d897f0706 0x222409f84ef093a))))) (q (q (q (q (w 0x340a17bcd5d0b82 0x291477e81b9174e 0xbdc47282451aba 0x246c4bf8977093a) (w 0x107c59842f79dea 0x13be6598614893b 0x28622e0c08b1d0d 0x216a349c24517b2)) (q (w 0x1b2416e46a58672 0xe9c35f869685bb 0xaac59046bf8fb6 0xec41da84fe8d93) (w 0xa2415084d28ddb 0xa26152806f03e2 0x3460e780d105b9 0xeaa16ec0a713f1))) (q (q (w 0x1d641ca4757856a 0x12e025819c872b 0xa8a3acc3330dc1 0x17bc48648b5814e) (w 0x17dc2e949099212 0x246e27486868bef 0xa7a4b8c07f15a9 0x20d24bac251057a)) (q (w 0x319a4e8c75119de 0x42441649f983e2 0x6aa590c4f11d0a 0x80c1504b318116) (w 0x4c5d64b6d8582 0x7ec53d4ba783de 0xb1c164830894f7 0xaac0408b00975b)))) (q (q (q (w 0x209c19c880e97b3 0x32ce0e9832698cf 0x332e4388393137d 0xed449b8bc5128d) (w 0x33be0b6842099cf 0x1cd60fd87350b85 0x33ce4ae816310c5 0x285a68dc2091b91)) (q (w 0x309c3f78711050e 0x35760b683831416 0xeac0f883310659 0xce44744d8b851e) (w 0x1aaa704c89910fe 0x44c4814e878bde 0xee42e74ed192de 0x5c7444ed3877e))) (q (q (w 0x2c0c74e89801a 0x5b447c418f8012 0x3b8633f86a69daf 0x32ca747c2ab1d1d) (w 0x2c544db4cb383ae 0x45637c8114962b 0x1f5237cc3811009 0xab475347d5880e)) (q (w 0xe5613683949dcb 0x21ba775c6870d4d 0x4643b84eef883e 0x1f1c10881d88233) (w 0xd4c33c86a69deb 0x3bf61a9800c9df7 0x3bfe4b2861b12cd 0x25aa352c6a510e9)))))) (q (q (q (q (q (w 0x3852786c8ff0672 0x294a685cd0b0672 0x294e4c088b9126e 0x2e9a1b6c24506d9) (w 0x56c4004f1184e6 0x3ac440a4f15883e 0x9144db4eb1910e 0x395444a4f179256)) (q (w 0x21d4699898c9cab 0x3c6649589b7138a 0x3c6e49382451365 0x3c764968a171135) (w 0x35609280d51c51 0x3c7e48c808b1101 0x22ea399c2450e65 0x260c00b8013001a))) (q (q (w 0x3a2640e8e889e43 0x21dc4b6808b1a69 0x257404088189e47 0x3c94157828e9e4b) (w 0x354a793c9891032 0x3ca6196850f006a 0x4ac69c81d919b5 0x23345ee83ef1872)) (q (w 0x3c7678e898e9a73 0x3cae496816d131d 0x215c52b84410ca5 0x3cbe66d850c9e5b) (w 0x2042798c0650185 0x69c03e881902da 0x4cc0ec4f338356 0x3ac44ae4f358256)))) (q (q (q (w 0x35e47974eb19232 0x9144dc4f2f87de 0x3b0c52b4f37925a 0x27ec6d68c3918ea) (w 0xfbc6bc8aab19b6 0x3cba761cc690b76 0xd46b84f2f8b76 0x346a79cc38718fa)) (q (w 0x16d42e74d1b83ca 0x30e426f8c569e77 0xfbc2864f3d87de 0xc240068b869e7f) (w 0x7bc0068e349e83 0x27bc5754e358026 0x28027a1c5d915d7 0xfbc5aa8f458776))) (q (q (w 0x2ca471285a496ab 0x38965ef8d6e9653 0x2cf269cc4b91a71 0x210259ec0330a0a) (w 0x3d142364f478d6a 0x3d260ad891c9e8b 0x2a3c6e44f4b90ba 0x8546e44a8f95ae)) (q (w 0x186c4da42159806 0x3d3e2fd8c029e9b 0x3d465ed8bb510cd 0x3d4e10482330ba1) (w 0x366a7aacb471311 0x32027abccb30422 0x199c1974f59813e 0x1e947a1878a9eb7))))) (q (q (q (q (w 0x39d441247a58ee6 0x3d7604f81b29ceb 0x3332020c2390081 0x2a47054ccd8d5e) (w 0x2c8618a8b209c17 0x2e02631c74518c5 0x5470b4b8187a6 0x373e2788dce9c2f)) (q (w 0x1b4a756c58f1d59 0xf2c3f846d38b16 0x383e1a68e0e8fe3 0x3b8a74bc58f1d2d) (w 0x37cc5684ee38796 0x324e1e98c9295a3 0x38122f5c5ad0bd5 0x7341254e0589b6))) (q (q (w 0x9960e682648497 0x7e277bc3d11ded 0x162475041f9839e 0x2e2e0e78b8a8b13) (w 0x125a642c1eb1909 0x164c0ca449783d6 0x3a8656b8f06832b 0x385a389c5930e25)) (q (w 0x162c6614e178032 0x104e2098c929987 0x3bda51ec3831479 0x37cc2714c938792) (w 0x125e163849689c7 0x208277bc09f03ad 0x373a783c6410c36 0x4c40d781850dee)))) (q (q (q (w 0x1b7c0178cd68def 0x3d7e13b8ba699af 0x3ca27b0ce75051d 0x21ba6d8c3291b62) (w 0x3ca610f8beb02c6 0x3d8e413851b1005 0x2baa7b2c5750b39 0x60c3bb4f679c22)) (q (w 0x3dae0b188769ed3 0x3db648e856910b9 0x24ca7b7c3e31309 0x15b46784f718dda) (w 0x3dce0b18b1e8adb 0x4c00b81d308cd 0x261a7bac1ef001a 0x2efa10fc21f1e52))) (q (q (w 0x2b047824f2982b2 0x37bc5684f77841a 0x1b1c2b488729bdf 0x3d9c4dd4f799316) (w 0x3dee33787749ecf 0x34722b6c6210ad9 0x10246f78f7d845e 0x3e067a68b369eff)) (q (w 0x31027c1c99f07b5 0x3b143d34c4187ba 0x191430d8eff08de 0x3b162ec8b3702be) (w 0x3e16337856b0d81 0x3b0a14ac29508d1 0x2aac6b78f2f045e 0x3b0e35c898a845f))))))) (q (q (q (q (q (q (w 0xe24797c15906d1 0x222c2b48f729f0f 0x3dce440889310a6 0x15a44ae4f89912a) (w 0xfbc2468e249f17 0x15cc5c083da9c4b 0x41004f8d8ae2 0x73c38a873f0e46)) (q (w 0x16ac2d78da28003 0x9ac179821b0002 0x28641b6836b0522 0x1d1c3a04001848a) (w 0x10ec18082db0c56 0x1cc36386c5047a 0x15a41b58199032e 0x21bc42483891f0e))) (q (q (w 0x297c00042019372 0x1c2c3878a4d0f72 0x56c439400182da 0x12f4655421b9316) (w 0xeec055846c8603 0xdb600783b9002a 0x26ea1b3c23b06cd 0x35d4445443b8d5e)) (q (w 0xb9472b45ab9cfa 0x11a402c829e8c57 0x1c8e10180508e2b 0x2a2a3a0c2e91cad) (w 0xd1c69447478256 0x32ae1a3884c9517 0x34a6172812b170d 0x189a076c0ed02a5)))) (q (q (q (w 0x31f2313c8c7128e 0x32526d1c32f01c2 0x35846af4b5396a6 0x46608f81189f0f) (w 0x2572398c7310751 0x2a327c7c91919de 0x28726cac17f1b2a 0x49c54a4f91813a)) (q (w 0x19ac35784e49f27 0x3e56276819c89cb 0x37da7cbc0f706b9 0x37de26383d109b6) (w 0x32a27ccc6b31385 0x2446864ca980b2 0x2d4e1728b529a1b 0x1d5a6fbcdf71aa5))) (q (q (w 0xaac50c4757868a 0x1ffe3ff83da9f37 0x200a391c2c30e45 0x14327cdc8491f36) (w 0x11045b24f399e72 0x22fc23283cf07ae 0xc2c18386d49f3b 0x80c14e42ed85da)) (q (w 0x38460943078586 0x304e1c38d708617 0x131436c84c91511 0x37ca7cfc0110086) (w 0x1cfa7d0c1eb0596 0x3e8e178822104c6 0x365627881831b29 0xda2272c4e51cad))))) (q (q (q (q (w 0x1d943aa83a7178e 0x31f40158b0c8ecb 0x2c00486b50d72 0x3e960dc818c9caf) (w 0x340a7d3c525190d 0x1ac444d4fa9848a 0xaac44982451a06 0x395a7d5c1c3100e)) (q (w 0x3eac39b4e578416 0x61e0aa8881030e 0x1aa7d5c55f08d9 0xd47d5406b873a) (w 0x2947d5c00b18fa 0xbda7d6c6b5025a 0x395c7d681870b22 0xbdc2c78968830f))) (q (q (w 0x61e35a81871f5b 0x225c7d7c59112f5 0x61e35c81869f63 0x4cc292855d0a15) (w 0x349c2364187830e 0xdd419780351a4f 0x2e6457b80a505ee 0x61c01b8009148a)) (q (w 0x6340dc818e95ef 0xcba7d9c00b0012 0xd47d98fb586ea 0x2bdc09985250a1a) (w 0x1ad463e4187830e 0x2c09681b3005a 0xb547804af7830e 0x1d7419789f71f6f)))) (q (q (q (w 0x91439883a903e2 0x224c2c889769f73 0x3ef62128b6e9f77 0x1ae435a8af71f61) (w 0x2f043588ca095ef 0x12b41f683db0ae6 0x142c073850d0e8a 0x2bdc09985251f4e)) (q (w 0x2946cc43ed801e 0x61c0048a451732 0x257257bc3ed006e 0x39fe73f888b0b26) (w 0x14341f8802f1b32 0xdc57b81330a4a 0x61e004818707da 0x24641f6c3811f71))) (q (q (w 0x6e4155858f10c6 0x2e741058ba105ee 0x4b400586b518fa 0x2bde35c81bd173e) (w 0x26ca5d0cb0f1acd 0x26dc4d488490166 0x21c4059882a9f4f 0x3ee455d838110ea)) (q (w 0x248c05988369f7f 0x3efe7df892b124e 0x6cc0c286b51f55 0x2bde0968af7014a) (w 0x21427d5c23105a5 0x2e827e0c9c50166 0x164444b4ba1848a 0x3ebc57b88969f87)))))) (q (q (q (q (q (w 0x10945f94af78d6a 0x3f164cf8b669f5f 0x3c7e284811f5d 0x4cc1f8850d0d6a) (w 0x82c75f4faf95ee 0x223c2c989609d7f 0x14342568c6c9f8b 0x3f1e0078b6717e2)) (q (w 0x3f2644a8a8b1059 0x3f247e5c59312d1 0x22442c989629f93 0x149c2888fc89f9b) (w 0x3f2479c8bf09f93 0x3f340c38ac90266 0x2c7d786f5155a 0x1bd635a8af70266))) (q (q (w 0x21f444d8e550fbd 0x1bd279cc8951126 0x61450e46f58d72 0x2c10580a318fa) (w 0x157450e41858266 0x2c63e8d8d16b6 0x2bdc0c28faf8266 0x61635a86f50d72)) (q (w 0x4cc5b4855b17ed 0x164c41e46f595ee 0x253c3fa4593905a 0x3cdc78f866f047a) (w 0xa3c34b8699039a 0x1d844f589e50516 0xbbc1a383ab0eba 0x2d9415286331e82)))) (q (q (q (w 0x7c4103861f1456 0x3f34564800b18fa 0x14442498433079e 0x164c0c386b50d62) (w 0x15cc1ea8bc10a4e 0x3c7e281331f8e 0x61437a8aad15ee 0x2c0c41241858d72)) (q (w 0x24a44da89c31cea 0x61435a8fae847b 0x61635c8af71cae 0x23341fa84b91c95) (w 0x61657b81850422 0x23ca2c9cab71771 0xeac3ae89eb1ec2 0x1adc4bd461f967e))) (q (q (w 0x2946cc8fb30deb 0xdc52280091732 0x12bc6364aad830a 0x3c5b38bf10a1a) (w 0x26142c688909593 0x4cc7ad8b6895ef 0x163444d4c6d955a 0xb46bd4d99931e)) (q (w 0xfc42868b6918da 0x2da42638aad0266 0x61473f8d690016 0x260a5b4caad0266) (w 0x2da4636c88f0b1a 0x1adc7d94b69830a 0x6140528d69943a 0x3d6c36f4e57955a))))) (q (q (q (q (w 0x3ecc50e46df805a 0x3d6e55681851e83 0x26244c387df131d 0x25b43ef89669ec3) (w 0x3ebe7b0858b12ca 0x3ece4c2858b12c5 0x2e5428883471f5d 0x35a40178ced0a1a)) (q (w 0x4cc0788b430d5e 0x61c5c681bd155a 0x35a60c28fb316d2 0x82c0518b971e81) (w 0x2b241e78e571ad2 0x2da45568133030a 0x351e0058d46972f 0x4cc0058d8d1eb5))) (q (q (w 0x1bdc7da4d69955a 0x4cc0058a1d0def 0x35a65b48d69155a 0x3266bc00b19ad) (w 0x2dc416f837109e6 0x3d6c6b48e070e5e 0x2e5c66b8a1d0376 0x61c007800b0012)) (q (w 0x2da45568133030a 0x13ce35b8f5a86e3 0xdc45c480a51a8e 0x2ab4099818516d2) (w 0x26242c5896686e3 0x2e5e1f88f9c96d3 0x13ca6b4c58b1031 0x124c5cb8e7f0dbe)))) (q (q (q (w 0x6140c381331592 0x2fda0c3c371155a 0xf5c5c484f38862 0x162c4c546df8012) (w 0x1bdc7ad4ac992d2 0x351c66b8e7f143a 0x61400586df030e 0x61e1b88aad0266)) (q (w 0x19a42e98d7f0655 0x198c2ea43719ade 0x321c1fa851f098e 0x2ab40c38211119a) (w 0x3c020c2c00b030a 0x24ac6c88a2f156e 0x13ea0c3c827138a 0xd1c28d83ab0f1a))) (q (q (w 0x1bde0c18f5c8dbf 0xbda3c6c0a91f0d 0x22ea517c0370d6e 0x2252556c7710b1a) (w 0x21f25cbc9890b1a 0x119243ec8e70b1a 0x147c2828c878316 0x395e029846a99af)) (q (w 0x163448e8d750b25 0x164e1568d991ee6 0x3c06420858d1059 0x321e2578507190d) (w 0x3d062ec8347189d 0x141c00a8e57190d 0x3d6e68381c6990f 0x54257818b190d)))))))) (q (q (q (q (q (q (q (w 0x14145118b66990f 0x24c0e34a23802a 0x164c43e4f739cfe 0x19ac16a83250546) (w 0x3dcc3f0858709d2 0x14242ce83e51a0e 0x540928ca91446 0x31b464386af0d6e)) (q (w 0x39fc0c2812b155a 0xb8c70f45938262 0x387e33b8bfc9447 0xa7c1018253174d) (w 0x3d0415289c900a2 0x288c70f8ac518da 0x62c5b3850908c2 0x11bc24784870902))) (q (q (w 0x3c043e38c870b26 0x2ab400a8b9718da 0x4c40928af71cfe 0x1ad451781850256) (w 0x288e52c859c8b27 0x2d2a5d3c0f50339 0x3dce240818b095e 0x19ac292851f1441)) (q (w 0xba425e8cb90e82 0x2e1c2138cf89443 0x2a4c257866707b6 0x3d842c68f3899f3) (w 0x28404989c9068e 0x109c5628f0108d2 0x2d2c28885250a4e 0x28845568cf90a16)))) (q (q (q (w 0x31b47b986af0f8e 0x2a4c0c28af7172e 0x1ad45178593169a 0x26dc1f6887499f3) (w 0xd1c1d64f399256 0x1d144cb89a71c2a 0x266c422886b103a 0x7b40f381eb1306)) (q (w 0x2d5c0de8f730b36 0x27c50e81bb02de 0x1abc3e38a211b86 0x2a4c01b818519f2) (w 0x5be35a8a2f0b26 0xe9c4f486f91021 0x2dc428a85e88df3 0x15414f82d303d2))) (q (q (w 0x6f4548847b0376 0x196c5c38329013a 0x12f46e186b70cce 0x5bc5c48e7f1aa6) (w 0x1ad401b8a2f0b26 0x16443b8416f830a 0x186c3e745939472 0x25e42c888948bd3)) (q (w 0x4941af8cb28f9f 0x28e60c281df03c2 0x2d3400c874f1695 0x261c2c688928e9f) (w 0xf601e841a99f3 0x225a70ac5250e89 0x12b45fd4f619f96 0x148c62e4f879942))))) (q (q (q (q (w 0x262c2c688969f5f 0x27f40c58a229f6b 0x3ec60b78fb09f8f 0xcbc19881f113e9) (w 0x13c54680dd0652 0x11941ee85010ac2 0x2d9c212846919ae 0x11924fac511030a)) (q (w 0x27d47e4c3b90776 0x18fa4fac5d9133e 0x1bc0aa81a30e12 0x11b42b080f90c36) (w 0x2a4c4a4888512b2 0x62c4ff83bd0772 0x17644fa846f133e 0x1c264e0851f0d62))) (q (q (w 0x11941dc899f16b1 0x148c38485570b2a 0x5bc4d647099376 0x1c267d8816f0e12) (w 0x32724fac29f1939 0x24a443986f115c2 0x18fc0f887d30546 0x17644e1861b145a)) (q (w 0xa9415789f493ff 0x68c03e8c9c93eb 0x1f4c0f8848b0546 0x20844fa86450f5a) (w 0x1ae42ec89ff1126 0x5e402a89bb0d62 0x11842b081551472 0x142407c83dd08ba)))) (q (q (q (w 0x1d1c0b784ad0a16 0x1674247846f1f62 0x16744cf818b0e12 0x14223d6c16f0e12) (w 0x3e0a4fac3bd0772 0x15c42a9850907ca 0x27024ffc9f50ae6 0x27d40b789ff0f5a)) (q (w 0x5bc4d68fb10e12 0x201a384c16f1ec2 0xbdc2c888811ab2 0x2dbc2ce846f091e) (w 0x1f3c7718fbb14ca 0x1ac435c8ab1154a 0x356400d47ad8e12 0x1e9c528878b13ff))) (q (q (w 0x15840e3817902e6 0x142c284812508ba 0x11bc247818b095a 0x2ffc3a3874513ea) (w 0x14f40c287ad0a4a 0x2dda0b9c7090d62 0x2a940c58b6f1bda 0x1d146b941799562)) (q (w 0x155c0bc85250a12 0x5cc2b985710aa6 0x1c24358816f030a 0x27d43588f8682e7) (w 0x1eb62a98dc682f3 0xf442098b770b3a 0x3f140a089f502f2 0x1ac4384817314ce)))))) (q (q (q (q (q (w 0x64556414182de 0xa7c59f4173802a 0x5047da4179854a 0x2cc41e414182de) (w 0xcbc08f835e8e13 0x77c0e981d71966 0x3efc4794a2d83c2 0x6f417b8b3f1f4e)) (q (w 0x5fc7c981bb0372 0x1ae40b78141024e 0x299e04f8b089473 0x5040c28a390eee) (w 0x165c6684a3982de 0x370c1c3874715c3 0x365437b8a950366 0x61451c84f10262))) (q (q (w 0x1c244b54a398282 0xae44bd858f12c6 0x5bc0dd81bd173e 0x1c2651c8ba30282) (w 0x28b47c886b91ae1 0x365470b8d530976 0x28e438484f10262 0x1c260a0816f030a)) (q (w 0x299c0b781850eed 0x38b251cc141030a 0x2a3c1a78ee300d6 0x6f412f82cf05c2) (w 0x3e4c5a98b870372 0x28e4008812702fe 0x504358816f030a 0x1d1c6e1406b8e12)))) (q (q (q (w 0x13c409885250dee 0x1c240a0818500d6 0xb8635c8fac80d7 0xfe251cc06b02de) (w 0x1d1428684ad0e56 0x28e409885251aa6 0x614358870900d6 0x291a035c14102de)) (q (w 0xae435988651486 0x6f440b82f70372 0xdc4b7814112ee 0x20da384c06b1766) (w 0x1cae545884907da 0x296c419887b11b9 0x2a2c42c472b8e56 0x23d2395c72b1056))) (q (q (w 0x3ee447648599e72 0x21ee4d489231576 0x249c43883ed11e1 0x216443d872b1366) (w 0x26459f845100d6 0x4c40c28b8705aa 0x142c28881410e12 0x34a41c381bb0372)) (q (w 0x4c40c28a1d1f26 0x39ea1f6c1410e12 0x6f41018b7105a6 0x2e1c19785270152) (w 0x37c06e8c710a16 0x61454683ed02fa 0xfb60a087090262 0x3f1c5bd84df1941))))) (q (q (q (q (w 0xfb429287450a16 0xdc0a08e170262 0x5bc384806b1f5e 0x137c36a86ba87db) (w 0xb4c13c84c704fa 0x166c2cc83030a16 0x35c40de8b5f165e 0x28746e7805700aa)) (q (w 0x385c1f68011013e 0x5bc0c287090262 0xc0e03580370282 0x17642e18c651645) (w 0x1d844f2875d13aa 0x1c2636686a287db 0xfe4205840f0b3a 0xfb45c685250a1a))) (q (q (w 0x3ecc5cc86b30df2 0x36ec6c48ca08e57 0xde437c487b8a4a 0x2e341af83ed061a) (w 0x6ec0dc872b10f6 0x28740f882030532 0x37c19781bd0662 0x12c407083870616)) (q (w 0x2da40988d531bee 0xc0c5c48b991f66 0x6140b7814100d6 0x2dbc6398e4080d7) (w 0x1fc45528ab101bf 0x2dc7138a45091a 0x29143f886b1118a 0x506035848d030a)))) (q (q (q (w 0x5be28f85230ffd 0xa6645685b51975 0xc0e46285b5115d 0x5be246852502dd) (w 0x4ac2848c871559 0x288c5a683e518ba 0x504035848d02de 0xfb60c2817318da)) (q (w 0xf945b284490605 0xa5c7bf44b19f3a 0x2a3406e8b87065e 0x14043198cd1009e) (w 0x2e142348cd716ca 0xa641eb83cb0ae6 0x61429285230606 0x1ae40a0806b091a))) (q (q (w 0x16d41ed404f8d62 0x15c42ab88c516c2 0x13c59d89f50ae6 0x504035848d0d62) (w 0x24c0ce81c6809f 0x2ab41cd80f516ae 0x61435b82e905c6 0xa5c6f740dd9f6a)) (q (w 0x3745c3832f0406 0x1104226846919ae 0x2d9c5b286330892 0x1494293851f0a46) (w 0x31b40a0806b091a 0x13c1f6818502e6 0x4c1638f3081bb 0xd340e38aad0126))))))) (q (q (q (q (q (q (w 0x1a9c0958125046a 0x161c26e84e90a16 0x17e468385fb117e 0x6140b98b3b17ae) (w 0x35211acc6d091a 0x2f401f81c706a2 0x327c60484690ca6 0x17e4683823507aa)) (q (w 0x12342588bd70bf6 0x6140b98c6d0282 0x37459d804f07da 0x105c65d404f80d6) (w 0x2cea06acb1b0532 0x11941dd855701be 0x1ac446285b5016e 0x1ac24681851dc6))) (q (q (w 0x37e01b897a81bb 0x37606e8141945e 0x2a546098ae10a15 0x365435a86b9143a) (w 0x13c06e8131030a 0x16d42db864e846b 0xe6c0b78a228737 0x288435d416f891a)) (q (w 0x2e1c04f81d71a52 0x11043e38b5f08d2 0x6142928b6716ca 0x5bc246839b046a) (w 0x13c470b8131169a 0x8d603580dd009e 0x11a45c383871ded 0x2cec2858ccf16be)))) (q (q (q (w 0x385c5a6839b046a 0x13c06e84f10262 0x13e0358185091a 0x2e6406ec6b505c1) (w 0x35521c3c04f046b 0x1ad47b0412b8256 0x13c226ce7f07db 0x154c6e38bd68e57)) (q (w 0x27435c8d8c90f7 0x4ac25c8a1d1b86 0x4c46a984f11b2a 0x13c1c381850e56) (w 0x24642c5891c8257 0x263c2c5896c915b 0x24642b48cf0915f 0x340a476c95d10c6))) (q (q (w 0x261c48e8a530482 0x177c33788ed0b16 0x279434b86990bc2 0xeac3af87611502) (w 0x55400982a505de 0x2e1c54887231efe 0x1aec25e8667171e 0x3ecc0c281311aa6)) (q (w 0xd1c21981b90a22 0x18645c68527172a 0x22bc5b38b650c66 0x2ffc5c4851f0ffe) (w 0x148c278872b1c2e 0x4ac1c3806b0b3a 0x1adc56445df809e 0x13c09585df0bc3))))) (q (q (q (q (w 0x29643678d868bbf 0x6e43d983f88fff 0x34c45b348f18a1a 0x1ffc47885250a46) (w 0x385c0958b890bbe 0x1ac0c2872b0262 0x4ae1c384f1009e 0x1cac098859b0a19)) (q (w 0xe1c095849907f2 0x13e0c2806b009e 0xc2a035cfc305ed 0x136c262853b02a2) (w 0x10ac5ab85608257 0x1ae435a806a82a3 0x1ae40354387948a 0x177e2ba8f8c80d7))) (q (q (w 0x28b4093817f19a5 0xee41f3812b02a2 0x288679d8cda8e57 0xeec7de4a2f8e56) (w 0x27ac14788f29473 0xcc40f883ab0eba 0x1584262830b1b46 0x2cfc03781b1035e)) (q (w 0x6f451c8b5f08d2 0x1674517852d0d72 0xe1c35a85a7030a 0x3ee447544c5809e) (w 0x17444e48323156e 0x2b5c4908997146a 0x28bc26285b51336 0x16742d381b9037a)))) (q (q (q (w 0x1ac40c286b90d6a 0x1cca191c387009e 0xd1c57144c5956e 0x1314408883711d7) (w 0x23ac4104187830e 0xb540c389b71092 0x6c40f88a2d01c6 0x32740a8855f00de)) (q (w 0x11ac2ea83cd09ce 0x1cac29d812b170a 0x386c0de8b3b030a 0x31e435a85a70d72) (w 0x6e40dd804f0d62 0xb2a071c3870646 0x30ec2f7865504fa 0x386c2d38be501c6))) (q (q (w 0xc8c0de86b90d6a 0x298a071c04f070e 0x265c43589c90712 0x289c4cd89a71242) (w 0x2641dc83e707b6 0x2d7c234846500de 0x13c35886b90aae 0x15dc2b885730ac6)) (q (w 0x3e341dc8b848257 0x38c095839b0aae 0x50402783870d62 0x7646b740e3846a) (w 0x4ae1f78cd91a76 0x169c0ec8f350e95 0xb2c5b8830a830f 0x74c71281270a1e)))))) (q (q (q (q (q (w 0x2f941068f2d017a 0x10940c389fb1ade 0x1494293852316ce 0x11ac1dd80530256) (w 0x6146bc8a5707de 0x61e071804f0b76 0x27ea11ac3471411 0xc2e25c85010b4e)) (q (w 0x38c2191c18707d9 0x14c0578e5d08f6 0x169c51085010ac2 0x6f42ce86b50d72) (w 0x38c1918d95143a 0xe1e0c2804f030e 0xe1c2cb85530a15 0xc8e07183230262))) (q (q (w 0xfac2fa89c70a71 0x15d42b9857107b6 0x14943a28bff13ea 0xc8e071804f0646) (w 0xe1e2c584791031 0xf9e471858b11cd 0x23b21f6cd691029 0x356448e44c59dfe)) (q (w 0x13142c58479130e 0x1adc35788af098b 0x27a43af8a811592 0x6f45ca834707da) (w 0x2da42ce85270372 0x38c5ff8b8d1cfe 0xcba273c1870646 0x13145b445418a82)))) (q (q (q (w 0x440708540898b 0xddc26e84c7143a 0x6140de85970a16 0xc8c73f8131009e) (w 0x38627380e3030e 0xcc43f987670df1 0x199c35b8329098a 0x14341f58a59115e)) (q (w 0x6f42cb83ed0a16 0x4c45c48b690372 0x139c07184f11c2e 0x61c1918e7f01c2) (w 0x162c43340e1809e 0x3c4c51a432390c6 0xa947dc80f1041a 0x3db42eb89870caa))) (q (q (w 0x23b436386990b16 0x2b2454089e50d6e 0xe4c5e5875f0ec2 0x186431788af0646) (w 0x2e345ca83470a8a 0x6e45ff8131030e 0x2d9c29185110376 0x38c2788e170b3a)) (q (w 0xdde070804f0736 0x20a447b8ab7152d 0x2f2c40244e7925a 0x23cc3f18ae30ece) (w 0xe4c39945418d32 0x20dc424883305aa 0xcc41a383291056 0x150627381310a82))))) (q (q (q (q (w 0x209c47a82ab10b1 0x7c42e785d70a82 0x371404e8c7d0a02 0x6f45ff81310022) (w 0x2d9c28881bb0372 0xe6c2788e170b3a 0x1ad42d386b90d62 0x287403780e1009e)) (q (w 0x38c0c283771b2a 0xcbc18285148a83 0x1504057820d1cba 0x36542d38a1d17ca) (w 0x6f42ce83770d6a 0x38c0988187030a 0x2b221bbc0e1009e 0x4c43ff8f8d030e))) (q (q (w 0x385c070839b06ee 0x145602780e309e2 0x143433385cb065d 0x2f5c2cb85418a16) (w 0x385c1bb87ff0a2a 0xe6c07184f10262 0x3d84070c0e1009e 0x38473f86b5030e)) (q (w 0x12347b040e1830e 0x123473f86b501c2 0x12b40c540e381c2 0x149461c89f5030f) (w 0x38c07085a7045e 0x113402785bb1af2 0x281c5a843779f6a 0x39542c888168a2b)))) (q (q (q (w 0x2202157c7cf055e 0x1d9c17b8c8f0b22 0x11bc1578b510fa6 0x1f3c070844d091e) (w 0x1542b042af81c6 0x118422e8ab3161a 0xabc39b820d0baa 0x2914027844d01c2)) (q (w 0x38c22c8c5a71f76 0x373409b814d1d96 0x83451a80a11b46 0x137c2c982af0e6e) (w 0x3eec2d38591096a 0x2a9453286b90316 0x6141bb8a451562 0x13c22680e301c2))) (q (q (w 0x27d452a8348855f 0x16ec6bc8cd91872 0xd260708595009e 0x29145588aa514a9) (w 0xd2622680e10692 0xd2415783771df1 0x34e429289c6855f 0x16ec6bc82af01c6)) (q (w 0x38e226804f07de 0xd260c58b671649 0x6146bc80e302e6 0x1134240804f0b76) (w 0xabc77482af01c2 0xabe7d08bc081c7 0x1cec647828f11b9 0x23ac47743778ece))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c5a888491042 0x364c59f885906ee 0x172c2738c63055e 0x1ae463e81f10412) (w 0x370c2568f910d62 0x6ec3a3850d0a16 0x2fc2cd85990372 0x6146ca8a1d00de)) (q (w 0x385c09880e108de 0x2b2402780e309e2 0x8262cd80e0817f 0x12046bc83ef16e5) (w 0x13c40988e17017e 0x38c070804f0b76 0xabe1708b98817f 0x1b7c42542e1817e))) (q (q (w 0x1b7c41b4377937a 0x113628a8245162a 0x139e4db86df1091 0x1cc228acc171a35) (w 0x11344968f37156e 0xddc2738c6903e2 0x121c513804f08de 0x384247848d167e)) (q (w 0x14642b68f9e86ef 0x1e468184fb02ba 0x364c78d8a751502 0x21c44d9884b124e) (w 0x252c4cc89bf1046 0x313c3ae875f1196 0x1a9c2eb83310756 0x289c59f83770d46)))) (q (q (q (w 0x123c24680bf08de 0x169c28a80e1090e 0x1e6251804f05c2 0x1e41068b7d1c61) (w 0x11b42b083dd1666 0x1bdc0c1842b01f2 0x384247848d013e 0xbdc0dd81b90d62)) (q (w 0x169c28a80bf0412 0x13c07182e10d72 0x229c4ff8a5080f3 0x61403c878b0f4e) (w 0x384247848d08de 0x1e635c82e10d62 0x12d42da80190315 0x117c23085610b9e))) (q (q (w 0x1e4093817f0366 0xb8407180e10b4e 0x37c0708599009e 0x2fe35a8079817e) (w 0xe4c1988ae70989 0xc8c1f683291722 0x6e40de8667095e 0x82445781310a16)) (q (w 0x385c0708b891732 0x1adc07180bf006e 0x3dca0c2c0790d5e 0x61417b81311af2) (w 0x1e407085bb0d6e 0x38c05f80371c2e 0x2b9c361404f809e 0xeec2128b6680f3))))) (q (q (q (q (w 0x1a6412087f4817f 0x2a044f2836b1f0a 0x1c2c3868389149a 0x5d40d182d710e6) (w 0x1ddc19e8101153a 0x233c4da890f1382 0x26b44268897129e 0x24a40aa806f009e)) (q (w 0x5442b089c30d72 0x3d842348bf70d62 0xc0c30c84330a02 0x2fc52b846516ca) (w 0x14443588f610736 0x38629185270a4a 0x1f8c03781551541 0x40434c84690ac2))) (q (q (w 0x243c4e080bf067a 0x267c42688971c22 0x14447b0804f1376 0x38411785270a4a) (w 0x38629285a71ec2 0x3d84070855b1979 0x38e7e1813e81c3 0x38635c804f01c2)) (q (w 0x2d2c00780190269 0xef4240804f0316 0x149c28f899f0316 0x3d8402780e101c6) (w 0x356441240e18d72 0x24a44dd89b51386 0x11bc59d86b90d62 0x3847b0859d091e)))) (q (q (q (w 0x38e15c8c4e81c3 0x215c2208cdd0ca5 0x54652b8d6f16aa 0x13c43f858d1205) (w 0x24742c6888082eb 0x68e19c8174830b 0x4d2070c0e11f69 0x5441174209829a)) (q (w 0x3c0b941518b4e 0xb865908ee682e7 0x15121bbc6b501c1 0x39fc52b844d8882) (w 0x31b40b98b670a22 0x2b142938f01067a 0xddc0ba8a4517fe 0x40429f888a896b))) (q (q (w 0x2a0459583690d8e 0x1d743af82d513ee 0xe0c33683a70cd6 0x2d942808619188e) (w 0x39fc25a87c71f3a 0xcf463685230a22 0x2ffc56285271e02 0x1adc0c28175148a)) (q (w 0xddc07086af1b32 0x1d344f28c1e896b 0x2f743e087bb01f2 0x10742cf86630f2e) (w 0x144452b83ef1442 0xa7413a844e898b 0x7ec0788d631bce 0x11941ee8ac703e2)))))) (q (q (q (q (q (w 0x329c18e4275809e 0x118c55681f1097a 0x3c414f80a7053a 0x109c30a823b048a) (w 0x27543db8275083a 0x1f8c3ed82a50e9a 0x131457b8b230fbe 0x366425a8b970c36)) (q (w 0x39fc35b86af030a 0x148c2888cf901c2 0xcf4636817316ce 0x2ffc56285271e02) (w 0x6161bb8175148a 0x295c42b84270255 0x6160c2859c84eb 0xc6c34a82d51c45))) (q (q (w 0x1d344f281a3089f 0x176431f87d30f9a 0x1f1c70f861b158a 0x3e461c8d9915ee) (w 0x2e5c5b384af0d5e 0x121c240818b1ee6 0x33e40c2846f091a 0x5cc0ba8c6d1cfe)) (q (w 0x3860708377148a 0x3c00c81351525 0x25541ed418596ce 0xdde29285231346) (w 0x154225ac04f121d 0x612262c3db07ca 0x3842b9804f133e 0x267c26241858a4e)))) (q (q (q (w 0x6142b8857313ea 0x61635a80e11ec2 0x16544fa899f14a9 0x1ad40c280e11ec2) (w 0x155c65b406b80d6 0x1ad403541858bfe 0x295c21f885680d7 0x1234258c4b1098b)) (q (w 0x31b473f8a4501c2 0x15f466344e780d6 0x1ac7da451594b2 0x38428a84e68a33) (w 0x5cc6368e7f148a 0x165c07044e780d6 0x33e42f4887c8a2b 0x19aa29fc06b0346))) (q (q (w 0x2ab425e82811a92 0x1f1c027853f1ac6 0x17640d187dd0cda 0x39fc28c827515ee) (w 0x2e5c67c861b148a 0x5cc52c8d9909ce 0x158c0358ac518da 0x39fc28a873d01c2)) (q (w 0x2914664806b148a 0x3842cc806b1cfe 0x46c1a980ec8347 0x5c162803f038e) (w 0x358c31d8aad0ca6 0x38452c804f1586 0x1cf40b98c6d1a0e 0x29140d185251cfe))))) (q (q (q (q (w 0x38fc5bd40ed80d6 0x1cd4076887c8503 0x194c1ee806f054a 0x10fc2248b8508d2) (w 0x175c2fd8af702ea 0x31b452c8bd71a5a 0x149439e827501c2 0x291473f81730346)) (q (w 0x3302076c04f00d6 0x38402784af09d2 0x1ac52281a30a4a 0x7ec156828e8893) (w 0x5d60358b9702ea 0x12f4285811b038d 0x21f44f080a1155a 0x1b043f9873b02ea))) (q (q (w 0x2dec037861b0cda 0x10fc0768469172e 0x1f1c28c844907b6 0x158c39e827515ee) (w 0x68c2928d071cfe 0x5cc52c8d99148a 0x1ac67c80e118da 0x53438f87b281db)) (q (w 0x1cf409a41758382 0x31746708b4d02ea 0x39fc070804f01da 0x1ac52281a30a4a) (w 0x13a461c8b7a81db 0x1234243818b09ba 0x5cc0d1852501da 0x1ac5228e7f18da)))) (q (q (q (w 0x5fc7b4406b81c2 0x1512070c06b0ac2 0x13c4888835068e 0x1ac0de823c81db) (w 0x5d658188f882e7 0x244c51d890b101e 0x1bc03581bd009e 0x1ae40b988f282ff)) (q (w 0x203c0ba88da82e7 0x6f402789131216 0x1ac40b9417580d6 0x357c5ad8b0c82e7) (w 0x6cc69f81830aba 0x140c070418380d6 0x1dda0d1c06b025e 0x28c04e80e10976))) (q (q (w 0x60e03581a30306 0x3b43a885451381 0x5cc35c81830882 0x3b65b385270a22) (w 0x203c46d808102e9 0x1ac0de804f11fe 0x26b4574882482e7 0x23cc0d1c06b037a)) (q (w 0x12ee0d685608893 0x1ac1de83bb1526 0x139c1cd80ec89cf 0x2bc2af81b281db) (w 0xc2c1fa80e10852 0x169c03581bd13f6 0x1dda057c4e716ce 0x2ea430f430b8852))))))) (q (q (q (q (q (q (w 0x1d444d6806b037a 0x149c05786b902e6 0x5ce23c8d58815f 0x23fc485880f11f2) (w 0x11521fac90d1226 0x2a644b4882508f2 0x6e44dd86f90eba 0xfd43a8806b037a)) (q (w 0x143c0d983dd00de 0x60c20e855b0abe 0x149c02780af0d72 0x1ac4273806b037a) (w 0x6b41858560815f 0x2bc094812f0a06 0x2be2738b6700d6 0x26ec59189e70df1))) (q (q (w 0x60e03581bd0372 0x23e404083810d25 0x216c485880f11b6 0x267c057430b91fe) (w 0x2e3a057c6b501da 0x3b600780150032 0x3db2214c0af1591 0x27ac7928a190d6e)) (q (w 0xc8c2b48bcb0eba 0x52401c8b8a88ab 0xc4c57980e5020a 0xdac16a82490482) (w 0xec3b542499772 0x64c5798149020a 0x3db4124815d02c2 0xb0c79086b7073a)))) (q (q (q (w 0x22e44c3845501e2 0xa943638569126e 0x151432a86190c66 0x10cc1f6804f1726) (w 0x29b4337866d0b62 0x2a043ae89f70726 0x1a642eb86fd0ebe 0x22bc5e5876113ca)) (q (w 0x6f40dc86af0646 0xe1c7c5403b80d6 0x189a082c6430d8e 0x19bc33881050c36) (w 0x4161f682b90726 0x4140a4c6af115d 0x1a6434b85e50bc6 0x1d8c54089e515ba))) (q (q (w 0x2da44f4875f0ec2 0x3b45b384290076 0xc8c5ca83ed0ea2 0x2bc5c98b89171a) (w 0x13c0dc81bd06b6 0xee293851100d6 0x1d8c23c82b91181 0x2be1d38969104a)) (q (w 0x186c082c58b130d 0x24ba0c9cb691dfe 0x165c01d424999ce 0x41608289648077) (w 0x6f41c98f4d015d 0x2be4dd89c300d6 0xae44f4847919ed 0x21dc431880510de))))) (q (q (q (q (w 0xec2ce438790e2 0x115635a899e8853 0x14562b9857107b6 0x146601d89f50852) (w 0x2c4c3c2860d0a99 0x259448c807319e6 0x292465185b112ba 0x2a0436387050eba)) (q (w 0xc8c1c98bcb0ebe 0x5740b086d880e7 0x3c415f8f211bb2 0xe411481f303ea) (w 0x261c48e862303ba 0x1da4039858b1172 0x9240278b931512 0x64c65185b10ec2))) (q (q (w 0x2f2c3af8a810d8e 0x147415283230726 0x194c1ce85d70be6 0x1adc327854516ca) (w 0x6ec2ac835b09e2 0x2b2403581bd07da 0x186465186710cde 0x1b1c08286210326)) (q (w 0xce45e5875f1502 0x158c5c6804f1726 0x341c19183930852 0xec0768a23115e) (w 0x2ca01dc5191712 0x1ad45cc40738572 0x163c4b640b38076 0x2cc01d82ae82bb)))) (q (q (q (w 0x3a8c6c1828e8077 0x1adc234806f02ea 0x2ce0358b5f009e 0x216c40783ad1219) (w 0x1d744f580b282c3 0x2d7c0788b3f0756 0xf5c21f84b114ae 0x6ec4e881bd0076)) (q (w 0x242a0f9c04f00d6 0x2cfc537890302c2 0x3e46a482d51ac6 0x12c45ba850b0cd6) (w 0x1f1c1ec84dd09d2 0x27d40f988570b0e 0x6f42cb855913a2 0x1ac02781b90376))) (q (q (w 0x2a468c41618076 0xdac11d8f3711ee 0x24b413a8ab702c6 0x1ac02786b70e7a) (w 0x27dc43b898f12b2 0x165c41489e90eba 0x269c682806b037a 0x13c489833912b2)) (q (w 0x5844d384b1137e 0x1f0c03541618076 0x6ec4e88bca83e7 0x1d9c0fac06b009e) (w 0x8a61c98b470fe6 0x12c468289bd10ea 0x5844d189c5136e 0x1abc2b1803b03e6)))))) (q (q (q (q (q (w 0x27943c180b282c3 0x2ce3ae876113d6 0x2cc0fa86c91009 0x11a4078806f02ea) (w 0x110435b8a5716be 0x6f40dc85110a8a 0x13c293806b13a2 0x7cc0b0859d16ce)) (q (w 0x198c5ee40b38076 0xfbc5aa8a210362 0x18412082708493 0x26ac3fa86230562) (w 0x252c4d98823124e 0x26a2030c3931196 0x18459189851762 0x19c454089e50d32))) (q (q (w 0x29b43af87610cde 0x1ac0de839303ea 0x21b415c87de80c3 0x184438880510de) (w 0x147c28886b70492 0x1ac4e881bd0372 0x2d9c219804f0a4e 0x167401d80b303e6)) (q (w 0xf742d1406182c2 0x2e1449689b111ee 0x110435b8a5716be 0x7cc5b385110a8a) (w 0x13c489895711ae 0x20a42ce852710a2 0x380a059c06b037a 0x1d844f286990492)))) (q (q (q (w 0x20a405989bf13d2 0x147c288803b00c2 0x149c03589d1037a 0x18602781610b3a) (w 0x21ac40e83ad1b09 0x2ce4c18997134e 0x1adc6928f1911e9 0x1b1c30c8b6507de)) (q (w 0x1d7c4de89f71502 0xe4c0fa83ad0eba 0x26dc43a88270ad2 0x2cc030898d138a) (w 0x27440de81b90076 0x5842ce852700d6 0x262a030c6af009e 0x20944dd89b5075a))) (q (q (w 0x12c44e180b390e6 0x6ec4e881bd0372 0x12d20b0c04f00d6 0x11a4479806f0346) (w 0x18401d829916be 0x13c03581bb13a2 0x1d9c4f488248347 0x68c4dd8b230fc6)) (q (w 0x144428f8151135a 0x6f44e881610b3a 0xec035804f0376 0x5445b2416180c2) (w 0x1b1c2ce86190a3e 0x1d7c4de8a810962 0x1d441c981f5075a 0x6f443a8e3b104e))))) (q (q (q (q (w 0xec03581b90376 0x13c488898d00c2 0x267c0b089b7138a 0x2c8c4d6416180c2) (w 0x2cfc1d5876113ca 0x2a540be8d4a8347 0x358c1f885051abe 0x1ac02780a91a4a)) (q (w 0x68c4e0417d9f92 0x5bc4e889bb02fa 0x149c28f81bd02a2 0x1ac0278a230a22) (w 0x584030803b1f92 0x32fa030c061133e 0x58603581518252 0x26ea0b7c0b3137d))) (q (q (w 0x4a43a7417d9516 0x14542ce41a380d6 0x926030803b1f92 0x11945f9850101c1) (w 0x3f2405f8b590d6a 0x115412480610076 0x9260a0806180c2 0x92428a8fc90075)) (q (w 0x1adc09f42718b3a 0x12c635a82488853 0x1d9c1ae81f51051 0x1a6420c87e3144e) (w 0x151465d85d70c92 0x9c401d81bd0a22 0x13c03581bb13a2 0x7c418e890e8833)))) (q (q (q (w 0x279434c85d70ba2 0x1d743b080f90e92 0x26ec23186f90366 0x157c439841913f6) (w 0x27440de81b90d72 0x35ac07085a7009e 0x12c4030853b09b6 0xec7e48b790376)) (q (w 0x9c4288806b0492 0x26b435c818281c3 0x18428880e101aa 0x1ac0dd89d104e2) (w 0x92401d84b1009e 0x92435884b11382 0xec22a82488077 0xae471c8f408077))) (q (q (w 0x315c7d98c5f16d2 0xf4435786cf18ea 0x1ecc1f68b990a46 0x16745ca81b9037a) (w 0x148c5c6806b0376 0xdaa030c03b1732 0xe041228bd919e6 0x1ac736806081ab)) (q (w 0x36ba030c1410076 0x2c12070c52307d6 0x26a455d84790572 0x258c40f89ab1362) (w 0x3b1476c896c8283 0x1d8c56e89bb0bb2 0xe4c58241838756 0x25ac4e289b708f2)))))))) (q (q (q (q (q (q (w 0x6e41c382b90306 0x1ac0dd89d1037a 0x5044dd8825009e 0x2d745f881290362) (w 0x1ad435c855310f6 0x3d941e983cf0792 0x1ac2b181bd0372 0x184291859d01c2)) (q (w 0xae47a040e18076 0x5760ae897e8283 0x60e432858f10c5 0x9265d18dfb0ebd) (w 0xabc138c6b500c1 0x14442f340e181c2 0xf94735806a870f 0x21b220cc03b01c2))) (q (q (w 0xe4c665886500e6 0xe4c402806b0372 0x1ce03581bd0372 0x26c44df82b91f81) (w 0x12c61c98b4688c7 0x1840708e630075 0x2f5c2078e6089b7 0x15d4070803b07a6)) (q (w 0x38445a0450180c2 0x1d844bd89bb13ca 0x6ec4e88073074e 0x25fa039c04f00d6) (w 0x6f4412807308c6 0x26f2039c06b0376 0x271443a89b70452 0x156426d850100e6)))) (q (q (q (w 0x106403085630aea 0x9c403581bb0372 0x20cc7cd883680c3 0x169c20b85ce80e7) (w 0x112425a4229881a 0x3494500806f0452 0x9c4030859d081a 0xec1e983d10792)) (q (w 0x1ac0dd89d101c2 0xe4c03c403b809e 0x149460e819280c3 0x7f457a40799732) (w 0x29bc6a282d903ee 0x23c46af80f90086 0x272c4e682ef0b62 0x1a8c2eb875d13aa))) (q (q (w 0x2b942118fb3054a 0x1ecc5c48b7b0ca6 0x1d7c54086c70c32 0x3b40de81e9074e) (w 0x19b43538bbb06ae 0xcdc5ff85631946 0xe4c5c981bb172a 0x149445781b90646)) (q (w 0x1ac027803b1732 0x246d48b0c81c3 0x414456862301c2 0x194c57286b70846) (w 0x18640b080ed037a 0x1a9c5dd835703d2 0x1ecc5c4852516f6 0x1d7c54086c700f2))))) (q (q (q (q (w 0x158c651866d074e 0x2e4c0dd8b95066e 0x6e41918393009e 0x22bc5cc8bff00d6) (w 0x19b465140798076 0x38635586a30662 0x13c480858f11fd 0x1e635a80788327)) (q (w 0x12bc35382eb0cd5 0x34f43b942298cee 0x1bc04f817f0036 0x327c5af846901e2) (w 0x6f402782290b0e 0x6ec2ac81b90f66 0x9d43e3816100d6 0xec03c873d1f92))) (q (q (w 0x21ba03cc6b70b2e 0xe4c6658a8118aa 0x6e41d58ca30ebe 0xfc438b417f80d6) (w 0x1e4214422980d6 0x10a203cc037009e 0x13c01b807917fe 0x186c5fa40798076)) (q (w 0x242c42d890d0726 0x13c0bf8331066e 0x2b5a0bfc06b0372 0x9c60f681e706ae) (w 0x1e635786b500f1 0x27d45bc85f50f59 0x2b242ba82710a72 0x13c03581bb0b2e)))) (q (q (q (w 0x322c12483a685b3 0x2e745bc8393066e 0x2e6c0c1815d0326 0x165c2b181b905b2) (w 0x9c456485750ab2 0x576027806b0376 0x23fc4078ed91219 0x1e40ae803a8307)) (q (w 0x5745ff82ae82bb 0x10c20aec0790076 0x13c5af8d63193e 0x194a0c9c03b00d6) (w 0xd5c30c81e915ca 0x19b454086a70d8e 0xe4c5e58ca30ebe 0x6f40dd803b009e))) (q (q (w 0x270c2cb856300d6 0x14e42fd81b910e6 0x13c03581bb04e2 0x9262cb80790076) (w 0x19b41c982ab180d 0x1a9c489885b101e 0x9241988baf066e 0x158c0de81b90326)) (q (w 0x1e42948a230ab2 0x6ec138815d1f92 0x165c027803b00d6 0x64c13a82808327) (w 0x3f2411485291446 0x9c42cb815d00f2 0x13c01d806b0376 0x64e01b807912f6)))))) (q (q (w 0x612124cfc91019 0x14e47e48b790bea 0x9c4124859700f2 0x15c4027806b0376) (w 0x5740c985750ae6 0xe6c40641858076 0x249c258892c8327 0x37a124c85d124a)) (w 0xec0c28bff00f2 0x17441158dd281bf 0x13ace6f0bde 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821316506247402456388216608251918),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(20,569517707961641409315949715604),(27,14630510679),(29,16644702303),(30,4706053881015717925517962442309766),(32,128103306305670),(37,66497856824778177679360139),(39,1499231),(40,96768768655499),(47,3166841946425577600608726120151796729356886022),(48,563013732343939101),(49,1035947225669755014),(53,1294431),(57,91280762353409830353567758),(60,16309157983),(70,1582191371073917348503010435743750),(87,76171255940830480071852061),(89,73148867505710935992934456),(91,1049465171377447046),(92,75264044963703209294151819),(93,842269348727054478),(95,8412701705241391390923),(104,19949416080169151672434694),(106,6369216419669188515141291675459601),(110,120410886226015),(111,14631436383),(112,9187523502576551821372),(113,508963937866678289),(115,1094495120471548039),(116,842273747646005278),(117,927828394320977935),(118,119860593451103),(120,133604085973038),(123,2629726),(126,113261375897646),(130,119860592722015),(131,119860392173706),(138,118477903405421912725274630),(140,6752197464743073595422),(149,69823436044572409723961478),(159,117660227911766),(160,4464621029225822101521),(164,1094494570043899999),(165,837771247530205330),(168,1094493471136538771),(174,13960331359),(175,13577312602188029493265),(176,1094493471136440415),(183,623994928667337369485151436856),(185,4612194984014454939665),(186,9297996778344192327694),(188,1080957378722119729),(189,37782916783065480691146781),(190,73148867068832631321124889),(191,41875732781492664725855695408554442777),(193,111230030769542853118722102),(194,14832762975),(195,68916852360328080130695362),(196,981886983952629915),(197,1026937277300465858),(199,981886983952621703),(201,623997044324388190227392987330),(202,43433863667734),(205,7600896314770914394139),(209,8412683685344585080927),(228,80273610948643),(233,873790146729820294),(234,873792345753075846),(235,873796743799586950),(236,124804368777350),(237,17780493412829043520404109742081171490),(238,14905419600110310195234),(239,873791246241448070),(240,873797843311214726),(247,107214464712872),(249,13893132383),(250,1441288228589789213),(252,247607957310063223079140941863),(255,10847144907794660253719),(256,284378443695781939475712581833588424925687930761240602),(260,6826115049276268757126),(265,69823804979453883109982342),(266,599232499111769452597506064552),(267,1035927981128999046),(268,8855274911783164182555),(269,1089990967060324379),(271,65892212976519641683083311),(275,1139543212782157992),(276,972895730904653919),(279,74962330121229603585056975),(282,1441218408795725849),(286,9298248997521618763823),(287,8412526042313250930856),(289,626472924550663518751311913154),(291,837768498281513018),(292,114857251103369096831139898),(293,247605539200129040543652315146),(294,2150183021712667094620374800023562),(295,10994736881380184383498),(300,102266259734699),(301,95669055742090),(302,102266125508746),(303,102266259726474),(306,247606446115881703097323814922),(311,1121529914053157077),(312,136904567079064),(314,76171514199764864320585902),(319,8744666513181148037259),(320,5111783787408652626005326196048072),(324,51680335159311),(330,7674777890848593273003),(332,76171477306276165937881288),(349,2271877479334687806636249575604240),(359,131953275027600),(360,136903694680169),(365,1378131176279400466),(366,1040445325188653191),(368,7896026205551489114135),(374,76473487377727441545355410),(379,14362820694),(383,13873392761837774635061),(384,8966158069548157690003),(385,76171477306276165937889480),(387,1085468127255675049),(388,1026919683100868776),(389,4178636947059403230839384943493146),(401,981897978934190108),(420,601708682971461244880112156866),(426,1121523315305160857),(429,136351858475160),(430,175925618925585),(435,1414224295265525810),(438,932352336927637648),(439,8929075413172348158118),(440,330794342172799683370721218246018749218966),(443,977399330868134008),(450,11585118260682304167978),(451,13959405657),(455,810742502202261534),(458,2515288692006767599849477475942428),(461,16175112400),(462,138551150198940),(463,4665501444231601647912746288169094),(470,37783101309053011734274065),(482,13614120508748389236750),(483,14794739153262386675778),(495,9187573055923462799573),(499,981897980142149678),(502,981897978128883728),(506,76171182000720808625963062),(507,963883583378350214),(508,1035941177416278150),(509,69521130771167260737863874),(510,1035945575865442438),(513,891425031574052344718489354278),(514,1562881575808245820),(516,1135039612819210412),(520,109412682498185),(521,1135044011537080521),(528,51679127093270),(534,119860593524939),(535,113263389532298),(536,119860459298954),(540,72844938756707060769087634),(541,16980508784),(550,72845455400665603111583800),(551,62480003950575349193990899321706831894),(554,1876187),(563,8523413693231168536710),(573,102266997956777),(574,995415378779332754),(575,247613398288011824690650169360),(578,8412670175645416308881),(581,3547423),(587,9187564032778806075537),(590,109411771653779054783848495),(594,2028466291749516060052333485178886),(595,4612194984015461744688),(596,1522263958689046546),(597,1522266157712302098),(600,14020088508102268911645),(602,16241123382),(605,8117553796212875059351),(608,1089990970954121427),(609,981902380739747986),(610,8523391177432659263695),(611,1089990970819895442),(617,11677712430),(620,65894427117316265315844242),(625,8892326058356624605360),(626,5030639288877022623496438497558675),(627,990912328974753887),(631,109415461452963107158966287),(633,8892312542059915460743),(634,824254950485901447),(656,9187505488733838868674),(660,9187568539678377894089),(663,104576695564619044209549341),(664,9187505488733100589209),(666,1094477526137757831),(668,76171514204269013838307544),(672,73450840764777346622742678),(674,8892393607397393498168),(682,309517654766501283884396142621),(705,9335079443521531822237),(706,1139547609419415733),(708,100953791849970842697588750),(720,23757373539),(722,1117027414004367540),(723,1982691),(725,981871590654828571),(736,27505977247535229282107423),(738,117570471193471488694116358),(751,8892371100401084883138),(752,119860593385567),(757,297137347494716228791800496162),(758,132506722099376),(763,1121523314097201318),(768,1117024664621465800),(769,1117024664621465768),(770,1080992019110232232),(771,1117020816129196200),(772,1117024664621220008),(788,8892375604000108069040),(789,968376736571383955),(790,2515288693821595256373964144181282),(792,2072805),(794,102816418201768),(795,138554573168812),(796,131957301805228),(797,138554371711148),(805,15906513073),(814,134702658117778),(816,134704335896755),(825,1675405039931916340),(829,1085489020191482032),(835,9298262511619103187123),(836,136355079839911),(837,1135043461982617780),(840,111225640025567413313937456),(841,32340979549718945017839630),(850,1116992773615460380),(854,12483264570),(863,124531165899530459224408120),(872,10551947481162623344671),(873,12322906976431257542726),(875,3473502),(876,14351864145614343323654),(877,8486466158039661658246),(878,14499438098204019736582),(880,14315123789751604543522),(881,247605539200151558541587791890),(882,14942159955973048975366),(883,15089733908562725388294),(884,15089887040847405711394),(885,3449143),(886,1540282755446235158),(887,750253929316245109633720696846),(888,3547451),(889,309517654286876930768894509116),(890,14362828886),(892,11806753962476375515192),(894,3449113),(895,3514649),(896,3547417),(898,3416349),(899,3547421),(900,1139547610493460696),(904,3514655),(905,43432789884945),(906,7674777876554807623819),(908,14794739135668052885538),(909,7932924197847889428614),(910,3539038),(911,1139547611231617208),(912,411078048925814595148352666896638757109794),(913,1085468127255666827),(915,3187043),(916,28412671598735401207119889),(918,11031603362225638146114),(919,968374537145409671),(920,270242369075757094),(924,62871780463815627174445190),(925,3547439),(926,972895730972352647),(927,30225137972940911122120722),(928,1094492919300546707),(930,16711983320),(932,3383607),(934,3547447),(936,136349642858551),(937,563012082136997935),(939,175929980952593),(940,117269494108169190139822114),(941,80273610948675),(946,15791237168294584082458),(947,3547457),(948,14942313105852063088706),(949,2028448957264014187361744988487686),(950,80273610948709),(951,1026940025743884441),(952,711649014735487006),(954,15052993570294320398402),(955,133050705985670),(956,3023183),(958,3481935),(959,1035945575462789254),(960,842273747109200022),(965,1080944184179867760),(966,7637740263871517638790),(968,3449175),(969,3514711),(971,13356005721448725102666),(972,2842911),(974,3514715),(977,702641815480746012),(978,5030631862443092946351992798380088),(979,80273610948714),(983,3449191),(984,3481959),(985,1135028616763613340),(987,3383659),(988,3416427),(990,264948790558054204299589271594),(994,125903880405126),(995,1884387),(997,1080950780377014302),(1000,1288077325875011610),(1002,297140974382909596262176669748),(1004,3394610777814538117142),(1008,66800715536541482602315915),(1010,64685206127272410331078795),(1011,396364600662482975),(1013,1094475876803010707),(1014,122408203798455938494070850),(1015,423371354281426970),(1016,8486488679886492393677),(1018,2454431560583041301546289728946210),(1019,10551947485560401289245),(1020,1855551773738893372),(1021,3440734),(1022,100949254004974105169363023),(1024,4169319985712931749905),(1029,175925820325917),(1030,623997044324460250020454170818),(1048,684627416971264024),(1102,29058629688),(1103,932325396946477102),(1105,819735405792378934),(1107,837749804301860922),(1110,981897980947456058),(1111,1135026966690234463),(1113,927821796849270862),(1114,932341341542989959),(1115,963869287847886934),(1117,981864992377716826),(1119,981899081869263046),(1122,1135039612819472588),(1124,76171514199764864455123152),(1126,1040449725516931207),(1128,65289927304997658451706002),(1130,15089999657227509891106),(1132,1135006073687965820),(1136,9187505488733436240066),(1140,6308724792),(1156,9187527987483609186358),(1165,9298262516566905512115),(1184,517282369375258677201055587897399556145186),(1208,423381797762678801),(1210,842269349196734606),(1214,30226207906616834150203432),(1251,1094495120471548102),(1255,1026942225639678146),(1256,136351656902713),(1257,2842718),(1259,3383583),(1260,2629919),(1261,1445707159513022486),(1262,6308724784),(1263,19260735536),(1265,19260702768),(1266,3449209),(1268,175929444204561),(1269,3383599),(1270,13872496542763753201752),(1271,3383390),(1272,571996609764109550677930729494),(1273,4464634545523806421080),(1274,14497276099),(1275,3383611),(1276,127558851551271),(1277,74962256293719262832951494),(1278,9335174029561080512725),(1281,96218408665131),(1282,4464621029226762076208),(1284,175929444204591),(1285,3506270),(1286,1292559484488859662),(1287,1080949679992578107),(1288,11806898077660827050040),(1289,101167351095319),(1290,932341891634348191),(1291,1288079525166702606),(1292,11142315338119512449038),(1293,113812742217870),(1295,1396182408629731366),(1296,9150666051479267909830),(1298,1441220604195176496),(1300,14020088512500382261301),(1301,132506722082992),(1304,1121528814205984944),(1305,132506990739663),(1306,1044962122311065775),(1307,3468258128225397555214),(1308,9187505489833484738763),(1310,4612172457768638677040),(1311,15201202603551999328281),(1312,3514703),(1316,3383643),(1317,232760536037143348928926007322),(1318,3416379),(1319,1292566082363932698),(1320,1134987379708313724),(1321,539769061058762446553242501160),(1323,1040449725382910154),(1324,1139536064882999490),(1326,1040455770549117063),(1327,3481903),(1328,252227970566242318),(1332,1026937277300359313),(1333,96768768532615),(1336,9150269640692338049046),(1337,8892141388779454971934),(1338,3383639),(1339,3088727),(1340,28411823044005510452002830),(1341,3800452647788931833870),(1342,9187577558973266985127),(1343,1040432131183337622),(1344,3416445),(1345,1121530462063755417),(1346,9187573042176412975271),(1347,932341891634380959),(1348,14315123807345938333762),(1350,7932924192900087103622),(1351,5111783787408652625982233968566452),(1352,788217356300238987),(1353,14430003350),(1354,932341340804694166),(1356,3383631),(1357,3416411),(1359,9335174030109896622264),(1361,1135022013384884302),(1363,2744607),(1364,1139543210836205744),(1365,1044962122311327951),(1367,1044962120432017583),(1369,1040432130981970062),(1370,69521130771167260804972683),(1371,138548934582331),(1372,68725785362461),(1374,133053390487613),(1375,13577366650333038239821),(1376,15503745190),(1377,1085481321395232934),(1379,13208413754460270542886),(1380,133055538380895),(1381,3468240113826888073230),(1382,842269899086766219),(1383,932347939015483531),(1384,9150670557827942449320),(1385,8486340030308973068315),(1386,51679127060494),(1387,16711983288),(1388,58639802162356030908260511),(1389,132505715417264),(1390,3481969),(1391,1040445877024571527),(1394,833263249520951440),(1395,25568968760),(1397,544992735825428536),(1398,138554371571884),(1399,1445688469694595098),(1400,270248416993755162),(1402,2028404384168011861222355525255174),(1404,6862832853051513225232),(1405,114859759865078813505060924),(1406,11142315338119445266446),(1407,6789226075725338370219),(1408,270242369075757070),(1411,936862532081139847),(1413,21476286524),(1414,837765749099577482),(1415,1445688469694529562),(1416,270248416993689626),(1417,562982392772771866),(1418,1116994973847191595),(1419,4612194982365254606896),(1420,8892357580805304344770),(1421,8486479672687237652682),(1422,932325396946477086),(1423,309519165923766777377276010522),(1426,8966158070098450620623),(1427,136352528539703),(1428,9150688575523980214422),(1430,3481963),(1431,96218677321870),(1432,10551960991960700018710),(1434,1085481323139809415),(1435,13577348635934797389872),(1436,13577348635934797389871),(1437,132505916866767),(1438,119310837670039),(1439,131953073455153),(1441,131951059410991),(1442,1396207697464320022),(1443,14020088508102268911676),(1444,8892141388778314014750),(1446,118211393167510),(1447,8412683685344585539734),(1448,13577366650333239574576),(1451,114363102093451),(1455,936862535503962271),(1456,1085485721589465289),(1457,1080963428250878096),(1458,74962293209726508034818248),(1459,1026940026482163906),(1460,1080983771161690207),(1461,119861331779735),(1462,824254950418817166),(1463,1121521666105114818),(1464,136351858401432),(1467,76171514204269013838266580),(1468,1026942225773822146),(1469,75264635363109006095352008),(1470,616566683083077915697698963595),(1471,1914089222441615402),(1472,138554640228553),(1473,532376785629993634439898587275),(1474,132505044336838),(1475,8486326530506415587462),(1476,125908712800351),(1477,2028404386284037923462673126735878),(1478,1117012568180719711),(1479,8043708237934213775455),(1480,1085492868750647490),(1481,981897980679020598),(1482,981897978665754648),(1484,119861130412127),(1488,32340979549718945017864218),(1490,8597223194671640666322),(1491,4462655056206179551408873255616652),(1493,1121528812326559913),(1494,8892357563211104788625),(1497,1080983771698561119),(1498,1288079525166702614),(1499,1094495120471548054),(1502,8154384215269987958920),(1503,1288077324264357913),(1504,8892357585203820658882),(1505,423388948615282714),(1506,481935743771099215),(1507,100615380738099),(1508,136903627784342),(1509,175930249510941),(1510,1080982672120594589),(1511,1121528813870252208),(1512,571997214079711165617330774162),(1513,113650834045464184061886489),(1514,104576031414278396255133725),(1515,9298244508218461757648),(1516,355817359065563153),(1517,10551960980964509982742),(1518,1040449725517127830),(1519,62871780463815627778539664),(1520,9187564044322335940742),(1521,936862535235395729),(1522,1085494518957400233),(1523,1035925232752582790),(1524,3407966),(1525,423371354281492506),(1526,423370803921633306),(1527,423369154989801494),(1528,118761685926023),(1529,114363102478471),(1530,616559428347343398083389521968),(1531,132505044336775),(1532,6308692016),(1533,69521204589670402503540930),(1534,75264635363109006095343816),(1535,136903963369680),(1536,569518312424587249826945130696),(1537,8486331036855090659496),(1538,569518312424587249826945106114),(1540,15906570445),(1541,153824247044126197521193770264095659122703),(1542,76473745672681269380055234),(1543,247605237042488138627654451218),(1544,13208413754460270772294),(1546,1121523315976634537),(1548,70126220951341723301773506),(1549,1040455772629557383),(1550,1121530463808970968),(1552,1080992019110232231),(1553,972895730301067423),(1554,12765561280205473407007),(1555,68725785452592),(1556,1089990971021205705),(1557,75264118741673954950840514),(1558,1121530461929537689),(1559,11437373169657520209951),(1560,981886983818403975),(1561,69521167687175055829696706),(1562,16979836958),(1563,145657470096019569166547312004427082432546),(1564,1040450275608510671),(1565,1121528814205984976),(1566,1288072926217846801),(1567,37782916774041237999403034),(1568,118761684787223),(1569,8043492043707663343646),(1570,10589516580176809099289),(1572,4612194984016132948048),(1573,118761684885527),(1574,114857140314817161924935740),(1575,508963937866678320),(1576,12765709898993713274909),(1577,72846340947968885301567633),(1579,8929206035155875692742),(1580,132505110683753),(1581,1121523315976626377),(1582,8929206035155875651785),(1584,132506990485680),(1585,1121523865262686420),(1587,1116992772810154000),(1589,1040450275608019079),(1591,27649310768),(1594,8929264583050610270409),(1595,127558852821063),(1597,8560329705972183711912),(1598,8929061901822569136274),(1599,8929264565456209174663),(1600,8523422700980246069390),(1601,136905574121529),(1602,75264524556531677361733805),(1604,70126220951343373106135234),(1605,9298280542513911234761),(1606,175930249535544),(1607,175930249535536),(1608,1139547610493149365),(1609,1121528813668868272),(1610,842273746773524627),(1611,1121529912375042229),(1612,1139547610493419733),(1613,1121523315305275561),(1614,14295613486),(1615,136903627743435),(1617,563013731270230072),(1618,10551960978765486702617),(1620,114363102224523),(1621,133051108499513),(1622,15089945614031377539106),(1623,1288077325875011598),(1624,6368924221690545855929420603539496),(1625,7158165463545855164550),(1626,1026942225639629000),(1627,8855486620551492485288),(1628,1094493471136735379),(1629,1135039612819472587),(1633,12765628834750780792858),(1634,10551947485560669921311),(1637,1135039057962598461),(1638,133606837706953),(1642,1044962121035997319),(1647,1121530463137489065),(1648,8966090515553747280019),(1649,1135041812513890484),(1650,1117024664621359281),(1652,116009685147786),(1653,972895730904776839),(1654,118210788794518),(1655,423388396711567382),(1657,8043708243427744768027),(1658,4612172457768705810480),(1659,11843372707404541722672),(1661,123615100291544634567647238),(1662,175930250043445),(1663,1711543788650594357),(1664,14315123789751940145186),(1665,562982392235900954),(1666,1026942224498704541),(1667,8412688189493700214941),(1668,175925820301337),(1669,9150404814659709632569),(1670,1085463728873414795),(1671,1085463729074946190),(1672,12214550582),(1673,932356186829086859),(1674,132505044336782),(1675,981904030141407378),(1676,8486322025257252274310),(1678,837766299459616934),(1679,12214829110),(1680,139099765039242),(1681,1044962122311000233),(1682,936862535235526815),(1683,981898531508961418),(1685,136905573933240),(1687,1040428282691272873),(1689,94905289007702009469853725),(1690,1288079523287638030),(1691,968388282986668167),(1693,7969961822627082592394),(1696,270248416456818714),(1697,2176963526166969524246),(1698,247724370334785558),(1699,8929206034605582499975),(1700,873796744135131270),(1702,4665494015382181712954255909929094),(1703,837765749099683982),(1704,2176963519569899757590),(1707,16616688737389691836617105506075492358),(1708,4612194984014522048529),(1709,1040432681274695830),(1710,4612109406824099602463),(1711,7158124910807975280774),(1712,113812541137055),(1713,7933036814229268979851),(1714,8043748777478558138458),(1715,175925820260381),(1718,4908912642396202648349303235002568),(1719,1040455773166624934),(1722,981870484633411611),(1723,423364756406353958),(1724,125908511481958),(1725,8412692696942356586638),(1726,1117024664621359272),(1727,131957033476281),(1728,1044962121573064870),(1732,128107534688406),(1733,96725208226832052948164622),(1735,127008760782983),(1736,1441220604195102737),(1739,963870386017198219),(1741,7158165463547197513866),(1742,16616688732437931716369072554770653190),(1743,1135039611141693582),(1744,1121528813870399654),(1746,113813010899089),(1747,9150422813659485626426),(1748,118761685573767),(1749,121510666264714),(1750,1117024664621293736),(1752,4908912641489139218137072927146134),(1753,6752314571529672384654),(1754,576949579437753854169768378502),(1755,1080981022584717456),(1756,8855428066060157960336),(1758,8080547694432385982598),(1759,1134975281925840971),(1760,1103483076057931942),(1761,6752183951195412414550),(1763,70428415467721786926940354),(1764,8929061902373466046630),(1765,14765719633),(1766,128104850071694),(1768,981898531710288010),(1770,1121514518809747640),(1771,842269899086880907),(1773,51681006321693),(1774,131957301805227),(1775,563013731270197277),(1776,153825742750172195952898288667683769876514),(1777,1049448126799470726),(1778,128106460790951),(1779,1067455378080784550),(1780,130305752514731),(1781,10603937822),(1783,76171477306276163790143656),(1784,13208337187767973437478),(1785,16175112368),(1786,9298194954321929101383),(1787,599232500292500697545736077446),(1788,101167351849095),(1790,75264635363083714307678358),(1791,569518312424582741825109966982),(1792,69521130766643865874161798),(1793,9298276032309361516649),(1794,1080981022718935184),(1795,58639691477383589835980938),(1796,9150404802559846350878),(1797,932341339932188702),(1798,936862533691826311),(1799,1121523862846480534),(1800,1117025763930808425),(1801,4624869764775942602002249773301894),(1802,16711983319),(1803,107214665932886),(1804,1080961228892078239),(1806,13355924648408021327914),(1807,616567590663134074275762970824),(1808,1085481322938753183),(1812,968375087236792473),(1813,8412710712440646025373),(1814,133052987965608),(1815,124806650757288),(1817,8412557571359201657000),(1818,1026919682631073959),(1819,1135041812513841332),(1820,1089984369185923153),(1822,1089990967061094493),(1825,13872496542763753201720),(1826,896317493198766215),(1827,68915671629080378624770198),(1828,68915671629080378624761991),(1829,133056410730662),(1830,842269899086995622),(1831,136903225057464),(1832,1085481873164337325),(1833,7932924197298468274200),(1835,936862535571259531),(1836,1040432681274720431),(1837,9298280542513306992820),(1838,8523364137141049614495),(1839,1121521114201645228),(1842,684615870421245976),(1843,86446239585475346231975950),(1844,4612194984015260000273),(1848,32342160285471893740576790),(1849,139098019938438),(1850,1089984369185382415),(1851,963853886832238615),(1852,837769589873303595),(1854,711654509138894875),(1856,6862891406993494630427),(1857,7896044219949998620695),(1858,963870386016215063),(1859,1121528813870317752),(1860,810742502202146832),(1861,1035926881885814886),(1862,1089950277815230479),(1863,3948013091778682150929),(1864,1089956877838016539),(1865,1085495067438088337),(1866,1094495120404390089),(1867,100949106358957323512569887),(1868,11437373169657520111647),(1869,86441664356074460052430873),(1870,175929444237359),(1871,175925887426585),(1872,623997044361407791257462661287),(1873,91282385702865980080119822),(1874,11807051172558286553136),(1875,66526762164272),(1876,58639691477384140665700511),(1877,1085463728873529489),(1878,12322888959833724805134),(1879,37783101309054662545375249),(1880,5801308950768048777645504607141935),(1881,7895918079570966880271),(1882,297140974678129560683559657506),(1883,1010195646232350740450671951938),(1884,1040445877024596103),(1885,4612194984015730294826),(1886,932341891634380939),(1887,7637789816663504404615),(1888,824255500577259655),(1889,16241877082),(1891,117570471175457090184601610),(1892,1121530463808970936),(1893,136905573728409),(1894,76171514199765414411894955),(1895,132506990280849),(1896,8043744286519219970071),(1897,15571148995),(1898,75264598474125008059375810),(1899,6863008500583537827867),(1900,1657386792259280913),(1901,122406174417886809864421391),(1902,96768768655375),(1903,63145347823023719496319548222385512474),(1904,1139547609419653304),(1905,1035948325181448397),(1906,544997683627483183),(1909,623997043402050974995499638963),(1910,1049465169229701263),(1911,702611574951075868),(1912,8412706208291061620930),(1913,96768768688143),(1914,1022417731935420554),(1917,1121529912375025817),(1918,75264044819568778020069511),(1919,1080977168656080974),(1921,1288112512663248927),(1922,8523269561548874842287),(1923,111226488629851195231830032),(1924,55617339620464475131740191),(1925,1139544861982818365),(1926,1117005969499996217),(1927,62128715694127),(1928,1026919682966642856),(1930,34156102417216046910119953),(1931,1116994970222714923),(1932,777502516148421481818412220463),(1933,1080966172666880043),(1934,86447494243346119557873678),(1935,7600896314764337471503),(1937,708177872398634426966338822175),(1938,8043708236831480209423),(1939,747788327321254800621033611302),(1940,10551929455767118389273),(1941,9298140900131283918875),(1942,72846304009446391815987376),(1943,11584825526706189361181),(1945,708167595791243879978815971350),(1946,1022435325195247754),(1947,1135009369000632363),(1950,74055635715979087561023695),(1951,1040450275608486038),(1953,4464621029226762141752),(1954,8412692695292820635790),(1955,133600864059416),(1956,8043618117555973234715),(1957,8043618171433854951451),(1959,616566985941969825737838313646),(1960,86446239585475346231975958),(1961,1040455771018895529),(1962,940906973449409311594649436220),(1963,69822624248208381566926986),(1964,69823878766430176404488331),(1965,564565947583138956581314691216),(1966,932332544376094859),(1967,1067478468093370536),(1969,9150269686874108518416),(1971,614091408353108351236677763128),(1973,9297861642867312123931),(1974,8043618171438351753274),(1975,8486484108109022879815),(1976,1540348726613663766),(1977,73450656225275166661820566),(1978,571997215260455925765106925736),(1979,1040432681274704047),(1980,114856882069391936083296316),(1981,1010196855453372303454191026242),(1982,8597020504648110669993),(1983,623996742093014339266683461804),(1984,111230104191694040954888240),(1988,594277112177051979172974813214),(1991,65894058065276871328915478),(1993,7637776301465502171283),(1994,74054823978158554413744268),(1995,51680804986897),(1996,16241877116),(1997,91279507839653695482691598),(2001,30225248662412552969740306),(2002,8043618173089632895114),(2004,4612167936026331176986),(2005,1080965627274166416),(2007,1089990971021189321),(2011,11585361481450796834863),(2020,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29d427d810900e5 0x2adc41b407393d6 0x1d741d583a9066e 0x128c13a8b3f00e6) (w 0x1bc0d781750ac2 0x1194234813f07ba 0x1ac435c8fc907f6 0x13c1388a3916be)) (q (w 0x1ac0de81bb0372 0x14cc2888bff02ba 0x169c01d81850b3a 0x22b201dc0df00f2) (w 0x11bc0a040738bc2 0xe452940798076 0x50c31086230a3a 0x58c0728613028a))) (q (q (w 0x2c4c33e83130b3e 0x193411d80130ba2 0xa8415184390586 0x350c0f882d505ae) (w 0x2e3c07c81b11aa2 0x2fc428588ad073a 0x58425786b717f6 0x124c5b3804f1726)) (q (w 0x132424f83ed1732 0xec5c480ed1722 0x6ec5ca81b90646 0xe6564806b115e) (w 0xe41f380d500e5 0x1d844fb87b70dfa 0x2e3445781f50eba 0xc8c01d849f07da)))) (q (q (q (w 0x6ec3a8835b0372 0xe60278b9300d6 0xe4039c6af1591 0xae467b89e88073) (w 0x6f41f6875101ab 0xec237806b0376 0x35206fc04f1726 0x22ba06ac03b08de)) (q (w 0x41401c8b6901be 0x6ec035403980e6 0xf7c2578c2a81cb 0xd5c35541418a4a) (w 0x307460a85ef0d06 0x2e440a08ac88287 0x41401d80d516d2 0x6f41f680ed1712))) (q (q (w 0x3945ca806b066e 0x13c5c98b990072 0xe403988ae8073 0x126406f8b688073) (w 0x2e6461481490076 0x1ce01d8039020a 0xcc435780d5115d 0xfb40398e4f1852)) (q (w 0xe424c849b16d2 0xe601d8b99020a 0x19aa039c0791351 0x5ba03cc4dd09d2) (w 0xec01c848f091a 0x313c0598e0281bf 0x274406f88250572 0x123c246846f009e))))) (q (q (q (q (w 0x2ce09e803b0072 0x12042dd8d790691 0x17a06fc1f30076 0x1d7c0fe81f70e0a) (w 0x7d4538856902c6 0x332c4c489ab124e 0x26644388823137e 0x13c48688cb1296)) (q (w 0x17e03581b9027a 0x380c06a8073136d 0xec23782b9189e 0x1ce027813d13a2) (w 0x209c40f85d9089d 0x1d244f28073101e 0x17c37c875d0ec2 0x123403581b90d6e))) (q (q (w 0x1f1c01d8039091e 0x3e4027813d13a2 0xec0c58f73095e 0x17e01c80df03e6) (w 0x266c40e833d01a9 0x268c4838997134e 0x123c246804f00be 0x38a02fc03b0072)) (q (w 0x200c42589d10bb2 0x3dcc090884f108e 0x1234237806b009e 0x37c0f9803b091e) (w 0x1cc0dd884480e7 0x17e01c805f00d6 0x8bc03581b90165 0xe4246805f0b4e)))) (q (q (q (w 0x1d441d6405f8076 0x212441a88031096 0x6ec41588511082 0x1234035804f0372) (w 0x17c01d8039091e 0xe424689ba80bf 0x2ce70880738076 0x313c06ac2b91049)) (q (w 0xe4247846f0166 0x169c11780730076 0x274401c848d0d5e 0xec027805f01ca) (w 0x1ce359897e80bf 0x17c059c6f5027d 0x26ea02fc037009e 0x377c3368bfd01be))) (q (q (w 0x21c44258569066e 0x243424381b90376 0xec3a2848d009e 0x2a8a071c06b0a4a) (w 0x11444c480e30876 0x17c01c803b091a 0xcc41528c4e81c7 0x173c3538b830bae)) (q (w 0x4ac2d38f3d0426 0x1ac02783ef01be 0xec0f9822908de 0x38c02f85250072) (w 0x26a4734881e81bf 0x123c4c2886d1362 0x1ac01c803b0372 0x20aa076c0df01c6)))))) (q (q (q (q (q (w 0x27a41d483370726 0x11bc5a887d30ece 0x3272082c2b90076 0x35140f881fb16fa) (w 0x4860358a5110a2 0x261c437856902fd 0xae409081051092 0x12040d18229091e)) (q (w 0x38c03581b901ca 0x137c28580f90cda 0x123424380df16f6 0x14940f987450316) (w 0x3b401d803900be 0x186c19b806081db 0x20844148803100a 0x6e4072848f01da))) (q (q (w 0x2dec33680e300d6 0x14943a2848701be 0x17c01d8039091a 0x121c06f8e1f096a) (w 0x7cc3a2818b091a 0xec01c805f0a4a 0x1d140c580df13fa 0xe4246852503e6)) (q (w 0x1aa02fc05f0076 0x10c423640618372 0x184734886481bf 0x12345d9848f102e) (w 0x25bc4bb803b0072 0x4fc039803700be 0xde027803700be 0x7c4151823d1939)))) (q (q (q (w 0x6ec0de839314e2 0x21cc01b86b500d6 0xdc35a806b0372 0x15842178059096a) (w 0x1ae407c81ad0362 0x2e4425686b50a16 0x1664273859b0926 0xe603580370076)) (q (w 0x21c202fc6b5006d 0x27440dc8039015e 0x17c027806b0376 0x270a01cc05f133e) (w 0x142201cc03900be 0x356449440618816 0xec2378825136a 0x1ae403581bd00e7))) (q (q (w 0x17c01c8037015f 0xdc358805f1386 0x121c0f98b788073 0x117425d405f8076) (w 0x2d9c256850b0a12 0x120403581f307b6 0x17e02f803b090e 0xdc22a8039006e)) (q (w 0x2de474a84128073 0x27d43a2803b0aea 0x50c1ed40e38a4a 0x6b42b08c9f0942) (w 0xec0278c2b0a16 0x3943a2805f13ea 0x1ac29280e3037a 0x27d45c889ba80bf))))) (q (q (q (q (w 0x104c02f84ad0e8a 0xdc35a85a70076 0x2ba071c0390a4a 0x2be07180370d6a) (w 0x214415c8337189d 0x38c05789131052 0x17c2568b770bae 0xec237804f0826)) (q (w 0x1ad42d380e50e8a 0xe42928037037a 0x37401b86b100d6 0x25341ed4039806e) (w 0x1cc4e1404f9336 0x123401b86b51376 0x1ae401d8039091e 0xde01b86b1006e))) (q (q (w 0x340a01cc0a50365 0x3a9c4e2892b162a 0x194c6f282a50546 0xee01b831517ae) (w 0x1d4401d817917f1 0xa8c185403b806e 0x194c2a08de5054a 0x143435b86af17ae)) (q (w 0x29242a48f2680bf 0x7c41d5875d13d6 0xca419784d30662 0x17c1fa81791566) (w 0x143435b85630076 0x161c1eb86670946 0xdc357850b09ba 0x261c7928a188077)))) (q (q (q (w 0x292454085490492 0xdc3ae875f13d6 0x282466583a280bf 0x134c5a1805f80be) (w 0xcc42a08de516fa 0xec60e86a70d46 0x2402a8c0907f2 0x137432d818d0b0e)) (q (w 0x142c28684a3097a 0x6f40d781ad0f66 0x1abc2b181b90376 0xee01b81550d6e) (w 0x107c12283831495 0x208440c88291022 0xa7c26982ab102a 0x242a035c037054a))) (q (q (w 0x3c6c3f740739d4e 0x134c15689271996 0x2be01b82a5053e 0xc744a3899503f1) (w 0x1fbc10f86eb048a 0x1a4a06ec0370ff6 0x23fc485880f0102 0x2c7c43a40dd81ba)) (q (w 0x38e4db89c5137a 0x242c42d8b1f1219 0x330c4c740e59226 0xea076c9b912da) (w 0x1ac7d4403b8b32 0x1e9c528816309a6 0x229c0ea87a31abe 0x6c4094812f1aca))))))) (q (q (q (q (q (q (w 0x2f143d34105806e 0xbc090c8b31176 0x14340d984a3097a 0x1adc35781050a16) (w 0x6e401d8563037a 0xeac11d8b0e820b 0x10fc329805b054a 0x2adc2cc8c090896)) (q (w 0xa9457783aa8253 0x1a2403c805105aa 0x161c26e85090b8e 0x1ecc6e686070252) (w 0x2adc2cc839b17ae 0x9fc12c41298d5e 0xa94035865300b2 0x2adc09484d301ba))) (q (q (w 0x166435b86af0ac6 0x274c66140dd806e 0x247448c8925025f 0xdc35b856301ba) (w 0x4fe7b5898e81bb 0xc4c02d82d506cd 0x3cc225843f0287 0x50a079c0110b0e)) (q (w 0xf54275842d00da 0x373415f801301e6 0x3ce21f842c80db 0xb2c13d827300b5) (w 0x1864329823300da 0x1d7c4fb8a810d8e 0x328c1d3866d0eba 0x3cc2b18ab7027e)))) (q (q (q (w 0x2f2a036c39b17ae 0x1b4496885d01ee 0xe742cc89d101ba 0xdc1ad86b70d5e) (w 0xdc55b88e880db 0x21741d6892681bb 0x24744928811125a 0x274403680dd01ef)) (q (w 0x1abc07c81310362 0x1b60dd81bd0d6e 0x27dc50c80731e31 0x2adc1d1875d13d6) (w 0x3a9c4954073806e 0xdc03980dd91f2 0xa943298b4280e7 0x29820a1c9d100e6))) (q (q (w 0x2f5c19881f11686 0x50c2a08329065e 0x3c42c383d71812 0x137433383f900de) (w 0x142c28681b31522 0x6f400486b700da 0x6ec2cc86af0f66 0xdac613813e80db)) (q (w 0x2adc1d1875d13ee 0x2ae442e4143806e 0xa9411d8143125a 0x1a9c329805b0662) (w 0x161c32d8c090896 0x3cc464814117f6 0x1d142cc86af0f66 0x1adc01d810500da))))) (q (q (q (q (w 0x9ec1694143806e 0x52602d829f165e 0x3bba0aecf55130d 0x2a040ae854702c6) (w 0xe9c3ae875f1492 0x33cc09f85090946 0x19e43518b110b96 0x2a141168357042e)) (q (w 0x2df40a4823b04a6 0x52601b8ab70012 0x16c437805d0331 0x2adc588823b048a) (w 0x21bc5a3887080bb 0x17409f815d02c6 0xe943af87051502 0x2adc0a480f1167e))) (q (q (w 0x1760de80f7037a 0x212c4018173106d 0xcdc4248851107a 0x158c0a183f500ba) (w 0x1ecc0de80f30d6e 0x41403681bb0d5e 0x57c410405d8076 0x2c0456e82451e36)) (q (w 0x2adc67983a50ec6 0x175c5a1805f01ee 0x1a9c3518c1d0662 0x3c4251865b07f2) (w 0x6c404e850b0a1a 0x1adc2b1805d00de 0x1abc3d981bd0012 0x17601d810500da)))) (q (q (q (w 0x196c1fc85410d45 0x174098850b0a1a 0x414004803b00da 0x57201dc6af0f66) (w 0x2a6c076805d8a92 0xea02fc0371502 0x379469d403b8372 0x17546048b6480db)) (q (w 0x142426e86630b0e 0x3c61cd86af0f66 0x1cc44d808b12d9 0x158c4e88ab71946) (w 0x46c33686b701fa 0x141c335868b03c2 0x1ecc1fc85c700f2 0x35242cc839b17ae))) (q (q (w 0x37415280330d5e 0x161c6048653054a 0x35241fc85c700f2 0x1b407887b30066) (w 0x1664357839b17ae 0x1ce01b86b70076 0x30245b28c6b0241 0x128c25e84dd0b0e)) (q (w 0x1abc3d985630a16 0x379c32940dd8736 0x2c3405680bd01e7 0x3c406e803300e6) (w 0x2f5c03686b70076 0x1ce2cc86af0736 0x170206ec037184d 0x226c4b6898f1e6e)))))) (q (q (q (q (q (w 0x29ec49140f181ba 0xdc0788f1f11f2 0x71c77e80ac81e3 0x134c58682bf058a) (w 0x194c35382a501e2 0x161c5fd8c090cb6 0x1cc0a088c90bf6 0x1adc1cd8bd700da)) (q (w 0x166435787b30076 0x35144284073806e 0x274455b8ca31226 0x7a412e829f054a) (w 0x19ac03c866d0d16 0x142c07c8d490236 0x74c1fc84bd0b9a 0x2c340f88d3b1b52))) (q (q (w 0x1adc35787b30ac6 0x38c0578ea681e3 0x2adc7048d7501ca 0x3c407e825f006e) (w 0x1adc01d86af0ac6 0x274c29740af80e6 0x2464492892d10ba 0xdc071c881123a)) (q (w 0x3de01b8e0881e3 0x16c43c382210e31 0x12a46478cff04c6 0x4161d386c5099e) (w 0xdac06981cf01da 0x2a0402f875d06d2 0x1c2c4eb8a4d1536 0x2adc07b8d751cce)))) (q (q (q (w 0xdc35786b701e2 0x2bc090c06f0237 0x1abc2b184f101e2 0x2be039803b0d6e) (w 0x275c4c386d112c9 0xea4681875d048a 0x3c6c19b8b1081e3 0x2d0c15681c51096)) (q (w 0x3e246ba80e501e2 0x3840368b0d01fa 0x274c076406d956e 0xdc03680e5827e) (w 0x3c630d855480db 0x218c4338cc310dd 0x293454d836b0712 0xdc6ba8f510e16))) (q (q (w 0x214c07888948287 0xdc44588871126 0x1adc357806c81e3 0x734069810480db) (w 0x2adc1b5805f06d2 0x275c3ae8a81149a 0x35d473380d38e16 0x3c72082c03701e2)) (q (w 0x52609f80ed0f32 0x13c4036806f020a 0x20da036c6b70d5e 0x1e7c0e2848b194a) (w 0x3c545ea815d9022 0x249442e892702b6 0x220447c891d1232 0x158c03980af00da))))) (q (q (q (q (w 0x1b601b86b70076 0xdac647823b00d5 0x1c2c4eb8a4d0eba 0x3c3461e8c6680d7) (w 0x399c07584d30252 0x1adc0c4856300d6 0x1abc55b80f71aea 0x1f842c34073806e)) (q (w 0x2c4426e80af8476 0x1cc0e289d111a2 0x1abc55b80f71aea 0x158c07280110d6e) (w 0x2bea039c0370d5e 0x1c2c4eb8a810eba 0x1abc55b80f71cce 0x1cc0378149006e))) (q (q (w 0x166435786b70ac6 0x143410486a680e7 0x23245fd83f90cb6 0x38a094c39b0d5e) (w 0x1abc3d9812900e6 0x2435b803b0b32 0x1ce01b806d0022 0xe9c786807f18cd)) (q (w 0x142c251805f0ebe 0x35d40358f5101f2 0x1d7a071c037156e 0x23441d384a300be) (w 0x46c07181c513a2 0x1adc35784f1156e 0x17202fc0f11aea 0x1d544fb879d0fd2)))) (q (q (q (w 0x17a02ec03706d6 0x13c409080110ac6 0x1abc2b180e50ac6 0x280c02e405f806e) (w 0x142c28684a31bca 0x3ac7a884d301f2 0x2adc0788d7500d6 0x2bc02e406b806e)) (q (w 0x234402ec4a309ba 0x414070806b038a 0x1abc2b184f1156e 0x35d402f80110d6e) (w 0x13c4082806f01e2 0x214202fc6af0ac6 0x1f644148101038a 0x21dc4df841f1e2a))) (q (q (w 0x244c4dc896d131e 0x1abc2b1805f1136 0x14bc0ad815c80bf 0x24b442e89271e2a) (w 0x23e448e8919124a 0x1b4039805f1102 0xdc01d86b70d5e 0x199c344832e80bf)) (q (w 0x22ea035c50b0a1a 0x1dc43d388b31ce2 0xcba036c0f90266 0x370c33380739b52) (w 0x32e4278806d0a16 0x224c73e812e815f 0x38e01b888b110e 0x3f41228201130d)))))))) (q (q (q (q (q (q (q (w 0x34340e340e59aea 0x1c145268a8101ca 0x3d440a1870b0476 0x1ac07c812501c6) (w 0x18f405783150d5e 0x4940e340e3806e 0xfe4009850d092e 0x5044648c970bf6)) (q (w 0x1abc1cd8bd70012 0x39c44c740e58b32 0x3e444d89b912da 0x2f5c072806b01c6) (w 0x166435787b30736 0x158c01d805f015e 0x3e402e850a81c7 0x41403780d31ea2))) (q (q (w 0x1abc2b184f1156e 0xdc0788d750d6e 0xfe202ec563015e 0x1434269866714fe) (w 0x122c07c8f230a16 0x3b420f879f0fb2 0x26e44b6898f027e 0x24071805d1136)) (q (w 0x1ecc01d8563015e 0x17601b805f0d5e 0x220403580f9034d 0x1ca035c0370d6e) (w 0x2fec45386670266 0x2f5c03588c901ca 0x248465c85990d5e 0x122c3f482490d6e)))) (q (q (q (w 0x56c5ea879f1492 0x247448c892510ba 0x158c02f805d1102 0x1abc3d9803b0d6e) (w 0x3ccc1c18e0880bb 0x36a40158b0d01fa 0x1c7409a848b0012 0x17e428480f9097a)) (q (w 0x2f5c682840f1b12 0x16640e081c30736 0x1adc01d805d0d5e 0x3e43ec405f806e) (w 0x2e4420f8bd71b12 0x26e44b6898f1a0a 0x158c02f89a71136 0x1742bd803b0d5e))) (q (q (w 0x22540b9880680bf 0x265a035c8871126 0x1ce4c189611ce2 0x205478682b91479) (w 0x2062057ceff12ce 0xdc6778ad500fe 0x3a8a057c0af01a7 0x3ccc5a1870f14be)) (q (w 0x11ec071c0fd01d6 0x1aac351867906ae 0xdc35b83eb081e 0xac58680e281cb) (w 0x4d462d80091b52 0x39428484bd0cc6 0x3e40398d05015e 0x1ac0e086b70ac6))))) (q (q (q (q (w 0xec02f805d0386 0x4044224073806e 0x1d441d340af920e 0x1c743b3838307ea) (w 0x103c68240e3806e 0x196c07187450d46 0x70c039850b0a1a 0x1adc02e86af0382)) (q (w 0x2f14449407380be 0x3e3a071c88b110e 0x1522069c03701a6 0x20a2072c03702da) (w 0x20a2078c1c31002 0x5b407840fd80fe 0x25b44c789bf083e 0x1cc078c89b1372))) (q (q (w 0xec02e86af00be 0x371c2518bc480bf 0x158c5c88b8117ae 0x341449289190af6) (w 0xcdc39440739242 0x20dc40882b90202 0x249c01b81c10386 0x23e448e891900e6)) (q (w 0x1adc357805f1102 0x39202fc05d0076 0x38a039cbb50f32 0x142407c84a301a6) (w 0x2f5c682840f1b12 0x158c2cc81c30736 0x265c0b9881c81c7 0x13e683804f12c2)))) (q (q (q (w 0x20f415c83471479 0x3bfc4b3881512d6 0x26cc1c18940820b 0x1d744638995136e) (w 0x275c1da841f1502 0x2ed403987d90e16 0x208c1c18b468237 0x122c3f48c3d1042)) (q (w 0x128c072879f1492 0x5b408d80f90a16 0x20640b9898881cb 0x414072811b930e) (w 0x28f41988f0881cb 0x257440a83830572 0x3a92082ceff12ce 0x1d744d988210572))) (q (q (w 0x2ed43ec89d7083e 0x142c6ea80f90662 0x1a8c07c8d888243 0x484251865b00e6) (w 0x394082811b0d5e 0x70c035804f07fe 0x15ec2b185990382 0x174071805f0afe)) (q (w 0x3c435786b70076 0xec35b86af01c6 0x3e44b8404f80ba 0x2f5c0e18d891022) (w 0x3414440857b1722 0x2d4202fc0371242 0xae403f8479078a 0x249c01b81c31022)))))) (q (q (q (q (q (w 0x2494496841f00be 0x13c440891d1232 0x1adc357803b00ba 0xe24525403b8b2e) (w 0x13e20f803702c6 0x1b202ec33d13e1 0x17e00c80150262 0xcf402e83030f49)) (q (w 0x149c41d805f1146 0x144407c85950a4a 0x27d4549891706ee 0xf3400a80190796) (w 0xefc00783c90772 0x158c35786b70076 0x4044ed403b806e 0x307202ec0371d3e))) (q (q (w 0x1e64661405f8cf2 0x1b61988c4c80d7 0xc72039c4450cf5 0x52a071c33b03ee) (w 0xd4471440e581b2 0x4163a28b7a81e3 0x1e5a08dc0810035 0xd043704121883e)) (q (w 0x4be4e883aa8253 0x30ca0a0c59f0241 0x1ac0d4414389ba 0xb24123406b806e) (w 0x8142fb4149858e 0x57603f88108297 0x224a0b0c0371785 0x2dac194416f9886)))) (q (q (q (w 0x2fec0a18d6c82e7 0x38ac63a41438076 0xb5457841759a0a 0x8346ad832f0662) (w 0x5fe01b81a682f3 0x13da0c2c0370355 0xdc0d44189806e 0x68e01b81a4831b)) (q (w 0x151a0d2c0370a95 0xdc27e41a7806e 0x6ae01b84fe8353 0x153a0d6c03709f1) (w 0xdc22b41af806e 0x7d601b845883e7 0x116a0fcc03708a5 0xdc51b41fb806e))) (q (q (w 0x81601b86ee8403 0x2b2a104c03715a9 0xdc53c4213806e 0x8a601b86f2843f) (w 0x2fba116c03717b5 0xdc4f7423d806e 0x97e01b871c8493 0x2fa213ac0370ff5)) (q (w 0xdc505427f806e 0xb2601b86d6855f 0x108216bc03717d9 0xdc0bd42d9806e) (w 0xbae01b84d282f7 0x3122177c0370f79 0xdc6ed430b806e 0xcee01b89f28647))))) (q (q (q (q (w 0x399a1a4c0371949 0xdc5f54367806e 0xe8e01b8e9a873b 0x3aba1d6c0371d4d) (w 0xdc75d43c5806e 0xf7e01b8ede879b 0x1d4a1f3c037094d 0xdc4ee43ed806e)) (q (w 0xfd601b8d7687e3 0x1fba144c0370511 0xdc37643f9806e 0x104e01b8970881b) (w 0x3b9220cc0371ab9 0xdc7874421806e 0x10a601b8f668847 0x3ac2217c0371e85))) (q (q (w 0xdc7a84439806e 0x112601b8f328877 0x3dc2225c03715d5 0xdc7cb444f806e) (w 0x115601b8a0488a7 0x2cc222bc03719dd 0xac27a4037806e 0x116e3ce82ae88b3)) (q (w 0x129222ec1c51099 0x7ec239807500f6 0x118e1f1841f0ffa 0x194c1fd84411801) (w 0xca448744a1891a 0x50e5bc8142894f 0x1bc040829f05d5 0x12d63c981a8895b)))) (q (q (q (w 0xb8674282e110fd 0x123458d839b1471 0x5cc33544bb8a4a 0x133e01a8e4482e7) (w 0x75c6fc84d388d6 0x36aa26dc17305d2 0x139e1cf83fb0012 0xf2275c1bd1051)) (q (w 0xf6098812d07fa 0x9e01780270835 0x16721fec02d042d 0x3bb414f441b96f2) (w 0x16244bb44f5853a 0x2ed474044f7883e 0x1cc2c344f982fe 0x205a27dc9f51782))) (q (q (w 0x1fc0c244fd9d66 0x1406761892889ff 0x5d228acc4103e9 0x1acc49441758aee) (w 0xc4618883568a33 0x38e229fc6b11315 0x27646464541837a 0x3c141754547942e)) (q (w 0x2af22a4c331054a 0x152e43983931f32 0xea474e8549074d 0x15362d384668a93) (w 0x14cc6ad803307ed 0x52e64d834f0296 0x3c1413984590a99 0x21ca22cc20d1ab6))))))) (q (q (q (q (q (q (w 0x153e1c9854d8372 0x6e42a8c6b31579 0x392a2a7c54f1386 0x84a2aac21107e6) (w 0x2dc468e455980de 0x157e049846a8abb 0x63469a81590a01 0x4ce0998cea8a03)) (q (w 0x7d2168c2d10c81 0xe4c439456d8116 0x6322bfc9c30af7 0x28340c2458782b2) (w 0xd346e08ec88b13 0x2400881368b17 0x163e10e828a8b1b 0x124012821d1aad))) (q (q (w 0x634147828d0196 0xbe4245873b030a 0x1262fc8654804b 0x87661d827d179d) (w 0x19042c8c2250bd5 0x163e2c787208b27 0x1d9c1d580250751 0x514063817e804b)) (q (w 0x1cec6c540c781f6 0x45c3bb45958ece 0x122c12f4117823a 0x343a0d1c1a3023b) (w 0x1fa44a04599813a 0xe0c12f82490ece 0x1706540827e8b47 0x2efa2e3c24505ad)))) (q (q (q (w 0x3a722e5c51b188a 0xb940e945cd8726 0x178619683290416 0x17522f1c77903e5) (w 0x2ec0d945e5841a 0x179e246821c8177 0xbaa2f4c3dd0ad9 0x1e640d745eb9d2e)) (q (w 0x17de03f88228be7 0x2943508be11b35 0x2e142358cbb084e 0x384a30fc4931a4a) (w 0x2962311c013001a 0x2cec2ba86af1f5e 0x1abc72546278e8a 0xa5412d465b852e))) (q (q (w 0x96e1398ca90862 0x380214acca91a41 0x96412e80090142 0x18bc2fc8c048cc7) (w 0x3f243298bcf0caa 0x1a7427386d48ccf 0x3f242fc85ef0c92 0x2a1c59f46718cce)) (q (w 0x2eac355467b854a 0x1a262f78ed28cfb 0x24d2345c69d1b91 0x35b4260469393ea) (w 0x2a9c61e44c18cfe 0x3b4c60c469783e6 0x5400c801a8d83 0x5b42f98a168d93))))) (q (q (q (q (w 0x167423781f28daf 0x1ac38785630efa 0x31ba035c41f031a 0x1b2c35146df8492) (w 0x17ec11346cb8c9e 0xcc436f42278d96 0x194c377c2a50ddb 0x2cea113c227153e)) (q (w 0x189c33846f389ce 0x1a04353830d0d62 0x89e7e486cb044e 0x10ee21d84f91239) (w 0x90a113c48d044d 0x2469342438b72 0x19c600480de8c4f 0x25a2365cbe1006a))) (q (q (w 0x173a37ac2270d5e 0xb22205cc190816 0xae432146f795ba 0x1b7c56e86908df3) (w 0xc8c48c46918592 0x13de27b81f28dfb 0xb22382c89d04bd 0x28244bc471796fe)) (q (w 0x1a8c18886aa8e33 0x1c7659682c88623 0x1c8630d82490ff1 0xa72394c2890639) (w 0x1b8a1fec29f07fa 0xc741c6872b819a 0x1d9c3a683a70632 0x1b7c12f82b70566)))) (q (q (q (w 0xc74179872a8e67 0x1d9c3a683a70632 0x1b7c12f82b70566 0x1cd617986e28e57) (w 0x29642bc85f10c51 0x1cde52082ae8be3 0x338c743474783e6 0x107c38b474b9d92)) (q (w 0x1d3e20f81ae8e2f 0x11923a8c5c10d8d 0x90457a4753887e 0x6341b580470042) (w 0x2934157871105b2 0x1fc34b476184fe 0x1dce39b87fc8d2f 0x1e0e3ae87db17a5))) (q (q (w 0xaba3c2cb671675 0x37225ac3e3096a 0xbf457a47998572 0x514111801f04d6) (w 0x6140a383ab018e 0x88e1c18750818f 0xe9c15882b50251 0x12940c441298752)) (q (w 0x1a8c36687b28313 0x50a135c3d118c6 0xdaa252cbff0a4a 0x1adc4dd46cd87be) (w 0x31e06383a68ea3 0x1e964dc856910dd 0x24aa38ec71d0c2d 0xe4c1f847a78672)))))) (q (q (q (q (q (w 0x219c612885c8f5b 0x284448e47b390a6 0x243c65788968f77 0x26240b689268f7b) (w 0xa2e156828a8f87 0xecc1db8611128d 0x6ac26584aa8f9b 0x135433944ab8352)) (q (w 0xe0c11186c30997 0x7723e7c2490fd2 0x36740c647d386fa 0x43c199833506fe) (w 0x82436f83f10916 0xdf437047d984be 0x1f760d08ec706d2 0xb6411e85c50eb1))) (q (q (w 0x97c3788b8b0fba 0xcd404280890eb3 0xea41d587d906fe 0x190a3ecc2490eba) (w 0x2cdc4e045e38bc6 0x1f7e08084568fbb 0x30f23f1c0a90f79 0x138a3f7c2b913be)) (q (w 0x3b2c09b44e3939e 0x8cc02847f38a4a 0xc8416f82e71cb6 0x105c77547f9864a) (w 0xb9c72d860507a2 0xafc184441785be 0xb7c183829d0ff7 0x246c6dc8686860f)))) (q (q (q (w 0x105c22c85250d4e 0x5416f82e70612 0x95c1908ad7060e 0x2843fc8459864a) (w 0xb9c3bb40918122 0xdcc15147f985ca 0x1ffe0ca889686e7 0x1ffe3ff8d2712d1)) (q (w 0x225444d87cb0c81 0xdcc3ff82ea9003 0x37e419280f90d72 0x1fe409683210066) (w 0x23844fe437385ce 0x95c18347f98316 0x14842988136860f 0x3e410d82d88fff))) (q (q (w 0x3a635c82e701d2 0x1a1a10dcce30fe5 0x1a9a40fc91b1f2a 0x3a4033881f0fe6) (w 0x17ec184837506de 0xb9417386b31cb6 0xc8456b800905be 0x26b2033c32506e6)) (q (w 0x187c4b4897b096a 0x14b4288801507b6 0x2405b85f901f2 0x396c1b980670262) (w 0xc8416f874b15ae 0x1ae421640e985ce 0x194061805b0922 0x1040c08bad011e))))) (q (q (q (q (w 0xc2412a8009023e 0x39d4756404185be 0x29044b4897b135a 0x2cec64e846f055e) (w 0x1a1c1ea80410b3a 0x17ec07486a71236 0xb7c1738e5b0e96 0xc941908ad7060e)) (q (w 0x1acc1b980670262 0x27c2cd846a8083 0x4c41b9800900c6 0x27c12b82a280cb) (w 0x23e05b86aa80cf 0x1acc2eb86451995 0x2d0c1f881b90d56 0x23c23581bd08de))) (q (q (w 0x2419082490f92 0x23cc0328041013e 0xc941b980670262 0x332c1f8406585ce) (w 0x11bc12487c90c8a 0x246c64e859d1686 0x10419086a70d0e 0x6e40de80b90bae)) (q (w 0x1acc033809f002a 0xb9c2d385d10b6a 0x1961b9832500ca 0x1162033c6b31cb5) (w 0x95c14d82330d66 0x23e1b981bd064a 0x38e476c87790ff9 0x25a44c589bb104a)))) (q (q (q (w 0x175c0de89ad136a 0xc84020806500ce 0x23ca05cc2e705be 0x2e2074c9bb0846) (w 0x1942d3800908ce 0xb9c19283730262 0x20404788e48173 0x1f2454c81f300de)) (q (w 0x205c20f8ed908f2 0x25dc4bc895b12de 0x6f403385d70172 0xc8416f82e700ca) (w 0x19635c81310082 0x19e1b982571b65 0xdcc03386b30121 0x23e26f84c680cf))) (q (q (w 0x2acc14d8233082d 0xb7c1738e5b0122 0x95c02083250642 0x19c175409186e6) (w 0x2e6104889680cf 0x190412acccb0751 0x1c3c4eb8add0eba 0xa6c01b89688537)) (q (w 0xdc77f896c8537 0x218c2e6896c860f 0x217c396430992ce 0x186c31285cd049e) (w 0x191423a82690b5e 0x9a60e28828849f 0x11bc5ff824f026e 0x162412a815f0c8a))))))))) (q (q (q (q (q (q (q (q (w 0x2b743ae83090116 0xa6c183870f13ae 0x10c00480f906c2 0x142423785e882bf) (w 0x71409b424f97fe 0xdc387877d049e 0x259a127cb4301f2 0x175c0af824f055a)) (q (w 0x86c3538e371cb6 0x1f2c5fa415f8012 0x214c44d8393055a 0x104033815f112a) (w 0x1a9c34384c91236 0xdcc00480650436 0xc8417382e505be 0x86c3538687179a))) (q (q (w 0xc8416f82e505ce 0x19402083730012 0x14b477040678d66 0x93e2d38d6e82bf) (w 0x92410487c91001 0x1bc0498b4304ab 0x396c2eb837301f2 0x19417582df0642)) (q (w 0x1acc048806705ce 0x1ffc140429b8082 0x2410d4281977a 0x86c247859c8437) (w 0x2b5c00a80090502 0x20a478388228437 0x2d0c12a880100fa 0x8e412487c90436)))) (q (q (q (w 0xb9420b82330bfe 0x396c2eb837301f2 0x19417582df0642 0x1acc048806705ce) (w 0x200210dc29b0082 0x92412a87c91d1a 0x93c09b81c51686 0xc9407c82e50436)) (q (w 0x19c02083730012 0xc841738e5b0bae 0x1acc04882eb05be 0x3e4104404180ca) (w 0x19e4f2827480cb 0xf6a048c11d142d 0x126c24789611262 0x5b4000818c8437))) (q (q (w 0x7ac76a821c8003 0x190420385908473 0x9560e18810849f 0xa061a686791d91) (w 0xb8c33c8173192d 0x14dc3554173869a 0x363c586429b86a2 0xb9610684670012)) (q (w 0x6a2173c6891299 0x141403143078212 0x8fc1018d1c8613 0xee41dd846c847f) (w 0x11b421e846a86df 0xdd6122896486e7 0x105e6108107196d 0x10b603e8f6309f9))))) (q (q (q (q (w 0x10f616c8a130739 0x10619380410659 0x10222cc5fb0ca9 0x3d7a103c207069e) (w 0x12e409b449b8b6e 0x157c39c44b9897e 0x4660918118897f 0x86a1bbc51f06ed)) (q (w 0xf4c649421b892a 0x131e1298598892b 0x13a11cc6890471 0x14b464c404f8ad2) (w 0x138e6f984e289fb 0x2d922c4c39b17ad 0x27d45fd439b8736 0xfee7e483fa8b23))) (q (q (w 0x3b4c6444599956a 0x14e63a285388bd3 0x387a2ffc9f51b8d 0x3b4c205461f87a2) (w 0x188e0f786228817 0x10b2126c1cd0499 0x2425f442d833e 0x18960548d4c897f)) (q (w 0x50a1b8c37117b9 0x1a6c260414393ea 0xf608f803c8983 0x11a226dcfc909b5) (w 0xc22343c48f0132 0xf6430f43098066 0xdc61f783708c3f 0x10a2260c6750981)))) (q (q (q (w 0x277c0c644298d1a 0x6aa33ac07d0556 0xce443f468987ba 0x1cb61528edc8e1f) (w 0x2d9a3a5c27715a1 0x25ba3bcc1eb1ca2 0x13de27b81f51ede 0xe3a3f9c1031081)) (q (w 0x3d223ffce8900fe 0x80c17548019aea 0x3f607e889a8407 0x10e240bc0811045) (w 0x1c4452080eb09ee 0x210408089028873 0x226c79580ec89ef 0x20dc1a3892a81db))) (q (q (w 0x348c1198d2e903f 0x25740b6891890af 0x5b43a74859910e 0xd9c7a5818c8e9f) (w 0x2c00880ac86cf 0x21966df898e815b 0xc7c18e82f101a1 0x1d1e20f874690db)) (q (w 0x2262348c2b90d21 0x1e9c47c470f8e1e 0x243419c89bc8f4f 0x2244721889890f7) (w 0x227673e83f890fb 0x2254387806710f9 0x1c3e388818c80cf 0x263443ec3391919)))))) (q (q (q (q (q (w 0x24643ef883c915b 0x22be443895d11fe 0x230644a82b9100d 0x259a464c2b907e1) (w 0x24b246dc8950116 0x237655b885d0726 0x238e4288783137d 0x33d23fdc2c30ff5)) (q (w 0x123465448e58706 0x23a60a78a9491cf 0x1aaa475ce3d1385 0x11406348ed96de) (w 0x1166161845891df 0x2262478cb3f07e1 0x394a47ac82d068e 0x395c5b048f78262))) (q (q (w 0xe3a480c3e51632 0x1b32160c2bd0582 0x12ec20d46cd8712 0x24d615280dc9237) (w 0xba43a0869f0cd5 0xc043e384e51972 0x139665c82e9097a 0xfc23a0c5811135)) (q (w 0x170425849639182 0x25be124875c8963 0x22743f48a9b07bd 0xf7e73e824904fe) (w 0x158c35b88810712 0x296444d8b791116 0x223c4428d0510a6 0x3b2a44ec8971126)))) (q (q (q (w 0x1934302497186a2 0x302431c4977882a 0x5400c8e728c73 0xe624bcca59001e) (w 0xc3435982d30386 0xe66119869d0daa 0x16d40f78a6905a5 0x16140af859d0466)) (q (w 0x17bc2da89790732 0x1fc41241ef8bea 0x5741b343998122 0xe6612f848b0732) (w 0x225c1cc86fd10c5 0x30415283999316 0x1bf637686aa8b0b 0x28d24bcc2a512ee))) (q (q (w 0x78c4bc820d0d16 0x7a41ea85a50b4e 0x23c468468b859e 0xa8c01783f7015a) (w 0x1f6449340ad8baa 0x2664465889512ce 0x1e440c18645089e 0xb84164827515ba)) (q (w 0x25dc0568de518ae 0x70434583110bae 0x9cc0f182a50b0a 0x16941e7846f0b4e) (w 0xb3c24081e907aa 0xc8c49340ad8182 0x2b74322818390e2 0xc4618885d70592))))) (q (q (q (q (w 0x25dc34e8e5d05c9 0x6ec18886fd03c6 0xa9416780ad0372 0x169c35886b303c6) (w 0xf542d280c108de 0x12040f486af0daa 0x2b613c827d0b3a 0x78c20a8c0d1b59)) (q (w 0x3e427c42e583d6 0x4bc0e08153112e 0xc460dd812e82a7 0x7044458ed10875) (w 0x122c188812f02a6 0xfc1ac825f0ece 0xa944fd8c3907e6 0x1acc0f581e303d2))) (q (q (w 0x137c1e885a70d62 0x2b417284fd09da 0x3046db86af0daa 0xfe13c827d0b3a) (w 0xd9c03786271a31 0x19c09781c10052 0x2fc42308d188053 0x122c18880290a12)) (q (w 0xa941ac825f0ece 0x1acc13981e303d2 0x137c1e886b10cda 0x2b417284fd09da) (w 0x16740608db70daa 0xb3c01f827904fa 0xe62014c59d0182 0x23b41ab81c10376)))) (q (q (q (w 0xa9401485a50316 0x1acc0f581e303d2 0xb9406086b10d5e 0x9f436a859d015a) (w 0x1bb4476402984f2 0xfe0f581e90b4a 0x234c4a98de1136d 0x16b42ec85dd0bb6)) (q (w 0x212a033c6450c86 0xc8c1a388710382 0x3ada0a9c9bd124e 0x26a44d786e90c3a) (w 0x16b411289431186 0x54c322864300ce 0x2b7436f83f105f2 0xfc26484fd0592))) (q (q (w 0xb9401482cf146a 0x1acc13082a5015a 0x11bc35785a70daa 0x9e413e859d0182) (w 0xfe10a812e8053 0x1d9c21c81bb06be 0x7a42c8825f055e 0xa3a033c2eb03c6)) (q (w 0x3e409880eb040a 0x31ec1ee81f11652 0x19c2e785d10d82 0x123426f84fd05d6) (w 0x2f0432682bf0932 0x78c0f482a50052 0x1ac435986d503d6 0x30423786af0b4e))))))) (q (q (q (q (q (q (w 0x254413c827d0b3a 0x25441ed40298d5e 0x15f42bc81eb0bea 0x1462033c6af0052) (w 0x2b63cd81a502c6 0x6f415e85eb112d 0x2b43be87fd1c72 0x26ec2b18451083e)) (q (w 0x160443985751316 0x22fc4b440ad8052 0xa42ba857d015a 0x25dc35789ad136a) (w 0x254452c840f0bf2 0xa40f186af00ce 0x315c4bd406783d6 0x29642078067015b))) (q (q (w 0x1abc2bc81eb12a2 0xa438480290aea 0xaf40e2803e80cf 0x16040f182a50732) (w 0x1d9c62e86b30dde 0x27d452c8c7504be 0xa4033857503d6 0xf46d8403f83d2)) (q (w 0xfc0de81bb025e 0x3174207825f0ece 0x1acc62b8c2918ea 0x1bbc2ba81e3054a) (w 0x19c0f589f514b2 0x1abc0f480290af2 0xf622d8cc28053 0x18fa01fc41f03e5)))) (q (q (q (w 0x39f442e412f8c36 0x218452c415382b6 0x24720adc58110d6 0x218a0a9cd7502a6) (w 0x14dc74341e98702 0x85628d8782840b 0x240a112c24507f1 0x3b6441242619dae)) (q (w 0x2d0c01242739376 0x9e646589991296 0x20b213ec4790df1 0x4aa15ec8990a36) (w 0x1cf452b846b00a6 0x32417a8c0e859f 0x65c1d383a904ce 0x32638387670332))) (q (q (w 0xfe20ccc6b50075 0x12d2133c1630702 0xd1c41542e58212 0xf6c58c804885eb) (w 0xe04587880a8093 0x346401a862685f3 0x3d72188c0a90546 0x29040fd435796ae)) (q (w 0x123c2468b4286b3 0x62c2ba81928733 0xcba1fbc5730ae2 0x5b40d744399c66) (w 0x12660968038889f 0x9226fc6f70c89 0x225c41284ed80fa 0xaac27644f9929e))))) (q (q (q (q (w 0x13f61a3842e89db 0x22fa28cc6b70aa9 0xfa61e783e9082a 0x17e437944158c0a) (w 0x3c3508415091a 0x105628c82370d72 0x180c303810717ed 0x146435c8009082a)) (q (w 0x18cc2184415846e 0x15560048bf30ca6 0x2410384170081 0x105c1f48600882f) (w 0xd41b986ca87d3 0xdce0208df90416 0x374430382330941 0x14641f48373001e))) (q (q (w 0x37e435c84150012 0x2d0c36f4373882a 0x3eaa20ac33107d3 0x82c45a82a104a2) (w 0x94620a82eb014e 0x26b44e08f811385 0x29c2678d26882b 0x94612886b90012)) (q (w 0x5c443985cd1f31 0x26ec46784f90932 0x97c3b38b3f05d6 0x5c635b8251133a) (w 0x11042184251891a 0x9445f9864f082f 0x5c41b986b90012 0xcbc11b8e3282e3)))) (q (q (q (w 0x1b7a11bc5b5065a 0x123c0b84251967e 0x26ac11a8846865f 0x1d9c0be8235935e) (w 0x5f64e0884d04be 0x115459c843708fd 0x212c28b8513055a 0x1c621b9c83f1072)) (q (w 0x27041b9851b068e 0x1d9c058823502fa 0x267412487c904be 0x1adc175817108a2) (w 0x2cd420b839a8163 0x25435c800917ee 0x71419780b102e2 0xcbc56f40b182e2))) (q (q (w 0x2c60b880950162 0x96c70683d70871 0xa845b688b5091e 0x5f604a89750416) (w 0x2c605881710d72 0x254007848508d5 0x3a8433f8a7c8417 0x12445d68554846b)) (q (w 0x392416f820b046a 0x14d40208c03099e 0x2c410381710d72 0x1d9c50489ba8417) (w 0xb1c2aa423584be 0x1adc11a425b8922 0xcc41a6800d04b6 0xbac10386b90416)))))) (q (q (q (q (q (w 0x3628c81710162 0x340f681eb0c69 0x5c40be80b1040e 0x10fc5f9400d8d72) (w 0x5c6276825e8163 0x2efa058c4450161 0x6dc68088950b8a 0x232c4938a0f1a12)) (q (w 0xab4425894b1332 0x1c1436f87110ece 0x74157825f04a2 0x150c0d6417d85d6) (w 0x34246ce8bbe836f 0x232c44a82a9054e 0xfc4425894b1332 0x81e12f87670846))) (q (q (w 0x169a105c5ef19a9 0x351a11acc1b0d6a 0x2479a8c6b06e2 0x23c212dcc1b0422) (w 0xb8c07a819d06f6 0x340c78dfd0656 0x2c4296823504b6 0x82c6bf8f57038e)) (q (w 0x1a6c4b8800b0012 0x23845f984431d72 0x33542da821116de 0x238456f802b001e) (w 0x3d666a85b5001e 0x2c62ce80b1117d 0x11b419880a704a1 0x120433b84310d4e)))) (q (q (q (w 0x3d4058848f0316 0x33542da83f3001e 0x169c10582350012 0x48c19440b19836) (w 0xd44765865d06a2 0x2c32e40f58016 0x3c0c584d2831f 0xac016832a8417)) (q (w 0x19dc2dc818f0416 0x2540138f5a805b 0x37442734027801e 0x9c0c7c00f0012) (w 0xb434f869d0b3a 0x3c2dc86770316 0x5f2013c0f50162 0x2c34198802d9976))) (q (q (w 0x167401a84cf0d42 0x1abc0c7846b17e6 0xbdc00480f50162 0xb20c7c00f0316) (w 0x2fcc26d83310d42 0x3d405887c70d5e 0x62c01382f70012 0xb60c780a7001e)) (q (w 0xcc468285f902f9 0x1a8c2ce86a7038e 0x63c04a80a7005a 0xbdc07a800f0316) (w 0x13cc082402d804e 0xb41e883d50a5a 0x9e01380b10012 0xb664689d91769))))) (q (q (q (q (w 0x260c46c81030662 0x211456b888f0d5e 0x7b40f381eb1242 0x9e17b80f5004e) (w 0x1c440a981c30891 0x3afa04ac2af05b2 0x25444d418f8012 0x12343fc839901ba)) (q (w 0x3e4015803308d6 0xbac4cf80b1001e 0x2efa105c027031e 0x846428889b1e56) (w 0x81c15284950941 0x740078383191e 0x97c3b382af0e22 0xbb41988f4e846b))) (q (q (w 0xa9431783ab0c9e 0x199c2998b6f196a 0x3c5fb848d044e 0x63c005899f0162) (w 0xbb41944251804e 0x14cc5b78cb50882 0x1eca12dc00f0016 0x96c2ce85630b02)) (q (w 0xcc41c08bf3083a 0x9440be82070ff2 0x1e743b382350422 0x3c157825f0e22) (w 0xbdc4cf80b1003a 0x9c0c782eb01ea 0x254440401d8416 0xbac07a801d1d06)))) (q (q (q (w 0x1494099401d831e 0x747d28498804f 0x76013800b0012 0x166c07aca3917e5) (w 0x5f6013800d003a 0x266c103c2b90645 0x5f4490881d10d6 0x6e40de80b10976)) (q (w 0x5f6013800d003a 0x82e1528ec1167d 0x82c1f886b111b9 0x740dc81bd014a) (w 0x2cea11ac027001a 0x5f43a2823507ee 0x9c006801d001e 0xcc456b80f482fb))) (q (q (w 0x3400e859d0dbe 0xcc454740f5804e 0x41433b86830dbe 0x121c5b783db0ff2) (w 0xcc41d541058902 0x23741d4423595ae 0x41407a85750aee 0x3c12f8767046a)) (q (w 0x9c00680b1003a 0x742ab8bf281eb 0x31a082c027001a 0xcc40818bbf02d2) (w 0x248456b888f108a 0x31e2d488bd127a 0x14dc0638ee316dd 0xbdc082859d0a22)))))))) (q (q (q (q (q (q (w 0x1d9c15787110dfe 0x74007817d04be 0x31e013800d0162 0x123c10580a7167d) (w 0x64a053c0f5018e 0x2cec1138ee30ae2 0x74053848d0976 0x2c40078027001a)) (q (w 0x9e0158b06803b 0x2d8a053c2ad0dbd 0x4946ad40b183ca 0x3d635b88dc818f) (w 0x1e5453a87670d7d 0x241447d8760820b 0xbc40e680cd062e 0xfe41ce82d9056a))) (q (q (w 0x5a61c180dd0e0a 0x20820bec46f17fd 0x38bc6d041938572 0x123423541e59c6a) (w 0x89e262803a8417 0x89c58c89cf1649 0x39433542358076 0x12bc33b850b0d4e)) (q (w 0x96e2fd867c84a3 0x200a030c0610b21 0x2e9412842c79ab2 0x1e0463e4251895e) (w 0x392c233800b0066 0x2ec63f42ed8b4e 0x1794233802f0066 0x11bc62c402f841a)))) (q (q (q (w 0xcbe0de88108177 0x7340e88e1d118d 0xdce02c8d1286e3 0x1f3a1f9c74b09e9) (w 0xe141fbccad0fae 0x105e12f86f10c36 0x1902199c3331919 0x2b741c284170faa)) (q (w 0x135412f86f10592 0x88c21a83830e42 0x101c61b43858c36 0x190419a8435070a) (w 0xb2456e8a2507ce 0x1c8426a825f0ece 0xfdc30d82230706 0x186c4d0895311a6))) (q (q (w 0x1d9c199892b136e 0xf2111c92b04be 0xfa199c98b11d6 0x225c4128e3900fe) (w 0xabc52081b90386 0xcd64dd84511316 0x7c419c8c8d0e65 0x23cc51a85d1121e)) (q (w 0xc2c15685d71c22 0x169c4ce88cf07ce 0xe1612f87671382 0x11441fbc1c31c71) (w 0xabc3ce852f10e6 0x21ca203c9c31376 0x6f444b44178386 0x18f422884071c72))))) (q (q (q (q (w 0x3560e180d4880f 0x172c0818105036d 0x3cb44e0897b068e 0x41629e8897179e) (w 0x9245ff87831381 0x144456d81050942 0x270c4a8848d1676 0x1d1a082c53d0ac6)) (q (w 0x225c082896900fe 0x34246ce4105854a 0x5ac23b876a836f 0x262c2b38565020a) (w 0x3fc0db89290d72 0xac415a8c3d0196 0x70c44b88250826 0x26744a788cf0372))) (q (q (w 0x97c3b382af0e22 0x40c25a40cb9386 0x14444bd89ad020b 0x127c2ce8bff179e) (w 0x6de4268897038e 0x7c4658860b0805 0x3aa449489ad0d86 0x1f5c56c8f770ce6)) (q (w 0xaac37488f30f6a 0x6dc0de88250562 0xcfc19b89c1121e 0x2f2c1988343068e) (w 0x32c439856b0726 0x25444ce88cf0ac6 0x1bc43b382a51376 0x2a0416487b104be)))) (q (q (q (w 0x32e42689c304fe 0x19b44e08d2b0ca5 0x1b1419883470c32 0x32c3828a810d8e) (w 0xe4c42682a504fe 0x26ec4e181b910e6 0x6de0de88250572 0x100e051809d0eed)) (q (w 0x13ba21ac1bb1099 0x10e61648209165a 0xfc2221c3a11961 0x6f441282ab0a9e) (w 0xe2c382445591e6 0x55c36c8d01067e 0x3ec07f81c310e6 0x22c0ca8025031a))) (q (q (w 0x225c27688250916 0x233c4a7899d08aa 0x3fe479884d04be 0xcb402080f90129) (w 0x12545e78be11236 0xa944e0801d0caa 0xfc41988347121e 0x267c1d38e9f01d2)) (q (w 0x25a4247876712a2 0x225c276882501fe 0x233c4a7899d08aa 0x256479884d04be) (w 0x209404a81c30a95 0x97c22a889709da 0x23cc4ce894f119e 0xaac0e28824812b)))))) (q (q (q (q (w 0x152a074c09511e6 0x6ec27c40ff8382 0x23cc4ce88cf038a 0x21ca04ac0e9012a) (w 0x25412f40e98382 0xb6406781ae812b 0x33e157879d02ce 0xbf400f836301a1)) (q (w 0x5140a3831b008a 0x1c043a687bd0fa2 0x243c089894f0916 0x10dc316401f912e) (w 0xb641b1831a828b 0x51e12f874d0202 0x35241bc837b0751 0xa7c15182a50062))) (q (q (w 0x8243ae815500de 0x2544a8824905b2 0xa4c204415781f2 0x60416c8896832b) (w 0x225a0c0c0f902aa 0x375c412896909fe 0x25412b8acd1d7a 0x270c3d6887285fb)) (q (w 0xbf415286b30372 0x10de07c82af0e22 0xb54192831f121d 0xfc218fc1f101f2) (w 0xa8c18f837906f6 0x10dc44b820900de 0x1c443a682fd054a 0x95c07c82af04be)))) (q (q (q (w 0x1c120c0c181012a 0xbf64878257866e 0x225c08b8127109a 0x35241bc837b02ae) (w 0x6043bb80d712a2 0x14142f7853a81af 0x10fc778814f0612 0x11a42188cbb07aa)) (q (w 0x1be208bcdd1091a 0x3694234882508de 0x26ec30d8615083a 0x25444cf8d27022e) (w 0x8ec0c089b5012a 0x1f2435c89c301ae 0x1acc1648b2d0492 0x1ea41f085a0822f))) (q (q (w 0x1ec36c86e51512 0x1b4c41284c900ea 0x11bc24f8b91007e 0x267c4ce894f119e) (w 0x153444b414f92a2 0x20941f884ff0726 0x53c32982a5058a 0x186430d86211376)) (q (w 0x45c4b48e1d0e2e 0x3144da80f9012a 0x35c11d81810eee 0x1c4435c898b1386) (w 0xb2459682af1482 0xd78d66 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,264949999373044715355489165326),(3,14794586003383372562438),(6,963884132261617799),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,136903090692231),(15,8782882576372141777579730708922393),(18,1072086299601816100144589037582),(19,114363102060679),(20,1139529467410391213),(22,4612095878432829988886),(23,599232802819099002784970039455),(27,1288072927291629590),(28,932332544376094855),(29,1094496220117393614),(30,481935743771074586),(31,12322906976431257542670),(32,1121499123901980838),(36,616566985757421332853243265200),(37,66497856824778177679360139),(39,37782879876059936313393181),(40,96768768655499),(46,270246216292581401),(47,9187573055923462799541),(48,8486475169637500330190),(49,1035947225669755014),(50,10133692430),(51,1139547609419358381),(53,65285942272292748158779406),(54,114857140314784724117061689),(57,132505983885488),(60,1094498969097773234),(70,1582191371073917348503010435743750),(71,1103514964244193426),(72,50031738740750),(74,1982638),(83,7583760431),(86,8929206035155674251350),(87,1031424380426772503),(88,131953543487632),(89,14362787926),(91,1049465171377447046),(92,133051510341646),(93,132498466873425),(95,8412701705241391390923),(99,8523364137141049614489),(100,8782530974196538073271876106559514),(101,623994925420233004010311376945),(103,50032745373715),(104,19949416080169151672434694),(105,65894058065304357844541462),(106,133051443978289),(107,1089973924295458950),(110,8389091376),(111,8043712773423704948874),(112,9187523502576551821372),(113,11437526317883373985814),(114,102266997989527),(115,1094495120471548039),(116,16241598492),(117,927828394320977935),(118,856730677555827131793988878428),(120,1121514516997619865),(121,8892267494516890919078),(122,138554773831741),(123,1116992773749702686),(126,9297870661063897899023),(127,16241598525),(130,3800425643785433899033),(131,119860392173706),(138,118477903405421912725274630),(140,824242854582894622),(141,44131105699797614385815567),(142,287),(144,109412398870107956041179215),(148,117277610963816738579562513),(149,69823436044572409723961478),(151,13577366650333239771216),(153,972895730905047175),(159,9298140883638609731611),(160,109416162059945487457017935),(161,69521647338553068435914952),(162,2515288693821595278891962281033762),(163,2250768520160596975641),(164,8892168412026620747834),(165,75264155630656302175609001),(168,1094493471136538771),(169,8043618172539943247899),(173,139103053611036),(174,6862837357200896417807),(175,139104932765880),(176,50583642456090),(180,55010736960401652639285265),(183,981871585487577118),(184,3689646078158121984017),(185,9187573047676252905653),(186,73148535509389344387907741),(188,69822218379288214724108314),(189,4612172457219889520669),(190,136903963369553),(191,157232243359766),(193,1080966175620202544),(194,157232243326990),(195,68916852360328080130695362),(196,465522895143708307142464802077541291606022),(197,1026937277300465858),(198,157232243359758),(199,932347389729431687),(201,79172421369905),(202,76171219011296498371879079),(204,133605495595214),(205,7600896314770914394139),(209,17044175241230),(210,1558296054712582170),(211,1558296054712647754),(212,1540279456911376406),(213,1540278906820018198),(214,1540279456911474710),(215,1558295504352788506),(219,76171255576009224246386737),(228,80273610948643),(233,873790146729820294),(234,873792345753075846),(235,873796743799586950),(236,124804368777350),(237,17780493412829043520404109742081171490),(238,14905419600110310195234),(239,873791246241448070),(240,873797843311214726),(242,75264524642111064458494120),(244,927827290380279867),(247,626472924218586098277257978028),(249,1504246261309063182),(250,1504246261309030414),(252,1504246261309063238),(253,1504245711217672206),(255,10847144907794660253719),(256,270242368001851406),(257,100616656707630),(258,1121528813870055577),(259,62126366629905),(260,2080555022),(261,132505044304014),(264,708177872841491411419981119575),(265,252227969492369422),(266,15201202598604196995097),(267,1035927981128999046),(268,8855274911783164182555),(269,116562259484750),(270,1121528813870252205),(271,2066283061724846407694),(273,9150422798818159239223),(274,481918149437284378),(275,8966158072847431033040),(276,37782916774058281973399612),(278,1288061931101593622),(279,74962330121229603585056975),(282,601711705396749299288270102722),(283,8597025012095827361942),(284,1121529914053157037),(286,30790016974870),(287,68915634731086982579347628),(289,76473745672688416541237442),(291,837768498281513018),(292,413),(293,247605539200129040543652315146),(294,262473513392659557448776220682),(295,500915584819737903047902408737638804979746),(296,616567590404884154246386852026),(298,102265117949968),(299,4026982425),(300,102266259734699),(301,1121528812863619241),(302,102266125508746),(303,432),(304,8043618185727237677083),(306,247606446115881703097323814922),(307,50031738830877),(308,138548733771792),(309,9187523505331438690460),(311,1121529914053157077),(312,136904567079064),(313,13577893641311113510991),(314,420),(316,130875075059018910893596686),(318,1657386792527716369),(319,416),(320,9187573055923462529205),(324,3288653839),(325,1360149213027319846),(330,1139525068826968235),(332,76171477306276165937881288),(333,136904768413849),(343,428),(349,2271877479334687806636249575604240),(350,9150296712869919252510),(352,6641625099887354978334),(355,376377297884456714234145234968),(356,424),(359,69823436044572960352682178),(360,111230362855973273595641904),(363,32438948806682),(364,2080587798),(365,1378131176279400466),(366,1040445325188653191),(368,963870386419859479),(370,3800425643785434095641),(371,136904701403248),(373,1425454),(374,73148535446330701119840422),(375,32342381650910976496189482),(378,702645112874147868),(379,14362820694),(380,265743167159246874),(382,133053121265689),(383,13873392761837774635061),(384,8966158069548157690003),(385,76171477306276165937889480),(387,12617969311017995788313),(389,563012083009781840),(392,69521278340602505079373983),(401,3959816221),(407,102265252167696),(409,76171255841723801284501530),(410,8929305115443296297039),(413,544999334170386520),(420,1288059732078313497),(426,1121523315305160857),(427,936862532618076299),(428,1932087675817869326),(429,136351858475160),(430,175925618925585),(435,10552519497145680912398),(438,932352336927637648),(439,13893132430),(440,199017712181283),(441,932353986262294667),(442,927784408151613483),(443,119311441690744),(450,9150675000396822175824),(451,13959405657),(455,810742502202261534),(458,2515288692006767599849477475942428),(460,114912857038895),(461,9150670557827942711496),(462,32989308665882),(463,4665501444231601647912746288169094),(465,10551803352778528759833),(470,8120623152),(482,4612194984014454849553),(483,14794739153262386675778),(486,563012083009732650),(495,391236205133313091577095618619),(499,563012083009585200),(500,131951059468335),(502,68727060521007),(504,491568),(505,5030634339232965133009376467329192),(506,26391433527334),(507,1089984370058338385),(508,32989308600346),(509,8486466158589753508040),(510,8486322025807343861928),(513,1089967327762595983),(514,1562881575808245820),(515,76171255368818901301993551),(516,1135039612819210412),(517,8560329705974331482318),(518,188022327369750),(520,109412682498185),(521,43432789852177),(522,111230473680584797617791024),(523,16241532956),(524,562999985160183839),(525,8412701704691165757634),(528,66528037232687),(529,7583793199),(532,8929305122037949988920),(534,614082942625356764696279244815),(535,544997684231733304),(536,119860459298954),(538,16241647640),(540,62871780058454819286016022),(541,10552519497145680912406),(542,6789226010846232305690),(545,6368924221388240600535920810475560),(548,86446239720610822038478870),(549,66527433523256),(550,72845455400665603111583800),(551,12765556771658043711519),(553,3758481425),(555,50031738740758),(556,1121528812326477993),(557,347),(558,16241532952),(561,454635022720153215127120197213664087130129),(563,8523413693231168536710),(573,102266997956777),(574,995415378779332754),(578,8412670175645416308881),(581,3547423),(587,9187564032778806075537),(589,130304208887976),(590,109411771653779054783848495),(592,596756620213925433949422108848),(594,616563661211430903971785015490),(595,1089972276840022070),(596,1522263958689046546),(597,103375627981416422011224082),(598,792726998207307791),(600,563012083009683485),(602,463919145969901590),(604,73450324165839400142561414),(605,9187564042676088807631),(607,7674777888649368551563),(608,5132066197918740406717715165331656),(609,981902380739747986),(611,1085463729074856075),(613,1675405039931990068),(615,109413756493959),(620,65894427117316265315844242),(623,62129386946608),(625,1085489020795371696),(626,1094492920844050579),(629,138549136424976),(634,8597218666330316988586),(635,8043600154838469697559),(637,5111763976135971971472940265242780),(638,544997684231733273),(639,1288072926217814033),(640,1288162536415535118),(650,100953275899579284265820174),(656,9187505488733838868674),(660,9187568539678377894089),(663,104576695564619044209549341),(664,9187505488733100589209),(668,9298280542513307295960),(671,16980525146),(672,1089984370192556113),(674,8892393607397393498168),(675,4612095878432829988878),(676,11806956645352945360956),(680,139104462536765),(684,644045536261038102),(686,74960263838165128617181336),(687,936862535235281035),(694,12322785372643577421855),(701,133051376967741),(703,138554706722877),(705,9335079443521531822237),(707,1288061931101593614),(708,1135039612819579088),(709,9187564043223428407462),(710,963857191877664907),(711,411078048925822023393198867443441444667426),(712,8486475169637500305608),(713,500915584819737903047570367344312033050658),(714,15975704609030874193934),(716,8486466158589753491595),(720,23757373539),(721,2535600816101810032318700660940834),(723,1982691),(725,981871590654828571),(736,381),(739,481917599077490714),(751,8892371100401084883138),(752,58639802162356030840946826),(753,34156139261164601313984526),(754,1040455772025577647),(755,1121528813870244013),(756,8560329705974532849870),(758,132506722099376),(760,76473450461725696384843952),(761,1292583126337929242),(763,8855085735304879136783),(767,8597218685024632193230),(772,1117024664621220008),(783,9187573055373639868629),(785,8412526041763293757582),(786,569518312424582728632111284358),(788,8892375604000108069040),(789,968376736571383955),(792,2072805),(795,138554573168812),(796,131957301903532),(797,138554371711148),(805,15906513073),(813,9335092941674486554767),(816,134704335896755),(817,8486466158038588162219),(824,8043712773423704948871),(826,270241818246070289),(829,8855369493972610318385),(835,113813010768017),(836,1540340479806816278),(840,544997683292143633),(841,14497112150),(843,2951834876848101343249),(850,1116992773615460380),(854,12483264570),(864,8560329705974331457736),(868,107212048482320),(870,63145348290970494991996903881921765402),(872,10551947481162623344671),(873,12322906976431257542726),(875,3357676757270472679438),(876,14351864145614343323654),(877,8486466158039661658246),(878,14499438098204019736582),(879,458800),(880,14315123789751604543522),(881,247605539200151558541587791890),(882,14942159955973048975366),(883,15089733908562725388294),(885,3449143),(886,1515568),(888,3547451),(890,1139547611097399374),(898,491576),(903,235847324745742),(904,3514655),(905,43432789884945),(906,7674777876554807623819),(907,486447589735653418),(909,7932924197847889428614),(910,58830449360938),(911,1139547611231617208),(912,563013732679901244),(913,1085468127255666827),(915,3187043),(916,11437233557518913028111),(917,34155844014167584500138018),(918,96218407903247),(919,968374537145409671),(920,270242369075757094),(922,247606446115877198397983440914),(923,335),(924,62871780463815627174445190),(925,3547439),(926,972895730972352647),(927,30225137972940911122120722),(928,995382389604581406),(930,16711983320),(932,3383607),(934,3547447),(935,104576031409769848825667615),(936,16107659376),(937,995409880751382726),(939,175929980952593),(940,136123914096138964260731154650329780404230),(941,80273610948675),(944,145657469730896578290034604044681771958290),(946,15791237168294584082458),(947,3547457),(948,14942313105852063088706),(950,80273610948709),(951,1026940025743884441),(952,711649014735487006),(953,3948067152569081397327),(954,15052993570294320398402),(955,133050705985670),(956,72845787487097679835955373),(958,3481935),(959,1035945575462789254),(961,15201202598604197003289),(962,72846193337989148746285250),(965,1080944184179867760),(966,7637740263871517638790),(968,3449175),(969,3514711),(971,13356005721448725102666),(972,68727060520977),(974,3514715),(977,702641815480746012),(978,1134992875118633051),(979,1116994974383554617),(983,3449191),(984,3481959),(987,3383659),(988,3416427),(989,11806898094157930905656),(990,10552627581337849225230),(993,8855419042361449373723),(994,125903880405126),(995,1884387),(997,1080950780377014302),(998,24294293571),(1000,1288077325875011610),(1001,122105197404644304371384354),(1006,111230326079539683489800240),(1007,409860005374976025),(1008,66800715536541482602315915),(1009,708174850121096000172169289742),(1010,64685206127272410331078795),(1011,396364600662482975),(1013,1094475876803010707),(1014,122408203798455938494070850),(1015,4169319978016350355473),(1016,8486488679886492393677),(1017,8043465012764586795031),(1018,2454431560583041301546289728946210),(1019,10551947485560401289245),(1020,626472924366146538418315321538),(1021,8892357563211104788655),(1022,100949254004974105169363023),(1023,54408008319311277428695055),(1024,8043618171432042995739),(1029,175925820325917),(1030,623997044324460250020454170818),(1035,8855085735304879267855),(1039,1116994972370288697),(1048,684627416971264024),(1067,1040455770481967273),(1068,8043708259925788049435),(1074,1135026961186938955),(1078,6287710402748657199031796390510598),(1085,1117024661197946937),(1086,1441220608355950647),(1102,121509457936414),(1103,932325396946477102),(1105,819735405792378934),(1107,837749804301860922),(1110,96723216136084338197880887),(1111,65894058065325255210238030),(1113,927821796849270862),(1115,963869287847886934),(1117,981864992377716826),(1119,981899081869263046),(1120,1080950781651591198),(1122,1135039612819472588),(1124,7583793169),(1126,1040449725516931207),(1130,15089999657227509891106),(1132,1135006073687965820),(1133,8855364983772758269967),(1134,138550948626493),(1137,1020138762372319218139260649560),(1138,563009333223710768),(1139,132505044082827),(1140,8006819269330750095513),(1141,1135040161635336285),(1142,9187523509178924023992),(1143,29233222134314316329596796922178167352546933522447),(1144,131953073455164),(1146,1116979579207491614),(1147,968374535332282392),(1152,596756015640326154993389813899),(1156,9187527987483609186358),(1165,5050916747929848818396837545836738),(1178,11879292987),(1184,517282369375258677201055587897399556145186),(1201,1080950781651681310),(1207,321),(1208,136905573720217),(1214,30226207906616834150203432),(1251,1094495120471548102),(1256,136351656902713),(1259,3383583),(1260,2629919),(1265,19260702768),(1266,3449209),(1270,13872496542763753201752),(1275,3383611),(1276,127558851551271),(1277,74962256293719262832951494),(1278,9335174029561080512725),(1287,1080949679992578107),(1290,932341891634348191),(1291,1288079525166702606),(1292,11142315338119512449038),(1293,113812742217870),(1295,1396182408629731366),(1296,9150666051479267909830),(1298,1441220604195176496),(1300,14020088512500382261301),(1301,132506722082992),(1304,1121528814205984944),(1305,132506990739663),(1306,1044962122311065775),(1311,15201202603551999328281),(1312,3514703),(1316,3383643),(1318,3416379),(1319,1292566082363932698),(1320,1134987379708313724),(1323,1040449725382910154),(1324,1139536064882999490),(1326,1040455770549117063),(1327,3481903),(1332,1026937277300359313),(1333,96768768532615),(1337,8892141388779454971934),(1338,3383639),(1339,3088727),(1343,1040432131183337622),(1344,3416445),(1345,1121530462063755417),(1347,932341891634380959),(1350,7932924192900087103622),(1354,932341340804694166),(1356,3383631),(1357,3416411),(1359,9335174030109896622264),(1361,1135022013384884302),(1364,1139543210836205744),(1365,1044962122311327951),(1367,1044962120432017583),(1369,1040432130981970062),(1374,133053390487613),(1375,13577366650333038239821),(1376,15503745190),(1377,1085481321395232934),(1379,13208413754460270542886),(1382,842269899086766219),(1383,932347939015483531),(1385,8486340030308973068315),(1387,16711983288),(1390,3481969),(1394,833263249520951440),(1395,25568968760),(1398,138554371571884),(1402,2028404384168011861222355525255174),(1404,6862832853051513225232),(1405,114859759865078813505060924),(1406,11142315338119445266446),(1407,6789226075725338370219),(1413,21476286524),(1414,837765749099577482),(1418,1116994973847191595),(1419,4612194982365254606896),(1420,8892357580805304344770),(1421,8486479672687237652682),(1422,932325396946477086),(1427,136352528539703),(1430,3481963),(1435,13577348635934797389872),(1436,13577348635934797389871),(1437,132505916866767),(1438,119310837670039),(1441,131951059410991),(1442,1396207697464320022),(1443,14020088508102268911676),(1444,8892141388778314014750),(1446,118211393167510),(1447,8412683685344585539734),(1448,13577366650333239574576),(1455,936862535503962271),(1459,1026940026482163906),(1463,1121521666105114818),(1464,136351858401432),(1468,1026942225773822146),(1472,138554640228553),(1474,132505044336838),(1475,8486326530506415587462),(1480,1085492868750647490),(1488,32340979549718945017864218),(1491,4462655056206179551408873255616652),(1498,1288079525166702614),(1499,1094495120471548054),(1503,1288077324264357913),(1504,8892357585203820658882),(1506,481935743771099215),(1507,100615380738099),(1508,136903627784342),(1509,175930249510941),(1511,1121528813870252208),(1512,571997214079711165617330774162),(1514,104576031414278396255133725),(1516,355817359065563153),(1519,62871780463815627778539664),(1521,936862535235395729),(1522,1085494518957400233),(1523,1035925232752582790),(1535,136903963369680),(1540,15906570445),(1541,153824247044126197521193770264095659122703),(1544,13208413754460270772294),(1553,972895730301067423),(1558,1121530461929537689),(1559,11437373169657520209951),(1560,981886983818403975),(1562,16979836958),(1564,1040450275608510671),(1565,1121528814205984976),(1566,1288072926217846801),(1567,37782916774041237999403034),(1568,118761684787223),(1573,118761684885527),(1576,12765709898993713274909),(1577,72846340947968885301567633),(1579,8929206035155875692742),(1584,132506990485680),(1587,1116992772810154000),(1589,1040450275608019079),(1594,8929264583050610270409),(1595,127558852821063),(1600,8523422700980246069390),(1601,136905574121529),(1602,75264524556531677361733805),(1605,9298280542513911234761),(1606,175930249535544),(1607,175930249535536),(1608,1139547610493149365),(1610,842273746773524627),(1615,136903627743435),(1620,114363102224523),(1621,133051108499513),(1622,15089945614031377539106),(1623,1288077325875011598),(1624,6368924221690545855929420603539496),(1625,7158165463545855164550),(1628,1094493471136735379),(1629,1135039612819472587),(1633,12765628834750780792858),(1634,10551947485560669921311),(1638,133606837706953),(1642,1044962121035997319),(1647,1121530463137489065),(1648,8966090515553747280019),(1650,1117024664621359281),(1652,116009685147786),(1654,118210788794518),(1657,8043708243427744768027),(1661,123615100291544634567647238),(1662,175930250043445),(1665,562982392235900954),(1666,1026942224498704541),(1667,8412688189493700214941),(1668,175925820301337),(1669,9150404814659709632569),(1672,12214550582),(1673,932356186829086859),(1674,132505044336782),(1675,981904030141407378),(1676,8486322025257252274310),(1679,12214829110),(1683,981898531508961418),(1689,94905289007702009469853725),(1690,1288079523287638030),(1691,968388282986668167),(1696,270248416456818714),(1703,837765749099683982),(1708,4612194984014522048529),(1709,1040432681274695830),(1711,7158124910807975280774),(1712,113812541137055),(1713,7933036814229268979851),(1715,175925820260381),(1719,1040455773166624934),(1724,125908511481958),(1725,8412692696942356586638),(1726,1117024664621359272),(1728,1044962121573064870),(1732,128107534688406),(1736,1441220604195102737),(1739,963870386017198219),(1741,7158165463547197513866),(1743,1135039611141693582),(1744,1121528813870399654),(1746,113813010899089),(1747,9150422813659485626426),(1754,576949579437753854169768378502),(1758,8080547694432385982598),(1765,14765719633),(1768,981898531710288010),(1774,131957301805227),(1777,1049448126799470726),(1778,128106460790951),(1779,1067455378080784550),(1780,130305752514731),(1781,10603937822),(1783,76171477306276163790143656),(1784,13208337187767973437478),(1785,16175112368),(1786,9298194954321929101383),(1787,599232500292500697545736077446),(1791,569518312424582741825109966982),(1794,1080981022718935184),(1795,58639691477383589835980938),(1797,932341339932188702),(1799,1121523862846480534),(1800,1117025763930808425),(1802,16711983319),(1803,107214665932886),(1804,1080961228892078239),(1808,1085481322938753183),(1813,8412710712440646025373),(1814,133052987965608),(1820,1089984369185923153),(1827,68915671629080378624770198),(1830,842269899086995622),(1836,1040432681274720431),(1837,9298280542513306992820),(1839,1121521114201645228),(1842,684615870421245976),(1851,963853886832238615),(1852,837769589873303595),(1854,711654509138894875),(1857,7896044219949998620695),(1859,1121528813870317752),(1860,810742502202146832),(1861,1035926881885814886),(1863,3948013091778682150929),(1864,1089956877838016539),(1865,1085495067438088337),(1868,11437373169657520111647),(1870,175929444237359),(1871,175925887426585),(1874,11807051172558286553136),(1876,58639691477384140665700511),(1877,1085463728873529489),(1878,12322888959833724805134),(1882,297140974678129560683559657506),(1886,932341891634380939),(1889,16241877082),(1891,117570471175457090184601610),(1892,1121530463808970936),(1893,136905573728409),(1894,76171514199765414411894955),(1895,132506990280849),(1896,8043744286519219970071),(1900,1657386792259280913),(1901,122406174417886809864421391),(1912,8412706208291061620930),(1913,96768768688143),(1914,1022417731935420554),(1917,1121529912375025817),(1921,1288112512663248927),(1924,55617339620464475131740191),(1925,1139544861982818365),(1926,1117005969499996217),(1928,1026919682966642856),(1931,1116994970222714923),(1933,1080966172666880043),(1934,86447494243346119557873678),(1935,7600896314764337471503),(1940,10551929455767118389273),(1941,9298140900131283918875),(1942,72846304009446391815987376),(1943,11584825526706189361181),(1946,1022435325195247754),(1951,1040450275608486038),(1954,8412692695292820635790),(1955,133600864059416),(1961,1040455771018895529),(1964,69823878766430176404488331),(1974,8043618171438351753274),(1977,73450656225275166661820566),(1978,571997215260455925765106925736),(1979,1040432681274704047),(1980,114856882069391936083296316),(1981,1010196855453372303454191026242),(1982,8597020504648110669993),(1983,623996742093014339266683461804),(1993,7637776301465502171283),(1997,91279507839653695482691598),(2001,30225248662412552969740306),(2002,8043618173089632895114),(2011,11585361481450796834863),(2020,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc10481b1112d 0x213206bc0f901ae 0x243c19b81178382 0x48c42640418082) (w 0x53e19c8347121e 0x21cc0a780411381 0xfc436f83930662 0xc404a8a6b054a)) (q (w 0xc635989c301ae 0x25403780a90171 0x6e40aa83328083 0x1bc03f88970366) (w 0x243a05cc98b007e 0xcc419c80d79eee 0x25406e8705054a 0x53e49489c30706))) (q (q (w 0x253c068816b1d85 0x8ec1fc415786c2 0x5641c48095053e 0x24a44e18873112e) (w 0x60649489c3126a 0x604037811d0b0d 0x4764948873112e 0x195c0aa8f931bc5)) (q (w 0x37a401a83f90eee 0xa7c150823b1952 0x2a4234846b1252 0x1d9c2468b0b012a) (w 0x21cc1c489bb04be 0xd608e89c31252 0xd40de82071049 0xd608e892910e6)))) (q (q (q (w 0x1d9c0dd81b70751 0x6064b489b504be 0x602183c51b060d 0x24a41c4811d006a) (w 0x225a01ac8731386 0xd4c189411d8372 0x2a40c688968613 0x2bd2189c09500de)) (q (w 0xac4010807101f6 0x20940c6817f1a12 0x7040e18897109a 0x253c46780350372) (w 0xe9c1108361133a 0x1d544fb87110eba 0x1af4681838306d6 0x160c34286d4863f))) (q (q (w 0x225a199c4891632 0x3340bf8353836a 0x1d5c1a3873f109a 0x26744878c911382) (w 0x3bc18443e1904a 0xcdc4e0884d0d02 0x19241f040ef8672 0xafc71680ef058a)) (q (w 0xc2616a80950586 0x1a042fc85830da9 0x70442683471382 0x21321f0c951133e) (w 0x25a41a38c3d06a6 0x193c64883331382 0x3bc487830907c2 0x38b41bf8abd0dbe))))) (q (q (q (q (w 0xb1415f82c3104a 0xd844a8899f054a 0x1d9c1578711012a 0xbcc16a837b04be) (w 0x3e418b84a681df 0x472184c33105aa 0xabc388830902fe 0x17fc3fe897a8667)) (q (w 0x1a6c26086f5135a 0x1a544e085ef0486 0x1ac4336898b0666 0x160c23789b50daa) (w 0x194463086530bae 0xabc5208951133e 0x3452121c27513ca 0x262c38b89690626))) (q (q (w 0x10744da86190d62 0x26d430a82af0e22 0xd8455e82430c32 0xb5c1fc837b01de) (w 0xb24596831f1386 0x90e0f18f7c81df 0xb5c36f830905b1 0xd846a08abd023a)) (q (w 0x3844322411d854a 0x123c3fc88250572 0x3542a842d788de 0x7c443643098dbe) (w 0x1bc02280770542 0x1bac04a894f0412 0xc1453f404584ea 0x11b402c8d268627)))) (q (q (q (w 0x1c8417d8704863f 0x3b32199ccad11aa 0x83464a43538bde 0xa846f2846a886f) (w 0x25403787e2887f 0x11fe21f865488ab 0x13fc44b81b90069 0x2132243c50d01f2)) (q (w 0xce41a3890f018e 0x3a1a063c331012a 0xcc406389c10a4a 0x125603f85468913) (w 0xa944bd84890dbd 0x8cc11585d28913 0xa9406e89288467 0x11d42c944999386))) (q (q (w 0x1f241c68391018e 0xfc436f83e70c36 0x16ec46789b50492 0x270c4dd82a512d2) (w 0x174a063c97b0912 0x3cfc14b852519ca 0xc406383ef1902 0x25ec04a899f0932)) (q (w 0x192c0f740c78912 0x196c292846b00ce 0x169c1f78aab045e 0x18e40f7860880cf) (w 0x7be358802918ea 0x7be0f7852519c9 0xa5e29283ad1381 0x167471680c10161)))))) (q (q (q (q (q (w 0xfac52c82970052 0x7bc51a85cf121e 0x58c08e823b10ae 0x19c4b4833510e6) (w 0x26d435889291316 0x122406386b30b4e 0x2544a8899f054a 0x1cdc369402992f6)) (q (w 0x1b4a058cdcb00cf 0x1f7c3be88970a82 0x2c4293884d0592 0x25a41ee83eb14b2) (w 0x28d455585cf121e 0x24a42d38951133e 0x25ec358898b0d66 0x30604a89b51376))) (q (q (w 0x4d2063c5251af9 0x57c702814d037a 0x14342848c5701b6 0x25a405883dd0bca) (w 0x262c2d38a5d136a 0x1ac463a8a590c12 0x90c063899f12a2 0x30404a80290d66)) (q (w 0xdcc75e40b192f6 0x31c05883ef0256 0x1acc4a880c10486 0x2542d38a5d12f6) (w 0xe5c74840b18052 0x267c11d8bd101de 0x225a060c09512a2 0xa7c25684030dae)))) (q (q (q (w 0x36c04786d50182 0x143428486470946 0x24a42d385cf0baa 0x2cec4b4841f0d66) (w 0x25ec358898b136a 0x167424f8825012a 0x267c4a880290be2 0xf74033408f8162)) (q (w 0x25a4237808f0183 0x262c4da8b3b0b3a 0x254401485f10d62 0x2aa2047c0b1133e) (w 0x2c40478b670b36 0xa44bd8951133e 0xcc419e80d6811f 0x28ac4e085d70896))) (q (q (w 0x149c5b38525109a 0xa44a8899f0a22 0x7d2058c09512f6 0x9dc1ee877d095a) (w 0x169c57685cf0592 0x191c4b4808f0052 0x11bc5e083d51676 0x2c42ce849f104a)) (q (w 0x2e2063c99f12a2 0x1df44da86bb0062 0x1ae40a740b98592 0x31c51889c10172) (w 0x25a4237849f104a 0xa40588b3b0b3a 0xc401a40b1811e 0xf6c68284dd0a16))))) (q (q (q (q (w 0x177c03984e318ea 0x25ec4a8899f0162 0x15ea014c08f0052 0x9fc5408b4702ea) (w 0x25444cf8563136a 0x26ec04789c312f6 0x2f144b440b18052 0x142c79f89b50946)) (q (w 0x262c4bd80350062 0xd205cc08f11d6 0x2e604780b90d72 0x2ffc23780d516a1) (w 0x8bc1fb8384818f 0x169c1648add018e 0x26ec04789c312f6 0x26d405c80b10052))) (q (q (w 0xe1420389688163 0x270c2d389b5045e 0x149401489bb011e 0x1ae44c5897b0162) (w 0x2c429289c1029e 0x3a2014c97b011e 0x1c82047c9d7045a 0x81476589bb0cda)) (q (w 0x323419883391382 0xbf4426808f0eba 0x26d4014890f0226 0xcc4382408f8706) (w 0x2541c1808f1eee 0x15241988308811f 0x2c604a89511eee 0x2c44878cc50a7d)))) (q (q (q (w 0x92412f875d0916 0x2c604789c30052 0x17bc5e785ed0815 0x31e08984568173) (w 0xd8c11e40d78052 0x14fa074c2d90e0a 0x23e04789c301ae 0xa74079846105d9)) (q (w 0x243c10685d50542 0xd8405889bb011e 0x169c01484f1012a 0x1d7417f86e2811f) (w 0x275c15a82b113ca 0x87c10988250e1a 0xce4037809b08aa 0x10dc487843f0226))) (q (q (w 0x12342eb8777018a 0x233c2f682dd159e 0x23c4948031133a 0x13c42d380b91382) (w 0xeb2058c0950052 0x1ef408983390e52 0x122c0cf8029121e 0xa72062c25f0e9a)) (q (w 0x2c4062820d05da 0x13c404a80b91382 0x8da058c5a70052 0x2e61068a351c9a) (w 0x7c4395833708b9 0x1bc02282a1104a 0x243c3de81130fa2 0x26ec12f848b0172))))))) (q (q (q (q (q (q (w 0x23c49480310162 0x2544ce88cf033e 0x10d2022c5a70052 0x42421a408f866e) (w 0x7c412f874d063a 0x11444b808f0052 0x28c05484668163 0x13c404a80b10542)) (q (w 0x11444b85a70052 0x83450a802e8163 0x11444b80b1121e 0x169c01484f1012a) (w 0xc46ad890e805f 0x1b7c55e8331011e 0xa9404a81b907e2 0x70409b4045805e))) (q (q (w 0x133c01880d9157a 0x83419385d51ab6 0x169c01484f1012a 0x1b7c19883f1008a) (w 0x2132014c02f054a 0x243c022c33701fe 0xa941f886df0052 0x34142bf4029805e)) (q (w 0xbe4a8899f14b2 0x1161f880450dbd 0x112047c2e512d1 0x26ec022c8250572) (w 0xe2c04481568163 0x3a7c104823d1252 0x4041a483370746 0x225c4398969109a)))) (q (q (q (w 0x6f40e1848f038a 0x97c24582490eba 0xfc7618abc8173 0xc7444b82890372) (w 0x97c3a689b50826 0x1b7c4b482af1482 0x15440db40c58e0a 0x31408088970372)) (q (w 0x213419b86df0e0a 0x1402062c969136a 0x6ec439889700fe 0x12344b480c50382) (w 0x122c05c88250162 0x106a058c46f04be 0x34d44bd898b0a4e 0x104c03f81c70226))) (q (q (w 0x20944a8899f033e 0x1acc0db40b990e6 0x6ec42683370dbe 0x40408b40c5936a) (w 0x2e641284130172 0x24a406bc3371015 0x6ec0628873109a 0x2c405c88970372)) (q (w 0x97c24582490eba 0x31657d89c28173 0x267c2b18a59005e 0x14dc426402f92a2) (w 0x1b7c1d683371382 0x2e41fd896881b3 0x185420e81c50a4e 0xc5401484f50476))))) (q (q (q (q (w 0xb2459689b50caa 0x36415286530c32 0x1d743f4802f0b3a 0x2e605880950492) (w 0x14944bd83fb011d 0x2e442687831382 0x186411d8615083a 0xa9432a865309ea)) (q (w 0xbc2ce851101b2 0xb243ae87e9165a 0xc5401489ad0492 0x23e04a80b1136a) (w 0x296443984b11385 0x267c2ce8d070ac6 0x26ec05889b512a2 0xcdc47740b1811e))) (q (q (w 0x21340808349030a 0x20940de81c5112e 0x1d7437d848b0572 0x1444124825f01b2) (w 0x26744a788cf0162 0x105a047c08f1376 0x1c1418489c31796 0x1d740e2884d066e)) (q (w 0x3742022c0450492 0x25ec03789691ac6 0x262c3fb8d3517aa 0x2f0444b85630aea) (w 0x26d418a876f0376 0xf445c88095079e 0x1c12058c99f12a2 0x2c442683370aa2)))) (q (q (q (w 0x1e7412f848b10e6 0x23c02289bb055e 0x148c00f897a8163 0x167419b8e9f0a22) (w 0x7040dc8581109a 0x1d7412f83150162 0x1144dd8b910492 0x267c4a8808f07a2)) (q (w 0xa941f98dee803f 0x17e42fe89c1075a 0x26ec5c8801f118a 0x2544a8899f008a) (w 0xf441e783150052 0x1ff4056401f811e 0x11601489ad1316 0xdec35983e11579))) (q (q (w 0xafc58586df1c5a 0x194c32782a50586 0x25424682490eba 0x2cec5b38062811f) (w 0x1acc36788bf031e 0x18e317848d0d62 0x14443b787831099 0x23a056c951133e)) (q (w 0xa44a8899f00c6 0x18e00f890f012a 0x1dbc4e084fd1099 0x26b44a8899f16de) (w 0x1f72047c5110052 0x2c6c41285250572 0x167404784411b4a 0x1f2404a86190d9e)))))) (q (q (q (q (q (w 0x26b403189bb0492 0x10f444b40b18052 0x7040dd837b1cfa 0x24a44c5884d0daa) (w 0x1ac419883470cda 0x270421789ed0d66 0xa44d682490fb6 0x26ec2ce85110162)) (q (w 0x2c600f890f00c6 0x349c44b81030081 0x1f943bf884d0c4a 0x7429b897b0fe2) (w 0x23c1e780b117fe 0x7c48780950b3a 0x10601480631376 0x14a445f80b704d5))) (q (q (w 0x183c0d240b1803a 0x24a4608816304ce 0x26d445f86b307ba 0x9d43d782af0f3a) (w 0x262c4398563135a 0x26ec04780b11382 0x15f42c0857500c6 0x1044cf895114b2)) (q (w 0x106014801f121e 0x58c13380c906d1 0x1bc44ce8929157a 0x2c6439801f04be) (w 0x9243e482d70081 0x25444cf80631376 0xcd455e40418052 0x26d41f886b30d62)))) (q (q (q (w 0x18e31e804112d2 0x2094534852d13f9 0x25444cf80630572 0x1c12031c63d0052) (w 0x21341a380b78612 0x27047088273038a 0x9243e4863d00c6 0x18e014804112d2)) (q (w 0x1fc5b38c23112d 0x1b4c01f897b07ba 0x1ac4412898b0ffa 0x18c4dd8493093e) (w 0x267c4da82af1482 0x25a400f890f12a2 0x11bc01489ad0082 0xd1c22e8272807f))) (q (q (w 0x25a401489ad0bb2 0x14fa031c63d0082 0x25a4292897b0ffa 0x26d401489ad0082) (w 0x15d420780448173 0x2e42ce86ab14b2 0x18c4e0815f136a 0x25444cf80b70662)) (q (w 0x290412487c9007e 0x1160208969055e 0x262c2b185810161 0x2c635886b30b3a) (w 0xabc520803f0172 0xf3c317839a8173 0x32405680b08193 0x1144dd80b91382))))) (q (q (q (q (w 0x1160148249007e 0x225a058c03f0161 0x12940de897b020a 0x7141e789c1109a) (w 0x2dc71c808f00c6 0x1f2401f8951133e 0x26b402089690492 0x2c428880450052)) (q (w 0x2c2c34d8f0a8083 0x2dbc31786530c9e 0x1d7401f8951133e 0x1044dd80b10492) (w 0x270406480ac808b 0x2c40148249007e 0x11201fc0411376 0xfe058803f0b2e))) (q (q (w 0xae41a3845d1049 0xfc4e084150852 0x26ec12487c90a22 0x132c39040418052) (w 0xccc1d087d7168e 0xfc4e1899d119e 0x396a022c2490fd2 0x24a42eb80311c1e)) (q (w 0xd0c02280dd0c82 0x9243e48331067e 0x270c30d801f121e 0x21ca022c68d007e) (w 0x23e5e5806381aa 0x14dc42680450756 0x9243ae89b50082 0x10601f89c31376)))) (q (q (q (w 0x321401886a11c8d 0xe0c15289290caa 0x25444cf87050dbe 0x7c487803f1386) (w 0x116296809508b2 0x1b1c58d80cb12d1 0xe8432986190882 0xfc4e18029054a)) (q (w 0x1fa402285370c7a 0x2dbc29289b50492 0x2c60208951133e 0x5dc03482df174d) (w 0x178443983290022 0x24a41bd83930062 0xcc405880dd07e2 0x2dbc2968537008a))) (q (q (w 0x243c04a8951133e 0x10401f89c3003e 0xe4c35c8f78808b 0x70430c8873006a) (w 0x1e0c1e7884d0736 0x270c01487e9015a 0x27040208511007e 0x166c2cb8249008a)) (q (w 0x7d4620897a8083 0x225c27f807f0206 0x1040e081b9109a 0xabc520825f0916) (w 0x2094246896908de 0x133c6fb4045893e 0x1a6315850d0d72 0x3ab403f8181112d)))))))) (q (q (q (q (q (q (q (w 0xe4c198806912f6 0x26b402288731796 0x10401f89c30052 0xabc52082490eba) (w 0x25a4237801f121e 0xc424f8825091a 0x25ec1ee8486808b 0x8ec2568ead03ea)) (q (w 0x2c2c11082b10886 0x24a41c180dd191a 0x127c4b48825008a 0x26b44ce846f091a) (w 0x10401f89c30052 0x1bc424582490eba 0x7c1578a4104be 0x32340e08caa808b))) (q (q (w 0xfc4e18929006a 0x231201ac2490eba 0x270401a80311b12 0xbc1e7803f1916) (w 0x167412487e90eba 0x31201ac041008a 0x9243f4875d007e 0x104022859d0ac6)) (q (w 0x27042fc853880d3 0x21cc0e0884d042a 0xd44bd80690726 0x1fa4022859d005e) (w 0xfc4e182490eba 0x186c168402f8082 0x1b7c19889b5082a 0x1f24020803f1386)))) (q (q (q (w 0xa401789bb0492 0x1784198808e8053 0xfc4e1809512a2 0xbc4dd82490eba) (w 0x2b34018801f121e 0xae441282a5012a 0xc601789bb0052 0x25c44b858700c5)) (q (w 0x110c11d829f00de 0x20940188929191a 0xa9415c82b3056e 0x1c4404a899d0052) (w 0x1d7401f89c3055e 0x26ec12f86f10492 0x1c1200fc01f005e 0xb8c3fd40298d1e))) (q (q (w 0x2862017ce591eee 0x63c41840319686 0xa1435b84e505d6 0x1da42008ac713a2) (w 0x19bc110826303ba 0xc2c320861505f6 0x176430d833b085e 0x14444218839105e)) (q (w 0x1ec412487c90866 0x213c42482c9165a 0x20f4213841d0a4a 0xd6422883b16ce) (w 0x110401a839b1095 0x62c5b385230a4a 0x147c422883b107a 0xd63578851108e))))) (q (q (q (q (w 0x1a1c0548f9b05d5 0x210441b8a17105a 0x11a403786b50d6e 0x211441d883d0316) (w 0x97c245873b0a3e 0x20da01ac01f006a 0x214415286b701ba 0x109400f8f2d0d5e)) (q (w 0x147c0c5803514ae 0x211441d8b67107a 0x1063578850807f 0x212c510859f0f2e) (w 0x14941648b2d007e 0x295c20e83ef1092 0x20f428f818b006a 0xd600f88451076))) (q (q (w 0x7a01fc235003d 0x1ad400f40458d6e 0x11e406089fa80c7 0x1abc00f40698c7a) (w 0x2560e18802811f 0x9140278bd91056 0x13e1c18849006a 0x5ec0b184050349)) (q (w 0xba04bc3830ad2 0x5b40b484950662 0x20ac0dc882d012a 0x1aec02782eb012e) (w 0x210420f8045106e 0x2144424803500c6 0x20ec28f8b91011e 0x89c00f4095908a)))) (q (q (q (w 0x1a45968140815b 0x20ac0e188030592 0x254425861b02f6 0x210420f808f10a2) (w 0x2114022883700c6 0xd442485250a46 0x1dd46568b3680d3 0x11d43e482fb0cde)) (q (w 0xc2c124844b0676 0x210c41c882f0c36 0x20ec5b384330a22 0x176401a8849108a) (w 0x1a44238525109e 0xd600f884b0082 0x1de46f782430ca9 0x323c02782a505d6))) (q (q (w 0x97c3b386b51082 0x2e4441b801f10a2 0x20ec03480350a3e 0x2d9c0648525108a) (w 0xd45c8852500d2 0x114422883b0a3e 0x2f042578060806b 0xc0a027cb3b0b3a)) (q (w 0xec246839b1812 0xd400f804f0d6a 0x20c2034c8451076 0xf4404acce11202) (w 0xec246873d00d2 0x211400f804f0d6a 0x2402034c0351076 0x13c00f40b187a2)))))) (q (q (q (q (q (w 0xd441d8845009f 0x50c0cc8c8a816f 0x1a401a8845016e 0xf4404a8c8a816f) (w 0x71a04ac83b108a 0x5440e3409f813e 0x11a405e809f1062 0x34141ed84fb193e)) (q (w 0x1cf404a891b1676 0x2dc41d848d006a 0x1e204ac069108a 0x1adc07240798f8e) (w 0x13a45e486a700f2 0x2dc59d809509ba 0x71a034c069006a 0x1a400f407996be))) (q (q (w 0x2561f782ce80d3 0x271c11a409f891a 0x2dc2ef8c56816f 0x2de2ce850909ba) (w 0x2dc1f58b790159 0xd403488450b3a 0xb5472c40ad9076 0x1ad40338840816f)) (q (w 0x14241ee883d1092 0x11bc5c8801f095e 0x2114034809f015a 0x7c35780351076) (w 0x200c103882a80d3 0x1a442581bd0372 0x372a04fc045106e 0xe8441586450b02)))) (q (q (q (w 0x1a442580350702 0x210407c8456815b 0x89a05cc0e718d6 0x17d41ed8b79088a) (w 0xe0c2b180e104a2 0x200c24a8f468183 0xcc47788a69107a 0x211435186ab0cee)) (q (w 0x7c04f882d1076 0x31601a859d106e 0x2c5c53482b91005 0x11bc06285d704a2) (w 0x1abc42880c10b3a 0x7c41b883b108a 0x30601a80691096 0x1902062c9d10e09))) (q (q (w 0x14456e82a51cca 0x152410688310ec6 0x20ec1c180c51972 0x2e402085d71096) (w 0x20b441b801f00d2 0x3260608035013e 0x212441e81211e8d 0x1d746c0859f0f6e)) (q (w 0x3142a4820d146a 0x32404788510706 0x212c00f88371076 0x2eda060c0c100d2) (w 0x1b4401b884101f2 0x12e45da8840806f 0x20f479f8c3901f2 0x323c3ae89d7006e))))) (q (q (q (q (w 0x20cc156808f10a2 0x27c41680b90182 0x1a4425801f106e 0x17644274037806a) (w 0x2144198871f015a 0x1f246478e9d0756 0x20dc15682490eba 0xd4034884b003e)) (q (w 0x20c2056c037108e 0x4cc247809b0e2a 0x31415288031972 0x21441c180dd0f32) (w 0x212c00f8837011e 0x2b4175803500d2 0xe0c0368c8c815b 0x3bc42b1804100db))) (q (q (w 0x1d743f480ad0c3e 0x1a401a883b108a 0x10601b801f106e 0x21442378a69058d) (w 0x211430f86af17fe 0x20dc034884b1076 0x3dea056c037003e 0x33f423a8721195a)) (q (w 0x3740978abf0706 0x213c04785d910a2 0x210c41c882f015a 0x211c034884b106e) (w 0x20f43e4875d006e 0x2b642482490082 0x65c4a084d71d69 0x323c64686c502b2)))) (q (q (q (w 0x15dc428882b11ba 0x50c01d83ff0aea 0x1fa402080ad0ac6 0xdc124875d0e06) (w 0x20e44178837003e 0x212c01a88451086 0x1adc04f882d00d2 0xa43204035803e)) (q (w 0x17043b186c315ba 0xec00f40298752 0x1fc28a84fe806f 0x10630f801e8077) (w 0x3a4a034c4af003d 0x1fc47f409f858a 0x1fc4b540ad901e 0x40401a40b9904e))) (q (q (w 0x316330850a8183 0x24c2064c679003d 0x32e1dc83bb170a 0xf2406ac5250b21) (w 0x19dc00f40d9877a 0x3060608e7681c3 0x7ea072c70f055d 0x17c0f240e7883e)) (q (w 0x22c072405f843a 0x3ddc17182c081cb 0x1bc2a340ef9cb2 0x5b41c1836881ff) (w 0x45e08d88b2820b 0x7a08dc81712cd 0x19ac00f411d85c6 0x4be32f801e8257))))))) (q (q (q (q (q (q (w 0x7a0a0c669003d 0x196400f41438cca 0x546259801e829f 0x7a0abc4b7003d) (w 0xba400f415f897a 0x5de137801e82eb 0x7a0bdc7eb003d 0x333400f41819972)) (q (w 0x6667b9801e832f 0x7a0d2c281003d 0x12e400f41b78472 0x5ce0b9801e83df) (w 0x7a0fac301003d 0x3d400f420789ca 0xbe017801e81eb 0x7a02fc05f003d))) (q (q (w 0x3bc00f421f9df6 0x3be5078926803f 0x3c4092852b0189 0xf2062c3511506) (w 0x1c6c451403d8ad2 0x58c2b486cc81e3 0x12e02a804a844f 0x1566d0829306a5)) (q (w 0x17420cac1950ba1 0x2472117cde70c92 0x23fa11ac9190e2e 0x2cf42ce42378e2e) (w 0x29fc6f38649155e 0x1c5c4314239841a 0x1b1a121c5690f4a 0x12c46e824315ce)))) (q (q (q (w 0x126c186863b061e 0x97412c808f08f6 0x186411d804504ee 0x1f043b3880a8487) (w 0x25b443288770c2a 0x1864121892d1372 0xc3c02580630476 0xc3412e808f0c76)) (q (w 0x9dc12c847b0936 0xa9436f4243808a 0x111c31b82391bde 0x23c31d830515da) (w 0x9dc12c847b0936 0x6ec1ad4239808a 0xe2411c83f90b56 0x90c4c7891d10ce))) (q (q (w 0x126c186830f0096 0x18ec12c823b08f6 0x18c047827704ba 0x47457f404b808a) (w 0x1c8c017849b1bde 0x11412c825d0b6e 0x47613b808f0c6e 0x289411cc2a51efd)) (q (w 0xbda121c91d131e 0x1fb428880f90a1a 0x37943d48699063a 0x8bc2d085d703e2) (w 0x167c12185bb032a 0x1f6c3a68b2d0c26 0x92412f82c90eba 0x24dc4c089871206))))) (q (q (q (q (w 0x18dc12c823b0c32 0x23c13b8aed0866 0x12c08e804500c6 0x8be11b890a832b) (w 0xb5407c84d90255 0x14441178319063a 0x1a5434c874d0cda 0x1724008806304be)) (q (w 0x192402881f11bca 0x96411d86190bae 0xf54022825d0c6e 0x47413b808f15da) (w 0x463ed81950096 0x3a9438b8a2512d9 0x12c11a89248097 0x4420482a50097))) (q (q (w 0x18c11d86190eba 0x9dc0478637008a 0x12a008c249032a 0x4412f87670472) (w 0x96411d8619032a 0x18c04782770c6e 0xce41174011808a 0xcc408e823b0c32)) (q (w 0xce448141958022 0x44198811d032a 0x1c5c4c6401180c6 0x1864008896b136e) (w 0x5ca008c0630476 0x12a08ec1a50f8e 0x3b24152833112de 0x116424d80c906a6)))) (q (q (q (w 0x44576844704b2 0x18c04782770c6e 0x65630c823b008a 0xa943248c830095) (w 0x85c12f8de70ece 0x2411d8619032a 0x126c08e80c904ba 0x111c022825908b2)) (q (w 0x23c31b801115da 0xe92025c06304ee 0xe0c15286491906 0x167c02a82171bce) (w 0xb243b38b2d0c26 0x261c4c7891d04be 0x126c064811d0096 0x24223801108b2))) (q (q (w 0x97412c8aed0c6e 0x18640228063011e 0x3b42008c2770476 0x972025c0f914fe) (w 0x2bb42418ca9008a 0x156047801104ee 0x377431b84470529 0x4613b801100aa)) (q (w 0x274202ac24f0c85 0x107c2f140c98376 0x14dc10f41958c36 0x21fc1708456843f) (w 0x8d61c18704845f 0xea11bc0690315 0x344201dc9d71532 0x5a468f423982da)))))) (q (q (q (q (q (w 0x203c0dc887f0472 0x8e647c890b0386 0x56c36a4243808a 0x93e1298ebc82b7) (w 0x7fe18d81ff0631 0x16cc1e985b50d81 0x966155832284a3 0xd3c1a68e5f1ee9)) (q (w 0xce41d3426b84a2 0x1d9c3f4806c84df 0x9de2e08b4684e7 0xa060e08bcb10d5) (w 0x269a142c0451241 0xdec1c1838102b6 0x56e2db85b907a6 0x56c0de88c91039))) (q (q (w 0x195c24f8e888527 0x79c0f682a50556 0xa562db85b503d6 0x37cc14bc2a507e1) (w 0x24840ad82931336 0xa544cd4293808a 0x2ed41424295855a 0x56c14242b193ae)) (q (w 0x40c158875d074e 0x38544228331116e 0x260c2dc897115ae 0x7ac0f38293071e) (w 0x70443542b183da 0x236442284a318a2 0xb543188bbf0256 0xabc1ce8a9b0e22)))) (q (q (q (w 0x24840ad816d04fe 0x16e42d988b7008a 0x7ac149838f1306 0x344a15ac1ed03ce) (w 0x1cbc2df87c507ba 0xbac4b08a290fea 0x18342b38565083a 0x9143a782410c1e)) (q (w 0x265c46c8161035e 0x4ac04784a302be 0x1ebc54d8a8105aa 0x9d413f839d07f2) (w 0x16e40f385b303da 0x5b449e88bd03d6 0xe3c4c1892102b6 0xad415889a30526))) (q (q (w 0x7b40f381eb1d16 0x57e1528df282b7 0xb2a0adc04502b5 0x79c3278df3093e) (w 0xac62db85b503d6 0x22f42d481711039 0x27e42b642b5927a 0xad410d808b051e)) (q (w 0xbac14a83d908de 0x86e2d985b5146a 0x22c14781f10ba1 0x104215ac5b50b66) (w 0x79c16680c3038a 0x13421840c383d6 0x1f42348e890186 0x173c0f8828f00de))))) (q (q (q (q (w 0x86c15a89610ba2 0xac41648a5f0efa 0x56c51a82eb052a 0xf5c2d98293071e) (w 0x7ac0f681e70b6a 0xcc43548d0a8187 0x1f9c37585111d32 0x79c2da85b904ea)) (q (w 0x22dc48381eb03da 0x7ac0f681e71556 0x16d42e881f10186 0x714057415b8b66) (w 0x1ffc13a86eb063a 0x79c0cf81ed03d6 0x94470a8d0b120e 0x7b40f3815b12c2))) (q (q (w 0x30c2e881f103d6 0x16cc63b85b30b6a 0x33b4057415b8b6a 0x3854685831d01f2) (w 0x241c0f581ed03ce 0xcc456b8d0a8437 0x9460f581e703da 0x9c613885370e89)) (q (w 0x2582147c74d04bd 0x264c6bc815b01ce 0x57c1d640e79306 0x56e13889a3120e) (w 0x266c56380e7132d 0xb243d7877d02b6 0x25cc10d83dd04ea 0x268c128828f1d32)))) (q (q (q (w 0x39e061890704e2 0x9243ae8281015d 0x68a057c0c304a2 0x24840b68a250512) (w 0x9444c180af008a 0x30c124875d01ce 0x7ac0f681e711b2 0x6e444740af811e)) (q (w 0x202c14240af815e 0x97c3b380af10d6 0x2be03180c304a2 0xc8c061c1c110a5) (w 0x4dc40382eb0556 0x36c0158b1d1c16 0x46400e82bc81cf 0xf9c44d415b8ee2))) (q (q (w 0x123404788951182 0xf74449846b08de 0x222413a87910356 0x39c0e280f90946) (w 0x2252073c0451102 0x226447a842f0416 0x56c00e80330056 0x36c073858d026e)) (q (w 0x1a62073c8891122 0x23d42eb81ad14ee 0x56c00e8cd51132 0x128c07c858d026e) (w 0x56e073888901b6 0x12341cc84df1129 0x57e17584bf08de 0x9d423687910d11))))))))) (q (q (q (q (q (q (q (q (w 0x68e7058ab300b2 0x225440386911131 0x11bc246848f0536 0xf740af84bf0bae) (w 0x9d43c881ad0356 0x39c0ad81190346 0x3e425180db1112 0x16ac036874081cf)) (q (w 0x9240b0875d0fd2 0x222c2518bff0ac6 0x226c2c085aa80db 0x22342b185a302c2) (w 0x167444588791106 0x56e44a842f0a3a 0x2bc058889d1781 0x226447a815a82bf))) (q (q (w 0x1140f7888100da 0x224447b81250946 0x1dc40af818b012a 0x39c28180db0266) (w 0x39c03480af077a 0x256057818a80db 0x39e03483bd08ca 0xa7419882a50425)) (q (w 0x5b42f9415b9966 0x2064408844902bf 0x107400d842b008a 0x68c03e82088347) (w 0x3e406d806d0946 0x68e07385030266 0x62a0afc15f1769 0x54c2b1819d09c2)))) (q (q (q (w 0x128c1de81af034e 0x263a0cec45b015e 0x24740f3c383011e 0xfc41bd8379033a) (w 0xa8c192846b009a 0x16402b829f054a 0x4cc1de8d5f0856 0x68c17580db0a06)) (q (w 0x13603680e7083a 0x33a40ea815b0155 0x3e4026806f00a6 0x4cc03680db077a) (w 0x122026c0e70a06 0x1e2c32980690882 0x227c10982a5055a 0x2bc1de806f08be))) (q (q (w 0x11ac03484848093 0x1240578053877a 0x3e40ef81e106be 0x4cc03680db077a) (w 0x13407381250a06 0x24c02940498662 0x2bc024804d809a 0x32cc057804c8093)) (q (w 0xef428181330092 0x123c216404981b6 0x82413a8791035a 0x9c17b818f05d6) (w 0x3e409b801d001a 0x12403680db0946 0x1bc50d801a801b 0x7243b6820902e2))))) (q (q (q (q (w 0x1bc104401b8eb6 0x6c175404d9abe 0x3e40068123009a 0x3603680db077a) (w 0x3e40e0815305b1 0x124022806d0b1a 0x10ea006c063001a 0x1e440d5401b8382)) (q (w 0x11417b801b0e1a 0x1b407c80630946 0x36c019813707ba 0x11b2006c00d0a0e) (w 0x4ec01580330ab6 0x19c200dc00d01b6 0x3409d802b0066 0x36c00d84c307aa))) (q (q (w 0x126047889a8037 0x3e403782091c15 0x61c235404d81b6 0x141c1de804d1a4e) (w 0x11aa026c0af0036 0x2bc1de8053846e 0x4d40e280aa80af 0x36c02680570056)) (q (w 0x3600d8507001a 0x12fc05783bd046d 0xae00d800d0a0e 0x3401580a100a5) (w 0x2bc1de801b0a0e 0x6c46cb80de801b 0x1a400684810376 0x2bc1de818b02a2)))) (q (q (q (w 0x36c0dd81390066 0xef40c58069001a 0x6ec09c401b815e 0x6c4235402b81b6) (w 0xce00d800d0a0e 0x3401980270055 0x154c23e401b8036 0x6c09880db0b3a)) (q (w 0x18c68b402b801a 0x6c09880db0056 0x3d4478402b801a 0x123424781b9011e) (w 0x93c10686628067 0x136152867b0542 0x6e404788dd07e1 0x357c022804d008a))) (q (q (w 0x123c24681b10066 0x6c09681310056 0x3600680db077a 0x142200dc331064d) (w 0x1f1c095402b801a 0x13639d825e8067 0x2d3a029c0af07b5 0x2bc5c84057815e)) (q (w 0x24e0578f4480db 0x4a00bc0af002d 0x2bc4064013815e 0x37e057852081b7) (w 0x3202073c0af0a61 0x2bc6bd40f5815e 0x4960578a688247 0x2c62095c0af1781)))))) (q (q (q (q (q (w 0x2bc3144135815e 0x4e60578f58826f 0x2fa09dc0af0331 0x2bc62940bf815e) (w 0x56e0578e2a82a3 0x188a0c3c0af1a09 0x2bc788418b815e 0x676057823e8333)) (q (w 0x23b20d1c0af1235 0x2bc01f41ab815e 0x6b605781e4807f 0x13a0d8c0af1de1) (w 0x2bc017404f815e 0x17e057805e805f 0x1e12058c0af0161 0x135475a40af815e))) (q (q (w 0x1c8413b870507e2 0x202c4ec822c8393 0x23041d441df8226 0xbac122871c83c3) (w 0x79648a83b70766 0x3661c800d1e7d 0x290411d8ef303f5 0xecc1d882af0e3a)) (q (w 0x30ec4a941eb876e 0x7b62378619075a 0x29043dc81f90f9a 0xecc1d882af04fe) (w 0x7b20f5c1eb054a 0x7ec0fc87cd050e 0x9fc38e8a410f72 0xedc1d983b1055e)))) (q (q (q (w 0x7ae49781eb05d6 0x42608481bb1071 0x6bc1078dbd126d 0xebc1d981551a9e) (w 0x202c42f41ed876a 0x3a1c4a981b50672 0x2a5448a88e9029a 0x2d120a6c1eb03ca)) (q (w 0x365c41c8b0d066e 0x2a6c0f68a95029a 0x1e543c787670e9a 0xc540548109081a) (w 0x13c40f5804503ca 0x2efc1b18c2e8213 0x217a0a6c3371d3e 0x53441c81df0382))) (q (q (w 0xce41028952836b 0x53441c81b50662 0x1e543b3848b0e9a 0x4244418113081a) (w 0x32084c045122a 0x2fc5c2414d8a4e 0x20e4080815f126e 0x24541da83b3029a)) (q (w 0x24cc00683ef008a 0x220a05fc1eb0212 0x24cc1f780bf1c42 0x7ac02281e50212) (w 0xecc22740bf928e 0x2ec3084109876a 0x1df459685bf03f2 0xec413a82c90f5e))))) (q (q (q (q (w 0x250c05dc3b70766 0x28ca0a6c947017e 0x9d43d785bf0bae 0x2cb430886190762) (w 0x250c4a383b70592 0x53449783b3017e 0x5360478956817f 0x4220dac5250019)) (q (w 0x6e442f41df88b6 0x5320f5c16303cb 0xb24596814d8f2e 0x252c1db83b3128e) (w 0xecc0a640bf817e 0x251a0a6c947076e 0x18c49b83b10da6 0x7960f2888283db))) (q (q (w 0x2a6c0d7810902c6 0x11448a81ed0ef6 0xed41d9848d125e 0x7b62378063126e) (w 0x11444181091229 0x1efc42f879d0372 0xecc17786170ad2 0x24dc4ab83b5076e)) (q (w 0x237c122894700c6 0x7be0228915128e 0x2a04113810903c9 0x1d743af89f71492) (w 0x3cc19882a5074a 0xe0c0f7820d005e 0x2fc47d8045122a 0x251c031893712ae)))) (q (q (q (w 0x24ba084c08f03da 0x14442b180bb1676 0x1e4c3ce8189034e 0xf0c1d983b1055e) (w 0x1400188a91276 0x24dc4a383c1076a 0x4244a1893300c6 0x1e7c52482728007)) (q (w 0x14940278563034e 0x24dc1da83af0766 0x255c001810900c6 0x2c41cd4005811e) (w 0x123409986190eb6 0x13c2b180370452 0xed41d783b30302 0xc0848063126e))) (q (q (w 0x255c05f88fb0706 0x1c12058c005011e 0x2c42938839068e 0x23c4ab83830006) (w 0x11448a800512a6 0xc0a6894a8007 0x24da001c79b165a 0x11448a806303be)) (q (w 0x18c0f58936800b 0x144418045122a 0x1400181ae800b 0x18c49b83b50766) (w 0x161c08f2e8007 0x122c1d5872d0309 0x147c04940b18ece 0x632049c3ef001a))))))) (q (q (q (q (q (q (w 0x2ffa05dc08502d6 0x27641d340bf824a 0x2efc4ad410982fe 0xae436f4125907a) (w 0x5364f1818c8267 0x34da0c0c751124d 0x293c21d41df8922 0x5fa0f2c3610b56)) (q (w 0x23c4df417f949e 0x7b653f82ea83d7 0x161a0f7c0ef0e09 0x60c1fc8711050e) (w 0x21c44938895055e 0x884658418381de 0x1d9c37883a9074e 0x82e33686c4840b))) (q (q (w 0x1364d9804d1431 0x58c4058bc70739 0x1d741b0887101de 0x6e409389890492) (w 0x1d7406b40ef80c6 0x21c40dd884b0492 0x604077890d0372 0x9bc4ec8cae81af)) (q (w 0x49e00187ec81df 0x1b92003c003000d 0xc373420f8006 0x86e00183c68427) (w 0x1b72114c0030db1 0xc67d42378006 0x76e00181da847f 0x3b1a128c0031db5)))) (q (q (q (w 0xc06842718006 0x96001802481a3 0x1d62139c0030ec1 0xc04642778006) (w 0xe0018170811b 0x54a0b8c1911001 0xd840694153833e 0x21a442a800281a7)) (q (w 0xd941464191900a 0x1d9c39d818d0752 0xa06157825f0e22 0x85a142c15907f1) (w 0xae463341e383c6 0x97c3b383f1074e 0x94c13d805a842f 0x249443e89b680b7))) (q (q (w 0x233213dc9b91216 0xbaa0a0c7c70282 0x2041464287961a 0x8342c5428f8556) (w 0x263c048889a8527 0x263c048892c852b 0xe7214fc89b008a 0x1c1406782671f46)) (q (w 0x70c43b88dd07e2 0xa7c0378d15083a 0x263c4968315134a 0xa7e44d80451e56) (w 0x1dfc02bcc9f00ad 0x65c68a846b0532 0x25b4551806f031e 0x2ed461e818d01f2))))) (q (q (q (q (w 0x114496889b1e56 0xabc388898f0c7a 0x1dfc09880568563 0x65c68a846b0532) (w 0x15e054848d031e 0x149c29288e31389 0xdc02785110b36 0x69a15ac63d12b2)) (q (w 0x1d42318189070e 0x11bc23b847300f6 0x25fc6fa877303f6 0x15c4b68865056a) (w 0x29043c9879d0562 0x26944dc8249055e 0x26c44c7804511ae 0xad46fa897e80af))) (q (q (w 0x69c5f1829e834f 0x7c42eb85c307ba 0xb143d880f30caa 0x20a412482c9093e) (w 0x15e4d8804500ae 0x24b44b6808b0529 0x11444d805705d6 0xa7c7478828834f)) (q (w 0x114496889b034e 0x15c17589b9131e 0x237409f8ba0834f 0x6e4155892d10ee) (w 0x15c17581a709d6 0x1b8202bc0451372 0xfc436f8391068a 0x4fe124875d19fa)))) (q (q (q (w 0x60a0d3c1031005 0xc5c16c41838432 0x11c12641fb873a 0x93611486e08433) (w 0x245a14ac0911175 0xa7e0ea816d008a 0xac61c1808f12b1 0xa7c02288a707f2)) (q (w 0xa7e45d81d50476 0x78e12e81e31619 0x229c13381b90f45 0x221445d823b008a) (w 0x75603181d5053e 0x9761f18359055d 0x356a0eac01903a9 0x2abc175429f8626))) (q (q (w 0x22411b8114856b 0x45605d8a17176a 0xf2c27883770d25 0xb0612881dc846f) (w 0x662161c66d0d85 0x66615082a30462 0x2712118ceab05d5 0x38401942238446)) (q (w 0xaa163c0690067 0xbaa015cb4d07ca 0xb1417542cd8136 0xab4012825e858b) (w 0x1434091850e859f 0xb6462581608247 0xb4607c876482c3 0x95a15fc2bf05d5)))))) (q (q (q (q (q (w 0xdfc2c742d78706 0xb7e22c82ea85bb 0xb8e4288383106d 0x27a172c20f0e49) (w 0x1fc048409f8bde 0x26240c088951046 0x20643cc891c8303 0x331449642e9931e)) (q (w 0xa42176c98f1226 0x216a148c1cd0396 0x6646ad42ef8486 0xbf61c181c885f7) (w 0x3da17fc3810e09 0xbf448640f78706 0x241445088f91216 0x3de07b889a8603))) (q (q (w 0x97c181c2a70409 0xe0c182c0dd048a 0x83414f82fa8613 0xc361a3880a85f7) (w 0xcc4187c8dd0e09 0xbea189c02f011e 0xb640c680f900de 0x30218bc2af0e22)) (q (w 0x244405c8319838a 0x5e607c81788173 0xc76106855d005d 0xb6411e808901a1) (w 0xc7447c80c10412 0x70440f86df054a 0x24b42978cfd10ba 0x1d9c13f8a9b011e)))) (q (q (q (w 0xabc38880bb04be 0xd9a18ec9251256 0xbac045800304aa 0xabc388891f063a) (w 0xc7613f87b906e2 0x216c0e289d11015 0x14bc1774325815a 0x1e1c25482ed0226)) (q (w 0x330c06784cd000e 0x23c13d841f0e9e 0x1bc04482eb05f6 0x115c04886d101f2) (w 0xdc405d831d02da 0x2a6c3dc87110ece 0x1e13f82af04be 0xbbe3dd81c109ed))) (q (q (w 0x210218ec1c31031 0x5e421d43298382 0x32344c7433382a6 0xcd6017808f0662) (w 0x22c001831d06cd 0xabc38889811172 0xce417780e8867b 0xcf417583351206)) (q (w 0x24744c6825f0ece 0xcc405b4007800e 0x1c2c526802d020a 0x5b41c18179176a) (w 0x3cb405e8bde816f 0x12340498d6f07de 0x23fc43e896c82f3 0x1f4a177c91912d6))))) (q (q (q (q (w 0x83c094875706fe 0x2dc17541298452 0x26e4114c419041f 0xb6c1288742866b) (w 0x34216dc2f304a3 0x8f4038807705e6 0x1de382820905b2 0xdb219ec753117d)) (q (w 0x25b21a1cfc90922 0x70443143498452 0x29245408965044e 0x1d743af883d13ee) (w 0xd2447f82ef00ba 0x246442c896d0706 0x1760478007033e 0xbbe050831f1565))) (q (q (w 0x229a18fc18f114e 0x77e24881df0abe 0xcac1198b710595 0x1ce45ef8f350282) (w 0x5e42938f2d097e 0x7d418f81df091a 0x1740cf800d07de 0x1440ba81d683bf)) (q (w 0xeac07c82a514fe 0x2c610687670162 0x1f9415285591619 0x3a0c24680f381e6) (w 0x2e0456182470696 0x834017833108f6 0x85441b431f833e 0x204424881c50693)))) (q (q (q (w 0xc7c17582490006 0x229449581df05ee 0x77e047805d123e 0x63c2f282ef03b1) (w 0x2dc40a0832a83b3 0x2f416580ab1e6a 0x3cb425f8ef50466 0x123404981790a4e)) (q (w 0x7640fa83ef001a 0x1740cf83ef03ea 0x236407c829e8157 0x12345c08ac301e6) (w 0xbc198847b016e 0x8a441440b7841a 0x33c16d8224817b 0x8a40b688d70b8e))) (q (q (w 0x2f42488469083a 0xc54000806f1d1e 0x2dc17583350b76 0x23c02e81df0156) (w 0x2bc2268b848003 0x144449587a7091a 0x2744152814c8157 0x24c2938f2d00de)) (q (w 0x2ac0b6800d091a 0x17400683ef007e 0x14442a2400d8002 0x2e1445f8b3b0882) (w 0x42201fc48d067a 0xc1a055c15311ba 0x70441b821514ea 0x123401f83dd0156)))))))) (q (q (q (q (q (w 0x24ac47c87a70226 0x417b805d011e 0x2ac0e08850815f 0x275c19c8113042a) (w 0x2ae4e282ed1226 0x90c42d856907bd 0x2ac06383831216 0x417b808f033e)) (q (w 0x174246800d015e 0x256459380fe801b 0x3448b836f11fa 0x6047805d0002) (w 0x361f781f503b1 0x2e040e087f301e5 0xccc00682f7091a 0xcc41d3875d13ae))) (q (q (w 0x263c1c1820d005e 0xbaa02ec95d123a 0xe0c4c3805d060a 0x260418a808f131e) (w 0x176000891d000e 0x12aa055c3ef007d 0x8fc01f878907ba 0x1f4474c81650046)) (q (w 0x2ac17b8ed101de 0x1d744eb874914ea 0x23c4c7838310fa 0x263402e89030672) (w 0x445c895d123a 0xc5c1754001800e 0x9da011c0e5000f 0xd041ca405d856e)))) (q (q (q (w 0x1f24099875704fa 0x54c0b882550492 0x1af449388a5123e 0xeb41bf805c8157) (w 0x2b410b88091036 0x24e40f3854880bb 0x97c3b38989123a 0x275c78182fa815b)) (q (w 0xeac0a6875d00de 0x24c17b40af82da 0x24422b806f0226 0x3040e28822816f) (w 0x24422b890d00fe 0x249c3e189890046 0xbaa05ec00112ce 0x5b401140c785f6))) (q (q (w 0x54a072c96b1256 0x32b409f40ef8386 0x33f42d087ab0e4e 0x107c055892d0f2e) (w 0x245c48f89250a92 0x16ec011837102da 0x3aa011c25f0ece 0xc5c0f482eb0386)) (q (w 0x246442c85490122 0x1d9c3dc80231262 0x67c12f827f01ca 0x40568001017a) (w 0x7fc08782e48047 0xadc0678735047a 0x9bc210841f0566 0x23e43d38925075a))))) (q (q (q (w 0x1d343b3891f1256 0xdc412f848b0176 0x242a055c27f0f72 0x8e419240e58632) (w 0x84c3c484a90226 0x1d3c66180cf099a 0x2e402e80e5083e 0x24422b87130112)) (q (w 0x2ec1b880ab02da 0x1e7412f848b0ece 0x17613f87b9055e 0xce4099831d0f75) (w 0x97c3b3898d1206 0x2052044c0bd0046 0x22bc09980ab838a 0x8c044805d1e1a))) (q (q (w 0x8e2dd819f017a 0xe0c02ec08f1389 0x3e417d8b148113 0x285c5da836b00de) (w 0x15243ae89d713ee 0x2260b689550112 0x2e6493822903d5 0x2d4407c846f0871)) (q (w 0x24b46ad82650c36 0xcc41a083450742 0xc5c058816b011e 0x249448f8283031e) (w 0x1d9c2a482490f92 0x5dc91704be 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150670555078358155295),(1,450385803542257681),(2,1414162721943052317),(3,1040432122323787802),(6,69823509831548704025665711),(8,1941675),(9,98967590600843),(11,98967590600851),(13,100617260679225),(14,136903090692231),(15,69822255308818909634895902),(17,9150625511934453563423),(18,130869909538296972991258638),(19,114363102060679),(20,4612231016111954952240),(21,118761685901513),(22,4612095878432829988886),(23,1085494516138827951),(24,91282754466637057448337422),(25,1121522765348356274),(26,14429650968),(27,121510666363086),(28,932332544376094855),(29,124829560836968210466332689),(30,4612167953620597448730),(31,8892312542059512668216),(32,1121528264047386837),(34,187),(36,10604216350),(37,571994192503022884788084400151),(38,8854941590977664901134),(39,8892366592403075424450),(40,96768768655499),(41,116561924391106),(42,61146921975065661993044060364001869858),(43,9298244507118278729852),(45,61057284826165919385501835),(46,16644014200),(47,9187564043225643221160),(48,8486475169637500330190),(49,219),(50,10133692430),(51,481935193277063238),(52,14430150867),(53,65285942272292748158779406),(54,132505379938498),(57,132505983885488),(59,2140074544368091054097),(60,62871780481830575305588880),(68,5030609566225566771731239832870943),(70,193132550029904561722414415878),(71,253),(72,50031738740750),(73,127008023109774),(74,116562259992770),(75,72845455040316057116434461),(79,9187564043225038971025),(83,7583760431),(85,113259965956112),(86,8855477606753758535770),(87,571983612962863342091923488799),(88,1072125896645383018444856164383),(89,14362787926),(91,69823103872510913023500319),(92,72544072410409947817009183),(93,38385657297646411153189440975597420575),(95,9187469458837106868369),(96,83566574952471),(97,86871686496284),(98,1121514517198987417),(99,1040432129304018990),(100,136351656960057),(101,16174833742),(103,50032745373715),(104,2140056527770289782790),(105,8043708236829399703574),(106,9187514494833246453960),(107,131952066846832),(108,1121522765482541251),(109,76171514199754417685233858),(110,8389091376),(111,1121515618656944322),(112,16712114389),(113,11437526317883373985814),(115,1121515617918664857),(116,265743168031678486),(118,856730677555827131793988878428),(119,981886983079190555),(120,7932816104309470052406),(122,1040449725315334286),(123,9298276005923363708958),(126,9297870661063897899023),(130,11585118278274758623263),(131,119860392173706),(138,47521746761534239977301491585122500626),(139,62265066808017147323080719),(140,824242854582894622),(141,8855364976076176875535),(142,1121528812997632181),(144,109412398870107956041179215),(145,968387732626915470),(146,86446092236734625036361754),(147,14942407690241203429452),(148,6490670684883363956988357170511878),(149,1085488470972596418),(151,16443531443),(153,7583760401),(154,1085484072456282306),(155,1085495067773780144),(156,8523364149783822516363),(157,968388832742883478),(161,1859763),(162,2515288693821595278891962281033762),(163,2250768520160596975641),(164,8892168412026620747834),(165,75264155630656302175609001),(167,2007267),(168,8892375595202806931601),(169,981886983817388059),(171,14295916691),(173,995414829090488477),(174,6862837357200896417807),(175,3357676757270472679446),(176,7969961764346052993050),(180,55010736960401652639285265),(183,981871585487577118),(185,1121520566660423861),(186,12282388627),(187,136905372786901),(189,101167351980179),(190,136903963369553),(191,2213875024314985824278),(192,8855419026970434732111),(193,8855274911783164182575),(194,157232243326990),(195,121509458231453),(196,465522895143708307142464802077541291606022),(197,810744151738220686),(198,157232243359758),(199,932347389729431687),(200,702640709861367836),(201,79172421369905),(202,309519165923762285324668370958),(203,16174932169),(204,833264898855452814),(205,7600896314770914394139),(206,6863013053119621095596),(209,616566985831239834895430254786),(210,1121528813870047413),(211,5608458764584881414160),(212,1540279456911376406),(213,1121523864255873208),(214,9187564043223227007144),(215,1558295504352788506),(216,990910679506084034),(218,136904701567183),(219,136905372786861),(228,37783359590500440478285858),(233,873790146729820294),(234,107213860454534),(235,873796743799586950),(237,2170470385494807215189839824936994),(238,14905419600110310195234),(240,11806997157955764715550),(241,569508639837290073493062369414),(242,539789615453954977121853235222),(244,927827290380279867),(246,1040432131183132718),(247,1080966175620202552),(249,1504246261309063182),(252,1504246261309063238),(253,2213875032562933686298),(256,270242368001851406),(257,100616656707630),(258,130869909592346766931755050),(259,118211393020051),(260,2080555022),(261,1711502556964552764),(263,69822218154075797695348767),(264,708177872841491411419981119575),(265,1841990940500246534),(266,15201202598604196995097),(267,1116992772810612796),(268,262473513392659557448776220687),(269,1805998431794724936),(270,1121528813870252205),(271,16711590041),(273,9298276008119837270071),(274,481918149437284378),(275,940939013525403961419945697309),(278,1288061931101593622),(279,64684246675877801239207990),(280,1085460979356147758),(281,127006882013353),(282,8389091384),(283,14430003320),(289,12215099446),(291,837768498281513018),(292,413),(293,247605539200129040543652315146),(294,247603725516224686323537100806),(295,932341891634405515),(296,133713242160255643263015469071),(298,102265117949968),(299,4026982425),(300,32438747373585),(301,1121528812863619241),(302,463918595677175822),(303,432),(304,8043618185727237677083),(307,50031738830877),(308,138548733771792),(309,75264155630656302309892268),(311,175929981108279),(312,14351814606019314769930),(313,17780452833154253255857309269266481170),(314,420),(316,130875075059018910893596686),(317,11807051250632135983210),(318,1657386792527716369),(319,416),(320,265738769448296462),(322,270248416054075421),(323,837760799686606894),(324,3288653839),(325,1360149213027319846),(327,1360130521329647633),(328,166029410197518),(329,9187564043223428407471),(330,65891844239837233026424846),(331,1450044),(332,76171477306276165937881288),(333,136904768413849),(343,428),(344,13086728251),(346,1044962120432017454),(349,2271877479334687806636249575604240),(350,9150296712869919252510),(351,132503030833198),(352,2028369720335754596056372753874959),(353,1711502556964683836),(354,132503030603822),(355,1121522765482598578),(356,424),(358,113809185431598),(359,4169414546461900922894),(360,15791237118816493453335),(363,68723436609561),(364,2080587798),(366,3367551376800415157656411500290138221190660130),(367,1121528812326428718),(368,963870386419859479),(369,1135009370879795224),(371,136904701403248),(372,9298140900132626767962),(373,1425454),(378,702645112874147868),(379,14362820694),(380,265743167159246874),(382,37783359590500440478277666),(383,3959881757),(384,8855274924975223406646),(385,1072086299380504714705272954922),(388,4612167958567057801263),(389,563012083009781840),(390,1441218405171699737),(391,138550948626488),(392,69521278340602505079373983),(393,8892371077308790202524),(395,1040432130980831258),(401,3959816221),(404,119857304256536),(407,102265252167696),(413,544999334170386520),(417,1085481322737418398),(420,1020135437826468415689523388474),(425,9298280541963484004523),(426,1121523315305160857),(427,936862532618076299),(430,175925618925585),(435,10552519497145680912398),(439,13893132430),(442,927784408151613483),(462,32989308665882),(463,4665501444231601647912746288169094),(470,8120623152),(482,4612194984014454849553),(486,563012083009732650),(500,131951059468335),(502,68727060521007),(504,491568),(506,26391433527334),(508,32989308600346),(509,8486466158589753508040),(510,8486322025807343861928),(516,1135039612819210412),(524,562999985160183839),(528,66528037232687),(529,7583793199),(535,544997684231733304),(541,10552519497145680912406),(542,6789226010846232305690),(553,3758481425),(555,50031738740758),(561,454635022720153215127120197213664087130129),(573,102266997956777),(575,72845455409661261185933454),(581,3547423),(587,9187564032778806075537),(590,109411771653779054783848495),(592,596756620213925433949422108848),(596,1522263958689046546),(602,463919145969901590),(605,9187564042676088807631),(611,1085463729074856075),(675,4612095878432829988878),(676,11806956645352945360956),(707,1288061931101593614),(708,1135039612819579088),(710,963857191877664907),(714,15975704609030874193934),(716,8486466158589753491595),(725,981871590654828571),(739,481917599077490714),(754,1040455772025577647),(755,1121528813870244013),(756,8560329705974532849870),(763,8855085735304879136783),(786,569518312424582728632111284358),(826,270241818246070289),(843,2951834876848101343249),(850,1116992773615460380),(854,12483264570),(868,107212048482320),(877,8486466158039661658246),(879,458800),(880,14315123789751604543522),(885,3449143),(886,1515568),(888,3547451),(898,491576),(904,3514655),(907,486447589735653418),(909,7932924197847889428614),(913,1085468127255666827),(920,270242369075757094),(922,247606446115877198397983440914),(925,3547439),(927,30225137972940911122120722),(934,3547447),(935,104576031409769848825667615),(947,3547457),(952,711649014735487006),(953,3948067152569081397327),(958,3481935),(959,1035945575462789254),(965,1080944184179867760),(966,7637740263871517638790),(969,3514711),(972,68727060520977),(974,3514715),(979,1116994974383554617),(983,3449191),(984,3481959),(988,3416427),(993,8855419042361449373723),(995,1884387),(997,1080950780377014302),(1000,1288077325875011610),(1008,66800715536541482602315915),(1015,4169319978016350355473),(1017,8043465012764586795031),(1029,175925820325917),(1039,1116994972370288697),(1068,8043708259925788049435),(1074,1135026961186938955),(1085,1117024661197946937),(1086,1441220608355950647),(1107,837749804301860922),(1110,96723216136084338197880887),(1117,981864992377716826),(1120,1080950781651591198),(1133,8855364983772758269967),(1134,138550948626493),(1138,563009333223710768),(1139,132505044082827),(1146,1116979579207491614),(1156,9187527987483609186358),(1201,1080950781651681310),(1207,321),(1214,30226207906616834150203432),(1256,136351656902713),(1275,3383611),(1291,1288079525166702606),(1295,1396182408629731366),(1311,15201202603551999328281),(1312,3514703),(1318,3416379),(1319,1292566082363932698),(1320,1134987379708313724),(1327,3481903),(1337,8892141388779454971934),(1338,3383639),(1344,3416445),(1347,932341891634380959),(1350,7932924192900087103622),(1357,3416411),(1359,9335174030109896622264),(1369,1040432130981970062),(1376,15503745190),(1379,13208413754460270542886),(1385,8486340030308973068315),(1390,3481969),(1394,833263249520951440),(1404,6862832853051513225232),(1406,11142315338119445266446),(1414,837765749099577482),(1430,3481963),(1435,13577348635934797389872),(1436,13577348635934797389871),(1437,132505916866767),(1438,119310837670039),(1441,131951059410991),(1444,8892141388778314014750),(1446,118211393167510),(1475,8486326530506415587462),(1498,1288079525166702614),(1503,1288077324264357913),(1506,481935743771099215),(1511,1121528813870252208),(1516,355817359065563153),(1522,1085494518957400233),(1523,1035925232752582790),(1535,136903963369680),(1541,153824247044126197521193770264095659122703),(1558,1121530461929537689),(1559,11437373169657520209951),(1560,981886983818403975),(1562,16979836958),(1566,1288072926217846801),(1567,37782916774041237999403034),(1602,75264524556531677361733805),(1606,175930249535544),(1607,175930249535536),(1620,114363102224523),(1624,6368924221690545855929420603539496),(1629,1135039612819472587),(1633,12765628834750780792858),(1647,1121530463137489065),(1657,8043708243427744768027),(1662,175930250043445),(1674,132505044336782),(1676,8486322025257252274310),(1679,12214829110),(1683,981898531508961418),(1689,94905289007702009469853725),(1696,270248416456818714),(1703,837765749099683982),(1708,4612194984014522048529),(1711,7158124910807975280774),(1712,113812541137055),(1715,175925820260381),(1736,1441220604195102737),(1741,7158165463547197513866),(1743,1135039611141693582),(1744,1121528813870399654),(1746,113813010899089),(1747,9150422813659485626426),(1754,576949579437753854169768378502),(1781,10603937822),(1783,76171477306276163790143656),(1784,13208337187767973437478),(1786,9298194954321929101383),(1791,569518312424582741825109966982),(1795,58639691477383589835980938),(1797,932341339932188702),(1803,107214665932886),(1804,1080961228892078239),(1836,1040432681274720431),(1839,1121521114201645228),(1852,837769589873303595),(1857,7896044219949998620695),(1865,1085495067438088337),(1868,11437373169657520111647),(1870,175929444237359),(1871,175925887426585),(1876,58639691477384140665700511),(1892,1121530463808970936),(1893,136905573728409),(1895,132506990280849),(1896,8043744286519219970071),(1900,1657386792259280913),(1924,55617339620464475131740191),(1931,1116994970222714923),(1933,1080966172666880043),(1934,86447494243346119557873678),(1935,7600896314764337471503),(1940,10551929455767118389273),(1941,9298140900131283918875),(1961,1040455771018895529),(1974,8043618171438351753274),(1997,91279507839653695482691598),(2002,8043618173089632895114),(2011,11585361481450796834863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x207c05ec1c51021 0x29c156802500fa 0x24ac12f80bb05d6 0x8c05c891f114a) (w 0x231c160407d8002 0x190205dc73f0b8e 0x2ec072c5ad0b5e 0x1f2404982f7021a)) (q (w 0xd041a2837f00de 0xab4140824908ae 0xc5c17580a70846 0x2e403e816d0112) (w 0x2b401183150002 0x1cd4617407d8002 0x107404980cf05ee 0xadc4088da50136))) (q (q (w 0x4cc175874d0566 0x108412f83ad0e0a 0x24ac47c87a7124e 0x8c000891f114a) (w 0x2dc488408980fa 0x24c0378090815b 0xe0408682728127 0x90c485885b08ae)) (q (w 0xd041a289051142 0x216a05cc16d0672 0x2e405b824305fe 0x224056809305ee) (w 0x3d2044c07d0046 0x3e476888190136 0x1084074813305d6 0x26344c489030672)))) (q (q (q (w 0x8c03e8089123a 0x179417540018002 0x2acc02c8b0c8047 0xe040fd880a80fb) (w 0x226124875d02b2 0x812000c0630001 0x232a049c2a7048a 0xb3a056c1cb0516)) (q (w 0x247c45289271e3e 0xfb44b640b7833e 0x2e60cf88db0116 0x3c6c06e83830605) (w 0x97c4938999137e 0xbc406682728177 0x8b448288a101d3 0x8840ac8089000a))) (q (q (w 0x237438283f10d4a 0x97c37882af0e22 0x21ec19c8222800b 0x3ce1c0828481d7) (w 0x7c414486ed0659 0x1ebc09183dd158e 0x23207fc06f04ea 0x11b4021841d019e)) (q (w 0x1bc22882831a4e 0x191413681448213 0xd041a283a1166e 0x8642c341138bb2) (w 0x48e157871101e6 0x1b54093866d0675 0x7742c086190c3a 0x211c17a8b3705ee))))) (q (q (q (q (w 0x212c01a8843105e 0x56c01541279092 0x7dc50f413f830e 0x108c08980a68283) (w 0x18c0478f2a8227 0x1c60388128828b 0x41a094c3310879 0x23436d877f0086)) (q (w 0x1144141818f0212 0x84c3c4404380de 0x33c26681078952 0x26e407688650e9e) (w 0x235c0cf896d010a 0x1e744c780910042 0x3fc27882d9055e 0xb6407c898f0122))) (q (q (w 0x17402b89bf1362 0x23c00081450d5a 0x434038826881db 0x67c07682f70422) (w 0x24401088d7134a 0x9243ae86ad131e 0x23c16c82af0e22 0x20a2076c14500ba)) (q (w 0x21dc0388851037e 0x244c044810b0202 0xb64010875d01da 0x235c4c780910492) (w 0x51402e808f134a 0xbaa038c0630d5a 0x4a438240ed831e 0x70424683488213)))) (q (q (q (w 0x5ac0fe80d08217 0x1e9c3e88e99185e 0x4491891d11f2 0x144451f88368253) (w 0x92448b804f0382 0xacc15b824a828b 0x2dc30d8b370e2e 0x114401b81450f86)) (q (w 0x1f244928923123e 0x24ac124875d19fa 0x53648e816b02a6 0x186c59b82b904a9) (w 0x216409f81450f86 0x245c0cf8153029a 0x1f2449289231256 0x1594083413f8492))) (q (q (w 0x107c66180cf035e 0x634010879d010a 0x21616c82af0e22 0x249a067c2991a29) (w 0x2d3409d80cf01fe 0x3e403780851232 0x1c4409f82d9031a 0x248c48e8925055e)) (q (w 0x448b88a51256 0x21627880710d7a 0xd1c42081c102a5 0xe0c0b6898d0e0a) (w 0x21407fc3830212 0x7046d3408580e2 0x107c12e81a1096a 0x185420e8da4820f)))))) (q (q (q (q (q (w 0xadc15c824b1022 0x2ce459b82eb0566 0x216408587c30c36 0x67c0a9816b020e) (w 0x33f448e891f0f92 0x41e124875d1256 0x20dc01e81c110b9 0x367c067410b977e)) (q (w 0xae402140cf891a 0x186c59c8b3705d6 0x42c48c80cf124e 0x634086811100de) (w 0x2474492810705b2 0xbdc452892b1246 0xabc38882490f92 0x9fc3dc80ff0d7a))) (q (q (w 0x10e0388001010a 0x21607187350635 0x9c406881410dc1 0x5ac0b38085021e) (w 0x4040e08836810b 0x23741c8808505b2 0x23e43d38cfd04de 0x22944958923123a)) (q (w 0x1d7413a86eb123e 0x1c435e80010492 0x5b445640018086 0x454481408584c2) (w 0x3340238021011a 0x63411281fb039e 0x5a416c839d07f2 0x32344e8813d010a)))) (q (q (q (w 0x1c4427880010706 0x9243ae827b055e 0x602180710d7a 0x864958cfd0251) (w 0x1404287d10485 0x9ec00082f70042 0x9d43ae87110dd6 0x1af40218249055e)) (q (w 0x1b0a000c06300e2 0x82a002c5b10b5e 0x23c06740218ac6 0x15bc10d87a08087) (w 0x97460581f8808f 0x17a038c3e3035e 0xa44012405f84b6 0x4432940258e76))) (q (q (w 0x41415b897c8023 0xcc41208a4d1e12 0xb40bf815f0e16 0xb61c18315176a) (w 0x235a042ca4f0319 0x7340e888c7079a 0x346122886e811b 0x30b2071c06304c1)) (q (w 0x26c23f40ff81c2 0x9440c6409b8922 0xb6438880cd05e6 0x33615785c7044a) (w 0x24e443085770ac1 0xef40aa816d02b2 0x89c43841018776 0x89c6f54105937e))))) (q (q (q (q (w 0x20141138818820f 0x11e4185410b9052 0x43649689191022 0x37d44c7847900cd) (w 0x7e2033c82912da 0x107c09085bd08f2 0x2464492810d1022 0x436493892d123a)) (q (w 0x1622033c067137d 0x12ec0d1859d0bf2 0x28c175410f891a 0x44614e82ea8147) (w 0xb2a08ac2a105d5 0xa8c17541218506 0x4f610682ea8253 0xbaa04ec09d05d5))) (q (q (w 0x2a417540a18142 0x4fe12982ea8153 0xbaa0a0c28315c9 0xa0c5c341459a32) (w 0x56e6af82ea829b 0xbaa0afcd6105d5 0x11ec175416594e6 0x5ae6d282ea82cf)) (q (w 0xbaa028c05105d5 0x381c17541719c16 0x61e55982ea82f3 0xbaa0c6c62505d5) (w 0x3aa4175418f9b6a 0x68639182ea833f 0xbaa0d1c28317cd 0x52c175415182a2)))) (q (q (q (w 0x62e0c582ea8297 0xbaa0d7c4c705d5 0xff417541bf950e 0x6760ce82ea839f) (w 0xbaa0e8ce5905d5 0xbc17541d98622 0x1e603c82ea805f 0xbaa00fc01f05d5)) (q (w 0x93c175404b8096 0x77e3c682ea83bb 0xbaa0f3cd4f05d5 0x16c17541eb8526) (w 0x27e04f82ea80b7 0xbaa0ccc19905d5 0xa0c1a141e383c6 0x26e04d82ea83eb))) (q (q (w 0xbaa0fbc31305d5 0x1f417540b18162 0x3600682ea80fb 0x752057c0af05d5) (w 0x14a0eac00f002a 0xa940df41f98bf2 0x32464641fd8476 0x22541f6889a83ff)) (q (w 0x3fc0fc86aa840b 0xb1404d40e781ce 0x9c61880388137 0xcdc0a38e9e804f) (w 0x9243ae889b10a2 0x7e60dc88dc828f 0x6e442888dd04ad 0x6ec41b420b8376))))))) (q (q (q (q (q (q (w 0xe0c0f0420d866e 0x6ec01a41e19136 0x3b2c46e82c28427 0xcc419b88370382) (w 0x7340564219925a 0xeb415c832e815b 0x736000892b1102 0x70c40882190265)) (q (w 0x24b449289270c36 0x72446e82490fd2 0x73448f88a50d1a 0x23c4928927125a) (w 0x11e430681f2839b 0x7ce147827d0102 0x226a10cc0630f85 0x7e4382421b846a))) (q (q (w 0x418a80eb0436 0xbf2075c1cd011e 0x21bc438886910aa 0x73404481c110ee) (w 0x88e04780eb0d1a 0x224c43c888d05f9 0xbf2112c89b112a 0x14424884b105e)) (q (w 0x51c002c38305ae 0x89412487e90446 0x73404780eb0d1a 0x9243f480048447) (w 0x23c0e681bb0416 0x1611180eb0d1a 0x25b441488650d2d 0x3ae44d8f2b1136)))) (q (q (q (w 0x7364d983ed1371 0x21d413380631319 0x8a615f8c848447 0x4616f8011039d) (w 0x70c06080771021 0x1d741d388dd0382 0x4aa03bc08f0492 0x3b2c07f88dd0042)) (q (w 0xcdc41b81c10a6e 0x1fa400080770662 0x23c49689170492 0x7e41374021800a) (w 0x237410683a680ef 0x1d7401088810372 0x3da010c08f0492 0x30604783150002))) (q (q (w 0x3de0a381c110ed 0x5b4031832910cd 0xe0c16b8c8d03f6 0x9243ae808901ee) (w 0x4aa044c021011e 0x14dc07380ff00e6 0x323441682a50662 0x226c44282d701ba)) (q (w 0x9243ae80c10112 0x1ce0028021011e 0x226039808f0415 0x20f2073c1bb109d) (w 0x2104237848d0ee6 0x4405988471092 0x39c10981bb00c6 0x21f416b80dd054a))))) (q (q (q (q (w 0x1418a80730112 0x4601082490eba 0x2082059c1bd1005 0x6f408540e7837a) (w 0x364403180e70372 0x8400880730112 0x1bc412487e90eba 0x23c157879d04be)) (q (w 0x406088808023 0x1d7403b892a8043 0x1ce010808f0492 0x1cc0ff80771389) (w 0x9243ae83150042 0xcdc1714021811e 0x17c29b86df07e2 0x5dc204806d054a))) (q (q (w 0x18f4173808f036e 0x1400880210bde 0x2441748988800b 0x512008c06f059a) (w 0x64c06e402183c6 0x7740ce40739372 0xadc178812280ef 0xfc41ce870504c6)) (q (w 0x2260ac838101e6 0x249c408881f0265 0x23c18089128123 0x14060c0010d1a) (w 0xae430d88e481cf 0x240c40789130ad2 0x21fc03181bd011e 0x90c485885b01ce)))) (q (q (q (w 0x39e00288f9121a 0xe0c47a81c512c5 0x4440889b0436 0x32a43f040f7811e) (w 0x56c0d8809500a6 0x149410380410056 0xdbc07b80e701da 0x14e6ff8d268057)) (q (w 0xa940c786ed0355 0x14c03b8059084e 0x3b41b7802b0db6 0x3dc3e3806302e6) (w 0x6c2a3402b81ce 0x229c52881d703a6 0x8dc10388bb02e2 0x18c346808f01da))) (q (q (w 0x3a0a00dc0a100de 0x220410483670382 0x89204ac25f0916 0x1bc00d80950022) (w 0x3dc34680630056 0xd5a008c0e7011e 0x81c09881df0276 0xa5c0df401b82be)) (q (w 0x6c36d818d00b2 0x2a40dc806311ba 0x39c076808f0022 0x14060887e8023) (w 0x30fc0fe88e48037 0x240c30d81630ad2 0x6c04780631226 0x90c42d83811216)))))) (q (q (q (q (q (w 0x6e00288f9121a 0xae0c28a170fe5 0xa9446082cd0229 0x226c3e583830052) (w 0x22644408895011e 0x4400d813d0002 0xe341d080548053 0x72405887c90722)) (q (w 0x24b412f82490c36 0x247c49289271102 0x4f456085bb114a 0x14dc1aa818a80ab) (w 0xa1c2c6813f043e 0x16609e80c7030e 0x5d4057833103a1 0x263c4148a510572))) (q (q (w 0x12c1004095937e 0x22ec40c81750572 0x25410783831312 0x1bc16680a1044a) (w 0x18c047805500b2 0x44014868d036a 0x742014c01b01da 0xb4c7a981670286)) (q (w 0x45403e813f02d6 0xa40548129050e 0x46008801b027a 0x23c48980e302d1) (w 0x23e4008809b101e 0x216a00dc0051216 0x82014c0c91016 0x123412188e7004e)))) (q (q (q (w 0x21fc054806303b2 0x6e00880050036 0x17c65d853700f1 0x27c2468243011e) (w 0x18f443f80011212 0x6c2dd80050022 0x216c20e80968037 0x244c24682431a2a)) (q (w 0x2a4031808f1206 0x4400288f90036 0x220474182088037 0x18c10384a08043) (w 0x33c1528171032e 0x221444d838307e2 0x4404780011102 0xafc03b40278036))) (q (q (w 0x12e00881a10026 0xdbc029820702b5 0xce0ab803280a7 0x4d411482df002d) (w 0x47400c81750066 0xa54453401780c6 0x14c037801702e2 0x74031811d0096)) (q (w 0x9e00d8011004e 0xce05480430021 0x18c0ef811d0095 0x9c019801d002e) (w 0xfa00bc01b0022 0x46415e81a907ba 0x1dc40ba81ed01f2 0x9e44c802f0662))))) (q (q (q (q (w 0x12c063834b0b19 0x1d7453a80270142 0xcc4440889b191a 0x3417b80ed005e) (w 0x44000808f00c6 0xa1a006c0170036 0x34054812911ce 0x6c0088017027a)) (q (w 0x664230821c801b 0x7ac6d08e5f056a 0x4f4017800d0bde 0x36008801b002e) (w 0x29a008c3ed0225 0x14486887f0192 0x23d200bc00d0002 0xab405383230186))) (q (q (w 0x3400088951102 0x26cc00889a88037 0x9243e48995124a 0x4612f873b015a) (w 0x2d0c1f4832305e9 0x6e40dd81bd0122 0xd1c0938850804f 0xdec1be837f068a)) (q (w 0x108c05383ed0646 0xbe12487c9055a 0x5340aa82d50b8d 0x26401840338366) (w 0x18c7d2403180de 0x24005812d0072 0x2e00889b68013 0x2ea008c0271255)))) (q (q (q (w 0x47c002802f011e 0x3400580110066 0x172013c0170036 0x9c4d089bd05fa) (w 0x2b4005801b0022 0x9e006825f0e76 0x244017c11f0b29 0x1bc04c80311686)) (q (w 0x6c12f873b004e 0x2400680170016 0x201a004c0170036 0x23d4229800b8386) (w 0x201a00bc0010382 0xea441682ab038a 0x5c4298381061a 0x1d744408899001a))) (q (q (w 0xa200bc0010492 0x1d7447c80170486 0x2200dc0050492 0x6ec40f40098086) (w 0x11440048af908a6 0x9e00680170002 0xd1c18684531009 0xa32014c2490eba)) (q (w 0xc678b88270556 0x6e401481bb1f35 0x2403780990062 0x5c12f873b004e) (w 0xdf416e4009801a 0x97c21180a70e76 0x2945464027855a 0x4c4103813901ea)))))))) (q (q (q (q (q (q (q (w 0xc606487048053 0xfb412289a5004d 0x4405d80ad039a 0x34002825f0e76) (w 0x5c004808f0b76 0xaac0dd80b28023 0x237412483f1042a 0xbdc008848d0372)) (q (w 0x3400d8029011e 0x88a004c0170012 0x244958f170372 0x932004c017001a) (w 0x21c04180fb067e 0x5fc17c82a70552 0x20d473c8d41010a 0x56433a880f038a))) (q (q (w 0x21fc121885b0702 0x1447c88a1120a 0x70c46e4011801a 0x3400184231022) (w 0x5e493891f114a 0xfb479580cd0399 0x97c39d80ad002e 0x18c047800d000a)) (q (w 0x23c00680050176 0x22040478204802f 0x9200bc00d002e 0x32ec152846900de) (w 0xc40884911d26 0x34452891f04be 0x1a4190850a8037 0x37c07086a7058e)))) (q (q (q (w 0x14b40b0402581b6 0x125c7b681530942 0x204412381c30292 0x6c00185fb0bf2) (w 0x22940088057023a 0x24087891d123e 0x5c00681f5011e 0x261c4c080928007)) (q (w 0x97c20c838301ba 0x15c001800d000a 0x7d4008808f021e 0xe00b8009001a) (w 0x6b45f2814f19bd 0x4400185e7034a 0x224a001c0170012 0x14047889b0612))) (q (q (w 0xc4468881001a 0x9424183568007 0x4c41038e1701e2 0x108a008c01d09e2) (w 0x3400280bb03f2 0x203a00bc08f0006 0xfc4155801b837a 0x1447c885b0702)) (q (w 0x9600181b9001a 0x2cec0d186a11b35 0x16641cf84a11976 0x18c0cb801107f6) (w 0x1234012801d011e 0x114400280170196 0x460048003001a 0x761c080d1004d))))) (q (q (q (q (w 0x3b24115814f1b41 0x2f3c0de81410242 0x4400b848d0bce 0xe0018009001a) (w 0x2600183751231 0x7b4051809d03ad 0x24013400d818e 0x257c4588919000a)) (q (w 0x3edc19340118006 0x1d7419881f113ee 0xab474e81db0e62 0x28c3c54017848a) (w 0x9606b8051022a 0x4241c081c51055 0x70c21d85ab0206 0x2fa014c25f0916))) (q (q (w 0x8ba019c041006e 0x1fbc4078033038a 0x4130885b0702 0x243412188ff1206) (w 0x1447c88fd10fe 0xd201cc0630006 0x70c0e28853061a 0xd612f87671102)) (q (w 0x226447a82bd085d 0x201c01a82f7038a 0xb242ec8add1db2 0x444c8887112a) (w 0x1fc0ca40358006 0x247440889250572 0xfe00188811232 0x10640a8d5912c9)))) (q (q (q (w 0x107c3ce82d10059 0x206c410816d0e9e 0xb61c188071032 0x323c449803b0eb9) (w 0x10401682b91ab2 0x3ac03084a3007e 0xcc0478bff02fa 0xc292803701b2)) (q (w 0x1c2016c03900c6 0x107c3b9815308e2 0x246448e89250386 0xc452891f1102) (w 0xabc3ce82c90efa 0xe403180288077 0x1a3401d82250053 0xd4016808f05ee))) (q (q (w 0x206c17e403980c6 0x1cc04680670f32 0x2cb40478039021a 0xb417b82c90efa) (w 0xd434680630006 0xcc2fb806a805b 0x26244b3894d0a4a 0xbdc01481808067)) (q (w 0x259c4d987c30066 0xd40168927112a 0x26c2014c0630006 0x1a344d4808f05fa) (w 0x248c46189910002 0xa601488911356 0x1cc1d482b90215 0x97c378876711ba)))))) (q (q (q (q (q (w 0xabc3ce82490fd2 0x26ca016c2b91022 0xb44938989020a 0x23c46e83f1037a) (w 0x1bc403180290372 0x1e7412487e904be 0x2dc4404029855e 0x46c026402d8006)) (q (w 0x7c198821a8067 0x21fc4408029011e 0x78200fc001000a 0x2204047801f12de) (w 0x6f410b401f8002 0x2434121885b0702 0x152201ac00511f2 0x23c46e82490eba))) (q (q (w 0xd401480398372 0xd1c0f7403b803e 0x26f4006811f1096 0xd40dc803b01ae) (w 0x3a200fc029003e 0xb641ce8705056e 0x2240ac83810646 0x2434121887f10b6)) (q (w 0x1447c88a1120a 0x70c04788dc806b 0x249415c83c48077 0xc48c8811125a) (w 0x25b407e8f1c807f 0x23c031803f0706 0x1c443ae85490076 0xd400182af0492)))) (q (q (q (w 0x864003403b8052 0xec44a80350052 0xfc415c801a800f 0x2434121885b0702) (w 0x6e003800511f2 0xa400d8039000d 0x1f402d8e18806b 0x1e2c0a5809d03ce)) (q (w 0x94006812d0262 0x6c09e803501ae 0xa4001801f000e 0xc5a18032800f) (w 0xb3a006c1bd124e 0x914449808f0172 0xb405680e5004e 0xa42dd8005055a))) (q (q (w 0x1c1648a5f15ba 0x74211401b8006 0xb2456e82ad01ca 0x20440f98924803b) (w 0x6f40dc8011003a 0x16ec002801b015a 0x2b741578a410052 0x4600382c914be)) (q (w 0x236c0c181c304f1 0x34001825f112a 0x1cc2003c0070022 0x91415680170396) (w 0x253401189490562 0xefc1dc88fd122e 0x1401485bb000e 0x23d46468048800f))))) (q (q (q (q (w 0x2204124875d0382 0x41c44d400d8002 0x2a6c540808f1126 0x4440827f149a) (w 0x36000800d10a6 0x8841788c3d0575 0xfc41ce848b04c6 0xe0412f80f30e0a)) (q (w 0xdc027401182b2 0x4442d401780c6 0x23e4450890511fe 0x1c31e8003000a) (w 0xa24032832c8023 0x37c4491401b83e2 0x2b4a00ec0031232 0x7421e819b1be2))) (q (q (w 0xb241f887b10036 0x175c46e82f70006 0xd4414d8a9f018a 0x14dc00381c10022) (w 0x7144074011801a 0x216c1c081590cea 0x6e0e0800511f2 0x64200ec0030155)) (q (w 0x740458587038a 0xfc424582ab017a 0xd4454f88dd04be 0x440e085370036) (w 0x5a008c007001a 0x3429280070006 0x216c7948834802f 0x6e00288f90486)))) (q (q (q (w 0x34a00ec15d0041 0x2164092401f834e 0x70c21d40218006 0x760088e83003a) (w 0x1fc08480ef003d 0x8400e802b0706 0x6c04780630422 0x44001825f0916)) (q (w 0x214a008c01705ee 0x97406e80b50016 0x226c4458773044e 0x23c031889302de) (w 0xbdc44888871102 0x97c37882490fd2 0xc00b827f1536 0x694121400b8022))) (q (q (w 0x54416f81c7035a 0x14dc0db85ef000a 0x1c0bb806d00be 0xe0c0f24011801a) (w 0xb840318e791226 0x5e00288f90486 0x8cc0978b3d0655 0x9ac0d68ec90456)) (q (w 0x23c0088017034a 0x17c29285370bd2 0x5dc0db806d026e 0x2c00685ef0006) (w 0xd4c0884011800e 0x69409e8165011e 0x2d2424f8bce802f 0x226c1c18bd9100e))))))) (q (q (q (q (q (w 0x69400b8245186a 0x21fc44088871126 0xc002800b0022 0x21ba005c00d000e) (w 0xfe2006c82104b2 0xc0048cf303d2 0x204440f835c8013 0x204155802e8023)) (q (w 0xc48c88110022 0x206413388048023 0x5e12f873b051e 0x2600180091231) (w 0x216c1c080310015 0x6e00288f90486 0x37ba00ec1b90015 0x5ec0bc8203035e))) (q (q (w 0x1c141528331033e 0x1c04788dd07e2 0x7e00d800b003a 0x440068245002d) (w 0x24124875d04be 0x7400f8009837a 0x4600d800b00c6 0x216c0b1803d1a3d)) (q (w 0x740fb40178486 0x2400d80070022 0x2c00d8063003a 0xc00b88fe8013) (w 0x242c47c80631206 0x6840094011800a 0x5ec0bc4013835e 0x6e4047830e802f)))) (q (q (q (w 0x47400980170662 0x44004800b00c6 0x206c6584009800e 0xa9c15586f1048a) (w 0xfc412f800d0442 0xaac197400d8e0a 0x23c46e800907e2 0x32008c00b0372)) (q (w 0x240028011037a 0x2c0dc808f11ba 0x204c0e2883a8013 0xbdc2458c3d177e) (w 0x408080d504be 0x24c448b83bd0792 0x11a000c0030012 0x359c06e8bc509a2))) (q (q (w 0x1d403d84630312 0x9742398477016a 0x24e44a4841f0ee6 0x1c11886c900c6) (w 0x245c0ea893f1156 0x221438d82f707c6 0x1d7400288fd0002 0x1e4c164877d0492)) (q (w 0x540078019055e 0xc0048931128a 0x34cc0dc88608017 0x24e4047894912b2) (w 0x97c378800b00c6 0x2448b8001110a 0x45c1528ece8003 0x127457e83f50c32))))) (q (w 0x18c49c8949048a 0x97c164873b165a 0x401185d503e2 0x6447e89171262) (w 0xefc00783b9002a 0x1400180070012 0x8a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h64 h80 h96 h112 h117 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,(R u34 Z1800 34),Z2694⟩,⟨⟨Z310,Z3965,Z310,Z310⟩,Z1126,(R u112 Z2039 112),Z3004⟩,⟨⟨Z518,Z4039,Z518,Z518⟩,(R u18 Z1308 18),Z2198,Z3439⟩,⟨⟨Z658,Z4125,Z658,Z658⟩,(R u32 Z1503 32),(R u112 Z2371 112),Z3690⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3913 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),Z1872,Z2761⟩,⟨⟨Z342,Z3983,Z342,Z342⟩,(R (R Z1180 u95 95) u119 119),Z2060,Z3117⟩,⟨⟨Z545,Z4058,Z545,Z545⟩,Z1370,Z2252,Z3498⟩,⟨⟨Z735,Z4149,Z735,Z735⟩,(R u32 Z1617 32),(R Z2512 u57 57),Z3746⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3930,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1032,(R u98 Z1937 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u80 Z399 80),Z4004,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1214,Z2111,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z580,Z4090,Z580,Z580⟩,(R u32 Z1407 32),Z2281,Z3559⟩,⟨⟨(R u112 (R u80 Z816 80) 112),(R Z4165 u57 57),(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,(R u34 Z1714 34),(R (R Z2616 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨Z261,Z3948,Z261,Z261⟩,Z1076,Z1991,Z2948⟩,⟨⟨(R u65 Z452 65),Z4021,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,(R u98 Z2152 98),Z3323⟩,⟨⟨Z626,Z4107,Z626,Z626⟩,Z1447,(R Z2324 u111 111),Z3616⟩,⟨(R u82 Z903 82),Z1752,Z2656,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3898,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,(R u34 Z1815 34),Z2699⟩,⟨⟨Z318,Z3970,Z318,Z318⟩,Z1135,Z2043,Z3016⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),Z3460⟩,⟨⟨Z667,Z4129,Z667,Z667⟩,Z1510,(R u63 Z2394 63),Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,Z995,Z1887,Z2769⟩,⟨⟨Z346,Z3989,Z346,Z346⟩,(R u32 Z1187 32),(R Z2088 u57 57),(R Z3121 u123 123)⟩,⟨⟨Z551,(R Z4062 u57 57),Z551,Z551⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3517⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4153 u117 117),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2541,Z3773⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3935 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,(R u98 Z1948 98),Z2898⟩,⟨⟨(R u1 Z414 1),(R Z4008 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1227,Z2117,(R Z3202 u61 61)⟩,⟨⟨(R Z591 u16 16),(R Z4094 u117 117),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1414,(R Z2299 u61 61),Z3572⟩,⟨Z830,(R u98 Z1730 98),Z2624,Z3826⟩⟩,⟨⟨⟨Z282,Z3953,Z282,Z282⟩,(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),Z2958⟩,⟨⟨Z471,Z4026,Z471,Z471⟩,Z1277,(R u98 Z2160 98),Z3328⟩,⟨⟨Z632,(R Z4111 u57 57),Z632,Z632⟩,(R (R Z1470 u31 31) u61 61),Z2339,Z3620⟩,⟨(R u82 Z910 82),Z1779,Z2670,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3902,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z329,Z3975,Z329,Z329⟩,(R (R Z1155 u31 31) u55 55),Z2047,Z3091⟩,⟨⟨Z530,Z4048,Z530,Z530⟩,(R u82 Z1329 82),Z2223,Z3465⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,(R u32 Z1515 32),(R u63 Z2401 63),Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3921,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R Z1903 u117 117),Z2794⟩,⟨⟨Z353,Z3993,Z353,Z353⟩,(R u32 Z1196 32),Z2094,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z557,Z4080,Z557,Z557⟩,Z1394,Z2265,Z3536⟩,⟨⟨(R u80 Z755 80),Z4157,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3789⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3939,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1051,Z1958,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4012 u57 57),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1233 u96 96),(R u34 Z2128 34),Z3220⟩,⟨⟨(R u80 Z610 80),(R Z4098 u57 57),(R u80 Z610 80),(R u80 Z610 80)⟩,Z1430,Z2307,Z3591⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨Z302,Z3957,Z302,Z302⟩,Z1100,Z2014,Z2978⟩,⟨⟨(R Z506 u66 66),Z4030,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u18 Z1290 18),Z2170,Z3339⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,Z1490,(R u112 Z2356 112),Z3637⟩,⟨Z917,Z1790,Z2679,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u98 Z1841 98),Z2753⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,Z1167,(R u112 Z2054 112),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z541,Z4053,Z541,Z541⟩,(R (R Z1363 u31 31) u59 59),Z2232,Z3491⟩,⟨⟨(R Z695 u16 16),Z4145,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1547 u96 96),(R u112 (R u80 Z2476 80) 112),Z3735⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,(R u82 Z1012 82),(R u34 Z1922 34),(R Z2802 u117 117)⟩,⟨⟨(R Z377 u16 16),Z3997,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1202 32),Z2102,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z562,Z4084,Z562,Z562⟩,(R u32 Z1401 32),Z2269,Z3542⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R Z4161 u117 117),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3943,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1071 u117 117),(R Z1983 u55 55),(R u125 Z2943 125)⟩,⟨⟨(R u65 Z446 65),Z4016,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,Z2140,Z3317⟩,⟨⟨Z621,Z4102,Z621,Z621⟩,(R Z1442 u96 96),Z2311,Z3602⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2652,Z3854⟩⟩,⟨⟨⟨Z306,Z3961,Z306,Z306⟩,(R u82 Z1113 82),Z2021,Z2995⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,(R u18 Z1299 18),(R Z2193 u59 59),Z3424⟩,⟨⟨Z653,Z4120,Z653,Z653⟩,(R Z1494 u95 95),(R u112 Z2367 112),Z3680⟩,⟨Z934,Z1795,Z2690,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3895,(R u1 Z11 1),(R u1 Z11 1)⟩,Z948,(R u34 Z1802 34),Z2695⟩,⟨⟨Z314,Z3967,Z314,Z314⟩,Z1129,Z2040,Z3007⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,Z1311,Z2200,Z3451⟩,⟨⟨Z659,Z4126,Z659,Z659⟩,(R u32 Z1504 32),Z2374,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3914,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),Z1874,Z2762⟩,⟨⟨Z343,Z3984,Z343,Z343⟩,(R (R Z1181 u95 95) u119 119),Z2064,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,Z1375,(R u112 Z2254 112),Z3500⟩,⟨⟨(R (R Z745 u16 16) u31 31),Z4150,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z2513 u57 57),Z3756⟩⟩,⟨⟨⟨Z194,Z3932,Z194,Z194⟩,Z1037,(R u98 Z1938 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z402,Z4005,Z402,Z402⟩,Z1215,Z2112,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z586 u16 16),Z4091,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u32 Z1411 32),Z2283,Z3560⟩,⟨⟨(R u112 (R u80 Z818 80) 112),(R Z4166 u57 57),(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,(R u34 Z1715 34),(R (R Z2619 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨Z262,Z3949,Z262,Z262⟩,(R u18 Z1077 18),Z1997,(R u125 Z2955 125)⟩,⟨⟨Z455,Z4022,Z455,Z455⟩,Z1265,(R u98 Z2154 98),Z3324⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,Z1453,Z2329,Z3617⟩,⟨(R u82 Z906 82),Z1763,Z2664,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R u98 Z1826 98),Z2707⟩,⟨⟨Z320,Z3971,Z320,Z320⟩,(R (R Z1151 u31 31) u55 55),Z2044,Z3017⟩,⟨⟨Z524,(R Z4045 u117 117),Z524,Z524⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3462⟩,⟨⟨Z668,(R Z4130 u57 57),Z668,Z668⟩,(R u32 Z1512 32),(R u63 Z2396 63),Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3918,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),Z1893,Z2776⟩,⟨⟨Z347,Z3990,Z347,Z347⟩,(R u32 Z1190 32),(R Z2089 u57 57),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,(R Z1391 u123 123),Z2259,Z3521⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4154,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3774⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3936,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1044,(R u98 Z1949 98),Z2901⟩,⟨⟨(R u1 Z417 1),Z4009,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1229 u96 96),(R u34 Z2119 34),(R u125 Z3208 125)⟩,⟨⟨(R u80 Z592 80),Z4095,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1423,(R Z2300 u61 61),Z3575⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),Z2630,Z3827⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3954,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,Z1282,(R u98 Z2161 98),Z3333⟩,⟨⟨Z633,Z4112,Z633,Z633⟩,(R (R Z1471 u31 31) u61 61),Z2348,Z3632⟩,⟨(R u82 Z912 82),Z1780,Z2671,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3905,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z330,(R Z3976 u117 117),Z330,Z330⟩,Z1156,(R u112 Z2051 112),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z531,Z4049,Z531,Z531⟩,Z1337,Z2226,Z3467⟩,⟨⟨Z678,Z4142,Z678,Z678⟩,(R u32 Z1516 32),(R u63 Z2402 63),Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3922,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),Z1905,Z2795⟩,⟨⟨Z357,Z3994,Z357,Z357⟩,(R u32 Z1197 32),Z2096,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z558,Z4081,Z558,Z558⟩,(R u32 Z1395 32),(R u112 Z2266 112),Z3538⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R Z4158 u117 117),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3794⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3940,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1052,(R Z1979 u55 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4013,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1234 u96 96),(R u34 Z2132 34),Z3222⟩,⟨⟨Z615,Z4099,Z615,Z615⟩,Z1436,(R u125 Z2308 125),Z3594⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨Z303,(R Z3958 u57 57),Z303,Z303⟩,(R u82 Z1103 82),Z2015,(R Z2989 u57 57)⟩,⟨⟨(R Z507 u66 66),(R Z4031 u57 57),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1293 18),Z2177,Z3341⟩,⟨⟨Z650,Z4117,Z650,Z650⟩,(R u125 Z1491 125),(R u112 Z2357 112),Z3639⟩,⟨Z922,Z1791,Z2680,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3910,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z971 18),Z1850,Z2755⟩,⟨⟨Z336,Z3980,Z336,Z336⟩,(R Z1176 u95 95),(R u112 Z2055 112),Z3111⟩,⟨⟨Z542,Z4054,Z542,Z542⟩,(R (R Z1364 u31 31) u59 59),Z2233,Z3493⟩,⟨⟨(R Z697 u16 16),Z4146,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1548 u96 96),(R u112 (R u80 Z2479 80) 112),Z3738⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,Z1023,(R u34 Z1924 34),(R Z2804 u117 117)⟩,⟨⟨(R Z379 u16 16),Z3998,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1205,Z2103,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z564,Z4087,Z564,Z564⟩,Z1403,Z2273,Z3543⟩,⟨⟨(R u112 (R u80 Z810 80) 112),(R Z4162 u57 57),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,(R u98 (R u65 Z1692 65) 98),Z2594,Z3805⟩⟩,⟨⟨⟨Z244,Z3944,Z244,Z244⟩,(R Z1072 u117 117),(R Z1984 u55 55),(R u125 Z2944 125)⟩,⟨⟨(R u65 Z447 65),Z4017,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1259 u57 57),(R u98 Z2145 98),Z3318⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,(R Z1443 u96 96),(R u125 Z2319 125),Z3613⟩,⟨(R u18 Z891 18),(R u98 (R Z1745 u66 66) 98),Z2653,Z3858⟩⟩,⟨⟨⟨Z307,Z3962,Z307,Z307⟩,(R u82 Z1114 82),Z2027,Z2997⟩,⟨⟨Z513,Z4036,Z513,Z513⟩,(R u18 Z1303 18),(R Z2194 u59 59),Z3432⟩,⟨⟨Z654,(R Z4121 u57 57),Z654,Z654⟩,Z1500,(R u112 Z2368 112),Z3682⟩,⟨Z935,Z1796,Z2691,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3896,(R u1 Z14 1),(R u1 Z14 1)⟩,Z950,(R u34 Z1810 34),Z2696⟩,⟨⟨Z315,Z3968,Z315,Z315⟩,Z1130,Z2041,Z3010⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,(R u82 Z1316 82),Z2205,Z3452⟩,⟨⟨Z660,Z4127,Z660,Z660⟩,Z1507,Z2375,Z3697⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3915 u57 57),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z1880,Z2767⟩,⟨⟨Z344,Z3985,Z344,Z344⟩,Z1182,Z2065,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z548,(R Z4060 u117 117),Z548,Z548⟩,Z1381,(R u112 Z2255 112),Z3505⟩,⟨⟨(R Z746 u16 16),Z4151,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2537 u117 117),Z3763⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3933,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,(R u98 Z1942 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,Z1218,Z2114,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z588 u16 16),Z4092,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u32 Z1412 32),Z2294,Z3561⟩,⟨⟨(R u112 (R u80 Z821 80) 112),Z4167,(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3814⟩⟩,⟨⟨⟨Z276,Z3950,Z276,Z276⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,Z1273,(R u98 Z2157 98),Z3325⟩,⟨⟨Z630,(R Z4109 u117 117),Z630,Z630⟩,Z1455,Z2335,Z3618⟩,⟨(R u82 Z907 82),Z1777,Z2665,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u98 Z1827 98),Z2710⟩,⟨⟨Z323,Z3973,Z323,Z323⟩,(R (R Z1153 u31 31) u55 55),(R u112 Z2045 112),Z3071⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨⟨Z669,Z4131,Z669,Z669⟩,(R u32 Z1513 32),(R u63 Z2398 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3919,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R Z1899 u117 117),Z2778⟩,⟨⟨Z348,Z3991,Z348,Z348⟩,(R u32 Z1191 32),Z2091,(R Z3123 u128 128)⟩,⟨⟨Z555,Z4064,Z555,Z555⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2261 112),Z3525⟩,⟨⟨(R u80 Z751 80),(R Z4155 u57 57),(R u80 Z751 80),(R u80 Z751 80)⟩,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3784⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3937 u57 57),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1046,(R u98 Z1950 98),Z2904⟩,⟨⟨(R u1 Z420 1),Z4010,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1230 u96 96),(R u34 Z2122 34),(R u125 Z3209 125)⟩,⟨⟨(R u80 Z597 80),Z4096,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1424,(R Z2301 u61 61),Z3579⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),Z2636,Z3828⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3955,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),Z2965⟩,⟨⟨Z488,Z4028,Z488,Z488⟩,Z1286,(R u98 Z2163 98),Z3335⟩,⟨⟨Z634,Z4113,Z634,Z634⟩,(R (R Z1473 u31 31) u61 61),Z2349,Z3633⟩,⟨(R u82 Z914 82),Z1781,Z2673,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3906,(R u65 Z30 65),(R u65 Z30 65)⟩,Z966,(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z333,Z3977,Z333,Z333⟩,Z1158,(R u112 Z2052 112),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z536,Z4051,Z536,Z536⟩,Z1341,Z2227,Z3488⟩,⟨⟨Z689,(R Z4143 u117 117),Z689,Z689⟩,Z1525,(R u112 Z2472 112),Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),(R u34 Z1916 34),(R Z2800 u117 117)⟩,⟨⟨Z363,Z3995,Z363,Z363⟩,(R u32 Z1199 32),Z2097,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z559,Z4082,Z559,Z559⟩,(R u32 Z1399 32),(R u112 Z2267 112),Z3539⟩,⟨⟨(R u80 Z804 80),(R (R Z4159 u57 57) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3800⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3941,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1057,(R Z1981 u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4014,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,Z1440,Z2309,Z3595⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨Z304,Z3959,Z304,Z304⟩,(R u82 Z1108 82),Z2017,Z2992⟩,⟨⟨(R Z509 u66 66),Z4032,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1296 18),Z2183,Z3385⟩,⟨⟨Z651,Z4118,Z651,Z651⟩,(R u125 Z1492 125),(R u112 Z2358 112),Z3641⟩,⟨Z925,Z1792,Z2681,Z3880⟩⟩⟩,⟨⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u18 Z972 18),Z1852,Z2756⟩,⟨⟨Z340,Z3981,Z340,Z340⟩,(R (R Z1177 u95 95) u119 119),Z2056,Z3112⟩,⟨⟨Z543,Z4055,Z543,Z543⟩,(R (R Z1366 u31 31) u59 59),Z2243,Z3495⟩,⟨⟨Z722,(R Z4147 u57 57),Z722,Z722⟩,(R Z1549 u96 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3739⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3928,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1025,(R u98 Z1932 98),Z2859⟩,⟨⟨(R u80 Z387 80),Z4002,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1211,Z2106,Z3177⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,Z1404,Z2276,Z3546⟩,⟨⟨(R u112 (R u80 Z812 80) 112),Z4163,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,(R u98 (R u65 Z1694 65) 98),Z2597,Z3806⟩⟩,⟨⟨⟨Z247,Z3945,Z247,Z247⟩,(R Z1074 u117 117),Z1985,(R u125 Z2945 125)⟩,⟨⟨(R u65 Z449 65),Z4018,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1260 u57 57),(R u98 Z2148 98),Z3319⟩,⟨⟨Z624,Z4104,Z624,Z624⟩,(R Z1445 u96 96),(R u125 Z2321 125),Z3614⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2654,Z3859⟩⟩,⟨⟨⟨Z308,Z3963,Z308,Z308⟩,(R u82 Z1115 82),(R Z2032 u48 48),Z3001⟩,⟨⟨Z516,Z4037,Z516,Z516⟩,(R u18 Z1305 18),(R Z2195 u59 59),Z3434⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,(R u32 Z1501 32),(R u112 Z2369 112),Z3684⟩,⟨Z937,Z1798,Z2692,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3897,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,(R u34 Z1811 34),Z2697⟩,⟨⟨Z317,Z3969,Z317,Z317⟩,Z1132,(R u112 Z2042 112),Z3015⟩,⟨⟨Z521,Z4043,Z521,Z521⟩,(R u82 Z1319 82),Z2211,Z3458⟩,⟨⟨Z665,(R Z4128 u117 117),Z665,Z665⟩,Z1509,Z2380,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z986 18),Z1882,Z2768⟩,⟨⟨Z345,Z3986,Z345,Z345⟩,(R u32 Z1184 32),Z2077,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z550,Z4061,Z550,Z550⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2256 112),Z3510⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4152,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z2539 u117 117),Z3765⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3934,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,(R u98 Z1943 98),Z2897⟩,⟨⟨(R u1 Z411 1),(R Z4007 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,Z2115,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z590 u16 16),(R Z4093 u117 117),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u32 Z1413 32),(R Z2297 u61 61),Z3564⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 (R Z1729 u2 2) 34),Z2623,Z3823⟩⟩,⟨⟨⟨Z281,Z3951,Z281,Z281⟩,(R u18 Z1082 18),(R Z2006 u111 111),(R u125 Z2957 125)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,Z1274,(R u98 Z2158 98),Z3327⟩,⟨⟨Z631,Z4110,Z631,Z631⟩,(R (R Z1469 u31 31) u61 61),Z2337,Z3619⟩,⟨(R u82 Z909 82),Z1778,Z2666,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,(R u98 Z1828 98),Z2719⟩,⟨⟨Z328,Z3974,Z328,Z328⟩,(R (R Z1154 u31 31) u55 55),(R u112 Z2046 112),Z3086⟩,⟨⟨Z529,(R Z4047 u57 57),Z529,Z529⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨⟨Z670,Z4132,Z670,Z670⟩,(R u32 Z1514 32),(R u63 Z2399 63),Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3920,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R Z1901 u117 117),Z2793⟩,⟨⟨Z349,Z3992,Z349,Z349⟩,Z1192,Z2093,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z556,Z4079,Z556,Z556⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2262 112),Z3528⟩,⟨⟨(R u80 Z752 80),Z4156,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1659,(R u34 (R u18 Z2560 18) 34),Z3787⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3938,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1048,Z1955,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4011 u57 57),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1232 u96 96),(R u34 Z2125 34),(R u125 Z3211 125)⟩,⟨⟨(R u80 Z598 80),(R Z4097 u57 57),(R u80 Z598 80),(R u80 Z598 80)⟩,Z1429,(R Z2302 u61 61),Z3589⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨Z300,(R Z3956 u117 117),Z300,Z300⟩,(R u18 Z1095 18),Z2011,Z2977⟩,⟨⟨Z497,(R Z4029 u117 117),Z497,Z497⟩,Z1288,Z2166,Z3337⟩,⟨⟨Z646,Z4114,Z646,Z646⟩,(R u125 Z1480 125),(R Z2355 u48 48),Z3635⟩,⟨(R u82 (R Z916 u66 66) 82),Z1789,Z2678,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z334,(R Z3978 u57 57),Z334,Z334⟩,Z1161,Z2053,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z539,Z4052,Z539,Z539⟩,Z1344,Z2231,Z3489⟩,⟨⟨(R Z694 u16 16),(R Z4144 u117 117),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1545,(R u112 (R u80 Z2474 80) 112),Z3733⟩⟩,⟨⟨⟨Z146,Z3924,Z146,Z146⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R Z2801 u117 117)⟩,⟨⟨Z366,Z3996,Z366,Z366⟩,(R u32 Z1200 32),Z2100,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z560,Z4083,Z560,Z560⟩,(R u32 Z1400 32),(R u112 Z2268 112),Z3540⟩,⟨⟨(R u80 Z805 80),(R Z4160 u117 117),(R u80 Z805 80),(R u80 Z805 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3801⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3942,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1063,(R Z1982 u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4015,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,(R u34 Z2137 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z620,Z4101,Z620,Z620⟩,(R Z1441 u96 96),(R u125 Z2310 125),Z3596⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2647,Z3849⟩⟩,⟨⟨⟨Z305,Z3960,Z305,Z305⟩,(R u82 Z1109 82),Z2018,Z2994⟩,⟨⟨(R Z510 u66 66),Z4033,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1297 18),(R Z2191 u59 59),Z3395⟩,⟨⟨Z652,(R Z4119 u117 117),Z652,Z652⟩,(R u125 Z1493 125),(R u112 Z2359 112),Z3666⟩,⟨Z926,Z1794,Z2682,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3912,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),Z1866,Z2757⟩,⟨⟨Z341,Z3982,Z341,Z341⟩,(R (R Z1179 u95 95) u119 119),(R u112 Z2057 112),Z3113⟩,⟨⟨Z544,Z4057,Z544,Z544⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2250 112),Z3496⟩,⟨⟨Z724,(R Z4148 u57 57),Z724,Z724⟩,(R Z1550 u96 96),Z2488,Z3741⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3929,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1027,(R u98 Z1936 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u80 Z388 80),Z4003,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1212,Z2109,Z3196⟩,⟨⟨Z569,Z4089,Z569,Z569⟩,(R u32 Z1406 32),Z2280,Z3553⟩,⟨⟨(R u80 Z814 80),Z4164,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2615 u55 55) u59 59),Z3808⟩⟩,⟨⟨⟨Z249,Z3947,Z249,Z249⟩,(R Z1075 u117 117),Z1988,Z2947⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R u98 Z2151 98),Z3321⟩,⟨⟨Z625,Z4106,Z625,Z625⟩,(R Z1446 u96 96),(R u125 Z2322 125),Z3615⟩,⟨(R u82 Z901 82),Z1751,Z2655,Z3860⟩⟩,⟨⟨⟨Z309,Z3964,Z309,Z309⟩,(R u82 Z1121 82),(R Z2033 u48 48),Z3003⟩,⟨⟨Z517,Z4038,Z517,Z517⟩,(R u18 Z1306 18),(R Z2196 u59 59),Z3437⟩,⟨⟨Z657,Z4123,Z657,Z657⟩,(R u32 Z1502 32),(R u112 Z2370 112),Z3686⟩,⟨Z940,Z1799,Z2693,Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
