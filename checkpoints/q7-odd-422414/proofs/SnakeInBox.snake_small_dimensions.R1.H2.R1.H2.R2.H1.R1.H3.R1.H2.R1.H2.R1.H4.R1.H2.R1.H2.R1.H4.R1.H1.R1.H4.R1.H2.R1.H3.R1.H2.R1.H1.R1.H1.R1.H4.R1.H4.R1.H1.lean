import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2546734 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15369617486) (lf 155659) (lf 155659)) (lf 7046832169) (lf 62127843434573) (lf 3457297)) (node (lf 113811198697611) (lf 106114751783081) (lf 14430134423) (lf 3318163)) (node (lf 84628054252200188107210760) (lf 136902151184565) (lf 1941733) (lf 11677319192)) (node (lf 35736342749201) (lf 56630687948871) (lf 7852679251) (lf 16643981347))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 11745468587) (lf 114912858284177) (lf 3326245)) (node (lf 114910844559501) (lf 8855301943827363070096) (lf 136904298930389) (lf 3539303)) (node (lf 102815008776339) (lf 103366643826842) (lf 66528037642343) (lf 95667980976156)) (node (lf 106113677910161) (lf 7047028745) (lf 68727597867093) (lf 136351119769646))) (node (node (node (lf 10403029131) (lf 133057014022256) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 47834460741651) (lf 3473719)) (node (lf 5570453523) (lf 4094074901) (lf 68725987057693) (lf 3424633)) (node (lf 103914386186381) (lf 106115557138589) (lf 15235375275) (lf 100066161770526)) (node (lf 1466531) (lf 1695947) (lf 1117025763931635894) (lf 12482797626))) (node (node (lf 25840603750411) (lf 96218677297294) (lf 7852433429) (lf 3342661)) (node (lf 47830836387863) (lf 100617327796375) (lf 123709890961569) (lf 100065222246416)) (node (lf 1288046537603203086) (lf 106115489988768) (lf 1657386792527921232) (lf 12214255651)) (node (lf 56628540153895) (lf 15906611405) (lf 8389501021) (lf 15369502784)))) (node (node (node (node (lf 1335431) (lf 136353267253326) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 44535523123217) (lf 3244315)) (node (lf 113811198828687) (lf 132504104607919) (lf 66526426882133) (lf 3473761)) (node (lf 32437673631771) (lf 4094124083) (lf 1612345848116297798) (lf 548888)) (node (lf 35736342732825) (lf 127008023109831) (lf 7718199347) (lf 100067235512366))) (node (node (node (lf 13355901063) (lf 15435874405) (lf 13355901063) (lf 13355901063)) (lf 11745452171) (lf 132506252353741) (lf 3326251)) (node (lf 7674638247921714299016) (lf 102816485367955) (lf 14832787611) (lf 3244397)) (node (lf 12550660251) (lf 35738222026781) (lf 108807751488355205353373736) (lf 113260167282716)) (node (lf 123705863938193) (lf 13490512009) (lf 1103514964915290292) (lf 12214362166))) (node (node (node (lf 13624270987) (lf 16241361010) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 14295916691) (lf 3375425)) (node (lf 14161207443) (lf 12685090997) (lf 14832803997) (lf 3539321)) (node (lf 121508719730837) (lf 1581121) (lf 129757540335786) (lf 113260301500446)) (node (lf 1384611) (lf 5436448843) (lf 1693419988130267224) (lf 12483076154))) (node (node (lf 43433863667727) (lf 62125695688749) (lf 16443449557) (lf 3457359)) (node (lf 30238650327047) (lf 31339772813337) (lf 123709823778976) (lf 113259361976336)) (node (lf 87971601793174) (lf 680003) (lf 132507057856721) (lf 12885426211)) (node (lf 100617059377319) (lf 1504246261309063238) (lf 14020088509751603462204) (lf 136352327729216)))) (node (node (node (node (lf 89070240874630) (lf 15369683030) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 62128917192781) (lf 3440927)) (node (lf 7600842271574514024582) (lf 132503030833297) (lf 53332287348761) (lf 3162467)) (node (lf 87421711769739) (lf 3959840795) (lf 128108608643239) (lf 1875992)) (node (lf 53330676293661) (lf 1035941177416278150) (lf 16309313747) (lf 113261375242286))) (node (node (node (lf 110510650499207) (lf 16242221170) (lf 110510650499207) (lf 110510650499207)) (lf 3020251149) (lf 123709085524113) (lf 3506479)) (node (lf 1204243) (lf 133603213598867) (lf 14765670554) (lf 3457393)) (node (lf 1286173) (lf 68723839311925) (lf 136905372803273) (lf 126454307012636)) (node (lf 1008894837821505680) (lf 14564270217) (lf 2040023) (lf 12214640694))) (node (node (lf 24740957921293) (lf 1360112928808026126) (lf 1089988771796639890) (lf 3506497)) (node (lf 7748434236364146507923) (lf 1499191) (lf 1008927826794610844) (lf 3391869)) (node (lf 8117414157133615939732) (lf 1441187618644951072) (lf 68727060930605) (lf 15369224222)) (node (lf 1482921) (lf 7315628109) (lf 1121530463204868280) (lf 133053390143546))) (node (node (lf 87420906365063) (lf 62126769446959) (lf 1761367) (lf 3277139)) (node (lf 100615985488007) (lf 31339772715033) (lf 16309346531) (lf 126453501706256)) (node (lf 1318945) (lf 1679561) (lf 132506990739664) (lf 14362001443)) (node (lf 127005875364007) (lf 114912858300559) (lf 3293443) (lf 15033172035)))) (node (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 132505178595533) (lf 3178789)) (node (lf 97316511015053) (lf 132504104607889) (lf 53332287234073) (lf 3359079)) (node (lf 10537361555) (lf 103916399583387) (lf 15504007335) (lf 16643981336)) (node (lf 53330676293649) (lf 7047028807) (lf 1099011914909499570) (lf 15369355310))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 8265082710607389065360) (lf 3309875)) (node (lf 1812127763) (lf 3825639475) (lf 68725987057749) (lf 3309941)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 9150666052578913616040) (lf 10469998620)) (node (lf 417827) (lf 1486229663507824650) (lf 1990839) (lf 133053121708086))) (node (node (lf 1171471) (lf 96218744414351) (lf 7852433491) (lf 3195205)) (node (lf 17044108140563) (lf 1396146674501730326) (lf 1585320401323032608) (lf 85771570872336)) (node (lf 10551681742394114621454) (lf 106115288670369) (lf 132507057627309) (lf 136350046027806)) (node (lf 1876149) (lf 13758980237) (lf 207816020082746) (lf 113262583201856))) (node (node (lf 113810124972175) (lf 62126769446929) (lf 1540279456911376406) (lf 3424599)) (node (lf 963870385950048390) (lf 66524816023605) (lf 893029) (lf 9664692240)) (node (lf 53328528793629) (lf 1876173) (lf 132506722107568) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 114363102445710) (lf 3482023) (lf 16643981379))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126457662455886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 44535523155985) (lf 3490065)) (node (lf 96217938911367) (lf 97318524493969) (lf 14430036119) (lf 3375457)) (node (lf 1269787) (lf 136902151184553) (lf 2007269) (lf 12214255640)) (node (lf 53328528793617) (lf 118211393167559) (lf 7852679219) (lf 16644333688))) (node (node (node (lf 11208351879) (lf 133055940280416) (lf 11208351879) (lf 11208351879)) (lf 12550774955) (lf 132506252353743) (lf 3162411)) (node (lf 114910844690577) (lf 1466419) (lf 136904298930377) (lf 3211625)) (node (lf 10671579283) (lf 103366643761306) (lf 66527500755017) (lf 100066027552796)) (node (lf 123705863954577) (lf 14027399367) (lf 68727597867061) (lf 11677958190))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 12684992653) (lf 12470512450370236071954) (lf 3506487)) (node (lf 10134659219) (lf 7852171285) (lf 15101305045) (lf 3449251)) (node (lf 121506572230797) (lf 106115557073053) (lf 15839543498) (lf 102265185058846)) (node (lf 1859747) (lf 13893197963) (lf 2039929) (lf 113262180548666))) (node (node (lf 43433863536651) (lf 1450033) (lf 14564368595) (lf 3342667)) (node (lf 30238247673863) (lf 12282388631) (lf 123709890896033) (lf 102264245534736)) (node (lf 88521357615247) (lf 106115221553312) (lf 1657386792527921200) (lf 12215148598)) (node (lf 56628540203047) (lf 14832738445) (lf 8389369917) (lf 126456722931776)))) (node (node (node (node (lf 1204363) (lf 13825441870) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 62128917192783) (lf 3391773)) (node (lf 6420178585566483398790) (lf 132503030849681) (lf 48934106603545) (lf 3490145)) (node (lf 32437673615371) (lf 4094124075) (lf 1612345848116297766) (lf 13825064984)) (node (lf 53328528777241) (lf 118211393151111) (lf 63228563054643) (lf 102266258800686))) (node (node (node (lf 13356032135) (lf 15436914790) (lf 13356032135) (lf 13356032135)) (lf 12550758539) (lf 123709085556881) (lf 3359023)) (node (lf 7674638256168252850316) (lf 133603213615283) (lf 14832722075) (lf 3285391)) (node (lf 12550627475) (lf 68723839311931) (lf 136905372803303) (lf 117658213859356)) (node (lf 123708011454621) (lf 14564335817) (lf 1117027413064843444) (lf 113261912113206))) (node (node (node (lf 11476885643) (lf 16644014200) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 16309215443) (lf 3408193)) (node (lf 12013756563) (lf 12416622741) (lf 14832738461) (lf 3162491)) (node (lf 121508719730829) (lf 1441187618913452080) (lf 15168258218) (lf 117658348077086)) (node (lf 1417379) (lf 6241755211) (lf 1693419988130267192) (lf 15369453626))) (node (node (lf 87420906365067) (lf 35737416622121) (lf 14564368533) (lf 3490127)) (node (lf 47832447049751) (lf 66524279136309) (lf 123709555343520) (lf 117657408552976)) (node (lf 87971601793166) (lf 811075) (lf 132507057856689) (lf 12886237248)) (node (lf 96218610196615) (lf 1504246261309063182) (lf 3162371) (lf 12885917760)))) (node (node (node (node (lf 1006706695) (lf 126458199326806) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 62128917192777) (lf 3473695)) (node (lf 1187857) (lf 106114751733905) (lf 66526426882121) (lf 3260771)) (node (lf 102815008792731) (lf 3959775259) (lf 15638257863) (lf 15435874328)) (node (lf 35736342700049) (lf 1035945575462789254) (lf 16309313715) (lf 117659421818926))) (node (node (node (lf 110512261177481) (lf 16644874360) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 132505178546321) (lf 3522863)) (node (lf 1812111379) (lf 6863008549520194945170) (lf 14765605018) (lf 3482023)) (node (lf 33537051025429) (lf 68723839311917) (lf 136905372803241) (lf 131951865233436)) (node (lf 1008911880453062800) (lf 15638012041) (lf 2039991) (lf 15369420854))) (node (node (lf 42333143965709) (lf 97318524510375) (lf 1744981) (lf 3522881)) (node (lf 99516339626131) (lf 31339772796951) (lf 1843297) (lf 3416479)) (node (lf 8117414157133615939724) (lf 106115557171377) (lf 13429788191944442740780) (lf 126454441230366)) (node (lf 1876137) (lf 14027432139) (lf 1024115) (lf 136351925076026))) (node (node (lf 96216999387271) (lf 62125695688721) (lf 48934106587159) (lf 3293523)) (node (lf 118208171532423) (lf 66524279136297) (lf 1089997568963535010) (lf 131951059927056)) (node (lf 18144022470681) (lf 1745097) (lf 132506990739632) (lf 14362632278)) (node (lf 127005338427527) (lf 114363102478534) (lf 3326211) (lf 15435874371)))) (node (node (node (node (lf 2617368583) (lf 14362312790) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 114912858316945) (lf 3195173)) (node (lf 114908697059469) (lf 7084346957107568115856) (lf 66526963769369) (lf 3424615)) (node (lf 102814874558603) (lf 102816351084699) (lf 15503777959) (lf 1015832)) (node (lf 88521357631633) (lf 5973352521) (lf 2007157) (lf 126455514972206))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 8855378520966094717072) (lf 3326259)) (node (lf 3422740499) (lf 4094074931) (lf 53332555767837) (lf 3342709)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 15906660555) (lf 10603487262)) (node (lf 811043) (lf 13893214411) (lf 1892567) (lf 136351656640566))) (node (node (lf 25840603766799) (lf 96768768688294) (lf 6241853525) (lf 3227973)) (node (lf 30238247673875) (lf 1396146124410372118) (lf 1585320401054597152) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 869298094524989600) (lf 1080994217999302828) (lf 10604216350)) (node (lf 1026919682631073954) (lf 14832771277) (lf 8389566573) (lf 117660629778496))) (node (node (lf 113811198713999) (lf 106114751783085) (lf 1540278906820018198) (lf 3473751)) (node (lf 963870386419851398) (lf 66524816023577) (lf 958565) (lf 10469212184)) (node (lf 18144022437905) (lf 125358554317000) (lf 1085497268139327664) (lf 16107462768)) (node (lf 1384489) (lf 113813011087502) (lf 3514795) (lf 1015875))))) (node (node (node (node (node (lf 1138823) (lf 131955220676686) (lf 1138823) (lf 1138823)) (lf 7046766601) (lf 53331750412361) (lf 3522841)) (node (lf 113810124955783) (lf 132503030849705) (lf 972895731106496662) (lf 3408225)) (node (lf 17044376608787) (lf 1116994424628740264) (lf 1892455) (lf 12482723864)) (node (lf 53330676293663) (lf 127007486189767) (lf 64329148424243) (lf 1015843))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 102816082649227) (lf 123709085573265) (lf 3244331)) (node (lf 6493974569610265067656) (lf 92487031319405306755432466) (lf 1117012018962530504) (lf 3309929)) (node (lf 102815008776331) (lf 102816283967642) (lf 66527500754985) (lf 102265050841116)) (node (lf 123708011454623) (lf 14564270279) (lf 112434676543674628493180980) (lf 102266795671606))) (node (node (node (lf 10403045515) (lf 16107143280) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 14430150867) (lf 3522871)) (node (lf 10403111059) (lf 12416622771) (lf 15101305037) (lf 3473785)) (node (lf 103914654638221) (lf 851282596235411612) (lf 15839543466) (lf 105563719991326)) (node (lf 434221) (lf 13893197963) (lf 66528306077753) (lf 117660227125306))) (node (node (lf 25840603750407) (lf 35737416622125) (lf 14832804051) (lf 3359055)) (node (lf 47832447000599) (lf 828762948696850582) (lf 123709823844560) (lf 105562780467216)) (node (lf 87421577519247) (lf 581699) (lf 1657386792527724592) (lf 12482723875)) (node (lf 56628003266567) (lf 15906480269) (lf 68727329366077) (lf 131954281152576)))) (node (node (node (node (lf 1335435) (lf 123159664394326) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 53331750412305) (lf 3522845)) (node (lf 7600770206283894702214) (lf 106114751766673) (lf 53332287348809) (lf 3514795)) (node (lf 10404224881745549475850) (lf 4094124059) (lf 1612345848116068390) (lf 14362001432)) (node (lf 35736342732817) (lf 127007486173319) (lf 16443662547) (lf 105564793733166))) (node (node (node (lf 9740205152083657170950) (lf 16108003440) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 6862972516324592599178) (lf 132505178579089) (lf 3440943)) (node (lf 7674638256168252850312) (lf 102816619585683) (lf 14161633435) (lf 3375473)) (node (lf 12550627467) (lf 68723570860061) (lf 132506789404873) (lf 123155772080156)) (node (lf 123708011454609) (lf 15638077641) (lf 2040051) (lf 117659958689846))) (node (node (lf 13624369291) (lf 1360113478899417102) (lf 14430134419) (lf 3440961)) (node (lf 14161240211) (lf 12685058197) (lf 123709890928797) (lf 3187075)) (node (lf 6936696433977169445004) (lf 1441187618913452064) (lf 1941613) (lf 123155906297886)) (node (lf 1482915) (lf 5167996941) (lf 1693419988130136120) (lf 126456320278586))) (node (node (lf 96216999387275) (lf 62125695688745) (lf 16443482325) (lf 3539279)) (node (lf 100615985488019) (lf 35737953558553) (lf 1859683) (lf 123154966773776)) (node (lf 87971601760398) (lf 696397) (lf 132507057660081) (lf 1335363)) (node (lf 127005338443943) (lf 1504246261309030414) (lf 3227907) (lf 13825065027)))) (node (node (node (node (lf 1543577607) (lf 131955757547606) (lf 1543577607) (lf 1543577607)) (lf 15637881001) (lf 62128917192721) (lf 3490079)) (node (lf 82209907429036952849072140) (lf 132504104607913) (lf 66526426882073) (lf 3309923)) (node (lf 10671595675) (lf 103916399648939) (lf 15638257831) (lf 16107044888)) (node (lf 53328528744465) (lf 1646665) (lf 16309182643) (lf 123156980039726))) (node (node (node (lf 109962438189190) (lf 1015909) (lf 109962438189190) (lf 109962438189190)) (lf 4094042157) (lf 132506252353681) (lf 3162419)) (node (lf 3422724115) (lf 8929043885775664726162) (lf 14094516378) (lf 3506545)) (node (lf 51129237069845) (lf 68723839311901) (lf 132506789159081) (lf 133051376877596)) (node (lf 319523) (lf 8560262142083443769480) (lf 1990887) (lf 126456051843126))) (node (node (lf 918828891648401546) (lf 97318524510351) (lf 5973385299) (lf 3547567)) (node (lf 116560313360530) (lf 1396146674501828646) (lf 1585320401323098192) (lf 3383707)) (node (lf 8117414157133615890572) (lf 106115557171361) (lf 16175177933) (lf 131951999451166)) (node (lf 1482925) (lf 14832738507) (lf 1024059) (lf 12483264570))) (node (node (lf 113809185431687) (lf 62126769446957) (lf 1540279456911474758) (lf 3342675)) (node (lf 118209782210711) (lf 66524279136281) (lf 827491) (lf 133050571571216)) (node (lf 18144022470673) (lf 1876169) (lf 1085497268139327664) (lf 15033720928)) (node (lf 8486285992611741450374) (lf 936862535504150670) (lf 3350935) (lf 16107044931)))) (node (node (node (node (lf 9597689991) (lf 15369764960) (lf 9597689991) (lf 9597689991)) (lf 10994520700901422022666) (lf 123709085573321) (lf 3227941)) (node (lf 97317584773263) (lf 8855301943827497320616) (lf 123709622509781) (lf 3457383)) (node (lf 10537361547) (lf 846779546229620890) (lf 1044962122311188646) (lf 86871887822876)) (node (lf 106113677910173) (lf 5436416009) (lf 68727597867123) (lf 131953073193006))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 12685025453) (lf 8855446076609772716176) (lf 3359031)) (node (lf 5570224147) (lf 7852171315) (lf 68725987057741) (lf 3252619)) (node (lf 103914654638235) (lf 103916399665309) (lf 15906660523) (lf 10940039198)) (node (lf 1368227) (lf 13893214411) (lf 1892535) (lf 12214829110))) (node (node (lf 43432789811215) (lf 96768768688270) (lf 7852499029) (lf 3260741)) (node (lf 47830433718291) (lf 101717107957911) (lf 12986944727638820388896) (lf 10939924496)) (node (lf 1288047087694594062) (lf 106115490054320) (lf 1974385) (lf 11677319203)) (node (lf 1368103) (lf 15906513101) (lf 8389566557) (lf 123158187999296))) (node (node (lf 96217938911371) (lf 97318524526737) (lf 14564384979) (lf 3490135)) (node (lf 48929945346057) (lf 106115288719541) (lf 1876195) (lf 10603446296)) (node (lf 35736342749209) (lf 1630279) (lf 1990771) (lf 16241279011)) (node (lf 3825606697) (lf 1712209) (lf 3547567) (lf 117661569302606))))) (node (node (node (node (node (lf 1204359) (lf 133054732320846) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 62127843434569) (lf 3162395)) (node (lf 113811198697607) (lf 106114751783057) (lf 1777753) (lf 3440993)) (node (lf 17044376608779) (lf 1531963) (lf 57731273252903) (lf 12885426200)) (node (lf 18143888220177) (lf 113812943986823) (lf 7718330419) (lf 1335420))) (node (node (node (lf 11208417415) (lf 15033401440) (lf 11208417415) (lf 11208417415)) (lf 12550791339) (lf 132505178595473) (lf 3309867)) (node (lf 7674566190327676371080) (lf 102816619602099) (lf 14832787659) (lf 3342697)) (node (lf 10671579275) (lf 1548349) (lf 108807456308923179341512744) (lf 105563585773596)) (node (lf 106113677893777) (lf 15638012103) (lf 136905641320661) (lf 105565330604086))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 16309199059) (lf 3350935)) (node (lf 12013723795) (lf 12685058227) (lf 15101304989) (lf 3506553)) (node (lf 121508719763613) (lf 864795044384964764) (lf 15839346858) (lf 10603749406)) (node (lf 10773348927599370633250) (lf 1663115) (lf 66527500640313) (lf 123157785346106))) (node (node (lf 43432789794823) (lf 26941189365777) (lf 14832836821) (lf 3440975)) (node (lf 47832446984211) (lf 1515577) (lf 123709823844512) (lf 9664225296)) (node (lf 720663361889681550) (lf 614467) (lf 1657386792259289136) (lf 12483584058)) (node (lf 56628540137479) (lf 1695823) (lf 68726792364093) (lf 133053792796736)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 62127843434513) (lf 3359007)) (node (lf 7600842263877932630150) (lf 132504104607917) (lf 66526963769431) (lf 3539297)) (node (lf 87421711769747) (lf 3959840811) (lf 1612345298024710182) (lf 15033171992)) (node (lf 53328528777233) (lf 963883583378350214) (lf 16443662515) (lf 11677491246))) (node (node (node (lf 92918464454791) (lf 16241279077) (lf 92918464454791) (lf 92918464454791)) (lf 3288703019) (lf 132506252353737) (lf 3457327)) (node (lf 7674638256168252833928) (lf 133603213631667) (lf 14765670602) (lf 3441009)) (node (lf 6862900449933387776138) (lf 35738221977629) (lf 132506789404841) (lf 15369207836)) (node (lf 864779649745649808) (lf 15638143177) (lf 2040039) (lf 123157516910646))) (node (node (lf 13624500363) (lf 1360113478899384334) (lf 16309182611) (lf 3473729)) (node (lf 14161436819) (lf 16443220149) (lf 123709890863261) (lf 3219847)) (node (lf 8117288054694580748428) (lf 1441187618913386528) (lf 68727060930637) (lf 10604027934)) (node (lf 1417385) (lf 6241787981) (lf 1693419987324829752) (lf 131953878499386))) (node (node (lf 113809185431691) (lf 35737416622097) (lf 14832803989) (lf 3162451)) (node (lf 118208171532435) (lf 66524816023607) (lf 13060808269526108487714) (lf 15369109520)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 132506789224625) (lf 13825761358)) (node (lf 100617059360903) (lf 1504245711217672206) (lf 3285391) (lf 14362001475)))) (node (node (node (node (lf 2617319431) (lf 133055269191766) (lf 2617319431) (lf 2617319431)) (lf 15637749897) (lf 123709085573325) (lf 3522847)) (node (lf 82209907429036952849072136) (lf 132503030800529) (lf 53332287332377) (lf 3342691)) (node (lf 102814874558611) (lf 103916399648923) (lf 15504007367) (lf 16241279000)) (node (lf 53330676293657) (lf 5973286983) (lf 133605898215603) (lf 11677769774))) (node (node (node (lf 1812062219) (lf 1876092) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 8855446076609906966728) (lf 3277107)) (node (lf 5570207763) (lf 1482805) (lf 1810525) (lf 3539313)) (node (lf 51129237069837) (lf 106115557187765) (lf 9150634525732254580904) (lf 136349911810076)) (node (lf 352291) (lf 1663051) (lf 1990871) (lf 131953610063926))) (node (node (lf 918828892453707914) (lf 97318524477583) (lf 6241820755) (lf 3178821)) (node (lf 1237015) (lf 1396146674501828630) (lf 1585320401323098144) (lf 9663873040)) (node (lf 1302559) (lf 106115557105825) (lf 16175177901) (lf 133051511095326)) (node (lf 1876141) (lf 15906480331) (lf 942139) (lf 12885450816))) (node (node (lf 96217938927759) (lf 62126769446953) (lf 1540279456911474710) (lf 3359063)) (node (lf 963870386419851410) (lf 35737953542169) (lf 860261) (lf 136349106503696)) (node (lf 35736342749213) (lf 1745101) (lf 132506990543024) (lf 15435874339)) (node (lf 8486322021408760414342) (lf 114363102478478) (lf 3449251) (lf 16241279043)))) (node (node (node (node (lf 11208302727) (lf 126458870415456) (lf 11208302727) (lf 11208302727)) (lf 102816082665643) (lf 132505178595529) (lf 3260709)) (node (lf 114909770817679) (lf 8855234388183685070992) (lf 123709622509769) (lf 3506535)) (node (lf 12550643867) (lf 103366643826858) (lf 1908841) (lf 10940022812)) (node (lf 123705863954589) (lf 7047159881) (lf 66528306159669) (lf 133052584837166))) (node (node (node (lf 9597722763) (lf 15436054630) (lf 9597722763) (lf 9597722763)) (lf 11879686285) (lf 1728595) (lf 3424567)) (node (lf 3422773267) (lf 7852204085) (lf 53332555702301) (lf 3375481)) (node (lf 121506840682651) (lf 103916399599773) (lf 15906463915) (lf 95668115193886)) (node (lf 1400995) (lf 1679563) (lf 1761463) (lf 105565599039546))) (node (node (lf 43433863553039) (lf 96768768655502) (lf 6241820693) (lf 3293509)) (node (lf 30238650343447) (lf 12416639155) (lf 123709890961617) (lf 95667175669776)) (node (lf 1288047087694561294) (lf 106115490054304) (lf 62129454063665) (lf 11678277678)) (node (lf 30239724216359) (lf 14027432077) (lf 8389566525) (lf 12885729344))) (node (node (lf 113810124955787) (lf 132503030849709) (lf 14430134471) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 1908965) (lf 1335320)) (node (lf 53328528793625) (lf 47834058006599) (lf 7852679267) (lf 16241680498)) (node (lf 3288670217) (lf 53331750412365) (lf 3326217) (lf 123159127523406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213613982790f19 0x213436f82710dc9 0x213e20583e8909b 0xfda428c3ab06f5) (w 0x159a429c3fb0746 0x16c1264855909a 0x216636a869890af 0x1924307c6d50c1d)) (q (w 0x18b242ec15b10b7 0x1484412485f8d86 0x126c3894861903e 0x1922432c52110c7) (w 0x126c38a48678daa 0xfda434c8431042 0x17e4362486b8836 0x194a362c69d0b96))) (q (q (w 0x218c40f46538bfa 0x17ec3284863907a 0x1b02436c61506a2 0x21c6326886f8d86) (w 0x1b0c35748738b96 0x21d636a862a8d5f 0x1b0443bc6c30d0d 0x173443dc4db10f3)) (q (w 0x21fe0c284da90fb 0x1a0a440c5210b91 0x22160af88838c1e 0x1732443c6d50d7d) (w 0x1afa360c5f70d82 0x2204284888990b2 0x1b0c326488b8a42 0x223e2fc869c911b)))) (q (q (q (w 0x18f2315c8670c55 0x126c3864887910e 0x224e1e084ae9123 0x1ab244ac3d310a1) (w 0x10841bd48978daa 0x17ec363441b8836 0x185a44cc67d1102 0x1af435446178bfa)) (q (w 0x154e1b785530cb6 0x982301c68d0c05 0x78c125465b844e 0x226e24a870e8d53) (w 0x184a44ec27106a1 0xfea44fc62f0d66 0x3140b548a186fa 0x89c3a148a382da))) (q (q (w 0x65438348a58e7e 0x21562908854914f 0x22a60c281810dd9 0x22ae0e082b10021) (w 0x18d2456c1a302d9 0x3d40b746358d9a 0x22c617782d4915f 0x1a662b088970d31)) (q (w 0x57a459c89f02b9 0x5b245ac17f01be 0x118c44a48b7834a 0x12cc25884e709d2) (w 0xd3c42d815e912b 0x22ee21184ea9173 0x4245ec08902d5 0x2243d548bf8ee6))))) (q (q (q (q (w 0x1a3434548c18f12 0x19a2462c6511187 0xa541b148c78d66 0x232e21784ea9193) (w 0x18c4335c68d0cd5 0x17de2fb863e919b 0x42467c88309b1 0x1d9c468c119023a)) (q (w 0x1e1c00848d3823e 0x1dae3b5801091ab 0x423bac7750021 0x17d433047678ece) (w 0xdea46bc62106de 0xe241f948d9883a 0x236626288d891b7 0x93c317c5f90c5d))) (q (q (w 0x105c1bd48dd8c9e 0x48c093801091bf 0x18f636a863c91c3 0x1922471c8710b99) (w 0x239e16c88e58c7a 0xb64474c5fb0c85 0x1b0c33c48eb8c2a 0x11e4477c61111db)) (q (w 0x23ce36a867691e3 0x17dc30848f58d7e 0x159c2fe86b691ef 0x185447482da91f3) (w 0x1d8e3b1801091f7 0x199a2fec5fd0c65 0x23fe23c88fd91da 0x2062480c27b06c1)))) (q (q (q (w 0x240e3ed87ad05de 0x1ebc3d6848f0f75 0x241e4798682920b 0x1852368c6d30da1) (w 0x219c33b46158bf6 0x1f74177882490cf 0x1a2c26c49098f5e 0xa040ed45fb8bf6)) (q (w 0x20443b98793066e 0x972485c23d0f8a 0x17bc31b490d8112 0x76a2f7c61f054a) (w 0xdba30fc8110ee6 0x1e1c0ed47738cae 0x17d43104787906e 0x4b419145f5838e))) (q (q (w 0xd7411b831e8c43 0x21d4341490f8672 0x4a40b74911849e 0x245603f876a9227) (w 0x5ba48bc22704b5 0x1f6248cc12500fa 0x89c2a34915922a 0x2476044816e9237)) (q (w 0x5a248fc8dd069d 0x248e07689218246 0x1a0c492c6d50cc9 0x56647b8158924f) (w 0xfb4494c8c70c25 0x205429588129257 0x217e42f863e8a57 0x57a496c28f06c1)))))) (q (q (q (q (q (w 0x24ae39f87911256 0x1e4c497c8f102bd 0x1b0c33349318e7e 0xcac19487389267) (w 0x1c8419a87a2926b 0x24e6290850c926f 0x4249dc86d02bd 0x1dbc008493d8ebe)) (q (w 0x24fe112825c8edf 0x227c0af49418102 0x6f40fa4943849e 0x15cc1d6853683eb) (w 0xa9c18f49458aee 0xebc2bc4947866e 0x17e435849498756 0x1e4c24787a09297))) (q (q (w 0x8e41228546929b 0x73c0ea8304929f 0x254e137835092a3 0x25561db843f0969) (w 0x13724abc38b07f5 0xb241a244dd90f2 0x256e35f85ce92b3 0x25762dd85b71075)) (q (w 0x257e40985b5102d 0xb24190495d92ba 0x4a40b54961858a 0x25960cb870c92c7) (w 0x17aa4b3c85f04a1 0xc30c85eb8d9a 0x126c2e64969838e 0x1d6c2ce875892d7)))) (q (q (q (w 0x25be176870c92db 0x25c62d685b1102d 0x25c442385b71031 0x1eb42dc881692e7) (w 0x16fc2db87b892eb 0x18ac1a7497592ea 0xe8c1c94977849a 0x25ee01483f892f3)) (q (w 0x25f616c88870b9d 0x25e61fd897907ed 0x9824bfc46509a1 0x1c624c0c1bd037e) (w 0x1e324c1c2ed05de 0x12c24c2c78905de 0xdf424249878252 0x262e17a86fc9313))) (q (q (w 0x156c4c6c41f06f5 0x11fc22283e107e6 0x173223fc4b50966 0xbd44b5498f85ea) (w 0x137624d84dd12d7 0x13ca4c8c1e30a1d 0x5b24c9c1c309fa 0x17e43204995810a)) (q (w 0x12c026854a932f 0x266e2a685449333 0x11fa4cec3c107f5 0xf042a585430476) (w 0x11fe2dd85b71326 0x15cc2bb83ad0871 0x11c024854a933f 0x268e17783509343))))) (q (q (q (q (w 0x19924d2c8790b9d 0x17e43274665912e 0x225e015825e8bf3 0x1c2a2fcc5f90d61) (w 0xbd438646b185ea 0x26a61778744934f 0x26ae025804702d5 0x26b62d785ad09e5)) (q (w 0x26be2dc85bd09e5 0x26c6095844d0969 0xd344d9c8e505ad 0x37c0ac82d6936b) (w 0x4ac258415985ea 0x8e411e825c936f 0x26ee103825c9373 0x984103802703ed))) (q (q (w 0x265c34e49bd84ba 0x5bc24084b48d3b 0x26fe22384ae932f 0x15c24e0c2930149) (w 0x82c28e49c38a5a 0x18fc446834c938b 0x223609483248c7f 0x5a2337c6cd0cdd)) (q (w 0x167440549c7834a 0x236626188d89393 0x24f24e5c42309c9 0x1dba4e6c0850112) (w 0x48c4e687910106 0x273e0b68169008a 0x2ba4e8c3c10969 0xe9c10c49d38762)))) (q (q (q (w 0x9bc37943a98752 0x275612482710f3a 0x12d24ebc2f50fd1 0x73c1a3444b8896) (w 0x276e361869a93b3 0xdea4eec38907f5 0xcb439349df898a 0x2786233837a865b)) (q (w 0xfca4f1c08907ed 0x21448a49e58706 0x48c0b749158fb2 0x27a60ea82a093cf) (w 0x15c42bb82110a6d 0x127424f837a93d7 0x27be251837a93db 0x17324f8c4c313bd))) (q (q (w 0xa8c19249f3892a 0x143434e82d893eb 0x27de1e384b48d3b 0xfea20ec41d11bd) (w 0x23e431948df8112 0x1bfe37f80108c67 0xd8247cc5f705ad 0x195a4fcc3630592)) (q (w 0x17ae1b780030bd6 0x424fdc2cf0b55 0x83c18241c98392 0xdea4fec36106be) (w 0x1ac0b549ff885e 0x13ac1ed84e69403 0xdc41bb84a51407 0x5ac06288b6940b))))))) (q (q (q (q (q (q (w 0x28261578324940f 0x71a505c3390645 0xeac27348d791ae 0x78c3894a0d89d2) (w 0x1ac0d1816a941f 0x74c019837a9423 0x284e20a84da8067 0xfca35ac68d0d69)) (q (w 0x124426b4a158782 0x17be2f781c6942f 0x11da50cc2bd0b06 0x12c250dc15b11de) (w 0x56a50ec4b507aa 0x10ac2744a1f81c2 0x16ec2794a21835a 0x23dc0af44f38b6e))) (q (q (w 0xcd41a64a2385ae 0x289e471834c944b 0xc92514c1290641 0x4a425a8a2b8a82) (w 0x28be14a8572945b 0x102c1f5892709a9 0x11e448384da9463 0x98c28f85789467)) (q (w 0x28d617d83510b9e 0x27fa4f7c4a113dd 0x220c26d44298852 0x103451bc15d13ff) (w 0x21ec2e74a3980ba 0x23c243dc5210936 0x28ee50f80e10922 0x28f636b81750df5)))) (q (q (q (w 0x2bc055801d0069 0x2ae4dd8260806b 0x26ee026804507ed 0x5aa35ac6b50d15) (w 0xf1c2a54a3f822a 0x290e0bf87009483 0x291626d892707d1 0xb5a474c8e90cf9)) (q (w 0x39438048f791ee 0x19e443b84d6948f 0x11dc477815e90ef 0x27fe4ff815a9493) (w 0x3ac478c8f102b5 0x29361158a089497 0xd8a527c49b09ad 0x103436f4a518526))) (q (q (w 0x295610381f494a7 0x295e36f81950e01 0x1e2a52cc1790e41 0x29760958a5b8baa) (w 0x135a52fc8ab14b5 0x19841b74a619486 0x28ee51d87008cc3 0xd8a523ca4708f1)) (q (w 0x29640ad4a638426 0x135a532c103023e 0x296625b84c914b2 0x152a533c4950e01) (w 0x5ba534c23b09da 0x1a642844a6b80fe 0x1e2417a87008d33 0x29be248870094db))))) (q (q (q (q (w 0x29c6290840b0d31 0x56a539c68d0cf9 0x25340758a591106 0x1e4c2dc85ad0f12) (w 0x1c843ca81790b6e 0x40c468873f0986 0x1d7c25a88e1095e 0x1a3c3298a2491a3)) (q (w 0x191632a864491c3 0x297e2368a5f0b31 0x4452f8a5d0961 0x14ec1e387a30ebe) (w 0x941f948d191a2 0xdf434c4a5d87ee 0xff421e807507f6 0x29c221ec52114ba))) (q (q (w 0x1e7421e87910702 0x5e451d443d8f2a 0x4a408f873f0e42 0x1e8c52d81030f26) (w 0x28ee3cd87930702 0x23fe24a80e511fd 0x13941fe870107d2 0x1e441c08a3b0f2a)) (q (w 0x12bc25883b70782 0x1e243cd846908da 0x1e842db87930b72 0x1ad426a4a3b8b5a) (w 0x8541b14a5f8ac2 0x2972538c2950af2 0x29a42ad4a758846 0x1e6c2a68799087a)))) (q (q (q (w 0x152c18d822c887b 0x3ac4ff4a698b26 0x17543c58a2d0e7e 0x220c53249ff831e) (w 0x28b439f80eb14b2 0x29a42cc85d50f16 0x1e544a6843d0aae 0x12d425784c30f46)) (q (w 0x1e2400283770ebe 0x1e842db87930b72 0x10f64688a3b0b5a 0x102c42786650ac1) (w 0xff40b884e894d3 0x1ab4308856102b6 0x19dc33c86d50d86 0x156a53bc0eb08f2))) (q (q (w 0x1cfc09482b303aa 0x12c40818a6714ee 0x148453487950986 0x15343cc875f0f3a) (w 0x1e842dc878906ee 0x1e441c085990b5a 0x12c2159c5b70f26 0x1a0c3088a5914ca)) (q (w 0x19dc33c86d50d86 0x11e2361c0eb08f2 0x1c04072818b10ee 0x12c425b84c90e42) (w 0x1e24361873f0252 0x1b0e3c9894d14b6 0xb9c4c2829506b9 0x19f4346864305ae)))))) (q (q (q (q (q (w 0x76c39f80eb08f2 0x1d7c1558129062e 0x296c15187890f32 0x1e5426184b114ce) (w 0xacc2ab87a30d86 0xf042cc87910702 0x28ec21e83b70a76 0x16dc2d687930f42)) (q (w 0x1e6c46880070b72 0x29741c942b38b6a 0x102c2b2443d87e6 0xf841eb84ae8ebf) (w 0xace3cc82b306f6 0x1cfa468c0eb02b5 0x1c0251dc78b0252 0x1b3432b4a5985f6))) (q (q (w 0x1684277836f0d22 0x15844408509080e 0x1a3435686bf0d3e 0x11d433b867d0daa) (w 0xdea203c3810a42 0x14842844657888e 0x19e435785608cef 0xe0420384750802)) (q (w 0x11da203ca670a42 0x195a33cc68711da 0x101c3c8467d8aaa 0xf5c1ee843d0f46) (w 0x15343cb875d0f1e 0x1e743d087930f36 0x10fc2be87990cae 0x16b42db85b50566)))) (q (q (q (w 0xace3cc82b30cfa 0x101e1df84c5095d 0x135233ec05d0e7d 0xdba357c479120e) (w 0x694501465f8cbe 0xbec0c4834c8dab 0x280e0bc84d68ebb 0x29961f5892709b1)) (q (w 0x19a4359861302b9 0x29e602e83ed14d3 0x60c3c682990dbd 0x4b425a4a7b830a) (w 0x3840bf8a3294fb 0x2a0607582d694ff 0x102c34c85db1115 0x1a663cd879d0a42))) (q (q (w 0x1e72445c8e109ad 0xd32470c79b0cee 0x1a6a541c5cf10e2 0x176c44c469b9266) (w 0xe040758a7708f2 0x4a452d48998a42 0x299c08188990e7e 0x1e243ce84c30962)) (q (w 0x1e8c2d687a10b72 0x1e6c2db87930f22 0x17540758a3a9133 0x19a4359867b08f2) (w 0x12c453383b707d2 0x27ac1fe84c3095e 0x1e643c883811132 0x1e4c2dc87890f36))))) (q (q (q (q (w 0x1e8c2d687a10b6e 0x119c27546698566 0x130c449489989d2 0xc82334c6691267) (w 0x296e0898a3b8676 0x16b41c086c30f45 0x16e43cd85b70f26 0x1b1c2ed888094ef)) (q (w 0x297c26a868b0d1a 0x10f43d183fd0d17 0x1e4444983c1096e 0x1e6c3ce852114ee) (w 0x19a43ca894d0f42 0x1b0a346c5b70b5a 0x1e4c1c085ad0b72 0x27fa361c79b0b6e))) (q (q (w 0x1b7c39085930206 0x109c2648543096a 0x1b0c3c888930782 0x1a344f583fd0f46) (w 0x1e643348795129a 0x16e43c485ad0566 0xdea334c5b70f26 0x1a363cc8669080e)) (q (w 0x10f43c883810d31 0x12bc3d184ed07b6 0x1e4c3cd83bf0a86 0xf4c1ed84ae8d33) (w 0x1e544a6869913d6 0x1e64334837b0d1a 0x16b43d085b70566 0x1a361c083e88cd3)))) (q (q (q (w 0x8b234cc381109d 0x19a2361c3150472 0xbec51346698b6a 0x29de02e815c93ff) (w 0x7e2542c2ed06a1 0x140c2d441f9837a 0xad60e082b48b53 0x7da116c1bf0459)) (q (w 0x140c2d541f7837a 0x14e627f85388b57 0x14da2adc5010ab5 0x1fc4e6453789fe) (w 0x26b60e189ac939b 0x27ea4d7c1c3135d 0x70c27949fb88da 0x1b0e0e086c289e7))) (q (q (w 0x1692293c4f70a4d 0xd9c1dc45a589f6 0x8760db821c8773 0xa92294c4f70a51) (w 0xda422142a58372 0x13be0dd84ee8887 0x26f24d3c9a71031 0x13ec50c49819302)) (q (w 0x17c62f8800289f7 0xa2f9c5f30005 0x18640e340038bda 0x186630d81c68bdb) (w 0xdba0e3c61d038d 0x19741b7461b8cb2 0x176636585d886df 0x1802305c6d30c15)))))))) (q (q (q (q (q (q (q (w 0x195430246018d66 0x183632a860c8c0b 0x181a30ec6cd0d21 0x1b3431146078d9a) (w 0x176636685d88c47 0x186a30cc6cf0c31 0x1af4001461b8d9e 0x71e35e81c68007)) (q (w 0xdba32ac6ab0d25 0x1a04339436f8d56 0x17c634085f08cb3 0x17fa32ec6810cbd) (w 0x191c31445ff8c8e 0x18ee323863a8c53 0x422f9c6470be5 0x73400841bd837a))) (q (q (w 0x70e0e18010839b 0x420dfc1bf0021 0x72c00841c18382 0x191e3b680108397) (w 0x4232fc73d0021 0x1dfc00846738ef2 0x1a463bd80108d03 0x42349c71f0021)) (q (w 0x1b7400846ab8f06 0x2600481da8023 0x76a006c00d03b5 0xdac277400f801e) (w 0x140c4fd41db89ea 0x13d60dc84fa89df 0x195a27dc1831471 0x1972281c6690f32)))) (q (q (q (w 0x150a244c4930912 0x140c2c88493877e 0x702359c6690566 0xd3235ec00d0012) (w 0x149446b43298652 0x8407c45238a46 0xd3c2fc85648d97 0x1b3e02e89308d9b)) (q (w 0x11da369c5f10c71 0x10f236ec5cd11ea 0x191416b471f8776 0x11e447e83ee8e7b) (w 0xfba3b6c0d700b2 0x57439f477994d2 0x1dfe08983208ef7 0xd3a3c1c3330be9))) (q (q (w 0x53a47ec84d126e 0x24c6088816b007e 0x3524dec94b0ac9 0x53c0a980c3059a) (w 0x6a427442cd82d2 0x2866267842b13f7 0x21c61a888710b9d 0x15dc2b882630a3e)) (q (w 0x3c004893c9473 0x29a41f54a87801a 0x12c2534c05d081e 0x287c23b8103087e) (w 0x1b7607286dc9513 0xcec0a980a106c1 0x2a3652c83509517 0x152c547c23b0ab5))))) (q (q (q (q (w 0x39423b4a918a86 0x2a5601181bc9527 0x1a9236ec2f50db9 0x1a8c293465d8cba) (w 0x1b0230cc6190a4f 0xf0425946a3892a 0x2a5e038816c8d4b 0x1e7c54cc5d30f45)) (q (w 0x24f254ec6b31537 0x2a7e25689bb14ba 0x2a8616b85850b99 0x5b2551c92914ed) (w 0x159a552c05901ae 0xb9c2e2836304c6 0x172435686bf0b9e 0x35c0b445c58d7e))) (q (q (w 0xfb45528478954f 0xa3c19c8360954b 0xedc08184b29553 0x10fc1db84ae9557) (w 0x2a461e08a90955b 0x2abe1a885f90acd 0x6ac3c6884d1519 0x2a1a546c1a902e2)) (q (w 0x65c1a64a878f32 0x2ace14c83609563 0x15c2293c61b0a4d 0x15ca30dc3a70746) (w 0x1a5255ac577075a 0xa642bc4ab78cb2 0xf3c1e583e89573 0xec00c85f29577)))) (q (q (q (w 0x110a55ec3ed07d2 0x2afe23a8479017a 0x2f42218abd0ce9 0xdba05ec47508f2) (w 0x10fc3388669072a 0x1e3c3cb8475157e 0x15542494ac18f3e 0xfa401d83b88927)) (q (w 0x231426b4ac387da 0x27da563c34d158b 0x4a40b449f7825a 0x4b41e384b29593) (w 0x2af655e86629597 0x2a6a566c3b707d5 0x19e426b4acf8b6a 0x1e2c2ea87a28cf3))) (q (q (w 0x16e4525878895a3 0x4a4390873f02f2 0xe042588103023e 0x2a6c5678ad10f36) (w 0xc82568c793129a 0x1db40b44ad3823e 0x294c522476d82d6 0x1db63b681710336)) (q (w 0x11e4476868714c1 0xe043b6873f01d6 0x1e6c25b85b90f12 0xedc3c9894d159e) (w 0xdcc268811f096a 0x2b4454d866906e2 0x1e8c2ea878b09a6 0x291616785aa8edb)))))) (q (q (q (q (q (w 0x1c8439f84c11405 0x2b2501c11f0252 0xd341a5817104c6 0x1e344c285cd0bbe) (w 0x23cc35f867f0ca6 0x155c0d38056930b 0xa6455a80ad0152 0x103436f8031130a)) (q (w 0x140c3ce805907fa 0xefc34c83ef07d2 0x24f425985b9076e 0x2a6c22787a11596) (w 0x1e2c501867b118e 0x23b434387a30baa 0xe043b6843f08ea 0x25343c98acf0f36))) (q (q (w 0xcec038898494a7 0x24f426880310e7e 0x8ac1f082b31486 0x164419083250a86) (w 0x1e2c2dc84d30b2a 0xff426b87a30baa 0x23b434384b709aa 0x12a426a840d0dbe)) (q (w 0x1a1c52984b7094e 0x111c227847511da 0x1e6c1c0876d087e 0x1e4c3d08a9b159e) (w 0xb1c15a4031929a 0xc942cac3230567 0x26162db8a9a8edb 0x233c0ad40318062)))) (q (q (q (w 0x1e2417a82d694a7 0xc8a157c2a3055e 0x1142530c22b0236 0x101c567c4b3019a) (w 0x2b461bb84c5077e 0x11d256ac42909d1 0x23f43c64ad78702 0x1c8449b875c91fb)) (q (w 0x1e6c1c084788ebb 0x16e43c485b501ca 0x1e340c688fc926f 0x1c0247ec6df0e42) (w 0x1e6a56cc78d0eba 0x88c2ad4adb8b6a 0x2a365468ad895bb 0xc7c254853d0b31))) (q (q (w 0xa5454383370642 0xabc2e6878d0b36 0x194c32286bf0eba 0x155c23c867f11e6) (w 0x1c042b882f501ca 0x131c24383af1292 0xdcc3cc8ad509d6 0x16e43c486b3085e)) (q (w 0xd444338478855f 0x2524380826301ca 0xebe21784e514ce 0x23cc3808495126d) (w 0x131c3908a250c92 0x5c43c486b3075e 0x1e7c2dc87a114da 0x1b3a1d7c0310f2a))))) (q (q (q (q (w 0x1c0436f80eb092a 0x1e340d281ad0e7e 0xe041578171075e 0x16e43c485b50f36) (w 0x17543c587930f42 0x1e543d185d30f3e 0x194c3ae42af8062 0x121c2e787010d92)) (q (w 0x23f42fc8854875f 0xeba254c3fd0862 0x148425484eb14b2 0x283426385b50f36) (w 0x1e343ce86b30f42 0x152c56e8542875f 0x174c1d7879e8953 0xabc01887950f46))) (q (q (w 0xce41118322875f 0xfb4552867c8bf3 0x12542e2892511e6 0xff421886df0e02) (w 0xc43ca87a109d6 0x23cc17a895a8cfb 0x1c042dc89370f12 0xe04290867d090e)) (q (w 0x1e841d785b50f36 0x174c3cf86b30f26 0xebe157879d0f46 0x1006200854f0ac1) (w 0x122456085a11101 0x23840ed86950802 0x16d43cd83810a42 0x23cc42c886f1296)))) (q (q (q (w 0x2a34324864d0c9e 0x1e4c3d0878f0f2e 0x1e543d185d30f3e 0xebc157879d0062) (w 0x24ac1c08ada8803 0x1b7c070805d081e 0x6940d6873f0e02 0x1e741d781710802)) (q (w 0x1e4c2e9879f055e 0x1e8c018879507ce 0x2b5424e84e68063 0xc64c28030855f) (w 0xebe26584c906f5 0x150c2a583e1151d 0x12262aa85428803 0xee2265c53106f5))) (q (q (w 0xf6c428454f8cc6 0x15542b8456188ce 0x1a5656784ae8cfb 0xad2195c32b0699) (w 0x1b3e18f83230196 0x16a23aec5f30cc5 0x8dc14d45a9859e 0x21461b98a9c8f2f)) (q (w 0x19f242ac3fd0af1 0x37c0ad467d8852 0x238646184da90cf 0xc8a1edc3db06f5) (w 0x1d741dc48fd8252 0xec00c836d0882 0x213c1f680bd08ea 0x1abc341892511e6))))))) (q (q (q (q (q (q (w 0x2a6a01dc40b09aa 0xd72018c0310b5a 0x18742f646af8672 0xddc34a475d83b6) (w 0x5aa427ca910802 0x1c8436f811500f2 0x5fc0c581950e7e 0x224a380c70102e2)) (q (w 0x27343bd472188c6 0x8ec116477b80b2 0x1d4037893c9257 0x256e2488a92926f) (w 0x1592427c3c1109d 0xebc2594a598d6a 0x1c86233872094cf 0x1222536c38507e5))) (q (q (w 0x33454f4489877a 0x2a1e1e088930966 0x33423a877b1141 0x224c259843f0206) (w 0x21e426b477b8782 0x14940f0850a90f3 0x22862c282d68a4b 0x2782546c0eb02bd)) (q (w 0xdf456043d587aa 0x297c1fe841107e6 0x21bc44085db0b42 0x1484341868711e6) (w 0x113c49b49e18782 0x105425a83f70dbe 0x278426a8a0307fa 0x1e441e085d50f16)))) (q (q (q (w 0x1e6c3ce857d0062 0x1b7e1e283f689ab 0x1e6e227812b0969 0x26323cec3bd10d5) (w 0x107c4f2486b8832 0x1c7e1b8871e926f 0x28ba4c6c19d06c1 0xac419249e18a5e)) (q (w 0x1644244850293cb 0x135401887910cd2 0x16b44a687a10f46 0x140e2da85b70f26) (w 0x1e44281841f1429 0x1e843d184d50062 0x16dc4a685b50f26 0x19a63ca8a9b0b5a))) (q (q (w 0x23cc334837d148d 0x25343c484d70d06 0x16e42db87930b5a 0x295a334c7951536) (w 0x280e521873f00f2 0x24f453d88a30e7d 0xe9c1c383c50af2 0x5c450183f907ee)) (q (w 0x1e44281841f0cd2 0x1e843d184d50062 0x16dc3c985ad129a 0xe1e3ca8a9b0b6a) (w 0x1dea26ac48f09b5 0x1a3c341861711e6 0x2a1c1fe879509b6 0xc43c88387096e))))) (q (q (q (q (w 0x1e4c53789850f26 0xdea1c3c795130a 0x1ad42b3450387ba 0x1ad620a8a130cd3) (w 0xe1c01887010f21 0x14842b343878f2a 0x1dee07681688e03 0x10743cac3a51429)) (q (w 0x1e64018879110a2 0xe1c54c879f0d66 0x10fc476847a9147 0x3ac54684b50c22) (w 0x16439f89bb0f26 0x273449e837d0706 0x29741f983f70f12 0x1e2c1e085b90f36))) (q (q (w 0x228c27581710baa 0xc43c88851083a 0x1e7c35987a30f32 0x288a018c3871532) (w 0x191416c438381be 0x1ace20b89ee870f 0x1e2e20a8a591425 0x872284c1db0a11)) (q (w 0x1e923c8c5ed0c46 0x222a3ccc5d50252 0x125438148518982 0x654381488b8f76) (w 0x24f617d87ba9147 0x1c0a4a6c2270649 0x13c42a549858316 0x280e0c48702939b)))) (q (q (q (w 0xc92521c28704bd 0x17543d24a478456 0x126c17d8ac694af 0xbe4198834c94b3) (w 0x99413585ec85f3 0x133c266837a94bf 0x29ee09484b494df 0xc8c543c2c70649)) (q (w 0x3c0068762951f 0x10343704a938f66 0x2a6e08f83229533 0x2a4a54ec28904b5) (w 0x1cc12f4a938012 0x2a960708702953f 0xc8a560c28b04b9 0x16742e44ac7844e))) (q (q (w 0x14542b7825e959f 0x2ac0fb82608a2b 0x2b6e015826095b3 0x12ba4efc46713bd) (w 0x24ba066c4b3019a 0xa2c12f492f81c2 0x2b7e0cf816a95bb 0x2241fc4ae18226)) (q (w 0x5ac03b86e095c7 0x2b9e155831e95cb 0x2ba609281210ec5 0x2a4a575c92707d5) (w 0x10942744a938f66 0x2bbe1a0835e95db 0x2bc61a183411525 0x21c6138852110e1)))))) (q (q (q (q (q (w 0x1432579c51b03ed 0xd2444c5cf1112 0x85e05782170766 0xece014848301f1) (w 0x1a2a241c20d03ed 0x1bc3b1468b8a42 0x6841b14af580ea 0x2be60f6825a95ef)) (q (w 0x2bee19180cb063d 0x2a6257ec00b01f1 0x23063c488c100ee 0x53c0a8824300a9) (w 0xa942ea85a48487 0x1ae615e86390d72 0x2a661c5807507f1 0x159257fc41f07e5))) (q (q (w 0x840e04b018a9a 0x9fc4a24b03818e 0x18cc1274b05839e 0x279e07789e68c67) (w 0x8f4583c2c7068d 0x239e47383509613 0xf6a585c0c70381 0xf6e25a84b308ca)) (q (w 0x1db2490c0ef1241 0x6f41304b0d844a 0xbb44734b0f837e 0xc9419b82b491cf) (w 0xf842ad4b118646 0x152c49585429627 0x2c5607781689257 0xfec1fb83a307b5)))) (q (q (q (w 0x2c66093816a962f 0x27d258dc3c10a95 0x2c7612582db0436 0x92a542c2711509) (w 0xa3c3574b1f8c56 0x192431e82d48d5f 0x2c8e122855a9643 0x2c9609180c902dd)) (q (w 0x2c9e07880ed117d 0x12ca57ec00515f9 0x29f653e845108ca 0x207a228c46508a1) (w 0xe9c1c94b2983c6 0x2cb6088816a9657 0xf5e2a283d70a95 0x2cbe02f80690db5))) (q (q (w 0x2cbc3a4805b0dd1 0x2cc61c083ec965f 0x136a594cb290f5d 0x2cce2058aeb95d6) (w 0x1ef259ac381125d 0x60c3724b378f32 0x12ca59cc7dd0e8a 0x135a59dc3bf098a)) (q (w 0x37c49d4b3d8982 0x2d062ab8544967f 0xfaa5a1c0eb1445 0x9c43ec4b458816) (w 0x15145918322968f 0x10042594b2387ae 0x1f6403487449693 0x2d3624886fc9697))))) (q (q (q (q (w 0x1f9a5a7c5f10c4d 0x1a025a8c6f5050e 0x2d4e418800d0012 0x2d56140827b0011) (w 0x2d5e140827b16a5 0x2d66140827b0d79 0x1f2c00680090ecd 0x2d6e041816c8ecf)) (q (w 0x240df81bd04b5 0x11454a4b5d801a 0x1d9a54ac25d04b6 0x4941914767801e) (w 0x2d8657d8a9496bf 0xc8a5aec00f16b9 0x3432f4b6196c2 0x1d4400787510012))) (q (q (w 0x34007876a96c7 0x1daa5b2c7e10012 0x17325b3c07d0106 0x123c3ed487990f2) (w 0x484092876a96d3 0x2db606784b496d7 0x2dbe3f183810fb5 0xc7a5b8c5b50b6e)) (q (w 0x82412d4b738592 0x26e41914b75841e 0xb145b94b77843e 0x103420a880496e7) (w 0x75c2ab894496f3 0x2df6214857896f7 0x2dfe0ca841510f5 0x7da5c0c92507d5)))) (q (q (q (w 0x97412d80830412 0x2e160878b149707 0x133c27483df02a9 0x2c560908b14970f) (w 0x2e26079808302dd 0x2e2e18083030011 0x5ba5c6c2b50641 0x2e465858b8f811e)) (q (w 0x201a5c6c9611719 0x167437a49c99392 0x11c1914b938df2 0xc825cac12502d6) (w 0x15a581c16b1606 0x2e5e05280ad07be 0x1b82581cb951605 0xcdc1af4b95830e))) (q (q (w 0x5441f180549733 0x89c2a543e3829a 0xcdc5ba8b5c9737 0xc0c1b14b9d8672) (w 0x2a7e0f58a9e973f 0x10ae215843106f5 0x2e86010802704bd 0x12ca5d1c2211681)) (q (w 0x1bf25d2c3c7023a 0xddc21c4ba78936 0x1bc03a865e9753 0x2eb620584d89757) (w 0x1bf25d7c5210ac5 0x1bf25d8c74105da 0x10a42724bb3832e 0x2ede21381b0976b))))))))) (q (q (q (q (q (q (q (q (w 0xdea5dcc28b035d 0x108c5db4bbb8866 0x2ef608f84b0976f 0x2efe38e818b0df9) (w 0x1d6a5e0c8cd049d 0x125436e4bc38baa 0x1554296837a8dbb 0x2f1e1e083f6978b)) (q (w 0xfd25e1cbc30e85 0xfd60a2805707b2 0x2b6405480ad0086 0x2f2610581eb00f6) (w 0x8c05483f50159 0x82c5e481f9000a 0x15c1ec83f687eb 0x2a40568043028a))) (q (q (w 0xac0fc807b04ba 0x1c12021c20b07ea 0x14e20a2c7d3092a 0x125435541f9875a) (w 0x123c44d43ad8dfe 0x1c64248882487b3 0x224440643f587b2 0x224617f83628a73)) (q (w 0x226e1fa85391031 0x2f2638b84911045 0x16cc2df8b690fd1 0xa541478b6296d3) (w 0x2f362da87569797 0x97a5e7c0e50df9 0x219a5e8c211041a 0xaa4190486782e6)))) (q (q (q (w 0xc8c1128b0a97a7 0x12dc2584bd58642 0x1b6c0cc874c97af 0xa4c54948a99152) (w 0x131c44a4bd9851a 0x2f764f684ea97b7 0x1eb25efc0690f55 0x102c26d4aa5954a)) (q (w 0x26b627e89ac97c3 0x13ca4d7c4fd135d 0x11b42d444f389fa 0x2c9e07a8b268b53) (w 0x2bca454c8a91671 0xf6429c4af38056 0x14e603c8baa87b3 0x1ae235ec00f0d79))) (q (q (w 0x14045e246b98b06 0x29fe2488a7e9673 0x148a5bdc1cf16f5 0x1c07d452389ee) (w 0x75c58240f781ee 0x2c160058b0c81f7 0x2962545c1a71515 0x17c1f64a59832e)) (q (w 0x264a586c381081a 0x1ce25d5c5190b26 0x1d9a5e2c82702f2 0x1c09747678f96) (w 0x37c38247cb800a 0x43c1f14be38f4a 0x34e005834101a6 0x1be21f1c3c1162d))))) (q (q (q (q (w 0x1ca25f2c80b081a 0x14325f3c6d9081a 0x77412f450d8702 0x2fae2ea881a97d3) (w 0x2fb627f85010ae5 0x2fbe4058381107d 0x2fc60e885bd03e9 0x25160f881e91289)) (q (w 0x1c9a5f9c10f0ef5 0x12c54a4bf58316 0x20fc290884a97ef 0x2fee0ce8aee97f3) (w 0x2ff607680f1161d 0x2ffe376840f0ffd 0x197a456c0771159 0x1bf2600c0870102))) (q (q (w 0xf5c2ad4c03832a 0x14844234c058a8a 0x3c5874c079076 0xa045aa800d1813) (w 0x23cc2e24c0b84f6 0x3400786aa8b8b 0x25e2606c8330012 0x2c021e2c005078a)) (q (w 0x167440d4b019296 0x89c5b04c0f902e 0x304e110825a9823 0x2d721f2c3e500ad) (w 0xc8260ac339066e 0x125437e4c17818a 0x20c42ce88369833 0x16745a94c1b9066)))) (q (q (q (w 0x3400786ab11aa 0x70a60dcc1b0012 0x13f4004800d001e 0x307e10d831e983b) (w 0x201a610c2a70d79 0xfea611c6f5081e 0x1eb244bc087112e 0x2db4190488b9116)) (q (w 0x4142f94b6d8256 0x47c2594107820e 0xc8c19f8c20984b 0x1cc1304c27864a) (w 0x301412085449853 0x2f5e21f8bd69857 0x1d6c2dc85d30ead 0x30be2118578985b))) (q (q (w 0x2efa618c28115f1 0x16dc3a54c338676 0xfc40464c35891e 0x2a5261bc54b1342) (w 0xe043a44c398256 0x112c600874b1877 0x14ec2878c3913ca 0xd8c04f8c3709da)) (q (w 0x9745ba81dd03d6 0xc1c39f88a5122e 0xa542da87530ae6 0x1cfe19c833716c6) (w 0x1d62600c5930649 0x26b402880530a46 0xe043a484270db6 0x4e409d82c308c2)))))) (q (q (q (q (q (w 0x142c2878c010206 0x1cec3a384ed0a7a 0x2f209cc5b50ea6 0xc641ed40bd8702) (w 0x1d2420f83c10a96 0x1d642d08c35017a 0x16dc3a581390b5a 0x16d43a9873f03c6)) (q (w 0x15342f485d30eae 0x1cec3a387510ae6 0xa546168741064e 0x183419c833716c6) (w 0x216447989250d1e 0x136434286d10d06 0x1d342608c3307fa 0x4e619d871d0eb6))) (q (q (w 0xf041ed83190a8d 0x17242d080bd0e92 0x1d5c2db874b091e 0x15a43ac87530ba6) (w 0x147c29a85330a5e 0x2494479886f0272 0xff426c86830d0e 0x2d8c39d87470ea2)) (q (w 0x1d6c2608339066e 0x1d34619833b0e3a 0xb0e1e0843c8273 0x1a1c437898b0b9d) (w 0x16dc3a5848f09ae 0x14cc3ac85d30eae 0x1d0409c85790a3e 0x1c743ad84c1185a)))) (q (q (q (w 0xcdc5b182950676 0x4e63a68c330672 0x1d2c1c08b4d0075 0x1d1c2e987570b6e) (w 0x16b43ab45238e76 0xb9c1d4453d8ba6 0xb0c50a82930086 0x105443786db0b9e)) (q (w 0x135c345868707fa 0x1d5c2db874b091e 0x14f43ac85d30a42 0x2d8c61985230e92) (w 0x1d342608339066e 0x1d5419d871d0eb6 0x10e3a98c2d0272 0x10c09cc5d31799))) (q (q (w 0x89c61840438eb6 0x16a427085d08753 0x1254072897c8a47 0x2dd460e453d85ea) (w 0x23741a5456996e6 0x3400786fe8b53 0x183638880090e22 0x1a2e0078009037d)) (q (w 0x3c00680090edd 0x7ac12d473f9002 0x200c0f187aa8ea3 0x197632e852892fb) (w 0x201a4c5cbed16b9 0x175c3dc4b4d80be 0x3ac06f870c96eb 0x1a760f1869c979b))))) (q (q (q (q (w 0x3400780090ee9 0x63c0c586d69803 0x5440208054831f 0x2f34552404182aa) (w 0x5ec0bf86ec82a3 0x460068010954b 0x19ca600c81d1801 0x20ac006800f0012)) (q (w 0x2d4e0078b529057 0xfaa619c1e31285 0x20f2466c24d119a 0x15e261ac7bb03c6) (w 0x1a44424c37884e 0x1a41f74885975a 0x30fe07582d8987b 0x142a620c1a106c1))) (q (q (w 0x310e2e5857f8afe 0xd3a622c02102d1 0x5f43874c4784e2 0xbb40be834c9893) (w 0x313603489429897 0x208a627c5d5104d 0x24ea628c8270ba6 0x1aea629c26f00b6)) (q (w 0x21343f2463b8c76 0x5f43a946bb93aa 0xa1c1b0484d8e26 0x2b0603b8ac093ab) (w 0x57262ac28d06c1 0x6940b54c5780b6 0x316e02d874a98b3 0x1e0a3aec5a30eb9)))) (q (q (q (w 0x2c0c0b447838662 0x31763a581131607 0x198262fc0390439 0x93a25cc4bd0972) (w 0x2b8262fc24b18be 0x5443a54c6180ee 0x319608b88be98c7 0x158a352c11f0d49)) (q (w 0x1c322b1c5cb0bca 0x1645e345e582fa 0x1886115862098cf 0x154a4b2c9651019) (w 0x8a412e455387a2 0x24fe036893e98d3 0x332635c08104b9 0xedc5a24c6d8782))) (q (q (w 0x31be0888a00968b 0x2c0a638c3c114b9 0x31ce19d8113033a 0x113c2cc85410969) (w 0x29d61e08a7498eb 0x187a63bcb170ff9 0x10aa63cc28504fe 0x31ee27584e7099a)) (q (w 0x1c324cdc4ed1335 0x6243864c7d8326 0xb6a640c72b18ff 0x105c38f4c8383ba) (w 0x32161808bfa8e3f 0x15e2643c5ad1205 0x26cc6254c898746 0x1bac0ca870c9367))))))) (q (q (q (q (q (q (w 0x322e01184829897 0x3236307831102b5 0x56c308830911f1 0x323e235815491f3) (w 0x14a243dc40b10f5 0xe66285850f0732 0x15dc4a483e106f5 0x14a614c8c3687c3)) (q (w 0x25264d0804b162d 0xd7a1ccc1db0731 0x1641274c918602 0x32564a889589927) (w 0x27ba64bc9ef09d5 0x133e27484eb099e 0x1baa5f5cbeb0f89 0x10d42744c999882))) (q (q (w 0x6b45764c9b8346 0xf8623383e095db 0x32763ed896f0f59 0x152a64fc89f0499) (w 0x9042a349499292 0x15642654ca1846e 0x2eea265c5770af2 0xa4430f442d885a)) (q (w 0x251412d4559852e 0x2eee2eb8974928b 0x27ea42ac26310a9 0x14d41bd49fb898e) (w 0x32964f784e69947 0x1f6a653c5e50e95 0x174c40b4c7d98fa 0x32ae0248ca09953)))) (q (q (q (w 0x1e9a369c6d30549 0x9bc4d14cad951a 0x123c20688089347 0xd1a657c4d709b2) (w 0x32c619083250472 0xe00186090219 0x57c304c89f04a1 0xd941b4847a913f)) (q (w 0x6e405f86d29967 0x3ac47b88d08373 0x32de04080aa996b 0x264265cc3350e51) (w 0x89c61449918702 0x12342028a329853 0x21c130437f86fe 0x18442fb8c82891b))) (q (q (w 0x135c24786f69907 0x2f9c26a4caf995e 0x2f9426a4cbb8e6e 0x32bc65d84c11096) (w 0x1ba420586f2995f 0x174c3404cbb96f2 0x32fe2e987b8997b 0x1b5a660c4910e0d)) (q (w 0x15e2661c6e105da 0x33162138533052e 0x331e10f827d04b9 0x1c0a5efcbdf0e81) (w 0x1c1a49ec983127a 0x2f3a4c1c98313ae 0x2d024ebc47102a2 0x174c38d4bcf8446))))) (q (q (q (q (w 0x332e2e987169993 0x384666c06902bd 0x3346665871a999f 0x1a2a669c5d30f0d) (w 0xa5c35e468b801a 0x20c45a942918522 0x9bc02f897696a7 0x1bdc17786e099ab)) (q (w 0x26f64de861299af 0x2d2a3afc2710ebd 0x19a45d64cd984e2 0xcd442246698816) (w 0x231444e47338e66 0x217c4584cdb975a 0x2f045984cdd84a2 0x30427a4bc183c6))) (q (q (w 0x2d3e5a7821c99bf 0x289a670c8e5187d 0x3192671c5e30bba 0x2274399411b8236) (w 0x3c0084733869a 0x130439a40118012 0x21142ea87ce98cb 0x259e4b382da99cb)) (q (w 0x2f2673cb0d1079 0x1432674c92511e6 0xe04287450d83c6 0x20242478ace99d7) (w 0x15840a74acf900e 0x33be19e861e99db 0x33c63d582ef1011 0x34004800f0d25)))) (q (q (q (w 0x33a422b847499e7 0xec2b386ad11e6 0xe04247840b0a42 0x115e03185f08077) (w 0x1efa67ac1790e4d 0x8dc3454cf78baa 0x1f4c2ea884a99f3 0x33f65e2875a99f7)) (q (w 0x33fe3e180690e85 0x1d9e3b385d50f0d 0x175c680c5d51091 0x34162e987d09a07) (w 0x2d3a683cd030faa 0x2e601e80b901d2 0x202a5a7c5fd0499 0x313c3e34d098baa))) (q (q (w 0x342e1e381c8989f 0x1c1a62ac33918a9 0x2eca686c18502fe 0x5e437d4bb3830a) (w 0x6c20bccbbf02fe 0x2efe1af835d0532 0x2022687c3811071 0x3102688c70b0936)) (q (w 0x6845284d13851a 0x46377801094a3 0x63c37d81950db1 0x18340c58cf2831f) (w 0x345629087e28ddf 0x345e38d849b1095 0x346638d8ccf0eb5 0x346e40585d50f85)))))) (q (q (q (q (q (w 0x1c9268ec4c10e6d 0x13044054d1f8baa 0x175437147298e52 0x1c6c248881a9a43) (w 0x347668e884a9a47 0x1d2a5a7c21b169d 0x2d4a62bc6eb18ae 0x69c5cf4d258ba6)) (q (w 0x34644054d278526 0x102c4344d199036 0x134c26b84d91a22 0x300e0c18c0290d3) (w 0x300c36d817f0dad 0x232617f88c89807 0x1cba694c1130645 0x1bbe377860d0316))) (q (q (w 0x1ba44028b7f1005 0x20625bfc70b1012 0x1faa673c6f719ce 0x11bc06a4d2b99ee) (w 0xd6a237c14d02a6 0x234a1adc1a7051a 0x17541e084b314ba 0x340c68248d39a3e)) (q (w 0x3845444d058b72 0x1a0c479868f0c2e 0x16f45f74a8989b6 0x202c034892f1a3f) (w 0x11446a4d2d82fe 0x2f1c06684b314ba 0x5fc54483fd0782 0x40c02c8b169a5f)))) (q (q (q (w 0x185c50f815f0782 0x34bc25b84d70d1e 0x1d6c0bf80e11a5a 0x2aca41bcd05106e) (w 0x124441b4a1f834e 0x2c5e0348b34906f 0x16f42e988071076 0x3416248817f1a5a)) (q (w 0xbf419b8ad3177d 0x14042ab8c210d16 0x26bc1e085430a96 0x16e441b8d0509a6) (w 0x2b4e4d7884e906f 0x16e42388d05106e 0x12d42cb8400906f 0x234c6974bbf8966))) (q (q (w 0x51c0988a8907fa 0xa541b1835d068a 0x73c0e8849102fe 0x20dc2dc8d0505fe) (w 0x26bc2388d05109e 0x14d416148d38b72 0x2edc0d88ab91513 0x16f41b1835d0676)) (q (w 0x134c56982ff052a 0x20dc2dc8d0508e2 0xd0c1ad41b191a6 0x20de692878686b7) (w 0x234e403840d0de9 0x2102569cca91035 0x33fa682c8450ba6 0x2cca684c0691a12))))) (q (q (q (q (w 0x174c4054d2580d2 0x1982697c8071a5b 0x104e2088413092e 0x211a698c5b91a0d) (w 0x20da699c84b0ba6 0x102c6824d35854e 0x174c40d4d2f9a5e 0x16fc69cc9751a6f)) (q (w 0x2e020d8c1b105a2 0x152a5c0c683081a 0x6c46164d3b8456 0x4e609c875a8363) (w 0x1c14616c5d50e35 0x34fe35685669a7b 0x332a6a0c2730d69 0x6c60d8871b0b72))) (q (q (w 0x332e565845113ed 0x9326a1c1bf0a95 0x1cbc67948b39166 0x12cc4bf84b48e5f) (w 0x25fa679c3c112ff 0x35161e0854b0632 0xddc1df84010d29 0x2f942608be69a8f)) (q (w 0x8b64d5822c97cf 0x2fe437c8d411089 0x1ac58c49ab908a 0x35060788a969633) (w 0x352634085d311a9 0x20da496c3431259 0x2d3437a4d4b851a 0x91e12383e4969b)))) (q (q (q (w 0x275a1f2c2490d75 0x66c63746bb85a2 0x19f61bc867c93af 0x34a60bc0c7182d) (w 0x2c66540d383aa 0x13e627c855298df 0x132a2a9c18118a5 0x67451f44cb83ae)) (q (w 0x281e0d28a0698a7 0x341a069c19d01a5 0x2fb41f04c6f98de 0x21460c8885087c3) (w 0x3522665c4931a8d 0x3c42dc8d4798de 0x1ca26a6c1b101da 0xedc1e08be715d6))) (q (q (w 0x34d26a7c4b70966 0x1abc1ae8321052a 0x339e67388089aa3 0xfaa567cacf1015) (w 0x2b3c6074d53881a 0x339c2e48b931aa6 0xc5428f854b076e 0x8c00482e50432)) (q (w 0x35145f6808f003a 0x26846a88357066e 0x16f44c98ccb0d5e 0x1a1c4378683124a) (w 0x5bc02c8d4f09ae 0x6740d081291a9a 0x16e42d9889b02e2 0x6c426982491a62)))))))) (q (q (q (q (q (q (q (w 0x136c5f384d68433 0x1abe0248a7c8b93 0x151418f85010d79 0xdcc5d44947928e) (w 0x34c416f8320959f 0x34c4094821906aa 0x20da10cc5bf0362 0xd7c1b18337052a)) (q (w 0x1bbc59e42df9552 0x6fc18e4b938e5e 0x11bc01082dd007e 0xcec5f9816b02d2) (w 0x1b1c4618b930226 0x303460d889b0b9a 0xb9c17f82fd0f0e 0x6c42dc85b305be))) (q (q (w 0x34c410c8aa909a6 0xb7407a8ac885bb 0x3d669881b10432 0x86607880ed037d) (w 0x201440189c91101 0xd74131824c85bb 0xb9434786c30bfa 0x5c404280230b92)) (q (w 0x16cc44d81a1033a 0x8640b780590436 0x16f44c98b230456 0x3d412484d30b72) (w 0x23a16fc1b11a62 0x8640b782df109e 0x16e44c98b230456 0x3d42de82491a62)))) (q (q (q (w 0x34c409481b10342 0x17e469a40f58362 0xd5417f81290642 0x6c469885b901ea) (w 0xb7e0e0832481eb 0x1dec01086af0432 0xc76094816b02d2 0x16e40d88d3101ea)) (q (w 0x8ec34540f58b7e 0x8ee14988908363 0x3142237c00b0d5d 0x17262dc80f5034a) (w 0x159e2b386651661 0x209a357c0f518a1 0x2cbc49746c38ba6 0x213c3ad871b17de))) (q (q (w 0x213c40346c78ba6 0x20ec02d892f0702 0x1b1c3ab86f50e2e 0xb442de89af1a72) (w 0x224624a8cd08d8f 0x1b1e69986c715a6 0x28524e4c4231429 0x27245f74b9386fa)) (q (w 0x1c6c02d892f06fa 0x174c2de875b0df2 0x27244034ba98d8e 0xdf42de883b0702) (w 0x1bd438b805b125e 0x22443638ba90eae 0x6b4699889195a6 0x17262e481710d5e))))) (q (q (q (q (w 0x1722357c11f1475 0x30ec3a945c98b72 0x1f341c087c29393 0x2f9e2eb87429753) (w 0x172261dc3811011 0x339e18e85c98b66 0x34d627588990949 0x1f1221dca050876)) (q (w 0x339c6834d39828a 0x351619b883699cf 0xb92689c3391a25 0x10a25f8c2c717e2) (w 0x323c2734d4d8986 0x5ec36c44cd899a 0x28f651e86fc991f 0x353e3ad81730e71))) (q (q (w 0x35463638a3d0ba6 0xa7c11b8a0b023e 0x9241af836105fe 0x354211bcce70b92) (w 0x8de67382370676 0xd7c1b082fd1a95 0xce46a2429f8476 0x30326a2c23b053e)) (q (w 0x8da6a5c339066e 0x1b1a11bc5c91a8a 0x1d5c38b86f502f6 0xce419b8b528d8f) (w 0x1b1c11d829f1a8b 0x8de67385c9046e 0x341a11dc33b1535 0xbf441b4237846e)))) (q (q (q (w 0x5cc14c8890853f 0x1cbc5e58c0d0c1a 0xd7c1b1833b066e 0x31444648aa9053e) (w 0x3d42e48ce7046e 0x28f40b98c8e81eb 0x16cc07a8d06846f 0xbf665987ee81eb)) (q (w 0xd627589d30069 0x3d22e4c2451809 0xa0401840f58b72 0x341a448c0f50d8f) (w 0xc40f4825b044e 0x2a6e0f4891693a7 0x224644880f513a5 0x251a4e9c2ad0381))) (q (q (w 0x123c3e34947844e 0x251c68347c58f8a 0x251e4c9835d04f6 0x251c1ac8c111a0d) (w 0x16f407a80311122 0xce41138c049123 0x16f44c98d07128f 0x2f2e44880f50062)) (q (w 0xc45f68a9b1829 0x22441ab8bcb01ea 0x33434048919a0e 0xa0414f835e9797) (w 0xa7e4c9894704f6 0xd8c19c82ff106d 0xc414f89f906c2 0x341c07a88910b7a)))))) (q (q (q (q (q (w 0x1cc40b98752853f 0xa244fc898a85ff 0x2512464c8c90062 0xd8401882450472) (w 0xa7c46481d7051e 0x206a07ac0f51122 0x3d214fc827091e 0xd0c48040f58b72)) (q (w 0x23262e988449123 0x1cb2480c5d31095 0x4a44e3494582e6 0x3d62df80f4928f) (w 0x1cd24c5c05b1165 0x1c62647c71702e6 0x61c36d4cb382e6 0x8de11b8a3d0e3a))) (q (q (w 0x1834397817316c5 0x3002306c237051a 0x1cbe30f8c0d091e 0x28f642385d70fa5) (w 0x1f4a600c40b1465 0x1b46344ce78f8a 0x35460df8c0498d3 0x1bfc6aac2fb10e1)) (q (w 0x355e339876b0d22 0xbec37f4d5998de 0x2ecc3a24d5b8ed6 0x31bc65e4d0d9a1a) (w 0x226c6ac8030997b 0x1b926acc0f509a6 0xc746864d5d832a 0x3d46ac831d82e2)))) (q (q (q (w 0x20ec01d88169ab3 0x174c3be87f7100e 0x26ac1f2884f1a0a 0x276201dc0311326) (w 0x66c0fa832103a2 0x3b4090877b05ca 0x22143ab41f5855a 0x21bc68c82dd0ba6)) (q (w 0x135c34786870c2e 0x35c06489b7096e 0x22164c9884f1a0a 0x26ae1258cd904a1) (w 0x21bc4618be105b9 0x7744d5862d0c62 0xc9410d888505ca 0x7d4682812b109e))) (q (q (w 0xab44c980f50076 0x134c44d8d590062 0x3434090877a8077 0x3d46ac803b02e2) (w 0x227468a85ce8077 0x1a3c343865310de 0x213c697831d09b6 0xec17380311a0a)) (q (w 0x134c44d80f51a0e 0x65c37f403b9326 0xab4095894c83eb 0xee683803b1a8e) (w 0xea16ec19b0ef5 0x33201dc5bf0b72 0x29f218ec3c10802 0x25da442ca4d078e))))) (q (q (q (q (w 0xc844bbc21b064e 0xab40df49ab864a 0x151a4ecc3230642 0x2c4424b019602) (w 0x2c7e58f834e910b 0x12cc21f84b70cf1 0x1bc36f4679896a 0x34566ae870699b3)) (q (w 0x24aa697c1711402 0x62c3834d478782 0x1d126acc1110e4e 0x8a45204cf599ea) (w 0x357615683249483 0x6fc1924d5f844e 0x61438e4d618382 0x1daa67accf50322))) (q (q (w 0x65c37d41f583ea 0x35666ac81110322 0xe42457c07d115d 0x221467d4d638746) (w 0x35961e08978910b 0x1a642f98abb0a9d 0x20240318381175a 0x194449288c31aca)) (q (w 0xd3c02c81e50c92 0x1e8413889ab163e 0x206441e87f90f02 0xc9410d86ab0162) (w 0x276415683271abe 0x3d43f488850d56 0x1a62031c03b1086 0xf044048bad124e)))) (q (q (q (w 0x12c425a84b7076e 0x1aac0318a3d089e 0x20f44218819110a 0x1aaa031c5bf0076) (w 0x1aaa058c121024a 0xec09581e5825a 0x16e451e406380c6 0x1aaa031c03b00c6)) (q (w 0x1bdc3ac8bf313ae 0x6440cc81850e6e 0xec3f4806302e2 0xe04403403b81ea) (w 0x153e4b08bf080c7 0xb7e6af822705bd 0x1c5a031c0631075 0x7a412d45f394b2))) (q (q (w 0x155c07d41e9850a 0x6ce0a381b281f7 0xb9234ccb6f0fb1 0xdec55a8a55041e) (w 0x8e429f883703a6 0x32422483250a9e 0x2b2c4ec8d61055a 0x124c68384b10966)) (q (w 0x174c2f947a19326 0x86423c8d190d32 0x5241a345f381ae 0xc9411c80d10a9e) (w 0x32a468c40d1855a 0x1a0c30b88f30be6 0x226c10c84d70d1e 0xc9c156832501a2))))))) (q (q (q (q (q (q (w 0x27642df8d610782 0xc468389f7096a 0x134c01d87a1096e 0x174c03140d181ea) (w 0x11d41be8aff17de 0x16fc569848f10ee 0x150c268850114ce 0x34421f84a708ca)) (q (w 0x124c26987a1096e 0xb7a031c9930076 0x264c68380631482 0x34643583f280c7) (w 0x5265f785d51751 0x1c9a031c5b900c5 0x35221f9c7eb0982 0x264c03189990256))) (q (q (w 0x34245e140639a0e 0x18e2dc806288cb 0x6660cc81970dad 0x7d40b88d2f1402) (w 0x33620fac1710ef6 0x64434945f3884e 0x7d46ac876b022a 0x18c68681711246)) (q (w 0xf6c50a406381ea 0xb2417241f58782 0x21de1c689928f43 0xd2a442c17d0e15) (w 0x194c35686bf0ac6 0x29f21a5c6a110b2 0x15c22b1c00b025a 0xc9227fc4ff0a02)))) (q (q (q (w 0xe9c1c842e385c6 0xf0c4dd84b28ae3 0x227413888dc924f 0x1b7e03f86de91bb) (w 0x9424ddc44d136d 0x11f42034a018bfa 0xeec4f6447d93da 0x28f61e185628777)) (q (w 0x27b252ac279155d 0xeec46d89eb0aaa 0x318a1ddc9cb093e 0x4a458146bb8d76) (w 0x272e0798a9691b7 0x3542533c10f0599 0x15a53ec1c30396 0x8241b1423f847e))) (q (q (w 0x2ad60d284e6952f 0xd8255dc22515b1 0x5aa5d4c363192a 0x2140b74bf19342) (w 0x32561ee854298c7 0x4ec028805311ad 0x14e4c187a680a3 0x1e9a09dc5d50f79)) (q (w 0x1d145a587e31866 0x260e06f871a91af 0x1b660c081770db1 0x1d32654c05d0df1) (w 0x2a96601870f154a 0x1c6a601c3411921 0x5cc3a24c9182fe 0x1bea66cc7270e0e))))) (q (q (q (q (w 0xa4c0574d0982fa 0x2e065c084d89a33 0x1bb2697c40d00be 0x6660cc870f0326) (w 0x2e7a376c1970ee9 0x233c53b4d49852a 0x5f436b4d51881a 0x358621884ea9ab3)) (q (w 0x2e7a684c1771a11 0x5dc3a64d658502 0x33d667a87dd0e5a 0x34343ee8c490e99) (w 0x3436475815a9893 0x34560cc8d150fb9 0x1d4a6b0c1ad1ac1 0x323439e4d678cee))) (q (q (w 0x323649e83508e7b 0x1c726b4c293173d 0x336468486fd0312 0x32e665c880a99b3) (w 0x342639c81770fd5 0x21d420782731a7d 0x35ae0f1891e9a7f 0x35b637881e30dc1)) (q (w 0x1bfa6b7c93d0b51 0x2b145424d7193ae 0x20143d5870b032e 0x3332562c7ff0fb2) (w 0xc9c5b04d7381be 0x1eda6bac34d04c6 0x1c126bbc83903c6 0x23ac6664d7982fe)))) (q (q (q (w 0x10c40d184ea91d7 0x35f606f88ea9af7 0x63638e818d0db5 0x1ffa6bacd7506a1) (w 0xbd44754b7f96fe 0x1b640c64d7f81be 0x24b46018b52831b 0x97401846d99a92)) (q (w 0x54435d8740925b 0x259e0f189668d77 0x11ea601c069125d 0x741da4d4991de) (w 0xe1c33f4d81804a 0x1a6e34d850c870f 0x7da6c1c1e311d5 0x78c6264d858046))) (q (q (w 0x96c645825c9b0f 0x1eb461988129917 0x316c3754c338e96 0x362602e815e98b7) (w 0x362e02e82791171 0x363624b84990cc1 0x5b407980ef0d01 0x136a6c7c19d165a)) (q (w 0x216c0ae4d91918a 0x36561f084ea9b27 0x1ab426c83d10ac9 0x25a208c4110d06) (w 0x47c6134097882a 0x327e64f815e984f 0x65c38b4d9780b6 0x117c05985ea9b33)))))) (q (q (q (q (q (w 0x17ae6c8895288bf 0x366e089819b02d1 0x56a2f3c5e71091 0x2ce06c80ff0166) (w 0x366038806b0d01 0x2d4a6cec5af1075 0xd0c1a081411382 0x5c406c8a3e8283)) (q (w 0x270638b81950dea 0x367e0a680991881 0x367c6d0c33b1a0d 0x270406180c502d6) (w 0x5c438b81950dea 0x1c5a061cd990fce 0x30e06187350316 0x30c3ab817f0e2d))) (q (q (w 0x43c06c816c8187 0x1d5c37a873502d2 0x1c5c0bf81950316 0x29ba061c1710186) (w 0x29a4e0c4e71ac2 0x5520a1c4df0286 0x50a050c4e90142 0xd820a1ca6f0762)) (q (w 0x13a4215846b0142 0x5c406188231382 0x84c5a940a19062 0x50c05083410282) (w 0x5c406188231382 0x2a2c68340a19062 0x30c411817109d2 0x3d44a880a1098e)))) (q (q (q (w 0x28640b889c113de 0x28641880c31046 0x506057814b06c1 0x5c40a1c4c709d1) (w 0x13320aac0c31046 0x554215809b1b42 0x30c41188310142 0x2ef468340a182e2)) (q (w 0x158426fc463099b 0x208c0b889c10856 0x2d4a6ccc8310186 0xec40a0829315de) (w 0xd6c6cc8d3509d2 0x27044f689ef0142 0x208c0b888311432 0xd0460540a18186))) (q (q (w 0x11ac07c80411742 0x281c45b8b2d17fa 0x15840448417083a 0x35945a940419122) (w 0x10ea0a0c891190a 0x1a02020c3ab0082 0x1f404183df14ce 0x1046c789ed093a)) (q (w 0x30c41181710282 0x28437a817b0eae 0x5542b0855d0e2e 0x45416640419062) (w 0x5c44f6849d07be 0x5ec3ab80c31046 0x20c40aa85610e2e 0x90a0a0c0a10dea))))) (q (q (q (q (w 0xd6e2358931022a 0x208c0b88a05094a 0x1c5c0bd87570186 0x5541d588310ac2) (w 0x5060a080a10dea 0x2e1c1a1822d0a8d 0xb34087811301aa 0x12841e983dd07be)) (q (w 0x208c0b88c8513de 0x1c5c0bd87570186 0x10441881550ac2 0x1060a080a10dea) (w 0xabc56a8a0506b5 0x10442086d91062 0x5ec3ab80c31046 0x5c438b80a10dea))) (q (q (w 0x28614a83e08083 0x30c41184c70081 0x30c26388228083 0x208c0b8804109ce) (w 0x130c27340418186 0x61c37a842b02e2 0x208c38b80410e6a 0x341a06ac8310186)) (q (w 0x3542b08463130e 0x30c41188310856 0x61c37a8c8f0eae 0x35638b80410e6a) (w 0x2c0c02b8d191a89 0x4a458c84c50762 0x20c46838d1313be 0x1c5c39a81870dea)))) (q (q (q (w 0x13ac0208c8f0eae 0x5c4061882309d2 0x494523404181aa 0x5060058bf681ab) (w 0x5562738d7b14dd 0x1c5c0c484c70e69 0x30c41180410fce 0x13a426f842a845b)) (q (w 0x1bd439a8155045a 0x5f40c981890eae 0x208c02087e70e2e 0x10641881710186) (w 0x2aa061c0df12e9 0xd0e018822d844e 0xa921adc40b1b21 0x311a1eec5a50c76))) (q (q (w 0x17643b944a5866a 0x18442fb8c3e89bf 0xeae1d587948b4b 0x12ca2ecc27310ad) (w 0x7bc32d463b8252 0x123404081c08db3 0xab406283248383 0x215e07087068f2b)) (q (w 0x308412d8cab04c1 0x1fa2170c22505c2 0x111c4c3489180c6 0x2ddc055800c916f) (w 0x19941f54931844a 0x27062068b808ccb 0x277e2a285571645 0x281e42b8d4902c1)))))))))) (q (q (q (q (q (q (w 0x291e00680091811 0xaca533cb730d9d 0x1aec0af4ad5818e 0x2cb6130803095df) (w 0x2e0638380e50f4d 0x13a2029c93d00a5 0x333a5c3c1a30856 0x2a8c1f54bf782fa)) (q (w 0x11ec55683ee9547 0x184430988ed118e 0x572556ca8d01d6 0xedc1f74bfd8206) (w 0x13941fe83ea9813 0x321630984b7118e 0x63e0c781990fb9 0x323e06f817d11cd))) (q (q (w 0x196a655c53d0e15 0x33c43ec4d19804a 0x1254070847699e3 0x359613c85649a6b) (w 0xd8a6c7c54d1235 0x89c1448b61173a 0x364640889f0973b 0x20446ccc43113e1)) (q (w 0x321e2dc8c869b3f 0x1a3c3298a2515a6 0x1cac40d819109b2 0xdcc25b8811075e) (w 0x61c3864da18692 0x5c42f28c5c9b47 0x326c05084ea8bcb 0x5cc406874b086a)))) (q (q (q (w 0x187c395870d0316 0x315455989f90676 0x2865f581710532 0x1d2c21a8d951935) (w 0x5c40cb817d101a 0x317638680a10fb6 0xcf405085e50fb5 0x32045f58c5d0ab2)) (q (w 0x236a050c0a10fb6 0x5c45f585e5866e 0x1cac08f896098bb 0x1c3462e874b02e6) (w 0x5c45f5833706be 0x3246cf89b698bb 0x1c402b88bf015e 0x84c62c89c71422))) (q (q (w 0x2e7c0b9874b140a 0xcec395818b101a 0xa4c1b1870d06c2 0x2fac62a8c5d0c3e) (w 0x1c40524c8182e2 0x4940908057117e 0x20343a58a051902 0x1cac386818b02e6)) (q (w 0xd841b1833b0426 0x317430f8293173e 0x2960b88beb18aa 0x31760528c7f0fb5) (w 0x257e0f185d312bd 0xc9c6b78c7f9036 0x22fc60b87ad0f26 0x1c459389ef04e2))))) (q (q (q (q (w 0x28640aa879300b2 0x31845708a111b36 0x28440a81711022 0x1cac05287db17d6) (w 0x2943ed8ca718ba 0x2840898ca68143 0x1cac05287db17d6 0x2943ed896518ba)) (q (w 0x284625880c8143 0x44c6228ae0814b 0x2940bd874b17d6 0x1c340c3872b02e2) (w 0x3d2052c0a10dd6 0x368c39540f58b66 0x1cac694874a82ab 0x1c3467c818702f6))) (q (q (w 0x28437588110602 0xd841af820f17d6 0x3d44fe496582e2 0x25964b28171164f) (w 0x1d2c0b480d301f1 0x1c34395817b0236 0x1bac0b889651b46 0x3d45f580a50142)) (q (w 0x29419d8154814b 0x31f405086eb17d6 0x572050c0a10dd6 0xcfc67740a590da) (w 0x26e04d8cec81a7 0x46e050896f06a1 0x5560e881d50539 0x87c19c827b16c1)))) (q (q (q (w 0xcdc19c861e853b 0x1aec47b886690db 0x259638687ad0e96 0x29da5b0c12b037d) (w 0xa8c4d54c4b8c1e 0x35c1938059136a 0x26ae0b48b0302d6 0x90612282411821)) (q (w 0x317612e8d8504b5 0xd7a630c271191d 0x6845288c7d90da 0x239c06b89129903) (w 0x164653c0a10e1a 0x1e4c3d681e304e2 0x191458e4ced97d6 0x130440d4b1d8bfa))) (q (q (w 0x105458e868f09b2 0x35c0d086eb04e6 0x314c0b7816b0e56 0x31f258ec0a10252) (w 0x2c743ed4c7d8526 0x1eb40f18beb19da 0xa9258ec0590f26 0x18f462f82d5038a)) (q (w 0x9c444e864910ea 0x317e630870c838b 0x1d2c3d681e30fb6 0xd8a630c793163a) (w 0x34dc4b94c7d98fa 0x33be3868ced85ea 0x130459e841309b1 0x41c32188c31036)))))) (q (w 0x1aec6778d0d05b2 0x31f40d3872b0e1a 0x1d2c62d806518c2 0x1dc44078beb163a) (w 0x1eb40f180a10fde 0x4138f26 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(24,1425454),(25,954875282531164297),(26,68009751991583458383241356),(29,9150666050926625734753),(32,16241279009),(33,8265010643666361106462),(40,212523165492193875645485026686786584676457498682802193),(41,136352328237113),(49,9150620989088540336225),(75,673473537104535523494402834440),(77,4624926718781908451817054773846159),(80,14362001441),(82,19647110820264355939172366),(85,96218677321870),(88,9150427321111833264248),(89,708186330525489717430808944659),(92,12462851243135096229352136712359469079),(94,465561775529117575319551556915063255744546),(97,513457638600810519),(102,14765605011),(104,8892357580805170086086),(105,7896057746692873887830),(106,102816283877515),(108,8928940284290255675506),(122,1581239),(123,117659959279767),(125,1117025214175502509),(131,123615100178952994481725446),(141,11806880024777732841520),(156,15503441950),(157,12214296630),(160,96768768565387),(161,123709018079389),(162,1116994968142667834),(164,1035941176475836487),(168,117659958239255),(170,1080969475833340078),(172,299598114081900267279946555406),(188,86871888371745),(198,711654512695713825),(199,1008911880117420065),(204,123154966519841),(216,1067478468093370536),(217,8265136746105329164432),(220,282270278373146871828672757766),(222,91819019944070),(223,94018043199622),(224,62568515887658852229988495),(225,124804368777350),(226,3412419650900346112473413663651322562481487890),(227,14647165183078376472610),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,23757471843),(242,9150427318912206028920),(244,1085468127255675049),(250,1026934527917342874),(251,1035927981128999046),(252,1117024664621293736),(267,8597119583838905966732),(268,824252750724522122),(270,1342104577746755594),(278,102816082632846),(283,86871888756769),(285,106115422830749),(287,918831641232777354),(288,130304678682797),(289,544755278406032920444406988938),(291,130302598029450),(328,8892357563211104788625),(334,106115422871725),(335,1008923972597653593),(338,11289920815357093109778),(343,8892357587952868188320),(345,1089975025887764626),(346,1089971177462849682),(353,1035945575999725768),(358,66498742218955219549765772),(366,6752224489640446550161),(367,6899906538516784431238),(368,564557181948514960797456326795),(369,842273747041992855),(380,11806479223652350337056),(382,188030850195478),(383,8486213928416270622745),(398,131956563632275),(404,11806208973589243494429),(405,11806479192865622130720),(406,7084252354570109820987),(417,102815679758382),(421,888878731603387024313852297264),(429,11843318655411645177888),(439,14794739153262386675778),(447,3579060206902842753046),(449,16926990841650492131713038),(451,1544765462204956694),(460,7302553929377092452842147573727270),(468,1040437629345456297),(469,14564319433),(470,9150242661980829327447),(471,125359158263965),(473,109413622014098),(476,181424519471114),(477,614091105678909126246164725967),(482,1035945575932084363),(490,1026942225639629000),(491,15168282794),(492,123159664599129),(493,1026935627563204762),(494,307044495029234019142147137554),(496,1085489020795486384),(497,125358218363022),(498,1080969473349263407),(505,864776896872423488),(506,136354474958935),(512,131956563747018),(515,15101214925),(520,15200626076826045120544),(521,4340891272128459259032542277976079),(525,1026937277300465809),(526,1026944424327389391),(532,1085492869623087313),(533,1026944424327389329),(534,1085492868750647441),(541,614090803336724210853124243600),(542,8486466158589753508040),(545,1522279351851835410),(549,133605092835482),(552,1089992620221554834),(555,1002755310541277317199544049670),(559,16617236399593237087901235419493253126),(562,927843788423290895),(567,8929188004810353401995),(574,125359426838743),(575,125358755668122),(577,1049465169229701254),(580,132506319446221),(582,932341341542989959),(585,16175087821),(594,96718677764131256539545629),(596,1080988169074720955),(604,123315045737123898500644930),(613,9187564032779745624237),(614,133055672631453),(615,9187505493131415257245),(618,12987052816778589241376),(622,299616551934913576221182001177),(623,307043587818360484003345612858),(631,136355885326525),(633,1859799),(634,4316799350066922192914),(636,37480722217142522764345388),(637,3579064710499651502097),(639,16175112400),(641,1067478470241165512),(644,13209463093723271061574),(646,108202698242195238399959087),(650,8892380109248801398926),(657,616567288136508743590943850657),(658,13208413748962376736809),(659,2271889873848535144671761798807592),(660,1085495067438227601),(661,9187528005075795230806),(667,1117020816129196200),(668,932325396946477086),(670,4464580488031405129753),(679,467997858884264306003884032134),(681,2398328957001978265617),(684,8892294512816187121750),(685,131957301805228),(688,125359158403281),(689,1089988771125354635),(691,279805884750227058823260405774),(692,8375664084311025746090),(696,1049465170840576134),(703,13208395741161340067878),(714,73146911988722182323912850),(722,10588822942266880737311),(724,19647258430254539801411598),(725,136355885252788),(738,849285203524070375709834149968),(740,1080994217864962218),(748,11142342353119804121105),(754,869297544567718047),(755,1089933789302071357),(757,240186966941167111731060932625),(758,14315123789751604543522),(759,2312442300355490579888528234397714),(760,14942159955973048975366),(761,132505043869835),(762,15089887040847405711394),(763,3449143),(764,106115422855322),(765,1932097572630560800),(766,3547439),(767,3350793),(768,3481873),(769,3514641),(770,3547417),(771,3186971),(772,1292558934397468686),(773,3416349),(774,58337312421501896743944225),(775,3383583),(778,3514655),(779,3547423),(780,2271889873848535090615370251567138),(781,132506990485703),(782,3187043),(783,963869287847886934),(784,12617998475),(785,3186987),(788,3350827),(789,2629935),(791,3481903),(793,34155991687194967395319822),(794,3186995),(797,120959836577951),(798,3383607),(799,1400655222267117600),(802,3547447),(803,80273610948675),(809,3547457),(810,3285347),(811,1094500067938238664),(812,3318099),(813,102816082608270),(814,2434166482744992868098160277864488),(815,711649014735487006),(816,15052993570294320398402),(818,1661872248267030542),(820,34155991763780352463994912),(821,3514703),(823,3187027),(825,1035908187906162790),(827,13208413754460270772294),(828,61056435924611024069853206),(830,1085495068646342861),(832,1089951383434608754),(837,1026919682631098536),(838,12322888959833724805194),(840,1080944184179867760),(841,702641815480746012),(842,1089992070465749194),(844,8486466157489234174016),(845,101251374779411120645398575),(846,31435871654542306642878486),(849,15532703509395867631641),(850,120960172122269),(852,11142297321521979711530),(853,1116972981198831736),(855,106115422896285),(856,927808048926761015),(857,9187505493132019638479),(858,34155991763778151360233489),(860,1819518576525467666),(861,117659959279639),(862,1026919683100868776),(864,1896081971361808440),(865,15033327712),(866,1616858794464968760),(867,106114751733806),(869,963870385950048399),(870,34156139261156903793066016),(871,8929070911221921120426),(872,3416445),(873,2312358120432819174024336059219974),(874,1013428677173059743),(876,842273747377438855),(878,4464634531228745654297),(879,114363102126219),(886,67705232969259177191153689),(887,6641602578040792817697),(895,80273610948632),(896,13577348635934461657136),(911,1035951623716331725),(912,14564368591),(916,927827291655610446),(919,74961665921321318558793817),(921,96722920708922994317451296),(926,1072180897788982561040507330582),(927,927840490828922958),(936,792729753094529159),(942,2535600817311252396811032652480546),(943,111225344855148633803726895),(945,819735405792378934),(947,102266662387880),(949,864771402066083904),(950,8929066404872709161106),(951,927821796849270862),(953,14315123807345938333762),(954,1008886590141939808),(956,23879015370781403396653070),(957,824246703410593939),(959,846779546229530781),(961,123617277192009961460531234),(963,98967590600828),(965,34156139337730741036646417),(968,247605539200120032794440384522),(970,842273747041968275),(971,7084346957107501006992),(972,819742553758736438),(973,133604220297363),(974,113813211979918),(976,6973693518111768363158),(994,8265105217604838694970),(997,837756402579759239),(1045,1035926881885814886),(1051,133052987965608),(1062,1035914782559445025),(1063,1090003066387349711),(1064,4612122915974116999197),(1065,113813011112078),(1066,132506721067057),(1067,864738961506164759),(1068,3383655),(1069,2629919),(1070,1445673074652561430),(1071,2548015),(1072,9150621011627119288416),(1073,1117019166458298457),(1074,8486047271590759768153),(1075,10551785325185745502233),(1076,106394622792125094088638496),(1077,1085492868750647503),(1078,7896075762192170156118),(1079,3449209),(1080,299615645461891771489036132384),(1081,1445722008624889912),(1082,3383599),(1083,1089995918286577799),(1084,36574286124867380446691360),(1085,299615645461932311582263738393),(1086,36574286124865180886564896),(1087,12986944725439260139551),(1088,13872496542763753201752),(1089,2892063),(1090,927784408554151967),(1091,3088695),(1092,36573843430029008950460454),(1093,1117010367546597430),(1094,102816283967647),(1095,3481959),(1096,74961887183172657987985472),(1097,14765670607),(1098,1026944424863858842),(1099,932356185352691847),(1100,123709354016928),(1101,136354475982937),(1102,11806425149669892284448),(1103,14206428078128464511811598),(1104,93696068076206599713513494),(1105,819708462119526417),(1106,770202401591640094),(1107,864744459064320017),(1108,1008911880251637793),(1109,1094477525801844870),(1110,1013406134097330321),(1111,7932924206644854997131),(1112,11437526296992653131814),(1113,14508844018487257410519054),(1114,10551974489564368805902),(1115,1094495670025805983),(1116,19647258394216945615552526),(1117,1085491219751624864),(1118,932341340871843994),(1119,963850593868234838),(1120,55011991501149145550733358),(1121,3514721),(1122,2892097),(1123,3481935),(1124,16107069552),(1125,1085491219751575712),(1126,24181431311148993462222862),(1127,1292586425543950368),(1128,10551929453568162258970),(1129,8929151952371149709393),(1130,80273610948732),(1131,38219483530618670629929661365341126678),(1132,1026944424931369167),(1133,103366643679391),(1134,34154552733070276633559054),(1135,932356186829086879),(1136,1932097572362125344),(1137,1445722008624758840),(1138,2629943),(1139,19647073926779507122053142),(1140,2810167),(1141,195611453197918226425913270294),(1142,3449175),(1143,2810143),(1144,26599578080260235488083990),(1145,3383639),(1146,3088727),(1147,1292563883072307222),(1148,151046518514938761147261861910),(1149,1292563332980850710),(1150,103366643761311),(1151,12359863512773765292057),(1152,16643981427),(1153,9150548936445525671993),(1154,9150593984536427307062),(1155,2892119),(1156,9150593972441799458873),(1157,64684652643872754857623598),(1158,932341891634380959),(1159,869297544769192109),(1160,1589797059895279630),(1161,102815008735374),(1162,7084265876919165763648),(1163,102816149790886),(1164,842269348257251467),(1165,129755929600175),(1166,932341340804694166),(1167,19647258394225192422604814),(1168,118208238706835),(1169,100616052662419),(1170,3383631),(1171,120960239394955),(1172,2744607),(1173,1017924578943811722),(1174,96768432914478),(1175,26599578080260235488075790),(1176,68915671611061580860604555),(1177,123709354033359),(1178,85766269542459),(1179,1085485721589465289),(1180,13208413754460270542886),(1181,19647110820264355939139598),(1182,136351656190009),(1183,842269899086766219),(1184,932347939015483531),(1185,14508844000472858901004302),(1186,8264843959342521901081),(1187,1013416031581102230),(1188,1026944973747601547),(1189,3481969),(1190,102816284008602),(1191,13557538989),(1192,136351858475181),(1193,11806208971939372072977),(1194,10335445067),(1195,968387732895285383),(1196,851282596570955932),(1197,12618009843415447429145),(1198,7651246166),(1199,7895769460783800770599),(1200,102816753819802),(1201,102815075917966),(1202,529893348768493690934127730714),(1203,31131869222130632009891854),(1204,2028404384168011861222355525255174),(1205,13872496542762679066649),(1206,1116979576859156510),(1207,963817603619823671),(1208,16711041110),(1209,8053997654),(1210,7651115062),(1211,57128054056024804384047118),(1212,8486466158039661658246),(1213,936862532081139847),(1214,8486430115490425069607),(1215,1008918480274292890),(1216,8486322025257252348046),(1217,68173412163607),(1218,819708462119526429),(1219,120960373448863),(1220,972895731106103367),(1221,14508844018487257410519057),(1222,869298093987979421),(1223,13872496542762075086873),(1224,108202661326189092844003375),(1225,16242229475),(1226,932333094467453063),(1227,968384981230633102),(1228,15167873163),(1229,11409399907),(1230,13893157006),(1231,72846488503903778604712080),(1232,15167774859),(1233,96718529974000387191210001),(1234,1589837195895308344),(1235,1117010361103884343),(1236,7084261359569871495198),(1237,31073949980720471331529373636572340256),(1238,2040035),(1239,1859767),(1240,118211057508499),(1241,160950341060676716899353174038),(1242,19647258430258388293386262),(1243,120960373448851),(1244,103915594293390),(1245,120960708993171),(1246,1292595222710714416),(1247,133605428469962),(1248,29319845682389374684241934),(1249,1085497268072218825),(1250,8560329705973257412745),(1251,1013416029702013078),(1252,8486430102296889712670),(1253,968361891486376071),(1254,133606166577322),(1255,720663361620656174),(1256,14094557338),(1257,842273747645841542),(1258,869298093920878737),(1259,87421711687819),(1260,6936818045460759527558),(1261,3449191),(1262,1040449725315760270),(1263,1017916331734155418),(1264,1085497268072095913),(1265,936862535503962271),(1266,1094477525197996179),(1267,118208171499662),(1268,8855301946026721869968),(1269,74962293209726508034818248),(1270,1026944424662982860),(1271,1121521666642092236),(1272,125359426871496),(1273,13872496542762007986201),(1274,102815746965555),(1275,14094393483),(1276,106115020226720),(1277,123709018054801),(1278,9150454358654328406176),(1279,36574286084320138514137113),(1280,1950084479993561102),(1281,819690869933482013),(1282,1117016417008984224),(1283,475395272247743958994548637710),(1284,1094477526070542490),(1285,869297544030929050),(1286,123709823721632),(1287,1035858154019414040),(1288,1013397337668722827),(1289,12987016787981636993041),(1290,13960339654),(1291,12986944727638752886809),(1292,123708816728209),(1293,26599578134303431016529942),(1294,14094540954),(1295,1085473625686122641),(1296,1013430876196315281),(1297,16926990841650492131688462),(1298,11806479192865420607517),(1299,36574286084320138514333728),(1300,103366643826847),(1301,1022428728394137754),(1302,1022432576684834975),(1303,1085497268139204777),(1304,34155733486843123370377230),(1305,29319698144468883111936022),(1306,7626978365443625745080110658355225),(1307,29319698112917294823981070),(1308,596758433233301074223644999712),(1309,869297544366366874),(1310,1089988771460898955),(1311,87971601817742),(1312,15168037003),(1313,869290946491195534),(1314,136355885252797),(1315,8412526041763293757582),(1316,26599578134303431016497166),(1317,26599578080272879938953242),(1318,1094477526070411403),(1319,12987052816778924392473),(1320,869295894494961809),(1321,29319845686869884500394006),(1322,34155991687204313848086545),(1323,102266796220470),(1324,4464548965583463874585),(1325,869297544366383261),(1326,114363102478471),(1327,117269494144196338226946082),(1328,103366643654795),(1329,869291496448458889),(1330,29319845686895725909377038),(1331,8929070911222122463402),(1332,34155069322960886986653713),(1333,932332544376094859),(1334,1040445877025063113),(1335,1026944424931295389),(1336,1085481872358973600),(1337,3514711),(1338,132506252337287),(1339,10551893412126692425745),(1340,24181431293125797785845777),(1341,115462278439071),(1342,131951194357894),(1343,3579060207452397232153),(1344,11437373169657520209951),(1345,36573843362462369485094944),(1346,96718234826095207838384153),(1347,851283146058317978),(1348,72846377850465332426825897),(1349,66498631687124958158471313),(1350,10551929453568162258958),(1351,102816485294234),(1352,131956563632332),(1353,819754099772031030),(1354,792729753094414482),(1355,869291496448516256),(1356,968388282986668167),(1357,842273747444818089),(1358,1085473624813813926),(1359,792729753027223687),(1360,7626953570371634206016490371997718),(1361,198094285300860488051325018126),(1362,123155906691105),(1363,87971601793047),(1364,1085473625619144864),(1365,14764564507),(1366,544719914337044784998907109390),(1367,34155991687204313848217632),(1368,11806353092076122865689),(1369,1085473625686147217),(1370,1013430876934512799),(1371,2908499),(1372,1085495067505336465),(1373,69520134529876093897367686),(1374,6775144348107096136484854834585618),(1375,103375628089503363965288518),(1376,1085463728873529489),(1377,12323911273100780077126),(1378,4868332964280764831693917704011823),(1379,103366643802266),(1380,102815075917974),(1381,14765482123),(1382,1504313881341321230),(1383,1008923428546789520),(1384,133056008208589),(1385,16242098262),(1386,1089975025887764631),(1387,12618036865563303231567),(1388,8486322025257252274310),(1389,896312544523829383),(1390,1085463728604979342),(1391,1013397337870123150),(1392,1013412731167154318),(1393,936862535235526815),(1394,55012581873554787681091600),(1395,1094478076094881962),(1396,6899902026121131114550),(1397,29319698112943136232964110),(1398,1013430876330533009),(1399,86446092128651529427345422),(1400,7121294492848293650486),(1401,109413622153383),(1402,7637771781922016583734),(1403,869295894964723857),(1404,1040428282691272873),(1405,103366643761299),(1406,117659959222411),(1407,1085481323207401670),(1408,15680642283243920031792),(1409,846779545021571226),(1410,8929066404873044705419),(1411,864795044317855900),(1412,864795044317896860),(1413,98416425255046),(1414,100949106403997718168330257),(1415,788210208669253766),(1416,73147133372170714242826386),(1417,131957301944492),(1418,968376734960574611),(1419,255042247670909137507758366745),(1420,87971601719435),(1421,15168299178),(1423,19647258394225192691089440),(1424,1445686270402904102),(1425,1080988167933608090),(1426,116009148244110),(1427,1116998823077904544),(1428,8486511180284925698087),(1429,1049465171377447046),(1430,93469629595694),(1431,927828394320977935),(1432,12322888959833724805134),(1433,34155733468823776722681870),(1434,255042247670909129261354000398),(1435,100066229706806),(1436,1085497817962438868),(1437,15101173914),(1438,12987070831177165439005),(1439,160949132097932079029763121166),(1440,132506319167658),(1441,26296202859679909463449614),(1442,12323339334091253866510),(1443,7600923311624432263215),(1444,131956563591322),(1445,7600923336362504347663),(1446,8929151952371149299727),(1447,1950152650117210126),(1448,8929021365024385925136),(1449,1089970077414260850),(1450,8412584591307564245127),(1451,73147133340642768407642226),(1452,68915892971992665942253714),(1453,788217906391597191),(1454,8412526042313250930856),(1455,846779545692659851),(1456,842267148965462150),(1457,810742502202261534),(1458,864790096045736000),(1459,7084337941660231131200),(1460,864791740279365696),(1461,7084391984856363483200),(1462,111063292403859),(1463,8486466149785069477952),(1464,1094480267869478976),(1465,102816753819818),(1466,133053121257526),(1467,842269349196808334),(1468,1080977166776803345),(1469,1117025214175510701),(1470,8892375604000980631728),(1471,614090803521236687582734696504),(1472,864791189852258327),(1473,69520060742900351029821599),(1474,968361891486474387),(1475,8412728728488221335697),(1476,968370137823658119),(1477,9187505475537685807239),(1478,73146948904731627220058258),(1479,510083890325488161882828259462),(1480,510085402036187522577743298694),(1481,13960339527),(1482,6715263390865646919705),(1483,435806883542358030672054009992),(1484,869297544769216672),(1485,124258371461295),(1486,8892357570358467223712),(1487,1121502421899878560),(1488,96768768532615),(1489,132506319184045),(1490,14765236363),(1491,711635268088307742),(1492,74960522097089058780217500),(1493,15235178663),(1494,12987016787981905813536),(1495,13577348635934797389872),(1496,819741997962567710),(1497,86867928686625),(1498,8892357587952868196564),(1499,8892272009660383608988),(1500,72844864978739064361697436),(1501,5771845686),(1502,120960373448861),(1503,1094506664403820698),(1504,255041945181199821217651351566),(1505,12483543070),(1506,1008892086759727135),(1507,13960339598),(1508,1089994262777110615),(1509,8929215034653381017714),(1510,117651435413527),(1511,132506319282349),(1512,128104850071694),(1513,846779546430816403),(1514,6936818041062713122950),(1515,10335526995),(1516,7121262966551994310710),(1517,1026944420837302426),(1518,8412728725739174199456),(1519,7600878300365559554063),(1520,12987016787981637378080),(1521,837769590141607959),(1522,927820696397815889),(1523,102265185525790),(1524,96768768458791),(1525,14362820694),(1526,16175112368),(1527,1035941172315086919),(1528,1017901487387525259),(1529,824246703410618515),(1530,7084252339176946802713),(1531,86441406191734919298015257),(1532,1117019159747502185),(1533,869295895300268189),(1534,1288114707726852110),(1535,8265069165717538734161),(1536,279803768576640410460558196758),(1537,217903743965704388027491803161),(1538,131956563345578),(1539,9150675058121249792105),(1540,1504313881274138638),(1541,8412584591307564245134),(1542,1116991675178483832),(1543,1089988765688963158),(1544,103366643810479),(1545,96768768712870),(1546,68915893012529460567990440),(1547,103366643605651),(1548,711635267551420446),(1549,9150675030637351862389),(1550,124806650757288),(1551,103366643826731),(1552,8412557571359201657000),(1553,8929151952371149840465),(1554,120959836577949),(1555,8412557571358597644445),(1556,842269348726972551),(1557,131956563386538),(1558,483352),(1559,1085495068646301872),(1560,1040437628540108969),(1561,38219645765129442846264554911344803854),(1562,9150620988537844391975),(1563,1085495067438088337),(1564,842269899086971035),(1565,9150512868060786516039),(1566,12322780866295170981919),(1567,11437373169657520111647),(1568,869298093987979409),(1569,931039112868091513011654033446),(1570,720663361889624199),(1571,11806425149670160719904),(1572,123158188507169),(1573,15237366406848918536209),(1574,23878056036510077672480790),(1575,15033909344),(1576,16242180192),(1577,106113543676046),(1578,869297544030847121),(1579,708166385832406592823859871770),(1580,1013416029702013070),(1581,7895918111459421577231),(1582,8486322025807343861928),(1583,529872492141679615824556769311),(1585,932332544376094855),(1586,8928926761944420720733),(1587,13960339471),(1588,96768768483467),(1589,932341891634380939),(1590,14765645971),(1591,16242098315),(1592,13960339591),(1593,106115422740637),(1594,9003105580547723968659),(1595,68916667834309207300685902),(1596,8892294512816187367510),(1597,8412728726285708402833),(1598,64684652634869408860348502),(1599,963817602948653095),(1600,64684652634869408793239638),(1601,1292624905967648790),(1602,86748729565011464688320526),(1603,1094492370080809017),(1604,1085495067035623600),(1605,8597218666330316988586),(1606,11807033199941621514272),(1607,2398324453952576544793),(1608,68176230752287),(1609,1360165705768886310),(1610,124258841370826),(1611,9187505493131415617696),(1612,64684652639368610373615632),(1613,1085491220019667089),(1614,963875885588070457),(1615,14508844018487257410486286),(1616,13557440685),(1617,8892380107599735521449),(1618,9187505493132220924064),(1619,4340898692816190795291273028042790),(1620,648586521364127759),(1621,62264144290641435446140966),(1622,708159737625585710627062800398),(1623,871584748658485019619367772192),(1624,7084391996402779259034),(1625,1116958680500396061),(1626,26296202859679909463449626),(1627,932341341543014539),(1628,927827290380312637),(1629,1080977169931051089),(1630,1089988767366824061),(1631,133053121798198),(1632,864744460742484032),(1633,819734301381173264),(1634,1121528812259319953),(1635,842269349196734606),(1636,942104),(1637,133056075317453),(1638,10551893420373096783894),(1639,86441406191725022686732313),(1640,1982488),(1641,98967590600819),(1642,23878683284360327426474001),(1643,9150404794861318774800),(1644,105563720744993),(1645,279803768724178326555694850080),(1646,299601136580997818180438376462),(1647,4316911943906366947368),(1648,11843201539279130247199),(1649,37783396393906147640672288),(1650,16107651184),(1651,9150593984536695742522),(1652,68623707732133345900019043124610875426),(1653,13208332681419566997542),(1654,963817603082936345),(1655,117653516001335),(1656,9150512907648506642489),(1657,1008920129675952282),(1658,1008911880251736097),(1659,105565599539264),(1660,1026919682966642856),(1661,16644522104),(1662,1008893188419584033),(1663,7600896314764337471503),(1664,16241279035),(1665,1982523),(1666,16242311280),(1667,1982650),(1668,864776898683871263),(1669,111611772813446),(1670,16926990787607296603275286),(1671,8855473044873370263623),(1672,1117005963795832910),(1673,869297544030838929),(1674,123158188392481),(1675,136347764138073),(1676,896319141929336967),(1677,13825949774),(1678,1116978477548707933),(1679,927842136874475591),(1680,102264246083600),(1681,117656066465881),(1682,279803768576604378913216659487),(1683,1121502421430018193),(1685,12886425664),(1686,13825368142),(1687,29319845682389375690997777),(1688,1523895),(1689,16644980856),(1690,12618117929806504124441),(1691,14362239062),(1692,1117010367815032890),(1693,124258371461259),(1694,1523736),(1695,11179235872605787774993),(1696,824246703410520199),(1697,1017924576259162246),(1698,8929093430319905046642),(1699,1017927327722881162),(1700,1292580927314640918),(1701,9150454359204419666040),(1702,1085492869623161041),(1703,711654511353274393),(1704,29319845682366284873023505),(1705,12322861933837510909966),(1706,299615645461891771488432029721),(1707,39881505303169422041218592422609936416),(1708,648554082684100624),(1709,7084207325725359808569),(1710,842273747041992851),(1711,842273747377537171),(1712,1013428676904624273),(1713,1035942827086372998),(1714,13577312604387119996945),(1715,886434587192676242981432901662),(1716,1121502421430042769),(1717,255035295351214087569393582094),(1718,8486322008206566809616),(1720,5866771760855215292440),(1721,86441110935733452277014553),(1722,96720965439677298989531168),(1723,8855473083357954695207),(1724,837722860897443871),(1725,1013428676904345745),(1726,195611453197918226425913270297),(1727,299605367821352953635194265625),(1728,8560262142083443318919),(1729,255039526444008785631066185750),(1731,255039526407083772286255489046),(1732,10551893412126692392977),(1733,279798327561780294207553060881),(1734,123314123386405014953541657),(1735,111063225196653),(1736,1013431426556166230),(1737,1445673074652561422),(1738,8892344074954157195424),(1739,14508844018487257410486289),(1740,1026944424931369105),(1741,842260552030011537),(1742,136905438937190),(1744,66801047699491862306488385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546734,get4 s2546734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x316258ec1ad18f9 0x1e4c58e8c5b0252 0x239c3864c6180b2 0x35be0b78d2981ae) (w 0x17c431386390389 0x1646538c5a838b 0x5b22f8c7db04e2 0x189e05081a31a52)) (q (w 0x17c43138c5f0e95 0x203463087db04e2 0x78c5f580590826 0x2372209c7930f5a) (w 0x78c05087db12de 0xb622f8c7930f5a 0x22d430885f719da 0x6843a5870d0d76))) (q (q (w 0x17c458e8c7d101a 0x1e4c3d681e317d6 0xe8401645f18826 0x105404b8633040a) (w 0x9cc12786310c06 0x28435d8c32805b 0x17c437582730a0a 0x1f6a102c4130f26)) (q (w 0x2843868a85128e 0x1982313c0d70f26 0x3f422d802d0bfe 0x18cc26c80150742) (w 0x105420880971426 0x1fbc4078627101a 0x18c446186030142 0x9cc12788750c92)))) (q (q (q (w 0x563c981e30dd6 0x81400a8cef05b1 0x9cc127862d0bee 0x78c20985f10dd6) (w 0x563c987ad17d6 0xb640985b515a5 0x33c15a4015802a 0x3f620a84d8812f)) (q (w 0x81613182731931 0x4a408f89650e55 0x282c18f81030546 0xe865f5801505ce) (w 0x2843a586bb11d5 0x31fc3d644118f5a 0x28a435d44138f26 0x17dc16a82d90546))) (q (q (w 0x1e4c3d6824b0c5a 0x104c5f5801505ce 0x2ebc2ed85ca8be3 0x252c35f85ff8a42) (w 0xc0c320863d1032 0xa8c30f881305aa 0xc7c5b985b50742 0x5417387ad14ce)) (q (w 0x86c2098beb1036 0xff463343a18be2 0x185446184d902be 0x203439586430982) (w 0x6b40d382d90ffa 0x1bac3a586bb0822 0x98c139820506c2 0x1eb405084130742))))) (q (q (q (q (w 0x206c00a82e70f26 0x142c3ae85ca840b 0x190431e888f0d7e 0x35c56486ba8743) (w 0x204c29083a105b2 0x203c56985d30b6a 0x206c17387ad0ee2 0xd545cf881903f6)) (q (w 0x8141a98beb10da 0x5b435d45f1802a 0x93c16c805901ae 0x2ebc35b85fd0c8a) (w 0x16d413485511026 0x1e4c3d68ad30be2 0x2e7c40c881b05ce 0xd4c5f5886d06aa))) (q (q (w 0x1eb44af8015040a 0x712102c81b0f26 0xb6401c80bb0032 0x104c46e824b05aa) (w 0x19242e988750c7a 0x8143ed8271113a 0x1e4c00a82e71036 0x1eb405087ef0ee2)) (q (w 0x17ba00acbeb060e 0x1b24329834d0576 0x9dc13a84f50b96 0x142c4cd8bae838b) (w 0x148442c894b038a 0x35d44b986490c9e 0xb5416c80bb044e 0x1dc405083071026)))) (q (q (q (w 0x89c6ba41c5901e 0x18f413ac649040b 0x16d44b780a1038a 0x2fac00a87ad102e) (w 0x7cc24641c58fb6 0x71669b81c484ef 0x253418f890b1871 0x15741838c050b26)) (q (w 0x5414e82270492 0x7165698beb038a 0x187c18f82ab15a5 0xa7412d82811216) (w 0x541248307044e 0xaee0e281dd17d6 0x96c2ae89ad1855 0x7140ee8beb044e))) (q (q (w 0x17fc4ae4413802a 0x98c40d8ad30afa 0x7140ee822704b6 0x252c326886f1032) (w 0x104c48182050c9e 0x28400a82bb0fb6 0x80430c401597d6 0x240c4398a24838b)) (q (w 0x8062e180a10fb6 0xaee0e8822718b9 0x2ac208dc11b0f59 0x1c341768d8d0f06) (w 0x1fbc3b8880f097a 0x47c54544138f5a 0x4a462b45518e56 0x1a922f8c0a10206)))))) (q (q (q (q (q (w 0x25bc16a45ff875e 0x189e03c83f88c33 0x18ec2598bfd0e95 0x195c2cc46338142) (w 0x142c15184ed0926 0x192431e885905aa 0x240c409834d03c6 0x284299852f0a6a)) (q (w 0x205456988110f5a 0x18e63ed851f002a 0xa940ed86550c6d 0xb5416c850b0176) (w 0x15f44ae863783c6 0x2d0232ac8590c7a 0xadc276861f0472 0x204c0f186370a16))) (q (q (w 0x18f428f857d0b6a 0x284512864910b2 0x1cac3ed881b060e 0x1f6c31c896f01a6) (w 0x5440a8ad30f5a 0x269a31cc32717d6 0x1eb400a88150a66 0x1d2c0508aee8caf)) (q (w 0x168c31b466198b6 0x21bc2fb89db0b96 0x203444d8b3c8d6f 0x21ce05081a50ebb) (w 0x19840508b1d0eb9 0x1adc308868710e6 0x15f418387ad0cae 0x206428f881b15a6)))) (q (q (q (w 0x2fac10a83630a66 0x20542978813052a 0x195e19d872b002a 0x18e65f5863910da) (w 0x14bc330c2271915 0x2054183890b10da 0x2fac31c8031002a 0x16842ee80508ebb)) (q (w 0x14dc10083950a4a 0x216430585ad12e6 0x192432584ed0206 0x1bac15b8545129a) (w 0x31e42b58b09069e 0x204c62e82630516 0x2843f78771101e 0x206c569857d0f5a))) (q (q (w 0xc9c28f8015102a 0xc4113875d0fb6 0x2fac069872b0c72 0x96a028cad30b6a) (w 0x89c0288285041a 0x20545f586390062 0x8043954051802a 0x14bc40c886d01a6)) (q (w 0x20545f588130a56 0x166c28f881b002a 0x1adc32640d380a2 0x2843ed8903069a) (w 0x2b4c2be83070f5a 0x149640c8beb1036 0x16ac1b985370cae 0xb3c193851f17d6))))) (q (q (q (q (w 0x14ae069850500a2 0x8f44a783d30995 0x14c42d3861f06f6 0x2054408852b0a66) (w 0x1441678ad3002a 0xc463c866087a7 0x2fac00a881507a6 0x34c2828051059e)) (q (w 0x1cac4d28b3c80a3 0x6940ce880d1136 0x2572069c8190142 0xb3e2be879303c6) (w 0x343416785b50575 0x1aec18289610206 0xd7417380d30e96 0x2b4c3d680a106c2))) (q (q (w 0x14428f8beb1036 0x168c32a864881a7 0x1eb40508201144a 0x2fac40d8ad3060e) (w 0x432100c7db0a3e 0x57c16b8037017e 0x1b2430b864502b6 0x297c30385df0b96)) (q (w 0xd3417c8c8d144a 0x6c2d181b8817f 0xb5c16c85cb006e 0x18f4437815b02be) (w 0x2fc324864d0c1e 0x1fbc3b8880f02a2 0x15f418387ad0142 0x147c5f5881b15a6)))) (q (q (q (w 0x2fe48187db1032 0xc8408982010e55 0x23f2086c05117d6 0x434155861f0446) (w 0x2fac56980bf0e96 0x2fe481881900a2 0x34c05f8c110061 0x18da069c05117d6)) (q (w 0xcc42ef83a10d8a 0x1e4c0f185250666 0xd743ed89031822 0x7ec29782151026) (w 0x1dc4407881901a6 0x2b4c2be83070f5a 0x2fac00a88151036 0x2b4a069c0510a3e))) (q (q (w 0x34e069810d8b5a 0xaac100c227063d 0x18542f842bb98f2 0x25740f1824b0c62) (w 0xaac18f83210436 0xa3c14c824b8c3e 0x2b4c2be87ad017e 0x1445f58015102a)) (q (w 0x434069821104c6 0x2fc15d8030817f 0x2054569805101a6 0x2672028cbeb002a) (w 0x1ff432d80bf8056 0x22fc0ae8a7700b2 0x4a4095812d0e96 0x183c4a681030142))))))) (q (q (q (q (q (q (w 0x284193834f0c92 0x2fac63c82ab04c6 0x1f6c14586eb15a6 0x80400a88150512) (w 0x5440a8c790556 0x92a069cbeb15a6 0xa54147829910da 0x2054569857d0f5a)) (q (w 0x1e4c1318beb002a 0x15f44ae410d81a6 0xb460f86a88403 0x1eb408d864910ea) (w 0x34c3c9826317d6 0xe62108c10d0fb6 0x192434b86a71346 0x18b443a878313b6))) (q (q (w 0x33e43548b1f03f6 0x203c0f1831f0436 0x98c40880a10ee2 0x92e40a85590dd6) (w 0x86c62d81130649 0x8f41a38b1f123e 0x2842ac824b064e 0x1f6c13188151036)) (q (w 0x2ec369424b83c6 0x327416c82d50032 0x247c32480390c7a 0x844193811b163e) (w 0x1fbc3b8824b056e 0x2b4c2be83070142 0x1f6c1318beb002a 0x1eb401681e3021a)))) (q (q (q (w 0xb5200cc0d30f26 0xd3c324863d190e 0xa8c3ed80a1064e 0x86c47e8c5a8073) (w 0x2ee0508b1f123e 0x16462d81131add 0x17dc30c42118142 0x1cac108824f0c5a)) (q (w 0xa4401c80bb066a 0x78c00c82a30556 0x1e4c08687db005a 0x20443d6826301a6) (w 0x5440a881b15a6 0x22c44b9401997d6 0x15f408d86490c7a 0xa8c3d681e315a6))) (q (q (w 0x20346d088b6805b 0x15e41fe842d086a 0x1a43a580399022 0x136205dcc370ffa) (w 0x1924341887f0826 0xfaa069c81b0142 0x5740af82510172 0x34c3078875124a)) (q (w 0xff421a874b101a 0x1ff405d85790072 0x9bc13586eb186e 0x1fbc3b8802d04ca) (w 0x20545f583070142 0x640288ad3002a 0x1aea016c7ad03c6 0xb5416d82e71902))))) (q (q (q (q (w 0x154205ccbeb0f5a 0x28426c84b70982 0x10d440640bb87fa 0x190c46185790176) (w 0x5440a881b0172 0x2ee00c805117d6 0x40c3a581590e19 0x111c258898712e6)) (q (w 0x10a4151857d0142 0x17c2178d911022 0x205437584230ffa 0x2ec5f58ad3002a) (w 0x78c151802d0fb6 0x5440a85790f5a 0x1e42069c01900a2 0x93c128803d04ce))) (q (q (w 0xf6a086c05f1aa6 0x4343fe841f0782 0x249436885e9057e 0x130426c86830d0a) (w 0xd74193833b0e56 0x19142f882d505ce 0x1dc440785fd0c2e 0x1bac18388110142)) (q (w 0x22aa086c1e307fa 0x29841ae889b1716 0x136c260872b0676 0x7ec086868f09b2) (w 0x15cc2a685570c3e 0x34c406857907fa 0xa8c01687db0176 0x206c56988110142)))) (q (q (q (w 0x1445f58015102a 0xb63d681e30032 0x24c1378211123d 0x104205dc1e30142) (w 0xe43fe870d05da 0x1f6c05d86eb186e 0x1304395811f1476 0x15e41fe84d90bc6)) (q (w 0x206c56980a10d1e 0x1445f58015102a 0xe63d681e30032 0xd3420883270efd) (w 0x30dc3fe870d05da 0x2fac00a88150142 0x2ee3d6801900a2 0x1bac1378211049d))) (q (q (w 0x1eb40f18beb0176 0x289205dc5fd0ca6 0x1f6c05d872b190e 0x194c40d8ad30142) (w 0x33343a540bb8072 0x28417382d31902 0x10440d08ac881a7 0x1ff406982d901ae)) (q (w 0x5440a85290172 0x2fac3d681e300a2 0x16402f8c768173 0xc9410d853f04a2) (w 0x15cc37588110be2 0x185c32280bb0172 0x5440a80390bfa 0x78c00c805117d6)))))) (q (q (q (q (q (w 0x316462d40398f5a 0xc9410d825100b2 0x2e62fe86170be2 0x111c02f8acd095d) (w 0xff42178d910ffa 0x19b42bc8c2f16fa 0x2e640880930172 0x2e437584351571)) (q (w 0x203421a85788177 0x14400c802d0072 0x18ca069c015102a 0x18c418f86150a7e) (w 0x17c48f824f064e 0x30bc2178d910ffa 0x9bc086c5730af2 0x2ec3ed80d30dd6))) (q (q (w 0x2840168039101a 0x2fac00a881515a6 0x1eb40f1801900a2 0x78c050810c805b) (w 0x1bac05c87db04de 0xe44068579086a 0x20540f1802d0556 0x1445f58ad3002a)) (q (w 0x2b4c10087ad0032 0xc9408b8346805b 0x74445588bf173a 0x31a462e81eb013e) (w 0x30442bc88110b6a 0x97412d85730aae 0x645698051044e 0xb43c98015102a)))) (q (q (q (w 0x484046403997d6 0x2e612e8141152a 0x253445585931341 0x97401180390172) (w 0x64569822704b6 0xe65f5802d0f26 0x25041f8879b117d 0x96c12e80230af2)) (q (w 0x20545698051044e 0xb43c98019002a 0x2d7200ac03917d6 0x10f200cc33f067a) (w 0x26b427e89eb0a76 0x174551402d89e6 0x192435f8a348073 0x2ee2e987bc80a3))) (q (q (w 0x196c4a680271615 0x43629f899e81a7 0x33e208dc5b516e9 0x5061b0835f041e) (w 0x13e027899715f9 0x26020acccbf0f79 0x8061128b050b6a 0x7e2107c49109b5)) (q (w 0x16bc28e856f17a2 0x84609d87a483f3 0x22405f80890cb6 0x2b6428d8260817f) (w 0x2244ce824b8112 0x48c3b14267817e 0x2fc1338229056f 0x2fe04487b307c6))))) (q (q (q (q (w 0xca2133c5131655 0x295a15dc17100a6 0x48c0b787bd01a6 0x13c4c042bf8016) (w 0xafc3b1812702de 0x2462027c7a50236 0x1d8c0278ae90402 0x14069404f857e)) (q (w 0x2cdc027816f0422 0x34e1f084e8809f 0x13c041807d056d 0x4ec4a687a4856f) (w 0x1f415b81691616 0x1e9209dc04f0106 0x255423a42bf8bae 0x192449288f307de))) (q (q (w 0x1ee42d682bb1116 0x1e9c3da83810bae 0x1eac08d8015034a 0x11c45dd411b80b2) (w 0x27940ac411b8236 0x4ec08d87a5044e 0x1f40418763056e 0x13e05f8723009e)) (q (w 0x90c27483df029d 0x67c3d98bda8237 0x13e0278115009e 0x4ee02788a30f5d) (w 0x1ee4090822713c9 0xdc402b414f8176 0x9c29b80a91b36 0x15e43b181eb003e)))) (q (q (q (w 0x2b04145822504be 0x102c37087b7198e 0x9241fe88c1081a 0x13c3d780bf0f56) (w 0x2ec3dc85ad0b6a 0x20c3b14159829e 0x53e0a789191226 0x28cc0b8813b15c9)) (q (w 0x564094814f01ae 0x16dc2d689050f5e 0x16d43da8381009e 0x25d405f87ab0f72) (w 0x2b0a027c2110176 0x11d41b68441157a 0x1a0c49288f319d2 0x25a205fc38109b6))) (q (q (w 0x7fc00982350582 0x4041a880b301fe 0xe941ea413b82be 0x5661fb83f9029f) (w 0xd320ffc5b91a09 0x21741a6413b8276 0x1f4c17787be846b 0x1d5c0208a8c856f)) (q (w 0x8ac2ca42bb8f72 0x13bc25842c181aa 0x16b42c7858d0642 0xb4e1428af8859f) (w 0x11e423d84550885 0xcc6176871685f3 0x205a1b6c0e50e2d 0x364c1a743998b76)))))))) (q (q (q (q (q (q (q (w 0x2bc01f80568743 0x3340e4403f815a 0x2f1c1e08927004a 0xf044a443a5942a) (w 0xf56332856487a7 0xa3e147829516a5 0x214a061c4710185 0x67c50643f18782)) (q (w 0x10461768b3e87f3 0x363a209c0890575 0x26b42a2443d876e 0x132e1db8d2e8883) (w 0x144e1af82c50281 0x1b7228dc22b16bd 0x1a7228ec5830b12 0xbb416c45258a42))) (q (q (w 0x1a843648c428a53 0x3ac6a48a8c8a57 0x1ce40c5871a8a6f 0x2cc4405453b904e) (w 0xf862b083e08aa3 0x1af22acc1811b15 0x7a412d856f84fe 0x5fc601458d854e)) (q (w 0x196c018458f8702 0x28640d48ca48b2b 0x9c43f5459b94de 0x2d1c40245a3908a) (w 0x33344948c3c8b4f 0x32ec5ff88208b97 0x17c62e987ea8bd3 0x20fa303c2270a89)))) (q (q (q (w 0xd8a305c7cd0baa 0x11e230cc1ad050e 0x18de248863381ca 0x22445e80c502d9) (w 0x34428b802c8c73 0xddc24483bd0832 0x108c27f402d86e2 0x10664428748877b)) (q (w 0xd343f489f30e0d 0x1844307886f0c92 0x192e18c8c388913 0x1a0232acca316f9) (w 0x123c4404657825a 0x195e09586568cc3 0x135a332cb211139 0x16c6b54685891e))) (q (q (w 0xe04556469784de 0x1ade29985788d4f 0x4a404180f102dd 0x2204290857e8d8b) (w 0x9e44de8a768aff 0x1b4660b816e84f3 0xa0d8c5010361 0x4c09987650f82)) (q (w 0x40407f830d006e 0x18141a6815f0166 0x11dc33f86530c2e 0x4ce070817d1436) (w 0x1b92369caab07dd 0x634393874502ea 0x19f61bb867c8dd7 0x336216ec10f05b9))))) (q (q (q (q (w 0x5f4208460d8c1a 0x90612086068823 0x27aa1f0cbed07c1 0x108c1dd472b89fe) (w 0x1d760c18d508777 0xb20e2c4f70389 0x60434b402d86f2 0x1a5e092893086f3)) (q (w 0x9e2160c00b0581 0x1e41fb4279881e 0x89c12e4771884a 0x18e2e180628eff) (w 0x1a5a237c12d08dd 0x60413c469780fa 0x1e4611389de84f3 0x17323c9c2f50e35))) (q (q (w 0xc23d6c47719be 0xb3c2cc480d80d2 0x118405a83dc901f 0x263c07f82d7057a) (w 0x181424a80e505ea 0x23cc35f867f0c8a 0xf76290853c857b 0x4ca230c48f10f1)) (q (w 0x26a43a04133892a 0x204e46286849023 0xcbc01b801b0371 0x2a344688c3f1502) (w 0x194c30b8645069a 0xcbe137898a8037 0x243a20dc41b1531 0x140c1fb486d92a2)))) (q (q (q (w 0x6ac273450390a6 0x10e604f843890a7 0x225229ac5350af5 0x1d6a439c129034a) (w 0x68437c48819952 0x2216034805f0eb6 0x1c3a2e5c3810b95 0x1d6244ac179128a)) (q (w 0x972451c74d149e 0x88462e48b79856 0x19a633487d8917b 0x22fe003800b0119) (w 0x1d62460c2b90371 0xadc3d248c59022 0x1f941778842856f 0x11a42d549038f6e))) (q (q (w 0x20246888d5488d3 0x16ae40188050e16 0x1f52482c2f510f5 0x242e49a8725066a) (w 0xc922b7c2850add 0x243e09582b118ea 0x35020e0c1c104c1 0x114425a491f8336)) (q (w 0x23644df44518966 0x249e50a83c1083a 0x6c62a181b10a95 0x24a609381230ed5) (w 0x15ca498c0e50e25 0x7e249ac90d0a7e 0x15120fcc54104a6 0x15b40fc82610a32)))))) (q (q (q (q (q (w 0x2b8c28a88df126a 0x343c40241f98112 0x7ae0f5803084a7 0x2b5c23b89310f69) (w 0x150669086f88a2b 0x20d641a85d50f91 0x24c63f2840b0fb1 0x1ce235bc2850d6d)) (q (w 0x341a49ac7250baa 0x2ebc40449418b5a 0x25162b2840b1006 0x135c26d84050971) (w 0x123c2db8bea8973 0x253e08f8bda9293 0x133e26784310b35 0x1a722b3c5210acd))) (q (q (w 0x2f022cdc38101d6 0x1fa234ec05f04e6 0x1c063f287e30e02 0xce1498033007d) (w 0x359a01fc49500a1 0x1463aa87591392 0x15924aac40f1ac9 0x30643ac495f84e2)) (q (w 0x19f633e89ec92cb 0x136220cc4190fb1 0x252c46185650bc2 0x25a61a8864f0ca2) (w 0xc8419182ab0281 0xc061808b9892df 0x23cc31e88a108ed 0x3f409b80949143)))) (q (q (q (w 0x4de20a86031186 0x1bec38781910e0d 0x180e0c4872c8323 0xeae39083ab06f5) (w 0x152a1cec39d08bd 0x48c4e8445f89e6 0x26063ec8915089e 0x11ea4c5c5ad0fd1)) (q (w 0x112c21f87db154e 0x5c40c78115096a 0x2494476868309b2 0x1645b883ed0cce) (w 0x1f74372840d096e 0xedc45389c0831f 0x12dc02c86e5031e 0x28b4407418f8fba))) (q (q (w 0x86c50043ed9156 0x113c1f68d2a914f 0x1ac3b589291337 0x26040c7c18f00e2) (w 0x147c34d83ee9253 0x16d46c087e316de 0x5a401884e109c6 0x16e401080830f4e)) (q (w 0x1fac2ea87bf07da 0x1643f0892913e2 0x129c1db89810fb6 0x13862dc87a6894f) (w 0x1b943f2840f0d3a 0x2e0402982d88d37 0x78c128862d0bee 0x16e410d85ad0f4e))))) (q (q (q (q (w 0xc42da87e30a96 0x129c25a844f16ce 0x262a253c7db00b2 0x121c5da87dd091e) (w 0xfbc33388ed15ae 0x16d43f18b6f0d36 0x2d9c3b5803100e2 0xedc21f844f088e)) (q (w 0x1f8425384b30962 0x129e4c087db00b2 0x131c2d68b7b160d 0x1f7447e83250c76) (w 0x2c3410d8263076e 0x19ac128824f07de 0x2644350869f0bfa 0x1b942dc87a703c6))) (q (q (w 0xc403887e30d36 0x16400389150106 0x13b42788b6f1a56 0x1c48a8005094e) (w 0x16d43f144a78fb6 0x2c1c122854889e3 0x1efc06a851b0b2e 0x63c26387eb0baa)) (q (w 0x11c02484b50966 0x266c3b5418f9302 0x63e2db84a7031e 0x63e0c781291a55) (w 0x17bc31180010439 0x28244a044a78bda 0x2a34380821b0f4e 0x17f430b894b0bb2)))) (q (q (q (w 0x1f941f2868f0d12 0x7d425b8aff09b2 0xff437283c10966 0x1f742db87db142a) (w 0x28da28dc7e1124e 0x1f6c28d81031982 0x1f7401883fd0b6e 0x249c0438075142a)) (q (w 0x63c3a287e100b2 0x1c1a2a4c0250b6a 0x1d1402c8cc1125e 0x16dc34c87db031e) (w 0x32b2333c5490b6a 0xfbc33686170b72 0x1f6c02c84b5076e 0x14dc27046898b6e))) (q (q (w 0x40c52584e08d37 0x16434d843f0d12 0x13862db87db0e8a 0x1dcc28f861d0a11) (w 0xf241cd89f1076a 0xedc59884af07fa 0x184c3bc89db118e 0x1a240af81030c22)) (q (w 0x16421f847308aa 0x1f5c3ef87e10afa 0x1f8c3ed8745003a 0x199c27084870fba) (w 0x15243ec85b70d32 0x1a6c01285b5031e 0x1d1402c85490d32 0x16d42db87db031e))))))) (q (q (q (q (q (q (w 0xe6e2638cd8803b 0x185c46386d302c1 0x215c23c867f0cf6 0x1a641cd84e7090e) (w 0x1d143f089270fb2 0x31240b885b50fb6 0x940c785b7003a 0x4643b5401d80b2)) (q (w 0x22ac4a64025808a 0xf9c0488cf70233 0x1fac4e887d9003a 0x63c25a80490737) (w 0x14da1dac01d004a 0x250222ac0591892 0x11543d38891149a 0x11c43a2801d0d32))) (q (q (w 0x1a6a22ac7dd0a0a 0x11ce018851b06fa 0x115403780811152 0x113c3b58ba5098e) (w 0x16401283b5087e 0x14140c78745003a 0x2043758472804b 0x63c3a2805900de)) (q (w 0x12d421f80250a0a 0x424503406f8092 0x14da1dac7270e8a 0x1efc50487a719b2) (w 0x10fc0378699076a 0x1640238049096a 0x1414238818f0e8a 0x113c1cd4025804a)))) (q (q (q (w 0x63c00e80250ed6 0x1dac0958d2a804b 0x13c400e8025008a 0x942db87da804b) (w 0x1be2f887e6804b 0xcdc573418f8b6e 0x4546228a3e8737 0x1f2c1d78892876b)) (q (w 0x11561b983e3088e 0x1b62239c0f118c5 0x16e403744e1810e 0x4a4239406f81ea) (w 0x1bd42e986f888e7 0x264c2a5821b065e 0x47c0c681030062 0x1d6a0c6c3c108a2))) (q (q (w 0x6343ab832f8ba6 0x16e403784e10b7a 0x109c427406f88e6 0x16e42de8bc71326) (w 0xcd4398407580ea 0x1d4037418d907e 0x5f43ac406f800e 0x18409d40758e32)) (q (w 0x4ee010897a80c3 0x11ce2df806f1a61 0x28f2270c3d913fd 0x1e540e144f18b7e) (w 0x3240df45098a96 0x142418c851b896a 0x16e41e0847309e2 0x11cc0df85088a93))))) (q (q (q (q (w 0x18842a48c170782 0x4ac6ae45098a92 0x31422a4c54b0386 0x34cc2de84c700c6) (w 0x27642a785b3068e 0x89c11180f50966 0xf0428484f10a92 0x15245b085b908e6)) (q (w 0x11cc2dc83c109e2 0x2c6a239c5b91a0e 0x3144e844f18386 0x6fc27845098192) (w 0x140408aba89e3 0x87c13f825a8a93 0x5dc349461d83de 0x2c1c56341778ed6))) (q (q (w 0x7444f44621929a 0xdf402c85368ccf 0x82c03181f68d13 0xd6c44e401f803e) (w 0xe161c289f086b7 0x30122e4c5c90a89 0x1ac0b342418482 0x89454341678222)) (q (w 0x59a349cbd50d2e 0x2a5c0fb41678336 0xa1c03b81a104be 0x264a34dc00701ea) (w 0xa2460588b70736 0x2092369c2270efe 0x1b663d7870f0a7a 0x1fa2375c0810d55)))) (q (q (q (w 0x1964221407580ea 0x1c0606086598d72 0x1914072895b05ae 0x1c9e34188f30d1e) (w 0x38c35c845704a1 0xb6416a821b01b6 0x2e6c3cf81e308be 0x19142fe87f70efa)) (q (w 0x1a44b1875681b7 0x1644188b9d0f3e 0x15cc29f8a6681c7 0xfac071835906aa) (w 0x301c68280db076e 0x303c2dd883b1326 0x3d43dc8cd10e4e 0x173c1a6851f0fce))) (q (q (w 0x170c2ef8d0705ce 0x249434786530b42 0x135c343886f0d06 0x36e02088490bba) (w 0x2d3403481a10ead 0x16407186d30f3e 0x341c2dd83e71062 0x1ee46bf871681c7)) (q (w 0x208a1aac04101ea 0x69437a897f0996 0x1d5c63981a10252 0x1ee468381e306aa) (w 0x10e21aac04101ea 0x138c1f084850746 0x11344dd80c70af2 0x30e43b683251916)))))) (q (q (q (q (q (w 0xc411386d30512 0xf9c07a883106aa 0x124c2dd847112ba 0x117a1aacd0709e6) (w 0x13641db868f114e 0x1bd41f388d31382 0xabc6a68bdc86b3 0xcec08f8152855f)) (q (w 0x1304565873500aa 0x1560208359096e 0x334426e849b01b5 0x1cd453884c107fa) (w 0xa6419d8d4506c6 0xabc41180551566 0x3d43dc88491062 0x1560718d070082))) (q (q (w 0x1d5c17a82a30705 0x47c6398cd10642 0xd5426087350676 0x10407a87b901c6) (w 0x341c424847112e6 0x47c5db8a5c81b7 0xf0423f86570252 0x20c468380db100e)) (q (w 0x15b41b040db9046 0x150c32b831914ba 0x201c1e0847f1636 0x2e743cf81e300aa) (w 0x1ee44188d07179e 0x11c44b9895d01ea 0x227a02ac4f30926 0x86c3cf81e300b6)))) (q (q (q (w 0x2574020845f1736 0x36220a9c4f308e2 0x201c0718355190a 0x341c0a983b70782) (w 0x11f423889730082 0x37c0d686f51062 0x1d5c07a87b90e2e 0x15602a80db034a)) (q (w 0x201c3cf869d0de9 0x20ec42786071ac2 0x25c42d889ad13de 0x3d43dc855d0b5e) (w 0x36e41889f1098a 0x5ac07981250d01 0xb0434040e382da 0x38c4a381650042))) (q (q (w 0x38e07a81a5162a 0x18844a68bab179d 0x341c1138c39122e 0x906113824082a7) (w 0xe430983b71601 0x5d44038c2314ee 0x195c3ab873504ee 0xc8c08188fd023e)) (q (w 0x98c1438b51044e 0xd241d48d451822 0xd5612089931082 0x1a021accc8f0e2d) (w 0xf0404744398242 0x1c53d81690342 0x31c0b781210016 0x3d404b82b50242))))) (q (q (q (q (w 0x115c19b88fc88af 0x11f60d28b0288af 0x31c0b789d1011d 0x2e3404b80070016) (w 0x68418d80f5058a 0x20c422b83150a26 0x130469788068997 0x114442483b70782)) (q (w 0xd7414782a900aa 0x68439a86f50996 0x208c2898171033a 0x115c18d831508fa) (w 0x208a0cec79f1062 0x12cc23e84b701fa 0x18c41db82b31186 0x9cc12688cd000e))) (q (q (w 0x1bd46118b4d1722 0xb043cf819d1082 0x201c02080f50252 0x2c0c56a8168833b) (w 0x2c42147c12901ea 0x2e440ce80070436 0x68407a81290582 0x214340419d851e)) (q (w 0x6744e883e3019e 0x3d441881290582 0xa3e0f18d9c833b 0xaa630885f705b6) (w 0x274440380411999 0x190c30a831581be 0xc5218dc0df05ae 0xc6c17a88470552)))) (q (q (q (w 0x32c067871701be 0xa8c07a87b90f3e 0x201a154c19d0eae 0x327c02c806907c6) (w 0x3d4418876d0436 0xd7c0b8835d04c6 0x1d5c3dc879f01be 0xad416282b3033a)) (q (w 0x2cf2154c0f50552 0x4dc31842b3891e 0x16c13985d91166 0xaa61548716826f) (w 0xbd40f18d9d108d 0x18442fb82d705b6 0x3d43dc80df10ce 0x1d5c151879f0e2e))) (q (q (w 0x47c39a8103033a 0xbd447b419d8552 0x31c2154c0df10ce 0x15440b431587fa) (w 0x9cc48880fc8637 0x9b415c84a681fb 0x227c16d82d904d2 0x17dc417877d1286)) (q (w 0x1962136c15f0c22 0x34d44f980c108b2 0xbd41c185bb102e 0x78c41d85af108e) (w 0x184443788ed04da 0x3d43dc80df02be 0xca060c717060e 0x1a04284808f0856))))))))) (q (q (q (q (q (q (q (q (w 0x5ac6a284c30042 0x4a4514887302d2 0x20c452d886d01aa 0x694502819d01ea) (w 0x1e7c060875701c6 0x9a405a84f481ab 0x191412680ff05ae 0x1a3c43c85fd0c0a)) (q (w 0x86c0fd8b3d0982 0x1cd41928d451092 0x126c52d81291452 0x211c17a80d51046) (w 0x67418380f50f72 0x1e7c06087570e2e 0x3f452886f4816b 0x20ec18184c103c6))) (q (q (w 0x1cd42d78d451092 0x3d43dc8a5b1452 0x27ba06ac0c10eae 0x36a07ec4e71442) (w 0x210409485f90ab6 0x13ac1fe84e70daa 0x2b444f740db834a 0x35441180e301b6)) (q (w 0x1d5c0ce8831016a 0x2d63cf88410182 0x1e2c43e85db1091 0x68437a8273082a) (w 0x211c17a849b1592 0x205c071882301aa 0x1d5c05a80d701ca 0x67407a87b90182)))) (q (q (q (w 0x1043cf88410e2e 0xf8c0d08b4c816b 0x164418812902d6 0x2a42060c0b50f3e) (w 0x195c3ce899d10ee 0x1bd4403883107c6 0x3043ab805b00d2 0x2d63cf80b500b2)) (q (w 0xc6a060c33b143d 0x14fc4f040d59792 0x29ec1928d4501b7 0x10fc0948a291076) (w 0x18dc4ad87570702 0x205c30b88f3199e 0x135c02a868f0d06 0x2122071c0f50f72))) (q (q (w 0x208c06a80e30982 0x67402080b50e2e 0x131401940d58f3e 0x2acc27488991a8a) (w 0x35421a81ad1552 0x30605a80c10e6a 0x20ea071c2950ca9 0x78c2bb85791672)) (q (w 0x37c6cb889f04c6 0x28a418f87570436 0x1ee43cf80e31a8a 0x353438b819d01ea) (w 0x130c41884c5016a 0x9a62d0870083f7 0xbd44f98d351502 0x212441d85af108e))))) (q (q (q (q (w 0x17dc476831b0d4e 0x37c6c4861110de 0x20c40fd88730eae 0x2d438b80f50f72) (w 0x3045a686f50082 0x33ca060c79f100e 0x1cd406a8807005a 0xb605a819d0d5e)) (q (w 0x108c23f852f1511 0xa5401680c1185e 0x67441883211a8a 0x29d4060402d816a) (w 0x3060168657016a 0xc6c1fe8bc909b5 0x208c06a880718e2 0x56c30786830182))) (q (q (w 0x195c3ab80df02e6 0x1cd401681030252 0x67407a87b90d5e 0x1c9a016c0b50e2e) (w 0x23cc40b895b08b2 0x21f441d86830b76 0x104205890517c2 0x341a05ac2f50936)) (q (w 0xf4c6a3402d805a 0xf046388bca8183 0x676671884881ab 0x21e452c85df1091) (w 0x65c17d849b033a 0x67601687e70e2e 0x7ee08f819b1605 0x1d5c06f80611169)))) (q (q (q (w 0x1cd42d987b903f6 0x1fdc3be884910a2 0x25040cb879f105e 0xb43f38ab1064e) (w 0x7ee2d987b880c3 0xb43f3806105da 0x1a3c32986170c0a 0xb43f3819709ae)) (q (w 0x1845e4897080c3 0x674423871709a6 0x201c21380d480c3 0x256c072838684db) (w 0x1d5c4c3843f12e6 0x65c3cf828f1afa 0xb43f382ed096e 0x2b2c1368273908e))) (q (q (w 0x16cc3dc8941096e 0x1c5c0ce884700c2 0x1cd4081886684db 0x18ec61284b30eae) (w 0x125c24c84de851f 0x1d7c5f0896907a2 0x65c41787f70816 0x1e7c01687e704e2)) (q (w 0x201c1e0828e8637 0x183c4a588c30636 0x2a14324864f0ca2 0x1ee4176826d1082) (w 0x12dc4a083070b66 0x1e7c0ce884700c2 0xb43f38717032e 0xbec24d85ea80c3)))))) (q (q (q (q (q (w 0xa3c4a0419d832e 0x67426c8847096e 0x194446186490c1e 0x1f9c0cb82ed12a6) (w 0x20ea136c79f005a 0x93c40b81e30712 0x2f1c1be80590c6e 0x23cc13683fd142a)) (q (w 0xbb44a9864910ea 0x201c23983c10f72 0x1bd41378717032e 0x1e7c01687e700c2) (w 0x230c13984d884db 0x65c17689530ca2 0x10340ce88471282 0x7ec3cf802d0fce))) (q (q (w 0x1bd4206819d108e 0x9b43cf802d0fce 0x324a030c71700c2 0x16cc3dc8bc703c6) (w 0x21d413785af1076 0xb43f389530c92 0x27c20fdc6f50f3e 0x205c136c3c1126e)) (q (w 0x20c424384e5092a 0x18441184230e2e 0xdf4319881684e7 0xe9450a826d0f72) (w 0x155c617829b08e6 0x9cc2e78a390a3e 0x23cc43781fb108e 0x20c44a986490c9a)))) (q (q (q (w 0x1c5c37a81930f3e 0x208c211802d0fce 0x11cc3dc41fb80c2 0x1c5c0fd826d85da) (w 0x1f9a0fdc02d0fce 0x145c1fd426d84da 0x86c4c9824d00b2 0x257c2a685470a86)) (q (w 0x193c43a894b0782 0x210413689530c92 0x64c3cf826f03f6 0xb43f387170dea) (w 0x18a4681821c83f7 0xf3411883b90cc6 0x9341f58095007a 0x193c43a89250c02))) (q (q (w 0x1f9c13789530c92 0x211a01ec79f005a 0xbb417d87b90b66 0x201c5a6803d012b) (w 0x1bd40c9879f03f6 0xf601687e70e2e 0xb43f380950e2d 0x20ec1c280d483f7)) (q (w 0x93c3ab81e30dbe 0x28543dc80590822 0x208c4188473178e 0xf41fe826f00c2) (w 0x7ec4a9864910ea 0xb43f387170326 0x149a118c6f50f3e 0x39423b85cf08b2))))) (q (q (q (q (w 0x211c40b8495131e 0x78c41d85af0b76 0x23cc41787f703be 0x254c326886f0c92) (w 0x1e7c01687e70326 0x30242a5426d8dea 0x25d44d7883b0702 0x86c13687b90b7a)) (q (w 0x100c204824d049e 0x8c44038c23169a 0x254c3248875124a 0x9bc0c9803d03f6) (w 0xb43f3879f0dea 0x350465e403d8e2e 0x1d5c0d188491246 0xb442df897517ee))) (q (q (w 0x1c5c01687e70f3e 0x7ee0308823007a 0x68c68381291355 0x7ec3dc8d730eae) (w 0x1f9c1a886490c1e 0x1844118717005a 0x22ea118c79f007a 0x1dc43138c9b029e)) (q (w 0x205a0a7c4350346 0x24ec3dc80e10b7e 0x13a40ac80590822 0x1f9c02084351176) (w 0x53e418814f0eae 0x27c404e83a7185d 0x20c421a8bc7142a 0x35401e80611046)))) (q (q (q (w 0x201c2f9814f01ab 0xb438b80410462 0x184411803d086a 0x17cc21a80d4829f) (w 0x35601e80611046 0x354069c0d31175 0x184411803d086a 0x13a206ac14f04c6)) (q (w 0x18441181599b2a 0x7ec6b987b88463 0x1cd451286490c1e 0x8c40d181a90eae) (w 0x98c42480d5100e 0x1043cf8435029e 0x1f9c38b80611046 0x205a06ac03d005a))) (q (q (w 0x183c5fb8ccd0186 0x354420889d0c92 0x1f9c38b80410f3e 0x26ac68340c3805a) (w 0x9c409189230f72 0xb43f380410f3e 0x7ee0948d06829f 0x68c0a780d902d6)) (q (w 0x210401e80c30eae 0x30e030882301aa 0x1dc402c84110ead 0x11cc1e08bc70f72) (w 0x9c40618807084a 0x208c3cf80d51082 0xb43f3871700c2 0x1f9c38b8095007a))))))) (q (q (q (q (q (q (w 0x123c23c402d805a 0x12dc532403d8702 0x18625a84b1076e 0x1fdc26084bb09bd) (w 0x171c32e4095905e 0x1592061c203073e 0x264a06ac6ad0bce 0x2d442340d98a32)) (q (w 0x22e205ac7171282 0x2a6c3f3805904c6 0xc9c17080f5045a 0x20c4563894d0eda) (w 0xb4112800b01ae 0x80e1a787e6829f 0x196a112c28b1081 0x2532118c0270042))) (q (q (w 0x8c43408b0b018a 0x53c3ab40c5805a 0xb411888310d26 0x36432d414f818a) (w 0x3140a780451332 0xb62062c041005a 0x14645d140d985ea 0x98c1448202829f)) (q (w 0x9b624a86328407 0x264c1208bb91871 0x9ce0168227027a 0x195c0f98c29035d) (w 0x4a4139802d027a 0x80e101802c827b 0x96c1518c8302bd 0x1dfc113894d00b2)))) (q (q (q (w 0xd3c06a84d884e7 0x341a06ac6490d06 0xa0c5a9428f958e 0x1f4214dc02d04fa) (w 0x10401682050656 0x7c403142e185de 0x99c2bc41f183de 0x89c61c4267942a)) (q (w 0x99c20f8d0707b6 0xb44188055112e 0xd5401640558782 0xb402c841284cf) (w 0x1541338d068637 0x210413380b480ab 0x15440380f50f72 0x15e41fe8060816b))) (q (q (w 0x164192820d012e 0x305448b8c39066e 0x341c608877f044e 0x3d401680411062) (w 0x15605a8055100e 0x2d6239809713a1 0x1ee445882ef0c7d 0x25340ee81f10546)) (q (w 0x89c61c832704b6 0x341c01680411822 0x1f9c2388971108e 0x3ac139405580aa) (w 0x1ee446980770eae 0x201c6af80cf00c2 0x8c16380b50d02 0x30e402c825b064a))))) (q (q (q (q (w 0x30443bf822708de 0x10402a88171a0e 0x102c1124055805a 0x1861f3802d11a6) (w 0x212432885e10bf5 0x2d44420834f0d9a 0x10401680930516 0x836193805504c6)) (q (w 0x8f40e883370541 0x24945a2891a844b 0x16436680d50a9a 0x2d4c140822d0fce) (w 0x104016855d044a 0x83411e832704c6 0x1362106c05500c2 0x230c19e884918ca))) (q (q (w 0x80c142865116a6 0xb4030820d1082 0x15411e83270082 0x253416380b48407) (w 0x2e6c4c982770cae 0x89c10188070782 0x312c06a4203805a 0x21043f38b79100e)) (q (w 0x1b3c5ab86f500de 0x104418829b0ade 0xc7c57d805504c6 0x1d5c56386570206) (w 0xb4113820311fa 0xdfc1e5809480df 0x201c46983eb0eba 0x30a40e080590dea)))) (q (q (q (w 0x231c16d81dd0cb6 0x234430886130bee 0x1bc15387b901d6 0x2bec183804108e2) (w 0xc7c15186570206 0x1cd411388fd0eae 0xb41018ac7023e 0x12fc1cb809480df)) (q (w 0x1043ae8a7909f6 0x23f43ab8103060e 0x2b1c08f8735044e 0x154030802d0406) (w 0x30a40ee835880c3 0x98c01686f516a2 0xe2c04383fa812b 0x2543dc40d58782))) (q (q (w 0x18437a829b054e 0x1bc40b80d5100e 0xc7c47e86570eae 0xb41138203158e) (w 0x34043e8405580aa 0x30a202ac05500c3 0x283421d406f83e6 0x25542ed89f2812b)) (q (w 0x201c45686f50e2e 0x21bc4a5831b0576 0x193432780590c1e 0xb84177865b0c92) (w 0x208c2d788470a32 0x314420839900aa 0xd543f382411092 0x16f43dc8d07005a)))))) (q (q (q (q (q (w 0x18f41b682d681ab 0x1f9c17783510c92 0xc7c13182890546 0xb411380411822) (w 0x5b404184388383 0x4f446887571232 0x314020802d0206 0x53e0a7825a818b)) (q (w 0x25345478b530ade 0xb84324860f018a 0x7046a288490fce 0x16f416988470f72) (w 0xb441882270b5e 0x53a062c0d50732 0x31403040d584fe 0x31611080d480c3))) (q (q (w 0x3562b985110a89 0x264c0a7c2411a0d 0x10bc0e0c02d00c2 0x3172101c0551046) (w 0xdcc1b8828901c6 0x836255862081c7 0x8340a3813f158d 0x83625185c0827f)) (q (w 0x38c09f84e5093e 0x341c1138b9b179e 0x15441188310382 0xb416880611326) (w 0x2f7410640e38406 0x15441188311196 0x80c1b882d100c2 0x264c016814f01c6)))) (q (q (q (w 0x7ec3ab40e380c2 0x40c1db86f50072 0x12bc40383fd086a 0x11141dd84e50962) (w 0x124c1bd85c1093a 0x20c42e189f10382 0x264c02a88230082 0xe607182d100c2)) (q (w 0x19b432983310409 0x13941c083fd07d2 0x2c6c1db89ef100e 0x89c5cd897307ae) (w 0x104418894113e2 0xb403089931076 0x208c01c884701c6 0x1b4a09fc7e700aa))) (q (q (w 0x1d5c40386a700b2 0x89c43989731636 0x104418894113e2 0xb403089931076) (w 0x208c01c884701c6 0x322a01cc13f00aa 0x15b427440418ad6 0x25340a984ab027a)) (q (w 0x7a46108c27063e 0x2e6c11382410aae 0xb44188d070c0e 0x1844c980551046) (w 0xb601c87b901ea 0xb6a01cc5b719a1 0x16d4016405593ea 0x44408781be80c3))))) (q (q (q (q (w 0x272c5c286fe81c7 0x2bf40b3411193ae 0x35045f98d70827b 0x53e2d6802c827f) (w 0x174c01683ed1a79 0xed437f80c90e36 0x5a40cc813f027a 0x1c3c5d9811502e2)) (q (w 0x64408883490322 0x5c41a481991766 0x1743d541118e1e 0x148436c413d8dc2) (w 0x2094594881f1042 0x1c5407287b6827f 0xe042068a3282a7 0x4a45b6845082cf))) (q (q (w 0x136c45086828323 0x7f4127419990fa 0x18442fb81df187e 0x23a0e0c6130c5e) (w 0x271c62c8afd0042 0x37c01c41df81ea 0x34a0fec6bb03f7 0x3d45d440d38846)) (q (w 0x83621183f68407 0x562127c58b029d 0x2f32133c299086a 0x307412041fb83f6) (w 0xa6e140833704e7 0xb1451442a184f6 0x9ec150835f04e6 0xd4c46d42738502)))) (q (q (q (w 0x32440788368543 0x1c460e80f91616 0x5a40b58a110526 0xa9e07a812903be) (w 0x202c15dc40f0d39 0xd7c19c82a6858b 0x9ce2f282730542 0x1cda150c0871339)) (q (w 0x9dc0f242a79966 0x16e44c98b9a83cb 0xa82026c04d0a92 0x134355848d0056) (w 0x352c029404d83ca 0x2240af87588543 0xa8416c42c780b2 0x7741a786490c7a))) (q (q (w 0xc9c12e826104c6 0xa863dd8d4b0fd2 0x98c12d81dd00a9 0x184409588b90bee) (w 0x21c16386ab0eb2 0xa8402c80810112 0x352c3f483270f76 0x267202ac32308e6)) (q (w 0xac0958a9504ae 0x95c0f28ad900aa 0x1540958a9508e6 0x123437582608103) (w 0x15602a812b0102 0x27940e880b50649 0x32dc04386ab0256 0x3ac40c40818156)))))))) (q (q (q (q (q (w 0x317415385bb00aa 0x247411e833f0eb2 0xab45858c0d0f76 0x4ac57d8325151e) (w 0x15604080070016 0x26e463580870395 0x2a3c1918c0d047a 0x15402680550102)) (q (w 0x3ac2258818809b 0x1fa4421855900ab 0x1245ac856f0dee 0x2024130825b00da) (w 0xc9c19289e5009a 0x2a3c34b87590646 0x1b650487bb1066 0x15602a88fb1b11))) (q (q (w 0xc9415188090302 0x20cc54786970eb2 0x97402481dd0f76 0x7dc103893f0dee) (w 0x1340368a09000a 0x1cdc0ba80548103 0x1bdc04087e90676 0x81c12e893f0092)) (q (w 0x1d6403681dd03ee 0x13440488330d2e 0x28243dd8323151e 0x15600283250546) (w 0x20cc5aa87511a95 0x1fa402989b280db 0xc9c38c80df00da 0xc8c54787bb0eb2)))) (q (q (q (w 0x1b619282a31412 0x3032040c0831371 0x1b404180810156 0x2a3c19180551156) (w 0x34ca02acd33064a 0x89c02a806d8b6a 0x15bc1558d3280ab 0x15418b8c111066)) (q (w 0x2ae4c982408103 0x604534843d04f1 0x2ac1558b590fd2 0x40c41980811086) (w 0xc5c60880cb1012 0x13437b875900aa 0x20c039806d044e 0x15402280cb0d56))) (q (q (w 0x1fa40c083a080db 0x98c1128b550103 0x1d6404688bf152a 0x40c026883300b2) (w 0xc7c1938055008a 0x2ae37b822700da 0x1aaa058c0830161 0x11405580730256)) (q (w 0x30e2039c0550162 0x1cc02a82270516 0x98c14480808157 0x2ac37b88bf152a) (w 0x40c026805900e6 0x89c036831f064e 0x13602a80b10eb2 0xb202ac1ab129d))))) (q (q (q (q (w 0x2534018406d8b6e 0x20635b803080e7 0x1b6a055c1110e0d 0x60437e40b19ab2) (w 0x304a058c0b10326 0x4a43b340cb84fe 0xa340d0805902d6 0x1a40088b630526)) (q (w 0x25020bac73f00be 0x191429541e58602 0x8965d38758840f 0xb212ec5b90059) (w 0x166401642798556 0xa86455802c851b 0xb2153c5970059 0x164c01642ab8b22))) (q (q (w 0xad62be82b4855b 0xb2163c4470059 0x15f42e042e1889e 0xac6158802c8603) (w 0x264a18dc44b0059 0x2934016432b8afa 0xce62be86948663 0x2b4219fc79b0059)) (q (w 0x15f458843538afa 0xd662be8b0486ab 0x148a1b6c57d1835 0x273401643838afa) (w 0xe262be86ce870b 0xb21cbc57d1a0d 0x15f46374399977e 0xe962be8cca8743)))) (q (q (q (w 0x158a1dcc57d08dd 0x15f426643bb8afa 0xf36504802c8797 0xb02167c2cf0059) (w 0x15f43b642c18afa 0xfb6407802c87a3 0xb2204c57d08a1 0x2524016441392de)) (q (w 0x10e6487802c883f 0xb21cdc39b0059 0x4640164025804a 0x25e2be80968233) (w 0xb221dc4550059 0x15f4147401d803a 0x2d62be80b4805b 0x1b920c8c57d0321))) (q (w 0x8cc354428f99ae 0x10f60948b888467 0x2a540e182890481 0x111e1138121024a) (w 0x1a5c1d4832b0231 0x2a3c14e84fd183a 0x225c227088e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,14362787926),(12,68915745429563624255717533),(13,589388002770738417019819339684221330645021),(14,864769752597151808),(15,1035919732711039073),(18,105562713768000),(22,103365838323827),(24,1425454),(25,4300385880692834866341770484220049),(26,68009751991583458383241356),(28,1761304),(29,9150666050926625734753),(30,103367622153040725921095702),(31,1020135437826175645975857856537),(32,72846525437937515333279914),(33,8265010643666361106462),(38,1116995523670302840),(39,100067303481398),(40,7261716728910819167369514036420638),(41,136352328237113),(42,1026944423052140701),(48,1892466),(49,1035928528602734689),(54,1761394),(55,1040434330005020807),(57,102816283836462),(58,1116998271308333089),(64,1121528812326428718),(74,614090803336751236849337630864),(75,950359589014364275),(77,4624926718781908451817054773846159),(80,14362001441),(82,19647110820264355939172366),(85,123158187483160),(88,86871082803233),(89,708186330525489717430808944659),(90,932344090925940851),(92,510087819961685794521800114310),(93,12214755382),(94,465561775529117575319551556915063255744546),(95,155185875094005305429377127046687840534551),(96,1026944973747470510),(97,277330306792439746886575341625),(98,132506654728365),(101,132502896615590),(102,14765605011),(104,8892357580805170086086),(105,1085491219147391136),(106,8892393620045468876967),(108,11437526291493953937430),(109,8892371086655310094505),(113,770202957992124550),(122,1581239),(123,117659959279767),(125,1117025214175502509),(126,75264044999739153071734929),(131,123615100178952994481725446),(134,596754806382429116039723049104),(136,123149664657432),(140,6899870498173819601010),(141,557139514502165181710097055882),(153,460550267830307604527801688089),(155,279803767063804708592002768913),(156,15503441950),(157,114363102060679),(158,7600878292668978028559),(159,614090803521236674385374011439),(160,8412584595705812050080),(161,123709018079389),(162,1116994968142667834),(164,1035941176475836487),(167,2039922),(168,117659958239255),(169,1080963973643952151),(170,1080969475833340078),(172,1085491219214500000),(179,255044967790932804960025493521),(186,510089633497998177354876575759),(187,58034195383254618657267743),(188,86871888371745),(198,1035913683047817277),(199,14429978688),(200,7896116294039060602995),(204,20106906153538239719257918478580187158),(206,36573585072016539659739153),(216,124258371403944),(217,8265136746105329164432),(220,282270278373146871828672757766),(222,91819019944070),(223,94018043199622),(224,86743637538542289527496718),(225,124804368777350),(226,277330306866150144393750085666),(227,14647165183078376472610),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,23757471843),(239,557137702810698355130053640336),(242,136902151151776),(244,1085468127255675049),(245,92919940833326),(248,824254950284402785),(250,1026934527917342874),(251,1035927981128999046),(252,8892371088854668927135),(253,3691241495),(254,819741997291266071),(255,16107626608),(256,56523997470041351514079371),(257,9150454357554413961372),(258,11806758476516061282336),(259,93998447105074394709819430),(262,1085491219147604110),(263,12986944724889504055321),(264,12483739702),(267,8597119583838905966732),(268,824252750724522122),(270,1342104577746755594),(274,1116979575516766238),(278,102816082632846),(280,102816082485383),(281,91277921235013572783104045),(282,19647258430245742634549270),(283,86871888756769),(285,106115422830749),(287,918831641232777354),(288,131956563468463),(289,544755278406032920444406988938),(291,130302598029450),(293,62569253788949747051257990),(295,136895842115635),(297,8855473096552094556231),(302,1499250),(307,1085491218207735953),(308,4612231018311381049395),(310,12618117929805699014681),(313,4868335442579211600109618395873439),(314,15200959386078618779680),(315,1040445325121503367),(316,102816485367922),(326,1099002567986659442),(327,9150449851753615007760),(328,8892357563211104788625),(333,72542670471373348159217836),(334,106115422871725),(335,1008923972597653593),(336,842271545871089778),(338,11289920815357093109778),(339,124808731189362),(340,36572035410387666330664985),(341,15235440754),(342,15235178610),(343,8892357587952532553888),(344,102816350888050),(345,106390084357094681826557981),(346,819754100241612915),(347,9150449853955188408377),(349,34155954825249060334985233),(350,6957173539756478022558477596229657),(351,102266796138550),(352,6899902026121064046707),(353,1035945575999725768),(354,510068777055412806015280078865),(355,14295916658),(358,66498742218955219549765772),(359,134702725021810),(361,1085494515534741673),(366,824246153520504977),(367,6899906538516784431238),(368,14161174642),(369,842273747041992855),(380,103375628089502813068115986),(382,188030850195478),(383,8486213928416270622745),(384,1117019165787865203),(394,13892640849),(397,118211057238130),(398,131956563632275),(404,11806208973589243494429),(405,15436898419),(406,7084252354570109820987),(407,10604142622),(408,842273745968128114),(412,990909579994415219),(415,111063224967282),(417,102815679758382),(421,888878731603387024313852297264),(425,123709421101171),(426,58337570698438026057629811),(428,6899902034917157068915),(429,279803768576604373966018437152),(438,9150395803062139527283),(439,14794739153262386675778),(444,31132238202052500856758289),(447,3579060206902842753046),(449,616564265563687257995042103411),(450,127007150391410),(451,1544765462204956694),(452,6936818044912748806259),(459,1523827),(460,1080974973257072754),(461,869297544567799922),(462,136128400686889749762659555718424179056646),(464,14362435699),(466,124259176915059),(468,1040437629345456297),(469,125358889885900),(470,9150242661980829327447),(471,125359158263965),(473,109413622014098),(474,87971601817735),(476,963873134192189555),(477,963881383482187891),(478,132506520920271),(482,1035945575932084363),(485,120960373203059),(486,842273747041992818),(488,6899902032168378056819),(489,125359493865611),(490,34156139261164601313984526),(491,15168282794),(492,123159664599129),(493,1026935627563204762),(494,36574175471421784959795225),(496,132505983983792),(497,125358218363022),(498,1080969473349263407),(502,8338874180054748971122),(504,13893181582),(505,864776896872423488),(506,136354474958935),(508,1013430875927601309),(512,131956563747018),(515,15101214925),(516,963881381267652723),(520,2398324453952106733582),(521,68915893008025859866706034),(524,927847086958428193),(525,8412683688093565460615),(526,1026944424327389391),(527,837736058795597913),(532,1085492869623087313),(533,1026944424327389329),(534,1085492868750647441),(540,134152969150578),(541,564565040851817687274948190322),(542,968376735967207559),(544,16712040618),(545,1522279351851835410),(547,7121285481800144216198),(549,8375691107008301490310),(559,14430060714),(560,36574286124867380379582496),(562,927843788423290895),(564,136355885293748),(569,1695927),(575,125358755668122),(577,1049465169229701254),(580,710652543034696574494954684448),(585,16175087821),(594,96718677764131256539545629),(596,1080988169074720955),(604,8276094665860160089353458796740640),(615,9187505493128194007185),(618,12987052816778589241376),(624,554661819595834264948295598105),(631,136355885326525),(632,113809252499590),(633,1859799),(636,37480722217142522764345388),(639,16175112400),(641,8744783628215493673102),(644,13892771987),(646,108202698242195238399959087),(649,8412584595705744941216),(650,103371643899028217363316815),(653,7453254805987469115526),(654,4464630027627306311705),(658,299615645461810701747874029590),(660,11437274089914821189654),(661,130568453148416927244681254),(666,8892393607402762928297),(667,26297162157928485549760526),(668,932325396946477086),(669,123155772309537),(670,4464580488031405129753),(672,12483428368),(676,8486434621845811880075),(679,467997858884264306003884032134),(680,100952906554882888905129998),(681,2398328957001978265617),(685,131957301805228),(688,125359158403281),(691,299615645461887276137289482254),(692,8375664084311025746090),(695,8892357563211104788655),(696,1049465170840576134),(703,931039112868091517959456620582),(710,596756014607177867081553363110),(711,255044967790932804961032200217),(714,102815478431790),(717,257522661221303457866307723295),(721,1080969472007086127),(722,10588822942266880737311),(723,8855365002462174257199),(724,19647258430254539801411598),(725,5030631862445306370962464950312992),(738,849285203524070375709834149968),(740,131956563484842),(741,255041945144283810672975011862),(756,1080987069696835665),(758,14315123789751604543522),(759,2312442300355490579888528234397714),(760,12885844032),(762,15089887040847405711394),(763,3449143),(764,106115422855322),(766,3547439),(767,1026934527917252765),(769,8264843959344669401113),(770,3547417),(771,129757540212911),(772,1292558934397468686),(773,15436562534),(774,6641625096039064371233),(775,3383583),(778,3514655),(779,3547423),(780,1013416031379906705),(781,132506990485703),(782,8892172917275381571719),(783,963869287847886934),(784,7084391993653597536410),(785,3186987),(789,2629935),(791,3481903),(794,3186995),(795,12618009843414642122777),(796,932341340871843987),(797,120959836577951),(798,3383607),(802,3547447),(803,80273610948675),(805,851283145722814619),(809,3547457),(810,72846193360505497414140073),(812,4317051569790614134802),(813,102816082608270),(815,711649014735487006),(816,113643491678320666228826199),(818,279794095989347741577211330592),(819,1080969475833340048),(820,4178651781483321457139046485983264),(821,3514703),(823,3187027),(825,1035908187906162790),(827,13208413754460270772294),(828,61056435924611024069853206),(830,8892375604000980672727),(834,12987052816778924843040),(836,60149335686491133622616095),(837,1026919682631098536),(838,12322888959833724805194),(840,1080944184179867760),(843,8412557569709665673355),(844,8486466157489234174016),(845,8486371564852415193233),(849,15532703509395867631641),(850,120960172122269),(852,11142297321521979711530),(853,1116972981198831736),(855,106115422896285),(856,927808048926761015),(857,9187505493132019638479),(858,34155991763778151360233489),(861,117659959279639),(862,1026919683100868776),(864,1896081971361808440),(865,15033327712),(866,842273747377578119),(867,106114751733806),(869,963870385950048399),(872,6936818032266620067982),(878,4464634531228745654297),(886,67705232969259177191153689),(887,6641602578040792817697),(911,1035951623716331725),(912,14564368591),(916,927827291655610446),(917,9150670557827942711496),(919,74961665921321318558793817),(921,96722920708922994317451296),(926,1072180897788982561040507330582),(945,819735405792378934),(947,102266662387880),(949,864771402066083904),(951,927821796849270862),(952,1013423729169129617),(953,14315123807345938333762),(954,1008886590141939808),(956,23879015370781403396653070),(957,824246703410593939),(959,102816149790862),(961,123617277192009961460531234),(963,98967590600828),(968,1017916331868397722),(969,68177841561655),(971,7084346957107501006992),(972,819742553758736438),(976,6973693518111768363158),(982,511841506800300719987525046715560516452374),(994,8265105217604838694970),(1030,95662813470735),(1032,7084369466306188484638),(1033,11843354684208932642848),(1045,1035926881885814886),(1050,1523813),(1062,1035914782559445025),(1065,1013430876934512797),(1066,132506721067057),(1068,3383655),(1069,2629919),(1070,1445673074652561430),(1071,2548015),(1072,9150621011627119288416),(1073,1117019166458298457),(1074,8486047271590759768153),(1075,10551785325185745502233),(1076,106394622792125094088638496),(1077,1085492868750647503),(1079,3449209),(1080,299615645461891771489036132384),(1081,8412728728486946496671),(1082,3383599),(1084,36574286124867380446691360),(1085,299615645461932311582263738393),(1086,36574286124865180886564896),(1087,12986944725439260139551),(1088,711647914283884559),(1089,2892063),(1090,7121168360166916481039),(1091,3088695),(1092,36573843430029008950460454),(1093,1117010367546597430),(1094,102816283967647),(1095,3481959),(1096,74961887183172657987985472),(1097,14765670607),(1098,1008893188418838559),(1099,932356185352691847),(1100,123709354016928),(1101,136354475982937),(1102,11806425149669892284448),(1103,14206428078128464511811598),(1104,1022573837773095336522956595222),(1105,871584749322576784880501506073),(1106,770202401591640094),(1108,1008911880251637793),(1111,7932924206644854997131),(1114,10551974489564368805902),(1118,8486322025807343886504),(1119,927828394523099279),(1120,282270278373169389826809610246),(1121,3514721),(1122,9150449851754554531870),(1123,3481935),(1124,16107069552),(1126,24181431311148993462222862),(1127,1292586425543950368),(1128,10551929453568162258970),(1130,80273610948732),(1131,38219483530618670629929661365341126678),(1132,1026944424931369167),(1133,103366643679391),(1134,34154552733070276633559054),(1135,932356186829086879),(1136,1932097572362125344),(1137,1445722008624758840),(1138,2629943),(1139,19647073926779507122053142),(1140,2810167),(1141,195611453197918226425913270294),(1142,3449175),(1143,2810143),(1144,26599578080260235488083990),(1145,3383639),(1146,3088727),(1148,151046518514938761147261861910),(1149,1292563332980850710),(1150,103366643761311),(1151,12359863512773765292057),(1152,16643981427),(1153,9150666030035837517881),(1154,299615645461932311582196629529),(1155,2892119),(1156,9150593972441799458873),(1157,102265050898493),(1158,932341891634380959),(1161,102815008735374),(1162,7084265876919165763648),(1163,102816149790886),(1164,842269348257251467),(1165,129755929600175),(1167,824246153520488583),(1168,118208238706835),(1170,3383631),(1173,1017924578943811722),(1174,96768432914478),(1175,26599578080260235488075790),(1176,8855365002463449587776),(1177,123709354033359),(1178,12483526684),(1180,13208413754460270542886),(1181,19647110820264355939139598),(1182,136351656190009),(1184,2039994),(1185,14508844000472858901004302),(1186,911198830801286066893874798640),(1189,3481969),(1190,102816284008602),(1191,1026944422649266333),(1192,136351858475181),(1193,11806208971939372072977),(1195,968387732895285383),(1196,851282596570955932),(1200,102816753819802),(1202,1116979574979878942),(1203,31131869222130632009891854),(1205,13872496542762679066649),(1206,1116979576859156510),(1211,57128054056024804384047118),(1212,8486466158039661658246),(1214,8486430115490425069607),(1215,1008918480274292890),(1217,68173412163607),(1218,819708462119526429),(1219,120960373448863),(1220,972895731106103367),(1222,869298093987979421),(1223,13872496542762075086873),(1224,108202661326189092844003375),(1226,932333094467453063),(1227,968384981230633102),(1228,15167873163),(1230,13893157006),(1231,72846488503903778604712080),(1232,15167774859),(1233,96718529974000387191210001),(1238,2040035),(1240,118211057508499),(1242,19647258430258388293386262),(1243,120960373448851),(1245,120960708993171),(1249,1085497268072218825),(1250,8560329705973257412745),(1251,1013416029702013078),(1252,8486430102296889712670),(1253,968361891486376071),(1255,720663361620656174),(1256,14094557338),(1257,842273747645841542),(1258,869298093920878737),(1259,87421711687819),(1260,6936818045460759527558),(1261,3449191),(1262,1040449725315760270),(1265,936862535503962271),(1267,118208171499662),(1270,1026944424662982860),(1271,1121521666642092236),(1272,125359426871496),(1275,14094393483),(1276,106115020226720),(1277,123709018054801),(1278,9150454358654328406176),(1281,819690869933482013),(1282,1117016417008984224),(1286,123709823721632),(1287,1035858154019414040),(1288,1013397337668722827),(1290,13960339654),(1291,12986944727638752886809),(1294,14094540954),(1296,1013430876196315281),(1297,16926990841650492131688462),(1298,11806479192865420607517),(1299,36574286084320138514333728),(1300,103366643826847),(1301,1022428728394137754),(1302,1022432576684834975),(1303,1085497268139204777),(1304,34155733486843123370377230),(1305,29319698144468883111936022),(1309,869297544366366874),(1311,87971601817742),(1312,15168037003),(1313,869290946491195534),(1314,136355885252797),(1315,8412526041763293757582),(1316,26599578134303431016497166),(1317,26599578080272879938953242),(1321,29319845686869884500394006),(1322,34155991687204313848086545),(1324,4464548965583463874585),(1329,869291496448458889),(1332,34155069322960886986653713),(1333,932332544376094859),(1334,1040445877025063113),(1335,1026944424931295389),(1336,1085481872358973600),(1337,3514711),(1338,132506252337287),(1341,115462278439071),(1342,131951194357894),(1343,3579060207452397232153),(1344,11437373169657520209951),(1345,36573843362462369485094944),(1350,10551929453568162258958),(1351,102816485294234),(1352,131956563632332),(1353,819754099772031030),(1354,792729753094414482),(1358,1085473624813813926),(1359,792729753027223687),(1360,7626953570371634206016490371997718),(1362,123155906691105),(1367,34155991687204313848217632),(1368,11806353092076122865689),(1369,1085473625686147217),(1370,1013430876934512799),(1371,2908499),(1372,1085495067505336465),(1375,103375628089503363965288518),(1376,1085463728873529489),(1378,4868332964280764831693917704011823),(1379,103366643802266),(1383,1008923428546789520),(1387,12618036865563303231567),(1388,8486322025257252274310),(1389,896312544523829383),(1390,1085463728604979342),(1391,1013397337870123150),(1392,1013412731167154318),(1397,29319698112943136232964110),(1398,1013430876330533009),(1400,7121294492848293650486),(1401,109413622153383),(1402,7637771781922016583734),(1403,869295894964723857),(1404,1040428282691272873),(1405,103366643761299),(1406,117659959222411),(1409,846779545021571226),(1411,864795044317855900),(1413,98416425255046),(1414,100949106403997718168330257),(1415,788210208669253766),(1417,131957301944492),(1418,968376734960574611),(1419,255042247670909137507758366745),(1420,87971601719435),(1421,15168299178),(1425,1080988167933608090),(1426,116009148244110),(1427,1116998823077904544),(1428,8486511180284925698087),(1429,1049465171377447046),(1430,93469629595694),(1431,927828394320977935),(1432,12322888959833724805134),(1433,34155733468823776722681870),(1434,255042247670909129261354000398),(1437,15101173914),(1441,26296202859679909463449614),(1444,131956563591322),(1445,7600923336362504347663),(1447,1950152650117210126),(1450,8412584591307564245127),(1453,788217906391597191),(1454,8412526042313250930856),(1457,810742502202261534),(1458,864790096045736000),(1459,7084337941660231131200),(1460,864791740279365696),(1461,7084391984856363483200),(1462,111063292403859),(1465,102816753819818),(1467,842269349196808334),(1470,8892375604000980631728),(1471,614090803521236687582734696504),(1472,864791189852258327),(1473,69520060742900351029821599),(1475,8412728728488221335697),(1479,510083890325488161882828259462),(1480,510085402036187522577743298694),(1481,13960339527),(1482,6715263390865646919705),(1483,435806883542358030672054009992),(1485,124258371461295),(1486,8892357570358467223712),(1488,96768768532615),(1492,74960522097089058780217500),(1494,12987016787981905813536),(1496,819741997962567710),(1502,120960373448861),(1505,12483543070),(1506,1008892086759727135),(1507,13960339598),(1511,132506319282349),(1513,846779546430816403),(1515,10335526995),(1516,7121262966551994310710),(1517,1026944420837302426),(1519,7600878300365559554063),(1520,12987016787981637378080),(1521,837769590141607959),(1522,927820696397815889),(1523,102265185525790),(1524,96768768458791),(1525,14362820694),(1526,16175112368),(1527,1035941172315086919),(1528,1017901487387525259),(1530,7084252339176946802713),(1532,1117019159747502185),(1533,869295895300268189),(1536,279803768576640410460558196758),(1538,131956563345578),(1541,8412584591307564245134),(1542,1116991675178483832),(1546,68915893012529460567990440),(1547,103366643605651),(1550,124806650757288),(1552,8412557571359201657000),(1555,8412557571358597644445),(1556,842269348726972551),(1558,483352),(1559,1085495068646301872),(1560,1040437628540108969),(1562,9150620988537844391975),(1564,842269899086971035),(1565,9150512868060786516039),(1566,12322780866295170981919),(1567,11437373169657520111647),(1568,869298093987979409),(1571,11806425149670160719904),(1572,123158188507169),(1574,23878056036510077672480790),(1575,15033909344),(1577,106113543676046),(1578,869297544030847121),(1580,1013416029702013070),(1582,8486322025807343861928),(1585,932332544376094855),(1588,96768768483467),(1590,14765645971),(1592,13960339591),(1593,106115422740637),(1597,8412728726285708402833),(1604,1085495067035623600),(1606,11807033199941621514272),(1607,2398324453952576544793),(1608,68176230752287),(1610,124258841370826),(1611,9187505493131415617696),(1613,1085491220019667089),(1616,13557440685),(1621,62264144290641435446140966),(1623,871584748658485019619367772192),(1624,7084391996402779259034),(1626,26296202859679909463449626),(1628,927827290380312637),(1633,819734301381173264),(1634,1121528812259319953),(1636,942104),(1638,10551893420373096783894),(1639,86441406191725022686732313),(1641,98967590600819),(1642,23878683284360327426474001),(1644,105563720744993),(1645,279803768724178326555694850080),(1646,299601136580997818180438376462),(1648,11843201539279130247199),(1649,37783396393906147640672288),(1650,16107651184),(1651,9150593984536695742522),(1652,68623707732133345900019043124610875426),(1653,13208332681419566997542),(1656,9150512907648506642489),(1658,1008911880251736097),(1661,16644522104),(1662,1008893188419584033),(1663,7600896314764337471503),(1668,864776898683871263),(1669,111611772813446),(1670,16926990787607296603275286),(1673,869297544030838929),(1674,123158188392481),(1675,136347764138073),(1676,896319141929336967),(1677,13825949774),(1678,1116978477548707933),(1679,927842136874475591),(1681,117656066465881),(1682,279803768576604378913216659487),(1683,1121502421430018193),(1685,12886425664),(1686,13825368142),(1687,29319845682389375690997777),(1688,1523895),(1690,12618117929806504124441),(1691,14362239062),(1692,1117010367815032890),(1693,124258371461259),(1694,1523736),(1695,11179235872605787774993),(1696,824246703410520199),(1697,1017924576259162246),(1700,1292580927314640918),(1703,711654511353274393),(1706,299615645461891771488432029721),(1707,39881505303169422041218592422609936416),(1709,7084207325725359808569),(1711,842273747377537171),(1712,1013428676904624273),(1713,1035942827086372998),(1716,1121502421430042769),(1718,8486322008206566809616),(1721,86441110935733452277014553),(1723,8855473083357954695207),(1724,837722860897443871),(1725,1013428676904345745),(1727,299605367821352953635194265625),(1729,255039526444008785631066185750),(1731,255039526407083772286255489046),(1732,10551893412126692392977),(1734,123314123386405014953541657),(1740,1026944424931369105),(1741,842260552030011537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546734 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e44dd8acf09a1 0x16ec0d281bd0906 0x2b0454e8697121a 0x9042808289173a) (w 0x2a3c225860707ae 0x10f41138c73088e 0x345c413444781ea 0x89c1e88118889f)) (q (w 0xe442b88c8888a3 0x16fc3b14455890a 0x115c6af804e88af 0x1882027c129087a) (w 0x51c1958607048a 0x46456389bb0b76 0x4a4223843d162a 0x10f402782d108a2))) (q (q (w 0x1f4100404f8252 0x4a402788af1232 0x1f41148ad8809f 0x3d435d4005800a) (w 0x8a647d81608403 0x9161bb83bf0671 0x1e9a19ccb950e05 0xf7c166443d9406)) (q (w 0x26c12142cd86f6 0xddc24e846b15fa 0x13a456f8169059a 0x67c08a84c707f2) (w 0x349c5788c408137 0x5fc0cb87410f4e 0xb3603686ba8487 0xf7e3a081730e05)))) (q (q (q (w 0x2ea21fcc9850f5d 0x139c5c38463130e 0x1ebc0b887b301fa 0x111e39187030316) (w 0x111c139c2730421 0x326c57684e7093a 0x1c0c0c587af170e 0xce439181710f66)) (q (w 0x111e39183df0e46 0x111a1fcc3f90e45 0x325a228c3f9098a 0xfe422387b31b32) (w 0xca22bc17108a2 0x11be4f884c30862 0x27e422b8951060a 0x111c0b887b306c6))) (q (q (w 0x9ca182c45107f2 0x127c053807902e2 0x35ec218823f0762 0x5c43d989f11632) (w 0xa6422883f9088e 0xf7c3918339060a 0x29e391843d0e46 0x1e9c0be809b0e81)) (q (w 0x26e05387b30e06 0x1ecc04d80550421 0x131c273409b814e 0x8fe04d80a702e2) (w 0x90c4fe833b0421 0x5c40ca86e117b2 0x8fc3d781970f4e 0x263211fc0a70e06))))) (q (q (q (q (w 0x5fc3d387410682 0x8fc38180a7032e 0x314c04c814c8487 0xd045fd82cb022a) (w 0x90c3d386e10e82 0x1ebc0cb819502fe 0x8fc38180a702e2 0x53608a8bda8133)) (q (w 0x264263809b09cd 0x31ea04cc171014e 0x15845de409b8352 0x1ecc04d842b08c6) (w 0x29e0d481430422 0x50e26386a50421 0x1ecc0a6c19f0299 0x8443d9894e833f))) (q (q (w 0x183c13a8788847f 0x1b435d8d890aa6 0x2640a180530f56 0x2ec108819f0e82) (w 0x6ac3d380a70dc2 0x29e05d814f047e 0x50e0d3833b0825 0x2aa0cfc0530911)) (q (w 0x87c62e423f832e 0x5e43a6421f839e 0x65c3014179912a 0x90c5fa87dc8487) (w 0x63c20442438156 0xf4410d88cd076e 0xf9402c801d0252 0x103c5b3878d0aba)))) (q (q (q (w 0x9ce48a80710dca 0x16fc3f185670fb5 0x9cc2d985bd0fd2 0x1c437283e5081e) (w 0x1e3448a80590aba 0xeec1e6427396ce 0xe1213acb6b0b7e 0x2dac023804907a2)) (q (w 0x1dac024804704ea 0x63c3ed42cb84e6 0x1e9c16587e30576 0x12402386e504ea) (w 0x1e34139876b00d6 0x2b5a023cb67122a 0x23cc2058ce908b2 0x1ae03681508093))) (q (q (w 0x9820a8c59d0db9 0x1b42130c08303e6 0x9ce0908afb04b2 0x90213ac2ef0699) (w 0x984125851903f2 0x16f404482270cb6 0x92e57e891883f3 0x29f214dc2890535)) (q (w 0x89c32d827304c2 0x3d412582890536 0x58c563424b8efe 0x3052139c28906c2) (w 0xa245f682730752 0x9cc225824084e7 0x23f2125c24b0106 0xf2a12ac91704aa)))))) (q (q (q (q (q (w 0x25c0638169028e 0x2a3c19283d1068e 0x95412585bd0252 0x643104255844e) (w 0x23f412080b917da 0x7b403b80830a32 0x7e412a825704b2 0x4a431040198496)) (q (w 0xc641308b0e8173 0x2e20f6c121024a 0x138438841f9867a 0x2d941b68c0d148e) (w 0x7e41a38ae1045a 0xc9c0f6816b02e2 0x7b4089802c83db 0x6612580190172))) (q (q (w 0x1faa016c0310b5e 0x53a05cc90b065a 0x75c0e981d919a6 0x75c0e98cd283db) (w 0x5d446641f983b2 0x10d41fe82630f2e 0xdd40ec872b17da 0x7b428081d703a6)) (q (w 0x5d640080310436 0xc40f1853d0e21 0x5429087670c0e 0x7e4030806d1056) (w 0x20cc28084fd05a2 0x7640eb81d303da 0x1ecc669825c8497 0x7640eb81d30496)))) (q (q (q (w 0x181c1db81748497 0x174c03081b10a8a 0x1e1c28084fd0ece 0xef40ec81d703a6) (w 0x9d20bac24b105a 0x1b4161424b9026 0x102c400837503f2 0x20741fe84ff105a)) (q (w 0x334c030425582ea 0x75c0e9825504af 0x76412b425583b2 0x200212bc1d703a6) (w 0x6c41e083b70d1a 0x1cbc26d8683124a 0x20ac0fc806d0c3e 0x207427e825504ae))) (q (q (w 0x7640eb81d302ea 0x177c12541b183da 0x2d940cb871083f3 0x27f419d876684ab) (w 0x75c07a81b102e2 0x76437781d903a6 0x5d440e81d703a6 0x74c0ec82550362)) (q (w 0x6c40ba881d03ae 0x131c5de417583da 0x8403f84f08363 0x23d42e741d38192) (w 0x76614f884a83af 0x2e605c890b0f7d 0x3de240847301ed 0xf8a0f6cd790e85))))) (q (q (q (q (w 0x3dc0e9825582ea 0x3dc0b2899c83a7 0xa4278416583a6 0x3240e9812702ca) (w 0x155451740f781ee 0x5d41bd4165842a 0x8560ba847e83a7 0x27b212bc1750839)) (q (w 0x5d4214425982ea 0xa6e0ba89ee84e7 0x32007c175001d 0x5d4004400d82ea) (w 0xb0e0ba83ae8013 0xf6a165c1750d65 0x5d435e430582ea 0xcb60ba8b548633))) (q (q (w 0x236219cc1750855 0x5d4435434182ea 0xdd60ba8b7c86db 0x302a1bdc17516b9) (w 0x5d461043a982ea 0xeee0ba868a875f 0x7d2068c17501a1 0x5d414841f582ea)) (q (w 0xef60ba89f08523 0x10b21e5c17514dd 0x5d452343db82ea 0xf8e0ba8b8687bf) (w 0x17fa1fcc175184d 0x5d45ed441382ea 0x10a60ba8b9c883b 0xf4a0a0c1750281)))) (q (q (q (w 0x5d432a43d382ea 0x106e0ba841a8857 0x21ca216c1750b19 0x5d4281443d82ea) (w 0x112e0ba894e888f 0x133a228c1750cf9 0x5d42b7445782ea 0x3060ba80c088c7)) (q (w 0x10ea238c1750a25 0x5d41d5443b82ea 0xabe0ba82ae8757 0x15207ec17501f9) (w 0x5d4237405582ea 0x26e0ba809a88df 0x50a0a6c1750299 0x39406c414382ea))) (q (q (w 0x5d64848a8081b3 0xf3c07f839d0201 0x22942e9839a873b 0x2d8c3a182490eb6) (w 0x1c22140c28104f6 0x54438443cf81ca 0x16ec3fc87ef0ff6 0x54603083690b5e)) (q (w 0x109c21182891a29 0x5b4323813b1742 0x11f604481710c72 0x108c24a8a330fe1) (w 0x35c09d870907fa 0xd9431c816d0c8e 0x1f5a09dc47d0112 0x15e4131828906a2))))))) (q (q (q (q (q (q (w 0x136c2e783fd0a3e 0x23cc32986830d7e 0xd9424784750cfe 0x23cc01f447f86d2) (w 0x69438487d704da 0x4ec23f87f10846 0x140a787f908fa 0x4ee0a882d106ca)) (q (w 0x16423ec10304a9 0xda41b2853702b6 0x10ec1b6436981d6 0x196c1e08bc712f2) (w 0x1fc414480d286db 0x1b9c0c081830fae 0xda40b8836d00f6 0x185c3228c3f03ba))) (q (q (w 0x1d1c07582fd0cfe 0x34e3f781510276 0x4ee3e085d50ff5 0xfbc0ee80590cb6) (w 0x19ec32288c705b2 0xd9c1b282fd0cfe 0x1fbc06987ed079e 0x174c3fd40d380da)) (q (w 0x1d1a069c0d30307 0x954373812900b6 0xff41f487ed084e 0xbf602c836706ca) (w 0x1fb461e89130e8d 0xd9402c82fd178e 0x22343a342fd86ce 0xcac03687ef01d6)))) (q (q (q (w 0x1fb410d83c10a96 0xd9c17e83ef04a2 0x35c151869f0cd6 0x191416a813b05b2) (w 0xdac28786a10bfa 0x34c3c781e306ca 0x1b2069c1510fe6 0xbd4384413b8306)) (q (w 0xb560c1814e82a3 0x34c16a81510ff1 0x1fcc33b87f881a7 0xdac1b28061029e) (w 0x29cc136870882a3 0x53c0a887f90d3e 0x34c3fa87ef06ca 0x34e09d87fb0ba6))) (q (q (w 0x2e6a09dc5d700d9 0xcac12041518782 0x34c12e87a885ab 0xbf602c8a3e81a7) (w 0x6f2069c18301a5 0x7bc52082df0256 0x157412083968307 0x2f4a0dec5050656)) (q (w 0x275c3b542df867a 0x15da19ec2dd123e 0x1e8418f436587b6 0x17342cf81c486cf) (w 0x8ac1e841c58b9e 0x81c16c4369825a 0x24045fc8cc905ea 0xc40f188c90b62))))) (q (q (q (q (w 0x20fc1cb832b0482 0x1ef42dd80d70ba6 0x5bc3ad42078ba6 0x19ac1288c3d00b2) (w 0x24e4350869f0bfa 0x2c8c1db89010436 0x12d4405837d0b62 0x20fc24389d1090a)) (q (w 0x90401888c90ba6 0xdae1cb85bb0656 0x94437c8bf91a7d 0x86c02c80710b62) (w 0x113446483d102de 0x90401881e306d6 0x16ec41f83970656 0x14aa1b6c5d30f7a))) (q (q (w 0x86c12885fd0f26 0x16c4591890117f2 0x90401881e31192 0x174c41f83970656) (w 0xc41b6875b00d2 0x16ec1cb832b0482 0x202a1b6c5d30f7a 0x113446a836d042a)) (q (w 0xc40f1820706d6 0x20fc1cb832b0482 0x81e2e987bd0b76 0x2a441e08c9518e1) (w 0x1ce4433871a86d7 0x94410d83d686db 0xcac1b686130c5e 0x174c2dd883f03c6)))) (q (q (q (w 0xdac40580690952 0xcac12080310ba6 0x2f121b6c3970b76 0xdf43bc817109ce) (w 0xedc25684ab090a 0x47c081848706da 0xc41b5880b00d2 0x1d6c2dd832b0482)) (q (w 0xdb62e983970252 0x276c28585b117f1 0x58411486110b0e 0x202c034836d01ae) (w 0x4a446a875b06d6 0x78c10381030256 0xe5c46482410062 0x1ef42dd883f0656))) (q (q (w 0x16c448042078ba6 0x78c4058d4f1afe 0x84018899d1992 0x16ec41f82310052) (w 0xe5c094875b023e 0x26243bc40298ba6 0x86c2a583b7095a 0x574309862f04a2)) (q (w 0xdb608181e300d2 0xa142428af31a31 0x89c5cd8a95095a 0x5c41578bc4850b) (w 0x121422280d0879f 0xdb4405838b0782 0xa41428031079e 0xe5c08f81290eb6)))))) (q (q (q (q (q (w 0x174c3de883f090e 0xa62dd832b0926 0x113a142cd7f0e35 0xa140b883cf083a) (w 0xcac24985b11202 0x78c01482151016 0x174c3de85bb107e 0x1fac4e3844e86db)) (q (w 0x240443a86491346 0x1c42d882510df2 0x5bc0b8821b00b2 0xdb43ad816907a2) (w 0x16ec41f839703c6 0xdb601485d30f7a 0x23aa1f4c22707a1 0xaba213c17d05da))) (q (q (w 0x86c227889f02e2 0x109c3f583550b62 0x33243ad880b00d2 0x35c01080f304aa) (w 0xfa401881e306da 0x20fc1cb88d50052 0x81c24985d30f7a 0x35fa014c5bb0656)) (q (w 0x16c451d8901079e 0x33243ad84270fd6 0x202c06b80ef018e 0xe5c095844d13a2) (w 0xde43ad42af8ba6 0xa5437c8b910fd6 0xc9c66982918522 0x14fc1928323151e)))) (q (q (q (w 0x15c41d1861b0af2 0x78c15784850722 0x174c41f84870492 0x16ec1958493179e) (w 0x113425a89d1000e 0x23214ac3970256 0x8b42bc83910866 0x1046698463090a)) (q (w 0x25343038a8f018e 0xa54018804f044e 0x1c095844d13a2 0xe5c1038bcf0052) (w 0x1ef42dd832b090e 0x2c1b440298ba6 0xa62df83970052 0xf842bc8d630909))) (q (q (w 0x1514120804108c6 0x26ec22685bb0656 0xfa454780c7000e 0xf042df8397129a) (w 0xa441f08454840f 0xcac41f8bcf0f0e 0x25c00389bb0b76 0xc9454783d1018e)) (q (w 0x174c2df87bd072e 0x81c01883c1078e 0x81c27985c8840f 0x78c1424207864e) (w 0x292148c3c11016 0x1be43f5805d127a 0x30e414582630512 0x24041e782910062))))) (q (q (q (q (w 0x13cc2d8883f0b92 0x47c094875b0b76 0x1ef41cb82070206 0xf0440583bf0b7e) (w 0xaa438d405d8ba6 0x16c418f89010546 0x23f43ad85bf0f7a 0x47c39c810300ba)) (q (w 0x263a103c5d3072e 0xa46308858310de 0xe5c02e82070645 0x219c14882a880bb) (w 0x47c09487390eb6 0x1c6c1cb85d30206 0x17602e845e840f 0x16fc3de8029040d))) (q (q (w 0x81e2d889010ba6 0x1c6a142c3cf0509 0xa142638827116a 0x1a412886310c2a) (w 0x81c25982151016 0x240427984a90436 0x16ec41f81e30b62 0xe5c02e82270062)) (q (w 0x81e2e985bf0f7a 0x268c41389c70fd5 0x21d4461864909ae 0x5c412886f90c62) (w 0x5a402c8071096e 0x4a44cb863b01e6 0x24040f182070eb6 0xa42dd85b1107e)))) (q (q (q (w 0xc410d85bf0f7a 0x174c4d881bf044e 0x81e02e83970456 0xcac249857f1191) (w 0x8564ed886f0a0a 0x854142c5bb107d 0x240410385d30052 0xa1210ac62d0b62)) (q (w 0x1ef410a828583c6 0x174c11380310b7e 0x1d6a10ac39700ba 0xa143de4137826e) (w 0x174c11380310b7e 0x1d6a148c39700ba 0x1a444286f91396 0x1644ab880b00be))) (q (q (w 0x86c10a829104a2 0x26c40df82270062 0x1741cb822b0ba6 0x21e42c18cdc842b) (w 0x12dc413817100b2 0x3cc59d816902de 0x86c01481290c76 0x26c40df82270062)) (q (w 0x81c02e83970456 0x1ef410a87eb05de 0x16c448085d30b7e 0x18b42c186c08523) (w 0xa56177825119ba 0xa5403482910eb5 0x86c2df87bd0052 0xe5c02e82270062)))))))) (q (q (q (q (q (q (q (w 0x8543f585b11202 0x1c40b742918ba6 0xa42154c0f3052b 0xe5c1138031050a) (w 0x174c2df87bd00ba 0x232409b88268523 0x21437c88a90e72 0x106c20980d1082e)) (q (w 0x202c1c58c7107f6 0xdc41bb82150522 0x174c4d881bf040e 0x89c018822b0436) (w 0x227a068c39700ba 0x16fc3de82851306 0x89c01880690436 0xf04405839700ba))) (q (q (w 0x174c64885d301a2 0x353c02a87ea826f 0x227a02ac15702fa 0x33240fe8055050a) (w 0x16fc3de8137104e 0xc403481570436 0x202c1cb805d044e 0x4de2e980d10782)) (q (w 0xff45f2809d0aed 0xa45998aeb1192 0x202c02e853f076e 0x5c40b780d10782) (w 0x1d6c1cb812902d2 0x3232014c5d3026e 0x9bc2d8824d0c56 0x271c0d187eb0df2)))) (q (q (q (w 0x5a40b88029104e 0x1d6c094821b0b7e 0x1741138031026e 0x2352014c5d3072e) (w 0xa2068c0f301de 0x4a4068816f00b2 0x17411581370eb6 0x1c12014c5d3072e)) (q (w 0x334097405d920a 0x2c3c40640d18966 0x4be02c876f0cbe 0xc432d822d03ed) (w 0x2ddc54783de826f 0xc6a0fbc227045a 0x8e41dd42078782 0x8b60e788bc842b))) (q (q (w 0xb6c61f80371181 0x185c32288d1151a 0x5ec3a2423981a6 0x2c605887070dca) (w 0x2e3a141c2830061 0x43c005800705ba 0x288412c410f81da 0x1d6c08a841c84b3)) (q (w 0x65c0be8739104e 0xfba142c1710312 0x1841db8bef11fe 0x1424064880b096a) (w 0xed40b4884b01f2 0x45402c8941072e 0x206c1688c5318e6 0x1afc5fc85ce8523))))) (q (q (q (q (w 0x114c41f8ce9108a 0x1841fe843505ea 0x212c40581d3090e 0xe5c50684e709d2) (w 0x131c22b8aed1442 0x5ec41386f900aa 0x1e14148875b02fe 0xa143f5881b02e2)) (q (w 0x1494422405581a6 0xbd441f8bef0f46 0x212c03082870532 0xb444a083971752) (w 0x11bc3c3429181ca 0x10f46898337098a 0xf043b842af91b6 0x209c37c82af0522))) (q (q (w 0x1ce46a7818b030e 0x5c414287eb00aa 0xa403640559036 0x254a02ac055030f) (w 0x33ac3bb418b8326 0x7da0c9c1b50376 0x2a3446880590206 0xa160958ce48377)) (q (w 0x1c1508a2b07d9 0xa1417084b519ca 0x221c2e642858016 0xa8646482848523) (w 0xabe12a86891429 0x12c4122844903a5 0xbb40c542458586 0xb0e0f180d88317)))) (q (q (q (w 0xc8e13a885b1519 0x1dca1aac0d306dd 0x34c083436981a6 0x2f606980bc820f) (w 0xa1b6c0d309f1 0x34c0dc400381a6 0xdbe0698d8c8373 0x6a05fc0d3017d)) (q (w 0x34c25c401b81a6 0x30e06980c286ef 0xe72024c0d30091 0x3d45b440d381a6) (w 0x30e27b80c286f3 0x7f219ec0f50679 0x12442c741fd82ae 0xce0e780328717))) (q (q (w 0x234200cc04f0031 0xf4a0e7c0eb1a92 0xcac1e9439d8556 0xc6e1e1831b0b76) (w 0xabc54683fd119d 0x12d4204839c855f 0xc6e1e1800b0636 0x12c1e1845f0789)) (q (w 0x5e21cec31b008a 0xe8e18d8127023a 0x4741d18425046d 0xc6c02283f7024e) (w 0x49c5f3411d8786 0x12c1c2831b025a 0xe8e1e1831b073a 0xf0c1ce804b0709)))))) (q (q (q (q (q (w 0x294c62743858636 0x10fc4498933096e 0x4b408180eb039e 0xfdc1fe83fb06fa) (w 0x277400a83a3023a 0x12c2a3844708e6 0xe7418d80450786 0xc6c0968385057e)) (q (w 0x31b46a1404588e6 0x33402281c3008a 0x33617a80d28097 0x1fac07a80550f79) (w 0x34e3ad871b02fa 0x93208ec05f15d5 0x59a0e7c26f00be 0x39415fc81b1a46))) (q (q (w 0x76218dc81b0e36 0x2494341887f0b66 0x134c3ad88811662 0x1fac40d840d0126) (w 0xe1618d87bd01ea 0x2494341820f0e35 0x164489439d9036 0x206c206839d1662)) (q (w 0x1ef406b8d31070a 0x13aa15fc2bf0636 0x2a8218dc4e70682 0xd9c004438585de) (w 0x7bc30e81e9085a 0xd9c2de82d486cf 0x84698822704ba 0xb5432d839685ab)))) (q (q (q (w 0x135a16ac25d03de 0x23cc461847717ae 0xa1b3c6490ca2 0xdc08080b30026) (w 0x4e35888088007 0x31c4059c3c10095 0x1d6c0c287ea873b 0xe04248892e830b)) (q (w 0x1c54129826c8747 0xd464718350877f 0x50a1e1c55503a5 0x35841de4143823e) (w 0x1aa442f82d8879f 0xf7e24f8d6087a7 0x9661de825909cd 0x1d6a0c2c185104d))) (q (q (w 0xa2c01843e19a12 0xff4461820e8517 0x9fc018420f8c86 0xa7614e803087d3) (w 0x78c4c8824f05b5 0xfbe6668030849f 0x118205fc0bf1465 0xbec6718a590bbe)) (q (w 0x1b2439e86be87ef 0x135c00b80cc882f 0x1914341810105b2 0x19fc479810b0c0a) (w 0x5e31b8a4b14fe 0x6ea066c1bb0061 0x406018820510b6 0x135a085c1f70061))))) (q (q (q (q (w 0x1a0c07f8003026a 0x19fc47986170c0a 0x18dc525892f002e 0x6ec1f7400385ea) (w 0x4d6477826c802f 0x17dc476838508ed 0x50c36b41bb90de 0xacc26d86fb081a)) (q (w 0x34f400b860f0d06 0x1c6c07a87030e32 0x6f401841f78dfa 0x2afc3378368837b) (w 0x3d413d822c840b 0xe165cd803086d3 0x87a16fc11705bd 0x6d4128421f84fe))) (q (q (w 0x9f411641b5836e 0x2eb43428808836f 0x9462d28a8c845b 0x136213ec26d0e0d) (w 0xdda13fc3ff097a 0xbdc2fa836f86de 0xe5c03042f784fe 0xef41a08a6c86ef)) (q (w 0x3a6074815e87df 0x1be2206c06d17d5 0x131c059441b857e 0x109666a86f88167) (w 0xbbc4da80eb0819 0xc34698884b0422 0xc361cb87d50622 0x173a20ac41514a9)))) (q (q (q (w 0x23e411a4417882e 0x12dc1fe839c884f 0x109a222c68509aa 0x212c3de82ef1306) (w 0xc361868d310faa 0x21e2213c39700d9 0x339c0fccce303f2 0x111e5f587d30f8e)) (q (w 0x12c421f81331a79 0x41c33a4133898e 0x30fc0a481e705f2 0x16433f863d04aa) (w 0xc8c082801b0c92 0x4cc05c872504ea 0x109c5f580eb088e 0x1d941cb830d0206))) (q (q (w 0x1e941bb87cd0fa6 0x1eb200dcd31056e 0x78443788ed028a 0x8d468686110666) (w 0x2fac07588d1196a 0x1e9415b801b084e 0x34c418687d30f9a 0x6e18685d506ee)) (q (w 0x95417080870d55 0x952082c04513a2 0x40c33c410780b2 0x6c695413382b6) (w 0x6c0be8d3c8037 0x19c074401b9a56 0x5161e784e681d3 0x5120bec1ab0839))))))) (q (q (q (q (q (q (w 0x220c0994145835a 0x79e0ab820083c3 0xf04222848f03c1 0x18442c286a283c3) (w 0x3ac5468a491446 0xb2c274420185ea 0xef2165c31b077a 0x3f60a280fd0946)) (q (w 0x1b8c392843513f5 0x5ee382817b02e6 0x8a40b0830f0c11 0xfec56d8ad88453) (w 0xf40f08d1a85f3 0xc364a0860b19f6 0xe4a191c1e119f5 0xfc44ce81d30876))) (q (q (w 0x4160f081048667 0xabe21f84b7055d 0x7da1c9c5310785 0x346c3c2829f0006) (w 0x55c41a8cfb0292 0x79c2ea894106ee 0x8442eb806d17d6 0x3d408181e7020a)) (q (w 0x175c0368beb1282 0x41607a806a8007 0x1b45f583770619 0x56c30888ed03cf) (w 0xe2eb8003020a 0x182c108846512cd 0xc41bb815701ea 0x81e081820683ef)))) (q (q (q (w 0x81c5f589410645 0xc44189810503ee 0x175c08241f78bae 0x11940f18228840f) (w 0x2faa114c1570c16 0x23b41bb813b061a 0x7dc103815b0c22 0x5fc61640038006)) (q (w 0x2f8a001cc4f0006 0x6e209dc00301ea 0x19416d82d90572 0x103201bc03703c6) (w 0x1f1c09d839703c2 0x19600189410fa6 0x1f3c032805d0f85 0xddc3e689410fa6))) (q (q (w 0x3d400187a50f8e 0x5fe19580c080bb 0x19140ad803702bd 0x7b402e40378c2e) (w 0x17600181570f8e 0x1640dccbe90471 0x185c5f5815f01d2 0xa240f3867f00da)) (q (w 0x1f0c3e380f50f4a 0x17403283970276 0x4152405d8006 0x188c31a82db043a) (w 0xbcc30885ed0bee 0x333444f822f05d6 0x78c67f8c4d11d6 0x4ec1cb805d0062))))) (q (q (q (q (w 0x1f240ab80650f86 0x1e941bb87cd0eca 0xc4a087d301ea 0xc3e3815703da) (w 0x24bc12b8b928007 0x1643828d391266 0x1c7c54883330556 0xe5c0368beb1282)) (q (w 0x1760ab800306ee 0x19617a81d704d9 0x2fac3e987051a72 0x1b45f5838101d3) (w 0x3d43d283770f9a 0x1f0c1cb813b9282 0x25043e9852100ba 0x1761bb87cd0f9e))) (q (q (w 0x125410882f5082d 0x339467d8bf91a7a 0xddc07a806d17d6 0x175c08285d51282) (w 0x524525405d80ba 0x5f42738103090e 0xc1bb81ab098e 0x6ac08489348357)) (q (w 0x22c1448c2e8213 0xef41d58d61074e 0x2f1c50a839d098a 0x22e211804514ea) (w 0x6ae02e800302ae 0x16403382890371 0x11e449780310cfe 0x1c1469c8381162e)))) (q (q (q (w 0x25041bb87cd0f86 0x4d40ad406797d6 0x8445f580670212 0x2fac67d81491a7a) (w 0xddc07a810500da 0x6ac1cb894100ba 0xc6c38f83aa80bb 0x1f4c290813a80cf)) (q (w 0x25041bb87cd0f86 0x4142ea80d2820b 0xdec54f81c9050a 0x27541438c690592) (w 0xe5c1b481570c32 0x1740b8818700ce 0x252069c3770006 0x55c0698237098e))) (q (q (w 0x5c40c380671282 0x2561bb800300ba 0x524114852101d1 0x40c3058ce519f6) (w 0x26405080eb02fa 0x61c033894101ea 0xddc001805d02e2 0x24d40b98d3c81a7)) (q (w 0x254018805d01a6 0x175402a8d3c812b 0x17404c800302f6 0x80a001c09501ea) (w 0x24aa02ec0fd050e 0x14e403d82e10656 0x1141e089d104aa 0x18e41d988de80f7)))))) (q (q (q (q (q (w 0x2561f38031139e 0x34e091850902d1 0x265404283b31339 0x92406080d30386) (w 0x11407a83c1012a 0x34e0018bc30183 0x290a074c99917e1 0xf1c20440fd80ee)) (q (w 0xd8a082c00b024e 0x42607a82891706 0x4244fc821506c1 0xc5e141278512) (w 0x2dfc0ee80fc8007 0x148438580130a7a 0x4d640288091006 0x4d4018897d1955))) (q (q (w 0x2024290806d17d6 0x4d607a8803100a 0x12624780490cc1 0x3fc16b80b70cb1) (w 0x3944c782f508b2 0x64c02487130a2a 0x1914479885910de 0x1a3c34186870c0a)) (q (w 0x12624780f517c2 0x9c0b380fd0de5 0x1c5434880e516b6 0x1402482a11072) (w 0xb0a05bc48f01ea 0x1c5407fc67f0c8a 0xc40248839077e 0x4d40368beb016e)))) (q (q (q (w 0x12606983970006 0x2fac1c0889b017d 0x1e04421840b00da 0xc09a8049107a) (w 0x192024c0d3072e 0x2fac1c0870f07b2 0x1ffc412886100da 0x34c0248821103e)) (q (w 0xe5c0308941072e 0xff40728a328093 0x9b2032ca711a7a 0x34f405bc2c311d2) (w 0x123c03281270062 0xc3058cfb0292 0x1b45f5814f00c2 0x313c06983970092))) (q (q (w 0xd1455980108093 0x3d402482108023 0x1964f180308093 0x4c07288a112d5) (w 0x58c4ce41358e16 0x39431b867906fa 0xe0405f413b8782 0x4ec4838444817f)) (q (w 0x59a09dccfb1a7a 0x182c69e854101ca 0x2fac44d813b1a36 0xc0d0839700da) (w 0x313c1bb89410092 0x4ee0d280c08093 0x3461e0804501a1 0x103c13684950b89))))) (q (q (q (q (w 0x339402e85411a7a 0x1760d280c11a36 0xc40f1853d1a79 0x524290805d80ba) (w 0x2fac3058cfb19ca 0x694060806d029a 0x55e02483970006 0xb2a0b1c2870061)) (q (w 0x55a0b3c31b0946 0x11ac08d41579282 0xf2c0418ab501c6 0x9cc104895904be) (w 0x5641b18361085e 0x4240938369000a 0x69413380f50512 0x34f40a480b681c7))) (q (q (w 0xe5c67d806d17d6 0x182c07180310276 0x55c024800301c7 0x884018411b9282) (w 0x55e11380308277 0xc20b9c1ef0061 0x7cc0184087810e 0x20e041803082f7)) (q (w 0xc2047c249011d 0xa24018417d84b6 0x1f603e80308327 0x24203bc0770061) (w 0x22401840918492 0x6ae13d80308113 0xc20dcc91b0061 0xd6401841d7961e)))) (q (q (q (w 0x7b6196803083cf 0xc20f7caf90061 0xea401841f3952a 0x80e44b803083ef) (w 0xc2103c5690061 0x30a401842159872 0x7a60f480308443 0xc2113c2490a9d)) (q (w 0x3ec01842299482 0x8e6563803081f7 0xc212dc7910061 0x181c018425f8852) (w 0x556124815484f7 0xc2142c2d30061 0x1b14018427784ee 0xa263258030850f))) (q (q (w 0xc214fc42d0061 0x31401842a588c6 0xae634d8030818b 0xc2164cadd0061) (w 0x152401841198232 0x90612080308597 0xc2169c6210061 0x10401842318462)) (q (w 0x1be03780308083 0x77a026c04d0061 0x32c01841df8492 0x7c60f880308197) (w 0xc210fc21f0061 0x9840184005800a 0x13e027803084c3 0xc200cc0190061))))))))) (q (q (q (q (q (q (q (q (w 0x54401842818502 0x60e0c1803082a3 0xc2087c249021d 0xb5401842e19862) (w 0x5fe124817e85ab 0xc2084c1090061 0xbe401840fd81fa 0x6de0db80308493)) (q (w 0x282018c1270061 0x1fc1e240a1830e 0x1240b880c080ff 0x9c0b640c18006) (w 0xae407e807714fa 0x33941ee8d3c804f 0x2c6401381e319f6 0xc02480a102e2))) (q (q (w 0x34f40ca8540804f 0x1240138127989e 0x146c0b440278c16 0x267c08a83b50a7e) (w 0x8240b2895901fa 0x424018836306c2 0x3d40c980fb000a 0x7240e580108063)) (q (w 0x5a40388123022a 0x27e458c809302da 0x123c62740118532 0x29cc0a48cfb08f2) (w 0x4406b82d90c86 0x5c414c8af705ce 0x49c00180490142 0x1240b8803103c6)))) (q (q (q (w 0x182c06080270006 0x5a2008c3771282 0x1b2c0b5402781f2 0xc60c3817102d2) (w 0x4600880f50421 0x1c84042885301a1 0xe741c68257133a 0x441e083ef0096)) (q (w 0x5c406940498236 0x53402e40498092 0x182c0a48cfb0a42 0xc024801119ca) (w 0x44071811b0142 0x8444a083770006 0x6c5e1400381ea 0x1b467340118006))) (q (q (w 0xb4415b87bf10e2 0x442024c7d30006 0xc3c332405d832e 0x9c40f180490d52) (w 0x12644e864910ea 0x1112049c0031a55 0x28c2a040c19186 0x10544bc80950406)) (q (w 0x1b429083c1178e 0xe5c6278ce50c16 0x24c17782d10112 0x12430540958022) (w 0xbbc04a817f19ca 0x21ec69e40498126 0x313c6728d1b0c16 0x126024809305de))))) (q (q (q (q (w 0x124049805d189d 0x304328404999f6 0x25617787390652 0x226044811504a9) (w 0x9d4328841f11c1 0x224032890b07fa 0x1f140fc40658782 0xb443ea806d002a)) (q (w 0x1502044c39705de 0x1a3c03d865312a6 0x5404a8445022a 0x19404485d500da) (w 0xc00d82d1072e 0x6e04982ef0022 0x15d2032c0890125 0x2a428f819b048e))) (q (q (w 0x77400f8889015a 0xff414580770592 0xafc5f780bf0a82 0x14213801503b2) (w 0x1e143058d1b072e 0x23cc102401f8baa 0x92c513864908ba 0x337203dc2ef04ea)) (q (w 0xc24185819b05fa 0xffc202807b0172 0xafc5f780bf0a82 0x78c213801503b2) (w 0x1942ea8785003e 0xe5c41a8d1b0c16 0x4416880030036 0x313c04982ef0092)))) (q (q (q (w 0x116455b84428037 0x11d42e681db01ce 0x29cc35f899108f2 0x1904321863d111e) (w 0x6c02e8092803f 0x9f200dccfb189e 0x141c13640498d32 0x192431e88f301b2)) (q (w 0x2e424a82751506 0x1b40a68d3d002a 0xbbc1cb82d10006 0x4400d860b0126) (w 0x56421a86f08007 0x24d202ec26304de 0x24c0a68d3d0312 0x33ec00d80110006))) (q (q (w 0x100402540039282 0xaba008c3c106d6 0x9544e884b300b2 0x1e468a401b8782) (w 0xd941c985788097 0x3940dd406587b6 0x2261e0840880f7 0xe1cb80610005)) (q (w 0xf840c084570df1 0x562049c1710eb6 0x1bf204ac4350516 0x275c39640a384da) (w 0x842054cd150eea 0xd6c2d540038006 0x35ec1de84e6815b 0xef41f140b98346)))))) (q (q (q (q (q (w 0x2e605c84a10946 0xb7419e81970151 0x350405582430262 0x2c2054cd1502e2) (w 0x9fc1b74095812a 0x18e0318774817f 0x2ac6a089d70dd9 0xa060c1711a2a)) (q (w 0x106c41f40039a62 0x34e183800281a3 0x38e001832b0481 0x46403983c70731) (w 0x1b1c0be821503d6 0x55c14e839b183a 0x19a2073c0030482 0x98c67a83f3133a))) (q (q (w 0x24b409b811f0056 0x94290810b165a 0x1f943f487dd0fc6 0xc0ab80e301ce) (w 0x98c1bc86b48057 0x8840be88a90dca 0x1f8c290803b03e2 0x3d40ff87e90fba)) (q (w 0xae00181570056 0xcfc1c280870385 0x55c16583c10492 0x40440a40878006) (w 0x1edc03687551206 0x5207cc0030692 0x1d34484806d0202 0x3ee00183490f5e)))) (q (q (q (w 0x8b406685e10f79 0x252c4618051128a 0x193c328860f10b2 0xd3c07c80fb0c92) (w 0xa2408f826319ea 0x5418f8325064e 0x904276806d055a 0xd240ab80e3010e)) (q (w 0x7fa015c0030056 0x102c1ea40cd837a 0x98c066881f1006 0x5f41db83c100b2) (w 0x60c2a5854d0b2a 0x7fc0ab832b04f6 0xac12e80030056 0xcac12e80868057))) (q (q (w 0x21e00183c1070a 0xae01580e3029d 0xa066c23b0005 0xcdc00140fb84f2) (w 0x426111800281fb 0xa088c22b0005 0x4b4001411582ae 0x48e09580028237)) (q (w 0xa08fc11f0005 0x49400141278252 0x4a618b8002824b 0xa089c1130005) (w 0xcec00141218242 0x45e08b80028257 0xa096c31f0005 0xc9400141318642))))) (q (q (q (q (w 0x526069821c826f 0xa0abc2b10005 0xcc40014159945a 0x5b619f800282cb) (w 0xa0bfc5f90005 0x26dc00141818372 0x65659180028313 0xa0cdc1e70005)) (q (w 0x2c0c00141b991fa 0x79e2ca800283b7 0xa0f8c9610005 0xebc001420396e6) (w 0x8264fb8002840b 0xa108cc170005 0x10c001421d96da 0x81e10380028087))) (q (q (w 0xa10ac2150005 0x315400142218442 0x8ae1dc80028447 0xa113c2270005) (w 0x32c4001422d93b2 0x91e63980028477 0xa124cd3b0005 0x366c001424b879a)) (q (w 0x9e61c4800284eb 0xa11cc2390005 0x261c001407380e6 0x96e12d800284fb) (w 0xa13fc2e30005 0x236c001429987f2 0xac651d8002855f 0xa15bc4130005)))) (q (q (q (w 0xb3c001425f84be 0x9ee13d80028573 0xa15fc3430005 0xb04001429d853a) (w 0xb2606987ac8583 0xa165c9bb0005 0xa1c00142cf94f6 0xa261448002850f)) (q (w 0xa14fc29f0005 0x34c2f742d187a2 0xb8e1c2800285bb 0xa175cbcf0005) (w 0x10f400142f39452 0xaf606982bc85f3 0xa17ec3ed0005 0x10e400143078896))) (q (q (w 0xc2e1cd80028613 0xa08cc1190005 0x1abc00142418482 0xb4e1698002861b) (w 0xa118c2310005 0x2a3c001406f80de 0x6460c88002861f 0xa026c04d0005)) (q (w 0x87c0014311911a 0x6c60d88002843f 0xa027c04f0005 0xb400140198032) (w 0x11e0238002805b 0xa140c0d30501 0x60c001415182a2 0xc4e4e980028307))))))) (q (q (q (q (q (q (w 0xa16fc2df0005 0x42c00143179362 0x5e00b80028217 0xa080c1010005) (w 0x34c01b40038286 0x34e0148300806f 0xd1c0a58147015d 0x97c16941439572)) (q (w 0x50c1ed809f0992 0x3c0c4817d0416 0xc3c45f80cf054a 0x50e085823905a2) (w 0xd3c3d388d10e89 0x1f720a5c6530c2e 0x1ebc3a689090202 0x540a5868f195e))) (q (q (w 0x98c0c9828b00da 0xc9c081811f0512 0x922080c12d026e 0x46468582090556) (w 0xc640be81f303d6 0x40407d8157054a 0xac10f808701a6 0x97c6244101822a)) (q (w 0x4040f5c1710056 0x4540a180728203 0x209c068880a8417 0x85414580d18ba6) (w 0x11040f580410416 0x16c410f8115010e 0x406080802b029e 0x92c14f832b0305)))) (q (q (q (w 0xb920c1c11500e6 0x80c0e6823102e6 0xfa4102812d068e 0x60c08d8123042a) (w 0x3d408a81e90532 0xae080802b02e7 0x1f92031c0630d55 0x16408540f981f2)) (q (w 0x4060ad815f0206 0xac0adc04f0601 0x464041810a82bf 0xac0938183800a) (w 0xaf4136415f82be 0x6f40b2811883d3 0x5cc0ff803b103e 0x57c0158287024e))) (q (q (w 0x20c03e83128077 0x90a03ec10b00e6 0x2b3c04040c18182 0x5a40a384d1180a) (w 0x96c06384b10632 0xe941688077012e 0x1cc11c830f0656 0x13c08a81830216)) (q (w 0x21c01581270076 0x1de10c816e8057 0xae01d85b30055 0x10aa01dc32b02a1) (w 0x2342618b130506 0x9ec12d82cb001e 0xb44187810b07ae 0xac180819b022a))))) (q (q (q (q (w 0xb4201dc03b0656 0xee01d8007022a 0x20626182c70961 0x51e10482ab0451) (w 0xb4c12082a70361 0x5f40f6823d054a 0xc3c0a381190046 0x45408580730472)) (q (w 0xee01d80238056 0xd3a08cc30f001d 0x29c39187bd066a 0x114427241518f4e) (w 0x904020856d0602 0x152c13d82150956 0x45401d832b0056 0x596333834682bf))) (q (q (w 0x14c11a8d0d0f4d 0x199c11081dd0d76 0x5ce193823d068e 0x60e0db82830631) (w 0x6c66788a69051d 0x16401283b7014a 0xc642ad82bf0302 0x234409e418181f6)) (q (w 0x6c465a413d82ba 0x4f4307864902a2 0x60c0c08ca1076e 0xa8c07d82a7080e) (w 0x98c08a8173025a 0x1b400a80f90482 0x1d6c290834a81f7 0x1d6402888110e8a)))) (q (q (q (w 0x3e400a80fb0ea6 0x29f407384ed00da 0x48c10a82630482 0x40c015811f0236) (w 0x21c08a815f0076 0x79c646801c81cf 0x343430781dd0c92 0x7602981fb0202)) (q (w 0x12ac2b681af09d1 0x64c08f854b04f6 0x3e608a82150516 0x14c00e82350f4d) (w 0x1d644e480a2803b 0x19fc35d801d0e82 0x70c09683270296 0x98c0c980f9055a))) (q (q (w 0x40c08d8123042a 0x5408a80870076 0x57c01580e700da 0x7dc004808c803b) (w 0x58c36381ab0616 0x51c08f821519b2 0x61c04383010046 0x252004c115003a)) (q (w 0x47c66c401d82e2 0x9ec02081428077 0x87c195811500e6 0x38a020c0e3010e) (w 0xcac015804101f2 0x8da004c009029e 0x13ac27383bd0862 0x8da020c171060e)))))) (q (q (q (q (q (w 0xa6c1de8cd91442 0x5c418380410946 0x8c0ad80088083 0x1fa2011c009024e) (w 0x271c58340498092 0x8e40a680831616 0x1412d810b00e6 0x8c004802b135a)) (q (w 0x2682002c009024e 0x1cc12583130656 0x45400282d50216 0x30346ad80a48013) (w 0x1dac13181770b66 0x4bc0e581cd0392 0x48c08d82150cbe 0x1416a80f5023e))) (q (q (w 0x240818087022a 0x8e1838cd8800b 0x1600281270011 0x12c2004c1750f5d) (w 0xc3c05a402b877a 0x8f428c817c8107 0xc3c11c800f010f 0x1408a824105a2)) (q (w 0x25414181ee812b 0xb440038083011a 0x1cc002810b0336 0x20e0028061022a) (w 0x35204acce10699 0xc6415280cb0aae 0x20c1428073061e 0xb8a039c115000a)))) (q (q (q (w 0xf04091811b0386 0x454002827700e6 0x46c0918a7c8107 0x3f40f640a380e6) (w 0x1b0a052c23d02ca 0x4f43078683195e 0x29a437c40b58502 0x4e42e988c91016)) (q (w 0xd4c2ad8547076e 0x9e40ea8667016a 0x1bc2dd8015014a 0x1408f82150146) (w 0x20c08a80730206 0xa7407e8c1c80df 0x23604681d68147 0xd3c3f5859d033d))) (q (q (w 0x2963078649064e 0x240a880531969 0x32bc052812d0546 0x183c2fb86490d06) (w 0x289a004c13d0c22 0x1d14462833512ca 0x243ad896d0e3a 0x2cb402685bb002a)) (q (w 0x64c145808d02f6 0x48c08d821504c6 0x1bc0398103023e 0x260418005022a) (w 0x90410380a306bd 0x5c400282e1053a 0x2408a80730076 0x1be00e88a8809b))))) (q (q (q (q (w 0x33d4145811703e5 0x13412f801d00de 0x454039800902e2 0x142de800500c2) (w 0x182004c0050b5e 0x1409d80198032 0x21c13c401d8012 0x74027802d0482)) (q (w 0x1403080050012 0x740ea8018803b 0x72a00cc009000a 0x494002813b04c2) (w 0x6200ec0090242 0x1ffa00cc0050b5e 0x314016404d87d6 0x640048005009e))) (q (q (w 0x1f200cc00500c2 0x24027802d003a 0x1403080050032 0x261958010800b) (w 0x202a00cc1a70281 0x2324413848f1a4a 0xa44808d370ba6 0x174c67e401d876e)) (q (w 0xb400e8b48805b 0x96200ec32b0086 0x740d6830107be 0x1be2016c009000a) (w 0x23243de883f058a 0x13e0148d370ba6 0x13c09882b10059 0xb615a80050012)))) (q (q (q (w 0x66027812b0031 0x2e5a00ec01d0009 0x24400e81ad14c6 0x3c14980070016) (w 0xb400c804f0212 0x202a00ec0050012 0x33243ad883f0716 0x121400a813f0ba6)) (q (w 0x134423383730722 0x640038189143a 0x6609880970422 0x7400c81ad0281) (w 0xb40028009009e 0x202c6918d248033 0x1b0c1db85d31192 0x5c419585b11692))) (q (q (w 0xc0c149835d0086 0x240278d69035a 0x6400281090776 0x2419581948013) (w 0x202c177859a8013 0x1d6c41f87eb17f2 0x34dc2e988c90f7a 0xcac00880291202)) (q (w 0x361a00cc009000a 0x1d6c41f880b01d6 0x174c00887bd0b46 0x1419580291a6e) (w 0x24c0c2401d8012 0x6400e85d30fd6 0x331437c40098012 0x154200cc7871016)))))))) (q (q (q (q (q (q (w 0x184c10d88c71636 0x3ac0f18a8d113e 0x1a402d8018803b 0x14cc42a89428033) (w 0x34dc3c380eb003a 0x78c17585d30052 0x140698019000a 0x20fc19582eb0ba6)) (q (w 0x174c05d875b0ba6 0x15466440098012 0x2400cc0990ba6 0x3f40f8835c8013) (w 0x250c083880a805b 0xa469b80eb189a 0x140f185d3000a 0x10e2e9883f0eb6))) (q (q (w 0x34dc12882ed1991 0x954405404f8052 0x1fac027805900d2 0x78c01685d3000a) (w 0x1400485d3107e 0x174c3ad804304c6 0xd7a004c5d30f7a 0x22016c0fd03e2)) (q (w 0x93c23d40098032 0xff402c801c8087 0xdf45f78a15133a 0x23b416d858908f6) (w 0x78c46886110bee 0x20fc3ad87bd01d6 0x142e980291a6e 0x2600481030656)))) (q (q (q (w 0x240466484950401 0x16bc2dd8015003b 0x13e00481390012 0x13c00280691a59) (w 0x125417a8290809f 0x13c09c405581b2 0x16bc00e404f8012 0x7601485d31036)) (q (w 0x2674091838d11a9 0xe8400e805904aa 0x2402785d30052 0x1aac18a84d8803b) (w 0x13e02281e11a3a 0x2ec004801d0271 0x2200ec5bd0013 0x1e0c1a6405b8b66))) (q (q (w 0x2fc132826b05ee 0x1ce324868300df 0xf203ec0e11991 0x3322041cccd11de) (w 0x18444768479092a 0x206c1c08005199a 0x20fc2df881b00fa 0x16c004880b1096)) (q (w 0x7619785d3003a 0x1f7202dc4870135 0x7203ec0f51122 0x64004c00908e6) (w 0x33409584708033 0x174c0c2401d861a 0x240b8802301ea 0x15ea004c01901ea))))) (q (q (q (q (w 0x6fc1684019852e 0x5a4010808e8047 0x2c2c0b7408782d6 0x4c2046c005011e) (w 0x25f2048c31112ee 0x5ba049cb2919b6 0x14047802301de 0x300204bc0090582)) (q (w 0x2fbc3de8d2301ca 0x174c664880b104e 0xa84014809b802a 0x26e04d88c88147) (w 0xb0405180230552 0x342051c5af0012 0x49c05185af0052 0x11c3f240a38012))) (q (q (w 0x28e2d980a2814b 0x24205acafd14d5 0x1bea05dc0cf00b2 0xbb438d8715094a) (w 0xb0401140c58e66 0x28c18e80cb8012 0x2742066c5af0656 0x35663180d381ee)) (q (w 0x49c0518009019a 0x28e05184730012 0x9c41768b290b51 0xa8405585f1032e) (w 0xabc01183270b5e 0x2640c380050456 0x5a40b5802100b2 0x2ae051800902e2)))) (q (q (q (w 0x2aa066c1130485 0x28c00480cd0152 0x14c04988dc8147 0x279c25b8059031e) (w 0x2400285bb0596 0x14c450887c8127 0x135424786831702 0x1f743d389310fd2)) (q (w 0x21bc09a40a98146 0x192432688090f56 0xfd40298c8d06b6 0x1ec38740ab84e2) (w 0x2ac32688250f5e 0x2a413883f5191a 0x1ee00282a10146 0xa8403d80930029))) (q (q (w 0x66203dc0a30196 0x3cc00a889b00a6 0x1fa4023816f01ae 0x1f943ee87a71262) (w 0x24e0558047800e 0x5bc06b83f50375 0x193443a824d00b2 0x24243d7889d0c92)) (q (w 0xa400a8093104a 0x28c023800504e2 0x1ec00382d10436 0x2d3a023c8c90012) (w 0x1e4347831107ca 0x95422280cf00b2 0x8c004800513a2 0x63c00a8047008a)))))) (q (q (q (q (q (w 0x1ee3ee80a30fd2 0x144e880bb04a9 0x8c15082710012 0x11c03d8005008a) (w 0x49c004804701aa 0x16f403e40478012 0x1da03dc0470146 0xc4c048831100b2)) (q (w 0x240028029020a 0x11c00285d30b46 0x123c3fe407780f6 0x1a3c1f584db1012) (w 0x86c0dc407b8cda 0x17f4623824d064e 0x1ec026407d8ca6 0x10241db807d0cda))) (q (q (w 0x16463180070052 0x17a41f280f102de 0x5bc0528c63052a 0x1c52026c00701e2) (w 0x208442186f3033a 0xa542f480a5009a 0x1c0788c6302de 0x28c004800500ee)) (q (w 0x16f40314047808e 0x240938046809b 0x2b1451886c2808f 0xb3c13e83b7096e) (w 0x8ac01180c91136 0x1640c380a3000a 0x3340b4816b0042 0x2324004804702e2)))) (q (q (q (w 0x1dec06080a48047 0x8a031c17102d6 0x3340b580630096 0x8e02381710012) (w 0x11e4be85290e15 0x15dc299853f0231 0x27c04e897f0af2 0x5bc4d682eb04ea)) (q (w 0x140b7808f02d2 0x1afc0e2400b8016 0xb5c646863d04ca 0x39428e837f06ce) (w 0x1fac3de880b0f0a 0x14c2e989011992 0x11e40f1838680c7 0x2fbc41f80e505da))) (q (q (w 0x174c66487bd1a46 0x16bc00285f1002a 0x226c03140778b62 0x2f9408e4063802a) (w 0x1ee0ec880b0df2 0x1414180407d8ba6 0x1574002802900c6 0x18e36180770046)) (q (w 0x89c11d40778b7e 0xc4c11680ed021e 0x1362d98005009a 0xa5420483b700f9) (w 0x414026800701e2 0x242d9800500ee 0x16fc082406380c6 0x1b0a026c009009a))))) (q (q (q (q (w 0x6cc0b4406380c6 0xf04636821d00f2 0x2406582550a12 0x18c00480d500c6) (w 0x10a031c06308e6 0x49c03140438702 0x641dd40638012 0x91416f84330a5a)) (q (w 0x90c16781090a7e 0x21c58580c90622 0x1402681050196 0x5ac01081870046) (w 0x24031817102d2 0x14fc21985348033 0xeec14b82cf048a 0x6fc064824305be))) (q (q (w 0x3a40438b0b026e 0x1400c832b05d6 0x5ac01081870046 0x24031817102d2) (w 0x660318009019a 0x3340b8804b02d5 0x6600480630032 0x2404b81a11241)) (q (w 0x2ba011c0f50196 0xe3c21b8217138a 0x15c268829306e6 0x287413e8159001e) (w 0x76c06480c701fa 0x91c0bf81a102d2 0x174c03d88268097 0x2c94167804d876e)))) (w 0x8c160804b011e 0x1400480f50196 0x25c0190b5e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,106113409359986),(2,46),(4,1294451),(5,41377109984179391403251421682802516102),(6,98967590600843),(7,98967590600851),(8,16107978959),(9,1117005962520502327),(10,14362787926),(11,86441406191729420733243414),(12,15033958515),(13,62567593199128758634938399),(14,12953321629),(15,423331371335533432464977019207046794764335),(17,7933027799331553460339),(18,105562713768000),(19,64684246684888853013217414),(20,1761395),(21,123709152624794),(22,106115020095642),(24,819742553691799585),(25,524949448326762066995364200593),(26,68009751991583458383241356),(27,1072090532207275337998464704534),(28,1761304),(29,105563720736801),(30,103367622153040725921095702),(31,1020135437826175645975857856537),(32,136904298446881),(33,59489890163057517973358272797217251350),(34,1695883),(35,6288116491816483782662843024138262),(36,6937198172229487595758117332713527),(37,594281042588134448002925223968),(38,5030592243528346437752999219945504),(39,58491062364672333780031220434652618774),(40,7261716728910819167369514036420638),(41,136352328237113),(42,4464634531226933575705),(45,123705595404377),(46,596756620471936598868056481839),(48,1892466),(50,1121528812594921617),(51,1035951623716331680),(53,100063208792087),(54,1761394),(55,3925366737142264389427441521246598391790829593),(57,560806111901621871709627116021657440092185),(58,1116998271308333089),(63,1035945575932223627),(64,123709353574514),(65,2454426607009606124568040807063574),(68,963884130046722163),(69,1085491219147530398),(70,62266284360688803328901254),(71,7600707155339020124207),(72,440754714468814994443537219598),(74,215421214094086426219935694879),(75,64987363682584490717266035),(76,12214255649),(77,594280740356715601733174059040),(80,704545),(83,123707273224246),(86,337599989490908777523657967781327644516384),(88,105563720646689),(89,123708950945926),(90,7896138808736783483019),(91,36573806464473370882072601),(92,136904298455185),(94,56831271426894235268499945912483307554),(95,1010265462141132823406800273433),(97,4132543599405718667321),(98,96722920708922994250342432),(101,819739804375761011),(104,69521499733069779044294688),(105,13892796567),(109,8892371086655310094505),(122,1581239),(126,12953559221),(127,103669853607938883508887577),(130,117658415620211),(132,1417387),(134,596754806382429116039723049104),(136,1400971),(143,1286299),(147,1302683),(148,12685041819),(152,12617924762),(153,708162756804192770913386881046),(155,11946770586),(159,614090803521236674385374011439),(162,123709555220625),(164,163830185680906),(166,15100797085),(167,2039922),(168,96722367468794690912256032),(169,1080963973643952151),(170,1080969475833339951),(171,12013690994),(172,124808664072351),(179,136904298848416),(182,13557194866),(188,123155906789409),(191,12953428122),(195,215),(197,11806208971389616201745),(198,1035913683047817277),(200,963881383549460595),(218,166029410197518),(220,12617859231),(224,86743637538542289527496718),(225,124804368777350),(227,14647165183078376472610),(231,11142189240628413808657),(233,14228750536),(237,103364831731866),(239,557137702810698346883380805679),(240,62566375714019892261019670),(242,136902151151776),(244,307045703955067151167474892825),(248,12416622746),(250,113812876869786),(252,2535600811265664009480567834206240),(254,100059249369111),(260,1720459),(262,1085491219147604110),(263,11474816119501614219289),(264,12617703571),(268,824252750724522122),(273,106114483224721),(274,1116979575516766238),(281,91277921235013572783104045),(283,86871888756769),(285,864790096448290970),(287,1008911876157349921),(291,12953313437),(296,26296202859673312393682958),(297,8855473096552094556231),(298,13892796558),(299,123709286916303),(302,1499250),(307,1085491218207735953),(308,4612231018311381049395),(313,132506252378321),(318,14765670559),(319,100616723710103),(326,1099002567986659442),(341,15235440754),(343,12617777311),(345,106390084357094681826557981),(347,13893173405),(348,16442933362),(349,34155954825249060334985233),(352,819742553691742323),(353,93696215596118192817561625),(355,14295916658),(356,62480652685583583982843168605641965590),(358,100066162262039),(359,14094516383),(360,819748601005752435),(366,282280554021248159845097685010),(377,12617924767),(380,123709823656095),(382,1017928976453288050),(383,8486213928416270622745),(384,1117019165787865203),(386,114912522731674),(388,16375767154),(389,106115020177522),(393,100617327558790),(395,14430060691),(405,15436898419),(412,123709286916241),(416,123709890896079),(424,36574286084320138245832736),(426,1805998431794724936),(429,279803768576604373966018437152),(435,97021979058146242017361942),(438,4575283473772280610860),(442,1085495068646342832),(449,616564265563687257995042103411),(453,31133418915283602346598425),(465,255044967754003262176997089294),(466,124259176915059),(470,9150242661980829327447),(489,255032575083620988169172074518),(498,1080969473349263407),(503,1040455223813464266),(504,13893181582),(507,309521583406453126157295681561),(516,963881381267652723),(520,2398324453952106733582),(524,927847086958428193),(526,123705796829338),(530,356564210929475903285755199520),(545,1522279351851835410),(555,1121520013012082833),(564,136355885293748),(569,1695927),(574,13892698139),(585,16175087821),(631,136355885326525),(632,113809252499590),(644,13892771987),(646,108202698242195238399959087),(650,103371643899028217363316815),(669,123155772309537),(670,4464580488031405129753),(681,2398328957001978265617),(723,8855365002462174257199),(724,19647258430254539801411598),(725,5030631862445306370962464950312992),(741,255041945144283810672975011862),(760,12885844032),(762,15089887040847405711394),(763,3449143),(774,6641625096039064371233),(775,3383583),(778,3514655),(789,2629935),(791,3481903),(795,12618009843414642122777),(798,3383607),(802,3547447),(815,711649014735487006),(825,1035908187906162790),(828,61056435924611024069853206),(834,12987052816778924843040),(853,1116972981198831736),(861,117659959279639),(916,927827291655610446),(972,819742553758736438),(1062,1035914782559445025),(1070,1445673074652561430),(1073,1117019166458298457),(1074,8486047271590759768153),(1076,106394622792125094088638496),(1079,3449209),(1080,299615645461891771489036132384),(1082,3383599),(1093,1117010367546597430),(1095,3481959),(1100,123709354016928),(1101,136354475982937),(1102,11806425149669892284448),(1103,14206428078128464511811598),(1105,871584749322576784880501506073),(1114,10551974489564368805902),(1121,3514721),(1123,3481935),(1131,38219483530618670629929661365341126678),(1138,2629943),(1139,19647073926779507122053142),(1141,195611453197918226425913270294),(1142,3449175),(1144,26599578080260235488083990),(1145,3383639),(1152,16643981427),(1168,118208238706835),(1170,3383631),(1177,123709354033359),(1181,19647110820264355939139598),(1182,136351656190009),(1185,14508844000472858901004302),(1186,911198830801286066893874798640),(1189,3481969),(1193,11806208971939372072977),(1205,13872496542762679066649),(1214,8486430115490425069607),(1215,1008918480274292890),(1223,13872496542762075086873),(1230,13893157006),(1249,1085497268072218825),(1251,1013416029702013078),(1252,8486430102296889712670),(1256,14094557338),(1261,3449191),(1276,106115020226720),(1277,123709018054801),(1282,1117016417008984224),(1287,1035858154019414040),(1288,1013397337668722827),(1290,13960339654),(1291,12986944727638752886809),(1294,14094540954),(1298,11806479192865420607517),(1299,36574286084320138514333728),(1314,136355885252797),(1337,3514711),(1342,131951194357894),(1350,10551929453568162258958),(1353,819754099772031030),(1362,123155906691105),(1367,34155991687204313848217632),(1368,11806353092076122865689),(1402,7637771781922016583734),(1403,869295894964723857),(1413,98416425255046),(1414,100949106403997718168330257),(1419,255042247670909137507758366745),(1426,116009148244110),(1427,1116998823077904544),(1428,8486511180284925698087),(1429,1049465171377447046),(1431,927828394320977935),(1432,12322888959833724805134),(1434,255042247670909129261354000398),(1437,15101173914),(1441,26296202859679909463449614),(1445,7600923336362504347663),(1483,435806883542358030672054009992),(1496,819741997962567710),(1519,7600878300365559554063),(1550,124806650757288),(1562,9150620988537844391975),(1565,9150512868060786516039),(1572,123158188507169),(1574,23878056036510077672480790),(1580,1013416029702013070),(1585,932332544376094855),(1590,14765645971),(1592,13960339591),(1606,11807033199941621514272),(1607,2398324453952576544793),(1628,927827290380312637),(1633,819734301381173264),(1636,942104),(1638,10551893420373096783894),(1639,86441406191725022686732313),(1644,105563720744993),(1649,37783396393906147640672288),(1670,16926990787607296603275286),(1678,1116978477548707933),(1679,927842136874475591),(1687,29319845682389375690997777),(1690,12618117929806504124441),(1691,14362239062),(1706,299615645461891771488432029721),(1707,39881505303169422041218592422609936416),(1716,1121502421430042769),(1718,8486322008206566809616),(1721,86441110935733452277014553),(1723,8855473083357954695207),(1729,255039526444008785631066185750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546734 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3c16780db026d 0x5a401680c9018e 0x434167402d82fe 0x4dc5928357143a) (w 0x684046808f0262 0x32c160804b005a 0x64002800901ea 0x6407a809a805b)) (q (w 0x14cc18185d08097 0x3c268846708da 0x84406480fd04fa 0x91c0bf84930016) (w 0xb4195804b0602 0x3d400480cb0046 0x1c40b5400b8032 0x1022016c1a10047))) (q (q (w 0x1c06885af009a 0x14005802d0052 0x2409380090032 0x12e1e083168017) (w 0xe940fa85170655 0x2c1e0897f06e2 0x2400c8029048e 0x13607a80b48017)) (q (w 0x2e00481270015 0x2412385d30a75 0x2482005c00b0032 0x2406580970346) (w 0x5a200cc5bf0016 0x324031c08f0346 0x55401a4071964a 0xd618081d11386)))) (q (q (q (w 0x8ec084853f00ae 0xce40b48b0b026e 0xdcc59d81a30172 0x32c03882cf0056) (w 0x140058019020a 0x109440540718012 0xc9c10d85d30fd6 0x1c40468131026e)) (q (w 0x2400c8105000a 0x864031816e80e3 0x4140388313026e 0x2c00480050032) (w 0xc4c10c81368033 0x240d18a1102d2 0x53400440638016 0xe0a00cc0190016))) (q (q (w 0xc0450a81f11656 0xfbc1a081690476 0x31b428480cf0322 0x2c00489d10782) (w 0x64065804b0196 0x11cc00580190166 0x68c01140198032 0x62c31581ce8047)) (q (w 0x332440587bd0df2 0x8c00285f10ba6 0x1c168821b0016 0x1c04480090032) (w 0x11d2003c0290032 0x19242c088f31a3e 0x1254137895306a2 0x33243f586f905f6))))) (q (q (q (q (w 0x16fc2e989011a6e 0x16cc0788c630046 0x240058019000e 0x10c40154007800a) (w 0x28141098057015e 0xb041498d6915ee 0x3f400780c9048e 0x32c490817f03b6)) (q (w 0x6944e38c590042 0x3e07a80090016 0x32400789d103bd 0x3d400280cb1242) (w 0x271c62c8021034a 0x2a007c00b0012 0xd200cc0090172 0x15c1a3853f0862))) (q (q (w 0x2cec0a684b50056 0x4240ed8187000a 0x2c5088b0b026e 0x18c00c80310192) (w 0x5c40b4816b0042 0x2e0078009000e 0x23c160811104fd 0x5a40b58021000a)) (q (w 0x1c0b880090016 0x5c40b480d3001e 0x49c004800f000e 0x260a780078012) (w 0x182005c00704b9 0x37c6c1400f800e 0x1d143d387d90fc6 0xeb46ab86aa8033)))) (q (q (q (w 0x6600c87068043 0x18f45ef8069008d 0x227413886491276 0x1c2c17687aa8053) (w 0x8bc2fa80be8057 0x183c46b889f0d06 0xbc417480df03c6 0x2d2c3f18019116a)) (q (w 0x1e9c3ec87070fd6 0x1d143b487df0fba 0x1bc41f40359892 0x2ca40f187131052) (w 0x1924034893b11d6 0x12e666860f0d06 0x1ebc381806f0f79 0x1a0c0da804b0f62))) (q (q (w 0x184c307862f0c92 0x12e034893b199a 0x98c13780650dc1 0x18f40394063800a) (w 0x285a032c8e705b2 0xdc04a868f0bc6 0x1eac4be88031016 0x1c02587ff0e16)) (q (w 0x78c032404b800a 0x1d343a087530eb6 0x1cec3a786fd0e92 0x1c4a025c0050096) (w 0x17dc00282ed0086 0x1ed2021c9db11da 0x10c3d787030716 0x24f40028ccd0c22)))))) (q (q (q (q (q (w 0x1aec025802b1762 0x312401a8187002a 0x52201ac00f000a 0xb6c31282dd0002) (w 0x227c11785f7038e 0x35cc0f188d70c22 0x6417881fd05d2 0x1f643838b4b0fc6)) (q (w 0x1d143b487df0f4e 0x1c8a000c005000e 0x663de80a7144a 0x35b40c681a900b9) (w 0x644758d7703c6 0x24ec3078649069a 0x1a466680290aa6 0x66003800500d6))) (q (q (w 0x10d41a689fb1971 0x169c31e86e90c92 0x7f464782d90aa6 0x6438587ab12fa) (w 0x3c01a8001000a 0x28944fd871c8033 0x1d5436d8649086a 0xb64138826f0c7a)) (q (w 0xa63ad800511ce 0x1d043a981e3059a 0x1400380190dfa 0x6600780350002) (w 0xbb402180390e19 0x128426184e48073 0x1edc6618063086a 0xe40a8827104de)))) (q (q (q (w 0x3334308860f0c92 0x1c166893d000a 0x3c00080190056 0x400c8bb1006a) (w 0x3fc0244001801e 0x11e200cc7070fc6 0xb643218a7300b6 0x6442681e30702)) (q (w 0x1aec22b805300ea 0x336404c80b10832 0x40b881870142 0x2c002800f006a) (w 0x1fa403080188003 0x1c0c380150012 0x6600587a7000a 0x21941b682330f75))) (q (q (w 0x2abc431845b073e 0x21a4205835b128a 0x252c324887504e2 0x227432888c30c9e) (w 0x94c0f488428057 0x16ac01587b70e2a 0xae002813f000e 0x2b438a83f71085)) (q (w 0x18409f823f0056 0x14c0c380151136 0x1400c80070012 0x15dc10782d68057) (w 0x6e4179853f0546 0x32345588263064e 0x49c07283670cf2 0x1c6c0fc8718806b))))) (q (q (q (q (w 0xe0400f4035806a 0x1ffc412881f0586 0xe600380050e1e 0x6401c823f0069) (w 0x3c44d801500a6 0x40158009030e 0x1eec1fb87bc8057 0xac04c87030f5e)) (q (w 0x61c44d80150032 0x17c048402b8012 0x11c16c82a31ada 0xd6093800505ae) (w 0x1c2c38982bb0dad 0xd2021c15301ca 0x10c01acc8d11ca 0x4029801907ca))) (q (q (w 0x29141844043800a 0x8c1578021008f 0x1402181a31422 0x1b400a81270102) (w 0xac004800f000e 0x8c01340218002 0x147c29e40238346 0x9bc1ba86f71ada)) (q (w 0x39401a800504c6 0x9e00381270102 0x9bc2d4805f0e15 0x1bec36b833503c6) (w 0x8c013871b0e26 0x840a682b90612 0x49c0368015001e 0x640008007000a)))) (q (q (q (w 0x8600480530056 0xabc04080470061 0x840b88007024e 0x86004802b0002) (w 0x2f4338840306a9 0x168406e84430dc2 0x289c23c85150046 0xcd449288f30612)) (q (w 0x9cc3de803f0572 0xe0443883950f6e 0x20400a888b03a6 0x140938b3b00da) (w 0x1c0c3d887610132 0x1ed405387230f76 0x843d5800700c2 0x64000800900a6))) (q (q (w 0x2172000c00b0056 0xadc18280c50206 0x5b453e8c71000a 0x2e02280070782) (w 0xf944a18411141d 0x2c1f8842100b2 0x5b453e8c71000a 0x402280070782)) (q (w 0x3434012847c8017 0x37c00787e303c6 0x143a287070f4e 0x412e800900a6) (w 0x12541644019800e 0x30d4132886f11da 0x94449d86110382 0x23c2010ca8d1686))))))) (q (q (q (q (q (q (w 0x834081837d1136 0x97400a8255133a 0x283a012c3c1000e 0x9402c82510042) (w 0x5402980050016 0x2e003800104ba 0x2bd43d7820d0f6d 0x222c37081e11aaa)) (q (w 0x2c38187b50f76 0x154c00a83c102da 0x1c000825d00a6 0x61c35d800f000a) (w 0x64003825d0012 0x230c67188a28017 0xb643a686430936 0xb343ad87590052))) (q (q (w 0x1bf43a0875303c6 0x14c00c800f0016 0x1c12e80050012 0x5c401d841c8017) (w 0x2e0058c4919b2 0x9540b6808509e1 0x6600381270782 0x2c0c3802180fe)) (q (w 0x1eba000c001001e 0x1eac38187b50746 0x17744b5400b97be 0x20f443786830d0a) (w 0x1844307883f103e 0x1a12013cccf162e 0x15401b85dd0d1e 0x200c40487ff1016)))) (q (q (q (w 0x14003802712fa 0x1c4c041870e804f 0x14013870b0e32 0x18da013c00101ea) (w 0x1d4c3ac874d01fe 0x1401386fd1392 0x9c0058740804f 0x5435d80091136)) (q (w 0x407a8005030e 0x9a416b400b801e 0x125417a898f1a6a 0x17dc437883f107a) (w 0xf24061402791da 0x3134475848b0abe 0x172c58b850d1662 0x276c463802703c6))) (q (q (w 0x1a400b86110c26 0x99a00bc007000a 0x14845978805035a 0x2024009853d04a2) (w 0x1400b897d1006 0x1aec00480150016 0x3c00080f5030e 0x11e42e3850c8017)) (q (w 0xdc128867f0d42 0x1c4c03481e30702 0x14005870b0e32 0x61c35d8015000e) (w 0x24007800101ea 0x1d4c05b87588017 0x1400586fd1392 0x3d40c38015001e))))) (q (q (q (q (w 0x2cd2005c0090002 0x1eac38187b51116 0x24005874117be 0x140078187002a) (w 0x2ca2005c00101ea 0x13a009cc3503c2 0x4cc08f860f0d06 0x1c1e0816d0036)) (q (w 0x9402c8250802f 0x1c3c09f882505ea 0x2c0028013002e 0x3d435d8015001e) (w 0x61c004889b0002 0x24cc12b8c708027 0x440b682ab0386 0x1c022808b0782))) (q (q (w 0x400580130023 0xb0c0c3874a8027 0xff426d868f0c8a 0x1d3432f822518e2) (w 0x1141e0801102da 0x4c37e87530eb2 0x2c0008007000a 0x1eba009c009001e)) (q (w 0x4400a86bb03c2 0x1d04005800700da 0x3d400980090f76 0x34bc378400b8002) (w 0x20fc33984c1005a 0xb0a009c8030e62 0x34741c082f5003e 0x5e00380050e52)))) (q (q (q (w 0x23cc1618c3b08f1 0x285c34786830c8a 0xae41848013002e 0x39433c83b7078e) (w 0x3c0038247000a 0x226c00080f5002a 0x2c0938009030e 0x35c0d081688027)) (q (w 0x2c3423c86d7002f 0xacc341892511e6 0x1c6438986fb0702 0x14009870b0e36) (w 0x3d400a800f048e 0x240c3889b0002 0xe2009c00b024e 0x4c387882505ea))) (q (q (w 0x407a8015001e 0x4e00481871136 0x49c009804d0031 0x4e0c3800b0002) (w 0x77c27783090045 0x49c17c8067055e 0x1840d280f5000a 0x61c00cc001000e)) (q (w 0x4e00580130012 0x6841118d691525 0x5c370401b81ea 0x5e07a8b0d007a) (w 0x1eec00b80210f55 0x3c3da87990012 0x135c341892511e6 0x543de84910982)))))) (q (q (q (q (w 0x1c0c00287af030e 0x2c12380130e46 0x77a004c00101ea 0x140f2801b0f32) (w 0x1ef40058009034a 0x4c00080f5030e 0x61c004800b0032 0x240d28166801f)) (q (w 0x3e00780010016 0x3c00580190011 0x1c0014009830e 0x40048179154a) (w 0xc02080088007 0x183402b80ae8017 0x74c01983b1001a 0x61c0058a050672))) (q (q (w 0x7411b8223028a 0x4001800902e2 0x18540b08050801b 0x3e3208643111e) (w 0xb62009c2ff0e25 0xd8c02c82e7001e 0x30740178293172e 0x4a414684ed0386)) (q (w 0xb1c04082090206 0x2c9c234800d0612 0x4400586bb0142 0x8dc1118145030e) (w 0x5c400e801303c6 0x264001800700c2 0x1400080f50012 0x86c17383d28017)))) (q (q (w 0x27e4185835f04c6 0x1aec0b8800701fa 0x2404c81e3030e 0x16002800101ea) (w 0x3400584351131 0x7411b8013000a 0x1c030800902e2 0xbf2001c0010006)) (q (w 0x5a40ab80c902b2 0xc0b881270062 0x1c00080f50012 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h76 h95 h97 h109 h117 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546734 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4107,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z983 18),Z2014,Z3395⟩,⟨Z342,Z1213,(R u123 Z2212 123),Z3756⟩,⟨Z590,Z1433,(R u98 (R u82 Z2586 82) 98),(R Z3922 u76 76)⟩,⟨Z785,Z1763,(R u61 Z2918 61),Z4013⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1053 117),Z2044,Z3496⟩,⟨Z395,Z1234,Z2261,Z3792⟩,⟨Z656,(R (R Z1496 u95 95) u125 125),Z2652,Z3943⟩,⟨Z811,(R u34 Z1815 34),Z2977,Z4032⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4162,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),Z2068,Z3577⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),Z2345,Z3860⟩,⟨Z705,Z1538,(R u117 Z2745 117),Z3964⟩,⟨(R u82 (R u65 Z864 65) 82),(R u117 (R u109 Z1892 109) 117),(R u123 Z3068 123),Z4051⟩⟩,⟨⟨Z314,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3641⟩,⟨Z519,Z1381,Z2474,Z3901⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z3983⟩,⟨Z926,(R u98 Z1948 98),(R u61 Z3185 61),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),Z2018,Z3445⟩,⟨Z346,Z1217,Z2226,Z3761⟩,⟨Z621,(R u61 Z1454 61),(R (R Z2615 u55 55) u59 59),(R Z3926 u76 76)⟩,⟨Z789,Z1789,(R u61 Z2931 61),Z4017⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u117 Z1065 117),Z2051,Z3525⟩,⟨Z402,Z1267,(R u109 Z2309 109),Z3813⟩,⟨(R u109 Z660 109),Z1503,Z2673,Z3949⟩,⟨Z818,(R u98 Z1829 98),(R Z3016 u126 126),Z4036⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4166 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,(R u109 Z2097 109),Z3614⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R u109 Z2362 109),Z3864⟩,⟨Z716,Z1606,(R (R u117 Z2751 117) u125 125),Z3969⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64),Z4057⟩⟩,⟨⟨Z320,Z1186,(R u98 Z2157 98),Z3684⟩,⟨Z529,Z1397,(R (R Z2485 u111 111) u128 128),Z3906⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2897,Z3987⟩,⟨Z948,(R (R Z1979 u47 47) u55 55),(R Z3203 u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4117,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),Z2025,Z3463⟩,⟨Z352,Z1224,Z2230,Z3765⟩,⟨Z646,(R u61 Z1466 61),Z2624,(R Z3933 u76 76)⟩,⟨Z793,(R Z1795 u97 97),(R u123 Z2952 123),Z4022⟩⟩,⟨⟨⟨Z174,Z4148,Z174,Z174⟩,(R u18 Z1082 18),Z2055,Z3542⟩,⟨Z406,Z1280,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3829⟩,⟨Z671,Z1513,Z2690,Z3955⟩,⟨(R Z825 u76 76),(R u98 Z1840 98),(R u127 (R u123 Z3050 123) 127),Z4042⟩⟩,⟨⟨Z261,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3618⟩,⟨Z455,Z1341,(R Z2381 u126 126),Z3874⟩,⟨Z720,(R (R Z1631 u31 31) u64 64),Z2768,Z3974⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R Z3123 u128 128),Z4062⟩⟩,⟨⟨Z331,Z1191,Z2170,Z3703⟩,⟨Z555,Z1402,(R u117 Z2525 117),Z3912⟩,⟨Z777,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z3995⟩,⟨Z961,Z1988,Z3325,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,Z2040,Z3488⟩,⟨Z382,Z1228,Z2241,Z3784⟩,⟨(R u109 Z651 109),Z1481,(R u123 Z2635 123),(R Z3938 u76 76)⟩,⟨Z797,(R u34 Z1802 34),(R Z2963 u125 125),Z4027⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),Z2059,Z3560⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),Z2341,Z3848⟩,⟨Z694,Z1528,Z2699,(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1877 u45 45) u53 53),(R u127 (R u123 Z3057 123) 127),Z4047⟩⟩,⟨⟨Z300,Z1167,(R u34 Z2125 34),Z3633⟩,⟨Z513,(R (R Z1366 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3896⟩,⟨(R Z745 u31 31),Z1649,Z2795,Z3979⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4067⟩⟩,⟨⟨Z335,Z1202,(R (R Z2195 u47 47) u59 59),Z3719⟩,⟨(R Z562 u76 76),Z1407,(R u34 (R u18 Z2560 18) 34),(R Z3917 u126 126)⟩,⟨Z781,(R u98 Z1740 98),(R (R Z2910 u119 119) u128 128),Z4006⟩,⟨Z969,(R (R Z2009 u111 111) u119 119),Z3335,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4108,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),Z2015,Z3397⟩,⟨Z343,Z1214,(R u123 Z2216 123),Z3758⟩,⟨Z618,Z1438,(R u98 (R u82 Z2587 82) 98),(R Z3923 u76 76)⟩,⟨Z786,Z1777,(R u61 Z2919 61),Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1058 117),Z2045,Z3517⟩,⟨Z399,Z1235,Z2266,Z3794⟩,⟨(R u109 Z657 109),(R (R Z1497 u95 95) u125 125),Z2655,Z3944⟩,⟨Z812,(R u98 Z1826 98),Z2978,(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1119 82),(R Z2089 u45 45),Z3578⟩,⟨(R u65 Z434 65),(R u18 Z1308 18),(R u109 Z2356 109),Z3861⟩,⟨Z706,Z1540,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3965⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1893 109),Z3071,Z4053⟩⟩,⟨⟨Z316,Z1182,(R u98 Z2145 98),Z3670⟩,⟨Z520,(R u123 Z1383 123),Z2476,Z3902⟩,⟨Z752,(R (R Z1657 u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z3984⟩,⟨Z935,(R u98 Z1949 98),(R u61 Z3187 61),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4113 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),Z2019,Z3452⟩,⟨Z347,Z1218,Z2227,Z3762⟩,⟨Z632,(R u61 Z1456 61),(R (R Z2616 u55 55) u59 59),(R Z3928 u76 76)⟩,⟨Z790,Z1790,Z2932,Z4018⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u117 Z1069 117),Z2052,Z3536⟩,⟨Z403,Z1268,(R u109 Z2311 109),Z3823⟩,⟨(R u109 Z663 109),Z1504,Z2678,Z3950⟩,⟨Z819,(R u98 Z1836 98),(R Z3017 u126 126),Z4038⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4167 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2102 109),Z3615⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),(R u109 Z2364 109),Z3865⟩,⟨Z717,(R (R Z1628 u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3970⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64),Z4058⟩⟩,⟨⟨Z328,Z1187,(R u98 Z2158 98),Z3686⟩,⟨Z531,Z1398,(R (R Z2486 u111 111) u128 128),Z3907⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2898,Z3988⟩,⟨Z949,(R (R Z1982 u47 47) u55 55),Z3317,(R Z4078 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4118,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),Z2028,Z3464⟩,⟨Z353,Z1225,Z2231,Z3771⟩,⟨Z647,(R u61 Z1467 61),(R u123 Z2628 123),(R Z3934 u76 76)⟩,⟨Z794,(R Z1796 u97 97),(R u123 Z2953 123),Z4023⟩⟩,⟨⟨⟨Z186,Z4150,Z186,Z186⟩,(R u18 Z1083 18),Z2056,Z3543⟩,⟨(R u1 Z411 1),Z1282,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3830⟩,⟨Z677,Z1515,Z2691,Z3957⟩,⟨(R Z829 u76 76),(R u98 Z1841 98),(R u127 (R u123 Z3051 123) 127),Z4043⟩⟩,⟨⟨Z262,Z1156,Z2117,Z3619⟩,⟨Z491,Z1344,Z2435,Z3875⟩,⟨Z721,Z1643,(R Z2778 u53 53),Z3975⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R u63 (R u61 Z3125 61) 63),Z4063⟩⟩,⟨⟨Z332,Z1192,Z2174,Z3704⟩,⟨Z556,Z1403,(R Z2538 u97 97),Z3914⟩,⟨Z778,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z3996⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),Z3327,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4123 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,Z2041,Z3489⟩,⟨Z383,Z1229,Z2242,Z3787⟩,⟨Z652,Z1490,(R u123 Z2640 123),(R (R Z3939 u76 76) u126 126)⟩,⟨Z805,(R u34 Z1810 34),Z2965,Z4028⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2060,Z3561⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2342,Z3849⟩,⟨Z695,Z1529,(R u117 Z2732 117),Z3961⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1880 109),(R u127 (R u123 Z3061 123) 127),Z4048⟩⟩,⟨⟨Z308,(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3635⟩,⟨Z515,(R (R Z1367 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3897⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1653 u95 95),(R Z2805 u126 126),(R Z3980 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),(R u61 Z3182 61),Z4068⟩⟩,⟨⟨Z336,Z1210,(R (R Z2196 u47 47) u59 59),Z3721⟩,⟨(R Z563 u76 76),Z1413,(R u34 (R u18 Z2561 18) 34),(R Z3918 u76 76)⟩,⟨Z782,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2911 u128 128),Z4010⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z3337,(R Z4101 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z986 18),Z2016,Z3439⟩,⟨Z344,Z1215,(R Z2218 u111 111),Z3759⟩,⟨Z619,(R Z1444 u76 76),Z2594,(R Z3924 u76 76)⟩,⟨Z787,Z1778,Z2922,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1063,Z2046,Z3521⟩,⟨Z400,Z1260,(R Z2273 u76 76),Z3799⟩,⟨Z658,(R (R Z1499 u95 95) u125 125),Z2656,Z3945⟩,⟨Z813,(R u98 Z1827 98),Z2990,Z4034⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4164 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R u109 Z2091 109),Z3579⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),(R u109 Z2357 109),Z3862⟩,⟨Z711,(R Z1551 u126 126),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3966⟩,⟨(R u18 Z894 18),(R u117 Z1894 117),Z3086,Z4054⟩⟩,⟨⟨Z317,Z1184,(R u98 Z2148 98),Z3680⟩,⟨Z522,(R Z1388 u95 95),(R (R Z2482 u111 111) u128 128),Z3903⟩,⟨Z761,(R u34 (R u1 Z1663 1) 34),(R (R Z2883 u55 55) u64 64),Z3985⟩,⟨Z936,(R u98 Z1950 98),Z3195,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4115,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),Z2020,Z3458⟩,⟨Z348,Z1222,Z2228,Z3763⟩,⟨(R Z643 u45 45),(R u61 Z1457 61),(R (R Z2619 u55 55) u59 59),(R Z3929 u76 76)⟩,⟨Z791,Z1791,(R u123 Z2941 123),Z4019⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4146,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1070,Z2053,Z3539⟩,⟨Z404,Z1273,(R u109 Z2320 109),Z3826⟩,⟨(R u109 Z664 109),Z1510,Z2679,Z3952⟩,⟨Z823,(R u98 Z1837 98),(R u127 (R u123 Z3045 123) 127),Z4039⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1153 u31 31) u55 55),(R u109 Z2103 109),Z3616⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),Z2368,Z3866⟩,⟨Z718,(R (R Z1629 u31 31) u64 64),Z2753,Z3972⟩,⟨(R u82 Z903 82),(R u34 Z1912 34),(R (R Z3094 u59 59) u64 64),Z4059⟩⟩,⟨⟨Z329,Z1189,(R u98 Z2160 98),Z3688⟩,⟨Z550,Z1400,Z2488,Z3909⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1723 34),Z2901,Z3991⟩,⟨Z950,(R (R Z1983 u47 47) u55 55),Z3321,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4120,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1011 82),Z2031,Z3465⟩,⟨Z377,Z1226,Z2233,Z3773⟩,⟨(R u109 Z648 109),Z1478,(R u123 Z2629 123),(R Z3936 u76 76)⟩,⟨Z795,Z1799,(R u123 Z2954 123),Z4025⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4151 u126 126),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1087 18),Z2057,Z3553⟩,⟨(R u1 Z414 1),Z1285,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3831⟩,⟨Z678,Z1516,Z2692,Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,(R u127 (R u123 Z3055 123) 127),Z4044⟩⟩,⟨⟨(R Z296 u66 66),Z1158,(R u34 Z2119 34),Z3620⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1363 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3881⟩,⟨Z723,Z1644,(R u117 Z2782 117),Z3977⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R u63 (R u61 Z3128 61) 63),(R Z4064 u126 126)⟩⟩,⟨⟨Z333,Z1197,(R (R Z2191 u47 47) u59 59),Z3706⟩,⟨Z557,Z1404,(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨Z779,(R u98 Z1737 98),(R Z2908 u119 119),Z4000⟩,⟨Z966,(R Z2007 u119 119),Z3328,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1048 u53 53),Z2042,Z3491⟩,⟨Z387,Z1230,Z2250,Z3789⟩,⟨(R u109 Z653 109),(R Z1494 u95 95),(R Z2643 u119 119),Z3940⟩,⟨Z806,(R u34 Z1812 34),Z2966,Z4030⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1113 82),Z2063,Z3572⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2343,Z3854⟩,⟨Z700,Z1532,(R u117 Z2733 117),Z3962⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1881 117),(R u127 (R u123 Z3062 123) 127),(R Z4049 u126 126)⟩⟩,⟨⟨Z309,(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3637⟩,⟨Z516,Z1370,(R Z2461 u64 64),Z3899⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1654 u95 95) u128 128),Z2859,Z3981⟩,⟨Z917,(R u98 Z1943 98),(R u61 Z3183 61),Z4070⟩⟩,⟨⟨Z340,Z1211,(R u123 Z2199 123),Z3722⟩,⟨Z574,Z1421,(R u98 (R u82 Z2577 82) 98),(R Z3919 u76 76)⟩,⟨Z783,Z1746,Z2912,Z4011⟩,⟨(R u18 Z981 18),Z2011,Z3339,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),Z2017,Z3441⟩,⟨Z345,Z1216,Z2223,Z3760⟩,⟨Z620,Z1447,Z2604,(R Z3925 u76 76)⟩,⟨Z788,Z1779,(R u61 Z2930 61),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4140 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1064 117),Z2047,Z3524⟩,⟨Z401,Z1262,(R u109 Z2307 109),Z3800⟩,⟨(R u109 Z659 109),Z1500,Z2670,Z3946⟩,⟨Z817,(R u98 Z1828 98),Z2994,Z4035⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),(R u109 Z2096 109),Z3613⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),(R u109 Z2359 109),Z3863⟩,⟨Z713,(R Z1552 u126 126),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3967⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 (R u109 Z1898 109) 117),Z3091,Z4056⟩⟩,⟨⟨Z318,Z1185,(R u98 Z2154 98),Z3683⟩,⟨Z528,Z1394,(R (R Z2484 u111 111) u128 128),Z3904⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2884 u55 55) u64 64),Z3986⟩,⟨Z937,Z1958,Z3197,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),Z2021,Z3460⟩,⟨Z349,Z1223,Z2229,Z3764⟩,⟨Z645,(R u61 Z1465 61),(R (R Z2620 u55 55) u59 59),(R Z3931 u76 76)⟩,⟨Z792,(R Z1794 u97 97),(R u123 Z2942 123),Z4020⟩⟩,⟨⟨⟨Z173,Z4147,Z173,Z173⟩,(R u18 Z1077 18),Z2054,Z3540⟩,⟨Z405,Z1274,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3828⟩,⟨Z665,Z1512,Z2680,Z3954⟩,⟨(R Z824 u76 76),(R u98 Z1839 98),(R u127 (R u123 Z3049 123) 127),Z4041⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1154 u31 31) u55 55),(R u109 Z2109 109),Z3617⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),Z2370,Z3868⟩,⟨Z719,(R (R Z1630 u31 31) u64 64),Z2767,Z3973⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),Z4061⟩⟩,⟨⟨Z330,Z1190,(R u98 Z2161 98),Z3697⟩,⟨Z551,Z1401,(R Z2513 u53 53),Z3911⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2904,Z3994⟩,⟨Z960,(R (R Z1984 u47 47) u55 55),Z3324,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4121,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1012 82),Z2039,Z3467⟩,⟨Z378,Z1227,Z2236,Z3774⟩,⟨Z650,Z1479,(R u123 Z2634 123),(R Z3937 u76 76)⟩,⟨Z796,(R u34 Z1801 34),Z2958,Z4026⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4152 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),Z2058,Z3559⟩,⟨(R u1 Z415 1),Z1288,Z2329,Z3832⟩,⟨Z680,Z1527,Z2697,Z3959⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R u127 (R u123 Z3056 123) 127),Z4046⟩⟩,⟨⟨(R Z298 u66 66),Z1161,(R u34 Z2122 34),Z3632⟩,⟨Z512,(R (R Z1364 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),(R Z3895 u76 76)⟩,⟨Z724,Z1646,(R u117 Z2783 117),Z3978⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R u63 (R u61 Z3137 61) 63),Z4065⟩⟩,⟨⟨Z334,Z1200,(R (R Z2193 u47 47) u59 59),Z3716⟩,⟨(R Z561 u76 76),Z1406,(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨Z780,(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z4005⟩,⟨Z967,(R (R Z2008 u111 111) u119 119),Z3333,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1051,Z2043,Z3493⟩,⟨Z388,Z1231,Z2254,Z3791⟩,⟨(R u109 Z654 109),(R (R Z1495 u95 95) u125 125),Z2647,Z3942⟩,⟨Z807,(R u34 Z1813 34),Z2969,Z4031⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4157 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1114 82),Z2064,Z3575⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2344,Z3858⟩,⟨Z701,Z1534,(R u117 Z2736 117),Z3963⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 (R u109 Z1886 109) 117),(R u127 (R u123 Z3063 123) 127),Z4050⟩⟩,⟨⟨Z310,(R (R Z1180 u95 95) u119 119),(R u34 Z2135 34),Z3639⟩,⟨Z518,(R u123 Z1371 123),Z2472,Z3900⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1655 u95 95) u128 128),Z2878,Z3982⟩,⟨Z922,(R u98 Z1944 98),(R u61 Z3184 61),Z4071⟩⟩,⟨⟨Z341,Z1212,(R u123 Z2210 123),Z3724⟩,⟨Z588,Z1425,(R u98 (R u82 Z2583 82) 98),(R Z3921 u76 76)⟩,⟨Z784,Z1751,(R u61 Z2917 61),Z4012⟩,⟨(R u18 Z982 18),Z2013,Z3359,Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
