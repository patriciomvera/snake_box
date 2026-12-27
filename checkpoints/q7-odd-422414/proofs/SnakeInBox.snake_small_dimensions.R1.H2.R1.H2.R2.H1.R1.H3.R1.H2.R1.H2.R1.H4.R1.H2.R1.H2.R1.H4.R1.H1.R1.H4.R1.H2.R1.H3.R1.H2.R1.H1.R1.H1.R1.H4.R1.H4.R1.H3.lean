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
private def s2539143 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524477583) (lf 13060808269526108487714) (lf 16241279000)) (node (lf 113811198697607) (lf 12685090997) (lf 7852679251) (lf 126455514972206)) (node (lf 12550660251) (lf 12953559221) (lf 3440927) (lf 15435874405)) (node (lf 1368103) (lf 114912858300559) (lf 3457383) (lf 1368103))) (node (node (lf 11208302727) (lf 35737416572945) (lf 1612345298024710182) (lf 16643981340)) (node (lf 3422724115) (lf 35737953558581) (lf 16712114419) (lf 105565599039546)) (node (lf 87971601793174) (lf 581699) (lf 3522863) (lf 87971601793174)) (node (lf 8486322021408760414342) (lf 114912858284177) (lf 3309941) (lf 8486322021408760414342))) (node (node (lf 13624270987) (lf 132504104607913) (lf 136905372803273) (lf 11677319203)) (node (lf 47830836387863) (lf 136902151184565) (lf 66527500640313) (lf 126456722931776)) (node (lf 35736342732825) (lf 118211393151111) (lf 3547567) (lf 35736342732825)) (node (lf 10994520700901422022666) (lf 1761367) (lf 86871082516496) (lf 10994520700901422022666))) (node (node (lf 43433863536647) (lf 133602810945683) (lf 1974509) (lf 15436374118)) (node (lf 118209782145159) (lf 103366643826858) (lf 3162371) (lf 131955220676686)) (node (lf 811043) (lf 8560262142083443769480) (lf 3490135) (lf 811043)) (node (lf 7315365933) (lf 66526963769429) (lf 229400) (lf 7315365933)))) (node (node (node (lf 1204359) (lf 96768768655502) (lf 860261) (lf 11677319196)) (node (lf 7600842263877932630150) (lf 1499191) (lf 7718330419) (lf 102266795671606)) (node (lf 10478020867438799962132) (lf 35738222010417) (lf 3178789) (lf 16241279077)) (node (lf 56628003266567) (lf 114363102445710) (lf 3342697) (lf 56628003266567))) (node (node (lf 11208417415) (lf 97318524526737) (lf 15638257831) (lf 100066161770526)) (node (lf 3422773267) (lf 66524816023607) (lf 2040051) (lf 12483035194)) (node (lf 1318945) (lf 696397) (lf 3326259) (lf 1318945)) (node (lf 3825606697) (lf 131955422724240) (lf 3424633) (lf 3825606697))) (node (node (lf 11543879818) (lf 8855234388183685070992) (lf 8855486620552901755048) (lf 12482723875)) (node (lf 47832446984211) (lf 1116998273120780456) (lf 1693419987324829752) (lf 13825065027)) (node (lf 53330676293661) (lf 5973352521) (lf 3293515) (lf 53330676293661)) (node (lf 12550774955) (lf 1540278906820018198) (lf 102264245534736) (lf 12550774955))) (node (node (lf 113809185431691) (lf 8929043885775664726162) (lf 1974385) (lf 16241680498)) (node (lf 963870386419851398) (lf 102816283967642) (lf 3293443) (lf 14362124374)) (node (lf 1859747) (lf 13893197963) (lf 3440993) (lf 1859747)) (node (lf 12685025453) (lf 14564376776) (lf 11677319192) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 62125695688749) (lf 1908965) (lf 548892)) (node (lf 97317584773257) (lf 1396146674501828630) (lf 16443662515) (lf 117659958689846)) (node (lf 1288047087694594070) (lf 1441187618644951072) (lf 3309861) (lf 131956831289446)) (node (lf 96218610196615) (lf 62127843434569) (lf 3375473) (lf 96218610196615))) (node (node (lf 110510650499207) (lf 132503030849705) (lf 1044962122311188646) (lf 113260301500446)) (node (lf 12013723795) (lf 66524816023605) (lf 1990887) (lf 131953878499386)) (node (lf 53328528793629) (lf 1630279) (lf 3506487) (lf 53328528793629)) (node (lf 12416524455) (lf 12470512450370236071954) (lf 3187075) (lf 12416524455))) (node (node (lf 25840603766799) (lf 63225610018867) (lf 15906463915) (lf 1335363)) (node (lf 47832446984199) (lf 4094124059) (lf 136905641238713) (lf 16107044931)) (node (lf 53330676293649) (lf 14564270279) (lf 3457359) (lf 53330676293649)) (node (lf 11745452171) (lf 14430036119) (lf 117657408552976) (lf 11745452171))) (node (node (lf 96217938927759) (lf 7852171315) (lf 1657386792259289136) (lf 102266258800686)) (node (lf 17044376608779) (lf 35738222026781) (lf 3482023) (lf 133055269191766)) (node (lf 1482915) (lf 7315529805) (lf 3539297) (lf 1482915)) (node (lf 8707709976289488486540) (lf 1663131) (lf 548888) (lf 8707709976289488486540)))) (node (node (node (lf 2617368583) (lf 62126769446959) (lf 57731273252903) (lf 1875996)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 2007157) (lf 126456051843126)) (node (lf 88521357615255) (lf 106115490054320) (lf 3359023) (lf 136355548954736)) (node (lf 127005875364007) (lf 62128917192781) (lf 3506545) (lf 127005875364007))) (node (node (lf 5033287691) (lf 106114751766673) (lf 108807751456828358694338600) (lf 126454441230366)) (node (lf 1220754) (lf 106115288719541) (lf 1892535) (lf 113262583201856)) (node (lf 35736342749201) (lf 127007486189767) (lf 3440961) (lf 35736342749201)) (node (lf 15637881001) (lf 133055269986450) (lf 3416479) (lf 15637881001))) (node (node (lf 43432789794827) (lf 92487031319405306755432466) (lf 15839346858) (lf 14362632278)) (node (lf 118209782145171) (lf 103916399648939) (lf 2007277) (lf 13825212494)) (node (lf 12886220944) (lf 15638077641) (lf 3342675) (lf 12886220944)) (node (lf 4094009387) (lf 66526963769431) (lf 126453501706256) (lf 4094009387))) (node (node (lf 113810124955787) (lf 7852236853) (lf 132506990543024) (lf 117659421818926)) (node (lf 102815008776339) (lf 106115557187757) (lf 3522841) (lf 15435874400)) (node (lf 1482925) (lf 1504246261309063238) (lf 3309923) (lf 1482925)) (node (lf 1360113478899417102) (lf 193520556769312) (lf 827416) (lf 1360113478899417102))))) (node (node (node (node (lf 155659) (lf 96768768688294) (lf 16309346531) (lf 16643981336)) (node (lf 113811198828687) (lf 16443187381) (lf 7852679219) (lf 131953073193006)) (node (lf 12550627475) (lf 12953559213) (lf 3473695) (lf 15436914790)) (node (lf 30239724216359) (lf 114363102478534) (lf 3506535) (lf 30239724216359))) (node (node (lf 10134610055) (lf 62126769446953) (lf 15638257891) (lf 10603487262)) (node (lf 5570207763) (lf 66524279136309) (lf 16443662517) (lf 12482797626)) (node (lf 87971601793166) (lf 614467) (lf 3162419) (lf 87971601793166)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 3342709) (lf 8486322024707295297670))) (node (node (lf 11476885643) (lf 132503030800529) (lf 136905372803241) (lf 11678277678)) (node (lf 47832447000599) (lf 136902151184553) (lf 1693419988130267224) (lf 131954281152576)) (node (lf 53328528777241) (lf 127007486173319) (lf 3178821) (lf 53328528777241)) (node (lf 102816082665643) (lf 1540279456911474758) (lf 10939924496) (lf 102816082665643))) (node (node (lf 43433863667727) (lf 102816619585683) (lf 16175177901) (lf 16107044899)) (node (lf 963857191810515078) (lf 103366643826842) (lf 3187075) (lf 133054732320846)) (node (lf 1368227) (lf 1663051) (lf 3539287) (lf 1368227)) (node (lf 11879686315) (lf 53332287234073) (lf 10603446296) (lf 11879686315)))) (node (node (node (lf 1335431) (lf 96218677297294) (lf 893029) (lf 12214255644)) (node (lf 88520417992841) (lf 31339772698647) (lf 7718199347) (lf 105565330604086)) (node (lf 10478020867438799962124) (lf 1441187618913452080) (lf 3195173) (lf 16242221170)) (node (lf 88858040197222780681601030) (lf 113813011087502) (lf 3244397) (lf 88858040197222780681601030))) (node (node (lf 13355901063) (lf 132503030849709) (lf 15504007367) (lf 102265185058846)) (node (lf 5570453523) (lf 66524279136297) (lf 2040039) (lf 12483076154)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 3359031) (lf 18144022470681)) (node (lf 7046832169) (lf 1728595) (lf 3449251) (lf 7046832169))) (node (node (lf 1171471) (lf 8855301943827363070096) (lf 9150634525732254580904) (lf 12483584058)) (node (lf 30238650327047) (lf 1531963) (lf 16712114409) (lf 14362001475)) (node (lf 35736342700049) (lf 7047094345) (lf 3342667) (lf 35736342700049)) (node (lf 11611234443) (lf 14564384919) (lf 105562780467216) (lf 11611234443))) (node (node (lf 87420906365063) (lf 8929061900174174208146) (lf 1657386792527921232) (lf 16643981347)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 3326211) (lf 15369683030)) (node (lf 10773348927599370633250) (lf 13893197963) (lf 3473761) (lf 10773348927599370633250)) (node (lf 11879686285) (lf 16644776150) (lf 12214255640) (lf 11879686285)))) (node (node (node (lf 89070240874630) (lf 35737416622121) (lf 1941733) (lf 13825064988)) (node (lf 114910844690577) (lf 1396146674501730326) (lf 16309313747) (lf 12214599734)) (node (lf 1288047087694594062) (lf 106115557171377) (lf 3326245) (lf 133056342933606)) (node (lf 127005338443943) (lf 62128917192783) (lf 3441009) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 106114751783057) (lf 1908841) (lf 117658348077086)) (node (lf 14161207443) (lf 35737953443865) (lf 1990871) (lf 133053390143546)) (node (lf 18144022437905) (lf 56630687948871) (lf 3522871) (lf 18144022437905)) (node (lf 15637749927) (lf 16309215443) (lf 3219847) (lf 15637749927))) (node (node (lf 43432789811215) (lf 32439284424723) (lf 15235375275) (lf 13825064995)) (node (lf 84023517438318590189256710) (lf 3959840811) (lf 1121530463204868280) (lf 16241279043)) (node (lf 106113677910161) (lf 15638012103) (lf 3490127) (lf 106113677910161)) (node (lf 12550758539) (lf 972895731106496662) (lf 9664462864) (lf 12550758539))) (node (node (lf 113810124972175) (lf 4094107701) (lf 132506789224625) (lf 105564793733166)) (node (lf 32437673631771) (lf 35738221977629) (lf 3514795) (lf 136353804124246)) (node (lf 1417385) (lf 5436448781) (lf 3162467) (lf 1417385)) (node (lf 1433647) (lf 14161633435) (lf 13825064984) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 1612345848116297798) (lf 15435874332)) (node (lf 7674638256168252850312) (lf 12282388631) (lf 66528306159701) (lf 131953610063926)) (node (lf 88521357615247) (lf 106115490054304) (lf 3440943) (lf 136355683172466)) (node (lf 127005338427527) (lf 62128917192777) (lf 3539313) (lf 127005338427527))) (node (node (lf 2885902347) (lf 132504104607917) (lf 132506789404873) (lf 131951999451166)) (node (lf 1237015) (lf 106115288719529) (lf 1761463) (lf 117660629778496)) (node (lf 53328528793617) (lf 118210990497927) (lf 3473729) (lf 53328528793617)) (node (lf 15637749897) (lf 7852433491) (lf 3383707) (lf 15637749897))) (node (node (lf 43433863536651) (lf 102816619602099) (lf 15168258218) (lf 786467)) (node (lf 100615985488007) (lf 103916399648923) (lf 2007229) (lf 13825253454)) (node (lf 319523) (lf 15638143177) (lf 3359063) (lf 319523)) (node (lf 7315234859) (lf 53332287348761) (lf 131951059927056) (lf 7315234859))) (node (node (lf 113811198697611) (lf 12416622771) (lf 132506722107568) (lf 11677728814)) (node (lf 10671579283) (lf 12953559227) (lf 3391773) (lf 16107044960)) (node (lf 1876141) (lf 1504246261309063182) (lf 3342691) (lf 1876141)) (node (lf 1360113478899384334) (lf 193520556703776) (lf 1875992) (lf 1360113478899384334))))) (node (node (node (node (lf 9518817198302440800262) (lf 792729753094504590) (lf 1089997568963535010) (lf 10603446300)) (node (lf 6420178585566483398790) (lf 16443220149) (lf 64329148424243) (lf 133052584837166)) (node (lf 12550627467) (lf 864795044787683500) (lf 3490079) (lf 16107044965)) (node (lf 56628003282983) (lf 936862535504150670) (lf 3539303) (lf 56628003282983))) (node (node (lf 11208351879) (lf 62126769446929) (lf 128108608643239) (lf 10940039198)) (node (lf 1812127763) (lf 35737953558569) (lf 16712114357) (lf 113262180548666)) (node (lf 87971601760398) (lf 680003) (lf 3277107) (lf 87971601760398)) (node (lf 1384489) (lf 132505178546321) (lf 3252619) (lf 1384489))) (node (node (lf 13624369291) (lf 132504104607889) (lf 132506789159081) (lf 12214255651)) (node (lf 30238650327059) (lf 1116998273120780468) (lf 1693419988130267192) (lf 133053792796736)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 3342661) (lf 35736342732817)) (node (lf 11745468587) (lf 1540279456911474710) (lf 95667175669776) (lf 11745468587))) (node (node (lf 87420906365067) (lf 133603213631667) (lf 1941677) (lf 16107462768)) (node (lf 963870386419851410) (lf 103366643761306) (lf 3227907) (lf 136353267253326)) (node (lf 1400995) (lf 1486229663507824650) (lf 3318163) (lf 1400995)) (node (lf 12684992683) (lf 66526963769369) (lf 286744) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 1450033) (lf 958565) (lf 12482723868)) (node (lf 97317584773263) (lf 30239992635415) (lf 13651113095330339110962) (lf 12214362166)) (node (lf 1302559) (lf 1441187618913452064) (lf 3227941) (lf 16643981413)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 3342701) (lf 88859811120682653817520134))) (node (node (lf 13356032135) (lf 106114751783081) (lf 15504007335) (lf 105563719991326)) (node (lf 10403094675) (lf 66524279136281) (lf 2040023) (lf 15369453626)) (node (lf 18144022470673) (lf 1876169) (lf 3424567) (lf 18144022470673)) (node (lf 7046897705) (lf 47834460741651) (lf 3506553) (lf 7046897705))) (node (node (lf 17043571204107) (lf 1466419) (lf 9150666052578913616040) (lf 12885426211)) (node (lf 47830836371463) (lf 4094124083) (lf 16712114361) (lf 786499)) (node (lf 53328528744465) (lf 7047159881) (lf 3359055) (lf 53328528744465)) (node (lf 102816082649227) (lf 118211661586583) (lf 9664225296) (lf 102816082649227))) (node (node (lf 96216999387271) (lf 1482805) (lf 1657386792527921200) (lf 16644333688)) (node (lf 1269787) (lf 35738222026805) (lf 3350935) (lf 126458199326806)) (node (lf 1384611) (lf 1663115) (lf 3490145) (lf 1384611)) (node (lf 15906250925) (lf 1728715) (lf 12482723864) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 62125695688745) (lf 2007269) (lf 14362001436)) (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 16309313715) (lf 12214640694)) (node (lf 1288047087694561294) (lf 106115557105825) (lf 3162407) (lf 136354877866086)) (node (lf 127004935774343) (lf 53331750412305) (lf 3457393) (lf 127004935774343))) (node (node (lf 1812062219) (lf 132504104607919) (lf 66528037642343) (lf 10603986974)) (node (lf 12013756563) (lf 66524816023593) (lf 1990839) (lf 136351925076026)) (node (lf 35736342749209) (lf 56630151012359) (lf 3350935) (lf 35736342749209)) (node (lf 12416589993) (lf 14430134419) (lf 3244411) (lf 12416589993))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 15839543498) (lf 13825761358)) (node (lf 100615985488019) (lf 3959840795) (lf 942139) (lf 16643981379)) (node (lf 10805821584) (lf 13490512009) (lf 3539279) (lf 10805821584)) (node (lf 6862972516324592599178) (lf 1777753) (lf 9664503824) (lf 6862972516324592599178))) (node (node (lf 113811198713999) (lf 3825639445) (lf 132506990739664) (lf 11677491246)) (node (lf 32437673615379) (lf 35738221912093) (lf 3547567) (lf 827488)) (node (lf 1482921) (lf 1695823) (lf 3228003) (lf 1482921)) (node (lf 25841409253391) (lf 14094516378) (lf 14362001432) (lf 25841409253391)))) (node (node (node (lf 4764917767) (lf 35737416605713) (lf 1612345848116297766) (lf 16107044892)) (node (lf 1204243) (lf 828762948696850582) (lf 66528306159669) (lf 133053121708086)) (node (lf 88521357582479) (lf 106115489988768) (lf 3457327) (lf 88521357582479)) (node (lf 8486322024707362447522) (lf 62128917192721) (lf 3359091) (lf 8486322024707362447522))) (node (node (lf 10403045515) (lf 132503030833297) (lf 132506789404841) (lf 133051511095326)) (node (lf 17044108140563) (lf 136902151184567) (lf 1117025763931635894) (lf 12885688384)) (node (lf 53330676293663) (lf 127007083520135) (lf 3506497) (lf 53330676293663)) (node (lf 8560118009301034123400) (lf 5973385237) (lf 9663873040) (lf 8560118009301034123400))) (node (node (lf 25840603750407) (lf 102816485367955) (lf 1941613) (lf 1335392)) (node (lf 118208171532423) (lf 103916399583387) (lf 1941693) (lf 15369617486)) (node (lf 352291) (lf 14564270217) (lf 3424599) (lf 352291)) (node (lf 3288702989) (lf 66526426882121) (lf 133050571571216) (lf 3288702989))) (node (node (lf 96217938911367) (lf 12685058227) (lf 1990771) (lf 11677769774)) (node (lf 102815008776331) (lf 12685107381) (lf 3359007) (lf 16241279072)) (node (lf 1876149) (lf 1504246261309030414) (lf 3359079) (lf 1876149)) (node (lf 1360112928808026126) (lf 1585320401054597152) (lf 15435874328) (lf 1360112928808026126))))) (node (node (node (node (lf 1138823) (lf 96768768688270) (lf 827491) (lf 1335324)) (node (lf 7600770206283894702214) (lf 9002857885867424759956) (lf 7718330451) (lf 136351119769646)) (node (lf 837756402512576650) (lf 1581121) (lf 3522847) (lf 16108003440)) (node (lf 56628540203047) (lf 114363102478478) (lf 3211625) (lf 56628540203047))) (node (node (lf 13355835527) (lf 106114751783085) (lf 15638257863) (lf 95668115193886)) (node (lf 5570224147) (lf 35737953558553) (lf 1117027414004498612) (lf 117660227125306)) (node (lf 87421510402190) (lf 811075) (lf 3309875) (lf 87421510402190)) (node (lf 3825541159) (lf 114912791167120) (lf 3375481) (lf 3825541159))) (node (node (lf 13624500363) (lf 7084346957107568115856) (lf 136904835670185) (lf 12215148598)) (node (lf 47830836371475) (lf 1116994424628740264) (lf 1693419988130136120) (lf 136352327729216)) (node (lf 53328528777233) (lf 1035945575865442438) (lf 3244363) (lf 53328528777233)) (node (lf 102815948431499) (lf 1540279456911376406) (lf 100065222246416) (lf 102815948431499))) (node (node (lf 96216999387275) (lf 133603213598867) (lf 16175177901) (lf 16241279011)) (node (lf 963870385950048390) (lf 846779546229620890) (lf 3285391) (lf 14362083414)) (node (lf 1466531) (lf 1695947) (lf 3375457) (lf 1466531)) (node (lf 15906218155) (lf 136903762043081) (lf 1335320) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 35737416622125) (lf 1876195) (lf 12885426204)) (node (lf 114909770817679) (lf 1396146674501828646) (lf 16443662563) (lf 113261912113206)) (node (lf 17044242358287) (lf 1441187618913386528) (lf 3260709) (lf 16644874360)) (node (lf 100617059377319) (lf 62127843434573) (lf 3285391) (lf 100617059377319))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 15503777959) (lf 10603749406)) (node (lf 10403111059) (lf 35737953542169) (lf 2039991) (lf 126456320278586)) (node (lf 35736342749213) (lf 1867976) (lf 3473719) (lf 35736342749213)) (node (lf 11879653543) (lf 63227757748243) (lf 3539321) (lf 11879653543))) (node (node (lf 25839664226315) (lf 32439284441139) (lf 15906660523) (lf 12886237248)) (node (lf 47832447049751) (lf 4094124075) (lf 16711884985) (lf 15435874371)) (node (lf 53330676293657) (lf 14027399367) (lf 3440975) (lf 53330676293657)) (node (lf 12550791339) (lf 14430134423) (lf 113259361976336) (lf 12550791339))) (node (node (lf 113809185431687) (lf 3825639475) (lf 1657386792527724592) (lf 100067235512366)) (node (lf 17044376608787) (lf 35738222026797) (lf 3449251) (lf 131955757547606)) (node (lf 1417379) (lf 7315497035) (lf 3514795) (lf 1417379)) (node (lf 15906218125) (lf 1728667) (lf 12885426200) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 1892455) (lf 786460)) (node (lf 7674566190327676371080) (lf 12416639155) (lf 1099011914909499570) (lf 15369420854)) (node (lf 1288046537603203086) (lf 106115288670369) (lf 3162411) (lf 133057014022256)) (node (lf 100617059360903) (lf 62127843434513) (lf 3482023) (lf 100617059360903))) (node (node (lf 2885804043) (lf 132503030849681) (lf 108807456308923179341512744) (lf 15369224222)) (node (lf 14161436819) (lf 66524816023577) (lf 1892567) (lf 12885450816)) (node (lf 53328528793625) (lf 118211393167559) (lf 3375425) (lf 53328528793625)) (node (lf 15637815465) (lf 16309182611) (lf 3342715) (lf 15637815465))) (node (node (lf 25840603750411) (lf 63225610002451) (lf 15839543466) (lf 14362001443)) (node (lf 118208171532435) (lf 3959775259) (lf 25368084538) (lf 117661569302606)) (node (lf 12886220958) (lf 14564335817) (lf 3293523) (lf 12886220958)) (node (lf 3288703019) (lf 66526426882133) (lf 15369109520) (lf 3288703019))) (node (node (lf 96217938911371) (lf 7852204085) (lf 132506990739632) (lf 113261375242286)) (node (lf 32437673615371) (lf 106115557187765) (lf 3162391) (lf 1876064)) (node (lf 1876137) (lf 44535523139655) (lf 3260771) (lf 1876137)) (node (lf 1360113478899417126) (lf 193520556769360) (lf 786456) (lf 1360113478899417126)))) (node (node (node (lf 10134560903) (lf 62126769446957) (lf 1612345848116068390) (lf 16241279004)) (node (lf 1812111379) (lf 1515577) (lf 13724904574675183108148) (lf 136351656640566)) (node (lf 720663361889681550) (lf 106115221553312) (lf 3506479) (lf 720663361889681550)) (node (lf 8486285992611741450374) (lf 132505178595529) (lf 3277173) (lf 8486285992611741450374))) (node (node (lf 11476787339) (lf 106114751733905) (lf 136904835915977) (lf 136350046027806)) (node (lf 30238650343447) (lf 136901614297257) (lf 2039929) (lf 15369502784)) (node (lf 18143888220177) (lf 127008023109831) (lf 3522881) (lf 18143888220177)) (node (lf 1400875) (lf 7852433429) (lf 9663905808) (lf 1400875))) (node (node (lf 43432789794823) (lf 133603213615283) (lf 1639370194458083372) (lf 15435874339)) (node (lf 118209782210711) (lf 102816351084699) (lf 16376496316) (lf 126457662455886)) (node (lf 417827) (lf 15638012041) (lf 3473751) (lf 417827)) (node (lf 7315267629) (lf 66526426882073) (lf 136349106503696) (lf 7315267629))) (node (node (lf 113810124955783) (lf 16443154611) (lf 7852679267) (lf 15369355310)) (node (lf 10671579275) (lf 12685107373) (lf 3408159) (lf 16643981408)) (node (lf 1026919682631073954) (lf 1504245711217672206) (lf 3424615) (lf 1026919682631073954)) (node (lf 97318524510351) (lf 1859683) (lf 16107044888) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c762e9821b0cf5 0x19ca205c40b08bd 0x172a38fc21b044a 0x1c7e38f85c50432) (w 0xcba390c39306f1 0xd3c1c3472386ae 0x1c7c23847258716 0x1ca602881f88e4f)) (q (w 0x13f2395c5bb0af9 0x1cb629b84fd8b76 0x16ac28d472f8222 0x1bfa399c57f0e63) (w 0x17f239ac6f9086a 0x16ec29b473787ca 0x1bec1f285fe8e73 0x13d429f473b8e32))) (q (q (w 0x140239ec3110a7f 0x1be239fc57f0b56 0x14f239bc7150e6e 0x1d06282831109e6) (w 0x14e43a1c5ab0b51 0x1d1e18884c50e8b 0x1d262d485ab0b25 0x15a23a5c5bb0a31)) (q (w 0xff42d4c5a90b56 0x130a3a7c4c70e9b 0x13f42b34751886a 0x169a3aac1150ea7) (w 0x16ec2b347578b76 0x1d6e39585a68eb3 0x1d76388839d0bb1 0x14623afc4f10b01)))) (q (q (q (w 0x1d5c29545198e72 0x1d5e1f285f48e73 0xcba3b0c5bb0b21 0x13d428347638742) (w 0x14342d2858a8a0f 0x82a22fc16b08be 0x61c0fb450d839e 0x1d963a585908b17)) (q (w 0xc423b3c3df0bed 0x165c28147698432 0x5341fe476b8a3a 0x10d4393476d873a) (w 0x4f409c85d28e4f 0xff426084708edf 0x14dc2b385910622 0x59c13380128ee3))) (q (q (w 0x148e2d885228ee7 0xa3a3bac0df024d 0x1d842be47778552 0x11b23bcc46b0afb) (w 0x44a3a4c4c90e92 0x2fc08a477b8ed6 0x79c26f477d826e 0x118423a477f83ca)) (q (w 0x1e0e23084548f03 0x1e16187872d0229 0x4a3c3c0830245 0x20c34747898cb2) (w 0x1dc009478b8cde 0x15b23c6c66f0c8e 0x1e4629e878f8ade 0x165c2a8479387f6))))) (q (q (q (q (w 0x1e5e120831e8f2b 0x147c2a9c56f0aa5 0x1e6e277852c8f33 0xc3a3cec75307f5) (w 0x193c009479f8f26 0x197632e80128c9f 0x1472325c64b0025 0x14ec0fd851d89e2)) (q (w 0x1b64041867a8f43 0x1e962dd852a8f47 0x1ea614987a78a6e 0xa4c3d5c4f30a61) (w 0x16ac2ae47ad8a0a 0xf1c3d7c5010abb 0x156e2dd855a8f63 0x1e6c28047b38b4e))) (q (q (w 0x14143d582948f6b 0x191e32380128f6f 0x7ec27ac4f50a41 0x1ee62ae854e8a43) (w 0x1eee18182270639 0x1aec34882a90de5 0x1a441ec869e8f7b 0x156c2b347bf8d26)) (q (w 0x13ce27985048f83 0x1a4c35e82a90dfd 0xbdc116817e8a0b 0x1a9c37586590cf2) (w 0x20c10347c383d2 0x96427385248f8b 0x19640bf44e78a1e 0x150c195450f8dd6)))) (q (q (q (w 0x104c20a84de8a4b 0x5ac27685128a87 0xcac13a854509db 0x144e03b812284eb) (w 0x159a32cc2fb05c5 0x1e4418747c78e96 0x1f2e08081268f93 0x80a3e6c0790c9d)) (q (w 0x1dc09347cf839e 0x1f3435c47d181fa 0x1f4e0e784588f9b 0xc3a3eac083024d) (w 0x3ec09047d78f42 0x1f6e2dd854c8fb3 0x1f7e1be87dd8ace 0x13be277857f083d))) (q (q (w 0x14b23f0c75f0abd 0x8ec18e452d8e62 0x1ec408a47318606 0x1f962d5854e8fc7) (w 0x1f9e35782f10c35 0x1fa630f82f10d65 0x4523f5c435083d 0x190c00947ed8e82)) (q (w 0x195632a80128c87 0x4523f7c1cd040d 0x67a3f8c1fb0ed6 0xd64225419f82c6) (w 0x8223f9c47908ee 0x186a3fac18f045a 0x1fde357863901e6 0x1fe617b825b05c1)))))) (q (q (q (q (q (w 0x1a1a3fdc4f10b29 0xb123fec67907b2 0xb1a162c2c902ea 0xc42164c17302f2) (w 0x16ec2ce47ff842e 0x16ee0d8819c8b3b 0xe2a400c24d05c1 0xe341c448038682)) (q (w 0x12dc2598712900b 0x1bb425886f0900f 0xb8a403c8071013 0x17d2405c27b0502) (w 0x14b40fe480d829e 0x14242d884e0901f 0x131a408c16b000a 0xf9426348138936))) (q (q (w 0x1bfc15685f6902b 0x1c5425b86f2902f 0x12ac25686ec9033 0xa9c2fa48199032) (w 0x12a425686f09037 0x1c6c25986f2903b 0x12d4378481f903a 0x12cc34e48218d22)) (q (w 0xc3a410c8210976 0x12411c1f90a32 0xd12270c4e309c2 0xe1c25c84e3869e) (w 0x341b480e70716 0xe22412c127000e 0x3fc41248278056 0xa4c39c84c8904b)))) (q (q (q (w 0xe2c27183868e73 0x58c0b2820a89c7 0xa9c15486029053 0x6760b1819c9057) (w 0x19bc416c2a90ce5 0x20c61cf832e905f 0x1152419c2ad098d 0xab440a483586ce)) (q (w 0x20de1f2874d102b 0x108241cc0bb024d 0x103c202483b830e 0x1fc092483d82d2) (w 0x2106278852e907f 0x210e021804508b5 0xe2a422c45d08ad 0xd641d3484786ce))) (q (q (w 0x116a424c47708f2 0xc42425c03f0082 0x10d4264484d8552 0x21462308456909f) (w 0x14ea2a6c7610a99 0xb410444f189e2 0x13c627885948ec3 0x11c22cac2ad0be5)) (q (w 0x17d2429c435073a 0xaa43164855855a 0x12bc256869090af 0x216e26e845490b3) (w 0x2176021803f0245 0x217e25584a90809 0x218625a84b90809 0x40c431c3b507e9))))) (q (q (q (q (w 0x1bc0ea801310cb 0xa42433c03f00ea 0x21ae18688698f4e 0xe2c436c337065d) (w 0x7940f4820690df 0x21ce0d7820690e3 0x82c0d780290341 0x21042c04875840e)) (q (w 0x21061e783f48b03 0x11d243bc49909bd 0x1d940fc48798876 0x21f608082e890f7) (w 0x190a43fc4330835 0x1952440c07f0106 0x3ec440867700fa 0x220e0928121007a))) (q (q (w 0x176a442c36707e9 0x7cc10c8683042e 0x222615686c6910f 0x15fa1d9c3b307e9) (w 0xcfc1c545ab8b56 0x223604183869117 0x1f3635c807f0f99 0x92a447c0fb024d)) (q (w 0x6dc225489182f2 0x131a225c47508f2 0x934174489387be 0x107c2c08292912b) (w 0x22660e8820a912f 0x11ba44dc36d07e9 0x20c1c5487b90f6 0x179e2f38012913b)))) (q (q (q (w 0xc7244fc79b0521 0x2042450c31f0502 0x4a451c24f04a6 0x6d4163416d82da) (w 0x48a452c31d0636 0x99417448a780ca 0x22ae0c385fc9153 0x22b60bb8033065d)) (q (w 0xff23e4c7c907f1 0x15bc2cc48af873a 0x22ce1b383829163 0x171a45ac3db07f1) (w 0x22e633788b780a2 0xf12273c4e702d5 0xfe245dc1110f5e 0x30408848bd8ea6))) (q (q (w 0x12cc25b8404917f 0xa443da8114880b 0x230e08082e29183 0xfd4462c45305d1) (w 0x90423b48c78202 0x232e3ee83f69193 0xff2466c39306f6 0x11ea467c3c70f82)) (q (w 0xc44264820d0866 0xa1417048d1856e 0x1d4c1fe428584fe 0x44246ac11311a7) (w 0x1d3426448d781e6 0x82a3a6c43507ca 0xf41c3487390e6 0x22c42b648d9808a))))))) (q (q (q (q (q (q (w 0x22c61b6845a8adb 0xde246dc1370bd1 0x158246ec3fd0fba 0x1ed414847ab8f56) (w 0xf143d781148f6b 0x2386469811091bf 0x442471c39308d5 0x239606787b18f62)) (q (w 0xfe2473c1d31151 0x5342f448e987ca 0x236c31348eb8b8a 0x23be1f285e891db) (w 0x442195c5450655 0x14aa2a2c0ed11b6 0x1e4093452b8eb2 0x1de63bc841a8eb3))) (q (q (w 0x19bc46dc2ad0bd1 0x30c0a788ce91e3 0x23d61ed85e891e7 0x1de621a83930ef1) (w 0x48a2b0c56f0ac1 0x1504299456f8252 0xe1c01383828a67 0x23e647a867891ef)) (q (w 0x23ee235856d07ed 0xe4c390854d08d5 0x23fe120831891fb 0x24062e280730c4d) (w 0x240e1c188f70689 0xcba482c39308dd 0x33c08849078cfe 0x242e15b85e89213)))) (q (q (q (w 0xf12486c4350835 0xfda487c5690aba 0x130a488c3c70f82 0x12641fb89138b52) (w 0x544480491589be 0x1f741fd4901827a 0x14c48cc37b122f 0x44a48dc3950276)) (q (w 0x15462a885970a06 0xfd22cbc7df07f9 0x232c39047df820a 0x30409b88ce9197) (w 0x247e0678290923b 0x1a0a485c90b0ce5 0xc32490c681121a 0x15fa491c4c90e8a))) (q (q (w 0xd8c22a457f8fca 0x83421984768fcb 0x20bc0a883110992 0x236c264482f8ce6) (w 0xe4c46548db8866 0xd8c1b386770666 0xccc39048cb87ea 0xb640f281d4924b)) (q (w 0x24a61c683fc924f 0xc42495c0530225 0x59c135492d854e 0x68e0b181a284d7) (w 0x9a2253c415094d 0x5940ea426982ce 0x6860b181a083ab 0x1132224c4110891))))) (q (q (q (q (w 0x1e4440444d8822 0x16ee0b185ba9103 0x218242fc16910bd 0x5a4202486182d2) (w 0x249e0b38926880b 0x127a21bc409086d 0xc8c1b2440d881a 0x7060ae81c086cb)) (q (w 0x96221cc4090871 0x56c0c5425982be 0xec619283b08317 0x10020c6c15b0319) (w 0x1dc44c440182c2 0x226642a86f2893f 0x2092414c82910e9 0x594433482580f2))) (q (q (w 0x21d61ed88f290cf 0x12274c4e90009 0x139400244eb89d6 0x1396284816a800b) (w 0x5aa284c50b02d5 0x16d426b416b8a22 0x135e2db84d68a17 0x13e227dc5b909f5)) (q (w 0x16c42b944f98a82 0x13de2d884f68a23 0x145a28ac5b10a29 0x16cc28445178b62) (w 0x15062d285748a13 0x15da002c5a50009 0x15942a445738b1e 0x155e2b285568a93)))) (q (q (q (w 0x14a2274c56509d1 0x14d427545298a6a 0x58e0b1801289d7 0x4a0b8c1710025) (w 0x594009416982d2 0x59e0b3801282cb 0x4a0b7c16f0025 0x189400945358ca2)) (q (w 0x15d633080128acb 0x4a2bbc6690025 0x181c009458f8cca 0x16c633680128b4b) (w 0x5fa009c5c30025 0x3c0bf400b8016 0x46008817e801f 0x5fe20383270801))) (q (q (w 0x1006007800b02cd 0x11ba203c2f10619 0x149a2d9c30f09e2 0x1ecc1e2452789d2) (w 0x1ee41bf45b5898e 0x16de05d804b078e 0x189a2dcc55106fd 0x1fec23745c38226)) (q (w 0x18963a284c88c0f 0x83421986518622 0x190a330c47908ea 0x199600780110016) (w 0x14c1cb855106f5 0x19a606088ba8aa3 0x19922dac0c30b69 0x19b633f82c10586)))))) (q (q (q (q (q (w 0xf123a2c45d08a9 0x940b147b98186 0x16d615685b491e7 0xf7c060813311bd) (w 0x19bc25c868091bf 0x14242c38436925f 0x14260358124886f 0x131a2c3c331108d)) (q (w 0x190a498c291090a 0x442499c0ff01f6 0x118c23b493581da 0xc442788470926f) (w 0x199633f866489e3 0x199249cc1490f91 0x53c186493b9192 0x24fe0a18608927b))) (q (q (w 0x25061a9834f08e9 0x250e23c835908ed 0x103249fc93f0bd1 0x251626184c904ee) (w 0xde401c801709d5 0x29c1d8494786fa 0x15624a4c3c3078e 0xf1c05383b1128e)) (q (w 0xe41b240a78786 0x24ea1b2c37d06f2 0x7a43e486730602 0x162249dc20d05d6) (w 0x10ec197458989da 0x1e441fc494b8f02 0x226a4a7c30d129b 0x12043a8489b820a)))) (q (q (q (w 0x156c3a183c312a3 0x152a4a9c5670ad2 0x9fc2534955928e 0xe4c4a5868292af) (w 0x189a4a5c67f071a 0xb8c07681011212 0x8ec26f866504fe 0x51c417893b1192)) (q (w 0x141c3a183a50b8a 0x15c42b487810a7e 0xfdc21d89430c12 0x19bc33f8461065e) (w 0x20be24083c48877 0x1d0c2f480c3102a 0xfdc2b385690ab6 0x1a1c25c866f1296))) (q (q (w 0x24ee34287fd0cf2 0xbf44a5c3f105c5 0x1154332825b12b3 0x118423c8243047a) (w 0xe4c1ca86830b8a 0x1f924adc83d071a 0x1f96341837908c2 0xfdc2b389530fb6)) (q (w 0x20f425e833312b6 0x1354338893b0d02 0x1ff433c86870d0a 0xb924a9c4b11277) (w 0x22f4484495b85f6 0x3b408086270262 0x243e48783f892bb 0x29c1e183bb0ea1))))) (q (q (q (q (w 0x15a43ed855b0e86 0xccc1c983f70ace 0x48c2db812092bf 0x258617889388b6f) (w 0x1994251830109bd 0x2584339823b0482 0x258e2308943041a 0xe34395887f0f01)) (q (w 0x21fe1fc88dd0ace 0x4a409885b70c4d 0x142c2a0817f10fe 0x19044af86830666) (w 0x25741fa83630cea 0xcbc30489630ce2 0x1a0c33f84b50cde 0x11f44a9868112be))) (q (q (w 0x1a1c33c87fd1276 0xfe22dbc6750c82 0x15742b4887f927e 0xccc2db83ab0786) (w 0x1ff433c89530d02 0x24ee13e82688b6f 0x2576174895385ca 0x257e26a84b30d09)) (q (w 0x168c20583291289 0x6a413b84ed0b1a 0x11c43a884c903be 0x15ac2b487fb0e86) (w 0x9de21a83f711f6 0x1982205c79d0221 0x914339890b127e 0x250c1c683950b8a)))) (q (q (q (w 0xd6c3c0458d88c2 0x120c148435b86ae 0xf4c05d8837055a 0x14cc49f84bb0cde) (w 0x25042c683f70ae2 0x1636342835b08c2 0xfb422a84b71079 0x17a423086870b1a)) (q (w 0xf942db867f065e 0x62a2c6c6870bd2 0x245428a82fb105a 0x11740d4833509ca) (w 0x1324490841d03be 0x11fc24e847108d6 0x12dc3408751086a 0x1a0c1c986410cfa))) (q (q (w 0x15a439587fb0e86 0xe4c1fb85670ad6 0x1a142c688ef0d06 0x1a1c2db895f0ce2) (w 0x77e156874c8317 0x62e2db84b30315 0xf0a19ac3330785 0x113c24b458d8756)) (q (w 0x62c33d45b787de 0x1a0c22087808317 0x23e2416c38d0726 0x8c032864301ae) (w 0x11e241bc1210246 0x163446548f9848a 0x1374172458d8666 0x19e447a858c9217)))))))) (q (q (q (q (q (q (q (w 0xccc3f2458d8ab6 0x1f6c25686790b1a 0x12ac41e86810202 0xcbc41684d50ce2) (w 0x17122c6c6850cfe 0xfdc0948147106e 0x18242c6856707f6 0x19c4080832f105a)) (q (w 0x62c33f862709aa 0xf221fbc67b0d0a 0xcba1d7c3af018e 0x12ac0c5458d87ce) (w 0x17a443a866e8fcb 0xafe33682bf0ce6 0xb8417280b504d1 0x11042358682906f))) (q (q (w 0x202c33248f58866 0x33c26982bf0a8a 0x115433784d908ca 0xd941b788f5095e) (w 0x16402f84eb0a96 0xde41be83af06c6 0x1a0432086750666 0x1f6c2b885070fca)) (q (w 0x15ac3fd85670ab6 0x20b4304813107f6 0x1660c5867f065e 0x20f402c84ad0cf1) (w 0x19c41fb867b0fca 0x1660c5868509aa 0x247419984ab0d01 0x20b41f385e90cf2)))) (q (q (q (w 0xfdc02c83d5065e 0x1660c5867f0cf6 0x44215fc3630e89 0x117447d43af817e) (w 0xfde08082e487cf 0x1622a2c46709bd 0x240a02cc18b0952 0x170a0c5c38306a2)) (q (w 0xeac1fa80ed1266 0x23dc198804b0786 0x7522a5c383070e 0x119426f45c383ce) (w 0x1d161ed87b88c13 0x1ee605b84dd05c5 0x190c0ea810307ea 0x79c1c388f7007e))) (q (q (w 0x1f961b3845b08aa 0xfec416c56d08dd 0xc64094820d11eb 0x19b633682fb0636) (w 0x171438f815111e9 0x19b4339832f0742 0x1a1434184d50ce2 0xe3422d81e708ba)) (q (w 0x16433b836708aa 0x1f94230867f10be 0x16433b836708aa 0x19b633d867f10be) (w 0xdac22d803f070d 0x23d619c83828fcb 0x23dc0ea88650c85 0x115422d81e70fca))))) (q (q (q (q (w 0x16a41fc464386ce 0x11541c683e68b53 0x1a0c21a83670c86 0xf9e34080590cee) (w 0xf9c321c4611069 0x1a1c33d80590cee 0x12dc33f84050cda 0x87c11184ec87cf)) (q (w 0x19ec47783e6843f 0xb821f3c66d0d0e 0x121414847e585f6 0x30c1568745090b) (w 0x159c2ad85710a66 0x23be0678114906b 0x245640a8751125d 0x1a0422a87b91195))) (q (q (w 0x12e443081011102 0x20d446f866f0c4e 0x19c433f89150902 0x16433b836709aa) (w 0x17a402585690e86 0xe841a785c50716 0x19e4343854b120e 0x19ec33683e70ffa)) (q (w 0x16433b868506ce 0x156c2b885070d06 0xbec18d454b8ace 0x19ec49f854a8bd3) (w 0x19b41f387fd10fe 0xe343c0454b8cf6 0x20f443084230876 0xd9c2a5846108aa)))) (q (q (q (w 0x19e43fe84d50ce2 0x1a14336868707ce 0x19ec02c86770cfe 0x10ee15e831a87cf) (w 0x23b22a5c07311d9 0x19b609480bb024a 0xe1a338c3530705 0x40c1fa467f86d6)) (q (w 0xd6c19747b9876e 0x1cf639e857086b7 0xba241ac43d1191 0x236c23a487f84ce) (w 0x250c12288ea9103 0xf1a465c9010ce6 0x152c1c4866d0662 0x16b42ad878f07f2))) (q (q (w 0x171447884c90b4e 0x16433b838d073a 0x12cc3fe8679096a 0x12c43408683086a) (w 0x1a0c13b84a90d0e 0x1a0423e86410cfa 0x1a1c25987fd0962 0x1d0c44042778952)) (q (w 0xe2446583f90ad2 0x11844838941073e 0x12cc3fe84b50cde 0x19dc13b84a90d0e) (w 0x16633d83e700b2 0x11ac13bc56d07f9 0xf9e1ec83fc8713 0xff22a5c3311009)))))) (q (q (q (q (q (w 0x15b423845c59226 0x19b61ce88af0c83 0x48233dc43508e1 0xd44459467d81aa) (w 0x1a0605f88c086a3 0xc6a3fec4a309bd 0xa0c26f48058506 0x232e10683189103)) (q (w 0x20b61ce882d115d 0x9d2457c1cd05c9 0x6a40ee8373077a 0x1a22084c10b0212) (w 0xedc1fa410b8202 0xf7c2f541a986ce 0x5342f541dd8d3e 0xdce15b869e84eb))) (q (q (w 0x17aa1dec1cf05d1 0x100c22d48db8286 0x23ae119820891bf 0x253a476c1d305d1) (w 0x7e2478c3e5056e 0x84c27249018a32 0x84c0b54907841e 0x4041fa4213841e)) (q (w 0xb9413e82e89227 0x440078646922b 0xe542e349218d2e 0x24860058920925f) (w 0x17aa499c06d0411 0x8dc103493f8182 0x257e0e782e4928b 0x258e43981a10415)))) (q (q (q (w 0x1f8a4b2c02d0415 0x8dc10447e38182 0x48c03885c692cf 0x3f407c864692d3) (w 0x25b63ee837a92d7 0x182a490c6971241 0x216434f496f91b6 0x8224b8c3e507b6)) (q (w 0x10d4328497380ea 0x1d6c20f46518432 0xf44073475b8992 0x6cc0d040e78056) (w 0x25de3a1875092eb 0x25e603780690c8d 0x80a4bdc153063d 0x2d4170497d8326))) (q (q (w 0x1c4497497f85ca 0x10323c5c66f0f16 0x11aa2d0c2710b42 0x154c1c7837906de) (w 0x24be39585910b06 0xb9a4c0c1470c09 0xe7c1c1498389ba 0x261e13f8268930b)) (q (w 0x10724c4c45d08dd 0x8c0b3457d8afa 0x8ac3f9498b8162 0x35c447498d82e6) (w 0x1ea63d48310931f 0x1f624c8c0b102cd 0x76440847d981ae 0x26560e6895c9327))))) (q (q (q (q (w 0x265e0b281630415 0x4923d4c2a70f51 0xbdc134499981ba 0x11524cdc2e505d2) (w 0xcba2e1c45b0b86 0x26761c58387069e 0x116a4cfc0ff0245 0x61440849a186ce)) (q (w 0x86c2e441858312 0x204622e84588313 0x7dc14a81bf1129 0x269612a828e9347) (w 0x7da496c2191259 0x1e9414745198a32 0x10cc23649a78a6e 0x26ae10c88229353))) (q (q (w 0x26b607d80b3024d 0x1f7a408c1bf1021 0x61c37c47df8772 0x26c60258126935f) (w 0x11d21a2c3530689 0x18c2e049b38882 0x1442e749b580aa 0xdf24dac9b50c62)) (q (w 0xe5c23849b78666 0xe261c983889373 0xff24d7c9af0d25 0x26ee1c9896d92da) (w 0x1af4316813b0b95 0x18c40798612937b 0x2fc3f649bf8d4a 0x118e23184569383)))) (q (q (q (w 0xdea4e1c0cf1181 0xccc1bf49c58726 0x1ae24e3c6e10e22 0x13bc2a749c98432) (w 0x272e199892509df 0x273635c80630c59 0x1cac1e184870835 0x1b12243c3330ab6)) (q (w 0x15da4e7c5dd0466 0x2746385800f0016 0x274e11682270015 0x275611682270801) (w 0x1ab4007800b0c95 0x276603e812493af 0x2c0b281630405 0xf447949db801e))) (q (q (w 0x275a479c2070406 0x25fc47949d78022 0x276e00889da93bb 0x70c4eec9dd05c9) (w 0x2c007856493bf 0x278631b80110c6e 0x193a4f1c4a709bd 0x1afc005800f0022)) (q (w 0x279e03e864e93cb 0x5c24f4c3b507a5 0x279a4f5c07700fa 0x16a426349e780ee) (w 0x27b61ec86ba8b53 0x27be07c80fd0c9d 0x1aea4f8c0b707e9 0x12cc4f9c6c10666))))))) (q (q (q (q (q (q (w 0xa0417049f58962 0x6d40d8820293ef 0xbfc23289e293f3 0x27f617f883693f7) (w 0x115a4c6c4671319 0x21c417249ff88ca 0x9ec4fb4a018386 0xe541ce86e093ef)) (q (w 0x28160a1860c9407 0x534503c39d0e99 0x282e3ed837a9413 0x4a506c46108ed) (w 0x283e03e807100ee 0x284606e807d024d 0x284e16082c30015 0xb8a50ac7db06fd))) (q (q (w 0x2240934a1784d2 0x202c50b4a199322 0x48c01f82e4942f 0x262c1714a1b81fa) (w 0x128426f498b8246 0x287e1998698943b 0xc6a4c5ca1b1315 0x73c4fb4a1b85ee)) (q (w 0x288e0e7845a9443 0xc7a512c3db1221 0x288418d4a278586 0xfbc24b4a2185ee) (w 0xf940a6882c9453 0x8c01482089457 0x8c411589e0945b 0x28c61f285e2945f)))) (q (q (q (w 0x28ce034806f0ac9 0x11b251ac39307f5 0x90c4f04a37886a 0xbec18c4a39847a) (w 0x28f626a863c9477 0x137a51fc2a70bc5 0x1184520c4a505fa 0x13640da84d29487)) (q (w 0x2916221847508f6 0x110c31b87230f01 0x15c44da8520948f 0x5440c383fb1062) (w 0x9042e086270c5a 0x18dc1068a39145e 0x2914506838d0c52 0x12bc2558639148e))) (q (q (w 0x178a290c4430c6a 0x110c5064627829e 0x28be1618a3a8c6f 0x2782522c2411475) (w 0x28f2290ca430a42 0x1486290862b0952 0xcba521c46109bd 0x50c2f14a47874a)) (q (w 0x1e640fd4a498c0a 0x16d61ef85b49497 0x17b2526c367070d 0x294635a8a4f87be) (w 0x294e2f584bb0be9 0x1d9a52ac3590899 0xf6c37f476787b2 0x1b9a52bc7670c06))))) (q (q (q (q (w 0xaec18f47578eae 0x3fc0b14a59845a 0x1d5c3794a5b81f6 0xf6c37e4a5d94ae) (w 0xc0c18c4a5f8c02 0x27b43634a61844e 0x18ca4f6c4af0976 0x12bc25d863f07b2)) (q (w 0x2996258863c94c7 0x822533c0c30bc5 0xeba0d9c1b70366 0x54431a43af8256) (w 0x1a3a3b7c76f0b82 0x1a3a534c69b0726 0x24fc3484a6b80c6 0x29b61c983fc927f))) (q (q (w 0x29be17881490f3d 0x218242fc40f10bd 0x103c2024861881e 0x26f63b789bc880b) (w 0x28ca3abc7670ead 0x44200476780e6 0x168624185a08803 0x26321cfc39f1365)) (q (w 0x5e44fd498d82f6 0x24761ed891c93f7 0x3a20c2c15b0309 0x2652072c0e50012) (w 0x53c47840e9801a 0x26560a980e491e3 0xccc1ca805506f9 0x255e24889569467)))) (q (q (q (w 0x41a4ebc6ad13ad 0x17b2083c0070012 0xc6a538c689017e 0x12c41c48819102) (w 0x29ce1b3899c9073 0xc6253ac2c90631 0x107a53bc2b90602 0xae418c4a798e56)) (q (w 0x29f6199841e94f7 0x11da53cc43314f1 0x67a53fc4110826 0x183a0cfc1750972) (w 0x1f40b34a818286 0x2a161c986349507 0x115c22a804703a9 0x2a2618984de950f))) (q (q (w 0x265a21cc5890871 0x1b622c4c0d501b6 0x1c6a545c5d3072e 0x265a546c713086a) (w 0x442d84a8f8022 0x2a46387800b001e 0x2a4e003836b09c5 0x115254ac1cf13b9)) (q (w 0xb8a1c0c4790702 0x129c2a24a97815e 0x3c00881689533 0x100254dc40f0016) (w 0x440b14a9d84b6 0x2043b0838a953f 0x11241ac86708ec3 0x19c621a84c48893)))))) (q (q (q (q (q (w 0x27c608189f105c5 0x2a8607880ef09d5 0x2a72551c06d0415 0xb82552c239047e) (w 0x87c1954aa784ca 0x72455389fa9553 0x65c1054aab85f2 0x2abe425850c955b)) (q (w 0x1702558c1ed08ad 0x40c4794ab38436 0x2ade1998630956b 0x1ce2053c333014d) (w 0x1ce615683df0186 0xb8a12ac2550521 0x442f34ab985fa 0x17ec00585fb001e))) (q (q (w 0x2af60e1897e9577 0x2afe008800b02c9 0x44007800b0ca9 0x6441014ac18dba) (w 0x1b7c0c3868e9587 0x1cce39981fa958b 0x2c563c16510a1 0x129454d8011001e)) (q (w 0x8ec47f8a43082a 0x13544eb48ff8632 0x2b2e4e882fb1593 0x105420883e909a5) (w 0x12a456543e9865a 0x2b2e47f83030602 0x12b456583e90021 0xfa647f83010606)))) (q (q (q (w 0xfa61f482410c6d 0xb041618a9b158d 0x754428463787d2 0xb041618a9b0596) (w 0x137a47fc1f307d2 0x23fc3568ac785f6 0xb0431b800b082a 0x18de23083e90586)) (q (w 0x10542088a891419 0xb0c2308637001e 0x283231bc3e90582 0x18dc00884110626) (w 0x137c1f482c10586 0x118431b8011082a 0xc4e1f482c30582 0x8d431bca7f13b5))) (q (q (w 0xb0c16083130cca 0x1344506431387d2 0xc0c11d83e909be 0x1b8a189c4610626) (w 0x135438943e980aa 0x135434e44d18d5e 0x2fc2fa46658d12 0x61c44b46ad819e)) (q (w 0x44005865c912f 0x4fc2fb48ff801e 0x16f2544c5d30c2e 0x24fa565c1470286) (w 0x1bdc47f46ad8d5a 0x1f1e3e381f891ff 0x3c008800b0ae9 0xc0418d493f8e06))))) (q (q (q (q (w 0x274600889d0959b 0xdea567c1870fe1 0x1c52568c1f90f32 0x11ea569c69f030e) (w 0x18c3aa4ad58746 0x18c1bf4ad7946a 0xa4a56dc33315b3 0xdc4c94add819e)) (q (w 0xc7201bc1fb03ee 0x11fc20e4adf82a6 0x27fa570c4c508ff 0xccc2dc49ff8392) (w 0x16062c0841c95c7 0xc3a572c1bf03ed 0x4d41864ae78432 0x94c14a4ae9854e))) (q (q (w 0x2bb603186d895d7 0x1fb2577c0630fe1 0x168a578c21700a2 0x1c7c36145298a52) (w 0x8cc18e45a3910e 0xa9c434892c910f 0x2516038894495e7 0x18ca47cc46111f1)) (q (w 0xadc49e4af580a2 0x262e4c5812095ef 0x143a57cca5d0991 0x18ca57dc229045e) (w 0x12c5264afd8d5a 0x2c0603a8a4c95ff 0x81a581c0710245 0x19c3f74b0583a2)))) (q (q (q (w 0x2c1e0cd87888fdf 0x2712584c07b040d 0x23c42fa4b0b86c6 0x2040cb8208961b) (w 0x2c461b388f6961f 0x2c4e118822b0a1d 0x174258ac1810529 0x8d411986ef10a6)) (q (w 0x1c42e84853841a 0x21a64348ae8962f 0x8b4113827b0a1d 0x2832574c31d0636) (w 0x1e3c1fd4b19887a 0xe661cc8aa89637 0x25d2554c943065d 0xb3444f4975804a))) (q (q (w 0x1bc244fc1110a02 0x2c343794b1d89aa 0x135440e4b0d8d76 0xbc458686e6963f) (w 0x2c7c35d86a70c2a 0xea41c34b0d8d4e 0x2022590c3670e4a 0x1fec429880989aa)) (q (w 0x18540a383fb0ad6 0x8cc2e886e7073a 0x1a9c37982350dde 0x6e45064147961a) (w 0x2c8e26a880690a7 0x2022592c3930e99 0x2324404c6ef086a 0x15a43a184c90866))))))))) (q (q (q (q (q (q (q (q (w 0x2974156814307f2 0x137428786150bea 0x1bcc37383010606 0x10cc50688089193) (w 0xfe42b487430992 0xc74094889914ba 0x1a4435386e71192 0x2c7c0a386f3161a)) (q (w 0xc0c28741478d4e 0x135425486f09013 0x740bf84209193 0x241c28884f701a6) (w 0xa4c4d2824f04a6 0x2b5200ec187051e 0x212c4ce40d3848a 0x5fc0d5841c89ef))) (q (q (w 0x13ac270857b09ca 0x7dc0fe805700ba 0x21541494511830e 0xc6a483c1250176) (w 0x83c0fb49a58582 0x93c12982d30a22 0x1d2c3d2872b0eee 0x4f418684d50a6e)) (q (w 0x23c400e4511830e 0x1d2c3d2872b03ee 0x1b2c28881870a6e 0x7637486570dce) (w 0x1dda288c80d0619 0x14dc00e87a505a6 0x1b9c37987bd0a22 0x232434881870d76)))) (q (q (q (w 0x7635381470cf2 0x7600e8b230d4d 0x1a9c00e82f10c29 0xc04404401d8d76) (w 0x20262308aa88a23 0x83437582110dde 0x17440a98906901b 0x12c02b804f0c66)) (q (w 0x1bbc23087f2809f 0x13c45181a5042a 0x7dc00b820d101a 0x1bac37486cb03fa) (w 0x61c20b86f30cae 0x1bbc1208a0c802f 0x1ff2027c433086a 0x1bbc288850f08c2))) (q (q (w 0x1032027c435009e 0x5fc1f085730b3e 0xf8620e84c50992 0x13c377823b1419) (w 0xf82027c433086a 0xa4a288c7430b56 0xf8200bc187002e 0x14bc3d2875f0b4e)) (q (w 0x1bcc288851b002e 0xb4c42a824f030e 0x7426a86f1009e 0x1a9c0a386790dce) (w 0x174200bc6910de6 0x169c57c424f95be 0x1a440c3828f0f4a 0x1bc402781470cf2))))) (q (q (q (q (w 0x7437986a709aa 0x201c3488899002e 0x13a200bc6a709aa 0x5a00ec05d00ae) (w 0x11e200bc6a71192 0x206c348404f88c2 0x1dac0fc41478d76 0x144614084de87c3)) (q (w 0x1442297c23110a5 0x135441045118506 0x5c14485738d4e 0x1ba61d288788b3f) (w 0x182a406c1e9009d 0x149c12c48558552 0x213610b884c8a4f 0x7f23aac75507f9))) (q (q (w 0x232608a876b8ed6 0x241e19083250791 0x149a56ac20900b1 0xc42054c15f0152) (w 0x1ec43945278442 0x2c36199883a95f3 0x1432551c1cf1545 0x2041054b1f8302)) (q (w 0x14043cd8b149647 0x173c1c985da962b 0xf6438c4b279406 0x2ca61fd83f9073a) (w 0x17ba295c52b0521 0x30c4354b2b87b6 0x8a41034b2d854e 0x29ac3144b2f8386)))) (q (q (q (w 0x20ac1b985ea94d7 0x20ac44485ee86e7 0xf043568a669113 0x118e0e4846294cf) (w 0x304598c0630229 0x2afe0078abe9667 0x2cd611e82430801 0x16a259bc4610bb5)) (q (w 0x1c2c4e84b398932 0x85c02a882293a3 0x177c15485c69677 0x181e3038502967b) (w 0x1162482c2191209 0x90c58c4b3f86da 0x24142b68a349683 0x28d42b688e29687))) (q (q (w 0x2d1610c89cc8adb 0x19061c986411469 0x2d1e51a87910ed1 0x14b60fe852d0eed) (w 0x26da399c733083d 0x1c5a525c1871496 0x1e9c56e4b4988c2 0x3c54e8ab88f4f)) (q (w 0x41408186549697 0x2d3e53f8706969b 0x1b8a0f8c2eb03e1 0x203c14a4b5189aa) (w 0x1f6c2ad80a6901f 0x29f60c38a7c814f 0x2d4e15483d90991 0x18825aac3330841)))))) (q (q (q (q (q (w 0xaa4372485590aa 0x442d24b578d1e 0x163a5acc00f0016 0x2d6e007800b0022) (w 0x183a5aec1490c25 0x13543504b5f8262 0x2d8e0f18abe96c3 0x2d9631889b70c71)) (q (w 0x44a5b3c3031531 0x19c435a4b6981e6 0x2a6a5b5c6af0d62 0x16fa5b6c3030602) (w 0x18ca5b7c1310276 0x141c3ed811316ca 0x18ea5b2c5710ace 0x5e41244ab39566))) (q (q (w 0x26042e04b7182ea 0x18c315498196de 0x6243584b6f8d4a 0x235e09888d68313) (w 0x2a1a5b9c3630aa1 0x13d40fc4b758826 0x6fc22e887a96ef 0x2de6096861690f7)) (q (w 0xc625bdc36d02d9 0x4f45af4b7d8476 0x189e09e862696bf 0x4c609b81310bc1) (w 0x118441a4a499492 0xc64122815496ff 0x1c1c5ad4b818636 0x2ccc1c988d296b7)))) (q (q (q (w 0x13f42b388b491a7 0x234c352861311ae 0x3cc46a48d78182 0x17cc2f680630726) (w 0x1c5a5c1c5e10bfe 0x235c5c2c6b109aa 0x1a9a5c1cb8311af 0xccc3884b87963a)) (q (w 0x18c46987e31713 0x17cc1f286e49717 0x278415e8aaa971b 0x18aa4f0c2bb0572) (w 0xf9435a4b8f947a 0x2e4e21a866c9723 0x16fa5cacabf0fc9 0x2b2e56585e1029a))) (q (q (w 0x2d6655d814316b1 0x17b25cbc4350d81 0x13543004b919722 0x2dda5cdc5ed1733) (w 0xe4c39d4b77837e 0x1cee1fc83fb171a 0x184a3cbc2bb0f2d 0x18725cec5f30286)) (q (w 0x18625cfc5ff0286 0x2d665ac8abb0286 0x173c3708a090dbd 0x26725d0c5f30dca) (w 0x4541b38ba38096 0x1b8c4698716974b 0x2e2a469c3db026e 0x2d9a5c5c3db026e))))) (q (q (q (q (w 0x11845434b6782f2 0x12e45b3883d150f 0x4dc0f98b83174f 0x2e0e25a84af07b6) (w 0xd9c2e1884b1525 0xf040f984b910c2 0x2e025c1cb831097 0x2a741708abf0572)) (q (w 0xbec2a1831316ce 0x140424089769703 0xb8c07688bf0cd2 0x150c4fd86e5153a) (w 0x1b7c37084af05f6 0xf6c09b84b91716 0x12d45c084b511a6 0x24c52646699706))) (q (q (w 0xc6c124808d117f 0x116c55f82b914f6 0xd9c257886113f6 0x19a4469c2fb0a86) (w 0x2e0c25a81f31702 0x7cc54388d68cd3 0x218442583db026e 0x212e3348173096a)) (q (w 0xc6c46bc23f02a9 0xaec42582fb1476 0x141c49a46698cd2 0x1b8c1ca85dc9097) (w 0x25de03189ba926b 0x26ee25d84af0de5 0x18c3aac3930ea9 0x159c1ca8a0a9707)))) (q (q (q (w 0x2e2e0e9845a9417 0x2df25d4c3e51375 0x2c54f4b7d8606 0xaec5224a9f801e) (w 0x2d9c5438a459702 0xc4c0f984b510c2 0x1826181860896cf 0x2b244e844a7894e)) (q (w 0x19a425d8b869703 0x12ec2b94bab896a 0xafc1c445738512 0x1bbc36b843512ee) (w 0x20f425d89bb0dda 0x19a409b8ba90972 0x234a4bbc4b516ce 0x83433685d1047e))) (q (q (w 0x2eb637781f31476 0x2eb415c82bb0a1d 0x1bb4377843513f6 0x12e425d84af1376) (w 0x2eac25a89771752 0x19a609b866916ce 0x19a431584b51479 0xff4243856692ef)) (q (w 0x234c31884878726 0x170411f84bb0c66 0x12bc31f84350cda 0x4a431e8a3b041a) (w 0x291431d82fb0636 0x18e40f98977096a 0x19a453186690972 0x19a6334897713c2))))))) (q (q (q (q (q (q (w 0x11c2124c1ed0491 0x25de21a839d0436 0x2e624ddc59108e1 0x19a44f0c5ed096a) (w 0x291610d866c947b 0xc6a3bdc77b03f1 0x2d9e51e82fb02aa 0x1dec03188d30be5)) (q (w 0x1f9417181bf01da 0x91411f8aa5096a 0xc6c106812916ce 0x150c33481f31476) (w 0x2aea469ca3d05f6 0xae415e82bb1556 0x178c51e866911a6 0xf6c37746698cd2))) (q (q (w 0xf6c35348d38bfe 0x21740ea4a3d8bda 0x267e032899e90bb 0x1b92552c0db0a11) (w 0x17725b3c5df00aa 0x7bc02443e987d2 0x168e0f985a283df 0x129a533c28914cd)) (q (w 0x2c454b44a782f2 0x1fce53f87f2952f 0x2a6221cc4090871 0x4e45784a9982f2) (w 0x228e0af88a295e3 0xdea5ccc3f105c9 0x1043ef4ba9872a 0xb8420984009757)))) (q (q (q (w 0x5923fcc7f908ae 0xba25d6c0db01aa 0x2eac5d68baf82ce 0x48c090867d0046) (w 0x50c2f34bb18202 0x28ac2c74bb38b4a 0x4e2f380130b62 0x1fc59387c707f9)) (q (w 0xa6c093804b0026 0x278c0e9824108ba 0x78c12d8263153a 0x150c4ad82e3037e) (w 0x8340a9812905f6 0x19a4080866914ba 0x2afa009c4af1476 0x278c1fb87c783ce))) (q (q (w 0x4c15d82b9057a 0x4e17d85430cd2 0x2aac15ec4011729 0xc6c21d82bb0572) (w 0x4e17d85430026 0x1ad42e4821b1725 0x1c4a21dc6b10d5e 0x177438b871b12ee)) (q (w 0xfe42b584d50ff6 0x7cc5d384b90876 0x54c09480130877 0x2b2a334c66914ba) (w 0x2aae5ac831f047e 0x129c5c0823f0875 0xc0452e831f0026 0xc0455586690636))))) (q (q (q (q (w 0x10ee25386690636 0x19a615d82b91701 0x4e00984a70876 0x10ee1808b7114f5) (w 0x2b32009c4af0025 0x12d40094a7b8572 0x345d540138976 0xa6c476865c9557)) (q (w 0x46608c80db01aa 0xfd214dc4d50d51 0x4041fb83b908a2 0x6bc08c829d04c6) (w 0x1d2414f8a3b0492 0x1bfc17d89e308ba 0x1c7421d86e714ae 0x12e437d873502a6))) (q (q (w 0x230a08cc6fd0536 0xbec23089e304b6 0x7cc37e81190536 0x15344db41198026) (w 0x12d408c443b88e2 0x1c7655b86388233 0x18aa3a4c0130c69 0x4643a44ab789aa)) (q (w 0x46608c81548e93 0x1b64459808f108d 0x1b625cac3310666 0x1f8c025806314e6) (w 0x46452e85f7172a 0x1d2409484b90df2 0x46600986e70dee 0x17743a4c4d50b91)))) (q (q (q (w 0x1abc4a883c4972b 0x135452886b50d62 0x2e9e26a85ec92a3 0xb8208cc4af0231) (w 0x36c41f4297852e 0x294652886a6976b 0x67e13e819f0539 0x2ede31d812b0c39)) (q (w 0x2ee617c82f71521 0x2eee17c82f713a1 0x4c5dec29b0df9 0x2efe08c831b05f6) (w 0x11943e38a9d0fc9 0xaec5de854313c6 0x46453d8013177e 0xbec1818b809783))) (q (q (w 0x29ec5df82bb1782 0x1b2a08cc4af0232 0x12d408c4303920e 0x241e0c787ce8233) (w 0x1fe25dfc26302cd 0x293c35347f9839e 0x82408e829c8d4f 0x174c5bc8634823b)) (q (w 0x46402c49819302 0x8d445086368233 0x17fa31bc79700b2 0x4ac30b4797976e) (w 0x1c4410d85d8949f 0xf941ce85bc96f3 0x2f06028877a976f 0x4625e1c12b0c05)))))) (q (q (q (q (q (w 0x8b448341198976 0x20f417d84a70ff2 0x2c823fcc4b50232 0x2e4c35749078106) (w 0x19b2590c6b50d62 0x2c8426a8717151a 0x2d465a886a49643 0x2dc1fa83631752)) (q (w 0x474025811b04d6 0xc045c0818f0fea 0x1f6c590820d0632 0x2c9c1fe8b950ace) (w 0x54c52e8a61120e 0x2ef43fc81190252 0x8b45c0411d8ff2 0x1fe408e8a7b063e))) (q (q (w 0x47625a811914c2 0x24fc47f8a070bad 0x2aec5ad8a9113b6 0xae414f8119094e) (w 0xc5c0a981290576 0x2742135c4b5023a 0x275e4eb84d5096a 0xae415d826b0f76)) (q (w 0x47608c87f9023a 0x143c54883d911fd 0x15744a886e284d7 0x1f8c28083330e86) (w 0x1fd44b9804b022a 0x2e6c0608233031e 0xaee26a86ae8573 0x2e045c382b909a1)))) (q (q (q (w 0xc641808a5d171e 0x129c09481550466 0x4763fc8119023a 0x47215cc04b108d) (w 0x47625387f90cd2 0x1bea334c4d50d61 0x23fe38c86ef07b2 0x1c6c4a8c4d50d69)) (q (w 0xf6458e86a692e7 0x472353cbbd12e6 0x1fe45c0411d896a 0x29ec08c87bb14b2) (w 0x47625d84b5023a 0xe044a1808f074d 0x20f43fa8461009e 0x29dc25a89db0c6e))) (q (q (w 0x7cc11a898d14fe 0x46625c811d0232 0x26da08ec0671609 0xadc32843818726) (w 0x193c2c785e70c6f 0xadc2f347bb8aea 0x189c31647f58c9e 0x5342e547f996be)) (q (w 0x7dc5a281fc94b3 0x1a840a785ec94c3 0x29ee0348a9294ef 0x2aee17282ff1695) (w 0x1f7a582c07102b1 0x2c864738b1d86da 0xf3419783a10709 0xe16034836907ea))))) (q (q (q (q (w 0xdb41e6c90b08b1 0x193c082864f03a6 0xb8c1b3885a9217 0x1aec24386b90206) (w 0x1b1448582630976 0x1b0421a84b5107a 0x17bc54085ef07ca 0x2aec0e38b4a890f)) (q (w 0x121e08c8486838f 0x194452282b70b79 0xadc578490b886a 0x242c2fe85d90c72) (w 0x2aee27e81149217 0x8641c980630ee2 0x2d141c285f2968b 0x194415b85fb0bc6))) (q (q (w 0xe1436f4b4b8176 0x2d2c3818639168a 0x8643e447039216 0xbac0e982e49217) (w 0x242e24380591216 0x98c17182eb0f91 0x86408c890b0f76 0x1eea485c059090e)) (q (w 0x46448581050206 0x14455d47bb80b2 0x8645db85bd0ee2 0x17ec1c2477187ca) (w 0x178c3b88b45171a 0xf641f28a528ee3 0x17823ddc2890f76 0x1eec485c149029e)))) (q (q (q (w 0xbac4114487890e 0xb8c529c1bf0f77 0x98c0b24abb85d2 0x2c825a2c2e505c6) (w 0xbac4784b21801a 0x1b0c2ff81d305ca 0xc3a5a5c4870232 0x23c42ff45198a32)) (q (w 0x2d2c5a28b9385d6 0x2d2e24381190d86 0x4145dbc1030b1d 0x121e2438b4b178b) (w 0x1ae41c989f3119d 0x29142e580651526 0x2ec02c86c1086a 0x17825a5c0df0b3e))) (q (q (w 0x194415b85ed12c2 0x258430d4bc78432 0x2d2c10c8bc70d5e 0x16408c80df14ba) (w 0x27343aa4b4b890e 0x29142e583850d72 0x17bc316843507ca 0xe1605d86bf0d82)) (q (w 0x1c0c05d83e50ee1 0x4645a580e3070a 0x38e05d800d00b2 0xe162e489610b7d) (w 0x1c0e1fa83ab121d 0x1c9c36087e7061d 0x15c42b5853f0ff6 0x1e438f8b2707f6)))))))) (q (q (q (q (q (q (q (w 0x1c9e08c812700ca 0x19fa13bc27708e1 0x3cc5b2475580d2 0x1ae41fc860f0726) (w 0x1b142598a7b139a 0x18b452285cb09aa 0x243e26a86c48ee3 0x1dc41ec859f0966)) (q (w 0x1dc636086a1086a 0x184e35289610c25 0xe341c983850eaa 0x10d410c8a4504ee) (w 0x15ce1ec8572870b 0x1f221c2c059070a 0x15cc10c87558fce 0x38c3938771070a))) (q (q (w 0x38e24380590232 0x53c3fc88a70b79 0x29642f7438582a2 0x1fe409488a70e4f) (w 0x4640718129070a 0x135425a86c481c7 0x121c08c83858d42 0x17cc0d48b9a8ee3)) (q (w 0x5c44eb41a98fea 0x170a0b6c16d02de 0x1fd641e817186ce 0x9dc15b83930351) (w 0x16421a82190ca2 0x1d520d4c1190ae6 0x38c24381a90ae6 0x6a602c87710432)))) (q (q (q (w 0x53c2f3867d0c09 0x6a40948149027a 0x17ba071c0e30ee2 0x1b8a09ec60f0286) (w 0xe1c35284d5096a 0x10d413b838d0726 0xe1401e80450432 0x38c08c8059090e)) (q (w 0x121c1c282190eaa 0x121c2b9811900b2 0x184c25a87f481c7 0x86421a82770726) (w 0x15cc02c82190eaa 0x464243838501c6 0x121c08c83851216 0x135425a871681c7))) (q (q (w 0x121c07181a98d62 0x63c20981c681c7 0x20f40e68aaf08ae 0x71e0e682e904ca) (w 0x10d426482b713c1 0x9961fc85690e86 0x1abc26a84b50e25 0x9961c28265090f)) (q (w 0x992309c1d11161 0x38c08c81c70ae6 0xe4c46c86de84cb 0x15f42364755871a) (w 0x116422d845d07fe 0x23cc105820d0302 0xf4022800d086a 0x15f607182650086))))) (q (q (q (q (w 0x11743f3820d0b65 0x1b043aa845911e6 0x11402181050afa 0x38c08c800d04ca) (w 0x15f613182e884cb 0x5941744755839e 0x23ea3b8c16d02ce 0x1d422e8b95073a)) (q (w 0x20f41b384e308aa 0xe2415f88dc8fcf 0x1a9215fc3930666 0xafc5a847f589aa) (w 0x12d43f3c83d0fce 0x10d43aa859f07b2 0x229c3aa8486914f 0x99407187710976))) (q (q (w 0x116c1b38b4c8ee3 0x1e241ec81cf057e 0x12ec0b6843502d2 0x1f9c2cf416d8aea) (w 0x15cc21a84b50976 0x1dc40b68103090e 0x4f20b6c0e304ca 0x4640b6813d9216)) (q (w 0x71e0e381a882db 0x71c0d487550b1d 0x6a2071c16d01c6 0x38e0b680e3178a) (w 0x29ba0b6c0770ee9 0x1ec2ef871f073a 0x71e3638a9314f6 0x8642ef811d0d0d)))) (q (q (q (w 0xe4c537820d044a 0x1ad431081c70dca 0x138a0e3c6c71642 0x28d4372426586ce) (w 0x12c29e878f04ca 0x1a1c10c8abb061e 0x2d1413182eb0eaa 0x46436381c70b62)) (q (w 0x2492132c0e30e32 0xd9c3728a350fba 0x25cc1db83f506c6 0x1bcc0e385b104ca) (w 0x46407187150e32 0x3f42d841c78976 0x4142d8426581f2 0x71c0718103057f))) (q (q (w 0x71c25a8972838f 0x52431041c781c6 0x46407186c7038e 0x67e405819e81c7) (w 0x71e0908b05024d 0x121e3aa81cf175d 0x2a62293c2b50a4d 0x15ce543885103ca)) (q (w 0x15d6118818f0405 0x11c343c00d0fbd 0x1dc64578b44808f 0x1f763aa8b1d090d) (w 0x11e5a2804705c9 0x1f7e047808d009d 0x2ec41b387cb0112 0x12ec22a81d3175a)))))) (q (q (q (q (q (w 0x2aa23f3c46110a2 0x22be53f88a789ba 0x22c617587c9041a 0x1ae246ccaf70c01) (w 0x273450a88fb93e6 0xfe445885670d72 0x229c1068aba92c3 0x298c37586d700c6)) (q (w 0x249c4b083d913da 0x1f9c44d8367008e 0xfd41b188510976 0x164071883d0232) (w 0x11c1f68782808f 0x38c2b9883d01c6 0xadc5cd4047907a 0x15a424c8743098e))) (q (q (w 0xe1445883f909be 0x12ec23087dd0d4e 0x11e0718119008e 0x1f7622288ad06c1) (w 0x1152023c4b5008d 0x20f43f3c46107e2 0x11e25a804701c6 0x229e0a8814f0b79)) (q (w 0x11e08c813d008d 0x211c2e183431079 0x178a09ec00706ce 0x2dd2456c63b0c6e) (w 0x1d62458c40f02f6 0x104c23a475981fe 0x8643d044118822 0x1e433f47a18ed2)))) (q (q (q (w 0x258627a81fc8cff 0x13c24ebc3690d0d 0x299c57e49e1844a 0x28560c3829313e7) (w 0x1dda52cc23b157d 0x4044c54a63830e 0x142606e850894cf 0x1c4253dc3df0be5)) (q (w 0x101a531c69b14c6 0xbfc55f4aaf8a7e 0x214422282e31572 0xcb619687810ae6) (w 0x25c04d81eb0091 0x26e5318682812f 0x49a341c1cd12c5 0x2bde06e8a6380fe))) (q (q (w 0x115257ec343108d 0x1832582c40f0826 0x1a2a58ec5ed0282 0x5442e74b219112) (w 0x172a5a5c6d90d72 0x282c1fd4b65846e 0x2dd61ca80551417 0x229c2fb814b0ba5)) (q (w 0x229e3ce892a8297 0x79442e4baf872a 0x4dc05f8ad69763 0x185c0978634978b) (w 0x4425e3c7f90d7a 0x11844a14bc98f5a 0x18c41c9863a9797 0x2f3e15884e4979b))))) (q (q (q (q (w 0x1af25e8c2190615 0x1ae20a5c14b0e4e 0xdcc188472796ba 0x178c0a0860496bb) (w 0x24ce0cd893297a7 0x28d25eaca770d51 0xffc2e14bd78f1e 0x83417589dc8b87)) (q (w 0x2f142f74bd9861a 0x2b961068ae4978b 0x2f6e38881870d35 0x2cc25eec1370bd9) (w 0x2f7e05f87ad8f5a 0x1b625eccbd90621 0x52437d47278e4e 0x2e8436c4be18c3a))) (q (q (w 0x29661208a589743 0x10025f1c543065d 0x1f944ee825f045a 0x2f9617d8543039e) (w 0x2b9a221c44308e9 0x6041024be78e5a 0x454149820d0096 0x14fc28385330622)) (q (w 0x59c011820a840b 0x2ab25f4c2630532 0x81c02c4aad8046 0x1ab44f9862897d7) (w 0x2fb60c3880e93e7 0xf225f7c0630fc5 0x940d047af8f5e 0x80c4ba820697e3)))) (q (q (q (w 0x1a4456786ec92eb 0x2bd42e84acf8c66 0x2fce029811495eb 0x2fd602982250f09) (w 0xff2513c20d144d 0x1cb40894bf78f22 0x2fee2b383fa97f3 0xc4204ac1570129)) (q (w 0x1d42ee4bfd8f26 0xf861f0811497ff 0xec00d81a71325 0x44c0fd81f9014a) (w 0x9cc28384f5022a 0xee5fb87fe8037 0xc3a0d6c1ad0871 0x6e29f83110036))) (q (q (w 0x2f4075809f0221 0x2f62558712813f 0x264e30f81430c01 0x1bf2476c0fd11d9) (w 0x73c43949939326 0x2fde1c98bf69803 0x165a601c70b065d 0x14a412c45978726)) (q (w 0x1e6c56e440d881a 0xd5c1a845298a02 0xd5e10d872886a3 0x59a394c1970a19) (w 0xba2602cb2300f6 0x17ba603c263015e 0x11c3634c098182 0x2804439800e9817))))))) (q (q (q (q (q (q (w 0x15341bd4c0d839a 0x282e1ca8a0a8a9b 0x303e06e80d70c9d 0x302660487af022d) (w 0x18fa5b2cb650ce5 0x26b41dc4c118a42 0x3c0058a8e935b 0x3e4fb88368017)) (q (w 0x162547c0b11275 0x30c3454c138416 0xdcc5904c158bde 0x16e607685b886e7) (w 0x1044230839f065d 0x544106879e873f 0x150c2eb8a7f05d6 0xe8c41886bf0dee))) (q (q (w 0x277a1cfc39f071a 0x1b7419745d78456 0x7dc58d851e8f3f 0x2d2c0e78677158a) (w 0xe3452386a50db2 0x2f2c4d984d5041a 0x21443cf86e3037e 0x217c23086dd0952)) (q (w 0xe7e255839f095e 0x1ea233bc3f108b5 0x17ca3cfc0bf026a 0x2d5c35c49b38e72) (w 0xf7c06083c493bf 0x51458b86328183 0x27143734145825e 0xd8c1018b130dde)))) (q (q (q (w 0xba413e80b707ea 0xc3c29b87db0096 0x20c36b86bb028a 0x1f43c4859f01f2) (w 0x1f43c4897f00ee 0x80a0a2c59f00ee 0x2dc442808715f6 0xba413e8009001a)) (q (w 0x44c076859f05ca 0xc3c29b84fd0c66 0x1f4a57dc04b0d76 0x12ac3de4b1788ba) (w 0xfec3734b1b8972 0x109449b850e9643 0x73c589820312fa 0x17d40a186e6884b))) (q (q (w 0x12bc08c49378c2a 0x1d063a081128233 0x27725a5c43d08f5 0x305e0e182f9044e) (w 0xbe617b82f90a1d 0x240260cc10302c9 0x240610c876900c6 0x12c435824d1575)) (q (w 0x262c09180bb05d6 0x2fc41014c1b8242 0x8643cf4bf1840e 0xbe617c831a983b) (w 0x17d43d480bb0f95 0x61c10c804b126e 0x1ea600b86790d22 0x268e27a85331345))))) (q (q (q (q (w 0xe744d1857107f5 0x2ec0a985d10436 0x24dc08081270246 0xbe611f82f8983f) (w 0x5c3d48c1f0d75 0x12c33c8691030e 0x1aec60e85f48f53 0x1ea43198691030e)) (q (w 0xbe418f4c1f8cf2 0x12c45f8a3a85f3 0x307c17c80630dae 0x5c3d4863315ea) (w 0x1e823d4c6e70cf2 0x61c49b86bb1036 0x28ea40dc6790d22 0x54c4f98acf041a))) (q (q (w 0x24dc00b881b05f2 0x206e3d48679082e 0x1b9c45fc39d07f5 0x30863c788be983f) (w 0x1b9c10d81fb0a3e 0x61c3d4881b0ba2 0x1ea633c8691126e 0x40425587bd1835)) (q (w 0x1a4449b83070432 0x206e00b86ed0cf2 0x1ea440d85e90d75 0x117451545e9802e) (w 0x12ac40dc6f313c6 0x17442fa820d16e2 0x11a40a98a3b05f6 0x1b9c3d486ed0962)))) (q (q (q (w 0x29322f4c5e9002e 0xe7436b85d100e6 0x22645fe838d0726 0x19e410c89370956) (w 0x1bb434885e90d76 0xf822f4c6e70f52 0x2dc441b81bf13e6 0x2bd410d8a3b05f6)) (q (w 0x19e423489370ba2 0x5c25885e90c66 0x1b5a44cc7a90dda 0x6fc1f08063149a) (w 0x10e25fec93712b6 0x60c3ab83e303b6 0x2e0c1f0846f08e2 0x1b5c031839315de))) (q (q (w 0x4442818a4d0ff6 0x143c1368bfd01da 0x8fc11c8093011a 0x24dc32b8a3b041a) (w 0x27cc37382f90bea 0x19e434880171132 0x60e2f486330f52 0x76e49b8a350dcd)) (q (w 0x17d44f982a70fd9 0xbe63198691126e 0x23d21f1c0b704d1 0x76c36b83670ec6) (w 0x76e3758571065e 0x76c29f8b1b0ed1 0x1aec3d486ed126e 0xbe20edc6790306)))))) (q (q (q (q (q (w 0x1aec10c81db15ea 0x60e33c85e90306 0xc1c37684ab0589 0x93443e41db8306) (w 0x61c0fb828f037e 0x1d2c10c869103b6 0xa7c3b485370f4a 0x5c49b86790306)) (q (w 0x1e9450a8690858b 0x60c14f87690a6e 0x76c16289370cf2 0xb161a1878883b7) (w 0xf8425881bf001d 0xbec0c18937159e 0x2bd400b81db0d76 0x19e42e8821b021a))) (q (q (w 0x29741fc86e685f3 0x4543b18afe8687 0xa4c36b853109e6 0x61c4f982f90f5a) (w 0x1a4449b84b10dda 0x60c14f86790dd6 0x27c416242f9821a 0x275c1b38847097a)) (q (w 0x5c02580630dae 0x205437342c58cf2 0x45424185010e86 0x24dc37982c50d02) (w 0xbe4378829f0d22 0x76c35d82fb0306 0x4344f985f5002e 0xb040e48abe858b)))) (q (q (q (w 0x3c37582c50586 0x1aec17d818305f2 0x1742162c01703b6 0x24dc0a986e7140e) (w 0xa0c2db880a85f3 0x229413d851113ee 0xa7c25886ed05f2 0x1bcc2fa801705f6)) (q (w 0x83410d824e85f3 0x28ac22e8510849f 0x2b7c2e886e71036 0x202a21cc6f305f6) (w 0x10e40da8b630202 0x60c37582f9001e 0xb14319824f0bea 0x76c35d801705f6))) (q (q (w 0x2874007424f8cf2 0x3a0f6c1e303da 0x5c17d8a1d0392 0xbe616182c10a1e) (w 0x143c17c81e707ed 0x18cc12782c30582 0x76c35d82fb058a 0x2bfa0c1c183002e)) (q (w 0x73c5ec41db871a 0x2002127c53703cf 0xb163d2828f039e 0x1aec0a38937049d) (w 0x1432127c0170306 0x18cc0d781130096 0xef40768101156a 0xbfc17e824d0a1e))))) (q (q (q (q (w 0x1e94162828f039e 0x1a4449b824f09fa 0x51e0a380170306 0x2f92127c19b1645) (w 0x51c0c182c5982e 0x44c31942f9802e 0x46c583820a8873 0x4143c445b781fa)) (q (w 0x257c4bf850d0336 0x159c60f45e9839e 0x24dc025811309fa 0x16dc2f4863301da) (w 0x277411985d112fe 0x73c1708ae912be 0x16dc41e86768b6f 0x73c17c82fb12be))) (q (q (w 0x51e00b8183028e 0xe5c237845d158d 0x2c8c28186d70ff6 0xf431987890226) (w 0x174414289eb01da 0x8cc287895f12fe 0x12c106822d0f86 0x73c2868c170406)) (q (w 0x60c0f982cb126e 0xbe60a38181002e 0x116c26e83f112bd 0x60c42f81cf08ae) (w 0x51431945b7802e 0x3b417581130c2a 0x12c49b83bd05c2 0x73c101820d0a1a)))) (q (q (q (w 0x18540a28afa8bd3 0xbe449b82eb1276 0x73c101820d0a1a 0x60c0a38181002e) (w 0x17d6551824a828b 0x20dc01e878902ea 0x27ec0a2895f12fe 0x143423485e9092a)) (q (w 0x51c0c081cf0406 0x1ef40f3853709fa 0x60c17c86bb0b6e 0x17d22f4c017126e) (w 0xf43c4817502f2 0x11a44af897f106e 0x73c101850d05f2 0x60c0a38181002e))) (q (q (w 0x1e2403e86328beb 0xef4076803d0226 0x604286804b1276 0x79c29b84fd028e) (w 0xbe435d85b70f7a 0x17d400b89370306 0x3b407c84388c2b 0x5141de4439926e)) (q (w 0x12c42fa86150872 0x115c22e8a370dda 0x14ec27e87fb0bd2 0x1bcc3de81e70a6e) (w 0x80c025820d0b6e 0xbe435d81cf0a1a 0x5c0c181470302 0xa1426f4145926e)))))))))) (q (q (q (q (w 0x73c428414785fa 0xbe628889e28307 0x10da217c42f0715 0x60c00b41ab8356) (w 0x51a21bc1450dde 0x20f421281cf08c2 0x5143778017086e 0x14f43c78b20884b)) (q (w 0x83435d838d061e 0x2c6441a82eb0f02 0x27f42878837087a 0x5c41e8937028e) (w 0x10de0a286ef08c2 0xcbc52382471795 0x83421987468873 0x10e42dbc47908ea))) (q (q (w 0x143c25286f30f7a 0x126435d86eb126e 0x514377846109be 0x118425589e28873) (w 0x1b5a2f4c83d02ea 0x17a41758b3b1062 0x10f412187810ba2 0x1aec41e86eb126e)) (q (w 0x143c17e8438887b 0x10f458c4439802e 0x1bbc21286790872 0x7240df883d028a) (w 0x18ca21bc017086e 0x1b9c36b88c7175e 0x10f637589371062 0xfbc21e842308e9)))) (q (q (q (w 0x91455c85d101da 0xbe44f18a3b04fe 0x10dc18982fb158e 0x514377801708c2) (w 0x2dd42e84437907a 0xd9c36b8a470dce 0x24dc230845506c6 0x19e40a286ef0dd6)) (q (w 0xcb221ec437084a 0x2b1c19783f104fe 0x6dc28784391482 0x13c3c081c908aa) (w 0x1bbc375885108c2 0x5c21b8425028a 0x2b94428432d887a 0x11842884425809e))) (q (q (w 0xbec4298318886f 0x5143778241002e 0xb245be443d8a1e 0xb260a286ef0626) (w 0x10f42518461158d 0xcb40a286ef0592 0x136455442c9802e 0x1bac52184a31626)) (q (w 0x10f60a286ef065a 0x44c08a80cb1541 0x11e41c68b208bd3 0xc3429e878f09ba) (w 0xcb449b84a90f7a 0x2c4c17582c90d76 0x514377801705fa 0x43d887a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,8412526041763293757582),(7,8929070911222122463402),(8,1026919682631073939),(9,106115153797167),(11,117660227911766),(13,71946493676246668789299004826024402958),(14,122406174417886809864421391),(27,3367548648892260790728930442054176270729756678),(29,240186966941167111731060932625),(35,9150620989088540336225),(39,16174940336),(44,1425454),(74,58034933307064611396223112),(75,7674566190327676354696),(77,6288141257870824840332470433357874),(79,708186330525489717430808944659),(83,68623707732133345900019043124610875426),(84,282270278373146871828672757766),(94,136905438937190),(96,12618117929806504124441),(105,1085495067438227601),(113,9150666050926625734753),(114,117659959279767),(115,109413622014098),(116,8929066404873044705419),(131,102265185853575),(132,25942769221037435847080815516898551768567796441114),(133,819742553758187574),(140,1581239),(142,96768768483467),(152,6509830175),(158,8929156479064548163719),(162,117659958911062),(163,129754922918058),(165,12886081569),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,7932924206644854997131),(183,95117554827398),(184,1017927327722881162),(191,23757471843),(193,132506319282351),(194,2089335797133173826439968242941962),(196,8855274904080005603375),(197,8486479672687237652682),(198,10847144912192706764806),(206,1035927981531660455),(207,467997858884264306003884032134),(208,1035927981128999046),(209,1035927981531652230),(212,131953879081072),(213,2271889873848535090615370587144226),(214,297137347494716231541116469282),(217,128104850071694),(224,1342104577746755594),(227,864787346394136726),(234,837765199746654346),(237,13892198415),(238,1116992769119412278),(239,299615645461932312131952443417),(243,11806758476516061282336),(246,75262569089057228275982509),(247,15905955978),(248,8707655931444491026493),(258,8782716688776668839248514517295126),(265,122105197422654854925770786),(271,123616834470152191827386402),(292,8855504605810728960144),(295,1040445325121503367),(298,11437499272096421175318),(300,11289920815357093109778),(306,9150427321111833264248),(308,1089971177462849682),(309,9150548929847785488473),(314,819708462119526417),(315,34155991763778153507848224),(322,134702725243050),(331,846779546699489450),(333,12483190880),(348,13893156879),(349,126456320385126),(350,8412584595156056244392),(351,9150427318912206028920),(354,133603616317615),(356,117660697673814),(380,1117025764334076089),(385,188030850195478),(393,16712081601),(405,15052993570294320398402),(406,133055269748822),(410,12618036865563303231567),(417,1585403422638260256),(418,1049465171377447046),(424,14564319433),(427,11142342353119804121105),(429,16175104217),(434,12323911273100780077126),(441,136352328237113),(448,100949475365906288218857486),(450,105565600014400),(452,34156139369260888915304480),(460,153824247165813226898073070772647151149090),(463,136905372467278),(471,10551785325185745502233),(472,1522279351851835410),(473,133605092835482),(478,102816284008602),(486,111063225155738),(496,14508844018487257410486286),(497,1089987120515678387),(499,12987052816778589241376),(500,8929151952371149299727),(507,103366643761311),(512,1026919683100868776),(514,1859799),(515,11806208973589243494429),(517,3579028655864109285398),(518,35365286459710967164330002),(520,16175112400),(530,11142918912289538433062),(535,1040445326933418126),(539,16174751925),(540,64684615718857766551748694),(541,279805884750227058823260405774),(542,117659959418966),(545,1121528814205796521),(548,8855486620551492485288),(549,74962293209726508034818248),(550,1117024664621220008),(559,32946918275615548856664098),(561,132506319282349),(575,13208395741161340067878),(578,93696068076206599713513494),(579,6899906538516784431238),(591,96218408804491),(595,136355683770541),(616,133056343523430),(619,27381350458),(624,14351864145614343323654),(625,8486466158039661658246),(626,14315123789751604543522),(627,2312442300355490579888528234397714),(628,14942159955973048975366),(629,15089733908562725388294),(630,15089887040847405711394),(631,1508763056686546982),(632,34155991687204313848217632),(633,3514655),(634,3547439),(635,1026944973747601547),(636,3547417),(637,3416349),(638,3383583),(642,1116998272918749241),(643,3547423),(644,968361891486376071),(645,26576044090),(646,102816082608270),(647,963869287847886934),(648,15839207605),(649,788217906391629963),(650,3186983),(651,3186987),(652,19647258394225192691089440),(654,3481903),(656,1121528809910419486),(657,3186995),(658,14315123807345938333762),(659,11806461178465904492561),(660,10588822942266880737311),(661,1589801458478759958),(662,299601136580997818180438376462),(663,132503567720617),(665,3547447),(666,80273610948675),(671,3547457),(672,3252579),(673,1876156),(674,134156593365165),(676,3318091),(677,113808983597127),(678,1661872248267030542),(680,34155069322960886986653713),(681,3514703),(683,3318099),(685,3383639),(686,3449175),(688,3514711),(690,711649014735487006),(694,4169450606599229530144),(695,87421510336545),(697,9150675064176080535726),(698,1085468127255675049),(699,1089951383434608754),(702,842273747041992851),(703,2941263),(704,1400676665629884454),(707,13892698183),(708,6752296548333794738314),(709,11142297321521979711530),(710,136904500256983),(711,1080944184179867760),(714,927808048926761015),(715,34155733468823776454246414),(718,3383667),(719,14362820694),(720,222109201236019),(721,1080969473349263407),(722,80273610948636),(724,4464634536726706454560),(725,3449191),(728,1116972981198831736),(729,34156139261156903793066016),(730,4464634531228745654297),(731,596758433233301089616807788576),(732,46848790428935384109146126),(733,1035929631336022183),(737,909829390988296291),(738,36574286156395326617550880),(747,1085470876840091821),(755,80273610948632),(756,8296213649545309759541139105619982),(771,1292595222710714416),(772,16376144045),(777,15168037003),(786,1445722007819452472),(787,86867928686625),(795,299615645461891771488432029721),(800,4169432588351221137440),(801,16175087823),(803,819735405792378934),(805,837749804301860922),(807,864771402066083904),(808,299615645461891771489036132384),(810,927821796849270862),(812,106115422896282),(814,80273610948704),(816,596758433233301074223644999712),(818,133053390700598),(820,131953878524016),(822,34155991763778151360233489),(824,13872496542763753201720),(829,13577348635934461657136),(830,824246703410593939),(831,114363102126219),(832,16926990841650492131713038),(833,69520134529876093897367686),(835,1089988771125354635),(851,1117025762857664601),(854,117659958239255),(884,1085497268072161425),(897,61056435924611024069853206),(910,8486430102296889712670),(911,864786795631353905),(912,12322934001327489499206),(913,15302598865),(914,113813011112078),(915,113262583201825),(916,842273747377438855),(917,3383655),(918,2629919),(919,1445673074652561430),(920,132504104575136),(921,31435871654537908059422734),(922,1117019159009239136),(923,136354877718617),(924,4464580488031405129753),(925,12987624852554332774432),(926,1589806406348177440),(927,2941215),(928,19647110820264355939172366),(929,3449209),(930,12618009843415447429145),(932,102264246001680),(933,3383599),(934,299615645461932312132019552281),(935,36574286124865180886564896),(936,13872496542763753201752),(937,2892063),(938,842273747377537171),(939,14362288217),(940,113810125013131),(941,36573843430029008950460454),(942,8855473062466563088465),(943,3481959),(944,932356185352691847),(945,125358353014929),(946,3023151),(947,932325396946477086),(948,11806425149669892284448),(949,1292558934397468686),(950,12987016787981636935697),(951,86871082803233),(952,6936818045462168944774),(953,1094477525801844870),(954,968374535870169230),(955,11437526296992653131814),(956,299615645646426784365235789894),(957,14508844018487257410519054),(958,10551974489564368805902),(959,16375980203),(960,16175136976),(961,16175087818),(962,19647258394216945615552526),(963,932341340871843994),(965,55011991501149145550733358),(966,55011991514685236757053486),(967,3514721),(968,2892097),(969,176478126473248),(970,3481935),(971,131951999451169),(972,2744623),(973,3449143),(974,157786428801056),(975,2398324453952576544793),(976,34154552733070276633559054),(977,716150962276384814),(978,3383607),(979,11843201539279130247199),(981,2810167),(982,195611453197918226425913270294),(983,1292580927314640918),(984,26599578080260235488083990),(985,3088727),(986,1292563883072307222),(987,1292563332980850710),(988,133604220297363),(989,57124143269719434202447886),(990,9150548936445525671993),(991,1117010367546597430),(992,2892119),(994,932341891634380959),(995,1067478468093370536),(996,3579064702805016444960),(997,102815008735374),(998,7084265876919165763648),(999,102816149790886),(1000,842269348257251467),(1001,129755929600175),(1002,932341340804694166),(1003,19647258394225192422604814),(1004,118208238706835),(1005,3383631),(1006,72845750562080487002939537),(1007,132501956862095),(1008,2941271),(1009,26599578080260235488075790),(1010,106115422896298),(1011,16175087771),(1012,1089973372055986237),(1013,13208413754460270542886),(1014,19647110820264355939139598),(1015,842269899086766219),(1016,14508844000472858901004302),(1017,9150670557827942449320),(1018,113262180851790),(1019,1035930179480633371),(1020,105563720261665),(1021,3481969),(1022,133606502006965),(1023,11806208971939372072977),(1024,103366643761203),(1025,968387732895285383),(1026,1103488024195801248),(1027,7651246166),(1028,16175104176),(1029,102816753819802),(1030,132505111339181),(1031,16624574905800796888285198),(1032,13556883499),(1033,13872496542212319518776),(1034,13872496542762679066649),(1035,136345884762167),(1036,8053899350),(1038,16711041110),(1039,8053997654),(1040,7651115062),(1041,19647258394225192691040270),(1042,117661637009547),(1043,936862532081139847),(1044,8486322025257252348046),(1045,136343804387383),(1046,34156139337730741036646417),(1047,12618099930801560543254),(1048,132506453680335),(1049,13872496542762075086873),(1050,1085497268072095913),(1051,8929070911221921120426),(1052,87421509361679),(1053,13208332681418425950255),(1054,16242229475),(1055,932333094467453063),(1056,118211057238167),(1057,15167873163),(1058,15167996013),(1059,13893157006),(1060,1085497266394235024),(1061,1950143852950315030),(1062,96718529974000387191210001),(1063,13872496541113814548536),(1064,16175087786),(1066,1116992767508553756),(1067,7084261359569871495198),(1068,16710811702),(1069,15168258237),(1070,6862972516324592582815),(1071,2040035),(1072,1859767),(1073,118211057238163),(1074,118211057508499),(1075,64987400666154528100458639),(1076,160950341060676716899353174038),(1077,19647258430258388293386262),(1078,125358755668167),(1079,1026938926433648782),(1080,103915594293390),(1081,96218677321870),(1082,29319661219450040407744537),(1083,15839232117),(1084,1085497268072218825),(1085,71635164107590728847581198),(1086,102816283967647),(1087,1094477525197996179),(1088,1062955627549466784),(1089,720663361620656174),(1090,14094557338),(1091,869298093920878737),(1092,136352327213111),(1093,1040449725315760270),(1094,936862535503962271),(1095,87421241942158),(1096,8855301946026721869968),(1097,13872496542762007986201),(1098,102815746965555),(1099,31435871654542306642878486),(1101,14094393483),(1102,932356186829086879),(1103,151046518514938761147261861910),(1104,106115020226720),(1105,2028404386284037923462673126735878),(1106,9150454358654328406176),(1107,29319402960508515843784721),(1108,1094477526070542490),(1109,1035858154019414040),(1110,4868169530502621550888429625278494),(1111,16174784688),(1112,15369453742),(1113,13960339654),(1114,1585320400987095065),(1115,6715263390866586460175),(1116,6715398548333900587023),(1117,26599578134303431016529942),(1118,157786428866592),(1119,1585329197751205905),(1120,16926990841650492131688462),(1121,103366643826847),(1122,1022428728394137754),(1123,1022432576684834975),(1124,14206428078128464511811598),(1125,106115490054193),(1126,4169401058206027431950),(1127,29319698144468883111936022),(1128,7626978365443625745080110658355225),(1129,1080981565830078553),(1130,29319698112917294823981070),(1131,869292046204280990),(1132,96722994338300242984181820),(1133,819708462119526429),(1134,29319698112943136233275424),(1135,133606166577322),(1136,29319698112917294823981078),(1137,13577312604388730871887),(1138,26599578080272879938953242),(1139,1094477526070411403),(1140,1585333595797717017),(1141,869290946491195534),(1142,102816283877515),(1143,10551929453568162258958),(1144,544988885588344857),(1145,792729753094414482),(1147,114363102478471),(1148,132505111371921),(1149,8486466157489234174016),(1150,34156139369260888311283782),(1151,1117024663345430617),(1152,279798327561762288056119066655),(1153,8486466158589753508040),(1154,111225344855148633803726895),(1155,1080977721767747728),(1156,10551929453568162258970),(1157,6510092321),(1158,13208413754460270772294),(1159,133053792387131),(1160,3579064714900986707990),(1161,115462278439071),(1162,102816485294234),(1163,184174707867680),(1164,3579028681705518268430),(1165,436892599530545169),(1166,3579060207452397232153),(1167,11437373169657520209951),(1168,819754099772031030),(1169,36573843362462369485094944),(1170,100949475365906288218857546),(1171,851278747542053002),(1172,1585381974309797920),(1173,10551893412126692425745),(1174,96718234826095207838384153),(1175,13245271208861257801798),(1176,7626953570371634206016490371997718),(1177,1040428282691068039),(1178,8929151952371149709393),(1179,14362001441),(1180,3579064702805016444957),(1181,1089975025887764626),(1182,11806353092076122865689),(1183,1035926881885814886),(1184,132506990485703),(1185,132506990485680),(1186,1085463728873529489),(1187,8296332496021207130562548075782162),(1188,103375628089503363965288518),(1189,111613048217778),(1190,176478126538784),(1191,3579064702805016510496),(1192,136351925076083),(1193,73146911988722182323912850),(1194,6775144348107096136484854834585618),(1195,16645005491),(1196,111612981059762),(1197,106115422830746),(1198,8929066404872709161106),(1199,103366643802266),(1200,1950084479993561102),(1201,8486322025257252274310),(1202,896312544523829383),(1203,1085463728604979342),(1204,55012581873554787681091600),(1205,6899902026121131114550),(1206,29319698112943136232964110),(1207,100062068129825),(1208,819708464468508697),(1209,136355683713144),(1210,8597218666330316988586),(1211,111225640025575111036100625),(1212,7637771781922016583734),(1213,869295894964723857),(1214,1040428282691272873),(1215,103366643761299),(1216,10604380193),(1217,1067455927970775194),(1218,1085481323207401670),(1219,1103514961828012178),(1220,1657454962584191024),(1221,846779545021571226),(1222,1117025214175502509),(1223,118208171499662),(1224,98416425255046),(1225,16241279009),(1226,7896075758342134489233),(1227,788210208669253766),(1228,968361891486351495),(1229,73147133372170714242826386),(1230,125358218756238),(1231,87971601719435),(1232,15168299178),(1233,1072112596985051201050039861270),(1234,1121502422705283232),(1235,1445686270402904102),(1236,1657452763561164848),(1237,34154552751084675411476494),(1238,1089988771729105038),(1239,1035927976296177703),(1240,87421510402063),(1241,62264144290641435446140966),(1242,927828394320977935),(1243,12322888959833724805134),(1244,13577312602188029493265),(1245,1855545175863590960),(1246,105563720646689),(1247,927843788423544859),(1248,160949132097932079029763121166),(1249,26296202859679909463449614),(1250,12322934001327489499150),(1251,827016490278240978391219650574),(1252,7600923311624432263215),(1253,279805884750272098667825020966),(1254,7600923336362504347663),(1255,8929021365024385925136),(1256,1089970077414260850),(1257,8412584591307564245127),(1258,68915892971992665942253714),(1259,1089988771460898955),(1260,788217906391597191),(1261,8412526042313250930856),(1263,9150512907648506642489),(1264,34155991687204313848086545),(1265,1117025764334076084),(1266,864790096045736000),(1267,7084337941660231131200),(1268,972895730300797075),(1270,864791740279365696),(1271,7084391984856363483200),(1272,111063292403859),(1273,117659959279639),(1274,1094480267869478976),(1275,102816753819818),(1276,101716571013289),(1277,136355683721389),(1278,8929066404873380405418),(1279,15168135341),(1280,842269349196808334),(1281,1080977166776803345),(1282,837722860897443865),(1284,36574175471427282584936465),(1285,3579024175354293133326),(1286,16175136944),(1287,788217355763310608),(1288,968370137823658119),(1289,9187505475537685807239),(1291,73146948904731627220058258),(1292,510085402036187522577743298694),(1293,869297544769216672),(1294,136905507045564),(1295,8486321976872633163830),(1296,869297544567840928),(1297,124258371461295),(1298,3579060207452397182998),(1299,1121502421430042673),(1300,1099011914909237403),(1301,36574175493945280184918033),(1302,96768768532615),(1303,1121502422638133417),(1304,711635268088307742),(1305,100949106403997718168330257),(1306,1585329197751590944),(1307,13577348635934797389872),(1308,8892141388778314014750),(1309,106115422945456),(1310,963872581348958266),(1311,711604479078096926),(1312,136905036882101),(1313,16376537276),(1314,34155991763778151293124625),(1315,132506453680273),(1316,10603995169),(1317,255041945181199821217651351566),(1318,13960339598),(1319,52778772979737),(1320,1117010367815032890),(1321,57128054056024804384047118),(1322,1117024664621293736),(1323,16643727447),(1324,8892357570357997478059),(1325,91819892498566),(1326,16644751449),(1327,133048558100567),(1328,747778050492341194612722188326),(1329,932332544376094855),(1330,127004197142558),(1331,103366643679391),(1332,8855364996965891448886),(1333,7600878300365559554063),(1334,12987016787981637378080),(1335,3579028674007930372125),(1336,837769590141607959),(1337,15302516878),(1338,9150454358654328373421),(1339,864793389546553377),(1340,1860114746121437222),(1341,927808049665204302),(1342,108202698242195238399959087),(1343,16175112368),(1344,864744459064320025),(1345,6604722595743782789258),(1346,711630868967972894),(1347,1085491767493902508),(1348,9664462881),(1349,927820695659610193),(1350,9150675058121249792105),(1351,1089975025887764631),(1352,1116991675178483832),(1353,1035945575932084363),(1354,103366643810479),(1355,103366643605651),(1356,1117025764669620397),(1357,124806650757288),(1358,8412557571359201657000),(1359,1026919682631073959),(1361,842269348726972551),(1362,824246703410520199),(1363,1094478076094898346),(1365,1089988770118361227),(1366,824254950485975175),(1367,15975173134247602159645),(1368,124256693625002),(1369,8855148803289835233310),(1370,842269899086971035),(1371,102265185525790),(1372,102816485359770),(1373,463043377573595008880301309966),(1374,846779546028318867),(1375,1026919682631098536),(1376,927840490828922958),(1377,792729753094529159),(1378,8486430115490425069607),(1379,134156257861819),(1380,837768498281513075),(1381,9664471073),(1382,106115221594272),(1384,24181431311148993462222862),(1385,9150620988537844391975),(1386,96768164479022),(1387,34155733428273785071722518),(1388,12322780866295170981919),(1389,100949106358957323512569887),(1390,11437373169657520111647),(1392,931039112868091513011654033446),(1393,255041945144283802426570653710),(1395,11806425149670160719904),(1397,11437247068317056942099),(1398,927794302950825999),(1399,23878056036510077672480790),(1400,2398328957001978265617),(1401,279794095952431733781381193750),(1403,968387730009702535),(1404,932341341543014539),(1406,127007485706375),(1408,114363102257297),(1409,788217906391629969),(1410,1876170),(1412,932341891634380939),(1413,12323339334091253866510),(1414,108202661326189092844003375),(1415,932345739992227975),(1416,13960339591),(1418,1292624905967648790),(1419,111063225196653),(1422,102258943934497),(1423,102816082411559),(1425,932341341542989959),(1426,299615645461932311582263738393),(1427,1080977169931051089),(1428,106394622792065170033344529),(1429,864744460742484032),(1430,26296534923593984359268377),(1431,842269349196734606),(1432,10551893420373096783894),(1433,86441406191725022686732313),(1434,8892357563211104788625),(1435,130301792485392),(1436,9039449585004812107808),(1438,9150404794861318774800),(1439,15839084683),(1440,132506654679185),(1441,34156139337725794375295008),(1442,6936818045460759527558),(1443,34155733428283682287116320),(1444,133056812695664),(1445,1085494517749383337),(1446,927844337978490958),(1447,15369371760),(1448,133054732910670),(1449,113643491624268673533354039),(1450,13208332681419566997542),(1451,9150512902143969075257),(1452,810742502201761825),(1453,1080962878159519856),(1454,11807033199941621514272),(1455,105559626096671),(1456,105565599457344),(1457,1026919682966642856),(1458,8892195431967533416464),(1459,9150512881256066572303),(1460,10551803340134145040398),(1461,931005871798895159290219675704),(1462,124807523311784),(1463,7600896314764337471503),(1464,1080963428250927248),(1465,61357154665405053803905041),(1466,3579024175355299889169),(1467,1950152650117210126),(1468,8855473062466562695215),(1469,111611772813446),(1471,132506654875817),(1472,1089973376486047912),(1473,279803768576604364068803043350),(1474,133057014612080),(1475,133055269781590),(1476,8855473044873370263623),(1477,124258371461259),(1478,1117005963795832910),(1479,133053390503966),(1480,1116994968679555130),(1481,8855288402238128267329),(1482,133053390389264),(1483,8486367031562886520896),(1484,111613048217770),(1485,16241868824),(1486,113256207859745),(1487,131948912320545),(1488,74962256289203563073749048),(1489,125358218756111),(1490,10552564544678505209878),(1491,12483190808),(1492,12322861933837510909966),(1493,8929188004809816531083),(1494,824252750724522122),(1495,3579024152264481914897),(1496,6973707025061889966239),(1497,657601420891791393),(1498,932345738918355079),(1499,8855279413732316332144),(1500,9150454359204419666040),(1501,8929093430319905046642),(1502,16241868896),(1503,842273747645841542),(1504,14508844018487257410519057),(1505,1116958680500396061),(1506,475403130819014308693727895583),(1507,12886196257),(1508,16926990787607296603275286),(1509,16174882992),(1510,8855364983771751915550),(1511,960678044181140015910979174434),(1512,11806425149670160793647),(1513,86865780940830),(1514,105565598990369),(1515,1932106369059119136),(1517,8855473083357954695207),(1518,837722860897443871),(1519,195611453197918226425913270297),(1520,131948912058401),(1521,1638588),(1523,10588940040805330313248),(1524,56524034381555443589898378),(1525,96768432914478),(1526,31131869222130632009891854),(1527,217903743965704388027491803161),(1528,8486322025807343861928),(1529,10551893412126692392977),(1530,279798327561780294207553060881),(1531,11843318655411645177888),(1532,1445673074652561422),(1533,226505905537056),(1535,8929156473015153606672),(1536,102816082632846),(1537,16241983602),(1538,62568515887658852229988495),(1539,842273747041968275),(1540,475395272247743958994548637710),(1541,74961887183172657987985472),(1542,68915671611061580860604555),(1543,7932964730244871307328),(1544,1085462078800461854),(1545,93469629595694),(1546,864791189852258327),(1548,842267148965462150),(1550,34154552728566677006180377),(1552,1932106369058734097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539143,get4 s2539143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174437387931099 0x24dc2db838d148e 0x291c23d45f58dd6 0x213418885d1041a) (w 0xd0a30ac6eb126e 0x111430a853d0f1e 0x19e43758937065e 0x11f440f82a9097e)) (q (w 0x1a440a286ef065a 0x10f428782c90d76 0xd0c0ba84388687 0x17d21a1c43d0592) (w 0x126433c86f30f7a 0x119c2a285d7143a 0x1bbc348834305fe 0x1aec00b832d028a))) (q (q (w 0x213c34c40178592 0x169c46841458d3e 0x12044a442c98a6e 0xcb62ac83c30776) (w 0xcae1c8838f0655 0x14341de80291321 0xc6c0da8b628687 0x3a432341b5863a)) (q (w 0xe3e25980dd01ae 0x73407484b11051 0x1a7425487be8723 0x1c9434b832e8873) (w 0xd1221ec08306ce 0x13543444345884e 0x11164b885ea884f 0x12c08089ad07e9)))) (q (q (q (w 0xde44db868906c6 0xf0423e87db09aa 0x111434945458666 0xc3c106897c888b) (w 0xbac17e89210d16 0x73c4af89fb12b6 0x135434484ab08fa 0x14fc26a86890202)) (q (w 0x159c2a286990ae2 0xe54094844507fa 0x111621e868f0d26 0x4043e580e90685) (w 0x171c03884270687 0x1a4a222c47d088a 0x26441de454584ea 0x11144b585130242))) (q (q (w 0xd0a222c4d50d12 0x1a2423e844500fa 0x35c3c6434389aa 0x109a222c1230242) (w 0x5c0f9844512d6 0x1f44cc44458686 0x11161a18017088a 0x37409384d50215)) (q (w 0x42e03e8343002e 0x1f6c5d4836310c5 0x1c42e383fb0ace 0x191c093804b0f16) (w 0x1a244b580e9071e 0x1114094810b09aa 0x7cc23e8343002e 0x42e349843d0d1e))))) (q (q (q (q (w 0x1a7407c81cf10fd 0x12404c43438216 0x73410486470042 0x1a6c5978945046e) (w 0x1e2c1ca83930b8e 0x10f434781f3071a 0x191a1c7c3430d26 0xd0c3e887cb00fa)) (q (w 0x4a42a289688687 0x4041a180bb119e 0x12a43df8693071e 0x12c434c83330966) (w 0x208421e868f0d3a 0x25bc46743438216 0x12cc25487bf0d26 0x1a7425886990666))) (q (q (w 0x42c410843d0d1e 0x1a6c11b804e871f 0xe341ca83930b8e 0x1a4c21e868f071e) (w 0xb240c08a78871f 0x17ac345820908f6 0x1a6c0948153046e 0xe541c981250b8e)) (q (w 0x1a4c0f9838d0f16 0x12cc25487bf0d3e 0x1a7425886990666 0x42c410843d0d1e) (w 0x15c2164c38f0176 0x1a2c1b9860b155e 0x494094815307fa 0x12a43df869300e2)))) (q (q (q (w 0x1a24085869d0966 0xb241c780bb0686 0xeb44aa83648687 0x156c05383c30652) (w 0xccc1fe85670fb6 0xd0c2e382750653 0x1a643df838f0592 0x208425984b10952)) (q (w 0x1a3c349810b0d3a 0x42e322868d087a 0xc3410e8221179d 0x4142c7421d861e) (w 0x65c3b8897f0443 0x9d40e68bb684eb 0x2d6a13ac1970ee2 0x63c13a82fd05fe))) (q (q (w 0x12ec5d5820a831f 0x734006818f096a 0x27e40f48b5a839b 0xa7213ac2810406) (w 0x4e45714297852e 0x3b41b1863b0dc2 0x116c025807d0102 0x1c4428681cf12be)) (q (w 0xd8c22d42c9907a 0xc3c29b87db138e 0x12c03e863b0272 0xbac16c8b230416) (w 0x83411785db0592 0x80a164c83d0f9e 0xb245ad81c31562 0x12e441e84bb0dde)))))) (q (q (q (q (q (w 0x163c12d818f096a 0x46436181cd04c6 0xa7413a8296839b 0x63e0e7818f039a) (w 0x163a0e6c72f0619 0x63c1058aad007a 0x9d40cb822084eb 0x8860c78c0705d2)) (q (w 0x1b0c31d81390f09 0x8344ea80770bb6 0x80c5f4804b00ce 0x88412d82990416) (w 0x301c05d870705d6 0xf45f44221831e 0xb8417282990416 0x63e0e7818f0442))) (q (q (w 0x88635a82a90d41 0x1a7431e899311dd 0xa5e5af86bc84eb 0xa6647681d312a5) (w 0xa7624884db05c5 0x10c2164c21903ed 0xab42ef433d867a 0x8c44be43438b7a)) (q (w 0x22845108b70871f 0x2b1c22787e4875b 0x162a21ec48f092a 0x14fc27a830f059e) (w 0xbb6176816a859f 0xdae1b581d108b5 0x2db2222cbf9061d 0xd9c27b4491906a)))) (q (q (q (w 0x13de2a6846e892b 0x144e11d824113a1 0x1e022a2c3e5103d 0x1c920dbc04f036e) (w 0x1566025854d86ce 0x175e5638013130d 0x9d22fac2a71381 0xd8c58b42758106)) (q (w 0x195e54684708c2b 0x9a233bc85f08ad 0x175c009846116e2 0xc6c13d81b48027) (w 0x3b40df877a8baf 0x44a33ccabb05c2 0x19e407682eb17ce 0x290a33cc2191576))) (q (q (w 0x122c2da46919672 0x1443f845b58906 0x16142d78ae08dd7 0x33c3d788ee8e4b) (w 0x1d1e09c8bf48e5f 0x10021c4c3890c69 0x15d410187718456 0x4dc5f7478984b6)) (q (w 0x4d414b478b8666 0x1e362868058852f 0x1ea631d82190c59 0x18ea3d7c8d30df5) (w 0x272437043898712 0x1f0e03186388f7b 0x1f3e5938a8b0df5 0x29fa40dc1cf08ad))))) (q (q (q (q (w 0xd2c0d64829846a 0x213606183c68697 0x2bc092485387b6 0x2e623c3c0830f0e) (w 0xb7455a489985f6 0x23460bc89fc85bb 0x1d42476c1050aed 0x18c33c475187b2)) (q (w 0x23b608188ec91eb 0x1da24a4c2ff13a1 0xf641fc4953934e 0x25a6031801a92ab) (w 0x49a417c55b105d 0x4044b5c07d01b6 0x894303892a92df 0x1f1e20987c68c0f))) (q (q (w 0x17d21cfc313073d 0x104422545f5826a 0x112e09d8bae8823 0x7b20d5c4090355) (w 0x3f460641ed83d2 0xa6600682988813 0x81a303c3970c0d 0x12fc023492b839e)) (q (w 0x1f761d287dc808f 0x181a204c0770811 0x18c02c46078272 0x269e2b383f89333) (w 0x10324d6c29d092d 0xa4413883bf0142 0x30c156883301d6 0x158c29984f907be)))) (q (q (q (w 0x2532050c55b0b4e 0x10d439c427187b2 0x28a2206c187077f 0x10f617d82e3087a) (w 0x2a6a4e0c3d90b51 0x18a24e3c2ff05fa 0x83c0d5485790ae 0xd400c80a88357)) (q (w 0x242456e891f05e6 0x141c299830d11de 0x85c5e040198a7e 0x272615685a8841f) (w 0xaf617d85430579 0x26da4c4c98908b1 0x17da277c33309de 0x18fa4dbca49149e))) (q (q (w 0x1ad24eec63511d2 0x17ca4f5c5ed056e 0x7145f849f980c6 0x24006808693f7) (w 0x281e42b863e93fb 0x1c62110c2210d11 0x285634d86c30552 0x1b0a3a6c2b70e99)) (q (w 0x1b0436385ef164a 0x282250ec6bd0d72 0x178c31d85c1055a 0x18d431c86290c7e) (w 0x18e4456863e9453 0x293e5768634915b 0x17cc3728b8d0c6d 0x17ba53cc6df0dc2))))))) (q (q (q (q (q (q (w 0x2a2e3458a7f817e 0x2a8631d80630dc1 0x1dc2554c2ad1649 0x301410547718462) (w 0x2abe1dc83f4955b 0x1f1e22a87c708b5 0x2ac607f80fb0c9d 0x20c567c6bf14e5)) (q (w 0x2b7e06185fc95bb 0x2e6a570cb890dc1 0x2b8e1ea83c70186 0x2ef43ca87211709) (w 0x1994571835b0abe 0xd9c5a8833306c6 0x134425784ad002e 0x5ec5c04ae58956))) (q (q (w 0x29da574c17d02ee 0x233c2378129144e 0x157c1c980c30ff6 0x1ac45718bbd1736) (w 0x118422e866507aa 0x217c5748ae508aa 0x12bc25680170666 0x29b2513c4ab09a2)) (q (w 0x2b8c5de855b0ace 0x29de26a87171326 0x13441ea8333144e 0x12b400b86650956) (w 0x2b9422a8461095e 0x62a513c85f15d2 0x2b9425684ab0e46 0x4a4566418b95d2)))) (q (q (q (w 0x30c43a88cf0d42 0x1ac45de8b9b0726 0x118433284cf07aa 0x12b400b833308aa) (w 0x1f1c25584d1095e 0x217c0c58b51144e 0xccc53b8ae915ca 0x1154230818b16a2)) (q (w 0x2b942688665002e 0x12ac257885f095a 0x2e6a0c5c3d515d2 0x264c26a860d0286) (w 0x15b44598b50944f 0xd66219835906a6 0x1acc51e848b0789 0x24f43624a77970e))) (q (q (w 0xa4453b8255059a 0x159c29f85330ab6 0x2e6c06188b50ae2 0xd64269829f0582) (w 0x137c521845d170a 0x19942528ae9065e 0x12b45c3818b095e 0xd9c2244359944e)) (q (w 0x12ac0ba8b51073e 0x1106220832e8893 0x87c1b2836f0b65 0x15e42bd8549124a) (w 0x1f6c395841b02fe 0x28d21b7c3930666 0x1c24362836f0ace 0x21d45cd436f8cce))))) (q (q (q (q (w 0xe4c1b784d50d42 0x11241998441170a 0xc0414084d30866 0x2ba4513835905d6) (w 0x12bc33284a504da 0x2e1c25584d10316 0xcba140cbbd095a 0x1dfc22b435995d2)) (q (w 0x20f45c084650996 0xa041ac843f088e 0xdbe0618a2486b3 0x29841fd804b0add) (w 0x1f6c27a856703fa 0xd8c1f889250aaa 0xc640c383930f8e 0x13342688665170e))) (q (q (w 0x12ac257885f095a 0x2d8c0df8b8516a2 0x71402c877f15d2 0xa045c081e5177a) (w 0x10fc42f8170887f 0xa045c081cb038a 0x10fe48786a08397 0x2e0423281cb0ced)) (q (w 0x135458e41cb8502 0x1fa2224c9930883 0x24f414883c50916 0x159c29f85330ab6) (w 0x30c1ed88b50ae2 0x11245de84ad170e 0xa7c1618b9b087e 0x72e0e584af0cca)))) (q (q (q (w 0xe4c199836f1735 0x2ef422a836716a2 0x64402c42c389b2 0x13441618b868323) (w 0x134c255885f095a 0xd6425786650396 0x2a1a0c5c18b170a 0x19dc5b181e30462)) (q (w 0x1184197894310be 0x62e57482810316 0xcd41e28adf0d31 0x1b0c1c986b88397) (w 0xb0e1c986b08503 0x1b920c5c4a90315 0x11bc1c986df146e 0x29b43e0833486b3))) (q (q (w 0x4261a481088893 0xd261ec84b30b3d 0x292a21dc4350875 0x1b1a232c0550436) (w 0x132e36186c10cf6 0xfe22a4c2411695 0xc3c18683fb0212 0x13f427d85370ace)) (q (w 0x180a084c2f109fe 0x4a409044fb8282 0x15be1608a1a89ff 0xf122bcc0c915d5) (w 0x12162ad87a5090a 0x17842fb81490bdd 0x5060a086168bc3 0x17bc59284bb06e5)))))) (q (q (q (q (q (w 0x17bc54086c70d82 0x19de1a8832e8ccb 0x19ee0258b1f0d41 0x19ea3e0c7810d85) (w 0x14cc3be829304aa 0xfe212ac0bf0a0e 0x1b1c1f282550ae2 0x17bc14b83730d16)) (q (w 0x19ee14b88e884ab 0x2054409801d0b41 0x1d0c3be809f0522 0x15a428384f90a66) (w 0x95402c867b0ae2 0x193435b8297017e 0x1a2c36385ef07ca 0x101422d401d86e6))) (q (q (w 0x13c0db8246813f 0xedc07d888484ab 0x1ba214bc6b90f9a 0xdfc36188fb08c2) (w 0x1b1a33dc375138a 0x1f6c2b389550952 0xf0450585cb0cf6 0x159c0a583fa9027)) (q (w 0x12c4fa837d0fb6 0xdf635e85cb072a 0x21d63b988c71359 0x15540c381bf12c1) (w 0x136433d86c108ae 0xcbc24b84b30962 0x2cd45e544978d7e 0x1aec1ec88cd0d86)))) (q (q (q (w 0x98635f82610966 0x1aec33d857f1619 0xffc20186c10966 0x98425a868b092e) (w 0x21d40c586c7065e 0x1641db83f506c6 0x194038864f1562 0x12c35f837d00d6)) (q (w 0x1a2a130c2970d7a 0x12c43604297896a 0x145c00181c086fb 0x62a24bc4e509ce) (w 0x132c0df868b1152 0x141c3fd835711de 0x168c2b8856b09ea 0xcbc4c283fb0d86))) (q (q (w 0x22cc1c685cb06ce 0x1afc35e84b30d76 0x3b459588d486af 0xe3425986bb06ae) (w 0x1bc45986bd00b2 0x984316804b0102 0x17ba1fdc0270962 0x18b40258b2b0fc6)) (q (w 0x12cc47d86bb04c2 0xa5a1fdc3fb0962 0xfec35e42978e5e 0xef21fdc261178e) (w 0xcc414b44cb8ee6 0x1ec4de805906ae 0x984316804b00d2 0x1041fa83ab082e))))) (q (q (q (q (w 0x18b40798c0880d3 0x2f1c39742978c1e 0xa5c35088a90d16 0xfd41d5806911f6) (w 0x18b4025803f0082 0x1a620b83c104c2 0x1af419787f91025 0x22141fa86b906c6)) (q (w 0x12c034864f076e 0x1a613083fb0d7e 0x62c35e89550d8d 0x1a845b484fd0ace) (w 0x183c316804b178e 0x1a401e864f0206 0x1a61be826107f6 0x1a603484b30d75))) (q (q (w 0x98621984350f81 0x1d0c17e88770985 0x11840db851b157e 0xa5e4ff842510a2) (w 0x1d0c2d5847f0985 0xa5c33286c286af 0x1afc21f86bd04c2 0x12cc25686c7080a)) (q (w 0x1a2c25b86c1030e 0x1f2a130c6b90976 0x29840258297981e 0x115c0df81d303fa) (w 0x61c202846b08ba 0x12ec34584b70d82 0x27321bec4b3087e 0x7f414bc04b052e)))) (q (q (q (w 0x1b0c42881bf03a6 0xd5c28d859306fa 0x61c25686c7080a 0x12ec34584b70d82) (w 0x1b1421f8261071a 0xa5c56843578966 0x74c22a820d06c6 0x21442308a0d037e)) (q (w 0xd5c21984350d86 0x12b43638405087e 0x1ae425984b70d82 0x218a130c261071a) (w 0x1fc3e689ef06ce 0xf4a14bc375159e 0x7435e435787de 0x12ec256862d0d8a))) (q (q (w 0xf9435e401d8966 0x12b436382610bde 0x98414b843e84c3 0x116a00ec4b3003a) (w 0x211a130c45510f6 0xa5e08c864f00de 0x17ba1bec06f1499 0xdf41c686bd123a)) (q (w 0xa5c19881190d76 0x10fa14bc1190c9e 0x18b406d8a630202 0xa5e08c864f052e) (w 0x4640948bb5178d 0xa5e25a829686fb 0xe121f7c0db14c5 0x20439443858232)))))))) (q (q (q (q (q (q (q (w 0x7e423085a2884b 0x20f422a845b037e 0x44c281851d0972 0x4044de862d00a2) (w 0xd9c25a8aaf01da 0x172c327842500b2 0xa5e08c8297070a 0x6121c2c10107dd)) (q (w 0x141c1648111018e 0x15c17982f509ea 0x11bc33c85b30b36 0x16fc2ec8b370e3e) (w 0x1642ea85cd0ba2 0x6fc16f820f08ba 0x16441e845508b6 0x1dbc47b838d01da))) (q (q (w 0x982107c367155e 0x85c418863b1746 0x1154209820f0b82 0x23dc1c684b9107a) (w 0x464212805906ce 0x83e1c284b5052e 0x20f422a84131339 0x1bc25a83670972)) (q (w 0xe160ab8096852f 0x240038297041d 0x1c541f386f8841f 0x18dc2fb42978dda) (w 0x1096011882687df 0xc44186820d03e1 0x23dc582883083e3 0x86413b447f86ce)))) (q (q (q (w 0x834587805884ef 0x15ac3fd847104ee 0x12e426844c387fa 0x2e1435384c3086a) (w 0x10fc257897308fe 0x12ec5de837d0232 0x1da21bec38d096a 0x10fe15b83df0c4a)) (q (w 0x83a1bec37d1621 0x275a1bec37d0976 0x40c2be447f8976 0x216a261c45b02d2) (w 0xd9c23f8b4510c2 0x130c60c84b506fa 0xdf425a836708fe 0x130e25c804688ff))) (q (q (w 0x62c1be8973177a 0x26821bec4b508fe 0x2bc442447f82d2 0x59423f40af8166) (w 0x1c03d868288ff 0x13664cf85a489a3 0x1cba273c1751121 0x113228dc3310096)) (q (w 0x1da20ddc35f0376 0x2a0c286457d97ee 0x127e1de8755093e 0x1a4c2fb87390dfd) (w 0x164e3a2859e8aff 0xec22dfc07b0b61 0x2ac1d8c5a10aae 0x14cc06187450522))))) (q (q (q (q (w 0x155e2b3855b0ae2 0x2b1c4f1827f12b1 0x6ca2d0c46105f6 0x13c50687f3011e) (w 0x16840ea82351092 0x214422a836d06ce 0x12dc25684a708c2 0x14bc3f945c1880a)) (q (w 0x16840ea8235063e 0x1184428845506da 0x101425b84ad094e 0x30842cc41d58b82) (w 0xe7422a845d08d6 0xd9c48d86e28b33 0x16664c9859906c6 0xd9c4d088671499))) (q (q (w 0x10141c683930dc6 0x16840ef86008b43 0x1c5c54685990bba 0x12b44c981d5094e) (w 0x207c25b88071042 0x18020efc4050782 0xd9c04445998f3e 0x24489812102a6)) (q (w 0x2c409380f9001a 0x4641f1826901f2 0x168417b83f68b43 0x49c44280888b43) (w 0x2c6004800d0162 0x46413d8a1707c6 0xb642eb815305be 0x4a2e0c70b0b42)))) (q (q (q (w 0x170418c851304ba 0xb6437e85d702a6 0x4e342870b0b42 0x147c3c788bf0df9) (w 0x17741f4821b03f2 0x264c34280130e2e 0x262c54781208027 0x266a289c1010232)) (q (w 0x28640098009037e 0x54c08c81010532 0x1fc2bb40138a26 0x4c4428a73016e) (w 0x46438581010532 0xa540c380bc8027 0x2cc2289c5010f36 0x2fc44286e31326))) (q (q (w 0xa4429884f30b43 0x144c2d045c1817e 0x2fc2e082ad0e36 0x1a1405a80b70c02) (w 0x18f412681190d3a 0x29cc37145138026 0x6fc1f0804b00c6 0x83408c870b12ba)) (q (w 0x2fc18d81290632 0x4c31e869d0d0a 0x144c134827b1276 0x1c6a289c6010232) (w 0xa541568187017a 0xebc280879b0522 0x180408c869d017e 0x4c31e824d0d0a)))))) (q (q (q (q (q (w 0x4e289861f01da 0x2fc1d782ad0f69 0xebe0ea86f0817b 0x84410a826f092d) (w 0x1fc446482950526 0x14043cd87090cce 0xeec1d84497822a 0x1bc406088930156)) (q (w 0x1c6c1568681096e 0x125c0c387130956 0x45428087430aba 0xb2c08c869d017e) (w 0x40432c40ab8c02 0x2ac31e80130183 0x2b1a055c7170d0a 0x6d224bc45d0932))) (q (q (w 0x264c0554513934a 0x29cc0a983e88157 0x12c38581010246 0x29ca2d0c0ab0d0a) (w 0x18c37185c18e16 0x2ac02585a10c7a 0x297c1d740ab8d0a 0x2eec22888348b43)) (q (w 0x230c389891305d2 0x18f419983ab0202 0x156c59988530e8a 0x15c42b386f10a0e) (w 0x46434e83f903aa 0x2ac30086fd0b42 0x168634280131326 0xff2009c0130cb1)))) (q (q (q (w 0x2c441d7838d14be 0x159c37e85a10dc6 0x2fc095811109fa 0x3b408088ed0c7a) (w 0x46434e861f0026 0x7e2009c0ab0c02 0x86c51580ab9022 0x124425e412b8e36)) (q (w 0x75423085731486 0x2ea41b1812b0e2e 0x159c24c84f50fb6 0xab41fe874f0ae2) (w 0x24d41f4860107ca 0x46434e81530bba 0x1c6c4c9868506ea 0x11621d7c0130316))) (q (q (w 0x2ea41b1812b1692 0x15c42b384f50fb6 0x177438d83e507fa 0x4ae1ba83e9126a) (w 0x1d141f4c3bb0aad 0x159c25b855b0de2 0x2aa4536874f0e26 0xab41f289930726)) (q (w 0x283421184bc8923 0x1c5c12281d50ae6 0x2174300812b0922 0x62c38d84a7075e) (w 0x46434e86851326 0x23e449a412b8026 0x2e0c1fe8717071a 0x62c2b3871b07ca))))) (q (q (q (q (w 0x2fc09b877d09fa 0x18c1ba81190d3a 0x4c095863d0c02 0x22ca095c6fd0d0a) (w 0x10ac38d87571252 0x264c41e885f080a 0x12540b843af8dfa 0x13f42b383af02e3)) (q (w 0xf7c38186fc875f 0x30c03f857701f6 0x1c6c3788825108e 0x20f442f84050856) (w 0x1a74385836702e2 0x1b8c4c980130232 0x1c2c5d2442b8256 0x18f405f83af1326))) (q (q (w 0x46434e870b0856 0x180409586e30026 0x1a144a687688027 0x4c36282b7029e) (w 0xbac521412b87ca 0x1c5c2d488f10932 0x53c15b83e50256 0x4ae00986c50c02)) (q (w 0xc441068a47009d 0x4c362814f0e16 0x10ae257869c875f 0x4c36283af054e) (w 0x78427684d6875f 0x1a741be86e31686 0x24b457382b3055e 0x14fc1d787170ed2)))) (q (q (q (w 0x1c2433383f90ae2 0x4c362814f0d0a 0x2072157c18b0596 0x1c6c30082af14be) (w 0xf9401d412b8256 0x1ffa01dc14f056e 0xabe0a782a70f26 0xace34280130d8a)) (q (w 0x1bc40c3833f0e25 0xcc4025885303f6 0xacc1c688b3149a 0x1ffc29b874b0ab6) (w 0x1b8c1be869d054e 0x177410b8601029e 0x1a1400986c50256 0x1b141ca82ae842f))) (q (q (w 0x1c6c21586850026 0x1b142ee83950076 0x4ac10b86850026 0xf1a009c6fd0c02) (w 0x246201dc33307b2 0x44a095c3f506c6 0x85e09580ed0f3a 0x95612a880d1531)) (q (w 0x18040c584910e35 0xace4af86b2855f 0xcfe0e788991445 0x1b121b8c37108bd) (w 0x8dc38b43af861e 0xa4011850c8857 0x1246156829288bf 0xebe1068235075d))))))) (q (q (q (q (q (q (w 0xa12253c3df1099 0xbf44a44285839e 0x20c089863c89db 0x4a2abc0130096) (w 0x1c2c40443af875e 0xe3445989348b43 0x1bf430f894114de 0x8d411b86c5065e)) (q (w 0x1c2c23085a1041a 0x155c52645d18026 0x29bc1c683930dc6 0x199c37e861f0212) (w 0x174438b87090da6 0xfa22abc20d0d8a 0x1bc440a8745055a 0x12fc32b84b70c02))) (q (q (w 0xe7408c869d041a 0x15ac3fd85670ab6 0x1bf445f85690e86 0xc1c4e785d10e2e) (w 0x1c6a1f4c0130aae 0xfa616583e90316 0xab45048bff0a99 0x4c0c5871b1806)) (q (w 0x12fe300869d0e26 0x80c1268b150229 0x24ac0e783bd0096 0x4c16882b28aaf) (w 0x2742159c2eb01da 0x8a60098229045e 0x15163008a5f0a89 0x6660cb8199008d)))) (q (q (q (w 0x20c4459834508f5 0x4c38581d50ec2 0xbec54a41d586ce 0x12c13a43458026) (w 0x10bc10442758026 0x15c42838275097a 0x264c37886a707fa 0x8260c583670026)) (q (w 0xe3410484b7097d 0xe740ef820884eb 0x2c0444685dd0c7a 0x75438b834504ea) (w 0x75608c801306ce 0x1a7438b8345055d 0x16840ea86e30232 0x77e1c9879283ab))) (q (q (w 0x9d445983371805 0x23640ef86e306fa 0x264c3f4818b0e36 0x2212104c1d50d8a) (w 0xf8a13ac37d07c6 0x1b8c1c9812b0976 0x12c1de827d04ea 0x2a5449581cf156a)) (q (w 0x82600989930412 0x82610485a10e2d 0x23621a2c78f12a9 0x1fa4378899304e2) (w 0x62c38d81d50d8a 0x33c2ab41d58412 0x1a7449a80710c7a 0x1b8c3aa80b70256))))) (q (q (q (q (w 0x9413e82750aee 0x2ad4025820305d2 0x2a5449581cf1556 0x264c10486f103aa) (w 0xe4c21540258026 0x7561ba8013126a 0x82601282fd0451 0x7a40ba82f70495)) (q (w 0x1f6c58587d28497 0x12c2d98bfb08ba 0x27441168c010d8a 0x264c00984690496) (w 0x8240f482eb041a 0x13b2104c02503aa 0x4c10487170462 0x9f413a4209804a))) (q (q (w 0x20f412788ed077a 0x82437183671446 0x1b8a104c013039e 0x17741078a03114e) (w 0x1c2c1148771106e 0x3b417080251326 0xfdc31e895f11da 0x83e00981cf0412)) (q (w 0x2ab42ee844b0dc5 0x1e6c14a81811546 0x1a7406789090a02 0x264c1e0820f04b6) (w 0x93447680ed12fe 0x73c1fb863d05c2 0x83e009820912be 0xfdc31e80ed0895)))) (q (q (q (w 0x4c104895f039e 0x2a8c0c0859884fb 0x83400985dd139e 0xd04040838a8857) (w 0x10ac34e442f86ce 0x9f42ee822904b6 0x83c378842f0dc6 0xb841fb88ed0c7a)) (q (w 0x4c0e7820912be 0xabc34e4209804a 0xebc36287170232 0x941068993061e) (w 0x15141fe420f8412 0xacc107853d0f1e 0xfa401281d51326 0x82435980251326))) (q (q (w 0x264c07983e883ab 0x82430f86b3004a 0x18f404185c0804b 0x4c0ea86e3004a) (w 0xf1c2a583fc8027 0x140427e855d0ace 0x7560cd8aa2804b 0x2fca009c0130df9)) (q (w 0x225414a41338266 0x83e25880128413 0x179a114c4a90025 0x2b2c4cf85090fb2) (w 0x96e2fb81291492 0x9f62ef80530dc9 0xabe17d810512bd 0x66c286811b02a9)))))) (q (q (q (q (q (w 0xcfc41e82af02ce 0x257c0e782e112fe 0x288411982c505f6 0x3a116c22d057a) (w 0x8b418c8119039e 0x2342116c2fb058a 0x464162822d0386 0x4640e488d0845b)) (q (w 0x78c2508a74855f 0xace17d81190efe 0xc6c18e81ed1149 0x7b60bc82fb0232) (w 0xb162ef8b290dfd 0x28ec11c83f702a9 0xbec15782b303da 0xb1c250860883db))) (q (q (w 0xabc0f6817302f2 0x235c51741ed8232 0x6d40f68239857a 0x150c2548119106e) (w 0x27c2157c4a505f6 0x12a441b826908a2 0xbec1578ac70232 0x114416f8aae8567)) (q (w 0xb1c44c845a858f 0x217c25482b304ba 0x2e2159c2af158e 0xb0414340ad815a) (w 0xb8428980ad0472 0x150c15782b305c6 0x244a056c1ed05f6 0x46441b83e308a2)))) (q (q (q (w 0x92205cc2fb158e 0x9ec51d831b02a6 0x2b1c06080b902ea 0x2c205cc31305f6) (w 0x230c4c383e305be 0x129441b81b502a6 0x150c08c80ad0172 0x2b6254822d05f6)) (q (w 0x20dc0078b711475 0x18e2058c2fb0232 0x18a431d863f081a 0x10f425e40b98bc6) (w 0xc6c452828304f6 0x30605682fb0232 0x1b942f98ac5077d 0x8e6370868f0dbe))) (q (q (w 0x10f2124c06307c1 0x2552141c4a304be 0x13f44d78ad30ace 0x30409481150fe2) (w 0x8b402c80b913e6 0xa1e08c8017015a 0x1be437d84350afd 0x29ca157c6ff135e)) (q (w 0x8e402582fb0a86 0x16405c828700c6 0x46400b80ad045a 0x247c0a2869a850f) (w 0x15c42b485330e86 0x83418c829f07f2 0x4a452e82fb050e 0x16405c82af0182))))) (q (q (q (q (w 0x46400b80ad045a 0x22f40884287849a 0x2e414382e301da 0x4a452e82fb13e6) (w 0x8b402c82af0182 0x2e608c8017015a 0xa1e08083670e05 0xabc060812914ba)) (q (w 0x5c056822d00b2 0x2212159c0b90232 0x1d645318167016e 0x1a6a160c1011186) (w 0x17f2163c5ff0186 0xb7e30185bd12ee 0x1a7c34c89770b8d 0xb0219fc2df0186))) (q (q (w 0x2e417d82b30176 0xcfe19f82c68567 0x2de4419849706b1 0xccc16f86990e2a) (w 0x1d0c19f88cf15c2 0xff42b585690ff6 0x54c15982390f9e 0x5c02c82af0172)) (q (w 0x3040948a5d0232 0x202205cc22d015a 0x12f414182bd0482 0x4640f682fb0a86) (w 0x233a05cc0ad0172 0xa1a060c333072a 0x2b408c801703ba 0x22e445e81148473)))) (q (q (q (w 0x171c0a682390c52 0x17ac00b81dd045a 0x53605681190d1e 0x3b44bc80250221) (w 0x18a41b3870313e2 0x5c0ee82fb0472 0x464347814d015a 0x8e60a1860a829b)) (q (w 0x1a4c08c85eb029a 0x10dc1d6414d8232 0x27ca143c31b114a 0x1a3c0a680bb0582) (w 0x2aba0a6c11905f6 0xd8c159c10113e2 0x159c3ed8ba90962 0xbec349839507fa))) (q (q (w 0x2b400b81dd0172 0x8b408c866f00aa 0x1a4a19fc129029a 0x1a4a1bbc37707fa) (w 0x1e542b383771752 0x2fcc3f1850309fa 0x4a419f89f30c52 0x17ac056801703ba)) (q (w 0x8b408c866f00aa 0x4642e38287029a 0x922143c0ad05f6 0x27cc31486930262) (w 0x202c4fb81bf0202 0xc6c18e88a5041a 0x19bc0a680ad05f6 0xaf2098c22d0232))))))))) (q (q (q (q (q (q (q (q (w 0xc641c684370a92 0x1a6c2b3824507fa 0x18a45988b8309fa 0x4a40a9869313e6) (w 0x19bc0a682870262 0xbec08c801703ba 0x2e405681ed045a 0x178c2da863e8263)) (q (w 0x93417180ed1212 0x158c28385330522 0x113c2188331078e 0x12c4009800f05f2) (w 0xc6414f81b10372 0x3e08c82fb047e 0x156c2f1856713b9 0x27720a6c3c711ca))) (q (q (w 0x2f2429885e30f1e 0xe2431841b18526 0x230424588ba8373 0xe0c04c804b0372) (w 0x10c42198a550376 0x53419881b10302 0x1144227845d0092 0x27dc28880ed0086)) (q (w 0x4a414f83171016 0x592021c2bd02a6 0x53622d8b8b13e2 0x5340d8c4511131) (w 0xbec2148423005e 0x28ec048808d132a 0xaf414180130086 0x27cc007844d06a6)))) (q (q (q (w 0x4c4094815314ba 0x5c0f680ad0172 0x108c22a414d8232 0x137c13f82e307e2) (w 0x27cc00782bd029a 0x4c4094815314ba 0x7b40568119002e 0x2aba0a6c0b905f6)) (q (w 0xaf4141865904ba 0x5a421841b983da 0x122c14a8181005e 0x140419888bb0f36) (w 0x41408181110f62 0x46400b81b901da 0xa0c0098a5d0262 0x2e40f680ad057a))) (q (q (w 0x137c13f894a8373 0x6e20d8c2fb0362 0x2440468995029a 0x6c400980431476) (w 0x27cc00782bd0506 0x2e4098812914ba 0x7b408c8017015a 0x12142b3409182a6)) (q (w 0x2f340a6c74f07fa 0x18fc31a82ad149a 0x23404980910bc6 0xa0c00980431476) (w 0x29744f9800f057a 0x2e4098812902a6 0x7b408c8017015a 0x91421b83188087))))) (q (q (q (q (w 0x27cc00782bd0086 0xbec00b815314ba 0x2e408c80ad03da 0x554007c1290262) (w 0x24624289a68087 0x9fc049c451158d 0x10c46183f70566 0xaf2021c2fb0506)) (q (w 0x2e40f6804316fe 0x11444ab84de8087 0x2c40aa88c30566 0x3c056822d05f6) (w 0x3e05c84b10086 0x10cc1fc84c90dfd 0x60421887430ace 0x2f24198850109fa))) (q (q (w 0x10e4db88e51212 0x18140a180910b51 0x10c2f1863f0c6a 0x2e400b88c313e6) (w 0x4c13d829f0262 0x202c22780ed0506 0x229452e851113ee 0x3c18d80ad0232)) (q (w 0x292c38a400f85f6 0x10e34f86e516ce 0x25ea048c27b0631 0x123c00940ad848a) (w 0x2e61cb84648163 0x1882098c081108d 0x93c15f41559786 0x12d441e8a228373)))) (q (q (q (w 0x4c2022c04509a2 0x1142d88b23005a 0x2ee41b940458372 0x20c08a863e8263) (w 0x4c414941bb8096 0x60418785370f4a 0xbac103820b041a 0x4c634f8bb90d8e)) (q (w 0x83410181810411 0x140408187850f36 0x2040dd85b10c7e 0x4c4025807b0106) (w 0x2ee436382eb0d3e 0x211a03dc2e506fa 0xb408188f30402 0x8040dc896300f6))) (q (q (w 0x1ec08188f306fa 0x2c8c2df820a8263 0x1ee03d81030262 0x21fc0ba827505d1) (w 0x2be404085b10206 0x33c379413190e6 0x2fc40aa84b700f6 0x1a7c3ea81e90c7e)) (q (w 0x245413189911522 0x34081897f05d2 0x5ba03dc1310012 0x7a44388b090102) (w 0x4c448a82e51522 0x11603d804500f6 0x1ee06783b30de5 0x177c36387190e8e)))))) (q (q (q (q (q (w 0x19c02089d50ee2 0x114372820b0406 0xb9417582e910fe 0x1c3c48a84090c7e) (w 0x2fca033c8a90d3e 0x1884096807b0f6e 0x81c3f780410bbe 0x19c0c081a1035e)) (q (w 0x1b9438784090c7e 0x22a434f8915008a 0x19e00382e9049a 0x1c3c4e98ac31771) (w 0x1b1c1b9886880f7 0xbac30180bf00f6 0x80a03dc69f0c7e 0x245403d412d841a))) (q (q (w 0xba412688a905ca 0x4c603e887080f7 0x1f409888731521 0xb94033877300f6) (w 0x16ca033c2e9122a 0x177c09c8397108a 0x25ac31f872900da 0x1b1c3c4812d0e32)) (q (w 0xbac49d8119032e 0x20f402286e50e1e 0x1ee172800900ce 0x1ee03d897f0b61) (w 0x19c41e84dd08ad 0x19c41e861300f6 0xbfc548406785d2 0x2a4203dc91505ca)))) (q (q (q (w 0x73c48a8c011402 0x1ee0e7807a825b 0x4c64fe84b91275 0xf8c27f812b0dfd) (w 0x4c403e849f1322 0x12c172891505d2 0xe5c0c984b1025a 0x8bc2ef838f0e32)) (q (w 0x1b9403d806712fa 0x3a203dc1cf008a 0x19c258807b0972 0x2fc099407b839e) (w 0x26e42cd86030a0e 0x3a096c4330e32 0x139c0968431080a 0x83402286e51486))) (q (q (w 0x20dc34f85df152a 0x12e44c381cf0962 0x290a096c63f0962 0x2a543878771050a) (w 0x139a098c07b05b6 0x20f441b8a230362 0x181a099c2db039e 0x1b1c09c85510c2a)) (q (w 0x1c64099825f13aa 0x1b94076870f0262 0x1ec16d8a95016a 0x73c02285df0c7e) (w 0x4e45b98a228263 0x1e24363883d0e32 0x4b40988119154e 0x1b4013863f0bbe))))) (q (q (q (q (w 0x2a542d8820100fa 0x3b438782db016a 0x114372807b007a 0x4e42224027839e) (w 0x92c4e980b58d8e 0x21c4fe88f3041a 0x114387804b0c7e 0xbac03d803d01da)) (q (w 0x177c0e7802705c2 0x4b603e8264810f 0x21c03681030b61 0x21e03d812d007a) (w 0x1ec0e782371569 0x8d405a4131810e 0x177c4fe88f3041a 0x11402580870262))) (q (q (w 0x9c17082eb01da 0x1ec096863f039e 0x1162598012804f 0x16203dc73f0841) (w 0x56c4074087877a 0x172205ac15d02be 0x1a945b7805502a6 0x4c62b7818a825b)) (q (w 0x4b4099c4ad001d 0x4cc0c5413989aa 0x4c09c81308267 0x48c0808b508263) (w 0x2e5209cc04b136a 0x48c080813900aa 0x1a4209cc9b50096 0x174c1a185bd07ca)))) (q (q (q (w 0x55608c80550b8e 0x2e342f982ad0d21 0xc540aa868f0db2 0x2dc45b381390252) (w 0x4e6098811903e6 0xa4c21a85330e49 0x3c25b8ac50dbe 0x17cc05f82ad16a2)) (q (w 0x4c37086310dca 0x12dc00741558232 0x2aa431c8b8f02bf 0x18c31d863f0bc6) (w 0x293c08c8a6b02aa 0x6c6518863e82ab 0x4c4094815302a9 0x4a098c139048a))) (q (q (w 0x97c0094139896a 0x6e6201801282ab 0x4a0ddc7730025 0x11f413441dd8926) (w 0x80623e83b883db 0x12f2103c3b70025 0x99c009420988fa 0x9261d98012848b)) (q (w 0x4a125c47d1079 0x1ee4009425f91ce 0x3a623e80e884cb 0x2a62133c47d142d) (w 0x11f44f1426988fa 0xa0e46f801284f7 0x15ca142c47d106d 0x11f409e428788fa))))))) (q (q (q (q (q (q (w 0xafe23e86a6827b 0x24ea16dc47d0d0d 0x22a400942f988fa 0xc6e23e8986862f) (w 0xa6214ec29d0025 0x11f44ae429988fa 0xcfe4d68012863b 0x2aba1bbc47d11a1)) (q (w 0xd24009438988fa 0x1a603480128693 0x4a12ac47d04a9 0x11f41f143ad8996) (w 0xece1fd8012875f 0xaca13ac47d04e9 0x1ff400942b388fa 0x4c623e81308027))) (q (q (w 0x28421dbcb3d0b95 0x59418e43b98202 0xf8e26e881a877f 0xeb44af84b70496) (w 0xe421dcc1010772 0xee40b687d100ee 0x7444b1416d8202 0x45a1c8c00700ee)) (q (w 0xd2c23643b98f6e 0xe6c1cc434b88de 0xe6e34b858c8733 0x2d1c1f4c1e700b1) (w 0x19021fdc68b06e6 0x51421a829f1196 0xfec17d84b70d32 0xd6c1a8869b0d1e)))) (q (q (q (w 0x15a429f8743065e 0x1a7c1ea83f90ae2 0x1a4c46d86970d26 0x516213860b0736) (w 0xd460a2800f084d 0xfac1e384ab143d 0x159c2ad810d13e6 0x52433b868f07f2)) (q (w 0x5c30583510d16 0xe6e34b83d5028a 0x24941d583631225 0xfac25586990396) (w 0x1f6c213839b0c52 0x1a6c1fc85670ab6 0x52433b868f06b6 0x5c30583510d16))) (q (q (w 0x1a4c34b83d5028a 0x17ac11c8692828b 0xd4610786988473 0x17144ef8395076d) (w 0x16da1adc3d91382 0x10cc1ad86bd0a0a 0xe54021435b88ea 0xd6c37f85df0dca)) (q (w 0x8344a088791166 0x6e4021435b9286 0x52c44489c08087 0x1e3c0dc82968737) (w 0x7c402a853d1496 0x1af428285d30db2 0xe3441880430736 0x1264022801706b6))))) (q (q (q (q (w 0x7ac0a5805909be 0x8ec1158b6303d2 0xa244a1820d047a 0xcbc233817302f2) (w 0x2d8c428404382f6 0x2f2c0bd817302f2 0x10c0f5c17b065e 0x118c0c540438452)) (q (w 0x7c625580430496 0xbfc125898d050d 0x8f602181f104d2 0x8f423b842308ad) (w 0x7c413481e903ca 0x18820f4c4670086 0x17820f8c6c709f6 0x70c5f8423d829e))) (q (q (w 0x8d440441c382e6 0xd6e524863484d3 0x4344db439b936e 0x5060a78140876f) (w 0x17840a08a810d79 0x3c26a860c8283 0x1f642d2414f8286 0x4a44cf814f0a12)) (q (w 0x50c0a083b706b6 0x504007829a829f 0x1f6432e43c7829e 0xf1c1eac509133e) (w 0xedc1ad8129029e 0x96c0078ba6829f 0x2a220a7c141029e 0x53e0a7835b9596)))) (q (q (q (w 0x2b441b1801d0711 0xecc080831d037e 0x19cc23485a30096 0x1ac2e5839713ce) (w 0x10ec35d43b38f9a 0x12e436384bb0d82 0x168c1cb83b3095e 0x12c234806b0b96)) (q (w 0xe5e4f386730f9a 0x27bc25d82db062d 0x10418e828285b7 0xfc16d89ef007e) (w 0xa0e1cb864f0082 0x1b0405c801d0d75 0x172c16d868b0506 0x193c0328041007e))) (q (q (w 0x279c3e68673072e 0x29c1dd8334807f 0x1ab2020c55b0726 0x3f40744065808a) (w 0x1f40cd820a814f 0x3e448a8a9e8173 0x73c40d81630826 0x29c0c9819b085a)) (q (w 0x56409040e98972 0x3e41de89910327 0x21f2105c071014e 0x143405c820b02ce) (w 0x3a425c80a7039e 0x3a6154830c814f 0x29e00780a700b1 0x82e07d80ff0c95)))))) (q (q (q (q (q (w 0x2d62141c8290e0d 0x1bdc0bd817702fa 0x1b74492828285b7 0x1f1c1b388b106c6) (w 0x143c1fc85670fb6 0x8a4022893f04d6 0x5dc207817d041e 0xb6c56486f702f6)) (q (w 0x9ae0bd817702fa 0xa0e1068219169d 0x5ec0be826b0609 0x9ae209841509be) (w 0x17ea138c27101d1 0x105426f82eb11e2 0xaf44f286f70826 0x5f40bb817b04d6))) (q (q (w 0xa0c28c42db8e1e 0x12bc49f8697030e 0x6fc02c82db0956 0x18640a484571036) (w 0xbac13582bd13ca 0x5dc207817d09be 0x1bdc209817b082a 0x162c27a872482ef)) (q (w 0x1e423f417b886a 0x1322059c0b30046 0xdf4072417d8f66 0x2f7431540e5879e) (w 0x5940b4845a84d7 0xb6e0bb8a728507 0x1be2059c0e50166 0x39639b863911c2)))) (q (q (q (w 0x21ba182c177065d 0x5dc008432f82ee 0xcd60bb87228023 0x20c21cbc1770801) (w 0x5dc50943b382ee 0xf3e0bb89da878f 0x2afa1f5c1771539 0x5dc43643fb82ee)) (q (w 0x100e0bb8a588803 0x2a204c177148d 0x5dc0da400b82ee 0x10360bb8b62836b) (w 0x1252207c1770ec5 0x5dc3c4441382ee 0x108e0bb899c882b 0x2022214c1770ee1))) (q (q (w 0x5dc0b8442b82ee 0x10b60bb85d682e3 0x9a2218c1770ced 0x30c248417782ee) (w 0x1b2c067830284d3 0x10ee1ed85f0886f 0x10aa21ec0c30be1 0xaa41888445841a)) (q (w 0x113626a820e8897 0x112c30881490d99 0xc841e185630a7e 0x1b2c25586d5064a) (w 0x1a8c25b800f0d6e 0xf7c2f8444f889a 0x1b2c25586d5089e 0x8d40a543df896e))))) (q (q (q (q (w 0x14d42128a2d0746 0x20c0948787024a 0x8d418886b68747 0xe34219847b041a) (w 0x159c2d383fd0992 0xf0c2b1855b0a7e 0x1b34192832107b2 0xe4411486d50746)) (q (w 0xb6a1d1c3df0512 0xc8439784258096 0xecc526444f864a 0x173409d86cc88c7) (w 0x18bc227846300ea 0x1e0209dc6cb0746 0xde420d838d0866 0xe8e2af87950ebe))) (q (q (w 0xc9c19183210606 0xe8a20dc3df0d9e 0xe8e19383230642 0x4ec364843d0835) (w 0x135409dc0450d96 0x106c0c186a28837 0x4ee1ef813b0496 0x1a8a20dc24b0305)) (q (w 0x11140fb443d89aa 0x1b220fbc6a305a6 0xc841c6837905b6 0x18ba227c04b0646) (w 0x29343648ad90f96 0xc8c190804b089e 0x33c43e862e889f 0x116c12580450d96)))) (q (q (q (w 0x7f436481bf06ce 0x154c191844f06fe 0xa4c05d824d0b06 0x13d4299828f03ee) (w 0xc8419384210b0a 0x1b3c09d8675030e 0x114365413b87be 0x18bc4c0872f0836)) (q (w 0x24ac3e2804b00ea 0x73c1ef83250642 0x113e15385f083ef 0x7dc231c2350d6e) (w 0x4ec231847a83ef 0xa24231897488cb 0x112231c1cf07be 0x108414583030836))) (q (q (w 0xe341bc854f0b56 0xc841d1846308ca 0x1b3c09d83270646 0xab42f8428b87be) (w 0xa9c05686b686f3 0x15431785cd0be2 0xa7c191837f15b2 0x61c21085830aa6)) (q (w 0x1b3c19083270cea 0xde436a40ad87be 0x4ec056839f06f3 0xa2c0fb86c8815b) (w 0xde2056c13b015a 0x2b6056813b0316 0x8a4367890d0da9 0x4ee1938321041e)))))))) (q (q (q (q (q (q (w 0x7de19383211075 0x17c2145c8010eed 0x12dc3674379826a 0x10dc29d875f03ee) (w 0xde418885370ab6 0xe8e05686d10432 0x1b3c22884b70565 0x254c4ab818709be)) (q (w 0x230c533824d0252 0x1b441d1862f07ee 0xace36a82a9015a 0x1b3c2ad84b7086d) (w 0xc0a1efc72b03ee 0x6fc164828d096e 0x9341ef862f10fa 0x1b441928327091a))) (q (q (w 0x16742ad874b015a 0xa3639581f70d9e 0xdfc55d82750d91 0x49c090804b0252) (w 0xc0e19183210202 0x2ec18183a30c5d 0x1f6c14684830522 0xbf418585370f4a)) (q (w 0x1b5415482b305d6 0xa3605686d10432 0x1b441bc892d0be1 0x19d41ef8537015a) (w 0x7ea159c6b70c5e 0x161427a89a31072 0x12ac367818703ee 0x86414682b30202)))) (q (q (q (w 0x19d405686d10d6e 0xa2a159c229051b 0x2f442c582eb037e 0x161429f84f50a66) (w 0xc9c1908187121a 0xaa405686d10432 0xa2c10786ce8517 0x19d435b82b30daa)) (q (w 0x1c84366428b851a 0xace1918321051b 0x14d40258341108d 0xd9c0df89f103fa) (w 0x161427a84131342 0x92c367890d030e 0x12b4022815f0daa 0xc9c190800f05f6))) (q (q (w 0xa2c33a80ad0da2 0xdfe25385f08607 0x1b3c2a785ab03ed 0x2b4368815f0566) (w 0x19d414583030d92 0xace26a80448517 0x10f2181c28b0d46 0xc841bf43a38516)) (q (w 0x1e54146437f8d96 0x62c36a837f0abe 0x1b4419183210606 0x5c2146c28b015a) (w 0x7dc36781b98372 0x1b2414586750746 0xc0e2af875f051a 0xb6a145c28b0315))))) (q (q (q (q (w 0x16444bb85cd00e6 0x83c36781f70e56 0x19d41d1828b0daa 0xa3436480ad0da2) (w 0x11421b41f78d9a 0x7dc31783a30606 0xa2e04182da83ef 0x1f841bf428d83ee)) (q (w 0xc840c586d5121a 0xc0e05686d1064e 0x10dc2af875f0275 0x1b44022828d0c5e) (w 0xd9c511413b815a 0x4ec125843d03ee 0x135402283028277 0x245a146c6cf0d46))) (q (q (w 0x184439083930292 0x1adc19183210d9a 0x4ec364828d045a 0x2b60fb80ad0da2) (w 0xde42b1844f0409 0x1adc3178437019e 0x7cc365822d014e 0x7dc1448377015a)) (q (w 0x1a8c0e780ad096e 0x2b410781f709aa 0xf0c2ad89a6815b 0x1adc0a483250642) (w 0x10ec056868d0232 0x4ec25d86ca8277 0x1b34056868d0c22 0x121c0818162815b)))) (q (q (q (w 0xcb209dc1970c26 0xe4c3a8803b128e 0x15842d3829b057e 0x107c2c1872b0aa6) (w 0x25442cf84350666 0x62c3fa809d0976 0x65c09d86490c96 0x92c30984d50302)) (q (w 0x171204ec0ad082e 0xe4c21a84490902 0xa6c15f8bd503ef 0x167c0c5895109aa) (w 0x81625d81190fea 0x8b63098b4d090d 0x12bc41683d9004d 0x1b5c1168aa30b9e))) (q (q (w 0x12ec08c87270db2 0x83440d845d0a1a 0x18d2116c1cf0406 0xccc2438bc70b72) (w 0x1f3c373806d00e2 0x83411684f70726 0x80c22e83630096 0x206c51184bb0a1a)) (q (w 0x184c04e8205039e 0x46420b824b08d2 0x8162048478813b 0x1eb2116c1cf0639) (w 0x92a09ac135054e 0x120c295428d896e 0x4dc181c5a907f2 0x49a09bc2ad017e)))))) (q (q (q (q (w 0xc8e06e832180d6 0xa360c5828d050d 0x135414d8bd5168d 0x19a45b089eb16c2) (w 0x4f414687f5025a 0x26c4105818b00b2 0x12c09284d50f96 0x4f65548ba6825b)) (q (w 0x62c4a884b70576 0x10bc3fa84bb084e 0x4a43e584d50d52 0x10143f3428d824a) (w 0x82c096828d0d62 0x12c26a87cb1362 0x28340d987f2825b 0x1fd402985c9046e))) (q (q (w 0x12dc202878306ce 0x62c02584d508c2 0xa3655485ec8367 0xd9c3fa814f0536) (w 0x101425d842708aa 0x62c4a884b70576 0x4b431581b30cd2 0x15b414d432589aa)) (q (w 0xcba193c7f5029e 0x1174193832d86ce 0x12dc15d8435064a 0x19a40c589510096) (w 0x1354096862b0366 0x5c4445824a8367 0x135402c8b6f06ce 0x4b40d983258096)))) (w 0x367 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,810744151738220686),(7,14362878139),(8,98967590600851),(9,129754990026866),(11,14362787926),(12,589388002770738417019819339684221330645021),(13,71946493676246668789299004826024402958),(14,118210385412143),(18,710640149700285549333606301718),(19,1116995523670302840),(27,3367548648892260790728930442054176270729756678),(29,103367622153040725921095702),(31,58035339139938382456430656),(32,562165912425303196434723913719253702295586),(33,132502761914423),(34,1761394),(35,1035928528602734689),(39,16174940336),(44,1425454),(50,100063208792087),(51,74961887160650264221007992),(52,105562713768000),(61,1292589724481404966),(67,102816283836462),(72,869298094323687600),(73,1098989922462163115),(74,58034933307064611396223112),(75,7674566190327676354696),(77,6288141257870824840332470433357874),(78,7600882813315129942119),(79,14430060714),(80,849263441162063704976221536281),(83,69823362131476081516896302),(84,282270278373146871828672757766),(85,11142743207571903340558),(86,67),(87,13892771987),(88,16443531378),(89,14161666199),(90,247723820377620494),(92,1040427732599824519),(94,36572035410387666330664985),(96,255044967790932804960025493521),(105,1085495067438227601),(113,9150666050926625734753),(114,614087778549806995964334129174),(115,109413622014098),(116,11806461178467179749408),(131,102265185853575),(132,47688082829924539403196348378600677402),(133,100067303481398),(140,1581239),(142,96768768483467),(149,63474287563835883835883534),(150,968361341126336527),(152,510089633534891659451424956431),(153,2040001),(154,195614173281012359341489201174),(155,36574249231377031789535257),(156,1499250),(157,1017916332405285031),(158,3772827802529504502886054693888032),(160,1572897),(162,119309226369078),(163,129754922918058),(165,12886081569),(166,20106906153538239719257918478580187158),(167,942113),(170,102816485367922),(175,15503728827),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,118210050777247),(183,95117554827398),(184,124258706997422),(187,16174817455),(189,20106906193156853304402915175497547814),(190,1544801199621603384),(191,23757471843),(193,132506319282351),(194,2089335797133173826439968242941962),(196,8855274904080005603375),(197,2039994),(198,10847144912192706764806),(199,1080966727188471920),(200,92919940833326),(201,864778549965537424),(204,824254950284402785),(206,1035927981531660455),(207,467997858884264306003884032134),(208,1035927981128999046),(209,1035927981531652230),(212,131953879081072),(213,2271889873847502041422045460684834),(214,297137347494716231541116469282),(216,1116979575516766238),(217,968376184533311503),(218,869298094256513184),(219,16174940329),(220,1040445325859733618),(221,842271545871089778),(224,1342104577746755594),(225,8486344547104082747565),(227,864787346394136726),(229,103371643899028217363316815),(230,19647258430245742634549270),(234,1040434330005020807),(237,13892198415),(238,15235440754),(239,1445717609303105568),(243,11806758476516061282336),(244,16174653495),(245,16175087789),(246,819754100241612915),(247,15905955978),(248,136352327729185),(251,2454456322406842629050850762940448),(256,117661905338483),(258,132506990280849),(259,14161174642),(260,1117019165787865203),(261,837756952268292154),(263,1892466),(265,122105197422654854925770786),(267,63472184558449734371762190),(270,7870367244415686452791706793541649),(271,123616834470152191827386402),(272,9150449853955188408377),(276,2039922),(278,6899902034917157126259),(284,12214255649),(286,105559626358817),(290,102816350888050),(292,118211057238130),(293,15436898419),(295,1040445325121503367),(298,74962293083604824123113587),(300,11289920815357093109778),(301,14428676120),(303,842273745968128114),(304,68311761801783068609339406),(306,111063224967282),(307,56826413437437135541125235),(308,11437526309087280939033),(309,837756398619541537),(312,36573585103541737923993632),(314,932344090925940851),(315,279805884528870633537433624608),(317,1117022462577901683),(318,9150512881256066441231),(320,8855365002463449587776),(321,111060473430150),(322,6936818044912748806259),(323,9150670552327431503987),(325,13892968607),(326,3772827801924672631165771137343520),(331,106394622747093496196890656),(332,6899902026121064046707),(333,12483190880),(334,134702725021810),(343,74962256289190365713063983),(345,1761339),(348,13893156879),(349,126456320385126),(350,869297544500707496),(351,1117010367815245913),(352,932348489509363862),(353,8855274878243026100282),(354,106394622792091010771640352),(355,1080963973643952151),(356,11142342363015744405542),(359,1072087206259336866963938205728),(365,1695886),(366,851283145722814619),(367,911198830801006843716239220760),(374,1000285777286429109445917474850),(380,851280397144834163),(385,299616249703440644971239309334),(386,200),(393,16712081601),(395,842273747041992818),(397,1103481976277581939),(398,6899902032168378056819),(400,716157013214765191),(401,968361341395017863),(402,7932937716893913866255),(404,155185875094005305429377127046687840534551),(405,123314603015258981840576578),(406,14430101646),(410,1777873),(414,8560329705973458714759),(415,8338874180054748971122),(417,1116971876250738704),(418,1932110767105695776),(420,837736058795597913),(421,61146921975065661993044060364001869858),(424,100063209373750),(427,972895730300838038),(428,911198830801286066893874798640),(429,1179681),(434,12323911273100780077126),(437,124258706907275),(439,3579060207452397428761),(440,32946918298133546993516578),(441,136352328237113),(443,842273197487636595),(446,1695927),(448,100949475365906288218857486),(450,62871226881333486800683144),(452,963881381267652723),(455,1085494515534741673),(456,1035927981598695563),(459,98968060395688),(460,18777373921608059924054163248659177506),(461,1294369),(463,16712081486),(470,6899870498173819601010),(471,950359589014364275),(472,4317051569790614134802),(473,16174948559),(475,270367),(476,16624574865262352122691598),(478,102816284008602),(479,56523997375461360420307059),(483,1121502422503882887),(486,111063225155738),(487,810744701695393960),(490,968361891486376032),(496,14508844018487257410486286),(497,124257499046063),(499,12987052816778589241376),(500,11806758416042317692960),(501,842273747646120104),(503,299615645461927812931042795552),(509,98967590625448),(512,14430101703),(513,1085473625149415595),(514,1859799),(515,11806208973589243494429),(516,16174948497),(517,3579028655864109285398),(518,98967926169768),(519,14027448465),(520,9150670557827942711496),(521,15168299147),(522,72844680538322124993282214),(529,13893189774),(530,1695759),(531,102266796138550),(532,1085466478256726191),(533,1974448),(534,869298094189404320),(535,118211392954503),(536,1777871),(540,963870383466553398),(543,299615645498780756036223762457),(544,102262299435041),(545,1121528814205796521),(546,1974321),(549,11807001641209125330976),(550,1892411),(559,102816082485383),(575,113809252499590),(578,1022573837773095336522956595222),(595,12618117929805699014681),(609,100614307520609),(616,8486434621845811880075),(619,27381350458),(620,5903674256201889136668),(624,14351864145614343323654),(625,8486466158039661658246),(626,14315123789751604543522),(627,1080969475833340048),(628,14942159955973048975366),(629,15089733908562725388294),(631,31435871731116696058249230),(632,34155991687204313848217632),(633,3514655),(634,3547439),(635,34156139261164601313984526),(636,3547417),(638,3383583),(642,1116998272918749241),(643,3547423),(644,968361891486376071),(645,26576044090),(646,102816082608270),(650,3186983),(651,3186987),(652,19647258394225192691089440),(653,60149335686491133622616095),(654,3481903),(656,1121528809910419486),(657,3186995),(658,14315123807345938333762),(659,11806461178465904492561),(660,10588822942266880737311),(661,1589801458478759958),(662,299601136580997818180438376462),(663,132503567720617),(665,3547447),(671,3547457),(672,3252579),(678,13893181582),(681,3514703),(684,13893181455),(685,3383639),(686,3449175),(688,3514711),(690,711649014735487006),(694,4169450606599229530144),(698,1085468127255675049),(700,11437373171306787553299),(702,279803768576604373966018437152),(704,1400676665629884454),(707,13892698183),(708,6752296548333794738314),(709,11142297321521979711530),(711,1080944184179867760),(713,103371053621237204633706521),(714,927808048926761015),(715,34155733468823776454246414),(719,14362820694),(721,1080969473349263407),(725,3449191),(728,1116972981198831736),(730,4464630027627306311705),(733,1035929631336022183),(737,909829390988296291),(756,8296213649545309759541139105619982),(762,2398324453952106733582),(787,86867928686625),(801,16175087823),(803,819735405792378934),(805,837749804301860922),(807,864771402066083904),(808,299615645461891771489036132384),(810,927821796849270862),(812,106115422896282),(814,80273610948704),(816,596758433233301074223644999712),(820,131953878524016),(822,34155991763778151360233489),(824,13872496542763753201720),(828,463043376060961994285355622414),(830,824246703410593939),(831,114363102126219),(854,117659958239255),(884,1085497268072161425),(885,14508844000472858901004305),(897,61056435924611024069853206),(910,8486430102296889712670),(914,130568453148416927244681254),(917,3383655),(918,2629919),(919,26297162157928485549760526),(920,132504104575136),(921,31435871654537908059422734),(922,1117019159009239136),(923,136354877718617),(924,4464580488031405129753),(925,12987624852554332774432),(926,1589806406348177440),(928,19647110820264355939172366),(929,3449209),(932,102264246001680),(933,3383599),(934,299615645461932312132623532057),(935,36574286124865180886564896),(936,113643491678320666228826199),(937,2892063),(939,14362288217),(941,36573843430029008950460454),(942,8855473062466563088465),(946,3023151),(947,932325396946477086),(948,11806425149669892284448),(949,1292558934397468686),(950,12987016787981636935697),(954,968374535870169230),(955,11437526296992653131814),(956,299615645646426784365235789894),(957,14508844018487257410519054),(960,16175136976),(961,16175087818),(962,19647258394216945615552526),(963,932341340871843987),(965,255044967790932804961032200217),(966,102815478431790),(967,3514721),(968,2892097),(970,3481935),(971,131951999451169),(972,2744623),(973,3449143),(974,157786428801056),(976,34154552733070276633559054),(977,716150962276384814),(978,3383607),(979,11843201539279130247199),(980,8855301933373747224606),(981,2810167),(982,195611453197918226425913270294),(983,131955757547609),(989,57124143269719434202447886),(990,8855365002462174257199),(991,1117010367546597430),(993,8486213898727913283599),(996,3579064702805016444960),(999,131955220938833),(1001,129755929600175),(1002,932341340804694166),(1003,19647258394225192422604814),(1004,118208238706835),(1005,3383631),(1006,8892303531561723437201),(1007,132501956862095),(1010,106115422896298),(1011,16175087771),(1013,13208413754460270542886),(1014,19647110820264355939139598),(1016,14508844000472858901004302),(1018,113262180851790),(1019,1035930179480633371),(1021,3481969),(1025,968387732895285383),(1026,1103488024195801248),(1029,102816753819802),(1034,13872496542762679066649),(1035,136345884762167),(1036,8053899350),(1037,129757540212911),(1041,19647258394225192691040270),(1045,136343804387383),(1046,34156139337730741036646417),(1047,15237537589268316872726),(1049,13872496542762075086873),(1053,13208332681418425950255),(1055,932333094467453063),(1056,118211057238167),(1057,15167873163),(1059,13893157006),(1060,1085497266394235024),(1061,1950143852950315030),(1063,13872496541113814548536),(1064,16175087786),(1065,12618009843414642122777),(1066,1116992767508553756),(1067,7084369466306188484638),(1068,16710811702),(1069,15168258237),(1070,6862972516324592582815),(1071,2040035),(1074,118211057508499),(1077,19647258430258388293386262),(1084,1085497268072218825),(1086,102816283967647),(1088,1062955627549466784),(1089,720663361620656174),(1090,14094557338),(1091,869298093920878737),(1092,136352327213111),(1094,936862535503962271),(1095,87421241942158),(1099,31435871654542306642878486),(1100,111613383762090),(1101,14094393483),(1102,932356186829086879),(1103,151046518514938761147261861910),(1104,106115020226720),(1105,2028404386284037923462673126735878),(1109,1035858154019414040),(1110,5030631862443535442991844153360414),(1111,16174784688),(1113,13960339654),(1114,1585320400987095065),(1115,6715263390866586460175),(1119,1585329197751205905),(1122,1022428728394137754),(1124,14206428078128464511811598),(1127,29319698144468883111936022),(1129,1080981565830078553),(1134,29319698112943136233275424),(1136,29319698112917294823981078),(1137,13577312604388730871887),(1141,869290946491195534),(1143,10551929453568162258958),(1145,792729753094414482),(1146,463043376061025054576750100511),(1149,8486466157489234174016),(1150,34156139369260888311283782),(1151,1117024663345430617),(1152,279798327561762288056119066655),(1153,8486466158589753508040),(1154,111225344855148633803726895),(1155,1080977721767747728),(1156,10551929453568162258970),(1157,6510092321),(1158,13208413754460270772294),(1160,3579064714900986707990),(1161,115462278439071),(1162,102816485294234),(1168,819754099772031030),(1169,36573843362462369485094944),(1171,851278747542053002),(1174,96718234826095207838384153),(1175,13245271208861257801798),(1176,7626953570371634206016490371997718),(1177,1040428282691068039),(1179,14362001441),(1180,3579064702805016444957),(1184,132506990485703),(1186,1085463728873529489),(1190,176478126538784),(1191,3579064702805016510496),(1192,136351925076083),(1193,279794095989347741577211330592),(1194,1585333595798167584),(1195,16645005491),(1197,106115422830746),(1199,103366643802266),(1201,8486322025257252274310),(1202,896312544523829383),(1203,1085463728604979342),(1204,71946493708433412669367604883407241247),(1206,29319698112943136232964110),(1207,842273747377578119),(1208,819708464468508697),(1214,1040428282691272873),(1215,103366643761299),(1217,1067455927970775194),(1218,1085481323207401670),(1220,13577713458841031147568),(1223,118208171499662),(1224,98416425255046),(1227,788210208669253766),(1228,95662813470735),(1231,87971601719435),(1232,15168299178),(1236,1657452763561164848),(1237,34154552751084675411476494),(1239,1035927976296177703),(1241,62264144290641435446140966),(1242,927828394320977935),(1245,1855545175863590960),(1246,105563720646689),(1247,927843788423544859),(1248,4464634536726639345696),(1249,26296202859679909463449614),(1250,12322934001327489499150),(1251,124807254859944),(1252,36574286124865179208646681),(1253,279805884750272098667825020966),(1254,7600923336362504347663),(1260,788217906391597191),(1263,9150512907648506642489),(1264,34155991687204313848086545),(1268,972895730300797075),(1270,864791740279365696),(1272,111063292403859),(1273,117659959279639),(1276,927767363842146319),(1277,8486322025807343886504),(1278,927828394523099279),(1279,15168135341),(1280,842269349196808334),(1282,837722860897443865),(1283,9150449851754554531870),(1284,36574175471427282584936465),(1287,788217355763310608),(1290,9150666030035837517881),(1294,614090803521155615087491743776),(1297,124258371461295),(1300,74962256289190369874280478),(1305,100949106403997718168330257),(1306,1585329197751590944),(1307,13577348635934797389872),(1308,8892141388778314014750),(1309,106115422945456),(1310,963872581348958266),(1311,711604479078096926),(1312,136905036882101),(1313,16376537276),(1314,34155991763778151293124625),(1316,10603995169),(1318,13960339598),(1319,927828391099752463),(1320,1117010367815032890),(1321,57128054056024804384047118),(1323,16643727447),(1325,91819892498566),(1326,16644751449),(1329,932332544376094855),(1330,127004197142558),(1332,8855364996965891448886),(1333,7600878300365559554063),(1334,12987016787981637378080),(1336,837769590141607959),(1340,5030631862445306370962464950312992),(1341,927808049665204302),(1342,108202698242195238399959087),(1343,864726316518465559),(1346,711630868967972894),(1347,1085491767493902508),(1349,864791188308484119),(1353,1035945575932084363),(1355,103366643605651),(1357,124806650757288),(1360,8855364983772758269967),(1361,842269348726972551),(1362,824246703410520199),(1364,299615645461932311582196629529),(1368,864778550032515136),(1369,8855148803289835233310),(1370,842269899086971035),(1371,102265185525790),(1372,102816485359770),(1374,846779546028318867),(1376,927840490828922958),(1378,8486430115490425069607),(1379,134156257861819),(1381,9664471073),(1384,24181431311148993462222862),(1385,9150620988537844391975),(1386,96768164479022),(1387,34155733428273785071722518),(1389,100949106358957323512569887),(1390,932350687727312960),(1392,8855473096552094556231),(1395,11806425149670160719904),(1399,23878056036510077672480790),(1400,2398328957001978265617),(1401,279794095952431733781381193750),(1403,968387730009702535),(1406,127007485706375),(1409,788217906391629969),(1414,108202661326189092844003375),(1416,13960339591),(1426,299615645461932311582263738393),(1430,26296534923593984359268377),(1432,10551893420373096783894),(1439,15839084683),(1440,132506654679185),(1441,34156139337725794375295008),(1442,6936818045460759527558),(1443,34155733428283682287116320),(1449,113643491624268673533354039),(1450,13208332681419566997542),(1451,9150512902143969075257),(1453,1080962878159519856),(1454,11807033199941621514272),(1456,105565599457344),(1458,8892195431967533416464),(1461,931005871798895159290219675704),(1462,124807523311784),(1463,7600896314764337471503),(1464,1080963428250927248),(1466,3579024175355299889169),(1467,1950152650117210126),(1469,111611772813446),(1471,132506654875817),(1473,279803768576604364068803043350),(1477,124258371461259),(1480,1116994968679555130),(1481,8855288402238128267329),(1483,8486367031562886520896),(1486,113256207859745),(1487,131948912320545),(1488,74962256289203563073749048),(1491,12483190808),(1492,12322861933837510909966),(1494,824252750724522122),(1496,6973707025061889966239),(1497,657601420891791393),(1503,842273747645841542),(1506,475403130819014308693727895583),(1507,12886196257),(1508,16926990787607296603275286),(1509,16174882992),(1510,8855364983771751915550),(1513,86865780940830),(1514,105565598990369),(1515,1932106369059119136),(1517,8855473083357954695207),(1519,195611453197918226425913270297),(1520,131948912058401),(1521,1638588),(1525,96768432914478),(1526,31131869222130632009891854),(1536,102816082632846),(1541,74961887183172657987985472),(1544,1085462078800461854),(1545,93469629595694),(1546,864791189852258327),(1550,34154552728566677006180377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19542b289971331 0x28ec04a43278096 0xbc2dd819d035e 0x8b402c89b5012b) (w 0xaf20d7c04b0012 0x2640ab823f0262 0x12402589b5012e 0x143460081a0812f)) (q (w 0x4c604b809980b2 0xf4c19a835d035e 0x12ec1b3812d0096 0x1241f6830507e2) (w 0x6cc25b824b13fe 0x55e3e18ac48093 0xcec1aa834f0261 0x12ec4ff83050092))) (q (q (w 0x4b402584b70496 0x22b2024c3670366 0x92a098ca7900c6 0x14344cb8a230336) (w 0x12ec0f780948343 0x200c4da824b08aa 0x21940d08059025a 0xb402581b30092)) (q (w 0xc12010c4b70042 0xc418240958676 0x26d40108095005e 0x68402c812d1006) (w 0x12c0d9804910ca 0x6cc02488650506 0x12643282828043 0x58c32a850d1331)))) (q (q (q (w 0x115a04ac04b0aca 0x18c0d841639306 0xf443ee8a790262 0xfec25b84ad0796) (w 0xc1417d82fd139a 0x2a5c0d0c9b5149e 0x101408189ff02c6 0x40c1de814f00b2)) (q (w 0x26440248367012a 0x4041df40498042 0x8402480df01ae 0x2561f281368093) (w 0x109c3158ba70536 0x192c06c80d701bf 0x36626a818b12a2 0x6c2024c0210092))) (q (q (w 0x27341b981311792 0x12b4072818714d6 0x2ec5278a6b096e 0x293c52480ed01c2) (w 0x164025802b108e 0x8402480dd08be 0xfc404f4131871a 0xe141d28130826f)) (q (w 0x117c02c89b5003e 0x84015884701ba 0x4c602483050096 0x18ec2f18aa90c7d) (w 0xe9420580e50c62 0x4c40af8097071a 0xc140a78a4f095a 0x384535801f0176))))) (q (q (q (q (w 0x37422f8059136a 0x84024802b108e 0x4dc0e480ed0096 0xc742288840803f) (w 0x7c01080e10012 0x255c17140978092 0x12b40e481a109be 0x211c0708009063a)) (q (w 0x117c02c804b0056 0x12406e814f003e 0x254200fc0970042 0x37400f818b01be) (w 0x1354010804901c2 0xc940e8809e803f 0xc0a010c01f06da 0x109c156829b1722))) (q (q (w 0x1dd405d8ba7029e 0x254401080ff025a 0x7c02584d50316 0x74c08283cc8043) (w 0x7e00f836d0042 0x300450089150015 0xd9c124400b839e 0xae0b989fa8043)) (q (w 0x22d2024c22f00b1 0x1cf445f40978a56 0x2d5432f40df82a2 0x2a070c15b02c2) (w 0x23bc484804b01da 0xb1c3d7870281cb 0x25a096c6fb0782 0x25e34d85ff058e)))) (q (q (q (w 0x26a098c9550df5 0x4d204dc79b096e 0x14b209ac5ff017e 0x16434d8bdb003e) (w 0x54608181a8826f 0x1c620b1c1030cd1 0x13f40c585670262 0x3b402286ef1212)) (q (w 0x1a6c07d863b0206 0x3ec3cb816302a2 0x58e106882282a3 0x83c57088530bfd) (w 0x1bbc0a88207110a 0x25542b3855b008a 0x11437d87190dde 0x1bea0b9c18b0d36))) (q (q (w 0x5ce09c8173173e 0x240dd88c5067d 0x54410383f502e6 0x6863348173801a) (w 0x6a609481210f2d 0x3a20d7c3e312bd 0x6fc29c828505d6 0x6a40d781370136)) (q (w 0x5cc25b824b0d36 0x26e0a884ad0e32 0x1b0c049c09312b5 0x244c8824d0136) (w 0x3413183f504ba 0x26e0d08151016e 0xa141758b2d0bfd 0x114426f41378d36)))))) (q (q (q (q (q (w 0xfd4126813705b2 0x187436186fb0292 0x97404d86ef001e 0x54405b81a104c6) (w 0xe341b7409b82e6 0x6f426783610bfe 0x68c5ed8519041a 0x111c34d834715c2)) (q (w 0x1bbc02c84af0956 0x130c34d4137837e 0x4dc38c814984e2 0x7241758b5b0066) (w 0x1bbc17482e31572 0x176c36183050012 0xef402c86fb16ea 0x221437083f506c6))) (q (q (w 0x2e4c38c403382a2 0x1b0c01984ad05c6 0x26c1fa80930df6 0x12bc096403382a2) (w 0xbac1f681490e32 0x5441da86ef0012 0x1b0c04d82e30df6 0x54401983b5001e)) (q (w 0x19645f086c28067 0x136c04d81510066 0xb6c28d88b28067 0x17fc15380968127) (w 0x3c36186fb17c2 0x2d14377824d0d36 0x25e0a88009001a 0x26c04b84ad12ad)))) (q (q (q (w 0xce019815105c6 0x9a204bc1730cd2 0x1cb4477409b830e 0x2b4002412d81d2) (w 0x4de05684e8800b 0x14920a4c0ad09d5 0x2b42704151815a 0x616056818482e7)) (q (w 0x228a01bc0ad006d 0x2b405441a1815a 0x6e056801a8153 0xcaa0d4c0ad0bd1) (w 0x2b419441af815a 0x6605680188363 0xe620d9c0ad12d1 0x2b408441bb815a))) (q (q (w 0x10605680408213 0x27b2056c0970b1d 0xf6c3c541ef8232 0x8be0ee8412845b) (w 0x92425b824b0825 0xe343ce423f86d2 0x8ba049c09311de 0x3411f83f50712)) (q (w 0x95c14a422f86d2 0xf41b48422847f 0x5cc0a8403d845e 0x8be154893082a3) (w 0x259a124c9851205 0x1654372406d80da 0x95e0b984e4849b 0x9c603880830b9d))))) (q (q (q (q (w 0x129a10bc393042d 0x2cfa141c5ff15c2 0xd340d641d183a2 0xc3c1888a6d04e6) (w 0x17b20d6c5370ace 0xaf635a8b911392 0x2b2c28487d909b1 0x96c0a181291492)) (q (w 0x4fc1ea85d284b7 0x96c2fb81290c2e 0x2dfc125413f8736 0x2ec40da425b950e) (w 0xb662078386836b 0x18aa181c94500b1 0x162097c60d025e 0x4bc5b04325846e))) (q (q (w 0x8ac02c412f89aa 0x270441785668653 0x25455b432b916a 0x198204ac29b084e) (w 0x6c4467432f871a 0xcfe0728058866b 0x1640f3872d01c9 0x2e005805881cb)) (q (w 0x9a425384190df1 0x1e6c2ae820f0992 0xf120f3c2ad0e86 0x1d0c3cd855d045e) (w 0x27604e8058845f 0xae08c82270055 0x70a113ca2300b1 0x56c0fe41c38456)))) (q (q (q (w 0x8dc102422b82ba 0x28d44aa86e4840b 0xd3629488ee868f 0x5260bf81490af5) (w 0x1a3a0b1c2eb02c5 0xd3e35c86e50896 0x87429382ef05d9 0x11c20b9c173026e)) (q (w 0x17ba0d6c393035a 0x1ba4182421d894e 0x6b2177c46105db 0x33c11741ad8b22) (w 0xf644aa8569084e 0x254414d84b70b3e 0x83c5b0820f0972 0xce41d0838286ab))) (q (q (w 0xd54086812e8673 0xd1c38c4355841e 0x32c08a434792aa 0xd76022859e8197) (w 0x56e0ad82c90cc5 0x2944029839512d9 0x66403684bb0b92 0x1ad43548689008e)) (q (w 0x11541b184d50d4a 0xd541258461050e 0x17240298ba880db 0x14dc3ed842b046e) (w 0x1a9435a86a90896 0x11541b1828700da 0x13541aa824b08c2 0xd54125864280a7))))))) (q (q (q (q (q (q (w 0x3cc310405380a6 0xd863a685ec80db 0x1ac435786a50726 0xda61aa805312a2) (w 0x1d42e4822501bd 0xd9c1be82210846 0x92c358836902e2 0xa6c26a835500a6)) (q (w 0x11c40f0837080a7 0xac415a8309146e 0x17942fe80df886a 0x78615b85ff0bf2) (w 0x4e4029c05316c1 0x165c08788ce856b 0x112a087c3d90726 0x1ad435483d9129a))) (q (q (w 0x183215bc6890b3e 0x1aa45a985af0032 0x88415b86b1086a 0x1142cf82b50d12) (w 0x14c1aa86b50d5e 0x1874199810e8033 0x43e08687f7137e 0x21ac15bc0cf06b9)) (q (w 0xb4415a88550c16 0x14c00c80f305aa 0xb461ce89e08033 0x5ca184c3530821) (w 0xc243c0404d809a 0x8dc215417388c2 0x73644f81cc846f 0x1414084c1090c41)))) (q (q (q (w 0x1142cf80cf039a 0x1c3402980190226 0xad434f86b50cd6 0x81610280588613) (w 0x1184184806304fa 0xec349427d86ea 0x157422580650d32 0x14dc022859f0a02)) (q (w 0xc261aa805309fa 0xc24088805300c9 0x9f615a801904fa 0xd3c1d981731165) (w 0x194088430986aa 0x9f4184853709fa 0x9f615a801900a6 0xc2638c82170dfd))) (q (q (w 0x1ad434f88890399 0x1c421a7c019056a 0xd4e1ec803b14da 0x1aa434985050399) (w 0x15742b3834f06a6 0x194088850109fa 0x641aa80450b3e 0xd3e13e8053056a)) (q (w 0x426335870d0211 0x1bfa1b4c04b0b0d 0x1142cf89090212 0x732084c6b50d3e) (w 0x1a3c35289df00ca 0x9e410f436f80a6 0x135c5b580e90622 0x192434482210d62))))) (q (q (q (q (w 0x14dc28087430d56 0x2554349421f89fa 0x44427e856704f3 0xdc415481cc86e3) (w 0x14c1aa8111043e 0x293420785c6839b 0x141c089804b009a 0x1a4c4aa85710a7e)) (q (w 0x31c34486950c8a 0xdbc0e680cd019e 0xd3c08480450b3e 0x9f402982b50032) (w 0xecc4a082488033 0xd9c0228461060a 0x81c04085b0809b 0x42601e888505b6))) (q (q (w 0x73608880ed0e05 0x87e35080f30c1d 0x14042ae803b06b9 0x87c15a80650222) (w 0x14c1aa86c10d8e 0x87e00c86b90d7a 0x6c61ec81b111c1 0x14c10f806905b5)) (q (w 0x1d42e140198032 0xe0c1c38331121a 0x4345e3801880a7 0x6a10fc18b0033) (w 0xc42124c4f50456 0xb0c35242238446 0x88e152822284fb 0x10aa02fc05f0195)))) (q (q (q (w 0x32e4288a8703c6 0x21220f1c409009d 0x2545d342a588c2 0x25635a810d0232) (w 0x9f41ca82ef0e91 0x83c26a8094856b 0x1d4c0e640958316 0x7361b3895507b2)) (q (w 0x1daa161ca7b0dc9 0x45e1dc811705a6 0x68610a82110341 0x8461c5896512c5) (w 0x25431081cd021d 0x167c067859f0316 0x182c07984d5008a 0x3ce08c80f30c2e))) (q (q (w 0x41c27180750589 0x4341a383670212 0x62c4aa859f012a 0x242427e85670b3e) (w 0x17da03ac0450b3e 0x1d5c484850103ce 0x1d437f80450b3e 0x156408940758316)) (q (w 0x25542b88507060a 0x1a3c53481b0820f 0x11434f859f020e 0x1d434c86450d26) (w 0x46426a818b01e6 0x6842c54075812a 0x41e0b0814881e7 0x1b7c2ae856706a5)))))) (q (q (q (q (q (w 0x2fb428084fd0e2a 0x10d42c0410991de 0x2b143728107052a 0x18c02e8aa10dbe) (w 0x1b2084c10d0212 0x1142cf8109039a 0xb5c15b82d50316 0x1b626a80f701ea)) (q (w 0x2fb402582db149d 0xb5c15b806d0df2 0x1b626a810d05aa 0x3ca07ac4d5056d) (w 0x2a8416986df0db6 0xa54031805d00ae 0xd4c56240f3822e 0x1e6c08680f315a6))) (q (q (w 0x140c28e85010aba 0x3ce08884fd0ace 0x2b4c2108369022d 0x5c40e683ff0e2a) (w 0x164159859f01e6 0x44428085ab0316 0x15c129810681e7 0x45c14a841d00ba)) (q (w 0x1be437d89af0e6a 0x1e6c2d580f309aa 0x1b407a81110a02 0x25403a80590232) (w 0x103c02940578316 0xd9c4aa85670e56 0x1945c14053807a 0x29142e380530d1e)))) (q (q (q (w 0x11421a859f0f7e 0x1a64349869b0d3e 0x16426a818b00ae 0xedc04a811900ea) (w 0x18c16d85f280af 0xc4c10440658096 0xeac049406d8232 0x24e0bb805680eb)) (q (w 0x8ec5b680131535 0x1184065842b0482 0x15c04984d50027 0x15c08c8a7080af) (w 0xa4c13780a88127 0xd40c3805d052a 0x10c419b89e8806b 0xdac21783050c96))) (q (q (w 0x167c02280a98496 0x1a2404a80bb019e 0x362079c0570232 0x7342cf80a9085e) (w 0x62c35a824b06d6 0x2a40e6835c8153 0x62c35a86a901e6 0x1a92054c09500ae)) (q (w 0x1ad435880a9051a 0x1aa404a86af0316 0x36608c80570d12 0x1612079c24b02e1) (w 0x167c20e80211096 0x860b881cd07fe 0x14cc08880350229 0x3cc01040358a0e))))) (q (q (q (q (w 0x61c0c586b50d52 0x1a92010c6af00b2 0x1aa4049802115ae 0x62c35a86b1086a) (w 0x46434480d900b2 0x9ac04a80570d5e 0x36602b810d0d52 0x15c08c82b70d11)) (q (w 0x3d604a80a901e6 0xe3414984c107f9 0x834280847b0f36 0x172402886eb022a) (w 0xd4219857101a6 0x3cc0c380f50042 0x25435780a900b2 0x1ad435481190d12))) (q (q (w 0x8606c80570316 0xd8c027838d12d9 0x1e0c5c88235003e 0x1aa4125828700da) (w 0x36201ac6a50316 0xc12c405182ee 0x145c29182950382 0xaac28084e50f36)) (q (w 0x2cc446481d70546 0x61c5b78aef0f5a 0x24c01a805100b2 0x1aac08680210d4a) (w 0x1a2404a86af0c92 0x15c0c586b50232 0x1aa4086826b01b2 0x5f4253400380ae)))) (q (q (q (w 0x213a01ac2ad0043 0x1b7c372824d0586 0x39c44e40518dc2 0xdd402c88830f0e) (w 0x3ec057812080af 0x1fc073884680db 0x5c40368169107e 0x4641b3805703e6)) (q (w 0x14c5144057807a 0x18e4026859f0c76 0x18fc55b8a65008a 0x18d40c580030232) (w 0x22ca036c00300ae 0xecc18284611282 0x228429783ce8127 0xc4c1438235063e))) (q (q (w 0x2a60018ab6812b 0xaec334813d12a1 0xa6c036818b0fea 0x2560f4809481a7) (w 0x2172069c24b01a6 0x23aa06cc1b502f2 0x276410540e780e2 0x20cc5d340f38242)) (q (w 0x3d605d83c50902 0x2622079c4d501e6 0x1ac1bd818906c6 0x484092820b0096) (w 0x3cc02c80d901ea 0x1f6c2ad87fb0e86 0x29b42b3856b0ad2 0x19a44a882bf056a)))))))) (q (q (q (q (q (q (q (w 0x12ac05487f509aa 0x1b406984b70b3e 0x201452140d98536 0x2dfc04a8b6d1536) (w 0xdb41c4409583d2 0x362079c00d01fe 0xcd204ac0d3012a 0x1142cf871d07b2)) (q (w 0x18c455485e281a7 0xc31d8a650c72 0x3640c5863e81b3 0xc04a806d0c6a) (w 0x9045b68a4281b3 0x5dc543842b0162 0x10e04a80d90086 0x36619984a70bed))) (q (q (w 0x1ce45d0818101cd 0x1b7c21a85f3049a 0x26ca07ac6e10dca 0x167c07a8059158a) (w 0x1b843728435008a 0x1d4207ac1190dbe 0xec2020c3d90082 0xeec07582910146)) (q (w 0x30c41982ad0147 0x38402085fd0396 0x14cc2ad872b0e86 0x15c42b3856909f2) (w 0x1061ec811914da 0xa406080e70bb5 0x17fc2c780c313b2 0xe4402080970e22)))) (q (q (q (w 0x26a014c3d90232 0x17fc060c5630a66 0x16402087110506 0x3d4022859f0052) (w 0xa603680950086 0x167c1998a5d0669 0x19ac38c8393008a 0x10c07a80290e2a)) (q (w 0xd2014c06d012a 0x167c19985f70eae 0x1b6437f8735008a 0x1b401486fb0df2) (w 0x254107818b012a 0x4e0bb80128053 0x34a014c0950052 0x299431c86310c46))) (q (q (w 0x42a01ac003179a 0x46421340418232 0x10e419a40438052 0x1914022859f0666) (w 0x83c08c86990d26 0x1a3c3498a690086 0x10e08c802900da 0x96c5b688811241)) (q (w 0x11840098041050e 0xc31483130e62 0xa601480430232 0x10e51e84ad1721) (w 0xaec24084b70b25 0x156c3a18a09098e 0x25442b38569055a 0x1724021876d0316))))) (q (q (q (q (w 0xcb2021c6b10bda 0x92c10481710106 0x22342a683a880db 0x135402140958106) (w 0xa6c01480a902a6 0x30c24288148087 0x167a054c5f3049a 0x18e4514804500a6)) (q (w 0x46431d8a650c7e 0x25402c40d38006 0xff42b587fb05be 0xcc408d8846812b) (w 0xd9c06188530e06 0x156c1b3809501d7 0x17fa04ac3fd0ace 0x159c2ad809501d6))) (q (q (w 0x83c014815307fa 0x34c0228a5d0b3e 0x225c02c40958086 0x241c21a80c30662) (w 0x177c1a185bd1166 0x163a075c38d073a 0x19fc07580971622 0x167c04a838d0eba)) (q (w 0x34c0a9820f008a 0x10c11480430052 0xc01a863e812b 0xcd201ac043012a) (w 0x28c40a40d38666 0x17f438a82ad0186 0x14407080d30396 0x14cc2ad872b0e86)))) (q (q (q (w 0x15c42b3856909f2 0x1142cf8a5d07fa 0x54c3e7811900a3 0x10c04a8029006a) (w 0xd6021820f0316 0x167c15787a305b5 0x8204ac375008a 0x1142cf8a5d0666)) (q (w 0x17dc08c80951742 0x18d440b86ff02a6 0x1bec39a86f90006 0xa401a818b041e) (w 0x135400940358086 0x2560bb80ca8087 0x2c45218315115d 0xd4051c0950496))) (q (q (w 0x135415e40b18052 0x2545b68a430932 0x2c4107831316fe 0x11343544095806a) (w 0xa401a80950146 0x26c21a85fe806b 0x26e21a8282812b 0x672051c23300b1)) (q (w 0x7cc0d140b183e6 0x3ae0e2805881c3 0x16207ac1cf00b1 0x20402c40f7832e) (w 0x3fe0cd80588103 0x22203ec07d00b1 0x7cc042408983e6 0x41e1018058810b)))))) (q (q (q (q (q (w 0x91a084c23100b1 0x1dc02c410d83e6 0x1c6038805880ef 0x162041c08300b1) (w 0x7cc493410f83fe 0x4563e980588223 0x16208bc99700b1 0x23cc02c411b92fa)) (q (w 0x5861e780588293 0x1620bbca0f00b1 0x162402c41798faa 0x62655e805882fb) (w 0x1620cbcab500b1 0x7cc5b8419b9546 0x6860f98286833b 0x1620b8c1f302e1))) (q (q (w 0x7cc06541a38aea 0x67e0f9819e8197 0x16208ec11d00b1 0x221c02c41b1838e) (w 0x7164998058836b 0x1620e3cb0300b1 0x42c02c41cb92be 0x63e0c780588217)) (q (w 0x1620e7c81b00b1 0xe3c02c41838306 0x79e127805883af 0x1620ffc96f00b1) (w 0x105402c420385ba 0x8c656e8058842b 0x952119c42900b1 0xeb402c423583e6)))) (q (q (q (w 0x90626880588477 0x1620eac1d500b1 0x9c02c406780ce 0x6660cc8058804f) (w 0x1620e1c1c300b1 0x2e402c42478722 0x5b60b680588173 0x16209dc13b00b1)) (q (w 0xac02c41d183a2 0x93613880588057 0x162127c28b00b1 0x7cc0dc40418082) (w 0x7ce11b80588373 0x162073c0e700b1 0x4fc49b40598422 0x8de1cd80348423))) (q (q (w 0x15a03cc0791525 0x15e11b80350252 0x296c0c8830102c1 0x71c07381b50146) (w 0xd4015812906b6 0x2ec488402b846e 0x39e07d81210147 0x2ecc03580a30249)) (q (w 0x2e7c199839301ce 0x4a44cf8211173a 0x28e5028ba680d7 0x46452e806b055d) (w 0x8dc01a8211027e 0xac02b803506b6 0x17f40a1861a8057 0xae01a802b0df2))))) (q (q (q (q (w 0x4fc08c82090025 0x4e0c5802b006a 0xd426a80a30535 0xd42009c013041e) (w 0x291434f8435084e 0x5c434d897110be 0x54c2e386930126 0x10411c80290bd6)) (q (w 0x4c08c80030c52 0x86c055882c8057 0x13d402a896d06c6 0xe541f283fd0ae2) (w 0x10c34d40358472 0x1042f58689006a 0x54c2e3802b0d1e 0xc31482390052))) (q (q (w 0xe08c80130d26 0x464001818b0d3d 0x189c4aa40038026 0x5c5a985ad0f1e) (w 0x18b431a8289008a 0x2adc31c84350006 0xc00c863f0c76 0xc00c8ab68027)) (q (w 0xae5e9862c8053 0xd60228955002d 0x112c29e878f0c6a 0xa2400980290056) (w 0xc00c863f0c5a 0x6041068ad48027 0x4c144806c8057 0x10e0018b608083)))) (q (q (q (w 0x1ac43528bd50279 0x135400186a90d5e 0x2ea202ac9510082 0x14dc2e487db003e) (w 0x1ad4352844b03e6 0x4fc3c183630d52 0xa2412581a10412 0x135402a80410086)) (q (w 0x11402980168083 0x10416885c900a7 0xa2411086a10d52 0x1abc35a84350006) (w 0x294202ac00317aa 0x8843508651008a 0x15e35a80030512 0x8c202ac0550d61))) (q (q (w 0xf64522406b8006 0x11402986bb0b96 0x17ba029c4350006 0x61c02982110e72) (w 0x1af4361843500d6 0xa2400186c10d8e 0x4a029c0130082 0x1e3c01a406b849e)) (q (w 0xaa414487690a7a 0x163c03f82da806b 0x10401a8097007a 0xd603580530026) (w 0x8643d081db09e1 0xd437d89af0e6a 0x1ac02982a90512 0x161429f830a806b))))))) (q (q (q (q (q (q (w 0xffc30b841d05e2 0x26bc39a821902e2 0xd448586f90df6 0x15414482a900d6) (w 0xae43eb403580a6 0x188421082f10662 0xb3c0b8858507fe 0x2b4c48587190432)) (q (w 0xd437f871500d6 0xd6144805500a6 0x1b0c35c8aa90bdd 0x14e00186c10d7a) (w 0x156357827d06c1 0x14cc3bb802b0621 0x248c2d782cd0a7e 0x11400b83d916a6))) (q (q (w 0x4aa015c2a90512 0x9343e780fb040e 0xac025807102ee 0x1ae154843505a2) (w 0xe4c144804100a1 0x15403580350dbe 0x4c01a804100a6 0x17dc52e802080ab)) (q (w 0x11437383330dce 0x15437c86d90e6a 0x10401a80530552 0x14fc203861c8043) (w 0x11400b809b0ac6 0x1c442c7807d0056 0x8435886fb012e 0xd402080530552)))) (q (q (q (w 0x860098289048e 0x8601080030281 0x1bfc372839300a1 0xa2402080350e32) (w 0x1b1c37f890b0042 0x34a010c0030042 0x11435d802b87b2 0x1b0435e82810d72)) (q (w 0x254a028c0030c9a 0x61c02b858b05a6 0x1da429b874b0432 0xe4c022829680a7) (w 0x14f43c780530dbe 0x8401a80410ed2 0x2543d5828280ab 0x5c199875b0e22))) (q (q (w 0x1c441548349008a 0x154370828917b6 0xd402080510552 0x14c37d40558042) (w 0x14415480550df2 0x14601080350082 0xd942bc80050a8d 0x160c49785330aa6)) (q (w 0x1fac01c80610b0a 0x10d40c389cb09de 0x1b0c14086b911f6 0x1a8432686c10d7a) (w 0xb343bb40058006 0x84448580048073 0xd40108051027e 0xf5c1ee815080a7))))) (q (q (q (q (w 0x324068805b125e 0x225c3998a7d0eb6 0x1b6439a82190666 0x1bd437c86fb135e) (w 0x1415480530cb6 0xa24028813f0422 0x28d2002c021006a 0x1b9435a82cf0ae2)) (q (w 0x1b1c38c82190e2a 0x1b1c37f890b0006 0xc01a8021000a 0x86020804d000b) (w 0xe341ca8b65009d 0x1ae447d83d9066a 0xc32686c10d7a 0xf6419783e6806b))) (q (q (w 0x1be406c86d8809f 0x14f42ad878f009e 0xd4154844b0a6e 0x11400b84610042) (w 0xd61448041000a 0x118401a82050295 0x34a01ac003000a 0x8142ef839514ae)) (q (w 0x1c54485804d0dca 0xd436386ff0cd6 0xa240018045002e 0xd600284610082) (w 0x5c58683450b05 0x1af402686b9003a 0xa2400186c10d8e 0xd406583ff0082)))) (q (q (q (w 0x1040224051800a 0x1be458686d880a7 0x840298017009e 0x14dc29e872b0f1e) (w 0x1184144844b0552 0x1401a80cb07fe 0x1614586405380a2 0x1141068017059e)) (q (w 0x1c5402686e50856 0xa2402880530d6a 0xd406583ff0082 0xd7c0174051800a) (w 0x5cc20880b11562 0x1024121811f0f02 0x172c05d80690856 0x154c2b08a330076))) (q (q (w 0x13435c8b0d0b06 0xc36086c70d7a 0x118402080130512 0x1401a80cb07fe) (w 0x4e02882110252 0x14fc29980390615 0x2c342158585041a 0x1aa437c89af0db2)) (q (w 0xa2415480211216 0x1401a80cb07fe 0x7c400980510422 0x872002c00300a2) (w 0x14fc392401391f6 0x5a010c4350ed2 0x62c0024035808a 0x22140258074800b)))))) (q (q (q (q (q (w 0x2424076803985b6 0xd54127862a8077 0x10600284d50006 0x2e9c00b80bb0655) (w 0x82c25b81b114ba 0x8341128749038a 0x1a9431581df0622 0x1ad435082210d62)) (q (w 0x135400183550d52 0x10614480050082 0x2f52028c4b70009 0x135402080538006) (w 0x5c3c8804e8083 0x118422584b700ab 0x1ad435082210512 0xc00282890d52))) (q (q (w 0xc0a084d50082 0x15e061822e8083 0x2e9c25b801714a2 0x88435887690a72) (w 0x10414486b50d42 0x110426a8003000a 0x14402a40418086 0x88435484610896)) (q (w 0x135400182890d6a 0x135402980430082 0x10410780048083 0x10425580048083) (w 0x10607d8178800b 0x42a021c45d0695 0x146014800506fa 0x6400281390c51)))) (q (q (q (w 0x14e02880198006 0x1402981390215 0x14213405180a2 0x1460c5805080a7) (w 0xf40be8041022d 0x87c31440418106 0x167c21f85ea80ab 0x1a6421a8053008a)) (q (w 0x1a2c11c869b0d3e 0xdf40288003000a 0x1be452e83ee80b7 0x109c02640618df6) (w 0x16e1be805b000a 0x16c02880530371 0x212028c18b06fa 0xd9c182854d0672))) (q (q (w 0x12bc02a405b807a 0x14001802900ab 0x1400180550032 0x7dc25c86ae8033) (w 0x254426a82bf0fea 0x14c25d859f00a2 0xa614d818b0cd2 0x4e400c80050215)) (q (w 0xa402240558052 0x1b0401586c680d7 0xc32686b90502 0x10d4335402b80a2) (w 0xe4c52e80d304ee 0x1fec0f08ae680db 0x15c42b5857d0a7e 0x1b438a829707b2))))) (q (q (q (q (w 0xa40158a790726 0x1ac2cf805100aa 0xae014820f0316 0xa400281390d35) (w 0x4e4349402b8056 0xa601480050056 0xae0148003025d 0xac00281390471)) (q (w 0xa6c09c402b8052 0xac0948aa501c6 0xae00280290472 0xac01480030295) (w 0x1401482390972 0x223c0b240298316 0x3dc181811d175a 0x640388ad500a6))) (q (q (w 0x49a015c029064a 0xa940878bad07e2 0x11843c1885103a2 0x66014801900a2) (w 0x62023c0470cb9 0x6601580530496 0x6412580cb0051 0x6425c80528033)) (q (w 0x10ac10689388033 0x1a4c01480450f7e 0xc345860b05e2 0xe00c80050d12) (w 0x62c00180190271 0xa002c2cb0007 0x15b435c40199132 0x1b1c35e8bc7172e)))) (q (q (q (w 0x11741b380190d86 0x3d412581cf08b6 0x11400740298006 0xa044dd402b8006) (w 0x83420e88470e56 0x2640bf8181005a 0x150421a8c1317d6 0x1b1c35e86c100d2)) (q (w 0x3d4015850b0d86 0xa601480050006 0x172c10681ef0cd9 0x6640cd8107137a) (w 0x1af4360843501c6 0xa408c818f0d8e 0x6ea014c00301ea 0xd64235849d0936))) (q (q (w 0x14ec3a187fb0ce2 0x1b641f484350a72 0x1b8437286530db6 0x92c0e7845d16ae) (w 0x7c4e2402d8006 0x164419987db002e 0x14621a88e311fa 0x5c106801f0e81)) (q (w 0xc7407280ed032e 0x1a6c019863b142a 0xce001830701ea 0xdec338849b035d) (w 0x13f43ed87430352 0x5c29b8539003e 0x185c28280e507d2 0x1a4c31a86f50cb6))))))))) (q (q (q (q (q (q (q (q (w 0xc1838bc700a2 0x1bcc283833e80a3 0x85c237801f0b36 0x65c1f98393041a) (w 0x1a7c033863f0dfe 0xd9c019802d00a2 0x73c22e845b06c6 0xc1c07a824b178e)) (q (w 0xfa2016c0030052 0x1be4028c2a903be 0xb434c87150dbe 0x116c1b38bc70066) (w 0xa418380f50496 0x2040b4402d8006 0xd9c02c8265044e 0xce00180f50482))) (q (q (w 0x18c407280450dad 0xcc18389df0d1e 0xccc01a40338006 0x39437740358ef2) (w 0x1a6c022863b142a 0x2372029c003060e 0x11400b83d90666 0xe4c22e811506c6)) (q (w 0x5a01ac003006a 0x18d4282804501ca 0x15600183070d26 0x5c199807b067d) (w 0x9c60980450302 0x3d401a869f0c7e 0x1c5201ac00300a6 0x15401a869900a2)))) (q (q (q (w 0x15040bf803300a6 0xa4183850b178e 0xa60028003005a 0xb6001809d031d) (w 0x1be436f839309ed 0xd9c025820d005a 0x11743c6810706c6 0x92c0e7813b08b6)) (q (w 0xc014818f01ea 0xc72014c0290272 0x25fa016c00307e2 0x116c001802d09ba) (w 0xc07a824b039e 0xa425780290452 0xb612e80028053 0xa019c1550005))) (q (q (w 0xbf4001403585ee 0x14e0e4800280a3 0xa02ac1d30005 0x414001405981ea) (w 0x1ae081800280cf 0xa036c1010005 0x3e4001407181fa 0x1ee170800280eb)) (q (w 0xa040c2e50005 0xb8c001408385ce 0x2561748002810b 0xa04cc0050381) (w 0x914001409b85f6 0x2ae13180028147 0xa061c2ff0005 0x99400140c984be))))) (q (q (q (q (w 0x3464ad80028197 0xa069ca3b0005 0x290400140d984ce 0x39e405800281cb) (w 0xa07ac3eb0005 0x2a5c00140f79136 0x3ee4f8800281f3 0xa07ecac70005)) (q (w 0x62400141019572 0x4163f280028207 0xa085c1970005 0x2d14001410f833e) (w 0x45e5c58002822b 0xa08ec3170005 0x72c001411f850a 0x21e0438002824b))) (q (q (w 0xa094c1470005 0xa74001412b831e 0x4f60e78002825f 0xa0a1c1830005) (w 0x244c00141478532 0x5464e380028297 0xa0aac1ff0005 0x85400141618406)) (q (w 0x5ce18e800282e3 0xa0bbc2270005 0x1405041798cf2 0x28647a8002800b) (w 0xa0bec3770005 0x8ec001417f8cb2 0x3e00780028303 0xa0c1c1d50005)))) (q (q (q (w 0x9c0014189922a 0x62e43e8002804f 0xa0c7c2c10005 0x5b400141978386) (w 0x29e053800282db 0xa01fc03f0005 0x4ec001415f82be 0x6665df80028277)) (q (w 0x50a001c00b0005 0x2142005c0290496 0x2424316414382a2 0x14fc283830f0d16) (w 0x584084814282a3 0x45a084c07b012a 0x6045bd80f703ba 0xe5c08381490322))) (q (q (w 0x42401980a30466 0x16401481970016 0x5c4125813a8017 0xce02c8087023a) (w 0xca407a814300f5 0x1640d180330216 0x2e00580290067 0x40a014c0470b61)) (q (w 0x822008c0110186 0xa023c00b02da 0x28e123818100fa 0x11e023800b00da) (w 0x602061c005094d 0x38c37c809d0192 0x1b402080330256 0xce023800b02aa)))))) (q (q (q (q (q (w 0x21c03e80770331 0x137409e40418006 0x1b405181250496 0x2eb4093400b8016) (w 0xcc257800a808f 0xbe404881ec8017 0x4e00986c68067 0x95a03bc2eb0101)) (q (w 0x3a438c405f80be 0x27f203ec69b0d86 0x4408d804904ea 0x5cc0c480030016) (w 0xe5a001c08700b2 0x83a008c17d0312 0xc32001c00b0006 0x4404a40498f4e))) (q (q (w 0x19c0b481768023 0x79c001836700d6 0x193a043c0590016 0x57c1758017025a) (w 0x15940b3807b096e 0x2c2d883270c8e 0xc033806b00b2 0x18d409686bc80f7)) (q (w 0x15c43e783e70d26 0x12dc175801702a2 0x3b40af84e7023e 0x60c001810b041a) (w 0x3fc60980270096 0x21c03d800b00b2 0x11840948a9a804f 0xc085832910a2)))) (q (q (q (w 0x2c02c802703ae 0x2f1c0af800a8007 0x12e4005820f0006 0xe00584ab0016) (w 0x1640b6817d014d 0x2c107800b0006 0x3ac05c816e804f 0xc03a80710016)) (q (w 0xc0b680a70082 0x2c107800b004e 0x9ec22880fa8007 0x7b4256809b0017) (w 0x9e068817f001e 0x82400e801f1355 0x6fc1758bc70006 0x5c00f81fc8083))) (q (q (w 0x285429b80490e96 0x1a6c5ed807d0d86 0xbac5e380410c76 0x7b2020c1bf0006) (w 0x9c02080850016 0x18b4397868a8017 0x10600b89cd11f6 0xb240fc858b02ad)) (q (w 0x29fc46440498432 0x1a2c4e6818700b3 0x1c6001862d0d82 0x20c03183af0611) (w 0x1da417589df0552 0x1243a5853715ce 0x37a03ac24b1342 0x6cc48088230b36))))) (q (q (q (q (w 0x1a6434f868f14d6 0x268403a86450d2a 0x5ea03ac2190496 0x18a431f8857030e) (w 0x1c410c80750c72 0x2c00180271342 0x14dc03e40718496 0x7f4040874b05d6)) (q (w 0x26840388bdb1542 0x92c0058003004e 0x61c5ef85ee80e3 0xdcc03ac0030d16) (w 0x268431686c10d72 0x1ee125800b004e 0x17d415488ab0f41 0x47a03ec0030432))) (q (q (w 0x1f456987d705d6 0x17ca041c0030432 0x7d40318087983a 0x92c00589a10106) (w 0x20e001807b00e2 0x2462388a690d25 0x29ac00d84350b36 0x20c34a86990d3e)) (q (w 0x574125800b1342 0xc03d821900e2 0x215c0c3802080e3 0x1c431c86290c7e) (w 0x86001802700f6 0x1b0c038c1350dc1 0x8431d869b17b6 0x9c001824b1342)))) (q (q (q (w 0x2e0138bc70016 0xc16d804b00b1 0x844e680588043 0x1b040c3862d037e) (w 0x8600180270d16 0xa5424584ad0081 0x2a2c59885010f36 0x61c01089a10d72)) (q (w 0xc31686c10d16 0x8600580270496 0x12b400b806511dd 0x162c60e851f09e6) (w 0x1660018219030e 0x12c032c5f50bf9 0x3c402f407b85b6 0x1dec15082f501de))) (q (q (w 0x240430d84f31046 0x12436f851f00c6 0x16432f870100f6 0x6fc02983fb034a) (w 0xc01082190016 0xc03b87d680b3 0xc10c8c1d13f2 0x61c031806480bf)) (q (w 0x1644d0805f158a 0xc01082190496 0xb6c025817880b3 0x4da02fc00304ea) (w 0x12b40b58017019a 0x9cc07880a505ea 0x208c3bd83e10c16 0x17c3478a6b1202))))))) (q (q (q (q (q (q (w 0x6fc0298921034a 0xc01082190016 0x17e02c86950c8a 0x155442c83810d25) (w 0x26843478a6b0366 0x191434a869900be 0x864005824b00b2 0x178a02cc0030042)) (q (w 0x1d2c29b805f925a 0x8410c81bf0b16 0xc02c86290c72 0x1ee51f87a080ef) (w 0x20ea041c6290006 0x254c29b84890e56 0x28fc04ac1870ed2 0x27600f80170e3a))) (q (q (w 0x61c03b89a10106 0x8402c86390c52 0xe22010c0030496 0x2c0388367095a) (w 0x1b0c5ed869b0c76 0x840018097004e 0x944150828e8017 0x9c5e3800a8043)) (q (w 0x344201842a8017 0x8240b1801c804f 0x118421581bf04f6 0x166125800310a2) (w 0x1de02c801f0411 0x2f2c1c6820d15a1 0x6fc1fd844306c6 0x11841cf8783060a)))) (q (q (q (w 0x20e0f5800310a2 0x1dc0418063073d 0x20e1258003004e 0x20c013852100ed) (w 0x1de125800b03d6 0x2c03b8027178d 0x11744d484d28017 0x37c34f80e5094a)) (q (w 0x9e14f86950c8a 0xc6203bc0c5047d 0x40201ac03501ce 0x20e0288a4304fe) (w 0x19609980650d81 0xc405d808d005d 0x5941f0819d0676 0x6fc02a8319060a))) (q (q (w 0x344073802d085a 0x144001800f02fe 0xbc03e86c0805f 0x5d405880650e2a) (w 0x1b7a018c7110006 0xc025806305b6 0x194041803080cb 0xd436040318c72)) (q (w 0x83421587110432 0x180a018c0030062 0x17bc18882a9095a 0x2fc0678537002e) (w 0x7ec3f8802f0e96 0x1ae2032c003030e 0xb6c00786e1010e 0x194025801f00c6))))) (q (q (q (q (w 0xc0c381750162 0x28dc22e80fc80cb 0x4cc0bf863f04fe 0x17c31640878c76) (w 0x1d2c29b8591010e 0x18ec001818703f6 0x11745a1863480bf 0x18b404a8a0701ca)) (q (w 0x5c00786310e3a 0x17c025801f05b6 0xc04180650c76 0x5a02fc00b0062) (w 0xe420788b30802 0xe45e286b88073 0x1d2032c0030d7a 0x19436140759112))) (q (q (w 0xc10680350b46 0x1bec01c807080cb 0x19410c8003030e 0x83401a85a30062) (w 0x834005842b0006 0x10ac3d4403180be 0x17c1068031006a 0xba018c00b0006)) (q (w 0x612017c00f003e 0x182c05280f105ea 0x6fc3bd882307c2 0x1a4a01cc6951342) (w 0x17e072845d120a 0x17c34f84350121 0x1e8202fc69b0d1e 0x17c01c87d7004e)))) (q (q (q (w 0x1a5413682490b36 0xb6c53540278d36 0x1a2a01cc0030096 0x514001802f004e) (w 0x86401a868a805f 0x1a6c01c802f041a 0xc434c86290106 0x2c0ba80b10496)) (q (w 0x592005c14f0006 0x1ac1b389a11006 0x8c1ab402f9086 0x594007802f0682) (w 0xc6033806b1342 0x1dec2d1806f05b1 0x6fc1b3878301da 0x19c03589a102ca))) (q (q (w 0x10c401884250006 0x1cdc41940358496 0x20642fe80bd0906 0x14043a183c10c36) (w 0x3c256801f0226 0x6fc01981048073 0xce0fd81fd041a 0x147401981870071)) (q (w 0x3c00f81130a06 0xe603580ed0006 0xa8417a804308ad 0x2b9c10c81bf00fa) (w 0x1b0430d80490ed2 0x14743fd80030e22 0x10e27e85370a06 0x1041e4821915c1)))))) (q (q (q (q (q (w 0x61c1dc81fb0916 0xd400180b50086 0x33c12587e70072 0x140c28e85010aba) (w 0x2c07680171212 0x8403b80368083 0x194c57382190446 0x2a844e68ac50db6)) (q (w 0x14dc020806300ba 0x140c27e879b0a3a 0xc00b89090a02 0x1f9c01c803501da) (w 0x1b0a010c24b0016 0x1d201bc003026a 0x12b43de80370432 0x8ac021818703f6))) (q (q (w 0x7c08985030a3a 0xd407680030042 0x92c00587e70072 0xe3455982608043) (w 0xd9c0178b110ece 0x18ec033806b0aca 0x8345428470805f 0x10d4392829f01a6)) (q (w 0xd4256863e806b 0x13d42c8802f0c62 0x1f9c019863b0e96 0x92c007801f00d6) (w 0x8431c81870016 0x1d94237402f8006 0x6fc1c6845d0b16 0xd9c4d08b1108aa)))) (q (q (q (w 0x18b40c3807a8067 0x864019809d0006 0x19c3f385650c76 0x18e4017862d00d6) (w 0x2c12580030042 0xbe12587e68043 0x660078019013d 0x17ac3498b250d3d)) (q (w 0x834069829f078e 0x640df805303f2 0x1a3c08985030a3a 0x3b40078031003e) (w 0x1ac3238003028a 0x7b40bc401980ce 0x1a640a2824b004e 0x9e001869b0432))) (q (q (w 0x29ac45b840f1499 0x6434580270096 0x18a4017869b00d6 0x92c00180210d32) (w 0x56c326400b8016 0x13c31a401982ba 0x1e3c23084b70c66 0x7a4608844b0a7a)) (q (w 0x1484503815f0c5a 0x86005815f03d2 0x178c4f985b515e5 0x18ec31f84b70c66) (w 0x2c0af862d0042 0x8600584ab0006 0x1fb2013cafd00b5 0x4a408f402f888a))))) (q (q (q (q (w 0x7e43c281bf05d6 0x140c28e842b041a 0x12dc00b80cf11de 0x1162018c4610006) (w 0xc12019c36d00aa 0xd8c1bd838d10f2 0x8340fc81bf08b2 0x140c28e87950856)) (q (w 0x1ae425b801711de 0x2c0af80030062 0x2b02018c4610042 0x1ba45f180511682) (w 0xc0188063136a 0x11840f480210016 0xd625b800a8063 0x131c26283dd0355))) (q (q (w 0x1da424182510e32 0x1d0c06789c30fda 0x23bc27e85370a02 0x7640d686fe806f) (w 0xaa410c8ae707c2 0x14dc01b8b57142a 0x33c47780b509fa 0x57c20b8035002e)) (q (w 0xc01880210016 0x270c2da85ee8073 0x1b1c01a80171112 0x84005815f0072) (w 0x33c161822e8073 0x7c18880170a72 0x27343de86e513be 0x2c0af803900c6)))) (q (q (q (w 0xc600180310042 0xc401cc4ab0015 0x33c0e686bc8063 0x12c013404182be) (w 0x57c02086c6804f 0x5c01c80310016 0xda020c021006a 0x10401c84171056)) (q (w 0x23bc281851d0032 0x57c01a80170042 0xc01380030016 0xc404980310016) (w 0x63400080988033 0x76427285150a2e 0x1e141f081a70562 0x1ab4000caef0fda))) (q (q (w 0x105c34d8219096e 0x57c34586950c8a 0x86001868f0d3e 0x105c00184450001) (w 0x29ac01084b70d5a 0x191431480030d1e 0x2c0af868b0d2a 0x600c80390d3e)) (q (w 0x86400d857104f1 0x1a5432286290006 0xe434f815f0d16 0x6400584b7002e) (w 0x6c049869a8037 0x401380190002 0x12e4000c00b0006 0x6625d80008017)))))))) (q (q (q (q (q (q (w 0x19c01984dd0101 0x29e436c401b80aa 0x9e25780008043 0x1af435d83d903ed) (w 0x1b0436186b90d8e 0xce03086fe8063 0x18c0198201042d 0x8400180a10156)) (q (w 0x8608c80310006 0xc32019c5710261 0x6ca01ac2b105e6 0x3c409b80350426) (w 0x141c5988113018e 0x2b400a80330a7e 0x1b8438c86ef0c3a 0x8438286631542))) (q (q (w 0x464001801b0062 0x9c00c800b0002 0x18cc21f85e2802b 0x12bc31f84bb086a) (w 0x18b431d800b0c72 0x5400180010232 0x2b6c3cc81f8802b 0x6fc21586bb041a)) (q (w 0x1e0c42884bb06c6 0x92c08c86b90006 0x4644e681190d82 0x2c00180150002) (w 0x6dc07a80848033 0x2b44411838d05d6 0x10ac1b181bf041a 0xc3c188510fce)))) (q (q (q (w 0x92c031802183d6 0x3d408040318006 0x1eea01acac10067 0x5d4121827b136a) (w 0x10ac0df820d006a 0xc442887e708c2 0x9c00a800103d6 0x64001800b0496)) (q (w 0x90c0198a388033 0x1f9c010842b136a 0x18c400081190c5a 0x92c0f580030032) (w 0x1af2005c0150016 0x2a00ac1191816 0x2f1c000c00106fa 0x6000813f001e))) (q (q (w 0x5a005c16502e5 0x22200cc4af095a 0x56409181210046 0xa041ed88ce8043) (w 0x1af447d85ef182a 0x2f5c56240238782 0xc3c28c853d135e 0x62c17581bf004f)) (q (w 0xc10c899101f2 0x62c52980848063 0x26bc5a38ac48067 0x6f43eb829f006b) (w 0x47c00882eb088e 0x13340de40118432 0x11441fd84df088e 0x52c00880530222))))) (q (q (q (q (w 0x8640198147075e 0x22c0468033005a 0xc409381210096 0x25c18280230432) (w 0x6400180e10016 0x4600081470956 0x253a013c219004d 0x17fc34d88d3054e)) (q (w 0x21417580270df6 0x6fc22880e503da 0x240b983890046 0x641e080030022) (w 0x46000806d0956 0x6600180210001 0x400181470041 0x12bc000806d0022))) (q (q (w 0x2c06b81268023 0x40a380030112 0x2dc02580328047 0x40a3800a804f) (w 0xd9c42d818e805b 0x40168031815e 0xde255824b0022 0xe653180b31109)) (q (w 0x1b40088001006e 0x504008837d0002 0xdcc01a87a08023 0x12dc4c7804b003a) (w 0x1d3a01ac0010006 0x159c60a8373090a 0xa0436383e707b2 0xde00886bd0d16)))) (q (q (q (w 0x1b9434787430151 0x2d742be85370a72 0x10610c8a5706e6 0x1bfc34980570bed) (w 0x295c5ae80410a72 0x25c00880370432 0xd400b40378006 0x440168097006e)) (q (w 0x29741b9814c806b 0x49c05d80dd002e 0x1a2c14086c7007e 0xde00486c30d7a) (w 0x406e83230325 0x1060208036807f 0x49c05d8a57045d 0x14e43a581f90096))) (q (q (w 0x141434987690a6e 0xfc00b80410dfe 0x4401b80030432 0xd40048173037e) (w 0xfc01a40378002 0xb1c19585fe806b 0xd400b88ff0e32 0x4401b86fb142a)) (q (w 0x7600e8002806b 0x15c40c585a316ed 0x255405b804b00e6 0x4001888505b6) (w 0x5c01a803d0016 0x1af400886c7003a 0x221401382da803b 0x25c10c80010006)))))) (q (q (q (q (w 0x74001803d0016 0x401a8039006a 0x52005c00100da 0x4600580110972) (w 0x7c00d81990065 0x11a00ac0010006 0x664019818b0096 0x4001801501e6)) (q (w 0x25c00d858e802b 0x2c00180150432 0xc840c940118022 0x2c000801101b6) (w 0x4625c80288017 0x504000806d0015 0x404121840c8017 0x44c8818b03c6))) (q (q (w 0x1f7c0904015801a 0x640008015024e 0x1032006c00b001a 0x214420480e5036e) (w 0xb200ac1e308c2 0x54010400d801a 0x2c003885f0006 0x432003c001001a)) (q (w 0x12dc215805902ea 0x4093804b0006 0x5cc02980dd0646 0xcf200ac0010012) (w 0x43423983a7032a 0x10ac10482ed046a 0x114c029800b0006 0x240b9838908a2)))) (w 0x1c005800d002a 0x6c4bb000f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1294451),(1,46),(2,103669853657478479409840153),(3,7600923349562684235808),(5,16107700339),(6,7933027798781797490720),(7,1753281),(8,1116993322700849286),(9,6937198172229487595758117332713527),(11,14362787926),(17,64987363682584490717266035),(18,710640149700285549333606301718),(21,1581170),(22,819739804375761011),(23,72840178960730163417104398),(24,124258706776211),(28,113810125045895),(29,86445833491389498047856671),(34,1761394),(38,132506587881586),(52,105562713768000),(54,1302683),(60,1035945575932223627),(77,1581245),(87,13892771987),(96,103669853607938883508887577),(97,36574212292842992492085273),(101,13557194866),(108,6936809037711749038195),(121,117658415620211),(126,16376496321),(135,57128497300358411217584175),(138,846777345595490438),(140,1581239),(151,16442933362),(156,1499250),(160,1572897),(175,1892545),(191,12953469082),(197,11946770591),(201,864778549965537424),(204,100617327558790),(206,1080963428250681391),(219,16174940329),(230,62566375714019892261019670),(246,819754100241612915),(263,1892466),(276,2039922),(278,31133418915283602346598425),(286,105559626358817),(293,15436898419),(308,11437526309087280939033),(343,74962256289190365713063983),(365,1695886),(397,1103481976277581939),(400,716157013214765191),(401,968361341395017863),(422,26296202859673312393682958),(441,136352328237113),(446,1695927),(509,98967590625448),(516,16174948497),(533,1974448),(575,113809252499590),(702,279803768576604373966018437152),(816,596758433233301074223644999712),(830,824246703410593939),(910,8486430102296889712670),(925,12987624852554332774432),(948,11806425149669892284448),(967,3514721),(978,3383607),(996,3579064702805016444960),(1004,118208238706835),(1065,12618009843414642122777),(1190,176478126538784),(1239,1035927976296177703),(1273,117659959279639),(1294,614090803521155615087491743776),(1313,16376537276),(1326,16644751449),(1340,5030631862445306370962464950312992),(1360,8855364983772758269967),(1392,8855473096552094556231),(1400,2398328957001978265617),(1403,968387730009702535),(1454,11807033199941621514272),(1507,12886196257),(1517,8855473083357954695207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x5641fd808f036d 0x62c08781e5024e 0x66408a867d01aa 0x4625780030022) (w 0x36c19081930001 0x400680f30022 0x64a003c0070016 0xb416d80af00e6)) (q (w 0x401c80070002 0x1b4003837d000e 0x1f62003c1410002 0xb4000802302a6) (w 0x2e003800f0232 0x36418c819d03d9 0xc8c08c809b02fe 0x400580030012))) (q (q (w 0xc6c07e400d800e 0x3408c846102fe 0x3c0058009000e 0x26000806d000e) (w 0xb40af824b0061 0x2457b80070232 0x3c000806d0002 0x1e1148001800e)) (q (w 0x112004c0010271 0x4107400b8002 0x1a6c5ed834c801b 0x29e42be863b1542) (w 0x2f1c1b98a1d055e 0x2c00b8a5d041e 0x3e00380010006 0x1ae42f7822d0d81)))) (q (q (q (w 0xba008c62d0d7a 0x14429401580c6 0x18d4314871d0c7e 0x102433040058bc6) (w 0x2bc400a85cf0dca 0x29740068011000a 0x1184005801713e6 0x40018bc7001e)) (q (w 0x409c800706e6 0x1b040608012800b 0x1c363820f0bde 0xc000800b002e) (w 0x1cea007c0090d16 0x463b4853d0f1e 0x17fc57080c30e31 0xabc00080110d36))) (q (q (w 0x83c157823d0006 0x1c1b9800b002e 0x46001800f0002 0x1a4c37f89af04d1) (w 0x14dc3e487a50bee 0x8345218b5d05d6 0xc215812f0282 0x297400b800f0002)) (q (w 0x44003800b001a 0x16004800500da 0xf6c03480250075 0x18b42f7868b0d7a) (w 0x1409c89f3002e 0x73438c40098002 0xabc4a687690c76 0xdcc52e89f3002e))))) (q (q (w 0x4e40018009000e 0x2c002800d0002 0x4002800d009a 0x1fc23f4003978e) (w 0x41b382db0196 0x34001800b00f2 0x40154003800a 0x6)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h76 h95 h97 h109 h110 h117 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2539143 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1161,(R Z2513 u53 53),(R Z3937 u76 76)⟩,⟨Z345,(R u82 Z1325 82),(R u61 Z2918 61),Z4028⟩,⟨(R u109 Z660 109),(R u126 Z1539 126),Z3463,Z4141⟩,⟨Z917,Z1988,Z3789,Z917⟩⟩,⟨⟨(R u65 Z117 65),Z1199,(R (R Z2620 u55 55) u59 59),(R Z3959 u78 78)⟩,⟨(R u1 Z414 1),Z1395,(R u126 Z2992 126),Z4050⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z3543,(R (R Z773 u95 95) u111 111)⟩,⟨Z967,Z2044,Z3848,Z967⟩⟩,⟨⟨(R u65 Z233 65),Z1226,Z2690,Z3981⟩,⟨Z519,Z1433,Z3091,Z4073⟩,⟨Z789,Z1790,Z3620,Z789⟩,⟨(R Z1048 u53 53),Z2170,Z3897,(R Z1048 u53 53)⟩⟩,⟨⟨Z319,Z1271,(R u126 (R u117 Z2781 117) 126),Z4006⟩,⟨Z558,(R (R Z1495 u95 95) u125 125),Z3317,Z4110⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z3722,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1094 18),Z2235,(R (R Z3918 u76 76) u78 78),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),(R Z3943 u78 78)⟩,⟨Z349,Z1341,(R u61 Z2930 61),Z4034⟩,⟨(R Z694 u46 46),Z1617,Z3488,Z4147⟩,⟨Z936,(R (R Z2009 u111 111) u119 119),Z3800,Z936⟩⟩,⟨⟨(R u65 Z128 65),Z1211,(R u123 Z2629 123),Z3964⟩,⟨(R u1 Z423 1),Z1401,(R u127 (R u123 Z3045 123) 127),(R Z4056 u112 112)⟩,⟨Z777,(R u34 Z1723 34),Z3561,Z777⟩,⟨(R u18 Z981 18),(R (R Z2063 u102 102) u112 112),Z3860,(R u18 Z981 18)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1231,Z2696,Z3985⟩,⟨Z528,(R Z1445 u76 76),(R (R Z3096 u59 59) u64 64),Z4079⟩,⟨Z793,(R u34 Z1810 34),Z3668,Z793⟩,⟨(R u117 Z1058 117),(R (R Z2196 u47 47) u59 59),Z3902,(R u117 Z1058 117)⟩⟩,⟨⟨Z330,Z1285,Z2859,Z4012⟩,⟨(R Z563 u76 76),(R (R Z1499 u95 95) u125 125),Z3325,Z4116⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1893 109),Z3760,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1113 82),(R (R (R Z2271 u76 76) u106 106) u112 112),(R Z3922 u76 76),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1186,(R u98 (R u82 Z2583 82) 98),(R Z3947 u78 78)⟩,⟨Z396,(R (R Z1364 u31 31) u59 59),(R u123 Z2942 123),Z4039⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z3495,Z4154⟩,⟨Z949,Z2017,Z3826,Z949⟩⟩,⟨⟨Z174,Z1215,(R Z2643 u119 119),Z3969⟩,⟨(R u65 Z446 65),Z1407,(R u127 (R u123 Z3055 123) 127),Z4061⟩,⟨Z781,Z1746,Z3578,Z781⟩,⟨(R u82 Z998 82),(R Z2089 u45 45),Z3866,(R u82 Z998 82)⟩⟩,⟨⟨Z308,Z1239,(R u117 Z2736 117),Z3991⟩,⟨Z532,(R u61 Z1457 61),Z3112,Z4095⟩,⟨Z797,(R u98 Z1827 98),Z3684,Z797⟩,⟨(R u117 Z1065 117),(R u123 Z2216 123),Z3907,(R u117 Z1065 117)⟩⟩,⟨⟨Z334,(R u18 Z1297 18),(R (R Z2884 u55 55) u64 64),Z4018⟩,⟨Z620,Z1503,Z3335,Z4121⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z3764,(R u82 Z903 82)⟩,⟨Z1126,(R u110 (R u109 Z2311 109) 110),(R Z3926 u76 76),Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1191,Z2604,(R Z3954 u78 78)⟩,⟨Z402,Z1381,Z2965,Z4044⟩,⟨Z751,(R (R Z1654 u95 95) u128 128),Z3536,Z4163⟩,⟨Z961,Z2025,Z3831,Z961⟩⟩,⟨⟨(R u1 Z207 1),Z1222,Z2671,Z3975⟩,⟨(R (R (R (R Z507 u66 66) u76 76) u78 78) u106 106),Z1421,(R u127 (R u123 Z3062 123) 127),Z4067⟩,⟨Z785,Z1778,Z3616,Z785⟩,⟨(R u82 Z1011 82),(R (R Z2114 u97 97) u106 106),Z3875,(R u82 Z1011 82)⟩⟩,⟨⟨Z315,Z1260,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3996⟩,⟨Z554,Z1478,(R u126 (R u110 Z3220 110) 126),(R Z4105 u112 112)⟩,⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R u98 Z1837 98),Z3706,(R (R (R Z829 u76 76) u78 78) u112 112)⟩,⟨(R u18 Z1081 18),Z2229,Z3912,(R u18 Z1081 18)⟩⟩,⟨⟨Z341,(R u18 Z1306 18),(R (R Z2909 u119 119) u128 128),Z4023⟩,⟨Z656,Z1528,Z3439,(R Z4135 u112 112)⟩,⟨(R u82 Z910 82),(R (R Z1979 u47 47) u55 55),Z3773,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2458 u46 46) u47 47) u64 64),(R Z3932 u76 76),(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1177 u95 95) u119 119),(R u117 Z2525 117),(R Z3938 u76 76)⟩,⟨Z346,(R u82 Z1329 82),(R u61 Z2919 61),Z4030⟩,⟨(R u109 Z663 109),(R u126 Z1541 126),Z3464,Z4142⟩,⟨Z922,(R (R Z2005 u111 111) u119 119),Z3791,Z922⟩⟩,⟨⟨(R u65 Z125 65),Z1200,(R u123 Z2622 123),Z3961⟩,⟨(R u1 Z415 1),Z1398,(R u126 Z2998 126),Z4051⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z3553,(R (R Z774 u95 95) u111 111)⟩,⟨Z969,Z2047,Z3849,Z969⟩⟩,⟨⟨(R u65 Z237 65),Z1227,Z2691,Z3982⟩,⟨Z522,Z1438,(R (R Z3092 u59 59) u64 64),Z4075⟩,⟨Z790,Z1791,Z3632,Z790⟩,⟨Z1051,(R (R Z2191 u47 47) u59 59),Z3899,Z1051⟩⟩,⟨⟨Z320,Z1273,(R u117 Z2783 117),Z4009⟩,⟨(R Z560 u76 76),(R (R Z1496 u95 95) u125 125),Z3318,Z4111⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z3724,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1103 82),Z2241,(R Z3919 u76 76),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),(R Z3944 u78 78)⟩,⟨Z384,Z1349,(R u61 Z2931 61),Z4035⟩,⟨(R Z695 u46 46),(R (R Z1628 u31 31) u64 64),Z3489,Z4148⟩,⟨Z938,(R (R Z2010 u111 111) u119 119),Z3813,Z938⟩⟩,⟨⟨(R u65 Z129 65),Z1212,(R u123 Z2634 123),Z3965⟩,⟨(R u1 Z426 1),Z1403,(R u127 (R u123 Z3049 123) 127),Z4057⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z3572,Z778⟩,⟨(R u18 Z983 18),Z2064,Z3861,(R u18 Z983 18)⟩⟩,⟨⟨Z300,Z1234,Z2697,Z3986⟩,⟨Z529,Z1447,(R u123 Z3099 123),Z4081⟩,⟨Z794,(R u34 Z1811 34),Z3670,Z794⟩,⟨(R u117 Z1059 117),(R u123 Z2206 123),Z3903,(R u117 Z1059 117)⟩⟩,⟨⟨Z331,Z1286,(R (R Z2880 u55 55) u64 64),Z4013⟩,⟨Z588,Z1500,Z3327,Z4117⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 Z1894 117),Z3761,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1114 82),(R (R (R Z2272 u76 76) u106 106) u112 112),(R Z3923 u76 76),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1187,(R u98 (R u82 Z2586 82) 98),(R Z3949 u78 78)⟩,⟨Z399,(R (R Z1366 u31 31) u59 59),(R u123 Z2952 123),(R Z4041 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),Z1643,Z3496,Z4155⟩,⟨Z950,Z2019,Z3828,Z950⟩⟩,⟨⟨Z186,Z1216,Z2647,Z3970⟩,⟨(R u65 Z447 65),Z1411,(R u127 (R u123 Z3056 123) 127),Z4062⟩,⟨Z782,Z1763,Z3579,Z782⟩,⟨(R u82 Z1000 82),(R u109 Z2102 109),Z3868,(R u82 Z1000 82)⟩⟩,⟨⟨Z309,Z1247,(R u117 Z2745 117),Z3993⟩,⟨Z534,(R u61 Z1465 61),(R Z3123 u128 128),Z4097⟩,⟨Z811,(R u98 Z1828 98),Z3686,Z811⟩,⟨(R u117 Z1069 117),(R Z2218 u111 111),(R Z3909 u112 112),(R u117 Z1069 117)⟩⟩,⟨⟨Z335,(R u18 Z1299 18),Z2904,Z4019⟩,⟨Z621,Z1512,Z3337,Z4122⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z3765,(R u82 Z906 82)⟩,⟨Z1129,(R u109 Z2320 109),(R Z3928 u76 76),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,(R (R Z2615 u55 55) u59 59),(R Z3955 u78 78)⟩,⟨Z404,(R u123 Z1383 123),Z2968,Z4046⟩,⟨Z752,(R (R Z1655 u95 95) u128 128),Z3539,Z4165⟩,⟨Z962,Z2028,Z3832,Z962⟩⟩,⟨⟨(R u1 Z211 1),Z1223,Z2679,Z3977⟩,⟨Z512,Z1425,(R u127 (R u123 Z3063 123) 127),Z4068⟩,⟨Z786,Z1781,Z3617,Z786⟩,⟨(R u82 Z1012 82),(R u34 Z2125 34),Z3881,(R u82 Z1012 82)⟩⟩,⟨⟨Z316,Z1262,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3999 u112 112)⟩,⟨Z555,Z1479,(R u126 (R u110 Z3222 110) 126),Z4106⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z3716,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1083 18),Z2230,Z3914,(R u18 Z1083 18)⟩⟩,⟨⟨Z342,(R u82 Z1316 82),(R (R Z2910 u119 119) u128 128),(R Z4025 u112 112)⟩,⟨(R u109 Z657 109),(R u126 Z1530 126),Z3452,(R Z4137 u112 112)⟩,⟨(R u82 Z912 82),(R (R Z1982 u47 47) u55 55),Z3774,(R u82 Z912 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2459 u46 46) u47 47) u64 64),(R Z3933 u76 76),(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1178 u119 119),(R Z2538 u97 97),(R Z3940 u78 78)⟩,⟨Z347,(R u82 Z1332 82),Z2922,Z4031⟩,⟨(R u109 Z664 109),(R Z1547 u78 78),Z3465,Z4145⟩,⟨Z924,(R Z2006 u111 111),Z3792,Z924⟩⟩,⟨⟨(R u65 Z126 65),Z1202,Z2624,Z3962⟩,⟨(R u1 Z417 1),Z1399,(R u126 Z3004 126),Z4053⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z3559,(R (R Z775 u95 95) u111 111)⟩,⟨Z970,Z2056,Z3854,Z970⟩⟩,⟨⟨(R u65 Z238 65),Z1228,Z2692,Z3983⟩,⟨Z524,(R Z1443 u76 76),(R (R Z3093 u59 59) u64 64),Z4076⟩,⟨Z791,(R Z1796 u97 97),Z3641,Z791⟩,⟨(R u117 Z1053 117),(R (R Z2193 u47 47) u59 59),Z3900,(R u117 Z1053 117)⟩⟩,⟨⟨Z328,Z1274,(R u126 (R u117 Z2788 117) 126),Z4010⟩,⟨(R Z561 u76 76),(R (R Z1497 u95 95) u125 125),Z3321,Z4112⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1877 u45 45) u53 53),Z3756,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1107 82),Z2242,(R Z3920 u76 76),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R u34 (R u18 Z2561 18) 34),(R Z3945 u78 78)⟩,⟨Z387,Z1355,(R Z2936 u59 59),Z4036⟩,⟨Z724,(R (R Z1629 u31 31) u64 64),Z3491,Z4149⟩,⟨Z941,Z2011,Z3817,Z941⟩⟩,⟨⟨(R u65 Z130 65),Z1213,(R u123 Z2635 123),Z3966⟩,⟨(R u65 Z437 65),Z1404,(R u127 (R u123 Z3050 123) 127),Z4058⟩,⟨Z779,(R u98 Z1737 98),Z3575,Z779⟩,⟨(R u18 Z985 18),Z2068,Z3863,(R u18 Z985 18)⟩⟩,⟨⟨Z302,Z1235,Z2699,Z3987⟩,⟨Z530,(R u61 Z1454 61),(R u123 Z3101 123),(R Z4085 u112 112)⟩,⟨Z795,(R u34 Z1813 34),Z3680,Z795⟩,⟨Z1063,Z2211,Z3904,Z1063⟩⟩,⟨⟨Z332,Z1288,(R (R Z2881 u55 55) u64 64),Z4014⟩,⟨Z618,Z1501,Z3328,Z4118⟩,⟨(R u82 Z901 82),(R u117 (R u109 Z1898 109) 117),Z3762,(R u82 Z901 82)⟩,⟨(R u82 Z1115 82),(R u110 (R u109 Z2307 109) 110),(R Z3924 u76 76),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,Z1189,(R u98 (R u82 Z2587 82) 98),(R Z3950 u78 78)⟩,⟨Z400,(R (R Z1367 u31 31) u59 59),(R u123 Z2953 123),Z4042⟩,⟨(R (R Z749 u31 31) u47 47),Z1646,Z3498,Z4156⟩,⟨Z953,Z2020,Z3829,Z953⟩⟩,⟨⟨(R u1 Z205 1),Z1217,Z2652,(R Z3972 u112 112)⟩,⟨(R u65 Z449 65),Z1412,(R u127 (R u123 Z3057 123) 127),Z4063⟩,⟨Z783,Z1765,Z3613,Z783⟩,⟨(R u82 Z1007 82),(R u109 Z2103 109),Z3869,(R u82 Z1007 82)⟩⟩,⟨⟨Z310,Z1248,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3994⟩,⟨Z550,(R u61 Z1466 61),(R u63 (R u61 Z3137 61) 63),Z4099⟩,⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R u98 Z1829 98),Z3688,(R (R (R Z825 u76 76) u78 78) u112 112)⟩,⟨Z1070,Z2223,Z3910,Z1070⟩⟩,⟨⟨Z336,(R u18 Z1302 18),(R (R Z2906 u119 119) u128 128),Z4020⟩,⟨Z630,Z1514,Z3339,(R Z4133 u112 112)⟩,⟨(R u82 Z907 82),Z1958,Z3769,(R u82 Z907 82)⟩,⟨Z1141,(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3929 u76 76),Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1196,(R (R Z2616 u55 55) u59 59),(R Z3957 u78 78)⟩,⟨Z406,(R Z1388 u95 95),Z2969,Z4047⟩,⟨Z755,(R (R Z1656 u95 95) u128 128),Z3540,Z755⟩,⟨Z965,Z2031,Z3833,Z965⟩⟩,⟨⟨(R u65 Z231 65),Z1224,Z2680,Z3978⟩,⟨Z513,Z1427,(R u123 Z3068 123),(R Z4070 u112 112)⟩,⟨Z787,Z1782,Z3618,Z787⟩,⟨Z1021,(R u34 Z2132 34),(R Z3895 u76 76),Z1021⟩⟩,⟨⟨Z317,Z1267,Z2753,(R Z4000 u112 112)⟩,⟨Z556,Z1481,(R u126 (R u110 Z3223 110) 126),Z4107⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z3719,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1088 18),Z2231,Z3915,(R u18 Z1088 18)⟩⟩,⟨⟨Z343,(R u82 Z1319 82),Z2912,Z4026⟩,⟨Z658,(R u126 Z1533 126),Z3460,(R Z4138 u112 112)⟩,⟨(R u82 Z914 82),(R (R Z1983 u47 47) u55 55),Z3784,(R u82 Z914 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2460 u47 47) u64 64),(R Z3934 u76 76),(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R Z3942 u78 78)⟩,⟨Z348,Z1337,(R u61 Z2929 61),Z4032⟩,⟨(R Z665 u78 78),Z1606,Z3467,Z4146⟩,⟨Z935,(R (R Z2008 u111 111) u119 119),Z3794,Z935⟩⟩,⟨⟨(R u65 Z127 65),Z1210,(R u123 Z2628 123),Z3963⟩,⟨(R u1 Z421 1),Z1400,(R Z3015 u106 106),Z4054⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z3560,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z972 18),(R (R Z2059 u102 102) u112 112),Z3858,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1229,Z2693,Z3984⟩,⟨Z525,(R Z1444 u76 76),(R (R Z3094 u59 59) u64 64),Z4077⟩,⟨Z792,(R Z1798 u97 97),Z3665,Z792⟩,⟨Z1057,(R (R Z2195 u47 47) u59 59),Z3901,Z1057⟩⟩,⟨⟨Z329,Z1280,(R u126 Z2794 126),Z4011⟩,⟨(R Z562 u76 76),(R Z1498 u125 125),Z3324,(R Z4115 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u117 (R u109 Z1892 109) 117),Z3758,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1109 82),Z2257,(R Z3921 u76 76),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1184,(R u98 (R u82 Z2577 82) 98),(R Z3946 u78 78)⟩,⟨Z388,(R (R Z1363 u31 31) u59 59),(R u123 Z2940 123),Z4038⟩,⟨Z735,(R (R Z1630 u31 31) u64 64),Z3493,Z4150⟩,⟨Z948,Z2014,Z3823,Z948⟩⟩,⟨⟨Z139,Z1214,(R u123 Z2640 123),Z3967⟩,⟨(R u65 Z443 65),Z1406,(R u127 (R u123 Z3051 123) 127),Z4059⟩,⟨Z780,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z3577,Z780⟩,⟨(R u82 Z997 82),Z2080,Z3864,(R u82 Z997 82)⟩⟩,⟨⟨Z303,Z1236,(R u117 Z2733 117),Z3988⟩,⟨Z531,(R u61 Z1456 61),(R u123 Z3107 123),Z4091⟩,⟨Z796,(R u98 Z1826 98),Z3683,Z796⟩,⟨(R u117 Z1064 117),(R u123 Z2212 123),Z3906,(R u117 Z1064 117)⟩⟩,⟨⟨Z333,(R u18 Z1290 18),(R (R Z2883 u55 55) u64 64),Z4017⟩,⟨Z619,Z1502,Z3333,Z4120⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z3763,(R u82 Z902 82)⟩,⟨(R u82 Z1121 82),(R u110 (R u109 Z2309 109) 110),(R Z3925 u76 76),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,Z2594,(R (R Z3952 u78 78) u112 112)⟩,⟨Z401,(R u123 Z1371 123),(R Z2963 u125 125),Z4043⟩,⟨(R (R Z750 u31 31) u47 47),Z1649,Z3517,Z4162⟩,⟨Z960,Z2021,Z3830,Z960⟩⟩,⟨⟨(R u1 Z206 1),Z1218,Z2670,Z3974⟩,⟨(R u65 Z452 65),Z1413,(R u127 (R u123 Z3061 123) 127),Z4065⟩,⟨Z784,Z1777,Z3614,Z784⟩,⟨(R u82 Z1009 82),(R u109 Z2109 109),Z3872,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,Z1251,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3995⟩,⟨Z551,(R u61 Z1467 61),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z4103⟩,⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R u98 Z1836 98),Z3704,(R (R (R Z826 u76 76) u78 78) u112 112)⟩,⟨(R u18 Z1077 18),Z2226,Z3911,(R u18 Z1077 18)⟩⟩,⟨⟨Z340,(R u18 Z1303 18),(R (R Z2907 u119 119) u128 128),Z4022⟩,⟨Z632,Z1527,Z3422,(R Z4134 u112 112)⟩,⟨(R u82 Z909 82),Z1959,Z3771,(R u82 Z909 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z3931 u76 76) u112 112),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1197,(R (R Z2619 u55 55) u59 59),(R Z3958 u78 78)⟩,⟨(R u1 Z411 1),Z1394,(R Z2990 u62 62),Z4048⟩,⟨(R Z772 u111 111),(R (R Z1657 u95 95) u128 128),Z3542,(R Z772 u111 111)⟩,⟨Z966,Z2043,Z3847,Z966⟩⟩,⟨⟨(R u65 Z232 65),Z1225,Z2681,Z3979⟩,⟨Z518,Z1429,Z3071,Z4072⟩,⟨Z788,Z1789,Z3619,Z788⟩,⟨Z1023,(R u34 Z2137 34),(R Z3896 u78 78),Z1023⟩⟩,⟨⟨Z318,Z1268,(R (R Z2778 u53 53) u62 62),Z4005⟩,⟨Z557,Z1490,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4108⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z3721,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1089 18),Z2233,Z3916,(R u18 Z1089 18)⟩⟩,⟨⟨Z344,(R u82 Z1323 82),(R u61 Z2917 61),Z4027⟩,⟨(R u109 Z659 109),(R u126 Z1535 126),Z3462,(R Z4139 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1984 u47 47) u55 55),Z3787,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1158,Z2488,(R Z3936 u76 76),Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
