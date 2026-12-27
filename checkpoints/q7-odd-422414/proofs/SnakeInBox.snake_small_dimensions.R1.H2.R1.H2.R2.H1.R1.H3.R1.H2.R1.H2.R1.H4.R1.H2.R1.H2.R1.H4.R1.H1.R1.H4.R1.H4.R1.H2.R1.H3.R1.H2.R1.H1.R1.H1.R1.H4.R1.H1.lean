import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2259379 : Store4 := (node (node (node (node (node (lf 90119) (lf 16711622809) (lf 66528037642343) (lf 138548935098396)) (node (lf 113809185431691) (lf 129206509478091) (lf 134706483716307) (lf 113809185431691)) (node (lf 119857237680274) (lf 132506252353681) (lf 3449251) (lf 119857237680274)) (node (lf 11544125578) (lf 53332555817037) (lf 3309923) (lf 11544125578))) (node (node (lf 13356032135) (lf 16980091061) (lf 59930564976683) (lf 136353267253326)) (node (lf 7674638256168252850316) (lf 14027432139) (lf 139104933028053) (lf 7674638256168252850316)) (node (lf 8117414155484147122316) (lf 133605361344659) (lf 3227941) (lf 8117414155484147122316)) (node (lf 166029074677774) (lf 139103053766813) (lf 3408241) (lf 166029074677774))) (node (node (lf 5033517067) (lf 1745097) (lf 13429788191944845393964) (lf 136355548954736)) (node (lf 86321931657363) (lf 12322848423588720590862) (lf 2072701) (lf 86321931657363)) (node (lf 1417385) (lf 1843413) (lf 3522871) (lf 1417385)) (node (lf 942131) (lf 12987084341976450695248) (lf 3539321) (lf 942131))) (node (node (lf 112709673787531) (lf 5436416009) (lf 13577380161132188991568) (lf 112709673787531)) (node (lf 10268893321) (lf 62128917192721) (lf 1139544861982818492) (lf 10268893321)) (node (lf 7046766601) (lf 51133398278171) (lf 3293515) (lf 7046766601)) (node (lf 3825623079) (lf 15705358563) (lf 113259361976336) (lf 3825623079)))) (node (node (node (lf 1204359) (lf 172627352502314) (lf 136905372803303) (lf 1884262)) (node (lf 113259362508934) (lf 129206375243915) (lf 133605831098546) (lf 113259362508934)) (node (lf 33537319477275) (lf 8855446076609906933904) (lf 3383707) (lf 33537319477275)) (node (lf 12684992683) (lf 68725987057749) (lf 3457383) (lf 12684992683))) (node (node (lf 84122371432583) (lf 139100905971869) (lf 1630361895557480490) (lf 128657491050586)) (node (lf 1812127763) (lf 14832771277) (lf 1135043461982863540) (lf 1812127763)) (node (lf 53328528777241) (lf 1745107) (lf 3408175) (lf 53328528777241)) (node (lf 7583703057) (lf 123709890863261) (lf 3506545) (lf 7583703057))) (node (node (lf 13624254603) (lf 56630151012359) (lf 132507057873069) (lf 13624254603)) (node (lf 954862087519248530) (lf 936862535504150670) (lf 68726792364093) (lf 954862087519248530)) (node (lf 1368103) (lf 2040033) (lf 3522875) (lf 1368103)) (node (lf 1482805) (lf 12987084341976450596896) (lf 3391869) (lf 1482805))) (node (node (lf 112710479126669) (lf 13490512009) (lf 132507057856689) (lf 112710479126669)) (node (lf 12416393353) (lf 123709085573321) (lf 8658067569) (lf 12416393353)) (node (lf 15637749927) (lf 12765570287955624935450) (lf 3391835) (lf 15637749927)) (node (lf 170428060712982) (lf 57731273482279) (lf 1245208) (lf 170428060712982)))) (node (node (node (lf 4764852231) (lf 1548349) (lf 136904835915945) (lf 2031736)) (node (lf 82209907429036952849072140) (lf 129207314768011) (lf 68727597867093) (lf 82209907429036952849072140)) (node (lf 103914654638235) (lf 63227623530515) (lf 3490065) (lf 103914654638235)) (node (lf 11879686285) (lf 105181121517887267174711324) (lf 3441003) (lf 11879686285))) (node (node (lf 110512261177481) (lf 1548465) (lf 129758144512170) (lf 128657893703776)) (node (lf 14161191059) (lf 14832738445) (lf 2039929) (lf 14161191059)) (node (lf 10805813401) (lf 2007253) (lf 3522863) (lf 10805813401)) (node (lf 11879653521) (lf 9298167940976811344076) (lf 3424627) (lf 11879653521))) (node (node (lf 11476885643) (lf 15503794375) (lf 139104396091597) (lf 11476885643)) (node (lf 10268893331) (lf 1712209) (lf 14020102025498287898684) (lf 10268893331)) (node (lf 11275657350) (lf 2039961) (lf 3178821) (lf 11275657350)) (node (lf 93091568025198314593337364) (lf 15101206689) (lf 3359103) (lf 93091568025198314593337364))) (node (node (lf 918828892453707914) (lf 1646729) (lf 132506990543024) (lf 918828892453707914)) (node (lf 1946378251) (lf 123709085573265) (lf 8657969249) (lf 1946378251)) (node (lf 15637749897) (lf 120410684874907) (lf 3375457) (lf 15637749897)) (node (lf 8120639541) (lf 1612345298024710182) (lf 1277980) (lf 8120639541)))) (node (node (node (lf 10134610055) (lf 8389107757) (lf 1080992019110232232) (lf 126457662455886)) (node (lf 114910844559497) (lf 1679437) (lf 136905641320629) (lf 114910844559497)) (node (lf 6936696433977169445004) (lf 133605361361107) (lf 3293467) (lf 6936696433977169445004)) (node (lf 2886000655) (lf 139103053766869) (lf 3244397) (lf 2886000655))) (node (node (lf 1138699) (lf 1450145) (lf 68727060930667) (lf 128658296356966)) (node (lf 14161240211) (lf 44535523139655) (lf 1693423836756508728) (lf 14161240211)) (node (lf 10805780625) (lf 1728711) (lf 3359031) (lf 10805780625)) (node (lf 434227) (lf 6510338139) (lf 3408249) (lf 434227))) (node (node (lf 1155085) (lf 15503777927) (lf 1135037413930401964) (lf 1155085)) (node (lf 10330428900450345598996) (lf 62127843434513) (lf 139104597410012) (lf 10330428900450345598996)) (node (lf 3825541159) (lf 15101141145) (lf 3293509) (lf 3825541159)) (node (lf 12685058197) (lf 194620672491619) (lf 3473791) (lf 12685058197))) (node (node (lf 5301739535) (lf 58829979607051) (lf 1666395641519816786) (lf 5301739535)) (node (lf 10404368996933625331722) (lf 132505178579089) (lf 3227907) (lf 10404368996933625331722)) (node (lf 7181017131) (lf 120960977551514) (lf 3490145) (lf 7181017131)) (node (lf 12416622745) (lf 1044962122311188646) (lf 126454307012636) (lf 12416622745))))) (node (node (node (node (lf 155659) (lf 4094058523) (lf 62129454243913) (lf 1687630)) (node (lf 113809185431687) (lf 113813212455051) (lf 134156727894226) (lf 113809185431687)) (node (lf 119857237680266) (lf 8265082710607389065360) (lf 3482023) (lf 119857237680266)) (node (lf 4094042157) (lf 68725987057755) (lf 3342691) (lf 4094042157))) (node (node (lf 7305658333200028598407) (lf 12684992669) (lf 1630362445917470794) (lf 138552290541646)) (node (lf 7674638256168252850312) (lf 14832738507) (lf 139104933028021) (lf 7674638256168252850312)) (node (lf 8117414157133615890572) (lf 1089990970819895442) (lf 3309861) (lf 8117414157133615890572)) (node (lf 1450033) (lf 139103322218709) (lf 3441009) (lf 1450033))) (node (node (lf 9597722763) (lf 1745101) (lf 13429788193594314162220) (lf 138554572243056)) (node (lf 99516339658901) (lf 114912858300615) (lf 68727329366109) (lf 99516339658901)) (node (lf 1482921) (lf 2040021) (lf 3359035) (lf 1482921)) (node (lf 133602810945683) (lf 12986944728738600452128) (lf 3187075) (lf 133602810945683))) (node (node (lf 95118293049483) (lf 14027399367) (lf 13577380161132188991536) (lf 95118293049483)) (node (lf 12416393367) (lf 123709085573325) (lf 1056863) (lf 12416393367)) (node (lf 11879653543) (lf 51133398212635) (lf 3359055) (lf 11879653543)) (node (lf 3422871575) (lf 16242229475) (lf 123154966773776) (lf 3422871575)))) (node (node (node (lf 1204363) (lf 172627352502298) (lf 132506789404873) (lf 1917034)) (node (lf 1187857) (lf 129207314800843) (lf 2007157) (lf 1187857)) (node (lf 51129505521691) (lf 8855446076609772716176) (lf 3211535) (lf 51129505521691)) (node (lf 11611234445) (lf 68725987057741) (lf 3539303) (lf 11611234445))) (node (node (lf 92919001325703) (lf 139100905906333) (lf 130307900334283) (lf 131956025983066)) (node (lf 3422773267) (lf 15906513101) (lf 1117027414004367540) (lf 3422773267)) (node (lf 53328528777233) (lf 14832804051) (lf 3440943) (lf 53328528777233)) (node (lf 11216124826914660876304) (lf 139103322218653) (lf 3539313) (lf 11216124826914660876304))) (node (node (lf 10403045515) (lf 1468216364308684806) (lf 139104127639757) (lf 10403045515)) (node (lf 1237015) (lf 114363102478478) (lf 14020102025498824900700) (lf 1237015)) (node (lf 335911) (lf 1843353) (lf 3244349) (lf 335911)) (node (lf 3825639475) (lf 12987084341976316379168) (lf 3416479) (lf 3825639475))) (node (node (lf 112711552868493) (lf 1712329) (lf 132506990739664) (lf 112711552868493)) (node (lf 6789122479188201341064) (lf 132505178595529) (lf 8658067553) (lf 6789122479188201341064)) (node (lf 11879653513) (lf 12765570287405265141786) (lf 3490139) (lf 11879653513)) (node (lf 170427658059798) (lf 1612345848116297798) (lf 113259898847256) (lf 170427658059798)))) (node (node (node (lf 4765048839) (lf 4094074909) (lf 136905372803273) (lf 2064508)) (node (lf 82209907429036952849072136) (lf 981897982156300426) (lf 68727597867061) (lf 82209907429036952849072136)) (node (lf 103914386186389) (lf 63228026183699) (lf 3277077) (lf 103914386186389)) (node (lf 15906250925) (lf 123709890978005) (lf 3457387) (lf 15906250925))) (node (node (lf 110512261243017) (lf 1548449) (lf 129758144315562) (lf 131956428636256)) (node (lf 10403111059) (lf 15906480269) (lf 1693423836756607080) (lf 10403111059)) (node (lf 10805813393) (lf 16443482325) (lf 3211569) (lf 10805813393)) (node (lf 16174686377) (lf 8265136760400524181660) (lf 3539315) (lf 16174686377))) (node (node (lf 13624369291) (lf 15503843527) (lf 139104396091565) (lf 13624369291)) (node (lf 10268893319) (lf 53331750412361) (lf 139104664527037) (lf 10268893319)) (node (lf 15436406918) (lf 16711950549) (lf 3195205) (lf 15436406918)) (node (lf 12416622771) (lf 123709823778976) (lf 3383707) (lf 12416622771))) (node (node (lf 1171471) (lf 15638012041) (lf 132506722107568) (lf 1171471)) (node (lf 6107144219) (lf 132505178595473) (lf 3162371) (lf 6107144219)) (node (lf 8560118009301034123400) (lf 120960977617098) (lf 3408225) (lf 8560118009301034123400)) (node (lf 3825541145) (lf 128108608643271) (lf 113260167282716) (lf 3825541145)))) (node (node (node (lf 11208351879) (lf 8389107741) (lf 1117020816129196200) (lf 128656685744206)) (node (lf 6493974569610265067656) (lf 5436448843) (lf 139104664576213) (lf 6493974569610265067656)) (node (lf 8117288054694580748428) (lf 16309248211) (lf 3522845) (lf 8117288054694580748428)) (node (lf 166029477363750) (lf 121510733455517) (lf 3342701) (lf 166029477363750))) (node (node (lf 1812062219) (lf 103366442483872) (lf 68726792478765) (lf 131957099724906)) (node (lf 14161436819) (lf 52232104534087) (lf 16712114409) (lf 14161436819)) (node (lf 15100813465) (lf 1728663) (lf 3408183) (lf 15100813465)) (node (lf 7717953587) (lf 6510338127) (lf 3424633) (lf 7717953587))) (node (node (lf 15944059559947) (lf 1035941177416278150) (lf 1135039063399170220) (lf 15944059559947)) (node (lf 10330428900450345598984) (lf 53331750395921) (lf 139104597409980) (lf 10330428900450345598984)) (node (lf 3825606697) (lf 16711950489) (lf 3342661) (lf 3825606697)) (node (lf 16443220149) (lf 194621209362531) (lf 3506559) (lf 16443220149))) (node (node (lf 5301723147) (lf 12175328513094859710474) (lf 1666395641519816754) (lf 5301723147)) (node (lf 120407060603027) (lf 132506252353737) (lf 3293443) (lf 120407060603027)) (node (lf 352267) (lf 120410617757850) (lf 3514795) (lf 352267)) (node (lf 16711622837) (lf 127558852591782) (lf 128653330300956) (lf 16711622837))))) (node (node (node (node (lf 141838208024582) (lf 4093992987) (lf 66528037642313) (lf 1785946)) (node (lf 79174434898054) (lf 129207314784459) (lf 134156727894194) (lf 79174434898054)) (node (lf 119857170497674) (lf 8855378520966094717072) (lf 3514795) (lf 119857170497674)) (node (lf 7315267629) (lf 53332555816989) (lf 3359079) (lf 7315267629))) (node (node (lf 1122313) (lf 16980091053) (lf 1630362445917470762) (lf 123159932829786)) (node (lf 7674638256168252833928) (lf 15906480331) (lf 139104664330421) (lf 7674638256168252833928)) (node (lf 1318945) (lf 6241820755) (lf 3326245) (lf 1318945)) (node (lf 7583703085) (lf 123709890928797) (lf 3457393) (lf 7583703085))) (node (node (lf 10403029131) (lf 14228750536) (lf 139104396091627) (lf 10403029131)) (node (lf 117108525703317) (lf 113813078204559) (lf 68727329366077) (lf 117108525703317)) (node (lf 1482925) (lf 1745049) (lf 3473723) (lf 1482925)) (node (lf 12081062034) (lf 12987084341976450695200) (lf 3219847) (lf 12081062034))) (node (node (lf 112710479093899) (lf 1646791) (lf 13577380161132188794928) (lf 112710479093899)) (node (lf 10268876937) (lf 132505178595533) (lf 25636634718) (lf 10268876937)) (node (lf 12416524455) (lf 12765570287955625001034) (lf 3490127) (lf 12416524455)) (node (lf 170428060811302) (lf 16242262243) (lf 131951059927056) (lf 170428060811302)))) (node (node (node (lf 9799024774) (lf 172627352436762) (lf 132506789404841) (lf 1966192)) (node (lf 44533509398543) (lf 120410416439435) (lf 68727597867123) (lf 44533509398543)) (node (lf 51131384569883) (lf 1728595) (lf 3244303) (lf 51131384569883)) (node (lf 15906218155) (lf 68725987057693) (lf 3359083) (lf 15906218155))) (node (node (lf 92919001391241) (lf 1135011022027194524) (lf 130307900137643) (lf 136354072559706)) (node (lf 5570256915) (lf 14027432077) (lf 1135041812513849524) (lf 5570256915)) (node (lf 53328528744465) (lf 16443416787) (lf 3457327) (lf 53328528744465)) (node (lf 11879686289) (lf 139103053717661) (lf 3359091) (lf 11879686289))) (node (node (lf 11476787339) (lf 13893181639) (lf 139104127639725) (lf 11476787339)) (node (lf 1677910035) (lf 114363102445710) (lf 14020102025498824900668) (lf 1677910035)) (node (lf 319495) (lf 2040009) (lf 3350935) (lf 319495)) (node (lf 4094107701) (lf 15101305041) (lf 3441021) (lf 4094107701))) (node (node (lf 112711552966797) (lf 15638077641) (lf 132506990739632) (lf 112711552966797)) (node (lf 1269787) (lf 114912858284177) (lf 8658034801) (lf 1269787)) (node (lf 15637815465) (lf 121510733439179) (lf 3244381) (lf 15637815465)) (node (lf 1515577) (lf 1612345848116297766) (lf 119856968712216) (lf 1515577)))) (node (node (node (lf 9597689991) (lf 8389107765) (lf 136905372803241) (lf 119860592590926)) (node (lf 97316511015049) (lf 1053955576194228362) (lf 139104933028083) (lf 97316511015049)) (node (lf 103914386137229) (lf 14698586323) (lf 3293463) (lf 103914386137229)) (node (lf 15906349229) (lf 123709890977997) (lf 3539307) (lf 15906349229))) (node (node (lf 900812294115631238) (lf 1515697) (lf 129207784521898) (lf 136354475212896)) (node (lf 12013723795) (lf 8707854109071898132620) (lf 13872528070710125199416) (lf 12013723795)) (node (lf 123705863938193) (lf 14832803989) (lf 3309873) (lf 123705863938193)) (node (lf 16174686353) (lf 9298154428528259072156) (lf 3252619) (lf 16174686353))) (node (node (lf 13624500363) (lf 13893165191) (lf 1135039063399415980) (lf 13624500363)) (node (lf 83573018345606) (lf 62128917192783) (lf 139104664395965) (lf 83573018345606)) (node (lf 1384489) (lf 15101239449) (lf 3227973) (lf 1384489)) (node (lf 12685058227) (lf 1859683) (lf 3408255) (lf 12685058227))) (node (node (lf 1140973579) (lf 1663051) (lf 1085497268139327664) (lf 1140973579)) (node (lf 6107127827) (lf 132506252353741) (lf 3187075) (lf 6107127827)) (node (lf 1400875) (lf 990912328639266970) (lf 3440993) (lf 1400875)) (node (lf 8120639529) (lf 127558852821190) (lf 119857237147676) (lf 8120639529)))) (node (node (node (lf 13355835527) (lf 11658900734476825231388) (lf 1117024664621220008) (lf 131955220676686)) (node (lf 7674566190327676371080) (lf 7315497035) (lf 139104664576181) (lf 7674566190327676371080)) (node (lf 8117414157133615939732) (lf 14698569875) (lf 3178789) (lf 8117414157133615939732)) (node (lf 166029477363726) (lf 139103053766861) (lf 3285391) (lf 166029477363726))) (node (node (lf 5033287691) (lf 178126521466952) (lf 68727060930637) (lf 136355146301546)) (node (lf 29139004497941) (lf 12322848423588720623686) (lf 136905641238713) (lf 29139004497941)) (node (lf 15100813457) (lf 1630359) (lf 3424567) (lf 15100813457)) (node (lf 63225475784723) (lf 6376087631) (lf 3449251) (lf 63225475784723))) (node (node (lf 24740957921293) (lf 5436416071) (lf 62129722695729) (lf 24740957921293)) (node (lf 101715094462613) (lf 62128917192777) (lf 139104597278908) (lf 101715094462613)) (node (lf 7046832169) (lf 1117015867118911640) (lf 3211591) (lf 7046832169)) (node (lf 16443154581) (lf 194621209395299) (lf 3539327) (lf 16443154581))) (node (node (lf 5301723143) (lf 12175328519691929477130) (lf 1666395641519685682) (lf 5301723143)) (node (lf 120407060603019) (lf 123709085524113) (lf 3326211) (lf 120407060603019)) (node (lf 876587) (lf 1810525) (lf 3539297) (lf 876587)) (node (lf 12416524441) (lf 127008761233574) (lf 131951865233436) (lf 12416524441))))) (node (node (node (node (lf 1138823) (lf 3422904347) (lf 66528037642281) (lf 1835104)) (node (lf 113259362508938) (lf 120410282221707) (lf 134156727763122) (lf 113259362508938)) (node (lf 1286173) (lf 8855446076609906966672) (lf 3547567) (lf 1286173)) (node (lf 11879686315) (lf 68725718605853) (lf 3424615) (lf 11879686315))) (node (node (lf 13745036271623) (lf 16980091037) (lf 1630362445917274154) (lf 126458467762266)) (node (lf 1204243) (lf 13758980237) (lf 1135043461982863572) (lf 1204243)) (node (lf 18143888220177) (lf 7852499029) (lf 3359023) (lf 18143888220177)) (node (lf 7583703081) (lf 139103322218701) (lf 3482023) (lf 7583703081))) (node (node (lf 11476770955) (lf 1630279) (lf 132507057873101) (lf 11476770955)) (node (lf 954862087250813074) (lf 114363102478534) (lf 68727329235005) (lf 954862087250813074)) (node (lf 12081004712) (lf 1843401) (lf 3506491) (lf 12081004712)) (node (lf 16241811602) (lf 106390194929471084095471648) (lf 3375485) (lf 16241811602))) (node (node (lf 95118293082253) (lf 15638012103) (lf 13577380161131920359472) (lf 95118293082253)) (node (lf 12416393365) (lf 114912858316945) (lf 8658067577) (lf 12416393365)) (node (lf 11342766217) (lf 12765570287955625000986) (lf 3359067) (lf 11342766217)) (node (lf 170428060811286) (lf 1892455) (lf 85772107743256) (lf 170428060811286)))) (node (node (node (lf 1543626759) (lf 172626681348122) (lf 136904835915977) (lf 1982578)) (node (lf 82209907429028706310520840) (lf 129206509461643) (lf 66528306159701) (lf 82209907429028706310520840)) (node (lf 85837127663781805736280084) (lf 63228026200147) (lf 3375377) (lf 85837127663781805736280084)) (node (lf 12685025453) (lf 68725718556701) (lf 3391851) (lf 12685025453))) (node (node (lf 110511187435657) (lf 1548473) (lf 129758144512202) (lf 138553095848026)) (node (lf 10403094675) (lf 15906611405) (lf 1135043461982617780) (lf 10403094675)) (node (lf 88521223381137) (lf 1810645) (lf 3506479) (lf 88521223381137)) (node (lf 16174686381) (lf 139103053652125) (lf 3391859) (lf 16174686381))) (node (node (lf 13624270987) (lf 127007486189767) (lf 130307900154029) (lf 13624270987)) (node (lf 1252013892092182534) (lf 113813011087502) (lf 14020102025498824769596) (lf 1252013892092182534)) (node (lf 843815) (lf 1646745) (lf 3547567) (lf 843815)) (node (lf 7852204085) (lf 15101304993) (lf 3506557) (lf 7852204085))) (node (node (lf 918828891648401546) (lf 1908937) (lf 1085497268139327664) (lf 918828891648401546)) (node (lf 1946378259) (lf 132506252353743) (lf 8658034785) (lf 1946378259)) (node (lf 15637881001) (lf 121510733439131) (lf 3318163) (lf 15637881001)) (node (lf 3825639449) (lf 1612345848116068390) (lf 131951596797976) (lf 3825639449)))) (node (node (node (lf 13355786375) (lf 4094009373) (lf 1117024664621465800) (lf 123159127523406)) (node (lf 97316510998665) (lf 1053962173263995018) (lf 136905641320661) (lf 97316510998665)) (node (lf 121508719730837) (lf 16309199059) (lf 3375385) (lf 121508719730837)) (node (lf 3288686631) (lf 139103322218715) (lf 3178861) (lf 3288686631))) (node (node (lf 900812294652502150) (lf 1515681) (lf 1941613) (lf 138553498501216)) (node (lf 12013756563) (lf 1695823) (lf 1693423836756607032) (lf 12013756563)) (node (lf 15100813469) (lf 16443416725) (lf 3391797) (lf 15100813469)) (node (lf 1466419) (lf 9298167940976408625308) (lf 3375481) (lf 1466419))) (node (node (lf 7453250302387237781643) (lf 127007486173319) (lf 1080994218401956012) (lf 7453250302387237781643)) (node (lf 31338296188951) (lf 53331750412305) (lf 139104127525053) (lf 31338296188951)) (node (lf 3288670247) (lf 16711950537) (lf 3260741) (lf 3288670247)) (node (lf 16443154611) (lf 63229100089443) (lf 3441023) (lf 16443154611))) (node (node (lf 43431850270727) (lf 58829979639883) (lf 1990771) (lf 43431850270727)) (node (lf 6107127819) (lf 123709085556881) (lf 3195139) (lf 6107127819)) (node (lf 368683) (lf 120960977617050) (lf 3473761) (lf 368683)) (node (lf 8120639513) (lf 127558852821158) (lf 123155772080156) (lf 8120639513)))) (node (node (node (lf 11208417415) (lf 12685058205) (lf 1925227) (lf 133054732320846)) (node (lf 7674638247921714299016) (lf 6241787981) (lf 134706483601589) (lf 7674638247921714299016)) (node (lf 8117414157133615939724) (lf 16309182611) (lf 3195173) (lf 8117414157133615939724)) (node (lf 166029477330958) (lf 121510733389981) (lf 3375473) (lf 166029477330958))) (node (node (lf 5033385995) (lf 1679561) (lf 68727060930605) (lf 133057014022256)) (node (lf 10182981059645553156114) (lf 12322848423588720623630) (lf 136905574121656) (lf 10182981059645553156114)) (node (lf 160532187676712) (lf 14094483606) (lf 3473719) (lf 160532187676712)) (node (lf 417811) (lf 1843297) (lf 3473785) (lf 417811))) (node (node (lf 86321394720907) (lf 7047028807) (lf 62129722499121) (lf 86321394720907)) (node (lf 10268893333) (lf 53331750363153) (lf 139104060407996) (lf 10268893333)) (node (lf 7046897705) (lf 1794139) (lf 3162443) (lf 7046897705)) (node (lf 9002857885867424759956) (lf 133606435250403) (lf 1179664) (lf 9002857885867424759956))) (node (node (lf 9961593089371192508422) (lf 120410416455883) (lf 1666395090623021106) (lf 9961593089371192508422)) (node (lf 85772310036618) (lf 132505178546321) (lf 3350935) (lf 85772310036618)) (node (lf 129204227498123) (lf 53332555817045) (lf 3162467) (lf 129204227498123)) (node (lf 16711622825) (lf 1908841) (lf 136349911810076) (lf 16711622825))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb2a322c26b0489 0x1612323c2cf04c6 0x16f429545858ba6 0x192e02680848c93) (w 0x16ea326c2e70595 0x16f42d1464f8b7a 0x9ac1ae46518b76 0x19561ef83f48ca7)) (q (w 0x149a32bc34f0489 0x16f42ba45278ba6 0x12ca2bac3c90b76 0x174427245bb8802) (w 0x174c2db46598a12 0x19762e985d08cb7 0xf2432fc4e50ae2 0x198e2c285b68cc3))) (q (q (w 0x199620085bb07d6 0x177a2a1c5d30a85 0x148a333c60d05c2 0x8f409f85590ade) (w 0x19ae28185888cd3 0x139432ec65d0b6d 0x196e32d85388cdb 0x1072337c28b06e5)) (q (w 0xc6c1b9467182d2 0x191615086448ce7 0xbb41224675859a 0x2dc244467785ce) (w 0x14462bd85108cf3 0x167a33dc14f0335 0x176c272467d8a4e 0x19d633a82ce8bb7)))) (q (q (q (w 0x19fe30383b90c09 0x1332340c17d0339 0x1a0e2738493042a 0x1a160d3840708c5) (w 0x100425c865108c5 0xb9412246878872 0x1a2e131825b0d13 0x11aa0e9c1d30389)) (q (w 0xca4322468d888a 0x1a4624a84868d1f 0x15ce2e485cb0ae5 0x184a349c5090b8d) (w 0x15ec2bc4695844e 0x15962bd85648d2f 0x140429e452f8a5e 0x159e2e985668a03))) (q (q (w 0x14142a346998ae2 0xba412245058ad6 0x1a6e12982c68a8f 0x13922a3c3950a8d) (w 0xb8c1e945d78bae 0xd641aa8245074e 0xe9c1d182448d3b 0xe7413f83788d3f)) (q (w 0x195e1a286568d43 0x402351c5030a59 0x912080c1030016 0x174c29c410385c6) (w 0x14b42d385d88d4b 0x1a9e0cf852d89ca 0x912298c5070a61 0x172c2e446a9873a))))) (q (q (q (q (w 0x15462a8823c8d57 0x13fe09f84ff0a49 0x158a292c5730795 0x172c2b445638ba6) (w 0x15ce27386128ad3 0x1842356c24d0599 0x18d2357c60709de 0x11c2358c4ed09e2)) (q (w 0x192429e46b388a2 0xcd408b80c88a7b 0x13c04240c983b2 0x91208bc2cd058e) (w 0xb8c1e982c70546 0xcd6146837283b3 0x182a324c40107dd 0x1ade30786b587ae))) (q (q (w 0x1ae60b1816908e5 0x11c4236826d0835 0x18cc27786408d77 0x9bc23946b18d62) (w 0xa8418546bd84d6 0x1afe16682cf04d6 0xf92360c5030b49 0x1892361c0530866)) (q (w 0x1b162fb8637070e 0x1632363c2ab08b5 0x1b262db858d8ba6 0x194623086510971) (w 0x832365c2570599 0x16c2366c21b02fa 0x174c2d646cf8b7a 0x912369c59f0da3)))) (q (q (q (w 0x172c29d46d5862a 0x1a4c2d646d78b5e 0x1a4e16882cc8b5b 0x138c21c84010ca1) (w 0x68429e81e48ca3 0x13ca29ec1c102fa 0x4fc002851d0b86 0x1b6e24686108db3)) (q (w 0x16da2d7c5cb0b5d 0x1b5c0f346dd8da2 0x5f40d046d788f6 0x1b8613880348dbf) (w 0x1236dc6db0c25 0x79a279c4f509e6 0x16dc0db85090a72 0x1426246847c89eb))) (q (q (w 0x83a29cc2eb0489 0x141c2a446e38382 0xe3410d84ce8a0f 0x7dc25b454989c6) (w 0x1b9e0a783f08dcb 0x82c374c5430b8d 0x140e281853e8dd7 0x10d2376c28b059d)) (q (w 0x119a377c04d009e 0x138c378c2e10352 0x1bd620084b88de7 0x180a37bc4450861) (w 0xa2c37cc6070776 0x122c26c46fb8cfe 0x1bfe22284d88dfb 0xdcc354c3990d51)))))) (q (q (q (q (q (w 0x14f60a7853c8e03 0x1c0e23c84370df9 0xdf4382c48b09b9 0x164e2d385928e0f) (w 0x140c2c447098a8a 0x109a281c3f103ca 0x172c2c7458982fa 0x109229dc53b0b1f)) (q (w 0x137a384c20d0e12 0x16f42c8470b886e 0x16c623c84290b62 0x11aa386c5070411) (w 0x1b04379470f8816 0x19f633e819c8e23 0x792379c1a90de6 0xccc26f4713829e))) (q (q (w 0x157e2e1855e8e2b 0x151a38bc48d0c45 0xa2c1bd45478726 0x1bd627186f48e33) (w 0x91238dc43909a1 0xc6c1bd471d8682 0x1c8621c84648e3f 0xb3a2c3c5bd0b0d)) (q (w 0x12c16545bd84a6 0x1c961ca82448e47 0xcfa393c39506e5 0x91200fc01f0042) (w 0xaa41358729865e 0x1cb612682c68e57 0x96a397c3470489 0xa8c1bb425b84ca)))) (q (q (q (w 0x11c40b6841a8e63 0xcc4122473388d6 0x1cbe1a0872e8e6b 0xdda39bc255067d) (w 0x91239cc245065e 0x9fc397473b86ae 0x12dc36e847c8e7b 0xcac122473f891a)) (q (w 0x1d0e1ca872e8e83 0xde21c9c3930e49 0x1c0c21147258e56 0x1d162c984268e07) (w 0x1b62081c2e90205 0x12ba174c1b9037e 0x135626a874783b6 0x1c223a4c2fb0489))) (q (q (w 0x9ac1e9474b82fa 0x1d3e19884d88e9b 0xf22018c0310489 0x15ec2d4475185c2) (w 0x1d4e19984828b53 0xb1a3aac31906ee 0x99419f47578516 0x1cc6398837a8eb3)) (q (w 0xf4a3adc0b701fd 0x12da3aec13d05ee 0x123432ec4e50cba 0x1d8632f83c48ebf) (w 0xd943b1c5690ba9 0x13ac1c1876589ca 0x98c1fd47678772 0x14c14a476984da))))) (q (q (q (q (w 0x116214ac37706e6 0x6cc236476b855e 0x1dbe21c84228edb 0x5e00b8269006d) (w 0x912134c40908e5 0x1cea3b8c35906aa 0xbd43a4435386a6 0x11ac0c9876a8e77)) (q (w 0x15d425c474988e6 0x5401b45758802 0xcfa00ac0a50142 0x6c08b476b84a6) (w 0x14c3914773859a 0xd9c34c83c48e47 0x15e62d485788d33 0x100e20182dd08c1))) (q (q (w 0xf222d4c2d508c1 0x1754272477585a6 0x1de61c687608eef 0x17523bdc3830ec1) (w 0x13942e4c5c90b96 0x8f23bec4cb0bab 0xa4075455b8ab6 0x1dfe2e384cc8053)) (q (w 0x139234ec13b0d39 0x169e2d385d98bb2 0x172627285c909a1 0x83c3c0c5070bb9) (w 0xcbc1b9420f89ca 0x15062a785408f07 0x1e1627281e70bba 0xb1a2e4c21b0b91)))) (q (q (q (w 0xb3a3c3c2cb003a 0x1e2639b82550032 0xf023c5c21b0415 0x13942e885d30ae2) (w 0x16962d385a48ba3 0xfaa2d3c339058d 0x155411e45d38802 0x174616a85d08aab)) (q (w 0x19c61fa867107f9 0x8f2393c2850e4d 0xa141b945598ab2 0x12240eb84ae8f1b) (w 0x19b425c478f8906 0x1cca3c8c1f70cdb 0x15ec2b542f585ea 0x15ee3c084e48ad7))) (q (q (w 0xa4a3c0c39909b1 0x1e4e218842f00aa 0x13622bdc57b0415 0x1d8c1b347958746) (w 0xffc236476389ca 0x1e6634f84d88f2f 0x133a3cdc3490f1d 0xccc26a479d8dd2)) (q (w 0x16ee27685ba89ab 0x1a12372c4ef0dc9 0x13b4332468589da 0x1d4627887508ccb) (w 0x1a623bdc3b90ef5 0x8fc0ec46998772 0x15d6277857483b3 0x1227dc4fb0009))))))) (q (q (q (q (q (q (w 0x13dc00244fd89fa 0x1627c800489ef 0x4fa27cc51d027d 0x148409f451d8a3e) (w 0x4fe291813e8a3f 0x8f20e8c53703a1 0x155c11e45218aa6 0x13962ee84e4847b)) (q (w 0x146a0e8c5cb03a1 0x170c2bf451b8a9e 0x13de2e284f68a47 0x148228ec5c50a39) (w 0x16d400245218b8a 0x147e2da851e800b 0x8f229bc5b50aa9 0x15bc28a423d8b3a))) (q (q (w 0x14662b785188a2b 0x13ea2a7c56f0ac1 0x15bc2ac44fb8ade 0x13f62a684fc8aa7) (w 0x1dea2a6c0510d85 0x91c163455589d6 0x6040a281c48aaf 0x8e423845598176)) (q (w 0x50420d84728ac3 0x1ccc2b7c4590326 0x1676079878a8aff 0x12ca2dac2af08e1) (w 0x1cca2e1c5cd0c9e 0x15040f345c588a2 0x173619587528b97 0x1776242832d0911)))) (q (q (q (w 0xb1c361c04f052d 0x64c22c4753859a 0x115a3bdc46b08e6 0x1e543c5c4dd032a) (w 0x1dce3b983fa8f2b 0xf4a3cfc3d50911 0x4d61d482f7026a 0x6dc17bc30d090d)) (q (w 0x1e8e0a483fa8f43 0x11443d2c23309bd 0x6dc186879e8f4f 0x1ea618683768f3f) (w 0xcfa3d5c2a106e5 0x175426747ad84b2 0x1ec619684dc8f5f 0x11e23d9c18d08b5))) (q (q (w 0x1b243b747b58916 0x1b2624683d70b76 0x10f621f843d0cd1 0x137a21fc78b09b1) (w 0x76c255466983b6 0x47c05780c68f17 0x1e2c26f40c78246 0xa8c217478b89b2)) (q (w 0x1ee611384de8f6f 0x9123b2c2770ec9 0x137c3ddc3ad075e 0x1efe1ea847e8f7b) (w 0x11c22cdc4ff0b35 0xcbc3a747c1836a 0x132a3e1c78b0e9f 0x102c1fa47c58872))))) (q (q (q (q (w 0x9441fa47c784a2 0x9b423647c987be 0x6d423947cb88e2 0x11aa3e7c3ff0f9b) (w 0xf7c21747d184de 0x1f5618b84828fa7 0x126c3ea47d78662 0x14dc2b683908fb3)) (q (w 0x111c142842e8723 0x1f6e10f81468adb 0xb0415e803d04f9 0xaf60da823a84fb) (w 0x1f123eec4450f81 0x99c1fb47c5891a 0xa8c3c9426787fa 0x1a323efc3df0fa6))) (q (q (w 0xf4a346c26b04de 0x9bc3bd47e18e76 0x1f9621b84748fc7 0x1dea3f3c3410fc1) (w 0x1e2a3f4c23f0816 0x1a7a3f5c2ab0486 0x11443c547ed868e 0xe7c1cd82448fdf)) (q (w 0x10d415787b2873f 0x197c1e347b3885e 0x1fc616a86608cbf 0x1c0a010c02102a1) (w 0xddc1bc830d04ea 0xfdc01083f48e07 0x111c17c846a8043 0xd341a182448fe7)))) (q (q (q (w 0x113c02881808feb 0x1fd2227c42f086a 0x10dc3dc47f7855e 0x8ae11584de8ff3) (w 0x1c7612082430e39 0x11c23fdc2d108e5 0xa941b947fd85a2 0xaa412247ff855e)) (q (w 0x200e22984da9003 0x9122abc2750aad 0x94c1fa4805888e 0x2026194866e900f) (w 0x9ea405c18d0301 0x136a406c5510abe 0xcb4337480f889a 0x15e4232432d8666))) (q (q (w 0x204e1cf83789023 0x2056122844b0f15 0x10d440bc04d0595 0xcbc4044819851e) (w 0x206e12782c69013 0x133a40ec01b02a1 0xb0c1b9481f891a 0x1486290855c9043)) (q (w 0x12d22aec2410765 0xa8c394482383c2 0x121c05b8376904b 0xc5c24b8482904f) (w 0x1936140864c9053 0x102434d82a508d5 0xa04163482b85ca 0x14e61728538905b)))))) (q (q (q (q (q (w 0x91417584130ef5 0x20be175872c8ef7 0x1114346874f0489 0x1a6c36182cc9063) (w 0x9343a946c384a6 0xa942b74833847e 0x20d60ea81c48adf 0x1db22b7c56f0e65)) (q (w 0x11143e54837881a 0x1d0615187409073 0x20ee05c80b30ed5 0x20f61fa826f0ce1) (w 0x5423f7c2430fdd 0x58c0a8483f803e 0x210e15582449083 0x1cba2bcc57908cd))) (q (q (w 0x4dc1e94845826a 0x1cba423c71d0206 0x141410648498752 0x205634f88148a0b) (w 0x1fd238ec71d068e 0x2136235884b88a2 0xd5e1e983570d3d 0x136a427c49d09b9)) (q (w 0x141c1064851893a 0x21562a081e890a7 0x215e12282af08d5 0x12b625f83310959) (w 0x204617088110ea1 0xd9a037c2a700dd 0x86c268485981e6 0x954194867490b7)))) (q (q (q (w 0x101c21e485d8e6e 0xe941224405880a 0xbe435943a58752 0x101e00d88408753) (w 0xcbc1988329104d 0xc7c3b546b38ea6 0x1aca413c35d01a2 0x209e41386b38486)) (q (w 0x40a34cc3850d31 0x32c3b548418682 0x21861ef87d690bf 0x218e1bc80b906e5) (w 0x1ff2432c4470e5d 0xbc41e947fd886e 0x2840b5801685e3 0x198c1f74017813a))) (q (q (w 0x2bc09143ef8972 0x9cc00a40af823e 0x912433c0a502e2 0x63c238486984de) (w 0x21b6127824490d7 0x140a437c1450301 0x2cc19f8247029e 0x1be4146810701fe)) (q (w 0x182c1eb867f06e2 0x1d3a281c1c10df6 0x164c2118675086e 0x79c36b853f0db6) (w 0x95439b80cb0032 0x140c2f880fb001a 0xdc414682750382 0x17a43fa861103ee))))) (q (q (q (q (w 0x19fc37c827f0cae 0x140e37d860b07ae 0x1cdc2e080cb0b95 0x2dc245800d0dca) (w 0x183c2448483036e 0x1bec1f383e10a06 0x18440fb8371051a 0x9fc32b85e90fea)) (q (w 0x121a281c67f0df2 0xffc19884b909ea 0xff41fd867507ca 0x32c006801f0032) (w 0x18243b5883b04a6 0x18442f481f70a06 0xa341b887f50cae 0x1be427186fb04fe))) (q (q (w 0x5d4379401f8cfe 0xb9415584330c1a 0x177c12283e507fe 0xc5413583fd07f6) (w 0x1e2400d80830636 0xb3c039804b001a 0x1be441d869b04a6 0x9ac42144f58cfe)) (q (w 0x1a02281c757085e 0x177c172860d0352 0x9ac0398083048a 0x140c3058787059e) (w 0xc5427a831b07c6 0x1be433f82550e6e 0x11e437e86128a7f 0x138c2d585b30e42)))) (q (q (q (w 0x16ce09585f08b57 0x140c30586b70b55 0x18241f185310352 0xaac27a853f0c1a) (w 0x9141bc85df05ca 0xb44135872b0106 0xc543078787059e 0x95439b830d0636)) (q (w 0x14fe303867f0df2 0x137c28382110419 0x21416545ab8b56 0xcfc39588208b97) (w 0x13440db86ea8daf 0xc543c146eb890e 0xdda379c67f048a 0x1bcc39586fd803e))) (q (q (w 0x19fc12283150c0e 0x1bce37c82e705da 0x1d3e1ba80b30019 0x18441eb86db0cc9) (w 0x19fc3c182449043 0x20ee1b9867e8f07 0xb223a5c21b0e95 0x21c612a87370032)) (q (w 0x86c36686e90e35 0x1e72439c0ed09c6 0x121c10d820d0916 0xf8c0ba800d016e) (w 0x182c3d984330e46 0x17c41bd80ed10e6 0x20ec1be839f055e 0x138c38086130f06)))))))) (q (q (q (q (q (q (q (w 0x21c4306869b0cfe 0x1be439686f90de6 0x1b3c3da472d8de6 0x184c108859109ba) (w 0x5f43a58709084a 0x3f415a85f1086e 0xdbe18680ed06de 0x1bcc37c80810595)) (q (w 0x95404182c88e13 0x1d2e1bd867e8593 0xfac0d183ff08dd 0x1a8c33586b7033a) (w 0x1b341f085450912 0x11be304841f02fa 0x122c2a185c70a91 0xf8c0ba8487041a))) (q (q (w 0x182c22785458866 0xcbc12282af08de 0x3ec2f8821b06e6 0x184c3a580ed016e) (w 0x91c12680730e02 0xc7439682c70596 0x1be434d86070cfe 0x1c24006444f8de6)) (q (w 0x1bcc37c82c9089e 0x95404182cc8593 0xb2400f8606889f 0x1526354837688df) (w 0x11bc351c27f0e71 0x3418e82cd049a 0xb2414686f3089e 0x12ba237c67f0df2)))) (q (q (q (w 0xf940a884870286 0x1b92384c3f507f6 0x1f8c351472d8b6e 0xcfc13f80b30df6) (w 0x3418e846f058a 0xb2414686f3089e 0x1af2351c6f90cfe 0x2cc3518549036a)) (q (w 0xc7423782c5067e 0xa34379844f001a 0xb1637c867f0592 0x524214853b03d1) (w 0x11be41e83fb07aa 0x14f429dc4890c1d 0x5f4237860907c2 0x9d437982cd00e6))) (q (q (w 0x32c16286fb0c16 0xb2413f87f5067e 0x32237c67f0df2 0x7dc227846f016a) (w 0x184419f828d0de6 0x1be4164827f0fea 0xd3c13785e90cfe 0x1c0a237c6f9049a)) (q (w 0x184229ec58f0b5e 0x1c0e20086a38fea 0xc743c1c44f0019 0x19fc14686f308de) (w 0x1822237c2c90df2 0xc5437e479d84a6 0x181c23782450d52 0x1be433f82c904fe))))) (q (q (q (q (w 0x1fd4410860e88df 0x1ed618e80b70912 0x1d5430783431041 0xf8400682450f6a) (w 0x94c12a824d0c12 0x19fc146827f048e 0xb14306846f0df2 0x1d5616486fb0c16)) (q (w 0x2d430886c90a75 0x1e0c18e833f0fea 0x9d437983e707c2 0x1be433f828d04fe) (w 0x183416486fb0c16 0x1d542378613058a 0x209c13787088f07 0x2d441e83e50d66))) (q (q (w 0x3418e833f0fea 0x1ace33f86f9089e 0x1d5435987830c11 0x9fc14682c508de) (w 0x1be437982c90df6 0xb8432842c58cfe 0x11be3f1856e8593 0x194637c82c70fea)) (q (w 0x19fc37c87890e9d 0x194439586fd0d67 0x19fc0fb82c90c1a 0x184c16285df0c0e) (w 0x184419f83e70c16 0xb2632b85e90fea 0xb3c395804b06e9 0xb24328c28d058e)))) (q (q (q (w 0x1aca164c67f0df2 0x9fc16386510e56 0x19fc37c833f0592 0xb84292871a8593) (w 0x20ec39585ca8a4b 0x1be41648255058a 0x1d2c39587228b97 0x172c19a85cb0df2)) (q (w 0x1ca219ac67f0df2 0x19fc19a824d04fe 0x15ba2e5c6f90592 0xddc3da860d0fea) (w 0xf9c1f0860b0b96 0x93413f82c3048e 0x19fc19a828d001a 0xb0e37c82c904aa))) (q (q (w 0x1182164c1c108f5 0x1b6c20084790da6 0x1a0219ac4e30c22 0x68c1f5858b0a62) (w 0xabc3a4847107fe 0x1c8c165837900e6 0x3434582450506 0xf9c1238255049a)) (q (w 0x1adc18a831d0c16 0x1be433f82c30636 0x9fc3bd846e87d7 0x14e437c867f058e) (w 0xc541f386f907d6 0x14fa1f5c67f0586 0xe34292446f8032 0x4b407e85f10436)))))) (q (q (q (q (q (w 0xd4429f85e9001a 0x9fc15483790676 0x181c37c84e30fea 0xc7430982c50bbe) (w 0xb1a292c60d0cfe 0x1fd433f86f904fe 0x177c17083350a4a 0x184c21c8607058a)) (q (w 0x1adc1f5860d0c16 0xc3433f831b0c1e 0xb0e16183390586 0x3412282ab1031) (w 0x1be42178255049a 0x20bc12243358df6 0xcd43ab82ab0d8e 0xf8c2178435031a))) (q (q (w 0x1be418e831b062a 0x1d5a1f5c6fb0cfe 0x1baa292c66f0e56 0x10cc1f184370436) (w 0x341968051086a 0x1b5c15480b3048a 0x3b41be878909c6 0xe7c2f886fb06f6)) (q (w 0x1be43378525049a 0x151421740b38cfe 0xcbc10d82450ffe 0x2cc391800d016e) (w 0x1494126839f0be2 0x19bc3c4837b01da 0x184c16186fb07d6 0xf9c303867f0df2)))) (q (q (q (w 0x149412687008167 0xf8c19a85028587 0xb0c18e831b062a 0xcb633f86f90df6) (w 0x11bc006804b0e49 0xc7437c82c7059e 0x10dc23243358cfe 0x18340d485aa87d7)) (q (w 0xdbc168868b0556 0x5f402280ed061a 0x182c16285df06f2 0xcb418d86b70c1e) (w 0xc7412a800d07ce 0x93412280b30d52 0x19fc18a86f9066a 0x122c0be85b0866b))) (q (q (w 0x6a4232843709b2 0x1a021b7c4e305c2 0xb3403986bd0346 0x16841b7860d05d6) (w 0x914126853d0a52 0x9d413f837106da 0xc5430786b7066a 0x181c37c830d0636)) (q (w 0x182c33f82c50bbe 0xcb61f380b3065a 0x19fc19ac6fd06e5 0xb3400c811686db) (w 0x45e12682eb0eb2 0x45c380801f0a91 0x19fc16286070df2 0x181a08bc32d0166))))) (q (q (q (q (w 0xbae196867f066a 0xf2c38187110aed 0xe741d085f10256 0x183417082eb06fa) (w 0x181c33f84e3022e 0x2ce05982c50bbe 0x1aa4395826f0ee5 0x94c162860706da)) (q (w 0x19fc37c80b30c12 0x9143e3883c822f 0x1bec13f83e50fea 0x1be4059860904a6) (w 0x4ae33f83150636 0x4ac34d84f50e49 0x2cc30486070df2 0xfaa08bc1170cfe))) (q (q (w 0xf9429384330b3e 0x183440381a9033e 0x17040fb885485d7 0x1b6c2f480cb0966) (w 0x1fd432b876b0c22 0xff41ff81490256 0x138c30783e507ea 0x45c059860904a6)) (q (w 0x1be433f827f0df6 0x1a94245872c8257 0x52405a81e9090e 0x9bc00c83fb001a) (w 0xcbc122867503ee 0xddc06586110bd2 0x1dac00f87f50cae 0x9fc146812b0636)))) (q (q (q (w 0x182412986070cfe 0xdd200cc6f90166 0x6c395800d063a 0x94c167869b0cfe) (w 0x182400c84f50df2 0x3200fc6070166 0xf94292846f063a 0x94c167801f07fa)) (q (w 0x182427a871f0df2 0x19fc00c86070166 0xabc1cf83b6803f 0x14942198379062a) (w 0x45c3b483fd07ca 0x181c27a871f0d36 0xb3c00f804d0cfe 0x2cc30482530032))) (q (q (w 0x9b417541178df2 0xde41548245105e 0xb3c039869b05a2 0x177c271871f04a6) (w 0x19fc30384f5058a 0x64167801f009a 0x1be4059860904a6 0x194200cc1170292)) (q (w 0x94c00f8019062a 0x19fc37c80b30c12 0xb1c41786888033 0x1c840be867c803f) (w 0x2ce1508302809b 0xdec1bc832b1001 0x4ae18f8678822f 0x1332162c68f0599))))))) (q (q (q (q (q (q (w 0x96c19f42eb8876 0xc0e18d848884b7 0xc6c24181d70911 0x75c0e2848883af) (w 0x1cc439c41d78636 0xff40b48150862b 0xca439b432b87ea 0xcb63ac83148653)) (q (w 0xcd621a880b085d 0x45a1b6c25307f9 0x98e16782cb04c6 0xcaa1b7c2510489) (w 0xabc1d9437184a6 0x11e21dbc4dd09b6 0x148412543cb87ae 0x934154830a8497))) (q (q (w 0x1bd2185c2cf0596 0x16bc23e43f58cc6 0x11f6298819a88df 0x1daa27ac1c103c9) (w 0xb1612985bd058a 0xff2281c25307f5 0xc5200ec01b003a 0x105a18ac33f04a2)) (q (w 0x1af4122441784de 0xe643d885488a43 0x85410445258482 0x93c34f45298372) (w 0x14fe35e88048a7b 0x16e02d805d0db1 0x12fa02ec3d708f5 0x136a2a2c1d310d2)))) (q (q (q (w 0x2ec3fa844b106a 0x152624a84850906 0x121424180bb0a89 0xa9421a45458fae) (w 0xce4195458b8862 0x111c20c8559000e 0x162c0e28143047e 0xa240c044198176)) (q (w 0x51425f8419085e 0x15142c581c503a6 0x106624284830176 0x180c2a2c0790bbd) (w 0x16861a480188ab3 0x2922d5c2d908cd 0xe341e245b180d2 0x194622484308b97))) (q (q (w 0x16a2331c8290489 0x1c3427245a989e2 0x11cc15584588cf3 0x1c54255445988da) (w 0xb8430e44a98952 0xe1430044ab85ae 0x1ac05246018706 0x19f6137841a80d7)) (q (w 0x15d609682e10ae9 0x11b233fc563057d 0x160c1ed4689888a 0x96a347c4ff0d17) (w 0x7fc0a3425b863e 0xe3431746a583f6 0x187a300c6010bea 0x125426d461f8e2e))))) (q (q (q (q (w 0x115e15784568c5f 0x1b1217bc48b05ed 0x10e430546018c02 0x136c22b84dc8d67) (w 0x1a7c35483b288af 0x1b1619987bb0552 0xc1e183823f0611 0xc2604080830019)) (q (w 0x118a369c2d5078d 0x1cec3f444638802 0x58c11d46d78482 0x19a437f416582ca) (w 0x1b1426f4669888a 0x102423646c589b6 0x1bce229886a8dd7 0x1be622981af0f95))) (q (q (w 0x1b1237dc3850ec1 0x1bf622986f9044a 0x136a381c84b09b1 0x12ec3814709888a) (w 0x114411084da8e07 0x51c381832f048a 0x1c0e20a84130976 0x1c36381872b1099)) (q (w 0x51c0d9884b08d9 0x128c26c47038e06 0x1c0e38687031096 0xda2386c2770c09) (w 0xbfc122471184ee 0x8a611484dc8e2b 0x109238bc26f0839 0xe0c302472582fa)))) (q (q (q (w 0x1ce613787c88e5b 0x1d2e0e2800b0669 0x4862f882110241 0x6023a5c3df0e95) (w 0x90c3c7474f80aa 0xc543ef829309be 0x2dc05a874f0312 0x10b412983df0176)) (q (w 0x964006442d80aa 0x10b602a842d0eab 0x1dce12c831f0019 0xf7c02a842d0912) (w 0x2dc05a8314885b 0x177414883190eaa 0x10b42c58251048a 0xe1c090429187be))) (q (q (w 0x19642e384cb099a 0x184c245833709ce 0x14c18b87d90906 0x181414983bd0092) (w 0x94412285cd0522 0x10b4218858b086e 0x1844129860307be 0x120c24f874a8243)) (q (w 0xa461ef85dd062e 0x91422583390f1d 0xf7c09087d30522 0x15640d1809e8243) (w 0x1832148c1a10336 0x151416082d908e6 0x482149c09f0bbe 0x12ec010412184a2)))))) (q (q (q (q (q (w 0x9142c581810282 0x9441ef8121092e 0xc543b98482862b 0xf7c2a4431587be) (w 0x2c24c81c4866f 0xf7c20c8121062a 0x14bc14844198242 0x1b1c0b181670526)) (q (w 0x5d40c68047028e 0xdba023c1490c06 0xf7c20c85dd0b16 0x91c2d08046831b) (w 0x1543e986ef04a6 0x5fc0a3841107ee 0x126419b8315031a 0xf7c0908419090a))) (q (q (w 0x10441fb81630a7e 0x1540bf87d3028e 0x12142ee8499031a 0xf7c09083150832) (w 0x111c2058244808f 0xf7c003832a8243 0x636405817f808e 0x712148c17f10dd)) (q (w 0x12ec25740bb8176 0x130405d84850bba 0x11c32a83df0522 0x714004832a8177) (w 0xc561be84de8527 0xa44149831f0911 0x11c21b7c04707be 0x1a7430344198dfa)))) (q (q (q (w 0x7dc17086030bd2 0x167c25a84670b56 0x66c29585270c9e 0x7404f85df0352) (w 0x13b41368273001a 0x1064306841d06de 0x2ec30984950c22 0xa4c24284890916)) (q (w 0xa440a381870316 0xffc0ba817f031a 0xf7c1fe81690292 0x20f204fc0470caa) (w 0x10c40238337088a 0xa4a05dc3df013e 0x12bc24283df008e 0xff40b4841d0482))) (q (q (w 0x116c0a280470caa 0x27c21880bb0b16 0x103c33140bb87be 0x162c02386550176) (w 0x1f5205dc3df013e 0x19440908147093e 0x19541fe81690176 0xf7c04f8431008e)) (q (w 0x9041218304808f 0x2ee11187da813f 0x51a090c23f0ee1 0x5fe0d98169835e) (w 0x183a0c5c1fb028d 0xa5c323418d808e 0x105422c426d847e 0xdf438584648523))))) (q (q (q (q (w 0xb5432c85d10b3e 0xa5e02480708527 0x912182c48b03bd 0xaac39a436f894a) (w 0x9ac39586c509ba 0x126024806e881f 0x1c82037c49b0f01 0x139c40f441989d2)) (q (w 0x116e274871a885b 0x762244c4f10da5 0x50414841d98486 0x125e273875e8523) (w 0x204224fc4f10ba1 0xeec14944a589e2 0x21c00380888527 0x2262788402810f))) (q (q (w 0x1f12201c3bb0911 0xeec24f448989da 0x12ee1de8764893f 0xa4a026c4e90099) (w 0x12bc242429389e2 0xf5c1f644cb8bba 0x14ae14582628a4f 0x14be1fb82670839)) (q (w 0x14fe303813d0bbd 0x10ba2d5c2d505b2 0x24a2e8c4310e9e 0xb6430b407780ee) (w 0x12fc30840938bc6 0x10b22f1c3ff0802 0x12a440146518436 0x100425a465588a6)))) (q (q (q (w 0xcfc13287288cc7 0x1b4e0d485de8d8f 0x175627385d50859 0x171c1b382f7099d) (w 0xbde2ed86590ad6 0x11e30780470c15 0xd9e0ff84110959 0x79a37ec1ff097d)) (q (w 0x1bf40c5470b8382 0x1d0c00c418b897e 0x18660a786188dfb 0x134e25f84d308d9) (w 0x105438dc40f08e5 0x1b1423847218366 0x1284122873588a2 0x137422887288943))) (q (q (w 0x1c6c20984a109b6 0x136c23484be8943 0x1024010471b8942 0x1c6c25181468e97) (w 0x128625081af0e42 0x1c6e1108225028d 0x125425f47218942 0x185c13b86248e9f)) (q (w 0x6cc20a84d28c2f 0x200a250c4a10e42 0x6bc250846d097a 0x12864258703044a) (w 0x17c225ec4ef0cc1 0xef430144d381e6 0x1d5627783c08e43 0x1d7e21b8275084d))))))))) (q (q (q (q (q (q (q (q (w 0x11ca23ec47d09c9 0xc6c196476585e6 0x1dce27485d8865b 0x129a3bdc1ed0475) (w 0x53c31c44a78662 0x1c9231cc19f0d02 0x14141b447818872 0x154e1c485528a0b)) (q (w 0x156e1c583890ab5 0x13fa1c5c38b0aa5 0xfb20f8c1f503e2 0x20c3654553829e) (w 0x1b2e1c183c68107 0x12fa3c1c28b10c5 0x214c27247898812 0x1ed614084328f63))) (q (q (w 0x16c04847c5888e 0x1344210836880b7 0x13a417086ca8123 0x1b2e17187708843) (w 0x13723b8c38510b1 0x85c27c47c9892a 0x1f561c2865e8fa7 0x11c435e82af0489)) (q (w 0x1d960da87648d7b 0x1f5e0fa814b03c9 0x5ec0a6814b05d1 0x5f433c47e382ee) (w 0x441ee83f08cf3 0x126c26e43dd8b06 0x2006222847087e3 0x1af2178c13d05e1)))) (q (q (q (w 0x14413146bd865e 0x10ca377c4350dde 0x1c520c9c1870326 0x5f4104471585f2) (w 0x1f2413787ba9007 0xbfc38748058e9e 0x166e2cd844285ff 0x162217fc2ff0f79)) (q (w 0xbf434f458984ee 0x1ef612383fa85fb 0x1792139c2730069 0x12ae25585e105aa) (w 0x1ed22f0c3830f5d 0x1694233444b8896 0x17960a786a68b4b 0x100a353c3ff0ff5))) (q (q (w 0x184a2bcc2d50af2 0x6dc2bd472d8e5a 0x185407985f28f5f 0x15a414d83688f6b) (w 0xa6e1c087770cbe 0xe0600380090209 0x5ca3fdc1c10af5 0x1cac08d415382a6)) (q (w 0x11b40ca84589017 0x3d407b84fa9023 0x207e22e81aa9033 0x51a410c499097d) (w 0x19520c3c16d030e 0x6cc38d4827844a 0x51411084569053 0x1b4e369860c88af))))) (q (q (q (q (w 0x177a417c17d0c75 0x106430945b38b66 0x17a409485f08833 0x20de22288369077) (w 0x17a2425c1ad028d 0x17ca426c5df025a 0x17f22f5c5eb0252 0x8ea2f7c5ef0252)) (q (w 0xcd2429c133035a 0x51441348558516 0x21a622285d0904f 0x11c2429c22310a5) (w 0x6d4361869b054a 0x9c401b486b85e6 0x190c24b863e806f 0x190e129883c8c7f))) (q (q (w 0x19fa31fc63f0c81 0x203a33fc57105ae 0x9941ae480f844a 0x1004336486f867e) (w 0x21ce129867490e3 0x89422684a9101d 0x6cc2068458889b 0x2ec11d44598282)) (q (w 0x68c11d44a98262 0x1bc620086f090eb 0x212a2d2c4010b49 0xee43b8484b8362) (w 0x209e25088268ee3 0xd9a226c1450899 0xeec3ba43678286 0x118e27684628777)))) (q (q (q (w 0x1bc2210c3b90841 0xe8c3ca46f189da 0x19560a286548747 0x1bea2f0c4eb0bc1) (w 0x13bc1dd46fb8772 0xef61de87108777 0x15e21d1c49b0745 0xee42f0457989e2)) (q (w 0x178607986988773 0x1aa426e87ef06dd 0x1a6621c863086df 0x1a3a1aac3550fc1) (w 0x10e43c086850d06 0x13616c804c8d07 0x181a342c39707a5 0x123c12545b38b66))) (q (q (w 0x82c3d08858891f 0x1cba347c5430ace 0x1dd618d87118e4e 0x1942026c1a90099) (w 0x17343c74651870e 0x1e56340860a8f03 0x17a42f881270bbd 0x1e862698604824f)) (q (w 0x138242cc1ed10e9 0x4bc07544e1886e 0x1b8407548758182 0x15602a88168dc3) (w 0x1cca2e2c5c50489 0x1d4c163823f054a 0x1bdc0c48868902f 0x182c1de86028def)))))) (q (q (q (q (q (w 0x21e61f0878e90ef 0x181243dc5cd0761 0x1cbc00c47218e42 0x184c369868690fb) (w 0x1a1e271860d0c16 0x6418d872710f9 0xca4191873690ff 0x1b2430643298012)) (q (w 0x170a39bc6090c1e 0x1f0a2e1c40109c6 0xe5c19d872f0ffe 0x170c24448818032) (w 0xa1e14383728913 0x167c2c686b70edd 0x170e271843908c2 0xdcc368830d0795))) (q (q (w 0x170c23082750b3e 0x10e42718401091a 0x16ea2e1c60f0c16 0x184424683cb0dba) (w 0x122235bc0190692 0x155c3324489891a 0xd041a385c48aaf 0x6417783490ccb)) (q (w 0x1ccc157857e8dbb 0x19c22bfc817049a 0x220e18d833907ca 0x1cba143c2870529) (w 0x1b8a3f5c3490fd6 0x11c4152837501da 0x14c428386810346 0x5f41ff84b30b82)))) (q (q (q (w 0x4f427180210ab2 0xf4c1a48611091a 0x142418684590032 0x1b44305872f0382) (w 0x184c24684b70b6e 0x138c1a585e903ee 0x1fbc00c83490c22 0x641a4872f0c1e)) (q (w 0x86c2f8402187ca 0x1cc4143800d01f6 0xd1c338888304b2 0x16e435584cd0e5e) (w 0xd2c2f481f7096e 0x183430584390032 0x184c308848d09c6 0x1e2c44187fe850f))) (q (q (w 0x183c1f28021050e 0xd2439783470682 0x15b441e40218032 0x16dc368847907aa) (w 0xc3419c848d096e 0x8440a87270c26 0xd1c1a0860f09c6 0xd2c2f481f70e5e)) (q (w 0x8600c83490c22 0xf2c186856f06e5 0x123425b85b70da2 0xd1c27187ef0c26) (w 0xd2c2f481f70e5e 0x182c00c83490c22 0x92a143c6090c1e 0x1b2412e82b9064a))))) (q (q (q (q (w 0xa642e184890d6e 0xfb42e980130e5e 0x7dc37a85b70b0a 0x100400c834b0bd2) (w 0x92e307860b07ae 0xf2c15d825d091d 0x10dc186842308c2 0x184c440878b067e)) (q (w 0xfb412380130496 0x163436886c10ba6 0x1bd42db85bf0b0a 0xf5c143860d0802) (w 0xd0430784e30c16 0x17a40fb872f0532 0x641a486110696 0x1422009c0210c12))) (q (q (w 0x1bd42db86d10382 0x15b4309830d0c1a 0xf8c00988150e4e 0x17a40fb80210c12) (w 0xd2c1a083470e5e 0x641a486110c1e 0xc3439f86128027 0xaac0fb83730f86)) (q (w 0x1cbc30885e90c8a 0x138c1a4834b0682 0xa52010c60f0032 0x704010424b8f56) (w 0x17a2009c0130c1e 0x8600c81f70276 0xdca12ec73d0031 0x976009825d0b4e)))) (q (q (q (w 0xa1e3ab83390cdd 0x97415dc2e310f9 0x11c2009c0190026 0x21cc36182a5080e) (w 0x17212ec69b06da 0x1b4412e86090382 0x17a40fb84b70b6e 0x64271834b0682)) (q (w 0x183c308848d0e42 0xc961f280130c16 0x123439085570e6d 0x183c30483d70c1a) (w 0x184439083250c86 0xc961f280130c16 0x193c1f6882300b9 0x167c2d185850da2))) (q (q (w 0x182420083d708c2 0xbbc30686430872 0x182c1f2832505a2 0x1234390801909c6) (w 0x176009860f0c22 0x1cca192c2810e5d 0xd1c192869b10ca 0x64192869a86eb)) (q (w 0x108e0a786488797 0xb1c2db82470b0a 0x1c8400c83250b76 0xdd430683cb0c12) (w 0x184424687210032 0x4c309805d0c1e 0x4c39080190576 0x190a02ec0190692))))))) (q (q (q (q (q (q (w 0x1f0a12ec3e504ba 0x91c3a982c7054a 0x1bd42db85850ba6 0x18241eb86dd0c1a) (w 0xf4c1a0802104ba 0x6402e87210c1e 0xd2400986110c16 0x6439088410032)) (q (w 0xd2438e40138026 0x4e02e80130032 0x79c00680cb0f59 0x122c24381b7016e) (w 0x16442a0864f096e 0x17a40fb84e30b2a 0x1f9a02ec0190696 0x1743b7860d0ac2))) (q (q (w 0xdcc02982750032 0xf84009831b06ee 0x90c3ff878f07aa 0x182c3088613052a) (w 0x6439e80130636 0x176009831b06e6 0xdcc02e873d0495 0x17600980190636)) (q (w 0x16341ea817d0851 0x12dc3ad85b70606 0x137c010848b0222 0x92c3ff83d309b2) (w 0x138c3058611052a 0x14c13a801900ba 0x4c18d837706e6 0x4c18d83730e7a)))) (q (q (q (w 0xe8c08140218032 0x8202ec2ef05c6 0x21fc00940218b42 0xa942b040218042) (w 0xce43cd41118d36 0x4441f086dd102e 0xf4c39783410692 0xc7c42f41118032)) (q (w 0x52400d800d03d2 0x193c25c83ff07f6 0x138c2ca85910a82 0x1e94309401b84a6) (w 0xa0c1ea801b0ede 0x21cc41e8275054a 0x4c390869b04a6 0x17a40fb872f0682))) (q (q (w 0xf4c1a486110696 0x6e010860d0032 0x1c8416382470845 0x7dc37a85b70b0a) (w 0xd24308834b0bd2 0x1a1a0f3c0210032 0x1e3c18f800d089e 0xf840f382830682)) (q (w 0x1834305801b0c12 0xd2c2f481f70222 0x1cbc00983490c22 0x1e9401087210032) (w 0xf4c39781e7054a 0x44400d86090c1a 0x182c00987210032 0x1c8400c88410042))))) (q (q (q (q (w 0x53c1f740138042 0x7dc30482470802 0xc942f4869b058e 0x183430884e30696) (w 0x1c841a4801306ea 0x1c8415d80210032 0x1bf4009c0190042 0x1a6c15186c28037)) (q (w 0x64177857f0043 0x44600d87210026 0x183432184890c11 0xdf430583e50222) (w 0x1a7c309860f0c22 0x640098721068e 0x1a6c39941118036 0x79e39782a3055e))) (q (q (w 0x1c8400c801305de 0xa8c3d9424b8036 0x1cbc00c80130d3e 0x44412583cb07c6) (w 0x6c00c8721068e 0x4460098019079a 0x76434d833910f1 0xcbc1e7872f104a)) (q (w 0x4c34f81110e42 0x1c84419801b0032 0x4c00c83cd0036 0x1e3c3a087b28497) (w 0xf3c009425d8b9a 0xfd42e942bb8032 0x7642f4824703ee 0x184400c834b10fa)))) (q (q (q (w 0xf7c304801b0e42 0x79c306825d07aa 0x4c00c869f0576 0x6c390824b0222) (w 0x641e68019068e 0x4e00c83490026 0x205200cc0790099 0x13ca00dc3410eea)) (q (w 0xa52026c0ef01e2 0x832088c2430632 0x10e421341d98f6a 0xfdc0b1829083cf) (w 0x742121c74b0812 0x14220e8c0bd0372 0x11143c9424b8f52 0x139c274864084bb))) (q (q (w 0x180c25d860a8523 0x213430342bb8c0a 0x139c10d87b0864b 0x18842f987b502fa) (w 0xdd6009861b0c46 0x4c079821b0a09 0x17fc3c885e68747 0x9dc1d143cb8026)) (q (w 0x18b43c885ec879f 0xfbe00983cb079e 0x139c31683cf0bfd 0x10e42e443cf87de) (w 0x4c148862b0bea 0xef4102845a87df 0x164c2b585c7084e 0x13a43b985db0cb2)))))) (q (q (q (q (q (w 0x1d821fac0130872 0x1ebc17b44238026 0x17341da44618026 0xed63ef83df055e) (w 0x1dda23cc0f308c1 0x15a41d185ff09ce 0x134c13b83bd02fa 0x139c23043a38026)) (q (w 0xe8c2fd863d0436 0x1b342f843a389a6 0x8fc12083b0877b 0x10a43cf83648483) (w 0x150c13b817d1006 0x1186009858d0ace 0xb5c03c867f078d 0x9dc28240798026))) (q (q (w 0x53c29681a08913 0xabc43d448f8026 0x16d225bc7df07be 0xf543c044bb8552) (w 0xaec2c7830d0852 0x182c1be817d0eee 0x180c30582770026 0xaa415787328577)) (q (w 0x138e0da84ba89b3 0x11e21fac27707e9 0xfd430644798436 0x18ec417848887eb) (w 0x1acc30644898026 0xf3c1ff87488a5b 0xe8c314817d07de 0xf341be83b506ea)))) (q (q (q (w 0x17f21bac34b0692 0x17e41e584010e66 0xa421d1c4790bfe 0x18aa148c3a30e66) (w 0x139c0fb88710e66 0xa4431685ed0c4e 0x21243978375055e 0xf341a4834b068e)) (q (w 0x18ca148c01306fa 0x13ac15d43758d32 0x18ea15dc2910c0e 0x18121d1c49f07ea) (w 0x10e42c442bb8576 0x138c1928760876b 0xe8c1e5c01306fa 0xcbc1d8837d0c06))) (q (q (w 0x18141a8860709d6 0x183215dc2910576 0xf3630183a3893e 0xf321e7c49f0c55) (w 0x181a1f7c6070e66 0xf2c1d143f58522 0xdf41a884eb0c06 0xabc25b83ef07ea)) (q (w 0xa4412083b10552 0x184c15d837d065e 0xa4600986588483 0x176c34b83c50c0d) (w 0x1f641d942bb8026 0xe8e3ef83df055e 0x18321d8c23f0ab9 0xeca1e5c60305aa))))) (q (q (q (q (w 0x20ec0da84bb068a 0x181c35782bb0b66 0x13b430642bb86fa 0x134c10543df8c22) (w 0xec41d184d88417 0x9043f686068763 0xfbc1df82ba87df 0xfd624f85fc8577)) (q (w 0x15a4200c4d310ed 0xefc35880130eee 0xaee1f7837d0576 0xdf43b087cd0649) (w 0xcbc1ae826f0ca6 0xefc3578013077e 0x9041d7865707de 0xfbc1be83cd0576))) (q (q (w 0x1a5c1e583c08577 0x4c1df86b10bb6 0x9041be83b30762 0xaec1f783bf065e) (w 0xebc41883cc86bb 0xdf41f782bb06ba 0x141215dc6050482 0x17dc30b80f302fa)) (q (w 0xd7600983490c62 0x15c4283846103b1 0xf140ecc17d0afa 0xec6009861b0bd6) (w 0x17ec1e6c0f30d1d 0x766009857103b2 0xf141e082d50bdd 0x12221d8c0130762)))) (q (q (q (w 0x13c430e85fd01e6 0xd7425081d90762 0xedc108835106fa 0xd241208495065e) (w 0x12841e741d98576 0xdf40ec86150c4a 0x1eec12082bb0692 0x76615d834d0482)) (q (w 0x4c3da868f0be5 0xfd400983cc86bb 0xf2c1e1435d86ba 0x4c1ae85711076) (w 0x12541a484a10c0e 0x43a1aec21106a2 0x9f405e8249009a 0x165c2cc855f0a3e))) (q (q (w 0x16a42bc81850882 0x146c2b186c107fe 0x15f42b885770e9e 0xb54201815503fe) (w 0x203c110862b028e 0x17d431381290942 0xd7430a86250bda 0xecc1db82990422)) (q (w 0xcbc260837d0746 0xd4412084950692 0x4c0ec841f0576 0x90415d834d0f76) (w 0x2f61d78656809b 0x1d8a087c0130bad 0x1c3430541298026 0x76630f862082ab)))))))) (q (q (q (q (q (q (q (w 0x90632886e90b39 0xf1213ec0130791 0x4c1b442998026 0xd7600983648577) (w 0xf021b2c013078d 0x4c1b543698026 0xafe00982be86d7 0x1d42160c0130581)) (q (w 0x4c24b43a38026 0xede00987848763 0x13921e0c0130cb9 0x4c3bb43c38026) (w 0xf1e00985da878b 0x83a1e4c0130bb1 0x4c252420f8026 0xf3e0098660879b))) (q (q (w 0x197a1f7c0130ae9 0x4c3be43f58026 0x110600985d48807 0xbda230c0130af5) (w 0x4c3aa42f78026 0x125e00984bc8913 0x19e2048c0130121 0x4c3ea44a58026)) (q (w 0x11f6009847c896f 0xa6a25ec0130bc9 0x4c3d8429b8026 0x138e00987fa89b3) (w 0x18fa272c01310e1 0x4c2e545058026 0x150e009866c8a37 0x1fc22abc0130ef1)))) (q (q (q (w 0x4c2d2455d8026 0x10540ff84ac8027 0x11c220ac4a10286 0xf82256c4490326) (w 0x9d41ae455f8892 0x158617387f486bb 0x66a2b1c7bd0581 0x104c239456782b2)) (q (w 0x112622486ea8827 0x15a6074872b0149 0x2922b7c3590d3d 0x83a2bac11b01ca) (w 0x9943ab457782fa 0x1c0c308457984d6 0x14f629e87528af7 0x8aa2bec1c103d5))) (q (q (w 0x1114362422b88a6 0x10bc15087928aff 0x161636083c8885f 0xf1223cc38708f1) (w 0xbcc238446f88de 0x16463a283c88b1b 0x11ca2cac3830531 0xbe4052459d881a)) (q (w 0x7ec41042f980d2 0x168e2c983c88b43 0x10e427482910efd 0xc00080ce8b4b) (w 0xb3413f886c8003 0xd92001c6770596 0xe1415d40cf85c2 0x4443a682448b4f))))) (q (q (q (q (w 0xbc6178813d0eba 0xfe61fc84070599 0x1842203c2770b21 0xe341fa45738ae6) (w 0x3cc2d3459189d6 0x16a635e83d28b4f 0x1542201c48d0805 0x209216dc2db05be)) (q (w 0x99616582cd04ca 0x10a200dc3470035 0x70410742df8b46 0x10a6186836a841f) (w 0x28c052804300e1 0x1c614586ee8087 0x15fa051c23f0cad 0x1ca22a8c8011072))) (q (q (w 0x292138c0eb04e2 0x1cac35e457f8272 0x183427886068b47 0x4d609a83528b6b) (w 0x10ca14bc2a7052d 0x1cb430342a78512 0x12ac04986328b73 0x12ae27586128127)) (q (w 0xb3216cc2d90581 0x212166c2cf0542 0xe743f7401d803a 0x16fe3f58684859f) (w 0x170624d8319090d 0x4e40d881fd0475 0x146e275851a8b87 0x1652067c4f1019d)))) (q (q (q (w 0x84c0e8459589d6 0x13ae275855683a3 0x1392009c4ed0025 0x7bc0e844e589da) (w 0x7be273840283a3 0x6a201c4f10ab9 0x7e40a3401b8692 0x210c16544e783fa)) (q (w 0x86417544ed8c8e 0x13c6110884e85d7 0x13e025804f022d 0x155e30386af0531) (w 0x10bc238818708d5 0x184a0c3c58b088e 0x1814303842f8aaa 0x40402281228abb))) (q (q (w 0x7dc1e04045820a 0x17262dc83f48203 0x1842255c4ab0c0d 0x9722e5c6090cc6) (w 0x7dc1f74187830e 0x18442f4860d0bbe 0x12ba1f7c6070c12 0x34443a43318662)) (q (w 0x17262e486068b9b 0x472114c49d0451 0x1cac42b4045808a 0xb4c2ad45d3865e) (w 0x17a2169c29904fa 0xd242b9455b8696 0xe4c30284790ae7 0xe942f8869f0c26)))))) (q (q (q (q (q (w 0x9060e082408bab 0xe4c30283490c22 0x175430783a50be2 0xafa1d2c69f0c26) (w 0xc4021427784ee 0x114c38740318362 0xafe0be84d88087 0x96a2cec1b30b39)) (q (w 0x1ec24740098012 0x19d42ac425b82f6 0xaac13445d580e6 0x14e420942698dd6) (w 0xeb41f842ab848a 0xa8c34d804c87e3 0x104e22884df073a 0x20fa228c6c30099))) (q (q (w 0x127426e84510636 0x10c1fd86b9028e 0x91441882510816 0x5a2021c40f0826) (w 0x5f433d416988b2 0x20242bc82448827 0xd661ac839288a3 0x97622287b704b9)) (q (w 0xf3a139c17104e5 0x119a096c2d7025a 0x1b6c2e544598b0a 0xaa4151878688cf) (w 0x15e629c88168547 0xa3e14780550865 0x161615482af08e9 0xa0c030805500ad)))) (q (q (q (w 0x14ba02ac0810e46 0xf4a030c3f702de 0x1e9c3f3416f8d96 0x135424345cb8e5e) (w 0x9a43fa44d5906a 0x8439c882484d3 0x860268253058e 0x12b40c045d78e56)) (q (w 0x12b617287c50502 0x121c1f980b5067d 0x9c03b43f38906 0x1de3ae8352804f) (w 0xd4e090839306a9 0x15d2038c07110a9 0x4ec0b7412f825e 0xb8e171882c82df))) (q (q (w 0x11ea241c1f709c9 0xc4423f44c5898a 0x16642798537037a 0x1174221859b0b2e) (w 0xf4008818502ba 0x149c0d0847d04be 0xf2433583c30a62 0xb7c14e83c50b5e)) (q (w 0x86c220401187ae 0x13a410d846082bb 0x138c1b0846e8343 0x6f624681c10882) (w 0xb9c1668069002d 0x97e2a4860e802f 0x70414ec3030c1d 0x125c30342cd836e))))) (q (q (q (q (w 0x13bc13e43038c22 0xc461cb853c84fb 0x1aba220c7ed0fcd 0x1cd2221c4ab0942) (w 0x16841f2423f847e 0x12aa24bc4090486 0x13a63f684ab8ae6 0x172a1fbc3d507ed)) (q (w 0x110e22184ab09d2 0x12ae23887cb0d89 0x16d2200c4010c09 0x1da274c3490886) (w 0x1de09e835705fa 0xbf6274844307bd 0x16a21abc49d08ad 0xd52180c1b50602))) (q (q (w 0x1a4430743558276 0x49415e832487bf 0x15440d785d0857b 0x243074443888a) (w 0xc461d383108013 0x156222bc2fd08b1 0x86c309449d835a 0x14b2274c5f100ee)) (q (w 0x11ec30983d50ba2 0x10dc25f848b0946 0xf2c22c846507fe 0xbf408786cf0c1a) (w 0x7ec09a84598c0e 0xbf4148859f0382 0x11842748458826b 0x7ec148859f0382)))) (q (q (q (w 0xfaa0fdc2fd026a 0x128c30384db0796 0xbf430680770442 0xd6c16a860680ef) (w 0x7cc0af85e908ae 0x6640bb84f5027e 0x1dc309821b0412 0x17c40fd80ef09f6)) (q (w 0x180c03d807d0c1a 0x167c2808507026a 0xa440e0810f0786 0x68c0da82fd0392) (w 0x1de2ac860f093a 0x108a09ac48b0e11 0x57e17e81010e0e 0x183a0ccc31b0c1d))) (q (q (w 0x126430741c38386 0x7ee242860e83e7 0xf9216ac4870c1d 0x1204307431b88ee) (w 0xc8e23b832286b7 0x183a14cc2fd0531 0x126c30743e5892a 0x116617e84b887d7)) (q (w 0x12d2230c2fd0965 0xc5c307448185fa 0xc6618c860e862f 0x183a190c3210c1d) (w 0xbf4232431f863e 0x121617e84d088cb 0xd92243c2fd0999 0xbf41b4436585fa))))))) (q (q (q (q (q (q (w 0x125617e84ce86d3 0x15320e3c477038d 0x1c7c307449988ee 0xf8e23b83e28937) (w 0xeda211c2fd0845 0x1f6430743b785fa 0xa4617e8290893b 0xf0a1e0c2fd0781)) (q (w 0xbf408743c385fa 0xf1617e83c4821f 0xf221e3c2fd078d 0x177430743c985fa) (w 0x1be037860e8947 0x183a259c4771029 0x75c30744b590c2 0xf3e17e83ce83af))) (q (q (w 0xfd225cc4cb0c1d 0x11dc32a43f585fa 0x1336317860e8997 0x183a1b3c47706cd) (w 0x183a17bc2fd05ee 0xbf4048432d865a 0x129617e84a48123 0x183a267c7c90c1d)) (q (w 0xcdc30744d1900a 0x12de17e84b6866f 0x12f223ec2fd08f9 0xbf414d44bd85fa) (w 0x136617e84d88537 0x1412271c2fd09c5 0x11dc22644e988ee 0xdbe23b836e889b)))) (q (q (q (w 0x1782277c7750c1d 0x11dc413450585fa 0x14f617e85428a4f 0xb3a2a1c2fd10b5) (w 0x11dc19442cf88ee 0x4ae095860e8653 0x183a03cc2fd00f1 0xbf4247404d809a)) (q (w 0x446088860e891f 0x4a22a4c6730c1d 0xbf423c412985fa 0x11dc0ec44798c1e) (w 0x105623b841483b3 0x83a178c2f10c1d 0x1684307420f85fa 0xb7e17e82de8a9b))) (q (q (w 0x1bea203c2fd080d 0x11dc253457385fa 0x15d623b85be894f 0x183a237c2fd08dd) (w 0xbf417545978b82 0x13c6278860e85d7 0x15da114c2290c1d 0xbf4080457785fa)) (q (w 0xb4e17e82d28203 0x96a2ccc2fd0b91 0x175c307425b85fa 0x10e021860e8b37) (w 0x183a1f8c3f10c1d 0xbf415f40218042 0xfce1f9860e857f 0x119a26ac4d50c1d))))) (q (q (q (q (w 0x174307446785fa 0x4b617e812c80bb 0x6f2008c2fd0021 0x214430741bd85fa) (w 0xd5e1ab860e85fb 0x121203bc47700ed 0x2441064477886e 0x24607983870436)) (q (w 0x1834303866708c9 0x182c35a872481e7 0x41408f420d8c12 0x1cc3494105815e) (w 0xe1e0e083b6823f 0x5722d0c1c10aed 0x6dc16a45af871a 0x16fe42488468b6b))) (q (q (w 0x1aa21c1c38307e9 0x2cc2a445c18df2 0x1bcc29c87150e76 0x170426f818f0f96) (w 0x63e293845300de 0xfac29c87d10e65 0x137c26d804d0b36 0x63c11284530996)) (q (w 0xf02229c4a1031f 0x20a438444cb8916 0x7f40a344db8d12 0x168e0da85a28b37) (w 0xc9205ec0bd0b66 0x182205ec0bd0b46 0x99e0a4814f04ce 0x99c0f2885908f9)))) (q (q (q (w 0x7041e1854102fa 0x91411381250636 0x99e30583ad075e 0x53c30487690041) (w 0x9b443b40218292 0x3c174803901ee 0x1b7c0f281e900e6 0x15042b581a7034a)) (q (w 0xf0c1e3847d0a62 0x7b4305817d0c0a 0x5f423e81a30476 0xdf409280210c16) (w 0x914306822704ce 0x2f41d083ad075e 0x12f408f80128043 0x8ec26881a30c22))) (q (q (w 0xc341ae4039844e 0x32c13586c7058e 0x93401c81ed03d2 0xf1c2a0856b009a) (w 0x634304814f0786 0xe84302837d024a 0xeb41d782450c1a 0xc8c05882708073)) (q (w 0x32c06b87590bd2 0x53c27a81eb03da 0x91409283c30a82 0x5940a840b18382) (w 0xc941fd86030106 0x9ac1a7826f093e 0x2c43048251024a 0xe4306824506fa)))))) (q (q (q (q (q (w 0xe841d680bd0042 0x181c010c227075e 0x20ec30340398756 0xe601c87ed0107) (w 0x16cc34f85b30242 0x47e2b780388163 0xe7421986450061 0x18140ba860b0732)) (q (w 0x82c10484a5028e 0x84411284d70442 0x114414986028063 0x1294302860b073a) (w 0x4861e185070416 0x180c22584510765 0x5d4303832f0526 0x4242bb820f0c16))) (q (q (w 0x7e411d81a30242 0x141c01886070be2 0x2f40e0860d0786 0x49401c80b1023e) (w 0xc6c03086088213 0x13d42268149029e 0x6b411d81ed0402 0xc42e18109028e)) (q (w 0x7041e185410a0e 0xe4092811f017a 0x2d419640318162 0x1860eb829d0256) (w 0xf3a058c48b0b69 0xac07540b585a2 0x2f635583c48057 0xdf41fa410988b6)))) (q (q (q (w 0x486098811a823f 0x115a095c6d301e5 0xd1433a416587fe 0x53c2be41d7867a) (w 0x82e08785010c12 0x484405869b09aa 0x19414181310232 0x94402581d684a3)) (q (w 0xcec06f83510cae 0x94600380d50196 0x89c41a874705a9 0x112133c04d008a) (w 0x26c15481b10fb6 0x12c0328853013a 0x88c22a409d81fa 0x9b602282b5044e))) (q (q (w 0xda41ba81ef0c69 0x9b41be87bb0c26 0xf8c1e38697086a 0x20f2136c093060e) (w 0x14415782a70636 0x11410884e284df 0x194133826d04de 0x14407e805301da)) (q (w 0xd2c1a88131013a 0x14e32b834f068a 0x5d429886d30339 0x21c2ac80570786) (w 0x194090834f104a 0x6c42bf40578cae 0x87c111814700ae 0x19402981191016))))) (q (q (q (q (w 0x37c07180e10cae 0x354098833d0676 0x67a029c251000e 0x159429882c10c32) (w 0x13202bc3c70786 0x7b406e8045070e 0x111c32b409d8196 0x8ec113876d1022)) (q (w 0x37e09881fd0366 0x10cc0ba848f0c11 0x12e2070c4470512 0x156407083e10416) (w 0x10340b8865705f2 0x8ec113835101be 0x50c0fe81b3038a 0x3f402640df8262))) (q (q (w 0xcac08c81230932 0x195c1a7841b00ca 0x1c234833d06a2 0x19409140e18186) (w 0xd3c06186570ba6 0x12a40d7814701c2 0x272070c0bb0262 0x139c031811901fa)) (q (w 0x37c05d80e101ba 0x354098825100a6 0x1aea003c0cb000e 0xc6c1b640538abe) (w 0x13cc10987d280c7 0x70407880ef094a 0x2760a5814d0b42 0x35626787f70999)))) (q (q (q (w 0x376375849702d1 0x1a6c23882a50cad 0x38641587f481bf 0x38e1cf80fb0239) (w 0xb0a0b4c28b0a91 0xfd20d7c1990516 0xb8c397420b88be 0x99e395869a84a3)) (q (w 0x1c54238426d8cde 0xde443180fe84df 0xcfc126800881ff 0xcbc4374009863e) (w 0x1f403d84f28507 0x1f61f0806080f7 0x7ea12ec25d0cd1 0x9740c342938916))) (q (q (w 0x8261088208830f 0x1efa013c02700b5 0xf4a02dc371061a 0x4a212ec72f074e) (w 0x2c41db412986fa 0x2c00340b18782 0x98e1468262800f 0x177c30486f10c21)) (q (w 0x199c20c429d8c1a 0xa9e306860b0da6 0xa34163826b009d 0x1b4a027c33904c6) (w 0x13c1bd40818102 0x2024276404f851a 0x12c028828d0866 0x16443094051809e)))))))))) (q (q (q (w 0x182131c6070be2 0x1441f0860b0b42 0x12c2de804f01da 0xdda025c28d009e) (w 0xa3c256404f8332 0x14ea028c2e5088e 0x1f94242428d8852 0x137c2dc428f85a2)) (q (w 0x57c2f442b586fa 0xb0e1f4847a8583 0xe4171c7050201 0x20ec1d886130d2a) (w 0x84171403983ee 0xb961df86111076 0xa0c30484b50221 0x6dc065871310de))) (q (q (w 0x15040cc82d50162 0x1f341e540b18786 0x2c42dc848905a2 0x14f42b8848b07fe) (w 0xc9417282910202 0x184401c81f7077e 0x122c058872c8507 0x180c1df8101093e)) (q (w 0xb96306861103ee 0x2c42dc828f0911 0x15c42e3848b07fe 0xa44080853d05ca) (w 0x89c34a80bb0362 0x7dc01c82830422 0xefc192883b0c22 0x73)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,152833727062027),(1,8523382166934332252302),(2,218254266155014),(3,10537328779),(4,1035938425281339506),(8,307043890381960378622180409382),(9,544997684231667760),(10,515043509127709532471063355532),(11,62569475050789542951002254),(12,563012083009576977),(13,139103993340123),(14,1040455768401371274),(15,1085484072322023622),(16,9335061429120135864353),(19,3033010250484760710086934307056586841747759118),(20,55616491349509745386070151),(21,55616823422429918951276679),(24,1139532212229529633),(27,92369178402950),(28,9150512885652569464857),(33,9335137995815051034738),(34,66498963705985443386523794),(35,15503081578),(36,111611974123661),(37,14698537099),(38,121510666289266),(39,120960977158258),(40,132506923425997),(41,74962293182703257513205928),(42,936862535705043083),(43,8486430059414795190286),(45,111834161660488582295347250),(46,9335106467318923386994),(48,15168397426),(49,1053969320290599027),(53,62871706577759590912499848),(55,1139540462795399282),(56,129207784661199),(59,9187406389748276551695),(60,3579082724901046714385),(61,213860313350159),(62,128658297282674),(64,1080977719620100145),(65,123155772538913),(67,13825605775),(68,13577312604388663763017),(72,114860719424487788259270685),(73,1080987069696835665),(78,63229099565085),(79,1080981022584717456),(81,1646745),(87,8117414157133615882380),(89,8265082710607321956496),(90,14026547232),(93,12684951709),(94,381),(99,544757697290793403921059741836),(100,121508719665298),(103,12987016787981905428497),(106,139104932561010),(110,9298280541963820024039),(111,8892371089405028728985),(112,136905372786895),(113,66196068168295132548989075),(121,13577884625315765780528),(127,990912328102019210),(128,8121122841),(129,123709286916303),(130,66498963705985443386458250),(132,563012083009683516),(135,420),(136,8634067138824910782578),(139,986403230916870298),(143,121502545084448),(144,8117274542246364086412),(147,85772108693537),(148,121502142447642),(149,1657456619301240940),(150,53331615752209),(151,544756487922148345432622899340),(154,1139543212648005749),(159,222104838832168),(169,70126183868681498328629382),(170,128657490829387),(174,563016481593065501),(175,9334899244553942073369),(178,128100688592944),(180,1058466873409658994),(183,123709823770777),(191,16174710961),(195,9335137998015014060238),(197,136905574121644),(198,15772475506),(199,139104865886381),(201,129206173704365),(204,14698569842),(208,563012079183962138),(215,1139539913039536242),(222,563016481593057340),(225,99517816004722),(227,12013682803),(232,1878064819844915225),(233,12416606354),(235,113809722368142),(236,9298276019114752237646),(243,13356005721448724906026),(247,563016481593196636),(248,224858248519724),(249,136905640812658),(253,134155586650226),(260,172636009545770),(261,4169455106350230413344),(262,1630431723404550252),(263,7717863450),(276,1139531664151781490),(277,1139543211641249949),(286,220457719136328),(287,1139543210634739888),(288,563016481593057309),(289,9298280541963685781730),(293,916142128071627735384957280306),(296,129207717454022),(301,6912860171),(302,139103322112160),(303,1139547610694828146),(305,1135030261869314080),(306,121509995208846),(307,127008425763018),(308,136905372786864),(310,8671010166568029642954),(311,1085497266796888209),(312,66800678634040638034854036),(313,128102769434758),(315,12322906976431257542670),(318,1585333595798110240),(323,1058466873409667279),(326,104580422126690152271659034),(328,413),(329,124256760275058),(330,8634067138824709456076),(331,111611974221965),(332,193520556802080),(333,436899196801646618),(334,13577920662914649423969),(337,121509928083591),(339,13577938677313427341409),(341,9187564032779678744752),(346,1062972671993020509),(349,1558296054712582170),(350,8892339553210977157153),(351,7181139994),(352,9334899261597983449120),(353,111829918476949987696984103),(354,127007485771918),(356,203417436708962),(358,15168397363),(359,9335169526510470668403),(361,15054128499941815476256),(362,134154512908402),(364,12322933991431280402446),(365,1747449987371507729),(367,58830449360938),(369,1139531664621248537),(372,229707772936142854),(373,1711436585663029293),(376,8634089657373205602418),(378,74962293209726507833467080),(379,53801811172330366824841242),(382,1139540460714762354),(383,76473450484245341574242449),(384,132506251952273),(385,136354474885152),(386,6936804533563976482933),(388,113809252556943),(389,72543814313632103021019278),(392,76473192207307015183794383),(394,139104060145757),(395,14295916658),(396,120410819158130),(397,15705333875),(399,14161174642),(400,120410684416114),(402,123155504037921),(404,981898528287678579),(406,120406859235442),(408,138555110105268),(410,129207784521866),(411,1139547610694869106),(425,1085491219952566425),(426,132506252443801),(427,1139542662825025650),(428,123709890977945),(429,134705409843314),(434,1585320401323032608),(435,1135044010798555251),(436,193520556802128),(437,1558295504352788506),(438,127008761307302),(439,626472622171535567917967384691),(448,14631002247),(449,563003285842821152),(453,1824026575072108616),(456,37480131907821365445066780),(457,123709890977992),(463,121510733349021),(465,1585329197751205905),(466,15101305032),(468,1139543210634641553),(472,68727597850680),(474,13356005721448725045327),(475,3758506006),(476,563013731606028348),(477,12987052816778052313120),(478,1414216053290786842),(480,8121122872),(481,432),(482,416),(483,428),(484,424),(485,131955220553809),(486,4169450602747650113553),(487,6510215200),(494,1010267275124060900622499700743),(495,1139547609016713330),(497,15436898419),(498,139104933027954),(501,139104664330354),(503,9150666050929377345680),(504,1139527816330846322),(505,9003060573691125588082),(506,53332488618016),(507,127558852329571),(508,70126220951338424833982641),(512,12766200861180407545948),(513,62128917176352),(514,37783396483989687744757812),(515,486447589735653418),(519,16980254908),(521,166033437286448),(522,136905372278899),(523,136355549880550),(528,106390084321065885076029457),(529,6510313504),(534,14020088512500852293692),(535,138544975405088),(542,37783101318056363772248104),(543,9335151511563212128460),(544,139104395993248),(545,1139543212648317116),(548,9187564045425672847533),(549,1139539912234213546),(551,114363102011527),(552,129207314800844),(553,16980517037),(555,62129386946608),(556,206716307046456),(560,206716307144808),(561,13577348635934797389872),(562,1657386792527724592),(563,113648325319807451179917368),(567,63779392602162),(571,1711498158918041660),(572,68727127891997),(574,3221569574),(576,1693419988130267192),(577,66528037625881),(578,1711436585126035516),(579,1711436585663037500),(583,6912557070),(586,1711436585662906428),(589,120410080493682),(590,139103389261938),(591,62128917282895),(592,16980582641),(593,124259109585010),(594,7181140018),(595,138555110105203),(597,1139543212715114672),(601,76473708734155476956676211),(603,436899197002973213),(605,132505983885488),(606,6912606222),(610,111830250518345513156714546),(613,16442662968),(615,1139547609687883890),(616,9335174000970690699378),(617,10469728283),(620,4026875930),(621,1139544862318485736),(624,1139544860908814445),(625,7718010906),(626,66528037625912),(627,12416549017),(628,9298276037806315667512),(629,68725986557981),(630,1067469673812541582),(631,129207717552242),(632,139102986346610),(633,213856219643910),(634,170432020283430),(635,216055242899462),(636,213308745809960),(637,222652312666118),(638,224851335921670),(639,224853617901608),(641,127558852665510),(642,436899197137190941),(643,3547451),(644,13651153631026661179442),(648,3514641),(650,3318039),(652,3318043),(653,1585335794820972573),(654,216057524879400),(655,218256548134952),(656,132505379897520),(657,3187043),(658,1139531116543705242),(659,139104395567219),(660,172631714603050),(661,1058466322848104590),(662,131957099831405),(663,9150666051479267508390),(664,3547439),(667,218258695880776),(668,132505379938511),(669,124258908258418),(670,8121024568),(671,10805313552),(672,3547447),(673,1711436585126035485),(674,9664323599),(675,1013431426891784399),(676,120960977551474),(678,136904768397426),(679,3318091),(680,1139543212648005808),(681,196819561537634),(682,68725987041312),(683,1585403423309398048),(684,13825605647),(685,1843224),(686,138553499271200),(688,136903225106577),(689,100953866267494516076961806),(690,3514703),(691,1360118426768850985),(692,66799977621737040052887692),(693,3514715),(694,1085496717980950733),(697,53332421115933),(698,9335065932174168686707),(699,7181058074),(700,614091105900292572029103235270),(701,139104395559032),(703,7674638252319962136712),(706,1085495068377850032),(707,3449191),(708,1630362445917413455),(709,129207784546474),(710,1085497266461343889),(711,3416427),(713,3481963),(714,1585335794821455904),(715,1139531116543623282),(716,1135030266030063648),(717,101716906573977),(718,132506654998697),(720,7718395930),(722,563013732679901244),(723,1558298803491651613),(724,1085491219214500000),(725,88518270001231),(726,3121523),(727,563016481593106461),(728,62871706577752443885592712),(729,123155772473377),(732,138553499271261),(733,1693419988130340967),(735,15101190301),(737,103365435662481),(738,76473708761179823500034248),(742,6789108968389117878408),(745,132506722214088),(746,116561521278991),(753,1098979471732318311),(768,1135030266030686301),(796,1360215745761771534),(804,13208413754460270542886),(805,94017909022854),(806,1058459725644046478),(811,1671321),(813,3088695),(818,9335169526511209029840),(819,131951059804241),(827,116562259992721),(829,166033168400426),(830,136355080093864),(832,166033436835854),(833,63145794622824019616750662465285308460),(834,1139534415481405600),(837,224308023312483),(838,139104396075209),(842,12684861564),(843,3514721),(845,127007553347786),(846,139103322103961),(848,1139531116141191322),(849,1671288),(850,16711622828),(851,132502963167313),(852,139103053766856),(854,114363102470286),(858,128650578813027),(863,8855446075509857976462),(870,1414199009651957786),(871,3449203),(873,16107307057),(874,120410684883144),(875,9298244509318174744777),(876,1918659564040838266886),(877,138555109056627),(879,166033436753934),(880,455612715245090992391564951686),(882,1693419988130209817),(883,196819494387782),(886,1058466322848465038),(891,1139543212648317117),(895,1139544862318485724),(896,1139531116342493384),(901,170432020283414),(903,1085497268072218825),(904,129207717552338),(905,170431214977074),(906,132505379938449),(907,136355549880488),(908,1058466323049865370),(909,16980091048),(913,114363102093451),(914,199018853261410),(917,1810641),(918,138553095626845),(919,1843404),(921,9150670557827942711496),(925,132506252378321),(926,123709756661963),(929,15101305051),(933,1121528813870399656),(939,1058466322915647686),(940,14094508182),(942,123709823754385),(943,1630433370859986986),(946,132506722099345),(947,563003285842837578),(949,127007687565462),(950,132506990739625),(952,1558298803491717149),(957,103365905481785),(961,1058466873409659027),(964,1121530463808970936),(966,1058466873409683661),(970,166041959661582),(971,132506990280809),(972,1139544861982859464),(974,13893165158),(976,14631010331),(977,127558852591655),(988,139104060407965),(989,139103053611165),(992,132506990542993),(995,132506655146185),(999,132505110978665),(1003,170432422887465),(1006,1139543212648169617),(1008,1085491220020101280),(1009,3422904359),(1011,132506252443808),(1012,9298244509318174605513),(1017,1085496718383489169),(1018,2040012),(1020,139102986149997),(1022,132502963200081),(1024,1139543212648169648),(1025,172630506700850),(1027,127558852821199),(1028,129207314849999),(1030,32039633624114613744893962),(1033,986399382491603098),(1036,222657211752454),(1037,1040445877025063113),(1038,11275657359),(1039,91882384153824787821821968),(1042,14832722120),(1046,1058460275534569670),(1048,139104396075212),(1050,12685041810),(1051,1139543212648358057),(1052,1139543212648112304),(1053,85772108308513),(1058,15100780689),(1060,15101304989),(1061,12081045649),(1065,101166680875153),(1070,113809520967815),(1075,70427603630808318149271692),(1076,1139543212648317100),(1077,8892384612849033011345),(1081,127007821783182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259379,get4 s2259379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c618e80fb0e31 0x13941ff87650c19 0x117423e42838a7a 0x13d4023817d084a) (w 0x140c30683d50292 0xffc3048765100e 0x14f414185410b26 0x7dc19283c30792)) (q (w 0xe61df80390c22 0x158422780370149 0x7fc3528067035a 0x20b201bc125064a) (w 0xff43fa831b05ce 0x5240a7860904a6 0x35c0f541ff864a 0x150406bc1c109ea))) (q (q (w 0x11da0ffc1ff0786 0x10cc10886950b72 0x8ec05882810896 0x12f436f81a30c16) (w 0x15403983090302 0x182442982e7002e 0xf0c29882910b8e 0x70c0f982d480ab)) (q (w 0x18240a780548163 0x29443381670a06 0xc7c05881470362 0xb9c03480170612) (w 0xdc42981ff0fea 0xefc09283251076 0xffc2b140178072 0xde1e384570aca)))) (q (q (q (w 0x68c0a381650a99 0x52401b40558c1a 0x12f42988609033e 0xf2c02a80770786) (w 0x8ec15e81a30c1a 0x5c30180bb028e 0x1a9409283bf1076 0x53c06b40178072)) (q (w 0xd9c1e186090a82 0x183422e8486806f 0xffc25f87f30916 0x182c2c583d507da) (w 0x12f424786df02ea 0xf0c29882910b8e 0x1560a7810f0b0e 0x12fc302848b0771))) (q (q (w 0xaa415081710a92 0x169203bc0a10136 0x11c30684bf0916 0x15430482690822) (w 0x1a4092807700e6 0x1fd441d83bf064a 0x8441138695006e 0x1a9400b81b10476)) (q (w 0xe41df83251076 0xd0c0634017824a 0x54168836906fa 0x6b41488571069a) (w 0x5140a0822300ce 0xe4192883b002e 0x562f483bf024a 0x5e0bb817b0db1))))) (q (q (q (q (w 0x19f201bc1f70761 0x174c41281b30d36 0x1f9c2d483470692 0x54303403985de) (w 0xe943ae4015908a 0x20c02ac3470e5e 0x21240934015802a 0x1822034c015064a)) (q (w 0x13940cf82470f46 0x1834369860305b2 0xffc2b285310bbe 0x156429e83c70786) (w 0x1f9c1a4861103ee 0x49c19285bf00d2 0x5609285e9002a 0x1c00640698696))) (q (q (w 0x181a03bc0d3000f 0xa442b885b906d2 0x195c16882a1022e 0x32408a812f069e) (w 0x173403b80eb0226 0x170c01681fd044e 0x49400a80690362 0x19c073812280ef)) (q (w 0x26e03b80ba8107 0x8ec0fc8077028d 0x28600a81250136 0x284051839f0105) (w 0x49404d823b002a 0x19c2b481048107 0x16c2033c00b028e 0x11432b80e90e56)))) (q (q (q (w 0x8ec0fc806701ce 0x20c03b8125002a 0xa2022c0770176 0x994026402981a6) (w 0xebc05b81df094e 0x195c07180af0232 0x25404b809906a2 0xbe06185cd005e)) (q (w 0x19e39587230099 0x19c0e384a703bd 0xd441a780fd0f76 0x3402f81190246) (w 0x7e40618029005e 0x11409280151096 0x116186853a805f 0xbe03b80bb005d))) (q (q (w 0x195c074840f00d5 0x7b426582d480bf 0x1394304406783a6 0xec410d8109008e) (w 0x17c309406b871a 0x18442f881ed00d6 0x4940d6823b0402 0xbc00a85c3028e)) (q (w 0x11b202fc0690c0e 0x122c029806707e6 0x12540308199086e 0x11e42e386050a86) (w 0xe3410d85af0522 0x17c306818f0c26 0x80430385f10c22 0x170c0a381ad0476)))))) (q (q (q (q (q (w 0xbc0348015024a 0x11ea02fc22f00a7 0x184436d842d0b5a 0x182c21883d506a2) (w 0xcb2033c1c1094a 0xb5441a80b701a2 0x181424a81990916 0x84414884790b8e)) (q (w 0x184c1c6806700ef 0x541128189032a 0x1a430380530422 0x54a033c02f0be2) (w 0xa5c34d8083882e 0xb441e5857f089e 0x182a016c02d0362 0xafc0cc8373050a))) (q (q (w 0xdf41c2810b0c0a 0xb4148857106d2 0x8441a886570752 0x6c411686070be2) (w 0x14c0178069028e 0x25600a805f00ce 0x138c2b8810b06d1 0x17c4108802d0522)) (q (w 0xbc03481470c0e 0x5402f806700a6 0x20dc1f1402d812a 0xd44016405f90d2) (w 0x704252860b00be 0x19c0a3822d012a 0x14c108802f002a 0x10dc05e8484805b)))) (q (q (q (w 0xc5c300871508e2 0x7ba029c2d50332 0x181c2f88611071a 0x14c38a8471086e) (w 0x76c0ea861306a2 0x884034802f0422 0x540fc81b50476 0x541a2802d024a)) (q (w 0xe342d7807680a7 0x5430385f10c22 0x8841a880690c26 0x7e401781250476) (w 0x10f2033c015005a 0x1ac00981f505ba 0x121424a86090922 0x4242d785c7008e))) (q (q (w 0xe3410d86110522 0x181c00a81c906a2 0x14bc304401380d2 0x10dc23d846307aa) (w 0xc426e84df0916 0x1822035c6110382 0xd5c21b818d08c6 0xa203bc22105fa)) (q (w 0x1ac26e815103ba 0x167c36780770062 0xd443088291021e 0x17c400986130442) (w 0x50c09280670346 0x183400a802d03f2 0x181a009c02f00a6 0x71c182402980d2))))) (q (q (q (q (w 0x13cc1ec80a708f6 0x1f8c27f84f90b06 0x5dc023814b029a 0x674340819f02f6) (w 0xf0c08785310d9e 0xb60e484bd0c12 0x1b82017c1d70589 0x1cc2ac81d710ba)) (q (w 0xb40fc81430186 0x87c11d81a30186 0x7e403480130b66 0x51a016c125002a) (w 0xae06984e70056 0x16cc00a80d1000d 0x8ea003c0690026 0xc60fe80eb02d6))) (q (q (w 0x51c029c06d0cad 0x48c1c080070062 0x16cc00a8125023a 0x19e01680690026) (w 0x23c15381a90c65 0x24c148850f0b3e 0x10cc16585df0ab2 0x12415682b308ea)) (q (w 0x138c16a405980b2 0x46c07680b9016e 0xd4432b833100b2 0x2ec0c0808502d6) (w 0x9411382110016 0x19c111802b04e6 0xb403480130b66 0xbda005c125002a)))) (q (q (q (w 0x1a5430285b909c6 0x3b42d982270422 0x20d432b80650236 0x88c015800b001a) (w 0x1a400985b300ce 0x2e0928015005a 0x1c005822f01d5 0x49403382230056)) (q (w 0x1a400985b3002a 0x3ec006400b805a 0x204a012c5b301fa 0xcc01281210092) (w 0x1c11786e101d6 0x5409282230056 0xb403480130b66 0x14c01540338016))) (q (q (w 0xcc08e8123004a 0x16cc00a81250016 0x2e01680690026 0x16cc00a834f073d) (w 0x9600580690026 0x24c21683690c6d 0x18e2019c37d009a 0x192c04284330102)) (q (w 0xcc185826700e6 0xf0c2b885c70a62 0xabc2c286110522 0x9c41088351104a) (w 0x1eec0fe803102d6 0x494139834f006a 0x1a400985b3002a 0xc600380250016))))))) (q (q (q (q (q (q (w 0x1cac18587230109 0xac408c834f104a 0x8bc2d9800b0cae 0x4c003803101d6) (w 0xce092801500d2 0x13a40ec849f0c6d 0xcc02683c10762 0x7b4012837d08ea)) (q (w 0xabc1a787bb0e56 0x2c32b82010c22 0x1c01880eb0b66 0x540348013024a) (w 0xcc23887168067 0x1cac075820103fa 0x4940188657055e 0x8d40058015000e))) (q (q (w 0x494003803101d6 0xe0408c4031802a 0xac11180250322 0x4c2d98125005a) (w 0xce00a803100d2 0x195a01ac3b10099 0x7b401a40498546 0x1eec30980250092)) (q (w 0x804308800b069e 0xac11180330476 0x4942d9802d0062 0x2e0348013002a) (w 0x16e2012c0e70475 0x3040e282d50332 0x4c2d980150016 0xae260802d00d2)))) (q (q (q (w 0xc623882d106d1 0x10dc24282110049 0xa442b885c70062 0x54005812502fe) (w 0xac3038025805a 0x130425783c1091a 0x16cc00a800b018a 0xb425880690026)) (q (w 0x123401580248063 0x5400580c5095e 0x16cc01684c10962 0x1182012c0690026) (w 0x9424384370f2e 0x84414885b70b8e 0x5fc01881ed0476 0x1a43038125005a))) (q (q (w 0x114c2cd823a804b 0x5fc2d98125044e 0x941a886108057 0x54016802b0c26) (w 0x52012c0690026 0x34c003402b86a2 0xa040c94007802a 0x8c1fd80870c72)) (q (w 0xf0c298819f0292 0x15a011c1a30baa 0x96412a80930ab2 0x1c0628023048e) (w 0xd3c20e80e50cae 0x8ec0d1802b004a 0x2c0a38223024a 0x1a400985b3005a))))) (q (q (q (q (w 0xa240c94023802a 0xc415386068063 0x3426082910b3e 0x51c111823b0046) (w 0x2c060802d024a 0x5432b80250b66 0xa72011c0690026 0x11ea016c5590a06)) (q (w 0x1f8c0c684c307ee 0xb8430480f306d2 0x12f40ce819f0bbe 0x181c30682a7005a) (w 0x15c42cf85310d9e 0x58c14883c3021e 0xb626081a302da 0x524170816502e5))) (q (q (w 0xf0c298819f0bbe 0x4fa018c6070c1a 0x1b4c01840338716 0x2c01580e5005a) (w 0x5401180690026 0x21cc0414031804a 0xc4039855910ba 0xac0038025005a)) (q (w 0x1a400985b3018a 0x8c005801501ca 0x1e00a800b01ce 0x10dc23282910b3d) (w 0x8433386d309be 0x89c01480250c1a 0x4c00386130b66 0x119c306400780d2)))) (q (q (q (w 0x4e3d084e28017 0x182a00ac07b09f1 0x124c01940218b42 0xf3c353853c8047) (w 0xae42d3402583ee 0x2ac26c4029896e 0x144c0bb80bf076e 0xe4411e8023098e)) (q (w 0x98414f832702c2 0x9f414c86e508b2 0x15c42db80d901b6 0x159a011c1f70a2e) (w 0x196c27a402b82b6 0x14e2016c3ff08b2 0x199c1fa403187d6 0xd9416887e88067))) (q (q (w 0x11201ac37d073e 0x8a40a34045836e 0x52401640498456 0x942016c36d100e) (w 0x13fc169405384a6 0xe4c2a3881a80af 0x93c17682c680b3 0xa543e386d480cb)) (q (w 0x13a033c31b059e 0xdf414c406981da 0x13e148804f0ae2 0x122c21283d503f5) (w 0x1ae0bc82eb0876 0xb7a036c20703d5 0xe5c2ba407b87aa 0x20e02e86848103)))))) (q (q (q (q (q (w 0x2163a1873d0a91 0x1092043c27f087d 0x108a047c179030a 0xdfc29b4093862a) (w 0xdf4101824a812b 0x3b424681ef090e 0x137c1ad86f6812f 0x91204cc4450dfe)) (q (w 0x171204dc6770d5a 0x127429c8579049a 0x2641b940a187c2 0x9bc354873b0166) (w 0x111403788391002 0x26637b844280df 0x5f416f84fd0d15 0x29609d83528147))) (q (q (w 0x90a053c1370fcd 0x2c625080af8636 0xf0c29880170339 0x65c104823a802f) (w 0x9d405140b38346 0x23e1ed808e816f 0xde205cc3a10f71 0x2e61d080b90ebe)) (q (w 0x2ee0d381a505d1 0x53c0d1877b03d1 0x193404d40bd8826 0x53c036848e8137) (w 0x6ec10a84a480db 0x15242158732817f 0x108c1e7837d05a2 0x30603081990eb2)))) (q (q (q (w 0xbbc143839508a1 0xc841f183348187 0xa2c38c852b0612 0x117c24240c58096) (w 0x89c34a85b90b32 0x8140f281ed0476 0x12f424781a3040e 0xa442e383c30a82)) (q (w 0x31e304814f0f42 0x32603f84f70a15 0x16e4242400f801e 0x16343ee84370c26) (w 0x68c102860d05e6 0x3c25e848f018e 0x2a4304860501ee 0x22c14885c7056e))) (q (q (w 0x2ec27f83dc818f 0x81c33d802b034a 0x7a40f581cb0382 0x183407b806d029e) (w 0x150429886090c0a 0xae08785870786 0x53c242820303d5 0x1f7421b86130b72)) (q (w 0x18240da82f30b1a 0x171c1e185410056 0x314063841f0522 0xf54038402b81da) (w 0x1b638c830d08fe 0x32c3b5832900b5 0x73c00b405b8382 0x14341ec807f08f6))))) (q (q (q (q (w 0x2cc27e80050b06 0x7ac0f68159029a 0x3d407b805b0e16 0x11c0e0806d0c0a) (w 0x150420f802b07ce 0x43c36783c30a0e 0x1607682b70116 0x5e01d80a9001d)) (q (w 0x123c00b82cd03d5 0xadc045817d029e 0xae1f086090c16 0x70434a82930771) (w 0x7ac05e81b70406 0x5f40a7848f002e 0xf8401586050f42 0xf0c2a085310c12))) (q (q (w 0x182c30382b70116 0xfc0f3402b800a 0x4fc29984fb0356 0x2da01fc5290a3a) (w 0x17c403280f1013a 0x1a8405c8525048a 0x8440c1803f0c26 0x55c0a681e31006)) (q (w 0x2a400b86810dbe 0xf0c2838531056e 0x3b404583c50b1e 0x2ca032c17d07ce) (w 0xf0c28383b703da 0x704035803e80db 0x53403681b70156 0x14c434086df02ae)))) (q (q (q (w 0xa442e383c30a0e 0xfe0be83c50b1e 0x53428e850b00fd 0x200c0f582190296) (w 0x141c0be85290a82 0x70418c837680d7 0xec001839b00d6 0x2e4309803f00e6)) (q (w 0x5f41e2858f0786 0xee15b808b01da 0x13f41748583011d 0x55c0a6806d013a) (w 0xf0c29886810dbe 0x184a01fc3c50b1e 0x200c03582110a4a 0xccc16a406b8a0e))) (q (q (w 0x6dc0e0831906ee 0xfc039800300d6 0xec2f880f101de 0xadc04583c300ca) (w 0xee1f380ed0c16 0xf6c1b1820b0e49 0x60c0d580630146 0x206440185810a6a)) (q (w 0x55c0a4814d03c6 0xadc00b86810dbe 0x163c1e185070a62 0x3d41f3860b078a) (w 0x1604047401781ee 0x1b440c82e90382 0x1a0436f8157029a 0xf142c783c30a62)))))))) (q (q (q (q (q (q (q (w 0x165434a403f81ee 0x7a40d181ed0476 0xfc064814d0336 0x3d407b817d002e) (w 0xf9c01d86050f42 0x1a5c002860b0056 0xf0c2a08531078e 0x1630382b70116)) (q (w 0xc24168811f0f05 0x1e7200bc6ed0eae 0x161c03883d50dce 0x5c015c247021e) (w 0x25201dc607002f 0x10dc2a582bb0112 0x10d4218821d04ea 0x5d40bb81cd0c1a))) (q (q (w 0x138c10784f50132 0x1304304814f07c6 0x112c0048244807f 0x1cc184848f02ea) (w 0x89c01f83f10136 0x15041e3856b020e 0x1824148859f0786 0x15cc2f840098196)) (q (w 0x184a004c29b0012 0x1a5c004803f8b2a 0xec3028607078e 0x1dc0a34009800a) (w 0x6d40d886110c1a 0x214c11d84d10346 0x19243064063844e 0xf7c3ee82470c22)))) (q (q (q (w 0x9d418682d1058e 0x17c42d38771096e 0x167c1e3856b00c6 0xfc08785870522) (w 0x7a40db81c103da 0x18240a7800903d6 0xf0c2a083c70d2e 0x2601d86050c0e)) (q (w 0x147c2a585050439 0x9ec1898767039a 0x73409f854f09f6 0x7ac385814d02b2) (w 0x83c0bb817b00b6 0x2402384e30382 0x1b3c1e18541056e 0x181c14d841f021e))) (q (q (w 0x26002803b0c0a 0x14cc392881f0901 0x14741ea848b0c22 0x78429d82d507be) (w 0x1b7c190818302ae 0xc03983090d02 0x16dc1e185310b2e 0x22c1e2858f0522)) (q (w 0x128a01dc1b9036e 0x3c001803d00f6 0xadc0f186df00e6 0x5f404583c30a62) (w 0x37a01ec1bf036e 0x18342f481b505e6 0x171c2cf86830046 0xd7c1e2858f0522))))) (q (q (q (q (w 0x374296402387ce 0xa023c613086e 0x14ec25183210612 0x1844023872507aa) (w 0x1b3410c803d0046 0x6e403e803b0c26 0x16842bb82bf036e 0x163c1e185070c0e)) (q (w 0x243058005078a 0x3c13c828c8007 0x18241f080bd091e 0x6fc0db817d0b42) (w 0x2074281400f8aee 0x170c435802f0e2e 0x181c308815f0bd2 0x133c18681288047))) (q (q (w 0xfc302802307be 0xafc0db8211001e 0x181c30285a10aee 0xf1c34b856b056e) (w 0x22c1e185410a62 0x2400280030c16 0x11fc186826c8007 0x5d421a83d507c6)) (q (w 0x43c36781c1041e 0x2d43ab40058516 0x2341fa40098056 0x27408686df0336) (w 0x5f440180b90be2 0x163c1e185070a62 0x70407685df078a 0x8341eb84c4801f)))) (q (q (q (w 0x403640238c12 0x3e403a86810dbe 0x4fc05685150a32 0x1b6c3eb85090dca) (w 0x16dc2a085310c22 0x2fc08786cf0522 0x70440182190436 0x630983c30a0e)) (q (w 0x405880470255 0x3c30988030046 0x167c1e185070382 0x163c08786cf0522) (w 0x177c303835f078a 0x24076804f0c16 0x13b2000c0030c0e 0x109c1ea8275003a))) (q (q (w 0x24c0be84370e4a 0x1f40db82110b2e 0xf142c78577057e 0x128c00f400f8096) (w 0x341ea827504ae 0x3ec3068725084e 0x108c02786830992 0x163c14885c70b3e)) (q (w 0x8640be804b078a 0x4aa006c3e70c26 0x11c39283d50486 0x6dc2f8800d0c22) (w 0x15dc15f86cd00fa 0x42d0800f0c26 0x141c30380090c16 0x163c148859f0786)))))) (q (q (q (q (q (w 0x1fe2000c003078a 0xfd423285f106fa 0x199c30686d3096e 0x108a004c2910b3e) (w 0x149c02f871b056a 0x18143038009088a 0xf1c34b803f001b 0xc00086050c0e)) (q (w 0x11ac01884da801f 0x2641ea83ed07fe 0x43c2c38009088a 0xfc0c68609029e) (w 0x181c1e38697001e 0x3e00180010c0a 0xf5c0a780110dcd 0x43c2c38609041a))) (q (q (w 0x460be83c50b1e 0x11bc213848b09c1 0x163c1be836106c6 0x5f4211801f878a) (w 0x141c0e088030422 0x16e4211402b8786 0x181c2d0802b005f 0x14e2015c60b0c0a)) (q (w 0x51c113859d07e2 0xdf41c284f10be2 0x128422980a10846 0x123a004c6050012) (w 0xc60be8413011a 0x3c0158009005d 0x600080030c0e 0x184a001c6670605)))) (q (q (q (w 0x18142ef860d0842 0xae2018602801f 0x1a8c0fb86570bd1 0xf8c015860d0ada) (w 0x53c1e1854109ea 0x100c306402b8c12 0x10ba017c6030c0e 0xac302802f030e)) (q (w 0xae00083e30c0e 0xf642c181f10761 0x12340de847b0432 0x43c36781c107ce) (w 0xf6000802e8077 0xf5438d813508f5 0x108a023c8370132 0x11ec1ec85810716))) (q (q (w 0x1b3c30883bb0db6 0xf1c34b8613021e 0x62c11a8448809f 0xf5423d848b0f12) (w 0x13c1b384090e96 0x43c367803d008e 0xf9c30386030382 0xae000841f0056)) (q (w 0x70425280230021 0xf142c7810f0d9e 0x3bc00a86de8047 0x168404e8213042e) (w 0xf0c29881c1094a 0x10dc17f85de802b 0x5542c4801f00f2 0x3b40be80b90c0a))))) (q (q (q (q (w 0x129410883c50b1e 0x2fc10c8056803f 0x542f8801f0c26 0x70425285a10fae) (w 0xf0c2a083c70d2e 0x10543a540158046 0x180c01180150c22 0x182c18d803d0c0e)) (q (w 0xbf200ac0010056 0x1114037817f0462 0x6fc12484fc803f 0x32c1ea81eb0dce) (w 0x96c0a780c100c2 0x43c2c383c30a82 0x634304860305a6 0x1e32015c3c70d2e))) (q (q (w 0x15343fa817f0976 0x6641ea83ed07fe 0x43c2c3802b00c2 0x18240a7801f0c26) (w 0x1db4024401f831a 0xa41ff85f1009a 0x2641ea86e707da 0x18240a78603088a)) (q (w 0xf1c2b58605031a 0x1a5c01f810f0b0e 0xbc00f8605078e 0x9ac387401f8c0e) (w 0xb7c21b82750e02 0x6641ea83e10e4a 0xf142c7817d00c2 0xd407683bc8053)))) (q (q (q (w 0xb7c13a85490936 0x5f403083d507c2 0xf0c28383c70d2e 0x12aa014c0290c26) (w 0xae11382fd02fe 0x1e416887c10bbd 0xac309872d0706 0x101c2d384370be2)) (q (w 0x15ac014860502aa 0x182c0be802f078e 0x543038603003e 0x3b400240018002) (w 0x177a002c28b06f2 0x141be80cf002e 0x183430383c70d2e 0x104187880c802b))) (q (q (w 0x1dc4107829b05ba 0x17c426984b70b4e 0x3a00bc3c70ad6 0x1a5c00b8133001a) (w 0x107c15b8001078e 0x54302860d0c0e 0x561d185de801b 0x17c404e806503d5)) (q (w 0xf0c2a081c10266 0x7435f40178b42 0x182c0088253002e 0x3402584c10636) (w 0x1e8401040178002 0x183400b80150266 0x3430383c70d2e 0xe342a140158002))))))) (q (q (q (q (q (q (w 0x17c4099812a802f 0x54309852d002e 0x181c148859f0b8e 0x5a006c00d0002) (w 0x3401740158872 0x17c425b8604801b 0x4e40988667035e 0x860fb8282803b)) (q (w 0x18442f4860907de 0x34000801d031a 0x18242f18552803b 0xf5411b85870c1a) (w 0xcdc12f83e5021e 0x7c0068001003a 0xdf40b4401d801a 0x17c40998033001e))) (q (q (w 0x4309802f09d6 0xf1c34b800d003a 0x4e4095400f8c0e 0x137c0af84370bd2) (w 0x108c2cf837d0466 0x7600086110522 0x542f881330005 0x171c305860d0c26)) (q (w 0x3c000801d0522 0x7611980d48007 0xe00680030002 0x542e786970a35) (w 0x1b4c1e6400d8c1a 0x342f881330bbe 0x430686130a5a 0x181c007860b0006)))) (q (q (q (w 0x8e411985508007 0x5a006c0030002 0x4cc2f882630ffa 0xa442e38613036a) (w 0x17a401b8610801f 0xdf40028602802b 0x1554211812d0c0a 0x3c2ef86130bd2)) (q (w 0x160008003001a 0xa609884eb0be1 0x40068613000a 0xb441438602800b) (w 0x155c181812d06fa 0x17a41e386970aba 0x1441a182aa8057 0x177c0158239003e))) (q (q (w 0x4001800d001e 0x343098029000a 0x130400840058002 0x4c411382c0801b) (w 0x3403e8008801f 0x17a2004c0050c16 0x15ec00481390042 0x1824001800108a6)) (q (w 0x1f401885988013 0x8c1e185310bbe 0x1430480090c16 0x17c421b80168023) (w 0x440da81330b1a 0xa442e380090c26 0x182004c0030002 0xb5c25b8605001a))))) (q (q (q (q (w 0x4e409885df0be2 0x141f0860b0002 0x177a008c0090c06 0x4b429e82d10f9e) (w 0x442f481f70606 0xc22984a10af6 0x98a008c0090c06 0x4e409885df05ae)) (q (w 0x7e0308598802f 0x17c41c680610801 0x7c16b85df0266 0x15ac00886130046) (w 0x182c0008603078e 0x26002800907c2 0x4229800f0af5 0xfe4239400f8006))) (q (q (w 0xdbc18d824f0816 0x16740a3822109e2 0xe14302830305a2 0x46250842306fa) (w 0x7e2ef82d70605 0x6d409c80250bd1 0x44301801f0043 0x128400480050002)) (q (w 0x17c400184530af6 0x130c392400f801e 0x17a400a83db0202 0x17c416d81310a46) (w 0x177c1c683890606 0x430880210846 0x3c30983e70c16 0x1400483c50b1e)))) (q (q (q (w 0xc00480e10006 0x8409685de8023 0x9a200ac5e90c22 0x1024057854d02fe) (w 0x443018017002a 0x14004800f0002 0xb0c24040018006 0xe0e0848d09ea)) (q (w 0x17a2000c0010c0d 0x1834304834b0906 0x2600080058c22 0x12f2007c0810105) (w 0x22008c6d30ab2 0x16ea004c0010692 0xa442db86110db6 0x56277860d0c12))) (q (q (w 0x184400581f70ab5 0x17c2005c2910b6e 0x181430985bf08f2 0x17c44228010802f) (w 0x1814005801708f2 0x2e3048613002a 0x182435a86db0591 0x561ac816e8023)) (q (w 0x20c200fc0550bbd 0x86222868d05ea 0x182a011c2ef0cc9 0x114389400d801a) (w 0x18140aa87a106d6 0x17a40fb800d00c2 0x180c220813b026e 0xf0c2b585410046)))))) (q (q (q (q (q (w 0xf843048611078e 0x3600080090042 0x4dc2f88241002d 0x406186050072) (w 0x3430886130012 0xbec1d287e6802f 0x156425e81a30b52 0x1812011c6090602)) (q (w 0x7dc00184ef08f2 0x4ec09b85e90be2 0x15042db86cf0046 0x5c1e18291021e) (w 0x430486130c22 0x1812001c00d0012 0x4dc2f8809100c2 0xf1c2b583e10072))) (q (q (w 0xf0c283860b0c26 0x1b3c00882910b8e 0x1340534017821e 0x18430280910be2) (w 0x171c3678011002e 0xa44087856b0a0e 0x184c30583c70786 0x24000800307c2)) (q (w 0xe0008349001a 0x154135809f0965 0x26029818d04ba 0x704237830d0e21) (w 0xec302400d831a 0x2430986db001a 0x260c6841f0c22 0xe3c04b84050901)))) (q (q (q (w 0x16dc2e386cf03a2 0x43c1e2815d0342 0x6c30986db0522 0x17c40c681c10c1a) (w 0x4ec2f481f7026e 0x9a006c6110012 0x150410980cd0fae 0x16ac36985590a22)) (q (w 0xf1c1e18013076e 0x7dc00680530c06 0x4f429f85e90be2 0x704004813b026e) (w 0xc00083bf031a 0x212006c6110c1a 0x542f481f70762 0x1e52008c00f0c26))) (q (q (w 0xbc4009c6d30ab2 0x7a00ac081072e 0x180c00a86130032 0x182c308860d0022) (w 0x972008c3c30a62 0x17c200ac3410206 0x5430980910b7e 0xb442a28276802b)) (q (w 0x1594305825d00aa 0x543018605078e 0xa442e380110c0a 0xf1c2b583c30a0e) (w 0xed430940178c16 0x181400a8603002e 0x15ac305860d0022 0x171c1e18507078e))))) (q (q (q (q (w 0x461e2858f0522 0x12c1cb808701fd 0x5436d8084802b 0x17a409b81010916) (w 0x4c30880110276 0x4409e83c30a62 0x1a6c1528798802b 0x122c1e883470e5e)) (q (w 0x4c2f486110202 0x5430280910c26 0x4ec09b813d0be2 0x14c428385c70022) (w 0xf1c1e182910ad6 0xc000800d0c16 0x60038000801b 0x1cf407f401380a6))) (q (q (w 0xe5c009800f026e 0x3e02580030002 0x16414388090205 0x5200bc0010516) (w 0x5600b80010692 0x2c436d81010c21 0x5405285e9010a 0xc0078001002e)) (q (w 0x4e0098002801f 0xd2430881f70059 0x184200ac5e90636 0xf4c00e823305c6) (w 0x17a400a805d0622 0x141c04840158d3a 0xf0c2f885c70ad6 0x184c2df8291078e)))) (q (q (q (w 0x3c3058605002a 0x1c00080030026 0x40108004801f 0x340928008800b) (w 0x1b3c02380098002 0x140c681c1021e 0x2c0928022800b 0x17a2005c0010006)) (q (w 0xec30280a5006e 0x184c005818d0012 0x3c0008611000a 0xd240004005883e) (w 0xa002c0050013 0x4940084003800e 0x1e0028001001a 0x2e00384410001))) (q (q (w 0x8cc11c823f0a41 0x3c1cb80670222 0x2c0018007000a 0xd04021400d8002) (w 0x343d085a10466 0x14305800b026e 0x2e00380030002 0x1c36b83a506a9)) (q (w 0xc002800b0002 0x1f841d88110801b 0x150404e84f48023 0x4c03486cc8027) (w 0x7dc00881370be2 0x182c30886130bd2 0x1b5c1c983c30a0e 0x2c0008007001e))))))))) (q (q (w 0x360068003000a 0x181404880a70be1 0x171c3058613074a 0x141c1e3856b0522) (w 0x1c36b800d0786 0x2c0018001000a 0x12 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h55 h59 h61 h95 h96 h97 h107 h108 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2259379 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1439 96),Z2652,Z3960⟩,⟨Z330,Z1881,Z2946,Z330⟩,⟨(R (R Z667 u79 79) u93 93),Z2057,Z3333,(R (R Z667 u79 79) u93 93)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2331,Z3773,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1539 96),Z2710,Z4112⟩,⟨Z403,(R u98 Z1932 98),Z3003,Z403⟩,⟨Z722,Z2109,Z3491,Z722⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2365,Z3827,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1736 98),(R Z2778 u50 50),Z4163⟩,⟨Z486,(R Z1983 u55 55),Z3177,Z486⟩,⟨(R u82 Z906 82),(R u108 (R u107 Z2250 107) 108),Z3579,(R u82 Z906 82)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R Z2456 u44 44),Z3864,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨Z277,(R u34 Z1812 34),(R Z2880 u55 55),Z277⟩,⟨(R u108 Z600 108),Z2031,(R Z3228 u125 125),(R u108 Z600 108)⟩,⟨(R u18 Z986 18),Z2283,Z3668,(R u18 Z986 18)⟩,⟨(R u27 Z1343 27),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3906,(R u27 Z1343 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2678,(R (R Z3975 u15 15) u79 79)⟩,⟨(R (R Z351 u79 79) u87 87),Z1888,(R (R Z2964 u123 123) u125 125),(R (R Z351 u79 79) u87 87)⟩,⟨Z674,Z2062,Z3341,Z674⟩,⟨(R u82 Z1107 82),Z2341,Z3789,(R u82 Z1107 82)⟩⟩,⟨⟨Z172,Z1545,(R (R Z2726 u55 55) u61 61),Z4128⟩,⟨(R u1 Z417 1),(R u98 Z1942 98),(R Z3013 u114 114),(R u1 Z417 1)⟩,⟨Z790,(R u108 (R u98 Z2145 98) 108),Z3538,Z790⟩,⟨(R u23 Z1192 23),Z2370,Z3831,(R u23 Z1192 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1765,Z2783,(R u65 Z227 65)⟩,⟨(R Z510 u66 66),(R Z2006 u111 111),Z3197,(R Z510 u66 66)⟩,⟨Z917,(R u108 (R u107 Z2255 107) 108),Z3596,Z917⟩,⟨Z1288,(R Z2460 u44 44),Z3874,Z1288⟩⟩,⟨⟨Z288,(R u98 Z1829 98),Z2898,Z288⟩,⟨(R u108 Z611 108),Z2042,(R u63 Z3266 63),(R u108 Z611 108)⟩,⟨(R u82 Z1000 82),(R Z2300 u61 61),Z3735,(R u82 Z1000 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2598,(R (R Z3919 u15 15) u79 79),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1500,Z2682,(R (R Z3979 u15 15) u79 79)⟩,⟨Z377,Z1898,Z2977,Z377⟩,⟨Z700,Z2074,Z3397,Z700⟩,⟨(R u82 Z1114 82),Z2354,Z3805,(R u82 Z1114 82)⟩⟩,⟨⟨Z186,(R u96 (R u95 Z1634 95) 96),(R (R Z2748 u119 119) u125 125),Z4136⟩,⟨(R u65 Z441 65),(R u98 Z1949 98),Z3071,(R u65 Z441 65)⟩,⟨(R u96 Z815 96),(R u108 (R u98 Z2157 98) 108),Z3543,(R u96 Z815 96)⟩,⟨(R u96 Z1225 96),Z2376,Z3837,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z1780 107),Z2793,(R u65 Z237 65)⟩,⟨(R u107 Z542 107),Z2011,(R Z3201 u61 61),(R u107 Z542 107)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R u108 (R u107 Z2259 107) 108),Z3632,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨Z1311,(R u108 Z2479 108),Z3880,Z1311⟩⟩,⟨⟨(R Z298 u66 66),(R u108 (R u98 Z1840 98) 108),(R (R Z2909 u119 119) u128 128),(R Z298 u66 66)⟩,⟨(R u29 Z626 29),Z2046,(R u63 Z3272 63),(R u29 Z626 29)⟩,⟨(R u82 Z1012 82),Z2320,Z3758,(R u82 Z1012 82)⟩,⟨(R u27 Z1398 27),(R (R Z2620 u55 55) u59 59),(R (R Z3940 u15 15) u79 79),(R u27 Z1398 27)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u29 Z1509 29),(R Z2696 u114 114),Z4108⟩,⟨Z398,Z1905,Z2995,Z398⟩,⟨Z718,Z2096,Z3447,Z718⟩,⟨(R u23 Z1141 23),Z2361,Z3813,(R u23 Z1141 23)⟩⟩,⟨⟨Z194,(R u96 (R u95 Z1640 95) 96),Z2755,Z4153⟩,⟨(R u65 Z450 65),Z1959,(R (R Z3096 u44 44) u59 59),(R u65 Z450 65)⟩,⟨(R u96 Z820 96),(R u108 (R u107 Z2198 107) 108),Z3572,(R u96 Z820 96)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R u63 Z2385 63),Z3859,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨Z247,(R u107 Z1792 107),(R Z2804 u114 114),Z247⟩,⟨(R Z588 u44 44),Z2021,(R (R Z3224 u125 125) u128 128),(R Z588 u44 44)⟩,⟨(R u18 Z972 18),(R u108 Z2267 108),Z3639,(R u18 Z972 18)⟩,⟨(R u82 Z1331 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3884,(R u82 Z1331 82)⟩⟩,⟨⟨(R u23 Z310 23),Z1872,(R (R Z2933 u59 59) u61 61),(R u23 Z310 23)⟩,⟨(R Z640 u15 15),Z2053,Z3321,(R Z640 u15 15)⟩,⟨(R u29 Z1032 29),(R (R Z2326 u111 111) u125 125),Z3762,(R u29 Z1032 29)⟩,⟨(R u96 Z1432 96),(R Z2643 u119 119),Z3955,(R u96 Z1432 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u29 Z1453 29),Z2653,(R (R Z3969 u15 15) u79 79)⟩,⟨Z333,Z1882,(R (R Z2959 u123 123) u125 125),Z333⟩,⟨(R (R Z668 u79 79) u93 93),Z2059,Z3335,(R (R Z668 u79 79) u93 93)⟩,⟨(R u18 Z1087 18),Z2332,Z3774,(R u18 Z1087 18)⟩⟩,⟨⟨Z139,(R u96 Z1540 96),(R (R Z2721 u55 55) u61 61),Z4113⟩,⟨Z404,(R u98 Z1936 98),Z3004,Z404⟩,⟨Z723,(R Z2115 u97 97),Z3495,Z723⟩,⟨Z1182,Z2367,Z3828,Z1182⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1739 98),(R Z2779 u50 50),Z4164⟩,⟨Z497,Z1985,Z3194,Z497⟩,⟨(R u82 Z907 82),(R u108 (R u107 Z2252 107) 108),Z3589,(R u82 Z907 82)⟩,⟨Z1271,(R Z2457 u44 44),Z3866,Z1271⟩⟩,⟨⟨Z281,(R u98 Z1826 98),(R Z2881 u55 55),Z281⟩,⟨(R u108 Z601 108),Z2039,(R u63 Z3235 63),(R u108 Z601 108)⟩,⟨(R u82 Z997 82),Z2285,Z3680,(R u82 Z997 82)⟩,⟨(R u27 Z1355 27),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3909,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2679,(R (R Z3976 u15 15) u79 79)⟩,⟨Z353,Z1892,Z2965,Z353⟩,⟨Z675,Z2063,Z3384,Z675⟩,⟨(R u82 Z1108 82),Z2343,Z3792,(R u82 Z1108 82)⟩⟩,⟨⟨Z175,Z1546,Z2732,Z4129⟩,⟨(R u1 Z423 1),(R u98 Z1943 98),(R Z3015 u114 114),(R u1 Z423 1)⟩,⟨Z792,(R u98 Z2148 98),Z3539,Z792⟩,⟨(R Z1208 u32 32),Z2371,Z3832,(R Z1208 u32 32)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1768 u33 33) u43 43),Z2787,(R u65 Z231 65)⟩,⟨Z512,(R (R Z2008 u111 111) u119 119),(R Z3198 u61 61),Z512⟩,⟨(R u27 (R u23 Z922 23) 27),(R u108 (R u107 Z2256 107) 108),Z3601,(R u27 (R u23 Z922 23) 27)⟩,⟨(R u18 Z1290 18),(R Z2461 u44 44),Z3875,(R u18 Z1290 18)⟩⟩,⟨⟨Z289,(R u108 (R u98 Z1836 98) 108),(R (R Z2906 u119 119) u128 128),Z289⟩,⟨Z612,Z2043,(R u63 Z3267 63),Z612⟩,⟨(R u82 Z1008 82),(R Z2302 u61 61),Z3739,(R u82 Z1008 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3928,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u29 Z1506 29),Z2690,(R (R Z3980 u15 15) u79 79)⟩,⟨Z378,(R Z1900 u97 97),Z2978,Z378⟩,⟨Z703,Z2083,Z3417,Z703⟩,⟨(R u82 Z1115 82),Z2356,Z3806,(R u82 Z1115 82)⟩⟩,⟨⟨Z187,(R u96 (R u95 Z1635 95) 96),(R (R Z2750 u119 119) u125 125),Z4137⟩,⟨(R u65 Z443 65),(R u98 Z1950 98),(R (R Z3092 u44 44) u59 59),(R u65 Z443 65)⟩,⟨(R u96 Z817 96),(R u98 Z2160 98),Z3546,(R u96 Z817 96)⟩,⟨(R u96 Z1226 96),Z2377,Z3841,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u107 Z1789 107),Z2794,(R u65 Z238 65)⟩,⟨(R u107 Z547 107),Z2016,Z3221,(R u107 Z547 107)⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R u108 Z2261 108),Z3633,(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u82 Z1316 82),(R (R Z2485 u111 111) u128 128),Z3881,(R u82 Z1316 82)⟩⟩,⟨⟨Z300,(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128),Z300⟩,⟨(R u29 Z628 29),Z2047,Z3317,(R u29 Z628 29)⟩,⟨Z1021,(R (R Z2323 u111 111) u125 125),Z3759,Z1021⟩,⟨(R u27 Z1402 27),Z2623,Z3949,(R u27 Z1402 27)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u29 Z1510 29),(R Z2697 u114 114),Z4109⟩,⟨Z400,(R u34 Z1906 34),Z2997,Z400⟩,⟨Z719,(R u107 Z2102 107),Z3458,Z719⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2362,Z3817,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R (R u96 Z1658 96) u128 128),Z2762,Z4158⟩,⟨(R u65 Z452 65),Z1969,(R u108 Z3111 108),(R u65 Z452 65)⟩,⟨(R u96 Z822 96),(R u108 (R u107 Z2200 107) 108),Z3574,(R u96 Z822 96)⟩,⟨(R u29 Z1242 29),(R u63 Z2390 63),Z3860,(R u29 Z1242 29)⟩⟩,⟨⟨Z249,(R Z1795 u97 97),(R Z2805 u114 114),Z249⟩,⟨(R Z590 u44 44),Z2026,(R (R Z3225 u125 125) u128 128),(R Z590 u44 44)⟩,⟨(R u18 Z981 18),(R u108 Z2268 108),Z3641,(R u18 Z981 18)⟩,⟨(R u82 Z1332 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3885,(R u82 Z1332 82)⟩⟩,⟨⟨(R u23 Z316 23),(R Z1875 u33 33),(R (R Z2934 u59 59) u61 61),(R u23 Z316 23)⟩,⟨Z651,Z2054,Z3325,Z651⟩,⟨(R u29 (R u23 Z1037 23) 29),(R (R Z2328 u111 111) u125 125),Z3763,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R u96 Z1433 96),(R (R Z2645 u119 119) u123 123),Z3956,(R u96 Z1433 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u29 Z1455 29),Z2664,(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R Z347 u79 79) u87 87),Z1886,(R (R Z2960 u123 123) u125 125),(R (R Z347 u79 79) u87 87)⟩,⟨(R (R Z670 u79 79) u93 93),Z2060,Z3337,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1089 18),Z2333,Z3784,(R u18 Z1089 18)⟩⟩,⟨⟨Z141,(R u96 Z1541 96),(R (R Z2722 u55 55) u61 61),Z4124⟩,⟨Z405,(R u98 Z1937 98),Z3010,Z405⟩,⟨Z777,(R u34 Z2122 34),Z3496,Z777⟩,⟨(R u23 Z1186 23),Z2368,Z3829,(R u23 Z1186 23)⟩⟩,⟨⟨(R u65 Z225 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,(R u65 Z225 65)⟩,⟨Z498,Z1997,Z3195,Z498⟩,⟨(R u82 Z910 82),(R u108 (R u107 Z2253 107) 108),Z3594,(R u82 Z910 82)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R Z2458 u44 44),Z3868,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z282,(R u108 (R u98 Z1827 98) 108),(R Z2883 u55 55),Z282⟩,⟨(R u108 Z606 108),Z2040,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u108 Z606 108)⟩,⟨(R u82 Z998 82),(R Z2297 u61 61),Z3686,(R u82 Z998 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3914,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2680,(R (R Z3977 u15 15) u79 79)⟩,⟨Z363,Z1893,Z2966,Z363⟩,⟨Z681,Z2064,Z3385,Z681⟩,⟨(R u82 Z1109 82),Z2345,Z3801,(R u82 Z1109 82)⟩⟩,⟨⟨Z184,(R Z1551 u93 93),Z2736,Z4131⟩,⟨(R u1 Z424 1),(R u98 Z1944 98),(R Z3016 u114 114),(R u1 Z424 1)⟩,⟨Z795,(R u98 Z2151 98),Z3540,Z795⟩,⟨(R u96 Z1222 96),Z2374,Z3833,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u107 Z1777 107),Z2788,(R u65 Z232 65)⟩,⟨(R u27 Z515 27),(R (R Z2009 u111 111) u119 119),(R Z3199 u61 61),(R u27 Z515 27)⟩,⟨(R u27 (R u23 Z934 23) 27),(R u108 (R u107 Z2257 107) 108),Z3613,(R u27 (R u23 Z934 23) 27)⟩,⟨(R u18 Z1299 18),(R u108 Z2472 108),Z3876,(R u18 Z1299 18)⟩⟩,⟨⟨Z293,(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z293⟩,⟨Z618,Z2044,(R u63 Z3269 63),Z618⟩,⟨(R u82 Z1009 82),Z2307,Z3745,(R u82 Z1009 82)⟩,⟨Z1394,(R (R Z2616 u55 55) u59 59),Z3930,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u29 Z1507 29),Z2691,Z4104⟩,⟨Z385,(R Z1901 u97 97),Z2992,Z385⟩,⟨Z714,(R u107 Z2091 107),Z3428,Z714⟩,⟨(R u82 Z1120 82),Z2357,Z3809,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 (R u95 Z1637 95) 96),(R (R Z2752 u119 119) u125 125),Z4139⟩,⟨(R u65 Z446 65),Z1955,(R Z3093 u59 59),(R u65 Z446 65)⟩,⟨Z818,(R u98 Z2161 98),Z3550,Z818⟩,⟨(R u96 Z1228 96),Z2380,Z3854,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u107 Z1790 107),(R Z2801 u114 114),(R u65 Z239 65)⟩,⟨(R (R Z559 u79 79) u91 91),Z2019,Z3222,(R (R Z559 u79 79) u91 91)⟩,⟨Z970,(R u108 Z2262 108),Z3635,Z970⟩,⟨(R u82 Z1319 82),Z2488,Z3882,(R u82 Z1319 82)⟩⟩,⟨⟨(R u23 Z303 23),Z1852,(R Z2911 u128 128),(R u23 Z303 23)⟩,⟨(R u29 Z637 29),Z2051,Z3318,(R u29 Z637 29)⟩,⟨Z1023,(R Z2324 u111 111),Z3760,Z1023⟩,⟨(R u27 Z1403 27),(R (R Z2641 u119 119) u123 123),Z3951,(R u27 Z1403 27)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1526 u32 32),(R Z2699 u114 114),Z4110⟩,⟨Z401,(R u34 Z1911 34),Z2998,Z401⟩,⟨Z720,(R u107 Z2103 107),Z3488,Z720⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2363,Z3823,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2767,Z4160⟩,⟨Z471,(R Z1979 u55 55),Z3112,Z471⟩,⟨(R u96 Z823 96),(R u108 (R u107 Z2205 107) 108),Z3575,(R u96 Z823 96)⟩,⟨Z1245,(R u63 Z2396 63),Z3861,Z1245⟩⟩,⟨⟨Z261,(R u34 Z1800 34),Z2872,Z261⟩,⟨Z594,Z2028,(R (R Z3226 u125 125) u128 128),Z594⟩,⟨(R u18 Z983 18),(R u108 Z2275 108),Z3644,(R u18 Z983 18)⟩,⟨(R u82 Z1334 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3886,(R u82 Z1334 82)⟩⟩,⟨⟨(R u23 Z319 23),(R Z1877 u33 33),(R (R Z2935 u59 59) u61 61),(R u23 Z319 23)⟩,⟨Z653,Z2055,Z3327,Z653⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2329,Z3764,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u96 Z1437 96),(R (R Z2646 u119 119) u123 123),Z3957,(R u96 Z1437 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1464 29),Z2665,(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R Z350 u79 79) u87 87),Z1887,(R (R Z2961 u123 123) u125 125),(R (R Z350 u79 79) u87 87)⟩,⟨Z671,Z2061,Z3339,Z671⟩,⟨(R u82 Z1103 82),Z2339,Z3787,(R u82 Z1103 82)⟩⟩,⟨⟨Z146,(R u96 Z1542 96),(R (R Z2724 u55 55) u61 61),Z4127⟩,⟨Z406,(R u98 Z1938 98),(R Z3012 u114 114),Z406⟩,⟨Z788,(R u34 Z2134 34),Z3536,Z788⟩,⟨(R u23 Z1189 23),Z2369,Z3830,(R u23 Z1189 23)⟩⟩,⟨⟨(R u65 Z226 65),Z1746,Z2782,(R u65 Z226 65)⟩,⟨(R Z509 u66 66),(R (R Z2005 u111 111) u119 119),Z3196,(R Z509 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u108 (R u107 Z2254 107) 108),Z3595,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2459,Z3873,(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z287,(R u98 Z1828 98),(R Z2884 u55 55),Z287⟩,⟨(R u108 Z607 108),Z2041,(R u63 Z3265 63),(R u108 Z607 108)⟩,⟨(R u82 Z999 82),(R Z2299 u61 61),Z3733,(R u82 Z999 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2594,Z3918,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2681,(R (R Z3978 u15 15) u79 79)⟩,⟨Z376,Z1894,Z2968,Z376⟩,⟨Z694,Z2070,Z3392,Z694⟩,⟨(R u82 Z1113 82),Z2348,Z3803,(R u82 Z1113 82)⟩⟩,⟨⟨Z185,(R u96 (R u95 Z1633 95) 96),(R (R Z2747 u119 119) u125 125),Z4132⟩,⟨(R u65 Z437 65),(R u98 Z1948 98),(R Z3017 u114 114),(R u65 Z437 65)⟩,⟨Z814,(R u108 (R u98 Z2154 98) 108),Z3542,Z814⟩,⟨(R u96 Z1223 96),Z2375,Z3835,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1778,Z2789,(R u65 Z233 65)⟩,⟨(R (R Z534 u15 15) u43 43),(R (R Z2010 u111 111) u119 119),(R Z3200 u61 61),(R (R Z534 u15 15) u43 43)⟩,⟨(R u27 (R u23 Z935 23) 27),(R u108 (R u107 Z2258 107) 108),Z3620,(R u27 (R u23 Z935 23) 27)⟩,⟨(R u18 Z1303 18),(R u108 Z2474 108),Z3878,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u108 (R u98 Z1839 98) 108),(R Z2908 u119 119),(R Z296 u66 66)⟩,⟨(R u29 Z624 29),Z2045,(R u63 Z3270 63),(R u29 Z624 29)⟩,⟨(R u82 Z1011 82),Z2309,Z3756,(R u82 Z1011 82)⟩,⟨(R u27 Z1397 27),(R (R Z2619 u55 55) u59 59),Z3936,(R u27 Z1397 27)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u29 Z1508 29),(R Z2694 u114 114),Z4105⟩,⟨Z391,(R Z1903 u97 97),Z2994,Z391⟩,⟨Z716,(R u107 Z2093 107),Z3432,Z716⟩,⟨(R u23 Z1130 23),Z2358,Z3810,(R u23 Z1130 23)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 (R u95 Z1638 95) 96),Z2753,Z4140⟩,⟨(R u65 Z449 65),Z1958,(R (R Z3094 u44 44) u59 59),(R u65 Z449 65)⟩,⟨(R u96 Z819 96),(R u98 Z2163 98),Z3564,(R u96 Z819 96)⟩,⟨Z1235,Z2381,Z3858,Z1235⟩⟩,⟨⟨Z244,Z1791,(R Z2802 u114 114),Z244⟩,⟨Z571,Z2020,Z3223,Z571⟩,⟨(R u18 Z971 18),(R u108 Z2266 108),Z3637,(R u18 Z971 18)⟩,⟨(R u82 Z1323 82),Z2499,Z3883,(R u82 Z1323 82)⟩⟩,⟨⟨Z307,Z1866,Z2912,Z307⟩,⟨(R u29 Z638 29),Z2052,Z3319,(R u29 Z638 29)⟩,⟨(R u29 (R u23 Z1025 23) 29),(R (R Z2325 u111 111) u125 125),Z3761,(R u29 (R u23 Z1025 23) 29)⟩,⟨(R u27 Z1404 27),(R (R Z2642 u119 119) u123 123),Z3952,(R u27 Z1404 27)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1538 96),Z2700,Z4111⟩,⟨Z402,(R u34 Z1916 34),Z3001,Z402⟩,⟨Z721,(R u107 Z2106 107),Z3489,Z721⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2364,Z3826,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1735 98),Z2768,Z4162⟩,⟨(R Z484 u2 2),(R Z1982 u55 55),(R (R Z3119 u123 123) u128 128),(R Z484 u2 2)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3577,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2435,Z3862,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨Z275,(R u34 Z1802 34),Z2875,Z275⟩,⟨(R u108 Z595 108),Z2029,(R (R Z3227 u125 125) u128 128),(R u108 Z595 108)⟩,⟨(R u18 Z985 18),Z2276,Z3661,(R u18 Z985 18)⟩,⟨Z1337,Z2525,(R (R Z3897 u15 15) u79 79),Z1337⟩⟩,⟨⟨(R Z322 u15 15),Z1880,(R (R Z2938 u59 59) u61 61),(R Z322 u15 15)⟩,⟨(R (R Z665 u79 79) u93 93),Z2056,Z3328,(R (R Z665 u79 79) u93 93)⟩,⟨Z1059,Z2330,Z3765,Z1059⟩,⟨(R u96 Z1438 96),Z2647,Z3959,(R u96 Z1438 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
