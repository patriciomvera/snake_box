import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1171593) (lf 125358554317000) (lf 85771570872336) (lf 1171593)) (node (lf 12550643867) (lf 133055538430163) (lf 119858981978166) (lf 12550643867)) (node (lf 1400875) (lf 106993846205060452603936802) (lf 1876092) (lf 1400875)) (node (lf 279253966913945638) (lf 508967238281003088) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 5033517067) (lf 15638077641) (lf 95667712540696) (lf 5033517067)) (node (lf 10805764239) (lf 118761685827734) (lf 12483166266) (lf 10805764239)) (node (lf 15906218155) (lf 495453140528414758) (lf 15906218155) (lf 15906218155)) (node (lf 66524279021593) (lf 68727597867093) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 6493974569610265067656) (lf 14832738507) (lf 113260167282716) (lf 6493974569610265067656)) (node (lf 1319065) (lf 4501428942933745877066) (lf 13825441870) (lf 1319065)) (node (lf 1450033) (lf 61030076801099) (lf 1450033) (lf 1450033)) (node (lf 103366643826858) (lf 8255266907) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 118209782161559) (lf 53331750412305) (lf 11677491246) (lf 118209782161559)) (node (lf 56628540203047) (lf 121510666272924) (lf 133055537627226) (lf 56628540203047)) (node (lf 102266796671155) (lf 130307900154029) (lf 102266796671155) (lf 102266796671155)) (node (lf 1548473) (lf 3350935) (lf 1548473) (lf 1548473)))) (node (node (node (lf 1237135) (lf 14430052551) (lf 113259361976336) (lf 1237135)) (node (lf 119859250954395) (lf 16443416787) (lf 128655075131446) (lf 119859250954395)) (node (lf 129204361732267) (lf 128658297356515) (lf 15436021862) (lf 129204361732267)) (node (lf 101717107957927) (lf 508966138500743216) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 43433863553039) (lf 1663051) (lf 117657945423896) (lf 43433863553039)) (node (lf 10738679950) (lf 53332287348761) (lf 14362001475) (lf 10738679950)) (node (lf 1433647) (lf 127558852821190) (lf 1433647) (lf 1433647)) (node (lf 101717107875993) (lf 66528306077753) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 7674638256168252833928) (lf 15906611405) (lf 15369207836) (lf 7674638256168252833928)) (node (lf 10805780625) (lf 120410684874907) (lf 15369683030) (lf 10805780625)) (node (lf 11879702701) (lf 4501501008774590709802) (lf 11879702701) (lf 11879702701)) (node (lf 1548349) (lf 68727329366109) (lf 1548349) (lf 1548349))) (node (node (lf 14429905047) (lf 62128917192721) (lf 11677728814) (lf 14429905047)) (node (lf 12282355879) (lf 6510338127) (lf 1876064) (lf 12282355879)) (node (lf 4094107701) (lf 7584211023) (lf 4094107701) (lf 4094107701)) (node (lf 1515697) (lf 3326251) (lf 1515697) (lf 1515697)))) (node (node (node (lf 1630359) (lf 15503843527) (lf 15369109520) (lf 1630359)) (node (lf 103914386186381) (lf 9003002018649834406036) (lf 12214829110) (lf 103914386186381)) (node (lf 128654538801323) (lf 893029) (lf 15704457322) (lf 128654538801323)) (node (lf 101167352135830) (lf 549502383035138098) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11745239183) (lf 129206509478091) (lf 128653061865496) (lf 11745239183)) (node (lf 18143888220177) (lf 66526963769417) (lf 119860592590926) (lf 18143888220177)) (node (lf 4058562945784431820814) (lf 127008761233574) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 1531963) (lf 66527433523256) (lf 1531963) (lf 1531963))) (node (node (lf 116560313417877) (lf 4058707078566841499662) (lf 133051376877596) (lf 116560313417877)) (node (lf 1417385) (lf 120410617757850) (lf 133055269191766) (lf 1417385)) (node (lf 11879653521) (lf 129758144512170) (lf 11879653521) (lf 11879653521)) (node (lf 12685107381) (lf 563017030879117372) (lf 12685107381) (lf 12685107381))) (node (node (lf 119307817394313) (lf 1728595) (lf 128654538260526) (lf 119307817394313)) (node (lf 3825606697) (lf 53332555800657) (lf 16241279072) (lf 3825606697)) (node (lf 16443154611) (lf 7449960495) (lf 16443154611) (lf 16443154611)) (node (lf 614467) (lf 3342661) (lf 614467) (lf 614467)))) (node (node (node (lf 11342651529) (lf 14027399367) (lf 133050571571216) (lf 11342651529)) (node (lf 6936696433977169445004) (lf 423386749323591702) (lf 12483035194) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 1941733) (lf 1015920) (lf 4094042157)) (node (lf 66524279136309) (lf 134156727763122) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 1695887) (lf 128656686547147) (lf 10201563160) (lf 1695887)) (node (lf 10805813401) (lf 119311441666201) (lf 128656685744206) (lf 10805813401)) (node (lf 96768768688294) (lf 66528037642313) (lf 96768768688294) (lf 96768768688294)) (node (lf 4501284809600976371738) (lf 8389615675) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 12282175639) (lf 114363102445710) (lf 786467) (lf 12282175639)) (node (lf 1876141) (lf 68725718605853) (lf 15369715802) (lf 1876141)) (node (lf 102816619602099) (lf 1941613) (lf 102816619602099) (lf 102816619602099)) (node (lf 12684992669) (lf 909407) (lf 12684992669) (lf 12684992669))) (node (node (lf 7969822190145161576584) (lf 133605361361107) (lf 11677958190) (lf 7969822190145161576584)) (node (lf 12416589993) (lf 436900846807679008) (lf 15705350250) (lf 12416589993)) (node (lf 12685058197) (lf 62129856946281) (lf 12685058197) (lf 12685058197)) (node (lf 1745097) (lf 3309923) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1237129) (lf 1630279) (lf 95667175669776) (lf 1237129)) (node (lf 14698127515) (lf 7852499029) (lf 12214599734) (lf 14698127515)) (node (lf 58827831894059) (lf 106994141352965631956762658) (lf 128658296356966) (lf 58827831894059)) (node (lf 279253966913945622) (lf 508967238281003056) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 95118293082253) (lf 15638143177) (lf 100065759117336) (lf 95118293082253)) (node (lf 10403111055) (lf 118211594469526) (lf 133053390143546) (lf 10403111055)) (node (lf 12685025453) (lf 495453140528185382) (lf 12685025453) (lf 12685025453)) (node (lf 12416639157) (lf 68727597867061) (lf 12416639157) (lf 12416639157))) (node (node (lf 7674566190327676371080) (lf 15906480331) (lf 117658213859356) (lf 7674566190327676371080)) (node (lf 1319057) (lf 4501428942933745877018) (lf 119861129461846) (lf 1319057)) (node (lf 62125695688749) (lf 4501501009324950700106) (lf 62125695688749) (lf 62125695688749)) (node (lf 103366643826842) (lf 8255266875) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1499287) (lf 62127843434513) (lf 113261375242286) (lf 1499287)) (node (lf 127005338443943) (lf 121510263619740) (lf 14630715482) (lf 127005338443943)) (node (lf 133053122248883) (lf 130307430383788) (lf 133053122248883) (lf 133053122248883)) (node (lf 12685025441) (lf 3178789) (lf 12685025441) (lf 12685025441)))) (node (node (node (lf 1368207) (lf 15503794375) (lf 117657408552976) (lf 1368207)) (node (lf 1286173) (lf 14832836821) (lf 12214730806) (lf 1286173)) (node (lf 129205167038635) (lf 133056343867619) (lf 15436054630) (lf 129205167038635)) (node (lf 101717107957911) (lf 1990771) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1187983) (lf 58829979639883) (lf 119856968712216) (lf 1187983)) (node (lf 10738647182) (lf 66526426882073) (lf 786499) (lf 10738647182)) (node (lf 26941189349415) (lf 127558852821158) (lf 26941189349415) (lf 26941189349415)) (node (lf 12416622745) (lf 66528238960728) (lf 12416622745) (lf 12416622745))) (node (node (lf 99516339658901) (lf 1695823) (lf 126454307012636) (lf 99516339658901)) (node (lf 352291) (lf 120960977617098) (lf 126458199326806) (lf 352291)) (node (lf 11879702697) (lf 130307900334283) (lf 11879702697) (lf 11879702697)) (node (lf 68723570860085) (lf 563017031416119388) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1253401) (lf 114912858316945) (lf 11677769774) (lf 1253401)) (node (lf 127005875364007) (lf 6376087639) (lf 15435874400) (lf 127005875364007)) (node (lf 12416622771) (lf 7584210991) (lf 12416622771) (lf 12416622771)) (node (lf 1515681) (lf 3350935) (lf 1515681) (lf 1515681)))) (node (node (node (lf 1630375) (lf 15503909063) (lf 126453501706256) (lf 1630375)) (node (lf 103914654638221) (lf 1761367) (lf 113262180548666) (lf 103914654638221)) (node (lf 128655344107691) (lf 958565) (lf 15704490090) (lf 128655344107691)) (node (lf 101167352037526) (lf 133605898215603) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13892722831) (lf 129207314784459) (lf 10201464856) (lf 13892722831)) (node (lf 53328528777241) (lf 66526963769369) (lf 13825212494) (lf 53328528777241)) (node (lf 4058562945234340462606) (lf 1908841) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 4501284810151336230954) (lf 8389615731) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 1237015) (lf 4058707078566841466894) (lf 10469965852) (lf 1237015)) (node (lf 1482921) (lf 1810525) (lf 14362280022) (lf 1482921)) (node (lf 797232803100295312) (lf 129758144315562) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12685107373) (lf 1007727) (lf 12685107373) (lf 12685107373))) (node (node (lf 119309428007049) (lf 63228026216531) (lf 11677859886) (lf 119309428007049)) (node (lf 11879653543) (lf 436900847076180048) (lf 983136) (lf 11879653543)) (node (lf 12685090997) (lf 7449927759) (lf 12685090997) (lf 12685090997)) (node (lf 811075) (lf 3162443) (lf 811075) (lf 811075)))) (node (node (node (lf 92919001391241) (lf 14564270279) (lf 9664659472) (lf 92919001391241)) (node (lf 8117414157133615890572) (lf 423386749323493398) (lf 15369453626) (lf 8117414157133615890572)) (node (lf 7315267629) (lf 2007269) (lf 16241328242) (lf 7315267629)) (node (lf 66524279136297) (lf 133605831098546) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 13892968591) (lf 128657491853515) (lf 95667980976156) (lf 13892968591)) (node (lf 10805813393) (lf 119311374549144) (lf 13825343566) (lf 10805813393)) (node (lf 96768768688270) (lf 66528037642281) (lf 96768768688270) (lf 96768768688270)) (node (lf 103916399648939) (lf 8255332459) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14429659287) (lf 113813011087502) (lf 1876003) (lf 14429659287)) (node (lf 1876149) (lf 68725987057749) (lf 126458467762266) (lf 1876149)) (node (lf 133602945179827) (lf 68727060930667) (lf 133602945179827) (lf 133602945179827)) (node (lf 4228341815) (lf 909375) (lf 4228341815) (lf 4228341815))) (node (node (lf 7969822190145161560200) (lf 133605361377491) (lf 102266795671606) (lf 7969822190145161560200)) (node (lf 15637815465) (lf 436899747296051232) (lf 1876080) (lf 15637815465)) (node (lf 16443220149) (lf 62129856946257) (lf 16443220149) (lf 16443220149)) (node (lf 1876169) (lf 3342691) (lf 1876169) (lf 1876169))))) (node (node (node (node (lf 1368201) (lf 56630687948871) (lf 100065222246416) (lf 1368201)) (node (lf 120409073885339) (lf 14564368595) (lf 15369420854) (lf 120409073885339)) (node (lf 90068884532266470469812234) (lf 106994141370980030466244642) (lf 15435956326) (lf 90068884532266470469812234)) (node (lf 279253966913847318) (lf 508967238280806448) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 112710479126669) (lf 14564270217) (lf 102264782405656) (lf 112710479126669)) (node (lf 87971266216078) (lf 1777753) (lf 12483231802) (lf 87971266216078)) (node (lf 15906250925) (lf 495452590436827174) (lf 15906250925) (lf 15906250925)) (node (lf 12416639145) (lf 134705476960436) (lf 12416639145) (lf 12416639145))) (node (node (lf 7674638247921714299016) (lf 14832771277) (lf 119857237147676) (lf 7674638247921714299016)) (node (lf 88521223381137) (lf 4501428942933745811482) (lf 14362083414) (lf 88521223381137)) (node (lf 62125695688745) (lf 4501501009324950700074) (lf 62125695688745) (lf 62125695688745)) (node (lf 103366643761306) (lf 8255135803) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1761431) (lf 62128917192781) (lf 117659421818926) (lf 1761431)) (node (lf 12282306727) (lf 6510338139) (lf 14630748250) (lf 12282306727)) (node (lf 133053390684339) (lf 7584211051) (lf 133053390684339) (lf 133053390684339)) (node (lf 1548465) (lf 3309861) (lf 1548465) (lf 1548465)))) (node (node (node (lf 1630351) (lf 127008023109831) (lf 119856431841296) (lf 1630351)) (node (lf 86322065875085) (lf 16443449557) (lf 133053121708086) (lf 86322065875085)) (node (lf 129205167055019) (lf 133056612303075) (lf 15704391786) (lf 129205167055019)) (node (lf 828762948696850582) (lf 549502933931933746) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 11745239183) (lf 99739700883462732043010058) (lf 10201333784) (lf 11745239183)) (node (lf 10335993998) (lf 66526963769429) (lf 1876035) (lf 10335993998)) (node (lf 4058562945784431853606) (lf 1044962122311188646) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 12416524441) (lf 66528238960696) (lf 12416524441) (lf 12416524441))) (node (node (lf 117108525703317) (lf 52232104501263) (lf 128653330300956) (lf 117108525703317)) (node (lf 811043) (lf 120960977617050) (lf 128657222615126) (lf 811043)) (node (lf 11879702673) (lf 129207851638955) (lf 11879702673) (lf 11879702673)) (node (lf 68723570860077) (lf 563017031416119356) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 119307280507017) (lf 114912858284177) (lf 15369355310) (lf 119307280507017)) (node (lf 15503581351) (lf 6376087631) (lf 15704342624) (lf 15503581351)) (node (lf 12685058227) (lf 7449960551) (lf 12685058227) (lf 12685058227)) (node (lf 1450145) (lf 3178821) (lf 1450145) (lf 1450145)))) (node (node (node (lf 891803995751956616) (lf 5973352521) (lf 128652524994576) (lf 891803995751956616)) (node (lf 103914386137229) (lf 52232641470487) (lf 117660227125306) (lf 103914386137229)) (node (lf 1417261) (lf 1876195) (lf 16241279088) (lf 1417261)) (node (lf 100617260679318) (lf 134156727894226) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 113811198713999) (lf 129207314800843) (lf 133051108442136) (lf 113811198713999)) (node (lf 53328528777233) (lf 66526426767385) (lf 15369617486) (lf 53328528777233)) (node (lf 97318524510375) (lf 66528037642343) (lf 97318524510375) (lf 97318524510375)) (node (lf 4501284810151336230938) (lf 8389615723) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 47832447000599) (lf 114363102478534) (lf 10469998620) (lf 47832447000599)) (node (lf 1876137) (lf 68725987057755) (lf 14362312790) (lf 1876137)) (node (lf 1466419) (lf 1062978719843958954) (lf 1466419) (lf 1466419)) (node (lf 12685107357) (lf 1007711) (lf 12685107357) (lf 12685107357))) (node (node (lf 6789122479188201341064) (lf 120410953392339) (lf 133052584837166) (lf 6789122479188201341064)) (node (lf 12416524455) (lf 436900847076180000) (lf 1015904) (lf 12416524455)) (node (lf 12416622741) (lf 7449927727) (lf 12416622741) (lf 12416622741)) (node (lf 11953940565911115726914) (lf 3318163) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 900812294652559497) (lf 15638012103) (lf 9664692240) (lf 900812294652559497)) (node (lf 10805797015) (lf 118761685926086) (lf 126456320278586) (lf 10805797015)) (node (lf 11879686315) (lf 1892455) (lf 16241361010) (lf 11879686315)) (node (lf 66524279136281) (lf 2007157) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13892968591) (lf 6241787981) (lf 100066027552796) (lf 13892968591)) (node (lf 1319069) (lf 119311240331416) (lf 133054732320846) (lf 1319069)) (node (lf 96768768655502) (lf 128108407095464) (lf 96768768655502) (lf 96768768655502)) (node (lf 103916399583387) (lf 8255332443) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 12282175639) (lf 1712209) (lf 100067235512366) (lf 12282175639)) (node (lf 125356406571176) (lf 68725987057741) (lf 128657491050586) (lf 125356406571176)) (node (lf 133603213615283) (lf 68727060930637) (lf 133603213615283) (lf 133603213615283)) (node (lf 4228341807) (lf 778303) (lf 4228341807) (lf 4228341807))) (node (node (lf 1269787) (lf 119861130461395) (lf 113261912113206) (lf 1269787)) (node (lf 15637881001) (lf 1859683) (lf 16242221170) (lf 15637881001)) (node (lf 1499191) (lf 62129856913489) (lf 1499191) (lf 1499191)) (node (lf 1745101) (lf 3187075) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1630345) (lf 127008023060679) (lf 102264245534736) (lf 1630345)) (node (lf 14698373275) (lf 14832804051) (lf 126456051843126) (lf 14698373275)) (node (lf 102816082665643) (lf 133606435250403) (lf 133056342933606) (lf 102816082665643)) (node (lf 279253416822489110) (lf 508967238012370992) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 1171471) (lf 15638012041) (lf 113259898847256) (lf 1171471)) (node (lf 10738679958) (lf 66526963769431) (lf 12483264570) (lf 10738679958)) (node (lf 15906349229) (lf 128108608643271) (lf 15906349229) (lf 15906349229)) (node (lf 12416639129) (lf 66528306077785) (lf 12416639129) (lf 12416639129))) (node (node (lf 7674638256168252850312) (lf 15906513101) (lf 10469769244) (lf 7674638256168252850312)) (node (lf 10805813393) (lf 4501428942383386017818) (lf 14362124374) (lf 10805813393)) (node (lf 62125695688721) (lf 4501501009324950503466) (lf 62125695688721) (lf 62125695688721)) (node (lf 102816283967642) (lf 68727732084829) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14429905047) (lf 62128917192777) (lf 119858445107246) (lf 14429905047)) (node (lf 127005875314855) (lf 6510338135) (lf 827488) (lf 127005875314855)) (node (lf 1482805) (lf 7584211047) (lf 1482805) (lf 1482805)) (node (lf 1548449) (lf 3326245) (lf 1548449) (lf 1548449)))) (node (node (node (lf 1368215) (lf 14430101703) (lf 9664462864) (lf 1368215)) (node (lf 103914386186389) (lf 16443482325) (lf 12214796342) (lf 103914386186389)) (node (lf 102266259734699) (lf 827491) (lf 133056611369066) (lf 102266259734699)) (node (lf 101167352135846) (lf 549502933931802674) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13892722831) (lf 120410416455883) (lf 126454038577176) (lf 13892722831)) (node (lf 1318945) (lf 66526426865689) (lf 117661569302606) (lf 1318945)) (node (lf 4058562945784431853582) (lf 127558852591782) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 833265998702641304) (lf 66528238829624) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 98966516727957) (lf 4058707078566841499718) (lf 10469900316) (lf 98966516727957)) (node (lf 10773348927599370633250) (lf 120960977551514) (lf 14362214486) (lf 10773348927599370633250)) (node (lf 11879686289) (lf 129758144512202) (lf 11879686289) (lf 11879686289)) (node (lf 68723570860061) (lf 563017031415988284) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 101715094446217) (lf 114912656949392) (lf 126455514972206) (lf 101715094446217)) (node (lf 15503646887) (lf 6376054863) (lf 917600) (lf 15503646887)) (node (lf 12148170901) (lf 7449960527) (lf 12148170901) (lf 12148170901)) (node (lf 103366442483872) (lf 3293509) (lf 103366442483872) (lf 103366442483872)))) (node (node (node (lf 10268844169) (lf 7047094345) (lf 9664593936) (lf 10268844169)) (node (lf 121508719730829) (lf 423386749323591750) (lf 119859250413626) (lf 121508719730829)) (node (lf 4094009387) (lf 1908965) (lf 983152) (lf 4094009387)) (node (lf 1515577) (lf 134156727894194) (lf 1515577) (lf 1515577))) (node (node (lf 1433743) (lf 119860593524939) (lf 10201530392) (lf 1433743)) (node (lf 53328528744465) (lf 119311441764505) (lf 126457662455886) (lf 53328528744465)) (node (lf 97318524477583) (lf 62129454243913) (lf 97318524477583) (lf 97318524477583)) (node (lf 4501284810151336165402) (lf 8389615707) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 1253527) (lf 114363102478478) (lf 14362001443) (lf 1253527)) (node (lf 1482925) (lf 53332555816989) (lf 14630518874) (lf 1482925)) (node (lf 63225878470707) (lf 129207784521898) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685058205) (lf 1007679) (lf 12685058205) (lf 12685058205))) (node (node (lf 7969714099905612644488) (lf 133605092925651) (lf 11677925422) (lf 7969714099905612644488)) (node (lf 15637749927) (lf 436900847076114464) (lf 15436914790) (lf 15637749927)) (node (lf 16443187381) (lf 7449731119) (lf 16443187381) (lf 16443187381)) (node (lf 1679561) (lf 3162467) (lf 1679561) (lf 1679561)))) (node (node (node (lf 2885804043) (lf 14564335817) (lf 85772107743256) (lf 2885804043)) (node (lf 10805797007) (lf 118761685926038) (lf 128655343566906) (lf 10805797007)) (node (lf 12684992683) (lf 495453140528414790) (lf 1015928) (lf 12684992683)) (node (lf 66524279119897) (lf 68727597867123) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 97317584773257) (lf 14027432139) (lf 102265050841116) (lf 97317584773257)) (node (lf 10805780625) (lf 1794139) (lf 13825409102) (lf 10805780625)) (node (lf 96218677297294) (lf 1925227) (lf 96218677297294) (lf 96218677297294)) (node (lf 102816351084699) (lf 8255332411) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14429659287) (lf 62128917192783) (lf 102266258800686) (lf 14429659287)) (node (lf 1368103) (lf 68725987057693) (lf 14630649946) (lf 1368103)) (node (lf 133603213631667) (lf 68727060930605) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228309039) (lf 67077592039486) (lf 4228309039) (lf 4228309039))) (node (node (lf 50031738724379) (lf 133055269994707) (lf 117659958689846) (lf 50031738724379)) (node (lf 15637749897) (lf 63229100089443) (lf 1876088) (lf 15637749897)) (node (lf 34638441930775) (lf 62129722695729) (lf 34638441930775) (lf 34638441930775)) (node (lf 1876173) (lf 83572547584016) (lf 1876173) (lf 1876173))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a2290c27b0539 0x93a291c40f028e 0x93e12f836905d2 0x14961b38369096d) (w 0x95a293c21f0401 0xa82294c25b0432 0xdac237452b80be 0xdd4239452d8a0a)) (q (w 0x13ca296c52d06ce 0x10ba297c4eb066a 0xacc21945318566 0x13aa299c51709de) (w 0xca2298c5090a62 0x241504535860e 0x80229cc2590a6f 0xcd41d5453b8572))) (q (q (w 0x141413484128a7b 0x150600582588a7f 0x96a2a1c0df0641 0x8d416545458012) (w 0x152607b833c8a8f 0x9642a5c23f0a4d 0x9ac13682008a9b 0x9b6006825684d7)) (q (w 0x4fa2a7c0110155 0x3a40c94551821a 0xbe22aac05d0aa7 0xb5c227455784ba) (w 0xa9c29e455989be 0x157619983aa8ab7 0x157e13480b705f1 0x15861b2836d0a09)))) (q (q (q (w 0x158e17282e70985 0x158c26282eb09ad 0x15362a6825a8acb 0x110a2b3c103025d) (w 0x130c21482d70172 0xbe417b82a70566 0x3b419740b9815e 0x15ae03380ac8ad3)) (q (w 0xf320bbc1770749 0xe0a0e5c3a30396 0xc8a2b6c1450676 0x15c61b6856f866a) (w 0x2aa2b9c3350761 0x8d4226457583d6 0x152a2bbc4450882 0x3ac195454b850a))) (q (q (w 0x15ee0d580dc8af3 0x2a22bec05b0155 0xedc253457f807a 0xf841f84581892e) (w 0x9521f8c3e703ea 0x6b42bd4583841a 0x14ee15b853a8af7 0x161617482ef0989)) (q (w 0x161e23282e708d1 0x162627482e509b1 0x120c23f82a7091d 0x16360a480dc8b17) (w 0x4ea2c7c50108f2 0xecc1e74591807a 0x163c0a584788b27 0x165626480dc8b1f))))) (q (q (q (q (w 0x3722cbc3ed03e9 0xf841f345998a02 0xc6c1cb43e1819e 0x21c05643e7862a) (w 0x126417384948b37 0x167e01e80ac8b3b 0x1422d0c2730585 0xecc1ef45a3811e)) (q (w 0xc5418d83948b4b 0xdb41b3850c8b4f 0x7440ac81c08b53 0x87c11f826e8b57) (w 0x11ca2d6c25904b6 0x11c22d7c50d06e2 0x16be2d7836b06ca 0x16c623282a708ed))) (q (q (w 0x16ce234837109d9 0x111c27a82d909ad 0x7e40fe826e8b6b 0x16e61cf83ae8b6f) (w 0x9622ddc0550309 0x40c0db45bd8422 0x126422381b7839e 0xf5403e80870106)) (q (w 0xaac1d745bf87ba 0x170e1ad83448b83 0xeba2e2c3350701 0xd6c1e545c78566) (w 0x172e0ab838c8b93 0x70a2e6c20f04b5 0x4ca0b9c16b02e6 0x173e1ee83d90206)))) (q (q (q (w 0x174625982ed09ad 0xf541c782950305 0x304213429587ba 0x17560e785928ba7) (w 0x171a2ebc2b305f5 0xd6c1e845c7833a 0x176e00882588bb3 0x44a2eec19d0309)) (q (w 0xa1c17145df823a 0x61606f81848bc3 0x12f21a4c2ff0691 0x11f22f1c4f105d2) (w 0x12fa2f2c48305d2 0x13d22f3c4f305d2 0xb322f4c4c105d2 0xba425845eb810e))) (q (q (w 0xeba2e8c5d105ca 0x55c0dc45ed833a 0x4ca0dcc3dd07aa 0x8d41a745ef81c2) (w 0xc2e18a830a8be3 0x10b22f9c0390155 0x17d6279819d0182 0xa522fbc23504b5)) (q (w 0xb9c2574295873e 0x159411a85f98966 0x3840c045fb8b0a 0x43409d45fd88d2) (w 0x180613483868bff 0xe12301c1010371 0x51c097460586b2 0x16162c285f88c0f)))))) (q (q (q (q (q (w 0x17be1ee83d90bdd 0x4ea2fcc0e10261 0xbea304c11f0246 0x5540c042fb84d2) (w 0xf741ec812e8c17 0x183e01c85e48c1b 0x184624982e90931 0x12da309c0390ba1)) (q (w 0x174a30ac4eb05d2 0x179c2fa819d05d2 0xfce1fe83f28ba7 0x185e0fa822d07da) (w 0x2b230cc39f0981 0x187601c861b801e 0x96a1c2c35b0709 0x4c151461f841a))) (q (q (w 0x802311c00f0c43 0xf412b46258516 0x18a600982a08c4f 0xa8a2a5c54b0541) (w 0xf742ee462b841e 0x90612082cc8bbb 0xc82316c39f0759 0xcd41c1462f81c2)) (q (w 0x177607085dc8c63 0x159a319c35b0701 0x96a2b3c3dd07b2 0x5ec1d24635807a) (w 0x18de0af819482f7 0x33a31cc335070d 0xbbc23243f187e2 0xf740c3463b88c6)))) (q (q (q (w 0xbac233463d81c2 0xc54184463f88ca 0x12e417484ec8613 0x118c17484688c83) (w 0x191613482f88c87 0x14aa323c27b053d 0xa3c1ca452b8a76 0xbd2324c279059a)) (q (w 0x904168464b85a6 0x19361e285a08483 0x193e1108219065d 0x942328c0870385) (w 0xd0a329c36904be 0xd0e1da836506b6 0xec232ac26105f1 0xa8a32bc3350566))) (q (q (w 0xb541624659841a 0x9b412a465b876e 0x197605f80aa84db 0xe5a32fc0570066) (w 0x99c1c0466182be 0x20c0544337866e 0xe02332c0bb0cc7 0x15414d466784be)) (q (w 0x19ae029829a8cd3 0xbd2336c3350ccd 0xedc23c466f85ae 0x19ce15982f48ce3) (w 0x100a33ac2d505e9 0x81414d467784c2 0x19ee16f82f48cf3 0x39607281a90325))))) (q (q (q (q (w 0x1d233ec3b907bd 0x4c195467f802e 0xcf4341c3290d03 0xc1c342c36301a2) (w 0x14f4239468783fa 0x1a2e19a831e8d13 0x1a3623784730a5a 0xbca347c3b707bd)) (q (w 0x14b42e2469185aa 0x19b22e2c46f08e6 0xd64239866d86e6 0x1a56344846e8d27) (w 0x6d234bc66d08c5 0xe0234cc1cf00fe 0x4414f469b84ba 0x80c346469d853a))) (q (q (w 0x1a7e23b80650546 0xa34350c39505fa 0xe7434a46a38d3a 0x2f4044469588ee) (w 0x11da352c0ab015a 0xbca349c4630d26 0x1aa613686a784ba 0x18fc23482d50d26)) (q (w 0x18fe23784670d46 0x18fc23486a30b61 0x18ac10785448c7f 0x1a4e33684768a8b) (w 0xc7a351c68b08ed 0x9bc017825b0406 0x11e218fc33504da 0x16c4234463f8c7e)))) (q (q (q (w 0xa3434e86950d57 0x18fc1a5c34b072a 0x11cc18f86968c7f 0x118a18fc35908d2) (w 0x11dc18f83730d52 0x16c423482e708de 0x1a741ca846505fa 0xb4c145828f08d2)) (q (w 0xd2c31f81fd0596 0xd2e15585ec863f 0x43a31fc0c30155 0x1a1c18f4695837e) (w 0xe741e5431f88da 0x1a8a343c479072a 0x14b423982550406 0x1a4c231469788de))) (q (q (w 0x1a4e23784730d2e 0x4c34bc0110325 0x1a1c17e86928d47 0xedc123824306b2) (w 0xc7c100847905aa 0x3c0c8468788da 0x1a1c2344693831e 0x1a1c16584668d0f)) (q (w 0xc7c10082490486 0x5c41d2468788da 0xc1c356c3950736 0x11b418f86870d5f) (w 0x9b43338462863f 0x118c34d826c8d0f 0x14b423b83350cce 0x11a4237835908e6))))))) (q (q (q (q (q (q (w 0xedc16a82c08d63 0xb94358822908f2 0x1ac6234831f04e2 0x14b423b83350d0d) (w 0x804121824708e6 0x11a4358846704f2 0x11bc18f835908da 0xfdc1fe83ec8d0f)) (q (w 0x6940c743ed83ea 0x1ace12f82f28d63 0xd841ab8695059d 0x9e410082430492) (w 0xccc3414695860e 0x1ade10883308d6b 0x152619485490661 0x84c15f827d063d))) (q (q (w 0x1a1c23683070a92 0x1ae40fe86848d73 0x1a16343846d060e 0xe94069833d0d01) (w 0x119c13c8695072e 0xc7c23685490d0a 0x1a4218fc687060e 0x14b4347468185ca)) (q (w 0x1a1e11885448d0b 0x802348c0c10155 0x7d2343c46d0d0e 0x8cc16541f587de) (w 0x1acc16982d508ce 0x118c321869d054a 0x11b410084690d0e 0x8c435443ef88e6)))) (q (q (q (w 0x16c416a86b308c6 0x804234846505d6 0x1a1e1f7846d08e6 0x118c31d85b10d65) (w 0xb4c122826d08d2 0x1a1c23382330596 0x11cc236820107de 0xac05543ef88f2)) (q (w 0xb12343c0650c77 0xe0234ac3c500fe 0x76c22f46a986ba 0x11dc102868c8d73) (w 0x2a235dc46508de 0x20435ec0a70012 0x96c019826e8d7f 0x18c05546c184da))) (q (q (w 0x76c22e80390d87 0xb8405e86bf08be 0x582170c46303fa 0x2a402780630102) (w 0x9bc061865f0156 0x1a34101803904b2 0x1a14170829102de 0x118c15f83ef03fa)) (q (w 0xe641ca82fd0d76 0x15c2f9404f88ee 0x13e027847882df 0x1a22148c237069d) (w 0x13c1ce84690b62 0x16b2027c46f08ee 0x1a3432f82030072 0x11dc35d84630576))))) (q (q (q (q (w 0x13c146839505fa 0xaee350804f87de 0xaec170c28d0d39 0x14f2027c04f07de) (w 0xaee359866d0792 0x8d434682030d81 0x11bc0fe82bb08c6 0x11a42d8839505fa)) (q (w 0xfbc23b804f08ce 0x11ca15dc47908e6 0x118c1028469049e 0xa3c16585470452) (w 0x119c23783ef0576 0x1a7c027c465009e 0x151215dc39505fa 0xb8415d43c9846a))) (q (q (w 0x119a027c3ef009e 0x161c23482e50792 0x1572027c04f0c86 0x1a7423b86830b62) (w 0x11a41ca828d073a 0xb86106829c8577 0xaee02783070575 0x11b42a48203049d)) (q (w 0x804118846308e6 0x8a423684690576 0xc7c0278307069e 0x5de18d8176809f) (w 0xcf215dc31b0749 0xc641b1433d862e 0x5ee147817a86c7 0x8b20e5c3b90395)))) (q (q (q (w 0x32c08241f183e2 0x41606683028197 0xc12116c0cd0601 0x174072428f819a) (w 0x396172865a80bb 0x2e20dbc3b9036d 0xba417c40b98ac6 0xc0e17286748603)) (q (w 0x19a2182c2e50585 0xf8c06743a58552 0x33e1f280ce87c7 0x7d21f2c3fd07ed) (w 0xfac1f441f587ea 0x4160f9810487d3 0xa3a116c1f30459 0xc3c08241f383e6))) (q (q (w 0x8b6187822c820b 0xc320f9c30f03e5 0xc6c0bd428f862a 0xc361b5856c82f7) (w 0x194a0dbc1dd036d 0xbac326430f85d2 0xfae1e083de8637 0x44210ac21507e1)) (q (w 0x71c0e183ef823e 0xfde117826c87eb 0xa261cb82890735 0xf7a1fec22b0685) (w 0xdbc1ef455d8b5e 0x11c41a184728ac7 0x16b61da83de8adb 0x64a326c21104b5)))))) (q (q (q (q (q (w 0xbf41fe465381de 0x11c42d783ea87fb 0x196e138839887d7 0x7c61a2802103e1) (w 0xa8a32fc3b50ab9 0x1fc16146698426 0xb0e1b4838080ff 0x29a336c3590701)) (q (w 0x4841b1467580c6 0x1a7e1a783570d13 0xf7a350c3bd07bd 0xe7c29e46b386d2) (w 0x1b0613882968d77 0x96a362c6b308e5 0xd941ef46c78022 0x1b2e164826c8d93))) (q (q (w 0xe4366c0650155 0x175616c85d48d9f 0xfc61af835d07e1 0xa8a34fc2350d3d) (w 0x11b406e46d1801a 0x1b5617e83908da7 0xf2a160c2710581 0xc1c1a746d7873e)) (q (w 0x1b6e103832e8db3 0x13a36ec0af05f1 0x9e6236820104f2 0x19a236fc02b0151) (w 0x9ec34e466980d2 0x1abc0fc804e8dc3 0x88c14e46af88da 0x1b8e02782070a6a)))) (q (q (q (w 0x11e22e4c39f0b91 0x1b9636284750766 0xc7c09081f706c5 0xc7e18386d906ae) (w 0x82c198800b0c35 0xc7c11982c904f2 0x9e637283070d5e 0xbe236cc20b0661)) (q (w 0xed423c46e784be 0x9e6362827908e2 0x117c374c3b908f1 0x70a375c6c50bd6) (w 0xe64171817b010a 0x13c0af81f703f2 0xed41dc847108be 0x19ac053417b88f2))) (q (q (w 0x2ec33b83008cd7 0x11bc102866b015e 0x21423285b104f2 0x13c0fb81f905c6) (w 0x1bac37283b508e2 0x1b1423c83b908be 0x9e423782050d82 0x119a13cc5b108ca)) (q (w 0x1b1413c82e38ce2 0xc0610982a084f3 0x71c0e2816d02c5 0x117c13d85ea8cd7) (w 0x9e436286e50dd2 0x19c60ce86568bd7 0x80c14e82b90842 0x11bc35682fd0d1a))))) (q (q (q (q (w 0x11c402786e303f2 0x11e40bd83b508ba 0x11cc13d847708da 0x9e436285eb0dca) (w 0xb02027c6c505c6 0x5ee18f86af0452 0x119a027c04f08d1 0x8e416742798d1e)) (q (w 0xae60af818e853b 0xbda160c22b04a1 0x20c35e42e385be 0xd5c12486888bd7) (w 0x1941804677869e 0x1a3603282a08d13 0xa82357c25f05ed 0x2ec36f46c18412))) (q (q (w 0x5ac0b240bb8106 0x3bc0b2c1950326 0xd8408746c580c6 0x149a371c34f06ae) (w 0xb2a293c28b048a 0xc1c34146e584fe 0x1bae08581c08dd3 0xb0e12f835b0585)) (q (w 0x802376c3ed0209 0x16b42384245848a 0xfb61f681f28ddf 0xf8a378c15f0d25) (w 0x1b921f1c1f307ca 0x1bce34f867703fa 0x1b3237ac20d0651 0x2bc05b84030066)))) (q (q (q (w 0x1be601980a88def 0x1082010c0210c2d 0x1bdc17a4617816e 0x48408746f78842) (w 0x14e610785388243 0x834150800f0661 0x1bf601782568df7 0x9a437fc0b505ed)) (q (w 0x1bce11a86f28e03 0x1bf613486fd0805 0x160c118853b0ded 0xa94027846308da) (w 0xeac1bc83ca8463 0x14b43504583873e 0x1b5e1d986d68def 0x13c23182310a71))) (q (q (w 0xa8402f84208463 0x97417982a50566 0x13c231820d0462 0x1bdc118c47708d2) (w 0x9b237bc47508ce 0xd642e24703846a 0xc2c1a7870304ba 0x11dc37b82350462)) (q (w 0x11e2118c04f08c6 0xef435084730b06 0x118c37e82f28b07 0x1b2c16745c5809e) (w 0x11ca2a3c2350a8e 0x160c23382350b8a 0x1a9c027846308ea 0x11dc23482310b62)))))))) (q (q (q (q (q (q (q (w 0x150610685408463 0x15222c1c39f0b25 0x8842a445938446 0x11cc2e484788b8b) (w 0x8c423b84710776 0xdec1e5423188ea 0x9621bdc39f05e6 0x1a9e10885c9805e)) (q (w 0x11c2365c0390159 0xedc0bd465f8cbe 0xc7a0bdc3eb08f2 0x7c42b6431f846a) (w 0x165c1f283f3020a 0xf2c13282670742 0x16bc1da835b05e6 0x5ec233831f08e2))) (q (q (w 0x118c230846b063a 0x11e4239838b009e 0x5ee234823108ee 0x1bf20f8c27b0791) (w 0x118c11a82f304ba 0x197c2338473009e 0x11a423c817b0d0a 0x884111853882f7)) (q (w 0x11b418385350a92 0x7c413c431f841a 0x8c4027846308ca 0xc7c1f541f188f2) (w 0x16c4106852108ce 0x9e60278463054a 0x9e429682a703e1 0x11a4118817b08ee)))) (q (q (q (w 0x9e429684790dde 0x5ee234823102f6 0x15020f8c16d02c1 0x1bd419883330d36) (w 0xcdc0104231841a 0x11ac17f856d068a 0x16bc1d9804f08c2 0x86238847306b6)) (q (w 0x119c16985570a8d 0x118c234817b05aa 0x8c42374279809e 0xa3c2d7802106b6) (w 0x13c231827908e2 0x5ec16a82dd05b6 0x8c6239847508d2 0xc2c13cc6e30d3d))) (q (q (w 0x83c12d80090602 0x21611a82cf010a 0xa3c01086fb08dd 0xb4c11882a5010a) (w 0xb7c21d82dd05b6 0x5ec23c82d508ce 0x11d4027846308d2 0x16dc017864c8043)) (q (w 0x8d437986e50616 0x118c010855d0a8e 0xb5423382d3009e 0x11d41d9846902f6) (w 0xbe4234402188f2 0x5ec169854704ba 0xb32042c04f08c6 0x10ec169827b0106))))) (q (q (q (q (w 0xb54233802105be 0x86234817b08f2 0xb5423380850cbd 0x16c40bd846908f2) (w 0xa02010c4690042 0x164c1944085850a 0xc7e00782a08463 0x100a19bc2470401)) (q (w 0x20c16743a18c8a 0x2bc33143c9846a 0xb7c21d80210072 0x5ec23c82d508ce) (w 0x86027846308d2 0x17b2027c2730531 0xb5c162417b873e 0xfae33d843a87cb))) (q (q (w 0xfac05780c70741 0x16430b86448743 0xfce05a864487d7 0x2aa230c2fd0641) (w 0x4041a2446b8066 0x88c07d833c8a43 0x150618385488a73 0xbd22a3c0650159)) (q (w 0x162c17c455785ce 0x157623f848305ce 0xb3a2b6c3c10911 0x15c05545938c96) (w 0x11ec04384808b2f 0x122a2d8c3b9076e 0xb3c24045ed828e 0xbdc11482d305aa)))) (q (q (q (w 0xddc05380af04a2 0xbbc1ef46178906 0x197e040843c8c97 0xbbc30b85b10c95) (w 0x197c053461786ee 0x11ec2ae80af016a 0x1242325c48303ba 0x120c130864b0c2e)) (q (w 0xac23e845d080a 0x9c0048039006e 0xdc22e46178526 0xddc01c847c8c97) (w 0x5a4067465f8c96 0x1a6e02d84228d0b 0xa9430786dd014d 0x185c23f80090542))) (q (q (w 0xe423e8261001a 0x183e01584050906 0x123c2f682610c71 0x11f401584050916) (w 0x17b632f84830072 0x6b40f785a300e9 0x88c15e833d01a6 0x17b4243832f0a72)) (q (w 0xa84142860f013e 0x2c000800d0546 0x192c30b847f0012 0x10f40418480890f) (w 0x168e007813c8a73 0x123c2c582b30d35 0xb7c331843c8b17 0x19ba2f6c48105ea)))))) (q (q (q (q (q (w 0xdac1ef460f8552 0x121c18185ec8c2f 0x18e60a6813c8bdb 0x8a4359825b08f9) (w 0x10f4041848101ca 0x16c417385ed0166 0x1244241858b0916 0x4404e807d090e)) (q (w 0x15c211806508fe 0x97c12c847c81cb 0x10f4059855d04ba 0x11740ee847b0102) (w 0x121c31c84830916 0x3c008842301ca 0x396202806500ae 0x18ac10782c904b5))) (q (q (w 0xa84142854c88fb 0x10122aec62b041e 0x121c07280ab0186 0xbdc134848a81cb) (w 0xaa42ab45b181ca 0xb7c16a85388aaf 0xe161b283848a73 0x14e624885390b61)) (q (w 0xb9c23f80650ab9 0x121c24285390bca 0x2dc24145398906 0x16c402b84228b63) (w 0x39429c80af0156 0xbec24540e5890e 0x10f416f80c3080a 0x2b42c58491017a)))) (q (q (q (w 0x121c07280a9015e 0xb9c17c40e58906 0xed42ec42fb8552 0xcc41a6813e890f) (w 0x5b40e3453981da 0xb5c182416d838a 0xa3414283948b17 0xb6016813c8b63)) (q (w 0x176609e85df027d 0x8ea2efc03d04b1 0x5740e0423b847e 0xd4412182368bdb) (w 0x121406e423786ae 0x197e1ea82f28c97 0xa821d3c3a70795 0x4e2337c0ab001a))) (q (q (w 0x2c09c469b81c6 0x8ac16246dd8276 0x12640af84f0858b 0xd12371c3b90766) (w 0xa2c16643458206 0x614198428b8402 0x9c41ea8390830b 0x1b960f6813c8723)) (q (w 0x161403280ab0c46 0x180c09d46ef806e 0x3a42f2860383da 0x1bbc13d85e30dca) (w 0x21c24c80650156 0xdc2e8858500fa 0x1bbe01b85850a8e 0xa82379c4e90ab9))))) (q (q (q (q (w 0x1942b246f7810a 0x2ac05480870df7 0x1bec37946fd8932 0x1bce37780370aca) (w 0x21c0f6861d0279 0xdc24c86fd0de6 0xa1c12246f38dde 0x864122c2d1059e)) (q (w 0x18d42fd85d88433 0x1bee0328011001e 0x1bcc0d886ef006e 0xe540b881608dfb) (w 0xc2430184f10736 0x120c31a82350592 0x1b9407680e90026 0x1bf405680ab00fa))) (q (q (w 0x1bcc0d886ef006e 0xe560f6813a82e3 0x18d411dc23b04b1 0x152e2a582588dfb) (w 0x1c0e107862b0c6a 0x1594377803709d2 0x1bcc0d886fb02e2 0x16120b8c0370dde)) (q (w 0x1bce01b86ef8d9a 0x188c13d86030bc5 0x124c03e86f30dca 0x12bc03280ad010e) (w 0xba42e8803705ce 0x904145460382e2 0x1c160f381c48517 0x1bcc04f80e90dc9)))) (q (q (q (w 0x15aa379c6030bca 0x180c2f286f3006e 0x5c417382e9095e 0x1bce07581928c07) (w 0x1b92383c39f0b8d 0xf405480ad001e 0x6e426847098c06 0x44c06b81610736)) (q (w 0xc241ca847f0202 0x3b431a82350592 0x167437280e90026 0x2ac03e817105ce) (w 0xf438480870df6 0xb2431a41b98c06 0x1bec0dc820f0c56 0x180c01e8709010e))) (q (q (w 0xf403287028373 0x6e426c84c3072b 0x5c417382e50c06 0x19430980aa82e3) (w 0x6542f241b98aca 0x29a301c15502ae 0x18ae2c2861380ca 0xd3a37dc1cf0bd1)) (q (w 0x6d2090c3570242 0x5942f281570df6 0x34151827b0bc6 0x28c24c84470016) (w 0x18ac03e80870106 0xf541ee85850dde 0x18ae01c81b58372 0x8d431586c70155))))))) (q (q (q (q (q (q (w 0x13d2315c1b50372 0x11a40dc80a90b7e 0xe431584ed02e2 0x1b541ab41b5836a) (w 0xf5408081030c82 0x178c174817108c6 0x18340a384ba8b7f 0x9ec2f186030b7e)) (q (w 0x102415182710592 0x124c015800b001a 0x9c0dc80870146 0x5c423182e7095e) (w 0x2405381b505d2 0x16fe10683308147 0x7dc117824504a9 0x28e01c80a2845f))) (q (q (w 0x6dc2ce42458156 0x2a426a807d010e 0x6e412d8235099a 0x5c423285850146) (w 0x110a12ac1b505ce 0x6e400882550cc6 0x28e0da82e70146 0x6d612d821904ad)) (q (w 0x91403280a30489 0x28c06185228147 0x16242ae41b982e2 0x27423e80a3013a) (w 0x14bc31642198146 0x9562ee84f2848b 0x13da10cc2190a8d 0x11f618a83170dea)))) (q (q (q (w 0x83430f854b0cb1 0x12d417484e88a47 0x88c10e82a08a8f 0x88c07f801c843b) (w 0x84c1808015065e 0x4c406f80e10c2a 0x103c01483d907ba 0x5c410c86430966)) (q (w 0x54109861481ff 0x86432180df01c2 0x30c07f454b82e2 0x13bc05181b90182) (w 0xbfc126832481ff 0x188c13d85e30b9e 0x190c2e883d901be 0x7ac0c9424d82e2))) (q (q (w 0x5c409043258146 0x3bc311827b0616 0x19022c4c5d1064a 0x18541648589049a) (w 0x179419280ef0c46 0x21c24c84b301fe 0x3fe10c85d1015a 0x190c32081b70981)) (q (w 0x4840dbc2e902e2 0x188c13d830b02e2 0xba4249832501de 0xc9431182c90ba2) (w 0xba4220808700fa 0x1744056808301fe 0x174c2b9424d8432 0x185415280a30bce))))) (q (q (q (q (w 0xa8c14f82130432 0xba412685e50976 0x482192c21901fe 0x11040db827b0616) (w 0xc94164807d0106 0x21c07f82e90926 0x5c410c85d1015a 0x152c0c041b7863a)) (q (w 0x174c06082bd044a 0x55c13a80a307ba 0x124c192827b0bc6 0x174404380ff05d2) (w 0x1854180824d0bca 0x19410c80ad036e 0x6de1ad834681ff 0x2f422082e9088d))) (q (q (w 0x6ca10cc0a3039e 0x190c08183d507ba 0x180a0d9c21902e2 0x3fc05081b30016) (w 0x17bc2f241b38146 0x2841c886d08433 0x185417f80ff0146 0x5541fa42258bc6)) (q (w 0x178c0d98611044a 0x28c07f809f02e2 0x8620d9c33f0bd2 0x18540b88643004e) (w 0x16e42f3421981fe 0xa9410c8193032e 0x404005800d0542 0x1b4413d85e90bc6)))) (q (q (q (w 0x174407f80a30142 0xb3c12483548433 0x49c1b142258466 0x8640e2822506a2) (w 0x6cc320830b013e 0x28c05086d104f6 0x602093c5d101fe 0xf7407081570ba6)) (q (w 0x6060b886430146 0x17920d9c00b02c9 0x49c30881b30302 0x1b4413d85e30c2a) (w 0x174407f80a30142 0x2c0068330824f 0xa7c103828a8303 0x30415e42198546))) (q (q (w 0x2c13a832f043a 0x151c10c8301001a 0x28409385d1013e 0x3fc01c80a301fe) (w 0x2840b885868143 0xb7c2eb84d281ff 0x2f406084430852 0xb9c05080a3015e)) (q (w 0xb9c05084d504d2 0x8660088330824f 0x6d2112c3850999 0x102a124c5850bf6) (w 0x28405181270186 0x193c137412785ce 0x3c2c285bd045e 0x159404380ad0022)))))) (q (q (q (q (q (w 0x79c0e1422f8142 0x2841248564849b 0x28432685848493 0xa2c01385668517) (w 0xa2e09381b901fe 0xa2c164c229068d 0x40c1ad825509d6 0x15407f83d507b2)) (q (w 0x9560508127098a 0x13aa145c1570529 0x17d427983070ae6 0x13c413c81270146) (w 0x95427685fb0516 0x13d427985f50556 0x28c0b880c1085a 0x49c26285650b0a))) (q (q (w 0x49c24181b10142 0x28401c85848363 0x14a42db833684ab 0x13a4050858504ae) (w 0x17ec1a98255024e 0x284080810309da 0x49c05180c301fe 0x6e430680fe8207)) (q (w 0x64a13cc103024e 0x96c0f5809d0026 0x15942c280a3036a 0x6c409384e90142) (w 0x13d20d8c279004e 0x40c1ea83d9036e 0x6c411a84ed0452 0x49c05085850aca)))) (q (q (q (w 0x6c603181928207 0x167404385850c3a 0x6de05085650206 0x1b2a13cc28704fd) (w 0x159404385850316 0x924088428b8142 0x40408f812f004e 0x6dc14581c3038e)) (q (w 0x3fc0b883d907ba 0x21c09381b909d2 0x2842b281030b3a 0x21c1f781c6836f) (w 0x6e40dd87048373 0x13a412480a302e2 0x16740438255024e 0x5c605085650206))) (q (q (w 0x18f427580c3045d 0x14c0b881c302aa 0x6dc2418255015a 0x13a4081859d010e) (w 0x2842b280a3024e 0xb9c27740a381fe 0x28605180a1099e 0x16f2051c0e109d5)) (q (w 0x6fc0ca40ff8072 0x90c1ab4103827e 0x28c241412786a2 0x5c61b486668147) (w 0x6de1ee83d707c9 0x3720dcc14d0831 0x52c2c641bb89fa 0x90e24d80dc845f))))) (q (q (q (q (w 0x92602b80370155 0x175212ac1df0d71 0x8ac0db428b873e 0x100c16c86fe836f) (w 0xac233843b04be 0x2ac043808108c6 0x11a423980a70be6 0xf74124805708f2)) (q (w 0xa541248254852b 0x69c0f580e503be 0xc96139838e852b 0x37219bc2630709) (w 0xa240bb4355820e 0xdc09e4177872e 0xe3e16a848686af 0x2e21c8c0370159))) (q (q (w 0x98417b40b984c2 0xf96183833087ab 0x3d607c80f50271 0x4fa05fc0bf0c75) (w 0x18240e240f9806e 0x9a425d43ef820e 0xb5c22a452984c2 0x3a41ab454785aa)) (q (w 0x10ec1eb858a86af 0xacc20f454b88ce 0xacc215456588a6 0xf7432a456789c6) (w 0x161e32b84728b0b 0xcc22c4c55f0941 0x19a410981950726 0x162e03386c501de)))) (q (q (q (w 0x1084237858708d1 0x195c250458788ee 0x1094252849d0932 0xa540cb858703ba) (w 0x162c0f580ab006e 0x2c2ba458b80ce 0x90c0ed864a8b1b 0x173e159855e8b3b)) (q (w 0x17460ed858b01c9 0xf742c4c2b30b11 0x17442528295084a 0xf841fd81048ba7) (w 0x17442e98498820b 0x30c01886cc8ba7 0x11ec12a85d3080e 0x1b322c5c58b0ba2))) (q (q (w 0x4c37b45d1806e 0x90411c45d38c46 0x1941c845d585a2 0x6522eec0870baf) (w 0x2042eb45e381d2 0x179e0f585d08bcb 0x17a600686f70da1 0x21c0e245ef810e)) (q (w 0x119c0ef84808bf7 0x11a40ef84828c07 0x183616f86728c13 0x151c22282df09c9) (w 0x185630c84bc8c23 0x186620e839f0831 0x161a2dcc2b30b71 0xe4c36c80e503be))))))))) (q (q (q (q (q (q (q (q (w 0xa1414082bd0c6e 0x65c0e082a30542 0x2c00685e7052a 0x19405380870156) (w 0x152a140c58b03d6 0x9c4072860903be 0xa040df82a3032a 0x2ac005800d0bce)) (q (w 0x29c040808700fa 0x7842c581eb00ca 0x152e155817a8503 0x122e24581df08e5) (w 0x161e23f81df08c9 0x10122c5c3db070d 0x19ca202c40303be 0x1012315c3dd0166))) (q (q (w 0x108402b80bf0e02 0x151c21d84770c56 0x394245860903be 0x1af404080870c06) (w 0xa9c1f9454787ba 0x10cc21b842d07fe 0x19400786390852 0xf7412480ab083e)) (q (w 0x2a21f9c547006e 0x151c0408603806e 0x151a1f9c3f30c57 0x43411b462d8c06) (w 0x18f61308384846f 0x2aa307c0b30c1d 0xdc2a88641801e 0x143c1ce865a8c87)))) (q (q (q (w 0xb7c2a585c7060a 0x6fc288851309da 0x19400784cd01f2 0x122426e80370156) (w 0x151c1eb8643089a 0x21c03e862b07e6 0xf7430743058c5a 0x103c19b84f48913)) (q (w 0xbea307c4b309de 0x10042278263016e 0x110a17dc4890882 0x183c17d84af036e) (w 0x135c31e84b0836f 0x6dc20684df09ca 0x2ac03280110dfa 0x21c03e862b07e6))) (q (q (w 0xdc182833f0c5a 0x6de2a3814d0282 0x6f4007857503dd 0x18b40db86dd027a) (w 0x16d20dbc547006e 0xf7430641bd8c22 0xc16076813c85f7 0x8521f9c0090b45)) (q (w 0x4640788169047a 0xe0c1e683cb0702 0xe061b58386842b 0x3d6068811301e9) (w 0x14d203fc3c500fd 0x802089c2230436 0x95a244c2330c92 0xaac2124547846a))))) (q (q (q (q (w 0x88419e4575894a 0x16d60ed80e48b47 0x183615382ab0859 0x183421b82a909e5) (w 0x131415984288c1b 0x1fa307c60d09a6 0xaa4278407f85ae 0x179c3074611886a)) (q (w 0x183c03385528bcf 0x11da2a9c5b50bce 0x154c21084690566 0x2c0c9455383ba) (w 0x18ae02c85e78156 0xa5422e862d8182 0xa542aa80e488bb 0x7740ed855308ba))) (q (q (w 0x3ec07b813c83b7 0x154e1b883de88bb 0x2fa027c2eb009d 0x1a42f140bf80ae) (w 0x18f61db86988bc7 0x1ab21a2c3c30689 0xb9c1d246438b4e 0xe9600486d085cf)) (q (w 0xb1a188c31107e1 0xd9431942eb85d6 0xa5e177829687e3 0xdea319c2ef0cf1) (w 0xb9417a437b87b2 0xf6617486ae85cb 0x1b9a1a2c3710689 0xba4359464985d2)))) (q (q (q (w 0x192e01e86fc85d3 0x193e14482bb072d 0x6d232ac2d30599 0x98420e4659846a) (w 0x68c06e465b8982 0x73c2c14667834a 0x160e1ee82f2839f 0xa42334c0e90279)) (q (w 0xa4618a81ff0632 0x19ce0d281a30da5 0xcf214bc205052d 0x64a34cc32b0db2) (w 0xf7433c46ad8012 0x1abe1ab85b48cf3 0x118c20180330d85 0x2bc35cc25f04d2))) (q (q (w 0x76c1ee82f505e6 0x77435784730b6a 0x10ec05d84668d8f 0x19d205dc2df05aa) (w 0x119c05e86758106 0x119e16f82d50876 0x16d435784690d8e 0x774357847903ba)) (q (w 0x1b1e08783508d5f 0x97412f80ff08c5 0x1b56179846388d2 0x11e2373c1db0b05) (w 0xfac0c940bb8176 0xf74339815301e6 0x100c2da86af03b6 0x119c2c741db83ba)))))) (q (q (q (q (q (w 0x1b9c05d81db01ae 0x77435785b508c6 0x76e0a083848177 0x11cc0ee80bb08d1) (w 0x5042c540bb83ba 0x11bc23b83350d5e 0x1ae40ee84730176 0x7740f6846908e6)) (q (w 0x12ca05dc6af0b6a 0xbaa0eec40f04c6 0xec2ed427384e6 0xfae0ad818e85d7) (w 0xd8e1a8812706c5 0x63607480630319 0x2aa201c4ff01b9 0x7a40f68193026e))) (q (q (w 0x2ee05d86af0b6a 0x4de268839f09a9 0x2ee2da80630175 0x372231c22b068d) (w 0x16aa2c5c1d303a2 0x5da2dac0d70222 0x39c184417782be 0x57c15c86738c9e)) (q (w 0x1ae618a86668d5f 0x13fc27e839f0a01 0x372377c0dd0dcf 0x56406e46f7862a) (w 0x14641cf85148df7 0x1bfe01d813c8dfb 0x1932164c1010591 0x43436e464d8076)))) (q (q (q (w 0x1c160f686dc8e07 0x79c0db4709821a 0x1c3600982588e17 0x1c02387c2df07b1) (w 0x18a40c9470187ba 0x1c460af81c08c53 0x4fa349c6fb0d25 0x86c31247138076)) (q (w 0x1ab210dc29f0546 0x4941a842a38016 0x9c432a412586c6 0x64c07386fa8c4b) (w 0x52c34d46558322 0x1ab61db83ce8d37 0x16ea38ac10d0d35 0x4432a45bb833a))) (q (q (w 0x39c195833101fa 0x2ec0db842481cf 0x1c66320813c8e2f 0x193a38dc4f901b9) (w 0x117a38ec1a50dee 0xd1238fc0210176 0x77c23d434585fe 0xaa402747218176)) (q (w 0xa425e472380aa 0x2d405983fe8e4b 0x1ca627480dc8e4f 0xacc395c0a105e5) (w 0x1cbe01482508e5b 0xf7a398c4f701b9 0x86c16647338142 0x13d210dc27b0482))))) (q (q (q (q (w 0x42c38842418772 0x7840d1871d0e6b 0x1b8c39cc6f10e6f 0xecc27883b509da) (w 0x1b8e120849909ea 0x17f239dc0e10b75 0x70c0e28155021a 0x21c35e81e70bea)) (q (w 0x135c120849907ae 0x13d41da84ed076e 0x1b72120c6e30906 0x17d608681c103ca) (w 0x18c0c8858d0329 0x7040c48138832b 0x2ec0db84928313 0x8141b982528b1b))) (q (q (w 0x17f60bb86f084a7 0x2ec2c386e3892a 0x13541da87330252 0xbfc268834105fa) (w 0x12bc1fb869e85ff 0xd06267825d04be 0x4a42c383750259 0x193a1fbc47f01c2)) (q (w 0xf840b381990c16 0x131c1fb81450286 0x384094858708ae 0x13420b3c4d308fe) (w 0x13541d983b90dc6 0xe7c1d183e287ef 0x182e381849487c7 0xf3c1e8811b07c5)))) (q (q (q (w 0xf3e1dc860a8237 0xb6c0fa43e389aa 0x43409286dc83eb 0x1254086812485b7) (w 0x1a4a1f1c3b907c6 0x13241a8810b00ba 0x182e1b3873280bb 0x9943544693899e)) (q (w 0xac41cf83ec8d53 0xfb61d883ad055a 0xd421f1c3e309a9 0xfdc0b381010cda) (w 0xfec1a083e308ca 0xedc26881f30986 0x131426a86930766 0xcd41b384cd05fa))) (q (q (w 0x1b0a0b3c4d3099e 0x12bc20580330186 0x13141c3825f04d2 0xe74330813683e7) (w 0x65c316860e8683 0x198619a83ad0a7a 0x19d4221466d89a6 0x19d616a82df0986)) (q (w 0xb6c2c383410cd9 0x59c05d849509a6 0x59e17e84cd099e 0xd409d82c904ad) (w 0xc8c10185c884af 0x119417f83470256 0x102c1c1814104ae 0x97412f8269095e))))))) (q (q (q (q (q (q (w 0xed41ad84c507e2 0xcd40b3836d09aa 0x6da095c4cf09a6 0xd0430781678182) (w 0x125426983ad0762 0x95c20542c98176 0x7c06542ff895e 0x4540808362803f)) (q (w 0x43e08783628197 0x7e096801f0261 0x1bca08ac2dd03e9 0x1bb2098c0eb0432) (w 0x85c11e8283073e 0xe1424383cd0706 0x7d61da836506b6 0x4161cf83a30209))) (q (q (w 0x1bca10bc0ed0d6d 0x3ec07e823d87e6 0x3f62bc80eb0d32 0x9961f682650711) (w 0xa0e195845d0d31 0x996132835d07d9 0xde408a83a705e5 0xfe4132833906fa)) (q (w 0x134c1ef8365045a 0x131c09584c5099e 0x28426a83b90952 0x102c0a6825685bb) (w 0xa0a12bc269095e 0x4ac26582fd007a 0xda4257836b08ca 0x99c1c44323899e)))) (q (q (q (w 0xf441e681150752 0xd761dc81cd06be 0x6660cd819907c1 0xdac19180eb08c9) (w 0xc8e267812b0996 0xf821bcc6970661 0xd441ac81cb061a 0xde406f812d0202)) (q (w 0x11fc191813108ca 0xfe41fd835d0332 0x131c25484cd045a 0x4ac26582fd08ae) (w 0x134c26784d5098a 0xf2a098c2dd032e 0xea4067830d822a 0xe0c13381cd0676))) (q (q (w 0xd6c1c281f50396 0xee416e813106ca 0x4ac22b84c70952 0x134c26784d5098a) (w 0x12a435a8264819f 0x4ac26582fd098e 0x134c26784d5098a 0x7361da86c88263)) (q (w 0x99626a81f58142 0xd7c0cc4267899e 0xde4199847f0706 0xbf422b84c70656) (w 0x133c26a812b0996 0x7a16ec19709a6 0xb7406f812d0196 0xfec23283e906d6))))) (q (q (q (q (w 0x1334116813105b6 0xbf4067849504ce 0x12ba00fc4cf0256 0xda423280cb842e) (w 0x4ac26582fd06d6 0x1aa41f640cf899e 0xbf426384a90d6a 0x1354262812b0996)) (q (w 0x16b406784d3099e 0x4b606784d50142 0x28417e83e307bd 0xeaa098c4cd019e) (w 0x46c1bf81150562 0xf3208dc3b90396 0x17426883590766 0x10a408d84950bfa))) (q (q (w 0xf8423f8169033e 0x11940a18199020a 0x8b41fc83fb0262 0x115c26384a9099a) (w 0x1354262812b05fa 0x3c40cb84d3099e 0x95a02ec01f025a 0x13141f882c304ba)) (q (w 0x13541da84cf06b6 0x45408c86848237 0xce41d483cb079a 0xbc41d5411581e2) (w 0x11940a181050796 0xd6c08a83f10236 0x131c254805d076a 0x1354262812b08ae)))) (q (q (q (w 0x3c406784d3099e 0x195200fc01f025a 0x39c03185950346 0xbf426483510216) (w 0x2ec24a812b0996 0xb2202ec01f0b0e 0xc32067c01f05fa 0xd6406780e78672)) (q (w 0x1314269834100ba 0x131c25482db0b0e 0x2ec24a83d705fa 0x8b41fc84cd003e) (w 0x19d41e540cf8256 0x1352078c40b0186 0xf6c0f940cf819e 0x125426682db0b0e))) (q (q (w 0x39c17e801f0176 0x13541eb84c70952 0xd64095822d07f2 0x134c1a084c500ba) (w 0x125426682db0b0e 0x17617e801f0176 0x7bc02c81d30ca9 0x102c0cf80c30852)) (q (w 0x5140a1814707c2 0x33c0cb805d0282 0xfec232858709a6 0x131c266822d05b6) (w 0x132c17e84570992 0x7c05d84950256 0x10a42e7840a80bb 0x6dc06080c3019f)))))) (q (q (q (q (q (w 0x39e05d849507ba 0x3c208ac2950c59 0xd0408a84290b9e 0xf741eb82fd01ce) (w 0x134c00f80bb092a 0x131426a805d06b6 0x185c232401f899e 0x96401a840a80bb)) (q (w 0x172a01ac25d04d2 0x13541dc84d1026e 0x102c017854681cf 0x97412f8269095e) (w 0x456073847e81e3 0x12ba016c0ed0059 0x1a2c12f8203006a 0xcd41b3801f070e))) (q (q (w 0xed41f184cc806b 0xd4262411989aa 0xda4065412b89a6 0xf7c09584cb0197) (w 0x45208cc1190142 0x134c00f86ff01d6 0x4563818495060e 0xecc08a86b3095d)) (q (w 0x1354050830709a2 0x9a417f41158232 0xd6c1c2825d04be 0x4542668365076a) (w 0x96a08ac4d5098a 0x12bc01d82110a72 0x13441d983df06d2 0x46426a80a1060e)))) (q (q (q (w 0x5342058269044a 0x45626a84c5022a 0x131408a80350995 0x32c1ef403589a6) (w 0x1c0c24a83b90142 0x32e26a80350282 0x63c09c81090ccd 0xe3423f815501d6)) (q (w 0xc1c268813701ce 0x1c0c24a83b90196 0x134c26a801f0992 0x1332065c0350282) (w 0x135405080cb039a 0x32c30584ca8197 0xd40a084d5079e 0xd408d84cc806b))) (q (q (w 0x32c2658367066a 0x28402e803589a6 0x1714113804680bb 0x80c19485490186) (w 0x1324187824f004e 0x91c13640cb898a 0x39e11a869f069e 0x119419583330701)) (q (w 0x12bc12f8307006a 0x18fc2054109898a 0x4bc0c0800f0052 0x11941b583510202) (w 0xdac0848605006a 0x97c183803508ca 0x32a084c4c5095e 0x12bc1ac834f0452))))) (q (q (q (q (w 0xecc268830701ce 0x102c26a83b70986 0xccc0b840cb828e 0x12bc08480cb0dd2) (w 0x1344261830701ce 0x131402e83b3076e 0x32e01a846509aa 0x1741fb862f08fd)) (q (w 0xd4232836b003e 0x45626984cb066a 0x132c19a80f10701 0xae2078c3b70986) (w 0x38423f815f0e6e 0xee424a832101be 0xcd408a830b00ba 0x135400f80cb0996))) (q (q (w 0xd4232836b09a6 0xc1c07381088197 0x99426680cb0282 0xedc26183b309a2) (w 0x17407884d500ba 0x99426680cb0282 0x119426984d5098a 0xa8c3344035806a)) (q (w 0xd601a84ce80bb 0x1bda065c15f0be9 0xc2c38187150292 0x1c140db85ab0196) (w 0x1ce2065c10d05b6 0x2f435e40e782be 0x33c26940f18102 0x30c06084c5099e)))) (q (q (q (w 0x2ec24a83dd036e 0x4dc1c640cf806a 0x4260aa815f09a2 0x134c0848195019d) (w 0x2ec1eb8495019e 0x19f200fc01f006a 0x2ec1ef40358176 0xe6c144827c819f)) (q (w 0x45605d85528213 0x1152021c06d0085 0x140a036c451073e 0x12f208cc5610b52) (w 0x137208dc50f06de 0x1382095c3b5076e 0xec182412d8766 0x4c61348518825f))) (q (q (w 0xd4a09bc2d50d59 0xedc096413986c2 0xed41d9850e825b 0x42e08581388287) (w 0x12ea09cc3d9082d 0x105a0a2c36f06ca 0x5c6294840904be 0x4b427283bd0a39)) (q (w 0xddc1ba84b6825b 0x66616f8700832b 0x137a0e5c3b509d9 0xdd42fc41cd8c8a) (w 0x8962d384fc83e7 0x4ca113c3c109d9 0xf0425c422d804e 0xdac25d424f8962)))))))) (q (q (q (q (q (q (q (w 0xb54206425786ee 0xee42724265883a 0x14641dc84a084cf 0x99e1e2826684fb) (w 0x4ac27283c10a25 0xa260ae81c28257 0xb2628c83b709bd 0x138a16ec3bb0a25)) (q (w 0x136a178c5110782 0x127a17fc5030782 0xed4253430d8772 0x35c0a9430f8786) (w 0x1c8438f432181a6 0x1602191c0c1036e 0xc6406e426784ce 0x90c1dc85988673))) (q (q (w 0xefc1dc851c8487 0x129c1d984a28683 0xedc20643418682 0xd661db84da86a7) (w 0x128a1a9c3530839 0x13821aec3bd078a 0xd761ae8497077e 0x12fa1afc4fb01b9)) (q (w 0xb121b0c4270566 0xacc25242c58782 0x106c15983fe86f3 0xbd417b836104c2) (w 0x107c05b840086fb 0xacc28f437f8e4e 0xde421243838872 0xbd416a865a86f3)))) (q (q (q (w 0xb7c227438785f2 0xb541c143898a32 0xaa426a437d86fa 0xdf41c3438d8872) (w 0xd8412f853286fb 0x10ba1c3c2f505ee 0xb5421c43a38552 0xe9e13280b70856)) (q (w 0x183c0b882f385e6 0x10cc059844e8753 0x6f41bf82f4877b 0x31c0a781ee8797) (w 0xc36187830c818f 0x9921e6c2350241 0x12820e6c2d5039a 0x17f21e7c50d0786))) (q (q (w 0xb7428e43d1860e 0xe4c33b41438286 0x144a16ec2cf05a2 0x64a186c30f061a) (w 0x16c432143e18c42 0xfa6134838487c7 0x4c2063c1d9018d 0xbe417a8265039a)) (q (w 0x73611882a08263 0x99606986730d61 0x18da1f6c1a30e39 0x7321fbc06901de) (w 0x9620e6c20d08fa 0x3c34c43f98b46 0x73618e81cc87f7 0x5960b281b30e19))))) (q (q (q (q (w 0x1074203835b0689 0xd1620a84170832 0x14f2194c3170651 0x106c29f84170c32) (w 0x83610682a08817 0x5da20dc36b0b49 0x10d2214c7350612 0x106e21c84330836)) (q (w 0x76437b83390d8d 0x185c28b433983ae 0x9a40a3838088af 0x4740924147866a) (w 0x47619c81ef02a6 0xe220a9c3b30b31 0xbd417c840b04d2 0x59603181648673))) (q (q (w 0x109420385890949 0xaa426743818176 0x9a422743898866 0xea417c440b8802) (w 0xaa424a43a982e2 0x19ec205445d884a 0x191428c446585f2 0x110a232c465083a)) (q (w 0x119223fc41f0552 0x125e1bf84878c1e 0xffa03fc07f0acd 0x14c429982b3028e) (w 0x43a0a3c33908ae 0x43e05e811d01a2 0x47605e80630bcd 0xf8219cc0670ca5)))) (q (q (q (w 0xdfc23243e180ce 0x9c403f43ff823a 0x183c03383e10c8e 0xffc152856506f2) (w 0x19c2f3407f823a 0xf8603f86c4823b 0xbe412e816502e1 0xffe05b841a82cb)) (q (w 0x5941ff83450825 0x2f4087811d0c1e 0x1fc09483e10616 0x43c1bf8146821f) (w 0xe0403f834107c2 0x43e07781b080ff 0x30c08ec0630c75 0x1fe316807f028f))) (q (q (w 0xbe20b2c60f0751 0x59415082a505e6 0x2ac041800d02e2 0x2f403185f3014e) (w 0x1fa0b2c07f034e 0x9ec1d241b183d6 0x29c055808905e7 0x5940d8849700ce)) (q (w 0x5960a3807f034e 0x129c25185b90949 0x2aa1a2c0bb084a 0xea20d9c0670366) (w 0x18c2f980a70106 0x6c40d9860f092e 0x51c0b2807f034e 0x51e392841880ff)))))) (q (q (q (q (q (w 0x8ba0b2c0bb0c79 0xbbc12941b189ee 0x33606681048367 0x7ca082c15f0e6d) (w 0x34c35741f383be 0xbbe1b6834884a7 0x198a1a4c0c10af9 0xf741914381817a)) (q (w 0xea61b386308647 0x332162c2ed0589 0xf4c1bd40cd8626 0xbbe1dd82ee85db) (w 0xc4e05385ef0155 0x57c0c8809d0499 0x7f414e409d83d6 0x9362ea827f050e))) (q (q (w 0x30406180af090d 0x403c427f817a 0x1640558131054a 0x1af202cc27f090e) (w 0x18ac1bf4131810e 0x9fc09886bf00b2 0x16613f811d00fe 0x754053818b0385)) (q (w 0x69c30783cb0102 0x1fc13f813100b2 0x15aa02cc27f023a 0x21c2e9411d8546) (w 0x19c0c9811d00ce 0x16403f811d83d6 0x164033807f0626 0x74c07784288317)))) (q (q (q (w 0x57c31b819107da 0x1fc02c80670316 0x103416b840080b3 0x101c05b842480ff) (w 0x6461ad84ec8317 0x3bc279852f0755 0xe7c03181eb0326 0x131430684f509e2)) (q (w 0x13bc02c84f30182 0xdac01a40ef80b2 0x13bc077809d0932 0x13ba04ec05909ea) (w 0x90427540ef86d6 0xa1e0cb85c084ff 0xea201ac0350931 0xe7c330429d86b6))) (q (q (w 0x13bc27984f109ea 0x10b4143810e8547 0x131427984f5073e 0x69c087428780b2) (w 0xa8c27584f1050e 0x15d424a410f80b2 0xd601a84f4850f 0x1bc2131c2630365)) (q (w 0xed42e142a383d2 0x5dc08282fd09da 0x1c4408082a303de 0x5de02c80ef09ea) (w 0x5dc02c80ef0069 0x43c04e805909de 0x7441298728813b 0x12620bbc1e103a6))))) (q (q (q (q (w 0x13b41da8177022a 0x118208ac05909ea 0x17f406f84eb0a5e 0x16407782b907a2) (w 0x13bc0778115006a 0x164087809d03c2 0x13bc35d84ea806b 0x126204ec4f509e2)) (q (w 0x2ec25084070c8a 0x12541538498821f 0x14141b984ba822b 0xa7424e41778a4a) (w 0x94e24f84a70942 0xa760e9810d06c5 0x1c7c0e881d30da5 0x143c1b685068547))) (q (q (w 0x13ac1b984b28627 0x91612284f486f7 0x13ca1d4c3b30a31 0x91627884ef048a) (w 0x57c18485b50c9d 0xeb419a87308757 0x94a1ddc35f0dde 0xc4410a42538176)) (q (w 0x6840cf82b5055e 0x73407b83fa833f 0xb2a0d0c6f50b7e 0x21418041cd84f6) (w 0x29c0558087074a 0x16427a406780ce 0xdbc25b421588f2 0x13bc1b384ea855f)))) (q (q (q (w 0x100c1538728856b 0xefc27842cb8b2a 0xa9c27743bf8932 0x12921e5c517099e) (w 0x5340874115822a 0x12641e184ec821f 0x80c06f856e87bb 0x1840d382a10326)) (q (w 0x11cc35d847487c3 0x1aac1fdc47708de 0x4741ffc215006a 0xbee17d8420823b) (w 0x11a20cfc19f0859 0xd435584730742 0xce21d0c0af042a 0x1bc408e83a103d6))) (q (q (w 0x119c36a411d83d6 0xffc2348473042a 0x67a19cc0350d56 0x91404e82a507c2) (w 0x14bc120819f873e 0x13cc27384ab08b2 0x16427784eb09e2 0x1840d386288483)) (q (w 0xfec15282b30842 0x14b4120847708d2 0x19a030c339042a 0x1860308339023a) (w 0xcd415c82fd0a85 0xeac23781050bfa 0x19e1ed847308ee 0xd6c38882fd0a41))))))) (q (q (q (q (q (q (w 0x16d423882a30c9e 0xf6c03383d104ca 0xd4010847307ae 0xd6030815f042a) (w 0xfdc03080e70755 0x13ba01ac061006a 0x12641dc80bb0c2e 0x85401a871f00b2)) (q (w 0x7b40f5805c806b 0x43409281ee80b3 0x4d40e04061853a 0xeec2014067831e) (w 0x6940f08189020e 0x39e0cb81a303d2 0x1bc40f0842907d9 0xfa427c410582be))) (q (q (w 0x1bec208850109f6 0x5340a5806700c2 0xc2c0a081ed0292 0x172030c1ef020a) (w 0x164030811d83ca 0x4140734059806a 0x52c37d806680c3 0x13a408e805d0292)) (q (w 0x16601a806100b2 0x63c11e8159045d 0x41c0c4406181d6 0x1840f481e10d72) (w 0xd402c80fd062a 0x2ec12984a480b3 0x4d41b1811907be 0xd40a481410326)))) (q (q (q (w 0x18c18580590682 0xd9c300841080c3 0x100c1af80dd066a 0x5240a0815b0362) (w 0x1840c6814b029a 0x18601a805d006a 0x13cc04e85550c1d 0x3a41f5822e80cf)) (q (w 0x13a401a806700ba 0x67c278406780c2 0x14bc22c84ab09ce 0x13cc27584ef06ce) (w 0x13d402c84990772 0x1740ad822e813b 0x13a4033809d0bc6 0x1b1202ec03500c2))) (q (q (w 0xc54117815b00b2 0x3ac07e818f047a 0xd5a02cc05d006a 0xd602c803503d2) (w 0x11602380930089 0x197202cc1690621 0x31404c405d8062 0x19e157850280c3)) (q (w 0x19c1b683730971 0x24e1dc84c080cf 0x17dc09082110615 0xca41184099846a) (w 0x39e18f86d8813b 0x142075c0650d95 0x1e603b807902ea 0x143207ec057014d))))) (q (q (q (q (w 0x14da082c14506d2 0x19c1ef411d801a 0x4d605082f68243 0x33a0acc0a10d29) (w 0x28417a40cf8142 0x57e0ce818482b7 0x5a605080bb0d1d 0x10c20bac05b0cdd)) (q (w 0x2841ea4185817e 0x63605786bc8313 0x130432d872f0839 0xb14276418f8142) (w 0x41425c41938966 0x6442774145828a 0x67e104852a8323 0x68e18a83170d05))) (q (q (w 0x1b020d2c0a1070d 0x28409041a780d2 0x70c0ae83548243 0x3b4198415d838a) (w 0x13d20e0c2130363 0x51439941918322 0x16c36880aa8387 0x10c41e0842a83c3)) (q (w 0x7a62b6848083cb 0x12fa01ac0a10069 0x28417c41eb8c2a 0x856050855e8413) (w 0xa62118c0a10535 0x284163423d8142 0x91605082508483 0x1912128c0a10b49)))) (q (q (q (w 0x28435042538142 0xa6605082e284cb 0x1c7a010c0a10041 0x284347429b8142) (w 0xa8e0508562853b 0x1682157c0a106f9 0x28416042b98142 0xb16050867a8583)) (q (w 0x43a163c0a10b25 0xb640ac40a18142 0x56602a8230821f 0x17a2087c22b021d) (w 0xa6422842318012 0xbd605e86cc85c7 0xb54228866509c1 0x97439542f785be))) (q (q (w 0xbf61b5873285f3 0x2dc20c82f70a39 0x97439642f7886a 0x6742b985070d4e) (w 0x145428d82e9097a 0x198c1ae848d086a 0x2ec17a84d10c22 0xbdc05480810946)) (q (w 0x1064057802b00c6 0xbd602b8435016e 0x114405980570869 0x2bc05342f585ea) (w 0xddc39942f785ea 0x2ec23a84bd0623 0x128c1ae80370072 0xc7e05580810106)))))) (q (q (q (q (q (w 0x114405a802b0831 0x2bc17b80ab063e 0x6dc25142f585ea 0xda439942f78176) (w 0xbd617a84f0863f 0x96a053c0c1014d 0xe742e043298476 0xae616c82b88673)) (q (w 0x2b2120c22b0481 0xdb427642d987e6 0xd5e1ac850a86ab 0xd660a2830702ed) (w 0x11c046800900ed 0x4d2023c0170092 0x52436e407784d2 0x3b4389408d820e))) (q (q (w 0xdbc1e084628293 0x2ec0db847a86bb 0xdb613d816286bf 0x1c2a1b7c367019d) (w 0xaac0ac437d806a 0xaae153815a82b3 0x15421c3c0af0c91 0xe76086813b01e6)) (q (w 0xb421d0c0c90091 0x1cca1d5c2cf0bc2 0x189411e43bb8a5a 0x4b439943c182b6) (w 0xf561c484ee87a3 0x7760b881dd09dd 0x13e41a8c10d06a1 0x486186812087bf)))) (q (q (q (w 0xf8624e83b90a15 0x1b921e2c3c509ad 0x7b41f943e98026 0x6da1f5c17d036e) (w 0xca21f4c17d07d2 0x2b404383e90e12 0xf40be81b707d6 0x11740c580a087d3)) (q (w 0x7b424c83950492 0x2860a680bb0936 0x97421f8299094d 0x177c05780bd0932) (w 0x2ec00780130be6 0xfa401e80a1027a 0x27c07685508143 0x5c41b08208813f))) (q (q (w 0x30425980c3015e 0x286050817d0b1a 0x10ec057832305f5 0x117c0db8469017a) (w 0x77c23c817d0176 0x39405081df08ee 0x6f40ad40a1806a 0x96c11f825882e3)) (q (w 0x8fe061846a82fb 0xbee00f82a70411 0x7ba19cc339072d 0x135a1cac151035a) (w 0xed438d4227844e 0xe5e094858f0296 0xc3409580af0261 0x416125810487d3))))) (q (q (q (q (w 0x282064c0c90729 0x7dc0cf43958b0a 0x7de19b80a0833f 0x11a19bc6790141) (w 0x7ec0cf4047818a 0x67e1c68648818b 0x13d20fdc0570721 0xed428f41cb8396)) (q (w 0x21c1fa43918a22 0xb621f5c30d0256 0xfac01b81d1072e 0x21c32881c7023e) (w 0xfe208fc30d0256 0x15a409780fb0076 0x99c39941c78422 0x98e014826285b3))) (q (q (w 0x13d424c816909ad 0x13d41dc849882d3 0xa4061841c872f 0xe3416a842a87d7) (w 0xa4c10481350552 0xfce092813a87db 0x135c259824109d9 0x13b40c8835c8483)) (q (w 0x145a0c8c4d70966 0xd7625f84f30c92 0x13d2146c28d0575 0x176215dc4d7076e) (w 0x9e416843f781da 0x16409b4279859e 0x109202cc2ad0562 0x124a09bc4390772)))) (q (w 0xee420e40938126 0x77410442ad880e 0xb3e0a187328563 0x107c0ce80350879) (w 0x103c16f813885a3 0x139815e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(15,1753174),(16,11677450286),(22,127005405601937),(26,183),(33,537328847096122237376208683148),(34,62871116281940435107168392),(35,65289668897444495090720913),(39,517963990832963606),(44,1393961290849851801629039834260460738577760290),(46,96217536315537),(48,56825306493165181198278796),(51,128658297176175),(54,1089956879851757596),(59,508960090381090833),(60,65289816399338940839149704),(63,8043483056850581823504),(66,133055538471123),(70,12550791341),(73,113262180917326),(76,73148683042801838890270862),(78,127008761389254),(79,8671010148973494411419),(80,639039),(81,1035927976296177703),(83,10336018582),(92,65894353100606904679915537),(93,516155),(95,1253521),(98,14430052505),(99,101166680875153),(100,103365435662481),(101,129205167054911),(102,37783396502000237560561704),(103,8188182587),(114,1490998),(115,8523413694331284431046),(117,14430101658),(119,7449870383),(120,1532061),(122,1053944579802652841),(124,11745444006),(126,10738679961),(127,15503851727),(129,56524034363536096271450254),(130,15704383567),(132,1094498968896454834),(133,1058458625931436205),(135,4612167953620597694493),(137,1094503917571219657),(138,117660227149882),(140,15705358447),(141,1089999766509469807),(142,14497276047),(143,15704932475),(144,1053968770467840062),(146,129207784317098),(147,129207784546474),(149,15705260155),(150,16242131067),(151,127007485984943),(152,14698373280),(154,53332488618016),(155,102264782938136),(156,5940500178805595545616),(161,16242262139),(162,15705161839),(163,8929151952371149299727),(164,127007485976746),(169,810742502201974899),(172,544983388365709337),(173,53332488683552),(174,73450656103665879947215002),(175,571996609764109536384212213782),(178,562999985160208413),(179,102816552263743),(180,119859250577504),(182,102816485294234),(183,13892845721),(184,981870487184015392),(185,102816753819802),(186,118761685516441),(187,15436726383),(189,4612231017210124361753),(190,113813212414094),(192,15503999119),(194,128652592103448),(196,436899746691678225),(197,6862873421734660751393),(198,1261601),(199,62264992930953464291868719),(200,1053962173397336106),(201,8634004020802041372698),(202,126457662529583),(204,4612194978515822813201),(207,64683139718089551261589536),(208,127008761372879),(209,1892581),(210,927825092632346656),(211,118761685852343),(216,127008761233583),(217,463918595744325646),(218,8412701699742960402574),(219,102816552321087),(220,1089968428347703312),(221,1089970077414260850),(222,14631010397),(224,127008761372847),(225,128656685875262),(227,15503843503),(229,15704481888),(230,1094495670428688586),(231,4612231017210392829981),(237,797205861105492048),(238,13825605713),(240,118211594158233),(242,1053962169773678616),(244,1053962171786944566),(245,133054732345422),(248,103916332564659),(249,463901001410535438),(250,68727060914238),(251,4612194984013381107729),(253,11745312921),(260,53332220182560),(262,1040450275608486038),(266,508960090112598033),(267,127008761307311),(268,127008760971415),(269,8966144560948835467414),(270,128107534688406),(274,15369650290),(275,128657491189856),(278,5276264235127957438502),(279,125356406612143),(280,133055538454671),(283,8670987648019868377263),(285,8634058125027915120782),(286,48384350765078),(287,13892763793),(288,70730204155680543975555098),(289,837768498281513083),(290,495439944778072078),(292,11745362073),(294,8929278094399113904282),(295,1053962173397557326),(296,68727195156542),(297,508960090112655377),(298,102266258841655),(299,13825335343),(305,4169428079254035619857),(306,63229301317694),(307,14631256187),(309,1026937277300465809),(310,13960339658),(313,4501523517975896342554),(316,1089991520709853338),(318,12483256432),(319,15436046432),(320,14429921343),(321,1040455770481934478),(323,963872585039945786),(324,1094478076094881946),(325,4612231017210325721117),(326,16443449524),(327,16242262243),(328,129207985979598),(330,12416393279),(331,463919145969926223),(332,563003285104230429),(333,12483674158),(334,68726859456574),(337,67077390590014),(341,544988887400505376),(342,102264246067216),(343,7600743184683043086368),(344,927820694585802784),(346,15435948128),(348,37783433386475137605541914),(349,14630740064),(352,4058765631409378418702),(353,4612194984016132972623),(354,563003285641101341),(355,8080583716078418067488),(356,14630740080),(357,963869287847886937),(359,133056611336254),(360,702645112874147868),(364,119859250577470),(365,129207784399023),(366,8966176086145354850458),(368,1040450275608510671),(369,73145768033848694544138272),(370,436899747497443360),(371,436896997308817433),(372,549501283456376894),(373,114363102257303),(374,309521584070648515997811310680),(375,517972787932512298),(376,128657491189880),(377,133605361377423),(378,16241279009),(379,1089971176120139839),(380,114905475416152),(381,963836847220981792),(382,67077793103919),(383,1053968771272630374),(384,127008090284182),(385,563003285842886688),(386,127005405601934),(388,15705358563),(389,16242229475),(390,15704998011),(391,12483256427),(392,67075511402543),(393,1089999768120082543),(397,4243165518152532975642),(399,67077793243198),(400,99517682008208),(401,100067236323391),(402,4501528034769931788338),(404,1053962173465280654),(411,463919145969770518),(412,73450582271617299045089305),(414,15638003880),(416,16241868923),(417,563012083009732682),(418,8929061884775507681336),(420,14429659278),(421,544999332425162777),(424,1062978719843836079),(425,119856432111632),(426,128650310377568),(427,126458467934310),(428,133605898174575),(430,113257751445536),(431,100066296062006),(432,927825092632322126),(433,129207784276138),(438,8080642294215360282803),(439,67077793439803),(444,837753100084912186),(445,126457662529632),(446,12685107263),(447,702645114417979425),(448,14698127502),(449,83571206004825),(450,563012083009585200),(451,725141668923899983),(452,963853890657984601),(454,963853891463290969),(455,4612194984015663161404),(456,15704481912),(458,436897546594680849),(459,12483256416),(462,1058448728514699406),(464,7674638252319962136712),(465,8486186877131357364311),(466,14430126223),(467,8043465042452072341537),(468,8255332464),(469,986400482137440410),(477,126455515136062),(478,702645112270495777),(479,133053390217312),(480,66194370657973198062354454),(482,119855022604347),(484,1058466873409659037),(485,14362214489),(486,8670987648569691291822),(487,128655343706224),(488,133055537594430),(490,117657945636953),(492,508960090381475872),(494,128655343706208),(495,8707894651362940936298),(496,126456320450662),(497,133605831155922),(498,1094503917571063974),(499,16309330098),(500,15704481825),(501,725147715029557263),(502,8043465016612877893664),(503,842269349196808334),(504,563012083009781840),(505,1058470168991449230),(506,1053945129088696474),(507,1053969318881386638),(510,8375384821547146109007),(514,819750799357239312),(517,702640713217220636),(574,125908511481958),(575,7895909108658951888924),(580,601709891897330404602477609114),(581,100067235987519),(657,8523422700980246069390),(659,125359158403281),(660,113256207884305),(661,1026938926232289433),(662,15436464239),(664,126454038577241),(665,10201464921),(666,1094503917638443206),(669,1026940026482163865),(670,544999334170386520),(671,1035907085978312785),(672,8966176092744169619654),(674,118211594543306),(676,1040456873416392902),(677,4612231017210057252889),(678,8412692695292820635790),(679,13355974798),(680,1058448728514674830),(683,436899747228549145),(684,981870488190722141),(685,4464634545523806445655),(686,1026938926433222798),(688,15435948139),(690,702645111263797276),(696,4464621031426389229606),(699,7490080713748104462364),(701,125356742115481),(702,118208238657678),(703,113811198836890),(705,436899747296051263),(709,125357010673832),(712,113811266068650),(714,963869287847886934),(715,10738671758),(716,98967590600828),(717,120409073827982),(718,6863008549519725232191),(719,113811198787734),(721,15638077608),(727,15704899695),(729,128654538301536),(731,14295900304),(733,4464503913093844484121),(734,127007553347726),(739,544999333096251417),(742,118211393175694),(744,14429839520),(746,1053962723422486682),(747,14429839514),(748,1053944579131490446),(749,114363102060686),(750,120410953179311),(754,118210050777245),(757,14698152093),(758,1094478076094881962),(760,1062978719844098255),(761,13892845718),(763,1058466322848465038),(765,120409141239978),(767,1058448728581857422),(769,11745362074),(771,34156212967058508525740046),(772,100067235856447),(773,67077793439806),(775,14362542169),(777,14429716634),(781,11208441998),(782,13892903066),(783,1040449725315760270),(785,14430126247),(787,114363102478511),(793,463919145969901590),(794,113813011087535),(796,96218408689806),(800,11208491150),(801,133605831114962),(804,508960090113040416),(805,1053962173465280687),(806,127007486197935),(807,133605830852786),(808,120409141239986),(811,4464621029226963206169),(812,8670996655768945770638),(813,927820696397815889),(815,553996086655254608),(821,1089973926376063130),(824,4464621029226963197977),(831,6789122479188201341073),(832,563003285842886736),(833,15571149026),(835,14429716625),(836,15503917271),(838,14497276102),(840,10268885134),(844,127008760987814),(845,127005338452137),(846,14497276114),(847,1058470171944542412),(849,13356171447),(850,119859250905230),(851,127007553347729),(862,1310874),(869,13892796566),(871,14430101664),(875,563016481593196636),(877,1044962121573015718),(878,11812593834),(879,10738679953),(880,133605361385687),(882,96218408820878),(883,16242221173),(885,1058449279075893421),(892,113810192154769),(894,133049028092016),(895,113811266068646),(896,4169401060403976577041),(897,129205167063215),(899,4612231017210728341529),(900,129205167055009),(903,4612194978516896579613),(906,1058472918575866025),(907,819743103312715800),(908,96768768606350),(909,1053941280395296874),(912,102266795712559),(913,4243188036150669795353),(917,53332488683600),(920,1035926881885814886),(921,8188182590),(925,36573806464468972835561497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4e40db83b50545 0x43c2034139806a 0xadc14f410f8272 0x44c073413984ee) (w 0xca2073c307040e 0xf409f81138026 0x8c61c58230840f 0xa2213bc37704a1)) (q (w 0x7442f6428983a2 0xa8e1598208853f 0x126215bc0090bb5 0xedc21c43c5878a) (w 0x80c17343f98856 0x96612c844087f7 0x97c20586a70881 0x15da1ffc44f04ba))) (q (q (w 0x1002201c3b7076a 0xf8c34e44018312 0x1046007821887c7 0x106e1688657083d) (w 0xa0e0c080ed0505 0x5840df848905b9 0xa743278363088a 0x82c34c80d301a2)) (q (w 0x77c22a84490026 0x10ec1b58035087a 0x1e2069c44f0506 0x1104153841f070e) (w 0x37c2de84430b76 0xcc40fc8221043a 0x11340698549013a 0x114c224833307e2)))) (q (q (q (w 0x10440c08455089e 0x10ec0ef844707fe 0x1a0c01a843d0506 0xb9c348841e80f3) (w 0x2762238035087a 0x9ec069c29d0889 0x115404e801f07c6 0x113c03c844b06ce)) (q (w 0x27600680110406 0x77c05586e50875 0x4c008800d013a 0x1b9204ec035087a) (w 0x10fc21d81b7006e 0xd421e80bb03be 0x114c02f841a83f3 0x97c12c420b889e))) (q (q (w 0x18cc220425984ba 0xa9c14e84450bee 0x9641f8844d06ce 0xa76229833508aa) (w 0x14c14e820b003d 0x34a105c44f002a 0x113c1b3845505e6 0x112c04e81f90416)) (q (w 0x112a069c44700f2 0x156a14ec44f0c16 0x112c14e865f078e 0xa7622982a7089e) (w 0x97c205802f0881 0x82c0698443053a 0x111c22a844f03f2 0xbe04e80790896))))) (q (q (q (q (w 0x10ec2b880cb0899 0x2840ef843f040a 0x113c229829d0176 0x111c22a8035087a) (w 0x6f439540cb8896 0xf8c150827b054a 0x3c12c80cb003e 0x27401780df0016)) (q (w 0xbe223844f00f2 0x110422283b705d1 0x7c1f1855d04f6 0x96419881f9053a) (w 0x1c00080050006 0x113c22a8447005e 0x9ec2a240038892 0x9b412e829d003e))) (q (q (w 0x182c1db8403088a 0x7d422683070896 0x197a002c0030882 0x73416986e1054a) (w 0xec2003c3b7088a 0x1b84152853b05a2 0x1c11984530892 0x112c19a83b7088a)) (q (w 0xc1c14e801f08a6 0xba4002825f0006 0xed41744003800a 0x111c0028003089a) (w 0xd40b3400388aa 0x10fc22982d1000b 0x1421f40078176 0x3b422540058176)))) (q (q (q (w 0x77c21d865703f2 0x107c01a843d088e 0xc2298007000a 0x94422a4003889e) (w 0xdcc0018451000a 0xc04107844b0882 0x159400f805f0542 0x111c1528453054e)) (q (w 0x11040e3843a800f 0xd9c1b4836b0896 0x40c056402f889e 0x18e031803701d2) (w 0xc168806d075d 0x16002800708a6 0x1422a802f04a1 0x29a001c00308a2))) (q (q (w 0xe8c275400580b6 0x6dc12a835e800f 0x1b6390829a805f 0x18240de81890809) (w 0xbc05780bd0186 0x1e601a80a1057e 0x29204ec0b30aad 0x30401b80570112)) (q (w 0x22615f80bb084a 0xc1c050824b046d 0x29404e8088814b 0x22c16a8079057e) (w 0x101c05a815a8113 0x1e4027805300ba 0x2ec16a809d084a 0xa4c05d84a3022a)))))) (q (q (q (q (q (w 0x162c04f81c480bb 0x6dc08687150522 0x92c15f808900ba 0x17603c80350142) (w 0x6dc060809d085d 0xd405d805d093a 0x304157405d85aa 0x92c0db80af0186)) (q (w 0x1092044c0350142 0xd423d80c10b8e 0x1c5c0ce83448117 0x27605d84a508f6) (w 0x27404fc0370691 0xd4252839f0116 0x27603c80bb0946 0x127404e83070381))) (q (q (w 0x2ec02e801f0112 0x1c8c228405d80f2 0x112c21e841f014a 0xafc0db80bd0182) (w 0x5fc027409d806a 0x129408a839f075e 0x2ec01a847b003e 0xa0a052c0bb0946)) (q (w 0x27424e80a5060e 0x17403c80bb003e 0x10fc05e85d0813b 0x2ec02e809d0112) (w 0x194352405d80f2 0x1e415f80370113 0x98408a8582813b 0x28404e80bb05aa)))) (q (q (q (w 0x5340618718813b 0x2ec01b809d080e 0xa7c185409d80f2 0x4342ff822f07e6) (w 0x2741488037014b 0x92c15f805d063a 0x29202ec0790142 0xa4401b855101da)) (q (w 0x17424c80a10496 0x17603c80bb057e 0x127c05082c30931 0x22a04ec0bb00ba) (w 0x72408b81ef019a 0xcec1a18347071e 0xedc04e8499066a 0x1294050822b07b6))) (q (q (w 0x2ec02e849f06b6 0x5340fb84068117 0x127c03c808b0282 0x2ec25080bb00ba) (w 0x127c1fe83388117 0x6bc0b5854b0946 0x65c05084a101ea 0xa0400f847b084a)) (q (w 0x1e402e80bb094a 0x22e0458035052a 0x77402e838509d9 0x6dc050824b0186) (w 0x5041ec80350116 0xafc05e81bd015e 0xd404581b70142 0x9c080813a813b))))) (q (q (q (q (w 0xf6c1db82c1068e 0x92c06181dd00f2 0x2841ad822b013a 0x1e601a808b036e) (w 0x113427687010829 0x2f40de805d00f2 0x22c0db80c3057e 0x43c20a4079806a)) (q (w 0x6dc061805d0142 0x2840c480350116 0x6dc05e81bd015e 0x100415f80350116) (w 0x6f406180af0142 0xd404581b7017a 0x17603c84ef057e 0x120c21685bb09e5))) (q (q (w 0x27618f85148117 0x434053c0ed01f1 0x932065c2db0616 0x77c23a80cb0bba) (w 0x1e42708035091a 0x128c050824b0a3a 0xb5c03b40798176 0x13c4228841909c2)) (q (w 0x2bc05e80c3010e 0x2ec251803505ee 0x1ccc03cc51500f2 0x10640a386068197) (w 0x11d428a836b00f2 0x34e098812c819b 0x21c06681010cd5 0x34c0618035025a)))) (q (q (q (w 0x33401c8658819b 0x13f40a1812d010e 0x14541b580ca819b 0xb12066c0cd08ea) (w 0xe404440d3854e 0x14541a082fc81bf 0x33623a8079019a 0x1452074c0110bed)) (q (w 0x1e4399850f06ca 0x242a840f58286 0x33407a80f9801e 0x12f403c809c81eb) (w 0xf2427040798772 0xb8c09a82d305aa 0x145413483850a1e 0x13c406681410372))) (q (q (w 0x33403c812f00f2 0x141c1b7851480f3 0x1e628e83b900f2 0x50c1a087030199) (w 0x52c0dd409d8196 0x27409180cd03a2 0x50c066810d0bf6 0x32c1a080cb025a)) (q (w 0x1e617a8078813b 0xd9c25e81490a0d 0x274086851506d2 0x84419440cb819a) (w 0xc4c01e859f010e 0x33407a80cb0236 0x1e4251409d813a 0x3cc1974079813a))))))) (q (q (q (q (q (q (w 0x4a4088409d81f6 0x109c1b484328197 0x1741fc8732819b 0x10aa079c42b0872) (w 0x1e207ac43900ba 0x2bc2f5410387ca 0x43c343837e821f 0x446216810f815e)) (q (w 0x56a045c0a30115 0x1392051c25300fe 0xe6c03c41158e46 0x46e1db851e822f) (w 0x48e21883b50871 0x1302097c1b306ad 0x9ec03c4135876e 0x5261cc8078828f))) (q (q (w 0xa3a0b3c30700f1 0xe4c03c416b8716 0x58e1c5816282ff 0x1e20c4c38b0615) (w 0x14d403c41978c86 0x6ce2a08078835f 0x1b9a0dcc64f00f1 0xe2c37e41bb8716)) (q (w 0x71610d80788383 0xd02084c10900f1 0xe2c1df41c98716 0x2661c58098839b) (w 0x7aa0aec15d00f1 0xe2c12641d18716 0x7de1c5866a83d7 0x4b2042c38b0109)))) (q (q (q (w 0xe2c0a1412d8716 0x7e61f380788287 0xf42105c38b04f1 0x39c03c421b8716) (w 0x8ae144807881cf 0x1e2117c29f00f1 0xbcc03c41398272 0x9561c582ce849b)) (q (w 0x5a203cc35900f1 0x9020b4c4ef06d2 0x906043812b00fa 0x96626b805d09e9) (w 0x692107c20f0c95 0x188a0d2c241037a 0x4c043868d010a 0x45c13881a48027))) (q (q (w 0x2bc36e81bf0026 0x3b418485e50692 0x175c043820f0156 0x2ac0f6803700ca) (w 0x2ac372803700ca 0x2ac384803700ca 0x13d2009c03700ca 0x5dc39940858706)) (q (w 0x120402e8490822f 0x83e0a385d4834b 0x72120c03707ed 0x88c04e8071007e) (w 0x2ac09e8015065e 0xdc07682130d12 0xdc4010401580ca 0x2cc162401d87b6))))) (q (q (q (q (w 0x1c616f81ce807f 0x1ea04ec16705b5 0x126200bc57b002e 0x95c399418b8316) (w 0x5a60b484b2839f 0x13ca111c1df0349 0x183c0ad42698a96 0x124c18f84a084db)) (q (w 0x13c12884e484f3 0x9dc21c427b80aa 0x7441a54277884e 0x9ee13d8377097e) (w 0x86200cc01900e9 0x3e4055816b01da 0xdc18281ed0156 0xa0632480a08433))) (q (q (w 0xa2618c83150be1 0x7e2147c2970e61 0x1cc2148c0db02c2 0x36c010868306ea) (w 0xc5c06c80d5062a 0xa4c1b283de8527 0x13ec3998319062a 0x12d40d1828e8527)) (q (w 0xdb414485950596 0x89426c84f904e2 0x54c1db83b503f2 0x3542cc80350526) (w 0xeaa0a9c0db01b2 0x2f41a880870472 0x6dc125846d09b2 0xc5405081df00ba)))) (q (q (q (w 0xd4242831903fe 0x36c06c80d50b32 0x7d42cc405d82a6 0x36c06c859d09f6) (w 0x54e01a805d01aa 0x1b5c1d6819b00b1 0x116c23e83350a7a 0x13fc27d8485095a)) (q (w 0xd402e82910376 0x13e434f84d905aa 0x166418a81ff02a6 0x16606d80d901aa) (w 0x136402c83250b29 0x90c0ff83150d3e 0x55c06a80db01b2 0x54c27c849b090a))) (q (q (w 0xd402e82910376 0x16418f84b480b3 0x13ec02e859d0486 0xd406c80d501b6) (w 0xd54275405989d2 0x356307823c80bb 0x136a06cc3dd0e65 0x35206dc4df06ce)) (q (w 0x19400f827100a6 0x72439940d580ae 0x9dc13d80e482a7 0x164100419b8446) (w 0x6ee02c852a8347 0x3720fcc0590a99 0x16429340dd80b2 0x6ce02c81b283ff)))))) (q (q (q (q (q (w 0x148a100c0590ab9 0x1640da422380b2 0x71602c81c4836b 0x9aa0aec05902b9) (w 0x1642bd422580b2 0x8f602c86588473 0x5a052c0590149 0x2ec06c401780b2)) (q (w 0x13bc1b280598932 0x4432540d989da 0x135c0de81930be6 0x36403e8081010e) (w 0x7d427a41938c06 0x13b4277824b0142 0x76e0ed84f483eb 0x186c08080870321))) (q (q (w 0x13bc27681db0276 0x7d40c980c303ba 0x21c0f5815c8277 0x52c0f181010322) (w 0x4c09d813d027e 0xdc06c81f50326 0xb8406a820c8277 0x646152868882bb)) (q (w 0x7dc05681010459 0xb6c01080e107a6 0xf5c0e481430312 0xecc24881910a16) (w 0x724096808700ca 0x3740d480848323 0x68c0b982330216 0x1a7415082750d46)))) (q (q (q (w 0xecc0a18069034e 0x4b415281910392 0x1a60e4812d010e 0x21c01a81f70391) (w 0xeaa042c12d0392 0x724096808701e2 0x57401c81f88217 0x21c30941738426)) (q (w 0x5cc2608649015e 0x38428583a909ea 0x8401a849100d2 0xecc09683d7021a) (w 0x42c0fe80850286 0x1a1c20e40698392 0x1734260802907d6 0xf4c0348133004e))) (q (q (w 0xf5c08680210202 0x2140a181c90766 0x914015865a80d3 0x8d4260822907a6) (w 0x21c056814300d2 0x13d41d9812d0392 0x19405680270766 0xae09681c9010e)) (q (w 0xe741f7816d01b9 0x19c42504069821a 0x11ec21284a5093a 0x13d2042c0bb0932) (w 0x184a085c4550166 0x42c13380af0102 0x84c07381b28217 0x10840ef842281cf))))) (q (q (q (q (w 0x77c24741338646 0x77c0cc847882db 0x1014304800301ca 0x122c01780c3017a) (w 0x5ce009802f806a 0x1264252837902f5 0x11ec253809f084a 0xd405d802f02e6)) (q (w 0x129c2a584a4805f 0x11ec017801f084a 0x92204fc0350176 0xd4036809f0182) (w 0xa04387847e813f 0xf541ca41738142 0x5cc0cf417b882e 0x2bc050813b02f6))) (q (q (w 0x6dc05e80c10186 0x5ce0178035013e 0x21c0b9803700d1 0xaa410a4173813e) (w 0x122c09984050c12 0x6dc061801f02e6 0x5ce0178035013e 0x7740b983ed04b1)) (q (w 0x6dc05780c30182 0x92c017801f013e 0x3d2017c0350142 0x194204fc1a505ce) (w 0x21c2ea837d02fe 0xcbc101809f01eb 0x28412580c10656 0x27409d8013003e)))) (q (q (q (w 0x3b401a81b7005e 0x5ce1938282813f 0x27c0b980f50361 0xbc050824b013a) (w 0xbc04e813b07da 0x92c0ee80c1015e 0x7c0db80c30142 0xe3204fc0350026)) (q (w 0x2bc104847f0532 0x92c0ee80bd0182 0x4c0db80c30142 0xdc05240f5806a) (w 0x5cc07a813a82e7 0x5b423b409f813e 0x30c0ee86090546 0x6dc057809f0266))) (q (q (w 0x27e01a80a10496 0xbc03681670505 0x1b41208035013e 0xcda017c035013e) (w 0x14c032801f050e 0xbc24e82490156 0x27c03680370176 0x304042406d806a)) (q (w 0xd404f802f00da 0x89c036c733005f 0x27e017821a810b 0x1b6a050c02f0305) (w 0x8ec30f40bb843a 0x84c16480090386 0x1cca07ac02f01ce 0xbc07382c9020a)))))))) (q (q (q (q (q (q (q (w 0x12ec01c8222820b 0x45a07ac0f5020a 0xbc0e74105805e 0x4ce0e08516822f) (w 0x4ee2ac83bd02b5 0xeea0b6c02f0e75 0xbc0c34173805e 0x60e017825082f7)) (q (w 0x9920c3c02f05d1 0xbc0104191805e 0x64e01785ba8043 0x4820afc02f02bd) (w 0xbc18f4121805e 0x67e01782d88333 0x22a0d2c02f0621 0xbc12a408b805e))) (q (q (w 0x6a601782fc834f 0x54a0d8c02f04f1 0x514036402f805e 0xb24009817282a7) (w 0x5ce04380f581ea 0x712050c1550141 0x5cc07a81b380ca 0x5dc04e814481eb)) (q (w 0x5ce2d7806c813b 0x10ba0dbc2490041 0x10220e0c413016e 0x70e3208031007a) (w 0x70c0e2c369082d 0x8fa0e1c0b7015e 0x3b40bb41cf801e 0x18e20e1c1c3039e)))) (q (q (q (w 0x71c0e041cf8062 0x2dc204841706ce 0x71403581c3039e 0x70605b81c3039e) (w 0x7c1c4804f0205 0x194008800f09be 0xcc11f838100a6 0xddc03584bb0b5e)) (q (w 0xef4296802106d6 0x704010836b00d6 0x704010836b082e 0xc6c0c54033816e) (w 0x40c03e8081074e 0x2a4215800f003e 0x1940088431085e 0x5bc01c85eb0be6))) (q (q (w 0x2bc010801d06ea 0x71c217406b8066 0x2ac02b843306ce 0xcc057806b007a) (w 0x3362cb80cc80d7 0x33401b82570041 0x1ae01980af00d6 0x105c1b4816f0811)) (q (w 0x336035837f015e 0x1ac06680b50005 0x7441b4813280d7 0xce019806c819b) (w 0x99c1db80f10889 0x2cc08780330216 0x841b581828217 0x4ce0e38020821f))))) (q (q (q (q (w 0x444343806b01e5 0x39a085c0af0216 0x69401041118462 0x20c1e28089006e) (w 0x2bc36784b30102 0x20e05786130216 0x111c0588687081d 0x42c21680af0106)) (q (w 0x226033806c8107 0x1b2058c39700d9 0xac03640ef81de 0x696095806c8217) (w 0x3720e0c1170041 0x6602f82390032 0x13ac26d86810a15 0x50407d81f3065e))) (q (q (w 0x374028808f03de 0x2c01380190472 0xdc010824d001a 0xa9434385f303ba) (w 0x1402d8139023a 0x74c37540198afa 0x6e418481c104ce 0x6fc09381a4804f)) (q (w 0xcbc013816102fe 0x95c00c80d1067a 0x3140dd83a50042 0x17cc005800d049a) (w 0x142be8035006e 0x2bc01a80e500b6 0x5e40f7400d8106 0xdc000832100ea)))) (q (q (q (w 0x15f400681ab0d0e 0x6041805b015e 0x16c01b85f30381 0x20c057802b0afa) (w 0x65408540018002 0x12e40c3850c801b 0x1d40268019844a 0xfa402080490012)) (q (w 0x1c6c0d681510036 0x9e05781d903ae 0xb340a4804f09b9 0x11410f81a3050a) (w 0x400f81f10012 0x1c6c0a881d5006a 0x14c15281d903ae 0x9403d8075051a))) (q (q (w 0x9c04b80950122 0x76438d81ad0036 0x5ca00dc0af03ae 0x1c6c0d581ef029a) (w 0x3241f480af0046 0x2402140238036 0x31c00b40098cfe 0x5c0ff8008802f)) (q (w 0x31c38d804b0136 0x8c00d80c9015e 0x7fc03983a08013 0x5c17c8046802f) (w 0x2bc030809b05a6 0x7c28882a70046 0x6ac38d814f0002 0x5e00d80c90012)))))) (q (q (q (q (q (w 0x13403780190091 0x6ac38d814f002e 0x3241f480af0012 0x10c2004c0230036) (w 0x261f480090066 0xfa4004806b00d9 0x105405981848013 0x26004844d016a)) (q (w 0x824130816f0971 0x2fc20a80c10012 0xf406a80aa802f 0xa9c0ba84cc8033) (w 0x5c15280c10a22 0x241818512802f 0x8e050811e8037 0x10c428882b30035))) (q (q (w 0x2f42f5401b802e 0x6e226801b09ba 0x144a011c19d0045 0xacc0ad801b05be) (w 0x2400b84310a22 0x6e0468020802f 0x82012c1070041 0xfec0af40278506)) (q (w 0xce03480208057 0x1b2020c37b00d9 0x1924282404380ba 0x4d42584045896e) (w 0x12cc0cc84ee808f 0xdac10b80208093 0x13611a864c8097 0x147a027c30d02a5)))) (q (q (q (w 0x5a028c4a50772 0x16602c806d0786 0x13ba02dc1c70039 0x12a02ec4b306d2) (w 0x1c1c272404b82ce 0x16ca02fc4e30856 0x13b2004c01d0012 0x19042ec4017802e)) (q (w 0xe4074401d807a 0x99c18680618be6 0x1be00e85ae80d3 0x1ce034806d00c2) (w 0xb5406f83cb05c9 0x1d626f84ef0a32 0x16dc1a68273032d 0x18d431c813f0452))) (q (q (w 0xbac008800f003e 0xf403e80ab01be 0x14b406d857f0032 0x841b580748033) (w 0x1a40368019038e 0x1a4036806f00e6 0x1a601a80e4807b 0x1d601e8177005d)) (q (w 0x5612b80150041 0x9240e7860f0561 0x95c010801501da 0x5603a803d005e) (w 0x5403ac1cd0091 0x51c0f04015807a 0x97c338813705f6 0x99c028827d07c2))))) (q (q (q (q (w 0x1b400a803d0126 0x2aa03dc06d04fe 0x59c041c4110302 0x1ee00a807b011b) (w 0xf40bb80790105 0x54a00ac01500f6 0x39400a830d007a 0xe404c4015806a)) (q (w 0x1a7c1238626807b 0x1e611a83cd069e 0x129c25282df05d9 0x13401e407b8942) (w 0x4ea01ec0790312 0x183c051408f8146 0x1ee1bc807a8123 0x28c152815d0a61))) (q (q (w 0x24604f809106ce 0x145c28c828b09bd 0x27c001807b0122 0x2f406180c1007a) (w 0x134087403d802a 0x13bc27a80790312 0x135c0b284f4809b 0x12642238157009a)) (q (w 0xf600a80bd007a 0x1284203837904a5 0x16bc10b8560809b 0xf400b81a702d6) (w 0xd840cc8532807b 0x1c40ce843880f7 0xc03d835d075e 0x7240d8802f019a)))) (q (q (q (w 0xf400a80bd0182 0x1272017c03d00ea 0xf621284a50ce2 0x112c22982d10cad) (w 0x19c409b4071883e 0x1d603683e100a2 0x113c28c8533007d 0x30405e80750866)) (q (w 0x14a4104403f802a 0x4dc15680790566 0x30c036826700a2 0x5401f81670182) (w 0xa64285403f805e 0xb12038c36700e2 0x1d622785190a66 0x1d41b3853f00e1))) (q (q (w 0x59c1b5802680e3 0x1d414c851880eb 0x183c04740758006 0x1d40ee81a100f2) (w 0x30c05e807102ce 0xbc00a803f0182 0xad4025805c807f 0xbc01f84ef0162)) (q (w 0x46402c803c805f 0xf600a80c1005e 0x46401e83cf00d9 0xf0c026403d805e) (w 0x5406080c300da 0x51200ac02f002e 0x5c01e801500b6 0x5601780d9005e))))))) (q (q (q (q (q (q (w 0x8a017c1150871 0x534010402380aa 0xfe0868020807b 0x8201dc03b0041) (w 0x4f40104037806e 0x136094852c8097 0x8202cc14b0041 0x38c01040318062)) (q (w 0x17609485ae80b7 0x82038c64b0041 0x167c0104075846e 0x1ee09483f480f3) (w 0x82016c02d0041 0x15fc010408f8b22 0x2560fd80208123 0x8204bc2070041))) (q (q (w 0x18c0104099814a 0x26e37f802080c7 0x82050c0f90041 0x4c01040a3814e) (w 0x29610c80208027 0x8204ec09d0041 0x4a400440a78d36 0x2c60e780208013)) (q (w 0x7a00ec01d0041 0x6406740218002 0x2c42fb818b04ce 0x2ac0b7800f0022) (w 0x3e00a80af0076 0x3c0268061033d 0x12da007c015015e 0xc43204019830e)))) (q (q (q (w 0x64c09b40618162 0x38405f810500a2 0x5401080af00c2 0x2dc1564051801e) (w 0x6dc0828397026e 0x98c1564061815e 0x184082827d0126 0xf8400c850480c3)) (q (w 0x144030401989d6 0x6400780150042 0x6dc1bf400f801e 0x740904019815e) (w 0x7600a80af001e 0x741b8830f00d9 0x232007c00f002e 0x2bc039401d8392))) (q (q (w 0xf40164051802a 0x1b4016c25700d6 0x2bc00b801d0092 0x76028800f002a) (w 0x14400e833f009d 0x59c02a802a803b 0x5bc01784390057 0x8400780af0a3e)) (q (w 0x17a017c01d002a 0x20c395816705aa 0x5bc30780ff04ba 0x740078001015e) (w 0x4cc077802f002a 0x74133800f002e 0xbe00e819e802f 0xcfc00a80af00de))))) (q (q (q (q (w 0xb40174017802e 0x5a400b800f002a 0x3e0348017003a 0x82a00ac0370151) (w 0x59c0134017846a 0x9e02e806c803b 0xb601c80650401 0xf0402980370159)) (q (w 0xf60fb800e805f 0x3a01fc03f001d 0x6fc0074049810e 0x146040800e809f) (w 0x3a012c025001d 0x1d400740538bf6 0x17e078800e80bb 0x3a030c07b001d))) (q (q (w 0x6c00740698262 0x1be115800e8037 0x3a039c22f001d 0x18c00740758132) (w 0x1ee050800e80c7 0x3a009c013001d 0x166c0074081814a 0xce019800e8107)) (q (w 0x3a043c0f5001d 0xbbc288400f813a 0xec089809a8127 0x26e09581048133) (w 0xf202ec18900b9 0x142204ec049007e 0xf408082ab0126 0x35411482cd05a6)))) (q (q (q (w 0x7c01d8079036a 0x7ac009809d0092 0x10c009809d0092 0x7aa049c09d0286) (w 0x27404980af0122 0x23a049c0130092 0x62401f805d024a 0x440f680aa807f)) (q (w 0xfc01d80710132 0xfc04d405d8126 0x1c201fc09300ba 0xca02ec03b0a9e) (w 0x2543074033806e 0x7c01780490026 0x10a017c0490026 0xcc01781cb0066))) (q (q (w 0x2bc00a402f8092 0x138a00ac049005e 0xdc03a402f8236 0xc2402781088087) (w 0x1c4009801100f2 0xfc00a8043012e 0x1c60218089007f 0x6dc15580b900fd)) (q (w 0x79404a8051017e 0xbfc178820502b2 0x7c03881e9049e 0x10c01f80150026) (w 0xfc0338015010a 0x24404d40138086 0x4c05780150066 0xfe03d805c8067)))))) (q (q (q (q (q (w 0x2ac01f807b0135 0xcc02880190062 0x6600980af002a 0x10401d803f0155) (w 0x6426b84f5076e 0x18c00a8013015e 0x1cc00d80dc8027 0x1b200ac013014e)) (q (w 0xdc025400f801e 0x9406e805b00b2 0xf400a40198026 0x20403740158032) (w 0x3a00ac013002a 0x28c027811f0266 0x4c00a8081003a 0x95c04f400f80c6))) (q (q (w 0x58c06b80ca8027 0x66a00ac061007a 0x13d200cc01f0c1e 0x9d415e401b831e) (w 0x1a2405d8111074a 0x2b4006800b00ca 0x3c0028065002a 0x30c36f4005806a)) (q (w 0x8a40c1801a8017 0xd412b80190416 0x2c35e80c1000a 0x1240094005801e) (w 0x1be2002c00f000a 0xb4002400b8186 0x13ac00382e4801b 0x9ba003c37509b6)))) (q (q (q (w 0x1874005832d0442 0x96c1a6817d056e 0x2e01c86cb0022 0x6f40058007013d) (w 0x1b2c00b803d00ae 0x7c002800f00be 0x3a003c035001a 0x1c0a1800b804e)) (q (w 0x46060816e800f 0x13d424182690859 0x6f401a801f04da 0x1c02480510022) (w 0x634002c005001a 0x3601a8018800f 0x1032009c3770321 0x1ac0c88445016a))) (q (q (w 0x12cc00984d6802b 0x14400680bf002a 0x10aa000c0010092 0xdac0c884450166) (w 0xae426b400d877a 0x8400684f5088e 0x124028812d00fa 0x5bc0078005000e)) (q (w 0x1c057800f0002 0x1240d94001800a 0x4ac024820e800b 0x13cc0b684ea800f) (w 0x4e007800d885a 0x561c880230245 0x168a00bc0af00d1 0x8440d7810301ee))))) (q (q (q (q (w 0x8f200cc00101fe 0x3aa00dc0490072 0xba00ec12b0092 0x8e1ab83f902da) (w 0xbc1fc802b0575 0x604208801f0106 0x96000816701ce 0xbc1fc86710575)) (q (w 0x400282c906ae 0x5540bd4005804a 0x1af2013c0550372 0x9c1a6805303ce) (w 0x384000804900de 0x124163800f008a 0x14307801f004a 0x10dc069841e804f))) (q (q (w 0x7c02f80270872 0x7c0128013000a 0x7c011801b000a 0x160078025000a) (w 0x1a009c015003d 0x40028013003a 0x3c0d48086800b 0x45a003c0050002)) (q (w 0x4e002800f0032 0x340b8801b0209 0x1c00f860f0026 0x1e002805f001e) (w 0x39400380050015 0x40464005806a 0x1e00280af0003 0x13404580b301e5)))) (q (q (q (w 0x17c010800f0006 0x1c01a8005002e 0x69400b80048007 0x14001800f0012) (w 0x1b2002c0bf0007 0x1dc1644007808e 0x6f403682bb06a6 0x3f2004c00f04ae)) (q (w 0x2e00180c10092 0x14005805f0011 0x30400081a48013 0x2c00782570006) (w 0xd4c014812e8003 0x4003806d001e 0x84005800503ba 0x4400782570012))) (w 0x6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h59 h67 h79 h95 h96 h120 h126 h128 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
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
  have u190 := (R Z3878 u214 214)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3896,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u79 Z647 79),(R (R Z2115 u73 73) u97 97),Z4040,(R u79 Z647 79)⟩,⟨Z1023,Z2511,(R Z4152 u126 126),Z1023⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2880 u64 64) u184 184),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1837 98),Z3922,(R u1 Z213 1)⟩,⟨(R u79 Z755 79),(R (R Z2221 u111 111) u123 123),(R Z4061 u120 120),(R u79 Z755 79)⟩,⟨(R u82 Z1109 82),(R (R Z2616 u59 59) u179 179),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1414,Z2977,Z1414,Z1414⟩⟩,⟨⟨Z400,(R u98 Z1936 98),Z3949,Z400⟩,⟨(R u96 (R u79 Z809 79) 96),(R Z2297 u173 173),(R Z4113 u126 126),(R u96 (R u79 Z809 79) 96)⟩,⟨Z1182,Z2712,Z1182,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3138 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z548,Z2020,Z4020,Z548⟩,⟨Z935,(R (R Z2379 u112 112) u126 126),Z4130,Z935⟩,⟨(R (R Z1282 u73 73) u81 81),Z2789,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3328,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u67 Z1781 67),Z3906,(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z2151 98),Z4045,(R (R Z669 u69 69) u73 73)⟩,⟨Z1053,(R (R Z2537 u81 81) u97 97),(R Z4156 u124 124),Z1053⟩,⟨Z1369,(R (R Z2885 u64 64) u184 184),Z1369,Z1369⟩⟩,⟨⟨Z310,Z1852,Z3929,Z310⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2230,Z4081,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1129,(R (R Z2641 u119 119) u123 123),Z1129,Z1129⟩,⟨Z1428,Z3086,Z1428,Z1428⟩⟩,⟨⟨Z405,(R u98 Z1948 98),Z3954,Z405⟩,⟨(R u96 Z820 96),Z2320,Z4117,(R u96 Z820 96)⟩,⟨(R u96 Z1210 96),(R Z2726 u181 181),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1500,Z3194,Z1500,Z1500⟩⟩,⟨⟨(R u67 Z558 67),Z2031,(R Z4025 u112 112),(R u67 Z558 67)⟩,⟨(R u67 Z960 67),(R u63 Z2390 63),(R Z4134 u112 112),(R u67 Z960 67)⟩,⟨(R u18 Z1299 18),(R u63 Z2814 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3525,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u67 Z1791 67),Z3911,(R u67 (R u65 Z129 65) 67)⟩,⟨Z705,Z2166,(R Z4049 u126 126),Z705⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 (R u18 Z2560 18) 34),(R Z4160 u124 124),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2938 u59 59) u185 185),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),Z1881,Z3935,(R u79 Z334 79)⟩,⟨Z788,Z2240,Z4104,Z788⟩,⟨(R Z1154 u151 151),(R (R Z2646 u119 119) u123 123),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1447,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1447,Z1447⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1982 u167 167),Z3958,(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z906 82),(R (R Z2328 u111 111) u125 125),Z4121,(R u82 Z906 82)⟩,⟨(R u96 Z1225 96),(R (R Z2748 u119 119) u125 125),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1527 96),(R (R Z3201 u64 64) u190 190),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z609,Z2064,Z4029,Z609⟩,⟨(R u18 Z981 18),Z2446,(R Z4138 u112 112),(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),(R u63 Z2821 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3641,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u98 Z1826 98),Z3915,(R u67 Z175 67)⟩,⟨Z718,(R (R Z2193 u59 59) u171 171),(R Z4056 u112 112),Z718⟩,⟨(R u18 Z1087 18),(R u98 (R u82 Z2586 82) 98),(R (R Z4164 u120 120) u126 126),(R u18 Z1087 18)⟩,⟨Z1398,(R (R Z2961 u123 123) u125 125),Z1398,Z1398⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R (R Z1901 u69 69) u97 97),(R Z3939 u126 126),(R u79 (R u67 Z344 67) 79)⟩,⟨(R u79 Z804 79),Z2258,Z4109,(R u79 Z804 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2664,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1473 u157 157),(R u63 Z3128 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2009 u111 111) u119 119),(R Z3999 u112 112),(R u79 Z544 79)⟩,⟨(R u82 Z912 82),Z2339,Z4126,(R u82 Z912 82)⟩,⟨Z1262,Z2753,Z1262,Z1262⟩,⟨(R u96 Z1540 96),(R u63 Z3244 63),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z616,Z2096,(R Z4033 u126 126),Z616⟩,⟨(R u82 Z1007 82),(R (R Z2460 u64 64) u176 176),Z4144,(R u82 Z1007 82)⟩,⟨(R u82 Z1331 82),Z2860,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1736 98),Z3773,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1746,Z3900,(R u67 (R u65 Z116 65) 67)⟩,⟨(R u79 Z648 79),(R u34 Z2134 34),(R Z4041 u112 112),(R u79 Z648 79)⟩,⟨Z1038,Z2512,Z4153,Z1038⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2881 u64 64) u184 184),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨Z287,(R u98 Z1839 98),Z3923,Z287⟩,⟨(R u79 Z761 79),(R (R Z2222 u111 111) u123 123),Z4062,(R u79 Z761 79)⟩,⟨(R u82 Z1113 82),(R (R Z2619 u59 59) u179 179),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u96 Z1421 96),Z2978,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z401,(R u98 Z1937 98),Z3950,Z401⟩,⟨(R u96 (R u79 Z811 79) 96),(R Z2299 u173 173),Z4114,(R u96 (R u79 Z811 79) 96)⟩,⟨Z1186,(R Z2721 u181 181),Z1186,Z1186⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3139 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),Z2021,Z4022,(R u79 (R u67 Z555 67) 79)⟩,⟨Z950,(R (R Z2381 u112 112) u126 126),(R Z4131 u124 124),Z950⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2805 u120 120) u126 126),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u96 Z1646 96),Z3488,(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u67 Z1782 67),Z3907,(R u67 (R u65 Z126 65) 67)⟩,⟨Z671,(R u98 Z2154 98),(R Z4046 u120 120),Z671⟩,⟨Z1058,(R (R Z2538 u81 81) u97 97),(R Z4157 u126 126),Z1058⟩,⟨Z1370,Z2912,Z1370,Z1370⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),Z1866,Z3930,(R u79 (R u67 Z331 67) 79)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2233,(R Z4085 u112 112),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1130,(R (R Z2642 u119 119) u123 123),Z1130,Z1130⟩,⟨(R u96 Z1432 96),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z497,Z1958,Z3955,Z497⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2323 u111 111) u125 125),Z4118,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u96 Z1213 96),Z2732,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1507,(R (R Z3198 u64 64) u190 190),Z1507,Z1507⟩⟩,⟨⟨Z565,Z2041,Z4026,Z565⟩,⟨Z961,(R u63 Z2394 63),(R Z4135 u112 112),Z961⟩,⟨(R u82 Z1316 82),(R u63 Z2815 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3613,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u67 Z1792 67),Z3912,(R u67 (R u65 Z130 65) 67)⟩,⟨Z711,Z2170,Z4053,Z711⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 (R u18 Z2561 18) 34),(R Z4161 u126 126),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2958,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z335 79),Z1886,(R Z3936 u120 120),(R u79 Z335 79)⟩,⟨Z790,Z2242,(R Z4105 u112 112),Z790⟩,⟨(R Z1155 u151 151),Z2647,(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R Z1469 u157 157),(R u63 Z3125 63),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨Z512,(R Z1983 u167 167),(R Z3959 u124 124),Z512⟩,⟨(R u82 Z907 82),Z2329,(R Z4122 u124 124),(R u82 Z907 82)⟩,⟨(R Z1231 u120 120),(R (R Z2750 u119 119) u125 125),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u96 Z1528 96),(R u63 Z3238 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z611,Z2076,(R Z4030 u120 120),Z611⟩,⟨(R u82 Z997 82),(R (R Z2456 u64 64) u176 176),(R (R Z4139 u112 112) u124 124),(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2823 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3661,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨Z184,(R u98 Z1827 98),(R Z3916 u124 124),Z184⟩,⟨Z723,(R (R Z2195 u59 59) u171 171),Z4058,Z723⟩,⟨(R u18 Z1089 18),(R u98 (R u82 Z2587 82) 98),(R Z4165 u124 124),(R u18 Z1089 18)⟩,⟨Z1403,(R (R Z2964 u123 123) u125 125),Z1403,Z1403⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1903 u69 69) u97 97),Z3943,(R u67 Z345 67)⟩,⟨(R u79 Z805 79),(R (R Z2274 u112 112) u124 124),(R Z4110 u120 120),(R u79 Z805 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2665,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1478,(R u63 Z3135 63),Z1478,Z1478⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z2010 u111 111) u119 119),Z4002,(R u79 Z545 79)⟩,⟨(R u82 Z914 82),Z2341,Z4127,(R u82 Z914 82)⟩,⟨Z1265,Z2755,Z1265,Z1265⟩,⟨(R u63 Z1566 63),(R u63 Z3245 63),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z617,Z2102,Z4034,Z617⟩,⟨(R u82 Z1009 82),(R (R Z2461 u64 64) u176 176),(R Z4146 u120 120),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),Z2862,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1737 98),Z3774,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1763,Z3901,(R u67 (R u65 Z117 65) 67)⟩,⟨Z654,(R u98 Z2145 98),Z4043,Z654⟩,⟨Z1048,Z2513,(R Z4154 u120 120),Z1048⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2883 u64 64) u184 184),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨Z288,(R u98 Z1840 98),Z3924,Z288⟩,⟨(R (R u79 Z771 79) u95 95),Z2223,(R Z4063 u124 124),(R (R u79 Z771 79) u95 95)⟩,⟨(R u82 Z1115 82),(R (R Z2620 u59 59) u179 179),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 Z1425 96),(R (R Z3017 u124 124) u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z402,(R u98 Z1942 98),Z3951,Z402⟩,⟨Z814,(R Z2300 u173 173),(R Z4115 u112 112),Z814⟩,⟨Z1189,(R Z2722 u181 181),Z1189,Z1189⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3140 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),Z2025,Z4023,(R u79 (R u67 Z556 67) 79)⟩,⟨(R u67 Z951 67),(R u63 Z2385 63),(R Z4132 u126 126),(R u67 Z951 67)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z2808 63),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3495,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1789,Z3908,(R u67 (R u65 Z127 65) 67)⟩,⟨Z702,(R u98 Z2157 98),Z4047,Z702⟩,⟨Z1064,(R (R Z2539 u81 81) u97 97),(R Z4158 u120 120),Z1064⟩,⟨(R Z1388 u95 95),(R (R Z2934 u59 59) u185 185),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u67 Z332 67),Z1874,(R Z3931 u112 112),(R u67 Z332 67)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2235,Z4088,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1151 u151 151),(R Z2643 u119 119),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R u96 Z1437 96),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z498,Z1976,Z3956,Z498⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2325 u111 111) u125 125),Z4119,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1216 96),Z2745,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1509,(R (R Z3199 u64 64) u190 190),Z1509,Z1509⟩⟩,⟨⟨Z600,Z2044,Z4027,Z600⟩,⟨(R u67 Z962 67),(R u63 Z2396 63),(R Z4136 u112 112),(R u67 Z962 67)⟩,⟨(R u82 Z1319 82),(R u63 Z2817 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3632,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u34 Z1810 34),Z3913,(R u67 Z139 67)⟩,⟨Z714,Z2183,Z4054,Z714⟩,⟨Z1076,(R u98 (R u82 Z2577 82) 98),(R Z4162 u120 120),Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z336,Z1892,Z3937,Z336⟩,⟨Z792,Z2243,Z4107,Z792⟩,⟨Z1156,Z2652,Z1156,Z1156⟩,⟨(R Z1470 u157 157),(R u63 Z3126 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z522,(R (R Z2005 u111 111) u119 119),(R Z3960 u126 126),Z522⟩,⟨(R u82 Z909 82),Z2332,(R Z4123 u126 126),(R u82 Z909 82)⟩,⟨Z1235,(R Z2751 u125 125),Z1235,Z1235⟩,⟨(R u96 Z1529 96),(R u63 Z3239 63),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z612,Z2091,Z4031,Z612⟩,⟨(R u82 Z998 82),(R (R Z2458 u64 64) u176 176),(R (R Z4140 u112 112) u126 126),(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),(R u63 Z2824 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3756,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R u98 Z1828 98),(R Z3917 u126 126),(R Z193 u66 66)⟩,⟨(R u79 Z751 79),(R (R Z2217 u111 111) u123 123),Z4059,(R u79 Z751 79)⟩,⟨(R u82 Z1103 82),Z2594,(R Z4166 u126 126),(R u82 Z1103 82)⟩,⟨Z1404,Z2965,Z1404,Z1404⟩⟩,⟨⟨(R u79 Z346 79),(R u34 Z1916 34),Z3944,(R u79 Z346 79)⟩,⟨(R u96 (R u79 Z806 79) 96),(R (R Z2275 u112 112) u124 124),Z4111,(R u96 (R u79 Z806 79) 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2699 u120 120) u124 124),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1481,(R u63 Z3136 63),Z1481,Z1481⟩⟩,⟨⟨(R u67 Z546 67),Z2011,Z4017,(R u67 Z546 67)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2343,Z4128,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1268,Z2767,Z1268,Z1268⟩,⟨(R u63 Z1568 63),(R u63 Z3246 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z618,(R (R Z2112 u73 73) u97 97),Z4038,Z618⟩,⟨(R u82 Z1011 82),Z2488,Z4148,(R u82 Z1011 82)⟩,⟨Z1341,Z2865,Z1341,Z1341⟩,⟨(R u98 Z1739 98),Z3866,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1780,Z3902,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u79 Z660 79),(R u98 Z2148 98),Z4044,(R u79 Z660 79)⟩,⟨Z1051,Z2525,Z4155,Z1051⟩,⟨(R (R Z1367 u59 59) u155 155),(R (R Z2884 u64 64) u184 184),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨Z300,(R u98 Z1841 98),Z3928,Z300⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2229,(R Z4064 u126 126),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2623,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u96 Z1426 96),Z3085,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z404,(R u98 Z1943 98),(R Z3952 u112 112),Z404⟩,⟨(R u96 Z817 96),(R Z2302 u173 173),Z4116,(R u96 Z817 96)⟩,⟨Z1192,(R Z2724 u181 181),Z1192,Z1192⟩,⟨(R (R Z1499 u95 95) u125 125),Z3183,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z557 79),Z2028,Z4024,(R u79 Z557 79)⟩,⟨Z952,(R u63 Z2388 63),(R Z4133 u112 112),Z952⟩,⟨Z1288,(R u63 Z2811 63),Z1288,Z1288⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3496,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u67 Z1790 67),(R Z3909 u112 112),(R u67 (R u65 Z128 65) 67)⟩,⟨Z703,(R u98 Z2160 98),(R Z4048 u124 124),Z703⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 (R u18 Z2551 18) 34),Z4159,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2935 u59 59) u185 185),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z333 67),Z1880,Z3934,(R u67 Z333 67)⟩,⟨Z777,Z2239,Z4103,Z777⟩,⟨(R Z1153 u151 151),(R (R Z2645 u119 119) u123 123),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R Z1444 u124 124),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z1979 u167 167),(R Z3957 u120 120),(R (R Z506 u66 66) u73 73)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2326 u111 111) u125 125),(R Z4120 u120 120),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1222 96),(R (R Z2747 u119 119) u125 125),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1510,(R (R Z3200 u64 64) u190 190),Z1510,Z1510⟩⟩,⟨⟨Z605,(R (R Z2063 u112 112) u120 120),Z4028,Z605⟩,⟨(R u67 Z963 67),(R u63 Z2399 63),(R (R Z4137 u112 112) u120 120),(R u67 Z963 67)⟩,⟨(R u82 Z1322 82),(R u63 Z2820 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3639,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u34 Z1811 34),(R Z3914 u120 120),(R u67 Z172 67)⟩,⟨Z717,(R (R Z2191 u59 59) u171 171),Z4055,Z717⟩,⟨(R u18 Z1081 18),(R u98 (R u82 Z2583 82) 98),(R (R Z4163 u120 120) u124 124),(R u18 Z1081 18)⟩,⟨Z1394,(R (R Z2960 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R (R Z1900 u69 69) u97 97),(R Z3938 u124 124),(R u79 (R u67 Z343 67) 79)⟩,⟨Z795,Z2253,Z4108,Z795⟩,⟨Z1161,Z2653,Z1161,Z1161⟩,⟨(R Z1471 u157 157),(R u63 Z3127 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R (R Z2008 u111 111) u119 119),Z3995,(R u79 (R u67 Z543 67) 79)⟩,⟨(R u82 Z910 82),Z2333,(R Z4124 u112 112),(R u82 Z910 82)⟩,⟨Z1248,(R (R Z2752 u119 119) u125 125),Z1248,Z1248⟩,⟨(R u96 Z1538 96),(R u63 Z3240 63),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z613,Z2093,(R Z4032 u124 124),Z613⟩,⟨(R u82 Z1000 82),(R (R Z2459 u64 64) u176 176),Z4142,(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u63 Z2826 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1735 98),Z3765,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 Z1836 98),Z3918,(R u1 Z206 1)⟩,⟨(R u79 Z752 79),(R (R Z2219 u111 111) u123 123),Z4060,(R u79 Z752 79)⟩,⟨(R u82 Z1107 82),(R (R Z2615 u59 59) u179 179),(R (R Z4167 u124 124) u126 126),(R u82 Z1107 82)⟩,⟨Z1410,Z2966,Z1410,Z1410⟩⟩,⟨⟨Z396,(R u98 Z1932 98),Z3945,Z396⟩,⟨(R u79 Z808 79),Z2276,(R Z4112 u124 124),(R u79 Z808 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2700,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1490,(R u63 Z3137 63),Z1490,Z1490⟩⟩,⟨⟨(R u67 Z547 67),Z2019,Z4018,(R u67 Z547 67)⟩,⟨Z917,Z2345,(R Z4129 u120 120),Z917⟩,⟨Z1274,Z2768,Z1274,Z1274⟩,⟨(R u63 Z1571 63),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z628,(R (R Z2114 u73 73) u97 97),Z4039,Z628⟩,⟨(R u82 Z1012 82),Z2499,(R Z4150 u124 124),(R u82 Z1012 82)⟩,⟨Z1347,Z2872,Z1347,Z1347⟩,⟨(R u98 Z1740 98),Z3895,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
