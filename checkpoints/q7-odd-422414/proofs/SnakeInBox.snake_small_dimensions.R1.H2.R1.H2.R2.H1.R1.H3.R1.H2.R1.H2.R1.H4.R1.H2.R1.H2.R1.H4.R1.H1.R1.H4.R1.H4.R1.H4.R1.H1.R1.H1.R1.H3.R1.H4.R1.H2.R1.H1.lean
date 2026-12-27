import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2574811 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133056611369066) (lf 90119) (lf 90119)) (lf 1417379) (lf 14832738445) (lf 3162419)) (node (lf 87420906365067) (lf 97318524510375) (lf 48934106603545) (lf 3482023)) (node (lf 14429642899) (lf 12148170901) (lf 6913024071) (lf 119857237147676)) (node (lf 88521357582479) (lf 12953551008) (lf 843863) (lf 12483076154))) (node (node (lf 2617434119) (lf 15503515783) (lf 62128917192777) (lf 3547567)) (node (lf 6493974569610265067656) (lf 62125695688721) (lf 1810525) (lf 3473789)) (node (lf 87971199090824) (lf 1414163272303001642) (lf 58830516477995) (lf 123155906297886)) (node (lf 53328528793617) (lf 1679561) (lf 208915598639164) (lf 138551351017536))) (node (node (lf 900812294115631238) (lf 102816082665643) (lf 50033618214931) (lf 3490127)) (node (lf 12013723795) (lf 132504104607919) (lf 121510733455517) (lf 9664503824)) (node (lf 102814874558611) (lf 68723570860061) (lf 139104396091565) (lf 14630469667)) (node (lf 88521357598865) (lf 5973286983) (lf 3383707) (lf 16913031292))) (node (node (lf 9887797121270329483274) (lf 3288702989) (lf 1745045) (lf 3490145)) (node (lf 17044108140551) (lf 11289920812058490978322) (lf 1585320401323032608) (lf 119856968712216)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 1666395090623021106) (lf 11677491246)) (node (lf 7084274890716363292816) (lf 1053954476615417994) (lf 3195173) (lf 15033213024)))) (node (node (node (node (lf 1204359) (lf 138554706460786) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 183623811121166) (lf 3359035)) (node (lf 96217938911371) (lf 792729753094504590) (lf 53332287332377) (lf 3162487)) (node (lf 14429642887) (lf 1482901) (lf 15504007335) (lf 131951865233436)) (node (lf 87971601793166) (lf 581699) (lf 2072795) (lf 133053390143546))) (node (node (lf 11208302727) (lf 3825606697) (lf 132505178579089) (lf 3260741)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 53332555816989) (lf 83572547584016)) (node (lf 32437673631771) (lf 12685107379) (lf 1630361895557480490) (lf 131951999451166)) (node (lf 53328528777241) (lf 1630279) (lf 3162371) (lf 14631329882))) (node (node (lf 5033287691) (lf 102816082649227) (lf 133605092925651) (lf 3178841)) (node (lf 14161436819) (lf 132503030833297) (lf 139103322218701) (lf 133050571571216)) (node (lf 120407194820755) (lf 68723839311901) (lf 1135039063399170220) (lf 15435874339)) (node (lf 123705863954577) (lf 1646791) (lf 3424531) (lf 126458199326806))) (node (node (lf 112710479093899) (lf 15906218155) (lf 5973401623) (lf 3359079)) (node (lf 10256777027746147745798) (lf 102816485367955) (lf 15101296800) (lf 128653061865496)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 16309182643) (lf 123156980039726)) (node (lf 319523) (lf 6241755211) (lf 3162407) (lf 133055940280416)))) (node (node (node (lf 1335435) (lf 10846892702916925472774) (lf 7583965261) (lf 3522875)) (node (lf 783713206245908618) (lf 96218677297294) (lf 50033349713947) (lf 3309943)) (node (lf 48932092846103) (lf 11946737814) (lf 1892553) (lf 10940039198)) (node (lf 18144022470681) (lf 1630403) (lf 1990843) (lf 117660629778496))) (node (node (lf 13355835527) (lf 1450153) (lf 132506252353681) (lf 3260743)) (node (lf 5570224147) (lf 91882494582086001678942224) (lf 68725987057749) (lf 95667175669776)) (node (lf 50029859659795) (lf 846779546229620890) (lf 1941613) (lf 12482723875)) (node (lf 35736342700049) (lf 5839052807) (lf 3260675) (lf 15436636262))) (node (node (lf 10403029131) (lf 8633913991695816810658) (lf 133605092909203) (lf 3391835)) (node (lf 86321931657363) (lf 132504104607889) (lf 139103053652125) (lf 10200834072)) (node (lf 8043618172539944263826) (lf 106115557187741) (lf 1657386792527724592) (lf 16107044899)) (node (lf 123705863938201) (lf 1646729) (lf 3391773) (lf 138552827412566))) (node (node (lf 1171471) (lf 15906349229) (lf 12617969311018801217558) (lf 3506539)) (node (lf 87421443301511) (lf 8929061900174174208146) (lf 1859683) (lf 86871887822876)) (node (lf 1302559) (lf 35738222010417) (lf 1990869) (lf 133052584837166)) (node (lf 1368227) (lf 5436448781) (lf 3162411) (lf 16107044965)))) (node (node (node (lf 873787397950750854) (lf 15503532199) (lf 7584096337) (lf 3408193)) (node (lf 82209907429036952849072136) (lf 35737416622121) (lf 1558295504352788506) (lf 3219847)) (node (lf 720660063086346376) (lf 35737953443865) (lf 1646761) (lf 10603749406)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 1135040162709586106) (lf 126456722931776))) (node (node (lf 1122313) (lf 32438747488267) (lf 1728595) (lf 3342667)) (node (lf 10134659219) (lf 106114751783081) (lf 123709890978005) (lf 13087408144)) (node (lf 87421711769747) (lf 35738222026781) (lf 110016382146554406048989228) (lf 1335363)) (node (lf 88521357631641) (lf 127008023044231) (lf 3416479) (lf 16107724912))) (node (node (lf 13624270987) (lf 3288703019) (lf 14832804051) (lf 3318163)) (node (lf 954862087250813074) (lf 8855301943827363070096) (lf 9298154428528259072156) (lf 105563317338136)) (node (lf 1286173) (lf 106115557138589) (lf 1990771) (lf 16912449571)) (node (lf 106113677861009) (lf 6107521035) (lf 3473695) (lf 128657491050586))) (node (node (lf 3154255887) (lf 11142049619144025096206) (lf 118211594469526) (lf 3285391)) (node (lf 118207768879239) (lf 4094107701) (lf 1089999767919411362) (lf 105563585773596)) (node (lf 1288047087694561294) (lf 1441187618644951072) (lf 1745077) (lf 13087752250)) (node (lf 368675) (lf 14832771277) (lf 3457327) (lf 131956831289446))))) (node (node (node (node (node (lf 155655) (lf 138554169589866) (lf 155655) (lf 155655)) (lf 1482915) (lf 8707854109071898132620) (lf 3195187)) (node (lf 96216999387275) (lf 97318524510351) (lf 53332287348809) (lf 3506545)) (node (lf 10671546503) (lf 1482931) (lf 6912794663) (lf 123155772080156)) (node (lf 720663361889681550) (lf 106115489988768) (lf 205616325640278) (lf 126456320278586))) (node (node (lf 4764917767) (lf 8486285992611741450374) (lf 62128917192721) (lf 3178821)) (node (lf 7674566190327676371080) (lf 35737416605713) (lf 53332555817045) (lf 3506557)) (node (lf 1269787) (lf 1414163272303001626) (lf 1630362445917470794) (lf 10604027934)) (node (lf 53330676293663) (lf 1745097) (lf 1711436585126035516) (lf 14362001475))) (node (node (lf 900812294652502150) (lf 96218878664843) (lf 63228026183699) (lf 3539279)) (node (lf 14161207443) (lf 132503030849681) (lf 121510733389981) (lf 126453501706256)) (node (lf 102814874558603) (lf 68723839311925) (lf 132507057627309) (lf 14631067738)) (node (lf 106113677910169) (lf 5973352521) (lf 3293453) (lf 119861129461846))) (node (node (lf 86321394720907) (lf 7315365933) (lf 1761367) (lf 3514795)) (node (lf 47830836387863) (lf 12550840499) (lf 1585320401054597152) (lf 123155503644696)) (node (lf 103914386186389) (lf 139100905971869) (lf 1990883) (lf 13087653934)) (node (lf 8264866511433774596240) (lf 1053962173196812426) (lf 3227941) (lf 126458870415456)))) (node (node (node (lf 1335431) (lf 98967590600866) (lf 183623408467982) (lf 3391803)) (node (lf 96217938911367) (lf 96768768688294) (lf 53332287234073) (lf 3211639)) (node (lf 7895918115861830975622) (lf 12013854871) (lf 15503777959) (lf 133051376877596)) (node (lf 87971601760398) (lf 614467) (lf 2072763) (lf 138550948364346))) (node (node (lf 13355786375) (lf 11879653543) (lf 132506252353737) (lf 3293509)) (node (lf 1204243) (lf 62126769446953) (lf 68725718605909) (lf 85771570872336)) (node (lf 50029859676187) (lf 12550824107) (lf 15906726059) (lf 133051511095326)) (node (lf 35736342732817) (lf 5839069255) (lf 3187075) (lf 15033172035))) (node (node (lf 2885902347) (lf 129205167055019) (lf 118211795902611) (lf 3211609)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 123709890863261) (lf 138548129792016)) (node (lf 102815008776331) (lf 95509714816837451367415836) (lf 1974385) (lf 15436374118)) (node (lf 123708011454623) (lf 13490512009) (lf 3162391) (lf 128657222615126))) (node (node (lf 95118293082253) (lf 12685025453) (lf 5839151175) (lf 3359083)) (node (lf 87421443301523) (lf 12550824083) (lf 123709823778976) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 16309313715) (lf 126455514972206)) (node (lf 352291) (lf 7315497035) (lf 3211559) (lf 138553498501216)))) (node (node (node (lf 1597579) (lf 10847144904496058220550) (lf 6510223433) (lf 3326269)) (node (lf 783713206245908614) (lf 1450033) (lf 1558296054712647754) (lf 3342711)) (node (lf 48932092846089) (lf 1360022) (lf 1892521) (lf 95668115193886)) (node (lf 18144022470673) (lf 1663171) (lf 1925339) (lf 119859653066816))) (node (node (lf 11208417415) (lf 1384585) (lf 1080987069898653896) (lf 3408201)) (node (lf 3422773267) (lf 106114751783085) (lf 68725987057741) (lf 102264245534736)) (node (lf 32437673615371) (lf 1548349) (lf 68727060930667) (lf 12483584058)) (node (lf 53328528744465) (lf 6912794631) (lf 3293443) (lf 15704342595))) (node (node (lf 11476770955) (lf 8633913990596238000266) (lf 8929206034056162730178) (lf 3473755)) (node (lf 117108257235091) (lf 8855234388183685070992) (lf 9298167940976811344076) (lf 10939990040)) (node (lf 8043618172539944263818) (lf 139101174472891) (lf 202317723467824) (lf 16107462768)) (node (lf 106113677893777) (lf 6107537483) (lf 3359007) (lf 123159932829786))) (node (node (lf 1140973575) (lf 8707709976289488486540) (lf 118211661586583) (lf 3539307)) (node (lf 10671562903) (lf 1482805) (lf 106994141352965631956762658) (lf 10940022812)) (node (lf 10551681742394114621454) (lf 35738221944865) (lf 1990837) (lf 138550143057966)) (node (lf 1400995) (lf 7315628109) (lf 3244331) (lf 16241279077)))) (node (node (node (lf 1543626759) (lf 11745419399) (lf 6510223377) (lf 3473729)) (node (lf 114908697059465) (lf 62125695688745) (lf 14832853203) (lf 3375485)) (node (lf 87971199107220) (lf 1405154423310975000) (lf 131956832010408) (lf 13087522846)) (node (lf 35736342749209) (lf 1646787) (lf 2072701) (lf 128655746220096))) (node (node (lf 13745036271623) (lf 58827831894059) (lf 50033618231379) (lf 3359055)) (node (lf 12013707411) (lf 97318524493969) (lf 123709890977997) (lf 117657408552976)) (node (lf 87421711769739) (lf 68723839311931) (lf 110016824868412175078228012) (lf 1597603)) (node (lf 88521357631633) (lf 963880284776317062) (lf 3482023) (lf 16241279043))) (node (node (lf 11476885643) (lf 4094009387) (lf 1745107) (lf 3375457)) (node (lf 954862087519248530) (lf 1466419) (lf 1843297) (lf 10201096216)) (node (lf 51131384569883) (lf 139101174472885) (lf 7718330451) (lf 16912769148)) (node (lf 123705863905425) (lf 99740291233316286277107722) (lf 3490079) (lf 131956025983066))) (node (node (lf 2080497675) (lf 1360113478899417102) (lf 14430027926) (lf 3375473)) (node (lf 14429659287) (lf 3825639445) (lf 827491) (lf 10469531676)) (node (lf 1288046537603203086) (lf 106115557105825) (lf 138554707181748) (lf 117660227125306)) (node (lf 434211) (lf 15906513101) (lf 3506479) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133057014022256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417385) (lf 183623811153990) (lf 3277107)) (node (lf 87420906365063) (lf 97318524477583) (lf 53332287348761) (lf 3539313)) (node (lf 118208171532423) (lf 12685058197) (lf 1612345298024710182) (lf 126454307012636)) (node (lf 720663361889681550) (lf 12953452704) (lf 2072819) (lf 128655343566906))) (node (node (lf 9597689991) (lf 3288670247) (lf 132506252353741) (lf 3195205)) (node (lf 7674638247921714299016) (lf 62126769446957) (lf 53332555817037) (lf 3539325)) (node (lf 17044376608787) (lf 1414163272302936090) (lf 1630362445917470762) (lf 126454441230366)) (node (lf 18143888220177) (lf 1745101) (lf 2072797) (lf 14362894422))) (node (node (lf 1138699) (lf 129204361732267) (lf 102158438002440724053245970) (lf 3342675)) (node (lf 12013756563) (lf 106114751766673) (lf 139103322218709) (lf 128652524994576)) (node (lf 120407060603019) (lf 35738221912093) (lf 1135039063399415980) (lf 15033172003)) (node (lf 123705863954585) (lf 12101460473106039095304) (lf 3457297) (lf 123159664394326))) (node (node (lf 95117487743115) (lf 11879686315) (lf 5973401683) (lf 3539297)) (node (lf 47830836371475) (lf 12148170899) (lf 123709890896033) (lf 10201374744)) (node (lf 121508719730837) (lf 139100905906333) (lf 1990867) (lf 117659421818926)) (node (lf 8265006124671624741008) (lf 1679437) (lf 3309861) (lf 128657893703776)))) (node (node (node (lf 1597575) (lf 1368103) (lf 1712209) (lf 3473723)) (node (lf 711647915559436422) (lf 96768768688270) (lf 12691760790363645214744) (lf 3252619)) (node (lf 1253401) (lf 1458342) (lf 127008761233574) (lf 138548935098396)) (node (lf 87421510402190) (lf 680003) (lf 1990891) (lf 12885450816))) (node (node (lf 10134610055) (lf 11342766217) (lf 123709085524113) (lf 3342661)) (node (lf 1812127763) (lf 62125695639569) (lf 68725718605901) (lf 86871082516496)) (node (lf 50031738724379) (lf 12550824091) (lf 15772442795) (lf 138549069316126)) (node (lf 53328528777233) (lf 6912811079) (lf 3195139) (lf 15033983072))) (node (node (lf 5033517067) (lf 129204361715851) (lf 133605361377491) (lf 3277145)) (node (lf 29138736029715) (lf 132504104607913) (lf 139103322218653) (lf 85772107743256)) (node (lf 120407194820747) (lf 106115557187765) (lf 202317723697232) (lf 15704342563)) (node (lf 88521223381137) (lf 1712329) (lf 3211543) (lf 131955757547606))) (node (node (lf 112710479126669) (lf 11879686285) (lf 5839151127) (lf 3391851)) (node (lf 10268893331) (lf 16308986035) (lf 15101198496) (lf 133051108442136)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 16309182643) (lf 128654538260526)) (node (lf 417827) (lf 6241787981) (lf 3309863) (lf 15435874405)))) (node (node (node (lf 1335443) (lf 11745435815) (lf 7583965257) (lf 3350935)) (node (lf 783713206178758790) (lf 35737416622125) (lf 1558296054712647706) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 11946737814) (lf 1974473) (lf 102265185058846)) (node (lf 35736342749213) (lf 1728707) (lf 1925307) (lf 123158187999296))) (node (node (lf 13355901063) (lf 1400875) (lf 1008921229187940496) (lf 3162443)) (node (lf 5570453523) (lf 97318524526737) (lf 53332555702301) (lf 105562780467216)) (node (lf 50029859659787) (lf 35738222026805) (lf 62129722712141) (lf 12885426211)) (node (lf 53330676293657) (lf 98531217821732469624815622) (lf 3326211) (lf 15705071722))) (node (node (lf 10403045515) (lf 8633913991695749628042) (lf 8929206032956583854226) (lf 3490139)) (node (lf 99516339658901) (lf 8855301943827497320592) (lf 9298167940976811344028) (lf 95667712540696)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 16174948529) (lf 16241279011)) (node (lf 123705863938193) (lf 7181279307) (lf 3408159) (lf 14630559834))) (node (node (lf 25840603766799) (lf 1433647) (lf 14430126278) (lf 3244397)) (node (lf 118208171548823) (lf 3825639475) (lf 133606435250403) (lf 95667980976156)) (node (lf 1288047087694594070) (lf 1441187618913452064) (lf 2072789) (lf 105565599039546)) (node (lf 1466531) (lf 14027432139) (lf 3359023) (lf 16912449637)))) (node (node (node (lf 2617368583) (lf 15503581351) (lf 7583965201) (lf 3506497)) (node (lf 114909770817679) (lf 35737416622097) (lf 121510733439131) (lf 3391869)) (node (lf 84122707067016) (lf 1531963) (lf 1925227) (lf 117658348077086)) (node (lf 53328528793625) (lf 1679555) (lf 208915598770268) (lf 131954281152576))) (node (node (lf 92919001391241) (lf 90068884478223274941366282) (lf 63228026200147) (lf 3408207)) (node (lf 14161191059) (lf 132503030849705) (lf 139103322218715) (lf 119856431841296)) (node (lf 102815008792731) (lf 68723570860085) (lf 110016824881924623227781164) (lf 14362001443)) (node (lf 106113677910173) (lf 1035937878814244998) (lf 3514795) (lf 16241942642))) (node (node (lf 13624500363) (lf 7315234859) (lf 1810645) (lf 3408225)) (node (lf 1237015) (lf 32439150206995) (lf 1585320401323098192) (lf 13087473688)) (node (lf 85835946946058649289785356) (lf 106115557073053) (lf 7718330419) (lf 102266258800686)) (node (lf 123708011454617) (lf 120410282221707) (lf 3522847) (lf 133055537627226))) (node (node (lf 2080497671) (lf 1360113478899384334) (lf 118211594469526) (lf 3408241)) (node (lf 10671546515) (lf 4094074901) (lf 893029) (lf 13087506460)) (node (lf 88521357615255) (lf 106115489988768) (lf 942183) (lf 119859250413626)) (node (lf 10773348927599370633250) (lf 14027432077) (lf 3522863) (lf 138553901154406))))) (node (node (node (node (node (lf 1138823) (lf 138554572243056) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 183623811153934) (lf 3211577)) (node (lf 96217938927759) (lf 96218744414351) (lf 48934106505241) (lf 3391859)) (node (lf 14429708439) (lf 1548469) (lf 15504007367) (lf 128653330300956)) (node (lf 87971601793174) (lf 1597507) (lf 2072811) (lf 131953878499386))) (node (node (lf 10134560903) (lf 3825541159) (lf 123709085556881) (lf 3227973)) (node (lf 7674638256168252850316) (lf 62125695672337) (lf 68725987057755) (lf 3383707)) (node (lf 17044376608779) (lf 1414162721943142426) (lf 1630362445917274154) (lf 128653464518686)) (node (lf 35736342732825) (lf 116561924391106) (lf 2072765) (lf 14630469699))) (node (node (lf 2885804043) (lf 102815948431499) (lf 120410953392339) (lf 3424599)) (node (lf 14161240211) (lf 132504104607917) (lf 123709890928797) (lf 131951059927056)) (node (lf 102815008776339) (lf 68723839311917) (lf 1135037413930401964) (lf 15033720928)) (node (lf 106113677910161) (lf 14027399367) (lf 3522833) (lf 14362124374))) (node (node (lf 95118293049483) (lf 12684992683) (lf 5973401671) (lf 3195235)) (node (lf 47830836371463) (lf 16308936883) (lf 15101296848) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 1990835) (lf 119858445107246)) (node (lf 8265006124671490523280) (lf 5436448843) (lf 3326245) (lf 131956428636256)))) (node (node (node (lf 1204363) (lf 56628003266567) (lf 6510223437) (lf 3506491)) (node (lf 783705509597364358) (lf 96768768655502) (lf 1794139) (lf 3277175)) (node (lf 48929945346057) (lf 1458326) (lf 1974503) (lf 10603487262)) (node (lf 1318945) (lf 811075) (lf 1990875) (lf 13087801408))) (node (node (lf 11208351879) (lf 1384615) (lf 132505178546321) (lf 3162439)) (node (lf 3422740499) (lf 62126769446929) (lf 68725718605853) (lf 10939924496)) (node (lf 32437673615379) (lf 12550758555) (lf 1062978719843958954) (lf 11678277678)) (node (lf 53330676293661) (lf 6912925767) (lf 3227907) (lf 15435874371))) (node (node (lf 9597722763) (lf 129205167022219) (lf 120410953375891) (lf 3359067)) (node (lf 46731190542357) (lf 132503030800529) (lf 139103053717661) (lf 86871619387416)) (node (lf 120409073901723) (lf 106115557187757) (lf 202317723697200) (lf 15704809578)) (node (lf 106113677893785) (lf 14027399305) (lf 3424537) (lf 133055269191766))) (node (node (lf 112711552868493) (lf 12684992653) (lf 5839052823) (lf 3457387)) (node (lf 118207768879251) (lf 16308920467) (lf 123709823778976) (lf 138548666662936)) (node (lf 8117414155484147122316) (lf 1581121) (lf 2072819) (lf 131953073193006)) (node (lf 811043) (lf 7315529805) (lf 3326247) (lf 15704342629)))) (node (node (node (lf 1597587) (lf 11342766215) (lf 5436416017) (lf 3375425)) (node (lf 1187857) (lf 62125695688749) (lf 1558296054712582170) (lf 3187075)) (node (lf 720660063086346376) (lf 35737953542169) (lf 1974441) (lf 105563719991326)) (node (lf 53328528793629) (lf 1859779) (lf 1794235) (lf 12885729344))) (node (node (lf 13356032135) (lf 58827831877675) (lf 1080978823225868432) (lf 3195211)) (node (lf 82814444134824463330082835) (lf 132503030849709) (lf 68725987057693) (lf 9664225296)) (node (lf 50031738740763) (lf 35738222026797) (lf 68727060930637) (lf 12886237248)) (node (lf 53330676293649) (lf 127008023060679) (lf 3350935) (lf 16107044931))) (node (node (lf 11476787339) (lf 1417261) (lf 5973385237) (lf 3539291)) (node (lf 117108525703317) (lf 8855301943827497287824) (lf 9298167940976811278492) (lf 102264782405656)) (node (lf 8043618172539877081226) (lf 103916399599773) (lf 132506990543024) (lf 16241680498)) (node (lf 123708011454621) (lf 7181393995) (lf 3440927) (lf 126458467762266))) (node (node (lf 2080514063) (lf 1360113478899417126) (lf 14430126230) (lf 3309933)) (node (lf 10268893319) (lf 4094074931) (lf 1089997568896155810) (lf 102265050841116)) (node (lf 1288047087694594062) (lf 1441187618913386528) (lf 2072757) (lf 12482797626)) (node (lf 1859747) (lf 14832738507) (lf 3408175) (lf 128658296356966)))) (node (node (node (lf 4764852231) (lf 127005338427527) (lf 62128917192781) (lf 3522881)) (node (lf 114910844690577) (lf 62126769446959) (lf 990912328639266970) (lf 3416479)) (node (lf 87971199107208) (lf 32439015923739) (lf 59930564976683) (lf 119857371365406)) (node (lf 35736342749201) (lf 1745091) (lf 208915598770236) (lf 133053792796736))) (node (node (lf 110511187435657) (lf 90068884532266470469812234) (lf 63228026216531) (lf 3457359)) (node (lf 10403111059) (lf 106114751783057) (lf 123709890977949) (lf 123154966773776)) (node (lf 120407194837147) (lf 68723570860077) (lf 132507057873069) (lf 14362632278)) (node (lf 123705863954589) (lf 1646665) (lf 3547567) (lf 16912449603))) (node (node (lf 7453250302387237781643) (lf 4094042157) (lf 14832803989) (lf 3473761)) (node (lf 17044108140563) (lf 63225878437907) (lf 1585320401323098144) (lf 117657945423896)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 7718199347) (lf 105564793733166)) (node (lf 123708011454609) (lf 981896882577490058) (lf 3178789) (lf 138553095848026))) (node (node (lf 3154370575) (lf 1360112928808026126) (lf 53332287348821) (lf 3457393)) (node (lf 118208171532435) (lf 12685058227) (lf 1892455) (lf 117658213859356)) (node (lf 88521357615247) (lf 12953551024) (lf 942167) (lf 123157785346106)) (node (lf 1384611) (lf 15906611405) (lf 3211569) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1da2405c44d08e9 0x14ea406c6bf0542 0xabc3af480f89fa 0xa7c35a48118542) (w 0x1012408c8110d62 0x1a9c33448138832 0x205635385d28cd3 0x1a9c30b48178c2e)) (q (w 0x206e40b83769033 0x187a40ec13702e9 0x16f430e461f8b7e 0x1dfa40fc5db06f2) (w 0x1a9c2fa4821826e 0x20960d184e29047 0x209e3eb81370f05 0x5e4414c8150cb5))) (q (q (w 0x182635386089057 0x19ea2fac8190be9 0x16fc2ee482d8d4e 0x189c3468674905f) (w 0xa4229dc3990a76 0x208c33d424b8496 0x20ce14f83789063 0x20d63ed84a90e11)) (q (w 0x20de2fc86810bb1 0xc3a41cc3390e11 0x4dc0bb483b81ba 0x20fe11d827a907b) (w 0x1afa420c7130e2a 0x62a421c1a3033e 0x1a5c30048458392 0x18060fe82e10bbe)))) (q (q (q (w 0x10a423c1070319 0xf1c23d40298052 0x212e41b81769093 0xc84426c6090c2d) (w 0x213e0d1833b06ea 0x21463ce850f0f31 0x214e1bb881702f1 0x215634e869f0cb9)) (q (w 0x61a42bc0f50315 0x2166389876501ea 0x6242dc0f3030d 0x6242ec7a50e7e) (w 0x1d6c3e087730112 0x2186331866090bf 0x219627088638c3a 0x13b231fc6810c7d))) (q (q (w 0x198c32048678856 0x1382434c5fb0c83 0x5ce0b9886b9052 0x21b634e869f0c31) (w 0x196c437c6a70c9d 0x21ce2de860e90e3 0x175443ac69f0c15 0x21ce439865490ef)) (q (w 0x1d0e3d487430031 0x6243cc86f0d35 0x6243dc75b0f82 0x6239bc78f0e6e) (w 0x623a3c7470f5a 0xdb2399c7790e66 0x16dc316487d84d6 0xe9a43fc5e70732))))) (q (q (q (q (w 0xdda440c4c9098a 0x16ec2fc488390c6 0x221630d827d0bf3 0x5460a9800f02a1) (w 0x191a0a9c2db0645 0x20b42e946478d2a 0x154c2df86848ba7 0x22260798116910f)) (q (w 0xa32445c5bf0bf9 0x87418a488d8486 0x1a7634f869c911f 0x82a448c5bd0bb5) (w 0x1a642f04893845e 0x82a44ac1fd0c0e 0x16f42fd48978566 0x82a2dec5db04fa))) (q (q (w 0x188c1cc45db8e7e 0x1d6e3ad820a8e7f 0x16de0fe85b70bcd 0xbee1cc82fb0c5a) (w 0x61a2f3c0890311 0x226e0a3889981d6 0x224a44bc2b9112d 0x2222449c1f10ae6)) (q (w 0x208c32d48898386 0x11da44fc27d113b 0x7d418a48a1889e 0x51c3a148a383e2) (w 0x632452c14f0296 0x22a60a588a78112 0x22ae1c8839508f9 0xdda456c2c106fd)))) (q (q (q (w 0x1a9c31d4885910a 0x1024458c65b115f 0x22d634f86509167 0x22041d3842509cd) (w 0x201a45bc5750a2a 0x176245cc7fd0a1e 0x22f620488bb8c7e 0x22fe3e6850f0f91)) (q (w 0x9ac18382310415 0x230e16383829183 0x23160f881f50619 0x23061c083851182) (w 0x59406d41dd83ba 0x5e20b2c30508be 0xbfc18648c7917a 0x2e605c81649193))) (q (q (w 0xfdc25d815100bd 0x874464889682a3 0x8741484165918a 0xcec19c870c912f) (w 0x1e0c19c8704918b 0x1c2c19c87889197 0x1bd41a48772919b 0xe441cb850c919f)) (q (w 0x234e40f817891a3 0x6244ac8950635 0x6246ac72f0ec6 0x36a451c8ab1146) (w 0x4ac3e940db8602 0x92414648d78e06 0x9f441b817891b3 0x2376225847691b7)))))) (q (q (q (q (q (w 0xbc2111c1f10445 0xa3a46fc3030ace 0x1f3a470c2150572 0x1c12471c5810afa) (w 0x23963c187250252 0x19fa473c2eb061d 0x23ae2a988e98b76 0x1c0c3f584af0fa5)) (q (w 0x15261fd854891db 0xb62477c6a70cd5 0x8ec19248f184ca 0x20b433548f38682) (w 0x19ae40c866a91eb 0x6240cc86d06e9 0x16a247bc10501fe 0x142ef88f98d2e))) (q (q (w 0x1a7c34348fb83fa 0x23f611d827e8d0f 0x17d613d85f506ed 0x16a62d585a90009) (w 0x9da2d5c69d0cf9 0x99412948ff8bf2 0x240e34f85f69203 0x213419249058c16)) (q (w 0x241e1b6837e909b 0x8141038909859a 0x16fe2df86109217 0x1a6a27bc1f709ed) (w 0x20b431d46118c12 0x19fc2dd861a8c77 0x19be340866e8b77 0x19fe133826b0519)))) (q (q (q (w 0x19b2416c23b0a4d 0x182c192490d8d3e 0xc822dcc5b90666 0x20c413d460b8b7e) (w 0x19b6481866c9063 0x1b1a31ac6970c69 0xa7c481c76f053a 0x2044481490f84ea)) (q (w 0x244629985a29207 0xe9a489c5330aa1 0xd0437c49158976 0x246610482d8922f) (w 0x245248dc0c702a9 0x81416a44b98972 0x93414842d585ae 0x17f644385fc85af))) (q (q (w 0x61c443c0c5061d 0x1b4c00c491581fa 0x1a6c2d146d38dba 0x23e431145c18b82) (w 0x13a2311c399000a 0x6247cc47708b2 0x10ac1d341ff83fe 0x247e0408188923b)) (q (w 0x13a2490c2ed0629 0x7f2491c4ed07f2 0x16fc191487f90fe 0x1f0c09686fe924b) (w 0x2040e48188924f 0x220e44184de9253 0x135626a83a509ad 0x1a0a26bc42309c5))))) (q (q (q (q (w 0x113423b492b8cc6 0x24be004808e925b 0x292498c1c51135 0xa32499c3f90802) (w 0x20a426f4935857e 0x24e60718174926f 0x175249dc2e5061d 0x21dc0bb493d8d3e)) (q (w 0xf4c1ec8622927f 0x188e43b832487b3 0x10da4a0c1291272 0xe8c27384e903aa) (w 0xffc2a34943874a 0x17062e0864e928b 0x10a4a3c5330a45 0xe024a4c02b0796))) (q (q (w 0x24f4328494b839e 0x4dc24b881d127b 0x2476212891c929b 0x253e1eb812b092d) (w 0x25462c9858d08a9 0x5dc4a9c82909c5 0x255e094817492ab 0x256635481930d99)) (q (w 0x137a4adc4a7092d 0x62a4aec49510e2 0x24ac330495f8382 0x1086210854c8cc3) (w 0x1382495c4190aa1 0x7040c149618832 0x22c420249638102 0x254c0ba496589c6)))) (q (q (q (w 0x25a620c854c92cf 0x1d924b5c22b0445 0x67436a496d8b02 0x18b6316839892df) (w 0x5d24b8c3bd08e9 0xd423b48299052 0xd04191497388ea 0x25de166837e92eb)) (q (w 0xc4a4b8c97312e1 0x88a4bcc037006a 0x25ee186830f0066 0x139a4bec87109c1) (w 0xc3a4bfc3ff07f6 0x189c1cc49818186 0x15342d5859c8c4f 0x261632d84e09307))) (q (q (w 0x3bc4b7c96f0e25 0x1d8c397801911ee 0x23de09b83268e5f 0x261e0e588cf0ebd) (w 0x262627384ed0996 0xfe427481bf130d 0x8bc28d49879312 0x262e09b84969313)) (q (w 0x248a315c62b0731 0x17740bc498d8396 0x13822eec62101ba 0x68403b84071162) (w 0x22cc27148b18836 0x195633186549167 0x1682331c1230929 0x1540c5498f8c22))))))) (q (q (q (q (q (q (w 0x1d7c0ef86b09323 0x5dc46780771327 0x1a7c34d85d50b42 0x125432786510d4e) (w 0x63c3b986f50256 0x194603b81768c9f 0x5da353c3a90811 0x13da45ec077117a)) (q (w 0x8b401444f7872e 0x36e05d80da8053 0x13e2116c1f505e1 0xe441dd42f183ee) (w 0x11561ca84548777 0x94a128c1f304a1 0xe4c1ef425383e6 0x114e1ca845287bf))) (q (q (w 0x9521dec3910779 0xe4c1f0425583e6 0xf8e1c983e287c3 0x240a27cc1f511bd) (w 0x7cc48048df86de 0x240e1ca89509203 0xed211ec1eb0479 0xe2c1ed43b58712)) (q (w 0x8fe0f5823e87b7 0x842170c1ed05c1 0x13f429e421183d2 0x14e627e85388a7b) (w 0x84a222c38d0889 0x7bc279421383d2 0x254607788dc89e7 0x180216bc08905ad)))) (q (q (q (w 0x131c4a1460183da 0x54626581509287 0x121ecc38b07b1 0x16d400245b38b66) (w 0x16b62d680048b6b 0x122d7c5af0009 0x172405b40058b62 0x16c62ef81fc816f)) (q (w 0x7f22e4c5e103f9 0x17940fe45df8bc6 0x1786312839883fb 0xf121ccc6290731) (w 0x1a3c2c143c58c66 0x179634585828bc7 0x160a312c6910b05 0x1a242c146298d26))) (q (q (w 0x174634f85d08b07 0x2da2e7c6950b9d 0x1a042e240b78d2a 0x171e31085c68b8b) (w 0x172a310c6970c5d 0x1a5c2f445cb8d2e 0x17c634b85f08bd3 0x199a2c1c6970b05)) (q (w 0x1a64301462f8d32 0x18ce34c86368c07 0x17222d6c6990b59 0x1a642f045c98d32) (w 0x16be34685ae8bc3 0x189a2efc68d0bbd 0x19e431846278d1a 0x1633c80048c63))))) (q (q (q (q (w 0x170a1ccc6790731 0x19642d945c38cb2 0x18ae32c862a8b67 0x184a2f7c6150bdd) (w 0x18542da46138c2a 0x7c60f880188b6b 0x62101c2030031 0x7cc00c41f783ee)) (q (w 0x7d60fa801883e7 0x62100c2010031 0x1c4400c46158e72 0x19663a580188c6f) (w 0x62333c7570031 0x1bcc00c46798ea6 0x1a263a780188d03 0x82a00cc6af0031))) (q (q (w 0x44105400b8016 0x5600a820a8023 0x13ca105c73b0415 0x7da279c4fb071e) (w 0xe1c30a41f7872e 0x18de38d86368c2b 0x199a32cc7b10cb1 0x1ee433c46678f7a)) (q (w 0x1a0637e86808cf3 0x62344c7b50d11 0x10040a840198d72 0x1a2e0c8894082a3) (w 0x167a346c12d12e9 0x2c0fa468f8c22 0xf5c24c46918022 0xffe1ff85568d27)))) (q (q (q (w 0x25b234ac3d71299 0x1a5e3b1876b12e2 0x1a661bb85bb0aa1 0x159434b469f8676) (w 0x1abe45d81768d2f 0x1dc09586f38816 0x77c0eb86b10dea 0x24f424c4711831e)) (q (w 0xd1e1a385b68e73 0x4b42d18879092d 0xe9a39dc341095e 0xdda3a5c7630ae2) (w 0x253a3a7c33b0b76 0x23a42a84753895e 0x1ac440886a1083a 0x26344c381c90b46))) (q (q (w 0x264a3abc9230b36 0x5dc2d180770692 0x195c437882f0d36 0x1d5c389812b129e) (w 0x1284491818f0a66 0x253a3abc4cb0dea 0x1bd446784af0b82 0x88418945c18b36)) (q (w 0x25062d5859e919f 0x170638985c10ebd 0x191249fc93f0649 0x15424bac4450b6a) (w 0x1abc2034987883a 0x5524c6c0770d5f 0x107435749938012 0xf5c3b6499580ee)))))) (q (q (q (q (q (w 0x26660cc8994932f 0x3f4187499b826e 0x1d2a4cfc2ef133b 0x266c36a49a19246) (w 0x26840df81d10e26 0x14cc1eb873b0dea 0x109c21286b10ede 0x1d743b9858d0eda)) (q (w 0x26863a585850b22 0x268e29983d70e75 0x1cea4d2c2db061d 0x143c37a876f0a66) (w 0x139c3b9876d0996 0x16443ae89a1132e 0x1d2c34b858d0b0a 0x1d2e115830c8d2f))) (q (q (w 0x1a5c4cbc58f0ecd 0x268619983828d2f 0x1a742d049a78526 0xf6622183d89353) (w 0x17524d5c8790929 0x24f424a49ad9352 0x26c62be876a935f 0xd0409689ab0b41)) (q (w 0x26ce31f840a9357 0x26d60ba881706e9 0x26de2a6863b0809 0x17060e481df0b81) (w 0x1d8c4dcc45d074d 0x26f606e847a9377 0x20ea4dfc02f03e1 0x18ac33b49c185b6)))) (q (q (q (w 0x10dc27345398a72 0x270e042818a8cef 0x194242bc1c510ad 0x1ac437a87130252) (w 0x63c0ef81d70396 0x26ae25789aa938b 0xe141c0826b05a5 0x5340a488d4938f)) (q (w 0x272e34e859e9393 0x1a324e6c5330a99 0x1a36257855f131e 0x14cc2e0464f8c9e) (w 0x139c3b784371286 0x17063b183a71376 0x1d724e7c43908ed 0x12bc1a485950c9e))) (q (q (w 0x1bd43b687130ebe 0x250c2e081c903be 0x139c34b8771086e 0x26ec3b183a709d2) (w 0x143c4d845c18b36 0x170434b87710c9f 0x17042ba87728b83 0x26aa2e0c763074e)) (q (w 0x1bd44d5c3410d1a 0x12bc2d049d183ae 0x27562dd855293a7 0x272c2ea49d786f2) (w 0x11dc06e817513b3 0xd242bf8765088e 0x1bd4389875f0252 0x250c29981c903be))))) (q (q (q (q (w 0x1a5c3b8876f086e 0x165c3ae818f09ce 0x26ec3b183a709d2 0x164c3b685890ee6) (w 0x1dc432785c10ece 0x12bc24a45c18d2e 0x3244c0464f8256 0x26ee018847c9303)) (q (w 0x14f6291825d0a79 0x11da00fc01f0769 0x13441d349db81ea 0x187c32144cf899e) (w 0xea421c847489a3 0x30c22a49dd8926 0x12524efc47b08ea 0x155a4f0c1230872))) (q (q (w 0x7c20249e3879a 0x3ec23d401f880e 0xfb41f4840493cb 0x27a6209862a93cf) (w 0x27ae0e982d10709 0x1024202804907b5 0x41407c896e93db 0xfa4291472f8e5e)) (q (w 0x215426f496f87e6 0x36c08e49ef8b42 0x27ce1e4850c93e3 0x5d24fac3b908f5) (w 0x2e409049f790d6 0x170205cc381023e 0x10ae273842b084a 0x27e61d183c713bd)))) (q (q (q (w 0x27ee1d183b713bd 0xc324fec0dd139d 0x27f424a49ff85da 0x26be4d781749403) (w 0x130626184c1074d 0x8f2261c57f0ee1 0x27d2501c5df0be6 0x6cc3584a05820a)) (q (w 0x62439786d50102 0x1d94389818710b2 0x18d439f472f831e 0x164c3b3463593da) (w 0x101c31d855090b3 0x1d7c408869e940f 0x168a34fc1bd0376 0xd042708a0990aa))) (q (q (w 0x1a7c0c34a0b896e 0x41c50586f5027e 0x1064299857f0eca 0x1da43b8850f0ede) (w 0x165c3ae87730eda 0x1c4c3b387711362 0xbc189469f90b2 0x61c0c589c9141b)) (q (w 0x1c4c2bf8765020e 0x1d9c3b8869f031e 0x272608188ce8d3f 0x1a7e34f85890ecd) (w 0x11ea507c8e91399 0x1c43534a11876e 0xe9a509c18d08f6 0x4244fa4a158a2a)))))))) (q (q (q (q (q (q (q (w 0x12c423f84dc93eb 0x2640878178942f 0xa4c3588077021f 0x252c1bf81d30daa) (w 0xccc19d875f0702 0x1a142e3882f0b3e 0xdd250cc67d0d3a 0x28642a64a1b8676)) (q (w 0x12dc37a85970eba 0x1dcc20c84e109c6 0x11ec28583129433 0x1b5450fc0fb143b) (w 0x23a42a64a21833a 0x1d945108a190cbe 0x143c3b784190afe 0x143c3b785330ee2))) (q (q (w 0xcec1bb4a198ee6 0x26c450c876c9447 0x1a7c3b487670ee2 0x1a7e3b3858910b2) (w 0x27143af88111445 0x1534342861f105e 0xf343ae85c1084e 0x21643b685330b2e)) (q (w 0x139c0c7876f081a 0x1d9c34f84e90856 0x15f43b8442b8ee6 0x12ec2e085110ed6) (w 0x162434f87670856 0x2784509442b8ece 0x5d225dc10708ee 0xea4409469f9402)))) (q (q (q (w 0x10e4248885988ea 0x271617583148923 0x142c23c49e18202 0x280607d831308b6) (w 0x286632e869d0b39 0x12ea512c3070af5 0x235225dc8af10de 0x1cbc0c580c700aa)) (q (w 0x12ec32d84e1031e 0x1c4c4fa810708ee 0x12ee3b2842b094e 0x196c417886f0d3d) (w 0x4dc51084e10cca 0x143c3b784190976 0x1dcc25384c30eca 0x16543ae87690856))) (q (q (w 0x12ee2c387711362 0x170234fc03d023d 0x240a397c3a3074a 0x143c4b883bd0012) (w 0x23561e4872f0ec6 0x1c4c3ae81371179 0x109c0df86b10b2a 0x12bc27386f5081a)) (q (w 0x240e491818f0942 0xfde1fa83f709cd 0x1a3419288730929 0x72437a87130256) (w 0x107427386b10996 0x1bd63b8842b081a 0x2523a7c74f0aa5 0x139c4a4893300ae))))) (q (q (q (q (w 0x204421381c903b6 0xcec37a874f0526 0x1d7411a89d10ebe 0x141c48185950a5e) (w 0x1dcc3b885130772 0x1dbc491818f0752 0x17044bf83f711aa 0x10ac24789df0792)) (q (w 0x12ec26187650e5e 0x146c103857a812b 0xf2446a80950773 0x123c261876513be) (w 0x161c25d872f0856 0x10642998982812b 0x15f43b5850f0ede 0x10ac253876d0ee2))) (q (q (w 0xfde04a87690ee6 0xc4c186810109f1 0x12ee2ba89df0a16 0x15fc3b2848f0b16) (w 0x130e3b8857d0ed6 0x124624b84910925 0xfde1fb84c30855 0x26da248c86f0921)) (q (w 0x277c27383a9081a 0x14cc2bf87650eae 0x14442e0850f0ede 0x1db41eb848f0ee2) (w 0xfdc397842b012a 0x130e3b889b10ee6 0x20440e587110e25 0x1014457867b0aa6)))) (q (q (q (w 0x277c20684270752 0x15fc3b284e709d2 0x14443b785c11102 0x123c3b887630a1e) (w 0x10ac04a876d07ae 0x26c426183f70e5e 0x10f41ec40958ee2 0xfde091818287b3)) (q (w 0x1682215c58d0129 0x11ac249443d9032 0x196c457886f1026 0x1242261c41909ba) (w 0x14cc2a6867b115e 0x124625383d70832 0x1d8c26ec56512e1 0x12443b7850f0a2a))) (q (q (w 0x1382248c76d012a 0x12443b945078cc2 0x130c23389b68923 0x143c3b784190a66) (w 0x16043b584a707ae 0x1db43b984910eca 0x10ac3b480950b0a 0x124607b88ce8857)) (q (w 0x10ae04a842b132d 0x1ac2261c4191399 0x75438986d51336 0x13641eb81bf03a2) (w 0x13b4273875d0eda 0x1a5c1d085910b1a 0x202c4b645c1891e 0xf342e046f58ece)))))) (q (q (q (q (q (w 0x254215872f0d2e 0x14443b583c90dea 0x170604a842b0d2e 0x102237ac34f06fd) (w 0x14543b747118c86 0x10ac04a86970b82 0x274a04ac0950b0a 0x17242ff442b8682)) (q (w 0x116c1d342b18562 0x145c28782228b83 0x1a5e2ba83a68bff 0x1542389c2a90b6d) (w 0x34c065472f8cc2 0xa9415585b68197 0x1d5e17a860081a7 0x20723aec1d30701))) (q (q (w 0x40423b4763905e 0x114423b476788a2 0x153433084e288a3 0x1dae33085528ed3) (w 0x61a3b6c42309ae 0x21cc192476f81fa 0x206607181788ee7 0xdfa439c2db0619)) (q (w 0x1cbc26b48d58526 0x1dac271472f8846 0x24ce079818a9207 0x23a44a4c4190aa5) (w 0x25fe096849492db 0x7c24cbc86112c1 0x25824cdc0330186 0x115c17d49b1896e)))) (q (q (q (w 0x57c114826107e2 0x119c271415f82c2 0x190c33281618812 0xd2425b888284c3) (w 0xfc613a808e85f7 0x115e45786a708f5 0x274625388651445 0x125a510c2350519)) (q (w 0x16ec4894a2787ae 0x4bc09985b49453 0x28b61a185a09457 0x28be14a82990b61) (w 0x28c619d884d1445 0x28ce09881350b65 0x28d626584c7074d 0xc5c1ba4a3789ce))) (q (q (w 0xa640fe4a39866a 0xa8c3894a3b852a 0xb0c14647138c5a 0x6dc14e89d0947b) (w 0x290615b828c947f 0x1802521c65b1049 0x240414840b5816a 0xb0c1474901851e)) (q (w 0x291e0df8188948b 0xf5c2944a49827a 0x293616583849497 0x11ea527c3590701) (w 0x294e0c58a518062 0x23ca52ac1c70709 0x4ac0bb4a57825a 0x23cc308891094b3))))) (q (q (q (q (w 0x83413e46118682 0x2976298855094b7 0x266e23a899b08f5 0x20c22fec5fd04f9) (w 0x10d2418c9130476 0x21341bb4a5f87ea 0x298e06081f494c3 0x2996148805b1201)) (q (w 0x288a47dc25b11f5 0x127a514c2af1452 0x87418943e187c2 0x7cc0f8829094cf) (w 0xce40d5837694d3 0x2416482832094d7 0x61a336c66d0a4d 0x3fc3694a6d81fe))) (q (q (w 0x8b41874a6f8dbe 0x29c61898223040e 0x153a539c2a10d65 0x17c42d849419282) (w 0x29d616386f48be3 0x1c2253bc3c908f5 0x28345384a798682 0x2416482827e941b)) (q (w 0x29ee01780310a19 0x217253ec29d1445 0x21ca53fc10301fa 0x21ce13b8321041a) (w 0x298a540c88b0b7e 0x2a0e189830d0206 0x2a16149820d04ed 0x81c102822b120d)))) (q (q (q (w 0xc3c18681030446 0x2a261398010950f 0x2a2e3c885810f31 0x2a363e685810ff1) (w 0x2a3e03c807f0d59 0x154a548c3af0811 0x10643b44a93883a 0x2a5620e86be8ed3)) (q (w 0x1e5438b81a10d69 0x2a662c08724952f 0x4a43844a9b8e3a 0x101a54ec7870e52) (w 0x16043e24a9f8832 0x2a8e03f87169543 0x2a9636482bf0f3d 0x2a9e008800b0ccd))) (q (q (w 0x2aa615c82b30015 0x2aae15c82b3154d 0x2ab615c82b30d21 0x2abe008800b0e65) (w 0x3c4558c08b0315 0x7cc0f8828a9567 0x2ad610580110016 0xa341458055137d)) (q (w 0x115e22b865a937f 0x2ad2557c015155d 0x116422a4ab5802a 0x4431b449d893a) (w 0x18ec2034ab78016 0x2ada55cc3d71226 0x5439b4ab7802a 0x1cda55dc00b0022))))))) (q (q (q (q (q (q (w 0x22c1014abd8116 0x22455e4abf8112 0x51c0a58736957b 0x2b0e4f983ba9583) (w 0x2402562c1c11385 0x632563c291048a 0x12a43864ac9811e 0x141c2a94acb894e)) (q (w 0xc5410e83bc8a0f 0x2b3e20c84e2959b 0x1662568c3a50869 0x22bc2034ad3893e) (w 0x2b5e1eb840495ab 0x29b256cc3d7080d 0x51c5364adb8272 0x21c044801894db))) (q (q (w 0xdc23d4add8116 0x414045818c95bf 0xea44d9865295c3 0x41c45149b38926) (w 0x2b9610d831495c7 0x41c04080851145 0x294652888a295cf 0x2b22574c0310319)) (q (w 0x4145744aeb94c6 0x1c0425b87de95d3 0x248c26c4acb9596 0xd341c04aed89d2) (w 0xcbe197829095df 0x2bc61d083a309b1 0x13a2476cacb11d9 0x14cc3934acb95e2)))) (q (q (q (w 0x29ec10f828e95e7 0x109c21683a6843f 0xb4019828e95eb 0xaf415b8ab695ef) (w 0x14bc2c684f695f3 0x15ec1d1898895f7 0x2b461d18ad095fb 0xdfa57fc03f0231)) (q (w 0x15fc395435386a6 0x2c0e2be872a9603 0x2c0a582c91d09cd 0x1c92583c7250b0a) (w 0x16145804b098afa 0xf5c38f4b0b8e3a 0x10be21783a6961b 0x13a4587c45d15d9))) (q (q (w 0x277c00483bc9623 0x8ec2924b1388aa 0x2c5e253871e962b 0xda61b4820906d5) (w 0x26e21b5c0371335 0x13b449184e9079a 0x26e6064822c9337 0x10da58cc3030ad2)) (q (w 0x139c58dc3a3074a 0x2c7e1eb8802963b 0x2172590c3030619 0xf244b84b239146) (w 0x12143744b2588ea 0x12143f44b278fca 0xd7c1bf4b298dda 0x15c1454b2b8566))))) (q (q (q (q (w 0xc34060822c965b 0xef423d4b2f8626 0x2cce1de84789663 0x2cd61ae8359156d) (w 0x2ada596cb2d051d 0xc3255bc2cd058e 0x2c8a59bcb2f0652 0x41c423814b028e)) (q (w 0x2cee1e484749673 0x2362473c0fd11cd 0xd441c04b3d8112 0x1ab40db8720967f) (w 0x19ec4a448439086 0x25b64b685d89683 0x26a25a1c07f02f1 0xe5c1784b458682))) (q (q (w 0x1276063849c85e3 0x2a5a53fc10714fd 0x73c59f48439086 0x1a4600a8690952f) (w 0x2902562c0f11589 0x4245724b47848a 0xbee0d782fa95cb 0x24a4ddc02d1375)) (q (w 0x1a42048c091000e 0xd0434640938416 0x1a4610d83128d1b 0x1dec5a4c5810f05) (w 0x2d36131887e9697 0x137a4c9c0071325 0xdfa5a7c4b710c2 0x106c3654b5186b6)))) (q (q (q (w 0x2d562c7871e96a7 0xf7a49dc0fd1275 0xbfc1874b5787ea 0x1f1450587d096b3) (w 0x241114b5b8dfe 0xbfc59b8b5d845a 0x2d86016831296bf 0x2d8e32e869d1221)) (q (w 0xc525b2c1390edd 0x2af45b3c0fd05de 0x2dae299852496d3 0x2db6008820b03e1) (w 0x26fa5b7c1a90df1 0x14b41784b7180b6 0x2dd61d787c496e7 0x2dde39081df0d59))) (q (q (w 0x62249dc93b0029 0x2dee0448b798276 0xe8c1d284590ced 0xec03980988cef) (w 0x1ce23080d88077 0x7c25bec1bd149d 0x21125bfca830436 0xb9c1784845810e)) (q (w 0x29a600a8a689703 0xae41058aa90022 0x5432c4b838566 0xae41598aa90022) (w 0x2b0e561850c9553 0xbc25c2c0fd110d 0x14cc3974b878ad6 0x217453f88aa9713)))))) (q (q (q (q (q (w 0x15fc3e24b8b801a 0xbc45614b8d8fd2 0x2e4625387a0971f 0x193c5c9c8790b41) (w 0xd3c1a68ab4972b 0x2e6607d830e972f 0x7da5cdc41d1225 0x2e760058011002a)) (q (w 0x7c25cfc2e30125 0x2e861058011002a 0x15ea5d1c2b30de9 0x10743644ba588b6) (w 0x2e5e10a8b96974f 0x25ca5d4c45d0771 0x4942da4973889a 0x2d8c4b04125824e))) (q (q (w 0x2d8e07085b4824f 0x16ae48885ab1225 0x2eae1aa82e30661 0x2eb616282cb173d) (w 0x2d825d7c59505e1 0xb8c2bd402f805e 0x86c1484b6185da 0x2ece0a18baa9763)) (q (w 0xbac19880bf061d 0x2ede07d86ce976b 0xc3a5dcc2a10d59 0x8741864bbb8202) (w 0xc4c10c8b9e977b 0x10342044bbf861e 0x2f0e2bf871c9783 0x299a5e2c58d0e4d)))) (q (q (q (w 0x8745614bc7820e 0x2f2e1788bc99392 0x29ba5e6c5330dd1 0x1b4a5e7c463020a) (w 0x2f460058011002a 0x1a225e9c46f02f1 0x2f5600a80110016 0x17645ebc8e91525)) (q (w 0x7ca5ecc077107a 0x19625edc0150016 0xc325eec6670afa 0x15f43eb4bdf85ca) (w 0x2f8e094870097c3 0x1e0a5f2c177107a 0x19b441f4be78afa 0x7c4186466d8476))) (q (q (w 0x2c163820b17d3 0x15dc04980150022 0x25de1bf82c712ee 0x24c00a800b17d1) (w 0xd7c5f5c20b0022 0x1f224bbc97706b6 0x2fbe3e78bed8afa 0x1f4a4bbc51712ed)) (q (w 0x140c2044bf187ae 0x2fd62be87f697e7 0x4dc5f14bf79002 0x2fe644084e897c7) (w 0x2fee2bf85810ff5 0x4400a800b0e8d 0x6b40d486a897fb 0xdae006836a97ff))))) (q (q (q (q (w 0x4dc3784c01800e 0x38c3bd4c03825a 0x1afa602c6d70e2a 0x20f2603c199033a) (w 0x62604c27b106e 0x227413d4c0b8022 0x303e1ad8380981b 0x101a553c015154d)) (q (w 0x25ea434c27b10d2 0x304e1c08c1196be 0x202a60ac0751811 0x1fc4154c178792) (w 0x1fc2054c1992c2 0x307603f87209837 0x1f1260fc29f06ed 0x236a610c5810212))) (q (q (w 0x7144cd4c2380fe 0xf3c04d8040984b 0x15c0278a888137 0xebc1eb87f69513) (w 0x1e72613c409080e 0x2c42487c90f1022 0x2c522d2c4e90b4a 0x66c3924b118a66)) (q (w 0x12bc5ca4c298dce 0x239c5bf4b958692 0x2cb454148e7967a 0xe0e1628382967b) (w 0x125a615c1c509d9 0x12840b647738ee6 0x4dc03a8176985b 0x305611d8c14985f)))) (q (q (q (w 0x61a618c4190f99 0xd0c1a34c3394fe 0x30d609d885c868f 0x30d40c44c379566) (w 0x30e620c8912986b 0x30ee25984b10c59 0x2cba61ec8e90985 0x741094c3f8ab2)) (q (w 0x30e200ec27704f6 0x2b0a61cc61b11d2 0xdda620c50d006a 0x4e444c4c399872) (w 0x310e06e81749133 0x14ea622c0870311 0x934146453b87e6 0x143453d83ba988f))) (q (q (w 0x20c46c43bb93e6 0x27ce25384e091b3 0x16a248fc13b123d 0x131c57a4c498266) (w 0x1bfc625c4ed09d2 0x67c0ca87c50d76 0x31363d2818f0346 0x313e0918a47124d)) (q (w 0x1bfa628c2af1525 0x6c40d586df1132 0x22c04486bb10ba 0x60a629c18f010e) (w 0x125a62ac0eb0272 0x1bfa62bc5a30a3e 0x6c40d586df186e 0x63c0c58189017e))))))))) (q (q (q (q (q (q (q (q (w 0x8d449a4c3798a6 0x314e2b8891c926b 0x288262cc35d0bb5 0x28860bb832500e2) (w 0xdb262dc3591295 0x16fc5104c5d860e 0xd6462c4c5f905e 0x5ee43b817a98b3)) (q (w 0x108c4f94c61864a 0x318e57a84ec93e7 0x1682632c58d0f95 0x263c1914c678d36) (w 0xd0409484b7131f 0x4dc25389f698d3 0x31b62c787c298d7 0x2882637c2ff1159))) (q (q (w 0x1942510c8150c12 0xabc1bb8617102a 0x31ce4cb861c98e3 0xc8a63ac4a912fd) (w 0x20bc3284c778252 0x176a63cc4e10cca 0x10c42764c7b86be 0xa743e686bb0392)) (q (w 0x4bc6244c7d853e 0x31fe25385a09893 0x31ea640c2a11225 0x10c42754c7b86b6) (w 0x6fc27444eb8392 0xce437f84cd1907 0x321e41b827a990b 0x2172644c3d70ee5)))) (q (q (q (w 0x322e0c18963010a 0x216a27ac4f51585 0x1bfc09f8c8d8372 0x323e25384b70f86) (w 0x315e34e8c570649 0x185c30c860910de 0x4dc2538c651923 0x32561eb898a9927)) (q (w 0x163462f87cb0cae 0xa4c64bc77b026e 0xcec2538c931446 0x1f140d1877b0fa2) (w 0xb0c2ab4c9398da 0x103420d85310d76 0x258427085a30f9a 0x187443086190d3a))) (q (q (w 0x326e1cc85e29933 0x192e2f0864b0919 0x30e2649cc930e39 0x20f261cc33b053e) (w 0x285264ec4a7135a 0x10ba50ac5570a86 0x327e50a842f8852 0x31b252dca5b0625)) (q (w 0x324c3b2807f193a 0xcec3e2871d0346 0x176a636c77b0fa2 0x324e15b82bd0ae6) (w 0x224e14682431125 0x2dfc0448c93167a 0x324e63687a5133e 0x1862650c23b0641))))) (q (q (q (q (w 0x129c19d83771352 0x176c173897a9947 0x32962ab853f0a2e 0x103427089a90cb9) (w 0x1a9416d860a9353 0x1f2c2d1897b0476 0x155c65285310a2e 0x1d9465182931352)) (q (w 0x1f0c253850f1926 0x1f4419d87c50b1e 0x2cc3ab460b8ef6 0x2172059c3250642) (w 0x267c645813b158a 0x1bfc36f86bb01e6 0x63c0d781b5036e 0x182e63687c50c16))) (q (q (w 0x85414682430bb5 0x267c59e8b7f15ba 0x288c14982af0ae6 0x1dec19d87a51932) (w 0x1f0c253860b0f9a 0x1f443e28c6d0b1e 0xa7c20c89d095bb 0x1f0c56e87651927)) (q (w 0x1f443e2877b0b1e 0x2dfa305c60b0f9a 0x48c4c74add8276 0x267c1878c8b05b6) (w 0x1b7c35d80f3191e 0x182c0c781b5036e 0x1f4419d87c518da 0x15f445f460b8ef6)))) (q (q (q (w 0x31b6305898f8f9e 0x2f2c5f64c8b8a96 0x8d444b4bcb8f9e 0x214c1908bed80e2) (w 0x299c18680dd05b6 0x18242be87c9043a 0x1f4419d83770c2e 0x328e30587cf0ef6)) (q (w 0x2cb45ef8af710b9 0x1f2410e8a67165e 0x182c651829311c6 0x32641bb4bdf8eca) (w 0x1f0c253877b0676 0x32663e887c50b26 0xa4c59e821d17dd 0x1e945ef871d1932))) (q (q (w 0x153a5efc7650c16 0xcec1bb861b11d2 0x2f7c3e585330ef6 0x2f7e64587cd0fa2) (w 0xc345968af714c5 0x2fbc57bc21d14ce 0xa4c30587650f4a 0x129c4b04bdf97be)) (q (w 0x143c64987cc9917 0x164c3e188e30f92 0x1f445ef87c50c16 0x30e46364c938ef6) (w 0x1dec5ef8c930f96 0x2f7e3c887d10f8a 0x21c62a8add0305 0xc0c57e4add81e6)))))) (q (q (q (q (q (w 0xc8c03883f698db 0x319c411860904fa 0x1d944c7833b053e 0xc4c16d820d15ba) (w 0x1aec0798c8f061e 0x6dc38e86ff0dbe 0x63c0d181af036a 0x1e943e8860b17be)) (q (w 0xfde3e287910ef6 0x4dc41e8bed0649 0x20744e083228c17 0xddc30b88150c12) (w 0x94c14549c1826e 0x16144714add965a 0x1f22633c8bf17bf 0x3b442e4bdf97be))) (q (q (w 0x15bc1788c40991f 0x161c5ef821d14ce 0xfda620c3f70eca 0xf5c4344c938b0e) (w 0x143c5ef4c9980f2 0x208c30488729947 0x8ec14f83770c2e 0x144c2bb85da90e7)) (q (w 0x208c5a04bdf97be 0x1f14597820d04ee 0x82465187cd053e 0x1f2c11d8bdf0b0a) (w 0x1e443bd8c411926 0xa4c57b43f787ee 0x24a435d4bdf9446 0x61c2fa8a7f053a)))) (q (q (q (w 0x1c7462781bf00e2 0x163c3e18927026e 0x1e443bd833b07ee 0xb5c42e4c418246) (w 0x1c740df8b651392 0x1f0c215860b0dfe 0x2054304869d0b26 0x8745ef86170c32)) (q (w 0x1e942c688e30f92 0x1dec3e8833b07ee 0x1fc41e460b8f22 0x143c2c68bee9927) (w 0x32960ea84ec9947 0x13b4653c40d0e9d 0x1bfc649871d037e 0x1a742c987c30856))) (q (q (w 0x288c30b88150c32 0x328c3e683f7053e 0x1e443e8860b0eca 0xa4c4e0460b8ef6) (w 0x4dc19d86171442 0xbd405a4a218ef6 0xc941918237016b 0x1f405889749947)) (q (w 0x224441e881d00f6 0x12642558ca30c1e 0x317c32b83d7192e 0x288c1ba82930452) (w 0x1f1c3d181371442 0x1dec3e8833b0e7a 0x156430587cb0f22 0x6fc0448c328e7b))))) (q (q (q (q (w 0x1dec0918927189e 0x12bc64186fe8f8f 0x25d619d8c910942 0x2cf45bf80891125) (w 0x25d45118293133e 0x166439e871d0f8e 0x1dec3e883f70f4a 0x1f0c30587cb0f22)) (q (w 0x183c4488c928e7b 0x1f1e19d8137064a 0x31f45188c410b31 0x1d9411d87c70e3a) (w 0x1e443bd87c30e7a 0x182c3e587d107ee 0x1aec2068ca48e7b 0x14cc2a782af0a9a))) (q (q (w 0x186c474857d117e 0x1f2c3c887d107ee 0x182c39e858f0f9e 0x224e5ef8bee8f8f) (w 0x1e9409486ff0f8e 0x163c3c8877b0fa2 0x1f223e3c73d0eca 0x15f40bb832517da)) (q (w 0x25d63bd88150c12 0x1f1c4ba86171125 0x1dec3e8833b0f4a 0x1d942c787cf0f22) (w 0x272456147c78e7a 0x1c743058bca9127 0x1cf43b2858f0f8e 0x157458888be8f8f)))) (q (q (q (w 0x1824477857d0642 0x1dec11d833b0c2e 0xa7c4c749758f96 0x1f443e789751446) (w 0x163c30587910ef6 0x324a305c73d0f8e 0x161c305473d902a 0x207406e83128f8f)) (q (w 0x25d4449871c92eb 0xbc42be87c9043a 0x1dec40a85850f9e 0x224e30587c30b0e) (w 0x20fc1928071189d 0x1cf438e8c7d190a 0x8ec3e186091046 0x1dec3c888930eca))) (q (q (w 0xfdc30585870f96 0x2cba449c60b0b12 0x238c3e4821d0aee 0x319a4bac60b0b0a) (w 0x1a4a4c7c377053e 0x21d445a83270abe 0x1c7464981370baa 0x1e443e7898f190a)) (q (w 0x8ec30587c307ee 0x1f2c3bd89750eca 0x161444986170f8e 0xc9e30585890c16) (w 0x2cba305c3d71059 0x76c27447c7842a 0x224e0c784e8905b 0x318a4bac3f7064e))))))) (q (q (q (q (q (q (w 0x69c35d86ff098e 0x1e9461286df0362 0x25d4626871d031e 0xc9e19383f70f22) (w 0xe041c282cb18b1 0xb044bd43f7864e 0xb2c63d49758a1e 0x263e1938381070a)) (q (w 0x272614e807904f5 0x9fa415c82b09c5 0x236a41bc179106e 0xa3c04a4a2180ea) (w 0x137c23688289463 0x11a44d7482992ba 0x1022232c82908ca 0x20a641788af17a6))) (q (q (w 0x231a4aec6650cb6 0x2574271846908ce 0x25762118806918f 0x1c2a4d7c3e5074d) (w 0x10643634b118afe 0x11745b04b3d8836 0x90415a828c9797 0x2f7e0718b4297a7)) (q (w 0x2fb615d8215051d 0x2f6e105801117b5 0x2fbe07485ad0b99 0x17d2612c0790d91) (w 0x24aa619c29d00f2 0x15fc402492b853e 0x313e20c879c9883 0x1f8a62fc0790d69)))) (q (q (q (w 0x19844b04c678afa 0x19844b44c7d9256 0xa7c551466192c2 0x141e20c85069907) (w 0x1af2642c34910a5 0x36a648c6cb094e 0x2c5c3964c9788c2 0x1c241a48806962f)) (q (w 0x1c2409587da9947 0x32a64178a58994b 0x28fa655c13708c9 0xbd444a4a3f8836) (w 0x32be10c8b2e995b 0x1f74385812b08c9 0x32c65cf897a88cb 0x302a659c06b02d9))) (q (q (w 0x482605c00b002a 0xd946594121992e 0x32ce59e88c6992f 0x32aa5f4c1f517d1) (w 0x17340744cb5894e 0x7ac0f4827e8b9b 0xe241c586f2996f 0x6bc0db86aa9973)) (q (w 0x125c1ec84949977 0x4c00b865887b3 0x32fe33d8552997b 0x4400580150d01) (w 0x1f242bf87fa9983 0x2c4437f48e391c6 0x258e09d89629623 0x4400580150cf1))))) (q (q (q (q (w 0x1d043d3887e9987 0x129c3ec487f8faa 0x9bc0b44cc59006 0x1614471426f86ce) (w 0x33260cb86f8998f 0x308a47bc23b11ed 0x12a437c4ccb8526 0x333e254894e999b)) (q (w 0x2f6a668c8790b39 0x4a40bb4cd384ca 0x32a6654865699ab 0x2f92667cccf032e) (w 0x1c7c380807f032e 0x21ac52c4cd78efa 0x6843554cd98952 0x2ee43944cdb832e))) (q (q (w 0x20bc13e81771773 0x296466b4cdd9116 0x1e1c11d87fe99af 0x1e2c41e872c99bf) (w 0x32a6654875299c3 0x27c607d89f11731 0x338e103820905a5 0x1ca2672c07f0e29)) (q (w 0x339e38a872d1062 0x1e1a482c23b1209 0x12dc60c4a7394e6 0x1f343e886ff19d3) (w 0x1c74675c0dd01f6 0x65c4ab4ced81f6 0x2f9466b86f699df 0x303660684e299af)))) (q (q (q (w 0x33c638e858d1601 0x1f8a5ecc80d17b1 0x2442679c7c50b02 0xd3c1c14cf58d36) (w 0x33e659a838099ef 0x33ee0d1819d0db1 0x33f60d181b50d9d 0x54008800b0e85)) (q (w 0x6740cb86cc99ff 0x1b3c0d486f09a03 0x10644a94d039a02 0x171c087495397be) (w 0x15f43cc410f905e 0x1dec49383228b8f 0x1b7c0d986ba924f 0x1b340d986aa9a0b))) (q (q (w 0x12dc3844bff97fe 0x12143e84d07900e 0xb446614d098dde 0x26c437542d1858a) (w 0x74c1c249b18d9a 0x2962685c2cb1987 0x1b3a686c70d00fe 0x1aa2687c1a10366)) (q (w 0x344668786ad033a 0x344e3e185810fad 0x34563e885810ff9 0x1c2268bc4850dcd) (w 0x2cba0d4c6eb0352 0x16343cd4d199192 0x24de49b8bde9a37 0x24f60bb893d144d)))))) (q (q (q (q (q (w 0x59c0b6845f01b1 0x347606e8c1888bf 0x238c68fc50f1009 0x118c2bf84190b1e) (w 0x163c3954d2189c6 0x19944178bdf0afe 0x74c1c14d219a42 0x340c0ce8cf89a47)) (q (w 0x33e60868d21031e 0x34862bf858f1011 0x24da692c50f1a25 0x1f6a49bc19d094e) (w 0x118c49b8d2512a6 0xdfa49bccf9033a 0xb6c199830d150a 0x17e411d88f7064a))) (q (q (w 0x17542ec8cc510ea 0x32ac40e81370b1a 0x24dc3c587df1012 0x38c0ce8cf90afe) (w 0x2a3c59e882a926f 0x33e66858906950b 0x81c28b8a850596 0xa845c44a85840a)) (q (w 0x38c0ce8a849713 0x2a16242859b126e 0x32446628b890fb5 0x1d725c4c59b094e) (w 0x254c402475d86c2 0x1614692c485033a 0x121449b857f12ee 0xb6c43a88f6926f)))) (q (q (q (w 0x207418688030baa 0x1ff43ef82190b1a 0x6743c58d211012 0x34862c0857f01c6) (w 0x25dc28989530ff1 0x34842c08485033a 0x349249bca85126e 0x118c2c888e30a1e)) (q (w 0x1bfa49bc9370afe 0xb1c634837f06ba 0x254e2ed87d10ef6 0x2d6c1498c5906fd) (w 0x1fc29984191062 0x1f443bd87cb0f9a 0xa844184a8589b6 0xfda5adc0750846))) (q (q (w 0xb2c0f143f783a6 0x81c1b6838106fe 0x289c6324d21840a 0x129c64985d5116a) (w 0x1f0c3e8877b026e 0x34962538c1898cb 0xd741bf826d02dd 0x1f7a694c1e31a4f)) (q (w 0xd746914ce199c2 0x236c1ae88d49a47 0x9d44e38a8f03c6 0xc34285847491ab) (w 0x3194695c5670aca 0x34b60ce89370b1e 0x34b413a856712f5 0x34be11783129a5b))))) (q (q (q (q (w 0x159459d83bd08e9 0x34be6958d2f0212 0x34861658cc31a41 0x6746328d2f1a59) (w 0x2572632c58f126e 0x138c26f8c911712 0x1e2c09b87de92bb 0x34b66358aae9713)) (q (w 0x74c1c0835916d9 0x34b467f4b6d9a46 0xfe42694d2d8eb6 0x31962c88c649a5f) (w 0x1f0c635850f1861 0xdfa618c7d10ef6 0x349433c4ccb9996 0xdfa698c87b0e86))) (q (q (w 0x271c16981e306b2 0x1a7463f4d338412 0x1e1c38485d50682 0x306466b88070fb6) (w 0x67426d88ed00fe 0x23546998d2c99af 0x143c66b8b6d167a 0x67408684db04ea)) (q (w 0x164c6188bbb041a 0x25ec1868937033a 0x143c5424c3184ea 0x335e03f8836950b) (w 0x34b639986890476 0x9d469988d50021 0x1ffc674870691ab 0xc1c1bf4ce99006)))) (q (q (q (w 0x8ec261878a9a6b 0x23a42fc827f19be 0x33a403f81790bb2 0x143c69688d516da) (w 0x25ec26d8a851776 0xc34019820d04ea 0x4a430848d581ba 0x30c446a4a85896e)) (q (w 0x674086830d0066 0x8b246ac0dd126e 0x23540608c318606 0x143c5af48d598ca) (w 0x33a6181809296bf 0x2d7e5af837f058e 0x15ea696c30f04ea 0x31405d8d2708ba))) (q (q (w 0x34cc0f18093045a 0xc3a693c30f138e 0x31a437f4d338606 0x32423e87d10ef6) (w 0x24c116850b1a46 0x34b46368d271a66 0xb6c18984db04ea 0x106c36440c9861e)) (q (w 0x1e2c11d88029a5b 0x43446a80c89a6f 0x32ba064cc65126e 0x8bc59748d5840e) (w 0x32663280c9040e 0x143c657ca751961 0x20aa658c2750192 0x1bd2415c07f0832)))))))) (q (q (q (q (q (q (q (w 0x15ea69ccb9f175a 0x25ec171851b0746 0x34f62be87f89a77 0x106c56a4d3f900a) (w 0x34943e64ad58cb6 0x277a692c7d10f86 0x4418685790a16 0x50c0b74d41973e)) (q (w 0x9b422e846103c6 0x1bd42bd8381058a 0x34c46a08209069e 0x165c69289f50202) (w 0x34a2692c4db01ba 0x2f2c5b089c708c2 0xc3c5df8d39065a 0x349626d82751a4a))) (q (q (w 0x324632819d021a 0x32c469d8cb1126e 0x3260648c6504ea 0x2cdc1bf4cb18a2e) (w 0x144c103823115fa 0x32663280c91962 0x318259bc07f1209 0x16140644c6181ba)) (q (w 0x25ec115837e98cb 0x2c6423b4cb1861a 0x23fa698c30f1a53 0xdfc11d860d0526) (w 0x31ec3e587c311ee 0x16242c38d310ef6 0x83418782db11aa 0x834665460d8626)))) (q (q (q (w 0x183459785a701ba 0x32449b819d0aee 0x374698460d98ca 0x25ec004822c91ff) (w 0x15dc597822f0446 0x31940648275126f 0x326064858b0c1a 0x1836064850f1531)) (q (w 0x32843788b4f0c1d 0x2adc1bf8333166a 0x9d44bd82db05ce 0x34ac28b858d0e4e) (w 0x183438e872d0e2a 0x143c584460d8192 0x1836064860d0e56 0xa4c5dc8cc30de1))) (q (q (w 0x1ca429989131416 0xdfc14985529533 0x1c7c21586f1166a 0x15f439288d50b26) (w 0x2a64393858d0e56 0x1ca420c872d0e2a 0x1974474869d0192 0x10642718a998cbe)) (q (w 0x1836064860d0e52 0x2d3e1c08d0b1669 0x136c1c08d211669 0x343c35680c9021a) (w 0x434306818f1a06 0x2c644b8460d8192 0x145c28a850f12f6 0x2c5c2c9872698cb))))) (q (q (q (q (w 0x2ee4547850719ce 0x258263dc7290832 0x1c7463287291532 0x9d438d860d090a) (w 0x74c5a74a998192 0x12dc3788c7b169f 0x1c74632872d1532 0x9d438d860d090a)) (q (w 0x2d3c356460d8192 0x183454ccd031a1e 0x2102306c0c9021a 0x210613a8bb9151e) (w 0xf5c2548c03092d 0x1d7437885890e3e 0x196c445886f1082 0x1c5420c84e30cca))) (q (q (w 0x1c9c4bb87291532 0x324086860d0b0e 0x1c742c484ba9083 0x3242c28841090a) (w 0x18340648b070c1a 0x183620c87288977 0x1cb42ce8597162d 0x210461e86a09083)) (q (w 0x1c9c28787290a66 0x32425d872d0b2a 0x2a6628b8cae9083 0x164439588411611) (w 0x12ec2c580c90976 0x316c1ae8bea8193 0x68466d86a90977 0x340a420c18f0702)))) (q (q (q (w 0xdb2583cbd106b2 0x9ac58384bb0ae6 0x144c0c78381070a 0x1fc20c88c6960f) (w 0x2d3e2c786e0918f 0x11921bec36d06f9 0x3745a144658afe 0x1bdc095877c9773)) (q (w 0x74c5278bd098cb 0x330e3668c7b9a46 0x1ba45ad8a850d52 0x2a1636b86ef0dd6) (w 0xdfa665c4bb1295 0x30bc14985d50b72 0x4dc11d81a1182a 0x1aec3e1877b0b73))) (q (q (w 0x108c0b94c158f96 0x1aa442080dd00ea 0x1bac26d82751a4e 0x1b84253813718f6) (w 0x235437786d70b26 0x5ce064850f0b1a 0x31a416d8d1d061d 0x5cc68086cd096e)) (q (w 0x32436b86ef0dd6 0x235466541738a1e 0x338c69a4c7b8b1a 0x4742328cec99cf) (w 0x15ec11084610082 0x9d44208ce7165e 0x14442c688d50192 0x31ec26d859311da)))))) (q (q (q (q (q (w 0x3172681c50f02e6 0x342e1c2838104d6 0x31ec6818d0f83b2 0x2a3c659417382e6) (w 0x324583850f18f7 0x1f445ad877a960f 0x22fc3e586bb1967 0x34ac27f8b07117f)) (q (w 0xb141b64b0782e6 0x2c1c0ec83850702 0x144c5428ccb0ae6 0x2c1e06481730a1e) (w 0x15ec5008c7b117d 0x9d427f884119ce 0x5cc2878513150a 0x332c6878b070192))) (q (q (w 0x143c0648513150a 0x32cc3e6417382e6 0x1bb2420c7cb0d76 0x2fcc13e48bf8afa) (w 0x1a1433d888b115e 0x2a161508a931403 0x163428b8b5f12f5 0x8141188906960f)) (q (w 0x2d7e57e8b2e920f 0x9d4583858d19ce 0x31a46614b0782e6 0x1bbc690897b05b6) (w 0x25ea63dc4db0dae 0xb1425d836d05fe 0x7641c283810596 0x32413a8b0718f6)))) (q (q (q (w 0x3ec23b44bb82e6 0x32ce01b8222960f 0x340e23d8cc38626 0xdf2687ca8f04f5) (w 0xdf610382050596 0x2d764bd8b5d165d 0x1ba435485b9169d 0x31ec06484bb0dae)) (q (w 0x22fc0b980c904ea 0x16e60b980c90dce 0x1ff43fb8b5b0d85 0x21025adc7f90f06) (w 0x2d6c18980fb0b02 0xe145adc2cd0456 0x332a63dcccb039e 0x73c68ec3850596))) (q (q (w 0x349e17380929a43 0x31ea69ac27512f6 0x16e425d81731a42 0x1ff4634870498f7) (w 0x2c645834d218f06 0x210269cc97b160f 0x12ec69c858112a6 0xb6c69082e70b72)) (q (w 0x5cc63d827512f6 0xdb45ad837e9083 0x21044a9c207040a 0x31ec2dc81730976) (w 0xe141358d349083 0x7641be81d90702 0x16e40b98c7b1082 0x25ec1818b5c9083))))) (q (q (q (q (w 0x12ec0b9827512a6 0x12ee63d88410b72 0x12ec0ec837d1825 0x9d42dc884118f6) (w 0x108c489417382e6 0x1ca4356868506fb 0xa4c55b82cb1502 0x252c1c28333166a)) (q (w 0x1b3c0e7823b18b6 0x1634393872d0192 0x32220e7c1730e2a 0x1c9c2c7871f1806) (w 0x1bc425b83410b1a 0x1634393823b039e 0x73e0b987150e5a 0x73c3958a1f1785))) (q (q (w 0x12ee0b980c90d9e 0x12ec39281cf1605 0x73e4bb817382e6 0x17f225dc58502e5) (w 0x1d459785b9841a 0x1aa467184bb0846 0x9d41bf875d0526 0x252c0e786eb0d9e)) (q (w 0x73e064817306c2 0x78c162857717a1 0x5cc26d838106fe 0x15f437388d5039e) (w 0x1d7625d80c90dda 0x1d741af835b17a1 0x5cc2be86e711aa 0x1d7606484bb0dda)))) (q (q (q (w 0x33023b6c2a10ed9 0x1f72420c35b0596 0x1196232857f0952 0x119460a81d9131d) (w 0x161c2c48a1f1622 0x15fc463880488cb 0x255c40e8700918f 0x1d7425d846492a7)) (q (w 0x9d449b8173039e 0x2102232c4bb02e6 0x336c1c0838506be 0x5cc232818f032e) (w 0x287c58541cf839e 0x73e0e781730eba 0x5cc0e784bb126d 0x15fc692417384ea))) (q (q (w 0x1bb41a8837f0462 0x3240b985910a1e 0x14cc50c89b0839f 0x1654374850f0dd6) (w 0x73c36684b702e6 0x22fa0e7c0c90dde 0x3240e786e70b22 0xa4c28341cf82e6)) (q (w 0x33ac25b8bbf0dea 0x2c4446387d10f9a 0x143c50f8173152e 0xd460b981cf0b22) (w 0x238a232c59102e5 0x81c57e831301f6 0x5cc13a8a991a76 0x73e1a881cf08ca))))))) (q (q (q (q (q (q (w 0xd460c78b3f1a01 0xd341a782311981 0xd4454b8381070a 0x5cc0e7818f032e) (w 0xd46425827a839f 0x73e0e7858b02e5 0x1c742be8a1f0e49 0x1b3c2c8872b1602)) (q (w 0x3260e781730192 0xd74166809312f5 0x6f45be8381070a 0x16043e5417384ea) (w 0x1e448241cf8fee 0x249c6508b4888cb 0x41c23b44bb839e 0x19942df84bb0ebb))) (q (q (w 0x155c476840d09c2 0xccc138858f0ada 0x136c04982c706fe 0x2a1c17382db17fe) (w 0x143c13a858d02e6 0x81448444bb8192 0x5cc54382e70976 0x5ce06482750a1e)) (q (w 0x25ec47181071a51 0x5cc06482750a2e 0x8c41c241738a1e 0x5cc420c9c70977) (w 0x212e06481bd04ea 0x1ffc36282a10aa5 0x2a044898a78917f 0x12143e648c78476)))) (q (q (q (w 0x108c45f49058dd6 0x1c2245fc7ff0d8a 0x1f6a484c6ab0846 0x295c1a089279222) (w 0x1acc2118786926f 0x1c22484c909126e 0x231c49b86ab0542 0x32043c348c78b7e)) (q (w 0x16fc48488c70d66 0xa842118552918f 0x22fc46386cb100e 0x197c32e88e90d3a) (w 0x136c476895d0cca 0x242659387ca917f 0x1974474869d118e 0x2cf427086650cbe))) (q (q (w 0x34ac47688bf1a12 0x5cc2c684db0b1e 0x1bfa45fc84b17fe 0x1dea463c7050b02) (w 0x2a1a49bc6d7090a 0x257606482750ace 0x1bfa4d8c5331415 0x257252bc6cd090a)) (q (w 0xdfa45fc8bf1096 0x2d7c5438ce305fe 0x1aac3b6870892bb 0x12dc1a089ee94f3) (w 0x1b2c3b6880693df 0x1acc3b68786950f 0x27be53c8a8713de 0x108c35484850d75))))) (q (q (q (q (w 0x1684351886109c2 0x241452b84b70682 0x116c23a89371a12 0x339c597857b0a16) (w 0x212c5ff827513de 0x212c4ae88bf02e6 0x32413a8173117e 0x4ec0178be882e7)) (q (w 0x22ac351c1870316 0x2fa2425cb65020e 0x1a8e4cf86a30206 0xe145be82cb0415) (w 0x71c691891f0d46 0xe141628c5c917f 0x22fc4aec1c70702 0x6224f7c0c902e6))) (q (q (w 0x2a0a52bc081029a 0x2a5e5f48a798442 0xfda55bc1031385 0x247c333884b0afe) (w 0x5cc0e38b65156e 0x62a425c9ef0192 0x25724f7cae7020e 0x5ce0b980c91096)) (q (w 0x21f4665822b0709 0xc4c1738381070a 0x212e0e180f3061e 0xe6c46a80411111) (w 0x2fa4506822d0602 0x15448a830f005e 0x70c07981870316 0x163c0aa43019096)))) (q (q (q (w 0x199a425c99f117e 0x15448a8b230afe 0x2b1442581870316 0x61c0c580550602) (w 0x9d40b981c301e6 0x15404741738192 0x29c1e780428603 0xd74461484b8142)) (q (w 0x22fe09d818690fb 0x41c0c383010315 0x230e2878a988603 0x3f4333857f14fd) (w 0x26e012809a92bb 0x2f3a487c275121d 0xb2c1684a9981ea 0xfde1fb832685a3))) (q (q (w 0x2ce2581c0131715 0x6e462a4b3588c6 0x247e0dd891e9673 0x14e24bac51712e9) (w 0x13f429d453989fa 0x2cfe0e68c4a8a77 0x2c0a087c199021d 0xb2464f4b03802e)) (q (w 0x2df60cb8cd896b7 0x5ca5c5c41b080d 0x25725e7c2751186 0x31043e6495d8206) (w 0x40c07e81f297ff 0x5cc2c888e29827 0x315629986c4982b 0x23a45ff876d0a9e)))))) (q (q (q (q (q (w 0x2a1e26f8a870cbe 0x153c5ffc42318a9 0x2ffc2ce4c558aa6 0x19f4430869d09c2) (w 0x34244828c550d06 0x70c0e3818f150e 0x23b45e785950b22 0x3240de81730b2e)) (q (w 0xd340084a8789b6 0x2a1c14986f506fe 0x164460a851312ba 0x137a4aec0c902e6) (w 0x241244fc071113e 0x1bd4149889f0a0e 0x6341898bbf041a 0x2f3c0e1818f12ba))) (q (q (w 0x6f40b9859711da 0x227e60a84db0192 0x227c0be832d061d 0x21020bec1730192) (w 0x21060be8bcf04ea 0x82c44fc011152d 0xe141a682311a76 0x210467b8381122a)) (q (w 0x2f3c0b980c904ea 0x5f60b9859102fa 0x41c0bf8adf1669 0x2576285847a9083) (w 0xc3c18982e315fa 0x2f3c0b980c9020e 0x5ce0b9859102fa 0x5ca0bec26917b5)))) (q (q (q (w 0x1cbc3594a878b16 0x6cc36b4bcf8f0e 0x169c1bf4bff8d66 0x81c597822b0b4f) (w 0x82c49d889e982b 0x101c28f8278913f 0x196c44588af00f2 0x2f3c26b84230cca)) (q (w 0x9e63c287870d66 0x8ec612857f0f95 0x1994445827704fa 0x71c13c8b3d09c6) (w 0xa4c597820d12ee 0x2d7444f835f06fe 0x32413a8a87182a 0x15fc35d427982e6))) (q (q (w 0x19ec2a984230d92 0x242411d82771046 0xa4c13c8937120a 0x83444f835f06fe) (w 0x71c26d8b2f16ba 0x2a1c60a89770386 0x9e613a80c902e6 0xd6c26bcce306fd)) (q (w 0x24242c382789213 0x25dc0648275038e 0x227c5ae427982e6 0xd6c1af8b2f0456) (w 0x9e21adc381070a 0x9d4543835b031e 0x5cc2c281730192 0x3c0628aea84f3))))) (q (q (q (q (w 0xc3c4dc847686b7 0x8b4004835a913f 0xc3c2318b030b16 0x71c4bb8909020e) (w 0x9e40b982750b0a 0x245452841738192 0x41c0c3818b00aa 0x32413c817306b7)) (q (w 0x5ce29987e48193 0x1c7213cc5870fc9 0xa8436249379602 0x2a5a49dc23b19be) (w 0x23544e349b9922a 0x2a1e096870c94a3 0x2bae3be84af0ded 0x2962580c1990d55))) (q (q (w 0x1f7438580750326 0x1b3a5e7c72b0d92 0x644384495992b2 0xd345534c158e52) (w 0x6445804c55869e 0x8c45f54b0192b2 0x1f5a63dc26b069a 0x107454843af875e)) (q (w 0x320620e88309523 0x1f5a308c12d0c21 0x2bda644c705025a 0x25464fc21d11a2) (w 0x332e2b5830c9983 0x1baa4d0c2bf1341 0x19dc22a4c15982a 0x26f61d489bc99b3)))) (q (q (q (w 0x1ca454e86510d8d 0x336e0c781cb03be 0xdfa3e3c2070f8d 0x32021aec35d0566) (w 0x2d142ea4c818542 0x31de1a08c76968b 0x1bc438f84af0c21 0x1c2a308c7150e4e)) (q (w 0x2bd2671c6ed0322 0x1ca247cc8ab11f2 0xc10946118c22 0x7b42e486010bd6) (w 0x13ec27e8b148007 0x97c17b82250006 0x20fc47b832504fe 0x21d448685f90476))) (q (q (w 0xe09b85d50bb2 0x1ab20f6c74b12f5 0x2c044ac86f1034a 0x25844388a26844b) (w 0x1c7a12fc12d0952 0x336a17bcc0317c6 0x255c38244fb83ae 0xc64945c98e4a)) (q (w 0xe0a3a5c07f0007 0x324c390438386be 0x2c061758bba92b3 0x2bdc17582e31559) (w 0x2cb258ac21d061a 0x20c6234cdb842a 0x228608088a0988f 0x33ae67d8cfd0e2d)))))))))) (q (q (q (q (q (w 0x9fa680c1b30d69 0xc3a641c2771906 0x6ec3b74d2185da 0x226e0e0889a9a4b) (w 0x19e24afc08712bd 0x3ec6474d29923e 0x52c0a186f0991f 0x51c09e86809a6b)) (q (w 0x34ee68086d89a73 0x45e06881cd022d 0x325c0b583630029 0x34401e803f099e) (w 0x33266648716992f 0x228e0a48a7f1145 0x1bc2666cccd0f25 0x332666481af0346))) (q (q (w 0x1c926a0c8490779 0x1e4a6a1c7990346 0x18da6a2c79b0d26 0x211a6a3c7370346) (w 0x23ac2ec4d498112 0x3536230816e9a97 0x2cc622a83a31661 0x11da51ec0831479)) (q (w 0xaf466d4b319662 0x353e4c0847699b7 0x354615e82150515 0x228e231814d1145) (w 0x354e0db81b50d51 0x32ec37c81ad0d69 0x183c4d283229977 0x8ec4268a6a9aab)))) (q (q (q (w 0xc345788988909b 0x22340084d5783ae 0x350423d488d9706 0xe541c884749707) (w 0x10de1e684369a83 0x153a06dc0db0621 0x16c24f4311853e 0x27bc1804d599202)) (q (w 0x3c05f83e08603 0xf8620e8a28817f 0x1aa26adc0791901 0x4144e14d5d8356) (w 0x69c0d886aa9387 0x358607f84509abf 0x1baa6aecd5d0d99 0x30ca6b1c6c70362))) (q (q (w 0xabc2d54d658476 0x261e15789869acf 0x35a60a3814b0cf1 0x11d2529c10514a5) (w 0xd246b34d6b878e 0x35be3dc83a69adb 0x24a205ec0bd01b1 0x15b41874d718296)) (q (w 0x225c04a4d7388ee 0x35766af8d5c9aeb 0x1b2c3ef8d371931 0x289c3ef4c999006) (w 0x2a1c3ef4d5f9006 0x35ce0838d72950f 0x61a493c9270fb1 0x8ec4344d77820e))))) (q (q (q (w 0x1254493486987ae 0x1a7445a8d5f1af3 0xc4016847a9af7 0x35fe64987d89afb) (w 0x1e4c3cd89a30f41 0x1ca26c0c79d0df2 0x1c7c39386f11346 0x1a7446285a09347)) (q (w 0x268c5f28d838baa 0x8d40a884d89b0b 0x195434d8d7882a3 0x544192860f0c12) (w 0x1d0a0a8c43908b2 0x42431b86890d2a 0x300418a44d981ba 0x136423b8b230ada))) (q (q (w 0x13663b3858d08c6 0x2bc426ec50f09b9 0x54423b4c018b0a 0x1c46c1895301ba) (w 0x161425088c51b0a 0x16344d18be30b22 0x34ac2b38d5682a3 0x16342c281511b02)) (q (w 0x546250818f09b2 0x11ec04a856d1599 0x20bc06e8d0d08ee 0x357c1eb8657129a) (w 0x1cb440187df150e 0x13640038c0102a2 0x2bc46b9858d0942 0xa8c18f0b0a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312459644815663473041492838440974),(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(14,91284746525813397331984424),(15,100957333674372041076719688),(20,109962371203209),(23,1171591),(29,82209907429036953385967623),(57,98966248267922),(72,95668115996815),(73,98968060395688),(74,1425454),(77,114910240563337),(89,6368958896100940945220405467365416),(90,34458075581661781965504552),(91,127242468005662085500534803),(92,995401631259631752),(94,954879131560116373),(95,70730278001252019729522835),(100,12952805423),(101,64383048328715367900954771),(105,123616834470152191827386402),(109,954854390937862293),(135,1072082975572320985181528924174),(139,5792966772361025167496),(144,806232304699777160),(146,123615100178952994481725446),(147,37783101309056312685330464),(168,4929182673506229616647869253779515),(169,1414228693312036890),(175,212523165492200682788326650029407069528578917757329434),(176,106397794988025603334340622),(178,1040437629479690415),(185,8634085101539662078048),(189,1418650926796947470),(190,130304208887976),(212,8855139800492855271457),(231,128658297241706),(238,15101075609),(246,126455784022190),(248,873790146729820294),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(254,14905419600110310195234),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(261,107214464712872),(264,1324083581899038726),(265,1324114368224616454),(271,1040455770549117063),(273,1035923583082487942),(274,711654513233231905),(278,1089973376486105234),(286,10994736874783114616842),(287,10994736881380184383498),(293,1058448728514674830),(296,1053944579064430763),(297,1053944578930204810),(298,1053944579064422538),(303,34156102444244243623182365),(304,15938423776683032313870),(311,41875144472763757057525538908229812372),(316,139103254167648),(344,2271877479334687806636249575604240),(360,869293696008462448),(362,1080969475564880016),(363,1058442130840871051),(368,1378164161628233746),(376,16242262243),(379,981871590654828571),(381,4612122915974116933661),(384,7932883666001871388806),(392,1657386792527601711),(403,117660630597718),(407,842269348727054478),(419,123617277192009961460531234),(424,14508844018487257410519054),(425,139101174456496),(429,14429716639),(430,106114617548957),(436,1135012671898730652),(437,118208708296839),(446,111225787599529899735777297),(449,1139516820207960209),(460,14794739153262386675778),(471,1035947767103152199),(474,12027736550504451858438),(476,9298249016216269783240),(477,1040455773099180175),(478,126457260597382),(482,15348087430078920179720),(492,7017998479299053705291418459914246),(493,12175328519691929477130),(495,119860459298954),(496,37783101309038718284464145),(497,128657491845258),(504,648596970684858415),(507,963872585375948886),(511,1085489020191482032),(528,1657386792527863881),(533,1711436583984914461),(535,1085484072456175761),(539,131955422757008),(542,4612100385331260882976),(546,12470512451469814947858),(552,133605092409491),(553,1089990970954121427),(554,1089990970819895442),(555,1589888876028755982),(559,465519862336850895076083253388),(562,32340979549720044529565713),(584,15503401095),(590,133055739748507),(604,1013431426891710658),(605,12953395360),(608,995415927595483293),(609,1657393389933256801),(615,1139532215182966941),(616,2744641),(618,1135030266232520860),(619,8855306453474908422288),(622,1094507215032221890),(629,1085491220019667089),(633,194621209362531),(634,8966176092743229816966),(635,16242229475),(636,12483715218),(637,86447051553017398090276976),(643,508960090381221920),(668,277331515939597768003812868140),(669,307042076882487431396084695084),(670,7383693401798483610300883088785451),(676,1135039063399211180),(705,213862662848598),(722,123709689168028),(723,16980123824),(724,14351864145614343323654),(725,37783101309053563100954672),(726,14499438098204019736582),(727,14647012050793696149510),(728,14315123789751604543522),(729,14942159955973048975366),(730,15089733908562725388294),(731,15089887040847405711394),(732,6161721471360569827342),(733,3023169),(734,1292559484488826894),(735,3547451),(736,116012168577218),(737,3318029),(738,3481873),(739,126456723038272),(740,708171221535739103332985470998),(741,3186967),(742,14462634676551925514246),(743,3449113),(744,3416349),(745,3023135),(749,963869287847886934),(750,1950141653927059470),(751,14647165183078376472610),(752,14499591248083033849922),(753,219909976801366),(754,215511930290262),(755,788217906391629963),(756,3186983),(759,3350823),(760,11031603344631304355874),(762,19647258394225192691040270),(764,3481903),(766,4169324475019981799438),(767,132502829457542),(768,34458075442046894512341010),(769,3219763),(772,3383611),(773,13355929156955450859567),(774,1080950778497736734),(776,4868357726708106529163214493966366),(777,3350845),(778,80273610948675),(783,3547457),(784,3187015),(785,1292566082363932698),(786,222109000056918),(787,14647165200672710262850),(788,224308023312470),(789,14942313105852063088706),(790,15052993570294320398402),(791,3219811),(792,3285319),(793,3219787),(794,55497419007053436558229601451265015874),(795,711649014735487006),(797,3023183),(799,3481935),(800,3514703),(803,3449175),(805,247614909629780805311978291224),(807,12765709898993713274909),(808,1288047087694594065),(810,3514715),(812,1035908187906162790),(816,508966138031079456),(817,1558330689396105298),(819,1089951383434608754),(820,3383655),(821,2974017),(822,32644945066125572801159182),(823,3481963),(827,1080987619922960528),(828,1080944184179867760),(831,103915594293390),(832,702641815480746012),(835,3416435),(836,1053922586415644778),(837,26296350451642499535708185),(838,4612203982417885093917),(839,173181470867516),(840,11745280135),(841,1558304301049856026),(842,32342160285460896812359702),(843,139101912760514),(844,34156139261156903793066016),(846,3416445),(847,761196308224721041),(849,8965991406122153779338),(851,183631797157902),(855,2951812335760220307470),(873,684627416971264024),(889,2730433392477196206094),(890,106115422879917),(904,237499880882190),(905,16617053857906804223007045228454756369),(919,34156139337730741036646417),(921,837749804301860922),(923,864771402066083904),(924,1292583126337929242),(925,4612172457219889520669),(926,15237420464888927748127),(927,14315123807345938333762),(929,981864992377716826),(931,1008886590141939808),(933,282282671486287045049010356255),(935,37783101187441528345591840),(937,12765709907790410276893),(939,34458075464564892649193490),(941,1135006073687965820),(942,14430126239),(945,15975290227836303171606),(947,16309215379),(948,508966138031046688),(949,194071386259504),(950,4169401058203879604241),(951,87971601793171),(953,27808651491857247890653210),(995,133053390643369),(1029,133605361377478),(1030,8264925050529462878257),(1031,13429788191944845393964),(1032,864786795631353905),(1033,1504264404458881094),(1034,3383583),(1035,2629919),(1036,10551929440923711381518),(1037,1292568831210160160),(1038,10551947470165694996502),(1039,1292568830941724704),(1040,8264979067335235330075),(1041,3383599),(1042,12986944725439260139551),(1043,8486484160886587252763),(1044,130881457375745642445660174),(1045,34155733468806181718056982),(1046,123709823328401),(1047,3547423),(1048,309519165923712734181814820878),(1049,11806425149669892284448),(1050,8855419025868775497821),(1051,14206428078128464511811598),(1052,8855139778499468304443),(1053,1458199),(1054,10551947470165694996494),(1055,11142315338119512449038),(1056,7932942216645452226715),(1057,1008911880251637793),(1058,1013406134097330321),(1059,118208171557006),(1060,118211527385238),(1061,435805674616520401644369838214),(1062,2170378777931900061016850704842769),(1063,309514328670813196232205615135),(1064,105560633294912),(1065,19647258394216945615552526),(1066,3121505),(1067,1013428124329910414),(1068,12323393430614170148938),(1069,87971601793177),(1070,963850593868234838),(1071,76168193357941247314985006),(1072,3514721),(1073,2892097),(1074,1445708812874547232),(1075,132506252288160),(1076,32342123342433154566053902),(1077,1292586425543950368),(1078,3121473),(1079,3383643),(1080,2892123),(1081,34156102300112013117218848),(1082,3416379),(1083,2580767),(1084,3121499),(1085,1134987379708313724),(1086,1085473624679514269),(1087,539769061058762446553242501160),(1088,1139534415615557826),(1089,29319845722916825407553568),(1090,19647258394225192422604814),(1091,10403102867),(1092,869282149525782664),(1093,3547439),(1094,7121253956603356496011),(1095,127005539819670),(1096,3514655),(1097,15101296673),(1098,30225248653401504820248600),(1099,127005338452110),(1100,720663362091032723),(1101,842260551761551505),(1102,2892079),(1103,1089989319807369366),(1104,14698602643),(1105,986406526565703814),(1106,842260551895662682),(1107,788217356300238987),(1108,842269348257251467),(1109,14430003350),(1110,132504104698031),(1111,3383631),(1112,436899746356125713),(1113,3579064711052024610830),(1114,3416411),(1115,139104395993282),(1116,138546787516518),(1117,2744607),(1118,2951794321361710825489),(1119,720663362091008139),(1120,1581216),(1121,132504104689838),(1122,1134992872366907451),(1123,126458199769116),(1124,12685058214),(1125,8486340029205837258813),(1126,8929061886975671803965),(1127,15503376519),(1128,15503745190),(1129,19647110820264355939139598),(1130,133056410632361),(1131,8265123215508995563547),(1132,842269899086766219),(1133,14508844000472858901004302),(1134,118211795402899),(1135,1080959577744744497),(1136,106114617516174),(1137,16242229462),(1138,8486340030308973068315),(1139,873801143859667103),(1140,3481969),(1141,233653804859440),(1142,1135030266030686301),(1143,3383659),(1144,8855301943827295961232),(1145,94905289007684416478355482),(1146,3023211),(1147,94904624852840169098043423),(1148,8302003221998886633617),(1149,16616688737389691836617105506075492358),(1150,11142315338119445266446),(1151,14429929495),(1152,8633913992245169733770),(1153,4169401058206094327840),(1154,8855401009271242760281),(1155,9298028310144358883484),(1156,9335133471322622247056),(1157,9298244486775166017692),(1158,3416427),(1159,1080969473349263407),(1160,14020088508102268911676),(1161,13577366650333239574576),(1162,10738720915),(1163,7084252354570109820987),(1164,8855301946026721869968),(1165,8043730777923791315082),(1166,1085491219483205826),(1167,87421711687819),(1168,133603213492374),(1169,15101173920),(1170,1950091627960090650),(1171,940906974040123966614305194044),(1172,1013397337668722827),(1173,13577312604388260847663),(1174,133605361377430),(1175,783707158931955850),(1176,1013412731167121555),(1177,87971601784974),(1178,869290945081884715),(1179,133055269552158),(1180,10551929440923711389721),(1181,594281947880267333963476230187),(1182,32342160285446053338234894),(1183,18136064199188913963876366),(1184,563012083076530224),(1185,131956496572573),(1186,1135037413930541228),(1187,13356005721448725102666),(1188,202317723607088),(1189,106115489833113),(1190,27808651491856696322809878),(1191,12765628834750780399645),(1192,118211795427475),(1194,29319698112917294823981070),(1195,10551803340134145040406),(1196,708169408146739459364267352096),(1197,12765709902292852490266),(1198,127008022782102),(1199,788217356233130129),(1200,1585329197751697440),(1201,5866771764703841624203),(1202,3579064711052293357600),(1203,29319698112917294823981078),(1204,202317723697249),(1205,1035925232752582790),(1206,157787502682160),(1207,1630361895557636173),(1208,1035946125889700034),(1209,133605361377415),(1210,132504104616113),(1211,16980517057),(1212,1630343),(1213,126455783997608),(1214,1562802403186180128),(1215,12765561280206010277917),(1216,1728659),(1217,563012083076792400),(1218,1855536378965262368),(1219,1657386792527601681),(1220,131956832010407),(1221,12765561280205473407007),(1222,2951812335760220307473),(1223,9335016373882610393174),(1224,720663361956790411),(1225,981886983818403975),(1226,4169297444625050714129),(1227,1932106369059225632),(1228,4169297444074959347729),(1229,15101083808),(1230,11946680467),(1231,16308756627),(1232,869290946088542269),(1234,1228851),(1235,106113609998385),(1236,7711302026096502341664),(1237,563013181447299101),(1238,157788307947580),(1239,116561655906381),(1240,309519165923789306921090285597),(1241,7342218522535402225678),(1242,19647258430245742634549270),(1243,508966136890081350),(1244,1040438177289199754),(1245,118211594018951),(1246,14428987415),(1247,7158129430352400441490),(1248,27505460743210812423012383),(1249,968361891486376071),(1250,102815478497427),(1251,8855306445777454497936),(1252,1360122824748253201),(1253,229256563884092),(1254,1657393389933256784),(1255,14429634643),(1256,309514329630138468605683433504),(1257,1711436583984922653),(1258,176479200215088),(1259,4169324484366434697248),(1260,157788308078652),(1261,118211594150041),(1262,12766115223510536765511),(1263,1089990971021230278),(1264,118210050703507),(1265,132506990485680),(1266,14430027929),(1267,183624683593798),(1268,122407429021691294629068866),(1269,132504104444049),(1270,100957481266341228285886534),(1271,968361891486384273),(1272,968390478587437192),(1273,106390084321065885076029457),(1274,15503908999),(1275,29319845686869884500394006),(1276,1089990971021205705),(1277,1089998118048161993),(1278,14429085719),(1279,16308986022),(1280,13614161041142954975246),(1281,2150183021712667094620374800023562),(1282,127008022716551),(1283,4169450593403546238990),(1284,1589839395187032124),(1285,37782916796570231252451357),(1286,73148498426724169733521551),(1287,1914098568693375056),(1288,127008023060630),(1289,12323393402579375538256),(1290,8892285521011236274349),(1291,12987070831177098764368),(1292,194072191795292),(1293,11806479192865622130720),(1294,15503909014),(1295,15503909017),(1296,14508844000472858901004305),(1297,11806479192865622065184),(1298,138554707181757),(1299,1558304301117038618),(1300,309519165923712737481087778833),(1301,123615100291544634567647238),(1302,1711436584052072501),(1303,117269494144196338226946082),(1304,96768164479022),(1305,122407096840658888262115334),(1306,1013431425616593053),(1307,1013424278791012509),(1308,11806208973589042167833),(1309,122105197422654854925770786),(1310,1085463728873414795),(1311,37782510941170765541007377),(1312,1085463729074946190),(1313,15200554014284406333471),(1314,1085463728604979342),(1315,1013397337870123150),(1316,1013412731167154318),(1317,1630361895557619754),(1318,106114214789265),(1319,106115020095645),(1320,599235523086565989849813483664),(1321,118208238706823),(1322,106114684543121),(1323,986376289995858059),(1324,10551947455322220896270),(1325,1360169554059583502),(1326,1657454962584191024),(1327,1008921229120831632),(1328,19647258443765338347929626),(1329,873796744135131270),(1330,8633913992245169840270),(1331,15503581334),(1332,480375143361745342276480090246),(1333,11806208973588706598929),(1334,968376734960574611),(1335,48060409819999336426815512),(1336,73148498426724169733521542),(1337,8855274904080005603375),(1338,132504104689837),(1339,14430052502),(1340,1040438177221918855),(1341,127008760782983),(1342,96718677547955175890878481),(1343,87421308977238),(1344,15975150616248928559146),(1345,106663769268362),(1346,4169428075403597193230),(1347,9298140883638609731611),(1348,71333560143779537324466315),(1349,126458200064064),(1350,131956832125040),(1351,86871082655759),(1352,12322934004626560786446),(1353,202317723205649),(1354,1008885488952279121),(1355,1040438177221984394),(1356,968361341193633816),(1357,126458199785502),(1358,8855274911783164182555),(1359,1504264404458881038),(1360,123159664451680),(1361,864777994169081871),(1362,8929021365024385925136),(1363,1089970077414260850),(1364,8486371567602402451558),(1365,73147133340642768407642226),(1366,58640023505268317957251218),(1367,837768498281513018),(1368,788217906391597191),(1369,788217906391621767),(1370,810744701695393960),(1371,87971601719431),(1372,37783101309053013345042446),(1373,864790096045736000),(1374,7084337941660231131200),(1375,7158151948349799022735),(1376,7084391984856363483200),(1377,1040455773099180166),(1378,87421443252359),(1379,6862977020473640075402),(1380,52594139911488624389079174),(1381,9298172442926029996188),(1383,1585329197751664672),(1384,123159598211216),(1385,623994928445985477490598428826),(1386,1589823999741927438),(1387,1504261105521393734),(1388,1504261105521393678),(1389,968361891486474387),(1390,8633913992795529773222),(1391,118208708395143),(1392,968370137823658119),(1393,968361340858089606),(1394,118209446797447),(1395,968361340858146959),(1396,968383331963191431),(1397,8043618171438351753274),(1398,9298172442926768193692),(1399,106115422920864),(1400,1135028616763613340),(1401,8633787863964255625246),(1402,1013426478418247825),(1403,127006613569711),(1404,8892141388779454971934),(1405,1062978720112394410),(1406,9298249016216269521063),(1407,7416311777694326096017),(1408,14429937811),(1409,13087531094),(1410,1085491220020101314),(1411,118209983701145),(1412,126454441336862),(1413,139102583504926),(1414,981871587366625310),(1415,9298172444576438288540),(1416,133055269535772),(1417,73148498570861901959028936),(1418,1040438179504021679),(1419,9298140884736309698590),(1420,14161494195),(1421,131955691233424),(1422,1080987620392738960),(1423,1135035757280059467),(1424,1482918),(1425,675620217716523094),(1426,126458267320514),(1427,8634085116382599127127),(1428,8929233021562488823895),(1429,139101174358189),(1430,96768768655499),(1431,133053390684326),(1432,73148498570861897797746822),(1433,8486470663288422318214),(1434,968376734893326470),(1435,32340979549720044529565727),(1436,716158662683549838),(1437,14430126281),(1438,131951059804241),(1439,1013416579323601041),(1440,226506979418160),(1441,1288055334098952214),(1442,1292601818706567197),(1443,1085496714558021774),(1444,126456320155706),(1445,126458200014906),(1446,18112759891526742782501747786997104674),(1447,133600864059416),(1448,139101174407344),(1449,1134986279256858705),(1450,133601266712606),(1451,119860794843274),(1452,12685058198),(1453,1085484071449370769),(1454,8929260061856380600488),(1455,9298249016216269570228),(1456,138552693711027),(1457,1012654900665982928595003260938),(1458,87971601817747),(1459,133601804148883),(1460,73449327879534231757643840),(1461,13356005721448725102634),(1462,58336869654602083321651334),(1463,7084252339176946802713),(1464,7158129430351393734795),(1465,16242204843),(1466,1008923971188162631),(1467,7121168378859754864656),(1468,720663362090942603),(1469,788217906391654539),(1470,3579078221848289452046),(1471,873794545648812170),(1472,128658095644851),(1473,1035946125822181510),(1474,10671579283),(1475,15705333939),(1476,9298140900131283918875),(1477,1504255606821888014),(1478,133055941099616),(1479,8929278100996183343238),(1480,9298023757610624966720),(1481,190773656780860),(1482,4612095891077817688093),(1483,7121294495597609738407),(1484,14429864089),(1485,13577366650333239312401),(1486,124806650757288),(1487,102816351092904),(1488,810742502202335366),(1489,106115422871725),(1490,138554707173556),(1491,1089950282312196177),(1492,9298249016216269856968),(1493,842272647530389658),(1494,869297544433639569),(1495,16242204859),(1496,96218677100679),(1497,842272647530389643),(1498,103366643761299),(1499,968360791436935192),(1500,1288112509710237727),(1501,14429864083),(1502,15503605935),(1503,127006143774870),(1504,183632468164622),(1505,117658348314654),(1506,133601266843678),(1507,127008022847647),(1508,1040455773099253919),(1509,138553297690803),(1510,8633760842366491402264),(1511,708174850526816272957429399599),(1512,810742502202212376),(1513,842269349196734606),(1514,1053941280395296874),(1515,233653804597265),(1516,37221913377809566842738719110772023313),(1517,98967590625448),(1518,1089997563459879046),(1519,10551929449170115747865),(1520,126458467868762),(1521,981870484633411611),(1522,86446239585456102966550542),(1523,126456320385082),(1524,106662426919046),(1525,12081004712),(1526,96218610016398),(1527,212945635287595744712930181126),(1528,1008926170479853643),(1529,1504258905759604750),(1530,128658296430698),(1531,133056612319338),(1532,1139534414206222496),(1533,16242229335),(1534,1008905284121591904),(1535,6862873421734660751393),(1537,711654509138894875),(1538,7896044219949998620695),(1539,1008885483583037465),(1540,225322920576877649162462814222),(1541,810742502202146832),(1542,240186966941090545589257764878),(1543,139101174407328),(1544,8929260063506050695336),(1545,873792346625597578),(1546,8855148809893817745441),(1547,133605361377481),(1548,34155733486820580227538966),(1549,1504242962169978911),(1550,1008893184392421391),(1551,11806425149670160719904),(1552,1008889338719428704),(1553,1771099121151472033814),(1554,1089950282311655439),(1555,100953940049925980071526414),(1556,8486213926217247629345),(1557,123709018071193),(1558,6936696433977169379421),(1559,86441553675605619815735313),(1560,133053390676114),(1561,2398346971401226027025),(1562,529886699713699103678827380822),(1563,64683988425928083304095761),(1564,309519165923789298674753200160),(1565,123315045737123898500644930),(1566,1914098568693375073),(1567,102266662338675),(1568,133057014005847),(1569,1288112508703596570),(1570,788217906391629969),(1571,1058442681200550027),(1572,117570471193471488694116358),(1573,1013416579524960401),(1574,963817603619627039),(1575,1080969470195408960),(1576,202317723344913),(1577,1094507215703384258),(1578,8929093430319905046642),(1579,69293027771475730904177011535785713690),(1580,7896075762190894997590),(1581,106115020071065),(1582,1135011022429847708),(1583,864770297587687439),(1584,45639163565476566330982414),(1585,1013426477411336337),(1586,8043618171433854951451),(1587,126458870521952),(1588,4612122900030191558685),(1589,309514329630138465305336471574),(1590,9298249016216269512871),(1591,1085473625216540847),(1592,34154552751076428336021521),(1593,1445717609303212064),(1594,12765583798204147130397),(1595,11585118260681968443421),(1596,29319845686869884500394001),(1597,106115557187761),(1598,34156139337732941200875552),(1599,1711436584387829820),(1600,37783101309035418944151566),(1601,91280983642259673844105254),(1602,309504656636945369757439410190),(1603,1292559484488859662),(1604,8486484144393913065499),(1605,12987070839973862924320),(1606,87421711761561),(1607,689133765377704022),(1608,9298140877039728304144),(1609,10551947470166701637663),(1610,12765628834750780629023),(1611,5131929998821941100668092343787657),(1612,5111746641951926511182591520276527),(1613,282281160255203046215408746562),(1614,309514329630048393312789061646),(1615,15503589551),(1616,11585037196439035723823),(1617,9298239962829606625341),(1618,8855419025868774957083),(1619,63170986269825297746886688),(1620,37782879876034095910985742),(1621,29319845736439718850330655),(1622,30225248648897905192878104),(1623,8892366577557721956520),(1624,1035934029785219246),(1625,1035937327380496551),(1626,37782510941182860168790047),(1627,166029410197518),(1628,301758769300455438),(1629,864776900026572833),(1630,126456924520550),(1631,226506979278896),(1632,15503589422),(1633,1035937327380496534),(1634,9298212975316300472413),(1635,16980426966),(1636,864778000343506977),(1637,16309313702),(1638,8043645193034236928064),(1639,3948040130967558660110),(1640,190773656911964),(1641,98967926169768),(1642,10551803340134145040398),(1643,1734183115005916078102),(1644,73148867537270222741454992),(1645,132502896582795),(1646,8782877617357913024862267493269518),(1647,8855491099955487432747),(1648,708177872841491411418101317646),(1649,8928926776787827171359),(1650,837756396002205711),(1651,1080970025589129360),(1652,12013895848),(1653,864778000075071521),(1654,41875550036765932563900590576017727520),(1655,10551974491763392094230),(1656,129206978854942),(1657,126458871332960),(1658,15200680128819680215100),(1659,869297544030847121),(1660,623980117333627604528285425809),(1661,864774697848676383),(1662,711652310518341665),(1663,981883686357368922),(1664,7084198295981418356761),(1665,1035946123473518742),(1666,7895891089862395871265),(1667,9298239962829606887517),(1668,9298122867041077305433),(1669,1135013221453004956),(1671,11142545068429752524842),(1672,711652313672720417),(1673,126458468679770),(1674,138553901891708),(1675,8486186877131357364311),(1676,133053592060070),(1677,133603548545088),(1678,869282699550072977),(1679,133056410042480),(1680,16308986006),(1681,106114483200145),(1682,716158662750658705),(1683,133602676670632),(1684,72541415948638605697663088),(1686,1089950282312065105),(1687,9298167940976811344081),(1688,14429929622),(1689,1482902),(1690,842258351797813276),(1691,9298212957725321977899),(1692,6899798441129537486876),(1693,7084234350619175419937),(1694,131956831314032),(1695,133057014972528),(1696,1761475),(1697,8486367051903113371681),(1698,104580717454782197068726298),(1699,58034269170230913495998497),(1700,968370137823658123),(1701,157787502542896),(1702,8117526762517462990988),(1703,14429634707),(1704,132502896591017),(1705,684626314707607585),(1706,1927623107913670682),(1708,38884381549102805915778324874065657998),(1709,4612194984013112664081),(1710,702645114417717281),(1712,133605092483219),(1713,8855121781696299016225),(1714,32341164021669329054728209),(1715,309519165923766788923356315665),(1716,8855279415932480438384),(1717,118211594559689),(1718,309519165923766788923356061713),(1719,1080980472493310064),(1720,1013412731167056011),(1721,16309215391),(1722,127005002678318),(1723,118208238706842),(1725,8458388799046729633384101302468634),(1726,14429577351),(1727,708172432674942803185632542751),(1728,623994323983066653078063677499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574811,get4 s2574811 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574811 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13743c385330b39 0x1bdc4a7886f0d36 0x1c543be87850f16 0x16442c684a102a2) (w 0x5462c28af11ae6 0x13660cf81950d55 0x16140a8857115d9 0x125609b849482a3)) (q (w 0x2cea26ec5151469 0x5442728a370aca 0x13b457a843689cb 0x137426584c709ca) (w 0x106c4e8415182a2 0x13763f2879b0d8a 0x211c23d8d7d0779 0x13962878515020e))) (q (q (w 0x2b5a4a7cad11a5d 0xf5c457886f13ba 0x294c6b0887a92a7 0x159459249a3923e) (w 0x301c39049dd8a1e 0x1e6a566cd110dc6 0x1e4a576c7e50346 0x2a545144c018346)) (q (w 0x301e3ca87e70d7e 0x2cf44c2c9531309 0xabc26e4c07980e 0x301c3cd87ff0d8a) (w 0x1e4c59e8a2889bb 0x1f4c3ec86bd0fb6 0x254c32d44dd89ba 0x1d1c344841912c2)))) (q (q (q (w 0x247c52987430cf2 0x359a26ec4dd0376 0x1f9435f833b152a 0x1b1a603c7950fce) (w 0x343619d81b71222 0x244c09d85e71021 0x1a6c686879d0e6e 0x1e4a686c18f0cf6)) (q (w 0x3432688c6bd036e 0x34360c78a5312a6 0x34343cd81b70d89 0x301e6038b3d1a22) (w 0xcec67ac95319e9 0x1cdc3a386890832 0x301c48f87430cf2 0x358426e818f14a6))) (q (q (w 0x277426a858d0942 0x244226ec1510b0a 0x1c8419d898b10f2 0x1f9c3e987e517e2) (w 0x19546aa4c078f2a 0xcec688c0dd1a1b 0x1e7409b86951316 0xf5c4c284190e52)) (q (w 0x14cc19d8a089a57 0x34ac3ed879312c2 0x3744e78d7a9413 0x10644b089f70cba) (w 0x1e6c3ff81370676 0x161450487270fb2 0x33d2504c58d180e 0xcec0d187290832))))) (q (q (q (q (w 0x262c61e865299eb 0xf5c67a87170f3a 0x3006600871e987b 0x30f4576caed0e4d) (w 0x13746038a091802 0x5444ee858d0942 0x1b2c4d1872c89bb 0x26140c781b70346)) (q (w 0x1f7c40387a10832 0x128426e87eb1006 0x16140a884d50b1a 0x1c464044dd93ba) (w 0x2de435f89a3812a 0x1d1c09d891f0bce 0x2cf2504c7e70fca 0x2862603c4191a52))) (q (q (w 0x13844c287db0a66 0x1a2409d8d769433 0x294c5048c071432 0x30f62c68d61037a) (w 0x11dc43784390929 0x31ac27080dd0cb6 0x1c449a80949903 0x1afc41e8c930a4e)) (q (w 0x194c4ca882f0cde 0x14cc4c581370cae 0x1f4c3f28bf10e42 0xafc05349358fce) (w 0x134c03880950802 0x20bc22c883d1926 0x262c06e865708ee 0x2cf439481d30d2a)))) (q (q (q (w 0x26141eb840d0832 0x2862053c4d50942 0x128405387db0832 0x1ffc20c8c80814f) (w 0x24d405387270fb2 0x13542c684a1187a 0xf405c40a78b0a 0x3d40d986ea8173)) (q (w 0x4ec48f81870d8e 0x2442200c18f0cf2 0x19ec34d8551134e 0x268c35e49358a66) (w 0x4ec48f8b790bce 0x294c49a89530e86 0x3d40d986e89347 0x4ec48f81870d8a))) (q (q (w 0x301c20089a30d12 0x63c6b08a531412 0x268404a41b38b1a 0x24d43058911152a) (w 0x194c437866f0d36 0x2fc439085331316 0x10063f387d30fca 0x1b1c62d82d10709)) (q (w 0x1ca40ce81a10dd6 0x254c49a42d1831e 0xb460c782d10832 0x316c6918a4d19fd) (w 0x6740d086e10d7a 0xb460c782d10e3e 0x316c69180b917a9 0x6740d086e90d8a)))))) (q (q (q (q (q (w 0x6cc20082d10e4e 0x163425080a7031e 0x3262053c58509aa 0x2de4365885f0542) (w 0x3584529887b123e 0x2e62c8858d0b0a 0x316c6918a4d0eb5 0x6740d086ef0d96)) (q (w 0x26140c780b90e5a 0x200c3ef88070832 0x277426e80a70fd6 0x54426a858d0942) (w 0x6dc4c240a78b0a 0x2d6c55740b98836 0x145c59284590ae6 0x1e1405c86b30a1e))) (q (q (w 0x12843bf877d0b1a 0x1dd40a880a70b22 0x155a05cc0a70b22 0x316c4a28aaf059a) (w 0x26140c78bff10fa 0x27ac359894f0836 0x1df426a84a10172 0x5443bf858d0f0a)) (q (w 0x2e62c88585014e 0x244c48883730ee9 0x63c33d869b126a 0x1e1c20c898512a6) (w 0x1df43c2878b0172 0x12840a880a70efe 0x29e2c8858d0b0a 0x1c5a05cc1bb06b5)))) (q (q (q (w 0x54637c86d90322 0x1dca0d9c19b0d99 0xf5c168c12d0682 0x1e4c19d89268803) (w 0x1f6c64a872889ab 0x1d6e0cd878e89bb 0x30ca053cd41014d 0x138242fc23b0676)) (q (w 0x106c03c887d95aa 0x1b8c0d886be924f 0xa7464c49359aa6 0x251618e8b530d96) (w 0x185a4a7cc010fa5 0x31e239ec0950e7a 0xfe41ff49538836 0x261603f809487ff))) (q (q (w 0x268600480c11665 0x268e2998cd1144d 0x21e64888879144d 0x262a4d3caf30e51) (w 0x2524eec1a312fa 0x6540d94a0995ca 0x5ce0b987e68367 0x182a50ccb6513dd)) (q (w 0x10643ed4a538a66 0x74c5ec86be95ab 0x137626e87fe95e7 0x252599c3d7128d) (w 0x25643e94b5394ce 0x10b40ed84ec92b3 0x4b419c877296f3 0x1c0c0ca872097b3))))) (q (q (q (q (w 0x4625ffccc90f2a 0x1e5208cc0d101de 0x1e72600c9351a76 0x69c37848399072) (w 0x5460a881b30d9e 0x307a0d9c41d1ad9 0x28b45174c0790da 0xb241678aae945f)) (q (w 0x11ec21c89b28593 0x247c36942cf88ee 0x30f620c87fe9367 0x19ec4b083731225) (w 0x106433888ef10c2 0x10241eb8c3c86e7 0x2ccc3944c3d8816 0x1faa63cc72d0e4e))) (q (q (w 0x301c4884c8182e6 0x325622c8970980f 0x2a1264cc19f0ca1 0x37422b4a85883a) (w 0x115e20c8c1912c2 0x10b621681c909d9 0x332603b82af11a5 0x334637881ab0d59)) (q (w 0x3342586cb0d0e4d 0x325458944d989b2 0x28d2668c0a712e2 0xb45d84cf593f6) (w 0x1f5c6678724805b 0x12e46684bb18e0a 0x139c28a850f199f 0x252691c7bd0f9e)))) (q (q (q (w 0x34ae0388079051a 0xb42697c1bf0df1 0xb461eb823b095e 0x1e0a3b9c12d0ee5) (w 0x304269dc7050682 0x309c3e54c11995e 0x1dc0bc4c2787ae 0x354e2c48808995f)) (q (w 0x12a425b8d578fba 0x35861a485a09abf 0x10226b3c58b1011 0x257c04a49bd937a) (w 0x35b6031816892bf 0x13b444084bd13f1 0x199a6b9c7bd09d2 0x62c0c380c700aa))) (q (q (w 0x35ee59f870a9af3 0x1ef467ac4bf19e9 0x1224245862c9b07 0x361e07f818a9b0b) (w 0x362641e88171435 0x362e48e845b12e1 0x143c47185150f7a 0x143c3fd85811a46)) (q (w 0x1ef44408ba89a47 0x205430b8a229753 0x363e57b80949b1b 0xa846c74d918526) (w 0x307c6c84d8f8526 0x20a433d4d9186ee 0x1b245d38c510d0a 0x1cac03f8d23100a))))))) (q (q (q (q (q (q (w 0xd246b388cc9053 0x1bb438580e310a6 0x63c41481db03aa 0x201414f872b00fe) (w 0xf6a6c9c7cf1a46 0x120428f84710876 0x1054208862d0a9e 0x41d884090816)) (q (w 0x16c431c85e90426 0x18fc13d825b0b6e 0xbe432388e90bf2 0x234c2eb85d9044e) (w 0x38c5ef8c2310a6 0x2252000c29f00fe 0xde4131822705f2 0x185c2a7827d06ee))) (q (q (w 0x176440a88e90bf2 0x132427743b1853e 0xc2457a83a70af6 0x2d0c06e811b08c2) (w 0x437685110762 0x1d543dd87f30f7a 0x1cac03f8d23100a 0x627f8d930f9e)) (q (w 0x66c0ca8d7b0dd9 0x639587bd0002 0x4364819f1051 0x1c2a000c72b0f9e) (w 0x63c0ca84e91b06 0x374642870a87b7 0x202421b88f91b06 0x35cc27684e91246)))) (q (q (q (w 0x348c402829f00fe 0x1056395800107b6 0xbe41a283190b6d 0xd421a2c85311a6) (w 0x16d41d486f3009a 0x38406f847b024a 0x49603f834501ba 0x76c25c83b1179d)) (q (w 0x1c2c09286ed0a22 0x1eec3f987bd1b06 0x201414f807f0eaa 0x13fc23186291a46) (w 0x1054395800107b6 0x142c06d811c868b 0x76c23d80411636 0x494376851101f6))) (q (q (w 0x1d543dd87f30e16 0x18a46918805053e 0x144c4fa84ff08c6 0x139c20a872b07b6) (w 0xdda020c001068a 0x222c2db801d04b6 0x1a1418b83190c3e 0x17bc14f8c5113ae)) (q (w 0x7440ea86ed0d92 0xd14273840d0082 0x118c31483db082a 0x20143aa87f30002) (w 0x627f872b1a46 0x299c020c0dd195d 0x1b246288685105e 0x2543958d23100a))))) (q (q (q (q (w 0x2e7c27c40db8002 0x2bdc1868101056a 0x36c289821d14ce 0x36e00080950f7a) (w 0x254092c21d1641 0x2ebc56143458002 0x2bdc5978265005a 0x2a9c1edc21d14ce)) (q (w 0x1ef406d83450a26 0x2a9a06dc001012a 0x144c57b8b21056a 0x87406d819f0d92) (w 0x1cac3de8001012a 0x8745908b2e8003 0x1ef41a2cb1501b7 0x25c67344158f3e))) (q (q (w 0x3746718c228877 0x2324149820d16b2 0x77c1c08385149e 0x10543b8843b0d92) (w 0x348c000879f03ba 0x9ac553443b8e56 0x77c5268381070a 0xdec63d8a5088c3)) (q (w 0x20bc02083128903 0x2a4c2fe8685041a 0x363c0cc804180fe 0x10ec23086c9174e) (w 0x77437684150ee2 0x20143de80010f3e 0x2cba000c72b1a46 0xee44c485770b16)))) (q (q (q (w 0x126c4ef4415879a 0x10542738ba90792 0x348c3de8b2508b6 0x6000841591c6) (w 0x287221dc0370625 0x15ee20a8001020e 0x43de81c91335 0x1dc461285fc8bd3)) (q (w 0xabc1898a67041a 0x266a31ccba70d92 0x17a431c879f0396 0x469188050f7a) (w 0x12bc6b045e9882a 0x8ec40085871012 0x1864304869d064a 0x225c3b88c1f0c2e))) (q (q (w 0x1f740d38789119a 0x1c2c091814b00b6 0x247c494808114ae 0x105469188050392) (w 0x1bb408180fd0cce 0x3142414c00101e6 0x1b2430d889591d2 0x13c5d5845e94a3)) (q (w 0x34d452481bf00ae 0x288c1a487890e16 0x3f433380f302e2 0xe9a52bc3330206) (w 0x13b458d83cd1246 0x6fc2c588cc9247 0x307c52b88091246 0x201415787bd14a2)))))) (q (q (q (q (q (w 0x20a436481b11a46 0x42f480f30dda 0x2cb4478889694a3 0x25410e85130112) (w 0x348c1b7882914a2 0x40c07e8667082a 0x11822f4c0010bd2 0xe140b28481060e)) (q (w 0x17a43cf81cb0702 0x620a80011a46 0x5e220ac8911aa9 0x20544578461937a) (w 0x17a61728bba8903 0x1e7a414c10111b9 0x43f480c9053e 0x29460808d4e91e3))) (q (q (w 0x108c0d08d4b02f1 0x1ef43648d8f00ee 0x143c40280010fd2 0x9341784a5791c6) (w 0xc3407b8a631586 0x25410e889714ce 0x2d6647187bd00fe 0x65c3cf8d1d0e15)) (q (w 0x43f4818f0346 0xe140b28094832f 0x5960ec83810192 0x15dc3c48a231011) (w 0xad415d8aa7173e 0x87457b830d0526 0x1fa40b2879f0f7a 0xec43b841d98002)))) (q (q (q (w 0x5e440a861703b2 0x143c40287550fe6 0x1fa40b2879f032e 0x1c45ac41658002) (w 0x12143958a5702ca 0x118c47184690fd2 0x15420b2c0011652 0x196c33d84e107e6)) (q (w 0x2b40744197883e 0x5e413e81770042 0x65c40a882300fe 0x192432685cb0732) (w 0x1eec3f9810d091a 0x3243cf81a302ca 0x3a600087e90e56 0x153a0ecc07f0e55))) (q (q (w 0xc5c18c81fd04c6 0x65c4198c1f0c56 0x1eec3f986170cf6 0x1fa4064879f0eaa) (w 0x107c47543b18002 0x16a41bc873f0c36 0x37c07081110096 0x7640bc817704f6)) (q (w 0x1bb41d888151046 0x1d543dd87f301d2 0x1cac064879f0346 0xe62074c0010fd2) (w 0x1454326845b135e 0x43407d848d08ee 0xfce28a85c0821b 0x107e23b87bd07ca))))) (q (q (q (q (w 0x2a9a2e0c07f0811 0x16dc404857704ae 0xddc18b8319068e 0x172e3aa87f306f2) (w 0x18ac31284ff1985 0x201428b847b083e 0x5943e7827501d2 0x2c9220fc7f30f76)) (q (w 0x18b4312c3e507e6 0x5e440a86170b96 0x1eec3f987bd03b2 0x1cac064879f0346) (w 0x1bb428b80010fd2 0x43420f80dd0a1e 0x5943e780e9100a 0x3a63de87f30f76))) (q (q (w 0x18b432685cb0919 0x18943dd87f30732 0x4363e787bd0a1e 0x87410d85150779) (w 0x5943e7847b0626 0x1fa40d1817901ba 0x185c40a872b0002 0x43f481a3021a)) (q (w 0x3a404a81650e56 0xb6c5cc81e2821b 0x1c2c2ab8c69013a 0x2a9c33f835d04e2) (w 0x315418383850f12 0x25dc45682c11012 0x43f4810d0f3e 0x2540b287cf0e56)))) (q (q (q (w 0xc641a3410d81d2 0x65c5a6855083b3 0x205418b831911d2 0x5e446988530bb2) (w 0x2cac55341978346 0x299c1cccc6d0606 0x25407d8b990626 0x107e00087e90192)) (q (w 0xc4c5338399061d 0x43f480c9012a 0x3744b681788733 0x107c376819d0732) (w 0x1e7c2a580010fd2 0xd161a288e2833b 0x32404a87bd033a 0x6763cf80010fd2))) (q (q (w 0x2cac1a987c7154d 0x43f480c9012a 0x107c5d28b24883f 0x2543de81011556) (w 0x107e00087e90192 0x25418982150731 0xe6600087e90192 0x1ef420f8aab15ed)) (q (w 0x43f480c9012a 0x67220fc3990202 0xdfc1498aa500ee 0x1cac20f8207060e) (w 0x32404a8399020e 0x1e7c2a580010fd2 0x32404a87bd068a 0x6763cf80010fd2)))))))) (q (q (q (q (q (q (q (w 0x145c1338307154d 0x67440282c106fe 0x43f480c9012a 0x28f40f843458f3e) (w 0x2e645dd810703c6 0xe141ac8c6f061e 0x26a21ccc21b0582 0x9c438585571abe)) (q (w 0xd141cc8aa706ba 0x3154471818f1a32 0x2bdc1c288090666 0xb044bb851706fe) (w 0x32404a819d100a 0x43f487bd0f3e 0x239c083889e833b 0x2d6c1d189a0868b))) (q (q (w 0xc3c0078981011a 0x107e2cb8b308733 0x86c1878399045a 0xa341a28215154e) (w 0xe663de8af711c6 0x357c385807302d1 0x34b40f284e10942 0x205451e804f0cb6)) (q (w 0x4040bc81f1137e 0x68c1cc80dd01f6 0x43f483450e56 0x2bdc471819d06de) (w 0xa34038821b0f7a 0xfa4389810c80e7 0x138c27083ad0912 0x18fc32d8b8b0812)))) (q (q (q (w 0x5e437685d9102a 0x1eec3f980dd01f6 0x67400087e90eaa 0x43639588e30ff6) (w 0x1b244218d2d1a66 0x1fa40f88abf147a 0x2bdc0ce836f0002 0x1c410d82150f7a)) (q (w 0x17a403982f3051a 0x1ef457b88e300e6 0xd164308d5480e7 0x1c2c6af8b4519dd) (w 0x20241d383ff02de 0xc1c2bb83090af2 0xc0c18780dd0a2a 0x16c3c488470e56))) (q (q (w 0x17a40f8824900a6 0x2bdc47180010fd2 0x1cc143821b0f7a 0xe664c089a0850f) (w 0x90c4f181f11776 0x1cc1438aa702fa 0x2bdc47182150436 0x40433340738f7a)) (q (w 0x2cb4189802f050f 0x2bdc4718073051e 0x44c27140738f7a 0x33242e2865b0132) (w 0x34b42ec8815055e 0x1c404181790d92 0x2660ce80010fd2 0x44e4f3850112dd))))) (q (q (q (q (w 0x44c6c280d31a95 0x243431f865b09c2 0x10642ea85d9102a 0x23bc33d89688227) (w 0x18b429a83d50a4e 0x5e40ba807d1456 0x1fcc244848b0226 0x43f487550f76)) (q (w 0x8d440287fb033a 0xcec6a9411385e6 0x1430282e10642 0x16fc3ee817900fa) (w 0x199409b812f105e 0x44c20c882512ce 0x1e244008aa705e6 0x8d4124824d0486))) (q (q (w 0x1eec5968215051a 0x199c04c80450eaa 0xdbc67581090202 0x1bb400087e9033a) (w 0x238c083872b01f6 0x201406e87bd15ee 0xfd4219400580e6 0x3c20f88e280e7)) (q (w 0x2bdc187800f1862 0x14189821b0f7a 0xc3c172889e8227 0x86c08981f11602) (w 0x2bdc47180050626 0x228c59840058f7a 0xa144718847170a 0x44e1898a670436)))) (q (q (q (w 0x199c10e82d7171d 0x41c07e810311c6 0xa1a089c0050226 0x2dcc28642878212) (w 0xc345318035005a 0x1ef414388e3043a 0x34b440a8a4285cb 0x225c038808302f2)) (q (w 0x87456182f1049a 0x68c3e788e302ca 0x43f4819d0e56 0x2c8411643d5800e) (w 0x201404c88970492 0x68c10e830d0a1e 0x43f4819d0e56 0xf5407d86ed001e))) (q (q (w 0x26608980dd05ca 0xfd620c876b1049 0x1c2c031830902dd 0x5d4199815b0246) (w 0x187c4178aa706ee 0x1b2434284a1056a 0x8c403b85530a0e 0xfd4244848b032e)) (q (w 0x1d543dd87f30832 0x1cac0d180050526 0x1bb400087e9033a 0x37417283d501f6) (w 0xbcc086415b8226 0x1b246968aa700ee 0x201416182b7057a 0x68c002809902b6)))))) (q (q (q (q (q (w 0x1fa40ce81130e56 0x34b427140998002 0xadc1818aa6821b 0x141898215061e) (w 0x264699415b8132 0x8b42c58c6c832f 0xc4c0cb830f001e 0xb9604c8a6702b6)) (q (w 0x202408e83d1099d 0x59c511816f03ca 0x31405d8789119a 0xddc17281f11602) (w 0x9b4364842313aa 0x65c55382b504d6 0x86c471815b100a 0xc4c533830f042a))) (q (q (w 0x44c39581a30132 0x1fa43de80050526 0x160ce836f0002 0x16d204cca770a35) (w 0x33ac46940bb81be 0x37408380fb0e56 0x6741b780010fd2 0x44e6438178818b)) (q (w 0x9941188b21154d 0x56e590817c823b 0x145c0ad8bc10aad 0x201428787fb0a06) (w 0x17e431f827b11e2 0x1dc40bc88370bb2 0x47411a80dd000a 0x143b8872b00fe)))) (q (q (q (w 0x1c2c17d8808832f 0x212c47881bb0b0e 0x93c28788d5100a 0x1fa46128ac305e2) (w 0x4740028771033a 0x304c02980570206 0x3cc59488e30f7a 0x65c08387cf0002)) (q (w 0x23c420c8c0c80a7 0x43f4850f100a 0x238c11a80050ee2 0x3cc3e78b2900a6) (w 0x14e0008197020e 0x143b888f11a3d 0x106468f411d91c6 0x9dc2fd886109c6))) (q (q (w 0x1f3c4718b29023a 0x43f4810701e6 0x83411a80050ee2 0x335c395411d80a6) (w 0x1dc4029820d023a 0x14e11a80dd000a 0x6d439580f30dd9 0x67400087e90346)) (q (w 0x1fa2029c053023b 0x359a0cbc001159e 0x1fa438588cd05f6 0x59a127c19d0002) (w 0x6ec031845f0612 0x93c09d876d0d92 0x199430f83770666 0x6743f488f1032e))))) (q (q (q (q (w 0x199c08e80050ee2 0x1f3c59480fd0206 0x1cac0798001020e 0x1cac08388e31a3e) (w 0x93e28788e2832f 0x65c0b881651055 0x143b880dd023a 0x93c40280010fd2)) (q (w 0x1224074424f8f9e 0x1dc400087e90916 0x1fc3b840e9800a 0x326a172c197000a) (w 0xbf451d42fb8912 0x12c46ab4115822a 0x205432d84df0946 0x65c06e82e502f2))) (q (q (w 0xbf608e80010fd2 0x7f4429825b0225 0x96e18b83191476 0x96c062811506e9) (w 0x1dc40ce87550fe6 0x93c07d86ed000a 0x205430b85d70b9e 0x47406e82e502f2)) (q (w 0xfb417e89e9032e 0x1eec3f984e309be 0x205432d80010fd2 0x47406e82e502f2) (w 0x30ec2d040c5832e 0xf941d385751012 0xdc42db862b0a2a 0x1fcc3de831704b6)))) (q (q (q (w 0x175434e87550f76 0x47406e82e502f2 0x43f484890916 0x20140ce82950532) (w 0x1bb406280e911e2 0x65c0b8824f01f6 0x1fa208ac0050ee2 0x101a12dc001081e)) (q (w 0x1fa412d84e107d2 0x196c2ec863f0002 0x3741728179102a 0x9ca12dc197023a) (w 0x2024553854100ca 0x36142db834705e6 0x4541ba833304b6 0xa6414a88050a2e))) (q (q (w 0x314074829311e2 0xb940bc88150c2e 0x93c14380fb0dda 0x1fa43aa87bb0fe6) (w 0x143b8819d0002 0x5c4029811d01ba 0x3a40864053832e 0x43f480fb0dda)) (q (w 0x196c0ce829d02e2 0x1b2403a8179102a 0x374002877100a6 0x432032c197023a) (w 0x1fa403287cf02ca 0x205432d81710002 0x1b2408e807502f2 0x1dc406e819700a6))))))) (q (q (q (q (q (q (w 0x89c47d4053800a 0x9ec056804b0042 0x222c0bc817704fa 0x340a032c2f9105e) (w 0x143c47180c58a2e 0x16d2074c00500a6 0x9ec05680210096 0x208c5a1817704fa)) (q (w 0x190a010c07f102a 0x17041bc837700ca 0x11ec24083a90c2e 0x6743aa87bb0fe6) (w 0x1fc0b287cf00a6 0x12e39580050ee2 0x61a056c8410625 0x203a086c13d0376))) (q (q (w 0x18e208ac23b1446 0x674074880500a6 0x448187e8823b 0x1dc4074880511e2) (w 0x43f48419000a 0x7a0b2c0e9100a 0x12d44578c7d07d6 0x122c24482fb0762)) (q (w 0x6ec0e0870b0dda 0x178c23b86311af2 0x1eec3f98463140a 0x47427f8053033a) (w 0x143b888f10096 0x43f4841902ca 0x216a00fc0e9100a 0x2ca40e089b91322)))) (q (q (q (w 0x1064025801f0f9e 0x14c00087e90f7a 0x1dc4074880511e2 0x160b2811d000a) (w 0x187c1bc806506ed 0x12e4458a5a803f 0x11ec1e489890625 0x3a400288e300cb)) (q (w 0x2b14333400580a6 0x1b244b18c8d0272 0x6dc39586ed0e16 0x140d181b5035e) (w 0x43f4819d00a6 0x160448a408003 0x22ca029c00f16e1 0xd2460f40e98832))) (q (q (w 0x5960e18186823b 0x2a420cbc4a70925 0x20c5e9419d9176 0x93e31d84088387) (w 0x129c3ca84af1a5d 0x9ee20d887c84b7 0x632143c21d0a19 0x41405642e5865e)) (q (w 0xbce1d485c0815b 0x25217dc0770d8d 0x2c53442fd84fa 0xcbe5a383098022) (w 0x98e131825d0649 0x2fe21b8c19b17bd 0x1e921d8c1c9085a 0x2c4c22943d19a82))))) (q (q (q (q (w 0x4c00b801887ab 0xfae45d840a87cb 0x20f21f6c57516b5 0x101a1fac1370e72) (w 0x128431f84e7081a 0xf5c0bb893d0bb2 0x299c07d83da883f 0x114e14f89d687b7)) (q (w 0x101a240c46d02e9 0x2cb4046448d984e 0x238a25ac8e1042a 0x1f42267c2f11586) (w 0x16542c587cb1572 0x247c44d885c8a83 0x313438e45cb958a 0x2b146b8885c8b9f))) (q (q (w 0x178e3e2871d1262 0x68c36f85cb0e39 0x1b7a2e5c7c5036a 0x263c685460583ba) (w 0x176a1fbc18f07ee 0xfdc67b8a4d15de 0x178c36f43f7831e 0xc9c0d381af032a)) (q (w 0x4322edc3f70f22 0xfdc193892914fe 0x1e442e785db0dfe 0x4f42e7410d87ee) (w 0xfdc3c88327021a 0x1bfc2e585db0dfe 0xfdc19387910bb6 0x63c59c8c34821b)))) (q (q (q (w 0x6b437f81a10e3a 0x4343e28d050d76 0x217402a8c8c87ef 0x68438e889907ee) (w 0x341435d81ad0dfe 0xfde0c7810d0f8a 0x9444481631295 0xfdc07881650316)) (q (w 0x6843c886ff0e3a 0x1f140db81ad1a0a 0x3c608686bb031e 0x18120b1c18f0975) (w 0x58c62c86ff034a 0xe04078810d0d76 0x28d42744163831e 0x1f0a1fbc867035b))) (q (q (w 0x107427484bf0a82 0x1d9414e83f70f9a 0x1c745248c3700e2 0x1e440d5819f0dfe) (w 0x1aec0788163064e 0x3c63d2818f021a 0x58e25383d71161 0x1c9a2a0c0d102d1)) (q (w 0x1c84394871f04be 0x1a022e5c6f10e2a 0x1ed43bc87a904be 0x97e00b87b90f5a) (w 0x2202211c42309c1 0x125a2e7c82d16f2 0xabc1be44978952 0x176e25c84e886fb)))))) (q (q (q (q (q (w 0x9f413f893b14e5 0x11fc241862c8bc7 0x181624284e288ff 0x139a24bc12d092d) (w 0x22d462b4625999e 0xd0441e85d510ea 0x16342c887ff0f0e 0x2cf41eb898c8c57)) (q (w 0x34fa318c6c70ffe 0xc4c31cc21d0b22 0x193653d88968c93 0x2cb4148808305b1) (w 0x19e2364c2490ccf 0x1f3236fc1010212 0x192436f86ed8afe 0x3102385c591100a))) (q (q (w 0x192408387cd0b22 0xf5c1f58cae8e27 0x1f6c1ed86c71ac6 0x2e7c03880830752) (w 0x225c28685970f3a 0x34fc57b8b150462 0x1ee42ca87ff05e2 0x1c2c124864901ba)) (q (w 0xb8c4ff87130e52 0x1c1a1f5c639061a 0x1cb231cc803095e 0x4dc3c346118c22) (w 0x33ec3ca46498fb6 0x1c4e14f82768e17 0x1cae1c08c7b0709 0x5ea3aac87718ed)))) (q (q (q (w 0x20bdcc770252 0x16ec49547658afa 0x73457f45bb983e 0x1db607b8c8e8ed7) (w 0x59a3b8c05916ad 0x2a7c3f547898282 0x1e963b287e28f3f 0x1eee118832906fd)) (q (w 0x1bd45d18bad0121 0x24617187bb0126 0x1eee18582311659 0x1bc439381b30d59) (w 0x2a523e7c7170e5a 0x17644748553167a 0x117c47687cf02f2 0xf6c2ca81e50b2e))) (q (q (w 0x1b24149826b07d6 0x1c406e8af70a1e 0x210c02780550026 0x2d821edc0830112) (w 0x24a22fc51b0746 0x1f3e14586c9856e 0xbb43dd83db08be 0x92418582e305d6)) (q (w 0x1f3a048c0890122 0x2d821edc2e31aa2 0x9241ed8bcb163a 0x24604180910616) (w 0xc2c3b288d11979 0xf6e17581f505da 0x238a3ddc90f1a1d 0xe123e7c2f10a1a))))) (q (q (q (q (w 0x66c38547dd975a 0x1c2e67586e30e42 0x1f760c78acd0fba 0xddc3f4c86d18fd) (w 0x1ca4261872c8fe7 0xa7c48947fb8e4e 0x20162bf80009003 0x1e423e7c5950f9d)) (q (w 0xd43e747918afe 0xbb418583db0212 0x12bc4d3898287b7 0x1c7c394872d0de2) (w 0x20264b888e28f9f 0x4c5d28b2511c5 0xbb4171858b0a1e 0x35345b0480f87b6))) (q (q (w 0x1f9a033c0671796 0x1c267482b920a 0xbb418583db020e 0xc2c14844cf8b2a) (w 0x242419c3db0492 0x20ce1ed88330b16 0x252420c45b08a9 0x8c422f48339066)) (q (w 0x24444b82891097 0xf6c124880f0616 0x18c21b84ee8123 0x50c51a816d00d2) (w 0x4840a848678026 0x63c28c823310ce 0x3ec40280f08243 0x117c288886702a2)))) (q (q (q (w 0xf6c176858b0242 0x63c1c0880f099e 0x3ec402810c8243 0xe0409087dd1086) (w 0x43626782ed031e 0x4863b28bb117ed 0x1ca43ff893d0fb5 0x1f9449e87d28467)) (q (w 0x1f7611985070e42 0x1fc39485070e41 0x91c13947dd8fba 0x2e9423a88e2848f) (w 0x1c2898519077a 0xbb42c582e307b6 0x329422b88d684e7 0x1c8430687ce88af))) (q (q (w 0x2fc41bf879a8a33 0x1bcc149829f1832 0x1fc22b87dd0466 0xea42cb88ed0a32) (w 0x33b2119c50d01ba 0x8cc0858b8d100a 0x19a119c00705e2 0x24c22f82330286)) (q (w 0xb8c17582ed04e6 0x133c40783db0616 0x16542c5810d1066 0x1e74651837680cf) (w 0x154c20684e68467 0x205447486170466 0x8ce06e8b430bb2 0x139c23a840d05e5))))))))) (q (q (q (q (q (q (q (q (w 0x9cc416810a84e7 0x3745a185d90c7e 0x1c5d28233121e 0x2eb421b84e68467) (w 0xe945e5880f06fe 0x269a139c06716c2 0xd2414f89410b2a 0x1ca438b86f10e5a)) (q (w 0x43440788330466 0xf6c26780671796 0x9cc17682eb05c6 0x19c4078b611286) (w 0x1fc42940678b16 0x19e1948066821b 0x306a119cb170e41 0x1f9a139cb431176))) (q (q (w 0x1ca179cb3d152a 0x4843f14073879a 0x2efc63641218eca 0xbb404985170626) (w 0x292a171c06705c6 0x1aba176c5d5121a 0x115e3f283db87ae 0x8ac267c56f165d)) (q (w 0x15bc06487a48a33 0x20345668a208c1b 0x1f923e7c1710d7e 0x11963bf86bf08ca) (w 0x193a3eec1c913dd 0x21bc40a812b0902 0x1a746b087168903 0x12bc30b86190902)))) (q (q (q (w 0x364428787288c9f 0x1a6c6b048338e36 0x12bc41988678902 0x219c39248338692) (w 0x20ce25785811066 0xd04433c5910ee9 0x1c5c240869b13a6 0x1206402864f1066)) (q (w 0x193e299850f0f39 0x19540ba846d0931 0x20143278d1a9067 0x2012327c5810f32) (w 0x20bc419486d8b1a 0x19c629386730ce2 0x20ce2bf85810e95 0x225c11a83d70ce1))) (q (q (w 0x19c62c087990f36 0x35141eb846b0815 0x17542ec88b50c7e 0x1d7c338807102ee) (w 0x1e6c24781371066 0x1c5c327886d10ce 0x1074204446b900a 0x19c62c888048c9f)) (q (w 0x7a419c5091995 0xa7c2a7868519ca 0x1604419878290cf 0x1c52419c8050ce2) (w 0x1e043bb873110ce 0x1c53d8ac690cf 0x1e1243bc21d1586 0x25443385330b1a))))) (q (q (q (q (w 0x15cc2898aaf10ee 0x1e0c419850f0f0e 0x160440284630ce2 0xafc1c2446b88d6) (w 0x12bc463467183be 0xe1419981d70b42 0x20142b98aa906fe 0x20ce34e84630b02)) (q (w 0xc744638d3b13a5 0x175434e858108c6 0x7b2433c1371272 0xe041c2833302a6) (w 0x21d4419886703ae 0x77437389390baa 0x160465a87e3026e 0x121c1d5847082a7))) (q (q (w 0x125425584ad0c5a 0x9642db86010882 0x286c5118a390452 0x205445a86470c2e) (w 0x38c49c85d50bae 0x32b20f6c1370afe 0x286c51182630452 0x205434e86170b3e)) (q (w 0x16043f687490baa 0x20ec40e43ab8676 0x1d2419281ed0756 0xcec09b87ed0f5e) (w 0xb6c2c081530f32 0xb8430186068757 0x39411482f50636 0x207449c8a1b1446)))) (q (q (q (w 0x183c30488910c2e 0x1e6409b857f0756 0x18b2170c58102a6 0x16d401c840d078a) (w 0x12b4024811f09de 0x125424c84a10956 0x11a4073846d0dce 0x24e406e846f01ca)) (q (w 0x224432a883d103a 0xb84191860f10ea 0x4dc3f687af0e92 0x1e6419d8cb50fc6) (w 0xc8a01cc58102a6 0x175443a832503da 0xe40e886e71272 0x1e64240833b118e))) (q (q (w 0x4dc65a87e302a6 0x1c943d7874908c6 0x2e7a01cc5810fda 0xc4c1878ba3042a) (w 0x2ad410a8adc8093 0x344c01c87fc81cb 0x12bc31540398b02 0x1f6c6528709100e)) (q (w 0x2032073c58f0e52 0x54e1c28a550396 0x1f9c40688db0e41 0xe141358ba083db) (w 0x349c68c42e1949a 0x71c16582c50702 0x349a165c30d14aa 0xe041c28d1904d6)))))) (q (q (q (q (q (w 0x255a17ac30d149a 0x3014510431b8eaa 0x20621d5c6b30e2a 0x1aac36686ff00ea) (w 0xd841c043c58de2 0x303c049436183ae 0x24e0ef8a4d0706 0xe021c1ca730755)) (q (w 0xdfa1d5cc0f05c2 0xc6a162c35f058a 0xc3418982db01ba 0x11b646483808883) (w 0x17ec4488cd50789 0x74c26b43c584fa 0x32c2238c359149e 0xc32243c37f1096))) (q (q (w 0xca41a68bfd045e 0x2cec1dc422f869e 0x165c5da88410216 0x15cc2bb85790502) (w 0x8745d0834d06fe 0x19c18682150436 0x7745d180490396 0x142c4c440498e56)) (q (w 0xc3403383128503 0xdc01a892080cf 0x22c081818c869f 0xa7c66f44d7829e) (w 0x1c5c0c986b48a17 0x34e20c9c4d90df2 0x4e469246018296 0x14e00980528c07)))) (q (q (q (w 0x1002002c2430009 0x1cac17a4401895e 0x181e6a0897085eb 0x2fa307cd411649) (w 0x6844a940bf8186 0x18ae1d18c948187 0x280a105c20b0611 0xe541f9430983d6)) (q (w 0x191e6a08cd087e7 0x4520a9c29302a5 0x3504667411584ba 0x206628b8c108eab) (w 0xf12419c0791509 0x14242974225844a 0x14fc520805915f6 0xf1615b82450516))) (q (q (w 0xd6a1cfc39f0c55 0xeac17a40ad815a 0x19607d806486b7 0x5da15cc2b90969) (w 0xeae03a829d1036 0x1f0a25ac66d0e29 0xebe2468409075e 0x1dca246c0e30dc1)) (q (w 0x48c616450987ae 0x1462315c4990926 0xf241404519840e 0xa042c489de8503) (w 0x15d42bb856f165e 0x2a3c0e586be8cdb 0x2cac162809500f2 0x206e03c86c68ee7))))) (q (q (q (q (w 0x2cac5f585850f8d 0x5dc2cb8ca49077 0x1b1c03b818f09f6 0x212e0e5872903be) (w 0x133e0338209099d 0x241a43bc30717d5 0xf341dc851b0ae6 0x163c578487d9636)) (q (w 0x139c2b989070a36 0x23040ef81d710fa 0x12844d6488997f6 0x1c942738d3b0ca2) (w 0x226e3fe86c311ca 0xc242f982dd0b5d 0xc8c0f5804d047a 0x14cc1bf8333064a))) (q (q (w 0xa4c15682a709fa 0x21d44748a930a9a 0x22f42ea85d90766 0x107432889951972) (w 0x1d92026c83300ee 0x75c5f1823d8b1e 0x202c05384e6854f 0x1343b283a90fa2)) (q (w 0x63c20e82a7117a 0x2bc460b8764809b 0x11042738989054f 0x13435586cb0d76) (w 0x75c43e88891136 0x23040c781cb03be 0x183c24d8af0809b 0x1c7438d84e70c4a)))) (q (q (q (w 0x75c43e8889009a 0x13646081cb03be 0x21f427382a70c49 0xa9e46081d703be) (w 0x30143bd819d195d 0x1e0c38a8077054e 0x77402687790d66 0x23040ef81cb031e)) (q (w 0x1fe41538a8c809b 0x2012026c04d0f72 0x15ea0cec7cd01ce 0x164c2c687db1356) (w 0x2541928cdf033a 0x175403b821d10ea 0x1ca454e83410882 0x1c243c384fb100e))) (q (q (w 0x23040eb81cb031e 0x164c38f419d809a 0x16844d384af054f 0x1bc439683410b3e) (w 0x19f4417869d195e 0x363c06e8a930d0a 0x72c0c78d411a62 0x67402688c103ae)) (q (w 0xb760e58cf0855b 0x16ac49b84af16a9 0xd046c782dd0e4e 0x72c378872d0e36) (w 0x107402688c103ae 0x1f4216ec2ad033a 0x349c4028b110882 0x2ef42898c9f0566))))))) (q (q (q (q (q (q (w 0xa840204309843a 0xab416e8309012a 0x13446081d7031e 0x252150c19d083a) (w 0x363c20e818f0082 0x1c54026819d0ef2 0x2ab2020c8c10396 0x299c64f80c11642)) (q (w 0x1de4020821d177a 0x2402020c04d0542 0xb6016850d0a5a 0x4257868d0929) (w 0x178c2c9858d0d7a 0x335432b85d90bf2 0x87404a8a8f19ba 0x2ddc0948441041a))) (q (q (w 0x10435586b30d96 0x72c0c784db009a 0x10646081d703be 0x165c35e404d8b2a) (w 0x13436586c51952 0x1aac5bb86b1151e 0x77c0e5818f09b6 0x19c10e88c103ae)) (q (w 0x2a4c425404d8082 0x17ec41188910cf6 0x13410681d704fa 0x19c10e8095151e) (w 0x23040e581df0082 0xdfc1a68bea809b 0xa4c026419d8dea 0x1040338219033a)))) (q (q (q (w 0x1040248486809b 0x164457e4049809a 0x134024834d0543 0x169c020c04100ce) (w 0x2fac5958b5c8093 0x162c2b785190aee 0x102024c0410092 0x894585404d8b16)) (q (w 0x72c0ef8383151e 0xa4c1b081dd031e 0x13404a80410cda 0x77c1ad89c683bf) (w 0x1464024820d0442 0xb4a0efc041009a 0x77c18684cf0126 0x24e020804d0a32))) (q (q (w 0x77e595857717d5 0x10402685190126 0xd7c2898bea809b 0x124026837f16a2) (w 0x183404a40418082 0xd7c5f585130082 0xd4c41d8b5106fe 0x14640ef404996a2)) (q (w 0x8ec13c404d8092 0x2ddc3e9807f1812 0x63c04b81c70b12 0x1241498c0f1212) (w 0x13404a80c90efe 0x16243e940938082 0xe0454a877310d2 0x161c1af82c50fca))))) (q (q (q (q (w 0x1f9c3bf809317d6 0x146402680950192 0x162c02482930082 0x13623e8aa08093) (w 0x25ec65985690616 0x1f8c104820515fa 0x10402480950192 0x25ec6938c6c8127)) (q (w 0x2bcc1b641df8092 0x1c842c8818f0efe 0xdfc1c28747133e 0x81c115821715fa) (w 0x3243f3809303be 0x24e0208049012a 0x124103858f15f9 0x117c58c804c83bf))) (q (q (w 0x77c4bd8cb30616 0x3243f180930fa6 0x1360208049012a 0xc341898c2114c5) (w 0x3243d687e3009a 0xbd2026c041012a 0x1f946ad86bf03a6 0x1c0c2388b2f0b1a)) (q (w 0x374390807f02f6 0xc4c54182db0efe 0x1eb43f3830d00ce 0x10404a80c90fd6) (w 0x11f45c640938092 0x32418582ef0502 0x5ee4c08041012a 0xe04381835905c1)))) (q (q (q (w 0x1f920c8c18f0322 0x6743bf823b0b1a 0x308c5c688370526 0x1c8403f87cf0322) (w 0x37407680fd0dc6 0x1d1c0bd830f1776 0x24c10682190442 0x25406487e7009a)) (q (w 0xd4016404d8082 0x19c4688a63005e 0xb610e8bbd14ce 0x30401ac06709f1) (w 0xeba049c30d0626 0x258420c865b115e 0x1f1443387d282f7 0x5ec3f5877f0dc6))) (q (q (w 0x39c2e580ed0202 0xc3c12f818117d2 0xd742b3858f11da 0xc1c0c780e515fa) (w 0xa141bf8385033a 0x86c10a804900e2 0x134020802d0126 0xacc33f837e81cf)) (q (w 0x24c10a857317d6 0xee2073c0e7009a 0x238a0bdc1f10736 0x15e40bd81919776) (w 0x1240738afd18da 0x134049821b005a 0x124636819081cf 0xb404980e70b1a)))))) (q (q (q (q (q (w 0x163410d8bdd009a 0x134016809301ce 0x1360838d30805b 0x179c04a80c919e5) (w 0xb402081bd0276 0x26c468a40e7809a 0x2a34463858d039e 0x12459e8b4b11c6)) (q (w 0x1340208cf3009a 0x4dc4c6404d81ce 0x163c073c7d317e2 0x1c843b2858d0fca) (w 0x1afc3bf87e3152a 0x5ee02680410fce 0x244c397810f0d09 0xd64373837f0526))) (q (q (w 0x26c4299870518b6 0x163c5af87650ffa 0x1dc024817b167a 0x43c11e87f6821f) (w 0x374635410f8b26 0x1d9459887fd0fae 0xb400780070092 0x77e0bd8b3d11c6)) (q (w 0x190c417883d1a25 0x23fc6574217875e 0x1f7a112c643105e 0x108c66283d70986) (w 0x176440a88e90cb6 0x2a7c69880dd02f2 0x77c2c68217044a 0x1240bd8b3d021e)))) (q (q (q (w 0x1634318410f80ee 0x5ec0ef87db0c92 0x43c3fc823d021e 0x77e11e86c2821f) (w 0x32ac06e8d310d75 0x77c35e8c9118d6 0x5ec59e810f0d96 0x16343fd410f8092)) (q (w 0x138432f876511d2 0x1c920efc049162e 0x1c940ef8217847a 0x5ec59e804d021e) (w 0x1e141eb877c821f 0x8942c6858f153e 0x5ec2c0877b0eca 0x1acc03b87830f0e))) (q (q (w 0x136026810f0e2a 0x2bf40f680dd1a41 0x25467380c9151e 0x19c10680490082) (w 0x5cc4c1410f809a 0x23b428387eb152a 0x6745d982930b2e 0x2e8c2ca821517d6)) (q (w 0x124087824907d6 0x1340338041005a 0xcc41bd819c821f 0x22a41248091042a) (w 0x52c39580670092 0x339c1504091805a 0x134033810f0122 0x324117404d8092))))) (q (q (q (q (w 0x1040248095090e 0x85415f819c8123 0x24602680670122 0x854087c3071119) (w 0xafc1bf802d0106 0x90c1b6417b809a 0x74c0bd88c90512 0xafc041837f070a)) (q (w 0x244026802d0092 0x2ddc18d870282f7 0xb2c16d80dd03a6 0x25c186831305ea) (w 0x81467c41d38efe 0x74c111896b040e 0x5ec04a80c90fd6 0x124020804d0122))) (q (q (w 0x43a026c02d000e 0x1c4b582850456 0x11b425d8bea8123 0xe041c2826b0122) (w 0x136016804d031e 0xb400780350619 0x2a5403c85fc806b 0x1f9c106880d0d7e)) (q (w 0xd410e80950192 0x3352048c041009a 0x71c390807f0b7a 0x1dfc1068d0b031e) (w 0x8640488b6d0e06 0x324016800f000e 0x13401a821d012a 0x1f4a087c0410092)))) (q (q (q (w 0x175434e85930856 0x1c840c7807f19aa 0x43c1498153070a 0x1c0c3bf87eb0fce) (w 0x1c10c809116da 0x254064802d001e 0x1240268035043a 0xd044e5410f8082)) (q (w 0x9fc0a98c1c82f7 0x8ec0bd85f704ee 0x1c0c08781730fca 0x1c3bf809116da) (w 0x864106802d001e 0x25406487eb0fce 0x1040268035043a 0x165c3e940918092))) (q (q (w 0x63c3f5807f1952 0x3242ca87e50e56 0x104024821d012a 0x43e048804d006a) (w 0x2a545f88079140d 0x1f9c0e385970d7e 0x1f943f581730e56 0x87404a80c90b2a)) (q (w 0x67414980410092 0x24402680350432 0x19ec54a891282a7 0x9f4381882316da) (w 0x54c390807f021e 0x16540ce87e50526 0x3243f387eb0122 0x83410c821d012a)))))))) (q (q (q (q (q (w 0x1c007804d006a 0xb60208049005a 0xd601682751185 0xb41608b971159) (w 0xd404a404180ce 0x143c40c40358082 0x1261bf802d0b1a 0xb418780330bfd)) (q (w 0x1c8459b877e8067 0xb6c23287e5038e 0xccc1c282750066 0xd410680c906fe) (w 0xb2019c2750092 0xb345f5830312ea 0xcc024c02d058e 0xc4c06084f88067))) (q (q (w 0xce01a8033061a 0x16341608c9f0f49 0x1360198095005a 0x14bc1ef842914bd) (w 0x14fc12283c50aae 0x145c2c98beb0a2a 0xb0464f858d09ee 0x19e0198095005a)) (q (w 0x25401683071159 0xbbc56940918066 0xc3c060c1f11302 0x1eb40c0800502fe) (w 0x297c133828b005e 0x2744f1843507fe 0x19fc1c282710aae 0x13428b809117d6)))) (q (q (q (w 0x25416088ad12ee 0x13601680350066 0x4a445e89f116e9 0x1afc026872103c6) (w 0x103404e809b15a2 0x19fc13887030aae 0x145c0488beb06ba 0x327c456877f0fc6)) (q (w 0x2541608385031e 0x13601680350066 0x4a4048c4b70185 0x1f4438e86bb0dfe) (w 0x1b0c04887048193 0x2463fe88e50e4a 0x2442c080c90ef5 0x26c56881e313e2))) (q (q (w 0x19fc1388557013a 0x22b44bb820506ba 0x2541608c9f070a 0xb402680350066) (w 0x22b44bb8c5c809b 0xb401a8033012a 0xae45f54091809a 0xbc04889eb06b2)) (q (w 0xb40198095115a 0xc1c5ed4091809a 0x24414688e10137 0x25416088ad009a) (w 0x26a026c02d0066 0x242c456828d0cfe 0xb041c2804d037a 0x25dc01a8033012a))))) (q (q (q (q (w 0xffc0604091805a 0x278c52f8435073a 0x2fac03382710aae 0x224187831318de) (w 0x244017818102fe 0x1340e381bd1216 0x25416088ad070a 0xb44bb80350066)) (q (w 0x9c462985568067 0xcc637822d17d6 0xb41608041115a 0x42c6c58624806b) (w 0x4c0078035061e 0x327c0e582b9011a 0xb043388515070a 0xbc01981dd005a))) (q (q (w 0xdfc133802d1482 0x29d4171402f8092 0x139a01ac02d12ee 0xbbc27c40418eaa) (w 0xbc485804d96ba 0xbfc0eb803506da 0x2304024837f12ee 0xb4287802d0066)) (q (w 0xb428b88768067 0x25ea01ac04906fe 0x143c01a8205005e 0x132016c02d0066) (w 0x143c102897b0412 0xce01c8b48805f 0x8144bd8329005d 0x160432c402f8a1e)))) (q (q (w 0x267c217808c806b 0xd41e84049802e 0x15c40248be9009b 0x159430340498436) (w 0xc9c2c7803280cf 0x24744218067005a 0x1240098a3d000a 0x278c287802d0ae2)) (q (w 0x155c1338a410516 0x9ac138802f0b0a 0x6445ee40498b22 0x203c145821b00cf) (w 0x165c42088088123 0x278c0488013001e 0x9c4017826b04ce 0x48c0490a1e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,2312459644815663473041492838440974),(2,1085463729074856075),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(14,91284746525813397331984424),(15,71946493676246668789299004826024402958),(16,1022662087549966119252370128927),(20,109962371203209),(22,193),(23,132503836147885),(25,623991301078203788449511301152),(26,1035908187906162775),(28,623991301078203773051583553568),(29,82209907429036953385967623),(32,1035951623783448776),(36,133606837559469),(37,1950141105245118478),(38,1035935126477947014),(41,96768768565387),(50,131956832133273),(51,1089997565607362694),(57,131956429430987),(72,1085471426595889303),(73,166),(74,1425454),(76,1080990368835895446),(83,133605495619799),(86,968376734893432967),(89,6368958896100940945220405467365416),(90,34458075581661781965504552),(91,127242468005662085500534803),(92,118208171581585),(93,1012654900665982928595003195398),(94,954879131560116373),(95,8634067138824306352275),(97,436899743470403601),(98,1085493968463315094),(101,64383048328715367900954771),(105,123616834470152191827386402),(109,133056410632367),(114,8633913994994620162220),(115,4543799525417410410637930893926417),(116,4169401058205423108110),(120,14362001441),(134,19647258394225192019943446),(137,14508844018487257410486286),(138,60486364449180741304786930597185806368),(139,5792966772361025167496),(140,7932820613957418115208),(142,96718677764131256539545629),(144,599233709661082708938193076238),(146,15503630511),(147,37783101309056312685330464),(168,864778000343957537),(173,130303604883622),(175,212523165492200682788326650029407069528578917757329434),(176,106397794988025603334340622),(177,4612167956919937654801),(178,869282149592932502),(190,130304208887976),(201,864778000343892001),(203,12765709902292852555850),(212,8855139800492855271457),(214,1013419880341569693),(217,37783101309053562094067729),(225,842269349196734603),(231,128658297241706),(236,1012672734756945604285812719641),(248,873790146729820294),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(254,14905419600110310195234),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(261,810744151738220686),(264,1324083581899038726),(265,1324114368224616454),(267,126458535329822),(271,1040455770549117063),(278,1089973376486105234),(281,9298167939323516395550),(286,1794151),(287,10994736881380184383498),(291,71333560175304735051579531),(293,1058448728514674830),(295,202865264607246),(296,1053944579064430763),(297,1053944578930204810),(298,1053944579064422538),(301,58034379909235001332031552),(304,15938423776683032313870),(305,1414190210337841178),(311,41875144472763757057525538908229812372),(313,2730433400723600564246),(317,3579082722149448949774),(320,16107757735),(323,127008761233583),(339,129203220201502),(344,2271877479334687806636249575604240),(356,8892168412026620747834),(359,7932775542222855159822),(360,4612167953619255418909),(362,1080969475564880016),(363,1058442130840871051),(370,6899870504772298784910),(374,1292591923504832554),(376,16242262243),(377,131956428898385),(379,981871590654828571),(381,1080943082922565647),(382,1360182748199043086),(384,7932883666001871388806),(392,1657386792527601711),(403,117660630597718),(407,72846451475293346767110286),(418,1589853135860883482),(419,123617277192009961460531234),(423,133604018970759),(424,14508844018487257410519054),(436,1135012671898730652),(437,118208708296839),(440,10551929459066727030809),(441,898782251622495135889449558077),(446,111225787599529899735916561),(460,1035946125218439315),(463,126458670014677),(469,19647258389713345988214801),(472,1139534413803282577),(474,12027736550504451858438),(476,9298249016216269783240),(477,1040455773099180175),(478,126457260597382),(488,1597526),(490,8929260079450714431688),(492,7017998479299053705291418459914246),(493,32342123342418310018056206),(496,37783101309038718284464145),(497,128657491845258),(498,107212048482320),(501,131953946124400),(502,1139543209896419473),(504,648596970684858415),(505,16174964940),(506,27506087995559712257204238),(507,1085491218274844829),(511,132505983885488),(512,4612167953619255377949),(522,1292615560454430746),(527,68006025366399825278615566),(528,1657386792527863881),(533,1711436583984914461),(534,123708548309137),(535,1085484072456175761),(539,131955422757008),(541,13355892871),(542,4612100385331260882976),(546,12470512451469814947858),(552,133605092409491),(553,4169324484366434689056),(554,1089990970819895442),(555,4746638473409668068044891396194318),(560,100955858443749600448995342),(565,58034269075629479643529248),(575,123314123386405015691821122),(576,58034269075629479643316253),(582,8043465012764586795031),(584,15503401095),(587,12765583798203610259485),(590,133055739748507),(602,3772919407976569945140582282412046),(604,1013431426891710658),(608,995415927595483293),(616,2744641),(618,7707909931336695836263705259753531),(619,986391134476689543),(620,711654512695713825),(622,856727051368718126064448798779),(626,132505580855450),(629,1085491220019667089),(633,194621209362531),(634,8966176092743229816966),(643,508960090381221920),(644,32342160285461448380203037),(645,72544183090809514660061227),(668,277331515939597768003812868140),(669,307042076882487431396084695084),(670,7383693401798483610300883088785451),(672,66496823744058005826723980),(676,1135039063399211180),(705,213862662848598),(722,123709689168028),(724,14351864145614343323654),(726,14499438098204019736582),(728,14315123789751604543522),(729,14942159955973048975366),(730,15089733908562725388294),(731,15089887040847405711394),(732,6161721471360569827342),(733,34156139337718097458356256),(735,3547451),(736,1504246260704862239),(737,3318029),(738,3481873),(739,126456723038272),(740,708171221535739103332985470998),(742,14462634676551925514246),(743,1139534413803233425),(744,3416349),(745,3023135),(749,1013430326104965280),(750,1950141653927059470),(751,14647165183078376472610),(752,14499591248083033849922),(754,215511930290262),(756,14429888659),(759,3350823),(760,11031603344631304355874),(762,19647258394225192691040270),(764,3481903),(768,842260551895662620),(769,87421711704209),(770,12986944724889504055321),(771,126458267320520),(772,3383611),(773,13355929156955450859567),(775,15436800210),(776,5111761502069281994995005567393822),(777,3350845),(778,80273610948675),(783,3547457),(784,3187015),(785,1292566082363932698),(786,8486515702034012373186),(787,14647165200672710262850),(788,224308023312470),(789,856711332602670283501880361034),(790,15052993570294320398402),(791,3219811),(793,3219787),(794,55497419007053436558229601451265015874),(795,711649014735487006),(796,9298212941231439978587),(797,3023183),(799,3481935),(800,3514703),(803,1035949424961577160),(804,8855419042361449373723),(805,247614909629780805311978291224),(806,1040455770481967239),(807,1504264402646474766),(808,1288047087694594065),(810,3514715),(812,1035908187906162790),(816,508966138031079456),(817,1558330689396105298),(819,594269253753459172555980325003),(820,3383655),(821,2974017),(823,3481963),(827,1080987619922960528),(828,1080944184179867760),(832,702641815480746012),(835,3416435),(836,1053922586415644778),(837,26296350451642499535708185),(839,173181470867516),(840,11745280135),(841,1558304301049856026),(842,32342160285460896812359702),(843,139101912760514),(844,34156139261156903793066016),(846,3416445),(847,761196308224721041),(849,8965991406122153779338),(851,183631797157902),(855,2951812335760220307470),(868,8892141389879100956840),(873,684627416971264024),(879,1080982118203474032),(886,131955757572208),(889,2730433392477196206094),(901,1008911880251703329),(904,237499880882190),(905,11142342363015744405542),(921,837749804301860922),(923,864771402066083904),(924,1292583126337929242),(925,4612172457219889520669),(926,11843593371688433352735),(927,14315123807345938333762),(929,981864992377716826),(931,1008886590141939808),(933,282282671486287045049010356255),(935,37783101187441528345591840),(937,12765709907790410276893),(938,1035951624186159304),(939,34458075464564892649193490),(941,878307482668359705),(942,14430126239),(945,15975290227836303171606),(946,1982567),(947,16309215379),(948,508966138031046688),(949,7416298266895443984529),(950,84122774093910),(951,87971601793171),(952,119860794843279),(964,56826413324833400558870668),(968,117660630016064),(975,100954604105709179537801230),(989,91282754682837882812882986),(995,133053390643369),(1006,1013428124329853073),(1012,1445724206372970556),(1017,37782510941170765608124448),(1024,111225787599529898595065903),(1026,1982551),(1028,1089997567755354306),(1032,864786795631353905),(1033,1504264404458881094),(1034,3383583),(1035,2629919),(1037,1080943082922696719),(1038,10551947470165694996502),(1039,1292568830941724704),(1040,8264979067335235330075),(1041,3383599),(1042,12986944725439260139551),(1043,8486484160886587252763),(1044,14430150803),(1045,8855446079355061403737),(1046,123709823328401),(1047,3547423),(1048,309519165923712734181814820878),(1049,62129319567377),(1050,8855419025868775497821),(1051,14206428078128464511811598),(1052,8855301932278463569979),(1054,10551947470165694996494),(1055,11142315338119512449038),(1056,133055538421906),(1057,1008911880251637793),(1058,1013406134097330321),(1059,118208171557006),(1060,118211527385238),(1062,2170378777931900061016850704842769),(1063,309514328670813196232205615135),(1064,105560633294912),(1065,19647258394216945615552526),(1066,3121505),(1067,1013428124329910414),(1068,12323393430614170148938),(1069,87971601793177),(1070,963850593868234838),(1071,37782879758955350080094225),(1072,3514721),(1073,2892097),(1074,1445708812874547232),(1076,32342123342433154566053902),(1077,1292586425543950368),(1078,1925207),(1079,3383643),(1080,2892123),(1081,34156102300112013117218848),(1082,3416379),(1084,37783101309053563839152154),(1085,1134987379708313724),(1087,539769061058762446553242501160),(1088,1139534415615557826),(1089,29319845722916825407553568),(1090,19647258394225192422604814),(1091,10403102867),(1093,3547439),(1095,127005539819670),(1096,3514655),(1097,15101296673),(1098,233653804736529),(1099,127005338452110),(1100,720663362091032723),(1102,2892079),(1104,14698602643),(1105,986406526565703814),(1106,842260551895662682),(1107,788217356300238987),(1108,842269348257251467),(1109,14430003350),(1111,3383631),(1113,3579064711052024610830),(1114,3416411),(1115,139104395993282),(1116,138546787516518),(1118,2951794321361710825489),(1119,720663362091008139),(1122,1134992872366907451),(1123,126458199769116),(1125,8486340029205837258813),(1127,15503376519),(1128,15503745190),(1129,19647110820264355939139598),(1130,133056410632361),(1132,842269899086766219),(1133,14508844000472858901004302),(1134,118211795402899),(1135,1080959577744744497),(1137,16242229462),(1138,8486340030308973068315),(1140,3481969),(1142,1135030266030686301),(1143,3383659),(1145,94905289007684416478355482),(1146,3023211),(1147,94904624852840169098043423),(1148,8302003221998886633617),(1150,11142315338119445266446),(1152,8633913992245169733770),(1153,4169401058206094327840),(1158,3416427),(1159,1080969473349263407),(1160,14020088508102268911676),(1162,10738720915),(1163,7084252354570109820987),(1164,8855301946026721869968),(1165,8043730777923791315082),(1166,1085491219483205826),(1167,87421711687819),(1169,1080987618647474320),(1170,1950091627960090650),(1171,3579082722150455705617),(1172,1013397337668722827),(1173,13577312604388260847663),(1174,133605361377430),(1175,783707158931955850),(1177,87971601784974),(1178,1008889889078911009),(1179,133055269552158),(1182,32342160285446053338234894),(1183,18136064199188913963876366),(1185,131956496572573),(1186,5111746641950376894593562957013039),(1187,13356005721448725102666),(1188,202317723607088),(1190,27808651491856696322809878),(1191,8265123235304366096417),(1192,118211795427475),(1194,29319698112917294823981070),(1195,10551803340134145040406),(1196,708169410360627974135089586208),(1197,12765709902292852490266),(1198,127008022782102),(1199,716156463458951214),(1200,1585329197751697440),(1202,3579064711052293357600),(1203,29319698112917294823981078),(1204,202317723697249),(1206,157787502682160),(1209,133605361377415),(1212,1630343),(1213,126455783997608),(1214,1562802403186180128),(1215,12765561280206010277917),(1217,563012083076792400),(1218,11677196303),(1219,1657386792527601681),(1221,12765561280205473407007),(1222,2951812335760220307473),(1225,981886983818403975),(1227,1932106369059225632),(1228,4169297444074959347729),(1229,15101083808),(1230,11946680467),(1231,16308756627),(1233,4612194984015327617050),(1234,1228851),(1235,8855491084563197567006),(1237,563013181447299101),(1241,48060594291948071934803992),(1242,19647258430245742634549270),(1243,508966136890081350),(1244,1040438177289199754),(1245,118211594018951),(1246,1504320478410629134),(1248,27505460743210812423012383),(1249,968361891486376071),(1250,102815478497427),(1252,1360122824748253201),(1253,229256563884092),(1254,1657393389933256784),(1255,14429634643),(1256,309514329630138468605683433504),(1260,157788308078652),(1261,118211594150041),(1262,240188176272882659873069162527),(1263,1089990971021230278),(1264,118210050703507),(1265,132506990485680),(1266,14430027929),(1270,100957481266341228285886534),(1271,968361891486384273),(1273,106390084321065885076029457),(1274,15503908999),(1275,29319845686869884500394006),(1276,1089990971021205705),(1277,1089998118048161993),(1278,14429085719),(1280,13614161041142954975246),(1282,127008022716551),(1283,4169450593403546238990),(1284,118209446469678),(1285,37782916796570231252451357),(1286,73148498426724169733521551),(1287,1914098568693375056),(1288,127008023060630),(1289,12323393402579375538256),(1290,8892285521011236274349),(1291,12987070831177098764368),(1292,968361891486474385),(1293,11806479192865622130720),(1294,15503909014),(1295,15503909017),(1297,11806479192865622065184),(1298,138554707181757),(1299,1558304301117038618),(1300,309519165923712737481087778833),(1301,123615100291544634567647238),(1302,1711436584052072501),(1303,7870515798429326639639263587983394),(1304,96768164479022),(1305,122407096840658888262115334),(1306,1013431425616593053),(1307,1013424278791012509),(1308,11806208973589042167833),(1309,122105197422654854925770786),(1310,1085463728873414795),(1311,37782510941170765541007377),(1312,1085463729074946190),(1314,1085463728604979342),(1315,1013397337870123150),(1317,1630361895557619754),(1320,1761427),(1321,109412398870107955571154991),(1324,10551947455322220896270),(1326,1657454962584191024),(1328,19647258443765338347929626),(1330,8633913992245169840270),(1331,15503581334),(1333,11806208973588706598929),(1334,968376734960574611),(1335,48060409819999336426815512),(1336,73148498426724169733521542),(1337,8855274904080005603375),(1340,1040438177221918855),(1342,96718677547955175890878481),(1343,87421308977238),(1344,15975150616248928559146),(1347,9298140883638609731611),(1348,71333560143779537324466315),(1349,126458200064064),(1350,131956832125040),(1351,86871082655759),(1353,202317723205649),(1355,1040438177221984394),(1356,968361341193633816),(1357,126458199785502),(1358,8855274911783164182555),(1361,864777994169081871),(1368,788217906391597191),(1369,788217906391621767),(1370,810744701695393960),(1371,87971601719431),(1372,37783101309053013345042446),(1373,864790096045736000),(1374,7084337941660231131200),(1376,7084391984856363483200),(1377,1040455773099180166),(1378,87421443252359),(1380,52594139911488624389079174),(1381,9298172442926029996188),(1383,1585329197751664672),(1384,123159598211216),(1386,1080983763846643793),(1387,1504261105521393734),(1388,1504261105521393678),(1389,968361891486474387),(1391,118208708395143),(1392,968370137823658119),(1393,968361340858089606),(1394,118209446797447),(1395,968361340858146959),(1396,968383331963191431),(1397,8043618171438351753274),(1398,8634085138376321482785),(1402,1013426478418247825),(1404,8892141388779454971934),(1405,1062978720112394410),(1408,14429937811),(1409,13087531094),(1410,1085491220020101314),(1411,118209983701145),(1412,126454441336862),(1414,1053962170175938590),(1415,9298172444576438288540),(1419,9298140884736309698590),(1420,14161494195),(1423,1135035757280059467),(1424,1482918),(1425,675620217716523094),(1427,8634085116382599127127),(1430,96768768655499),(1431,133053390684326),(1432,73148498570861897797746822),(1433,13356005721448725102683),(1434,968376734893326470),(1437,14430126281),(1438,131951059804241),(1439,1013416579323601041),(1440,226506979418160),(1441,1288055334098952214),(1445,126458200014906),(1447,133600864059416),(1449,15503376430),(1451,119860794843274),(1453,1085484071449370769),(1457,1012654900665982928595003260938),(1458,87971601817747),(1459,133601804148883),(1460,73449327879534231757643840),(1461,13356005721448725102634),(1463,7084252339176946802713),(1468,123708548259985),(1469,788217906391654539),(1470,3579078221848289452046),(1471,873794545648812170),(1472,128658095644851),(1473,1035946125822181510),(1474,10671579283),(1475,15705333939),(1476,9298140900131283918875),(1477,1504255606821888014),(1480,9298023757610624966720),(1481,190773656780860),(1482,4612095891077817688093),(1484,14429864089),(1485,13577366650333239312401),(1486,124806650757288),(1493,842272647530389658),(1499,968360791436935192),(1500,1288112509710237727),(1501,14429864083),(1502,15503605935),(1505,117658348314654),(1506,133601266843678),(1507,127008022847647),(1508,1040455773099253919),(1510,8633760842366491402264),(1512,810742502202212376),(1513,842269349196734606),(1514,1053941280395296874),(1515,233653804597265),(1516,27808651491859996669722653),(1518,1089997563459879046),(1520,126458467868762),(1521,981870484633411611),(1522,86446239585456102966550542),(1523,126456320385082),(1524,106662426919046),(1526,96218610016398),(1527,212945635287595744712930181126),(1528,1008926170479853643),(1529,1504258905759604750),(1530,128658296430698),(1534,1008905284121591904),(1535,1008911880251736097),(1536,1008911879848984609),(1537,711654509138894875),(1539,309519165923766780676683456544),(1541,810742502202146832),(1546,8855148809893817745441),(1547,133605361377481),(1549,1504242962169978911),(1550,1008893184392421391),(1551,11806425149670160719904),(1553,1771099121151472033814),(1556,8486213926217247629345),(1557,123709018071193),(1559,86441553675605619815735313),(1561,2398346971401226027025),(1564,309519165923789298674753200160),(1565,123315045737123898500644930),(1566,100954161428872561898864654),(1567,102266662338675),(1569,1288112508703596570),(1570,788217906391629969),(1571,1058442681200550027),(1572,117570471193471488694116358),(1573,1013416579524960401),(1575,1080969470195408960),(1583,864770297587687439),(1584,45639163565476566330982414),(1585,1013426477411336337),(1586,8043618171433854951451),(1587,126458870521952),(1589,309514329630138465305336471574),(1590,9298249016216269512871),(1592,34154552751076428336021521),(1593,1445717609303212064),(1594,12765583798204147130397),(1595,11585118260681968443421),(1596,896344759624742125226357907486),(1598,34156139337732941200875552),(1599,1711436584387829820),(1600,9298240005718076661856),(1601,91280983642259673844105254),(1604,8486484144393913065499),(1605,12987070839973862924320),(1606,87421711761561),(1608,9298140877039728304144),(1609,10551947470166701637663),(1611,5131929998821941100668092343787657),(1612,1288065229636452369),(1614,309514329630048393312789061646),(1615,15503589551),(1616,11585037196439035723823),(1618,8855419025868774957083),(1619,63170986269825297746886688),(1620,37782879876034095910985742),(1623,1288047087694561297),(1625,1035937327380496551),(1626,37782510941182860168790047),(1627,166029410197518),(1629,864776900026572833),(1631,226506979278896),(1632,15503589422),(1634,9298212975316300472413),(1635,16980426966),(1638,8043645193034236928064),(1641,98967926169768),(1642,10551803340134145040398),(1644,73148867537270222741454992),(1645,132502896582795),(1647,8855491099955487432747),(1648,708177872841491411418101317646),(1650,837756396002205711),(1652,12013895848),(1658,73148535495878545505796253),(1662,711652310518341665),(1663,981883686357368922),(1664,7084198295981418356761),(1667,9298239962829606887517),(1668,9298122867041077305433),(1670,1562831538096660506),(1672,1562782060006031383),(1673,126458468679770),(1674,138553901891708),(1675,8486186877131357364311),(1684,72541415948638605697663088),(1685,96768431890447),(1691,9298212957725321977899),(1694,131956831314032),(1696,1761475),(1697,8486367051903113371681),(1699,58034269170230913495998497),(1700,968370137823658123),(1703,14429634707),(1706,1927623107913670682),(1708,38884381549102805915778324874065657998),(1709,4612194984013112664081),(1710,702645114417717281),(1714,32341164021669329054728209),(1716,8855279415932480438384),(1717,118211594559689),(1718,66496823744058005491163275),(1719,1080980472493310064),(1722,127005002678318),(1723,118208238706842),(1726,14429577351),(1727,708172432674942803185632542751),(1728,623994323983066653078063677499),(1730,123314123386405014953541657),(1731,968361891486392462),(1732,309512515282083774287235506190),(1734,10588994084000791658528),(1736,96722588838692842268753952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574811 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2460488329061d 0x278c287839911c5 0xc3c116826b04e2 0x26e02480910412) (w 0x27657d85930ee1 0x22453f80fd0069 0x238c1f984748183 0x482064c425077a)) (q (w 0x3245688a2506ca 0x12404e809b0182 0x278c2ab8a4100e2 0x99c145821b04e2) (w 0x326287802f04d6 0x86c064808300cd 0x290404d828b0616 0x9ac017804904ce))) (q (q (w 0x2b4451240678a1e 0x130405f40c98b12 0x20c2148bdd002e 0x155c04e89e30192) (w 0x99c1388a4104d6 0xfcc24f409d8a1e 0x12fc046805300b2 0xda404e84250862)) (q (w 0x290413585570b12 0xa2c10d826704e2 0x9ac024809b0122 0xb40338267005e) (w 0x290410d809b0182 0x143c135802f0516 0x12144b2402f84ce 0x14e137816a8093)))) (q (q (q (w 0x200c3ef874b0f15 0x2f4c04a40678e5a 0x1b2c4e886bc8123 0x1a4a04dc6b30d6a) (w 0x31940bb409d826e 0x1540ab40bf97ca 0x200c1eb83f48183 0x32639687df0f16)) (q (w 0x236004800f0119 0x2a3c04a82410521 0x2c7c3ef410b80e2 0x42c03f8090821f) (w 0x43c3cf409180e2 0x115c3e9410b900e 0x243c1a841218e42 0x8d46954153951e))) (q (q (w 0x5ae11d8a4a82af 0x26e35f8b3d0135 0x2f120b9c7630ce5 0x5ae38f871502d6) (w 0x1ca208bc0ef022d 0xd243c5417b80fe 0x1e4a0bfc8c50dee 0xaf436441919722)) (q (w 0x6f60dd8ab6833b 0x71e0a681490e6d 0x2520e5c02d064d 0x6ac35f41d3853e) (w 0x77665d87030f2a 0x199a0efc4190f0d 0x104c61d41e3849a 0x2eda0f6c4df09c6))))) (q (q (q (q (w 0xf0c0af4205820e 0x88e2c8876482bf 0x1662112c0d10f11 0x305c25c422b814e) (w 0x1c52116c71b014e 0xf5c299873b0b22 0x28d438f872d0de2 0x144438d84b91102)) (q (w 0x1ca41168a9b178a 0x1c9a117c50f045b 0x10ac48887150b2a 0x5446c886190d3a) (w 0x143c3948937143e 0x12e438f84a1045e 0x1bc401687170692 0x1c6c440872d146a))) (q (q (w 0x8bc3aa8a9a845f 0x9161ea8808845f 0xe84122821d165d 0x27c16a8209074a) (w 0x161427485890b16 0x1a5a04fc02d09ce 0x1554273809f079a 0x20141e8409f89ce)) (q (w 0x27e2c2809f048b 0x13142888245074d 0x9162c2809f0992 0x1ef4124c57d0f61) (w 0xf244ef8cc6849b 0x1314122824d1102 0x27e04f84bd0b0a 0x9160958c030ded)))) (q (q (q (w 0x2202126c78f1101 0x1df212fc4cd0dfa 0x72a122cbe3048a 0x6543c742678afe) (w 0x16040e5426f8dfa 0x9e60cf8c7084ef 0x243c363819f003d 0x1e743a887f10f6e)) (q (w 0x1ca40ca8708850b 0x1ad44878b9a851b 0x57c26f42918f3a 0x196c1bb837509c2) (w 0x175440a85d10c2e 0x163c053415f8672 0xab62c880008543 0x12bc0968b93144d))) (q (q (w 0xae601686b50692 0xafe1f383ef0a45 0x1b62160c8631b21 0xb1636686e3035e) (w 0xb3a163c1a70e05 0x1e6c3c983d704b6 0x61c2c587a10b2e 0x1654423810700e2)) (q (w 0xb2e5bc84b884b7 0x1e4392842d0d85 0x165447242cd80fe 0x1b0c0e4872502ee) (w 0x186c3fb8815112a 0x63c08e8c070c2e 0x1c143fe834909da 0x12f425083cd059a)))))) (q (q (q (q (q (w 0xb363d884b9097e 0x12e416685150ff1 0x67c39442cd8f62 0x642169c79d0d8e) (w 0x12620c8c58f0b0a 0x1d400f42dd826e 0x1d439442e1853a 0xcc0e540758d8e)) (q (w 0x286c40b881c8067 0xbd625a872685c7 0x11ea17fc29f1205 0xadc14543039966) (w 0x13b2120c21b0482 0x3ec0c9830791f2 0xb40a88bff031e 0x1cdc0ca86808613))) (q (q (w 0xc6e5bc85da8617 0x173c0c78b0f1059 0x2ffc26c81510dfa 0x22404a432786de) (w 0xcc629986608653 0x2103c2071231 0x163400043338b1e 0xd362c280008683)) (q (w 0xd4e20684e705e5 0x181a1acc5850fd5 0x181a1adc3a30892 0x28a4354435d9ad6) (w 0x1a2461c873686bf 0x1afa1b0c87b0cf2 0x1aaa1b4c2f31452 0x1f8a15cc6bd0572)))) (q (q (q (w 0x6fc5b2436d9a2e 0xdfe0e48c4486f7 0x2a4a0e2c1c510b5 0x292c3a643818c76) (w 0x312a0f7c1eb03de 0x2ec6c2438383aa 0xe1610e89c48177 0x167a1ccc4bf09d1)) (q (w 0x1a821cec3490a66 0x96a1cec39d141e 0x36a12dc02d1582 0xb43af85950b1a) (w 0x1d7c1418c9e81b7 0x4943af4283805a 0x6646574125805a 0xa3c0928cd2875f))) (q (q (w 0x1d7c10e88d50506 0x1d7c5de832b005a 0x4045614125805a 0xe043274283843a) (w 0xa0c39b80830d6a 0xa1c1d484ff10a2 0x1c406d82f10c9a 0x4941458293112e)) (q (w 0x299c016875f043a 0x2da2041c02d0ebe 0xb9c0ce4125805a 0x1d7c0cecbbd193e) (w 0x2732141c02d0106 0x1e82195cb6b11ea 0x87c278832b0b0a 0xa2c59682350e6e))))) (q (q (q (q (w 0x36c3cd875f043a 0x87e016879d0106 0x22bc56c858f0f25 0x1e7420e8a930cf6) (w 0x36c3cd82930d6a 0x87c01682830106 0x8740418125011a 0xa0c3ce841d0ebe)) (q (w 0xb62046c02d0d6a 0xa3c44b82650462 0xb43af821d011a 0x87e2b98aba824b) (w 0xa3c1328125057a 0x1d7c10e808d112e 0x87a046c02d0106 0x9940418231005a))) (q (q (w 0x234038828f112e 0x236016875f043a 0xaec55d82e71779 0x20c016875f056a) (w 0xb43af8c9f011a 0x42408087368107 0x240404a408d805a 0x2c14224835c824b)) (q (w 0x1b743b2821f89ce 0x14543aa42318dce 0x2ef2118c50f0462 0x1d94373426585b6) (w 0xe144fa86d28507 0x135c1a78cd88517 0x11dc23d82310da6 0xb6608388451152)))) (q (q (q (w 0x1b9c16c87670ec9 0xa2e08388a90516 0x1b9c3b2834f08f5 0x2a640a386d3140a) (w 0xb64497818c85b3 0xb9e1458a99012e 0x6341738d7d0da5 0x1b4a16cca9905b2)) (q (w 0x1aa40e489c314da 0x52c6bb42d985b2 0x284a195c2d905cf 0xe06025834f8c86) (w 0xa7c0388181083a 0xcac59a814b0db2 0x1c0a589290d52 0x1bac14586d505b2))) (q (q (w 0x161c37441818462 0x139c20686990a3e 0x25fc25084af0dde 0x185c530886f0932) (w 0x1b341578a6b0672 0x1aa40c784390dc2 0x11dc091814d0276 0x41c42387dd0316)) (q (w 0x3c0c086d70db2 0xe02145c2310dd6 0x237c20e82d9820e 0x22402a86a90daa) (w 0x1bac14580710102 0x23a044c6d90462 0x2a646be81870392 0x284a145c2750112))))))) (q (q (q (q (q (q (w 0x1b345358617115e 0x61c35481bf083a 0x1bac145809506fe 0x60436b86d90462) (w 0x634145c0891532 0x1b6411886eb055e 0xa2a195c0891532 0x72436a8185053e)) (q (w 0x1bac19586a9108a 0x22454c86d90462 0x1b4c0638476830b 0x28144b982828517) (w 0x11dc06386d302aa 0x22454c818b037e 0xa2a0c0c1850302 0x2a640c281811afa))) (q (q (w 0x133427440898112 0x54467a84e88303 0x61604486dd031e 0x6c02382df17dd) (w 0x335463b801b864a 0x329a023c12912ae 0x33d435484e7055e 0x182402386cd0706)) (q (w 0xcec6c88617102a 0x1b7436d86d10dde 0x1b6411886eb08c6 0x1b9c0c280890d9e) (w 0x154a023c0010afa 0x1b6411886eb055e 0x1a141708cc08517 0x1aa4273840d0516)))) (q (q (q (w 0x1b6c3688383099a 0x1b3c36c86dd0dca 0x2f4404f81850112 0xc8a04fc5130aee) (w 0x18244ab8cd50036 0x4a46c88617102a 0x11c04f86cd0672 0x1b442be86e7030a)) (q (w 0x1bac23186dd0db6 0x22436786d90462 0xe0a00dc6d70002 0x1b3c0cf86a90dba) (w 0x11e36c808902a2 0xd7a04fc33b0b41 0x139c377840d15ea 0x163437482a10b0a))) (q (q (w 0x1b5c36c86dd0ae2 0x6c11886eb008e 0x11e2ca86e88037 0x17540c2c69d1222) (w 0x12fc06e815102ea 0x1b3c11886eb125a 0x29c250801b0112 0x21e4023428b8dde)) (q (w 0x128400d82310dd6 0x3642023c6ef0dc2 0x3740ba88150c2e 0x1d9437383b708f6) (w 0x11c25f84b902a2 0x8c437586dd0516 0x11e04486cf0db2 0x1b746c881850c31))))) (q (q (q (q (w 0xa0c37784a10dd6 0x1b6411884bf02a2 0x277a0c2c01b0112 0x1b3451a84c70792) (w 0x1b740c286e10256 0x61602380890d9e 0x2d3a145c4bf014d 0x22436786cd0256)) (q (w 0x11e02381850516 0x11c1a4828b0d99 0xa0a0c2c6ef0db2 0xd24366818519ea) (w 0x1b6436e86ef008e 0x22044fd8282808f 0x29c02384bd0dba 0x6a023c047097a))) (q (q (w 0x165400d41858b16 0xe0c1ce86cc8507 0x1b6411886eb0dba 0x139c20681850dde) (w 0xa2e14186e9008e 0x281c1eb85970dc1 0xa2c35482af00ee 0x1bac14186e90a66)) (q (w 0x22436786d90462 0x139c20686ef0036 0x32ba00dc047030a 0x10da023c077137a) (w 0xb400d408987f2 0x128c252873e830b 0x2adc5b289b28463 0xdbc1628cfd031e)))) (q (q (q (w 0x181a141c9350dc6 0x2145c3950736 0xc6c2d242c588a2 0x5440c9878f031e) (w 0x15c457a432b97fe 0x63c116871b09de 0xc6c0ca8326845b 0x63c11681950dfa)) (q (w 0x8b65ff81510326 0x10c418dc18f09d9 0xcaa193c19317fe 0x1b62116c327045a) (w 0x36043ba43278506 0xd7e4d3872c8657 0xdbe356819b0d51 0xdbc0d8819f0d9d))) (q (q (w 0x4dc19d832286df 0xe1619d83248703 0xe7620d886b195d 0x21e1c07f0e35) (w 0x156417843c5889a 0xf7e2b5800085e3 0x11521f3c5630001 0x15b400043ef8ab2)) (q (w 0x10de2ac85988847 0x2220c5710001 0x15644ef42ef85de 0x11364cf80008893) (w 0x27e2228c55913f5 0x1d9c00044558ab2 0x117e2b9800088af 0xee2232c55914e1)))))) (q (q (q (q (q (w 0x156450643b98ab2 0x11c62ac849c88db 0x238a23ac55918d9 0x1a8c000447d8ab2) (w 0x12562ac87c6890f 0x235224ec5591661 0x29c00044b58ab2 0xf562ac83d4814f)) (q (w 0x225dc5591081 0xa84000416b82d6 0xd661ac80008543 0x20c8c1910001) (w 0xd6c00044bd925a 0x130e5b3800086b7 0x2263c55919e9 0x13d4000419d833a))) (q (q (w 0x87e10f8000899f 0xbf2000c22d0001 0xb2c416422d9022 0xbf641c87868597) (w 0x2e62032ca1f00c9 0x6d468044d7960e 0x41456f82e489b3 0x138e33b83ee85cb)) (q (w 0x2b8a172c08b05c9 0x51e17281470296 0xb961728b0115c5 0x51e17281471a91) (w 0xb9615d82b50021 0x7c2277c13b114d 0x7c657088ab114e 0xf5c61481730a4d)))) (q (q (q (w 0x1f5c3cc87830e4a 0x1a3c19041738afa 0x1a6c2cf43218aba 0xcec190852511de) (w 0x165c2c487830ffa 0xc862be802d0f32 0x35240b980dd0939 0x135c003800f00b6)) (q (w 0xb411a825304a2 0x1f8c253859c82e7 0x1ff41d083fb0c4a 0x1a6c0b9858b0a8e) (w 0x1f5c1eb852711de 0x15f423e87b10642 0x14c411a852b04d2 0x56a0b9c52b17ea))) (q (q (w 0x9a4128821d096a 0x15120adc1730a56 0x9a40ad858b0a1e 0x1be20adc1730a56) (w 0x5f20b9c79b0802 0xd342a2851708be 0x56e134852b02b6 0xa0a0becb21187d)) (q (w 0xb43cc4251836a 0xf3c08f42538afa 0xd9a134c0f51102 0x22bc023426b84d6) (w 0x272c30c4283902a 0xd9e25f80a68643 0xe861b384411609 0xf921e7c2830c2d))))) (q (q (q (q (w 0x93412f800d0356 0x1b721fdc4c9074e 0x10063c786fd034e 0x340098d470f59) (w 0x13262bf80f0896b 0x2b6c48f89c30e6d 0xc9c3ca84d909eb 0x1324266818f0e16)) (q (w 0x136450c893489b3 0x1334264802d0e16 0x6d416344d9831e 0xb1c5b78794858f) (w 0x10b435a42c7864e 0x1be436c824d034a 0x10b626c82c702a2 0xb1c21683b11ab9))) (q (q (w 0xb426c81510802 0x136601681dc885b 0x63c1cd82690991 0x131401683fb1856) (w 0x64a134c42d09b2 0x932134c269005a 0x97c1178195005a 0x656134842d16f2)) (q (w 0x6560ca802d17fd 0xa7c4088ac50e6d 0x106417f422f84ea 0x92e12582f0849b) (w 0x643a381b70e6d 0x2b0c2ca82f0836f 0x2f2212fc21d0116 0x92e12f821d0496)))) (q (q (q (w 0x97e0bf89170f41 0x1a4211fc25d047d 0x7541cc42698212 0xfee6a387468737) (w 0x10b640e81370e71 0x1dd20e6c1cd1ad9 0x1e2a0bfc25f02fe 0x2dea12fc7df085a)) (q (w 0xa2404a44c58372 0x13261a383748513 0xb761c6838b05b9 0x65e1c6838b032d) (w 0x1bea26cc34d0f7d 0x13de091812d148e 0x136227cc5810f45 0x1eba27dc7b3128e))) (q (q (w 0x1dda27cc50f09f2 0x21bc34d82ad013e 0xd343df8197094e 0xccc3d3802d0f1a) (w 0x29c10f45198f56 0x143c19983870a47 0x12227cc51909f2 0xe243d5841904a2)) (q (w 0x1edc016878d0716 0x13ea024c6db09f2 0x13e43db838f0716 0x1efc11a838484a3) (w 0xb43c6834d112e 0x1d8432b85bf026e 0xb74329863f1836 0xab43bb83330f4e)))))))) (q (q (q (q (q (q (q (w 0x139a1c2c38b0712 0x1ebc2c087a3014e 0x10143d5840d070a 0xb74329863f1026) (w 0xccc3d3838b0712 0x13e43db82ad0eee 0x6e40798182870b 0x1bec42387a30092)) (q (w 0x22d424c8c750246 0xe243d588130c7a 0xab43bb838d0716 0x13e43db83330f4e) (w 0x1e9a024c3850e32 0xab43bb833309ee 0x12602483850e32 0x194c337834104a1))) (q (q (w 0xe341c580490932 0x2a4a024c3330f4e 0x2dec49486b711be 0x61c5b281030c2a) (w 0x19ec016878d037e 0x4b437d8123115e 0xb7438c838d0932 0x1c4205863d116a)) (q (w 0xe2427c87b70092 0x1ddc19987a70716 0x65c26c4183855a 0xccc3d381830f56) (w 0x1c4205863d116a 0x1261c583890092 0x162c3bb831f0ac1 0xe2c3d384990a52)))) (q (q (q (w 0x1ecc024838d071e 0x243445a85870b12 0xe24205863d0d0e 0xa7416c41838716) (w 0x113c30a8d490ec2 0x60c3df84a70f4e 0x106c13d84771afa 0x1c40c781bb0d6e)) (q (w 0x1e341c58847030e 0x18520c1c107005a 0x4ec09c831315be 0x1e8a0c1c183020e) (w 0x1240c181978afe 0x15fc02441838f56 0x27d40388b3484a3 0x204c14f86430096))) (q (q (w 0xb43c6838b0712 0x9ee0a38761020e 0x9ec16cc50f0f6d 0x204c2688d9084f7) (w 0x1ddc19c850f0f6e 0xe1c1c5838904f6 0x15f43d782510f46 0x1e340c186fb035e)) (q (w 0x60e02487ab005a 0x1240d7c57d0f5d 0x12c14f82d884f7 0x306c03f864305b3) (w 0x60c38c838b0712 0xb7613d802d0f1a 0x68c1c5838904e5 0xb43c681830e32))))) (q (q (q (q (w 0xb7616e80dd0f56 0x1c43db8a450d6d 0x102c4098077063f 0x1eac1c583890c86) (w 0x1d8410e81830e32 0xc7a1c2c27b05ba 0x101420588130836 0x1eda18fc38b0712)) (q (w 0x1adc1498a451292 0x1c640388077051e 0x87418f88af0cf6 0x1eac16e876104f6) (w 0x374533428f8306 0x68c1478179063f 0xb43c681830e32 0x9ec16e87610f56))) (q (q (w 0x1e320c1c385105e 0x37413dc02d05b2 0xe24205864304e6 0x41c0cb428f8716) (w 0x190c147871904f6 0x1241c583890816 0x41c12887a284f7 0x1c6435b81c90316)) (q (w 0x9ec038807f00f2 0xc1c35b42518306 0x1bec18481ab020e 0x1e341c384e9098e) (w 0x60c0c78049005a 0x1240cb82510357 0x65e02481af0ec2 0x65c02481470495)))) (q (q (q (w 0x8740be80488497 0x6ac3d14251832e 0x19cc30f8d910afe 0x1ecc28787b7128e) (w 0x1e341c783870716 0x6ba0d5c049005a 0x2ae20d7c04904a2 0x70c14984c706a6)) (q (w 0x2cb43db86fb0122 0x1e9c28783490022 0x6ac30a85131642 0x1c642cb87bf0f66) (w 0x162c2ca89e113ea 0x1ebc3d1821d0496 0x1e341c3857d0afe 0x65c0c18049005a))) (q (q (w 0x4d40bb4049835e 0x37c5b1409180f6 0x6ec0c541838092 0x292a0cbc07118be) (w 0x18fc3378c1b0a02 0x1e520d5c3d70ca6 0x1e3c0b9895b0742 0x1e820d7c717026e)) (q (w 0x8ec0d781c3869a 0x2bd427341af8a3a 0x356c3ca86b50497 0xd341ad87a112b6) (w 0x2a2c05381af0f3a 0x1e3c38b81370356 0x8ec2e38799091e 0x6ec27a41af87ae)))))) (q (q (q (q (q (w 0x14740b98d5b0d6a 0x16040e581c30476 0x6bc2e38799063a 0x247c39b42518f3a) (w 0x171c1a6427b837a 0x1e5425382ce851f 0x72c08383a1032e 0x65e3cc878f0b02)) (q (w 0x5ca13dc60304f5 0x94414787a1032e 0x8ec2e3851d063a 0x155a0cbc1af07ae) (w 0x5cc0e141af885e 0x1e4a0b9c51d0476 0x207c0bb41c38b26 0xa3e1f5878684a3))) (q (q (w 0x1c2c0a8838306dd 0x32e22580ca85b3 0xb76269845908ed 0x1c5a183c62302e9) (w 0xdbc36c86b50332 0x1c6c3ad86dc8333 0xdbe00b84b48693 0x2b221c2c137060d)) (q (w 0x4e400780090c06 0x247c43d413981fa 0x201a1c3c603037a 0xadc50a4389869a) (w 0xdb61b687c88717 0x46a0b0c64302c1 0x25208dc0d103a2 0x8a4059438d911e)))) (q (q (q (w 0x187c2df837706ea 0x15fc45087cc8167 0x2b643ff438f8666 0x4b416d89248743) (w 0xa3c187866505fa 0xbcc04784e107d6 0x6343f38709106a 0x714646818f0382)) (q (w 0x3c00481650ede 0x221c075838f0fb6 0x87426140eb81d6 0x20d40d484de82cb) (w 0x6ee0dd8c448353 0x71625388651435 0x6a2147c18f15b5 0xb120d4c7e71056))) (q (q (w 0x2f1c69e440581fa 0x1132205c139080a 0x102c225c7cd0afe 0x6a44e78c748817) (w 0x6a638487db0fce 0x31c533808f108d 0x2422b84771a7a 0x30ca004c0fd001e)) (q (w 0x5941a0809519be 0x243e68a8d0afe 0x69c18e82fd0d8e 0x1bac384802d0f3a) (w 0x2452004c0eb0816 0x21840d480090392 0x3f417e8d550caa 0x4b418e80eb005a))))) (q (q (q (q (w 0xe3c3ed840b0e12 0x2458087868013 0x3bc16240098896 0xe82075c7cd011f) (w 0x1f6c2768341081a 0x1dc64c85d90c7e 0xab43248c4b0d8e 0x24394838f002e)) (q (w 0xe22096c02d0f3a 0x2eec54641a78676 0x69c1d58095177a 0x1ca41c787870c92) (w 0x75c3ce818f0012 0xbbc09681d50d8e 0x2ef404a412d855a 0x1b1c1d58094834f))) (q (q (w 0x1f3436f838314ce 0x3c00b857f1a7a 0x1e7409680090e52 0x1e1c324833b005a) (w 0x1e741c780090e52 0x15fc09641a9805a 0x75458087cc83ab 0x1d412841a98352)) (q (w 0x1d6394809511be 0x8e42d483530075 0xcdc0a985b10b8a 0xeac17c83190bb2) (w 0x25446f8075185e 0x1fc43a880ab14ce 0x1e1c016879d0fb6 0xe3c00487290c92)))) (q (q (q (w 0x3c36f86c70dd6 0x13340968d3d0092 0xe0c0d488070b16 0x4b400b857f0f9a) (w 0xec0e884e88077 0xee0d48807099a 0x5c03ac18f1895 0x24016803b05a6)) (q (w 0x3c36f8d4e8077 0x1f3421f8b948157 0x1c243ed88070156 0xb43ce838f0e52) (w 0x34f2055c0090076 0xe3c00b888108a2 0x2ae055857f0f9a 0x1f3400b88290496))) (q (q (w 0x103445e412d8afe 0x11ec05583a909ce 0x1f3436f812d0d8e 0xb43ce828d0afe) (w 0x1ca401d8ca5001e 0xe22055c38f0012 0xe3c3ed80010902 0x3ac01d87090012)) (q (w 0x292a075c02d0156 0x60a096c3d70a7a 0xe220a9c1750122 0xec39487090ea6) (w 0x2ac1a087ff0012 0xe320d4c38f0fb6 0x5d403f80dd05de 0x6a432b882f14b2))))))) (q (q (q (q (q (q (w 0x1ca465287090fb6 0xec60a80ab071e 0x3ac22b8a8d0012 0x3bc23b403b8156) (w 0x3ae02485b28157 0x189a0d4c0490b69 0x12439f41d58092 0x8e6024862c83af)) (q (w 0x16a2162c0490bc1 0x1242d642ef8092 0xcde024863485f3 0x28aa1c4c0491465) (w 0x12429c438d8092 0x102e0248c3a8743 0x14ea21fc0491891 0x12400f444b8092))) (q (q (w 0x123e0248d84803f 0x192a010c0490041 0x12423f44998092 0x7b602481ec88ff) (w 0xb820afc04902bd 0x12411842e18092 0x12602480ba8463 0x72a05dc3410ffd)) (q (w 0x5c412244b5863a 0x6860d0839c848b 0x12d213dc02d04f5 0xeac3cd40398072) (w 0x1bc21cec7270d8a 0x47638b872d023a 0x29a25ac57d0ff9 0x130e0b880390afa)))) (q (q (q (w 0x108c00389bb1201 0x108e1a08ae50436 0x32621c83c50191 0xf160878b890de5) (w 0x22e2084c10908f5 0x152c08487d10b02 0x2cec21a410992f2 0x150c0648b05142a)) (q (w 0x2a2403882a106b6 0xbc16c8a41147a 0x440028243056e 0x117c22b8be919b6) (w 0x1f04156810909ae 0xb43d085810fa2 0x2c644bd402f8ffa 0x154a064c5170c1e))) (q (q (w 0x4ec0bf41099402 0x87c01c42a18296 0x1cb43e087fd0986 0x8a412c8756856f) (w 0x9661a0802e8453 0x262c15b84a11125 0x1f7c3c5810f0356 0x25469b88030ffa)) (q (w 0xab4396834104b2 0x5fc543884c8357 0x1e8414e878b0e1a 0xade0df83f6853b) (w 0x142214ec7c1053a 0xe1c250870d02fe 0x6ac14e86cb09d6 0x200c12c80951a6e))))) (q (q (q (q (w 0xab43c5802d0682 0xdc436b41ab8fbe 0x269c17a42598e2a 0x2cfc375429d961a) (w 0xb4c0d1819b0fce 0x1e7439487b9051a 0xcfc13185a28337 0x1dd40d1871484c7)) (q (w 0x1cb40d187a0851b 0x1db41a483848347 0x2c0c591863701ba 0xcec2bf82d3805a) (w 0x164c2c3874310f6 0xb4143873704aa 0x7cc1c881f7046a 0xd0412a42d98e66))) (q (q (w 0xe440fb82d9050e 0x15fc581425583e6 0x20dc06e847885b3 0x11ea17ac391072a) (w 0x83417a83490eda 0x15fc42e83c311a2 0xe441438095005a 0x217217ac63703ee)) (q (w 0xb6417a433f8afe 0x7cc12a82ad046a 0x954111865884ab 0x129c435883c8447) (w 0x95411e865885b3 0xd3419d887a85eb 0x217423b82d3011a 0x19641ca85810afa)))) (q (q (q (w 0x95411a82230e66 0x2360f982f50e86 0x87461f41f3802e 0x184c0fd834a8447) (w 0x129c252848f0092 0x18840eb41fb81c2 0x102420383b507a6 0x7ec270865b115e)) (q (w 0x4441bc8375054a 0x24441e817901c2 0x122c244861f105e 0x25a20fdc41916fa) (w 0x129c2a982a50896 0x19943428ad909c2 0x122c24481fb0c86 0x112c2a841fb8832))) (q (q (w 0x956321868515ae 0xc5c088881d0695 0x187c417837706f2 0x174c0ba425584aa) (w 0x60c0d481310aa6 0x184c1da825503f2 0x1294118848f0c42 0x122c24484a70952)) (q (w 0x7ec03e807b0832 0x138443883d883f3 0x33405b85d684ab 0x33606f80ea816f) (w 0x24ac244848b0895 0x19943428acf09c2 0x106403f829f003e 0x30f456a840885a7)))))) (q (q (q (q (q (w 0x1e4c09b877485eb 0xe1e17c85cc8697 0xace15a82b31085 0xd9a15ac1850dc5) (w 0xe9a1b3ca3508aa 0x63c08f43b5876e 0x63c0c58025020a 0x29c2744025820a)) (q (w 0xb40c789c31802 0x11c40c343b7804a 0x3004082847909d2 0xb40c780850062) (w 0x69437c4025804a 0x62a0d2cd5d0d6a 0x96082818f004a 0x960128333076e))) (q (q (w 0x1dfa082cd430fc5 0x9c23d428d851a 0x312c0cc40278056 0xb4015c18f02a2) (w 0x47a1dbc025001a 0x63c1db80f981f2 0x9c07c411f804e 0x47c0c7802d0e16)) (q (w 0x135c3854025804a 0x68c3f54027805a 0x5b406a826a81f3 0x224a08fc063039a) (w 0xb2a0d1c027097e 0xb40a881930026 0x9ac185863684d7 0x9c012802d0346)))) (q (q (q (w 0xb405581508347 0x9c0d18399089e 0x63c6bb4027831e 0x9e01380251146) (w 0x55406389db058d 0x1e6a055c027005a 0x2ac0c3415582e6 0xb416380f5031e)) (q (w 0x2ac040818a8157 0xb416380f503ba 0x68e05c80ab831e 0xb4012828f036d) (w 0x300407a818f117e 0x2ae05581a3005a 0x29ba0d1c36709d1 0x1ae445589db0362))) (q (q (w 0x118c1ca80130f1e 0xe9a0dbc025005a 0x3d44ed884908b2 0x6160d2818484d7) (w 0x13a401681a304d6 0x6120d2c18f036e 0x15448d4185805a 0x3d44ed8857030e)) (q (w 0x132c0d240f5830a 0x3d418d818f09d2 0x3d60558027031e 0x63c6c3818f13dd) (w 0x61e07f88dc830b 0x1524418852f17a9 0x7fc43d8679053e 0x23439982030402))))) (q (q (q (q (w 0x2540c3873703ee 0xec40c28071010e 0x1034012802d15ea 0xc6c5ab8d410862) (w 0x23607a80ab004e 0x2340c7800f13dd 0x2ae184808d81ea 0x1d60558d4100e9)) (q (w 0x1cda055c0ef0235 0x3d631b8019033e 0x4c013818f0345 0x64c01280ab01ea) (w 0xb404680750332 0x274119849280eb 0x2b5c1eb863d116a 0xff42a083ee8237))) (q (q (w 0xfea0c2c3a507f2 0xb7441480d7039a 0x940c78185074e 0x1c2c07d884317fe) (w 0x143c2194185805a 0x61406383ef074a 0x166c08d8aed0682 0x9c4a7828d081a)) (q (w 0x941de83910752 0xb40468075078e 0x31c64b411b8872 0xd8c00841858232) (w 0x18f445a862b06ca 0x161c5768ad707ae 0x3e40c283fb00c6 0x63c21c869f0236)))) (q (q (q (w 0x253c4218bff081a 0x941c883a9004e 0x23403a870b01f6 0x1c2c07d8477005a) (w 0x2794046802d00ea 0xb404680750e16 0x1c2c1a4802a80eb 0x46e07d849c8057)) (q (w 0x29c323803f0232 0x1c2c4218bff004a 0xfe016818f09da 0xf5208dc0250235) (w 0x3444a884770ed6 0x210c5ff811b01de 0x63c276802d0e16 0x46e013808d00ea))) (q (q (w 0x2a405180c1023d 0x3ec23d83bd0796 0xd3404783fb00c6 0x9c012803f0236) (w 0x13b4385884317fe 0xb4046818f00ea 0xb0c04a4027943e 0x9c276870a807f)) (q (w 0xb40c7808d00ea 0x59a03ac2ad004f 0x11da046c0d506aa 0x35c2cb80fb07de) (w 0x8941fd814302ce 0x940c7806b06ae 0x210c5ff870b004e 0x1a7a035c075005a))))))))) (q (q (q (q (q (q (q (q (w 0x234008884301f6 0xb43858bff0286 0x1d6035818f004e 0x23400a803d022d) (w 0x63c03a83fb0282 0x2ffc3858027004a 0x1d6035802d1086 0xe9c00a82e90195)) (q (w 0x3bc068876b007a 0x1b41fd81190282 0xdbc035807500c6 0x63c3858bff1086) (w 0xf60138025005a 0x318a035c26f0e35 0x118c1e8818f12a2 0x18dc59f830a80db))) (q (q (w 0xb423183d100da 0x3d2036c03d004a 0xb403681930156 0xb4015803d004a) (w 0xc242cb81a28057 0xf4013818f09da 0x9a015c02b0026 0xf6015818f05ce)) (q (w 0x940c78a6d15c5 0x9601e802b004e 0x5ba013cc1d0241 0x10c06c80a500aa) (w 0x28ea015c007001e 0x3746aa403d8712 0x1d6120809480db 0x1f4a046c3610129)))) (q (q (q (w 0xe3c33c408f9042 0x2e0058ac28147 0x22ca054c5810209 0x1e4a055c46908de) (w 0x142c13e40c19926 0x9941c040cb84fe 0xc7c40e85d510ea 0x18a206ac09501a3)) (q (w 0xcd44a480d308fe 0x129447486171b22 0x27dc4b385d9102a 0x106409b84ff103a) (w 0x13fc3a58b5281af 0x41627e854e81df 0x138208bc3410f35 0x7b208cc40f0966))) (q (q (w 0xc5c2db811b891e 0x28ec442411f8232 0x48618c83170426 0x4640a0c04903d9) (w 0x48450d861d10c2 0x60c17c80eb0bd6 0xeaa090c33b01c2 0xa1c04a41438676)) (q (w 0x5be239831282cf 0x17644b805d1201 0x299c0af80dd12ad 0x7a0c2c129096e) (w 0x61e04a807f053e 0x64e0f487130ea1 0x2f620ccc6910129 0xcec3f4419f8952))))) (q (q (q (q (w 0xafc29a854c8347 0x6de1908374834b 0x1e4a066c0e10199 0x4220e6c7a10b12) (w 0x2520f4c29f00fe 0x173c36141f784d2 0x19120ffc7e30dce 0x8a20d4c4450352)) (q (w 0xc9450d8a23015e 0x205443a86170702 0x80609b833b0baa 0xf120afc15f02ed) (w 0x32dc00f421380fe 0x15dc11142259116 0x21d42af88f68453 0x324c1eb85d507ea))) (q (q (w 0x5c43c387ff02f6 0x8a404a85870832 0x452114c50f15aa 0x185c2a785df0cea) (w 0x20543428319062e 0xa7c1a8801f04a2 0x88c04a8c1d12b2 0x287c5fe82b504ae)) (q (w 0x1dfc28981710aee 0x1f9c04787e10e8a 0x143c11487e70822 0x7ec126411584ce) (w 0x1fc3c087870dae 0x9062ba84488453 0x176431f84090752 0x118c27f82291926)))) (q (q (q (w 0x44a114c07f143e 0xa7c16981110476 0x1f6c12b82ff08a6 0x1d043ea8cff0dc2) (w 0x166c03f82290efa 0x44650f85770a26 0x4440478587004d 0x5c42bb8223012a)) (q (w 0xb7c05b402784ce 0xbbc0a980d30886 0x129411882390092 0x1ec03e825503f2) (w 0x2de24581fb0912 0x9e2878115004d 0xcec06889851939 0x2b5420c88070f0e))) (q (q (w 0x34439e8d908223 0x1f4c3f587e70676 0x327a08ac77f0f5a 0x61c0fcc5530526) (w 0x1384332865f11d2 0x1df43c58787094e 0x26120c3c7810e62 0x201c0fdc2d901a2)) (q (w 0xc7c4b342238fb6 0x2dc50f86ee8453 0x3443fa87590452 0x93609b846309fe) (w 0x25414f896d1925 0x1f40bc424d849a 0x946099838d0306 0x123c1288c4314cd)))))) (q (q (q (q (q (w 0x1f543a08a1f0dc2 0x25414f874e84a3 0x2184412811904a2 0x364430b861d102a) (w 0x9343d487df0676 0x44413381870446 0x9e2878027022a 0x34404a874b0175)) (q (w 0x106405dc4ff100e 0x141a088cad503be 0x197434e8a2d01a6 0x129c235862909c2) (w 0x1e04398878b0f0e 0x8c20c3c4ff02e2 0x27dc37787f50916 0x37407d8c6b12ce))) (q (q (w 0x7ec4014223826e 0x160c111834101de 0x2742077c46309fe 0x2612068c0d103a6) (w 0x72c23480ab0452 0x1d643e080ef01ae 0x2ec09b80d10fea 0x27344f640ab830e)) (q (w 0x2ee31982c50782 0x1f40eb843f02e9 0x17940b0848308d2 0x138408c84b10176) (w 0x22bc4748861104a 0x186c30e861f102a 0x1f6c19d8d910c2e 0x1ea43a087d50fbe)))) (q (q (q (w 0x45408880ab0efa 0x143c013834d09fe 0x138442a84d4804f 0x75433a812c8157) (w 0x1754251855b121a 0xf5c40e894d085a 0x145413483bc8177 0x24f403f809508f6)) (q (w 0x156c09640d1826e 0x35e45a890d013a 0x17540a984d70dcd 0x75411c867501ae) (w 0x2ec06e80d10946 0x11f45fa87ed0e92 0x104c09b854b0afa 0x15dc55a40bb881e))) (q (q (w 0xfb404a82c317da 0x1abc361807100fe 0x2fd43d883d7131a 0x2f9c05d81370afa) (w 0x80a05dc59b0b0e 0x10dc1978c470bd2 0x1b0c04a849504d2 0x1ec4061807f0526)) (q (w 0x68c038857d1446 0x32d42538c9d0396 0x2f9c09b84b50676 0x2d6c55a40bb8176) (w 0xbbc51740d18a2e 0x140c1d9869d11b6 0x35e5a182730baa 0x4c406b80dd059d))))) (q (q (q (q (w 0x254672893d026a 0x1e1416483d701a2 0x106c359834108be 0x1e0c39887810ef2) (w 0xcc1ad878b094e 0xf206bc171069a 0x170400f81770766 0x1cc43c0817119ca)) (q (w 0xb0c068403d905e 0x117c3c281630d66 0x28b401e80950682 0x196c32e88af0d3a) (w 0xd6c06b84e10cca 0x1e0c3bc81710066 0xf61a6878b094e 0x84c649850105d9))) (q (q (w 0x200c01780951a6e 0x35e1a683410ffa 0x145c60586b90715 0xb0c1e880d081df) (w 0x47a068c45f01de 0x1a7432d831904c6 0x1d343f786e910ea 0x24f42ea881509ae)) (q (w 0x25403f8c931b12 0x129c09b80c301a2 0xd12077c1cb0682 0x31ac270811181ba) (w 0x72c1ad80ef081a 0x35c19d8cb5094e 0x9c05d803d026e 0xf40138be0807b)))) (q (q (q (w 0x22143218bf28177 0x34206bc07f044a 0x342077c40d0836 0x1ea435e8115885e) (w 0x4c61e78a22825b 0x14e09180530489 0xfa430b8a3910fd 0x30c40a83ad0912)) (q (w 0x5dc45e89550d5e 0xa8c15480d900a6 0x25c03b81e50262 0x135c37080ef025a) (w 0x117c3ef877d02e2 0x3ec062405388c6 0x1f543a0811f0dc2 0xe1c1c68140818b))) (q (q (w 0x23f40578133041e 0x20544118b4302ee 0x31450d884f0c2e 0xa5405986650232) (w 0x1fc11d85f50532 0xd6c22b8053012a 0x1d043eb8463014e 0xd343ef833b0faa)) (q (w 0x2ec1a087d90efa 0xd34019803d004e 0xf601381710176 0x11ec24c83bf0779) (w 0x161c25a40538092 0x34f414f8b40815f 0x31aa05dcc93102a 0x31620c89610222))))))) (q (q (q (q (q (q (w 0x2bc19d84a71a7a 0x272057cbe7026e 0x2054437881d13fa 0xefc1de824081b3) (w 0x196c56780b70932 0x277425184a501b2 0x1fb43a4841907ae 0x118c2be8d3d17ea)) (q (w 0x129c4ee40b7826e 0x2dc3fe841907ae 0x2f9c2be8d3d17ea 0x2ec04a40b784d2) (w 0x9c0578be7016e 0x2f84013847d007a 0x20bc23040af804e 0x2de32d88af0cca))) (q (q (w 0x5c4672829f0211 0x32d468a40bb8f0e 0x4b605783408223 0x1e2c098c4a70661) (w 0x4d63c38785069a 0x176421c863f10b1 0x14a0a0c81d04be 0x196c567814101ba)) (q (w 0x1d643fa846301b2 0x129403d807d0846 0x10644ee86af0946 0x4dc401810f100e) (w 0x1374688869480a7 0x31409b81710ffe 0xd34029833b094e 0x1fda029c135026e)))) (q (q (q (w 0x32c61e85030e96 0x1fc2ec85f90c7e 0x4d402980951926 0x72c1a6811080a7) (w 0x9c096813500a6 0x5e2029c0af007a 0x1412062c33b13b2 0x19ec05986690a42)) (q (w 0x108410889b70d0a 0x3ac0eb85ed075a 0xa9415581e9087e 0x32e09781330d32) (w 0x19ec07084210931 0xbd407488af018a 0x316231807d0766 0x196c07d811f0dc1))) (q (q (w 0x5d44da8815082a 0x36619d87d50e82 0x12641df89790779 0x1ec567804908f6) (w 0x10546aa817710c2 0x31406580d901ba 0x12c434c82ab054a 0xcec05585330966)) (q (w 0x1df4231834d0fbe 0x1d043ea8ad50fb6 0x344c1a087d90fae 0x9c01e80af00a6) (w 0x9c6338340807b 0x105c0734049807a 0x27042db82b10472 0xc6425684ab046e))))) (q (q (q (q (w 0xb8c34a8307062e 0xcec3e987e10e8a 0x194408a86be80a7 0x135c37180530402) (w 0x1f843d6877f04ea 0x152c3f2808f0fa6 0x8041c2405388c6 0x14c04a89590476)) (q (w 0xd6c1a687eb0676 0x1f4c3f0877f02e2 0x14e3f182770fca 0x27041c082ab0169) (w 0x10b42ea823710ea 0xcec40e82e3060e 0x27405881a880f7 0x20f4048865500fa))) (q (q (w 0x1ec06e82011aaa 0x1fac19d88790956 0x118c3f08745069a 0x1f9c13b8bf10fa6) (w 0x1243f28c6700a6 0xf43bf87e3011e 0xf62c98027804e 0xa1c0fc83a9049d)) (q (w 0x200400f86848093 0x1e040248095053e 0x128424f40498e62 0x24040b7805b0662) (w 0x874143889700ba 0x1240388ce5012a 0x1e1417885890f16 0x77c3c38171007a)))) (q (q (q (w 0xccc13380270a1e 0x57c3844049804e 0x9a03eca9d00a7 0x5fc160408f8b12) (w 0x24625084c112c2 0x154c3fa82250d09 0x2ae03f829f0e9e 0x214c24f807100b9)) (q (w 0x1c2414981450982 0xcec0c28b2d01ba 0x1fc445c86790626 0x144427f838f0ea2) (w 0x177423b40af843a 0x2c620c84090c86 0x1c444b805d1ab1 0x5bc05780910162))) (q (q (w 0x87413482870752 0x1f2048c51105e2 0x1d440b884a10982 0x341c029407d8fe2) (w 0x1fc43a88171153a 0x28c36f88ce80a7 0x9c4104802a8147 0x111c6b784030a8a)) (q (w 0x5140528059093e 0xae003804300c6 0x482021c16f0a19 0x10c106883701be) (w 0x1bac0158073093e 0x28c022814509ae 0xa4c487807d00a6 0x22e466f833b0bea)))))) (q (q (q (q (q (w 0x144c27f87510fe2 0x25403f851105e2 0x143c047803d0122 0x2aa015c0270092) (w 0x24404a802b0832 0x23c2878049004e 0xa1c046402b807a 0x341c88013002e)) (q (w 0x23c01e82f10056 0xccc133850f0092 0x23940af402b804e 0x5c43f687490e0a) (w 0xb0c0ad81ae807b 0x10e3618659147a 0x11dc06e81a10afa 0x126250839f0936))) (q (q (w 0x2f2029c4470c0d 0x127c0b68169060a 0x1661ee814500d2 0xf601e84b70e09) (w 0xe9c04b81e500b1 0x16632c80530086 0x16402180770079 0x15f402981710ffa)) (q (w 0x2f9c13484d70092 0xac2c485151142 0x11f401580c9004e 0x14c1dc403d8056) (w 0x1b9c18b81b68087 0xefc205806501a6 0x14cc34c81270086 0x1fb42c487fd0676)))) (q (q (q (w 0x2fd469e84190e92 0x9c5f3857d0b26 0xac23e803d0056 0x9c199802b0492) (w 0x164c640859e8057 0xcec6c886190d3a 0x1dfc01385890fd6 0xac3d6850f0fce)) (q (w 0x9c199802b18ce 0xae1f9860e804f 0x11dc23d84470769 0x29cc54986b2807b) (w 0x12fc24f40438f0e 0x4a43d486fd0093 0xe4c1ca8123026e 0x1664f987fc80a7))) (q (q (w 0x1acc3c589f30f0d 0x289c3fb40638efa 0x252034c7d71912 0x86c04a4073842a) (w 0x22e045809480fb 0x252046c2bd0129 0x21c04a408f843a 0x24615d8094810f)) (q (w 0x252051c27505a9 0xb5c04a40a58486 0x2be13a84648157 0x252058c27508d9) (w 0x2be404a40b59566 0x31655e8094817b 0x252065cb2d0129 0x211404a40d396fe))))) (q (q (q (q (w 0x37e13a830081b3 0x252070cd490129 0x82c04a40e799b6 0x16002809481d3) (w 0x252075c3eb0129 0x236404a40e581ca 0x4560f180948223 0x252090c2750605)) (q (w 0xdfc04a412d96f6 0x4ce5708094825f 0x8b209ac19d0129 0x131404a414184ea) (w 0x54e0f88094828b 0x2520adc2e50129 0x13bc04a4147828e 0x586532809482bf))) (q (q (w 0x25209cc2750271 0x6ec04a416582ca 0xbe017809482d3 0x3220b6c4230129) (w 0xacc04a40c984ea 0x5c6558809482df 0x252077c0ef0129 0x34404a4175892a)) (q (w 0x17602e809481a3 0x256006801303e5 0x2a078c02501e1 0x1e4084400b973a) (w 0x61e4be8a26830b 0x60427481950001 0x10c43614181831e 0x1dd40138714832b)))) (q (q (q (w 0x1a6c04f419d805a 0xe842ce409f8c12 0x2d444c86588343 0xa340ce40b58372) (w 0x25429741a3805a 0x64a04ac3970726 0x14cc2a7419383d6 0x6de0df84ec8353)) (q (w 0x1e420e851f080d 0x5a20dcc9c9130e 0xccc1194169827e 0x43c4c641bb824e) (w 0x1cb45c4872d0d96 0xd2c551841e83a7 0xb43cd87170f26 0x75e2208c6283ab))) (q (q (w 0x77e40181b90d95 0x1af205ac1450169 0x12320a2c7d906fa 0x3a20f1c179107a) (w 0x494052845f0a26 0xe9a052c08f1aea 0x1c0a074c5151052 0x4966008747123e)) (q (w 0x1ccc0f2c3610e8d 0x18e42d041e9805a 0x36c12941eb8fb2 0x25842c9823281b7) (w 0x1c946c8861d10c2 0x1c84396833b0afa 0x674013871b0e52 0xd0406d8587005a)))))))) (q (q (q (q (q (q (w 0x1e8416c81c281b7 0x1e546278aa30b0e 0x36c0d1802d0e2e 0x1cb44e882a68387) (w 0x1c8420c829f0b0e 0x68c0e180270e52 0x171a06dc0db005a 0x1e4a0d1c02d0106)) (q (w 0x70e016834b07b6 0x16dc0bc833d13b1 0x2dc08c41838306 0x1b640228183091e) (w 0x228450f89f503ca 0x20c414d82970ed2 0x70c2c487a10a66 0x2a8c2be87910f32))) (q (q (w 0x1e543cd8c4f0346 0x1cd43cb879d0e2e 0x60e06d819d005a 0x1c940d1c08f02f9) (w 0xb40c180270afa 0x114c18c801c83cb 0xbfc14f848f0bde 0x162438f860b0a6a)) (q (w 0x19441188ef0d9e 0x1cb42be8bc31682 0x79411d829f1872 0x1ca439087270832) (w 0x6740c180270e46 0x1e4a00ec0db005a 0xd343d083330262 0x9c3ce87950f36)))) (q (q (q (w 0x4c600e80db005a 0xd34396833b0375 0x1c5c39487210e4e 0x36c01681310e2a) (w 0x228c0a9401d803a 0x257a06dc1071142 0x36c24e413181e6 0x7dc0838313011e)) (q (w 0x2bc56f831281b7 0x11ea057c10714a2 0x54e08383130502 0x307a0c1c04b0e21) (w 0xb4476817f18e6 0x99c0a9801c833b 0x2b9c487804a8377 0x60a0f2c10700e2))) (q (q (w 0x2b8a0f8c2f31036 0x41c22b815f03ee 0x211c0fb81c683e7 0xb40dd8457018a) (w 0x21bc63a41c7803a 0x11dc4b084390cb6 0x1be40e38793199a 0x1dd400e810703e6)) (q (w 0x1e6413b81bb005a 0x3820e3c02d0106 0x11dc59184390cc6 0x7dc0f9c10708c6) (w 0x129c4b0865b10de 0x7e6202878b0efa 0x48c47689971aa9 0x2c8c070815f0542))))) (q (q (q (q (w 0x5b40838463005a 0x1014199834d03f2 0xd02070c01d0376 0x5a4361416d8376) (w 0x10645058a29118e 0x73c68a87830a66 0xd340e581c70b02 0x5b400e81bb01c2)) (q (w 0xcec253812682d3 0x73c68a8d130f06 0x71c0b681690b02 0x6ec070834d0396) (w 0x2b0c1ef81a682d3 0x23c5a98103038f 0x6ec00e80e102d2 0x1e4c0cb811681c3))) (q (q (w 0x38401687750666 0x1643eb41698376 0x1e402581090cca 0x67405c82f30136) (w 0x5a414f8333069a 0x6ec00e802d020e 0x119c19b405981c2 0x21845678a170906)) (q (w 0x22bc2dd861d0a6e 0x27445a0833b1446 0x34543c187ed1872 0xa7c20c834d0b02) (w 0x6ec02c81cb02d2 0xccc3c9405981c2 0x243c62f886882d3 0x1e4c0b9c17304f6)))) (q (q (q (w 0x313c1a0879b0666 0x5120fcc02d0eea 0x1a14085806313a2 0x1e402586430cca) (w 0xd340ce80b90136 0x41c19983410832 0x7401681f9053e 0x1dd2031c1bb01c2)) (q (w 0x6ec08b802d02e6 0x740168c4f01c2 0x42e0dd802d02d2 0x1df409f8c8d0dad) (w 0x2184253817f0c0a 0x14cc3418c7d0b76 0x1e2c1a087851002 0x45e1a68419005a))) (q (q (w 0x51614f88af1681 0x12442dd8bcd0ddd 0x53409f81e902fe 0x60c038818d0292) (w 0xa7c016848508ce 0x741a0834d0832 0x16403181cb0216 0x1c4a02cc1bb01c2)) (q (w 0x222c1068a231a6e 0x2b3c33283130c3e 0xd3414f80590293 0x42c00e81170682) (w 0x6ec07080630396 0x342461c8b2680b3 0x77c48f817e829b 0x222c4748c1f1446)))))) (q (q (q (q (q (w 0x2b3c332865f0c3e 0x3f40798361029a 0xd3414f802d0206 0x7408b81450682) (w 0x38403181cb0216 0x70404d41458376 0x60c03880790316 0xa7c0168467029a)) (q (w 0x45c1a0834d0832 0x18c0e5810b003a 0x51402c81bb01c2 0x45c1a081450292) (w 0x72c085829f069a 0x6ec00e80e100c6 0x21bc00381f280b3 0x129c270865b01a6))) (q (q (w 0x48c686849680c7 0x21c05c88470e12 0x201c19d806305e6 0xccc3ed834d07ae) (w 0x2a3400487b9020e 0x743c3802d0f3a 0x1640b687ff0376 0x2b0c5c381a680c7)) (q (w 0x23c5a98103020e 0x18e00e816d00c6 0xbcc487881b10d1 0xf5c0cf87090172) (w 0xd043ed87ff19be 0x1e1c016879d0666 0x206c0258260810f 0x72c01682f3121e)))) (q (q (q (w 0x6ec02c8063010e 0x6ec199409b803a 0x1c240de8d2881c3 0x1ffc66f83d7033e) (w 0x26c07087db0682 0x1e1c016879d0376 0x18c00e80590012 0x181444e89c88137)) (q (w 0x67a085c2f30d8e 0x1c2407087db07ae 0x1ffc66f810b123e 0x3cc33c86eb0682) (w 0x21c0e5809b0206 0x1e743c3800900c6 0x6ec00e802d00b2 0x16413b87e280b3))) (q (q (w 0x1c0c05c836880c7 0x1f946408bf10e76 0x1f4c1a687eb0682 0x1dfc03183330fce) (w 0x16400e802d0f2a 0x19ac29240638376 0xd343f58c811446 0x13c46ba8293046a)) (q (w 0x2b0c19480cb0fca 0x40c0838747099e 0x1dfc0b2808f16a6 0x16400e802d0f2a) (w 0x294a00ec0630376 0xd6414f8a230cd6 0xccc3e983410fca 0x1f9c00e877f0376))))) (q (q (w 0x7601680590f2a 0x19e202cc8a101b5 0x240658a310116 0x21e1c186c280c7) (w 0x8e403080cf02b9 0x146c2ae81a5077e 0x7f42db83230b86 0x174443a890d11d2)) (q (w 0x176411b83170632 0x172418389b50baa 0xe0c47288cb0e0a 0x1e64392828b012e) (w 0x1fb43a48783005a 0x61803a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,864778000343646241),(1,2312459644815663473041492838440974),(2,1085462628623540270),(4,131952066846832),(5,8523359631341660733606),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,1013428126544494616),(14,131956429242400),(15,8782530966035846037480816169443342),(16,124836680528061379620634655),(18,1761313),(19,8265006138409277980703),(20,109962371203209),(21,132506587947212),(22,193),(23,76171219020333930974691374),(25,76170813119897923394715680),(26,1035908187906162775),(28,76170813119897921514856480),(29,131956496031856),(30,8523382168583398768790),(31,132503030603822),(32,1035951623783448776),(33,13577884604425044443183),(35,100955858443749600448995345),(36,8302021236949970559130),(37,1950141105245118478),(38,1035935126477947014),(41,1013417122501746715),(44,986406526565376046),(46,70730683757550850611986478),(48,1471367845305067840785137888325927677694695663130063847434),(49,8855229880185138315310),(50,16107888793),(51,41875428490870182496116642493294305312),(52,856725237832414750430827610171),(53,878307491057991713),(54,1927573629823041559),(57,11342766126),(58,1085470326144426030),(61,11419252837949405595159451846625899961209319538710),(62,11208286254),(65,15502671918),(67,8486515690485716926480),(68,131956228104336),(69,87420772081710),(70,132503030800430),(71,15503515694),(72,97318121644078),(73,166),(74,15839617219),(76,1080990368835895446),(78,12765628834200420835359),(79,1418702608272990267),(81,1080969475564634159),(82,8634116660274104516654),(83,121510666362994),(84,8486511185786644914209),(85,1058437182568620078),(86,968376734893432967),(87,8486470650091531034671),(88,69520097492256815550717999),(89,8782565638935674197615564604915744),(90,8486218432569076924462),(91,13024369633941440946190),(92,118208171581585),(93,594267437707984215100581339167),(94,8892141388778313203742),(95,86446239720617418101612558),(96,708167596012244501651687473183),(97,436899743470403601),(98,7084265876919165648942),(100,1085493968463413295),(102,14942015839136175546378),(104,72845602988080061053517840),(105,873785748683309102),(106,571966080439308831994702725151),(107,2089335801364893868986081518813215),(108,1013397337400287278),(109,968361340857901102),(111,7932820615056459874351),(114,8633913994994620137518),(115,132502493683758),(116,1085485721388073107),(117,131953945608238),(119,72845602564732350232141870),(120,704545),(122,58034269170234212299620385),(124,9298167925029865488417),(130,202317723639856),(132,4169428075403664547854),(134,19647258394225192019943446),(135,1135035763588563019),(136,842269897073451054),(137,14508844018487257410486286),(138,594282250333209327226087104558),(140,1585335794821341216),(141,1010265462141132823406598946841),(142,6490995052982603582574829605486622),(143,479138343840596636246881671159805177495577),(144,8486470640196463542319),(146,4543735168253469558468882267906076),(147,37783101309056312685330464),(150,720663362090917934),(151,1013397337668722734),(152,87421443252270),(153,968361341394935854),(154,132506654228526),(156,87421711704111),(160,91280983579209279060885518),(161,309504657042841293923350167569),(163,118210050646062),(168,864778000343957537),(169,16107888799),(170,579413972580797082240150888495),(171,96759909064719),(173,810745249437671470),(175,716158662482157614),(176,8633913987296629211182),(177,4612167956919937654801),(179,127008761233454),(181,896334481762684743156805001246),(183,8264938577274283081761),(184,720663361621123118),(186,102265923723310),(189,1080950779504091151),(190,12483608691),(191,1135012671697158205),(192,1139534413669056545),(194,4169428075403664547857),(195,32342344757422828942524442),(200,864753807128240192),(201,1360219033223684131),(202,8892366595151383805968),(203,69520318659500674216583215),(204,10067435566),(205,1080969474289303585),(208,7707625168251290179499273893773356),(209,127006076198958),(211,15503605806),(212,1657393389933256752),(213,76171219002316789994455154),(214,1013419880341569693),(215,8892393609601316421777),(217,37783101309053562094067729),(219,123709018071197),(220,911224825362320089968539983889),(222,87421711687815),(225,539798076127001435043195510798),(226,309514329630138468605683499040),(227,8523359623642528759854),(229,14362820694),(230,105561438502976),(231,128658297241706),(233,5111746641951926574243984372793376),(234,579423948506529464077636722720),(235,1013416579524862066),(236,1012672734756945604285812719641),(238,1008911880117420065),(239,61151262878705704500226943851619164207),(241,708167594536608558545346224142),(242,1072128617503280926057659752495),(245,940910600817582827546474266684),(246,123323420671525002857349152),(247,199027308847139),(248,594278924237552753221919178799),(250,873796743799586950),(251,14429511726),(255,76473044466653610939449360),(258,118207633670168),(259,1080969475833340048),(267,126458535329822),(271,72846267147486191037202546),(274,1072086299564922611997035716622),(277,9298212976973085073594),(279,475417035532276995045563179055),(281,9298167939323516395550),(286,1794151),(287,10994750418568285085706),(290,981886983817388059),(291,71333560175304735051579531),(293,1013430876666085521),(297,15435980864),(300,708157923351705319767619878959),(301,968376734893260864),(305,114859537981668596111482906),(315,14362820711),(316,4169256927621567168529),(317,87421711687744),(321,15237978922786587140113),(322,1072128616654514500039738646542),(324,792727004046802990),(325,15436800195),(326,8265006138415519318049),(328,911196411547415071453704880175),(334,39881586497192808686765399214926315534),(342,1532018),(344,2271877479334687806636249575604240),(347,1085491218274836637),(348,65892213201735360400810000),(355,1008911880117485601),(358,69521536658090267861590063),(359,7932775542222855159822),(360,4612167953619255418909),(364,309514329630138465305336471566),(368,1072086299564918101250582765585),(377,131956428898385),(378,100954161428939082754998286),(379,981871590654828571),(381,1080943082922565647),(382,8855301948774091194429),(392,1657386792527601711),(403,1008911879848075288),(404,87420772114478),(405,623994323983066653080077697088),(409,1794162),(415,963850593868234867),(416,1925234),(419,123617277192009961460531234),(421,8043645209524696244251),(422,2072690),(423,15938955241026447654992),(425,131956160462929),(429,126458267345010),(430,126458267320529),(431,9298240005713647476766),(437,118208708296839),(438,8486511197880870289497),(439,1008913531800895521),(440,10551929459066727030809),(441,898782251622495135889449558077),(445,123705729720467),(449,123708078530705),(452,14942272545964605792262),(460,123709756276893),(461,123709756252305),(462,4746559263987459479714847820873754),(471,1288046537536094225),(477,1040455773099180175),(487,11843778013224029642769),(488,1597526),(490,8486484175187554664563),(495,15235178610),(496,37783101309038718284464145),(497,128657491845258),(498,107212048482320),(499,1859698),(504,648596970684858415),(507,1085491218274844829),(511,132505983885488),(512,878307490923741217),(514,118208171499634),(527,68006025366399825278615566),(533,1711436583984914461),(535,1085484072456175761),(541,13355892871),(542,4612100385331260882976),(544,1745010),(548,981902930495455347),(550,10671513714),(552,1040451375120064627),(554,981902930294153331),(555,14429610098),(559,1482866),(570,9298240003516033982579),(574,15436791923),(576,58034269075629479643316253),(579,7158057363961396936818),(583,15052993577442018426905),(584,15503401095),(590,69521278376613707965841523),(604,1013431426891710658),(605,119860928594035),(606,120410952876146),(611,69823768112991732306780275),(612,8296297847301297351307029624668192),(619,14429929625),(625,72543851193611646823170163),(626,132505580855450),(633,194621209362531),(657,72846267147485091525574770),(732,6161721471360569827342),(754,215511930290262),(756,14429888659),(760,11031603344631304355874),(764,3481903),(768,842260551895662620),(769,87421711704209),(775,15436800210),(776,5111761502069281994995005567393822),(783,3547457),(788,224308023312470),(791,3219811),(800,3514703),(804,8855419042361449373723),(810,3514715),(812,1035908187906162790),(828,1080944184179867760),(836,1053922586415644778),(837,26296350451642499535708185),(844,34156139261156903793066016),(846,3416445),(851,183631797157902),(886,131955757572208),(901,1008911880251703329),(942,14430126239),(951,87971601793171),(968,117660630016064),(989,91282754682837882812882986),(1017,37782510941170765608124448),(1034,3383583),(1037,1080943082922696719),(1041,3383599),(1043,8486484160886587252763),(1046,123709823328401),(1047,3547423),(1049,62129319567377),(1055,11142315338119512449038),(1057,1008911880251637793),(1059,118208171557006),(1065,19647258394216945615552526),(1069,87971601793177),(1071,37782879758955350080094225),(1076,32342123342433154566053902),(1078,1925207),(1079,3383643),(1081,34156102300112013117218848),(1082,3416379),(1085,1134987379708313724),(1088,1139534415615557826),(1089,29319845722916825407553568),(1093,3547439),(1096,3514655),(1098,233653804736529),(1104,14698602643),(1106,842260551895662682),(1111,3383631),(1115,139104395993282),(1123,126458199769116),(1125,8486340029205837258813),(1129,19647110820264355939139598),(1140,3481969),(1142,1135030266030686301),(1143,3383659),(1145,94905289007684416478355482),(1158,3416427),(1159,1080969473349263407),(1162,10738720915),(1166,1085491219483205826),(1167,87421711687819),(1169,1080987618647474320),(1171,3579082722150455705617),(1172,1013397337668722827),(1177,87971601784974),(1183,18136064199188913963876366),(1185,131956496572573),(1186,5111746641950376894593562957013039),(1191,8265123235304366096417),(1198,127008022782102),(1200,1585329197751697440),(1217,563012083076792400),(1225,981886983818403975),(1228,4169297444074959347729),(1229,15101083808),(1230,11946680467),(1233,4612194984015327617050),(1234,1228851),(1237,563013181447299101),(1244,1040438177289199754),(1256,309514329630138468605683433504),(1271,968361891486384273),(1274,15503908999),(1284,118209446469678),(1288,127008023060630),(1289,12323393402579375538256),(1294,15503909014),(1295,15503909017),(1297,11806479192865622065184),(1300,309519165923712737481087778833),(1304,96768164479022),(1306,1013431425616593053),(1307,1013424278791012509),(1309,122105197422654854925770786),(1311,37782510941170765541007377),(1320,1761427),(1321,109412398870107955571154991),(1326,1657454962584191024),(1328,19647258443765338347929626),(1334,968376734960574611),(1340,1040438177221918855),(1342,96718677547955175890878481),(1343,87421308977238),(1344,15975150616248928559146),(1350,131956832125040),(1351,86871082655759),(1353,202317723205649),(1355,1040438177221984394),(1357,126458199785502),(1358,8855274911783164182555),(1361,864777994169081871),(1371,87971601719431),(1372,37783101309053013345042446),(1376,7084391984856363483200),(1377,1040455773099180166),(1381,9298172442926029996188),(1388,1504261105521393678),(1393,968361340858089606),(1395,968361340858146959),(1396,968383331963191431),(1397,8043618171438351753274),(1398,8634085138376321482785),(1412,126454441336862),(1414,1053962170175938590),(1419,9298140884736309698590),(1425,675620217716523094),(1433,13356005721448725102683),(1441,1288055334098952214),(1445,126458200014906),(1449,15503376430),(1458,87971601817747),(1472,128658095644851),(1473,1035946125822181510),(1474,10671579283),(1477,1504255606821888014),(1493,842272647530389658),(1500,1288112509710237727),(1515,233653804597265),(1524,106662426919046),(1530,128658296430698),(1536,1008911879848984609),(1551,11806425149670160719904),(1553,1771099121151472033814),(1561,2398346971401226027025),(1573,1013416579524960401),(1575,1080969470195408960),(1584,45639163565476566330982414),(1585,1013426477411336337),(1587,126458870521952),(1596,896344759624742125226357907486),(1598,34156139337732941200875552),(1599,1711436584387829820),(1601,91280983642259673844105254),(1604,8486484144393913065499),(1605,12987070839973862924320),(1606,87421711761561),(1608,9298140877039728304144),(1609,10551947470166701637663),(1616,11585037196439035723823),(1620,37782879876034095910985742),(1631,226506979278896),(1632,15503589422),(1634,9298212975316300472413),(1641,98967926169768),(1642,10551803340134145040398),(1647,8855491099955487432747),(1648,708177872841491411418101317646),(1650,837756396002205711),(1652,12013895848),(1670,1562831538096660506),(1673,126458468679770),(1674,138553901891708),(1694,131956831314032),(1696,1761475),(1703,14429634707),(1706,1927623107913670682),(1709,4612194984013112664081),(1714,32341164021669329054728209),(1716,8855279415932480438384),(1726,14429577351),(1727,708172432674942803185632542751),(1734,10588994084000791658528),(1736,96722588838692842268753952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574811 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b0c1d788950bb1 0x19643fb804500c2 0x164c2be87250f32 0x19400d809901ba) (w 0x7dc0ba802d1142 0x9e40434065803a 0x21e4d5833b0e0a 0xf5c03089990d85)) (q (w 0x21c3fe85870fee 0x3ec32c801b008a 0x209c04c80dd0202 0x1c943cc87830fae) (w 0x7dc14580650afa 0x11f400e8175005a 0x16602c801b9a7a 0x11f2030c1bf0731))) (q (q (w 0x1904509405980b2 0x1b0c0638d55083a 0x36423b8c891196 0x11f406d810706f6) (w 0x1642be87990f06 0x34f400d801d005a 0x92a02cc3330037 0x70a032c441014e)) (q (w 0x1c5c35a879b00ee 0x1dc55c4099805a 0x1df43598785055e 0x1b403d40778e2a) (w 0x4dc04e83d70caa 0x1ab435e86c10d8a 0xf3c393406d8676 0x1b41578a291446)))) (q (q (q (w 0xd7421c809900ee 0xd34273835303a6 0xd04053828b00ca 0x1b602c801b003a) (w 0xbec20f407b84ee 0x2a343ed87b900ca 0x1ec39487ff0c92 0x16400d801d0682)) (q (w 0x26e1a6803880f7 0x1ec3fc878300da 0x5c2036c01b00b2 0xf8415c407b8206) (w 0x2840148288813b 0x4c4028805b1596 0xa6194812f0392 0x1ec57182770cb1))) (q (q (w 0x1460df837b025a 0x1b202dc13315c5 0x194359407b81a6 0x2bac2c081b30396) (w 0x1e0c3c286f70f16 0x286016832b0f0e 0x139a014c15b0051 0x31e05381071706)) (q (w 0x73c68a809d1519 0x117c0038029018e 0xd34050802d0656 0x1641a0806d00a2) (w 0x272014c01d0036 0xec0e78d1501b2 0xa403d845701fa 0x1441a6832b0142))))) (q (q (q (q (w 0xd0402c806d005a 0x13200dc01d0036 0xa60068013002e 0x335437c401b8036) (w 0xb43ba87171546 0x8943428552809b 0x139c03f829f081a 0x1c943cc87ed059a)) (q (w 0x74016857d1a7a 0x107405d40518036 0x1e1c38a87830d66 0xd7427340598036) (w 0x146028833280db 0xb43ba80c10e2d 0x28641986b480f7 0x15f42c081cb00ca))) (q (q (w 0x74016879d0f32 0xf5205dc0510036 0x15d4224860f0792 0x1f5c41380870ffa) (w 0x15f469e847d0f06 0x1940e54087803a 0x743c180590b02 0x43202cc0bb00a2)) (q (w 0xa7c0ff833901c6 0x2a3401c88c70b02 0x25c03283830396 0x16400d801d09b6) (w 0xe602880bb010e 0x209c36181430ff9 0x29c1a9834d0212 0x14405d808700b2)))) (q (q (q (w 0xe4547802d121e 0xcec06b40978036 0xd343f887f9100e 0x1640538353012e) (w 0x243c02880bb010e 0x26c016801b0072 0x2ec028808700b2 0xd4c54781088073)) (q (w 0x15f414f80a700ca 0xe439287291536 0x6c00e80510176 0x10ec24e40398052) (w 0x1460838a5108f6 0x232c43983410fed 0x2a342c087990f06 0x24544f781cb08fa))) (q (q (w 0x6c01681c90706 0x1e6202cc01d0072 0x21e016879d0142 0x1e0c359841d0309) (w 0x13a40df8992812f 0x11ec05380c715d2 0x16040e58107097a 0x14423e409b8afa)) (q (w 0x1f5c43487f70682 0x243c04b807900c2 0x1b0c20e801b005a 0x7401c809b00b2) (w 0x307c5eb861a80a3 0xb448780511196 0x26c02c86c3010e 0x1fe400d801d0072)))))) (q (q (q (q (q (w 0xa401c801d0136 0xe60be834c8037 0x23c016838302fe 0x1e12028c01b003a) (w 0x139a02cc6b30372 0x284401e84b9084e 0x1860d1801a807b 0x338438f84810de1)) (q (w 0x29406e807102f2 0x205403281cb16a6 0xe0c0288d910c2e 0xccc1a08083005a) (w 0x7400d8061069a 0x11c06a86bc80a3 0x31e438f40658106 0x205445788ef00ca))) (q (q (w 0x1dc19d8d910c2e 0xd4c31781d309e6 0x13fc23180a70bca 0xd3419983410106) (w 0x146028801b00c2 0x14405283e70775 0x6c04780610682 0x26ac2c387a080a3)) (q (w 0x1be43ba85930f26 0x732030c383005a 0x1843cd841f11e6 0x1be42ea812910ea) (w 0x1dd438b8aa3009a 0x5fa026c383005a 0x185c6c880618b0e 0x1c5467280bf102a)))) (q (q (q (w 0x1fc05f4065805a 0x26ac2c3872c80ef 0x205403b871f0de2 0x1940308c1f0c2e) (w 0x1341c1802d0b26 0x20545a1835e80c3 0x5fc60f86990c2e 0x374273840d0b12)) (q (w 0x6c016803d0972 0x14414f801d0706 0x1e14122841e80cb 0x1de38a8ce50efa) (w 0x8ec40a8d7f0e4d 0xa7c60f8a610c2e 0x1c0403f841e810f 0x21c19c86f10e0e))) (q (q (w 0x1444032807705ee 0x6c1c1804d00c2 0x742bf81cb00a2 0xa0c33d8a92809b) (w 0xb438b86b5083a 0x1a1402140618396 0x1cc43c08715003e 0x10e547802d121e)) (q (w 0x196276808909d1 0x15fc0e586a70891 0xa0c3624089951e 0x22441f85930e4e) (w 0xd4c65f8823115e 0x1940f084c71286 0x243c54780610086 0x15fc0e58a1f009a))))) (q (q (q (q (w 0x74028801b005a 0x64c010816a8087 0x103465f882311de 0x75427384f3053e) (w 0x18a41a080a70c5e 0x13fc23183330bca 0x10c00e80510036 0xb41a6817e809b)) (q (w 0x1a142fc81b880c3 0x1e1411285d90c86 0x2a3c3c082590d66 0x226021833280cb) (w 0x1e6a04bc1db03ad 0x1c5c55187930006 0x21a001c02d0eea 0x185c40a825905ee))) (q (q (w 0xe0c04b8061183e 0x224001804d0396 0x13fc021801d0682 0xe72043c0510036) (w 0x5fc03b809d048a 0x21c001802d0c22 0xd0427f834d00ce 0x14400e801b0086)) (q (w 0x7440d640778112 0x36340f140978a22 0xa74547829f00ca 0xd340338077012e) (w 0xc14f804d0396 0x10c00e83410112 0x21c547801b09fe 0x5f4199400380a2)))) (q (q (q (w 0x201a021c01b011e 0x10c3ed80d50072 0xb43ce801b011e 0xe600187290f0e) (w 0xf454e82fd18c1 0x6c00e802d0706 0x72c0bd87290f0e 0xc2c98cdf0afe)) (q (w 0x2244023403d8072 0xa143dd86430bf6 0x139c206803d0d8e 0x164c66f85110972) (w 0x6c016857f0396 0xe40bd8729003a 0xe0c54e403d8006 0xcec619893f0d8e))) (q (q (w 0xd041a68cdf100e 0xb43ce801d007a 0xe40bd87290f0e 0x2204125403d8006) (w 0x1c2421588070aea 0x324c2ea869d0706 0x15fc0e584510f0e 0x192420f87ff0682)) (q (w 0x1ca43ed803902f6 0xf400d801d0006 0x288c2c388068087 0x1ffc30b8043121e) (w 0x1924649841f102a 0xe40bd803d0fb6 0xc3ce87870e52 0x72a001c01d005a))))))) (q (q (q (q (q (q (w 0xe6001857f02a6 0xe400181c903ad 0x356c3d0403d803a 0xb43ba86b50f36) (w 0x11e01c83328087 0x2d4c0818107038d 0xf3451a404d811e 0xc0df84ed09d2)) (q (w 0x21cc0f54051803a 0x1a74474805903be 0x186430d8823115e 0x1440bf8c1f0c2e) (w 0x134016834d0086 0x6c01c80470682 0x17a01cc003007a 0x334c136805d02c2))) (q (q (w 0x144c00583290156 0x40c08382070cf2 0xb40478b5300c6 0xe400e803b0036) (w 0x72a021c03d0006 0x1362bf84e30eba 0x30cc20681b705f9 0xd043ff8cdf10d2)) (q (w 0x206c02387db009a 0xf43638043121e 0xe43ce87870076 0xe00e802d0006) (w 0x761a6833b0f81 0x21b43da857f10e6 0x1ee40b38d410396 0xe5c1c8878f0ef2)))) (q (q (q (w 0xe016801b0006 0xc00dc57f01e1 0xc43680f08073 0xf607b81988077) (w 0xc078802d0151 0x20b422e8c628087 0x10c023cc4b02a2 0x10e001818f005a)) (q (w 0x63c01689231085 0x4545c0404d8006 0x24407681f50016 0x69c01e8ac302de) (w 0x940478cc116a6 0xb4385804d0086 0xf7c561400b8006 0xe42488025061a))) (q (q (w 0xb4385804d0086 0xccc4a7403d8006 0x320c2fb890d14a6 0x2bb411d803d041a) (w 0x3e4005828d0076 0xb40cd8039069a 0xb402680470006 0x2fa2005c003031e)) (q (w 0x216c499891500aa 0x9ec0da81248073 0xc9c16381590c06 0xe60c78ab70072) (w 0x34c24389b90161 0x323409d80f31266 0xe40ee8c0116ca 0x266c01cc18f005a))))) (q (q (q (q (w 0x2e001818f0016 0x260c3da85310129 0x1ea420684a11346 0xe6c27684e90f82) (w 0x1ac07a80530302 0x63c016836f0e36 0x4c3dc87790006 0xee005800d002e)) (q (w 0xfc42c081670f61 0xf940d886dd1266 0x341cb80f1031e 0x72006c0130722) (w 0x17dc43a83230afe 0x1c410682db04fa 0x8bc189830f0246 0x3cc098885b1266))) (q (q (w 0x4e3c780170026 0x19ca00bc13f0091 0xcec11d8a531502 0xd341a087c10f6a) (w 0xa40b3829f0afe 0xe541cb80170f52 0x6d43d683930722 0xec00680130dba)) (q (w 0x63c07887790f72 0x2c001802d0f1e 0xec00680130802 0x2c3c787790f72) (w 0xb4001818f01e2 0x1e6426b82768007 0xb4013400b805a 0x148a005c00b001b)))) (q (q (q (w 0xccc01940138666 0x22dc26b847d002f 0xc4a005c00b0006 0x34200ec5170242) (w 0xd2c0618099085e 0xd6c199819101de 0x16042be81cb0682 0xc01687950f32)) (q (w 0x14540204027801a 0xaa01ec0030077 0x9c001803d084a 0x11f41a68016804f) (w 0x8f43cc4017804e 0x682013c00d005a 0x98c20784130912 0x21d434e865b09be))) (q (q (w 0x20540cb84a705b2 0x1ec1a587930baa 0x15f41a687a1004e 0x1e543ba80030a96) (w 0x1e6400586d91546 0x360168017001a 0xc223891d0075 0x9c166806c804f)) (q (w 0x652013c02d0f32 0x14543fe804114fa 0x20543fb86170b0e 0x1f5c4138c93083e) (w 0x1fc3cc8783004e 0x4c001802d0afa 0x9e00680170006 0x29f468a402b88fa)))))) (q (q (q (q (q (w 0xac1c1834d0d86 0xdc440a86170f06 0x342c087990dce 0x9c0e5800b002e) (w 0x164c3fb400d805a 0x231c030868b0476 0x1b9c3c1802b001a 0x9c0e580170b02)) (q (w 0xd34019400b8016 0x2e013802b0016 0x2cc45781571715 0x196c18c83170562) (w 0x7144e882570cca 0x2f4072833b09c2 0xbc58b80ef0e3e 0xd6c1998b0d08be))) (q (q (w 0x152c2be8341069a 0x1c5c391870f0e2a 0x1b3c2318725005a 0x36005800309ae) (w 0xccc1a6822b043d 0x1c842be80030682 0x360058725001a 0x85a00bc2050039)) (q (w 0xcec21e40278016 0xcec14a87f28057 0xa4c29881ae805f 0x29f451185a30d5a) (w 0x199432e861f0d3a 0xac18c802f023e 0x2c5c19d87230e1e 0xd6c39680270e3e)))) (q (q (q (w 0x1c54390857d069a 0x5c392802d0e2e 0x36001800b001a 0xc0068b090025) (w 0x2e0058a9b0016 0x46a006c50f0005 0x143c00540138232 0x5e00d800b8006)) (q (w 0x41fb850f0151 0x2c0c780f1002e 0x36a000c003005a 0x11f400081071a9e) (w 0x2bc23e400b801a 0x11f2005c0010016 0x340054017804a 0xd32012c3330017))) (q (q (w 0x129c49340278016 0x1e143c586b307ae 0x3594648402b8efa 0x217c3f2402f998a) (w 0x1e4a019c7eb0d7e 0xee016877502aa 0x6340778123030d 0x1014083835b018a)) (q (w 0x1e643c985810396 0x1e6c04183330322 0xc00580010682 0x644493403d805a) (w 0xec1eb827b0d6a 0x1e6c01e80250f26 0x2c1a0802d0f2a 0xd201dc0010072))))) (q (q (q (q (w 0x58201ac1bd123e 0x2b8c02d808b00fa 0x115c00580010682 0x2c083815f007b) (w 0x1406940438002 0x11e14980e5089a 0xd041a680b90055 0x2c00080250072)) (q (w 0x4d2015cb4b0efe 0x220a024c0030016 0x129c19d836d008e 0x344c68a87e3016a) (w 0x72c2c080490f06 0xec01c8043069a 0x41a0802508be 0xaa021c0030016))) (q (q (w 0x3282006c043001a 0x30cc362809f134a 0x1b12015c33b020e 0xac11d87d9147e) (w 0xd044a2833b005e 0x3401d80390016 0x405c8025004e 0xd0405c80330086)) (q (w 0x3401d80390016 0xae0008043004e 0xcec61980350d85 0x73c68a85810476) (w 0x2c1a0802b0396 0x9c006803b0072 0x143c00080430272 0x39c008400d8006)))) (q (q (q (w 0x2c01e4005800a 0x1a407e8d0c8057 0x16043c18c8901a6 0x5fc476802b0396) (w 0x14016800d004e 0x2c1a0802508be 0xae02480030002 0x1e0a017c0030192)) (q (w 0x3454463858105a2 0xbc0e58d13039e 0x34013800b0682 0xc287802b004a) (w 0xae22680d2801b 0x4006809b0f05 0x117c002802a805f 0x16001800b0002))) (q (q (w 0x1f5c3fb82d10e09 0xd040d5802f0136 0x94013800b000a 0xc000800d056e) (w 0x143c01480030a1e 0xe18e80018006 0x2002c58b0001 0xcb4000400b8b2a)) (q (w 0x960a78000801b 0x2013c14b0001 0x165c0004029827a 0xbe15680008057) (w 0x2019c2eb0001 0x2294000403586ae 0xee56080008073 0x201eca6d0001)))))))) (q (q (q (q (q (q (w 0x180400040439756 0x1266b48000808f 0x2026c0ad0001 0x91c000405181d6) (w 0x156088800080a7 0x202cc0750001 0xc11f405b84b6 0x60a380008007)) (q (w 0x28c202ec0730125 0x33a202fcd7d06d6 0x1c504805f011a 0x156c249405980b2) (w 0xdcc32d8b3310de 0xf5c253812712c2 0x2fd43eb87fd0f32 0xb402880050afa))) (q (q (w 0x100a028c00b0056 0x10a42a1806f07fe 0x19642f480e9002a 0x1b0c01f805507c6) (w 0x1c943eb87fd02c6 0x11f42be8bf500b2 0x1740158051000a 0xbc00b8c670016)) (q (w 0x423e802e802b 0xf541ae4001802a 0x561ae845b08aa 0x1041d183c90891) (w 0x11d40494015802a 0xac00a847c802f 0x6000802f002b 0x6000808f0125)))) (q (q (q (w 0x153c12e85f10005 0xfe10c80928007 0x234c1a182270005 0x1a144298c230226) (w 0xe03f829f003e 0xe0c1068a8f0281 0x7e01680010126 0x1464178bb90095)) (q (w 0x322c02ac02b0f25 0x1e843ca8c4f016e 0x24a02cc07f005a 0xa7c03f84190b72) (w 0x17e14f81a880bb 0x1f943f582250d0a 0x16414f805d0fc2 0x2ae43e1405980fe))) (q (q (w 0x1f143e8802b0832 0x1e4414f857f0f96 0x4016807f00b2 0x1baa02cc0050016) (w 0x123c02eca1d01f6 0x1f9c08c87f103da 0xac63f87da80c3 0x19943528061068e)) (q (w 0x1f9c40387510fe2 0x4016879d0532 0xbd4011838880c7 0x196c457802b0fb6) (w 0xd0c1a38a3b00c2 0x20bc1ba817902ee 0x1d443f880630c3e 0x1e7414c87e7100e))))) (q (q (q (q (w 0x2572011c001005a 0x3340bc406381f6 0x47c51d8665105e 0x11403186eb062e) (w 0x24c52882210cf2 0x414a82990046 0x1e7440387510fe2 0x172011c7e7005a)) (q (w 0xddc1bc83470632 0x199403080210c2e 0x1fc40008023044a 0xb43ce88070ea2) (w 0x1640bd86ed1a7a 0x860058001000a 0xe0c37c8ca900a9 0x8e3cd800100fe))) (q (q (w 0x1ad433d841d0505 0x143d080230522 0x1e44016879b0002 0x8e0058021005a) (w 0x10340958a370e19 0x43c3ef8407083e 0x200c11286430056 0x156000807f0fea)) (q (w 0xc06e84bb08ed 0xac02f8689008a 0x15403f82250d0a 0x1d02001c001053e) (w 0x27d4015800303de 0x414339851114a2 0xa7c03f80510d0a 0x17c3e840038002)))) (q (q (q (w 0x14434280030f96 0x1fc011829f0afe 0x40058021000a 0x2b62001c021002a) (w 0xa141a980158c86 0x32a43848383098e 0x15fc3e6802b0fb6 0x40168005100e)) (q (w 0xc0bd8d3d0ffe 0xe00580010042 0x14cc63e802b0465 0x1c9c39080050e5a) (w 0x1ca401687170016 0x472010c0010006 0x1a1430f888b003e 0x1439685330622))) (q (q (w 0xb438b800b0e4e 0x8400080030e52 0x132200fc50f0007 0x4c14a8299023e) (w 0xde40ec83768043 0x185c32d80130042 0x3ec0bc86e7102a 0x1fb43a4807f01ba)) (q (w 0x15f43fe87e3003a 0x52009c25308fa 0xac36187d705c2 0x1fb4020840d0862) (w 0x2fd42be85150e92 0x2c03f825308fa 0x7c00280130002 0x2c22001c0030002)))))) (q (q (q (q (q (w 0xe00d8003003e 0x12c0f2829f0011 0x7c2004c071020e 0xd41d4805314ba) (w 0x79c021801108f6 0x243c1798685143e 0x15c02780090146 0x16c06f8ae30102)) (q (w 0x2601f8107108e 0x129c008c02b0f85 0x2c3e5853318fa 0x1e443e287d10f9a) (w 0x2672004c57f0012 0x29e2004c0090066 0xc0008009000e 0x7941a74007800a))) (q (q (w 0x10645288107108e 0x1c23e8d3d0fc6 0x1e00180010afa 0x11f2004ca970005) (w 0x29fc5918009009a 0x1c0138b850afe 0x1272003c01b0006 0xc3a004c1070a1e)) (q (w 0x41c00380090066 0x11f2004c02b0006 0x2400380138a1e 0xc423d80128013) (w 0xc0048103031a 0x143c0034009800e 0xdc0068314800f 0x2e140138ae308f6)))) (q (q (q (w 0x11f40048003020e 0x2140c44007800e 0x1e01680068013 0x360e483f10319) (w 0x56007803d01fe 0x11dc272802b09c5 0x544238ae7020e 0xc003833f002b)) (q (w 0x2ae4008401b8002 0x1f4435d8079083a 0x243c2bf87cd0f96 0x1400080118026) (w 0x2c00a801b1252 0x4e0008003000e 0x3c3b780fd0019 0x1c00180010026))) (q (q (w 0x260e48008801b 0x35f4002800b0021 0x34081818d0012 0xb400380030002) (w 0x3600b830e8013 0x72455b8ae3067d 0x245c28027000e 0x12bc0d940078006)) (q (w 0x1a2400c887b0092 0x9c01c80470076 0x2a5c006400f970a 0xc0048b85004e) (w 0xc004800f0206 0x2e140138be8801b 0xb3a007c0030012 0x1ff41eb8079095e))))) (q (w 0x2fd43eb87050d86 0x40c287857d08fa 0x1c002800d001e 0xc00480250052) (w 0xbc01680010016 0x17857f07a2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h59 h91 h92 h95 h108 h124 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u122 := (R (R u124 (R (R (R Z3120 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3122 u92 92) u108 108) u123 123) 124) u128 128)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2574811 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4159,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z902 82),(R u98 Z1949 98),Z3553⟩,⟨Z328,Z1156,Z2227,Z3830⟩,⟨(R u91 Z554 91),(R u82 Z1322 82),(R u59 Z2608 59),Z3951⟩,⟨Z755,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u63 (R u59 Z3035 59) 63),Z4057⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z963 91),Z2028,Z3620⟩,⟨Z400,Z1192,Z2329,Z3877⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1469 u31 31) u61 61),Z2719,Z3972⟩,⟨Z786,(R u98 Z1735 98),(R (R (R Z3200 u58 58) u61 61) u64 64),Z4078⟩⟩,⟨⟨(R Z190 u66 66),Z1051,Z2077,Z3686⟩,⟨(R u65 Z446 65),Z1217,Z2362,Z3910⟩,⟨Z650,Z1510,Z2794,Z3997⟩,⟨Z808,(R u34 Z1801 34),Z3341,Z4102⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1088 18),(R u122 (R u98 Z2163 98) 122),Z3762⟩,⟨Z517,(R Z1259 u27 27),(R (R Z2459 u47 47) u64 64),Z3930⟩,⟨Z695,Z1542,(R (R Z2937 u58 58) u61 61),Z4020⟩,⟨Z824,(R Z1901 u103 103),Z3489,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3589⟩,⟨Z340,(R Z1176 u95 95),Z2236,Z3850⟩,⟨(R u91 Z558 91),(R u122 (R u82 Z1334 82) 122),(R u116 Z2624 116),Z3957⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3153 125) 127),Z4062⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z981 18),Z2053,Z3637⟩,⟨Z405,Z1199,Z2333,Z3895⟩,⟨Z621,(R u125 Z1480 125),(R (R Z2726 u55 55) u61 61),Z3977⟩,⟨Z790,Z1746,Z3317,Z4084⟩⟩,⟨⟨(R u1 Z207 1),Z1063,Z2093,Z3725⟩,⟨(R u65 Z452 65),Z1224,Z2369,Z3915⟩,⟨Z657,Z1516,(R Z2805 u114 114),Z4005⟩,⟨Z812,(R u116 (R u98 Z1828 98) 116),Z3405,Z4118⟩⟩,⟨⟨Z282,(R u82 Z1109 82),(R u59 Z2180 59),Z3784⟩,⟨(R Z536 u27 27),Z1267,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3935⟩,⟨Z719,Z1549,(R u122 Z2948 122),Z4025⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z3498,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z938 u27 27),(R u39 Z2014 39),Z3596⟩,⟨(R Z350 u103 103),(R (R Z1181 u95 95) u119 119),Z2294,Z3856⟩,⟨Z575,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u124 (R u116 Z2681 116) 124),Z3962⟩,⟨Z778,(R u98 (R u65 Z1689 65) 98),(R u127 (R u125 Z3163 125) 127),Z4068⟩⟩,⟨⟨(R u65 Z127 65),(R u116 (R u82 Z1009 82) 116),Z2057,Z3647⟩,⟨(R u1 Z421 1),Z1205,Z2341,Z3900⟩,⟨Z631,(R Z1494 u95 95),Z2753,Z3985⟩,⟨Z794,(R u39 Z1764 39),Z3323,Z4092⟩⟩,⟨⟨(R u65 Z225 65),Z1071,Z2106,Z3735⟩,⟨Z486,Z1228,Z2375,Z3920⟩,⟨Z667,Z1529,(R (R Z2883 u55 55) u64 64),Z4009⟩,⟨Z816,(R u116 (R u98 Z1841 98) 116),Z3452,Z4123⟩⟩,⟨⟨Z300,(R u82 Z1120 82),(R Z2192 u47 47),Z3808⟩,⟨Z543,Z1286,Z2488,Z3940⟩,⟨Z724,Z1617,(R u124 (R u122 Z2994 122) 124),Z4031⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1918 34),Z3517,Z4145⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u91 Z952 91),(R u39 Z2019 39),Z3615⟩,⟨Z378,Z1187,(R (R Z2302 u47 47) u61 61),Z3868⟩,⟨(R Z613 u108 108),Z1411,(R u124 (R u116 Z2693 116) 124),Z3967⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),(R u125 Z3175 125),Z4073⟩⟩,⟨⟨Z141,Z1037,Z2064,Z3670⟩,⟨(R u65 Z434 65),Z1213,Z2356,Z3905⟩,⟨Z645,Z1503,Z2776,Z3991⟩,⟨Z804,Z1792,Z3331,Z4096⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1077 18),(R u98 Z2148 98),Z3756⟩,⟨(R Z509 u66 66),Z1234,Z2380,Z3925⟩,⟨Z671,Z1538,Z2912,Z4015⟩,⟨Z820,(R u39 Z1867 39),Z3464,Z4128⟩⟩,⟨⟨(R u39 Z310 39),(R Z1152 u55 55),(R (R Z2220 u108 108) u123 123),Z3823⟩,⟨Z547,(R u18 Z1299 18),(R Z2539 u114 114),Z3946⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R u124 (R u122 Z3007 122) 124),Z4052⟩,⟨(R u18 Z886 18),(R u98 Z1942 98),Z3540,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4161,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z903 82),Z1955,Z3555⟩,⟨Z329,Z1158,Z2228,Z3831⟩,⟨(R u91 Z555 91),(R u122 (R u82 Z1323 82) 122),(R u59 Z2614 59),Z3952⟩,⟨(R Z771 u95 95),(R (R Z1656 u95 95) u128 128),(R (R u59 (R Z3042 u27 27) 59) u60 60),Z4059⟩⟩,⟨⟨(R u1 Z103 1),Z966,Z2031,Z3632⟩,⟨Z401,Z1196,Z2330,Z3878⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3973⟩,⟨Z787,(R u98 Z1736 98),(R (R Z3201 u61 61) u64 64),Z4081⟩⟩,⟨⟨(R Z191 u66 66),Z1052,Z2083,Z3688⟩,⟨(R u65 Z447 65),Z1218,Z2364,Z3912⟩,⟨Z652,Z1513,Z2795,Z3998⟩,⟨Z809,(R u34 Z1810 34),Z3378,Z4114⟩⟩,⟨⟨Z275,(R u18 Z1094 18),Z2170,Z3763⟩,⟨Z519,(R u91 Z1262 91),(R (R Z2460 u47 47) u64 64),Z3931⟩,⟨Z703,Z1545,(R u125 (R u122 Z2943 122) 125),Z4021⟩,⟨Z825,(R Z1904 u103 103),Z3491,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3591⟩,⟨Z343,(R (R Z1177 u95 95) u119 119),Z2241,Z3852⟩,⟨Z560,(R u91 Z1381 91),(R u116 Z2630 116),Z3958⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3154 125) 127),Z4064⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z997 82),Z2054,Z3639⟩,⟨Z406,Z1200,Z2335,Z3896⟩,⟨Z622,(R u125 Z1491 125),(R u125 Z2735 125),Z3978⟩,⟨Z791,(R u39 Z1751 39),Z3318,Z4085⟩⟩,⟨⟨(R u1 Z211 1),Z1064,Z2094,Z3726⟩,⟨Z455,Z1225,Z2370,Z3917⟩,⟨Z658,Z1525,Z2859,Z4006⟩,⟨Z813,(R u98 Z1829 98),Z3422,Z4119⟩⟩,⟨⟨Z287,(R u82 Z1113 82),(R u59 Z2184 59),Z3801⟩,⟨Z539,(R u91 Z1273 91),(R (R Z2485 u111 111) u128 128),Z3936⟩,⟨Z720,Z1550,(R u125 Z2956 125),Z4028⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z3500,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z941 u27 27),(R u39 Z2016 39),Z3604⟩,⟨(R Z351 u103 103),Z1182,(R (R Z2297 u47 47) u61 61),Z3857⟩,⟨Z585,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u124 (R u116 Z2682 116) 124),Z3963⟩,⟨Z779,(R u98 (R u65 Z1692 65) 98),(R u127 (R u125 Z3164 125) 127),Z4069⟩⟩,⟨⟨(R u65 Z128 65),(R u116 (R u82 Z1012 82) 116),(R Z2058 u103 103),Z3653⟩,⟨(R u1 Z423 1),Z1210,Z2343,Z3902⟩,⟨Z632,Z1500,Z2755,Z3986⟩,⟨Z795,(R u39 Z1765 39),Z3325,Z4093⟩⟩,⟨⟨(R u65 Z226 65),Z1074,Z2111,Z3738⟩,⟨Z489,Z1231,Z2376,Z3921⟩,⟨Z668,Z1530,(R (R (R Z2884 u52 52) u55 55) u64 64),Z4010⟩,⟨Z817,(R u39 Z1854 39),Z3460,Z4124⟩⟩,⟨⟨(R u39 Z307 39),Z1126,Z2211,Z3809⟩,⟨(R u91 Z544 91),Z1288,Z2512,Z3942⟩,⟨(R Z746 u47 47),Z1620,(R u124 (R u122 Z2995 122) 124),Z4033⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3521,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u91 Z960 91),(R u39 Z2020 39),Z3617⟩,⟨Z386,Z1189,(R u125 Z2308 125),Z3873⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1418 u27 27) u60 60),(R u116 (R Z2696 u114 114) 116),Z3968⟩,⟨Z783,(R u98 Z1730 98),Z3177,Z4074⟩⟩,⟨⟨Z146,Z1038,Z2065,Z3680⟩,⟨(R u65 Z440 65),Z1214,Z2357,Z3907⟩,⟨Z646,Z1504,Z2778,Z3992⟩,⟨Z805,(R Z1794 u103 103),Z3335,Z4097⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1081 18),(R u122 (R u98 Z2151 98) 122),Z3758⟩,⟨(R Z510 u66 66),Z1235,Z2435,Z3926⟩,⟨Z681,Z1539,(R u59 Z2926 59),Z4016⟩,⟨Z821,Z1877,Z3465,Z4129⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1153 u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3826⟩,⟨(R u91 Z548 91),(R u18 Z1302 18),(R u34 (R u18 Z2551 18) 34),Z3947⟩,⟨(R (R Z750 u31 31) u47 47),Z1646,(R u122 (R Z3016 u114 114) 122),Z4054⟩,⟨(R u18 Z887 18),(R u98 Z1943 98),Z3542,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4162,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z906 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3559⟩,⟨Z331,Z1161,Z2230,Z3832⟩,⟨Z556,(R u82 Z1331 82),(R (R Z2617 u52 52) u55 55),Z3955⟩,⟨(R Z772 u111 111),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u127 (R u125 Z3151 125) 127),Z4060⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z971 18),Z2051,Z3633⟩,⟨Z402,Z1197,Z2331,Z3879⟩,⟨Z619,(R (R Z1471 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3975⟩,⟨Z788,(R u98 Z1739 98),(R u125 (R u122 Z3209 122) 125),Z4082⟩⟩,⟨⟨Z194,Z1053,Z2088,Z3706⟩,⟨(R u65 Z449 65),Z1222,Z2367,Z3913⟩,⟨Z653,Z1514,(R Z2801 u114 114),Z3999⟩,⟨Z810,(R Z1824 u52 52),Z3395,Z4115⟩⟩,⟨⟨Z276,(R u82 Z1103 82),(R u59 Z2173 59),Z3764⟩,⟨Z525,(R u91 Z1264 91),Z2476,Z3932⟩,⟨Z716,Z1546,(R u125 (R u122 Z2944 122) 125),Z4023⟩,⟨Z828,Z1905,Z3495,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z917,Z2011,Z3594⟩,⟨(R Z348 u103 103),(R (R Z1179 u95 95) u119 119),(R Z2247 u60 60),Z3854⟩,⟨Z565,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3960⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R u127 (R u125 Z3161 125) 127),Z4065⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z999 82),Z2055,Z3641⟩,⟨(R u1 Z417 1),Z1201,Z2337,Z3897⟩,⟨Z628,(R u125 Z1492 125),(R u125 Z2744 125),Z3980⟩,⟨Z792,(R u39 Z1752 39),Z3319,Z4086⟩⟩,⟨⟨(R u1 Z213 1),Z1065,Z2102,Z3729⟩,⟨Z462,Z1226,Z2371,Z3918⟩,⟨Z659,Z1527,(R (R (R Z2880 u52 52) u55 55) u64 64),Z4007⟩,⟨Z814,(R u116 (R u98 Z1837 98) 116),Z3424,Z4120⟩⟩,⟨⟨Z288,(R u82 Z1114 82),(R u59 Z2186 59),Z3803⟩,⟨(R u91 Z541 91),(R u91 Z1274 91),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3937⟩,⟨Z721,Z1551,(R u125 Z2957 125),Z4029⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),Z3505,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z948 91),(R u39 Z2017 39),Z3613⟩,⟨(R Z352 u103 103),Z1184,(R (R Z2299 u47 47) u61 61),Z3861⟩,⟨Z588,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u124 (R u116 Z2690 116) 124),Z3965⟩,⟨Z780,(R u98 (R u65 Z1694 65) 98),(R u127 (R u125 Z3165 125) 127),Z4070⟩⟩,⟨⟨(R u65 Z129 65),Z1023,(R Z2059 u103 103),Z3661⟩,⟨(R u1 Z426 1),Z1211,Z2344,Z3903⟩,⟨Z633,Z1501,Z2756,Z3987⟩,⟨Z796,Z1770,Z3327,Z4094⟩⟩,⟨⟨(R u65 Z231 65),Z1075,Z2115,Z3739⟩,⟨Z497,Z1232,Z2378,Z3922⟩,⟨Z669,Z1532,(R u116 Z2904 116),Z4011⟩,⟨Z818,(R u39 Z1855 39),Z3462,Z4125⟩⟩,⟨⟨Z308,Z1129,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3813⟩,⟨Z545,(R u18 Z1290 18),Z2525,Z3943⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u124 (R u122 Z3003 122) 124),Z4050⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z3536,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z961 91),(R u39 Z2021 39),Z3618⟩,⟨Z388,Z1190,Z2309,Z3874⟩,⟨(R (R Z615 u92 92) u108 108),Z1447,Z2700,Z3970⟩,⟨Z784,(R u98 Z1731 98),(R (R (R Z3198 u58 58) u61 61) u64 64),Z4075⟩⟩,⟨⟨Z184,Z1046,Z2070,Z3682⟩,⟨(R u65 Z441 65),Z1215,Z2358,Z3908⟩,⟨Z647,Z1507,Z2779,Z3995⟩,⟨Z806,(R Z1795 u103 103),Z3337,Z4098⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1083 18),(R u122 (R u98 Z2160 98) 122),Z3759⟩,⟨Z512,Z1241,(R (R Z2456 u47 47) u64 64),Z3927⟩,⟨Z692,Z1540,(R u59 Z2927 59),Z4018⟩,⟨Z822,Z1887,Z3467,Z4130⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1154 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3827⟩,⟨(R u91 Z550 91),(R u18 Z1305 18),(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨Z751,(R (R Z1653 u92 92) u95 95),(R u63 (R u59 Z3029 59) 63),Z4055⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1944 98),Z3543,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3582⟩,⟨Z334,Z1167,Z2232,Z3835⟩,⟨(R u91 Z557 91),(R u122 (R u82 Z1332 82) 122),(R u116 Z2623 116),Z3956⟩,⟨(R (R Z773 u95 95) u111 111),Z1659,(R u127 (R u125 Z3152 125) 127),Z4061⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z972 18),Z2052,Z3635⟩,⟨Z403,Z1198,Z2332,Z3881⟩,⟨Z620,(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3976⟩,⟨Z789,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u125 (R u122 Z3210 122) 125),Z4083⟩⟩,⟨⟨(R u1 Z206 1),Z1057,Z2091,Z3719⟩,⟨(R u65 Z450 65),Z1223,Z2368,Z3914⟩,⟨Z656,Z1515,(R Z2804 u114 114),Z4000⟩,⟨Z811,(R u98 Z1826 98),Z3399,Z4116⟩⟩,⟨⟨Z281,(R u82 Z1107 82),(R u59 Z2178 59),Z3767⟩,⟨Z530,(R u91 Z1265 91),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3934⟩,⟨Z718,Z1548,(R u125 (R u122 Z2945 122) 125),Z4024⟩,⟨Z829,(R u34 Z1906 34),Z3496,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z936,(R u39 Z2013 39),Z3595⟩,⟨(R Z349 u103 103),(R (R Z1180 u95 95) u119 119),Z2276,Z3855⟩,⟨Z574,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u124 (R u116 Z2678 116) 124),Z3961⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R u127 (R u125 Z3162 125) 127),Z4066⟩⟩,⟨⟨(R u65 Z126 65),(R u116 (R u82 Z1000 82) 116),Z2056,Z3642⟩,⟨(R u1 Z420 1),Z1202,Z2339,Z3899⟩,⟨Z630,(R u125 Z1493 125),(R Z2749 u119 119),Z3982⟩,⟨Z793,(R u39 Z1763 39),Z3321,Z4091⟩⟩,⟨⟨(R u65 Z221 65),Z1069,Z2103,Z3733⟩,⟨Z472,Z1227,Z2374,Z3919⟩,⟨Z660,Z1528,(R (R (R Z2881 u52 52) u55 55) u64 64),Z4008⟩,⟨Z815,(R u98 Z1838 98),Z3434,Z4121⟩⟩,⟨⟨Z289,(R u82 Z1119 82),(R u59 Z2190 59),Z3806⟩,⟨Z542,(R u91 Z1277 91),(R (R Z2487 u108 108) u128 128),Z3939⟩,⟨Z722,Z1606,(R u124 (R u122 Z2992 122) 124),Z4030⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),Z3506,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z951 91),(R u39 Z2018 39),Z3614⟩,⟨Z353,Z1186,(R (R Z2300 u47 47) u61 61),Z3866⟩,⟨(R Z612 u92 92),Z1406,(R u124 (R u116 Z2691 116) 124),Z3966⟩,⟨Z781,(R u98 (R u65 Z1695 65) 98),(R u127 (R u125 Z3166 125) 127),Z4071⟩⟩,⟨⟨(R u65 Z130 65),Z1032,(R Z2060 u103 103),Z3663⟩,⟨Z429,Z1212,Z2345,Z3904⟩,⟨Z634,Z1502,Z2767,Z3988⟩,⟨Z797,Z1780,Z3328,Z4095⟩⟩,⟨⟨(R u65 Z232 65),Z1076,(R u34 Z2132 34),Z3741⟩,⟨Z498,Z1233,Z2379,Z3924⟩,⟨Z670,Z1534,(R (R Z2909 u119 119) u128 128),Z4012⟩,⟨Z819,(R u39 Z1866 39),Z3463,Z4127⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1151 u31 31) u55 55),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3816⟩,⟨(R u91 Z546 91),(R u18 Z1293 18),(R Z2538 u114 114),Z3945⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u124 (R u122 Z3004 122) 124),Z4051⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3538,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z962,Z2025,Z3619⟩,⟨Z399,Z1191,(R Z2324 u111 111),Z3875⟩,⟨(R (R Z616 u92 92) u108 108),Z1464,Z2710,Z3971⟩,⟨Z785,(R u98 Z1732 98),(R (R (R Z3199 u58 58) u61 61) u64 64),Z4076⟩⟩,⟨⟨Z185,Z1048,Z2076,Z3684⟩,⟨(R u65 Z443 65),Z1216,Z2359,Z3909⟩,⟨Z648,Z1509,Z2783,Z3996⟩,⟨Z807,Z1799,Z3339,Z4101⟩⟩,⟨⟨Z244,(R u18 Z1087 18),(R u98 Z2161 98),Z3761⟩,⟨Z513,Z1254,(R (R Z2458 u47 47) u64 64),Z3929⟩,⟨Z694,Z1541,(R u59 Z2928 59),Z4019⟩,⟨Z823,(R Z1900 u103 103),Z3488,Z4132⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1155 u31 31) u55 55),Z2224,Z3829⟩,⟨Z551,(R u82 Z1319 82),Z2594,Z3950⟩,⟨Z752,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u63 (R u59 Z3030 59) 63),Z4056⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),Z3546,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
