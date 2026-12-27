import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (lf 10671571094) (lf 68723570860077) (lf 1035953273856082082)) (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046766631) (lf 13490512007) (lf 132507057856689)) (node (node (lf 14161436819) (lf 15369355310) (lf 14161436819) (lf 14161436819)) (lf 96218677297294) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 972878684850651272) (lf 16644595832) (lf 972878684850651272) (lf 972878684850651272)) (lf 9002857885867424759956) (lf 9150562459341049888920) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (lf 53328528777241) (lf 139100906021021) (lf 6912794663)) (node (node (lf 25840603766799) (lf 105563719991326) (lf 25840603766799) (lf 25840603766799)) (lf 15637749897) (lf 15638012103) (lf 2007157)) (node (node (lf 954862087519273109) (lf 126456051843126) (lf 954862087519273109) (lf 954862087519273109)) (lf 132504104607919) (lf 14564368595) (lf 3227907)) (node (node (lf 87421711769747) (lf 14630600794) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 990912328639266970) (lf 3440961))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 368681) (lf 106115557171377) (lf 9150666052579048063144)) (node (node (lf 10671480967) (lf 12214255651) (lf 10671480967) (lf 10671480967)) (lf 7315234859) (lf 5167996941) (lf 139104664330421)) (node (node (lf 118207768879251) (lf 131953878499386) (lf 118207768879251) (lf 118207768879251)) (lf 63225878470707) (lf 14564384967) (lf 3424537)) (node (node (lf 6862900449933387776138) (lf 16107044965) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288604825) (lf 139103322218715) (lf 3211601))) (node (node (node (lf 1812062219) (lf 117657945423896) (lf 1812062219) (lf 1812062219)) (lf 56628540137479) (lf 630857) (lf 132507057627309)) (node (node (lf 1543675923) (lf 16107044899) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 13557612686) (lf 1117025763931635894)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 7852171315) (lf 136903762043093) (lf 3260709)) (node (node (lf 121506572181645) (lf 133057014022256) (lf 121506572181645) (lf 121506572181645)) (lf 103916399583387) (lf 9298167940976811344028) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (lf 18144022470681) (lf 68723839311917) (lf 860261)) (node (node (lf 95117487743115) (lf 15369207836) (lf 95117487743115) (lf 95117487743115)) (lf 7046897705) (lf 14430036103) (lf 16175169712)) (node (node (lf 46731190542357) (lf 133052584837166) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 8043744303020015894674) (lf 1711436585126035516)) (node (node (lf 32437673631771) (lf 14362124374) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 1558296054712647754) (lf 3211577))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 35736342700049) (lf 139101174472877) (lf 15503777959)) (node (node (lf 96216999387275) (lf 119857371365406) (lf 96216999387275) (lf 96216999387275)) (lf 58827831861259) (lf 15638012041) (lf 68727329415253)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 14832836821) (lf 3326211)) (node (node (lf 102814874558611) (lf 138553095848026) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 53332555817037) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (lf 1482915) (lf 12953551024) (lf 7315742763)) (node (node (lf 3288473615) (lf 12885426211) (lf 3288473615) (lf 3288473615)) (lf 7315365933) (lf 7315628109) (lf 9298262528114529304756)) (node (node (lf 100615582834823) (lf 12885450816) (lf 100615582834823) (lf 100615582834823)) (lf 102816619602099) (lf 972895731106496662) (lf 3391773)) (node (node (lf 1286173) (lf 16643981413) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 139103053766861) (lf 3424599))) (node (node (node (lf 5033385995) (lf 126454038577176) (lf 5033385995) (lf 5033385995)) (lf 127005338443943) (lf 1745091) (lf 925803)) (node (node (lf 3422773267) (lf 16643981347) (lf 3422773267) (lf 3422773267)) (lf 3288719375) (lf 7584096273) (lf 1693419988130267192)) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (lf 4094074901) (lf 123709622509721) (lf 3211559)) (node (node (lf 990878240020267148) (lf 138554706460786) (lf 990878240020267148) (lf 990878240020267148)) (lf 103366643826842) (lf 1843297) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (lf 18144022437905) (lf 106115557187765) (lf 1908965)) (node (node (lf 112710479126669) (lf 133051376877596) (lf 112710479126669) (lf 112710479126669)) (lf 12416524455) (lf 598087) (lf 64329148424243)) (node (node (lf 99516071190675) (lf 105565330604086) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 1744981) (lf 139104597410012)) (node (node (lf 50029725442059) (lf 131955757547606) (lf 50029725442059) (lf 50029725442059)) (lf 1396146124410372118) (lf 121510733439179) (lf 3391803))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 10134560903) (lf 10134560903)) (lf 319523) (lf 9298010295745849426076) (lf 108807456308923179341512744)) (node (node (lf 9731956871) (lf 126454441230366) (lf 9731956871) (lf 9731956871)) (lf 102816082649227) (lf 58829979607051) (lf 112434676557187076642734132)) (node (node (lf 47832446984211) (lf 13087752250) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607889) (lf 14832803989) (lf 3547567)) (node (node (lf 120409073885339) (lf 131956428636256) (lf 120409073885339) (lf 120409073885339)) (lf 94300641436780481642561560) (lf 68725987057749) (lf 3293509))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 1482925) (lf 614467) (lf 7181262891)) (node (node (lf 97316510998665) (lf 14362632278) (lf 97316510998665) (lf 97316510998665)) (lf 15906218155) (lf 15906611405) (lf 2040023)) (node (node (lf 100615985488007) (lf 123158187999296) (lf 100615985488007) (lf 100615985488007)) (lf 102816619585683) (lf 66526963769431) (lf 3359007)) (node (node (lf 85837127663781805736280076) (lf 131956831289446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1531963) (lf 123709890928797) (lf 3359067))) (node (node (node (lf 11476770955) (lf 136349643374616) (lf 11476770955) (lf 11476770955)) (lf 127005338427527) (lf 1745101) (lf 876591)) (node (node (lf 10403094675) (lf 102266258800686) (lf 10403094675) (lf 10403094675)) (lf 97318524510375) (lf 63228026200147) (lf 16712114393)) (node (node (lf 119309428007063) (lf 15436636262) (lf 119309428007063) (lf 119309428007063)) (lf 12148170901) (lf 136904298930389) (lf 3309867)) (node (lf 990895282651824268) (lf 1548349) (lf 15101296856) (lf 3211625)))) (node (node (node (node (lf 873787397950750854) (lf 3187075) (lf 873787397950750854) (lf 873787397950750854)) (lf 53328528793617) (lf 103916399665309) (lf 7047274567)) (node (node (lf 918828892453707914) (lf 10940039198) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653513) (lf 598025) (lf 1666395090623021106)) (node (node (lf 99516339658901) (lf 119858981978166) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 5704933397) (lf 1139544861982818492)) (node (node (lf 32437673615371) (lf 123159932829786) (lf 32437673615371) (lf 32437673615371)) (lf 1515577) (lf 120960977617098) (lf 3277117))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 1368227) (lf 1441187618913452080) (lf 136905372803273)) (node (node (lf 96217938911371) (lf 136350046027806) (lf 96217938911371) (lf 96217938911371)) (lf 1417261) (lf 981896882577490058) (lf 134706483601589)) (node (node (lf 47832446984199) (lf 12483076154) (lf 47832446984199) (lf 47832446984199)) (lf 32439284441139) (lf 1540279456911474758) (lf 3277077)) (node (node (lf 120407194820747) (lf 15435874405) (lf 120407194820747) (lf 120407194820747)) (lf 101717107875993) (lf 68725987057693) (lf 3293511))) (node (node (node (lf 900812294652502150) (lf 100065759117336) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 1663171) (lf 68726792233005)) (node (node (lf 96766755192972) (lf 15435874339) (lf 96766755192972) (lf 96766755192972)) (lf 12684992653) (lf 1654982) (lf 1990839)) (node (node (lf 7896026205551489900690) (lf 12885770304) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3522847)) (node (node (lf 121506572230805) (lf 16107044970) (lf 121506572230805) (lf 121506572230805)) (lf 1414163272302936090) (lf 139103053717661) (lf 3539291))) (node (node (node (lf 13624270987) (lf 95667980976156) (lf 13624270987) (lf 13624270987)) (lf 8486322021408760414342) (lf 1630279) (lf 7584194665)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (lf 96768768688294) (lf 102158438002440724053245970) (lf 136905641238745)) (node (node (lf 972861642219094152) (lf 16107724912) (lf 972861642219094152) (lf 972861642219094152)) (lf 16443187381) (lf 123709622395033) (lf 3277107)) (node (lf 1288047087694561294) (lf 68723839311931) (lf 15101296856) (lf 3162479))))) (node (node (node (node (node (lf 548871) (lf 3506547) (lf 548871) (lf 548871)) (lf 10671571086) (lf 68723570860061) (lf 8929260084949279064226)) (node (node (lf 15944059559947) (lf 117658213859356) (lf 15944059559947) (lf 15944059559947)) (lf 3825606697) (lf 127008023060679) (lf 16175169768)) (node (node (lf 7748434236364146507923) (lf 126455514972206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 120410819158163) (lf 1711436585663037532)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 9150593986187843141784) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (lf 35736342732817) (lf 106115557138589) (lf 15638257863)) (node (node (lf 25840603750407) (lf 10603749406) (lf 25840603750407) (lf 25840603750407)) (lf 1400875) (lf 13490512009) (lf 68727597867123)) (node (node (lf 1237015) (lf 12214681654) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 14832804051) (lf 3260675)) (node (node (lf 87421711769739) (lf 131956025983066) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023607) (lf 120410617757850) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 15369109520) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10773348927599370633250) (lf 106115490054320) (lf 9150634525732254580904)) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (lf 4094042157) (lf 761933) (lf 9298276040563618513108)) (node (node (lf 87421443301511) (lf 133053390143546) (lf 87421443301511) (lf 87421443301511)) (lf 63225610002451) (lf 118211661586583) (lf 3490073)) (node (node (lf 8043492070650799079562) (lf 16108003440) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 136902151184553) (lf 123709890977949) (lf 3162451))) (node (node (node (lf 2885804043) (lf 119856968712216) (lf 2885804043) (lf 2885804043)) (lf 88859811084653856798556166) (lf 11953940565911115726914) (lf 1135039063399366860)) (node (node (lf 1812111379) (lf 16107462768) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 7584096333) (lf 2039929)) (node (node (lf 48932092911641) (lf 14362001475) (lf 48932092911641) (lf 48932092911641)) (lf 4094107701) (lf 119311441764505) (lf 3309861)) (node (node (lf 121508719730837) (lf 136355548954736) (lf 121508719730837) (lf 121508719730837)) (lf 102816351084699) (lf 9298167940976811278492) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 18144022470673) (lf 68723839311901) (lf 893029)) (node (node (lf 95118293049483) (lf 126454307012636) (lf 95118293049483) (lf 95118293049483)) (lf 7046766601) (lf 15503777927) (lf 16175136944)) (node (node (lf 10182981059645284720658) (lf 136351119769646) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416572945) (lf 8929188018558074372242) (lf 139104664527069)) (node (node (lf 50029859676187) (lf 15369683030) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828646) (lf 1558296054712647706) (lf 3277113))) (node (node (node (lf 4764917767) (lf 83572547584016) (lf 4764917767) (lf 4764917767)) (lf 53328528744465) (lf 139101174472861) (lf 1044962122311188646)) (node (node (lf 9731956875) (lf 123155906297886) (lf 9731956875) (lf 9731956875)) (lf 90068884478223274941366282) (lf 1044953874296258696) (lf 68727597867093)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 16443449557) (lf 3350935)) (node (node (lf 120407060603027) (lf 15369764960) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 68725987057755) (lf 3195205))) (node (node (node (lf 92919001325703) (lf 133050571571216) (lf 92919001325703) (lf 92919001325703)) (lf 1417385) (lf 12953518256) (lf 59930565173323)) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (lf 11879686315) (lf 14832738507) (lf 9298276040562678857908)) (node (node (lf 118207768879239) (lf 13087801408) (lf 118207768879239) (lf 118207768879239)) (lf 102816485367955) (lf 1777753) (lf 3440925)) (node (node (lf 51129237069845) (lf 16644874360) (lf 51129237069845) (lf 51129237069845)) (lf 9150449853405433594008) (lf 121510733389981) (lf 3490135))) (node (node (node (lf 5033517067) (lf 10201415704) (lf 5033517067) (lf 5033517067)) (lf 100616656707719) (lf 1679561) (lf 925799)) (node (node (lf 5570256915) (lf 16644333688) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 1513271052548505616) (lf 1693419988130136120)) (node (node (lf 101715094462613) (lf 15033983072) (lf 101715094462613) (lf 101715094462613)) (lf 7852236853) (lf 136903762043081) (lf 3309863)) (node (node (lf 990895282651873428) (lf 138555109113976) (lf 990895282651873428) (lf 990895282651873428)) (lf 103366643761306) (lf 6510321753) (lf 3162467)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (lf 35736342749209) (lf 106115557187757) (lf 1941733)) (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (lf 11342766217) (lf 7047028807) (lf 1666395641519816786)) (node (node (lf 117108257235091) (lf 12214362166) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 5973385299) (lf 139104597409980)) (node (node (lf 50031738724379) (lf 133055269191766) (lf 50031738724379) (lf 50031738724379)) (lf 12282388647) (lf 121510733439131) (lf 3440955))) (node (node (node (lf 11208302727) (lf 95667175669776) (lf 11208302727) (lf 11208302727)) (lf 352291) (lf 1581121) (lf 136905372803303)) (node (node (lf 96217938927759) (lf 10604068894) (lf 96217938927759) (lf 96217938927759)) (lf 837765199746654370) (lf 12175328511995280900106) (lf 139104933028083)) (node (node (lf 30238650327047) (lf 117660227125306) (lf 30238650327047) (lf 30238650327047)) (lf 7084346957107568115856) (lf 16443416725) (lf 3383707)) (node (node (lf 102815008776339) (lf 133055940280416) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 53332555767837) (lf 3342661))) (node (node (node (lf 110512261177481) (lf 86871619387416) (lf 110512261177481) (lf 110512261177481)) (lf 1876141) (lf 680003) (lf 1941613)) (node (node (lf 792713258540826760) (lf 14630469667) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685025453) (lf 14832738445) (lf 2039991)) (node (node (lf 118208171532423) (lf 12885729344) (lf 118208171532423) (lf 118208171532423)) (lf 133603213598867) (lf 53332287348761) (lf 3408159)) (node (node (lf 85837127663781805736230924) (lf 133056342933606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064487979) (lf 139103322218701) (lf 3391835))) (node (node (node (lf 13624254603) (lf 138548666662936) (lf 13624254603) (lf 13624254603)) (lf 6715398561535624495238) (lf 1876173) (lf 843823)) (node (node (lf 12013707411) (lf 105564793733166) (lf 12013707411) (lf 12013707411)) (lf 97318524510351) (lf 63228026216531) (lf 16712114361)) (node (node (lf 101715094446217) (lf 868419) (lf 101715094446217) (lf 101715094446217)) (lf 16443154611) (lf 123709622493337) (lf 3326251)) (node (lf 1302559) (lf 35738222026805) (lf 15101296856) (lf 3309929)))) (node (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 53330676293663) (lf 139100906021045) (lf 7047274535)) (node (node (lf 1171471) (lf 95668115193886) (lf 1171471) (lf 1171471)) (lf 15637815465) (lf 7047159881) (lf 16443662547)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 97318524493969) (lf 7852499029) (lf 3162371)) (node (node (lf 50029859659787) (lf 14630559834) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558581) (lf 990912328639266970) (lf 3350935))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 1400995) (lf 1441187618913452064) (lf 136905372803241)) (node (node (lf 10671480971) (lf 138549069316126) (lf 10671480971) (lf 10671480971)) (lf 3288703019) (lf 630859) (lf 139104933028053)) (node (node (lf 84022336846697872777953286) (lf 15369453626) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 63225610018867) (lf 1540279456911474710) (lf 3326229)) (node (node (lf 120409073901723) (lf 15436914790) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3342663))) (node (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (lf 30239724216359) (lf 1728707) (lf 110016382146554406048989228)) (node (node (lf 96766755192968) (lf 15436374118) (lf 96766755192968) (lf 96766755192968)) (lf 15906349229) (lf 13557612686) (lf 1892567)) (node (node (lf 7896026202252887867526) (lf 131954281152576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8929061901273685835922) (lf 66526963769369) (lf 3178789)) (node (node (lf 103914386186381) (lf 16241279082) (lf 103914386186381) (lf 103914386186381)) (lf 1414162721943142426) (lf 139103053652125) (lf 3244381))) (node (node (node (lf 11476885643) (lf 100066027552796) (lf 11476885643) (lf 11476885643)) (lf 1384489) (lf 12027736542807803314182) (lf 925805)) (node (node (lf 14161207443) (lf 119858445107246) (lf 14161207443) (lf 14161207443)) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 136905641107641)) (node (node (lf 972878684850667668) (lf 16241279043) (lf 972878684850667668) (lf 972878684850667668)) (lf 12685058197) (lf 136904298930329) (lf 3309875)) (node (lf 1288046537603203086) (lf 33539064504349) (lf 1859683) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3539315) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10671538318) (lf 35738221977629) (lf 1089996469384528034)) (node (node (lf 24740957921293) (lf 119857237147676) (lf 24740957921293) (lf 24740957921293)) (lf 3288670217) (lf 118210990497927) (lf 132506990739632)) (node (node (lf 1220629) (lf 11677810734) (lf 1220629) (lf 1220629)) (lf 35737416622097) (lf 120410953375891) (lf 1711436585663037500)) (node (node (lf 17044376608787) (lf 119861129461846) (lf 17044376608787) (lf 17044376608787)) (lf 31339772796951) (lf 1794139) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (lf 53328528777233) (lf 139101174472885) (lf 15638257831)) (node (node (lf 9961448974183116652550) (lf 13087522846) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 58827831877675) (lf 15638143177) (lf 66528306159701)) (node (node (lf 17044108140563) (lf 131953610063926) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 16443416787) (lf 3285391)) (node (node (lf 102815008792731) (lf 133055537627226) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 1810525) (lf 3522881))) (node (node (node (lf 22541129293831) (lf 126453501706256) (lf 22541129293831) (lf 22541129293831)) (lf 1384611) (lf 106115490054320) (lf 7315742819)) (node (node (lf 11745353871) (lf 12482723875) (lf 11745353871) (lf 11745353871)) (lf 3288702989) (lf 893005) (lf 9298276040563618513076)) (node (node (lf 100615985504407) (lf 136351925076026) (lf 100615985504407) (lf 100615985504407)) (lf 92484965266054652776169490) (lf 14430134423) (lf 3522841)) (node (node (lf 8043618171440365453450) (lf 16241279077) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 136902151184537) (lf 139103053766869) (lf 3359063))) (node (node (node (lf 5033287691) (lf 123155503644696) (lf 5033287691) (lf 5033287691)) (lf 100617059377319) (lf 1646787) (lf 1080994217999302828)) (node (node (lf 3422724115) (lf 16241279011) (lf 3422724115) (lf 3422724115)) (lf 26941189316623) (lf 6510190609) (lf 66528305946681)) (node (node (lf 84628054252200188107210772) (lf 14362894422) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639445) (lf 123709622509769) (lf 3326245)) (node (node (lf 121508719730829) (lf 138554572243056) (lf 121508719730829) (lf 121508719730829)) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (lf 35736342749213) (lf 68723570745373) (lf 958565)) (node (node (lf 112710479093899) (lf 10469851164) (lf 112710479093899) (lf 112710479093899)) (lf 89464347826477860678582280) (lf 8486466154191170060422) (lf 132506990739632)) (node (node (lf 10182981059645553156114) (lf 138550143057966) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446953) (lf 8929206032956583854226) (lf 139104664395965)) (node (node (lf 50029725442067) (lf 126458199326806) (lf 50029725442067) (lf 50029725442067)) (lf 1396146674501828630) (lf 1558296054712582170) (lf 3326265))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 53330676293657) (lf 139100905971869) (lf 1908841)) (node (node (lf 87420906365063) (lf 10604027934) (lf 87420906365063) (lf 87420906365063)) (lf 102816082665643) (lf 1663051) (lf 68727597867061)) (node (node (lf 30238650327059) (lf 105565599039546) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607913) (lf 14564368533) (lf 3449251)) (node (node (lf 102814874558603) (lf 126458870415456) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023593) (lf 53332555816989) (lf 3227973))) (node (node (node (lf 110511187370119) (lf 136349106503696) (lf 110511187370119) (lf 110511187370119)) (lf 1482921) (lf 106115490054320) (lf 7181459531)) (node (node (lf 97316511015053) (lf 1597603) (lf 97316511015053) (lf 97316511015053)) (lf 12684992683) (lf 15906480331) (lf 2040051)) (node (node (lf 100615985488019) (lf 117660629778496) (lf 100615985488019) (lf 100615985488019)) (lf 133603213615283) (lf 53332287348821) (lf 3490077)) (node (node (lf 51131384569877) (lf 16913309820) (lf 51131384569877) (lf 51131384569877)) (lf 9150418326558640242840) (lf 139103053766813) (lf 3539287))) (node (node (node (lf 9597722763) (lf 131951596797976) (lf 9597722763) (lf 9597722763)) (lf 100617059360903) (lf 1745097) (lf 925743)) (node (node (lf 5570453523) (lf 16912769148) (lf 5570453523) (lf 5570453523)) (lf 3154468879) (lf 1728595) (lf 1693419987324829752)) (node (node (lf 101715094462601) (lf 1876163) (lf 101715094462601) (lf 101715094462601)) (lf 12416622771) (lf 119311441666201) (lf 3424553)) (node (lf 990895282651873420) (lf 846779546229620890) (lf 6510321697) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (lf 53328528793625) (lf 106115557187741) (lf 2007269)) (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 15637749927) (lf 729161) (lf 1666395641519816754)) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526737) (lf 6241820755) (lf 139104597278908)) (node (node (lf 32437673615379) (lf 136353804124246) (lf 32437673615379) (lf 32437673615379)) (lf 12282290327) (lf 121510733373595) (lf 3506491))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 417827) (lf 35738222010417) (lf 132506789404873)) (node (node (lf 10671497359) (lf 131951999451166) (lf 10671497359) (lf 10671497359)) (lf 783720904639398026) (lf 14698520779) (lf 139104664576213)) (node (node (lf 47830836371463) (lf 119859250413626) (lf 47830836371463) (lf 47830836371463)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 120407194820755) (lf 136354475212896) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 68725987057741) (lf 3162439))) (node (node (node (lf 110512261243017) (lf 10939990040) (lf 110512261243017) (lf 110512261243017)) (lf 1876149) (lf 811075) (lf 68727060930667)) (node (node (lf 79724123619464) (lf 14631067738) (lf 79724123619464) (lf 79724123619464)) (lf 11879686285) (lf 15906480269) (lf 1990887)) (node (node (lf 118209782210711) (lf 15369502784) (lf 118209782210711) (lf 118209782210711)) (lf 6863008549520194945170) (lf 66526426882121) (lf 3440927)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (lf 1414163272303001642) (lf 123709890863261) (lf 3440987))) (node (node (node (lf 10403045515) (lf 86871887822876) (lf 10403045515) (lf 10403045515)) (lf 8486322024707362447522) (lf 1876181) (lf 1648379043383132206)) (node (node (lf 14161191059) (lf 11677491246) (lf 14161191059) (lf 14161191059)) (lf 97318524477583) (lf 63227757748243) (lf 16712016089)) (node (node (lf 119309428007049) (lf 1597546) (lf 119309428007049) (lf 119309428007049)) (lf 12685090997) (lf 136903762026649) (lf 3211569)) (node (lf 1288047087694594070) (lf 35738222026797) (lf 1843420) (lf 3244397)))) (node (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (lf 18143888220177) (lf 103916399599773) (lf 6913024071)) (node (node (lf 17043571204107) (lf 100066161770526) (lf 17043571204107) (lf 17043571204107)) (lf 12416524425) (lf 7047028745) (lf 16443662515)) (node (node (lf 954862087250813074) (lf 12214640694) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030849705) (lf 6241820693) (lf 3187075)) (node (node (lf 50031738740763) (lf 15369715802) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 120960977617050) (lf 3375425))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 1466531) (lf 1441187618913386528) (lf 132506789159081)) (node (node (lf 11745222795) (lf 11677319203) (lf 11745222795) (lf 11745222795)) (lf 4094009387) (lf 6241755211) (lf 139104933028021)) (node (node (lf 87421443301523) (lf 126456320278586) (lf 87421443301523) (lf 87421443301523)) (lf 63225878454323) (lf 1540279456911376406) (lf 3277079)) (node (node (lf 120409073868947) (lf 868453) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184565) (lf 123709890978005) (lf 3293515))) (node (node (node (lf 1006739467) (lf 105563317338136) (lf 1006739467) (lf 1006739467)) (lf 56628540153895) (lf 1859779) (lf 139104396091597)) (node (node (lf 96766755176584) (lf 868387) (lf 96766755176584) (lf 96766755176584)) (lf 15906218125) (lf 1654926) (lf 1892535)) (node (node (lf 7896026205551489900678) (lf 133053792796736) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1482805) (lf 103972048106303450790821912) (lf 3195173)) (node (node (lf 121506572230797) (lf 16643981418) (lf 121506572230797) (lf 121506572230797)) (lf 103916399648939) (lf 9298167940976811344076) (lf 3318163))) (node (node (node (lf 13624369291) (lf 102265050841116) (lf 13624369291) (lf 13624369291)) (lf 3288670247) (lf 14430052551) (lf 925801)) (node (node (lf 12013756563) (lf 123156980039726) (lf 12013756563) (lf 12013756563)) (lf 96768768688270) (lf 120410953392339) (lf 1121530463204868280)) (node (node (lf 7969822186296669536392) (lf 16241942642) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443220149) (lf 136903761928345) (lf 3359031)) (node (lf 87421510402190) (lf 68723570860085) (lf 63229100089443) (lf 3359091))))) (node (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (lf 87421510402190) (lf 68723839311925) (lf 827491)) (node (node (lf 86321394720907) (lf 123155772080156) (lf 86321394720907) (lf 86321394720907)) (lf 7046832169) (lf 15503909063) (lf 132506990739632)) (node (node (lf 15944596496403) (lf 131953073193006) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 133605361344659) (lf 1711436585662906428)) (node (node (lf 17044376608779) (lf 123159664394326) (lf 17044376608779) (lf 17044376608779)) (lf 31339772698647) (lf 51133398212635) (lf 3178809))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (lf 53330676293661) (lf 106115557073053) (lf 128108608413863)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (lf 58827831894059) (lf 14564270217) (lf 66528306159669)) (node (node (lf 30238650343447) (lf 133053121708086) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 14295916693) (lf 3293443)) (node (node (lf 120407194837147) (lf 136354072559706) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 53332555817045) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 9664544784) (lf 40133852274697) (lf 40133852274697)) (lf 1417379) (lf 12953551032) (lf 7315742795)) (node (node (lf 6420178585566483398790) (lf 12483584058) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315267629) (lf 630797) (lf 9150688575524852891828)) (node (node (lf 118208171548823) (lf 138550948364346) (lf 118208171548823) (lf 118208171548823)) (lf 92487031319405306755432466) (lf 14430036119) (lf 3244315)) (node (node (lf 8043618172539877081226) (lf 16242221170) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136901614182553) (lf 121510733455517) (lf 3408215))) (node (node (node (lf 2885902347) (lf 15369175064) (lf 2885902347) (lf 2885902347)) (lf 96218610196615) (lf 1679555) (lf 1135037413527748780)) (node (node (lf 1812127763) (lf 16241680498) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 6510157841) (lf 1693419988130267224)) (node (node (lf 84628054252200188107210760) (lf 14631329882) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7852204085) (lf 136904298930391) (lf 3162407)) (node (node (lf 846763051944411276) (lf 136355683172466) (lf 846763051944411276) (lf 846763051944411276)) (lf 103366643826858) (lf 9298167940976408625308) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (lf 53328528793629) (lf 95509714816837451367415836) (lf 1876195)) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 11879653543) (lf 1646665) (lf 1990771)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446929) (lf 8929206034056095482002) (lf 139104127525053)) (node (node (lf 32437539397643) (lf 14362165334) (lf 32437539397643) (lf 32437539397643)) (lf 1396146674501730326) (lf 1558295504352788506) (lf 3359035))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (lf 53330676293649) (lf 139100905906333) (lf 66527500754985)) (node (node (lf 96216999387271) (lf 15369224222) (lf 96216999387271) (lf 96216999387271)) (lf 96218878664843) (lf 58829979623499) (lf 112434676543674628493180980)) (node (node (lf 47830836371475) (lf 12482797626) (lf 47830836371475) (lf 47830836371475)) (lf 132503030800529) (lf 16443482325) (lf 3514795)) (node (node (lf 120407060603019) (lf 15033253984) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023577) (lf 68725718605853) (lf 3260741))) (node (node (node (lf 92919001391241) (lf 138548129792016) (lf 92919001391241) (lf 92919001391241)) (lf 1876137) (lf 581699) (lf 7181459499)) (node (node (lf 97316511015049) (lf 14362001443) (lf 97316511015049) (lf 97316511015049)) (lf 11611234445) (lf 13758980237) (lf 2040039)) (node (node (lf 118208171532435) (lf 119859653066816) (lf 118208171532435) (lf 118208171532435)) (lf 133602810945683) (lf 53332287348809) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 15435907174) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150449853405433495704) (lf 139103322218709) (lf 3293529))) (node (node (node (lf 10403029131) (lf 133051108442136) (lf 10403029131) (lf 10403029131)) (lf 127005875364007) (lf 1876169) (lf 876647)) (node (node (lf 10134659219) (lf 100067235512366) (lf 10134659219) (lf 10134659219)) (lf 3154436111) (lf 63227757764691) (lf 16712114409)) (node (node (lf 119307280507017) (lf 15435874371) (lf 119307280507017) (lf 119307280507017)) (lf 12685058227) (lf 136903762043033) (lf 3244331)) (node (lf 8117414155484147122316) (lf 102816283967642) (lf 1585320401323098144) (lf 3178857)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 35736342749201) (lf 139101174472891) (lf 1892455)) (node (node (lf 918828891648401546) (lf 10603487262) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416589993) (lf 860233) (lf 1666395641519685682)) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 7852433491) (lf 139104060407996)) (node (node (lf 50029859659795) (lf 138552827412566) (lf 50029859659795) (lf 50029859659795)) (lf 828762948696850582) (lf 120410684874907) (lf 3522875))) (node (node (node (lf 10134610055) (lf 102264245534736) (lf 10134610055) (lf 10134610055)) (lf 811043) (lf 11806208974138999439392) (lf 132506789404841)) (node (node (lf 11745239183) (lf 133051511095326) (lf 11745239183) (lf 11745239183)) (lf 837764100167843978) (lf 14698504331) (lf 139104664576181)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 1761367) (lf 3178773)) (node (node (lf 102815008776331) (lf 138553498501216) (lf 102815008776331) (lf 102815008776331)) (lf 106115288719513) (lf 53332555702301) (lf 3211591))) (node (node (node (lf 900812294115631238) (lf 95667712540696) (lf 900812294115631238) (lf 900812294115631238)) (lf 1026919682631073954) (lf 1630403) (lf 68726792478765)) (node (node (lf 792713258540826760) (lf 15033720928) (lf 792713258540826760) (lf 792713258540826760)) (lf 15906250925) (lf 13624729743) (lf 1990871)) (node (node (lf 7895918115861830975622) (lf 126456722931776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8929061901273753084066) (lf 66526426882073) (lf 3490079)) (node (node (lf 103914386186389) (lf 138553901154406) (lf 103914386186389) (lf 103914386186389)) (lf 1414163272303001626) (lf 139103322218653) (lf 3490139))) (node (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (lf 8486285992611741450374) (lf 1026937276964864194) (lf 1974385)) (node (node (lf 10403111059) (lf 13087653934) (lf 10403111059) (lf 10403111059)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 16712016057)) (node (node (lf 828746454143238280) (lf 16107044931) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416622741) (lf 136904298930377) (lf 3162419)) (node (lf 1288047087694594062) (lf 35738222026781) (lf 1843416) (lf 3309933)))) (node (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (lf 35736342732825) (lf 139100906021037) (lf 6913024039)) (node (node (lf 17043571204103) (lf 102265185058846) (lf 17043571204103) (lf 17043571204103)) (lf 15637881001) (lf 14564270279) (lf 1099011914909499570)) (node (node (lf 954862087519248530) (lf 15369420854) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783057) (lf 7852433429) (lf 3195139)) (node (node (lf 85232590957988797898440714) (lf 126458467762266) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558569) (lf 120960977551514) (lf 3408193))) (node (node (node (lf 13355901063) (lf 119856431841296) (lf 13355901063) (lf 13355901063)) (lf 1859747) (lf 1441187618644951072) (lf 136904835670185)) (node (node (lf 96217938911367) (lf 11678277678) (lf 96217938911367) (lf 96217938911367)) (lf 3020251149) (lf 7315497035) (lf 136905641074869)) (node (node (lf 100615582834835) (lf 12483117114) (lf 100615582834835) (lf 100615582834835)) (lf 32439284424723) (lf 1540278906820018198) (lf 3375385)) (node (node (lf 120409073868939) (lf 1876074) (lf 120409073868939) (lf 120409073868939)) (lf 136901614280857) (lf 123709890977997) (lf 3342667))) (node (node (node (lf 2885787659) (lf 13087473688) (lf 2885787659) (lf 2885787659)) (lf 56628540203047) (lf 598083) (lf 139104396091565)) (node (node (lf 1204243) (lf 1335402) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 1622158) (lf 1761463)) (node (node (lf 7896026205551422750854) (lf 136352327729216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187605) (lf 123709622509781) (lf 3227941)) (node (node (lf 103914386137229) (lf 16912449642) (lf 103914386137229) (lf 103914386137229)) (lf 103916399648923) (lf 8265136760400524181660) (lf 3375457))) (node (node (node (lf 13624500363) (lf 105563585773596) (lf 13624500363) (lf 13624500363)) (lf 3825541159) (lf 15503794375) (lf 925745)) (node (node (lf 14161240211) (lf 11677769774) (lf 14161240211) (lf 14161240211)) (lf 96768768655502) (lf 118211795902611) (lf 2072701)) (node (node (lf 972878684850667656) (lf 16643981379) (lf 972878684850667656) (lf 972878684850667656)) (lf 16443154581) (lf 9150593986187843240136) (lf 3408183)) (node (lf 87421510402190) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27b64e8866d1205 0x27b43358673120d 0x1d46414875093db 0x27c60fa89ef8f3a) (w 0x21a24f9c07709b9 0x27bc21e49f58ab6 0x26c42ad886c93ef 0x6740fa49f993c6)) (q (w 0x27f605b84dc93f7 0x26b23d2c7310f49 0x1e8a4fac9d513ea 0x27fe3ab843f0e5e) (w 0x1e84500c8131021 0x10fc502c6e91407 0x28260ce8936940f 0x1f8a505c56d08ed))) (q (q (w 0x283e4088a0d9026 0x2032508c7510fbd 0x26c26e4a139052 0x1cb440886ea942b) (w 0x1e3e414878e9023 0x285e45a84e9105d 0x90c3d887dd0ec5 0x284c3be4a1988c6)) (q (w 0x286e23c84d89427 0x137a50ec48709b1 0x1d426e4a1f80f2 0x288e25b859f1443) (w 0x137a3acc7310eb1 0xe426f4a258162 0x28a609b89fa944f 0xfdc4474a2b8436)))) (q (q (q (w 0x28be23c84de945b 0x28ba518c0b509bd 0x50c1024a338136 0x28de06282fe946b) (w 0x19a451cc66f13a1 0x28f60ce81f69477 0x85c4204a3f8436 0x121c4224a418436)) (q (w 0xd4c00c4a43907a 0x20643bb4a45847a 0x291e0aa82068eef 0x190a524c3a30715) (w 0x10e2525c4a10c4e 0x49c0fc443987f2 0xb443894a4d842a 0x1e3c3ce4a4f859a))) (q (q (w 0x7e2529c3d514a3 0x17044b04a558eaa 0x7e252bc94f12a2 0x251a52cc43d13de) (w 0x95a52dc961082a 0x15e42fb4a5d8776 0x10ac210892c94bf 0x20843f04a5b94b6)) (q (w 0x15ec2fb4a61903e 0x299621083e894c7 0x80a533c1470409 0x234400c4a69818a) (w 0x3144774a6b92ca 0x29be399881c94db 0x1f92538c3b902ed 0x29ce3d187e58fce))))) (q (q (q (q (w 0x1e0253ac32d0895 0x29de1c7872d8e5a 0x29e640f88210f3d 0x20a43e84a7b887a) (w 0x1e5253ec7df0fa3 0x20843c84a7f8e5e 0x1f5a540c7530f23 0x235400c4a7f94fe)) (q (w 0x1f4440e48d592ce 0x252c46580189507 0x235c4b580189197 0x24c44638018950b) (w 0x2a1e0d081a3118f 0x111c22582d30861 0x11dc2e985f49513 0x2a2e2fb85790ae6))) (q (q (w 0x2a362e985cf08ed 0x10a438b82d70891 0x29761e08a5c951f 0x2a462e484b50b3d) (w 0x23ea505c5631415 0x17042fa4a93818a 0x2a5e05d8a84952b 0x70600980170381)) (q (w 0x2a6622c845b0b31 0x1baa54dc8290ef9 0x2a6c3ce4a9d9406 0x1e0a550c38f153f) (w 0x1d5c1c78aa38e5e 0x184c30a8710954b 0x2aa640987c8954f 0x2ab629e8aab8eaa)))) (q (q (q (w 0x20343e2c8290f89 0x2ac63968754955f 0x62559c0f702bd 0x5da461c9151186) (w 0x112255ac3b7028a 0x2ae62148ab78626 0x253448b83a31329 0x2af62e484769577)) (q (w 0x246c48b85511251 0x2b063e287de957f 0x1d5a40fc821103d 0xe8c4da472f8e5e) (w 0x1d723abc91b12a2 0x1e2612187891036 0x6dc561c0bb0405 0x27344768a5c958b))) (q (q (w 0x95a563c413082e 0x31417e4ac98626 0xd1c39287789597 0x234412b47258ec2) (w 0x1ea423148d19316 0x8ec11e83e6959b 0x184c30a8712959f 0x29765678a5d15a3)) (q (w 0x29744e688ed04ad 0x1122476c3bb0782 0x19cc31849cd8852 0x1cac3b24acf8cda) (w 0x12dc2cf472b8486 0x2b4e07d859c8ecb 0x80256ac0b90405 0x2b660d98ad7827a)))))) (q (q (q (q (q (w 0xf9a564c3191591 0x2b6e20984450596 0x10f256ec41707d1 0x2ec4654adf94e6) (w 0x2b8e05c820695c3 0x3141034ae5836e 0x2ba6190844495cf 0xe441eb87910efd)) (q (w 0x2bb60da820095d7 0x1f1c577c8210fa5 0x137a579c58b15e3 0x11f426f4af5890e) (w 0x2be6279858a95ef 0x273257dc65d0d11 0x26dc47e82571592 0x295246bc8d71356))) (q (q (w 0x17d23c0c7811026 0x273606284dd0996 0x10a452ac3270891 0x14c40f1811e9593) (w 0x1e40634afd86f6 0x123257fc4df09b2 0x132c23b4b0188ae 0x2c0e2fa84d908b2)) (q (w 0x23e4582caad03f1 0x3bc57e4b079136 0x2c2633488b295fb 0x9bc1804b0b916a) (w 0x1374246807f161b 0x2252587c0bd09be 0x222a588c3f907ee 0x250a589c93d07ee)))) (q (q (q (w 0x24fa58ac89107ee 0x277a58bc8f10ce2 0x7e258cc88d0816 0x23dc00c4b1b93fe) (w 0x76408f48bf917e 0x26620ecc0f10a62 0xbf258ec8870316 0x2c8605e8b1f8562)) (q (w 0x2c8e2ed842f03dd 0x276213bc23904ed 0x222a592c66f0cd6 0x2c9e49e88b10312) (w 0x241a594c4a50d15 0x2412483c9d90ce2 0x241c595c66d0cd2 0x23e42a8890a920f))) (q (q (w 0x2cbe33889ae965b 0x16bc4cc4b3191fa 0x12aa599c887136e 0x122c26f4b358c6a) (w 0x2ce6316868a966f 0x2cee20182a707b1 0xf2e1e7824d0795 0xf3e12582510799)) (q (w 0x26c259ec305087d 0x204c4004b3f8d16 0x26c25a0c7931003 0x20a43fe4b438d0a) (w 0x2d1614f868a9053 0x15225a3c48909bd 0x9441e44b4989fa 0xa4413a4b4b8496))))) (q (q (q (q (w 0x2d36274883e84eb 0x2d3e22b845909b1 0x1c1c53cca790875 0x2d4e410877e96a3) (w 0x29bc3fe4b558ffe 0x2d5e14f84aa94df 0x1bb25acc3750861 0x13a44c84b5b901a)) (q (w 0x2d7e344899096bb 0x274a5b0c6130ccd 0x264a5b1c6db0dae 0x2d8c4c68b658daa) (w 0x2d9e01f84de96c7 0x2da61b6837507d1 0x1c0c5b5c81f101d 0x29441eb4b6d8dd2))) (q (q (w 0x2dc640c871a96df 0x2dce12180050eb6 0x1baa5bac6a50dd5 0x1a8c45c4b778ab6) (w 0x1ffe41087fe96f3 0x26525bdc3030d11 0x265c4c686a30d9e 0x1ff434a4b7d96c6)) (q (w 0x194c34147fd8e66 0x2e06253805696ff 0x27545c1c6db1329 0x1b3c368898c970b) (w 0x1e7421e4b85970a 0x27741d18958970f 0x2de65bc88ba9713 0x125c5c63b0d15)))) (q (q (q (w 0x137238dc71d0e36 0x1df41c6471d896e 0xc8434547338e66 0x2e3602084de8efb) (w 0x2b4e0da8ad3040d 0x2a125c7c6a30d2d 0xb2c15b4b91836a 0x2e565c683009727)) (q (w 0x2e5e1808b9305fd 0x2e6611c823b0601 0xe8c4384b97972e 0x29441ec4b9b8742) (w 0x2514153890a973b 0x23bc1d188f2973f 0x1cc639887969743 0x2dda3cbc6a30e0d))) (q (q (w 0x31426e4b77874e 0x2e963c7881c9747 0x10fa5d3c0c10409 0xa8c1804ba98746) (w 0xfc438a4bab84b2 0xe8c4504bad8d42 0x246c36989b4975f 0x2ece5ae883c9763)) (q (w 0x2ed64a583a31301 0x180a5dbc4e91079 0x2af2301c6d90dba 0x11f426c4abd8b8a) (w 0x2eee29586c69773 0x10ec5deca9f0719 0x282c0a08548977f 0x1a8438a4bc1802e))))))) (q (q (q (q (q (q (w 0x6f42ce4bc38b4a 0x1c5c1be8710978b 0xb3416982fc978f 0x2f2e14782fc9793) (w 0xc04147803d04f1 0x1ec1804bcd85fa 0xd041eb4bcf972e 0x2f4e292850a97a3)) (q (w 0x137a5eac32b01a5 0x18d43414bd788fe 0x2f6e27489e097b3 0x1c5a5eec3030d15) (w 0x116c2d14bdf8a5e 0x20643e14be188b2 0x22fa5f1c7a90f87 0x6d45f2c0c1018a))) (q (q (w 0x81410080751526 0x28d60608a349527 0x3725f3c62d0dd9 0x105c38a4be9894e) (w 0x2fb612c838e97d7 0x257a32ac6550e11 0x165c1034bef874e 0x2fc624384e08b2f)) (q (w 0x21fa5f9c5bf08ed 0x14a423b4bf58806 0x2b860608ae097ef 0x190a5fcc1b5040d) (w 0x2fee34186890536 0x2ff62af856508ed 0x11da5ffc57708ed 0x2d4c3e94c01893e)))) (q (q (q (w 0x300e5fe85f096a7 0x1baa5f9c5bd17e5 0x301e3518c058aae 0x62604c0c509c1) (w 0x112242ac85f10aa 0x352605c44b06ea 0x29c06c832b00b2 0x145b887a8981b)) (q (w 0xdf436547a988c6 0x91400c46cb8e1a 0x2dc65d283d4848b 0x112422382970799) (w 0x30460538202981f 0x11ac23885810bed 0x305607b82049827 0xb4c2234c178406))) (q (q (w 0x14ac3884c198896 0x307639883d69837 0x307e4c281931105 0x11da300c60f0c01) (w 0x17ba029c24f00a6 0x11c42f14adf95be 0x170438a45e18bc2 0x1c9639282428bc7)) (q (w 0x7d4508ca110bdd 0x168c265859c9843 0x309609481f49847 0x7da613c8210ea5) (w 0xfe410b83d71502 0x162c5a9838c9853 0x1c425a9c4f30682 0x1e041c64c2b85b6))))) (q (q (q (q (w 0x30b6205843a8f03 0x199a54eca9d0875 0x6ec1f4466789a2 0x30c6319868a985f) (w 0x27ec3e9cc270fa5 0x11da613c19d0b1a 0x2ce22b9c5790ae6 0x30ce37685798606)) (q (w 0x2ffa61ac3af087e 0xb5c33345718ae2 0xf9a5ffc68b0d06 0x7d261bc37306fa) (w 0x154c5564c398312 0x214261dcc250252 0x16261ec82b0416 0x30fe06e80d9005e))) (q (q (w 0xc02620c5ab0b19 0x1f45104bcb9796 0x162c53e85ee9887 0x1ca43cd87be988b) (w 0x1372623c0050966 0x69c1014c49896a 0x313605381fc9897 0xe34551caa30f95)) (q (w 0x314619b838c989f 0x7d4629cab10719 0x1f2450685ee98ab 0x283655581f88f93) (w 0x2ab40fa4c578a76 0x112a62cc137155b 0x10ac2234c5b8656 0x317e20a844698bb)))) (q (q (q (w 0x13723d9c7b308c5 0x5b40694c618176 0x319605d820698c7 0x30b23e5c7e70f95) (w 0x1e12633c7e90f4a 0xec26c47858f4e 0x100c1eb4c6989ba 0x1a2c14f844a98d7)) (q (w 0x152c2f84c6d865a 0x31c6196844498df 0x226a639c7850721 0x123263ac833016a) (w 0x7d2246c4d918d2 0x13442f84c77826e 0x1ec43ee880698f3 0x14ea63dc4630d5e))) (q (q (w 0x31fe3f18c7d9552 0x16323d6c7ad08c5 0x1ec42314c81833a 0x320e5d0843a8f63) (w 0x31d610d822f18e9 0x13ec5f1cbe308c5 0x321621e88f289f7 0x86447983311065)) (q (w 0x18b43414c878436 0x1f5e3f387d69913 0xe32645c1bf0b45 0x2fec4f64c8d826e) (w 0x320e64188f2991f 0x10ea633cc670bdd 0x4dc4774c919406 0x32561f884449927)))))) (q (q (q (q (q (w 0x17d464bc5290bed 0x326e20a83e89933 0x1b9a64ec29f0889 0x18cc3414c9f8c5a) (w 0x180611f86009943 0x1b0a139c23904e5 0x116c28446c38c2a 0x1b1e30a86c68a13)) (q (w 0x1812364c6150d91 0x8f41ac4605847e 0x143622d850c86b3 0xada159c23b0565) (w 0x8ec15a42b78476 0x142e22d850a856b 0x9e2287c45b0a1d 0x8f41ad42798472))) (q (q (w 0x292e3088a4a86b7 0xd5a362c6150d89 0x8f41aa4357847a 0x12e622c84b886ab) (w 0x1902332c6130cc9 0x184c33146418c22 0x190e30886428cc7 0x9d25f2c0bb17c9)) (q (w 0x116c5e942758472 0x2eee30a8bba97a7 0x180a5c9c23b1725 0x14bc365423f847e) (w 0xaae11982aa8c07 0x1aba318c6090c61 0x114425946af8c1a 0x1ac630686b08967)))) (q (q (q (w 0xd121a3c235068d 0x182c32d4345846a 0x13de22984f68cb7 0x98a27cc45309f1) (w 0x113c23d42638462 0x17fe11b85fe88f7 0x2c8a365c609159d 0x11fc59a4acf812a)) (q (w 0x23b656388ec9647 0x311a563cb991799 0x4c587445188a2 0x2cd62358b02961f) (w 0x12393c7270009 0x1c7c00247298e52 0x1c8639080048e3f 0x90a002c7230009))) (q (q (w 0x1d7412147238eb6 0x1d763af82428eb7 0x90a3afc7610485 0x1db414642438ec6) (w 0x1d863d58462851b 0x19d2231c7af08c5 0x20843a446758ff2 0x1d0640987408e93)) (q (w 0x1d0a146c8130519 0x1f9c3a647438fce 0x1d163d387448e9b 0x1faa3a7c7a70e9d) (w 0x20643da47639032 0x1d9e40c87668edb 0x1c7a33ac8190ce9 0x206c3ad471f9036))))) (q (q (q (q (w 0x1d8640d87608eb7 0x1d72390c80b0e41 0x202c3d6475d9016 0x163fd80048f4f) (w 0x118a3afc7fb0ebd 0x1f743dc44638ff6 0x1eb63ee87bc8f57 0x1c9a3d7c7dd0f9d)) (q (w 0x1f743d847278fba 0x1cee3cd873a8f63 0x1e323b9c79b0ee5 0x1e6c394478d8f36) (w 0x8e611c80188e53 0x62124c2490031 0x8f400c423b8476 0x91e1238018847b))) (q (q (w 0x623cdc8990031 0x239c00c47b591b6 0x1ef647180188f73 0x623e7c8770031) (w 0x237c00c47dd91d6 0x6641880188fcf 0x95a005c00b04ad 0x5412b40118022)) (q (w 0x95e4668256802b 0x17fe30384550bfd 0x18123f5c45d0c01 0xa5452546058c1e) (w 0x8fe22e823e8ff3 0x95a301c6150c05 0x22943cd425792da 0x1ed64b887b48f37)))) (q (q (q (w 0x1ef23dcc97d0f71 0x22043e747bd92f2 0x1f764c087dc8f9f 0x623f3c9750fcd) (w 0x105c52e40199076 0x202e0038b0e8ff7 0x2cd2409c2151875 0x1e441eb481988e6)) (q (w 0x92c321868a9037 0x2fec410cb6105ae 0x21de0c98c6a9063 0x241444cc66f1205) (w 0x44005823c919b 0x237e2ea85f491b7 0x1a22471c3f70875 0x1ec15a48e789a2))) (q (q (w 0xfa416682b491d7 0x3c07f896d87de 0x29763d2843c9497 0x14ea3bdc7270ef5) (w 0x1232587c6eb155e 0x206c3a94b35896a 0x2e6650086ec9037 0x2fea5e6c18b18ed)) (q (w 0x7dc44d4c3b8cba 0x31ae03c84b8988f 0x2d82651c4df09b2 0x3296341868b05ae) (w 0x1caa653c6d51199 0x2a0c2c644098812 0x100c2d781930e12 0x80c03681e89953)))))))) (q (q (q (q (q (q (q (w 0x109c2244cab8346 0x32be2ab8c34995b 0x7b4077837b0239 0x10f2658c20103d2) (w 0x280c3764cb38606 0xc0c3168cb5887e 0x22fa65bc6890d06 0x32e600880150016)) (q (w 0x11241e083bb064e 0x71265dc901088e 0x26c0fb4cbd8012 0x1f641818a5c997f) (w 0x29762c686530d12 0x241c660c63317fd 0x1d542ab8c7c9987 0x331620b871698fb))) (q (q (w 0x1c0a64ac3991929 0x325c23b4cc78ca6 0x2c3a64bc8f71202 0xf0c65c4b0f8256) (w 0x162a664c901077a 0x192c3814ccb8fa6 0x192e40f85890d26 0x1e40038b0109bd)) (q (w 0x1234667c4b9199b 0x334e337890499a3 0x162a66ac6cf1199 0x335e38388770d22) (w 0x111a66cc9ef0875 0x2f9410148ed91da 0x1496292871499b7 0x1c1a66ec34118a9)))) (q (q (q (w 0x1a8c2d7840b14f6 0x337e210871494f7 0x14ea63ec12918f9 0xe411c4ce18256) (w 0x325e64b85f499c7 0x315a587c3a7161d 0x33962ab81290422 0x203421d8bad0dd5)) (q (w 0x2eb63e687c50f4a 0x339e3ad87f10c61 0x812674c61d0d25 0x1a443754ceb815a) (w 0x1e7461a4ced871a 0x33be3aa87511402 0xcd2678cb670409 0x33ce225844705a6))) (q (q (w 0x33d60dc81b5117d 0x33de19384130891 0x335a67cc6bb0e21 0x162a66bc5af0326) (w 0x1b1a67dc18b0b5e 0xedc2234cfd86fa 0x1c4467e871699ff 0x32e64808cb899fb)) (q (w 0x13e2680c22715bd 0xa2431844f997c6 0x17642ed84768513 0x112c1e08cb897c7) (w 0x12b42c44d03884a 0x1a2416987169a0b 0x306e2948c1a9a0f 0x196a684c22d0875))))) (q (q (q (q (w 0x18b45bf47f58fea 0x11225bfc6e70e06 0x34362158d0b8662 0x884479883310f2) (w 0x1a52687c22d0456 0x12843414d118bfe 0x1bb41b386ae9a27 0x340c65d46af8dce)) (q (w 0x89447988330662 0x340e6878857044e 0xa2637382890dd5 0x16ea3f8c7610fe2) (w 0x422ddc7a70fb6 0xcc422547a78846 0x1136198844c8fb7 0x34563838a610bdd))) (q (q (w 0x29ce21d8a730bdd 0x98a68bc13d117d 0x31fc2f74d198ed6 0x34761fb8d009a37) (w 0xfbc1f5836f06b1 0x34860d683ea9a3f 0x348e2cf80ff0a15 0x14f2692c4a51949)) (q (w 0x331c3414d278252 0x292e0808a4a998f 0x111c0bf8afd0301 0x11ac31a8ca495fb) (w 0x34ae27686969a53 0x2dfe40f8a0116fd 0x5fc0c080ef023d 0x172c2e3847681df)))) (q (q (q (w 0x1d743b782aa9a5b 0x34c632e87109a5f 0x11da699c63908ed 0x11da2b0c56b0ac2) (w 0x112a2b5c57d0aea 0x348c2cc4575878a 0x34d61fc843a9a47 0x10f269bc1ab0b39)) (q (w 0x106c38a4d3987f2 0xd6269ec6bd1a77 0x34fe1f383eb01fa 0x1b226a0c2970d15) (w 0x13c0bf4d4386fa 0x11b42388c969a8b 0x10b42178cb89a8f 0x352e194868c9a93))) (q (q (w 0x16b438a8d4910f1 0x49c0fa4d498b4a 0x134426685989a9b 0x16ac40e8cc69a9f) (w 0x354604780d2998f 0x11126a9c65f0e25 0x12b450d4d558826 0x335e2018cd69aaf)) (q (w 0x16226acc0b50405 0x1f143e885391aae 0x241c31989029aaf 0x35626adc9050cde) (w 0x226c43c8833034e 0x357610a82210456 0x357e26c849f0919 0x311e04d8be5188d)))))) (q (q (q (q (q (w 0x11ea6b0c4b51a45 0x1ca422887bb08c2 0x162c015806901ce 0x118629d85390b12) (w 0x1dd250cc27d1431 0x1382188c3110eb6 0x31d447947758156 0xca43444d6389be)) (q (w 0x359e25b84d89acb 0x3582670c55319c1 0x33e423b4d6988e2 0x3e41f44cf9957a) (w 0x35b6696859e9ad7 0x14ec29c802b08f5 0x118627984609adf 0x1f8a64fcc9f198d))) (q (q (w 0x17bc5bfc7e116fe 0x327e4068c9e998f 0x17ba6b8c47f09b1 0x109465c4a0f941e) (w 0x11b42ef4d738852 0x2dfe3518b7e9aeb 0xc26184830d0e55 0x2332186c41711d9)) (q (w 0x2dac3734d778db6 0x1a8c33d867d0e06 0x2dae348838c8cf7 0x1e1409583a719c2) (w 0x35e63ef87c50fd2 0x345a6bdc13703f1 0x8141018a350346 0x86c63a88791136)))) (q (q (q (w 0x358a63ac8f3044e 0xfc43418cbb0c46 0x345e38187070ca6 0x18b46528bff1ad1) (w 0x345c4118a010dce 0x1a8c4808d5d10ae 0x327a68bc909121a 0x345c47d84f31aae)) (q (w 0x2dfc2f7866f1206 0x241c482890d0d46 0x32ea5bfc90911f2 0x327e345832d1ae6) (w 0x2ddc3168ba110ae 0x1f8c50086e70dd6 0x19bc48186dd11de 0x124c3764d17920a))) (q (q (w 0x1a6438d8385159a 0x4c432684af0962 0x14e429d85890056 0x35cc38a413189e6) (w 0x23dc31a8637157a 0x1b745d08c9f1202 0x10fc64f88f2870b 0x1a62257c68b0606)) (q (w 0x18b425748f38c9e 0x19bc48183850dda 0x31b46b94385920a 0xe645d08447095f) (w 0x69c09e8cda9743 0x340c44d88791526 0x1a0c345865f190e 0x23ec5d086ed0c5a))))) (q (q (q (q (w 0x215c09888fb070a 0x345c35086a51af2 0x19bc48186dd11de 0x1f143e888291402) (w 0x1fa43ef87e30f4a 0x241445e88f511fe 0x12bc65d4131920e 0x17bc687885718ea)) (q (w 0x24244838b7f0262 0x35dc59688f91216 0x137a098c8fd19aa 0x28cc0fc43858136) (w 0x132c5fb44af8a7a 0x2a4e2668682917b 0x2dfe23b86391949 0x121c50e8c6b09bd))) (q (q (w 0x11ac238857e9743 0x138403e820298d7 0x2086266882098db 0xc9c34482db0891) (w 0x321e621820298eb 0x2fea549ca931949 0xd4c1f748219042 0x4c66538130993f)) (q (w 0x320e1f884171905 0x1f7c3e287d108c1 0x1de41a244618bde 0x1de63d88806868b) (w 0x2c1c04d8c491949 0x1f1425748078a6e 0x12be40b880d0eb2 0x1b9c3168493100d)))) (q (q (q (w 0x23d447f84af0fe2 0x15a257c67703e6 0x122c2704807819e 0x31266bb88f8960f) (w 0x203437384970fe1 0x32ee281859c8fe3 0x1a8c36e8c93095d 0x16c430b86cf1216)) (q (w 0x4c42d588fb0b6a 0x241c4868c4911fa 0x12be48288991212 0x12bc59686cf1131) (w 0x23f44828c490a6e 0xfe41a08bbe895f 0x11dc5f28af69927 0x240447b84fd0a0a))) (q (q (w 0x69c2cf84b50b3a 0x16e443c84af1136 0x24342d588fb0b4a 0x80257bc8fd0262) (w 0x1fc43e2853b0246 0x185c367890b0d46 0x241c33b88f511fe 0x16742768af711f2)) (q (w 0x226c47d85a5034e 0x16e443c8909095e 0x4c42d585b10b6a 0x240c2f588fd121a) (w 0x12be47e813119a6 0x12ba481c5071a6d 0x3212257c8cd0daa 0x200a57bc3f10856))))))) (q (q (q (q (q (q (w 0x197467e4c858f96 0x18dc5ee4cd388e2 0x1a8438a8d4915ee 0x1f343e287a50fe2) (w 0x334c65184790a72 0x21e42d288f511fe 0x1b3c48586770b5a 0x16a42d38617120e)) (q (w 0x242447d84f30262 0x226447e84af1892 0x4c447e85eb120a 0x7dc0da889a95ef) (w 0x311e04d8183188e 0xfc464183d711e1 0x1fc435086910e2a 0x1e443ce86690986))) (q (q (w 0x23d447f87530ea2 0x23e427789050c2e 0x16740c189090db6 0x2bdc09885a509da) (w 0x1b3c48586dd095e 0x226c59b8cf49893 0x23bc6248c77188e 0x60c36d88f90dba)) (q (w 0x4c42d284ed0b3a 0x80444d4c4995ee 0x311c29d8123026e 0x9ca66ac7510f8a) (w 0x18ac3458273851e 0x30428184770c6a 0x16746bd889b17ca 0x26c48088f7188e)))) (q (q (q (w 0x23bc26c84b509be 0xd0447983d4851f 0x23bc1f88c8311e2 0x1a843f7828891e7) (w 0x124423d87150eda 0x14ec29c88f30272 0x1d543c887ff1552 0x1e74406828f0ea6)) (q (w 0x23bc483867719aa 0x137c36786dd1216 0x12bc57b81310b4a 0x181436d88f90c2e) (w 0x3124484890511ee 0x1c5436e88f2851f 0x11dc28887f10d42 0x130c367890b19a6))) (q (q (w 0x1cc43ff89070cd2 0x1f343e387c50f4a 0xa3c23c847f0a72 0x169447a88ff1202) (w 0x23e430b84af0262 0x242448288f70db6 0x1b3c596428f9892 0x233447e86db051e)) (q (w 0x12be2388664851f 0xdae21d836b0dd1 0xa3e46686d5051d 0x1c12288c48109bd) (w 0x17b414746458c8a 0x14ea098c8fd0262 0x13cc29c428f89e6 0x1fc624f8ca28bdb))))) (q (q (q (q (w 0x237c2fa8c970b86 0x2a72479c1310bee 0x29141f448ff8d46 0x2bde6ad86829217) (w 0x2422596c46b0fe1 0x5341004c47994e 0x320e21181e69893 0x33562c48af10a7d)) (q (w 0x4c42b38487191d 0x330c6094c8f9202 0x23c444d8be515b2 0x1cc45778cd719f6) (w 0x17b440e87cd0f8e 0x23e424684f31aae 0x134423c84dd191e 0x179423588190996))) (q (q (w 0x351c2fb85f50a96 0x16bc47b89010262 0x23cc43c890d11f6 0x23ce1818a7a91e3) (w 0x2ff425a8a1d1199 0x233647b89010262 0x358247dcd25192d 0x241c47d890d8b7e)) (q (w 0x1a3c0988d47119a 0x34a444c48cd91e2 0x16fc64b8907120a 0x4c447888cd0be2) (w 0x16fc69148cd988e 0x15c432e8af691e3 0x4c446688f71202 0x325c5468cd291f7)))) (q (q (q (w 0x4c446688f71202 0x23ee4838b2d11f6 0x2414651847f1131 0x23ec2f88a8d0ba6) (w 0x4c446688f71202 0x4c44668a95194e 0x17d42bb8a8c8263 0x49c3c048998bee)) (q (w 0x23de35b8714919b 0x23ee23b84d10d05 0x17c2480c12b16a5 0x1be434149058b82) (w 0x2bde193868a94f7 0x8125a9c5b91a29 0x133c04b4c47816a 0x325e0c9858a991f))) (q (q (w 0xfaa653c4e91235 0x6844614cc38562 0x336e274892499af 0x2b7a633c5b918cd) (w 0x24a267ac40b0b72 0x1ec11d4d03875e 0x345e205892a9a1f 0xbf2691c4030e11)) (q (w 0x68c66b4d378546 0x351e05e84dc99af 0x35260ca81990e51 0x10ec1b3c3670e0d) (w 0x2e7469c4d57880e 0x66c3934d5b87f2 0x174423b4197832e 0x16b468e45d18baa)))))) (q (q (q (q (q (w 0xfcc1d4843a9abb 0xfac1b783ee8753 0x5400888c29ac3 0x345c43d4d63923e) (w 0x1a4a68bc5d50ba6 0x19a44914d738d46 0xbd41394d77924a 0x249434582738072)) (q (w 0x248c30286690c56 0x1b5426f8d79922a 0x35f624f84a51242 0x35f46bfc66f1245) (w 0x248436a8d789afb 0x35e626f89230cde 0x2804376839902ed 0x60c07b81f70eaa))) (q (q (w 0x14b42908ca30b3a 0x15fc2c18c6b0a52 0x152c48d82190db6 0x230c536889d0136) (w 0x18b441a84d900f2 0x18dc02b86331252 0x249433789211af2 0x30c05b8d7d0cd2)) (q (w 0x248c33888ef09be 0x29b664c8b028b07 0x29b26bcc32105f1 0x160e2c18d7d123e) (w 0x331a536c4cd09b5 0x3112663c6a30b56 0x2c6b14d818b5a 0x9ce13984de9b07)))) (q (q (q (w 0x11826c2c62505f1 0x15cc48d4d878b56 0x2bc17f4d8990b2 0x363633688ee9b17) (w 0x81a6c7c31705f9 0x13826c8c1b5027a 0x14842844d93817a 0x2f2c13c83009b2b)) (q (w 0x366631483009b2f 0x19bc490807f0b06 0x366e05e8d471246 0x248a6cec5f51235) (w 0x366c4778d9f8ce2 0x245c69388589b37 0x247c48a8bfd0ae6 0x349e2c184790a96))) (q (q (w 0x17d2478c8f108ed 0x247c48a84770a52 0x141c2cc4da19afa 0x11c425a85bf11e2) (w 0x35f448f89151b42 0x248424588c3090e 0x366c2c189230cde 0x3686324870491e3)) (q (w 0xbea6d1c6231949 0x5da6d2c6270d02 0xc8c6b1805706ea 0xadc6d2868b063a) (w 0x368c60d87150cbe 0x2acc44e881310b2 0x11e42ce8183036a 0x19a4492867111de))))) (q (q (q (q (w 0x122c4618487122e 0x366c491866f1242 0x160c26b88f11236 0x11dc290852b0a5a) (w 0x245448f8d7d096a 0x12d423b8521178a 0x230c6be891f122a 0x248c33789210916)) (q (w 0x166260dcd9b0b06 0x306c2ccc59f01fe 0x19bc490848b1186 0x306e6cd85831246) (w 0x14a455e8cc10afd 0x247c48a88f11836 0x121c33489251afa 0x160c491866f1242))) (q (q (w 0x1d4468b8b8691e3 0x62c10581f71222 0x26c41a83030642 0x13744fe868910f6) (w 0x2274650857f0baa 0x11dc26884cb1746 0x35f448f89150a52 0x19a4492867111de)) (q (w 0x248c3378921090e 0x2e1e47889190b06 0x248424385f518d5 0x2e1c2c189230cde) (w 0x1e944068cae9837 0x15cc3e687c510b2 0x249448f89151a4e 0x248424389170cd2)))) (q (q (q (w 0x2e8c44e85830cde 0x23bc4788d9b0972 0x1a2a657c9230ce2 0x10f41818cc18c46) (w 0x19bc4908669124a 0x249a68bc5831246 0x1e743e285ed0daa 0x245c23c854b1a2e)) (q (w 0x248c3378921090e 0x345e47889190b06 0x2492693c3211981 0x19bc49086691982) (w 0x2d82660c5831246 0x2e1c66083170e2a 0x247c6be84770a56 0x23bc3348925122a))) (q (q (w 0x249a660c9230ce2 0x358c1c08cc7069e 0x18dc18b83991256 0x1a0c3448cb70e32) (w 0x345c48d83f11982 0x122c461854b195e 0x14b45c388f11232 0x247c6be84770a56)) (q (w 0x24846938911122a 0x23bc33489250cde 0x160c6cd89230ce2 0x84c10d8d88869f) (w 0x22746938911069e 0x245460d84b91746 0x23bc6cd8583123e 0x248433489250ce2))))))))) (q (q (q (q (q (q (q (q (w 0x24a447889230cde 0x19bc3678920869f 0x2c121a7c923069e 0x694101452d8252) (w 0x14a4290859c8b07 0x23c606284de91df 0x1806300869f0dc1 0x29f62f78a7d0b11)) (q (w 0x2c162c78af10a71 0x2e1e0db81b31185 0x360a357c7790d5d 0xf042254779923e) (w 0x111a657c32b1837 0x331e2118cc18776 0x17da656c3251959 0x132c6004d17869e))) (q (q (w 0x15ca600c4dd09be 0x6a40f54d2791be 0x2afa6bec4211ac7 0xbfa6c1c6cf0db6) (w 0x108c3bc4d89816e 0x4546b14d9b884e 0x123436886429ac7 0x9e26d1c6230942)) (q (w 0x3c40f84da58c52 0x12a461f4da783da 0x56a6d4c0dd0542 0x9e22a3c03f0a8e) (w 0x9a417c4dab852a 0xfac07e83e69b5b 0x36c616986889b5f 0x7a40f582d9012d)))) (q (q (q (w 0xeec1e087789b67 0x36de0c581f69b6b 0x2a446dcc47f08ed 0x36f611288749b77) (w 0x100c59d8ba50ca9 0x2cee55e859c8cab 0x1a526dfc40b10e9 0xdc11e4dc18682)) (q (w 0xc5c3444dc381f2 0x2fe60a78bf89b8b 0x10fa5cecb9d0879 0x54c5424aa19542) (w 0x372607c823c9b8f 0x365c13c824b056d 0x372e6cb807b172e 0x2bb26e6cc430389))) (q (q (w 0x28043744aed829e 0x37461588d1e9b9f 0x374e11d82390601 0x375622b84591811) (w 0x365a6ebc0c5168d 0x137c26e848700fe 0x2a861d08aa09bb3 0x218a636c0bb18d9)) (q (w 0x88c21e4ddb845a 0x6e45c84ddd87ee 0x33c60608cf09723 0x21526efc14f0401) (w 0x80a6f0c861029e 0x13442ef4de38372 0x19526f2c7150e26 0xd0434b46558b72))))) (q (q (q (q (w 0x37a61a0838a9bcf 0x37ae22a860716e5 0x270a6aac3271aa9 0x1c346a14ded8d06) (w 0x2a5e2748a969a87 0x167a6f7c3051a71 0x322e645850b0a46 0x37c6003800f02b5)) (q (w 0x2a126f9c5230a15 0x128426f4df58286 0x149459d4df7994a 0x14965f0846d0b8a) (w 0x2a326fcc0c1166d 0x132c25c4dfb88fe 0x37fe2508b009bfb 0x80a700c49f1601))) (q (q (w 0x41c0e74e038346 0x18e43414107831a 0x381e09b853a9c0b 0x254445082191071) (w 0x22d40c4888e9c13 0x16e42f74e0b9282 0x3745208e089c1b 0x384609b87809c1f)) (q (w 0x384e425831f12b9 0x271c008800b0f71 0xc64189800a9c2b 0xbe416682b69c2f) (w 0x4400588c69c33 0x6ec1f748c79276 0x50c05f82049c37 0x387e0da8ad69c3b)))) (q (q (q (w 0x2c11d823905f1 0x3112710c2570022 0x1d46714e238aa2 0x3112671c2fd05f2) (w 0x544634e2589e6 0x389e6d78ce2918f 0xfaa710c0151c41 0x38a61568e279c4e)) (q (w 0x38ae45288af1c42 0x38b62c985230a19 0x22bc00580110f35 0x232a717c8af002a) (w 0x25540058011002a 0x38ce05f88ca9c63 0x38ca71ac2d10d11 0x283c3754e338172))) (q (q (w 0x6cc0db88ca941f 0x38e608085a29c6f 0xbe271dc37507cd 0x388a71ec2970522) (w 0x107c69f4e2389e6 0x390629185089c7f 0x5e25efcbdf0d8d 0x197c6e24e43809a)) (q (w 0xab45e483ea9c8b 0x38ee1b68e3a9c8f 0x2252362cbdf0d89 0x2a125efc5ab0b5a) (w 0x392649b81b70366 0x21e643c822110ad 0x392e49b85ad10f9 0x377a726c1a11bbd)))))) (q (q (q (q (q (w 0x2e400c4ddf8366 0x81a727c0bf0166 0x2fe2728c153017e 0x2f84728823b018a) (w 0x27625fcc2b10376 0x1a8c5074e5189d2 0x39560dd83ea9ca7 0x2f7c44285b91351)) (q (w 0x80c03b83ea97bf 0x370c1f44e57836e 0x1acc3894dc38406 0x1f263e4828e9cb3) (w 0x370a3f7c7670fdd 0x10442234dc39cae 0x1c4c26886649caf 0x106c1f34e5b8e2a))) (q (q (w 0x397e02780da9cbb 0xa640bb4e61816e 0x10441a583e49cc7 0xbcc1898319002a) (w 0x7ac26980969ccb 0x1b543004e6783ce 0x11ac23685e48c03 0x2cce5ef8b328bcb)) (q (w 0x112a2f2c5e50be9 0x164c7204bdf8786 0xbfa2c9c69f0dae 0x99c6c54e6984e2) (w 0xab4158823b1c5e 0x2a411c4e6b914a 0x39ac17e82f9015e 0xf417f4e6b914a)))) (q (q (q (w 0xc5c7174e6d806e 0x9bc4584e6f863a 0x39c6338866f0262 0x39ce05580b10f35) (w 0x39d617f8077056d 0xa5c148824b1c7a 0x39e620b84449cef 0x1c4a73dc6330d09)) (q (w 0x22c273ec6bd0836 0x39fe45986cf0cde 0x3502475c8eb16d1 0x19bc4594d418c76) (w 0xc743454e819162 0x3a160d8859c9d07 0x2c3a743c42d0e29 0x10bc38c4b0f8aae))) (q (q (w 0x13cc66a4e8997c6 0x3a3616d86889d17 0x3a3e2a8855710c9 0x3a3c43885531369) (w 0x261c2ad88609d23 0x6d40dc82389d27 0x3a4474989949d2b 0x3a5e36f8a6a9d23)) (q (w 0x21aa537ca6f0e09 0x26ca74cc9af0aa6 0x111274dc86f0aa6 0xbe274ec3130852) (w 0x108c7174e9f80ee 0x2f46ec4ea1884e 0x3a7e74f82fe9bb3 0x38ba751c5730bed))))) (q (q (q (q (w 0x38ba752c32d064e 0x1c62753c3c3077a 0x1a62754c68905a6 0x3aae279828f190a) (w 0x3ab614d829505fd 0x13726fbc46b1bed 0x3ac62358eaf8972 0x211a6a6c2091a99)) (q (w 0xbdc1f74eb39ca2 0x3ad60a68351040e 0x8e275bc0b9163d 0xac46e44eb99baa) (w 0x1efa75dc3e907d6 0xf1462f47738ee6 0x3af625180568f7f 0x2904417822f1155))) (q (q (w 0xc9419587789483 0x3b062e185f49d7f 0x602761c5d51d45 0x1b0423b4ec58232) (w 0x15ac1df8ec49d8f 0x4f40a188c29d93 0x129425481809d97 0x11743024ecd8c86)) (q (w 0x8fe307823e8c0b 0x38b2307c52f1a85 0x1cc6474d4381fe 0x199e3098666991f) (w 0x38221dbc3b71b69 0x1046d24a419482 0x360e36e8d829b4b 0x22f26dace8f1d25)))) (q (q (q (w 0x2d473948bd88b2 0x38b60a28eca9c13 0x236a6b1c4191ac5 0x50c67548db802a) (w 0x8de11b8dea9ce7 0x20626d1c4571b45 0x114c27c481988e2 0x37ae0038dd889f3)) (q (w 0x3002707c1f31c1d 0x115c6dd4c018a52 0x149623a85249b77 0x3a2267ac22719e9) (w 0x9547644e8984a6 0x30360038c0c9d1f 0x57259ac46b1669 0x236a0acc1590012))) (q (q (w 0x3c6e8415d84ae 0x3746168866491b7 0x29639087350149 0x1cd603e85950971) (w 0x2d42463c93b118d 0xf4102493b8816 0x4540d08e669d27 0x1672733c00f0846)) (q (w 0x64c7124ec98b4a 0x1c65e4e258b5a 0x1043138daa997b 0xb6c7108cb89d97) (w 0x32e634586890c22 0xbe474f82d1056d 0x3b462358b609d9f 0x3b4e30886130d09))))))) (q (q (q (q (q (q (w 0x190a76acecf0d11 0x3ac45804ed19da2 0x137276cc8f11daf 0x88443f4edb80fe) (w 0x3b7e03d8ce29dbb 0x362770c8bd0be9 0x802771c2fd059e 0x11043894ee5828a)) (q (w 0x3ba606085109dcf 0x3bae0a681511ba5 0x1e6a776c0b30409 0x2d9a777c0c3017a) (w 0x100c3cb4ef18186 0x3bd600a8dd29de7 0xc6412b8e170022 0x543ee4ef78626))) (q (q (w 0x3be64e5800b0022 0x3bee4cc828f130d 0x1a8c4cb4efd9366 0x197c3444eff9326) (w 0x33ec54187069e03 0x3c0e26a80989507 0x3c1617f87f909bd 0xc8417084111971)) (q (w 0x104c2088e209973 0x3c2632f87169e0f 0x354a785c63d0d15 0x2ff26a9c65f0d8a) (w 0x10341214f0d8baa 0x3c3e1a4815c881b 0x2782788c0150471 0x1e62789c9e50d46)))) (q (q (q (w 0xc64222475f8ebe 0x70a78ac3c30f33 0x3c5e6d783eb00fa 0x357e6af845709b1) (w 0xfa278cc2f309b9 0x2c1a71cc1bd1c72 0x30c5ca4b078186 0x61c0c287289e37)) (q (w 0x3c7e0d8859e9e3b 0x1a6034808303a1 0xf92041c32305f9 0x1c4a790c4190692) (w 0x155c1474f238d8a 0x3c8c25786c69e4b 0x321434b44af9cb6 0x3c860d68f20990b))) (q (q (w 0x1e5a768ced10d15 0x1a2a530c5ef14c2 0x3ca61968f278c6e 0x3a02795c3191b59) (w 0x2c2c196868b0c6e 0x18de20984111c5e 0x2bf2796c1bd19c5 0x2bf622585f30532)) (q (w 0x2c345cb807f1745 0xe32797c26f018a 0x29bc34a4f318682 0x3cce20d83e894df) (w 0x378629b81531bc1 0x2152782c0c51e09 0x2c4338011002a 0x30ac38a4f3590ce))))) (q (q (q (q (w 0x4400587e69857 0x36ba79bc9bf002a 0x2c11d4f39855a 0x19c43f34f3b802a) (w 0x273a45fc8bf1e7b 0x4c479fc6730ce2 0x3d0e0c488849e83 0x3d1649f866f1279)) (q (w 0x10a43da866f1e6d 0x184c3414f47884a 0x10940058f498c22 0x427a5c4470852) (w 0x1b3c7a38f4d9e92 0x3d2c2238429084a 0x3d1c7a480149e8f 0x3d1e22384250852))) (q (q (w 0x3d1e7a3832d1715 0x3d0a7a5c8010ea9 0x19c46644f43833a 0x95c11c823b1af2) (w 0x4400a800b1e6e 0xf0c1de86130cbe 0x3b9c34242399e8e 0x3d1c37b86f30472)) (q (w 0x25d433787b48473 0x3400986f3802e 0x35e620b83e69993 0x3882773c6730f69) (w 0xa8c17c4f479da6 0x49c4304f4f84b2 0x2c5424f51826e 0x627a9c011002a)))) (q (q (q (w 0x20aa7aac7cf044a 0x25a7abc2250442 0x3d660f881eb00de 0x1c01c82b705f9) (w 0x64c0ce88749eb7 0x3d7e0c5887c9ebb 0x9d47b0cf5b04f1 0x4a448b42758522)) (q (w 0x21027b1cf5110b2 0x627b2c211042a 0x26ac7a94f678022 0x5400587b49ea7) (w 0x38527b4c9bb0022 0x19c44ed4e15802a 0x3db633889dc9ed7 0x35327b7c137071d))) (q (q (w 0xdc1004f718312 0xe84109843a9ee7 0xf5c03382aa9eeb 0x52c11d4f7787aa) (w 0x19a44d84f798282 0xe3a7bec9af1ef7 0x1e4439683d905d6 0x17727bfc7530eaa)) (q (w 0x3e060f581e70122 0x379a7c1c6731359 0x173438a4de789e6 0x3e164cb89851106) (w 0x220c2ea89650ae5 0x11227c3c5691316 0x16bc5414f89863e 0x2cc0414a838816)))))) (q (q (q (q (q (w 0x3e2e19284488107 0x337648b8f6319b9 0x3e364c786691321 0x99c17f4f8f8cbe) (w 0x3e4e2d887b09f23 0x1022684c3af1a11 0x68c5354409880e 0x370c1004f958406)) (q (w 0x16d42d887b29b87 0x3e4e2da8f929f2f 0x98a7ccc34b07d1 0x37a40148f770482) (w 0x1e3c54d8f310682 0x3dde01482628483 0x3e6e1d2839d0e55 0x29aa7cec1a51ab1))) (q (q (w 0x21c0f34f9f8352 0x2b5e0d08ad69f43 0x37027d1c2a307b5 0x2cda6e0c9931dfe) (w 0x2cc1014fa58162 0x3ea63b382629f4f 0x2c7a7d5c0290e46 0x2f417e40a98152)) (q (w 0x3eb60618b96963f 0x30427d7c0bd14d5 0xc2c2754fb18346 0x3ece6a481f689d7) (w 0x1a2a7dac1990e35 0x1d743fa4fb79d9a 0x3ee6337898c8feb 0x3eee18e831711a1)))) (q (q (q (w 0x37a27decdab0d15 0x1dc41204fbf8f0a 0x90603387270ed6 0x1dc6337868f16c5) (w 0x17da7e0c6cf1575 0x3f164418fc39a4e 0x17c23b8c771131d 0x261a7e3c54b0b4a)) (q (w 0x262c10d820d1f8a 0x3f26109886112ca 0xf5c091818315cd 0xd0454d878f1e62) (w 0x39c01482409f97 0x3cc46f483d707aa 0x10ec3ce8a9b0f1e 0x1fbc31840e78682))) (q (q (w 0x126c014824184c6 0x1bac7988de904fa 0x203c3bf84390dd2 0x193c6e040298f3e) (w 0xa43c887ff07aa 0x2e145be83410746 0x19bc4c686d516c6 0xb8448b898f0cd2)) (q (w 0xa64a683f90dfe 0x7f221cc07b14d5 0x24ca0fec13d0342 0x39b421c40298052) (w 0x263a21cc0f705fa 0x17d44c347ef9f72 0x10ec7e5879c96fb 0x2d8c337898e9b83))))) (q (q (q (q (w 0x2f2c6d284de9f97 0x3f3e18f8bb29f9b 0x7dc1ec809b1a6d 0x3f4604d82fe9a6f) (w 0x3e327e9c669131d 0x11c44864fd58642 0x1c143278b70921b 0x26543298eff14de)) (q (w 0x26444c68c310d12 0x3f544c786690cde 0x245c4c983410dfe 0xc842244a6f9266) (w 0xfc44c786691322 0xa6014877114de 0x3622537ca8103f5 0x48c5754b718522))) (q (q (w 0x18d43454aeb84b2 0xe845de8f749faf 0x2ef648b88611ec6 0x1c6a7ecc2591491) (w 0x12543d44fdb8266 0x17428f80e10046 0x7d42f78707098e 0x20740e881cf03ee)) (q (w 0x1e3c3a6872f0fca 0x6242dc83d70f2a 0xc747c640e18806 0x10b421788d0892b) (w 0x1d443c78d36898f 0x3f767808f8c9a6f 0x3b3c33782691319 0x3f863448fdf931e)))) (q (q (q (w 0x3f964688fe39f1a 0x265c263831d16b9 0x3f9e16a81e696bb 0x17ca7f4c4a90d15) (w 0x1c3c3444feb8ae6 0x5dc0198b809fdb 0x3fbe1ba837b02f6 0x20f27f8c0391b55)) (q (w 0x265c263831b16ba 0x2ddc4ca4b5d930e 0x2d7438a86a10d66 0x27ec4c285cd16bb) (w 0x1e743d087511402 0xe844cb8987087e 0x12542634ff38606 0x3fd663786ea892b))) (q (q (w 0x265421f87a11402 0x125438a86a10d66 0xe844cb8ff30bae 0x353224ac303122e) (w 0x62421b879d0ea2 0xc0c24a888307ee 0x10de48b83a1114e 0x11da24ac2690fdd)) (q (w 0x14406d4ff39e16 0x23dc4684ff7907a 0x42427c4ff9898e 0x73c0838c970982) (w 0x41e3a48aef03a2 0x19ac0738fc11319 0x253446789630cd2 0x1a52073c993122e)))))))) (q (q (q (q (q (q (q (w 0x1a844c781098c9e 0x264418e84c70e2a 0x1e3c41483d501ce 0x2534170843d0f3a) (w 0xc0c48b89930682 0x13e628b86b08983 0x1ac61f88715132d 0x3cc430d82811f55)) (q (w 0x265455d86e91492 0x264c1a088cf1312 0x25341f983f5122e 0x1b8c30f8b849f57) (w 0xf6c03181f69f83 0x4b409982370332 0x3f046f48391073e 0x1ac435086951f56))) (q (q (w 0x2a6c3c788291402 0xd043ce87a10ea2 0xfcc1fa89171326 0xc6c5d94237929a) (w 0x3e32358c987063a 0x1ac44684bb3862e 0x2aec38a86bd1766 0x265c1708237087e)) (q (w 0x8de4a683f10606 0x265c4b2898b1516 0x13064cb84c1114e 0x3e1478086bd11a1) (w 0x37a426389911576 0xbe412c849501ce 0x34dc1ea819d0546 0x265c1708a9b0f1e)))) (q (q (q (w 0x72448b89930682 0x1c447ef84c681cf 0x3f8446844c78e2a 0x19fc4c886bd1e02) (w 0x10ec21e8abb098e 0x265c49980e70f3a 0x2632073c94d0052 0x1b0433784771fae)) (q (w 0x3f7c32e88d1131e 0x3e34263c9651316 0x1ac601489971f1e 0x1ac44c7866916bd) (w 0xfc401489970e2a 0x18ec37e40e781ce 0x130407343c7878e 0x1dc445380291266))) (q (q (w 0x1306659894c81cf 0xbfc24a86cf1ec1 0xbf40148997149e 0xb3416887168d63) (w 0xbf435886bd11a2 0xa44cb82ff092a 0x10ec0fb8abb0136 0x1cbc3c7879d0982)) (q (w 0x264c1a083d70f2a 0x220c1fb8189122e 0x229c0738933129a 0x3d3c1ea40e78ee2) (w 0x3f747f18ff88983 0x24cc1a08fca8d63 0x2ef445346c1922e 0x16743508d2a96bf))))) (q (q (q (q (w 0x6743ff89850bc6 0x3cc466e877f0306 0x265c21b8993046e 0x21841d088a71ec6) (w 0x25345af83f1122e 0x220c3588996846f 0x8dc4a68b5f07ee 0x24cc01486c101ce)) (q (w 0x13342638664886f 0x3e3c66e81830b42 0x1e0c39789fb130a 0x1a5c2768029132e) (w 0x3cc43bf87ff0d42 0x1c5c49989171ec6 0x8dc21b89930e2a 0x21841d08b5f07e2))) (q (q (w 0x265c48b893301ce 0x1b04453894d0052 0x144c25d87a881cf 0x4b40998065046f) (w 0x28f4640858b0bde 0x1cbc3eb87e513f6 0x261c0ce83d70f2a 0x2f8c2eb8985091e)) (q (w 0x262c4c489630b9a 0x16944538965119e 0x131e0c48b6e886f 0x4b4099805d0e35) (w 0x1c8c0c48c3903ee 0x1d3439781d1058a 0xe7c1cd83d70f2a 0x26244b1843d0876)))) (q (q (q (w 0x16944a68917119e 0x18e4345405d8312 0x220c263805c858b 0x1764538917086e) (w 0x4b40998063046d 0xf6c640858b0bde 0x1f443f281f503ee 0x1e743d187510f1e)) (q (w 0x29fc6404237833a 0x1c6c031806507b6 0x7d40fb812d0266 0x13c42ae4437833a) (w 0x2bbc3ef858b0bde 0x264c21b87530ea2 0x1c8c12187af0d9a 0x258c55d83a3073e))) (q (q (w 0x58448b88cf1312 0x131e4a6819d091e 0x26c391830b1fed 0x26244b181f7086e) (w 0x10de181819d119e 0x90c18487c109d5 0x12ec3d887b30ec2 0x32042c585ef0a26)) (q (w 0x1d4c3a88aef0fbe 0x8dc263843f086e 0x26142478987033a 0x220c2e68be30bae) (w 0x1741fa83f707e6 0x233c4c5898912c6 0x229c4a6891712ca 0x144c50c405d8b4a)))))) (q (q (q (q (q (w 0x162c1c485ef07ea 0x3dd41d4843f0976 0x8dc577872d0fbe 0x309c3a987550ea2) (w 0x123c4c3819d13f6 0x17345f185d7130a 0x233c4c5898912c6 0x8de1d085a512ca)) (q (w 0xfdc0c4881b1ee1 0x21847b182371106 0x24cc36080e700ba 0x25340148997122e) (w 0x25344538fc9114e 0x265c5ae898680bb 0x39e3d08a010bea 0x3e5211bc18314d1))) (q (q (w 0x2df2184c1fd1c3a 0xc221c4c861045a 0xea602e8309818a 0xe8418180e7087d) (w 0x60c7d140e790c2 0x9640628ae70602 0xd047988de90246 0x2a6c3c780e71326)) (q (w 0xe84181843f0f3a 0x10e410140e790c2 0x39c21bc0c5040a 0x25341d489330052) (w 0xe22073c91700ba 0x1744a680e70612 0x2aec6e08b6481cf 0x245c337898d0d9e)))) (q (q (q (w 0xfdc02e898f129a 0x253449980e71106 0xe241138b7c8713 0x39e0738883129a) (w 0x7121c4c4c11bd1 0x80c07b8a5f1be2 0x262c54685c11dda 0x39c014899712ca)) (q (w 0x3ee21d4c05d0166 0x3a4421cc98f0d9e 0x10fc3d187e50bde 0x261c11685a50606) (w 0x130618488610bae 0x19bc3f48fbf16c5 0x9d437e44c78bde 0x131c74886390d9e))) (q (q (w 0x197c4c78ecf04b2 0x169459486890e16 0x8b44c5896517c6 0xe8426085d7130e) (w 0x39c48b830910c2 0xa44cb894d00ba 0x2e5a13acf8d1266 0x3146d2830100fe)) (q (w 0x31447884dd00ba 0x3732184c05d063a 0x81410180f70b2a 0x13a441e80b309ba) (w 0x1744c383091322 0xa32184c27501ce 0x1c84022825d0c5e 0x19bc15540458eba))))) (q (q (q (q (w 0x265455d80450ede 0xafc36a86cd131a 0x264c19c833f00be 0x2f441ec83d703a2) (w 0x1e7c3d0878f0e92 0x20f41118ddd0f3a 0xc242e083a9183e 0x233c4c489630606)) (q (w 0xa44cb82e1122e 0x220c1fb80e70b4a 0x1164a6893304ea 0x116022843700b9) (w 0x2f4202ecf5b1f79 0x11202fc79d0f1e 0xde438a40e79faa 0x2eda0e8c425088a))) (q (q (w 0x9764c384951b12 0x39c0e884291fc9 0x9d60148997008a 0x23443348f011321) (w 0x9d4222898f1cee 0x114014899703a2 0x39d417c41d181ce 0x1a2412e899084eb)) (q (w 0x1094214870f11a2 0x7440738029132e 0x39c0228449008a 0x309c66e810684bb) (w 0x35347b182090ea6 0x169448b8989114e 0x21841d3843710c2 0x109421488d11836)))) (q (q (q (w 0x2654022891707e2 0x2a34247888301ce 0x307c4c2898b12ca 0x9742eb89330b82) (w 0x11240e88029132e 0x2342073c04501ce 0x41e212842917be 0x3f3a12ec79117a1)) (q (w 0x18fc37e428d8472 0x10a438688d10786 0x25945468577084a 0xc6446842bf9316) (w 0x41e2128429020e 0x261c083828d0891 0xc4c1de88d0820f 0xafc78a8449088e))) (q (q (w 0x11407381d1020e 0x263a014c029132e 0xa4022c8f90ce2 0x2ca426884768053) (w 0x36a434640e78d12 0xe2a083c4d109a6 0x3ed20e8c3a504b6 0x4b47ed425b832a)) (q (w 0xafe1de8446851b 0x17da184c5ab0e0d 0x17d42df833f8ae2 0xcfe2ea833e8753) (w 0x1d8c2ff44378bea 0x1a62260c723092b 0x20242ff869509f2 0x131e391872b0ec6))))))) (q (q (q (q (q (q (w 0x1c52269c66d11f1 0x3d8c45344eb8d6a 0x39e29480e689e3 0x13e634f80ff0b25) (w 0x144e01486dd0fdd 0x1a2434586611a65 0x15de04780d88abb 0x164e1bc83750e25)) (q (w 0x136a2cacbdd087d 0x197c65045a1895a 0x18be2eb85f48bff 0x35231fc3b31d89) (w 0x23c0f8416f82de 0x28ec59289ce8cc3 0x1ac61d1843a8d2f 0x2e3a360c3a310f5))) (q (q (w 0x1dec1a3470789e6 0x27ac2d589a68e1b 0x10ec38086ea8ebb 0x19bc4ea4701901a) (w 0x1dbe339847a8ec7 0x4c43bdc6711165 0x1ed433787e68f5f 0x20261588d208f83)) (q (w 0x206e4198671108d 0x223a419c0c30601 0x67a467c88d0cd2 0x4c20cfc7210e8e) (w 0x19bc4ee47219eda 0x136a47cc9d50e8f 0x114c29f498980fa 0xbfc0984a19889e)))) (q (q (q (w 0x26c12c82e51477 0x3a438642e58606 0x30c73440e9846a 0x1c366718130846b) (w 0x4c253fc2f90261 0x19c40984b5d8ce6 0x4dc6298c7696bf 0x1e7409b873296cb)) (q (w 0x103e3af840e8e67 0x29623afc0bd1795 0x19a44ef4b6f8142 0x2ece723813096fb) (w 0x39ea5dbc7c51c0d 0x256a5dec2db05a6 0x19c44ac4c1f8cd2 0x26ba659c1311903))) (q (q (w 0xc145b74cdd8cd2 0x2dbe33489a2860b 0x17ba690c09b1af5 0x12a402b4d2b8aa2) (w 0x33ee2798cfa9a67 0x21aa610c18b1841 0x16ac3e44d378ce2 0x3706336886c9b53)) (q (w 0x340e5cd8d0310b1 0x2fbe5cd8bef10b9 0x14dc7b1812b10a5 0x95c0088f3a9b9b) (w 0x2f342d68a109bbb 0x2f361948f009423 0x2f8c23b865d0e2d 0x39a623c85ec9c8f))))) (q (q (q (q (w 0x308273ac3a3196d 0x271c70a4c218b5a 0x21341d188349c2b 0x3d6e2a88cb69e77) (w 0x268a0e1c0750385 0x1eca7b0c88f0316 0x211a7b6c5b70b66 0xf6a7b8c6710142)) (q (w 0x10f27bac39105d6 0x1e443ce83d905c6 0x2232171c7530ea2 0x29ca7c2c2e307ee) (w 0x3c227c6c5510746 0xbb45ce4f09885e 0x182437342ed85d2 0x3dc40984f8f8c1a))) (q (q (w 0x261409b89189f47 0x2a7e54f8f6e9f57 0x15da639cc730f99 0x2a7c21f45778652) (w 0x29da7dac21b153f 0x7e458d875505ce 0x3ee604780d494ef 0x7b27cfc1ad1f3d)) (q (w 0x2ac06a4fbd811e 0x13c0694fbf810e 0x3f2e0b980dc9f83 0x3d9e00580151ecd) (w 0x5727e7c5b91121 0x240e34fd586e6 0x6744874fdb800e 0x3f7e04881e89fbb)))) (q (q (q (w 0x5da7dec42f1f79 0x10b40f54fe18232 0x2e7c4ee4fe38232 0x1a8464486e8973f) (w 0xee46a24c898e26 0x3f961978f269a8b 0x2a127fbc32f1e15 0x20b27fcc1ad0352)) (q (w 0x1e6a7fdc227045e 0x1544376413f827e 0x14c40bc4ffd8746 0xd341f44fff8a52) (w 0x107420c8e2ea003 0x401620c88d0a007 0x3be2360c6c11125 0x29ca803c7790746))) (q (q (w 0x543e74a738aa2 0x3132804c0110016 0x543de4c4d8346 0x1a62805c0110016) (w 0x2682806c34109e6 0x3c02807c9df0b56 0xca406c501185a6 0x255a044c0a70112)) (q (w 0x1e241d850138ce6 0x405627787a88f13 0x163a80bc20f10fd 0x232a258c19b0962) (w 0xb2c6ee5019835a 0x4076107887ca037 0x7da80fc4291aa5 0x1fec73c50218312)))))) (q (q (q (q (q (w 0x83c10c882c9cf3 0x9442128e5aa047 0x409e2128cc0a04b 0x36f68118dbd105d) (w 0x221a814c20f1871 0x1cb47ba502b8416 0x3dd63a987550f22 0x1ef2508c20f1421)) (q (w 0x1adc72d502d8cda 0x40c62a88a10a05f 0x26c2819c4131f15 0x8b44ad50358cda) (w 0x85442e503790da 0x8b442950398436 0x2c46a503b8436 0x214246ac0150022))) (q (q (w 0x21d281ec215041e 0x40f681e88530442 0x402a81fc2e1120d 0x6744a2500b9386) (w 0x267446a5041934e 0x410e6ee8d7891ab 0x4116430822b1079 0x20b2823c8431ecd)) (q (w 0x3d5e7ab88510456 0x412679a82212011 0x402a825c4291f15 0x2f7a826c3250662) (w 0x8ac429504f8656 0x85441550518432 0x29d2828d051105e 0x154c43443b5876a)))) (q (q (q (w 0x21b4110888ea0a7 0x415e0d283eaa0ab 0x412479a82211111 0x7b4298811ca093) (w 0x108c70a411d83ce 0x416e36e8f3ea0b3 0x14f282ecc430fb9 0x1b3c79f505f945e)) (q (w 0x407e128901ea0c3 0x418e1478aab13f5 0x23644b78d8713a5 0x3f9a6c3c99f13ae) (w 0x189c3454fe7884e 0x419626686888c4f 0x137a833cba1143a 0x67441b50698156))) (q (q (w 0x7e40fa80a1107e 0x1e9e21387a68143 0x27727e7cfcf13d1 0x12dc50e506b8cd2) (w 0x277433489e2a0db 0x95c0058f10a0df 0x392c49a4f118022 0x210c6638f669c97)) (q (w 0x211a7b3c2192046 0xb5c19a50238fb6 0x41ce3d38442a0e3 0x402283ac04104ed) (w 0x27ec44250778656 0x222480450799872 0x41ee20a8442a013 0x112c208841320ed))))) (q (q (q (q (w 0x41de62f8889088e 0x41f643685531321 0x2b0a83fce99131d 0x154c44150818346) (w 0x29c6f1508390a2 0x29562138a549bc7 0x362842c1a30401 0x132c39a5087816a)) (q (w 0x3c0e16e8f028e6b 0x3782777c0c51ddd 0xe0c6e64de1828e 0x4136195904c9b9b) (w 0x2cd280fc239203d 0x9447334b3588ce 0x2bf61e08afc9ccf 0x354a7f7c24d1fdd))) (q (q (w 0x6cc75a4d5384a2 0x182e30587f49d6b 0x35b2182c2170609 0x83c07047f597c2) (w 0x1576129855c81c3 0x39a357cf8f0d5d 0xca42ae40e79da6 0x30861078c208abb)) (q (w 0x258a633c22718cd 0x35b6227897b0bda 0x278c4c88f131809 0x19ac4d1508990da) (w 0xb446ee508b933e 0x410e0ae9042a11b 0x216a847c1931b01 0x241a848c8370456)))) (q (q (q (w 0x30743ec50938472 0x425633589ac983b 0x192e57787ff0c95 0x30e284bc1b11935) (w 0x3ec454250998252 0x17dc64c8580a137 0x42760a88ba68b03 0x218a84fc66d13c1)) (q (w 0x4286454883f0422 0x214a851c2111059 0x8244474c3d987a 0x104477c50a5916a) (w 0x104470a50a78826 0x16fc75150a98826 0x108c22150ab8bea 0x30f410490a2a15b))) (q (q (w 0x17dc3f88580a147 0x28644b147f19826 0x17dc5f48c3ea15f 0x263c2ab886a97d3) (w 0x222c0c9899e987f 0x42ce18c8130a163 0x275285ac6dd0d2d 0x42e64f190b78cd6)) (q (w 0x26c285dc3510479 0x154449b5095a12a 0x141a249339266 0x42f65748130868b) (w 0x275e4ef866f13ad 0x274a738ce711165 0x1a2285fc9db0cde 0x3fa402b4ed19da2)))))))))) (q (q (q (q (q (q (w 0x430605e87dc9fd3 0x36f4420902b1155 0xc846058f46a057 0x42d463a83b50262) (w 0x426445843b5a0b6 0x263449e88691116 0x26dc2a889969e8f 0x430e2d585eea133)) (q (w 0x386255bc427156d 0xa5413a4e199d3e 0x222c337888c852b 0x267c33789a0a18b) (w 0x4296852886ca18f 0xf62864c209110d 0x1112865c2fd0546 0x19ea866c4270626))) (q (q (w 0x6241eb50cf8b56 0x2242869c40321a3 0x276286ac86f0412 0x16bc77950d78ce2) (w 0x17d419880e69de7 0x21d410e882ea1b3 0x3d4a61ed0a3187a 0x428e4688ef90aa2)) (q (w 0x278c4c885511361 0x43764998944a1b7 0x269a86fc3190895 0xcac22150e18b5a) (w 0x43961568ddca1c7 0x3a7a74ace950405 0x18645cc50e784ca 0x23c06e4b998eaa)))) (q (q (q (w 0x40e481d88a0a1d3 0x43b61158838a1d7 0x43be4ab866b12b5 0xd440a68eb5072d) (w 0x38cc1178e4e9d6b 0x43c611688549c9f 0x43ce496822d10b5 0x43d60a28e4f0409)) (q (w 0x43de4e8866f13b1 0x1f223fac1af0fe9 0x37546e950f98b5a 0x21fc0d49018a1f7) (w 0x38de71b88a1041e 0x406623e8a9108ed 0xfac1f483510475 0x4fe0a2813ea1fb))) (q (q (w 0x43fe0d981a50f9d 0x167c27685a51a35 0x43b442e4d1b8b46 0x440e7728c112203) (w 0x21543cd813f0401 0x514110885ca20b 0x1d40d1820510fe 0x405e80b88a0a20f)) (q (w 0x44262a886df0a25 0x442e0d1814510a1 0x4fe07b813f10a9 0x2c12886c04f0021) (w 0x13742568a2f945e 0x19fc33e8cb4960b 0x89c10d88748cfb 0x17342ce4cb5a02e))))) (q (q (q (q (w 0x255c10d88b0a02f 0x44161169104a21f 0x5da888c42121f9 0x1e6a5c0c17b1702) (w 0x38dc0d491138436 0x444c4655115996a 0x232c87a90f0a227 0x5360a68ae6a1e3)) (q (w 0x352865c7312195 0x2e6440950f580a2 0x2e45234813984a 0x6cc0db87dc9733) (w 0x48c5708206a22f 0x253c4ae800f21f2 0x16ac52d83e495c3 0x48c75587c9066e))) (q (q (w 0x2ec26e820700fe 0x25344ab85fd07a2 0x1544570887f12b2 0x17f64ae894f129a) (w 0x11e429e8c3510c1 0x137c3d287c51402 0x17bc3f487df0fc6 0x81c09181451d22)) (q (w 0x431252dc5e90176 0x296c8638ae18b5a 0x2f2c18b8f4c94b7 0xac405c8eb71e42) (w 0x1b642fe8a5b1e82 0x17f67408697076a 0x17f474080bb148d 0x255c33789588bfb)))) (q (q (q (w 0x62c71187ee948f 0x1b6485f90c50b5a 0x11e42568d9294b7 0x1f143e885ed0b12) (w 0x388e27985ef0fbe 0x16ac4eb84211011 0x42fc3f785511c46 0x17f452d86d91e82)) (q (w 0x27ca2fec6df218e 0x16b444549f380fe 0x15446c384612222 0x1ed44c689d3002e) (w 0x19cc33888d912de 0x296e2fe81310dbe 0x273a6c3c2f11da1 0x192c2f686930c3a))) (q (q (w 0x1f7c3f087c51052 0x16ac35184f30bde 0x192e3f789d7217e 0x192c75bc5510fdd) (w 0x3ad444b80048c97 0x10ec09d83990e7a 0x5c87e83f11a12 0x62c0c6802b0f82)) (q (w 0x31146b685ed0322 0x1f2427987a50f8a 0x42fc86287e90fbe 0x2b841c185ef0fde) (w 0xed452d85fd148e 0x143799110800b 0x1b7c75b85fd0c96 0x21aa002d0c70db2)))))) (q (q (q (q (q (w 0x21a209dc8b31dca 0x4ec33788b11dca 0x1d6440689fb186a 0xa3c3e687c50f4a) (w 0x1144517413b8aa2 0x4d4097819d017a 0x16c33788dd1166 0x67405e8b0480b7)) (q (w 0x48c571805b1162 0x388c27985a90276 0x15447a28a47217e 0x141da86df0a26) (w 0x11da02dc6971e82 0x19bc435413b9876 0x16e36c805a831b 0x2fea0c8c31d21cd))) (q (q (w 0x13642358473099a 0x17b423c84519946 0x26c51e87551552 0x22cc2fec19d160a) (w 0x1a5c7a0866f029a 0x16c3e08f450aa2 0x1bce002851309e6 0x1bcc0a685fd1161)) (q (w 0x3d1485f87c109e6 0x154434b8f4100b6 0x1636f80050a26 0x204a02dc3af1809) (w 0x1b6400245fd875e 0xc7413282f8800b 0x1600290c68de7 0x291a39eccc321f9)))) (q (q (q (w 0x12dc6454813876a 0x9946c34a2f801e 0xfbc1cc82ad072e 0x42fc1a880fb11fe) (w 0x1a5c409859d0f82 0x145f0873d07e2 0x345435190be94b7 0x1cf41f88a5b0b4a)) (q (w 0x28bc4eb800517c2 0x275a52dc0051e82 0x296a570d0bf14c2 0x1b7c3f74a5b8dbe) (w 0x296e52d8c3b8aa2 0x167466985031fe5 0xc740c888cb1fda 0x6465f089551c62))) (q (q (w 0x169456f83031fd9 0xc747854cc387e2 0x1f04281801508ee 0x330c2ce8cd3154e) (w 0x106c36f8191145e 0x3d047228be10e7a 0x1a5c00283b514b6 0x5f20c8c6df1d6e)) (q (w 0x11dc65284a9094a 0x28be07d850301ea 0x21ac25a84b70fce 0x1f0252dc66f137e) (w 0x21a425a84b7145e 0x16742cf8a5b1376 0x23fc2d28399075e 0x2f847a283f915c2))))) (q (q (w 0x64452389d7217e 0x28be1da8697000a 0x28ba52dc4b71a8d 0x1eea517c1912212) (w 0x137c6b7809b1f66 0x236449e88b10f77 0x14e40158479089e 0x3fba570c4ed0a76)) (q (w 0x1bcc79b84df016e 0x21ac15b8715072e 0x12dc35083370732 0x1a4c34c86ed0252) (w 0x19bc30e86191166 0x48c27686df0a26 0xd0988f2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,5030607100016894911021657648537632),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(20,117660227911766),(34,14362722390),(41,7822338328240803946633),(45,13872496542762008059929),(46,596756619033189680999826817191),(47,11843327642267988451354),(52,703177750375228977241928114187),(65,1085463728873529489),(68,1085462628623589515),(80,708167595791243854139286085654),(82,163421989087055435124835434502),(84,842269899086766219),(112,2535548817783202240660741470543901),(115,1085489020795371696),(116,282270278373146871828672757766),(119,65289816507438526236926088),(131,8892326051757407010961),(132,13651113095330942828587),(142,56826155056903920744022156),(152,1425454),(157,626472622171585122908642017474),(159,55314075418151553731903512),(166,824254949747802259),(172,963870386419859607),(174,1026919683100868776),(183,8006576061755792933004),(198,10201391128),(200,41210976781965417869804483466727530528),(203,122407096840658888262115334),(207,1825580289944514897476308764278790),(224,878304192523108507),(225,8043492070650799079567),(232,11437526291494759424041),(236,121508115734677),(254,716158662683549838),(282,127005405601927),(283,11745353755),(284,139104932995265),(285,873792345753075846),(286,873796743799586950),(287,1859767),(288,277330306866150141094611181574),(289,14905419600110310195234),(290,873791246241448070),(291,873793445264703622),(292,873797843311214726),(299,107214464712872),(301,117570471193471488694116358),(302,15385102504420222361626),(305,10847144907794660253702),(313,108863866413223),(314,837766299459616934),(315,1035923583082487942),(316,1035927981128999046),(324,931039717331005828323848421448),(326,117570471175457090184601610),(327,12618090910408166268950),(330,8597020504648110669993),(341,10994736874783114616842),(345,102266259734699),(346,95669055742090),(347,102266125508746),(351,136902151209141),(354,136905372541104),(369,86742825904327641916506138),(370,3288653839),(374,19647258443764787920977935),(386,2398346971400487747601),(388,14020088509750865256508),(390,9334921798840996798588),(392,2271877479334687806636249575604240),(415,9187505493132287951005),(418,1338782651207984607975840436797446),(419,11289920815357093109778),(423,14564114486),(426,837769598330101906),(427,1089973376620331187),(428,1089971177462849682),(429,1089973376620322962),(435,14020088496554242416693),(437,931027628072755612994962366496),(450,1622031),(452,52178486817342868605389232924977979442),(468,1121521666642108610),(474,1581239),(475,869296444452053046),(483,9187577559522083152025),(485,1116998273120780440),(487,1116994424628682904),(516,123617277192009961460531234),(518,1000293334364073782189368819741),(519,2515266397298923014271456770277404),(539,1121521666641903773),(540,16711860310),(550,1085473625686343825),(552,1117025214175854790),(560,156547503123621811077211596800598703620128),(561,14794739153262386675778),(573,1468229558448218118),(582,1035945575597015234),(586,213862125977699),(599,76473708765688919074701484),(600,12765628834200420605963),(601,1486246156249423882),(604,119860459298954),(608,262474119626695491017844785186),(611,4125806661722910743014263376384913609589063714),(617,117659422040150),(629,1139544311153205436),(632,7896026205551489368087),(635,12470404365078758055954),(636,9003105606939358675099),(637,2312442310028077872559061452996626),(644,981902380739747986),(645,1089988771796639890),(646,1089990970819895442),(647,1089990970954113170),(648,13490045063),(649,14362820694),(658,1139531116543705242),(662,26599578080260235488075790),(675,896316391606640786),(686,9187564032778806075537),(688,9187505488733838868674),(693,9187505488733100589209),(696,9187505493132019597506),(697,8412728726838417309849),(698,136902151110809),(699,1085462628489371790),(700,16174096433),(704,1117016417008943256),(705,102815008792718),(713,139104060121269),(714,11807001702232020680736),(715,8080624275417260540046),(716,120960977551507),(720,13288718411),(733,2515266406971510306941989988876316),(744,8412728729037172129949),(752,1135030266232520860),(753,1139544861244612796),(754,1135030815786868892),(758,12618090910408166268998),(766,20106662764622995899145263921404002329),(767,1139547611097522349),(768,614092012926626614334463590578),(769,136355885326525),(770,1982691),(773,277331515939561726010775109666),(775,134706416558269),(787,1085494517145403559),(791,16980385949),(792,13282160193960348811304),(795,869298644481982494),(799,7969817698090674757768),(800,1117024664621465768),(801,1117020816129196200),(802,14020088509751536410684),(805,623994928298384454367843147808),(810,309519165923789295375412863002),(813,13429734148749316948012),(816,8117414164280441471121),(817,138554573168844),(818,131957301805228),(819,138554371711148),(826,1751961834812653614),(829,4612231017211802386520),(830,4464621020978478514208),(843,1966310),(855,62476231120297846563851675032787419202),(856,11806461178467179749408),(864,9150404801458388541468),(865,1135043461982863572),(866,9150688575525389566132),(867,1117027414004367540),(868,1135041812513849524),(869,1621353595046060072),(889,1085468127255675049),(896,8357145076113027251948350610014240),(899,111830250545370408986271794),(902,7158129427602614665262),(909,14351864145614343323654),(910,14698004619),(911,14499438098204019736582),(912,16644423800),(913,14315123789751604543522),(914,2312442300355490579888528234397714),(915,14942159955973048975366),(916,15089733908562725388294),(917,15089887040847405711394),(918,3449143),(919,3514655),(920,3547451),(921,11843201539279130345503),(922,14832722075),(925,3350805),(926,58639839069354977142194310),(928,3449113),(929,3514649),(930,3547417),(931,16643981415),(932,3416349),(934,3514653),(935,3547421),(936,3383583),(939,9150593972441799458873),(940,3547423),(941,14499591230488700059682),(942,9298276025712023183453),(943,96218677321867),(944,14499591248083033849922),(945,136354877866091),(946,120960977158283),(947,3186983),(950,3187015),(951,1468213065706496006),(952,16309207126),(953,2711851),(954,111063963148427),(955,3186995),(956,819754099772031030),(957,10603585566),(958,132506721984687),(960,16926990841650492131688462),(962,3547447),(964,2434136759790973803798492227059736),(966,3350841),(967,3383611),(968,3416379),(971,14020088512500852293692),(972,869298094524981417),(973,711649014735487006),(978,3547457),(979,8412584596254762442891),(980,2028448957264014187361744988487686),(981,3318087),(982,3318091),(983,11678236702),(984,14942313105852063088706),(985,15052993570294320398402),(986,1035908187906162790),(988,1089951383434608754),(989,255940909252870338962309080032987831324966996389650438),(990,1080944184179867760),(991,1121502422637977753),(992,126453636219014),(993,3187027),(994,3383639),(996,284755528881373903497283764246),(997,3514711),(999,702641815480746012),(1000,3383643),(1001,2842911),(1003,3514715),(1005,132504104665233),(1006,1116972981198831736),(1010,3514721),(1011,80273610948714),(1013,1884387),(1015,15436791894),(1016,1117016417277493400),(1018,8412701696994047139979),(1020,136355079839911),(1021,9334921798841869369497),(1022,1860050425496748082),(1023,3416435),(1024,3449203),(1027,7379494858986439647366),(1028,846779546028187787),(1029,963880283702419595),(1032,1896081971361808440),(1033,15436537920),(1036,15101173958),(1037,11678122000),(1039,3416445),(1040,76171477306276167280058568),(1044,3383667),(1048,76171477306276167280066760),(1049,96218677297287),(1066,684627416971264024),(1083,11585118278274758623261),(1084,6420169582762187407393),(1100,1139547610225057986),(1118,1026942225639629000),(1119,95667310641286),(1121,819735405792378934),(1123,837768498281513018),(1125,864771402066083904),(1126,16926990841650492131713038),(1127,16107405340),(1128,963869287847886934),(1130,981883686357368922),(1131,67706967152371985896177710),(1133,8929066404873044705419),(1135,15101173917),(1137,11806208973589243494429),(1139,132505983885488),(1141,6899915549015916511403),(1142,7121289991997713752188),(1143,120411087610010),(1144,13288988831),(1145,438268557303517604303000043549),(1147,1139544311153000629),(1148,16644882552),(1149,72846340947973834312057026),(1151,309521584070535900715876286496),(1152,2332704912893443004169322554933273),(1153,1094495670428213395),(1154,139103322202328),(1155,1966254),(1157,73449401725068866288173190),(1158,1089994819580379341),(1177,8265105217604838694970),(1181,37783211921949165929889821),(1206,842270998531358858),(1220,108862054187147),(1254,123708816875679),(1259,16913318012),(1270,16108011694),(1271,2629919),(1272,1445673074652561430),(1273,1400971),(1274,9150621011629736509529),(1275,1292568831210160160),(1276,9150666047626010296409),(1277,10551947470165694996502),(1278,13557424273),(1279,1292568830941724704),(1280,3449209),(1281,3088705),(1282,1445722008624889912),(1283,36574286156377732283760672),(1284,8264979067335235330075),(1285,8412692696941886718105),(1286,1544752266454679566),(1287,36574286124867380446691360),(1288,29319808829440772280672285),(1289,3088695),(1290,1654799),(1291,1080950781651984414),(1292,188022327369750),(1293,1654855),(1294,15503909066),(1295,13624721547),(1296,13557260427),(1297,14765744267),(1298,13288743047),(1299,13288923271),(1300,86441553801713007995387935),(1301,708131022280062442320593084447),(1302,8855139778499468304443),(1303,41875712504039054611688914541582491680),(1304,13288857745),(1305,581647),(1306,10671562887),(1307,96768768655519),(1308,131956831289451),(1309,96768164479022),(1310,10551947470165694996494),(1311,86441775180659589822799886),(1312,1008911880251637793),(1313,896295497529737232),(1314,8965991420966902775942),(1315,15436611648),(1316,11437526296992653131814),(1317,116011027513491),(1318,10551974489564368805902),(1319,139104596893867),(1320,2629947),(1321,1445688469694595114),(1322,132504104575133),(1323,8154325639884241059904),(1324,19647258394216945615552526),(1325,14698274955),(1326,4888330613217268276931212305760282),(1327,15101141145),(1328,309521584070576447957808676896),(1329,16711950489),(1330,1139513522008596634),(1331,118208171548814),(1332,11745353882),(1333,963850593868234838),(1334,130305886830734),(1335,1418650926796947470),(1336,6752269523437428572296),(1337,299610809352780439751368310816),(1338,132504104665257),(1339,160949132097927575430135726094),(1340,1715907196183052320),(1341,1121531013564825817),(1342,29319845736440270149992480),(1343,96768433111086),(1344,2580767),(1345,37783211917454912755327005),(1346,1008886590141939808),(1347,6862904954082770862138),(1348,9298028310144627409052),(1349,1139536065151385753),(1350,9335079445721964413122),(1351,139102986444973),(1352,139102919434394),(1353,138554640236747),(1354,16980386011),(1355,67705712620638843091951633),(1356,14765744323),(1357,3383607),(1358,36574286084320138514333728),(1359,215421213946507966182341214239),(1360,19647073926779507122053142),(1361,2810167),(1362,1292563883072208918),(1363,16980418780),(1364,3449175),(1365,2810143),(1366,26599578080260235488083990),(1367,3088727),(1368,2547999),(1369,7896026205551691227270),(1370,7121267458605139001480),(1371,106114617548957),(1372,139101174358189),(1373,9150548936445525671993),(1374,9335079443522806939842),(1375,9150593984536427307062),(1376,2892119),(1377,10671571083),(1378,12550660235),(1379,8486322025257252348046),(1380,139104395731117),(1381,96768768688287),(1382,14315123807345938333762),(1383,9334975834338937225364),(1384,16980418748),(1385,990912325216264334),(1386,96217939001483),(1387,87421711753363),(1388,102815008759955),(1389,869297544769192109),(1390,1139516821147631770),(1391,29319845722916825407553568),(1392,465553802514169804517695644676034346418208),(1393,788217356300238987),(1394,842269348257251467),(1395,96217939001494),(1396,1085473625686343855),(1397,50478224155869445255217178),(1398,120410952949907),(1399,3416411),(1400,2842967),(1401,1544785255830536218),(1402,15503909006),(1403,132506721984685),(1404,12765664863547799822362),(1405,139104395829424),(1406,1013428676367556761),(1407,891808394335355014),(1408,1035945575462789254),(1409,1026944424327315654),(1410,5239285192883954139162),(1411,127007150432391),(1412,10604126238),(1413,16107421726),(1414,1040432130981970062),(1415,4464634531228745654297),(1416,1134992872366907451),(1417,8486340029205837258813),(1418,8929061886975671803965),(1419,12483674170),(1420,1134992875118403645),(1421,19647110820264355939139598),(1422,8265123215508995563547),(1423,96768768688267),(1424,102816149790859),(1425,1085494518286459016),(1426,1966183),(1427,8486340030308973068315),(1428,132505715417264),(1429,1425521),(1430,14631510217),(1431,15033172015),(1432,15033811040),(1433,1135030266030686301),(1434,126458535788749),(1435,15503310983),(1436,16174678121),(1437,76472970792326687394119834),(1438,11806208971939372072977),(1439,1044958270664343648),(1440,3039547),(1441,8707908161061572706400),(1442,132503567728809),(1443,14429569159),(1444,8080646800016091431062),(1445,1116998273120780461),(1446,981863891188064346),(1447,195),(1448,37783211921949166198521888),(1449,37783211944479808718897181),(1450,3039543),(1451,7969898772231695442056),(1452,9298010295746184970396),(1453,1855549573910167608),(1454,1425511),(1455,1425515),(1456,138554371571884),(1457,7651246166),(1458,26296202859679909463449626),(1459,10134601863),(1460,102816753819802),(1461,93696068076206599713513494),(1462,37783396497499936804012088),(1463,131956025942106),(1464,833262699832221841),(1465,2028404384168011861222355525255174),(1466,13872496542212319518776),(1467,13872496542762679066649),(1468,9298275992726473170974),(1469,16175169585),(1470,16912449649),(1471,76171514199763214113800386),(1472,55616786497414924738887814),(1473,136354944974934),(1474,8053899350),(1475,6899902026121131114550),(1476,1116998267818156087),(1477,136905372336297),(1478,11208343687),(1479,13651153631026661179442),(1480,8265127720761850642528),(1481,102266461053066),(1482,96218677100679),(1483,837765749099577482),(1484,7932924206644854997131),(1485,1116976274834137143),(1486,19647258443765338347929626),(1487,1116994973847191595),(1488,127008224501964),(1489,13557424287),(1490,3121467),(1491,10671538311),(1492,11806461178466844147744),(1493,96216797241383),(1494,849303339624973870246088081440),(1495,7084261359569871495198),(1496,123153356161078),(1497,842268248410013742),(1498,1116999922856960055),(1499,15237406969485557424159),(1500,14430060745),(1501,1117027414004408500),(1502,1121528813870096557),(1503,19647258430258388293386262),(1504,68916704763853643288092819),(1505,139100838338653),(1506,990912328639144083),(1507,139104060407989),(1508,103915594293390),(1509,96218677321870),(1510,139104395567249),(1511,837765749099683982),(1512,11585073225236054728730),(1513,1103514963975757970),(1514,7121204400513036157064),(1515,15503794318),(1516,132506990731465),(1517,1090003058870198289),(1518,16175136817),(1519,136902151110825),(1520,14698438810),(1521,9335079443521531822237),(1522,87420973473838),(1523,1693481561116835896),(1524,8301827559072893902988),(1525,1139544860908855483),(1526,1396207697464320022),(1527,1116998270905163831),(1528,127008023068814),(1529,8412728729038447247554),(1530,7084252354570109820987),(1531,8412710712439907877058),(1532,8080642281020750913695),(1533,9150670557827942875336),(1534,8412728726839155589314),(1535,1135039612819636445),(1536,1026942225639555214),(1537,8412728728488423030978),(1538,13872496542762007986201),(1539,113643639274792352479641625),(1540,111063963394207),(1541,12953493680),(1542,60453412140099823989784715),(1543,9150454358654328406168),(1544,87421510361227),(1545,1117016417008984216),(1546,87421577486478),(1547,10671513742),(1548,12953518253),(1549,106114684625049),(1550,1562782060006227994),(1551,131954281111616),(1552,3579078226246335963158),(1553,120410617782426),(1554,10551929440923711389721),(1555,27808651491856696322809878),(1556,309504657042854804172140847118),(1557,139104597278893),(1558,11806479192865420607517),(1559,986391685037965471),(1560,136905372786864),(1561,13873036977466138624049),(1562,931027632500050764523907579929),(1563,134702725243050),(1564,10551803340134145040406),(1565,1035928527730122841),(1566,711654513233231905),(1567,963853891262038105),(1568,12765709902292852490266),(1569,1269899),(1570,29319845736440270149648410),(1571,10671538321),(1572,100615985512595),(1573,120407194837134),(1574,716158662482206859),(1575,1544765462205054998),(1576,1396214294534086678),(1577,1292563883072307222),(1578,16926990841650492131721238),(1579,26599578134303431016497166),(1580,26599578080272879938953242),(1581,106115221495953),(1582,139101174431901),(1583,106115422945437),(1584,13557293195),(1585,55919313100224310939861132),(1586,87421510402187),(1587,4612122915974116999197),(1588,1654919),(1589,1117015867454570701),(1590,13288857739),(1591,15101296729),(1592,1085473625686343849),(1593,1544764912113598486),(1594,16174817453),(1595,10551929453568162258970),(1596,130307229155533),(1597,2515308503280075497729613917339700),(1598,10588976081698453446681),(1599,1589819052812550166),(1600,12885426223),(1601,7121258450306439741580),(1602,1544798451580682290),(1603,10671472779),(1604,113648362181773704641323064),(1605,599229175598864247485581377675),(1606,11437373169657520209951),(1607,111611974123661),(1608,1697892797673570336),(1609,309519768837001462063827255318),(1610,106114683740217),(1611,12765561280206010277917),(1612,1843413),(1613,869297544366366874),(1614,1049444828667314345),(1615,1094477525197996179),(1616,136905372827879),(1617,14631403718),(1618,138554640236748),(1619,1008906379672862737),(1620,4612172457219889520669),(1621,990879339733221515),(1622,106114483200145),(1623,106114214731921),(1624,66498742214450520209424524),(1625,12886327360),(1626,864778000343506977),(1627,72846488039968136470396960),(1628,8892199942172486000808),(1629,990912328840200339),(1630,981886983818403975),(1631,1288108110657085466),(1632,106115490029721),(1633,626470505813346314748147802144),(1634,1139540462862344379),(1635,106115020071065),(1636,1884355),(1637,1292583676697788442),(1638,1035945575664124043),(1639,8486484176286596554952),(1640,8486484176286596530370),(1641,9335169527061703000269),(1642,27808651550416138681237526),(1643,6715331001493094449206),(1644,1292568831210225696),(1645,1080963972637048849),(1646,15033311328),(1647,1139544860908806301),(1648,12618009843415447429145),(1649,7158129430352400441490),(1650,36573216146123571549315086),(1651,2271889873848535090615370251567138),(1652,13651113095330674655303),(1653,87421241925767),(1654,7626953570371634206016490371997718),(1655,86749319432977109074837529),(1656,1302663),(1657,8855306451275415355536),(1658,4612122915974116933661),(1659,132504104689837),(1660,626472924218563573681246240962),(1661,104576695600647841765384221),(1662,9335169527061367455956),(1663,106115490046105),(1664,29319845722916825407553565),(1665,1116992773347090489),(1666,1558357077675171922),(1667,1139543212715376813),(1668,10381473507196630504864454346516353114346935587613129475019414172875677719),(1669,132504104698001),(1670,1139543209829179537),(1671,873792346357121158),(1672,111838699131638170830815282),(1673,132506990485703),(1675,15100985398),(1676,14905428604010761609222),(1677,542278793642921171429886263318),(1678,29319845722916825340444701),(1679,8929066404872709161106),(1680,10552181672741024563231),(1681,14020088505352482938909),(1682,1135039611812806857),(1683,8412728726837745918105),(1684,138554640228553),(1685,12987052816778924843040),(1686,8412710713539151020189),(1687,2150183021712667094620374800023562),(1688,1139544862318362829),(1689,1049431081818857606),(1690,11806479192865622130720),(1691,10200932376),(1692,11806479192865622065184),(1693,1139544860908806325),(1694,1139547609687875765),(1695,8929070911221921120426),(1696,136905372410025),(1697,133055739748507),(1698,7969817691493336531089),(1700,123615100291544634567647238),(1701,1085497268139040913),(1702,10551785325185745502233),(1703,130306826453197),(1704,6494033123002691993736),(1705,9335169527061702738093),(1706,1085473625619234989),(1707,114859759342597481028821024),(1708,10671571089),(1709,37781330205425513064038426),(1710,29319808829428677921341469),(1711,126458401571018),(1712,102816485294234),(1713,990894734506696851),(1714,132506990256273),(1715,14698463371),(1716,1089992070801309901),(1717,846779544618852499),(1719,103375185313602399407587400),(1720,15503802569),(1721,13651153631026661310546),(1722,8265136760399987286172),(1723,16107618358),(1724,1139516821147631786),(1725,10551929453568162258958),(1726,9335043396029929128083),(1727,12214657078),(1728,29319808829438021958082586),(1729,127008626122806),(1730,1049465718582927530),(1732,96768768655505),(1733,792729752825897095),(1734,100067235995702),(1735,1085463729074946190),(1736,986375739837407374),(1737,111063963394187),(1738,981904030141407378),(1739,8486322025257252274310),(1740,1040440927074992270),(1741,7121294492848293650486),(1742,120958493655094),(1743,12214255663),(1744,14020088509751536091179),(1745,128106662256808),(1746,109413622153383),(1747,990895282651816076),(1748,309519770017737215563647942678),(1749,1049465169229701254),(1750,1040428282691272873),(1751,103366643761299),(1752,132506990387373),(1753,66498447057536491931697290),(1754,1008923974476701785),(1755,10551947455322220896270),(1756,8523422699330777702594),(1757,76473081513328474905436314),(1758,711654512695975969),(1759,5829873757557927419934),(1760,131951596265496),(1761,873801694353547418),(1762,132506990272685),(1763,67707778714526292569571424),(1764,873796744135131270),(1765,69520097636387947350704262),(1766,711652309847171095),(1767,1896081971361939512),(1768,131957301805227),(1769,7158124910807975280774),(1770,13087662239),(1771,118209245339783),(1772,968373987187974278),(1773,8043465016613079097377),(1774,1026919682631098536),(1775,118210050646163),(1776,968361341193633816),(1777,120407194738827),(1778,76473561110659443088392348),(1779,111829918476942290041921591),(1780,11437499272096421175334),(1781,118209715232907),(1782,129757943210096),(1783,96718677547955175890878481),(1784,963870386017198219),(1785,1089992620221554834),(1786,67705712652168439335567456),(1787,138554639982734),(1788,15503450247),(1789,76473081513331774044299458),(1790,121510666264714),(1791,1049465171377447046),(1792,1035947225669755014),(1793,87421711663243),(1794,136905372827849),(1795,12617969311018801094687),(1796,80274080784414),(1797,8855274911783164182555),(1798,12987070831177165439005),(1799,67706930240854047609593887),(1800,26296202859679909463449614),(1801,8929021365024385925136),(1802,1089970077414260850),(1803,8412584591307564245127),(1804,851282595967000742),(1805,986391134678106271),(1806,96217938993287),(1807,120407194804371),(1808,8412526042313250930856),(1809,3549765862730160056559278760845344),(1810,284755528844466903999347687453),(1811,7158183480145401471146),(1812,7158183480145401471149),(1813,465521978694990563564387024926),(1814,716156463526002742),(1815,810742502202261534),(1816,864790096045736000),(1817,7084337941660231131200),(1818,132502963724459),(1819,58035339121917383789772833),(1820,986399381686542483),(1821,102816753819818),(1822,101716571013289),(1823,76473487157030168680571050),(1824,995415378779332754),(1825,7969898747490334834823),(1826,139104395583661),(1827,626470506071704371203474423965),(1828,8264857502583775559738),(1829,8265123232005697019962),(1830,118208171581587),(1831,58034896418080613427060769),(1832,131948509667345),(1833,309521584070576447957808644128),(1834,986391685037899935),(1835,106115422945461),(1836,1139547611231781052),(1837,1139544862250991788),(1838,1139513522210095274),(1839,792726453418598542),(1840,792729753027289233),(1841,6789199049178161004692),(1842,564558995484809328130700501135),(1843,7121258451406152687760),(1844,12618469225971206258775),(1845,463043982848657011876903919646),(1846,96768768532615),(1847,8892141388779454971934),(1848,100616522416158),(1849,87421443252359),(1850,72846488039968136470388768),(1851,102266997956777),(1852,9334921798841265389721),(1853,1121528814205984944),(1854,1139547610761617589),(1855,16711401502),(1856,15436333086),(1857,132506721837225),(1858,990912328639144093),(1859,1139544860908757149),(1860,76473561164692741804105885),(1861,34760011924705551143452694),(1862,132503836164269),(1863,75263159416390583672053896),(1864,1117015867252736089),(1865,91819892392071),(1866,8080547694432385876102),(1867,824239005419749462),(1868,1008889886528970839),(1869,8929233021562488823895),(1870,1139516820946280621),(1871,96768768655499),(1872,7121294485151041167390),(1873,1026944423790395545),(1874,8892199937224012447774),(1875,9187347845151808798750),(1876,9335151512113102160045),(1877,34760233285634986286137366),(1878,128104850071694),(1879,119860458799242),(1880,119860257472650),(1881,131951059877985),(1884,6457112614357087371398),(1885,58639839069350577686372486),(1886,896308694488260742),(1887,7121262966551994310710),(1888,15101288605),(1889,8412728729036769173657),(1890,7969822201690302128264),(1891,76473598022154291630325941),(1892,120410617364573),(1893,128106460790951),(1894,74961998034774438123348116),(1895,1067455378080784550),(1896,76171477306276163790143656),(1897,16175112368),(1898,1085469776590266534),(1899,69521278372137046104948870),(1900,569518312424438604646801555590),(1901,11476779147),(1902,7084252339176946802713),(1903,7158129430351393734795),(1904,1026944424662884552),(1905,792729753295659150),(1906,100615985512601),(1907,1035908187906162735),(1908,13490184327),(1909,58639654547857848767987850),(1910,96217938968721),(1911,96217066496030),(1912,11745288327),(1913,114852565094406981922807837),(1914,4624869764775942602002249773301894),(1915,8412584591307564245134),(1916,1116991675178483832),(1917,846818694760842776950768074774),(1918,846824135148410040490903928854),(1919,9298249001915302977622),(1920,139104395591853),(1921,130302598029450),(1922,1117020812505112735),(1923,68915893012529460567990440),(1924,1139543211641249949),(1926,68917073748281861346967709),(1927,8412557571359201657000),(1928,1026919682631073959),(1929,9298249016208954138736),(1930,1121502422705234089),(1931,65893947393870761792094364),(1932,111062554108075),(1933,11745443975),(1934,123615100178952994481725446),(1935,990912328102273181),(1937,9335169527061367193780),(1938,103367622207080622914215958),(1939,132506654736553),(1940,132506654875817),(1941,1040437628540108969),(1942,66195846802871445708161179),(1943,1040433780786323615),(1944,11437499272096421175318),(1945,1139513522210095258),(1946,810742502202212376),(1947,98967590600810),(1948,846779546028318867),(1949,9150404794861318774800),(1950,80273610948655),(1951,1884207),(1952,1884334),(1953,981870484633411611),(1954,15436562490),(1955,5801338663746843266007961497813024),(1956,1974501),(1957,3039519),(1959,96768767647783),(1960,963853886832238615),(1961,1008905284121591904),(1962,47153494062834282639663137),(1963,702645114417979425),(1964,66498447197157976588845200),(1965,596758430023459518457370312736),(1966,711654509138894875),(1967,6862891406993494630427),(1968,8855419025868774957083),(1969,963870386016215063),(1970,1008885483583037465),(1971,477896845173195353846318374943),(1972,1035926881885814886),(1973,16241279023),(1974,123314123386407213708361757),(1975,11437373169657520111647),(1976,79167991570447),(1977,87421510344839),(1978,86742604520875811462660118),(1979,10847144907794660253719),(1980,7932973744041330139274),(1981,131956428595296),(1982,16107962464),(1983,710595718614070529746301829142),(1984,5111721883152100232445456947511441),(1985,126458870366255),(1986,710624734567775758370862268442),(1987,8302030247994227081244),(1988,106115489980561),(1989,106115489964177),(1990,299610809352780439751368302624),(1991,206716307021912),(1992,792729753027199111),(1993,122408351372412926619615298),(1994,64683398121143515860746326),(1995,123315045737123898500644930),(1996,846779546430816403),(1997,123617129618052973334986786),(1998,102815008792721),(1999,7896048723000072126550),(2000,6936682921528617214091),(2001,95667175546895),(2002,15503335559),(2003,96217939001489),(2004,14352026281799475060742),(2005,8043744286519219970071),(2006,837765749099544711),(2007,7895994673756424421462),(2008,87421711687819),(2010,240186664156269352916145717279),(2011,614091105752511430763870363796),(2012,779209056929824904),(2013,8892294512816187367510),(2014,9335043388333347782801),(2015,86321394704520),(2016,6494015106405159256204),(2017,1026944423119003801),(2018,68917073716744015410020380),(2019,15100256345),(2020,963817603619627039),(2021,6826088024929591238796),(2022,819751350858735758),(2023,9298248970028995846237),(2024,96768768655375),(2025,14362222678),(2026,1103507265045233832),(2027,132506654941360),(2028,11437733493362508881970),(2029,981886983952621703),(2030,6863008500583537827867),(2031,8117490716677812420753),(2032,6789217056979600720008),(2033,9335043392731394293913),(2034,132506654679185),(2035,7121240444704224657556),(2036,8892123369431062618246),(2037,8412728728487684751513),(2038,1139543211708489904),(2040,1049465169229701263),(2041,72846193301954303540723881),(2042,13872964974300141355064),(2043,132504641413265),(2044,8264983604474263158880),(2045,702640713217089569),(2046,113643491624268673533354039),(2047,995412625906122888),(2048,1094478076094881946),(2049,6973711525362110013470),(2050,64684505060910222651138134),(2051,74960116241692341310070841),(2052,810742502202245148),(2053,1080962878159519856),(2054,111829881506892948957519927),(2055,1135026959979126877),(2056,139104395698349),(2057,126456722620463),(2058,156546505898354161178027518096747805097990),(2059,1139531116342124698),(2060,626466576730762747728172171418),(2061,1026919682966642856),(2062,6862891410292029530143),(2063,1139543762806513837),(2064,10551803340134145040398),(2065,1085473625417269264),(2066,1139544862251032757),(2067,139101174407321),(2068,10551974491763392094230),(2069,1008893188419747873),(2070,1080944184179867695),(2071,9335147007960497430700),(2072,36573585121568230725640221),(2073,106115422855313),(2074,131956428505135),(2075,8855301930079440609313),(2076,864774697848676383),(2077,711652310518341665),(2078,711654513232846881),(2079,1966127),(2080,9150566947541339070491),(2081,76472970675220451356410024),(2082,7895891089862395871265),(2083,810742502202146832),(2084,54408008319310178454085665),(2085,139101174341777),(2086,869293696008462448),(2087,136902151053457),(2088,711652313672720417),(2089,8486186877131357364311),(2090,8855139800492855271457),(2091,846779545692659869),(2092,73147133381172415805235314),(2093,1499183),(2094,1116977929538027640),(2095,1540309143792574486),(2096,2039855),(2097,284753715345052498618726211606),(2098,132504910127280),(2099,1085494518420791472),(2100,13288743051),(2101,16643981425),(2102,127008291610763),(2103,16644964472),(2104,8855504605810728960144),(2105,68915892990005414580166795),(2106,1035937327380496551),(2107,869297544768921628),(2108,86446239585456102966550550),(2109,869297544769175709),(2110,8855401009271242760281),(2111,1008923974476578905),(2112,10671595659),(2113,7895909108658951888924),(2114,87421711728779),(2115,96767694741644),(2116,7626810007715158032282968411471928),(2117,131956832157786),(2118,1067478468093370536),(2119,29319808829438023770046493),(2120,6862873421734660751393),(2121,139104932602030),(2122,131956832206944),(2123,986394433817034909),(2124,9298167937122211668057),(2125,67705712670180088998838368),(2126,12282224775),(2127,133057014022191),(2128,8043492068451037167649),(2129,74961665921321318558793817),(2130,8855148809893817745441),(2131,9150454359204419666040),(2132,8929093430319905046642),(2133,1026944424797028505),(2134,869295895300407453),(2135,188030850195478),(2136,8486484144393913065499),(2137,106114751733806),(2138,1966263),(2139,136354877866097),(2140,136355549855864),(2141,7158178974346951868550),(2142,1085473625686343726),(2143,16242229362),(2144,9150373270768673931384),(2145,12987070831177367224352),(2146,15436316700),(2147,15436824666),(2148,8264843959342521901081),(2149,130872714015405558066536474),(2150,869295894897729693),(2151,37783396492999085485940824),(2152,11584825526706189361181),(2153,11585118260681968443421),(2154,8928926776787827171359),(2155,16107044911),(2156,8892344072754194555025),(2157,9150666047630171045977),(2158,9150593984536695742522),(2159,106115221545129),(2160,9150566911255912357917),(2161,869298094524932241),(2162,8412557569709665771688),(2164,792728652710289544),(2165,864778000075071521),(2166,7084198295981418356761),(2167,131956831944768),(2168,3894675782851870500935372248981537),(2169,7084387477404552478753),(2170,905307647472943244),(2171,16108011632),(2172,284755528844466903997535723542),(2173,6457076578412974391430),(2175,6899798441129537486876),(2176,7084234350619175419937),(2177,475424289308591641050827194401),(2178,3712062287131239905541005372563486),(2179,475424289308596144650454564897),(2180,837770144125821017),(2181,55314223010125689078906904),(2182,68915413320603656676008073),(2183,8486367051903113371681),(2185,58034269170230913495998497),(2186,475425498197522270584937652257),(2187,9150427321111833264248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c23b848f0f75 0x236445884b70f82 0x11e40158ae71a12 0x14ec29c8123089e) (w 0x1d643e288291402 0x2f843f487df0fc6 0x2a9c2cf86df0a26 0xae7a2859d09da)) (q (w 0x1d640fb81890b75 0x1a4c40b809b0a36 0x11e430e8d0909be 0x1bfc2c2853b0a72) (w 0x3d1427686df0a26 0x19bc4598973137a 0x127c251817c8d27 0x2ca47f4817c8f77))) (q (q (w 0x1eec26f80b705ea 0xebc1cb886b1a13 0x20a45ad4d158732 0x2eb429c86930c32) (w 0x1bcc23b848f1a2a 0x3ec28180f5029a 0x12dc3e082b70202 0x1b7c2898be10cde)) (q (w 0x16742768aa70b3e 0x146c1444619948e 0x1d543b087f31402 0x35bc57087b70f56) (w 0xa264dc896f09da 0xebc1cb8d0910d1 0x123c1448bad0732 0x3d40a686f308ee)))) (q (q (q (w 0xadc08080fb0a06 0x130c30c84b70f82 0x291c85f802b0bde 0x144c2a88be10cee) (w 0x2a9c2cf859d0dbe 0x39140c883b519a6 0x1434b8f41145e 0x6245738e708057)) (q (w 0x38841c08105039e 0x3b3c1328393072a 0xe6476986890e16 0xfdc68e843b0606) (w 0x291c7a290c51986 0x1fa43a787a50b9a 0xf620a6c5a50bde 0x534015426587ee))) (q (q (w 0x391436f85130aa2 0xed40c88a2f1e82 0x1636c80050d2e 0xae36f864b218d) (w 0x5360de81bf0f81 0x6464b085b910fd 0x275c5238cf52189 0x3cfc0988ce30606)) (q (w 0x4c007807b035e 0x1a8c5888b528513 0x275c7a28a47218a 0xa243e081ab217e) (w 0xac0a69109029a 0x36da015c005076a 0x154453042898136 0xebe2018a608727))))) (q (q (q (q (w 0x16b436f8e230fdd 0x3cfc85f90c50262 0x143e081ad218e 0x311427987ee8c33) (w 0x42fc86285ad0dbe 0x60c30c81a9218e 0xe5a30ccc3b000a 0x53430c464b8732)) (q (w 0xc0c671414d800a 0x3d1486281311aba 0x1ec52390c71e7e 0x141da81c50026) (w 0x68c3e04619829a 0x71a30cc0050c32 0x53400286191886 0x15446218e968c33))) (q (q (w 0x10fa30cc0050c32 0xc0c17a87a50c96 0x37fc29c868b0f9a 0x13cc582845108f2) (w 0x3cfc85f8a470262 0x44240c18513218e 0x3f407b83b5029a 0x1b7c34b80050c32)) (q (w 0xbf465f8e708c33 0x1fa4181875905f2 0x2c02325c5ef1a3a 0xbd47db46938f76) (w 0xecc1cb869309be 0x19bc2fe886a8d27 0x21a46778f468bfb 0x3f428986930bfa)))) (q (q (q (w 0x2a9c00a80f101ee 0x6ac862864b0b4a 0x60c7a283b5148e 0xac72282b70de6) (w 0x1a5c0a68f3f0262 0x310c3e081b51d02 0x442436f8619000a 0x20aa002c6d9029a)) (q (w 0x3044015c22f045a 0x232a0a2d103028a 0x31241008145220a 0x19cc887414583e6) (w 0xed40988145029b 0x89c87f45fd800a 0x442a30cce37036e 0x441c1028227045a))) (q (q (w 0x4fc623464b80ea 0x232c117822d0032 0x20b209fc64b03e6 0x404c113822f016a) (w 0x4fc07b81a1040a 0x17f409883b5000a 0x32d40d69114827f 0x4fc0a681308bfb)) (q (w 0x3a0209fc005076a 0x140a288130436 0x89441c4145876a 0x2cc0a6cffb10fe) (w 0x43c407b81a1040a 0x2dc06d464b8c96 0x1eae0288b008d27 0x43ac05b84df01b6)))))) (q (q (q (q (q (w 0x1b7c2f48a410646 0x141da81450c96 0x2552002c697027e 0x137a09fc8af0436) (w 0x1447c4145816e 0x204e27a90148c97 0x17da517c4b50ae1 0x3eb2553c5f51802)) (q (w 0xa5c8724ae184da 0x43ea5a9c2ff0602 0xac41f74b5b818a 0x3c0df8c8a9877) (w 0x322e0da8cba9893 0x1c723b2c1b90ec9 0x159409d4cbb8176 0x18445494cbf8abe))) (q (q (w 0x184441848219042 0x159c65f4cc3994a 0x2fec2688cc2997f 0x28ba684c45108fa) (w 0x14145e24a2f88b2 0x29e653c87049a2b 0x2f425a0cb4117a1 0xfc45e84d1d8306)) (q (w 0x35b625b8c489a8f 0x2e82278cdcd09e1 0x2e866848a1d0996 0x20aa684cbfd0bed) (w 0x54c6754d878446 0x2fe65fc83ee99d7 0x373610f82291059 0x12e26c3cd8710a1)))) (q (q (q (w 0x37c41034e23800e 0x102c3518b509c6f 0x36c16a80989ce3 0x8a400c4e9781aa) (w 0x2dfe7a48b7e9d6b 0x2e5c15b824b1b49 0x3b3e1588d969d6f 0x2d62785c6cd1a7d)) (q (w 0x2d662258449079e 0x270e4e1897908ed 0x47a790c1b71821 0x47e0bc817f06ee) (w 0x361a5b7cb6f1341 0x2fbc4884d879b9a 0x3d1e1d3886a9b9b 0x20b610b820d1059))) (q (q (w 0x1f4c7a6c19d0b15 0x3d944554fb393f6 0x3d4a7b2d05110ca 0x86c4ac4fb79ece) (w 0x86c4a74fef935e 0x254410988649ff7 0x41461178846a02b 0x22ca7fdcffb1151)) (q (w 0x108c15f4fef9fde 0x22a41068884857f 0x217410488a0a1cb 0x84c42850e790fe) (w 0x376e6ed894ea1e3 0x43ee4ac822d10d5 0x43f6027832b01b9 0x252a87fc1531b91))))) (q (q (q (q (w 0x11b42ee51038426 0x41444d745dd88d6 0x21941148840a0a3 0x3fec4cc402b8056) (w 0x366c68588349ff7 0x43c610690f0a20b 0x26ba86fc3c121bd 0x83445550fba1f6)) (q (w 0x32d665a8951110e 0x7d2883c32305fd 0xc8c7eb4aa5954a 0x43c0a08178a213) (w 0x35d62358d74a217 0x30e2888c3ab0e45 0x254266cc3f719b2 0x3d92880c02b2202))) (q (q (w 0x159454651159f12 0x28b6516895aa233 0x250288dcd0b1ec9 0x21d288ec93f0cd2) (w 0x22ea88fc853043e 0x43c488f4dbf9b7e 0x15a42fb50e7a1ce 0x44860c58d4ca23f)) (q (w 0x448e1a682ad02b9 0xfa2485c8091215 0x362a891c3eb2246 0x8ec6714d8b84e2) (w 0xf9a892c1ad0352 0x242c52281a90476 0xf0483d490b9012 0x449e158823aa0f7)))) (q (q (q (w 0x10ec18183f11c4d 0x44ae0b581e6a253 0x20ba6e7cdcf0ea9 0x10fa896c8750446) (w 0x89c4d85129a252 0x86c45c512f911e 0x86c44e5131936a 0xc0c55051339236)) (q (w 0x20b6416912ca26b 0x21de7798ba510ed 0xc0c04d825905f5 0x1e1421f81f9071e) (w 0x333a17dc7a50eb2 0x2e96344848d099a 0x2272667c2fd0261 0x28ba278cf6309e2))) (q (q (w 0x28be2b38d5f1e92 0x14fa779c3210261 0xbc2554f639556 0x7045f0512d8076) (w 0x44e65f985f0a26f 0x388201cc03904f1 0xbf289dc3c3077a 0x3d7a7f8c2f91fe2)) (q (w 0x22427afc1f513f6 0xab416f513d9f86 0x45062b385f6a27f 0x17da606c5e51819) (w 0x12dc3dc514381ce 0x1ea28a2c4dd166e 0x2692075c51501d6 0x38c3d45145a28a))))))) (q (q (q (q (q (q (w 0xb5c618451d8a3a 0x38c0fa47a99942 0x1ee2071c12502ca 0x39cc092c2010342) (w 0x29c3dc4ca1989a 0x77406a5147815a 0x8bc650884a83bb 0x8b443782271122)) (q (w 0x2f8a650c21b116e 0x3ec43dc50f5a1ea 0x212c650813d0286 0x8bc45b886f1122) (w 0x328610d822d044e 0x45260a1813d0f71 0x27843358fa513a5 0x2f5470a49d39a16))) (q (q (w 0x2f56213842303b6 0x1ee4101803113a6 0x212c650895d228e 0x42048a4886f0456) (w 0x274c07b8d5893a7 0x4524437822b1096 0x318c3ed49d3a102 0x19544ed4c638662)) (q (w 0x3854660842513d2 0xc7c192832b1212 0x250c63189e101b2 0x80c0c181b700de) (w 0x21bc4259149014e 0x274c4488221044a 0x112a32acca112ba 0x257470980d302da)))) (q (q (q (w 0xcac70a49d39096 0x5ac08c80d31832 0xcc484f514b82d2 0x5b4839509f92ba) (w 0x242484f80d3009e 0x271c043807513a6 0x274e425886f12ba 0x71a839c3bb1c29)) (q (w 0x1b0a84fc58520ee 0xd6c1c0852b18ba 0x60484f89a50362 0xcac70a83bb1d1e) (w 0x2440478bd512fa 0x41ca84fc89103aa 0x427c22190738782 0xc45ea80d5011e))) (q (q (w 0x274c3dc80370292 0x212c437895d01ee 0x397c70a49d39122 0x23c83984430846) (w 0x17a462e8f8097ab 0x41dc1ad4e5f9122 0x1734361838101f2 0x416c0f585291cbe)) (q (w 0x4642118e8f1d8a 0xcac06889091c2a 0x2448398bd5063e 0xd6e448897d011e) (w 0x108c70a832b1f81 0xd6c8a581e7084e 0x41cc225435b9122 0x385408c8c828d87))))) (q (q (q (q (w 0x2f5636180cd0656 0x23c213912b1831 0x22444e9835b17aa 0x864107886f1096) (w 0x257432a88b7042a 0x3f2c0f3435b9942 0xc9404784271832 0x46487e8e148cab)) (q (w 0x13c82c49d38caa 0x41cc4e9817703ce 0x438c70a49d38caa 0x41cc08c81df17ab) (w 0x3448568e149907 0x274c6418177009e 0x212c448865520e6 0x80445b8219041e))) (q (q (w 0x19561ad8ca112ba 0x5dc0278cc71c29 0x4645ea49d3a0e6 0x32b483989d303ae) (w 0x864107884b1122 0x19541ad8ca112ba 0x68406087b893a7 0x212a5eac20500ea)) (q (w 0x2f544488225016a 0x19544e988b7040a 0x451c102465586b6 0x212c44882010342) (w 0x8541158221116e 0xd6e1ad865510de 0x26ca32ac66d1211 0x19524e9c35b0bea)))) (q (q (q (w 0x39c2fa4bd5863e 0x3740f284489907 0x16042fa84a717aa 0x15c45fe90d913c2) (w 0xd6c4d988df0bee 0x4c20f2c9c712fa 0x127c3368bd591e2 0x25f44e385f50ba2)) (q (w 0x84445b835b1366 0x328643781e51096 0x1ee272fc32d01cd 0x38547338ee918da) (w 0x274c2e8849f1cbe 0x271c65089e114aa 0x22dc1ad89b312fa 0x21bc0f2884b0422))) (q (q (w 0x7961ad89b30bee 0x25f44e380b5154d 0x435445b835b1366 0x794448821d1096) (w 0x45240bb41e590de 0x28d426e80570176 0x82c45b844706f6 0xcb442590731c2a)) (q (w 0x22443448331064e 0x15cc2e888bd09a2 0x25f44e385f70bea 0x7941ad89b314be) (w 0x328605c8d8e954f 0x19b46c7cba30261 0x17dc52f85f5117a 0x27841ad89b3138e)))))) (q (q (q (q (q (w 0x276a7c0c1e5154e 0x78c2fa4fc18cd2 0x212c0bb820b1122 0x22dc0f2832b0532) (w 0x26cc223844b1f02 0x384c32a41e386b6 0x108c32ac8910416 0x111c16981e31c2a)) (q (w 0x2a9c4f084330896 0x22420f1cf81116e 0xc9446f884b0416 0x25f44e3857320e6) (w 0x3f2e0f2835b1366 0x224410580dd1095 0x3f2c22482d9084e 0x41cc7c088b702ea))) (q (q (w 0x26cc2fb81e503c6 0x5c42fb417586b6 0x5d40f2835b1366 0x2784219865482e3) (w 0x112c7c088b7154e 0x349c57e417582e2 0xb4c0ba8cc71c2a 0x271c0b8844b088e)) (q (w 0x7941ad89b312fa 0x88c761889082e3 0xd6c4d9897d138e 0x5d6425817112ba) (w 0x4524037816f0bed 0x26cc05a8203040a 0x44f20b7c17506b6 0x271c0b788b7041a)))) (q (q (q (w 0x25741ad89b312fa 0xe8c493416f82e2 0x78e0078ede82eb 0x28c20b7c16f13a5) (w 0x17440f2c5f7093e 0xd6c4d9897d138e 0x8a44258213116e 0x5bc437821f1122)) (q (w 0x26cc2fa817112ba 0x3dc3dc416f86b6 0xd6e13e840882e3 0x253a32ac1bd1e65) (w 0xb6406e49d3851e 0x20cc05e823c954f 0x349e108885c95fb 0x3c943518aaf1809))) (q (q (w 0x54c0a788ca9dbf 0x3f2e7b181fa9f03 0x2d9282cc66f1359 0x2d9283bc3410312) (w 0x2a8c29e509f8682 0x4356279858ea15b 0x2a9a86cc3750e29 0x2d046f34aa785a6)) (q (w 0x438e73f88b89683 0x163a87ec31d0261 0x2c77a47d38fa6 0x1cc7814ef58022) (w 0xad206bc4dd01ae 0xb2c4f984b91e32 0xadc05e8eda8597 0x37ec6514edb8566))))) (q (q (q (q (w 0x18e46684dfb969e 0x1a24618868b0cba 0x350437e4cd1969e 0x44b42884d418c76) (w 0x27cc05e80809e07 0x4c2040c4b71886 0x12846514f198602 0x38047118d5ea257)) (q (w 0x15865a78ca30ac2 0x312615a807f1891 0x8fe34f823f0c01 0x180642e812b1221) (w 0xb0616482c107b1 0x334a164cd031b99 0x2aac0fa4d038ba6 0x167c27681830a76))) (q (q (w 0xe42555c4cd1a9e 0x5c00c4d4f8682 0x1b444b24dcd8026 0xace62482b29c47) (w 0x197c74486bb0ab9 0x6743e98a3c8abb 0x44b67f88f409893 0x37f289ecabd0e29)) (q (w 0x12343888dfd999a 0x334431c86ef0d02 0xc047a046ef8da2 0x2c6c523471189ae) (w 0x43ac2fb9014a28f 0x26c38884dca02b 0x39fc2789015228e 0x328c1268da50606)))) (q (q (q (w 0xb2c36983bf0732 0x1b4466886830cba 0x1c4635e86ef0dfa 0x137439a8e370971) (w 0x31405a83329b4b 0xefc38a87111b4a 0x93435e86fd06ea 0x197c3688cd10da6)) (q (w 0xcce37786830cba 0x3d02388c0c51e81 0x12e40038da59b2e 0x543e04e3789ba) (w 0x4c418e80bd2297 0x197c7a4803b1e7e 0x197465186d119a2 0x197416586d31c6e))) (q (q (w 0x1a0c19986d119a2 0x3502199c6cf0dde 0x3d2400a8ad30e16 0x11dc35d8d408ddf) (w 0x1f047a485110016 0x2cd426e84b70dde 0xccc36787110da2 0x11dc55e8c8a8ddf)) (q (w 0xadc3888da49917 0x322c31c86fd16d2 0x1b4c7a48249036a 0x1b3c3688333166a) (w 0x14d2388c6ef0d7a 0x137c1bd803f0b2e 0x30423b8abd227a 0x1af43888ee918d2)))))))) (q (q (q (q (q (q (q (w 0x1b4459a8f490dde 0x165e36783331976 0x44b2377ce0519f1 0xdd415b86fd0d02) (w 0x1c547a4800b1a7a 0x1c4632f86bb1a82 0xdec12485030a69 0x3504388914b0a6b)) (q (w 0x2af425b86bb0e2a 0x197c369848d08ee 0x3d243688b350dde 0x5418e8f408e23) (w 0x197c7a48a230f82 0x448a54a238d16 0x3d24511870b1a82 0x1cd4081470b8cbe))) (q (q (w 0x26c8a34a238b22 0x168a511ca2309ba 0x9242858c43096e 0x13c40ac90151446) (w 0xddc1ba83bf0e2a 0x1af437e839906da 0x3c0c34583030e16 0x39fc388846d0c72)) (q (w 0x2cd4377865f0b2e 0x1b3436986d10666 0x1b3c6648f490d9e 0x41e47af89348667) (w 0x165e18b8e2889e3 0x1bbe09382131541 0x2f9a14dc29b0c81 0x1dcc155470b874e)))) (q (q (q (w 0xaf403584bd0966 0xf6c1eb8f4d0b1e 0x201440187310fae 0x3092035c19d0d32) (w 0x17c44c342ab8426 0x2a742d285b90a96 0x330443044bd9276 0x1c46111821d129a)) (q (w 0x1dce057804901b5 0x24ee5358f9f1f31 0x17da511cc1b1e0d 0x8844c385f51cbe) (w 0x234444183c110c2 0x342c605844b082a 0x144c4b283312066 0x3ec456c8a6a97cf))) (q (q (w 0x3c845354c8b9ce6 0x33464538ad91ce6 0x2f9c4a68513041a 0x18bc692858099f3) (w 0x3f0c2fb843711be 0x229a692c98b12ca 0x8b410d88611916 0x25342898d25130e)) (q (w 0x33e44304c8b97ce 0x25346458883043e 0xed40144be797ce 0x302c18f84d29917) (w 0x372269cbe71322 0x304c14e8c110132 0x261c5ef8209114e 0x112420a88830442))))) (q (q (q (q (w 0xcac22583c110c2 0x322c81984d311a2 0x29ac05680d297cf 0x2f9c0db81b30132) (w 0x8244c388a71826 0xa7444188610442 0x112422584150782 0x134c468832b17be)) (q (w 0x2182269cc8b2066 0x144c10f820d19a2 0x3f7a5f3c4d3129a 0x3f244534c138baa) (w 0x134c4a68d5919a3 0x33e40d28cd099f3 0x220c269894d0a26 0x7f47ca44d397ce))) (q (q (w 0x8944418219114e 0x134c4c39045107a 0xa420a83ea83fb 0x29ac03a80771dca) (w 0x8644538ad703fa 0x8bc4a682251106 0x134c4c39045107a 0x2ad40eb8cfe83fb)) (q (w 0x8140d2802f0052 0x229c0fe81430402 0x411410c894d1106 0x20f44c3822f044a) (w 0x3e1c2fa41fd89a6 0x7f42fb81c903fa 0x82c51a88a6930f 0x134c41e89871106)))) (q (q (q (w 0x6947b98582930f 0x253410888a71916 0x218410e88830452 0x160e269883d130e) (w 0x8444419057114d 0xef4430901b043a 0x134c41e898b078a 0x111c14b83b50052)) (q (w 0x6dc1f549878892 0xa42c18ad914d6 0x220c7cf83ea956b 0x406c55a88a70416) (w 0x134c41e898b181e 0xa5c1da80290b06 0x261e4c38449088e 0x229c1008e6702b5))) (q (q (w 0x218444182111f3e 0x111c4c383bb0e22 0xa42c184d3107a 0x2b145354711876a) (w 0x874453886115b2 0x1c4420a88830416 0x134c41e83b50052 0x3f1443045838b06)) (q (w 0x160c4a682290446 0x2594269883d03fa 0x52453841fd9316 0xf0462f44d38096) (w 0x1bec1bc83c88b07 0x1c4601b80da8df7 0x401241ec9ff03ed 0xa5c06e4861883a)))))) (q (q (q (q (q (w 0x12ae01f84aa930f 0xab420983131c4d 0x104420988d093ff 0x2ad6172838e94e3) (w 0xe617e803905f1 0x137426f84b51b71 0x317e52f8a8c97cf 0x20ca2c6c5ad0b19)) (q (w 0x7dc4534c8b84e2 0x94435e8e5a914f 0x60c0d988a699a3 0x3eec79348a783fa) (w 0xb2c17f4cf991a2 0x1a2c3fc84da8597 0x26c25c82cb05e2 0x3ccc6d788a7037a))) (q (q (w 0x106c32e800f0696 0xf9a67fc65f19f2 0x292453583370562 0x3eba692c25904e2) (w 0xbfa6a0c3011066 0x122c061862b0d02 0x34946a082b114d6 0x197c67c841b19fe)) (q (w 0x106c6444cff8dc6 0x1e8450082ad19f2 0x1e743a88a9b19fe 0x32260fe83a3087e) (w 0x349620d8c370e25 0x32246928e3f19f1 0xa47e9899119fe 0x10fc3ce8a9b0ea2)))) (q (q (q (w 0x1fbc48b81fd0746 0x32267eb8a8c922f 0x30240dd86290595 0x105c22442cb818a) (w 0x245c4a683211813 0x245e0148fd31322 0x245c1818c090051 0xb2e32e82ca99ff)) (q (w 0xbdc314c62909c1 0x36247f481789a4b 0x6f46f285291a4a 0x2c1c535893b1566) (w 0x9345908fd31322 0xb2c014841b0e2a 0xde41bb87150e6a 0x106c2c98e3b16d2))) (q (q (w 0x26441e58b4b19f2 0x1a2a165c0291fa6 0x36d440843cb8c4a 0xe040bb87550d42) (w 0xfa455980f1114e 0x93420d834b1fd2 0x3140618cf914d6 0xbfc6c482ad0136)) (q (w 0x2aec16583cb05f2 0x3f4c4c886e31642 0x106c2f142cb8052 0x423423b8ca30a56) (w 0x18d46c286230be2 0x1a2c64486891e4e 0x262c4b282cb1a06 0x1b8c0148fd31322))))) (q (q (q (q (w 0xb2e67f89170606 0x1fba143c28719cd 0x15ac37e42cb8596 0xb2c21c89948703) (w 0x10e630b8b848597 0x14ae43088091275 0x14ac441840b0979 0x253455d8c8b097b)) (q (w 0x7f47dd831d0642 0x1b8c0148fd31322 0x1ba450191288bc7 0x29c4316894d1576) (w 0x178c7138dad0d16 0x264401481fd12ca 0x178e4cb86e31fa6 0x18b4315848b0979))) (q (q (w 0x10fc3d08a010dd2 0xc84178894d1576 0xa41818fbb063a 0x1b8c7e9899103fa) (w 0x2aec5028c2c897b 0x204637181fd129a 0xfa41cc8dcf114d 0x26c4088a7115d2)) (q (w 0x265c0148fd31322 0x204431282fe9023 0x18b4793852b1106 0x264411a8a6b0696) (w 0x1a2c15880291fa6 0x3f4c4c88f2711a2 0x178c25e8029055a 0xb2c4cb84391dfe)))) (q (q (q (w 0x281a014c6050fde 0x1a2434183030c5a 0x134434083808597 0xe0669e86bd1cfa) (w 0x112139c2730c55 0x23ac71d40298052 0x10e60618f90808b 0x2982014c7710051)) (q (w 0x12f648d8abf0b72 0x14ae20e84191c41 0x381c79886e51bcd 0x2aa43ec8785026e) (w 0x178e27987d51002 0x20c23b8c46b2255 0x20463b88ca30c46 0x150636d854108a1))) (q (q (w 0x2e82418cdfd0919 0x132c26c48618da2 0x1b3c3118811114f 0x2ffc3b888611062) (w 0x15342a787b29023 0x1e744068c348f67 0x111c14b901a90c3 0xdc5b348d18892)) (q (w 0x236c36a8ac691d7 0x19bc49049178562 0x80a4b2c9231277 0x2b9a4c5c0c5170e) (w 0x122c49d49979de2 0x365a49dc92311e2 0x3ada502c0c51b32 0x137c26e8a0500fe))))))) (q (q (q (q (q (q (w 0x24ee49d898b018a 0x17da2c6c1930b19 0x335c100498b9906 0x281e7168200940b) (w 0x74161836916e5 0x10fc0718165050a 0x4442142c1f902ce 0x10f421d83070616)) (q (w 0x13942738acc86d3 0x137c24f88bc94e3 0xa1421d449f89ba 0x27c64f8843a850b) (w 0x17da55dd0e5129d 0x17d405b849f893e 0x277c2d7888c958f 0x14f47d588a8960f))) (q (q (w 0xe8c4964b678bda 0x31644934b73928a 0x20444834b87916e 0x2b1c2fa90ab1516) (w 0x2b1e19889069023 0x249c45b816f1af5 0x268c0ce89409743 0x320e81c8950986b)) (q (w 0x4162644c1551bd5 0x1672673c9af0daa 0x1a7434d83e90c06 0x1c3c33346038d9a) (w 0x41644d7469b85b6 0x19a46c28b4299f3 0x26bc82c89af1662 0x2d0e16682db05a6)))) (q (q (q (w 0x4c43348d85167d 0x254259fc9af0ce2 0x1a5267fc3f90892 0x1e3c400881d0c8a) (w 0xd0467f83d50f26 0x1a8c598913f126e 0xb3c3628a4f136e 0x246c59f82a305a2)) (q (w 0x94436786dd136a 0x2d0c4d78ce71366 0x26c2322c9af20b2 0x26bc5988669062e) (w 0x36841ea46458c8a 0x434a362c791103e 0xc746d64a4f9502 0x2d0e5518f30967f))) (q (q (w 0x155c0958ce78a7a 0x141c301823e99ff 0x29ba692c017037a 0x264a537d0d30312) (w 0x3d8c0fa4d4195ea 0x366636789e69b0b 0x4dc6a04da18746 0xe2c1e9843a9a83)) (q (w 0x22421e9c27d0506 0x1b404c4db58312 0x373e06d80dd1b73 0x23426b5c0f71ad5) (w 0x10841f58c5d16d2 0x3145d04de5834a 0x3f607e81c29bfb 0x70e223836d11a1))))) (q (q (q (q (w 0x38a61d082131199 0x5dc0bd84a717ed 0x38de0d481e697ef 0x38ee09b8f631af5) (w 0x14ea72fc31702b9 0xc7434b4c85990a 0x22ac1098c829ccf 0x253273ed0eb10ca)) (q (w 0x41f44d8494d93a6 0x3ade09f89aa93a7 0x1a5a43cc87911f9 0x154470648fd8d12) (w 0x3bfe192844a9dcb 0x3c0e1488b691bb9 0x346a790c31f0895 0x4ac29e4d1b93a6))) (q (q (w 0x29a27c3c5531ee7 0x1a2a60ac0c5182a 0x78c5344f919d96 0x37427cacdd5063e) (w 0x137439a8cc5099a 0xbfc77b837307d2 0x331620b89ff1cb6 0x138622b845909c1)) (q (w 0x289a527ca4f1871 0x2a3213bc27720ea 0x17dc54a85f5165a 0x1a441844a279e92) (w 0x2bbc40f83d71e9a 0x28f40ce87530f22 0x17246b443098b56 0x18ee31d8e829f3f)))) (q (q (q (w 0x2fe27d5c31d1e4d 0x94471f4bf98376 0x3ebe2e08c029c7f 0x37466e88e3f0cc9) (w 0x44f27ddc41f1c29 0x81a35dc46d0d76 0x13f459d4fc58182 0x54410344fd88da)) (q (w 0x81a59dc1bb017e 0x184c8464fc99ad6 0x2bfe8348afe9fa7 0x9da7ebd0171969) (w 0x13b45db427784d6 0xcac1e08442976f 0x228410588389fbf 0x1f9a7f4c82d10fe))) (q (q (w 0x401670f8e731bc6 0x334a80ac2390665 0x4c0f14cd38b92 0xabe1578ca083c7) (w 0x1aea650c00d0f81 0x105447646bb88ea 0x3c2e3698f0a91db 0x2ffa27ec47509f9)) (q (w 0x3d245fd4bff9e92 0x12365a7848c97f7 0x115c80c4ccd999a 0x95e12b8ef4a033) (w 0xa1a119c2331a5d 0x1b5c69242878c12 0x11612880449a4b 0x150267fc3a719fd)))))) (q (q (q (q (q (w 0x374433145418da2 0x2bfe0038afe8cc7 0x14d2697c0c51db1 0x114c075437d86fa) (w 0x14d629b8b6681d7 0x2aaa409c4531025 0x2d426e4aab89a2 0x32860098ca096cf)) (q (w 0x1235dc4690d75 0xd4c69240058dc6 0xdf6234837c9a4b 0xe02234c3151dc5) (w 0xeec0054381877e 0xb6c5b043bf8782 0x180e301869e9ba3 0x1a7a76ccacb0261))) (q (q (w 0x14ea11fc23f08ba 0x1544507445d975a 0x6fe0df8c3a975b 0x22aa5d7cbaf1139) (w 0x3a2539c8a114e6 0x3f4261dc061004a 0x331c4684ee38606 0x156c1108a609deb)) (q (w 0x64c4434fd18b72 0x23de21288f6a073 0x41161898bc90891 0x410e20b8ad12085) (w 0x24da08ec06d0239 0x43244325057a1e6 0x10844855059a07a 0x41d603a81c6a0d3)))) (q (q (q (w 0x22e283cd13112bd 0x2dcc4874baf975e 0x256c1d189e296e7 0xe8c69a507d924a) (w 0x4326505910aa11b 0x2c4443e840b128d 0x1ade35b8e86a1cb 0x397a743c271172d)) (q (w 0x2bf41804e5f863a 0x43ae0618b4695fb 0x37ce2cf8df30b45 0x3d94879ccc72055) (w 0x10361b1840ca217 0x11e426e809b1f95 0x3b842fb4fcb89b2 0x1fd22f2c5e516ce))) (q (q (w 0x6d446547f5896e 0x2e345cb41b98372 0x265e4cb81bb018a 0x32ec4cb81b914d1) (w 0xe44551853e8373 0x3b867a48fc2932f 0xbfc0f180410475 0x22c27a4c0c51596)) (q (w 0x3c62888c921026e 0x3ba12fc25904be 0x14a447d405580aa 0x2544111884081df) (w 0x8120a6c14d110e 0x2902017c143005e 0x1240bc48fba1be 0x19c15d8232a257))))) (q (q (q (q (w 0x2ee215dc3d707aa 0x3d9250fc47d143e 0xc6c71748fb91f6 0x1dcc3cd512d862a) (w 0xa7c3458b0aa263 0x39868968e60a27b 0x3cc60984b913f9 0x6a40078ec107d2)) (q (w 0x39f2609cf8921ce 0x44f4717513f8892 0x1044209831f1e42 0x400c1348e80a27b) (w 0x439c20c912d1b12 0x304c89f513da27a 0x3a046c580a90f36 0xdc40f340a9a27a))) (q (q (w 0x6b4158808707ca 0x44f61918b0a9827 0x104c71740a98152 0xc7c86f84490822) (w 0x17d452f88bc8827 0x398289fc9fd0bee 0x32d2730c0a9049a 0x104c45288af1022)) (q (w 0x43c71b44138152 0x44b47178e6b011e 0x19a445a4e37a006 0x358c3338e6b8d12) (w 0x304c89882511166 0x400c0548e37227a 0x1a4a609ce610826 0x22944578be300a2)))) (q (q (q (w 0x1a4c6be91308d27 0x400c4048119227a 0x2bc0248d508d27 0x44b47178f390f36) (w 0x400c60988090d26 0x2a60548e610826 0x44e2057c8df1a11 0x286c29f4413945e)) (q (w 0x20261a088768d27 0x1bac43bc54b0bed 0x1e5c4118a0116f2 0x1b3c45c85a5116e) (w 0x229454688bb0daa 0x10447524c13915e 0xe645d7844b088e 0x35f619087ae9aa3))) (q (q (w 0x1a24316865316d9 0x13cc5874b6d8d16 0x22846be8b6c9c6f 0x227c6a88c130816) (w 0x1b3c45c8b791012 0x227436a88b71616 0x2fcc45485a50dba 0x174443a8a8d1176)) (q (w 0x2db674088af114a 0x289a609c18d10d1 0x328a6a8c69708ae 0x35466a885c10ba6) (w 0xf042b980551519 0x173c2eb824d049e 0x2ea44ee40558ba6 0x1c4a5d4c9591246))))))))) (q (q (q (q (q (q (q (q (w 0xb2a6bec6d70d8e 0xddc0bc4e618746 0x3f41f3500382fe 0x3d7443e40fd87d6) (w 0x25545464f5d8316 0x2204546512d9296 0x24d2898c5d71112 0x22327a1cf431eba)) (q (w 0x36a7aec8470416 0x14c6e74db99b72 0x332c0fa40538656 0x2204106894a9997) (w 0x44e67d581309b9f 0x2f4289ec55710c1 0x1d4c3c88f31192a 0x253a64ac7550e5a))) (q (q (w 0x24628a3c8630742 0x16c4314fdd9fba 0x16e4c2894f134e 0x261645a820d111d) (w 0x107c38b865f2169 0x452c36e8d50a297 0x11ec3b68736a297 0x14641af8047021a)) (q (w 0x3b43a0816502ce 0x155c0fc8ce50eaa 0x843a08166808f 0x23340fc80470eaa) (w 0x861d38557024e 0x325a023c37921b1 0x3b6279828f15e2 0xd7e4da822f1099)))) (q (q (q (w 0xfa41f5834d11a1 0x1d061de8e568a33 0x1f1454d8b6b0a75 0xb16162847695e3) (w 0x2172275c5d909d5 0x2dae4288865044e 0x3d4a672c21f110d 0x22aa72bc37505b6)) (q (w 0x365a86cc91b16ca 0x45360628301171a 0x4c28a7c4990a39 0x454e344915185e6) (w 0x31928aac5d10be9 0x4f46874c659886 0x3bb47d380831c3a 0x343e06181308107))) (q (q (w 0x455e10081a11195 0x34ca800c4112001 0x85c45a4d338542 0x349a8acc95b1092) (w 0x25544a588391f86 0x20ec4218fc29a4f 0x349c10982171056 0x3d32693cfe91482)) (q (w 0x379a7a6c4f30bc6 0x50c0ff515b8d46 0x19a44ac515d815a 0x2894465515f92b6) (w 0x441c0984a25876a 0x1044ab90ef0ce6 0x232c0588a250916 0x427473e4a25876a))))) (q (q (q (q (w 0x9b413b5161876a 0x13cc0ce858e84ef 0xed436e8a46a2c7 0x1d441558c12a2cb) (w 0x20b421f8e810f3a 0x2da41d981830362 0xbfc181839916a6 0xd2477883968557)) (q (w 0x399c12b4b5384da 0xbfc41982ad16a6 0xaac13686dd0186 0x1b74061826d1676) (w 0x26ec33789be84db 0x9b43f742ab8dba 0x4c2136c6dd0556 0x459413682aba0b6))) (q (q (w 0x2cee41084dc84db 0x2c485a91071e81 0x9b436e82770dba 0x190c25285f684db) (w 0xa6c21c89ec84ef 0x3d0214dc6d30c82 0x1b4c75886431d5a 0x190613680070dba)) (q (w 0x1b4c320803b08a1 0xee13686dd0536 0x20fc4268707109d 0xed484e8a408537) (w 0x1a0c26684b88c83 0xec136800718d2 0x84c45c403ba16a 0x132c634426d90e2)))) (q (q (q (w 0x213e0038ae08e0f 0x15fa570c3b31fc1 0x3514021811b0902 0x3ee4005826b09a6) (w 0x427465a8eb715c2 0x190405880490dbe 0x10e0a486d3076a 0x25416f84d103d9)) (q (w 0x10e021916084d7 0xb7e00380bd1d9d 0x1a2c0038dab1d3d 0x2e2c01c82cd056e) (w 0x2222240cae90642 0x447c87344d1841a 0x134445744d3996a 0xed426944d192aa))) (q (q (w 0x17dc7008b0289a7 0x2436e8c9914be 0x32d426984d121ce 0x8343e744d3876a) (w 0x34408457f944a 0x15fc00988108c83 0x439c65a84d30c82 0x134e1da84d11fd2)) (q (w 0x2224416913f1655 0x21d42198cb521e2 0xa4c00282788aff 0x1e9438042938066) (w 0x17d2320c7cd0f8a 0x3b52380c5f72232 0x51c10049558642 0x37841158018944b)))))) (q (q (q (q (q (w 0x2bd2570c14f02a6 0x109c00a4b03818a 0x414c4d64b538846 0x54e0a9820498d3) (w 0x1122103c123040d 0x1b6c0144a239446 0x33dc14f8e209933 0x1a2c769844b1816)) (q (w 0x351671a8ff099ef 0x23c460b8f490405 0x8dc5cf4de1818a 0x9bc4ea42379172) (w 0x96a5cfc66f05f2 0x38d60fc81f5013e 0x1ee2733c66913c1 0x2422767c0bf0172))) (q (q (w 0xa6422549099ed6 0x5ec25380571de3 0x122c3dc4f4982ee 0x35341d38c528917) (w 0xddc0f34c53824e 0x3dae20a8d0a9a9b 0x54a5c3c021170d 0x2fcc2fa4fb98182)) (q (w 0x2d8c2a889e69fc3 0x427636d8992a0a7 0x492878c1e10301 0x30c59b4125a292) (w 0x2b560d18ad4966f 0x4964848e1d024a 0x44660d98a691211 0x57a6ccc5511b31)))) (q (q (q (w 0x242485f8b0d0db6 0x458621e895ca293 0x452267bc32119ed 0x1d448482b1001e) (w 0x80c8a45167836e 0x2424158800f017a 0x37241f75149a2ce 0x45243dc80f712fa)) (q (w 0x7e461d81f4a2cf 0x188c5494c3b92f6 0x30ec45b8ba311e2 0x1d4454d838f071a) (w 0x3ccc1d1843b0f3a 0x38544f3895d06ba 0x3eac36789272152 0x42fc33489e10dba))) (q (q (w 0x459c1568ebb07e2 0x45243dc8dc901ee 0x48c0b7890912fa 0x30ee47589db07a2) (w 0x2782854c3a7071d 0x276c70a86691f56 0x38528a4c909055a 0x19a44f08fab062e)) (q (w 0x40828b3c90913b6 0x2782869d0d31502 0x189c26f51699f82 0xbfc7c884de8c4f) (w 0x45828b5c3211f23 0x3dca8b0c3030642 0x106c7dd4f738aae 0xfe4224895c9f77))))) (q (q (q (q (w 0x1d4c3c883d907e2 0x3140fb88b6a2db 0x127c8b7c9090136 0x1e5439789c70bea) (w 0x2e1c45b517187b2 0x26c06289930cd6 0x17dc24f8d090a96 0xddc4f388df1eb2)) (q (w 0x278470a886f077a 0xc8418c8e1320e6 0x111c7c488910626 0x45c41f884030892) (w 0x271c21983b5124e 0x45c25c3c90912fa 0x2e1e5c3895d07f2 0x35068b78d4103e9))) (q (q (w 0x24241908bdb1c25 0x2f6e2198b871366 0x3d665ed916d22dd 0x2adc839cc0b1c29) (w 0x3d6417f826922db 0x45ba7accbdb1212 0x10c43ca8bc90e5e 0x100c2248c0b07b2)) (q (w 0x1bfc1e88f591122 0x2f6e85f8bdb1212 0x279a7acc67f13c1 0x42fc73d826f02ea) (w 0x2020bac90905a2 0x20648482b700e2 0x12ec16386470c15 0x31042d58d570e12)))) (q (q (q (w 0x2692163c43b0506 0x19dc0ba82c70102 0x10ec17f82fd1eb2 0x1f5c3ce881d22de) (w 0xf643ca878f0e5e 0x25746ad83f90606 0x23945c389b317b6 0x42fa040c3d11212)) (q (w 0x24243458ed50c4a 0xb1e31382fe82eb 0x1cbc48490bf22de 0x12ec8b089088977) (w 0xf643ca878f0f3a 0x191e09589928977 0x1b744f38e61124d 0x1c6485f86a10d7a))) (q (q (w 0x11e47c3886e970f 0x18bc47881251366 0x1d443e28d41116e 0x264c6d0843f0f3a) (w 0x42fc36e86db124e 0xc0c190895d162a 0xf4448484bb02ea 0x1c62040c08113d2)) (q (w 0x92c14a44bb97c6 0x2f6e0409168852b 0x384c4488ab70d85 0x83c10c886f12ba) (w 0x1b0e48482150436 0x106c2168db51285 0x8d41a587b89ab7 0xfac1f490bf2292))))))) (q (q (q (q (q (q (w 0x42fa6d0c9091642 0x1b744934db5a292 0xe8c7da4e13826e 0x16a424886ae9eb3) (w 0x34ac55690c30b4e 0x1a2c4f3862d0aa2 0x1abe361897b1862 0x414a361c3210895)) (q (w 0x137a556c6170d9e 0x37f27c3c2ff1d96 0x1ee26fec9090136 0x16944d2876515a6) (w 0x2c546cc8d011aba 0xc8436d895d1326 0x19a40628c8b13c2 0x24240e489db217e))) (q (q (w 0x2a823b2c3d10606 0x249c36d895d0c8e 0xc04586832104b2 0x42fc33480c513c2) (w 0xc0c0b7890913b6 0x2244092864790de 0x5bc5ed82a30eca 0x122e24584de8ecb)) (q (w 0x42fc0628ae70366 0x2a864848c3b15ca 0x22440928f2f1be1 0x60c5738c890326) (w 0x242455089430eca 0x3143dc9145217e 0x60c57388eb217e 0x242455089430eca)))) (q (q (q (w 0x4f45c98646824b 0x24245738125001e 0x2a844a187650306 0x9bc7c889e0824b) (w 0xbfc4ed90bf0cd2 0x4960928909018a 0x1fc1378bf102bd 0x8d40078e9f017a)) (q (w 0xb3416781e68c8f 0x191c3dc82b7021e 0x250c04081891122 0x49445b816f1876) (w 0x278448490bf046a 0x191e15189db0cd2 0x269469686350d19 0xb44167819d03de))) (q (q (w 0x250c15b8081059a 0xa8c0b7897d138e 0x1d942958da08ecb 0x49445b89c7021e) (w 0x276c33489e11f56 0x242485f82350f72 0x366463f8ee48ecb 0x279c36d8993026e)) (q (w 0x27a4618892709da 0x44479986dd0206 0x22dc0b78db50696 0x276c33489e1024a) (w 0x42fc11a87b90c8e 0x4463b288911212 0x4444a181890101 0x22dc0b787651122))))) (q (q (q (q (w 0x276c33489e1024a 0x2422040c9f30546 0x276c33489e1058e 0x1c2c4934111a17e) (w 0x11e450086dd0c56 0xbdc0fc852d0eaa 0x30c44f381110136 0x17a40b78e9b0252)) (q (w 0x27843028125116e 0x42fc43789db0cd2 0x42fc040909d1212 0x2041e582f88103) (w 0x276c85f866913c2 0x1abc27d40819212 0x14f428a84c30922 0x27845568e070bde))) (q (q (w 0x2aa43ef89db0cd2 0x4dc3aa87511402 0x264c36e89271a82 0x8d43dc80df0db6) (w 0x22dc0b789c512f6 0x2040f18183024a 0x2b7a040d0bf1212 0xfc47dd84191f9e)) (q (w 0x459c126830302de 0x2784190895d217e 0x20448489db0cd2 0xfa41a5848a8223) (w 0x36646b082f30222 0x1b7436d88db1326 0x20485f91671212 0x122e55690be858f)))) (q (q (q (w 0x2f40618daf0f71 0x2424245811105e6 0x2aa482f41118102 0x60c16344fb8eaa) (w 0x384c08884fb03ea 0x5bc24586db1326 0x44685f8125116e 0xfe456f85b114e1)) (q (w 0x14946dd84de858f 0x269416389e91ab6 0x7d44fd8e350306 0x27144bd88e509f6) (w 0x2574181816f138e 0x2424191884b0642 0x27846cc81111286 0x459c70989db0cd2))) (q (q (w 0x42fc09288b70102 0x2e1c340862a858f 0x14f42f784790b4a 0xfe455487df13d2) (w 0x29643aa875107e2 0xb1c04d82f503f2 0x22dc0b78d991c26 0x459c3028303024a)) (q (w 0x2784190895d217e 0x20448489db0cd2 0x42fc84e81111286 0x44630b8b628103) (w 0x3f044f083d102e9 0x1e741b58724824b 0x1d4418583071402 0x1e0458d884b0eaa)))))) (q (q (q (q (q (w 0xe8c04d80b71bfa 0x1b744938f87026e 0x2c8431687b901be 0x2714472868b046a) (w 0x279c092894302de 0x399c48481111862 0x78c0b8412593b6 0xbdc10282031212)) (q (w 0x24241388125116e 0x49445b89091596 0x49445b8909146e 0xb3488c82b6824b) (w 0xbfc17c8e9f1d9e 0x2424092895d0892 0x38541668aca82e3 0x1124605817104d2))) (q (q (w 0x5c6092895d1212 0x6244a182ad1e05 0x5d60c18909138e 0xbf40ba916d1121) (w 0x1e0c3978ba10136 0x112c1cc8f6f154a 0x24240b7825904d2 0x4440b888b7026e)) (q (w 0x4944ae83b5124e 0x494839895c8223 0x5c4166844882e3 0x44417c812512ba) (w 0x36d415b41259212 0x3a7c17c824d0496 0x44609289090222 0x44448483211ccd)))) (q (q (q (w 0x310c534412593b6 0x199c73a89e682e3 0x289c2fa854b0d9e 0x459c4f082510bee) (w 0x26cc0b7897d0cd2 0x257408889db0102 0x20636e8927024a 0x42fa088c6811fe1)) (q (w 0x19745fd40818102 0x80a0b7c46b024b 0x1b6c609411d823a 0x32a40c98a5c82eb) (w 0x21aa11ac3f90b5e 0x17ca163c86d0cd2 0x1cc41c4436b8bae 0x289a1c4c3410f0a))) (q (q (w 0x34dc42b448b90be 0x215401f8a308a2b 0x3e9c059820501ee 0x2b32292c51515aa) (w 0x2daa296c5a70b52 0x219481d84330a4a 0x393442a45258056 0x370a2f9cfb119d6)) (q (w 0x28c2323c1a50842 0x202357c47708fa 0x413c79a46d78dae 0xb1e68582c68e17) (w 0x34dc42b831f19c5 0x2154053820300f6 0x311a392cceb10be 0x40f43928765829e))))) (q (q (q (q (w 0x1c96432852510ba 0xc64189902f2085 0x1ee620b8c090642 0x212e19084171cb5) (w 0x105c56884e11989 0x212c61b82f305e2 0x112419083192086 0xab471f484b882e)) (q (w 0x1ee61da87b91096 0x212e3dc901f120d 0xb5c1f3869d0e25 0x105c568844911a2) (w 0x26d216bc84b04a2 0x1a7645c884d0432 0x212e3758a131919 0x303a42bc7b92125))) (q (q (w 0x2492022c447008a 0x2492437c86d0256 0x17046fd48919b1a 0x21940958efc916f) (w 0x17bc37689b491a3 0x18ac50087df0c5a 0x11e43aa875104b2 0x416462c8c77154a)) (q (w 0xed442b804491cb 0x111a022c7b9082e 0x105c16b80450ff6 0xb5e0938174808b) (w 0x3f5220bc6d50101 0x197438c47b98c2a 0x15ec5f447fb8ba6 0x17042ce48578bee)))) (q (q (q (w 0x249e64a81f49213 0x128632184a108a1 0x215a4a1c5c11531 0x71410142d985b2) (w 0x13cc4cb4857982e 0xfec19e83d692bb 0xfee3668080867b 0x3d42226c44d1ec9)) (q (w 0x133426c42d785ae 0x3cda4bdcb610d9b 0x44fc426497d8cd2 0x83c1058871136a) (w 0x264e44989cb0412 0x265e86a84ad1f95 0x1d4c577841709e6 0x2654494813718ee))) (q (q (w 0x1d1c4ea86db0dba 0x6f445c89a71326 0x1d1e0c181b30352 0x1f724d2cc8b20b9) (w 0x445a4d9cc431e36 0x7d445c8eef172a 0x22e24e2c1830e8e 0x271e04d80c503f2)) (q (w 0x1e743a889c507dd 0xc0c77c843d06de 0x257c1f882fd1792 0xcdc1f749c5a14e) (w 0xc0c17c82590722 0x1d543a38a590e5a 0x30c4e387dd1172 0x271404d80bd018a)))))))) (q (q (q (q (q (q (q (w 0x429c4af83f11252 0xc0c5cf89dc938b 0x26c06288b914b2 0x278658688f893b7) (w 0x429c4af89c513b6 0xd441f249c587e2 0x2f406187dd0e8e 0xfaa4edc9c513c2)) (q (w 0xbd426f49c5938a 0x1044c0874719c6 0xbd44d28d97138a 0x27143a38ce313b6) (w 0x430418042f59302 0x27143a382f51066 0x29641f88dae85eb 0x257c10b83030136))) (q (q (w 0x272c3a382f91cca 0x22e43af80c30fba 0x2f2c05b884d018a 0xbe418e90b88ebf) (w 0x24a409b8b829067 0x22e43af88330dba 0x23e23afcbcb018a 0x26523afc75f04d2)) (q (w 0x264c36d82f5026e 0xb4c20e88b90072 0x372477c892915ce 0x36bc1f78d6106a2) (w 0x2604004800f0e8e 0x30c12342f58ebe 0x3be41698bc9163e 0x1d7c4c08d6107d6)))) (q (q (q (w 0xbd44d9441d85ea 0x327c04042f5883a 0x277436a8762883b 0xee41d98ddc8dab) (w 0x24a44388351072e 0x48c4e581370252 0x265436d87628767 0x31445c89dd0766)) (q (w 0x1f7417a82f7055a 0x278a1d9c0bd0186 0x19bc33489d51f56 0x1d1e6d184d88773) (w 0x328c2b9890516c1 0x1a243a384d7099a 0x1d7e4c089cb0d16 0x1334651865516c1))) (q (q (w 0x19561a584d70d12 0x14ac28188e70bcd 0x38e42d185991e66 0x1a4a2ccc34b037a) (w 0x1b6c4ca89a709e6 0x2043af85990ec7 0x275433489e30caa 0x27741dc8ddd0cde)) (q (w 0x30c3ee86d51396 0xbd415682f3017a 0xecc4e387551552 0x257c1648c2c8b33) (w 0x3ec4f583971126 0x3ccc5b4852b214e 0x272c0de8e390b46 0x1e742cc87630696))))) (q (q (q (q (w 0x271c3aa87511552 0x19a44f186550102 0xee46ee866f13aa 0x1b544e589dd0766) (w 0xbdc05e80c30fba 0xe5e17a82ad05e6 0x264c34e91431ac5 0x22e433489e3072e)) (q (w 0x30c3ee83b91bba 0x2dc1798981017a 0xbd415689dd018a 0x174c45b42f39396) (w 0x3fa42688810872f 0x252c1d9ccb521ce 0x14ae5b685f48773 0x166665a90e714be))) (q (q (w 0x13442cc8dcf1021 0x13467f48cb521ce 0x41622ccc63b0261 0x18ee0f98c83156e) (w 0x195609585250c01 0x215234ec52510b9 0x19a43de46d58456 0x1d8e7b38e2e8ebf)) (q (w 0x20aa2bac31f0ae9 0x214a415c82f0426 0x20ae4158229042e 0x20be0ce83f907ad) (w 0xa0c1a0839b0575 0xaee36c80808507 0x2021a6c34d0101 0x1a7c04046b98d72)))) (q (q (q (w 0x1b1e34786c68d3f 0x202364c68f0d91 0x1a3c30246d9948a 0xd6634783588c0b) (w 0x202286c68f0a19 0x1ad404046b38d66 0x140628080808d6b 0x143a285c68f0a15)) (q (w 0x141c040450f8d1e 0x1b8634786e08a0f 0x2021abc68f06ad 0x1a3c5e9435386a6) (w 0x21563478bba9067 0x2024c9c68f19f9 0x1a3c46d49039206 0x183e347860e91b7))) (q (q (w 0x2024cac68f1a85 0x1a3c6a944f989f2 0x26ce3478f12934b 0x3c8a4e2ce590101) (w 0x1a3c25749c78d1e 0x2436347890c895f 0x334a4e5c68f2111 0x1a3c6b649d58d1e)) (q (w 0x242e485808093b7 0x340a4f0d1230101 0x1a3c15949e78d1e 0x27a63478d3e8567) (w 0x20211fc23f0101 0x1a3c6b44a139a4a 0x198e3478662946f 0x347a522c68f1f3d)))))) (q (q (q (q (q (w 0x180c0404a598d1e 0x29763478e3e8c07 0x202550c68f1be5 0x23dc0404aa5a0d2) (w 0x1ade35b808091ef 0x20228cc5190101 0x400404044eb89d6 0x1a3e34788d08103)) (q (w 0x2502468cf3b1071 0x8b48764a2d945a 0x2d40d0814c955b 0x26d2565c2050402) (w 0x6dc5ad4ad3a1c2 0x2d6a58ac1b31bae 0xe8c7384b1f9bae 0x2ce659c86e89643))) (q (q (w 0x2c5458f814f15cd 0x2b9405c8916963f 0x245e58a8b1f1732 0x2b964658e331d0d) (w 0x1fa2571c1a315c5 0x2b7c2f783032196 0x1e7454d8f3095bf 0x1c5432e8ec6962b)) (q (w 0x269a58fc2550e2e 0x7ba5b1c9990aa2 0x2b042f64b6b822a 0x2b062d685511a56) (w 0x2e0e2a585f113a5 0x426a292c22d0a49 0x83c4594b8799d6 0x38b45024b93911a)))) (q (q (q (w 0x10ac33083b6940b 0x30942798c7c8cc3 0x15244ca86d6972b 0x2e662e98c6a932b) (w 0x39cc70f8de31185 0x2e7e44e8859106a 0x112253dca7b0e31 0x8b4488904f1b36)) (q (w 0xc6c05982fe9743 0x88448d4bbb84d2 0x247c5f18a8d10f6 0x11fc5184bc9922a) (w 0x342c492866b1242 0x244441a887b0856 0x8b41158221113a 0x246a518cbc9042a))) (q (q (w 0x21645188bc99a2e 0x111c2128ebe9463 0x2f4e82583b70896 0x20d41128c5f1235) (w 0x28c448a891f17a6 0x89c545891a97b7 0x24425f4c915123e 0x2f6e5188be917b6)) (q (w 0x31741db8ac919b5 0x246c518822f1222 0x30265ed887b0bae 0x7768ae80ad03b9) (w 0x7fc06a80871c59 0x305c0538a06982f 0x2f8c02881dd19ae 0x43a20eec91f122a))))) (q (q (q (q (w 0x111c1dd83b71d7e 0x77489989110856 0x175c604883500a2 0x28c45ed887b17c6) (w 0x43a20eec915123e 0x19841db8ebf02e6 0x244421584470776 0x247c54581dd2266)) (q (w 0xa5c37d4661922a 0x38b489581770e2a 0x21c66b81d503b6 0x2f4c06d80d5182e) (w 0x29c0568a048df7 0x3f8c3bc46fb8df6 0x1240278cd71f7a 0x19860ee86610df6))) (q (q (w 0x21ec5f48bd31221 0x8846ce46618cc2 0x21640ee887b0df7 0x13543324a058cc2) (w 0xde41bb871903e2 0x31742248d0b1d7e 0x36721bbc42b2096 0x7741bb8911045a)) (q (w 0xdde502866110b2 0x8ac42c8a8f076d 0x77462e85f51236 0x36721bcc377106a) (w 0xde4330c911045e 0xde61bb883503ba 0xde443d82251b39 0x7760ee8377106a)))) (q (q (q (w 0x22421bbc34f0bf1 0x112c3ed8379863e 0x3afc04990869123 0x227444883bb076e) (w 0x21641128835041e 0x21ec1bb891b0442 0xdde3368ed88127 0xedc553816d188d)) (q (w 0x2242502c44b0892 0x22465028325076e 0x21ec44886fb10b1 0x21647f5891a8df7) (w 0x20d410e82251123 0x21ec48a891f0df6 0x83c44846fb8126 0x24c37d889d0412))) (q (q (w 0x24e43d8915123e 0x884112820f173d 0x24c0ee891b0bc2 0x24e1a785f710f6) (w 0x2f222f0cebf01b9 0x21ec0498911044e 0x15cc87885f88127 0x22466638ebe8df7)) (q (w 0x5dc71691331222 0x44cc4884a058126 0x4640ea8ebf182e 0x24404386fb140a) (w 0x245448f80d501b6 0x45748994a058126 0x43c22188c31222 0x24c04381df03aa))))))) (q (q (q (q (q (w 0x29c05688c283bf 0x3dc01b88c2815b 0xd3c0c04a0780ea 0x2a9e7e191329463) (w 0x245448f8ebf1222 0x1bec0ef4b9f8126 0x245448f80dd0122 0x2e7a0efca310126)) (q (w 0x2b40ef80930232 0x24c5028a31021e 0xa5c1ba877883bf 0x7548ae88c28df7) (w 0xd3c7168179021e 0x24445538093010e 0x245448f808f076e 0x79a0eac1df0126))) (q (q (w 0x3afc6cd80d3140e 0x5ac04983bb0782 0x2d2c37d80dc940b 0x44cc07b843703ce) (w 0x245448f8e2d1186 0x2814488816b0126 0xdc05581df03aa 0x3520b5c1d501aa)) (q (w 0x261c1e446fb83aa 0x1bec0569133086e 0x77c48a891f0866 0x5e4087900303aa) (w 0x2b6049834f02d6 0x400c05685e11221 0x2b61a781d502d6 0x11dc461807704d5)))) (q (q (q (w 0x247c0f3811b021e 0x249203bc093122a 0x2444899868906ee 0x1dc16d82cd1b36) (w 0x2d489940778126 0x4640f384231222 0x1de04980770ef2 0x366c2218cad076d)) (q (w 0x1dc66b91331222 0x13c02480510126 0x3f0c05680cb019e 0x1de0498915123e) (w 0x247c04989151f85 0x44cc66b82028197 0x1240498d9b1222 0x32c03b80ad009e))) (q (q (w 0x5a47d08e2c809f 0x1240498cd703fe 0x33e0278077015a 0x44cc488816d088d) (w 0x2b402780cb019e 0x1dc44880d882d3 0x32c06791331222 0xedc5fb40778126)) (q (w 0x247c03b8091011e 0x44cc4888093122a 0x1de0b480cb019e 0x4640b98ebf0885) (w 0xedc22141698126 0x1dc0f8808f01a2 0x33c899891102d2 0x24c05680cb009e))))) (q (q (w 0xa647168176809f 0x367203bcc1b1956 0x366c03b889d0432 0x13c41a8093088e) (w 0x7c416a844880ef 0x24c03b83b7084e 0x1de02788350cc2 0x28d466b8ac31185)) (w 0x86444e8ad7015b 0x245403b8ec31236 0x24c0278835123e 0xef))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1035928528602734689),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,164713615011425913620837435368292778909710),(20,14362787926),(21,1008889889078911009),(23,87421443186823),(28,8486322025807343861928),(29,117660295028871),(33,123157584338977),(34,16980123835),(35,139102986379445),(39,819739254552182817),(41,524948239032007572541869883537),(42,76472860120860647828562073),(45,931005870987166365753912754266),(46,596756619033189680999826817191),(47,11843327642267988451354),(52,703177750375228977241928114187),(53,2332739577330310856679650824142879),(59,819739254753509409),(64,869297544567668850),(65,8892204438073652748433),(68,1085462628623589515),(73,100066027552801),(80,708167595791243854139286085654),(82,163421989087055435124835434502),(84,6899870500373311791134),(86,6715331001492960329782),(87,1026944424528593053),(101,1013409981984587809),(107,8744549410244383588488),(112,2535548817783202240660741470543901),(113,708186330525489717430808944659),(115,1085489020795371696),(116,282270278373146871828672757766),(117,2028471242300489109506482273075206),(118,284754017687192385712879280150),(119,72846340947973834647601346),(126,65893393987035604224016527),(131,8892326051757407010961),(132,13651113095330942828587),(136,72846525437937515333279914),(142,465519862299957406928664150155),(143,65289816381322892860866696),(146,9335169526511208865992),(152,1425454),(157,626472622171585122908642017474),(159,1031429878388105249),(162,13288988817),(166,1008911880117420065),(169,118208171458695),(172,963870386419859607),(174,1026919683100868776),(183,1139547061341700301),(184,11745353867),(186,14429650968),(198,10201391128),(200,9298023790046486437952),(203,122407096840658888262115334),(207,1825580289944514897476308764278790),(220,986393883255758912),(223,986391134678147211),(224,878304192523108507),(225,1026926830530486443),(232,11437526291494759424041),(236,121508115734677),(238,139100435169313),(241,96768768565387),(242,123708548309137),(254,14362001441),(259,87421510336535),(281,262473513392659557448776220682),(282,596724881225056973188738842653),(283,9150422796064212107291),(284,139104932995265),(285,873792345753075846),(286,873796743799586950),(287,9150684056530854494322),(288,277330306866150141094611181574),(289,14905419600110310195234),(290,873791246241448070),(291,873793445264703622),(292,873797843311214726),(299,8412526041763293757582),(301,117570471193471488694116358),(302,15385102504420222361626),(303,765690008891220007),(305,10847144907794660253702),(306,11584848044703789326362),(310,9150296712871999447073),(313,8560329705973257519281),(314,837766299459616934),(315,1117020816129401000),(316,1035927981128999046),(321,427413762655321143917864083924467887513646),(322,239478555724302879372056982676053456799775627191435274),(323,277330306866150144393750085666),(324,10552181674938504306717),(326,117570471175457090184601610),(327,12618090910408166268950),(329,1035919732711039073),(330,1049440979571302569),(333,7505115550092362133623752429551632),(341,1499310),(343,1085463729074856075),(345,8080637770274096636019),(346,95669055742090),(347,102266125508746),(349,1499250),(351,136902151151773),(352,1414190210337841178),(354,75264524628591471094153392),(355,869298092377251864),(356,1116998272919207993),(357,72846488039983529633185824),(363,83566574952471),(364,75263934157120933631164561),(367,1035930730847658123),(369,86742825904327641916506138),(370,3288653839),(374,19647258443764787920977935),(377,1116995523670302840),(378,1116995523670524024),(381,8782716688776668839248514517295126),(386,2398346971400487747601),(388,2535585955985303143781221217329166),(390,9334921798840996798588),(392,2271877479334687806636249575604240),(409,1139547611097399488),(414,11585073224685896048666),(415,9187505493132287951005),(418,1338782651207984607975840436797446),(419,11289920815357093109778),(422,102816485367922),(423,14564114486),(425,102816350888050),(426,837769598330101906),(427,837769598330101875),(428,819754100241612915),(429,1012672734756945604285275889698),(431,9150593946049359388705),(435,14020088496554242416693),(436,7870367244415686452791706793541649),(437,139103322177693),(444,8855306450176104865846),(446,544759813944144032382082695302),(448,5132066196709629957515717866037401),(450,1622031),(452,1072109273214080734491128037431),(457,309521584070576447957741568032),(459,1139537714620408029),(468,1121521666642108610),(471,2535600816706162261670368614023197),(473,873803891430621217),(474,1581239),(476,864778000343236641),(479,8412584594056007590023),(483,9187577559522083152025),(485,132506654736551),(487,1116994424628682904),(489,6491138615640113003696900110884896),(509,2039922),(516,123617277192009961460531234),(518,1000293334364073784938147889181),(519,2515266397298923014271456770277404),(521,616566985831280376638730731714),(523,1892466),(526,842266599142613106),(539,1121521666641903773),(540,96768768680071),(550,596754805902741702082668199969),(552,1117025214175854790),(558,42041297796418856933272514776873041942),(560,156547503123621811077211596800598703620128),(561,14794739153262386675778),(564,96218878451854),(573,1468229558448218118),(576,616566985831122729208947065007),(581,1139543211976622104),(582,126458200146120),(586,213862125977699),(591,125359426871438),(592,9150670556178675351720),(597,8560262138231797121159),(599,76473708756653131980701811),(600,12765628834200420605963),(601,1486246156249423882),(604,119860459298954),(605,626471413061289044948746207389),(606,337597330710339236539262759284722513477661),(608,262474119626695491017844785186),(611,4125806661722910743014263376384913609589063714),(616,105563720744993),(617,824245603696648223),(624,1597582),(629,1139527816330846322),(632,86446239720617418101612566),(635,12470404365078758055954),(636,9003029042994028437618),(637,1292611164287197206),(638,9335038907827223019674),(640,120410819158130),(643,120410684416114),(644,981902380739747986),(645,963886882650996851),(646,981901281160478835),(647,981902380672106611),(648,13490045063),(649,14362820694),(650,11678187544),(652,8412584595706281672818),(654,16617236399593237087901235419493253126),(658,1008889885924794401),(661,123708481191966),(662,117269494288334069109948482),(666,846816880043695580120248672326),(672,132505782657239),(675,896316391606640786),(686,626472924402904899882799308945),(688,9187514501980608995532),(693,9187505488733100589209),(696,9187505493132019597506),(697,8412728726838417309849),(698,1121502421832638609),(699,1085462628489371790),(700,16174096433),(703,5829873750960857423900),(704,1117016417008943256),(705,869297543762387097),(710,12765583798203610259485),(713,139104060121269),(714,11807001702232020680736),(715,8892204445222357557421),(716,136905372278830),(720,13288718411),(733,2515266406971510306941989988876316),(744,8412728729037172129949),(750,1135030266232520905),(753,859166961513258265664530341919),(754,76170739364449023159402641),(758,12618090910408166268998),(761,7932816110357723619352),(766,58035339135439730027274273),(767,1139547611097522349),(768,7084369463005371957271),(769,68312389427989571186147442),(770,1859699),(773,277331515939561726010775109666),(775,134705007009907),(780,58035339139943329654644769),(787,1085494515601825934),(788,127007150366862),(791,16980385949),(792,13282160193960348811304),(795,869298644481982494),(797,67706303038051334840655903),(799,7969817698090674757768),(800,849264650346164774728439889952),(801,1117020816129196200),(802,15033802848),(803,1139517370903290013),(805,1117019163707097185),(810,554655172754491303161277718551),(813,13429734148749316948012),(817,8855504620655008465011),(818,131957301805228),(819,138554371711148),(826,1751961834812653614),(829,4612231017211802386520),(830,4464621020978478514208),(839,56829040619362911808916063675453464631),(841,1540342129074257942),(843,1966310),(845,15906611389),(846,1008911879848075288),(847,1099002567986659442),(855,68916704772860842274447505),(856,11806461178467179749408),(857,139104933027954),(858,139104664330354),(859,1139531664151781490),(860,134704470073458),(861,1139547609620979900),(864,9150404801458388541468),(865,132504104665263),(866,126035128903319903525101618),(867,1117027411990839411),(868,1135041810500321395),(869,1621353595046060072),(870,15906480326),(874,45944568216195854193926161),(875,1761394),(876,7158178972145177116786),(880,1117019165787865203),(887,2398324453952576544793),(889,1085468127255675049),(896,1139536065151557826),(899,14832738439),(901,75262753524965619140796440),(902,7158129427602614665262),(904,792716557277003911),(909,14351864145614343323654),(910,14698004619),(911,14499438098204019736582),(912,16644423800),(913,14315123789751604543522),(914,67707778701016043375304728),(915,14942159955973048975366),(916,15089733908562725388294),(917,15089887040847405711394),(918,3449143),(919,3514655),(920,3547451),(921,11843201539279130345503),(922,14832722075),(925,3350805),(926,58639839069354977142194310),(928,136902151200949),(929,3514649),(930,3547417),(931,15638020264),(932,3416349),(934,3514653),(935,3547421),(936,3383583),(939,9150593972441799458873),(940,3547423),(941,14499591230488700059682),(942,9298276025712023183453),(943,1080944184179867755),(944,14499591248083033849922),(945,3914950763908924189811467533164577),(946,118208171499665),(947,3186983),(950,3187015),(951,1468213065706496006),(952,15638151369),(953,792729751953481863),(954,111063963148427),(955,3186995),(956,819754099772031030),(957,10603585566),(958,132506721984687),(960,16926990841650492131688462),(962,3547447),(964,2434136759790973803798492227059736),(966,3350841),(967,3383611),(968,3416379),(971,14020088512500852293692),(972,869298094524981417),(973,711649014735487006),(978,3547457),(979,8412584596254762442891),(980,136905372786861),(981,69521130730605173451858054),(982,3318091),(983,11678236702),(984,14942313105852063088706),(985,123314123386405015691821122),(986,1035908187906162790),(988,134702188298408),(989,7416487435122425118868),(990,1080944184179867760),(991,1121502422637977753),(992,126453636219014),(993,3187027),(994,3383639),(996,284755528881373903497283764246),(997,3514711),(999,702641815480746012),(1000,3383643),(1001,1292583126337929242),(1003,3514715),(1005,132504104665233),(1006,1116972981198831736),(1010,3514721),(1011,80273610948714),(1013,1884387),(1015,15436791894),(1016,1117016417277493400),(1018,1026941124986773643),(1020,136355079839911),(1021,9335151512112363839676),(1022,1860050425496748082),(1023,3416435),(1024,3449203),(1027,7379494858986439647366),(1028,37783396492986988307603485),(1029,963880283702419595),(1032,1026944423118971025),(1033,2332724718724998253256490438705158),(1036,15101173958),(1037,11678122000),(1039,3416445),(1040,9298276038363789746376),(1044,3383667),(1045,711652313672458273),(1046,711654512695713825),(1047,94905288935630121780789279),(1048,8486497689285172986050),(1049,1103499570611110003),(1054,19647110820264355939172366),(1061,299616551602849651702133833759),(1063,102266863739015),(1066,1117027412326383731),(1067,8043618173089699971210),(1072,124528251295934270784405529),(1079,8855256894083166822423),(1083,1843289),(1084,8264925057129149480993),(1100,1139547610225057986),(1107,14832738502),(1115,9335092958170382573772),(1118,1026942225639629000),(1119,95667310641286),(1121,819735405792378934),(1123,837768498281513018),(1125,864771402066083904),(1126,16926990841650492131713038),(1127,16107405340),(1128,9150449851753615007760),(1130,981883686357368922),(1131,67706967152371985896177710),(1133,6899902034917157068915),(1135,15101173917),(1137,11806208973589243494429),(1138,1520408451906820673887040109669524083173931992390272499734),(1139,132505983885488),(1141,1237127),(1142,7121285480150742540412),(1143,120411087610010),(1144,13288988831),(1145,438268557303517604303000043549),(1147,1139531664957284466),(1148,16644882552),(1149,8264929567876005888033),(1150,15839576240),(1151,309521584070535900715876286496),(1152,2332704912893443004169322554933273),(1153,990912325082046578),(1154,139103322202328),(1155,1966254),(1156,1139534415481421978),(1157,58639839069350577887559794),(1158,1013430327044579443),(1163,118210050777247),(1171,3914940843157395123115444261830678),(1177,8265105217604838694970),(1181,100067303481398),(1185,139103322202307),(1190,846816881224440323224990384150),(1194,1085473625552052390),(1198,284753715308082447079826571286),(1202,15436529718),(1206,842270998531358858),(1213,138554371522732),(1214,98967590600817),(1218,8855148809891133005857),(1220,108862054187147),(1221,132506252230832),(1225,9335169523761758765171),(1226,8154433776309922652310),(1227,856689267160496350483743719446),(1234,9335169526508390031475),(1241,9298239943588489093232),(1249,1080980472493310064),(1250,1139547610761625714),(1251,9335169523759611019379),(1253,7626810007715084128178995918143544),(1254,123708816875679),(1257,8855446079355061403737),(1258,9335169526510470668403),(1259,16913318012),(1261,986405978688807027),(1264,68915708536074926610923634),(1267,9335169526510873321587),(1268,6936818044912748806259),(1270,16108011694),(1271,2629919),(1272,19647258430245742634549270),(1273,1400971),(1274,9150621011629736509529),(1275,1292568831210160160),(1276,9150666047626010296409),(1277,10551947470165694996502),(1278,13557424273),(1279,873804443132747949),(1280,3449209),(1281,3088705),(1284,8264979067335235330075),(1285,8412692696941886718105),(1286,1544752266454679566),(1287,36574286124867380446691360),(1288,29319808829440772280672285),(1289,1117013116661686386),(1290,1654799),(1291,1080950781651984414),(1292,188022327369750),(1293,1654855),(1294,15503909066),(1295,14430052491),(1296,13557260427),(1297,8412584595155787833497),(1298,118208171557017),(1299,139104395993282),(1300,86441553801713007995387935),(1301,708131022280062442320593084447),(1302,8855301948774091194429),(1303,9187564042676491477209),(1305,581647),(1306,10671562887),(1307,990912328907726963),(1308,131956831289451),(1309,96768164479022),(1310,10551947470165694996494),(1311,86441775180659589822799886),(1312,1008911880251637793),(1313,896295497529737232),(1314,1139531116610953331),(1315,15436611648),(1316,11437526296992653131814),(1317,116011027513491),(1318,10551974489564368805902),(1319,37781108803955435071840278),(1320,2629947),(1321,1445688469694595114),(1322,132504104575133),(1323,8154325639884241059904),(1324,6899902032168378056819),(1325,14698274955),(1326,9334894774494520754291),(1327,15101141145),(1328,309521584070576447957808676896),(1329,16711950489),(1330,1139513522008596634),(1331,118208171548814),(1332,11745353882),(1333,963850593868234838),(1334,130305886830734),(1335,37781108803954885181751310),(1336,14315123814493300736017),(1337,37222278495847171376844260680000602142),(1338,132504104665257),(1339,160949132097927575430135726094),(1340,37783211994006760236449824),(1341,76473745654671269990965436),(1342,29319845736440270149992480),(1343,96768433111086),(1344,2580767),(1345,37783211917454912755327005),(1346,1008886590141939808),(1347,6862904954082770862138),(1348,9298028310144627409052),(1349,1139536065151385753),(1350,9335079445721964413122),(1351,139102986444973),(1352,139102919434394),(1353,138554640236747),(1354,16980386011),(1355,67705712620638843091951633),(1356,14765744323),(1357,3383607),(1358,36574286084320138514333728),(1359,215421213946507966182341214239),(1360,8080637785666051260531),(1361,2810167),(1362,76471716269595242729095282),(1364,3449175),(1365,586849774873455586068528357398),(1366,864770299802165273),(1367,3088727),(1368,2547999),(1369,7896026205551691227270),(1370,11437233557518913028111),(1371,106114617548957),(1372,139101174358189),(1373,8043645194137707954209),(1374,9335079443522806939842),(1375,9150593984536427307062),(1376,299616249703454172813558284317),(1378,12550660235),(1379,106114751774865),(1380,139104395731117),(1381,8265006123571576201249),(1382,14315123807345938333762),(1383,9334975834338937225364),(1384,16980418748),(1385,9150593986731289845789),(1386,96217939026059),(1387,87421711753363),(1388,102815008759955),(1389,869297544769192109),(1390,1139516821147631770),(1391,29079742750146929419105613692732178458),(1392,64985629549024475609833505),(1393,788217356501565579),(1394,571986333452164201979497758784),(1395,96217939001494),(1396,1085473625686343855),(1397,50478224155869445255217178),(1398,120410952949907),(1399,3416411),(1400,1022573837773095336522956595222),(1401,1544785255830536218),(1402,15503909006),(1403,132506721984685),(1404,12765664863547799822362),(1405,139104395829424),(1406,7158142941151282643090),(1407,108863329386635),(1408,1035945575462789254),(1409,127008022847647),(1410,5239285192883954139162),(1411,1134992875118633051),(1412,10604126238),(1413,16107421726),(1414,1040432130981970062),(1415,4464634531228745654297),(1416,1134992872366907451),(1417,8486340029205837258813),(1418,11843327641718031310870),(1419,12483674170),(1420,1134992875118403645),(1421,19647110820264355939139598),(1422,8265123215508995563547),(1423,76473450412170705508991157),(1424,309521584070553915114050027549),(1425,1085494518286459016),(1426,1966183),(1427,8486340030308973068315),(1428,132505715417264),(1429,1425521),(1430,14631510217),(1431,15033172015),(1432,15033811040),(1433,1135030266030686301),(1434,126458535788749),(1435,15503581319),(1436,13873037007704923471928),(1437,9298276038363789721742),(1438,11806208971939372072977),(1439,1085494515534741673),(1440,287236849089221411937397956634),(1441,12654984380961251581974),(1442,132503567728809),(1443,14429569159),(1444,8080646800016091431062),(1446,981863891188064346),(1447,195),(1448,37783211921949166198521888),(1449,8412584596254762442899),(1450,3039543),(1451,7969898772231695442056),(1452,623996740321928747607938793624),(1453,788217355763269766),(1454,1425511),(1455,1425515),(1456,138554371571884),(1457,9150593986729276547159),(1458,26296202859679909463449626),(1459,13557293201),(1460,102816753819802),(1461,66497856869814173953056908),(1462,1013431425616298014),(1463,16107913306),(1464,833262699832221841),(1465,9150449853955188408377),(1466,13872496542212319518776),(1467,13872496542762679066649),(1468,9298275992726473170974),(1469,16175169585),(1470,16912449649),(1471,9298280541962209165506),(1472,55616786497414924738887814),(1473,8855428064956551921753),(1474,8053899350),(1475,67707778714529591104512096),(1476,1116998267818156087),(1477,136905372336297),(1478,11208343687),(1479,13651153631026661179442),(1480,8265127720761850642528),(1481,711654510145839137),(1482,299616249482075199291347124249),(1483,837765749099577482),(1484,9335169515515220246733),(1485,1116976274834137143),(1486,19647258443765338347929626),(1488,5050770654682094807741033244532761),(1489,13557424287),(1490,72846267115957694104092848),(1491,10671538311),(1492,96723216019022085041291296),(1493,96216797241383),(1494,36574286124867380379582496),(1495,9150449851754554531870),(1496,123153356161078),(1497,842268248410013742),(1498,1116999922856960055),(1499,15237960912789815353375),(1500,14430060745),(1501,1040427732532715665),(1502,1121528813870096557),(1503,19647258430258388293386262),(1504,68916704763853643288092819),(1505,139100838338653),(1506,990912328639144083),(1507,139104060407989),(1508,12214599734),(1509,96218677321870),(1510,139104395567249),(1511,837765749099683982),(1512,11585073225236054728730),(1514,13288857646),(1515,15503794318),(1516,132506990731465),(1518,16175136817),(1519,136902151110825),(1520,14698438810),(1521,9335079443521531822237),(1522,87420973473838),(1523,8523422703179605229710),(1525,1139544860908855483),(1526,1396207697464320022),(1527,1116998270905163831),(1528,127008023068814),(1529,8412728729038447247554),(1530,7084252354570109820987),(1531,564567458592812495182448738452),(1532,8080642281020952273055),(1533,1117025214578606280),(1534,8412728726839155589314),(1535,138554640236765),(1536,1026942225639555214),(1537,8412728728488423030978),(1538,13872496542762007986201),(1539,113643639274792352479641625),(1541,12953493680),(1542,41875245949185865288304776798190796939),(1543,9150454358654328406168),(1544,87421510361227),(1545,15436283928),(1546,11745353875),(1548,12953518253),(1549,106114684625049),(1550,1562782060006227994),(1551,131954281111616),(1552,3579078226246335963158),(1553,120410617782426),(1554,10551929440923711389721),(1555,27808651491856696322809878),(1556,309504657042854804172140847118),(1557,139104597278893),(1559,986391685037965471),(1561,13873036977466138624049),(1562,8855419042361449373723),(1563,134702725243050),(1564,10551803340134145040406),(1566,711654513233231905),(1567,963853891262038105),(1568,12765709902292852490266),(1569,1269899),(1570,29319845736440270149648410),(1571,10671538321),(1572,27506087995559712257204238),(1573,120407194837134),(1574,716158662482206859),(1575,1544765462205054998),(1576,1396214294534086678),(1577,36572035410387666330664985),(1578,16926990841650492131721238),(1579,26599578134303431016497166),(1580,26599578080272879938953242),(1581,106115221495953),(1582,139101174431901),(1584,13557293195),(1585,72844901764127625510502540),(1586,10671538315),(1587,4612122915974116999197),(1588,8486511163792654278743),(1590,13288857739),(1591,15101296729),(1592,1085473625686343849),(1593,1544764912113598486),(1594,16174817453),(1595,10551929453568162258970),(1596,130307229155533),(1597,2515308503280075497729613917339700),(1600,12885426223),(1602,35063091916325800731099158),(1603,10671472779),(1605,127005338452103),(1606,11437373169657520209951),(1607,111611974123661),(1608,1697892797673570336),(1609,309519768837001462063827255318),(1611,12765561280206010277917),(1612,15503638614),(1613,869297544366366874),(1614,1049444828667314345),(1616,15436636306),(1617,14631403718),(1618,138554640236748),(1619,1008906379672862737),(1622,106114483200145),(1623,106114214731921),(1624,66498742214450520209424524),(1625,12886327360),(1626,1008911880251736097),(1627,72846488039968136470396960),(1628,8892199942172486000808),(1629,14698143883),(1630,981886983818403975),(1631,626470506145563418837789630658),(1632,106115490029721),(1633,9298276038363789754568),(1635,106115020071065),(1636,1884355),(1637,27808651527870649867649046),(1638,126458200129675),(1639,96768432914478),(1640,1139547611030061237),(1642,27808651550416138681237526),(1644,19647221536757595215470614),(1646,15033311328),(1647,1139544860908806301),(1648,12618009843415447429145),(1650,8264843959344669401113),(1651,284752808613717738307371589654),(1652,13651113095330674655303),(1653,118208171483271),(1654,7626953570371634206016490371997718),(1655,86749319432977109074837529),(1656,1302663),(1657,8855306451275415355536),(1658,4612122915974116933661),(1659,132504104689839),(1660,15436873824),(1661,104576695600647841765384221),(1663,36574249186331140179812377),(1666,1558357077675171922),(1667,1139543212715376813),(1668,1026944424528675010),(1669,132504104698001),(1670,1139543209829179537),(1671,9597673518),(1672,111838699131638170830815282),(1673,132506990485703),(1674,990912328974688403),(1675,15100985398),(1676,14905428604010761609222),(1677,2676394353216393258289127978241954412578996246),(1678,11585253399457786454071),(1680,10552181672741024563231),(1681,14020088505352482938909),(1683,864777999537676319),(1684,138554640228553),(1685,12987052816778924843040),(1686,8412710713539151020189),(1687,69521278372123853106266246),(1688,1139544862318362829),(1689,128102769434758),(1690,11806479192865622130720),(1691,10200932376),(1692,11806479192865622065184),(1693,1139544860908806325),(1694,1139547609687875765),(1698,72846377850447738093035693),(1699,11585406521845049909274),(1700,123615100291544634567647238),(1701,1085497268139040913),(1702,6936809037162194616460),(1703,11437499272096353927190),(1704,139103657795805),(1706,1085473625619234989),(1707,114859759342597481028821024),(1708,10671571089),(1710,29319808829428677921341469),(1711,126458401571018),(1712,102816485294234),(1714,132506990256273),(1715,14698463371),(1717,103366643605651),(1719,103375185313602399407587400),(1720,15503802569),(1721,13651153631026661310546),(1722,1008927827197239452),(1723,16107618358),(1724,1139516821147631786),(1725,10551929453568162258958),(1726,76473708738653579025809588),(1727,12214657078),(1728,29319808829438021958082586),(1729,127008626122806),(1730,26297162157915841098891286),(1731,702645114417717281),(1732,96768768655505),(1733,1040428282691068039),(1734,100067235995702),(1735,13557293102),(1736,986375739837407374),(1737,111063963394187),(1738,981904030141407378),(1739,8486322025257252274310),(1741,7121294492848293650486),(1743,12214255663),(1746,1035927981263011974),(1747,990895282651816076),(1748,309519770017737215563647942678),(1749,1049465169229701254),(1750,1040428282691272873),(1751,103366643761299),(1752,132506990387373),(1753,66498447057536491931697290),(1755,10551947455322220896270),(1756,61661710828964941218816136),(1757,76473081513328474905436314),(1758,711654512695975969),(1759,9297870667657008095262),(1760,131951596265496),(1762,132506990272685),(1763,67707778714526292569571424),(1764,873796744135131270),(1765,69520097636387947350704262),(1766,107212048482320),(1767,878307490922766367),(1768,138554371571901),(1769,7158124910807975280774),(1770,13087662239),(1771,118209245339783),(1772,968373987187974278),(1773,8043645190835213647905),(1774,1026919682631098536),(1775,118210050646163),(1776,106664440488095),(1777,120407194738827),(1778,9335079428127496331421),(1779,111829918476942290041921591),(1780,11437499272096421175334),(1781,118209715232907),(1782,129757943210096),(1783,96718677547955175890878481),(1784,963870386017198219),(1786,67705712652168439335567456),(1787,138554639982734),(1788,15503450247),(1791,1049465171377447046),(1792,1035947225669755014),(1793,87421711663243),(1794,136905372827849),(1795,12617969311018801094687),(1796,80274080784414),(1797,8855274911783164182555),(1798,12987070831177165439005),(1799,67706930240854047609593887),(1800,26296202859679909463449614),(1803,8412584591307564245127),(1804,851282595967000742),(1805,986391134678106271),(1806,96217938993287),(1807,120407194804371),(1808,8412526042313250930856),(1809,16711704662),(1810,284755528844466903999347687453),(1811,7158183480145401471146),(1812,2398324455051618361358),(1813,465521978694990563564387024926),(1815,810742502202261534),(1816,864790096045736000),(1818,7890565457472423925014783756255249),(1819,36574286205931623916429337),(1820,986399381686542483),(1821,26297162157928485549760526),(1822,101716571013289),(1824,995415378779332754),(1825,7969898747490334834823),(1826,139104395583661),(1827,626470506071704371203474423965),(1828,8264857502583775559738),(1829,8265123232005697019962),(1830,118208171581587),(1831,58034896418080613427060769),(1832,131948509667345),(1833,309521584070576447957808644128),(1834,986391685037899935),(1835,8744765601171123798112),(1838,1139513522210095274),(1839,8892357563211104788655),(1840,72846488039983529633177632),(1841,6789199049178161004692),(1844,12618469225971206258775),(1845,1062946279686758430),(1846,96768768532615),(1847,8892141388779454971934),(1849,87421443252359),(1851,102266997956777),(1852,9334921798841265389721),(1853,1121528814205984944),(1854,1008911880251703329),(1855,16711401502),(1856,15436333086),(1857,132506721837225),(1858,990912328639144093),(1860,76473561164692741804105885),(1861,34760011924705551143452694),(1862,132503836164269),(1863,75263159416390583672053896),(1864,1117015867252736089),(1865,91819892392071),(1866,8080547694432385876102),(1867,7526974223339490459784),(1868,1008889886528970839),(1870,1139516820946280621),(1872,7121294485151041167390),(1873,1026944423790395545),(1874,8892199937224012447774),(1875,9187347845151808798750),(1876,9335151512113102160045),(1877,34760233285634986286137366),(1878,128104850071694),(1879,119860458799242),(1880,119860257472650),(1881,131951059877985),(1882,44131105699797613446176793),(1883,1031447472856350753),(1884,6457112614357087371398),(1885,58639839069350577686372486),(1886,896308694488260742),(1887,7121262966551994310710),(1888,15101288605),(1890,7969822201690302128264),(1892,120410617364573),(1893,128106460790951),(1894,74961998034774438123348116),(1896,76171477306276163790143656),(1897,16175112368),(1898,1085469776590266534),(1899,69521278372137046104948870),(1900,96768433053742),(1901,12483657899),(1902,7084252339176946802713),(1903,309521584070549423609117614102),(1904,1085491218274820249),(1905,96218407903247),(1906,106390084357094681826557981),(1907,1035908187906162735),(1908,13490184327),(1909,58639654547857848767987850),(1910,96217938968721),(1911,96217066496030),(1912,106115221495945),(1913,132504104607790),(1914,8412584595705207955609),(1915,8412584591307564245134),(1917,846818694760842776950768074774),(1919,106115221528721),(1920,139104395591853),(1922,1117020812505112735),(1923,68915893012529460567990440),(1924,1139543211641249949),(1925,1121499673859096746),(1926,68917073748281861346967709),(1927,8412557571359201657000),(1928,1026919682631073959),(1930,1121502422705234089),(1931,65893947393870761792094364),(1932,93469629595694),(1934,123615100178952994481725446),(1935,990912328102273181),(1936,106115221545105),(1938,103367622207080622914215958),(1939,132506654736553),(1940,132506654875817),(1941,1040437628540108969),(1942,66195846802871445708161179),(1944,11437499272096421175318),(1945,1139513522210095258),(1946,810742502202212376),(1947,98967590600810),(1948,846779546028318867),(1950,80273610948655),(1951,1884207),(1952,1884334),(1953,8043618172539943247899),(1954,15436562490),(1955,684613670927802423),(1956,58337459887358199087628422),(1957,3039519),(1958,299616249518986732075724759071),(1959,96768767647783),(1961,1008905284121591904),(1962,47153494062834282639663137),(1963,702645114417979425),(1964,299610809168213914324107051039),(1965,596758430023459518457370312736),(1966,702640713820807199),(1967,86445058993852977741291542),(1968,8855419025868774957083),(1969,1292580927314640918),(1970,1008893188151312417),(1972,1035926881885814886),(1973,1085473625619013777),(1974,123314123386407213708361757),(1975,11437373169657520111647),(1976,79167991570447),(1977,12618117929805699014681),(1978,86742604520875811462660118),(1979,10847144907794660253719),(1980,7932973744041330139274),(1981,131956428595296),(1982,16107962464),(1983,710595718614070529746301829142),(1984,7932964730244871307328),(1985,126458870366255),(1986,710624734567775758370862268442),(1988,106115489980561),(1989,106115489964177),(1990,299610809352780439751368302624),(1991,206716307021912),(1992,1085467577567010958),(1993,122408351372412926619615298),(1994,869290946021433483),(1995,123315045737123898500644930),(1996,846779546430816403),(1997,123617129618052973334986786),(1998,102815008792721),(2001,95667175546895),(2002,15503335559),(2003,96217939001489),(2004,14352026281799475060742),(2005,132506654728361),(2006,837765749099544711),(2007,76472970819353233967382722),(2008,87421711687819),(2009,27808651527885493341773846),(2010,240186664156269352916145717279),(2011,4543737650481146651058823999266847),(2012,14429708423),(2015,86321394704520),(2017,1026944423119003801),(2018,87421510402183),(2019,15100256345),(2020,6936818032266620067982),(2022,819751350858735758),(2024,37783396492990286909382681),(2025,130304208887976),(2027,626465367804920604102992543777),(2028,11437733493362508881970),(2029,981886983952621703),(2030,8043618185727237677083),(2031,869298093518168209),(2032,1026944424797077698),(2033,9335043392731394293913),(2034,132506654679185),(2035,7121240444704224657556),(2036,864778000343892001),(2038,1139543211708489904),(2039,1008911880251326497),(2040,8597218666330316988586),(2041,72846193301954303540723881),(2042,13872964974300141355064),(2043,132504641413265),(2044,8264983604474263158880),(2045,8265123235304366096417),(2046,113643491624268673533354039),(2047,995412625906122888),(2049,972877035583225992),(2050,986375739837390954),(2051,74960116241692341310070841),(2052,810742502202245148),(2053,1080962878159519856),(2054,111829881506892948957519927),(2055,1135026959979126877),(2056,139104395698349),(2057,126456722620463),(2058,139104932995288),(2059,1139531116342124698),(2060,76472970792329436978536602),(2061,1026919682966642856),(2062,6862891410292029530143),(2064,10551803340134145040398),(2065,1085473625417269264),(2066,1139544862251032757),(2067,139101174407321),(2068,10551974491763392094230),(2069,1008893188419747873),(2070,1080944184179867695),(2072,36573585121568230725640221),(2073,106115422855313),(2074,131956428505135),(2075,8855301930079440609313),(2076,8264843959346414444571),(2078,711654513232846881),(2079,1966127),(2080,9150566947541339070491),(2081,9334921798841533825192),(2082,106114617548942),(2083,810742502202146832),(2084,54408008319310178454085665),(2085,139101174341777),(2086,869293696008462448),(2088,1008885488482263073),(2090,8855139800492855271457),(2091,8265006138415116664865),(2092,8264852999535111446559),(2093,1499183),(2095,1540309143792574486),(2096,2039855),(2097,284753715345052498618726211606),(2098,132504910127280),(2099,1085494518420791472),(2101,16643981425),(2102,127008291610763),(2103,16644964472),(2104,8855504605810728960144),(2106,8043618172539877081231),(2107,284752505349182113926925770781),(2108,9150593972440189042721),(2109,7121285482350571135129),(2110,9150666030035837517881),(2111,1008923974476578905),(2112,10671595659),(2113,7895909108658951888924),(2114,87421711728779),(2117,131956832157786),(2118,96718677800160054364004384),(2119,29319808829438023770046493),(2120,6862873421734660751393),(2122,131956832206944),(2123,986394433817034909),(2124,9298167937122211668057),(2127,284752505349182113926925770778),(2128,8043492068451037167649),(2129,74961665921321318558793817),(2130,8855148809893817745441),(2132,11437526291493953937430),(2133,1026944424797028505),(2134,1400667868462891030),(2135,188030850195478),(2136,8486484144393913065499),(2137,106114751733806),(2138,1966263),(2139,136354877866097),(2141,7158178974346951868550),(2142,1085473625686343726),(2145,12987070831177367224352),(2146,15436316700),(2147,15436824666),(2148,564565645204083058395279679624),(2150,869295894897729693),(2151,37783396492999085485940824),(2152,11584825526706189361181),(2153,37781108803955435071840270),(2154,12765664862997775466522),(2155,16107044911),(2156,4543710409148386094868209466605594),(2157,9150666047630171045977),(2158,9150593984536695742522),(2159,106114617516185),(2161,10604183582),(2162,1135009371148263485),(2163,864778000343957537),(2164,792728652710289544),(2165,14429839495),(2167,131956831944768),(2169,67706967156870089911959585),(2170,5132014197182096328222133653192844),(2171,16108011632),(2172,284755528844466903997535723542),(2173,1008911879848673313),(2174,132503030800430),(2175,7932973748439779303562),(2176,1008911879848984609),(2177,878307482668359705),(2178,72844901894741361357668368),(2179,1085463728604979342),(2180,1085494517279613073),(2181,8265010639266368323617),(2182,68915413320603656676008073),(2183,8486367051903113371681),(2184,8486322015906839584791),(2185,58034269170230913495998497),(2186,67706967188404633487999009),(2189,72846045642424522435133473),(2190,16107651130),(2191,15101255833),(2192,10551947467966604615705),(2194,58639802126322834567553158),(2195,7158178969948368552070),(2196,792340264944765192415425789984),(2198,9335065932722649694272),(2199,8855446047466539458593),(2200,1139534415615557660),(2202,53497365842395795596451862),(2203,986395533261389980),(2204,132506654679086),(2205,75264044855604722401665196),(2206,124528251295933721028591641),(2207,1026944421843902609),(2208,16711950551),(2211,8043645190834743615543),(2213,1139534413333717165),(2214,1035927981598785695),(2215,16617236399591422518548664261655207942),(2216,97318255845422),(2217,1085497264045154350),(2218,1026944423521960093),(2219,58034306113265254154682432),(2220,8855301933380123099169),(2221,916113412467674390415538610231),(2223,16107700288),(2225,104576326557677776622018591),(2226,1499200),(2229,1085473625283616910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c10c80ad1139 0x20d403b810f0196 0x3632027c093009e 0x366c33589211776) (w 0x20d475f8ba1181e 0x244410a889d0456 0x216468b891b045a 0x249203bc093009e)) (q (w 0x366c2258077168a 0x20d475f8ba1181e 0x8b448880930456 0x13c42c8d171236) (w 0x2444211844880ef 0x13c42c8093045a 0x2f22056cbc900ee 0x32e0278859045a))) (q (q (w 0x8ac41a910506f1 0x32c4888d171236 0x13c42c8093015a 0x2492027c077049a) (w 0x146203bc9210cd6 0x29b45b04093882a 0xbfc34586891d96 0xe5c59840ad816e)) (q (w 0x32e30a8689062e 0x19c44ee8e6112b1 0x2f640988be3029a 0x1a241948327062e) (w 0x17a435986150d42 0xe8c65940cb8196 0x1a843908b31175a 0xc5c169814d0e26)))) (q (q (q (w 0x169432f8329064e 0xa434485c10b9a 0x33e36b865f0706 0x346232841717f5) (w 0xfec32f80cf1a0d 0x5c3678ca0819f 0x5a47028abc82d3 0x40520b5c65f04a6)) (q (w 0x30ac16986850df2 0x5ae0b5865f0e2e 0x5ac0b9d0111349 0x359402b40cf819e) (w 0xf240bd81810062 0xc6125838304a2 0x1f2c406828f00b5 0x195479887831536))) (q (q (w 0xa401890571d22 0x1cd426c40318706 0xb540a6871903ce 0x1a24689832905a6) (w 0x11b43638ac90cbe 0x33c32f82510062 0x3cfa018c5f71592 0x1a2418b813117b2)) (q (w 0x35940a6405b8cbe 0x1b1c0eace8902d7 0x77e564865f04a2 0x77c29885331d51) (w 0x17dc32f803100b6 0x2b2432f81d48063 0xc601886a10bee 0xc46898bd908a1))))) (q (q (q (q (w 0x2692018c0cf0cbe 0x11dc252868d05a6 0x197c12985291732 0x94401888551d52) (w 0x107c4e340318cbe 0x2d3c32f803104a2 0x16e1af895e8063 0x11dc0eacbd92025)) (q (w 0x1c4c35a80d1045e 0x11dc5ec8f8283bf 0x19cc422426b92d6 0x3440ef847717b2) (w 0x1c4c35a825304d6 0xc5c09880310cbe 0x197c38b85db064e 0x2b240a6865f0d12))) (q (q (w 0x88c6e640d1979a 0x11dc8969131001a 0xca459681df8ba6 0x2b2406885f70d12) (w 0x94c38b87130d6a 0x36c401880cf0cbe 0x269436b40318cbe 0x532018c0312022)) (q (w 0x2ed41239085179a 0x7aa068cac90062 0x43c0d08acf17ee 0xe641298bcd029a) (w 0x2b240188bb517de 0x3c247748be284d7 0x2b245da8253029a 0x9ac0688e730062)))) (q (q (q (w 0x3460188ac917de 0x22c0f681d517c5 0x23440a6822f0346 0x91c15781310112) (w 0x94c0688143027a 0x1d5c5da8bef0cbe 0x2261c18ac90062 0x2b2432f8d651481)) (q (w 0x2fbc5da8a8b0112 0x404401882531592 0x21f411389368063 0x87c42f4089925a) (w 0x2264045c94b1102 0x5aa068c23914c6 0x5ae32f80310472 0x197c2ae86391a95))) (q (q (w 0x9ae70e813083ab 0x7b40d18671048e 0xb54344435f9b4e 0x290432f905106be) (w 0x40521bbc23903aa 0xdde1bb85db0ad6 0x5a4129822d0d3a 0xc411c816b2022)) (q (w 0xede7028be286f3 0x197c0b5816904a6 0xb5473d45198062 0x14644ac8a4706be) (w 0x197c1bc8aad0d3a 0x5ac0b481d51482 0xd7e01882392022 0xd7c4a883770055)))))) (q (q (q (q (q (w 0x94c0b5816903aa 0x5a601890110472 0xc40b4862f01a1 0x197c53d40d184a6) (w 0xeda0b4c42f202a 0x94c0b487a91992 0x10bc4d241698cbe 0x39147a0416982d2)) (q (w 0x5ac0b4841682d7 0x24cc508889e82d3 0xa443e8935126e 0x3714098416b8706) (w 0x238c1fb805e83ab 0x22344ac893f0326 0xab401c435f9342 0x165c09843778496))) (q (q (w 0x24f44b8841f1e7e 0xc5c1bb8f4486f3 0xe0c1bc86730262 0x197c33981d486f3) (w 0x1e745bd843c83ab 0x255c1fb8bd10f1e 0x197c0ea90b11116 0x33c564816901a2)) (q (w 0x40e44cc40d186f2 0xde60c989a683ab 0x5ca1dbcc910dd1 0xeda068c0d10bfe) (w 0xde444941738746 0x27140658bfa86f3 0x177c23380d11aea 0x1c5c06787130a5e)))) (q (q (q (w 0x5a432f8f0105a6 0x341c06884171aa2 0x196438440cb8cbe 0x1d843ad840101a3) (w 0x124c016847b0f6e 0x3ddc1c541698502 0x2b543da43b7871a 0x89c887888b182a)) (q (w 0x255c4b88a27135a 0x8b451a8868885f 0x10bc51389ad221e 0x1a2a217c43312e2) (w 0x81a233d0150dea 0x22c46eb80c51b96 0xe0c09581270052 0x81c79883fa840f))) (q (q (w 0x81e49e89cf16be 0x81c249c6d31241 0x1f942f785a51a7a 0x10fc3ce87a31536) (w 0xc0c21790150a96 0x119c18b831d1ed2 0x273c5af823912ae 0x255c1d08492840f)) (q (w 0x4352249c6970472 0x12b449e842d2162 0x1fec4cf898d07f6 0x28bc2b38d5f1a7a) (w 0x26b43e88d510ae2 0x124c21f82070f3a 0x10bc80a89711376 0xc747b486bd0606))))) (q (q (q (q (w 0x8e44ab8467062e 0x81e4e78b5f0d2e 0x3574445842d0975 0x197459a893d133e) (w 0x15ac2b78381135a 0x81c434857b0afa 0xc7418b8f690d7a 0x255c2a584670606)) (q (w 0x25c44dd8239202a 0x81e4e78b5f0d2e 0x342a1c0d10b1481 0x444c4b5442f884a) (w 0x4322233c00d0026 0x3343454493802e 0x3dc0f384dd0942 0x3a3c59690031646))) (q (q (w 0x197c38784b9002a 0x14408785cd001e 0x5c5f18ff70bb6 0x3b342c98014819b) (w 0x1a243418e050652 0x2f8c7fb80cd17b2 0x43c00b8a411d6e 0xca487440cd9cfa)) (q (w 0xeec1e080148653 0x2b4425dc01717ee 0x25c08781e701ee 0x7740188d0d1eca) (w 0x3341da82390856 0x2222066c00f0bb6 0x14664d588af041e 0xcc423b805101b9)))) (q (q (q (w 0x15f67a6823e8abb 0x3ec441804510fa 0x5c0048dc90282 0x177e11c8893001e) (w 0x22142ef81130975 0x2642ae852f0b8a 0x177e00780170b4a 0x5aa2f0c33115f5)) (q (w 0x5040fe80450afa 0x26644da84bb1b92 0x44c291852f0b8a 0x41642ef855d041e) (w 0x146400b80090b4a 0x3c81585e10132 0xed40ee82390062 0x8fa2bec0cd196a))) (q (q (w 0x1140b5855101da 0x48c6e4814103fa 0x14bc2e284bb1152 0x40f42ae81130a46) (w 0x15f487188ab10ea 0xc428c85e10132 0x40ac1da823903ba 0x5c00780cd196a)) (q (w 0x602066c5a50012 0x420b5c3bf0092 0x4432291c3bb0782 0x148c2218181084a) (w 0x14a4298816b0f36 0x15740288db882d7 0x22ac81e816b08ee 0xcc428c80cd114a))))))) (q (q (q (q (q (q (w 0x8e4018902b0bc2 0x5ae65a83b503ba 0x1f3a0c0c5230895 0x3ffa294ca85041e) (w 0x34024855d0e22 0x41640c080990a52 0x17840ee803102d6 0x14641da82390662)) (q (w 0x2660668cb52056 0x5ae54282190031 0x5ac1df8c710015 0x342c04b81e70232) (w 0x176c2e680cd038e 0x1bfc04c88ed0856 0xed40ee82390062 0x71c2918446838f))) (q (q (w 0x8e401880990856 0x446a0e3c3b503ba 0x71c28cc0990856 0x21c0589112838f) (w 0x2640668e0f01b6 0x14a65208e7d00a2 0x86c29483231965 0x52c54245299482)) (q (w 0x15760f0808702f2 0x79c0a58ff920e9 0x3d4c21681192006 0x157470790f5065e) (w 0x39f402883290b9a 0x119c23b8a410a52 0x2642ec85db019a 0x1a04255442d838e)))) (q (q (q (w 0x400c762859302be 0x3341978f530c7e 0xca604c80510652 0x21c0bc80371509) (w 0xca470780db03c2 0x14a473e8051085a 0x33423384771482 0x71c04c85d90bb6)) (q (w 0x2ca41918b308653 0x119c23b85290652 0x176406681c71482 0x36a0e3c0990bb6) (w 0xc8c3d743299c12 0x290473e80510652 0x71c4528477019a 0xca604c85d90bb6))) (q (q (w 0x1e6a197ccc71d49 0xcbc0c08443077e 0x10ac28c81dd0062 0x71c19483b50472) (w 0x2b42018c099019a 0xc44d5813f0856 0x437c71740318132 0xe0455b91150133)) (q (w 0x19b4215889b1f12 0x2caa066c031116a 0x39f44d8842b222a 0x4fe0f985d70062) (w 0x221443e8f4d1125 0x216c07688628303 0x22642a581810412 0x77416b84650bee))))) (q (q (q (q (w 0x1140fe9059076a 0x217a0c0c1f321ce 0x6048988a8d0412 0x7cc82c85c10b4a) (w 0x219c10488888303 0x8244408d08838f 0x174c0e3818102ea 0x4fa0c0c1f320b2)) (q (w 0xc46e08181042a 0x39f421591150262 0x4fe0f981810bae 0x31b40c0cb3716b5) (w 0x21a4098847f182a 0x71e436866b0cda 0x11240e383210a29 0x217c34e84770856))) (q (q (w 0x211a194c85310ce 0xc845af8b310456 0xca421584491a16 0x4fc2eb85d90bb6) (w 0xa3c1cc8c4e865f 0x268c4e98c5d0682 0x2d32216c0451282 0x11963e58efb051e)) (q (w 0x3d4a255d091126d 0x11942a98e91077a 0xe642558f310f06 0x3e242248447052e) (w 0x10b43368131156e 0x77409580450856 0xca419781fd076a 0x175c2ec85cd0bb6)))) (q (q (q (w 0x1b3c4ab432f827e 0xb240b18eab0c3e 0x3cc41c883a1228e 0x3bea216c3410706) (w 0x26b2232c94d045a 0x403429f861d0d9e 0x154c748899909e6 0x1dfc3e587ff08ca)) (q (w 0xe0c32a842d0f06 0x60c6ac442d83fa 0x155c5d844ab8b16 0x7f4194842d0aa6) (w 0x17642e685db027e 0x4c228cc5d7065e 0x12ac0154529a212 0x39f44cc895109e6))) (q (q (w 0x12aa2aec7c715de 0x15745568ddb09e6 0x146423287c715de 0x176c09f81fd0652) (w 0x39f42d285d90b9a 0x232a232c5d7065e 0x2ab40218acb189a 0xaa021ce7d045a)) (q (w 0x48c0218951188e 0x415c216804f08ca 0x17642e685db0652 0x175c1978e7d027e) (w 0x6946ac802a8087 0x175c021832f1cfa 0xca44a586468653 0x175c1978e7d0086)))))) (q (q (q (q (q (w 0x3ec467588ca8087 0x1a744a88aad1c9a 0xca602185d71cfa 0x33ac685902d0261) (w 0x39342158f891f62 0x10b67778f40865f 0x54c1028ae11509 0x54c36d842c82a7)) (q (w 0xcbc72685d7027e 0x353408e41538086 0x54c0d18e0300da 0x10ac0218e4d18ba) (w 0x1b62eb813f019a 0x1aba066c14f1b8d 0xac116896b1356 0x1b473e869d0652))) (q (q (w 0x175c2ec85db0086 0x10e1168ce48057 0x1a740218edd12a1 0x8740f288388087) (w 0x439c43f885d225a 0x7fa036c02b0086 0x3a5c06a8df100de 0x87c444411d816a)) (q (w 0x1bc101415390ce 0x129c05a8e9701aa 0x361c02190e70bee 0x174c0368153151a) (w 0x1b6015808b0086 0x17dc2538bfd0239 0xed4015808b951a 0x3b208ec5d300da)))) (q (q (q (w 0x64c095890102c6 0x7f436d8d5081db 0x222482188c701da 0x169412a824f10ce) (w 0x412c1da81dd0056 0x11645b3415380da 0x4760a9811d02c7 0x4744ce89670115)) (q (w 0x170403683b50056 0x874431408b8ba6 0x20da08ec83f110a 0x7740fe804501da) (w 0x20ec684821d076a 0x1b42d2821d1086 0xac2e0811d0ba6 0x22242e98d0882a7))) (q (q (w 0x7960a9802b1102 0xe9c0ffc6cf1125 0x1f2c79281fe843f 0x354410f8f310f06) (w 0x7f4022812b10fa 0xed40ee815303ca 0x1704045811d00da 0x122c0e3408b8056)) (q (w 0x22c433885f151a 0x114076889e8117 0x22a443a8d0903fa 0x22c45288af10a6) (w 0x4fc2d285c10ba6 0x1b41da81dd0056 0x47681e88aa8117 0x41540a9c66d10f1))))) (q (q (q (q (w 0x71e212842f1f12 0x71c0f2c0532091 0x11b423582211102 0x1b4015808b2096) (w 0x34c14e844a83ff 0x1bc0e390490656 0x1d943e780a70406 0x34e110904b19d6)) (q (w 0x3cc419583990895 0x1f340e387852092 0x420c095887d051e 0x221406981fd008a) (w 0x222444081ff157a 0x412c1da81dd0442 0x4fc015808b023a 0x25ac02940d380da))) (q (q (w 0x3e240a989b080a7 0x14c7a98425085e 0x3b44cc85c50b92 0x16940fe8045126e) (w 0x1b482583b503ba 0xac04580d3110e 0x3b60668c4680a7 0xbf20a9cb2f10f1)) (q (w 0x80c03d8153063e 0x34c02980ed014e 0x4fc015808b023a 0x1cc46a3405380da) (w 0x325c0c987d9058e 0x10940f2407b89e6 0x218c2e285c9058e 0x7f4022885b00f6)))) (q (q (q (w 0x217c43288510e4a 0x7742d2904b00a6 0x1b4015808b076a 0x219410e888680a7) (w 0x22c0298f571082 0x1e46fa402b8056 0x387c55082010406 0x24dc0c181d500a7)) (q (w 0x28d45c8406d808a 0x193c4d7405380a6 0x1cc440083db201a 0x13cc64b87d90faa) (w 0xd0403680531332 0x16940fe8045126e 0x221c1da81dd0056 0xeec59788d680a7))) (q (q (w 0x398a036c6ff0782 0x10a42128f5303b2 0x80403684470896 0x14e0158053028e) (w 0x1b682382252011 0x1b486f832d120d 0x111c2258429084a 0x53481580530056)) (q (w 0x2b2455c890680f7 0xf041dd806d0117 0x534815805300f6 0x2d3c51340538056) (w 0xcd44bc805480f7 0x22c170866d00f6 0x402a02ac02b00a6 0x4c486f832112fa)))))))) (q (q (q (q (q (q (q (w 0xac813808b00aa 0x1b6c27981fc80ab 0x1e546a887d7192e 0x231c1a0819307ae) (w 0x306c1f888d52012 0x22c2d280550892 0x17041da81dd204e 0x22c186802b00a6)) (q (w 0x402202ac02b0dfe 0x22e71890470446 0x93c069ca5f03bd 0x14c2e7802b0116) (w 0x954069408b80aa 0x14c2e7802b0116 0x94c069408b80aa 0x173c01580550116))) (q (q (w 0x2bcc147402b80a6 0x24247eb405389e6 0xdc4079835880ab 0x2a12045c3e903d6) (w 0x2e605c80bf1c9e 0x2c3a069c36f06ad 0x6dc46d413f8d46 0x2a1411788ca82a7)) (q (w 0x423c44741938032 0x12c0bb41b79282 0xa3c1a08c728097 0x1a3a0e3c54b069e) (w 0x7663e587e50bde 0x3f220eec75d1369 0x77e0d98daf05ee 0xbc476986691385)))) (q (q (q (w 0x79623a847308de 0x7941f78dc915cd 0x77c20d8f111e6e 0x54c75c80170366) (w 0x77e36e826904e2 0x13846fc8c15224d 0x4c40ef80c50602 0x54c60a818083bf)) (q (w 0xfc461741538dba 0x79660a8b5a8303 0x2e8a0ffc1530261 0x2fd44b0421f80fa) (w 0x16bc57c424fa1ca 0x37b433489be84a7 0x3a1212ac6130c22 0x170c2fc429d8b86))) (q (q (w 0xbc64278004858f 0xbde1d185510cf9 0x2a6217ec4150891 0x30f20e0c1c10b86) (w 0x2f92180c2551d46 0x444c542430d8ce6 0xcbe52080ab0653 0xcd615d89db0a1d)) (q (w 0xd6629d8aaf0dd9 0x29021b7c6dd1d01 0x6743e944258bee 0x17dc73e442d93f6) (w 0x5260a487c0885f 0xec232c84f1e81 0x5242a280fb02ae 0x136a0a4c6dd01f6))))) (q (q (q (q (w 0x12dc2698ec1065e 0x7a20abc007076a 0xcbc52080871312 0x21e1da84d1000e) (w 0x7a6039807d03d1 0x142429385f9010d 0x21e0ab8d951c82 0x1514284846d1015)) (q (w 0x9920abc14901f6 0x268449a8885054e 0x1e44577858f129e 0x7a42788f430ea6) (w 0x48c25681570262 0xdbc04383b509da 0xcd428485271c82 0x55e07d85450292))) (q (q (w 0x277a0f4cd93162d 0xc146f783f109d6 0x364c0988b5f12b2 0x28440d87510f3a) (w 0x7a46c98131076a 0x3e1449f40a18eea 0x13c47a18b5f12b2 0x55c6c981310142)) (q (w 0x48c284850f066a 0x15140a48087076a 0x5246b380fb06de 0x14fc04d8a0c810f) (w 0x12dc23c84ed09ba 0x3efc52040a18a26 0x134c3fa85c30946 0x28612a83b50142)))) (q (q (q (w 0x60c0d784d11b09 0xed427680a10b3e 0xcd428984b708f2 0x150c07d836f0246) (w 0x143c15d40a1810e 0x55e10d895a8293 0x2c020f4cd950be1 0x284284846d0dba)) (q (w 0x21c2a180fb007e 0x21c2a181488143 0x2c3445f426581f6 0x428c0028c570136) (w 0x29ac122823b0fba 0x2a1410d8249048e 0x13b422d86d322ca 0x95423f8fe0854f))) (q (q (w 0x28413282a70f82 0xdbc0438543007e 0x21e07d845b0246 0x21c07d88eb02bd) (w 0x28684c89ea810f 0x93e12790e51259 0x1e6a049c2550125 0x85442d426582d6)) (q (w 0x10b448742a7913e 0x151404343059232 0x5445ad82aa810f 0x5220a8c0fb010e) (w 0x5440aa80fb1976 0x23ac0ad4149810e 0x55636d8f4082a3 0x544043854311e2)))))) (q (q (q (q (q (w 0x14220a8c14901f6 0x3692155c471096a 0x105c25c807f0176 0xaac28781490286) (w 0x3ec0438151028e 0x12dc5ad88be8293 0x3ec0a881430292 0x31843f34149810e)) (q (w 0x5240438ba316be 0x52426c803f01f6 0x52605d8c86810f 0x3d0400383b51bb1) (w 0xed4003815f0db6 0xcd612a87a682a3 0x29d2057c255015d 0x2adc710436f8782))) (q (q (w 0x1a8c050445b84aa 0x1a12050c6e90dda 0x95423b446f8dee 0x11d612a8a8a88e7) (w 0x282a23bc2551519 0x9545e0448b84aa 0x12ae12a8bfc894f 0x15ca26dc2550ae1)) (q (w 0x95400a44f184aa 0x4612a8010802b 0x34b2005c2550015 0x9542b5450984aa) (w 0x146612a8be28a1f 0x5722a1c2551801 0x95470b415d84aa 0x157612a8dba8a8b)))) (q (q (q (w 0x38822b5c2551179 0x95477b457184aa 0x15f612a8f0e8ae7 0xcfa2c9c2551e0d) (w 0x954751433f84aa 0x10de12a84368b8b 0x37722e4c2551f85 0x95409d45cf84aa)) (q (w 0x174e12a8cbe8277 0x27822edc2552031 0x9545f945df84aa 0x17fe12a8f0c8bc3) (w 0x1742308c2551a11 0x95412b45d184aa 0x184e12a913a84af 0x37922b0c2550ac1))) (q (q (w 0x954408461584aa 0x191e12a901a8c7f 0x3fca32ac25517ed 0x95477a465984aa) (w 0x1a0612a8fae8cc3 0x104a1dfc255077d 0x954162441384aa 0x1a1612a8e46858b)) (q (w 0x1792077c25501dd 0x9543fa45e584aa 0x1a3e12a8e5e8d1b 0x44fa357c25517cd) (w 0x95424f46b384aa 0x1ad612a8a22893f 0x455235ec25516a5 0x95485546f784aa))))) (q (q (q (q (w 0x70e12a81c28df3 0x1c021d4c2550751 0x9541cb46fb84aa 0x1c0612a88b6872f) (w 0x124a387c2551805 0x95425d449384aa 0x95612a85228977 0x1a22291c12b2151)) (q (w 0x112c67b8e771cae 0x1c467be83210892 0x336238ccb451da1 0x59a390c20d026e) (w 0x1cd62618165229e 0x26655b8cc70131 0x3c5418f87411c55 0x2ba450b47418c6e))) (q (q (w 0x22ac45289ff1d4e 0x18de44f87410c6e 0x42ba3a0c0a91059 0x11546b9475b826e) (w 0xb845af475d88a6 0x20341cc8b388ecb 0x20a4190859315d2 0x1d94351875d11ea)) (q (w 0x105c02289831e52 0x18cc3be8b5e8ecb 0x1c42319c76512fe 0x14e42a585510bee) (w 0x25fc34c88030f96 0x105c4b186cf0682 0x114c22a844f0db6 0x113e3198b5f125e)))) (q (q (q (w 0x200c45187cb0eb5 0x25fc4b1875d02a6 0xa0412041538d9e 0x1c02001c45f0006) (w 0x152c4b485f113ce 0x3dbc00186ed1ffa 0x1f343e28785101a 0x77c45181371432)) (q (w 0xe8c0a989830196 0x1b6c367896312fe 0x113c4a486170cee 0xe5af82e1082e) (w 0x4dc45180c50409 0x200c3e58a190246 0x114c22a83410d32 0xc5af892f082e))) (q (q (w 0xc36d89628007 0x331c22d400392e6 0x262a0a9c32121be 0x19bc4b941df8646) (w 0xe001896f0483 0xc4bb866912e5 0x113e18e82fe8007 0x244a229c3970be1)) (q (w 0x9044b780030dba 0x9061fb90d08007 0x1d6421f8ee303f1 0x17842f844558f4a) (w 0x117e20c8f9888b7 0xa1a227c269089d 0x14e637686eb0d4e 0x228206bc0b501ad))))))) (q (q (q (q (q (q (w 0x20ac42e88390422 0x2294881885e8c67 0x119e00b84668d4f 0x2792380c6cf0d2d) (w 0x1544014475b96fa 0x19dc34b867b0db6 0x16a42d38c7a8cf7 0x8a459e475d8006)) (q (w 0x1d963378c688453 0x346a1d7c5b9075d 0x1dd64d8853710de 0x1e9e005857d1cb9) (w 0x16942e08d2b1361 0x402c18989068f53 0x10542248583198e 0x1f3e18f895a8b07))) (q (q (w 0x429410784751361 0x1a5a3e9c88f116a 0x1b3c4f147d58db6 0x223c45a8c530faf) (w 0x19923ecc9410682 0x402c3d48bc7148a 0x1d4418c83130fbe 0x264409b8c77124e)) (q (w 0x1f4c36789e30db6 0x1f4e0c18941116a 0x3843fac6f91361 0x238400b87d313ca) (w 0xd0444788b51382 0x6ac3ec886d1282 0xc0c181b5037a 0x31dc3588b848fa7)))) (q (q (q (w 0x1e543c7872f0f3a 0x256c51689850482 0x6d445a81830fa6 0xd0430b81ab111e) (w 0x1f4e49281bd1282 0x60c17182ed2041 0x28b44478941116a 0x6d44ad8985037a)) (q (w 0x1fd2171c1310356 0x223c45a90a5041e 0x1f6620b869685db 0x1f4e34b86dd0fa5) (w 0xd0409b8f7518ed 0xed436d89251322 0x60c3e9813105c6 0x6f44a081b5116a))) (q (q (w 0x6ac17687d90d2e 0x283a171c017036a 0x1f4e4f189b113f2 0xbb410a85c31361) (w 0x38d453847f5916a 0x18840b447fb8006 0x2804291853d0dda 0x1ab43c287c5103e)) (q (w 0x1f7c3f087e30d56 0xe9c6958bad0fd2 0x16944e088e10fea 0x5a600188b5026e) (w 0x1aae44782ed149d 0x1ab680b90251459 0x5a43fac65510d9 0x1b3c4d890db13c6))))) (q (q (q (q (w 0x22d20b4c9910b86 0x308c4a081690d56 0x249445a81370b3a 0x27c20b4c9910dba) (w 0x154705895b20fa 0x405c66890250d5a 0x22d409b816913ca 0xdb486b813115ce)) (q (w 0x1b7449280d306ae 0x3724079833721ee 0xb8c004800f002e 0x1f544c887d90202) (w 0x135c64e862a80ab 0x1a5c18c826905fe 0xf746d6869681a7 0x27fc805831901a6))) (q (q (w 0xd2c2d18017120e 0x404171860500aa 0x38a43fa41698fb2 0x24945e58e3d0136) (w 0x402c57388b512b6 0x436c23e84a68d57 0x14244d887d3141e 0x5c590888f053a)) (q (w 0x16941718c230fb2 0x1ab61d186e3178a 0xbb410d829d1361 0x26cc35647d3916a) (w 0x278a356c9e50fb2 0xf7438986ad0e02 0x2f1407983370d56 0xd44331834b124a)))) (q (q (q (w 0x2b9c3e987d91846 0x240078dc905c6 0x40402a816912b6 0x1f5c01c40f3802e) (w 0xab452e82d30d5a 0x1f4c079824b1e72 0x3c00b8dc915ce 0x1541a889250012)) (q (w 0x256c3ec810105c6 0x256a079c90702d2 0x22d4176821b212e 0x168c276869282d3) (w 0x22d409b87cb05c6 0x1b3c2f890da8d27 0x13b42c88e070a96 0x137a356c9910d57))) (q (q (w 0xa7417687139a42 0x5a438947d7916a 0x22d439787d71362 0x178438090da82d3) (w 0x5a423c847f0a7a 0x4dc34986ad178a 0x5c17081ff116a 0x1f2c49289910fb2)) (q (w 0x3cc4b6871381e6 0x3c00b84730a5e 0x1fd65e284b505c6 0x1b3c23f87d721b5) (w 0x1cbc00b853d0fea 0x249445a81370f96 0x1b3c36347d79322 0x1fd6079834b0a5e)))))) (q (q (q (q (q (w 0x2f143eb847902d2 0x1f644928991002e 0x249445a87cb0d56 0x24944c886931322) (w 0x3ec5738a4a82d3 0x2b9c3078eba8d27 0x1f6400b80090e26 0xb8c0b48693178a)) (q (w 0x1aac3fa896c8d57 0x3c0b48693178a 0x13620b4c7d905c6 0x38443ba83990f76) (w 0x26c405b88490432 0x164428485c309ba 0x1a4e1c18ae7116a 0x187412c862b13a1))) (q (q (w 0x1a641c88d330bf6 0x152c3ff872d02fa 0x315c3a9875508f2 0x17ee09b8d7b1c76) (w 0x187610c85f51361 0x13b43ec80090bf6 0x22d4282899101ea 0x212407d82e315ce)) (q (w 0x8445c18c568013 0x38422fdc99110da 0x17ec00483990c3a 0x22d409b84ed1092) (w 0x264407d82e315ce 0x1abc34b40098a0a 0x286c71d45fb816e 0x242c8869305da)))) (q (q (q (w 0x14144c880f509da 0x17ec07d8ae7116a 0x2600b82e30a06 0x11ca2c8c59109b9) (w 0x16442cf84b517ae 0x5c004809b0d2e 0x2492004c2e30a06 0x2f5c4e8461da16a)) (q (w 0x12d4315c4730cde 0x5c04d89d90a06 0x18aa349c09b09ba 0x16442828503146e) (w 0x16463ec801713b2 0x22315c6dd21ed 0x24943ec89410682 0x425c17640098c56))) (q (q (w 0x1ab426c46aba2b2 0x38ec3aa84791552 0x2434b86ab1af6 0x164405b862b124a) (w 0x5c57388b50d26 0x40407d84ed05c6 0x2648385051322 0x3ee48382e314d1)) (q (w 0x164634b86cf20f9 0x1e4c396862b9e62 0x48c3ec89410706 0xe0c3bf862a8d27) (w 0x18ae09187d91282 0xfe43248ec90e11 0x276480b89e512b6 0xf54315881f1282))))) (q (q (q (q (w 0xfe43ec83410d26 0x2480b89e512b6 0x324a315c94105c6 0xd5a324c1270426) (w 0x1563ec805506e6 0x43c43683a10c91 0x1f644ad862b0206 0x15407d88b51282)) (q (w 0x2480b89e50706 0x274c0b2435785c6 0x21244e58211086e 0x1f542fd8743101a) (w 0x5c79887831536 0x405c48389410fb2 0x21b40938117020a 0xe0c02a8103021e))) (q (q (w 0x3ec45a82e30012 0x402c18c8bde822f 0xe641d389e3219a 0x454087886d022e) (w 0x15400482e30206 0x15648383570706 0xe9c08ac6d113c5 0x3ec1c1886d02b2)) (q (w 0x437c35e411780aa 0xe6408b8373888e 0x1baa08bc357120e 0x17ee4f190db1366) (w 0x3b042fd83c506e5 0x2480b87d90282 0x1b6c0ac437385c6 0x2a6c34b880d06e6)))) (q (q (q (w 0x15409181171e62 0x241c4a087d906ae 0x278a02ac0fb0706 0x1f7c367859d0f52) (w 0x31dc527875113ca 0x1a5c36d8991026e 0x382c44789410682 0x3ec45a805505da)) (q (w 0x1f641718009002e 0x3cc84b40558c3a 0x117c4ad80fb8d92 0xbb43e990170b8e) (w 0x1f641718017182a 0x45e02a8009178a 0x405c2e3845f01f5 0x1545e287d905c6))) (q (q (w 0x34c3dc40fb8012 0x1f6430280f30c1e 0xb8c00485a3178a 0x34e02a801713fe) (w 0x48408187d502b1 0x3ec85a8c1b1bc2 0x104480583190012 0x27fc17180d307d2)) (q (w 0x452090c055002e 0x45643681591fa2 0x1b3c412879713c5 0x276433789d102d2) (w 0x2f142d290b50fb2 0x2b744f283f10012 0x15417180d307d2 0x2fe40a0811482b3))))))))) (q (q (q (q (q (q (q (q (w 0x14c44d8810302b2 0xfc44f281210b7a 0x223c06983e915ba 0x42d45e287d901f6) (w 0x34e02a82e30012 0x1a5c3d186db02d1 0x45c02a90b50876 0xfc42c880d312b6)) (q (w 0x15417190b507d2 0x1b3c51c40d381a6 0x3cc1a5852f0d8e 0x2f143ec89d901a6) (w 0x26483800900aa 0x1568148a810481 0x34e1e083bb2015 0x241a079cb1511c5))) (q (q (w 0xe8411440fb982a 0x45e1d080f2822b 0x35ea090c8df09e1 0x17d20acc6b113de) (w 0x18840104169893e 0x278c4c88f730a46 0x8440e4833f0bfe 0x1d543968aa90bea)) (q (w 0x21b416b821103f2 0x2dc42485f70242 0x5c48381690136 0x2492010c0fb116a) (w 0x98a010c0210576 0x1a847fa4121964a 0x5c2e442298e2a 0xbb63ff8de685c7)))) (q (q (q (w 0x2ba19fc33f13c5 0x4fc19f4357802e 0x249400b85d713ca 0x13cc171886d216a) (w 0x268c01083571322 0xa3a010c5f50012 0x2bbc4d18af91f8e 0x7d43aa8aa90ea6)) (q (w 0x22d400480211ec2 0x1f544c842e381f6 0x11da171c2e3067f 0x26421abcd510906) (w 0x17dc2a5856900a6 0x429423a89e50b5e 0x223c4d1801705c6 0x3ec45a80211ec2))) (q (q (w 0x4dc19f40218012 0x8607d88b50042 0x1d72171c7d90c3a 0x1bac2f790c306c2) (w 0x1d442488a010fbe 0x31dc62c8b650eaa 0x256c83e821b067f 0xdce4f189251382)) (q (w 0x430c1b084970eb9 0x1f7c37586ed0bde 0x31543aa87511402 0xc393447783ea) (w 0x164600187288907 0x118a2ddc0030b75 0xc3d844638006 0x175e0018acc8b8f))))) (q (q (q (q (w 0x1c6a2fdc0030ec1 0xc38f460f8006 0x65e00181968c3b 0x3522230c00308c1) (w 0xc78e46218006 0x19260018f928c57 0x382349c0031f2d 0xc14640e18006)) (q (w 0x96e001825a851b 0x67a355c0031ed9 0xc074419f8006 0x1476001851c81d3) (w 0x1eca142c0030509 0xc53846ad8006 0x29600180a48d93 0x38d21a2c0030689))) (q (q (w 0xc29647138006 0xe00187348a5b 0x416238dc3d10a25 0x7cc7a1471f83e6) (w 0x54600781508e4f 0x149208ec71f0239 0xfec50945258bd2 0x134e0f984d28e53)) (q (w 0x1a0230cc6190bf9 0x1b446be46819286 0x1d761da8b588e6b 0x12020ecc53703b1) (w 0x11fc57f4481876a 0x1dd603a871c8ec3 0x3d023d4c6cf13b9 0x2f638e86dd017a)))) (q (q (q (w 0x439a3d8c24b04f1 0x1ace65a8fe90d66 0x1ece09b8f6318ed 0x1ee65d78a731171) (w 0x1eee58581371aed 0x256449f908d13b9 0x434a3e9c9df1246 0x22cc44683411f46)) (q (w 0x2d7c4ef8923127e 0x95457b89ec8faf 0x296c1978f6502fe 0x38046ff80bd02be) (w 0x1c580800f0946 0xcbe38e80ab0176 0xcba08fc11f1879 0x11b4251811f058e))) (q (q (w 0x57c0558b011c02 0x2ec05e8007001e 0x1782003cd670e3a 0x167c52d80130ec2) (w 0x47e38e80bb096e 0x47c8158d710d19 0x2ec05584b7000e 0x41b479f40078e3a)) (q (w 0x1c055ca5b0262 0x170c2df8300800f 0x57e2768e3a823f 0x2d7c3d78e3b1245) (w 0x26c52d84d908f2 0xa4003871d0176 0x168c27680ab017a 0x1e25b8a21096e)))))) (q (q (q (q (q (w 0x2dd41a1860f0bad 0x17442fc40ab871a 0xb1e5cb8130817b 0x441a197c3a319d9) (w 0x34e2137c26f016e 0x19c1eb45a394a6 0x1724436406787aa 0x261410d82131362)) (q (w 0xf5e4ad88b512f2 0xf6a02fc05f0879 0x1d4c21687910ca2 0x16fe57a8512885b) (w 0x30d45b287d50a25 0xa32328c9410682 0xb04384468d813a 0x740cf42c18802))) (q (q (w 0x38e030816701c6 0x126400e85a90a39 0x1f940b381650bde 0x315403087830e86) (w 0x49c10a88cd071a 0x740cd8002833f 0x59c0fa8a4d0bde 0x8543a1872f0fca)) (q (w 0x1a446224003824e 0x118c1a3819b0b52 0x1cdc39c87770c1e 0x7c072851f021a) (w 0x8540b38165093a 0x2ac074401d86c2 0x66c01285a9092e 0x1fa40fa8a4d0bde)))) (q (q (q (w 0x7439f87450ea2 0x2ddc376838f06c2 0x67c00188150f06 0x762ad8215024e) (w 0x2ae422822b10d1 0x15c2072c6d50031 0x183c39140e99816 0x67e7498b5a821b)) (q (w 0x3d5c0628c152102 0xc8c3e7434782c2 0x311c01e8b5a86c3 0x88443f8c151f2a) (w 0x184c1e6449d845a 0x11a42258c0b0522 0x147605983b5063e 0x42047ce8ae5148d))) (q (q (w 0xd1c24e851d182a 0x43ea1a3c22d02c2 0xbfc18f83610cd2 0x2cdc05543618166) (w 0xc845ad88490cd6 0x31417f8c152102 0xd847ab91010456 0x5842f4822d068e)) (q (w 0xd1e18f8d888157 0x2dc134846901d1 0x3d941a38e81063e 0x5842f480ab1cfa) (w 0x3c9c1e640ab842a 0xcc43ed8c0b0d9e 0xd1e48383b502c2 0x2d46ac81db01b1))))) (q (q (q (q (w 0xd1c4f683311a16 0x1ebc5af8221111a 0x58487d82150156 0x211c2f480ab16be) (w 0x2ae11580ab16be 0x2ac4358ad70fcd 0x76e6788b5f2102 0x21b43358b3710d1)) (q (w 0x2d6c0a18e6d0642 0x76c0628c15040a 0x1d8a0edc0ab2102 0x3d9452a8cc706de) (w 0x86445a43478bd2 0x437c82343619092 0x3d9410c8cc7156e 0xd8433681310bd2))) (q (q (w 0x4c404c81db068e 0x3d941a383610cda 0x1b204cc5e903b6 0x3d5c1b783bb18ea) (w 0x894423406d8132 0x1b43618b5f111a 0x87c7aa406d8132 0x4c451a8c1514d2)) (q (w 0x36f47ab88490cda 0x233a0edc06d0132 0x26403681db044a 0x420451a81e480db) (w 0x2b2a0edc1310133 0x420451a8019027a 0x2ac34e814d1482 0x455a0f2c5e900da)))) (q (q (q (w 0x2645af42199c3a 0x5340f2822f12b2 0x17a4036869d1482 0x55c45a40998156) (w 0x24b410d889e82af 0x22ec10d896083cb 0x8ee5a7823a843f 0x2e5a1b0c75f0fcd)) (q (w 0x2f82234c2b70f62 0x173489b41c18382 0x49c62a449d9532 0x2eac1ed451d874e) (w 0xd0428e451f9492 0x2f4452886b08b53 0x29247a783da8d3b 0xe2a361c7830f2a))) (q (q (w 0x111417c839904b2 0x2f441ed83f10546 0xe2e1a087830f2a 0x1b564a7819d1259) (w 0xc5618a83131481 0x400a18dc31b11f5 0x227a38ec14b0092 0x3c840984737a03a)) (q (w 0x8147018ae08e73 0x1c2c15f903c8ebf 0x32b42f480ab1eca 0xafe81e85e91eca) (w 0xf3e1da83cf1831 0x21b4221831f1655 0x316c79a8423089a 0x40f47b282bf079e))))))) (q (q (q (q (q (q (w 0x1452226c0ab0bd2 0x1c2e2f491150156 0x3cd41488d890a29 0x113438584230882) (w 0x40f415f83cf0156 0x3d5a148c5e91eca 0x39215fc5e90e4a 0x17cc3af90810182)) (q (w 0x2ac14882bf1c9a 0xa467268b8681cb 0x42040668ba71509 0x40d2066c0e51c9a) (w 0x1c4409880d90662 0x2104053820300de 0x5d40668887043a 0x87442080ed01ca))) (q (q (w 0x3940ba80cd110e 0x3b605a8856819b 0x2ba15fcaed1e79 0x33415f80ed02c6) (w 0x2f8487f40ed99d6 0x58e0dd8e1b0402 0x8ec0b18d790bc9 0x33ac6ac81a51bbe)) (q (w 0xcac1b6815c82c7 0x58c1ef8449088e 0x33407690331ab2 0x1bec0378c0c81db) (w 0x4c7d88de31822 0x32c2076c0cd01da 0x2ba0b1c55f0bfe 0x206430842bf969e)))) (q (q (q (w 0xafc446821d1486 0x14dc5af8673169e 0x287413b432b85c2 0x159c077856b065a) (w 0x17dc2fa898b0aca 0x334195817484ef 0x2d3c13b40ed81da 0x14dc71189808657)) (q (w 0xf7e6ea813086db 0x17dc066444d81da 0x14544e684aa8a2b 0x3340768131089a) (w 0x1d7412582d8819b 0x3e241ba831f0862 0x4022076c0af1e42 0x2a4819820916e2))) (q (q (w 0xc7c066817501da 0x2bc7908f8906ea 0x38f41e640ed8df6 0x5c1b6823b0dc6) (w 0xdd4076800d0026 0x3b61da8f211f12 0xb6645282111075 0x3b461e8175015e)) (q (w 0x3b60728711019a 0xdb633986db1359 0xafc076813101ca 0x3b60768b2a81cb) (w 0xafe2fb85650a55 0x429419881070c21 0x82444085f501da 0x5d4072811d057e))))) (q (q (q (q (w 0x175430840e5819a 0x3d9461e817505b2 0x3d942fa80cd01ca 0x447c066c0cd01ca) (w 0x3b64be904c81cb 0x32b4076857116b9 0x331c6568caf1ed2 0x3d4a076c0cd0db6)) (q (w 0x41e8048e2f041e 0x3940668fdf1f16 0x39ac5c9411d81da 0xf04220810705b6) (w 0x394455811d019a 0xb6677f82bf81da 0xafc16c8c5b1c5d 0x41c65780cc857f))) (q (q (w 0x1a2216cc0e501da 0x47416c82db064a 0x3b410788ce823b 0x4747be811d057e) (w 0xeec3ed411d81ca 0x223a15fc0cd023a 0x47216cc8b5041e 0xb644d8411d9816)) (q (w 0x39407682bf0cda 0x3b608e831f0262 0x4760e884c10d29 0x33407280ed21e5) (w 0x5c0b588a483a3 0x2a0b5c00d0026 0x12e0a583bf0096 0x3340a0815104c9)))) (q (q (q (w 0x3a820a0c0e501da 0x40ac21383c11f6e 0x3f6c16a82fc82a3 0xa6422142bf8096) (w 0x129a16cc3c102ee 0x5404a84931d7a 0x50413280ff05b2 0x7ac0f8806f057e)) (q (w 0x394076902b019a 0x2641b642bf83a2 0xc961e08ef085b3 0x3b481582bf0d7a) (w 0x3bc21b6c0cd01ca 0xdb4132833504aa 0x40ac15f84270096 0x3340e880e501da))) (q (q (w 0xcd40a88176866b 0xafc213804b0282 0x394076902b019a 0x6ac13242bf83a2) (w 0x3d2219ad02b035e 0x109c025814102a2 0x394076902b019a 0x2d24239436d83a2)) (q (w 0x122c0bc804d006a 0xcd40a5804b012a 0xafc1b681eb03e2 0x3b40b5902b019a) (w 0x390a04ac1d101ca 0x9520f8c56d0296 0x141422482651fce 0x5e40a884a30a92)))))) (q (q (q (q (q (w 0x7c40a083350caa 0x33428485cb0ada 0x394076816b2056 0x12ea0b5c09503a2) (w 0x1b5c39a850d05ba 0x10ac4ca854903ce 0x11b42b685dd0946 0xc9402b425588d6)) (q (w 0x3b481580cd04aa 0x5ac04a81d101ca 0x54422440578282 0x7440a0805702ee) (w 0x25606680e501da 0x40ac19383471ea5 0x26c418a8b2a82a3 0xf0404a81511ea6))) (q (q (w 0x3340a0805702ee 0x1b407280ed03a2 0x19b42c1405781da 0xc9c0f381311fb6) (w 0x109c0b582d50a8a 0x3b481581d10096 0x1124066805701ca 0x74402b804b084e)) (q (w 0x39407680cd2056 0x15e19681508097 0x256005801104c9 0x744025810f1832) (w 0x33407280ed2056 0x39407682d88283 0x3340a090df0262 0x1914076806c8283)))) (q (q (q (w 0x74408783c1012a 0x50407280ed2056 0x3b9a025c0cd0096 0x398a072c1310db6) (w 0x3c400a8c1b0782 0x1d451a80e481db 0x51c0768a2514ce 0x50654780e5944a)) (q (w 0x176422490710e69 0xac12584291592 0x12c813814101ca 0x2a5a015c6d7019a) (w 0x31740a980d30c5e 0x409c55c90df208e 0x3d5454a8b9081a7 0x387407680d3038a))) (q (q (w 0x51c01589171572 0x409c5128a6700ea 0x299c05a80cd0096 0x2e9a015c0cd0096) (w 0x75c5c040d3828e 0xbc40340e5888e 0xdec0bd81770ada 0x51c5338c0b088e)) (q (w 0x3341dd824d0096 0x437c0728a88805f 0x19cc0988739122e 0xb4c07686db0f6a) (w 0x1d40a384470896 0x1ed2072ca2514ce 0xc4c4f640ed861a 0x27b20a0c449064e))))) (q (q (q (q (w 0xb6c16682f90d12 0x3b400a81410882 0x299c03a86db04f2 0xbc07283c1144a) (w 0x3341da804b0056 0xae066804b01a6 0x361c41c821d10fd 0x2c2428b56805f)) (q (w 0x34048808f08e6 0xa5c36f83c88097 0x1c740bf80dd0da2 0x10940a5802b0092) (w 0xac2178fb90056 0xac217408f9f72 0x7840f840cd9f72 0x34e00685f90ba2))) (q (q (w 0x5fc0bc811b0095 0x34c52080490e3a 0xac04780cd0296 0x17dc65a404b9f72) (w 0x12e7dc802b0096 0x24da047d10f1359 0x2c406a40cd83ca 0x3424580910092)) (q (w 0x15a40158a41196a 0x439a024cfb90096 0x12473e804b815e 0x1267dc800d0056) (w 0x26da058c6691fdd 0x2d40a640d3843e 0x10c0a382050056 0x39614880dd8056)))) (q (q (q (w 0xac0a385251f01 0x81407280dd1f62 0xa6402c40e5816a 0x64a02cc0d501b2) (w 0x421401580491c9a 0x3940159101028e 0x2340b140d581ba 0x232a046c5690346)) (q (w 0x15a40ba808d1d6a 0xac2ea8e4d0bf2 0xbc0ba408d8092 0xbe2fb802b0ad2) (w 0x236017808d0c21 0x23400986db0f81 0x354024802f1c9a 0x12ac2678058805f))) (q (q (w 0x17dc22c80490aca 0x35488f80b516ce 0x843de402f805e 0x6410b88ca80b3) (w 0x9fc3c440198f36 0x18cc88f8a40811b 0x2dc09840d58056 0x1a2c756864281bb)) (q (w 0xf5c0988323016e 0x23c06a866b0ce6 0x396015802f0bee 0x1447df84930651) (w 0x17dc65a80e508d6 0xbc06a80490056 0xac5ae808e8093 0x14601780490ad2)))))))) (q (q (q (q (q (q (w 0x3fbc191866907ad 0x24402880b701b2 0x119c2b6856308e6 0x1242b48cb501aa) (w 0x3fba024c02f0056 0x1a9c02540518cde 0xbc01580491cfa 0x12e136895e8093)) (q (w 0xac8a08051011d 0xae36d802f0092 0x2292017c3230261 0x85c5d740499b9e) (w 0x6843f3405191a2 0x24651a8d590346 0x43ec8288227111a 0x3562f489591fde))) (q (q (w 0x108c2138caf1e6d 0xc7c56340d981aa 0x3e2c79b40e58886 0x3640728fdf0776) (w 0x2ac43540d981aa 0x111c06a40d981b2 0x3cdc1b78e5081cb 0x21ac0728423084e)) (q (w 0x36442380d50456 0x3cdc52a8e5081cb 0x21ac07283c10776 0x35406c88470456) (w 0x211c7ca890681b3 0x223406a8b93044a 0x8140378c6301b2 0x3545c980a70406)))) (q (q (q (w 0x8844358225108e 0x311a037c0d9111a 0x39cc03787e7027a 0x894423822110d6) (w 0x1be06c888d1726 0x1a24623816d01ad 0x29e48383310fb6 0x1ad40f1813d0389)) (q (w 0x29c7d3831f1dda 0x3acc048c091200a 0x409c0658f36814f 0x35e1b783b51246) (w 0x36651a80070fcd 0x11e4091853d131d 0x2ec636820514ce 0x1f7c3e28a350fce))) (q (q (w 0x1bc06c89a12186 0x196c3d687f68177 0xb0403484bf0966 0x60c2018d230b1a) (w 0x1bc56b8201111a 0x268409e8091108e 0x1cc43e8881f1c3e 0x1fa43ef87e10e9e)) (q (w 0x387c4d0900f2186 0x277c03786770176 0x1ea2034c0a701ae 0x24636d898f0aa2) (w 0x3146e540a79e7e 0x3cfc0988a3514d2 0xf441da80690122 0x2b6456287e680d3))))) (q (q (q (q (w 0x1a6034893f146a 0x38205dccf70261 0x277c67b893f0682 0xed449189bd11ba) (w 0x54c44680691166 0xc8402e827481af 0x3cfc09880d70196 0xed449186db0d2e)) (q (w 0xc8406b80cb1cf2 0x1b6c79f86970262 0x17636b83b51246 0x248c06588f71e6d) (w 0x60c04940d7876a 0x430c3f4875918ee 0x2234037804513be 0x263c09b89a11842))) (q (q (w 0x22cc1da892300ba 0xfec4ee409380d2 0x263c04980d98aa2 0xf14240409380ba) (w 0x2234508855113ba 0x3cfc34b813102a6 0x1744c784170126 0x1a445983b51246)) (q (w 0x1efc44640939342 0x332c2a8818b13ba 0x1bc022900f0f92 0x22cc1da8923026e) (w 0x268404984f300d2 0x2232072c05d131e 0x403c2d6839918ba 0xd040ce8fb316ca)))) (q (q (q (w 0x24c27980e5127e 0x263c09b806f1342 0x22cc1da892300ba 0x2aac332409380d2) (w 0x1e2474e8ae90aa2 0xbac13f87170262 0xe441f88363057a 0x1e443968bd107b6)) (q (w 0x2d943a987550732 0x1bc4de88dd18ee 0x263c09b81610866 0xd0403488b300ba) (w 0x24c1da8923127e 0x1b1c11c866481cb 0x1c5408d82dd09aa 0x3f8c0f581ed0e2e))) (q (q (w 0x60c0c4888d0856 0x24fc03488b301ca 0x34ac1ff808c81cb 0x1f7c5e8833d0722) (w 0x1d543a887910e5a 0x62481490770ea6 0x3942d285cd111a 0x10cc03789bd11ba)) (q (w 0x1744c7813702c2 0xd0404980691166 0x3961da8923127e 0xe4469583fd0119) (w 0x1cb43ef8bd10582 0x1d543a88791103e 0x4dc63b8b650ea6 0x344231408d8682)))))) (q (q (q (q (w 0xec43c4878b0802 0x3441b1836681a3 0x17bc13f854d0a9e 0x1f7c79883911a56) (w 0x1d543a8881f0e5a 0x3212068c3410ea6 0x3b627786a90a9a 0xbbc01287fb0149)) (q (w 0x50641387850722 0x15d40a3c6cf1e81 0x52e4ee87fb108e 0x3b4219816101a2) (w 0x24fc1a080e513be 0x22cc02e898f026e 0x1bc1da892300d2 0x120a0a8c8dd137a))) (q (q (w 0x1e141218391004a 0xe743cb87e90802 0x5040a88d2b074a 0x6540cc80d11af6) (w 0x3b42198161011a 0x24fc1a080e513be 0x22cc02e898f026e 0x1bc1da892300d2)) (q (w 0x52a0a0c8dd137a 0x32343c187e51a56 0x26f446e80d10282 0x3b40b0843300de) (w 0x24fc1a080e513be 0x22cc1da8923026e 0x34602e898f00d2 0x17ac26f847919cd)))) (w 0x283 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,71281879755114352782148243267682295833),(2,1035928528602734689),(3,1794187),(4,131956093378672),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,58034269170234212299620385),(14,164713282907300581937537245383196120678425),(16,8855450546118566215735),(20,14362787926),(21,1761313),(23,132503030603822),(24,9335137991967364071457),(28,8486322025807343861928),(29,117660295028871),(33,1008911880117485601),(34,16980123835),(35,139102986379445),(36,878307491057991713),(37,9150449838560012861473),(39,12214255649),(40,614076294640216609290952581153),(41,34760011924706101771321366),(42,29318849468124207614500886),(43,596754805902705669437358473249),(44,72543850833281343355224119),(45,9150593972439249518625),(46,968380033025261665),(47,284745856294081232413839851546),(51,1414163272303001611),(52,869282149525438561),(53,2332739577330310856679650824142879),(54,106112536551457),(55,7114334241),(59,131956831862838),(61,16980517089),(64,869297544567668850),(65,8892204438073652748433),(67,1728663),(68,8265006138415385100321),(69,66497856896849515814010995),(70,93546610447365407402543579115395911905928722279251992),(71,8486511185786645037089),(72,127000707342425),(73,981890831907373153),(74,554651545608169674432371097633),(76,9664471073),(80,7626810007714493832351594782195768),(82,13903901385238838151036934),(83,58280626561071),(84,6899870500373311791134),(85,6509830169),(86,76171218786117066960502929),(87,123709488119965),(88,1008911880251383841),(92,67706930236360894014677025),(93,132504104689710),(94,1013428676837523613),(101,139104395567159),(102,8265006138415519318049),(103,1139543211574140983),(104,58337533674315249653391452),(105,9298167925029865488417),(106,105560230600737),(107,76473450412166855472857194),(108,513468638146797655),(110,9731956782),(112,309515236545769524621889232925),(113,214036185039945389884543622185169514101459907418177551),(114,76471679371591398235914337),(115,1085489020795371696),(116,869291496851210408),(117,2028471242300489109506482273075206),(118,37783175050991113221849110),(119,8892375600152152965314),(121,284745856257174233466464870422),(125,16107430035),(126,65893393987035604224016527),(131,67706487500997274711064609),(132,13651113095330942828587),(134,247603725516224686323537100806),(136,72846525437937515333279914),(138,11806208971389616201745),(139,284745856257169717222252421142),(142,276895188119542529707702894009510433681369394770706466),(143,68010231800598452325449761),(144,10847766404543237382150),(146,9335169526511208865992),(152,1425454),(157,76473708761179823499968706),(159,37783396492984790827851801),(160,2880386919247455449561810877210646),(162,13288988817),(163,2039982),(164,1302667),(166,1008911880117420065),(169,1085473624813707417),(170,1761454),(171,8855301933377975492641),(172,299607786041985620508739362830),(174,98968060395688),(175,63774047033422727061168142),(180,1843342),(183,1139547061341700301),(184,11745353867),(185,36574286156377732552253472),(192,986391134678016061),(198,10201391128),(200,9298023790046486437952),(201,67706930105748257946779681),(203,14942272545964605792262),(207,6457112614357087404170),(219,4868238865723254535751849076211744),(220,986393883255758912),(223,986391134678147211),(224,1013430325769355422),(225,106115490013355),(227,537320987417808517285672173590),(234,8265123215508995792923),(236,71284395073505132211378290059744043040),(237,87421711753262),(238,9298276029017134923869),(239,1085491218274967697),(244,8302025744948450189458),(254,14362001441),(255,1040434328931033134),(259,139104932905062),(268,475421871456965930291498664000),(276,113648362109707314510372920),(281,262473513392659557448776220682),(282,596724881225056973188738842653),(283,9150422796064212107291),(284,139104932995265),(285,94018043199622),(286,873796743799586950),(287,9150684056530854494322),(288,11584848044704326213661),(289,14905419600110310195234),(290,873791246241448070),(291,873793445264703622),(292,873797843311214726),(295,1135012671697158205),(297,104576695600647841765367834),(299,810744151738220686),(301,14351832620417824284678),(302,15385102504420222361626),(303,765690008891220007),(305,10847144907794660253702),(309,87421443170350),(311,1085494516071653521),(313,8560329705973257519281),(314,837766299459616934),(315,1085491219684409537),(321,427413762655321143917864083924467887513646),(322,29233222134314316329594321042099601097795785900042),(323,277330306866150144393750085666),(324,10552181674938504306717),(326,14351814606019314769930),(327,12618090910408166268950),(329,1035919732711039073),(330,1049440979571302569),(333,7505115550092362133623752429551632),(334,1013430326775996573),(339,6862900447730471485473),(341,963886332492996754),(343,1085463729074856075),(345,8080637770274096636019),(346,95669055742090),(347,102266125508746),(349,1499250),(352,114859537981668596111482906),(354,9187564032779477336240),(355,837760799686606894),(356,1116998272919207993),(357,72846488039983529633185824),(363,83566574952471),(367,1035930730847658123),(369,131956496031856),(370,3288653839),(374,126034796857414182844719159),(376,8486340044054143639649),(377,1116995523670302840),(378,1116995523670524024),(379,36574175444400187866800160),(381,8782716688776668839248514517295126),(382,106115422879901),(384,68009604498690164172914721),(386,4422025862299828705672540457263126),(388,2535585955985303143781221217329166),(392,2271877479334687806636249575604240),(397,8264938578374533824545),(405,132506252402881),(407,7626953570371634206016490975977494),(409,1139547611097399488),(415,1349350269887736214376939605601358411091664922),(418,143617366974359995321851920390),(422,102816485367922),(423,14564114486),(425,102816350888050),(426,837769598330101906),(427,9335065932723656384706),(428,36573843362474465589395478),(429,1012672734756945604285275889698),(431,4422040718791956252649551070421024),(432,131951194357894),(435,14020088496554242416693),(436,7870367244415686452791706793541649),(437,139103322177693),(441,2765619107595204950145381918234197714673066010),(443,8486344547104082747565),(444,9150566931048664883227),(446,544759813944144032382082695302),(448,1008905832937685025),(450,1622031),(452,1072109273214080734491128037431),(453,1059735010793124028277760385050),(457,309521584070576447957741568032),(459,139103724904669),(468,136904298946754),(471,309521584070576445756839034909),(473,873803891430621217),(474,1581239),(475,767611684168065468537604784168),(476,864778000343236641),(483,9187577559522083152025),(485,132506654736551),(487,136352395272344),(489,6491138615640113003696900110884896),(495,13087531054),(509,2039922),(516,123617277192009961460531234),(518,1000293334364073784938147889181),(519,2515266397298923014271456770277404),(521,75264524637605818181157058),(523,1892466),(526,842266599142613106),(534,47688224791941319975341748846529298454),(539,136904298741917),(540,96768768680071),(551,1085494515534733454),(552,1117025214175854790),(553,139103724904664),(554,1072108970650359255324858507286),(557,1013430327178756290),(558,42041297796418856933272514776873041942),(559,842272646657949843),(560,19109802627395240610011181250072821792),(562,126456320942215),(564,569508639837290073493062369414),(567,1121528814205608112),(569,116561924391106),(570,139103321997465),(571,1349350269887736214376938461898709597021224982),(573,1468229558448218118),(577,1823976541990764550),(581,977399330331181209),(582,126458200146120),(586,213862125977699),(590,1139531115335729310),(591,15101304974),(592,9150670556178675351720),(599,76473708756653131980701811),(600,12765628834200420605963),(604,119860459298954),(606,337597330710339236539262759284722513477661),(611,4125806661722910743014263376384913609589063714),(616,105563720744993),(617,100615783194655),(621,1121520016837673154),(624,1597582),(629,1139527816330846322),(632,1013429226861772953),(635,12470404365078758055954),(636,9003029042994028437618),(637,1292611164287197206),(638,9335038907827223019674),(640,120410819158130),(643,120410684416114),(645,963886882650996851),(647,1121515617918664857),(648,13490045063),(649,14362820694),(652,1139532215182966941),(654,36572035410388216220696601),(655,52178486814857015110190098567072727066),(657,11437526309087280939033),(660,1085494517279367214),(662,14315123814493904920648),(666,846816880043695580120248672326),(668,511804786755282129721090455014657052999714),(672,132505782657239),(673,121510599082126),(675,896316391606640786),(686,9335092953221707653274),(688,1121522765683957964),(696,810744701695393960),(697,869293696008708238),(698,1121502421832638609),(699,1085462628489371790),(700,16174096433),(702,842273747646120104),(703,5829873750960857423900),(704,1117016417008943256),(710,12765583798203610259485),(712,1841990940500246534),(713,7121294495597609738408),(714,11807001702232020680736),(715,8892204445222357557421),(716,136905372278830),(720,13288718411),(721,309504657079788835163043348512),(724,299616248301339463385859964953),(733,307039356319764441765379637276),(735,127006076420182),(738,123708749922457),(739,1824012830304206920),(740,123708078530713),(743,98967590625448),(745,76473450457220447221768386),(747,1747451636638908488),(749,9335038907827155951770),(751,6936818041063652671602),(752,1013431426891710658),(753,859166961513258265664530341919),(758,12618090910408166268998),(765,1769969634775760968),(766,58035339135439730027274273),(768,7084369463005371957271),(769,68312389427989571186147442),(770,1859699),(773,277331515939561726010775109666),(775,1751918947952836614),(777,9187347845152077373612),(778,1139516821147476125),(780,7084391982655930638369),(782,1769933346462318598),(784,15089702383366206349318),(787,1085494515601825934),(788,127007150366862),(789,15089589791726120427526),(792,13282160193960348811304),(793,864778000075456545),(795,75263897281646633958195230),(797,67706303038051334840655903),(799,123708078497937),(800,849264650346164774728439889952),(803,98967926169768),(804,14942425704640249831496),(805,1117019163707097185),(808,4868318102952823195198354429837343),(812,8892285518812213018793),(816,869298093652418713),(817,8855504620655008465011),(819,138554371711148),(826,1751961834812653614),(829,55010737023482839251558492),(830,4464621020978478514208),(832,1139534415481462988),(834,76473450376141908490027165),(838,117570065252510226595323919),(839,1085466478256726191),(841,15053106169082507141192),(843,1966310),(845,15906611389),(846,299616248522722925113529073690),(847,1099002567986659442),(851,878307491057958945),(853,15052993577442286829597),(854,15052993577442018517068),(855,1040451924674494606),(856,11806461178467179749408),(857,864787346327044129),(859,1139531664151781490),(860,134704470073458),(861,1139547609620979900),(864,9150404801458388541468),(865,8681307118151712408278467210526746),(866,126035128903319903525101618),(868,1747451637511389201),(869,1621353595046060072),(870,15906480326),(874,8043645209524696244251),(875,1761394),(876,7158178972145177116786),(880,1117019165787865203),(887,2398324453952576544793),(889,1085468127255675049),(891,123708481487005),(892,123709756555417),(896,2040048),(899,14832738439),(902,7158129427602614665262),(903,1013430876867494082),(904,123158255755360),(905,963203790936997240536834424849),(908,76171477306276164394156204),(909,14362001467),(911,1008892088638775327),(912,26296534919090934823247901),(913,14315123789751604543522),(915,981886983817388059),(916,120409073803378),(917,15089887040847405711394),(918,3449143),(919,3514655),(920,3547451),(921,11843201539279130345503),(923,6862900449929494741025),(925,3350805),(926,58639839069354977142194310),(928,56523739139064219654430750),(929,3514649),(930,3547417),(931,15638020264),(932,3416349),(934,3514653),(936,3383583),(939,9150593972441799458873),(940,3547423),(941,16913399932),(946,8486511163792989823063),(947,3186983),(950,3187015),(951,1468213065706496006),(952,15638151369),(953,792729751953481863),(954,14698111115),(956,819754099772031030),(957,10603585566),(958,132506721984687),(960,16926990841650492131688462),(962,3547447),(966,3350841),(967,3383611),(968,3416379),(971,14020088512500852293692),(972,869298094524981417),(973,711649014735487006),(978,3547457),(979,76471457997162163891142791),(981,69521130730605173451858054),(985,26297162157928485549760538),(986,1035908187906162790),(988,41210611604507597074156980532410581022),(989,1080963976730959895),(990,1080944184179867760),(991,1121502422637977753),(992,126453636219014),(993,3187027),(994,3383639),(996,284755528881373903497283764246),(997,3514711),(1000,3383643),(1001,792357796619728951528634794016),(1003,5111627788827380079354760867504160),(1004,1966194),(1006,1116972981198831736),(1010,3514721),(1011,80273610948714),(1013,1884387),(1015,15436791894),(1016,1117016417277493400),(1020,136355079839911),(1022,1860050425496748082),(1023,3416435),(1028,37783396492986988307603485),(1033,2332724718724998253256490438705158),(1039,3416445),(1040,9298276038363789746376),(1044,3383667),(1045,711652313672458273),(1047,94905288935630121780789279),(1048,8486497689285172986050),(1049,1103499570611110003),(1054,19647110820264355939172366),(1061,299616551602849651702133833759),(1063,102266863739015),(1072,124528251295934270784405529),(1079,8855256894083166822423),(1083,1843289),(1107,14832738502),(1121,819735405792378934),(1125,864771402066083904),(1127,16107405340),(1128,9150449851753615007760),(1135,15101173917),(1137,11806208973589243494429),(1138,1520408451906820673887040109669524083173931992390272499734),(1139,132505983885488),(1141,1237127),(1143,120411087610010),(1144,13288988831),(1145,438268557303517604303000043549),(1147,1139531664957284466),(1148,16644882552),(1150,15839576240),(1151,309521584070535900715876286496),(1153,990912325082046578),(1154,139103322202328),(1155,1966254),(1156,1139534415481421978),(1157,58639839069350577887559794),(1158,1013430327044579443),(1163,118210050777247),(1171,3914940843157395123115444261830678),(1181,100067303481398),(1190,846816881224440323224990384150),(1194,1085473625552052390),(1198,284753715308082447079826571286),(1202,15436529718),(1206,842270998531358858),(1213,138554371522732),(1221,132506252230832),(1225,9335169523761758765171),(1227,856689267160496350483743719446),(1234,9335169526508390031475),(1258,9335169526510470668403),(1259,16913318012),(1267,9335169526510873321587),(1268,6936818044912748806259),(1272,19647258430245742634549270),(1273,1400971),(1274,9150621011629736509529),(1275,1292568831210160160),(1277,10551947470165694996502),(1278,13557424273),(1279,873804443132747949),(1280,3449209),(1281,3088705),(1284,8264979067335235330075),(1287,36574286124867380446691360),(1288,29319808829440772280672285),(1290,1654799),(1295,14430052491),(1299,139104395993282),(1300,86441553801713007995387935),(1301,708131022280062442320593084447),(1303,9187564042676491477209),(1305,581647),(1309,96768164479022),(1310,10551947470165694996494),(1311,86441775180659589822799886),(1312,1008911880251637793),(1315,15436611648),(1316,11437526296992653131814),(1318,10551974489564368805902),(1319,37781108803955435071840278),(1323,8154325639884241059904),(1324,6899902032168378056819),(1326,9334894774494520754291),(1328,309521584070576447957808676896),(1330,1139513522008596634),(1332,11745353882),(1335,37781108803954885181751310),(1339,160949132097927575430135726094),(1340,37783211994006760236449824),(1342,29319845736440270149992480),(1343,96768433111086),(1344,2580767),(1345,37783211917454912755327005),(1347,6862904954082770862138),(1352,139102919434394),(1353,138554640236747),(1354,16980386011),(1357,3383607),(1358,36574286084320138514333728),(1359,215421213946507966182341214239),(1361,2810167),(1362,76471716269595242729095282),(1364,3449175),(1368,2547999),(1369,7896026205551691227270),(1370,11437233557518913028111),(1371,106114617548957),(1372,139101174358189),(1373,8043645194137707954209),(1375,9150593984536427307062),(1376,299616249703454172813558284317),(1385,9150593986731289845789),(1386,96217939026059),(1387,87421711753363),(1388,102815008759955),(1389,869297544769192109),(1391,29079742750146929419105613692732178458),(1393,788217356501565579),(1395,96217939001494),(1396,1085473625686343855),(1397,50478224155869445255217178),(1399,3416411),(1400,1022573837773095336522956595222),(1402,15503909006),(1403,132506721984685),(1404,12765664863547799822362),(1405,139104395829424),(1406,7158142941151282643090),(1409,127008022847647),(1410,5239285192883954139162),(1411,1134992875118633051),(1412,10604126238),(1413,16107421726),(1415,4464634531228745654297),(1416,1134992872366907451),(1417,8486340029205837258813),(1420,1134992875118403645),(1421,19647110820264355939139598),(1422,8265123215508995563547),(1423,76473450412170705508991157),(1424,309521584070553915114050027549),(1427,8486340030308973068315),(1428,132505715417264),(1430,14631510217),(1431,15033172015),(1432,15033811040),(1433,1135030266030686301),(1434,126458535788749),(1435,15503581319),(1437,9298276038363789721742),(1439,1085494515534741673),(1440,287236849089221411937397956634),(1441,12654984380961251581974),(1443,14429569159),(1447,195),(1448,37783211921949166198521888),(1450,3039543),(1453,788217355763269766),(1455,1425515),(1456,138554371571884),(1457,9150593986729276547159),(1458,26296202859679909463449626),(1460,102816753819802),(1461,66497856869814173953056908),(1462,1013431425616298014),(1463,16107913306),(1465,9150449853955188408377),(1466,13872496542212319518776),(1467,13872496542762679066649),(1468,9298275992726473170974),(1471,9298280541962209165506),(1472,55616786497414924738887814),(1476,1116998267818156087),(1477,136905372336297),(1478,11208343687),(1479,13651153631026661179442),(1482,299616249482075199291347124249),(1483,837765749099577482),(1485,1116976274834137143),(1486,19647258443765338347929626),(1490,72846267115957694104092848),(1492,96723216019022085041291296),(1494,36574286124867380379582496),(1495,9150449851754554531870),(1497,842268248410013742),(1498,1116999922856960055),(1499,15237960912789815353375),(1500,14430060745),(1502,1121528813870096557),(1503,19647258430258388293386262),(1505,139100838338653),(1506,990912328639144083),(1508,12214599734),(1509,96218677321870),(1511,837765749099683982),(1512,11585073225236054728730),(1514,13288857646),(1518,16175136817),(1525,1139544860908855483),(1526,1396207697464320022),(1528,127008023068814),(1535,138554640236765),(1538,13872496542762007986201),(1539,113643639274792352479641625),(1541,12953493680),(1545,15436283928),(1546,11745353875),(1550,1562782060006227994),(1551,131954281111616),(1553,120410617782426),(1554,10551929440923711389721),(1555,27808651491856696322809878),(1556,309504657042854804172140847118),(1561,13873036977466138624049),(1563,134702725243050),(1564,10551803340134145040406),(1566,711654513233231905),(1567,963853891262038105),(1568,12765709902292852490266),(1569,1269899),(1572,27506087995559712257204238),(1573,120407194837134),(1576,1396214294534086678),(1578,16926990841650492131721238),(1579,26599578134303431016497166),(1580,26599578080272879938953242),(1581,106115221495953),(1586,10671538315),(1587,4612122915974116999197),(1590,13288857739),(1591,15101296729),(1594,16174817453),(1595,10551929453568162258970),(1596,130307229155533),(1600,12885426223),(1605,127005338452103),(1606,11437373169657520209951),(1607,111611974123661),(1609,309519768837001462063827255318),(1612,15503638614),(1613,869297544366366874),(1617,14631403718),(1618,138554640236748),(1619,1008906379672862737),(1623,106114214731921),(1626,1008911880251736097),(1627,72846488039968136470396960),(1628,8892199942172486000808),(1629,14698143883),(1630,981886983818403975),(1632,106115490029721),(1633,9298276038363789754568),(1635,106115020071065),(1637,27808651527870649867649046),(1638,126458200129675),(1639,96768432914478),(1642,27808651550416138681237526),(1646,15033311328),(1647,1139544860908806301),(1648,12618009843415447429145),(1651,284752808613717738307371589654),(1652,13651113095330674655303),(1655,86749319432977109074837529),(1657,8855306451275415355536),(1658,4612122915974116933661),(1660,15436873824),(1661,104576695600647841765384221),(1663,36574249186331140179812377),(1666,1558357077675171922),(1671,9597673518),(1672,111838699131638170830815282),(1674,990912328974688403),(1675,15100985398),(1676,14905428604010761609222),(1678,11585253399457786454071),(1681,14020088505352482938909),(1683,864777999537676319),(1684,138554640228553),(1685,12987052816778924843040),(1687,69521278372123853106266246),(1688,1139544862318362829),(1690,11806479192865622130720),(1691,10200932376),(1692,11806479192865622065184),(1693,1139544860908806325),(1698,72846377850447738093035693),(1703,11437499272096353927190),(1704,139103657795805),(1706,1085473625619234989),(1707,114859759342597481028821024),(1708,10671571089),(1711,126458401571018),(1712,102816485294234),(1717,103366643605651),(1719,103375185313602399407587400),(1720,15503802569),(1723,16107618358),(1725,10551929453568162258958),(1727,12214657078),(1728,29319808829438021958082586),(1729,127008626122806),(1732,96768768655505),(1733,1040428282691068039),(1735,13557293102),(1736,986375739837407374),(1739,8486322025257252274310),(1743,12214255663),(1748,309519770017737215563647942678),(1749,1049465169229701254),(1751,103366643761299),(1753,66498447057536491931697290),(1755,10551947455322220896270),(1758,711654512695975969),(1759,9297870667657008095262),(1764,873796744135131270),(1765,69520097636387947350704262),(1768,138554371571901),(1769,7158124910807975280774),(1771,118209245339783),(1780,11437499272096421175334),(1781,118209715232907),(1784,963870386017198219),(1787,138554639982734),(1788,15503450247),(1791,1049465171377447046),(1792,1035947225669755014),(1794,136905372827849),(1795,12617969311018801094687),(1798,12987070831177165439005),(1800,26296202859679909463449614),(1804,851282595967000742),(1810,284755528844466903999347687453),(1811,7158183480145401471146),(1815,810742502202261534),(1816,864790096045736000),(1819,36574286205931623916429337),(1820,986399381686542483),(1826,139104395583661),(1828,8264857502583775559738),(1829,8265123232005697019962),(1830,118208171581587),(1833,309521584070576447957808644128),(1834,986391685037899935),(1844,12618469225971206258775),(1847,8892141388779454971934),(1849,87421443252359),(1851,102266997956777),(1854,1008911880251703329),(1855,16711401502),(1856,15436333086),(1857,132506721837225),(1861,34760011924705551143452694),(1862,132503836164269),(1864,1117015867252736089),(1866,8080547694432385876102),(1868,1008889886528970839),(1877,34760233285634986286137366),(1879,119860458799242),(1880,119860257472650),(1881,131951059877985),(1884,6457112614357087371398),(1888,15101288605),(1893,128106460790951),(1896,76171477306276163790143656),(1898,1085469776590266534),(1899,69521278372137046104948870),(1900,96768433053742),(1901,12483657899),(1903,309521584070549423609117614102),(1904,1085491218274820249),(1906,106390084357094681826557981),(1909,58639654547857848767987850),(1913,132504104607790),(1922,1117020812505112735),(1924,1139543211641249949),(1925,1121499673859096746),(1931,65893947393870761792094364),(1932,93469629595694),(1935,990912328102273181),(1939,132506654736553),(1940,132506654875817),(1941,1040437628540108969),(1942,66195846802871445708161179),(1944,11437499272096421175318),(1945,1139513522210095258),(1946,810742502202212376),(1947,98967590600810),(1948,846779546028318867),(1950,80273610948655),(1951,1884207),(1952,1884334),(1954,15436562490),(1955,684613670927802423),(1957,3039519),(1958,299616249518986732075724759071),(1961,1008905284121591904),(1964,299610809168213914324107051039),(1965,596758430023459518457370312736),(1966,702640713820807199),(1967,86445058993852977741291542),(1973,1085473625619013777),(1975,11437373169657520111647),(1976,79167991570447),(1977,12618117929805699014681),(1980,7932973744041330139274),(1981,131956428595296),(1982,16107962464),(1983,710595718614070529746301829142),(1988,106115489980561),(1990,299610809352780439751368302624),(1991,206716307021912),(1992,1085467577567010958),(1997,123617129618052973334986786),(2002,15503335559),(2003,96217939001489),(2004,14352026281799475060742),(2005,132506654728361),(2006,837765749099544711),(2010,240186664156269352916145717279),(2012,14429708423),(2018,87421510402183),(2022,819751350858735758),(2025,130304208887976),(2028,11437733493362508881970),(2030,8043618185727237677083),(2034,132506654679185),(2036,864778000343892001),(2038,1139543211708489904),(2039,1008911880251326497),(2040,8597218666330316988586),(2044,8264983604474263158880),(2045,8265123235304366096417),(2046,113643491624268673533354039),(2051,74960116241692341310070841),(2055,1135026959979126877),(2058,139104932995288),(2059,1139531116342124698),(2064,10551803340134145040398),(2065,1085473625417269264),(2067,139101174407321),(2068,10551974491763392094230),(2069,1008893188419747873),(2072,36573585121568230725640221),(2073,106115422855313),(2075,8855301930079440609313),(2079,1966127),(2080,9150566947541339070491),(2082,106114617548942),(2091,8265006138415116664865),(2093,1499183),(2095,1540309143792574486),(2096,2039855),(2097,284753715345052498618726211606),(2098,132504910127280),(2099,1085494518420791472),(2101,16643981425),(2103,16644964472),(2107,284752505349182113926925770781),(2108,9150593972440189042721),(2109,7121285482350571135129),(2110,9150666030035837517881),(2111,1008923974476578905),(2117,131956832157786),(2118,96718677800160054364004384),(2119,29319808829438023770046493),(2122,131956832206944),(2123,986394433817034909),(2127,284752505349182113926925770778),(2128,8043492068451037167649),(2134,1400667868462891030),(2137,106114751733806),(2139,136354877866097),(2141,7158178974346951868550),(2142,1085473625686343726),(2145,12987070831177367224352),(2146,15436316700),(2147,15436824666),(2151,37783396492999085485940824),(2154,12765664862997775466522),(2156,4543710409148386094868209466605594),(2157,9150666047630171045977),(2158,9150593984536695742522),(2159,106114617516185),(2163,864778000343957537),(2165,14429839495),(2167,131956831944768),(2172,284755528844466903997535723542),(2174,132503030800430),(2176,1008911879848984609),(2179,1085463728604979342),(2183,8486367051903113371681),(2184,8486322015906839584791),(2185,58034269170230913495998497),(2186,67706967188404633487999009),(2190,16107651130),(2192,10551947467966604615705),(2194,58639802126322834567553158),(2195,7158178969948368552070),(2196,792340264944765192415425789984),(2199,8855446047466539458593),(2202,53497365842395795596451862),(2204,132506654679086),(2206,124528251295933721028591641),(2208,16711950551),(2213,1139534413333717165),(2214,1035927981598785695),(2216,97318255845422),(2217,1085497264045154350),(2220,8855301933380123099169),(2221,916113412467674390415538610231),(2223,16107700288),(2225,104576326557677776622018591),(2229,1085473625283616910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52e42385750261 0x175c31087130146 0x26f446e854f0d5a 0x1744c7813700de) (w 0x1a445983b51246 0x124401380ea82a3 0x4dc6738e0702c7 0x1f2c5b28e1100c2)) (q (w 0x5ae1a08c8d0f06 0x5ac2a8815113b9 0x38445b287830e5e 0x1bc4de88dd191a) (w 0x4dc49f834101da 0x1a445983b51246 0x3442da805d131e 0x31da0b6c0e513be))) (q (q (w 0xed4491806f02a2 0x15444ee80691166 0xe2a0a8c05d131e 0x4c4310835d0ae6) (w 0x9fc17780250762 0x1d54397872d0722 0x1544356878d02a2 0x58421989bd11ba)) (q (w 0x4dc49f834101da 0x1a445983b51246 0x3442da805d131e 0x26c0b680e513be) (w 0x54604d84fa81db 0x18740a987690241 0x9fc17780250262 0x14f2090c7830722)))) (q (q (q (w 0x4843e58e0702c6 0x54463b81950332 0x263c09b806f01da 0x22cc070888d00ba) (w 0xd044de88dd00d2 0x16d41da8923127e 0x5b407289df01a2 0x1ab4248853c81c3)) (q (w 0x273a076c5b50d26 0xb4130853d0122 0x248c02e898f026e 0x24603488b3076a) (w 0x2f4420083fd0e55 0x9fc07680910c42 0x1e443968aa90722 0x3846bd87530eaa))) (q (q (w 0x3944ef80d102da 0x26f446e893f0682 0x1744c7813700de 0x1a445983b51246) (w 0x22c2d28d2a8123 0x1efc20a81b113ba 0x1744c783b500de 0x73a068c0930122)) (q (w 0x9fc1d8836506c6 0x1d2409b8b650722 0x31dc3aa872d0ea6 0x73c1f8844681c3) (w 0x3841a1833b0216 0x584219873b0f1a 0x248c63b87530e92 0x3864ee83c5076a))))) (q (q (q (q (w 0x138c272902313b1 0x39407086ac81cb 0x16e44ee854d078a 0x3444468e0d1dca) (w 0x26f463b87510fbe 0xed4491898f00de 0x1144ef80691166 0x1d2a068c05d0122)) (q (w 0x9840e98f6f0e5a 0x1cac4e78847010a 0x9ec3678c5b0762 0x42c1f884111e6e) (w 0xcdc19d8adb07d2 0x248c21989bd11ba 0x1e3439d8161076a 0x2164ee87bf111a))) (q (q (w 0x2a6c6bd80250721 0xd9a070c1370ea2 0xe4413f83b1081a 0x52a085c137191a) (w 0x42a04fc0a3013e 0x1d54072872d0b8e 0x38440e809f1af6 0x22340c2862b010a)) (q (w 0x15442a789dd0f7e 0x1bc4de88dd0a9a 0x5841da89230866 0x277c4c780691166) (w 0x60c02e8091008a 0x1642042c78d01a2 0x14f403084f5004e 0x1d643e28d7b1c0e)))) (q (q (q (w 0x4dc2f787e90fbe 0x2141e289dc8147 0x1bc46e80a30aa2 0x1a445983b51246) (w 0x216068805d131e 0xf144ee86a31759 0x277c4c7806f0732 0x28e02e8091008a)) (q (w 0x27646aa8ae90565 0x29841f8867b07d6 0x263c1da806f0aa2 0x24402289df0126) (w 0x28c068818300ba 0xfa41e38cb88243 0x3cfc19b852f0262 0x42c2a185e70d2e))) (q (q (w 0x167461186cf0f0e 0x27c276860f0906 0x207c6bd8e070136 0x1f843ac87850f8a) (w 0x23742f787e90fbe 0x1bc2f48975137a 0x5841da89230866 0x1144ef8093131e)) (q (w 0x6140c3818300ba 0x4844ee87bf111a 0x34403488b30122 0x27c07286ac813f) (w 0x263c4de80850146 0x1054045408580ba 0x2142d285b9111a 0x1144ef80d10306)))))) (q (q (q (q (q (w 0x41ea042c3b50122 0x1c479b82b50632 0xd341f581ed059e 0x1c684b84150362) (w 0x3cda045c3c10f31 0x1eca045c08b156e 0x175c310876d0ede 0x11cc00d848f0d26)) (q (w 0x13b425b82ab0fce 0x22c098859d0b3e 0x7ac08c811b021e 0x1bc4ba89bd11ba) (w 0xed4491805d131e 0x16c42da80691166 0x16e44468071127e 0x22e04980850b4a))) (q (q (w 0x188462b815118ed 0x123c0bf86930a96 0x1f9c239801b009a 0x140404384b70556) (w 0x240c2ce859f09da 0x1bc4ba89bd11ba 0x22342d2898f026e 0x108c79b83c10b72)) (q (w 0xed4491808b084e 0x24fc02e80691166 0x16942dc888d00e2 0x3eb2026c093010a) (w 0x54c34b808b84e2 0x175c3b6847a8123 0x19cc0538c590922 0x1f9c00d80910262)))) (q (q (q (w 0x1340c181af0356 0x16d42d8888d00e2 0x263c03789bd0b72 0x22cc1da892300ba) (w 0x1694042809300d2 0x3cfc79480d68037 0x277c2d28085120e 0x3cda026c1310036)) (q (w 0x23dc0268ab921be 0x169400d89df010a 0x14f45198d7a8037 0x1f7c3e287e90eb2) (w 0x4dc00d806f0bde 0x1a445983b51246 0x21406c805d131e 0x277200dc05d131e))) (q (q (w 0x13683f855b0da2 0x17600d886b0bd2 0x1a6190831f1d65 0x27fc2c986130889) (w 0xb442378ae880e3 0x1c401c82b7059a 0x1b3c03486971716 0xe600383b512ea)) (q (w 0x273c335877d13b1 0x21652688b280e3 0x1d647c88f050136 0x1c431686ed102e) (w 0x273c034866b13b2 0x6c43589dd074e 0x17401c83b51246 0x314411f40718db6))))) (q (q (q (q (w 0x2eb43f486a10f0a 0x16a445940918bde 0x2f140c181b5127e 0x3cc449f40938b3a) (w 0x1f344ef8beb0f0a 0x2c3c670813f0d42 0x6c435812b074e 0x22ca04fc3b51246)) (q (w 0x24fc5e785a9017e 0x16e444640a38306 0x6c44ef88b311ca 0x9c405180450376) (w 0x167404981830fce 0x1bc2f4809f09da 0x263c09583a7000e 0x277420b860500e2))) (q (q (w 0x6c435805d0072 0x1f7a049c3b51246 0x16942f78bad15e2 0x17403784170126) (w 0x4ac01c89dd074e 0x6c4358071131e 0x3b6a02ec3b51246 0x1a2c049cff11a8a)) (q (w 0x1f9c21c8ed0813f 0x27c022872913fe 0x1a433589d90dc2 0x25d4038805d139e) (w 0xe61da8039000e 0x8e480787c907f5 0x4ac01c89a100de 0xed4491801b10d6)))) (q (q (q (w 0x263c4ee870113ba 0x14b430d8fa880bb 0x1bb424c801f0516 0x20340b385231a56) (w 0x1f143a287850fbe 0xe9c0958f730f9a 0x3cc40ce833e803f 0x2844001801d0f06)) (q (w 0x7c23c88f11166 0x26f446e805d074e 0xe44d082e100de 0x6c435898f0256) (w 0x1282001c3b51246 0x1a2c5748617053e 0x276433a83210472 0x3e2442384e90d92))) (q (q (w 0x26f480785a70856 0x7e01c89a105c2 0x248c04d80c50109 0x17600d886b076a) (w 0x12e403490650d2d 0x17426f84dd090e 0x7c2f787e90eb2 0xe41da806f1bd6)) (q (w 0x36ac3be401f8006 0x2fc4034869705fe 0x245c49f858d095a 0x448402e88b31bae) (w 0x1fa43ef87590fa2 0x7c44685ad0bde 0x21ac1da892300de 0xc01c89a10036))))))) (q (q (q (q (q (q (w 0x6c43585e9009a 0x3cda00fc1470007 0x241c79f8f29079e 0x6c00f80030262) (w 0x13620b8f3e8073 0x1b2a02eca9b1e62 0x146c14585c70fe6 0x2ddc37684990986)) (q (w 0x1f7c40681670bde 0x1742ad83a70e7e 0xc098806f137a 0x21ac00f89dd074e) (w 0x1761da89230036 0x202034c6db131d 0x6944ef900f1ca6 0x268400e88b30c2a))) (q (q (w 0xe9c03789bd11ba 0x27742ad83b51246 0x223400d886b003e 0xad2038c93f0072) (w 0x1c40d883eb000e 0x944001805d127e 0xe644680390846 0x8040d18fb90fcd)) (q (w 0x49c4c788b31c9a 0x223401c81230256 0x6c43583b51246 0x17636d8f3e8073) (w 0x4ac4c7800302a9 0xed4491801b10d6 0xc026813080e3 0x1f7c5788068809b)))) (q (q (q (w 0x4c42f78a0f1e7e 0x1c42ad83a70006 0x6c435801f13ba 0x13403783b51246) (w 0x72c0e68bd08007 0x1dfc3a1879102ca 0x24fa034cf310f06 0x16e44ef8069008a)) (q (w 0xe4038804d0006 0x7c4ee83a70ab6 0xed4491801b10d6 0xfc4358400380de) (w 0x337c4ef401b8e2a 0x192200fc6a10d46 0x90c207831109ce 0xb0c19d82e704fa))) (q (q (w 0x1e145d4838d071e 0x2a7437588170f4a 0x26f446e893f003e 0x19f437185a50706) (w 0x2234001895900de 0x20346198ba8803f 0x3cc454d80398f3a 0x19f44ec86e30706)) (q (w 0x136001895900de 0x1b8c001806f0071 0x22cc0c086b08073 0xb9440b81f90f4a) (w 0xc0c345862d0dda 0x1d44001895900de 0x2a6c1c68337071e 0x18c2034c3830072))))) (q (q (q (q (w 0xa0430d85c70fe6 0x1e8450086ed092e 0x2a6c1c78069087e 0x16cc2db89a10072) (w 0x13449f801f0b5a 0x19f44ec8383137a 0x7e001895900de 0x9ec18e86cb0261)) (q (w 0xa0430d863080d3 0x3cdc69d893f1bd2 0x32c3f9868b00d2 0x125c26189df0b8e) (w 0x2dd435086a30c5a 0x2a6c50086eb0dda 0x16944de879d0f42 0x2564037867d13b2))) (q (q (w 0x2a6c01c40698006 0x187c3fe803880e3 0x1d9c38a83b70d42 0x37a4173827d0e46) (w 0x1c44de88dd0682 0x2564037867d13b2 0xe61ae83830006 0x3c1443581271165)) (q (w 0x12a479f817d0262 0xdfc594868b0c6a 0x24fc69d8047163e 0x276437189750072) (w 0xc4ac806f0cfa 0x167a01cc3030246 0x6c465b8b61099a 0xe48078b190fa6)))) (q (q (q (w 0x19f44ec85a504a2 0x1ac416183f1003e 0xe0c0348ba912b2 0xe6001806f0dc6) (w 0x4747e9833707d9 0x4c44148cb70ce6 0x6c43758597101a 0x2c643e986a3080e)) (q (w 0x3cdc06589df201e 0xfc44ba89bd11ba 0x1a45d486b10586 0x19f44ec80710dc6) (w 0xe0c001895900de 0x208478f40398072 0x1bc8078b190fa6 0x1c62d2800312b2))) (q (q (w 0x122c38a853302f9 0x263c038865d0276 0x22cc093813710d6 0xa7c79f81311e0a) (w 0x32dc793863d0542 0x48c2d289750d16 0x1b8c1c18ba90606 0x256403786b107e2)) (q (w 0x19f44ec80390006 0x25640378069003e 0x35442f8401f8006 0xc5c09840398c2e) (w 0x1c64ff813080d3 0x2cc2040c2ad0261 0x3d2c8ad40858e22 0xa3c4d3409f9452)))))) (q (q (q (q (q (w 0x29e1fc88fe8147 0x182418288c50039 0x2e541ac8587033a 0x7627987c921f2) (w 0x1e0c0ec84c302d5 0x266c48c89351e62 0xa3a00ec01d11a6 0x38c6bd40bf9686)) (q (w 0x28047c740d198ee 0x27ec0ce875508ee 0x38e894813081b3 0x26a2072c3731615) (w 0x1f3440b828f180e 0x118467485ec8217 0x1f142d584f30d46 0x46686187df1052))) (q (q (w 0x1cb4554832f0a75 0x36a44a3411d9402 0x66c1424121926a 0x1d643a283a1184a) (w 0x24b446289390f4a 0xa3c83187cd121e 0x1e74142413b8252 0x2a6c0cc87430e5e)) (q (w 0xd047988c550f06 0x253c48c89350742 0x4a409d88d31336 0x48609089368277) (w 0x51e13184830ed5 0xa0a0a5ca091331 0x43740904151886a 0x2aa408e80a28243)))) (q (q (q (w 0x41aa051caa9129a 0x332a0aad0db0aa2 0x13cc0ce89c90a5a 0x2d8c2a8854f026e) (w 0x268a0b0c71b157e 0x6a422f416385ee 0x59e09b8d4e82cb 0x436a0b6c0090f79)) (q (w 0x22d20bac551216e 0x228445c8baf0cfa 0x5e627480a482ef 0x35fa0bdc13720c5) (w 0x5fe7409111026e 0x345a0c0c31706ed 0x2d020c2c3f90d3a 0x5404a419b8d46))) (q (q (w 0x269c1d18720812b 0x1f7a0d0c919110a 0x2342048c091176e 0x183c1b441a389d2) (w 0x7167c789c8835f 0x2f420e5c3f70d39 0x257c49489eb07f2 0x7462e48862839b)) (q (w 0x259c0f98abb0426 0xfe434e41d3929e 0x7cc0e98ffa83af 0x76636d851283a7) (w 0x12b45548e6909b1 0x13cc51e8c490eaa 0xaa41e9810c83c3 0x1e44396879d07b6))))) (q (q (q (q (w 0x20f43a987550ea2 0x3154099812d147a 0x78e2e48f5e825b 0xd643d0862d0b29) (w 0x4dc4a290dd023a 0x78c42d41e58a26 0x152c08e813b0eaa 0x13cc09b81e508a6)) (q (w 0x243c5b986db0a26 0x1b74498892d128a 0xd0409b842c8277 0x257c49489dd1456) (w 0x78e279819d136a 0x15441a083a321b1 0x26c58241e5957e 0x7cc0f281e183c2))) (q (q (w 0x5ea0f6c4f3033a 0x24444a881f18aa2 0xd3a0f1c1e303da 0x78c229854b02f6) (w 0x1b7409d86db0a26 0x21f42e481208277 0x38dc09b8a8310b6 0x1a8c36d851309e6)) (q (w 0x24b44a2890f128e 0x48636e813b1262 0x28a40f1c09b0b7d 0x7343ca872f147a) (w 0x2d920e6c19d1252 0x61449583410746 0x25820c2c19d03da 0x144c0c28911013e)))) (q (q (q (w 0x1b7409081cd0db6 0x229c651409f8276 0x27e04f84168243 0x18b469c8a030dcd) (w 0x1a8c34486830606 0x34e42bc86e68277 0x209c41187a51402 0xfe409d86530e0a)) (q (w 0x125c29c413b8d46 0x234c4cc8b631ffa 0x218a0c2c9a70746 0xfd40c285c9227a) (w 0x1e7440686b1087e 0x144c0d08c8d1536 0x259c33b86170db6 0xd044a789a70746))) (q (q (w 0x27c49a86dd1232 0x9bc598409f882e 0x6862e487f0830b 0x2d3c015821b030a) (w 0x27c26981f31a4e 0x1adc7848f52830b 0x2d3c5138fe50062 0x1adc7848e3083db)) (q (w 0x2d3c5138fe50062 0x4c40c28c808063 0x27c0f98d2704de 0x2cc425689fc830b) (w 0x41e40a585e321aa 0x2d3c0e98a27019a 0x61402781f31a4e 0x27c10d802b03fa)))))))) (q (q (q (q (q (q (q (w 0x52c1fc819a843b 0x7cc066907901a6 0x66e10d802b03fa 0x12c42d85a51e99) (w 0x8740cd863f0bea 0x74c01581fd0426 0x13c0f98d27169e 0x265a025c09f030a)) (q (w 0x1b54496895f0bc6 0x4dc0e984f30096 0xac0fe8185009e 0x15dc056404b813e) (w 0x2cc40cdc0b70646 0x1fc20e9c4d103da 0x74a0f6cb4f0c7e 0x12c0f681850436))) (q (q (w 0x27c0f9802b1a4e 0x8760cd8b5e83a7 0x74c018895101aa 0x61402584d103da) (w 0x7cc04f802b1a4e 0x12e36d90dc8063 0x76204fc0312239 0x41f432840d58aa2)) (q (w 0x61636e8031124a 0x12c4a28b730cf9 0x28f434689fa83a7 0x1c8c26388050eb2) (w 0x78c41e41ed8682 0xfcc0f6839f16ca 0x185c187805f07ea 0x5820f1c341033a)))) (q (q (q (w 0x13cc0bd806b092a 0x24a41a089b50a26 0x213405b8af500d7 0x24a40e686ff03c6) (w 0x19a430b89c911d2 0x6140e9866d0262 0x68c3ab41618dba 0x76617b81d88347)) (q (w 0x329a0f1c8351082 0x27ec57a8513026e 0x20f43ce809b0ea2 0x68c0f1830f087e) (w 0x2c120d1c1d3033a 0x2bd42898abf09e6 0x19f20f1c19d0746 0x78c57a851303ca))) (q (q (w 0x6740b081a3016e 0x614336813103a6 0x24620b0c6dd03e6 0x269c4d1899903b2) (w 0x58636e803102c2 0x11d416482d718a9 0x24a40e6819d0682 0x35da0c2c981128a)) (q (w 0x345a0c2c1850746 0x61436d8513213e 0x1b74018809f033a 0x27e0188b6f02c2) (w 0x5864b381d11575 0x86c4d881f30161 0x21b2058c09f0062 0x6164bc91590c7e))))) (q (q (q (q (w 0x68e49885c910b5 0x11d47988b550535 0x7f431980511076 0x14602783410056) (w 0x137c2a5847f0179 0x14405b8b4f160a 0x68c0ce866d0262 0x13c09b81850afe)) (q (w 0xc40f984f30dba 0x84c106821703fa 0x584058809f0056 0x7cc04f82130162) (w 0x1d4c37282ec80a3 0x144c0bd8a2916ca 0xc4028915e813f 0x1cac3564031882e))) (q (q (w 0x2c617b8cdc80a3 0x1c8c397828d0e25 0xc1c0a8839b0f2a 0x164434940bd8616) (w 0x436202810c82c3 0x15445308f8d1255 0x68e09b8c92830b 0x4dc08e41cd936e)) (q (w 0x74e0c1859c83a3 0x21ec36081a31129 0x295c527887e8347 0x7662f485850b86) (w 0x78e4a28d2b126d 0x5864de88dd02c1 0x157431a82730d15 0x6ac80b850308e6)))) (q (q (q (w 0x79464587dc83cb 0x18144ea80cf056e 0x7b64948981000e 0x3842418d1902cd) (w 0x17c3ce81991536 0x14210bc341087a 0x209c38484c50cae 0xc1c056884c80a3)) (q (w 0x17ba056c3030572 0x2aa43ef80ed00a2 0x1c4c3aa87510eb2 0x2b439587230622) (w 0x277447489c90cee 0xe7c4f583f9026e 0x85a056c9290736 0xe7c056805f032a))) (q (q (w 0x27ac1fc892911d2 0x224c0f689eb1926 0x1b6c289813700aa 0x24a43388b5f0682) (w 0x185c4a289b513ba 0x2f0a02ac0310dba 0x1ac40f186eb07e2 0xbec3d087e3102e)) (q (w 0x1b6c289813703a2 0x12c00380cf056e 0x3dbc1ad80ec815b 0x10fc36d8513026e) (w 0x205c32087a50f0a 0x1a8c47f86eb141e 0x2dcc5af80ad128e 0x24dc49f804b121e)))))) (q (q (q (q (q (w 0xc436e8939118a 0x322c46140ad80aa 0x269443d82b703ca 0x1c30283f107ee) (w 0x8c81040cf93aa 0x1d4412184832052 0x2e743ce82a50552 0x2c7a0f1c189087a)) (q (w 0x18d4803847306fa 0x3eac344868b0cbe 0x7b60038d2b0b4a 0x4d403181af0149) (w 0x1cc4814902107b2 0x7b43f487a50eb2 0x21ec0c481e30606 0x1c46180df03ca))) (q (q (w 0x230448e83ab075a 0x2d7c067808b0746 0xe8c491834f0ce2 0x1b6c28980070eae) (w 0x181402a86dd015a 0xc44ea81f3093a 0x154409b804c80c7 0x35ba052c9af1246)) (q (w 0x17ec12087b70d22 0x34ac24b84c30b76 0x1f1450087e50dda 0x1e843d186a50f1e) (w 0x33c21d8a9d0f3a 0x1bfc2c28617123a 0x144c2a881f3093a 0x50469540cf8db6)))) (q (q (q (w 0x74470887e30136 0x33c0d7c341026e 0x33e36d85130aa2 0x405c3ce88330035) (w 0x60c54d85cd03ca 0x41dc86c8c8d110e 0x1b6c0f9891b0682 0x6c0678b5e8037)) (q (w 0x12744ea8063014a 0x2b436d851303e6 0x181402a80310dba 0x24ac2a8813a8037) (w 0x1b6c28987570746 0x6c02a86dd015a 0x29c0d7892a80c7 0x73448d40cf8aa2))) (q (q (w 0x144c00d8063019e 0x1b7402a80ad0db6 0x294334816c8037 0x144c045906f0746) (w 0x35dc36d911d120e 0xc400386dd0036 0x2dc1918f908037 0x3fbc52086dd16be)) (q (w 0x86c7bd801b03e6 0x6e0f9801b1fde 0x34ac1ff8f9b0d55 0x12443c887df17a2) (w 0x40a462c87530ea2 0x4dc2a8818920ee 0x18e4ea81e480ab 0x2343ef80e104b5))))) (q (q (q (q (w 0x7aa046c3410bde 0x1004391808d0b4a 0xe940d5855107e2 0x21fc08783a7073a) (w 0x236464895300aa 0x66401384971025 0x31dc6bd8e070a7a 0x1d4c3e385b50dce)) (q (w 0xd043628a61101e 0x2b635181370aa2 0x166c23c809b02bd 0x12d42e584d909ba) (w 0x257c04682c8819f 0x1a8c056884b1222 0x15443f806312c2 0x232c36d85130aa2))) (q (q (w 0x24441a08b5f0116 0xc400386050dba 0x24b44a988c91296 0x6c4a8895912be) (w 0x1b74031821c80ab 0x32d45208fa52226 0x1c30281f300aa 0x25444ac894b0062)) (q (w 0x6c4ac8c1f0036 0x244695401b882e 0x178202ac1370aa2 0x17d469485c30092) (w 0x3b04467404983e6 0x3b041dc408d841a 0x7cc54a8049011a 0x2232024c01b0062)))) (q (q (q (w 0x28cc708408d9d82 0x2a54018409199ce 0x2dc35740ad8036 0x216c3a280d081c3) (w 0x4dc2e488170eaa 0x93c20586eb03a2 0x1b6c47f86a30a26 0x23144a28b73128e)) (q (w 0x17c41a7854b0b0a 0xc40568d290bc2 0x34636e801b169e 0x57e16482d7177d) (w 0x68c23c818918b1 0x15a425a851309b2 0x152c127815f09e2 0x17c41a780d10682))) (q (q (w 0xc40568d290bc2 0x57e36e801b169e 0x2a6c4f5886110e5 0xb2416b838d1926) (w 0x3441a0815f0b92 0x17842f8854b069e 0x6c0188b4f1a52 0x35da068c6dd015a)) (q (w 0x5b6068815f8dba 0x41aa0d1c0d12239 0x1d6a0d7d07d0746 0x4dc0d181af1926) (w 0x34436d851302da 0x2b620b80ad0dba 0x144c16482d70121 0x2414387854b09e2))))))) (q (q (q (q (q (q (w 0x24b41a0894b13aa 0x170436e80ad1222 0x256460f80310036 0x23bc2394091815a) (w 0x307c69485f1019e 0x764527887f0356 0x232c36d8513026e 0x258433881310116)) (q (w 0x1c00d83410122 0x2564496894b0062 0x105c36e80ad1222 0xc67a2801b8092) (w 0x12024c01b11f1 0x6c024800588ca 0x24600d8cf912ca 0x20f439783030d85))) (q (q (w 0x6741d1809b147a 0x1142056c34109ba 0x46c0f740cf89ae 0x12e4239807300fa) (w 0x3ac2039c1250a32 0x33c039c073143e 0x16a44ba886b015a 0x1f60ce869d07e2)) (q (w 0x4b404d80731429 0x21a44dc88d912e2 0x3cfc098807d0cde 0xfc41a083a30b52) (w 0xfdc86283f507e6 0x144c863819d0d3a 0x6c02490c703e2 0x6c67c80310122)))) (q (q (q (w 0x141406187c080e7 0x43142ed901709be 0x1c0c1818909fa 0x1f67a081f3093a) (w 0x24604d8bdd1079 0x4440488fcd172d 0xfdc86285cd0e2e 0x144c03e869d07e2)) (q (w 0xe8c7a08007014a 0x4241ed409192ca 0xa1a052c7910ffe 0x10fc37586e90ab2) (w 0x1a84052879f101e 0xfd458985cd0e2a 0xd0434e83f107e6 0x29633788d90746))) (q (q (w 0x13b409b855108b9 0x2c9c80b85130b9a 0x19bc052818300fa 0xbc44b283a30122) (w 0x7cc7a08e45056e 0x12400386770036 0x6c67c803100e6 0x2a6c3c7851e80e7)) (q (w 0x6c03986968123 0x582039c01b13ae 0x65424d81330d8a 0x324c5a8879f0332) (w 0x42340eb8173014e 0x144b283410746 0x1cc1fc80490d46 0x6c67c801b1e8a))))) (q (q (q (q (w 0x222c2e4886880e7 0x2b604e81f6814b 0x292061c9710149 0x2422052cb4f031a) (w 0x67429d90c709da 0x309409487c50306 0x17c42a5886119de 0x144c60980cf9aa2)) (q (w 0x2d3c0b785d309e2 0x6c7a28d510be2 0x6c4eb804900e6 0x4ea068c01b0d2e) (w 0x4084862410998de 0x128426f85c30136 0xc0c76a82950ff2 0x209c3d287591a72))) (q (q (w 0x4242d28bff0f2e 0x3d141fc8f3f0262 0x1bfc039801b0092 0x12600d869701a2) (w 0x126024801b148d 0x4c2039d0eb0261 0x1cbc0fb40d1909e 0x46e2e4887c8223)) (q (w 0x144a094cdf71675 0x12436b412d82b2 0x15441d180d88277 0x33e4863896502fe) (w 0xaec0f9813b0a26 0x36600d80490062 0x174c66684b91abd 0x17c45968b4f02de)))) (q (q (q (w 0x36600d80d91aa2 0x144c0ba82f701c9 0x23e40f990950dae 0x67400d80770092) (w 0x280411440e58062 0x31dc4f8875507e2 0x354436b8513026e 0x1dc0ce83a301ca)) (q (w 0x23e415d80d92116 0x275c00d80490062 0x1a8411f40778036 0x1174375835509da) (w 0x431440b89030d6e 0x15439082fb0b4a 0xe8c289817f0aa2 0x7cc00289650dae))) (q (q (w 0x1c8427880a4800b 0xe8c2898b35019e 0x33e44b286d7120a 0x391415b80050576) (w 0xc447c80071e82 0x12403b849d0036 0x275c00d869703e6 0x4b44b240058036)) (q (w 0x4a404d82bb0dae 0x1bfc024801b11f2 0x1a5c018800507f2 0x1600d8a470036) (w 0x36c3b987ab0289 0x42540988323016e 0x23c73e8a410ce6 0x86c015801b03e6)))))) (q (q (q (q (q (w 0x8340614031800a 0x77c43640498426 0x349a02acb4f0c66 0x15403bc1f30c7e) (w 0x19ac3398b4f0262 0x6c0f980310092 0x2542018c0050426 0x441c4c580db0526)) (q (w 0x349c09880b70646 0x257c4ab90ef0ce6 0x6c00280311296 0x6540bc400583e6) (w 0x8c40a3403180c2 0x1c44098404984fe 0xc7c813857080ab 0xe42030d0df1572))) (q (q (w 0xd0479881950092 0x1a2c3128ed48093 0x248c6bb8b5f0642 0x45ac5af40a5876a) (w 0x130c2e38d188187 0x17bc2778491005a 0x33e62b81c50a7a 0x5541908e1915d1)) (q (w 0xc3388b5f019e 0x9fc12c85e90a26 0x1cb455487df02ce 0x1d543a883991402) (w 0x4dc30b8d7b1c22 0x29605283410a26 0x22c6e9916b0011 0xed40018b5f0cd2)))) (q (q (q (w 0x29404d84e1000e 0x2414694845a814b 0x246c48a834f1aee 0x3d1c4ee40d9876a) (w 0x22c4aa805881b7 0x171406d8b5f0cd2 0x964003890d0382 0x1d54396816701b7)) (q (w 0xd040f98d7b1c22 0x294042851301b2 0x2365af808c81cb 0x59c3c187cb20bd) (w 0x30e40468b9704b2 0x21406c8137000e 0x36c798408d8136 0x2343aa872d02ce))) (q (q (w 0x144c06c813703e6 0x21dc07280a5010a 0x21620b80a5010a 0x18b41c886910dcd) (w 0x1cb476a868b04b2 0x35ec62b87551402 0x2e5a046c551026e 0x1c046809b0c4e)) (q (w 0x447419083b5121e 0x24da046c93f16be 0xc8404680a59316 0x24c449f911d16be) (w 0x2144a284170a26 0x9fc06740858db6 0x1cb455487df02ce 0x1e043aa87511402))))) (q (q (q (q (w 0x2361a081371af6 0x9401390ad0721 0x1a445008c04804f 0x35ec62b87810eaa) (w 0x35da067c3a7026e 0x7c44f140d9876a 0xc463b40db9346 0x26c01388d309f6)) (q (w 0xd0409b808d02f6 0x2d8c2a8806a804f 0x36c334866d004e 0x17a41da851301b2) (w 0x9e04286170db6 0x4472018d0cf128d 0x782013c417004e 0x2afc48c8fdd09e6))) (q (q (w 0x144c2f483b5121e 0x218c1d3801c80d7 0x1c9c0ce855102a6 0xed419089272082) (w 0xa00ec1370bd2 0x9c035801d16be 0x24fa00ec513010a 0x13cc62b809b0186)) (q (w 0x4dc00e89350096 0x2141da851300d6 0x105c36d80270bd2 0x9e1da8bc8803b) (w 0x11d4770863f0fad 0xd040ce851d1a6e 0x2cc449f89dd1342 0x2d3c5af8131076a)))) (q (q (q (w 0x214483802703e6 0xe94305406b803a 0xb0419c8f7f097e 0x293c2018d23184e) (w 0x67446e89df160e 0x22343a9881f0f22 0x3ca41cb80d6811b 0x4dc0468a288187)) (q (w 0x277449f85130342 0x2cc406182771342 0x241c5a781310cda 0x745af806b1246) (w 0x27a035c3b5010a 0x41bc0ce86db0682 0x42a046cb6f223a 0x155c1d38f310f0a))) (q (q (w 0x293c44285c910c6 0x259c09b83411352 0x740468026813f 0x289c04f408d810a) (w 0x41040a5819d169e 0x144a04fc137124e 0x74013809f20ce 0x1ac0468321010a)) (q (w 0x9c49880a4804f 0x1ac00e808d0642 0x17d200ec6cf082e 0xe0404a40278bc2) (w 0x112c18c831f0626 0x13840048dd280d7 0x1b403780b70cd2 0x7400387110116))))))))) (q (q (q (q (q (q (q (q (w 0x1be44354085920e 0x25d476088cf0412 0x13c04580590cd2 0x2140038907076a) (w 0x19347554059803a 0x1bc0aa85e30b1e 0x1c44837819d09e6 0xac0fe813716de)) (q (w 0x2161da804f0682 0x437c04a831f0ae1 0xc2046cab7198e 0x24dc153806d00c2) (w 0x251449a804b1282 0x241c00e81f3010a 0x11042b8403180b2 0xf0c1de91150c76))) (q (q (w 0x10cc018806b078a 0xc6483801d03e6 0x233a030c0b702d1 0x428441f85c90416) (w 0x8ca036c1f312ce 0x9fc1b182bd0c9e 0x2f441ed916300ca 0x1cc457781fb1e62)) (q (w 0x1f1c30387590f0a 0x71c1478eab0f9a 0xac0fe81370a96 0x17dc0ce804f0682) (w 0x216a032c2e1076a 0x20dc108820b0236 0x19403640859262 0x241c030808500b2)))) (q (q (q (w 0x2cc2018c01d0062 0x7402ccb5f00de 0x18b4050889280cb 0x32c57b8bbd084e) (w 0x6241518f2b0ae2 0x205c3c88bd107aa 0xfc479883890efe 0x1ac2248c0b0732)) (q (w 0x7cc1a080650642 0x7f41da804f026e 0x196018801d0056 0x1cdc153808d00b1) (w 0x740f98065126e 0x2d3c694802680cb 0x6740294027952a 0x29bc2e4888480a7))) (q (q (w 0x26c02989a92142 0x152c19885a5093e 0x17dc513898b0bea 0xac0fe813703e6) (w 0x9c1da804f0682 0x194018801d169e 0x13e198898a804f 0x1940138931010a)) (q (w 0x26ba00ec01d0062 0x7420b402780de 0xc63348848803b 0x13da001c003135d) (w 0x14e34c86950a2e 0xf0c1de863b1e69 0x7cc0358433078a 0xed4049877c80cb))))) (q (q (q (q (w 0x3e42035c321003a 0x61c056406d816e 0x21600e869680df 0x17d42c084a517fd) (w 0xcac2fb83a9152a 0x2bc0d0408d8df2 0x135c6af4093886e 0x17dc2fa8121093e)) (q (w 0x1ac7a040958656 0x2f3a00ec085003a 0x29a40628c15033e 0x2165348c4300d7) (w 0x27e0358b5f0005 0x38ba050c5510231 0x302c2248e771d1a 0x2c2c5af83210896))) (q (q (w 0x3a2052c01d0006 0x3141909045089e 0x27c0b88b5e815b 0x27d204fc0a50006) (w 0x7458540a58db6 0x2de04587bc815f 0x252052c0a51d21 0x18e45ff4095811a)) (q (w 0x30e51784130be2 0x4c206bc03f0409 0xb8406340d984ce 0x36e17082b4818f) (w 0x4c2072c2b10261 0x31409840b38166 0x3a61348130818b 0x33ca085cbcb0261)))) (q (q (q (w 0x365c098411985c2 0x4b66e981308237 0x4c209dcdcb0261 0x39bc09841459c4e) (w 0x52e2b88130828f 0x4c20a9c9fd0261 0x2b9c09841619d72 0x5c6775813082db)) (q (w 0x4c20bac5930261 0x3ce409841799a5e 0x61e796813082f7 0x4c20c4c6f30261) (w 0x242c098418d8e7a 0x67688a8130832b 0x4c20cfd1250261 0xb844b641a38bbe))) (q (q (w 0x7066c581308357 0x4c20e2cff10261 0x184c09841c784ae 0x75e1578130839b) (w 0x4c20ecd0df0261 0x24ec09841df94d2 0x78e6c4813083c3 0x4c20f2cb3f0261)) (q (w 0x6fc09841ed9916 0x7c621c8130837f 0x4c2054c0a90261 0x2bf409841b98372) (w 0x7ee347813083e7 0x4c2104cb370261 0x20c0984211a29a 0x84e16f81308107)))))) (q (q (q (q (q (w 0x4c210bcad50261 0xbd4098421d85e6 0x8867c88130843f 0x4c2112caa50261) (w 0x2b7c0984227a24e 0x8ae58181308453 0x4c20c0c1810261 0x245c098423396b6)) (q (w 0x90e57181308483 0x4c205cc0b90261 0x9d4098424b979e 0x93e31b8130849b) (w 0x4c2128c7410261 0x3a0c098425588aa 0x9867d3813084af 0x4c2132c6b30261))) (q (q (w 0x3cac09842198432 0x9a6234813084cf 0x4c2136c31b0261 0xb8402c40ad815a) (w 0x1b6036813080b3 0x4c2042c0850261 0x2dc098406b80d6 0x22e0458130816f)) (q (w 0x4c2032c0650261 0x66c098406180c2 0x38607081308337 0x7f2048c0910261) (w 0x205c37541318056 0x2dbc23c895c83fb 0x212137c12304b2 0x262a057c0af207e)))) (q (q (q (w 0x7445986711de6 0x223200ec0af013e 0x24fc4ee89df1012 0x23433880931342) (w 0x7404a80ad144e 0x25200ec09f015e 0x2bc04f801d082e 0x743678094803b)) (q (w 0x765a7809f015e 0x741da8d17013d 0x2365c68a3a803b 0x256091818302d9) (w 0x1a72048cf310122 0x225458880f3012a 0x2b5c0a640958746 0x2b61b584d0813f))) (q (q (w 0x9ac10c813d1195 0x8660628168815f 0x9c630686070d29 0x15ec26d88df21cd) (w 0x15ec3534273815a 0x17a056c273015a 0x34740b6405f8cfe 0x324c3ce81230f1e)) (q (w 0x982139c3f91a6a 0x8bc1358837150e 0x24dc49690570112 0x17243194089803a) (w 0x98621b84d0845f 0x168213ad1510d15 0x162404d827988f2 0x1f143e881f90a7e))))) (q (q (q (q (w 0x9f63f487df0eb2 0x9fe5148a81105d 0x217430085530f91 0x1b2140c87f03b6) (w 0x32f47e2406d805e 0x2b5c3da428391d6 0x1ccc21d426b84d6 0x6e60dc88a0850b)) (q (w 0x22e4455855102ed 0x58e0b189a682ef 0x2662143cdf10485 0xfdc02f416382c6) (w 0x35486d889306f2 0x423c17b889280bf 0x58c279805f036e 0x72a02fc3830052))) (q (q (w 0x17c4da888703aa 0x2be10b80ae80bf 0xac41585290b01 0x6d60da816c82c7) (w 0x22600e80890199 0x62066c43704c9 0x4c00b845902a6 0x122006c0cd001a)) (q (w 0x35ec63b8199004a 0x457a00bc167026e 0x76c1434019803a 0x2dc003805f0093) (w 0x41bc88e80b101f6 0xa400e801b1616 0x17e1c186970db6 0x2fc4678c4b16dd)))) (q (q (q (w 0x21ac61f812b022e 0x3361c180290746 0x2dc08b8287119d 0x19a4010886d10de) (w 0xf7c02f8475019a 0x1b6c5858029018a 0xe0c00e801b20de 0x6e88e80190d2e)) (q (w 0x861d0812b017d 0x6e34b86cf0035 0x2cc05c809f2201 0x86c0568f7c80bf) (w 0x27e00e8b0b000a 0x92c003826f18d9 0x3140ef806b040a 0x4c488e8341013e))) (q (q (w 0x1200cc0190036 0x7434b8b0b0d9e 0x9cc36781ae8037 0x1d6c88e915f0036) (w 0x6434b8383003a 0x40dc0ed81568037 0x9c33489b1225e 0x34002409fa2be)) (q (w 0x3600e809f1616 0x8140c18aeb0495 0xd0400680c503be 0x1d6c88e915f07f2) (w 0x3600e80190036 0x7ac293810f0a15 0x3200cc5cd202e 0x2fb4125400da07e))))))) (q (q (q (q (q (q (w 0x343ec401b8246 0x2b63348026801b 0x17c102801b0405 0x85c035401b803a) (w 0x211c111888c80d7 0x314125816c8167 0x21fc7128028816f 0x2be06280af15ea)) (q (w 0x1b6c0148601017d 0x6e44a780af0592 0x24b41c18a4701aa 0x7400288a112be) (w 0xe44551894c815f 0x92c12c803d1d2a 0x81410185510246 0x2bc015813100be))) (q (q (w 0x257c4a5892d0682 0x744a880051142 0x2e620b8a46815f 0x11d2057c01d015e) (w 0x11e467f40bf9296 0x291c36d8bd50052 0x24b41c180bf10ba 0x7400288a112be)) (q (w 0x19c400e80b9015e 0x8ca057c01d12b2 0x3140038d910116 0x2b0413c8a7c8173) (w 0x2e449a8e4b09e6 0x76c57a887d0052 0x31404489370706 0x96489a8cce817f)))) (q (q (q (w 0x392a066c2c7056e 0x3342f78049000e 0xa4095811d0fc6 0x31405f885b0456) (w 0x24dc0448f450096 0x2bc00680cb0706 0x74002889f128a 0x3ee0068931144e)) (q (w 0x183c37684970bad 0x16dc28d818f1402 0x1a7454e87a10272 0xfdc47180f31f1a) (w 0x1e6c06f806310ea 0x2ebc00680070116 0x3544568897114a 0x2bc30286db0052))) (q (q (w 0x3ec00e80051172 0xf2c12640638706 0x14740800d0196 0x1974651408b803a) (w 0x1f1429a8f5b08f2 0x22c181843f0f3a 0xa40368a4100c6 0x22e474086db01aa)) (q (w 0x141c188ab175e 0x18e00680af003a 0x3c121854709bd 0x32c1c18ed9056e) (w 0x242007c0c5001a 0x3141d183411536 0x43140ed800e8117 0x1e7421f88e30606))))) (q (q (q (q (w 0x2bc47c83a30116 0x882007c06301f6 0x2463ce843f0606 0x341c180c50116) (w 0x18c07d80af0746 0xfdc60e8af8822f 0x224c56989a706f2 0x224a05cc1db0172)) (q (w 0x4ac07980cd0092 0xa405c82c910e2 0x3c08b80c50456 0x340658383003a) (w 0x18c07d8341015e 0x85c041814c801f 0xf40b0815b0026 0x81410180f70496))) (q (q (w 0x18c007802b00be 0x3e0068383003a 0x3e007807b0019 0x7400284171d01) (w 0x3b6c1084013801e 0x3420b80cb0706 0x1dea007c00f0026 0x4e007801d000a)) (q (w 0xfc44d081a70031 0x4ac7c6846110d6 0x13400f86db0052 0x2e2420b88dd0706) (w 0x7c20b401993ba 0x238c3d187e50bde 0x277406a8019111a 0x19cc597893f1712)))) (q (q (q (w 0x2bc00e8f3f0ce2 0x3c02c8013001e 0x9aa007c00d00f6 0x15bc4354013842e) (w 0x3cc464681270052 0x431a00cc3410706 0x7dc51f802900fa 0x10fc26180c902d6)) (q (w 0x1cbc3f2879d0bde 0x291c00c87831536 0x23744de8f45003a 0x152c79f806d108e) (w 0x81c33783fb202a 0x661c1800d001e 0x3cc412c8123016d 0x2a6c048403d9bd2))) (q (q (w 0x6473f80c5007a 0x3d1479f801d148e 0xe0c006800f07f6 0x197437a86828033) (w 0x641d0886b0a1e 0x33e4337901512ea 0x3400e8a47040e 0x1b3c0074019801e)) (q (w 0x21aa00cc019007b 0x15ec86380290042 0xe42a58a2f0ace 0x291c1038f450cde) (w 0x3c0068383003a 0x1b3c00783fb0032 0x19bc1034019801e 0x3e00c800f004e)))))) (q (q (q (q (q (w 0xf40078d510be9 0x11ac0778d30801f 0x3a041d182728033 0x3c4eb800511f2) (w 0x3d1479f801d148e 0xe636880288043 0xe0c649827302fe 0x291c00789d71e7e)) (q (w 0xf60108f45003a 0x1e7454d81670071 0x442024c3831a72 0x2f43ca8199013a) (w 0xa8c12f404d82a2 0x1e3c0fc83d50136 0x1243ce83870ea2 0x273c423804d1a72))) (q (q (w 0xfe479f89bd11ba 0x5c01c40498682 0x1e543c9872f0e5a 0xd041c1864f07aa) (w 0x14429e40178cde 0x2aa4184805301da 0x4012802d0ffe 0x98c3a987550eb2)) (q (w 0x1cac3b387c30e26 0xc1c2d140018e46 0x2012c3f9054a 0x30a2000c341070e) (w 0x4cc146825b013a 0xe445588712805b 0x943918001005a 0x23644dc8845002e)))) (q (q (q (w 0xfe479f80490cde 0x61cf839b0682 0x8d41638cbb218d 0x2f542568a931d96) (w 0x21ac0ed90c51b1e 0x474080c50742 0x341c1806d007a 0x745238f450042)) (q (w 0x5e79f800f13ae 0xb1c78c81d71db5 0x73a012c0c5001a 0x1e540be874d020a) (w 0x8a45e880330a96 0xe0c0b681830276 0x1ed2012c025018a 0x4f46c7811b00fe))) (q (q (w 0x43142dc80250286 0x5c33788690026 0xe840008e81018a 0x84036803d0732) (w 0x291c79f8f4507f2 0xe0c00e89d719f2 0x21a2000c00f001a 0x2644b8910f0106)) (q (w 0x33e4523866f045a 0x74000802700b2 0x9fc01c4001801a 0x1fc13440138706) (w 0x3146c782110506 0x431c0098e8100d6 0x275c1c180210186 0x745238b4f001e))))) (q (q (q (q (w 0x47a283411e7e 0x349c7404013801a 0x3cfc03680130432 0x341c1801d0002) (w 0x4e59a8b7e8003 0x2e6c5da808300b5 0x262a00bc01b0746 0x314094401b805e)) (q (w 0x3cfc0028e81001a 0x2f52010c00f003a 0xfec010402588f2 0x7400b40018002) (w 0x16ac1404017801a 0x8ac1d7894f0052 0x254433880d50372 0x25644b0895f1142))) (q (q (w 0x40078383125a 0x3dca010c01d000a 0xa442d8641004a 0x8ac05f86a3141e) (w 0x24dc44f86710096 0x24fc4a3894516e6 0x14000800f0706 0x502012c021003a)) (q (w 0x1f7c69588730256 0xe8c045802903b6 0x22ec1158095018a 0xb61c189b713d6) (w 0x3aa019c6db0001 0x2e3c53c84c90aaa 0x8dc3518797014e 0xf5403382710462)))) (q (q (q (w 0x20a440f8de917a2 0x1e7c09c8a9b0f1e 0x1469a8c930f3a 0xe61fc8341003a) (w 0x2ebc1d180b91735 0xb401980290072 0x14000800f0706 0x941a08021003a)) (q (w 0x2e2406a80a6805b 0x19c459789df13ba 0x740108025005a 0x2172010c001001e) (w 0x254405580990106 0x34a012c94b1142 0x164007801d010a 0x29040cd8cb4805b))) (q (q (w 0x60c12e403380b2 0x5c02f82030efe 0x9401683f90066 0xe0c01080590112) (w 0x74002800f001a 0x227a00bc001082e 0x5c00e80050432 0x22ec03580948043)) (q (w 0x14007896113d6 0x422012c021003a 0x86445c88a116da 0x740028021004a) (w 0x3c00080171a52 0x105c0004021801a 0x86400b40218042 0xd7c2f08108804b)))))))) (q (q (q (q (q (w 0x340008d29169e 0x277c49f801d12b2 0x2e2437b8417001e 0x74010867113ba) (w 0x400b8d29169e 0x992010c00d001e 0x2d3c45081630b92 0x14000800d004a)) (q (w 0x960108017003a 0x1bdc2c0863f0165 0xac012867112b2 0x5c5a78d290042) (w 0x34000800f003a 0x57c000c0010d9e 0x6d4096400d8d2e 0xf7c062800702e2))) (q (q (w 0x5e76b84de801f 0x2272010c00112c9 0x74367800503c2 0x3a02010c0210002) (w 0x137a002c01d000a 0x1b4c002401d9c02 0x192c67c40058042 0x31941ca8f18804b)) (q (w 0x13740b784b913e6 0x8400680d1001e 0x340948005018a 0x843698005018a) (w 0x3cfc002c0210dba 0x248c3388004801b 0x1b7400640018002 0x2a4c26e40018002)))) (q (q (q (w 0x361e88000800b 0x2a2007c0450001 0x860008dbd041e 0x2016c21500c9) (w 0xd2c00040338692 0xf61a680008073 0x2022c4110001 0x106400040498836)) (q (w 0x13636c80008097 0x2028c1bd0001 0x6ec00040538362 0x17e1f1800080b7) (w 0x2031c1ad0001 0x6cc0004065834a 0x1ae20a800080cf 0x203dc1a90001))) (q (q (w 0xfac000407d87ce 0x20e1f4800080ff 0x2042c4210001 0xf94000408987de) (w 0x20604080008117 0x2048c0e50001 0xd44000409586a6 0x29e1ee80008133)) (q (w 0x2054c41f0001 0x2b6400040ab87c2 0x2ce61b8000815f 0x205bcbc50001) (w 0x36bc00040b9883a 0x2fe72a8000817b 0x2064c00d1c91 0x2ecc00040cd828a))))) (q (q (q (q (w 0x34e5b4800081a3 0x206ac57d0001 0x5d400040e59e2e 0x3b671c800081d7) (w 0x2077cf330001 0x61c00040f382f6 0x3ee006840e81ef 0x2082cff90001)) (q (w 0x6340004109a066 0x45e2fe80008223 0x2091c1950001 0x38c000412d833e) (w 0x4c60d1800081c7 0x209cc1ab0001 0x326c000413b93d2 0x5066b58000827b))) (q (q (w 0x2038c0710001 0x198c00041459e16 0x54e68a800082a3 0x20abc1bf0001) (w 0x180c000415f94b2 0x58e52e800082c3 0x20b3d14b0001 0x3dac00040fd81fa)) (q (w 0x2ee05d800082d7 0xd120b7c2130001 0xec0004171801a 0x5d66b080008077) (w 0x20bdc21d0001 0x1864000417f843e 0x6361128000830f 0x20c7c2270001)))) (q (q (q (w 0xa7400041818302 0x6661208000832b 0x20cdc1ff0001 0x34127419f85fa) (w 0x68e1288000801b 0x20d2d0bb0001 0x1e9c000416582ca 0x65328000834f)) (q (w 0x344085c10b038d 0x5820d5c1750353 0x6b60c7804d0a0e 0x1520d7c1c90041) (w 0xea006c00d005a 0x43f47f6402d80e6 0x124370801502a6 0x54c3f7403b8302))) (q (q (w 0x23fc5a885510b4a 0x23e44eb83a30d46 0x2ec01d8965148e 0x20c1f88697031e) (w 0x6c687e81f08077 0x6ce6878b470dc1 0x8ea01dccf90076 0x24401d80510366)) (q (w 0x144459a84728077 0x140411d81b59a1e 0x1b5c04881610a0e 0x1a7a0dbc7eb0076) (w 0x6d400585010d72 0x8ec005c6d70362 0x60401d81b700a2 0xee3f580910d2e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100167577754),(1,15033966698),(2,138554640236686),(3,1794187),(4,131956093378672),(5,40047658886844524159178916660499071022),(6,9187487461137363353633),(7,2072769),(8,98967590600843),(9,623997044324469261068469436610),(10,98967590600851),(11,8486484176282435272838),(12,76473561187228333670768834),(13,1085491218274721838),(14,1035947225669288070),(15,299616250035522591037837475895),(16,5829873742163489333277),(18,1117019166458962054),(19,15033253921),(20,14362787926),(21,1761313),(22,12282028078),(23,132503030603822),(24,131951059886096),(25,12282405043),(28,12148170899),(29,41210733378204565390846244438107602976),(30,12148170866),(33,1008911880117485601),(34,12953559221),(35,139102986379445),(36,16980091061),(37,12685058205),(38,873796743262683250),(39,1085491218275115153),(40,14698111123),(41,14698127515),(42,123158255108142),(43,596754805902705669437358473249),(44,15032770593),(45,14698143899),(46,1761327),(47,12013887643),(48,15100682286),(49,10537361547),(50,10671595675),(51,10671579283),(52,132503030833198),(53,12953559197),(54,132503366148142),(55,10551681742394315907083),(56,106665581322286),(57,14429511726),(59,8301908637060392296479),(61,10537361555),(62,12617924778),(63,12617859226),(64,11611234350),(65,12617924762),(66,16980091037),(67,1728663),(68,11946770586),(69,103366039781530),(70,96766553808942),(71,8486511185786645037089),(72,11476754478),(73,123709689446557),(74,12013690994),(76,12282388627),(79,1080987068756508705),(80,2535600816706494325583344669311008),(81,69955653855569445169670854628402978838),(82,1117015863091576921),(83,12685041835),(84,16980091053),(85,12684976283),(86,15033311265),(87,10671562899),(88,67704310519439662506237984),(89,16443154602),(91,120960977617043),(92,93468824330354),(93,16174817326),(94,12617859219),(95,120409141100703),(97,76171514199764314497966274),(98,10671480878),(99,5829819724262903169071),(100,1008893738108371040),(101,139104395567159),(102,873801693615439918),(103,2454456314850465771467085281697806),(104,95118091730990),(105,12416622746),(106,100617327837352),(107,109412078436487),(108,92919940833326),(109,94569476735023),(110,9731956782),(112,8523382166933459836974),(113,96721223671518607821881376),(114,8043694750227223527580),(115,1085489020795371696),(116,127004935774254),(117,869298643743866926),(118,120410080772243),(119,139100369076378),(121,103365704048686),(123,8080547699380926505006),(125,307039355139001662269479469084),(126,8043627186336402997391),(130,1008892638596743264),(131,67706487500997274711064609),(132,12953428113),(133,810742502336348206),(134,16616668454977670222599963511674191878),(136,7158183477944901484590),(138,11806208971389616201745),(139,7084261378266736893985),(140,8855306451275012505647),(141,8486322022506594091054),(142,1042382087327481035551121268758),(143,68010231800598452325449761),(144,14832844998),(145,7158183463649907982382),(146,9335169526511208865992),(148,1135043461714329742),(150,7158129420455788986414),(152,846769099258085422),(156,97866870767663),(157,846776797584769139),(158,106114818744474),(159,37783396492984790827851801),(160,12617703571),(162,136901815599274),(163,8892141388778313203742),(164,1302667),(165,810744701494034478),(166,1008911880117420065),(168,1080994216388509811),(169,120960977658003),(170,74962256262186360202010711),(171,120408469757998),(172,299607786041985620508739362830),(174,98968060395688),(175,819748601005752435),(176,8338914725095779025010),(177,1139510772894089331),(178,12147990675),(179,139103321907373),(180,1843342),(181,132504104444049),(182,87421510402094),(183,126456052146222),(184,16322417255883433553510406),(185,36574286156377732552253472),(186,12148097178),(187,5030631860631401515556407588683806),(188,69521278372115055603925038),(189,136349039394862),(191,136350851334190),(192,1085493966248714286),(194,41874373565388964303945757211415248928),(195,864776349599670305),(196,1085468126920122414),(198,9334926285945399296046),(199,873792345753042990),(200,9298023790046486437952),(201,67706930105748257946779681),(202,123709756686493),(203,14942272545964605792262),(204,14429708334),(205,127004264259630),(206,67706967188395287235641377),(207,12953452701),(208,9150598490337226277021),(209,5829873724571303288862),(210,873798945037435014),(211,9334876754598251790471),(212,810741401750978606),(213,93468824289326),(214,4584366846801696243785426157846574),(215,711622070525763613),(216,132502493650990),(217,9150620988538851581998),(218,69521315265632343839268910),(224,1040428280677720110),(225,106115490013355),(226,8597218666330316947502),(227,810742502202130478),(230,9187347845152077348910),(232,1042382087327481035551121268767),(233,120960977616923),(236,106114214731822),(238,9298276029017134923869),(239,10671570990),(241,96768164503598),(242,1085494515199189038),(244,8302025744948450189458),(246,127005002620974),(249,7158142938402234974254),(253,1085466478256726062),(254,1945621567262883896),(260,15503253550),(264,1035927981263151150),(272,1085467577566740526),(279,68009235554801490794250273),(284,139104932995265),(285,94018043199622),(286,873796743799586950),(287,9150684056530854494322),(290,873791246241448070),(291,873793445264703622),(292,873797843311214726),(297,104576695600647841765367834),(298,1072106246840982281625681518614),(299,132506721787950),(304,9187491965289029156897),(306,864778000343089185),(307,1040437628204556334),(310,8264938575075259826209),(314,1085495065021898798),(315,1085491219684409537),(318,874013476387028890214644047894),(322,215421214094086426220741001247),(324,10552181674938504306717),(326,14351814606019314769930),(349,1499250),(354,9187564032779477336240),(356,1116998272919207993),(357,72846488039983529633185824),(363,83566574952471),(369,131956496031856),(370,3288653839),(384,68009604498690164172914721),(409,1139547611097399488),(423,14564114486),(427,9335065932723656384706),(432,131951194357894),(448,1008905832937685025),(450,1622031),(457,309521584070576447957741568032),(459,139103724904669),(473,873803891430621217),(474,1581239),(475,767611684168065468537604784168),(509,2039922),(516,123617277192009961460531234),(523,1892466),(552,1117025214175854790),(553,139103724904664),(560,19109802627395240610011181250072821792),(569,116561924391106),(582,126458200146120),(592,9150670556178675351720),(599,76473708756653131980701811),(600,12765628834200420605963),(604,119860459298954),(606,337597330710339236539262759284722513477661),(621,1121520016837673154),(629,1139527816330846322),(636,9003029042994028437618),(640,120410819158130),(648,13490045063),(652,1139532215182966941),(672,132505782657239),(688,1121522765683957964),(703,5829873750960857423900),(716,136905372278830),(738,123708749922457),(740,123708078530713),(743,98967590625448),(752,1013431426891710658),(788,127007150366862),(799,123708078497937),(803,98967926169768),(812,8892285518812213018793),(816,869298093652418713),(819,138554371711148),(832,1139534415481462988),(834,76473450376141908490027165),(843,1966310),(845,15906611389),(856,11806461178467179749408),(861,1139547609620979900),(870,15906480326),(875,1761394),(880,1117019165787865203),(887,2398324453952576544793),(892,123709756555417),(899,14832738439),(902,7158129427602614665262),(903,1013430876867494082),(908,76171477306276164394156204),(911,1008892088638775327),(913,14315123789751604543522),(931,15638020264),(936,3383583),(940,3547423),(941,16913399932),(946,8486511163792989823063),(952,15638151369),(954,14698111115),(956,819754099772031030),(957,10603585566),(962,3547447),(978,3547457),(988,41210611604507597074156980532410581022),(989,1080963976730959895),(992,126453636219014),(996,284755528881373903497283764246),(1000,3383643),(1010,3514721),(1013,1884387),(1015,15436791894),(1039,3416445),(1044,3383667),(1048,8486497689285172986050),(1054,19647110820264355939172366),(1127,16107405340),(1139,132505983885488),(1143,120411087610010),(1145,438268557303517604303000043549),(1148,16644882552),(1150,15839576240),(1154,139103322202328),(1156,1139534415481421978),(1158,1013430327044579443),(1202,15436529718),(1213,138554371522732),(1221,132506252230832),(1225,9335169523761758765171),(1259,16913318012),(1267,9335169526510873321587),(1272,19647258430245742634549270),(1275,1292568831210160160),(1280,3449209),(1287,36574286124867380446691360),(1288,29319808829440772280672285),(1299,139104395993282),(1303,9187564042676491477209),(1309,96768164479022),(1312,1008911880251637793),(1315,15436611648),(1316,11437526296992653131814),(1318,10551974489564368805902),(1339,160949132097927575430135726094),(1340,37783211994006760236449824),(1343,96768433111086),(1345,37783211917454912755327005),(1352,139102919434394),(1353,138554640236747),(1357,3383607),(1359,215421213946507966182341214239),(1369,7896026205551691227270),(1370,11437233557518913028111),(1375,9150593984536427307062),(1387,87421711753363),(1399,3416411),(1404,12765664863547799822362),(1405,139104395829424),(1412,10604126238),(1413,16107421726),(1421,19647110820264355939139598),(1422,8265123215508995563547),(1423,76473450412170705508991157),(1424,309521584070553915114050027549),(1431,15033172015),(1433,1135030266030686301),(1434,126458535788749),(1448,37783211921949166198521888),(1456,138554371571884),(1457,9150593986729276547159),(1461,66497856869814173953056908),(1463,16107913306),(1468,9298275992726473170974),(1472,55616786497414924738887814),(1476,1116998267818156087),(1477,136905372336297),(1490,72846267115957694104092848),(1494,36574286124867380379582496),(1495,9150449851754554531870),(1500,14430060745),(1514,13288857646),(1535,138554640236765),(1541,12953493680),(1566,711654513233231905),(1567,963853891262038105),(1568,12765709902292852490266),(1569,1269899),(1580,26599578080272879938953242),(1587,4612122915974116999197),(1594,16174817453),(1595,10551929453568162258970),(1596,130307229155533),(1606,11437373169657520209951),(1607,111611974123661),(1612,15503638614),(1617,14631403718),(1618,138554640236748),(1623,106114214731921),(1626,1008911880251736097),(1632,106115490029721),(1633,9298276038363789754568),(1637,27808651527870649867649046),(1639,96768432914478),(1642,27808651550416138681237526),(1658,4612122915974116933661),(1660,15436873824),(1661,104576695600647841765384221),(1666,1558357077675171922),(1671,9597673518),(1672,111838699131638170830815282),(1684,138554640228553),(1691,10200932376),(1707,114859759342597481028821024),(1708,10671571089),(1711,126458401571018),(1720,15503802569),(1723,16107618358),(1725,10551929453568162258958),(1728,29319808829438021958082586),(1729,127008626122806),(1735,13557293102),(1743,12214255663),(1748,309519770017737215563647942678),(1753,66498447057536491931697290),(1755,10551947455322220896270),(1759,9297870667657008095262),(1764,873796744135131270),(1768,138554371571901),(1784,963870386017198219),(1788,15503450247),(1791,1049465171377447046),(1794,136905372827849),(1816,864790096045736000),(1849,87421443252359),(1855,16711401502),(1856,15436333086),(1861,34760011924705551143452694),(1862,132503836164269),(1868,1008889886528970839),(1879,119860458799242),(1880,119860257472650),(1888,15101288605),(1896,76171477306276163790143656),(1903,309521584070549423609117614102),(1913,132504104607790),(1932,93469629595694),(1950,80273610948655),(1951,1884207),(1964,299610809168213914324107051039),(1966,702640713820807199),(1976,79167991570447),(1980,7932973744041330139274),(1990,299610809352780439751368302624),(2010,240186664156269352916145717279),(2028,11437733493362508881970),(2036,864778000343892001),(2058,139104932995288),(2069,1008893188419747873),(2072,36573585121568230725640221),(2079,1966127),(2093,1499183),(2096,2039855),(2103,16644964472),(2137,106114751733806),(2142,1085473625686343726),(2145,12987070831177367224352),(2146,15436316700),(2147,15436824666),(2157,9150666047630171045977),(2163,864778000343957537),(2174,132503030800430),(2176,1008911879848984609),(2204,132506654679086),(2208,16711950551),(2216,97318255845422),(2217,1085497264045154350),(2223,16107700288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x39c2a484d70441 0x3b405b81fb0dc2 0x63c6e481010072 0xec05380910d2e) (w 0x6c409840b78366 0x17c05380b7009a 0xee34b80910076 0x7ec00a81c504ad)) (q (w 0x6040af81750112 0x26c1d1883c816f 0x42c0a38e310ef2 0x39e87e8ef30606) (w 0x5fc07381b30491 0x1443ba81830302 0x1a5c01d80b701ee 0x14400587c081db))) (q (q (w 0x1fac0c0808902ae 0x167c34d86868203 0x71406c824500f2 0x29fc38680cd199e) (w 0xf404a81fb02ba 0x60401d80ed0202 0x19bc047403b8d2e 0x1a5c01d80270176)) (q (w 0x6d48a8801c804f 0x2a4419988ef058a 0x3a6200ec6d10472 0x43144eb8cf50eca) (w 0x5f467c803b948e 0xea03cc04b06f6 0xdc467c817d03ce 0xfc01a80790106)))) (q (q (q (w 0x1afc37e84df1bfe 0x43f48a8864701a6 0x25c34483031de6 0x4c23888ef16c2) (w 0xa40c080b7003a 0x1b400383fb0da2 0x27da009c697004e 0x43144eb8c770816)) (q (w 0x767408965148e 0x2d8434483031de6 0x8ec0da84710d76 0x1b4401481810156) (w 0x60c00380270d2e 0xd6009805100a6 0x11e43e08d0f09bd 0xccc2a5834f18b2))) (q (q (w 0xc0c779801d1cfe 0x14c028803501ee 0x1b4401480130306 0x4e00380270d2e) (w 0x1b4009800d1481 0x92006c697004e 0x343698013805a 0x76687808c801b)) (q (w 0x961dd83c10b9d 0x22411e8d0f0351 0x1a2a013c0b902ea 0xee7798035838a) (w 0x7ba029c0bb0d2d 0xb946db888d0a32 0x1d6404183371492 0x27408640798f0a))))) (q (q (q (q (w 0x7dc0fa90c50046 0x44c03c818300f6 0x26f4423886b0616 0x37c16183f111ba) (w 0x65c0fb40238eb2 0x29243b5813305ca 0x1d641d183b7071a 0xa340fa40798f0a)) (q (w 0x3ec391818300de 0x1e419b833b0206 0x21a442281130616 0x8c33788d91372) (w 0xfc40a082c30dfe 0x2ad452640238eb2 0x1d643c28023024e 0x19bc05240238746))) (q (q (w 0x14c40be806f90d6 0xa8437486a10e2a 0x1a2c31684a1053e 0x1e62f7854b0ab6) (w 0x4314299812d03dd 0x1e42d285ad0e2a 0x8c3f4881700f3 0x2ee40a0847309fe)) (q (w 0x7425c8097031e 0x10fc1f8830315f6 0x882011c3a30d62 0x173c6db90fd0136) (w 0x6040428049218a 0x2ee403c8472811b 0x63c25c80970282 0x3aba03cc01d15f6)))) (q (q (q (w 0x1e48a88eb1024a 0x1d4450087e5011a 0x8c3ce87a10f46 0x1b40b78a470746) (w 0x23e486386e10302 0x4314144810a8047 0x7ca03cc0850092 0x1f405e83371fb2)) (q (w 0x1e743a88a9b00f2 0x5fc52383a301c6 0x25940c090c70046 0x1a5c029800d1d02) (w 0x343c28886848047 0x1e6042818d09d6 0x431c47c90312189 0xa44b28e8100f2))) (q (q (w 0x1a5c00680230dae 0x1bd400c85608047 0x33e203cd0150de2 0x1a5c00680790046) (w 0xa84087817c8047 0x1a2c7688719031e 0x12243e04079803a 0x173c26f8165010b)) (q (w 0x3de403c90fd22a2 0x1c0c32982ca80f3 0xc0c21f879f103e 0x156c0378079006a) (w 0x283c86287ef0a96 0x291c1d18b21175a 0x275c05d86a30b56 0x5bc0c088f9218e)))))) (q (q (q (q (q (w 0x259400680230d2e 0x154436b87ee80df 0x48a046c8f900f3 0x10fc1f88303003a) (w 0x1fa486287a50d62 0xe8c86390c318ce 0x275c05d8a4700f2 0x8c34b800d11f2)) (q (w 0x42f2037c96500de 0x3bcc5c581cd01d6 0x2d84266874680f3 0x16640c0868b0d12) (w 0x12c5b58084811f 0x62c27990c50fde 0x31042c484cb0306 0x137425684b9191e))) (q (q (w 0x16ac2e7915109be 0x1b443f7404ba18e 0x13cc682848c810b 0x194c70280850a6e) (w 0x2162d583fb0e12 0x32340c183370115 0xfc4368802918ee 0x1f4440f804b010a)) (q (w 0x1e743cf87511536 0x23c18190fd087e 0x25941fd806d02de 0x275c0c08079148e) (w 0x2cc0a2404ba18e 0x13cc13e40958dfa 0xfec3688029026e 0x25e86385ab12ca)))) (q (q (q (w 0x1b4401481371d15 0x137c26e8479095a 0x431c2d5896522a2 0x1f4440f8084813b) (w 0x21621e879d0f3e 0x22c0f7837103f5 0x323c66584cb0306 0x123409b84f30972)) (q (w 0x431431c86d10052 0x2141f8840b012a 0xe640478303013a 0x1b40b7854b0096) (w 0x1e4523896507f6 0x431c4eb85ab0302 0x12c04b90c28097 0x1bc74090c713ae))) (q (q (w 0x33e400680230d2e 0x3405d8a40801b 0x4c006c69700da 0x18c03d82488047) (w 0x5c432686988097 0x4d46ab84b10b12 0x1f44414881f025e 0x1f7c3f0827d0f4a)) (q (w 0x8a037c4f30fd2 0x3ca006c00d0da6 0x1b82011c0150152 0x5a03cc00d0332) (w 0x3140b78bd501ae 0x6c434b40858332 0x58401e804d038e 0x1c0b680d1010e))))) (q (q (q (q (w 0x1e402d87eb018a 0x133438b404d801a 0x6646c788310972 0x291a043c0c51d62) (w 0x2344eb8ef319ea 0x741818697218a 0x5b4055808700ca 0x6640628017007e)) (q (w 0x1340b7821117aa 0x7667c800d00f2 0x72026c1870191 0x16c0ef40138026) (w 0xfc00b401d801a 0x3140b7816d17aa 0x74042403f8332 0x1b4c009400d801a))) (q (q (w 0x454447e400d801a 0x1784333847d09be 0x3428281531212 0x4e0c786e10102) (w 0x6cc00980b70d2d 0x16f4280859c8027 0x1b5c0da81ac803b 0x7400380270fd6)) (q (w 0xd2009c013001a 0x29c257401d83f6 0x1c3c1ab8ca2804f 0x1b8434b807993ce) (w 0x3302042c00d0026 0x150463c408b808a 0x1a2c3448dff16c2 0x4a42288d0f22a2)))) (q (q (q (w 0x20400680130d2e 0x1e43704085810a 0xb5c58d408d801a 0x15a41648e81148e) (w 0x2a4c2f8834f1abe 0x4a42508bff0136 0x23401a830321fa 0x21401dc6970076)) (q (w 0x3ba042c013001a 0x18f45d2408d807a 0x173c87e808f8d16 0x1b5c0408013011a) (w 0x3b42046c0850d2e 0x4544094408f811e 0x1b5c046808f811e 0x21400980810d2e))) (q (q (w 0x22400e8696810b 0x330a00ec08502ea 0x11f42f8915111ce 0x1e422885410252) (w 0x1b84039818f00a2 0x1ce00e800d0d2e 0x1a5c4f386810dc1 0x343c1244079801a)) (q (w 0x1a5c0c0812901ce 0x1dd40c1817f01ee 0x1e400e807300a2 0x137c0208f1880f3) (w 0xec00640418236 0x63a01dc07900e6 0x17c04080510016 0x23c513800c8017))))))) (q (q (q (q (q (q (w 0x20434b86d70016 0x2e3f5803b003a 0x8fc27c80ff03d1 0x39c01e80b30202) (w 0x1a5c0c080350dae 0x343f5800b02fe 0x2e01d801d0306 0x1a5c4c5915102d1)) (q (w 0x8bc7f4401d801a 0x7402080dd006b 0x2e006800b00a6 0x762e781d91879) (w 0xd201dc02b0341 0x36fc450401b8036 0x30c5178904806b 0xf6006800b0d2e))) (q (q (w 0x136c37a86f10031 0x1a5c006800b202a 0x106368800a8033 0x14e418877117fd) (w 0x17c46af86f51525 0x6401e805380a6 0x10434b800d0016 0x2c02d80128017)) (q (w 0x21c09486968027 0x5bc01f82110156 0x4e009800b018a 0x1a5a00cc1df0015) (w 0x844055808700a6 0x16c621800d0332 0x2e00c80130016 0x170448485031325)))) (q (q (q (w 0x140c87e86588027 0x6648480490046 0x640948dd122a5 0x1b7c0448b35031e) (w 0xb40038111034a 0x2a00cc00d0016 0x37fc13a40238dbe 0xb40488023002e)) (q (w 0x22200bc4510016 0x1284345806901aa 0x2c00c80170312 0x8e369800a8033) (w 0x63a01ec6970032 0x2c01e8051005a 0x1f0200bc697002e 0x1f402480150022))) (q (q (w 0x1a2a01fc167034e 0x431c25090c511e6 0x1d43e0805100f6 0x291c4eb802d0252) (w 0x6c01e803f11f2 0xaec00b8189076a 0x36005800d0d2e 0xcc04c81fb0e19)) (q (w 0x2c00b8697001a 0x5e2006c023007a 0x310c02d8199005a 0x5c00c8696802f) (w 0x2e011800d0016 0x2c4334800322bd 0x1b6c0148d7720de 0x2600480ad0016))))) (q (q (q (q (w 0x2dbc3ad81551b51 0xa400780550f76 0x43ad400d8db6 0x28443e488cf0b56) (w 0x457c05889b121b6 0x35dc83787bb16de 0x1b6c014800d02ee 0x1ac330819c801b)) (q (w 0x27c02a81af119e 0x260058009001a 0x19a461f80cf10d5 0x28ec04d817b1612) (w 0x35dc2e780e92166 0x20c48680450b8a 0xb8c36d80290102 0x173a006c0090016))) (q (q (w 0x940ec8447008a 0x1d6c279813f10d6 0x35dc8378b6f0cd2 0xa4040800f001a) (w 0x24171800b0db6 0x29e433c8172801b 0x41bc3ad83a30d46 0x5440098d7722be)) (q (w 0x1b6c041890d07e2 0x27c2009c2e30016 0x20c46783f10316 0x172443540018002) (w 0x1a8c5418edf119e 0xe8c27980010eb6 0x1eec5b7915f0cd2 0x4c6bb906f1616)))) (q (q (q (w 0x2c36d8029001a 0x72000c00905c6 0x204041813d008a 0x3b04132400d80c2) (w 0x3d40708db28027 0x2c2e181950a06 0x68c106857e802f 0x1b6c486915f002e)) (q (w 0x99200bc2e30016 0x3400b80198076 0x604880090002 0x4004c209031d) (w 0x22400584170016 0x36004800a8003 0x5e00080a70385 0x40068039004d))) (q (q (w 0x9540fe401d8102 0x2c41d186a321b6 0x41bc3dd915f0eb6 0x1b6c01481771aee) (w 0x20143f68d108047 0x26f414282550812 0x19a41d186a311ba 0x2c2c3dd915f0eb6)) (q (w 0x8c1718d7720de 0x173c13d80e9003a 0x1b6c00680290072 0x20419b800b0c2e) (w 0x78a00ec0170002 0x62011ca4104da 0x3a401180138026 0x2c00680390b9e)))))) (q (q (q (q (q (w 0x5c000801d0102 0x52000c00b082e 0x99c0ba815f00e2 0x1d52006c0010016) (w 0x5648af40158146 0xfc404d8b0b1aee 0xa40bf807f0356 0x34000800b0db6)) (q (w 0x34009809e8003 0x600584170002 0x25844a881910725 0x24ac25e887a801b) (w 0x2c744f840179252 0x2ccc00681850746 0x1b346e8400d826e 0x6634586890c46))) (q (q (w 0x454426f86230009 0x173c07780830032 0x204000800b2272 0x173c104818f0072) (w 0x204000800b2272 0xa40068016800b 0x5e0348e8c801b 0x2de443a85af16a1)) (q (w 0x22845d788a91176 0x8e0028088803b 0x1fc0ba801702b9 0x16ac037401783ca) (w 0xa455f891b2186 0x5c01140279182 0x6002800b0002 0x457c0e880b121b5)))) (q (q (q (w 0xa46bb8c770eaa 0x4dc00a8c76800b 0x114c00ac54b069e 0x2c2c36d8029000a) (w 0x63c0288183000b 0x2c00780010412 0x2dbc5778252802f 0x35dc63b87530eb6)) (q (w 0x5c011c8cf1616 0x8240c7807b00a2 0x2c36d802920de 0x30f200bc0010306) (w 0x1540308447004a 0x2c2c106915f0102 0x63c03d88cf0042 0x5c055800b0412))) (q (q (w 0x14400440178002 0x11a004c0010016 0x2e04279858b0b4a 0x28c57780a516c6) (w 0x31dc09b87530eaa 0x246c2798d80804b 0x9448c887b1b06 0x2c7a012c0290c2e)) (q (w 0x279c25c83971ae2 0x13cc2a88d80805b 0x22e445488751156 0x60c007802d004a) (w 0x173c03680ab0122 0xa455980812272 0x3c403d80090db6 0x2c00b8209031e))))) (q (q (q (q (w 0x188c4bd40258002 0x2c779868b0d12 0x2bbc57c8b62805b 0x4dc3a987550146) (w 0x9c488403398ee 0xcc491892b1232 0x2ffa013c0291666 0x17d4019c1210c46)) (q (w 0x9c01a87b88073 0x9401680391666 0x1b6c0c7802900f6 0x2040c1800b0412) (w 0x2600480170002 0x1ec01781c1031d 0x2ec00d8cb51482 0x400580170012))) (q (q (w 0xd82004c00b082e 0x1443ba801783da 0x9600480010016 0x5e03d8063002d) (w 0x940bf800f0009 0x2c00081830012 0x1b6c01480170046 0x2400081830016)) (q (w 0x91c0734005804a 0x1443ba80f70492 0x5e00581ed0306 0x8e06680490295) (w 0x1f405e8c430479 0x58c01180e70092 0x2c0f681e50306 0x8c00c80cc8047)))) (q (q (q (w 0x2c004800502fe 0x542f840198002 0xfc400e800d0066 0x3c62006c0290306) (w 0x3407e80e50c52 0x1a407386db0096 0x5c01180191de6 0x40c181ed02fe)) (q (w 0x160058009000a 0x36025806b0275 0x82c03080311eb9 0x233c0108b0b00aa) (w 0x2400581ed001a 0x412006c001000a 0x341d981170026 0x24000800b03da))) (q (q (w 0x6c520400d800a 0xbc03d870c8027 0x2ec00d8013196a 0x240008005001a) (w 0x2c36e800b082e 0x2c0cd800b0d9e 0x3cfc000c00b082e 0x18fc7da89ae800b)) (q (w 0x121c4358b890052 0x3dc44ac86ef0d9e 0x19c417782e9070a 0x2600780050002) (w 0x3262005d03f0001 0x25645c48a77026e 0x24367800f0ce2 0x43bd80050002)))))))) (q (q (q (q (q (w 0x27aa004c0011b3e 0x364b089b71eb2 0x253c4a880a112bd 0x3d644d3400f9192) (w 0x11e466a40139332 0x26c26e84df095a 0x7741d18a9e802b 0x3c00984f3002a)) (q (w 0x29da006c137001a 0x3e33889591712 0x2cbc4ac8b891f69 0x3c33882ef05d2) (w 0x1b3c36d8029026e 0x74c62c40138002 0x11e42f8854b0a42 0x243426f85e108e6))) (q (q (w 0x3c04d80131a52 0x1b3c36d8029026e 0xba400640138002 0x5a4014867105de) (w 0x1b3c007809b0026 0xa409b80090016 0x3600080050db6 0x2772001c6710005)) (q (w 0x152c3388d37019e 0x178431185f1070a 0x34a448686f9194a 0xa400486cf0006) (w 0x3400080050db6 0x33ec446400f8016 0x19c457789df1342 0x5a2009cd7b0ea6)))) (q (q (q (w 0xc04980130136 0x1b6c014800d001e 0x1dec00280090002 0x260008d9f0002) (w 0x24006d05b0001 0x40ac08481068013 0x1c7c1988caf1816 0xe0402b400fa056)) (q (w 0x3e007816b033e 0x4e00480590001 0x17d487385c30075 0x24009807704c2) (w 0x22c00880c68027 0x41808c3d0e0e 0x1b3c0d040118bea 0x47c00880050056))) (q (q (w 0x5a402785f5065a 0x4c63a800f1316 0x43bd80090016 0x2602e8000800b) (w 0x1c4ef80cb01b5 0xfc44d086a3017e 0x7c7c68461175a 0x1b3c5c489dd0aa2)) (q (w 0x2cbc49188dd12b2 0x1400480291e7e 0x433886730016 0x64a003c00120b6) (w 0x2d40a6910115ae 0x5241008203006e 0x10c739804c801f 0x1c0078065029a))))) (q (q (q (w 0xc0004007800a 0x30fc08e4003800e 0x4ac08a89dd0f42 0x21ac42389230d9e) (w 0xa43388f3f12b2 0x146ac80010012 0x52479e4007801a 0x2bc10081430013)) (q (w 0x1e0028001000e 0x462006cd590009 0x9141249141079a 0x40a7814904ee) (w 0x8041018037076a 0x360068003000a 0x56c6f880f90271 0xdc1da8001001a))) (q (q (w 0x3600282010406 0xdc00680af0011 0x1400082010406 0x41840004007800e) (w 0x40fc51380028013 0x37e409440038002 0x40058f3d0182 0x1400380671886)) (q (w 0x3cfc20b80090006 0xe22b80018002 0xc26c84590001 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h80 h95 h103 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z773 u80 80) u95 95) u111 111),Z1509,(R Z2537 u117 117)⟩,⟨⟨Z244,Z3948,Z244,Z244⟩,(R u18 Z974 18),(R u103 Z1779 103),Z2898⟩,⟨⟨(R u65 Z452 65),Z4027,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1181 u95 95) u119 119),Z2096,Z3196⟩,⟨⟨(R Z617 u80 80),Z4100,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1337,Z2273,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,Z790,Z1536,(R u55 Z2613 55)⟩,⟨⟨Z308,Z3966,Z308,Z308⟩,(R u82 Z1012 82),(R u98 Z1828 98),Z2965⟩,⟨⟨(R Z511 u66 66),Z4044,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1217,(R u98 Z2145 98),Z3321⟩,⟨⟨Z645,(R Z4128 u117 117),Z645,Z645⟩,Z1400,(R Z2327 u125 125),Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z890 18),Z1643,Z2695⟩,⟨⟨(R u103 Z344 103),Z3983,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u18 Z1083 18),(R u34 Z1912 34),Z3010⟩,⟨⟨Z542,Z4061,Z542,Z542⟩,Z1248,(R u123 Z2204 123),Z3434⟩,⟨⟨Z665,Z4145,Z665,Z665⟩,Z1437,Z2358,Z3690⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3929,(R u1 Z205 1),(R u1 Z205 1)⟩,Z937,(R u34 Z1719 34),Z2795⟩,⟨⟨(R u1 Z408 1),Z4009,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u123 Z3068 123)⟩,⟨⟨Z565,Z4078,Z565,Z565⟩,(R u18 Z1297 18),Z2252,Z3493⟩,⟨⟨Z715,Z4162,Z715,Z715⟩,Z1481,Z2378,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,Z778,Z1515,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z276,Z3954,Z276,Z276⟩,(R u18 Z985 18),(R u103 Z1790 103),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z472,Z4031,Z472,Z472⟩,Z1197,Z2112,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,(R Z1362 u31 31),(R (R Z2297 u47 47) u61 61),Z3582⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,Z794,Z1541,(R u123 Z2640 123)⟩,⟨⟨Z329,Z3971,Z329,Z329⟩,Z1043,(R u98 Z1841 98),Z2971⟩,⟨⟨Z519,Z4048,Z519,Z519⟩,Z1224,(R u98 Z2154 98),Z3327⟩,⟨⟨Z650,Z4132,Z650,Z650⟩,Z1406,Z2331,Z3632⟩⟩,⟨⟨⟨Z172,Z3914,Z172,Z172⟩,(R u82 Z903 82),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u55 Z2704 55)⟩,⟨⟨(R u40 Z363 40),Z3987,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u18 Z1094 18),(R u34 Z1922 34),Z3016⟩,⟨⟨Z546,Z4065,Z546,Z546⟩,Z1262,(R Z2218 u111 111),Z3452⟩,⟨⟨Z671,Z4149,Z671,Z671⟩,Z1442,Z2363,Z3719⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3934,(R u1 Z212 1),(R u1 Z212 1)⟩,Z950,(R u98 Z1732 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u1 Z423 1),Z4013,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u55 Z1139 55),(R u40 Z2031 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z593,Z4085,Z593,Z593⟩,(R u18 Z1305 18),Z2256,Z3500⟩,⟨⟨(R Z719 u80 80),Z4166,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1496 u95 95) u125 125),Z2435,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,Z782,Z1527,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z288,Z3958,Z288,Z288⟩,(R u82 Z998 82),(R u40 (R u34 Z1800 34) 40),Z2922⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,Z1205,Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z627,Z4120,Z627,Z627⟩,(R (R Z1367 u31 31) u59 59),Z2307,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3899,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z833 1) 18),Z1551,Z2670⟩,⟨⟨(R u103 Z333 103),Z3975,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1063,Z1872,Z2991⟩,⟨⟨Z528,Z4052,Z528,Z528⟩,Z1228,(R u98 Z2161 98),Z3339⟩,⟨⟨Z654,Z4137,Z654,Z654⟩,Z1420,Z2341,Z3639⟩⟩,⟨⟨⟨Z185,Z3918,Z185,Z185⟩,(R u82 Z910 82),(R u34 (R u1 Z1666 1) 34),(R u55 Z2716 55)⟩,⟨⟨Z391,Z3996,Z391,Z391⟩,(R u82 Z1109 82),(R u98 Z1948 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z555,Z4070,Z555,Z555⟩,Z1273,Z2229,Z3460⟩,⟨⟨Z695,Z4154,Z695,Z695⟩,Z1447,Z2368,Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3938,(R u65 Z226 65),(R u65 Z226 65)⟩,Z962,(R u98 Z1739 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u65 Z437 65),Z4018,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1156,Z2070,(R u123 Z3100 123)⟩,⟨⟨Z601,Z4092,Z601,Z601⟩,(R u82 Z1322 82),Z2261,Z3524⟩,⟨(R Z723 u80 80),Z1500,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3866,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z786,Z1532,(R u55 Z2600 55)⟩,⟨⟨(R Z298 u66 66),Z3962,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1008 82),(R u40 (R u34 Z1812 34) 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,Z1213,(R u34 Z2126 34),(R Z3229 u128 128)⟩,⟨⟨Z632,Z4124,Z632,Z632⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1628 u31 31) u64 64),Z2690⟩,⟨⟨Z340,Z3979,Z340,Z340⟩,Z1076,(R Z1903 u117 117),Z3001⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,Z1236,(R (R Z2191 u47 47) u59 59),Z3417⟩,⟨⟨Z659,Z4141,Z659,Z659⟩,Z1428,Z2345,Z3649⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3923,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R u98 (R u65 Z1692 65) 98),Z2773⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4005,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u82 Z1119 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z561,(R Z4074 u117 117),Z561,Z561⟩,Z1285,Z2240,Z3467⟩,⟨⟨Z704,(R Z4158 u117 117),Z704,Z704⟩,(R (R Z1471 u31 31) u61 61),Z2374,Z3741⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3943,(R u65 Z233 65),(R u65 Z233 65)⟩,Z967,Z1746,(R u55 Z2860 55)⟩,⟨⟨(R u65 Z446 65),Z4023,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1177 u95 95) u119 119),Z2088,Z3111⟩,⟨⟨(R Z613 u80 80),Z4096,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u82 Z1329 82),Z2267,Z3559⟩,⟨(R (R Z749 u31 31) u47 47),Z1504,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R (R Z774 u80 80) u95 95) u111 111),Z1510,Z2538⟩,⟨⟨Z249,Z3950,Z249,Z249⟩,(R u18 Z981 18),Z1780,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,Z1182,Z2097,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1341,Z2274,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,Z791,Z1538,(R u123 Z2628 123)⟩,⟨⟨Z317,Z3967,Z317,Z317⟩,Z1023,(R u98 Z1829 98),Z2966⟩,⟨⟨Z512,(R Z4045 u117 117),Z512,Z512⟩,Z1218,(R u98 Z2148 98),Z3323⟩,⟨⟨Z646,Z4129,Z646,Z646⟩,Z1401,(R (R Z2328 u111 111) u125 125),Z3618⟩⟩,⟨⟨⟨Z139,Z3911,Z139,Z139⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1653 u80 80) u95 95),Z2697⟩,⟨⟨(R u103 Z345 103),Z3984,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u18 Z1087 18),(R u40 (R u34 Z1916 34) 40),Z3012⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,Z1251,Z2211,Z3437⟩,⟨⟨Z666,Z4146,Z666,Z666⟩,Z1438,Z2359,Z3697⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3930,(R u1 Z206 1),(R u1 Z206 1)⟩,Z940,(R u34 (R Z1729 u2 2) 34),(R Z2800 u117 117)⟩,⟨⟨(R u1 Z411 1),Z4010,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 Z1133 55),(R u40 Z2025 40),Z3071⟩,⟨⟨Z584,Z4081,Z584,Z584⟩,(R u18 Z1299 18),Z2253,Z3495⟩,⟨⟨Z716,Z4163,Z716,Z716⟩,Z1490,Z2379,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z779,Z1516,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z281,Z3955,Z281,Z281⟩,(R u18 Z986 18),(R u103 Z1791 103),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4032,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1199,Z2114,Z3220⟩,⟨⟨Z622,Z4117,Z622,Z622⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3585⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3895,(R u1 Z103 1),(R u1 Z103 1)⟩,Z795,Z1542,(R Z2643 u119 119)⟩,⟨⟨(R u103 Z330 103),Z3972,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1046,(R Z1850 u104 104),Z2977⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,Z1225,(R u98 Z2157 98),Z3328⟩,⟨⟨Z651,Z4134,Z651,Z651⟩,Z1407,Z2332,Z3633⟩⟩,⟨⟨⟨Z175,Z3915,Z175,Z175⟩,(R u82 Z906 82),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2706⟩,⟨⟨Z380,Z3988,Z380,Z380⟩,(R u82 Z1103 82),(R u98 Z1936 98),Z3017⟩,⟨⟨Z547,Z4066,Z547,Z547⟩,Z1267,Z2223,Z3454⟩,⟨⟨Z678,Z4150,Z678,Z678⟩,Z1443,Z2364,Z3722⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3935 u117 117),(R u1 Z213 1),(R u1 Z213 1)⟩,Z951,(R u98 Z1735 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u1 Z424 1),Z4014,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u55 Z1142 55),(R u40 (R Z2034 u39 39) 40),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z594,Z4086,Z594,Z594⟩,(R u18 Z1306 18),Z2257,Z3505⟩,⟨⟨(R Z720 u80 80),Z4167,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R Z1497 u95 95) u125 125),(R u40 Z2446 40),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,Z783,Z1528,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z289,Z3959,Z289,Z289⟩,(R u82 Z999 82),(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z489,Z4036,Z489,Z489⟩,Z1210,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z628,Z4121,Z628,Z628⟩,(R u123 Z1382 123),Z2309,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3900,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z836 1) 18),Z1606,Z2678⟩,⟨⟨Z334,(R Z3976 u117 117),Z334,Z334⟩,(R Z1071 u117 117),(R Z1875 u39 39),Z2992⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,Z1229,(R u98 Z2163 98),Z3341⟩,⟨⟨Z656,Z4138,Z656,Z656⟩,Z1423,Z2342,Z3641⟩⟩,⟨⟨⟨Z186,Z3919,Z186,Z186⟩,(R u82 Z912 82),(R u34 (R u1 Z1668 1) 34),Z2753⟩,⟨⟨(R Z400 u80 80),Z3997,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u82 Z1113 82),(R u98 Z1949 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z556,Z4071,Z556,Z556⟩,Z1280,Z2230,Z3462⟩,⟨⟨Z697,Z4155,Z697,Z697⟩,Z1452,Z2369,Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3939,(R u65 Z227 65),(R u65 Z227 65)⟩,Z964,(R u98 Z1740 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u65 Z440 65),Z4019,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1158,Z2076,(R u123 Z3101 123)⟩,⟨⟨Z605,(R Z4093 u117 117),Z605,Z605⟩,(R u82 Z1323 82),Z2262,Z3525⟩,⟨Z724,Z1501,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3799⟩⟩⟩,⟨⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z787,Z1533,(R u55 Z2601 55)⟩,⟨⟨Z300,Z3963,Z300,Z300⟩,(R u82 Z1009 82),(R u34 Z1813 34),(R u123 Z2941 123)⟩,⟨⟨Z498,Z4041,Z498,Z498⟩,Z1214,(R u34 Z2134 34),Z3317⟩,⟨⟨Z633,Z4125,Z633,Z633⟩,Z1395,(R Z2324 u111 111),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1629 u31 31) u64 64),Z2691⟩,⟨⟨(R u103 Z341 103),Z3980,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u18 Z1077 18),(R u40 (R u34 Z1906 34) 40),Z3003⟩,⟨⟨Z533,Z4058,Z533,Z533⟩,Z1239,(R (R Z2193 u47 47) u59 59),Z3420⟩,⟨⟨Z660,Z4142,Z660,Z660⟩,Z1432,Z2354,Z3651⟩⟩,⟨⟨⟨Z194,Z3924,Z194,Z194⟩,Z922,(R u98 (R u65 Z1694 65) 98),Z2776⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4006,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u82 Z1120 82),(R (R (R u103 Z2007 103) u104 104) u119 119),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z562,Z4075,Z562,Z562⟩,Z1287,Z2242,Z3488⟩,⟨⟨Z705,(R Z4159 u117 117),Z705,Z705⟩,(R (R Z1473 u31 31) u61 61),Z2375,Z3745⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3944,(R u65 Z237 65),(R u65 Z237 65)⟩,Z970,(R Z1769 u39 39),(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨(R u65 Z447 65),Z4024,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1178 u119 119),Z2089,Z3113⟩,⟨⟨(R Z614 u80 80),Z4097,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u82 Z1331 82),Z2268,Z3560⟩,⟨(R (R Z750 u31 31) u47 47),Z1506,Z2488,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3841,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z775 u80 80) u95 95) u111 111),Z1512,(R Z2539 u117 117)⟩,⟨⟨Z261,Z3951,Z261,Z261⟩,(R u18 Z982 18),Z1781,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z459,(R Z4029 u117 117),Z459,Z459⟩,Z1190,Z2103,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,Z1344,Z2276,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,Z792,Z1539,(R u123 Z2629 123)⟩,⟨⟨(R Z323 u39 39),Z3968,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1032,(R u98 Z1839 98),Z2968⟩,⟨⟨Z513,Z4046,Z513,Z513⟩,Z1222,(R u98 Z2151 98),Z3324⟩,⟨⟨Z647,Z4130,Z647,Z647⟩,Z1403,Z2329,Z3619⟩⟩,⟨⟨⟨Z147,Z3912,Z147,Z147⟩,(R u82 Z901 82),(R (R Z1654 u95 95) u128 128),(R u55 Z2701 55)⟩,⟨⟨(R u103 Z346 103),Z3985,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u18 Z1088 18),(R u40 (R u34 Z1917 34) 40),Z3013⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,Z1256,(R u123 Z2212 123),Z3439⟩,⟨⟨Z669,Z4147,Z669,Z669⟩,Z1439,Z2361,Z3716⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3931,(R u1 Z207 1),(R u1 Z207 1)⟩,Z948,(R u98 Z1730 98),(R Z2802 u117 117)⟩,⟨⟨(R u1 Z414 1),Z4011,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1135,(R u40 Z2026 40),Z3087⟩,⟨⟨Z588,Z4082,Z588,Z588⟩,(R u18 Z1302 18),Z2254,Z3496⟩,⟨⟨Z717,Z4164,Z717,Z717⟩,(R Z1494 u95 95),Z2380,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,Z780,Z1520,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z282,(R Z3956 u117 117),Z282,Z282⟩,Z995,Z1796,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4033,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1200,Z2115,Z3222⟩,⟨⟨Z625,Z4118,Z625,Z625⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3587⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,Z796,Z1545,Z2647⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,Z1051,Z1852,Z2978⟩,⟨⟨Z524,Z4050,Z524,Z524⟩,Z1226,(R u98 Z2158 98),Z3333⟩,⟨⟨Z652,Z4135,Z652,Z652⟩,Z1412,Z2333,Z3635⟩⟩,⟨⟨⟨Z176,Z3916,Z176,Z176⟩,(R u82 Z907 82),(R (R Z1658 u80 80) u128 128),(R u55 Z2712 55)⟩,⟨⟨Z382,Z3992,Z382,Z382⟩,(R u82 Z1107 82),(R u98 Z1937 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z550,Z4068,Z550,Z550⟩,Z1268,Z2224,Z3456⟩,⟨⟨Z690,Z4152,Z690,Z690⟩,Z1444,Z2365,Z3724⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3936,(R u65 Z221 65),(R u65 Z221 65)⟩,Z960,(R u98 Z1736 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u1 Z426 1),Z4016,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u55 Z1145 55),Z2064,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z599,Z4090,Z599,Z599⟩,(R u82 Z1316 82),Z2258,Z3510⟩,⟨(R Z721 u80 80),(R Z1498 u125 125),(R u40 Z2450 40),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,Z784,Z1529,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z293,Z3960,Z293,Z293⟩,(R u82 Z1000 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z491,Z4037,Z491,Z491⟩,Z1211,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z630,Z4122,Z630,Z630⟩,(R u123 Z1387 123),Z2311,Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z838 1) 18),Z1617,Z2679⟩,⟨⟨(R u103 Z335 103),Z3977,(R u103 Z335 103),(R u103 Z335 103)⟩,(R Z1072 u117 117),(R u103 Z1880 103),Z2997⟩,⟨⟨Z530,Z4055,Z530,Z530⟩,Z1231,Z2166,Z3385⟩,⟨⟨Z657,Z4139,Z657,Z657⟩,Z1425,Z2343,Z3642⟩⟩,⟨⟨⟨Z187,Z3921,Z187,Z187⟩,(R u82 Z914 82),(R u34 (R u1 Z1669 1) 34),Z2755⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3998,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u82 Z1114 82),(R u98 Z1950 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z557,Z4072,Z557,Z557⟩,Z1282,Z2231,Z3463⟩,⟨⟨Z702,Z4156,Z702,Z702⟩,(R (R Z1469 u31 31) u61 61),Z2370,Z3737⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3940,(R u65 Z231 65),(R u65 Z231 65)⟩,Z965,(R u98 Z1742 98),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨(R u65 Z441 65),Z4020,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1161,Z2080,(R u123 Z3105 123)⟩,⟨⟨Z611,(R Z4094 u117 117),Z611,Z611⟩,(R u82 Z1325 82),Z2265,Z3546⟩,⟨(R (R Z747 u31 31) u47 47),Z1502,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,Z788,Z1534,(R u55 Z2606 55)⟩,⟨⟨Z302,Z3964,Z302,Z302⟩,(R u82 Z1010 82),(R u34 Z1815 34),(R u123 Z2942 123)⟩,⟨⟨(R Z509 u66 66),Z4042,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1215,(R u34 Z2135 34),Z3318⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,Z1398,(R (R Z2325 u111 111) u125 125),Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z864 65) 82),(R (R Z1630 u31 31) u64 64),Z2692⟩,⟨⟨(R u103 Z342 103),Z3981,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u18 Z1081 18),(R u34 Z1910 34),Z3004⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,Z1242,(R (R Z2195 u47 47) u59 59),Z3427⟩,⟨⟨Z663,(R Z4143 u117 117),Z663,Z663⟩,Z1433,Z2356,Z3668⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3925,(R u1 Z195 1),(R u1 Z195 1)⟩,Z926,(R u98 (R u65 Z1695 65) 98),Z2793⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4007 u117 117),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u82 Z1121 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z563,Z4076,Z563,Z563⟩,Z1288,Z2247,Z3489⟩,⟨⟨Z706,(R Z4160 u117 117),Z706,Z706⟩,Z1478,Z2376,Z3756⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3945,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z971 18),(R u103 Z1777 103),(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨(R u65 Z449 65),Z4025,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1179 u95 95) u119 119),Z2091,(R Z3123 u128 128)⟩,⟨⟨Z615,Z4098,Z615,Z615⟩,(R u82 Z1332 82),Z2269,Z3572⟩,⟨(R (R Z771 u80 80) u95 95),Z1507,Z2499,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z776 u95 95) u111 111),Z1513,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z275,Z3952,Z275,Z275⟩,(R u18 Z983 18),(R u103 Z1789 103),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z460,Z4030,Z460,Z460⟩,Z1196,Z2109,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z620,Z4115,Z620,Z620⟩,Z1349,Z2285,Z3581⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,Z793,Z1540,Z2630⟩,⟨⟨Z328,Z3970,Z328,Z328⟩,Z1038,(R u98 Z1840 98),Z2969⟩,⟨⟨Z518,Z4047,Z518,Z518⟩,Z1223,(R u98 Z2152 98),Z3325⟩,⟨⟨Z648,Z4131,Z648,Z648⟩,Z1404,Z2330,Z3620⟩⟩,⟨⟨⟨Z159,(R Z3913 u117 117),Z159,Z159⟩,(R u82 Z902 82),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u55 Z2703 55)⟩,⟨⟨Z347,Z3986,Z347,Z347⟩,(R u18 Z1089 18),(R u40 (R u34 Z1918 34) 40),Z3015⟩,⟨⟨Z545,Z4064,Z545,Z545⟩,Z1260,(R u123 Z2216 123),Z3445⟩,⟨⟨Z670,Z4148,Z670,Z670⟩,Z1440,Z2362,Z3718⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3933,(R u1 Z211 1),(R u1 Z211 1)⟩,Z949,(R u98 Z1731 98),(R Z2804 u117 117)⟩,⟨⟨(R u1 Z417 1),Z4012,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 Z1136 55),(R u40 Z2029 40),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z590,Z4084,Z590,Z590⟩,(R u18 Z1303 18),Z2255,Z3498⟩,⟨⟨(R Z718 u80 80),Z4165,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1495 u95 95) u125 125),Z2381,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,Z781,Z1525,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z287,Z3957,Z287,Z287⟩,(R u82 Z997 82),Z1799,Z2912⟩,⟨⟨Z486,Z4034,Z486,Z486⟩,Z1202,Z2116,Z3223⟩,⟨⟨Z626,(R Z4119 u117 117),Z626,Z626⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3897,(R u65 Z115 65),(R u65 Z115 65)⟩,Z797,Z1546,Z2656⟩,⟨⟨Z332,Z3974,Z332,Z332⟩,Z1052,Z1860,Z2990⟩,⟨⟨Z525,Z4051,Z525,Z525⟩,Z1227,(R u98 Z2160 98),Z3337⟩,⟨⟨Z653,(R Z4136 u117 117),Z653,Z653⟩,Z1413,Z2339,Z3637⟩⟩,⟨⟨⟨Z184,Z3917,Z184,Z184⟩,(R u82 Z909 82),(R u34 (R u1 Z1663 1) 34),(R u55 Z2713 55)⟩,⟨⟨Z385,Z3995,Z385,Z385⟩,(R u82 Z1108 82),(R u98 Z1938 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z551,Z4069,Z551,Z551⟩,Z1271,Z2228,Z3458⟩,⟨⟨Z694,(R Z4153 u117 117),Z694,Z694⟩,Z1445,Z2367,Z3730⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3937,(R u65 Z225 65),(R u65 Z225 65)⟩,Z961,(R u98 Z1737 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z434 65),Z4017,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u55 Z1148 55),Z2067,(R u123 Z3099 123)⟩,⟨⟨Z600,Z4091,Z600,Z600⟩,(R u82 Z1319 82),Z2259,Z3521⟩,⟨Z722,(R (R Z1499 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,Z785,Z1530,Z2594⟩,⟨⟨(R Z296 u66 66),Z3961,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1007 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z492,Z4039,Z492,Z492⟩,Z1212,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z631,Z4123,Z631,Z631⟩,(R Z1388 u95 95),Z2320,Z3596⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3902,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z840 1) 18),(R Z1627 u31 31),Z2680⟩,⟨⟨(R u103 Z336 103),Z3978,(R u103 Z336 103),(R u103 Z336 103)⟩,(R Z1074 u117 117),(R u103 Z1893 103),Z2998⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,Z1235,Z2170,Z3412⟩,⟨⟨Z658,Z4140,Z658,Z658⟩,Z1426,Z2344,Z3644⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3922,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u98 (R u65 Z1689 65) 98),Z2762⟩,⟨⟨(R Z402 u104 104),Z4000,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1115 82),(R u103 Z1997 103),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z560,Z4073,Z560,Z560⟩,Z1283,Z2233,Z3465⟩,⟨⟨Z703,Z4157,Z703,Z703⟩,(R (R Z1470 u31 31) u61 61),Z2371,Z3739⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3942,(R u65 Z232 65),(R u65 Z232 65)⟩,Z966,(R u98 (R Z1745 u66 66) 98),Z2859⟩,⟨⟨(R u65 Z443 65),Z4021,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1167,Z2086,(R u123 Z3106 123)⟩,⟨⟨(R Z612 u80 80),Z4095,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u82 Z1328 82),Z2266,Z3553⟩,⟨(R (R Z748 u31 31) u47 47),Z1503,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,Z789,Z1535,(R u55 Z2607 55)⟩,⟨⟨Z305,Z3965,Z305,Z305⟩,(R u82 Z1011 82),(R u98 Z1827 98),(R Z2963 u125 125)⟩,⟨⟨(R Z510 u66 66),Z4043,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1216,(R u34 Z2137 34),Z3319⟩,⟨⟨Z643,Z4127,Z643,Z643⟩,Z1399,(R (R Z2326 u111 111) u125 125),Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z866 65) 82),(R (R Z1631 u31 31) u64 64),Z2693⟩,⟨⟨Z343,Z3982,Z343,Z343⟩,(R u18 Z1082 18),(R u34 Z1911 34),Z3007⟩,⟨⟨Z541,(R Z4060 u117 117),Z541,Z541⟩,Z1247,(R (R Z2196 u47 47) u59 59),Z3432⟩,⟨⟨Z664,(R Z4144 u117 117),Z664,Z664⟩,Z1436,Z2357,Z3670⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3927,(R u1 Z200 1),(R u1 Z200 1)⟩,Z935,(R u34 Z1714 34),Z2794⟩,⟨⟨Z406,(R Z4008 u117 117),Z406,Z406⟩,Z1126,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z564,Z4077,Z564,Z564⟩,(R u18 Z1296 18),Z2250,Z3491⟩,⟨⟨Z714,(R Z4161 u117 117),Z714,Z714⟩,Z1479,Z2377,Z3758⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3946,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z972 18),(R u103 Z1778 103),(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨(R u65 Z450 65),Z4026,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1180 u95 95) u119 119),Z2094,Z3177⟩,⟨⟨(R Z616 u80 80),Z4099,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u82 Z1334 82),Z2270,Z3574⟩,⟨(R (R Z772 u80 80) u111 111),Z1508,Z2511,Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
