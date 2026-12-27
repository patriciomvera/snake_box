import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1400875) (lf 136904298930329) (lf 10201382936)) (node (lf 113811198697611) (lf 7852236853) (lf 6913024039) (lf 15033172022)) (node (lf 1269787) (lf 9298023808194401697964) (lf 942135) (lf 128657491050586)) (node (lf 53328528793617) (lf 1695823) (lf 3359055) (lf 53328528793617))) (node (node (lf 10134610055) (lf 12685025453) (lf 68725987057755) (lf 136349911810076)) (node (lf 5570453523) (lf 16711590041) (lf 15906726091) (lf 128655343566906)) (node (lf 102815008776331) (lf 1679561) (lf 1711436585126035516) (lf 16242221170)) (node (lf 88521357598865) (lf 133605092925651) (lf 3514795) (lf 88521357598865))) (node (node (lf 13624254603) (lf 792729753094504590) (lf 123709890928797) (lf 138549069316126)) (node (lf 954862087250813074) (lf 102816351084699) (lf 1974507) (lf 14362894422)) (node (lf 121508719730843) (lf 860233) (lf 3375389) (lf 121508719730843)) (node (lf 8265006124671490523280) (lf 16443449557) (lf 3416479) (lf 8265006124671490523280))) (node (node (lf 1171471) (lf 106114751766673) (lf 123709823844512) (lf 16241680498)) (node (lf 118208171532423) (lf 106115557187765) (lf 134156727763122) (lf 123159127523406)) (node (lf 88521357582479) (lf 120410282221707) (lf 3359031) (lf 88521357582479)) (node (lf 1482925) (lf 53332287234073) (lf 9664512016) (lf 1482925)))) (node (node (node (lf 1597575) (lf 58827026554891) (lf 1558296054712647754) (lf 10940022812)) (node (lf 7600842263877932630150) (lf 16443154611) (lf 108807751456828358694338600) (lf 15704342582)) (node (lf 50031738724379) (lf 175926223011872) (lf 2039929) (lf 15033213024)) (node (lf 53328528777241) (lf 6510207053) (lf 3162451) (lf 53328528777241))) (node (node (lf 13356032135) (lf 15906349229) (lf 68725718605853) (lf 102265185058846)) (node (lf 12013723795) (lf 16711491737) (lf 15772442795) (lf 113262583201856)) (node (lf 120409073868939) (lf 1876181) (lf 139104597409980) (lf 16107044966)) (node (lf 123705863954577) (lf 133605092909203) (lf 3391851) (lf 123705863954577))) (node (node (lf 11476885643) (lf 35737416622097) (lf 139103053717661) (lf 12885426211)) (node (lf 17044108140563) (lf 846779546229620890) (lf 1925295) (lf 15033983072)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 3408159) (lf 6936696433977169445004)) (node (lf 1368227) (lf 1761367) (lf 85771570872336) (lf 1368227))) (node (node (lf 25840603750411) (lf 132504104607913) (lf 1859683) (lf 105564793733166)) (node (lf 963857191810515078) (lf 139100906021045) (lf 139104933028083) (lf 128656685744206)) (node (lf 87971601793166) (lf 8043708269824413548682) (lf 3522875) (lf 87971601793166)) (node (lf 56628540203047) (lf 119311441764505) (lf 138548129792016) (lf 56628540203047)))) (node (node (node (lf 1335443) (lf 129205167022219) (lf 121510733439179) (lf 13087506460)) (node (lf 720655664502898824) (lf 12685058197) (lf 1080992018976014504) (lf 16912449590)) (node (lf 87421711769747) (lf 680003) (lf 16712114409) (lf 131956428636256)) (node (lf 35736342700049) (lf 6510206993) (lf 3473755) (lf 35736342700049))) (node (node (lf 92919001391241) (lf 26941189349391) (lf 123709890978005) (lf 117658348077086)) (node (lf 14161436819) (lf 1531963) (lf 110016382146554406048989228) (lf 15369502784)) (node (lf 85837127663781805736280076) (lf 118211393167559) (lf 3293443) (lf 138554169589866)) (node (lf 106113677893777) (lf 5973385299) (lf 3408241) (lf 106113677893777))) (node (node (lf 9887797121270329483274) (lf 62126769446957) (lf 9298167940976811344028) (lf 14631067738)) (node (lf 47832447000599) (lf 35738222026781) (lf 1657386792527921200) (lf 15704342595)) (node (lf 8117414157133615890572) (lf 1663051) (lf 3178789) (lf 8117414157133615890572)) (node (lf 434217) (lf 118211661586583) (lf 9664118800) (lf 434217))) (node (node (lf 113809185431691) (lf 1466419) (lf 958565) (lf 131953073193006)) (node (lf 10805780631) (lf 106115557138589) (lf 139104664576181) (lf 123159664394326)) (node (lf 18144022470681) (lf 630859) (lf 3473729) (lf 18144022470681)) (node (lf 92370185240710) (lf 136903762043081) (lf 10200989720) (lf 92370185240710)))) (node (node (node (lf 2617434119) (lf 11879686315) (lf 120960977617050) (lf 15369207836)) (node (lf 792721505079361672) (lf 3691307031) (lf 1630362445917470762) (lf 119859250413626)) (node (lf 102814874558603) (lf 1859779) (lf 2072701) (lf 1876070)) (node (lf 88521357631641) (lf 7584096273) (lf 3375457) (lf 88521357631641))) (node (node (lf 1812062219) (lf 1360112928808026126) (lf 121510733455517) (lf 10604036126)) (node (lf 46731190542357) (lf 1414163272302936090) (lf 139104396091597) (lf 136352327729216)) (node (lf 103914386186389) (lf 927851487757353094) (lf 3514795) (lf 103914386186389)) (node (lf 123705863905425) (lf 14564368595) (lf 3309941) (lf 123705863905425))) (node (node (lf 112710479093899) (lf 106114751783085) (lf 1843297) (lf 1335398)) (node (lf 87421443301511) (lf 35738221977629) (lf 134706483585203) (lf 16644595832)) (node (lf 1288047087694594062) (lf 99739700883462732043010058) (lf 3457327) (lf 1288047087694594062)) (node (lf 1417379) (lf 118761685827734) (lf 113259361976336) (lf 1417379))) (node (node (lf 96217938927759) (lf 133603213598867) (lf 2007269) (lf 1597494)) (node (lf 10268876937) (lf 139101174472861) (lf 991319) (lf 136353804124246)) (node (lf 18144022437905) (lf 15906480331) (lf 3178821) (lf 18144022437905)) (node (lf 11879653513) (lf 123709622493337) (lf 117657945423896) (lf 11879653513))))) (node (node (node (node (lf 1138823) (lf 58827026571307) (lf 136903761928345) (lf 128653061865496)) (node (lf 96217938911367) (lf 1482931) (lf 6912794663) (lf 827446)) (node (lf 32437673631771) (lf 9298023808193998979228) (lf 843863) (lf 131956025983066)) (node (lf 53330676293663) (lf 1504245711217672206) (lf 3457359) (lf 53330676293663))) (node (node (lf 13355835527) (lf 11879686285) (lf 53332555816989) (lf 138548935098396)) (node (lf 10403094675) (lf 12953395353) (lf 15906726059) (lf 131953878499386)) (node (lf 120407194820747) (lf 1745097) (lf 139104664395965) (lf 16644874360)) (node (lf 106113677910169) (lf 133605361361107) (lf 3539297) (lf 106113677910169))) (node (node (lf 10403045515) (lf 1450033) (lf 139103322218701) (lf 442403)) (node (lf 954862087519248530) (lf 103366643826858) (lf 1974479) (lf 14630469699)) (node (lf 103914654638229) (lf 14564270279) (lf 3490077) (lf 103914654638229)) (node (lf 319523) (lf 14564368533) (lf 3539325) (lf 319523))) (node (node (lf 25840603766799) (lf 132504104607917) (lf 15101296800) (lf 16644333688)) (node (lf 711652314142883974) (lf 106115557187757) (lf 133605831098546) (lf 13825253454)) (node (lf 87421577519247) (lf 120410416439435) (lf 3359035) (lf 87421577519247)) (node (lf 1876149) (lf 66526963769369) (lf 128652524994576) (lf 1876149)))) (node (node (node (lf 1204363) (lf 58827831861259) (lf 1558296054712647706) (lf 10469425180)) (node (lf 79724190736521) (lf 1548469) (lf 136905372803273) (lf 16107044918)) (node (lf 50029859659795) (lf 1441187618913386528) (lf 8121131113) (lf 15369764960)) (node (lf 35736342732817) (lf 6510207049) (lf 3342675) (lf 35736342732817))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 68725987057749) (lf 105563719991326)) (node (lf 14161207443) (lf 105565197238424) (lf 15772246187) (lf 117660629778496)) (node (lf 8043492070650799079562) (lf 1026937276964864194) (lf 139104597278908) (lf 16241279078)) (node (lf 123708011454623) (lf 133605361344659) (lf 3457387) (lf 123708011454623))) (node (node (lf 13624369291) (lf 62126769446959) (lf 139103053652125) (lf 12886237248)) (node (lf 17044108140551) (lf 102816283967642) (lf 1695919) (lf 1876163)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 3473695) (lf 8117288054694580748428)) (node (lf 1400995) (lf 5973401683) (lf 86871082516496) (lf 1400995))) (node (node (lf 25840603750407) (lf 132503030800529) (lf 1053967672365564066) (lf 113261375242286)) (node (lf 88520954929301) (lf 103916399599773) (lf 136905641320661) (lf 131955220676686)) (node (lf 87971601760398) (lf 8634004080183119200394) (lf 3350935) (lf 87971601760398)) (node (lf 56628003266567) (lf 123709622509769) (lf 85772107743256) (lf 56628003266567)))) (node (node (node (lf 1597587) (lf 6862972516324592599178) (lf 121510733439131) (lf 113260167282716)) (node (lf 792713258540826760) (lf 16443220149) (lf 1925227) (lf 105565599039546)) (node (lf 87421711769739) (lf 1630403) (lf 16712114393) (lf 136354475212896)) (node (lf 53328528744465) (lf 7583948817) (lf 3490139) (lf 53328528744465))) (node (node (lf 110511187435657) (lf 1360113478899417126) (lf 123709890977997) (lf 119857371365406)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 139104127639757) (lf 12885737536)) (node (lf 103914654638235) (lf 118210990497927) (lf 3326211) (lf 138554572243056)) (node (lf 123705863938193) (lf 7852433491) (lf 3457393) (lf 123705863938193))) (node (node (lf 86321394720907) (lf 35737416572945) (lf 9298167940976811278492) (lf 15033172003)) (node (lf 47832447049751) (lf 68723839311931) (lf 132506990739632) (lf 15705071722)) (node (lf 1302559) (lf 58829979623499) (lf 3309861) (lf 1302559)) (node (lf 434221) (lf 118761685926086) (lf 102264245534736) (lf 434221))) (node (node (lf 87420906365063) (lf 92487031301390908245950482) (lf 1876195) (lf 12482723894)) (node (lf 10268893321) (lf 139101174472885) (lf 139104933028021) (lf 14362132566)) (node (lf 18144022470673) (lf 893005) (lf 3506497) (lf 18144022470673)) (node (lf 7046766631) (lf 119311441666201) (lf 105563317338136) (lf 7046766631)))) (node (node (node (lf 9597689991) (lf 12684992683) (lf 120960977551514) (lf 10469818396)) (node (lf 1543675923) (lf 1396146124410372118) (lf 1630362445917274154) (lf 123157785346106)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 15705350250)) (node (lf 88521357631633) (lf 12396644405983100600336) (lf 3408225) (lf 88521357631633))) (node (node (lf 2885902347) (lf 11879702699) (lf 139103053766861) (lf 128653464518686)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 139104396091565) (lf 138551351017536)) (node (lf 121506572230805) (lf 963880284776317062) (lf 3547567) (lf 121506572230805)) (node (lf 123708011454617) (lf 14832804051) (lf 3187075) (lf 123708011454617))) (node (node (lf 95118293082253) (lf 97318524526737) (lf 1585320401323098144) (lf 15704809578)) (node (lf 118208171548823) (lf 68723839311925) (lf 133605898215603) (lf 16913031292)) (node (lf 1288047087694561294) (lf 120410416455883) (lf 3522863) (lf 1288047087694561294)) (node (lf 1482915) (lf 118211594469526) (lf 119856431841296) (lf 1482915))) (node (node (lf 113810124972175) (lf 837768498751226002) (lf 7047274595) (lf 13825065014)) (node (lf 14563877013) (lf 139100905971869) (lf 991287) (lf 123159932829786)) (node (lf 35736342749209) (lf 13758980237) (lf 3293509) (lf 35736342749209)) (node (lf 1384585) (lf 136903762026649) (lf 119856968712216) (lf 1384585))))) (node (node (node (node (lf 1204359) (lf 58827831877675) (lf 9150562459341049888920) (lf 131951596797976)) (node (lf 113810124955783) (lf 12685058227) (lf 62129454243913) (lf 1876022)) (node (lf 50029859676187) (lf 1581121) (lf 843831) (lf 136354072559706)) (node (lf 18143888220177) (lf 13893165199) (lf 3539279) (lf 18143888220177))) (node (node (lf 11208417415) (lf 15906250925) (lf 51133398294557) (lf 10940039198)) (node (lf 12013707411) (lf 16711688361) (lf 130307900334251) (lf 138550948364346)) (node (lf 120409073901723) (lf 1745101) (lf 139104127525053) (lf 16913309820)) (node (lf 123705863954585) (lf 133605361377491) (lf 3309929) (lf 123705863954585))) (node (node (lf 11476787339) (lf 35737416622125) (lf 123709890863261) (lf 1335350)) (node (lf 954862087519273109) (lf 103366643826842) (lf 1974447) (lf 14631329882)) (node (lf 121508719763613) (lf 15638012103) (lf 3522845) (lf 121508719763613)) (node (lf 352291) (lf 16443482325) (lf 3383707) (lf 352291))) (node (node (lf 43432789811215) (lf 132503030833297) (lf 15101264032) (lf 16912769148)) (node (lf 963857191877664914) (lf 106115557187741) (lf 2007157) (lf 15369617486)) (node (lf 720663361889681550) (lf 129206509461643) (lf 3391803) (lf 720663361889681550)) (node (lf 1026919682631073954) (lf 123709622509781) (lf 131951059927056) (lf 1026919682631073954)))) (node (node (node (lf 1335435) (lf 129205167038635) (lf 1558296054712582170) (lf 102265050841116)) (node (lf 97316511015049) (lf 1482901) (lf 136905372803241) (lf 16241279030)) (node (lf 50029859659787) (lf 175926222913568) (lf 8121131097) (lf 15033221216)) (node (lf 53328528777233) (lf 7583948873) (lf 3359067) (lf 53328528777233))) (node (node (lf 84122371432583) (lf 8707709976289488486540) (lf 68725987057741) (lf 13087522846)) (node (lf 12013756563) (lf 136352328220840) (lf 1062978719843958954) (lf 119859653066816)) (node (lf 8043618171440365453450) (lf 1630279) (lf 139104060407996) (lf 16643981414)) (node (lf 88521223381137) (lf 8043744303020015894674) (lf 3309933) (lf 88521223381137))) (node (node (lf 13624500363) (lf 62125695688721) (lf 9298167940976811344076) (lf 1597603)) (node (lf 30238650343447) (lf 1548349) (lf 131957100495022) (lf 835651)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 3490079) (lf 8117414157133615939732)) (node (lf 1466531) (lf 119311441748119) (lf 10939924496) (lf 1466531))) (node (node (lf 43433863667727) (lf 132504104607889) (lf 860261) (lf 123156980039726)) (node (lf 84122774184073) (lf 139100906021037) (lf 136905641320629) (lf 136353267253326)) (node (lf 87421510402190) (lf 8634058123378647646346) (lf 3375425) (lf 87421510402190)) (node (lf 96218610196615) (lf 136904298930391) (lf 86871619387416) (lf 96218610196615)))) (node (node (node (lf 873787397950750854) (lf 8633859947400709554314) (lf 120410684874907) (lf 119857237147676)) (node (lf 792721505079378060) (lf 3691405351) (lf 59930564976683) (lf 13087752250)) (node (lf 102815008792731) (lf 1663171) (lf 16712016089) (lf 138553498501216)) (node (lf 53330676293657) (lf 7584096333) (lf 3539291) (lf 53330676293657))) (node (node (lf 900812294652502150) (lf 1360113478899417102) (lf 139103322218715) (lf 123155906297886)) (node (lf 15944596496403) (lf 1414163272303001642) (lf 139104127639725) (lf 128655746220096)) (node (lf 121506840682651) (lf 118211393151111) (lf 3350935) (lf 138555109113976)) (node (lf 123708011454621) (lf 7852466261) (lf 3482023) (lf 123708011454621))) (node (node (lf 95117487743115) (lf 62126769446953) (lf 9298154428528259072156) (lf 15033720928)) (node (lf 87421443301523) (lf 68723570860085) (lf 1990771) (lf 16107724912)) (node (lf 17044242358287) (lf 58829979639883) (lf 3326245) (lf 17044242358287)) (node (lf 10773348927599370633250) (lf 118761685926038) (lf 105562780467216) (lf 10773348927599370633250))) (node (node (lf 96216999387271) (lf 92487031319405306755432466) (lf 1908965) (lf 12885426230)) (node (lf 14563877015) (lf 106115557073053) (lf 9298276040562678857908) (lf 131955757547606)) (node (lf 35736342749213) (lf 630797) (lf 3522881) (lf 35736342749213)) (node (lf 1384615) (lf 136903762043033) (lf 13087473688) (lf 1384615)))) (node (node (node (lf 10134560903) (lf 11611234445) (lf 120410617757850) (lf 128653330300956)) (node (lf 1812127763) (lf 12953493657) (lf 1630361895557480490) (lf 15369453626)) (node (lf 102815008776339) (lf 1679555) (lf 1711436585663037500) (lf 16107044965)) (node (lf 106113677910173) (lf 1728595) (lf 3473761) (lf 106113677910173))) (node (node (lf 10403029131) (lf 11879702671) (lf 121510733389981) (lf 131951999451166)) (node (lf 99516339658901) (lf 103916399648939) (lf 8855504637150434525356) (lf 13825065027)) (node (lf 103914386186381) (lf 598087) (lf 3383707) (lf 103914386186381)) (node (lf 123708011454609) (lf 16443416787) (lf 3375485) (lf 123708011454609))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 123709890961569) (lf 16107044899)) (node (lf 118207768879239) (lf 68723839311917) (lf 134156727894226) (lf 117661569302606)) (node (lf 88521357615255) (lf 113813212455051) (lf 3162419) (lf 88521357615255)) (node (lf 1417385) (lf 1777753) (lf 123154966773776) (lf 1417385))) (node (node (lf 96217938911371) (lf 1089970077883973778) (lf 7047274535) (lf 14362001462)) (node (lf 14563877001) (lf 139100905906333) (lf 942183) (lf 15369715802)) (node (lf 53328528793625) (lf 15906611405) (lf 3342661) (lf 53328528793625)) (node (lf 1908905) (lf 136904298930377) (lf 123155503644696) (lf 1908905))))) (node (node (node (node (lf 1335431) (lf 58827831894059) (lf 51133398212635) (lf 86871887822876)) (node (lf 6420178585566483398790) (lf 12148170901) (lf 62129454243881) (lf 835638)) (node (lf 50029725442067) (lf 175926223011888) (lf 712759) (lf 138553095848026)) (node (lf 35736342732825) (lf 113813011087502) (lf 3342673) (lf 35736342732825))) (node (node (lf 13355901063) (lf 12684992653) (lf 51133398229021) (lf 10603642910)) (node (lf 10403111059) (lf 16711688345) (lf 15772442827) (lf 13087801408)) (node (lf 120409073868947) (lf 1876173) (lf 139104597410012) (lf 15704342630)) (node (lf 106113677910161) (lf 120410953375891) (lf 3359083) (lf 106113677910161))) (node (node (lf 13624270987) (lf 35737416622121) (lf 139103322218653) (lf 12483584058)) (node (lf 1237015) (lf 103366643761306) (lf 1925327) (lf 15033172035)) (node (lf 121506572181645) (lf 13490512009) (lf 3359007) (lf 121506572181645)) (node (lf 417827) (lf 14832803989) (lf 83572547584016) (lf 417827))) (node (node (lf 43433863553039) (lf 106114751733905) (lf 123709823844512) (lf 11677384750)) (node (lf 963853893275631750) (lf 139101174472891) (lf 112434528969722038816768052) (lf 13825261646)) (node (lf 87971601793174) (lf 129207314768011) (lf 3506491) (lf 87971601793174)) (node (lf 56628003282983) (lf 136903762043093) (lf 136349106503696) (lf 56628003282983)))) (node (node (node (lf 1597579) (lf 102816082649227) (lf 1558295504352788506) (lf 105563585773596)) (node (lf 6493974569610265067656) (lf 2007221) (lf 136904835670185) (lf 16643981366)) (node (lf 50031738740763) (lf 106115489988768) (lf 136905641238745) (lf 128657893703776)) (node (lf 53330676293661) (lf 7584096335) (lf 3391835) (lf 53330676293661))) (node (node (lf 110511187370119) (lf 1433647) (lf 68725987057693) (lf 113260301500446)) (node (lf 14161240211) (lf 136351522816152) (lf 68727060930667) (lf 123158187999296)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 3162371) (lf 16912449638)) (node (lf 123705863938201) (lf 8929206032956583854226) (lf 3375473) (lf 123705863938201))) (node (node (lf 7453250302387237781643) (lf 35737416605713) (lf 8265136760400524181660) (lf 13825761358)) (node (lf 47830836387863) (lf 35738222026805) (lf 1974385) (lf 1597542)) (node (lf 8117414157133615939724) (lf 1044953874296258696) (lf 3522847) (lf 8117414157133615939724)) (node (lf 1859747) (lf 119311441649815) (lf 95667175669776) (lf 1859747))) (node (node (lf 87420906365067) (lf 8855301943827497320616) (lf 893029) (lf 11677777966)) (node (lf 10268893333) (lf 139100906021021) (lf 139104664576213) (lf 138552290541646)) (node (lf 1318945) (lf 1679437) (lf 3408193) (lf 1318945)) (node (lf 95668787273890) (lf 123709622509721) (lf 10939990040) (lf 95668787273890)))) (node (node (node (lf 1543626759) (lf 4094042157) (lf 120960977617098) (lf 123155772080156)) (node (lf 792721505079378056) (lf 3691405335) (lf 1630362445917470794) (lf 113262180548666)) (node (lf 102814874558611) (lf 1728707) (lf 136905574121688) (lf 835685)) (node (lf 53330676293649) (lf 7584096329) (lf 3318163) (lf 53330676293649))) (node (node (lf 1006739467) (lf 1360113478899384334) (lf 123709890977949) (lf 15369224222)) (node (lf 29139004497941) (lf 1414163272303001626) (lf 130307900154029) (lf 131954281152576)) (node (lf 86322065875085) (lf 963883583378350274) (lf 3482023) (lf 86322065875085)) (node (lf 106113677861009) (lf 7852433429) (lf 3506545) (lf 106113677861009))) (node (node (lf 112709673787531) (lf 62126769446929) (lf 9298167940976408625308) (lf 835619)) (node (lf 118207768879251) (lf 68723570860061) (lf 134706483716307) (lf 16241942642)) (node (lf 1288047087694594070) (lf 58829979607051) (lf 3359023) (lf 1288047087694594070)) (node (lf 1384611) (lf 972895731106496662) (lf 13087408144) (lf 1384611))) (node (node (lf 113809185431687) (lf 133603213615283) (lf 1941733) (lf 548918)) (node (lf 119307817394325) (lf 139101174472877) (lf 991335) (lf 133055269191766)) (node (lf 53328528793629) (lf 14832738507) (lf 3547567) (lf 53328528793629)) (node (lf 1450153) (lf 136904298930389) (lf 113259898847256) (lf 1450153)))) (node (node (node (lf 13355786375) (lf 15906218155) (lf 1810525) (lf 131951865233436)) (node (lf 5570224147) (lf 16711688373) (lf 15906726115) (lf 12483084346)) (node (lf 120407194820755) (lf 1745091) (lf 1711436585662906428) (lf 16108003440)) (node (lf 123705863954589) (lf 102158438002440724053245970) (lf 3490145) (lf 123705863954589))) (node (node (lf 11476770955) (lf 11745452199) (lf 139103322218709) (lf 136350046027806)) (node (lf 117108525703317) (lf 103916399648923) (lf 9298226494919463764140) (lf 13826023502)) (node (lf 121506572230797) (lf 729161) (lf 3326221) (lf 121506572230797)) (node (lf 8265006124671624773784) (lf 14832836821) (lf 3391869) (lf 8265006124671624773784))) (node (node (lf 112711552966797) (lf 97318524493969) (lf 15101296856) (lf 16107462768)) (node (lf 118208171532435) (lf 68723839311901) (lf 134156727894194) (lf 119860592590926)) (node (lf 88521357615247) (lf 129207314784459) (lf 3309875) (lf 88521357615247)) (node (lf 1876137) (lf 53332287332377) (lf 15369109520) (lf 1876137))) (node (node (lf 113810124955787) (lf 7852171315) (lf 6913024071) (lf 14630469686)) (node (lf 7969714099905612644488) (lf 7084401006900703232156) (lf 942167) (lf 14630568026)) (node (lf 35736342749201) (lf 14832738445) (lf 3162443) (lf 35736342749201)) (node (lf 15637749897) (lf 123709622395033) (lf 15369175064) (lf 15637749897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19b239bc3a507a5 0x19a2336c5dd049a 0x1752334c24d04ae 0x173e33485cf0496) (w 0x15b42a3c5c50a8d 0x1ce62e2856c8cd3 0x15d239dc10f02ad 0x1cf618685758a76)) (q (w 0x153418685390ae5 0x1d061f9832a8e7f 0x16623a1c5c50aad 0x17142b147458a8e) (w 0x1ca41cc85e08ac7 0x155e39c85568e8f 0x153a2d7c5c50b5d 0x804163454f8a76))) (q (q (w 0x1d2e125830c8e93 0x1d362ac85b50a95 0x1bca3a7c0dd07b1 0x1be227cc4f709f2) (w 0x13e627c872d0a06 0x1a1a37cc10f02b1 0x1cb23a8c4f709f6 0x1cb63a8868f0a0a)) (q (w 0x17723a8c2070469 0x523a9c18302fe 0x15723aac1cd04f2 0x75413985510b76) (w 0xc1e169830684e7 0x15760be80cd02b5 0x14a23abc28304f5 0x15b23acc21b043e)))) (q (q (q (w 0xc2415a875b8ac6 0x5aa3aec18305a6 0x19a40ad475f8356 0xa740f247618616) (w 0x1d961ff84648ec7 0x1d9e2df85c10b35 0x5aa3b4c40108c9 0x36c0b3476b81b6)) (q (w 0x167e2d0859e8edb 0x16d42c1476f8ae6 0x16fc2e0856e8b07 0x1dce2e2858c8ee3) (w 0x14e42b347758b32 0x15962e085648eef 0x1ddc2c947798a92 0x1b1432880148eef))) (q (q (w 0x1b163b985bc8ca3 0x1b6e33286db0029 0x192e353864b0029 0x195632a86c90029) (w 0x191e34a86470029 0xcaa34ac1110226 0xc3a364c443087e 0x1dee17b852d044a)) (q (w 0x1d023b1c2a30ec5 0x14dc2ac43e987d2 0x1d062b882370ab3 0x1df618a8317082d) (w 0xada2b0c5c50ac1 0x11e4293477f84e2 0x13ec33d478188ee 0x141c31847838dda))))) (q (q (q (q (w 0x19e432280148f0b 0x156e29d855a8f0f 0x16fa3c4c259061d 0x14e42a645bf8b82) (w 0x153603f81688a73 0x19943b1478b8242 0x1e3617182e70e4a 0x191433d878b0029)) (q (w 0x73416146458cf2 0x11e4294478f8396 0x1e3c3b1879188ee 0x1c9433281e48ec7) (w 0x199614e82a30ec6 0x1c961f7840109f1 0x14d60ea85350aa9 0x59a2aac07d02d1))) (q (q (w 0x1e3e08e876381aa 0x192a3c9c76f0615 0x474328479580fe 0x1aa23cbc1250242) (w 0xc5c1ed47958f2a 0x13ec35c47998626 0x13ec389479b8cea 0x13a426f479d8d02)) (q (w 0x1e863a0830a8f3f 0x16023d1c11f02cd 0x17042c745818b8a 0x1e9e27485168f4b) (w 0x152a3d4c6c908c5 0x98c18747ab8b06 0xcea3d7c2f70f5b 0xd8c20b433b8626)))) (q (q (q (w 0xb4c16886228f63 0x1cfe39f815a8f67 0x28c1e3813b0185 0x1afc32780148147) (w 0xa1e14380c28c9f 0x1afe239847909b9 0x1ed611b874d02b5 0x1bde28184fd0ded)) (q (w 0x1bea29bc5370b65 0x16ce30b87150852 0xae22e2c5c50b4d 0xaba3dbc2d7040e) (w 0xc323dcc1dd03c2 0x16bc2d347bb8e82 0x59a24cc49909a2 0xab22d3c0db0332))) (q (q (w 0x7ba2d7c1dd03c2 0x1dc418441ef83ea 0xd3e0fe834e8f7b 0x1544297c5bb0a5d) (w 0x8242a8c1d50002 0x81c11c47bf8406 0x8d42ab830a8f83 0x1d6e3ad82b88f87)) (q (w 0x15a23e2c1250831 0x158c2de453b8a76 0x1f1e042816a8ad3 0x1baa3e4c3990bb1) (w 0x1140b447cb8732 0x1f2437547cd8092 0x2ac0b347c98dc2 0x1f4620982c68f9f)))))) (q (q (q (q (q (w 0x16a23e9c5b50b55 0xc5c20e45a98b82 0x16ec2c447d5862a 0x16ec2bf45898af2) (w 0xd6618d83590af2 0x2622bfc1ab02cd 0xb9c29545bb8696 0x19c412485e48faf)) (q (w 0x1f66117824b0ce3 0x1482338c5cf0ce1 0xcc41ec47db895e 0x10723efc3eb0fbb) (w 0x10cc19547e1874a 0x1f9616b860e8fc7 0x1f9e012802907b5 0x1e523f4c3bf0655))) (q (q (w 0x17523cac6a9010a 0xfac19547eb8726 0x88417f47ed87ca 0x1fbe19a83da85ff) (w 0xcaa3f8c3fd0655 0x10c43f147f38776 0x1fd60fb82aa8863 0x12423fbc2830555)) (q (w 0x523fcc51703fa 0x11922f7c5f50bde 0xa2c18747fb87da 0x14f42de85208ffb) (w 0x99c01a80908a7b 0x15e23ffc06f012a 0x14be18d80010a5e 0x13d22bcc4c908d5)))) (q (q (q (w 0x52400c5230526 0x1bc0b441d783ae 0xc9420284649007 0x29c3af48058642) (w 0xb8c163475f82d2 0x1764124866a900f 0x5a2335c6710986 0x11aa404c06f0352)) (q (w 0x1e4c22d446b88e6 0x114419284528f27 0x114e1d283d488a3 0x13723a7c3e90e9d) (w 0xe8c20c880b878a 0x203e0d2878e901b 0x123e24783f10a2d 0x24a0fec1fd0a2d))) (q (q (w 0xddc20c481186fe 0x17042a44813883a 0x20563bc81588b83 0xae240bc1bd08c5) (w 0xfb41ea48198ef2 0x105c025836a9037 0xb7c184481d8832 0x12fe1be84be903f)) (q (w 0x14f6204853d0b19 0xd2410c4af092d 0x208e0fd801f068e 0x1cec2c7c5c10b1d) (w 0xcaa2e0c10f081a 0x1fc21fcc3ff07f2 0x41420643f787ee 0x16d42c847f186aa))))) (q (q (q (q (w 0x40c0ab45ab8b56 0x171c0b985ea8b6b 0x25400d8034904b 0x108420648278132) (w 0x102c3ba845a9053 0x20b60d0816a9057 0x116a417c5050ccd 0x15f418d48318b36)) (q (w 0x20ce03f816c8afb 0x119241ac7670a35 0x1d140ab48378372 0x20e62ba881e8e8b) (w 0x9c1ea483b8b46 0xb5c15b483d87a6 0x21060b78462907f 0x210e41e833907a5))) (q (q (w 0x117a422c3ed0ff1 0x13a4293484787da 0xd7c21984169093 0x2136087840c9097) (w 0x13d22bdc57b0635 0x213e26e84e30512 0x210a428c1ab08c9 0x162418d485387da)) (q (w 0x16262d085928637 0x16322c9c1290839 0x1ce6184858d8e72 0x116a42ac3e51085) (w 0x10fc293483b9076 0x118c1df846490af 0x45417282c490b3 0x19be417866e90b7)))) (q (q (q (w 0xa1a417c06502b1 0x73c23540a5814a 0xeb618b83ac850f 0x9f219bc313066d) (w 0xc5c1d7427d839a 0x84e0e58212875f 0xda210ac1cb0429 0x7240f84369862a)) (q (w 0xce6189833883e3 0x13d213dc1cd04f5 0xc541b6446b88f2 0x12f623b84bc86db) (w 0x12421b5c31506d5 0x7343ab449188ea 0x19c6182867089eb 0x15e20f7c1c903dd))) (q (q (w 0xf144004579839e 0x122623684888eaf 0x9d2273c47109cd 0x11bc2584275838e) (w 0xe7e188839e8963 0x1992335c3050cd5 0x71c13946658f1a 0x9ce0e287be838f)) (q (w 0x2298c5310001 0x154c0ea40018a66 0x14ce2d0854283ab 0x14c22a1c5770a89) (w 0x165c2bd45318b2e 0x14fe2b5853e8a8b 0x52000c56b0001 0x76c00a41c98392))))))) (q (q (q (q (q (q (w 0x73e0e7801483b7 0x520e5c1cb0029 0x76400a41cd839a 0x154e312801483b3) (w 0x522b5c6590029 0x197c00a45778cc2 0x165e30480148af7 0x522d0c6630029)) (q (w 0x173400a46098cb6 0x1e00381e4802b 0x792006c00d03c9 0x19340f240118022) (w 0xa1e18c828683cb 0x1d5a2bcc4730af1 0xc640e745cd88f2 0x79636581e4839f))) (q (q (w 0x15aa2a9c62d0aa5 0x1b5c2bb456b8d9e 0x15ee36a857a8aef 0x16822cbc6110b2d) (w 0x1b4c30445a18db2 0x562eb80148c13 0x20fa308c37708bd 0x1c0e646258212)) (q (w 0x1444269464d801a 0x196602482148a23 0xb2c162821b0429 0x197e00580af0cb7) (w 0x562159c2b30935 0xeec40546618b1e 0x137c1de84e28cc7 0xe0c3d58158877b)))) (q (q (q (w 0x1b4e08081688d97 0x12f2207c58f081d 0x215c36bc52b0452 0x1e3616e85348eaf) (w 0x42429086c50819 0xc3a3dfc2d70852 0x10a43f8480185ea 0x20fe05583ac9017)) (q (w 0x138a42bc0b10759 0x6cc231446988d2 0x11410a485d888a 0x205640a82b890bf) (w 0x9c4430c39d09c1 0x2196002812c90c7 0x11a6138839d08d1 0x102a433c433108d))) (q (q (w 0x1dc428f48698d8a 0x21b62c7840a90d7 0x424434c8690a3d 0x21c63b9840a90df) (w 0x14aa439c5830705 0x31c1ec487585de 0x12c42a285ac90ef 0x16b6039816a8963)) (q (w 0x147243cc1a50ed5 0xb8c187451d8b7e 0x1b5c293487b84c6 0x21f61ce83d48daf) (w 0x21fe08284290815 0xe7a440c02307b5 0xd54204431b8636 0x221606d83d49107))))) (q (q (q (q (w 0x221e224844b0655 0x146a444c1950611 0xbe4187488b895e 0x223e136830e911b) (w 0x1372448c0db07b1 0x137a449c4ef0742 0xdec048489589e2 0x1d9e3b3845a912f)) (q (w 0x1dbc22d48998a3e 0x106a44dc3090edf 0x85244ec12906ce 0x55a44fc2cb05da) (w 0xb1a450c0c70a9e 0xa1413e48a385ce 0x14b213ec2cb058e 0x1d54165452d857e))) (q (q (w 0x229e08c82c6914b 0x197a454c1b508c5 0x834163465f8162 0x21b40ab48ab85c6) (w 0x10f421c832a90db 0x10f625c85268873 0x22b61f883e70655 0xfee20183fb0655)) (q (w 0xc2a201c2d30611 0xb4c3c948af85a6 0x1ef63de851e9163 0x1ce2459c3ab09c5) (w 0x3340ab473985a6 0xdf41bc8416916b 0x22de21d884886f3 0x22e61d283791159)))) (q (q (q (w 0x138245dc3451085 0x22da45ec4ed04ee 0x113a45bc8ad1172 0x13a4424852905de) (w 0x137442b84de9173 0x1ec0cd816890af 0x230603d8168917f 0x113a461c4b50a51)) (q (w 0x95429a48c58646 0x16e4273425184a2 0xddc3f442558a8a 0xc3c130866489cf) (w 0xed412a453585ce 0x13ac26e42818502 0x146a2dcc3a109d7 0x1072140c5210502))) (q (q (w 0xf52093c3ab024e 0x1cf42d146658752 0x231e142827a8e7b 0x71a464c19d061d) (w 0x1fca0e3c24f04a6 0xee41d7424f86ee 0xebe1d4827a84a7 0xb123f9c3e91121)) (q (w 0x1ddc15c48918eaa 0xe9419883d29197 0x118c1fe86c8919b 0x13c429548cf88ca) (w 0x234e112852891a3 0x25246ac1090815 0x2ac0e448d7844e 0xe4433d4025804a)))))) (q (q (q (q (q (w 0x236e1cc868091b3 0x19ea458c4211161 0x4443c348dd871e 0x23861c985d091bf) (w 0xe4434048e38cf6 0x239e1cc868a91cb 0x23a6345838f0d01 0x182a41dc42f1075)) (q (w 0xe442e848eb85be 0x23be1c9867a91db 0x237a46ec8dd0d15 0x84416548df8226) (w 0xf8e1f1889a91e3 0x1d6e169875b115d 0x436085810d0a61 0x110622284410655))) (q (q (w 0x752167c2cf0611 0x1072122c245048e 0xa1416548f3824a 0x343c348f5858e) (w 0x23de00386850022 0x23e61e083b909b9 0x1a0247dc3b90759 0xefc3f148fd88c6)) (q (w 0x239647285d08fc7 0x10221dcc3b9107d 0xb0a3bac45b0eea 0x4743c3483f84ee) (w 0x1a1447b48ff8242 0x2006130880091ef 0x23da480c2790589 0x209a481c2f505e2)))) (q (q (q (w 0x7fe04c81ff069a 0x19e43c387551165 0x9dc27684de9167 0x5ac01183d8920b) (w 0x17440d588da920f 0x2b416148db834e 0x166422d4909858e 0xa7415188f69217)) (q (w 0x243e0828158921b 0x1f6a488c18d0c0d 0x15a616b87b70ad2 0x1de19a8077070d) (w 0x961e9802507b1 0x244e05480210399 0x88448ac2850605 0x246605481cc922f))) (q (q (w 0x138c26e828904f5 0x1e8e06f87a29237 0xf6c1ea83430671 0x247e1c985dc923b) (w 0x138a490c3a509c5 0xa261d284dd0512 0xe94144827b09c5 0x9f6107827c9247)) (q (w 0x249607080df0ca1 0xc2a493c1950bf5 0x59a494c2d10316 0x37c2f7492b81be) (w 0x48c0b4492d8bf2 0x7ac0f38550925f 0x14a41be844e83cf 0x137c15f81eb8a56))))) (q (q (q (q (w 0x155e2ab82328aa3 0x24c61a4834507b1 0x22ba499c4c1050d 0x227c16249358492) (w 0xc00580e6913f 0x24e60f4870c926f 0x5a249dc3430675 0x2d4097493d8226)) (q (w 0xaf413d40b5820e 0x14a41bb8285095a 0x12b2083c4b30a4e 0x149c2948411057a) (w 0x1f4629287d0857b 0x1f4429582bf0835 0x13d415e84a10946 0x41c18b88ad10ae))) (q (q (w 0x13a426f84dd0162 0xfbc15542bf91f2 0xaf417388571172 0x77c23b827b0a52) (w 0x41c47c82bf03c6 0x13a426f84dd0162 0x12d41768528820f 0x13d414184750c9a)) (q (w 0x2c408381fd0a2e 0x13a426f84dd062e 0x1a5c1c985d2820f 0xafe1c786a8857b) (w 0x1286033806d0b95 0x128431780630bb1 0x128e1c786ae8943 0x1f4633d85050dcd)))) (q (q (q (w 0x24fe34085050e19 0x25061cc838f0bb1 0xfb407283370055 0x141439440e58802) (w 0xe3c49f43378d16 0x1ada4a1c7d1066e 0x141433a4945871e 0x1a024a4c6b3128f)) (q (w 0x250448f49399272 0x19ea4a5c7d1066e 0x34c3b048e591ca 0x1abc37882df0496) (w 0x18d434087150c2e 0x1d2c355494d8e22 0x5642a3856d0a0e 0x140c34347858f0a))) (q (q (w 0xcdc3c2867d129f 0x1752072c0e500c2 0x1e16357862b0302 0x18bc4a8c38f0c69) (w 0xd7c219841a92a7 0x255628287188837 0x7ec07249578d0a 0x12b425b8007054a)) (q (w 0xb04092816f039a 0x106c231889d0202 0x255c1fb87e306be 0x131c26481ef0cde) (w 0x13d4141831707fa 0x13741d284df0162 0x1bd41c786f081cb 0x141c343441b8a06)))))))) (q (q (q (q (q (q (q (w 0x141433d44b78de6 0x131c20dc4b70836 0x39626e83a501ca 0x193225bc11502cd) (w 0x227614188ab054a 0x250a455c8e90cf5 0x39442b83ed098e 0x10bc22d40e591f2)) (q (w 0x256e066873e92b3 0x18f2072c4c101c9 0x1d4c3c2495392a6 0x1aba4aec16f0132) (w 0x1cfa4afc6b71282 0x25764ae895f0ce2 0x258631385050c71 0xda24b1c4a112ba))) (q (q (w 0x12844ae49658096 0x38c02182a70126 0x257633780c703b2 0x257401080931295) (w 0x4d422a495d92c2 0x7324b3c45f08ca 0x259c4ae812101c2 0x257627a8229058e)) (q (w 0x211c06d89630cdd 0x11c22a82ab0126 0x8b41b482eb05c6 0x1324083895d095a) (w 0xd341918321098e 0x1fe449880c7074a 0x193427a820d0982 0xc5c05881fd0506)))) (q (q (q (w 0x145c23a84df09ba 0x2594163495d81ca 0x8341128221095a 0x12b40208368844b) (w 0xe94112895d0456 0x13043fc8321098e 0xa0c32684f5041a 0x137418b80b103fa)) (q (w 0x39428b847509be 0x12b420a82c6844b 0xda6106822b044e 0x31c010809312c5) (w 0x18f41c7862e92bb 0x19d406986aa92c7 0x15d42a7830902b6 0x1b7428186e68d57))) (q (q (w 0xcbc1c14965871e 0x1bd4394c6eb0e52 0x258c355858512ca 0x3fc030816f129a) (w 0x1ca2355c95d0056 0xc244af47299282 0x1b722c2c5850aea 0x161439486f5071e)) (q (w 0xcbc2c283828dbb 0x1b7438686e10de2 0x3fc030807302de 0x29435580d90056) (w 0xb3417582210cde 0xb1c22f81cd0556 0x10542088367113a 0xa0c326820d06a2))))) (q (q (q (q (w 0x2c427a831708ea 0x117c20d402b83de 0x12b411482c70826 0x89442b83690056) (w 0x1fe41918345069a 0x83426084c9098e 0x13d414184750c9a 0x41c07281fd0a2e)) (q (w 0x137c26e80b1062e 0x1aa4036862a8057 0x97412c8006814b 0x34003864681cb) (w 0x49416541ef8d3a 0xcbe08f8762844b 0x18f20f8c1f10481 0xe442e9434d92a2))) (q (q (w 0x440f743698d2e 0x1c006855283df 0x105631b80110c6e 0x1aba20dc3930b95) (w 0x48432545858732 0xe442ea4637823a 0x16162c285d48c8f 0xb0a323c6470d51)) (q (w 0x6842d646ab8516 0x1bc61dd83ac8dbb 0x1952017c02f01fd 0xa0c35546f58722) (w 0x7dc0fa82408d57 0x1ca61c887ca83eb 0x1f2e21084230c45 0x1a6c090811d0ca9)))) (q (q (q (w 0x25062bc84de913b 0x1b7c4a6c38f0e05 0xaf615e86a292a3 0x24aa3d4c3eb0f51) (w 0x1fb4232495d8222 0x24761d4891c92bf 0x24aa4b1c1f503e1 0xafc35b492b823a)) (q (w 0x17961c785e4857f 0xdae20e881306d5 0x2596070808302d9 0x102419688730b21) (w 0xa7c152800690e7 0x25ae09282c692d3 0x176a4b6c3910bc5 0x10bc383496f8722))) (q (q (w 0xb1a4b8c7cb0c2a 0x25ce0908169008a 0x244e0b489130589 0x244a4bac4e90a51) (w 0x8ec355491392e6 0x12f61be84bc8477 0x218212ec25d03c9 0x247c38846ab89ca)) (q (w 0x176248fc6e110c3 0x1ca639485e58bca 0x1f3e00587cf06d5 0x25ce190832308a9) (w 0x118a2d9c9710b65 0x12f4295497192e6 0x20f407144bd8a52 0x1d4120497787aa)))))) (q (q (q (q (q (w 0x119203ac25f03da 0x6f4232425f82de 0x25ee0fb84d292f3 0x10324bec3910b95) (w 0x46c20c497f86aa 0x260e45688fa9303 0x158c11a80390571 0x1cc201cc2070e86)) (q (w 0x22ec1e9498586aa 0x261e1c7863c9177 0xbc617a82f10829 0x10524c4c3f908c9) (w 0x18e24c5c2a5053e 0x5c445a498d89ee 0x340088608916b 0xa9414f871b12d2))) (q (q (w 0x172c0cb8634931f 0x98c47b47538ea6 0x99c47b426984d2 0x11144c4499184c2) (w 0x2656036867a9327 0x1e1a3f1c3eb0fc5 0x118a4cbc0d501b2 0xc642bc49998352)) (q (w 0xee61e683b88af3 0x1e1225fc477097d 0xc5427347538ea6 0x93e18b824e89cf) (w 0x1b72326c0110c99 0xc5c4c146dd81b2 0x1d3e004874e8f0b 0x213a3bec77d1039)))) (q (q (q (w 0xc4418d481d8d7e 0x95623882548623 0x1ffa08fc11f0f9d 0x70c0f3431b8006) (w 0x19360f2864c83cf 0xc6a13ec00b04f9 0x6541f1431b834e 0x7be34e81ee87c7)) (q (w 0x1a761de846b09bd 0x1ef23e7c0211101 0xc43247ff85be 0x1bbc1c885e8909f) (w 0x1efe1aa87be90cb 0xf62440c3910bc1 0x62430749838672 0x26761c7870c9337))) (q (q (w 0x16824cfc4e708c5 0x1c8c003800d0022 0x26861aa849c8b43 0x147a4d1c0a701c5) (w 0xb124d2c87f0d8a 0x16ac24e46598cb2 0x269e22287ec8b57 0x1c0068011039d)) (q (w 0x440e449a988e6 0xb1c025812a8393 0x13644bb49ab9212 0x26be1d284dc935b) (w 0x24d8c3a51079 0xd9c2c949b38196 0xe34128857c936b 0xe36021855284a3))))) (q (q (q (q (w 0xf6c3cc83430fd1 0x841c647e987aa 0x102c355851e871b 0x12402687e08d57) (w 0x26e60cf8464936f 0x26ee1e480e11259 0x17fc00680110bdd 0x13824dec5ff000e)) (q (w 0x1c0e5465f8cbe 0x1c32749bf8022 0x27063728011001a 0x185227ec4fd0d0d) (w 0x56437c89c38206 0x270437a8014938b 0x187237ac00d000e 0xad415b82070206))) (q (q (w 0x271e4e285490aca 0x272637083550df5 0x23da4e1c10f1385 0x4400385770a02) (w 0x11dc326879f001a 0xa9414f84bb1352 0x17061aa85c08aef 0x15aa4e5c2e70585)) (q (w 0xa9447b89cd8a0a 0x141447b49cf853e 0x274e14f82a513a3 0x1c624eac2e70a51) (w 0xa7c4e7800713a6 0x255400649cf854a 0xa7c15288f7139e 0x444e8871892ab)))) (q (q (q (w 0xa7c1528955139f 0x274e282872a92ab 0x275e06980cd0bf1 0xbdc13185110a51) (w 0x1a22288c57712aa 0x19522bbc673040e 0x25560068011000e 0x27660c681890b8d)) (q (w 0x276e084810f0c0d 0x275c2f880cf0cf9 0x5e40be85dc819f 0x8d43a686f893af) (w 0x277e006801493bb 0x15aa4aac70b12a9 0x1c640068011000e 0x278e288872c93c3))) (q (q (w 0xe9440987e90831 0xd141a4873693cb 0x7341b188ba8693 0xf144d884e10152) (w 0x1f841a4832b09ce 0x106440987d513ca 0x1b41c14349874a 0x1f560d3830e89cf)) (q (w 0xc2a44ac2771129 0x5ec18449e78496 0x11f40f9848893d3 0x27ae03687b483e7) (w 0x1cfa4f6c58f10fd 0x145a4f7c24900c6 0x1ada4f8c47908ea 0x9ba2e7c7d90b9e))))))) (q (q (q (q (q (q (w 0x7e413747d983ee 0x20720fcc0950122 0x9be18c8317063e 0x269616f84291349) (w 0xc3a4f9c0a907a9 0x6943b249f584c2 0x27e6465840c93ef 0x43c4fdc06302b1)) (q (w 0x27fe0d5816893fb 0x1e32444c5751111 0x244c0b3478d85b6 0x10b4215857c9227) (w 0x22fe08a88be9403 0x10b4215838f06b1 0x16fc3ed83970842 0x5221acc30b0ade))) (q (q (w 0x4443b1442d80a6 0x281628286f29407 0x15ba503c07902d1 0x44c401451d8a3a) (w 0x1ef4286889a9413 0x4540ce89128a1b 0xeac270489b85ca 0x19f6502867c8757)) (q (w 0x2622502c16f0f79 0xef41d64a0b90ba 0x125420643bd89c6 0x1394434440d8a42) (w 0x1e943554495873a 0x20c07346ab8b7e 0x5c19f852e90d3 0xdd401b83b70136)))) (q (q (q (w 0x5640ab845b0a3e 0x167c2de8131025e 0x159c2b185330a72 0xb5c081842f056e) (w 0xde1fc8460802f 0x27a204dc58f0fe1 0x23521bac5470ada 0x13a429543b78846)) (q (w 0x14e62a7882e8a5f 0x158c11982950569 0x15b418342958e86 0x147a14ac2d3052a) (w 0x90c11a43078842 0x28361fb846493d3 0x2832507c4630866 0x14c2508c463088a))) (q (q (w 0x18c2298c06b00d2 0x67c5084631819e 0x28560de88ce9427 0x118a3a6c74d0469) (w 0x43c3554a178356 0xd544fc4a198842 0x43c3bf8a189437 0x15b42b785631433)) (q (w 0x287e1aa884c943b 0x12bc01c83590935 0xc2c2b685c5040e 0xc2201cc2d30496) (w 0x81c15a4359943a 0x74c13f84b1056b 0x147c1b983b504aa 0xcfc2b185bf0a42))))) (q (q (q (q (w 0xc2c458856d0ade 0x2520e9c42105a6 0xa2c294449b80b6 0x1b437c44b1851e) (w 0x28760dc84629163 0x542510c0fd0131 0x284427c4a2380b6 0x1cf639e845a944b)) (q (w 0xc0a453c20f114d 0x289e16282cb0436 0x1ed2514c6ab0a91 0x141c4a74a2b80c6) (w 0x140c27f872a929f 0x1cae031876089ff 0x136e26c84db0055 0x432395c2490e55))) (q (q (w 0x2654313476180d6 0x33c06885ec932b 0x1b40ad40d18792 0x79400689be945b) (w 0x994135864c937f 0x196632c82c284d7 0x28be12480670f85 0x15b43a18299046d)) (q (w 0x174428285e09463 0x1f4451ac3911467 0xf5e19c83d6946f 0x1c3251cc4fb0c41) (w 0x153c4874a3b89ee 0x1b7c0848612947b 0x15941698a18947f 0x2906282869e9433)))) (q (q (q (w 0x159c18582310571 0x141430d42318ae6 0x28e43054a438c16 0x26364c6863e9473) (w 0x13fe37b84ff0de5 0x19f224dc2650935 0x16c0a746f3929e 0x14c03880908def)) (q (w 0xc002812a948b 0x1c00889de948f 0x2926087867293bf 0x532525c2fd0ded) (w 0x1cfa0a6c0bd05f6 0x28c618682fb9462 0x293633f85050dfd 0x8e2527c4fb0cfd))) (q (q (w 0x25d2528c1c50386 0x280217ec4b505fa 0xd5430e4a018716 0x63c0cb85c894a7) (w 0x1ba425786ea94ab 0x29661c7861e94af 0x3400380110b2d 0x1c008857a94b7)) (q (w 0x63c3094a5d801a 0x2c605884f494bf 0x193a530c4dd09be 0xbb43264a63871e) (w 0x299e0bb860e94cb 0x1fc2251c4a30d6d 0x16ac42647f18846 0x1b1428d45ab840e)))))) (q (q (q (q (q (w 0x29ae08c864a94d3 0x13f2536c219137d 0x274c34644fd8a02 0x40c0ac450189fa) (w 0x274e51e85948d1b 0x1b43f8c7f102ee 0x29c6153872c94df 0x1a8431d89fd0bc5)) (q (w 0x243427d85a093fb 0x1c122d0c29d0546 0x6042e44705949e 0xbcc25e4a4f82ee) (w 0x6dc1874a7383c2 0x29de32683bc94eb 0x202a149c29309bd 0x24442e549d393a6))) (q (q (w 0xa9c2d04911949e 0x1ccc1c985e88b43 0x5cc30b4a4f8dde 0x27f64fe870094f3) (w 0x27d253dc2a709f1 0x65435b4a7d85c6 0x5f42f94a7f8c0a 0x22c43394a818306)) (q (w 0x17b2541c67b0cfe 0x1802542c183032a 0x29da543c5f10a0a 0x17aa008c0111352) (w 0x181a53bc17d02ee 0x29de53b85ed0312 0xe3c52ec71f14b9 0x2a2e13087d49513)))) (q (q (q (w 0x1722546c5df13bd 0x27664ec85eb0326 0x2a3e4de818914b5 0x2972548c2f71515) (w 0x243a549c26104da 0x2a5631186ef00da 0x2a5e0c081930bd9 0x2a5c2e5817d0b8d)) (q (w 0x17dc0c48612952f 0x18140c4861e9533 0x62430c4605871e 0x1482547ca8f137a) (w 0x25fa54dc6ef14ae 0x30254ec1590b1e 0x3060a4814f078e 0xf1e13082630e51))) (q (q (w 0x1e7a447c1b1111d 0x23e440e4a9f8c9a 0x13e1bb804e9543 0x2a8e352810f0e0d) (w 0xf62400c1b11001 0xd601a88230696 0x1cc21a5c2cd060d 0x1d1a411c6a5040e)) (q (w 0x1c0e44aa589ee 0x12f20e4c00d03ca 0xbdc46141e591a6 0x177c14e89de85ef) (w 0xe3c37345df8302 0x186630c8a5a9187 0x1532469c2071435 0x13dc39749df8226))))) (q (q (q (q (w 0x1f3410947358e6a 0x1f36037892e8427 0x1eb23e7c3a50f9d 0x19c37647ad85ea) (w 0x8bc2e7492f8bce 0xe360b1838c8b9f 0xd224ddc0db1375 0x99c549434988ea)) (q (w 0x28260cd8a0888eb 0x197a3abc43f0ead 0x6b4505465f84f2 0x1cae0bf872a9417) (w 0x5a4f7c17f13dd 0x68c3b5401782ee 0xe36053838c9437 0x1d5a3afc1ab0ebd))) (q (q (w 0x63c41d44ef89de 0x20ee1718a8a8eaf 0x85210fc21f137d 0xc5c26e4a5b8432) (w 0x2a9e50486549527 0x101623288590809 0x1722554c1090c45 0x5cc4874aab82f2)) (q (w 0x1c1c3118063155b 0x17b2557c6410bd2 0x5c45554825904a 0x16ec4134aab904a) (w 0x42437f45bb88ca 0x29e431a4ab18c36 0x19ba488c9110bba 0x108422d4a79898a)))) (q (q (q (w 0x1e2617a87889567 0x21da55ac1710c2d 0x6d42324ab7865a 0x2aee3b9887e9573) (w 0x235255ec3a50831 0x158c3b982b710c6 0x2afe1d2841690c7 0x210a43ec3dd10f9)) (q (w 0x18c4874ac1873a 0x174e34c860d0ba6 0x26a423b864d09bd 0x1192561c2f70a52) (w 0x6142e547a98f52 0x209655588250c0e 0x186a555c44708c5 0x18a22dac6390b6a))) (q (q (w 0x2a1431545d38ba6 0x64c2ea4ac59502 0x2b260d0878e958f 0x702565c0791059) (w 0x6b421641c180f2 0x183c08b8a6a885b 0x29ae31b862b02ee 0x1f0e10082cd0f85)) (q (w 0x2b3609081190c0d 0x2b3e08e81150b2d 0x17ca2abc5570615 0x299c3154ac7958e) (w 0x2b460d6814894cf 0x299c0c781830c0d 0x1aa40c1862e94cf 0x1acc0c1863895a7))))))))) (q (q (q (q (q (q (q (q (w 0x45c0c1855295ab 0x2422a9ca6714d6 0x6b404a4ad78066 0x1084169850c95b3) (w 0x227e0e6889e95b7 0x138a56ec3470671 0x171a56fc0ad015e 0x2b3a570c197032a)) (q (w 0x29ae5358121031e 0x154e53381190aa5 0x2954307818d0ba9 0x2b8e0638a2c94ab) (w 0xe1a572c2710569 0x131c1434ae780fe 0xd861b0841695d3 0xc4e18b831307a5))) (q (q (w 0x1df220bc53b0571 0x92c268436186c2 0xe4e1c985da95d7 0xcaa068c0d10c61) (w 0xfb41f587230db2 0x1c8e1f683128c63 0x1a2a208c411070d 0x49448948e391c6)) (q (w 0x2bbe0c585c695db 0x17222d6c0e10b59 0x1992578c1870322 0x2bbc2f5466581be) (w 0x2bce06c87c695df 0x5257ac2df0fb5 0x13943de4af78322 0x7f43fb84de95f3)))) (q (q (q (w 0x78c0ef82aa95f7 0x1a8c57a86a483bf 0x11820f1c60d0d42 0xe844294afd834a) (w 0x2c060d5846095ff 0x15ee08e81210af5 0x1b5638f86d50655 0xc6418b80131235)) (q (w 0x2c0e09088088e3f 0x1f1a582c4d90055 0xa340614b0781c2 0x2bc457740c381fe) (w 0x182c2b4868a95df 0x1c1a584c6910d12 0x2c2e39886ef12fe 0x19ca554caa90e0d))) (q (q (w 0x841ec4a419482 0x22c437440238046 0x15b410385470e02 0x1efa586c30b0eb6) (w 0x1ad435486bb095e 0x1efe35b860f0d5a 0x2c3e0bf81750b91 0x102a20dc41b0c79)) (q (w 0x2c4e2c78b11821e 0x22bc4a44b158e76 0xd5420485950aea 0x25b64b6870e962f) (w 0x25b258cc0230671 0x13ec2e84b17962e 0x156c3a88067125e 0x1c141aa84090b2a))))) (q (q (q (q (w 0xa52382c78312da 0x1ba4354867b040e 0x17f44eb86348f07 0x177c4aa492f952e) (w 0x1a24282872692db 0x275e56986e08e4f 0x2a5e38781830d69 0x1762569c1830d59)) (q (w 0x2c6e37086a9032e 0x2c762ed81970d59 0x1f6a58fc1970bc5 0x18d4169884d0d8a) (w 0x1c4437d870f1392 0x60c4c349c98d5e 0x2b4c3194b21928a 0xd544ed89f895a7))) (q (q (w 0x17cc0b8862a9647 0x5ec2f54b258c1e 0x42416b89f8964f 0x2522595c3551653) (w 0x1ab2596ca87032a 0x12bc1594927924e 0xd5420186b70fb6 0x1dcc2d1857512fe)) (q (w 0x166c2df85990b8a 0xe3c53f42b388b6 0x1ad450f862a94ff 0x15d43b988af0d5a) (w 0x287e22d85a30b32 0x15d415984030d69 0x2534590845b0b46 0x270414f86ec9643)))) (q (q (q (w 0x90c26883c70a16 0x146c166830f03ee 0x166c29b85bf1536 0x1bbc52b845b0b3a) (w 0x1b1440543c78dd6 0x1a94350860d03c6 0x142e1c7869a83c7 0x1e1a2cec17b0d4d)) (q (w 0x14140e346ed89f6 0x24a416780b50c4a 0x16542ba85430a76 0x17dc2ec839d11aa) (w 0x6940d488430dce 0x25cc309846502de 0x1b7c37184d5083e 0x214435486ef05a6))) (q (q (w 0x28bc2e441c79372 0xb4c1aa82071652 0x23542c68934859f 0xb3e167861d0bc6) (w 0x1ad430782071655 0xb4c51742cf859e 0x1c0435685db040e 0x210c1ce82cf0b1b)) (q (w 0x107c232816f0352 0x25cc262866f038e 0xd543d989f8859f 0x1c1c35d8aa91046) (w 0x71c20f82cf0e62 0x26e415884c50cde 0x23520e3c4c110a2 0x1edc2b385891582)))))) (q (q (q (q (q (w 0x28fc37484c50cde 0xb3e37786df0c26 0x28a2312c2071645 0x5d44e388b104e2) (w 0x189431d861d00da 0xb3c53c82d313b6 0x202e0e3841f12e6 0xb5c494c62514f1)) (q (w 0xb3c40586b50c1e 0x202e20f81c712e6 0x1b43db87791389 0x5d453c87799386) (w 0x18cc38086ad0c2a 0x71c4b982cf1016 0x1edc303480b883e 0x153c29d89fd1162))) (q (q (w 0x210c1ce840b0b2a 0x276c232816f037a 0x107c4b982cf0562 0x71c40584c50cde) (w 0x185412f87788f6f 0x19bc3db86330e02 0x71c4b982cf098a 0x1ecc4944779883e)) (q (w 0xc3a3dbc41f0e62 0x2abc1668243037a 0x19bc312806d0ea2 0x153c3db86bb098a) (w 0x2aa44bf85950ab6 0x1de439887070c82 0x25cc0e3841f059e 0x19ac3ad42cf8982)))) (q (q (q (w 0x1ba4354810f040e 0x19bc37786df0c5e 0x28bc08785ca8c4b 0x81c1aa82d313f2) (w 0x1be42c7884c8ea3 0x163e1aa87510c56 0x43c16982491619 0x163c31d86b50bc6)) (q (w 0x27722c6c58d0942 0x1aec41185e90492 0x18942c687070c82 0x5bc0da81b30942) (w 0x107c26284650cde 0x1dfc355458d8562 0x71c260858c8b1f 0x9240e941c7859e))) (q (q (w 0x66c2fb85d907c6 0xb4c35e86e30332 0x74e56d81d2859f 0x282404a80230c9d) (w 0x198c226837f0cd6 0x90c33284511266 0xc84191844c87c7 0xb3c1f181d28b1b)) (q (w 0x114426784d5083e 0x1af437181c70dc2 0xb3e262866f0dbe 0xb3c0b783e30f05) (w 0x1aa40e384c50cde 0x2c5c1248a32859f 0x176c1038a2e87c7 0x210c1ce83e30e02))))) (q (q (q (q (w 0x1634228841f0336 0x131433782cf038e 0x11a4204462585a6 0xd5410382b5093a) (w 0x11a62e287730ac6 0x11a438786d103a5 0x15bc2df851f08e2 0xb4c26a88af0ada)) (q (w 0xf8e1f1866e83a7 0x7fc01180db1305 0x90c26983e3012a 0x131433784cf03a6) (w 0x2494483865087c7 0x81c51785db1412 0xdf41bf83e30e02 0x198c421844d073a))) (q (q (w 0x114420f86251266 0xb3c0e386650b1a 0xf8e16984c50cde 0x1cb2238cb1f0e1d) (w 0x59c27280db15f6 0x27e42de81010a3e 0x12761aa820708d2 0x282430186dd0c11)) (q (w 0x12743878471032a 0x1994228841f1266 0x131433782cf038e 0xb3e1f1816f05a6) (w 0x25214ac2430529 0x11341bf82951632 0x22141ec83bb0cfe 0x249c58e820701b6)))) (q (q (q (w 0x5bc16786fb0e02 0x19bc0e3858d07c6 0x177214ac949098a 0xb3e57085fd0322) (w 0x1ff214ac4c10529 0x13d4382869d0486 0xf8e14382b10cde 0xf8c14f82a50de9)) (q (w 0x13140ce87ad0cca 0x1db40ff43e38982 0x9b43ea84d30282 0x1134193837f07c6) (w 0xa1c4218663073a 0x6743d684c1097e 0x1634228841f052a 0x14143974141838e))) (q (q (w 0x5060a082958d22 0x16242a782310df1 0x8c60878b110b2a 0x18ec234856d0805) (w 0x19bc1ce82310c5e 0x163420f84c51086 0x8c616981c70282 0xed412a827f0eb9)) (q (w 0x170c22d851f0716 0x100a12ac2d30b46 0x81c12a827f8aea 0x11341b784c50cde) (w 0x1b7c28682870cc6 0x1bec36186330e02 0x135420f82d30462 0x29e2118c1c70282))))))) (q (q (q (q (q (q (w 0x9562ca854f1162 0x18ac35a810f12fe 0x107c11886ad0d52 0x43c46942318282) (w 0x13143378961152e 0x8c44eb841f05a6 0xe0a1c5c1c70282 0x19bc05285ab08fe)) (q (w 0x16442c184c50d66 0x1ad4087835512fe 0x275c20f838b0c56 0x2960e381410462) (w 0x8c40528ad30df5 0x163a052c141038e 0x8c62b6856f0ac6 0x2c42052c4c10149))) (q (q (w 0x262a1c5c10f1196 0x5044b043b584c6 0x240c44785d087c7 0x127658988b088e3) (w 0x1314421866f073a 0x14362c6841f0fa2 0x137c276850513c1 0x1eb41d4847109ea)) (q (w 0x24fc0c08843054a 0x1cb4143850d02de 0x163422882b107c6 0x2552052c0a5038e) (w 0x130405243e38ffa 0x278413687fc814b 0x1eb423885050bc2 0x2a41eb4471854a)))) (q (q (q (w 0xa9c0ff43d7800a 0xdf413681b109a6 0x11344b7850d86fe 0x2960528a4c8ac7) (w 0x1aec0c182551615 0x1bbc3208707021e 0x71c260841f0e2a 0x13d20a0c0a50282)) (q (w 0x29439a425587ae 0x1134286886487af 0xf1412a84e08b1f 0xf5c2c782558776) (w 0x163405287150282 0x29615881c708a2 0x50635482d31535 0x284a0e3c38f0df5))) (q (q (w 0x5bc50843d793e2 0x1ada2d5c4030b1f 0x1db406045858b0a 0x2c441a640c189da) (w 0x128a312c41f073a 0x5bc57c44a385a6 0x25cc3df84650ff2 0x29450989f1083e)) (q (w 0x183a328c72d13e2 0x1dcc2e788d5115e 0x170c2de866f0aea 0x147c0b781a90992) (w 0x1fe41ce84e508ca 0x29420f897310a6 0x284c328872d13e2 0x2522328c72d13e2))))) (q (q (q (q (w 0x1946328866b85a6 0x138c355c0a909e9 0x13944d246b587aa 0x184c42987f9073a) (w 0x16aa35ec9f112e6 0x163c39d45ab93e2 0x2c441ce83d5018e 0x170c2de854f0ee6)) (q (w 0x1af22c7c4e50a3e 0x18bc08782310b56 0x1cb4052841f0d52 0x12543fc46bd8ca2) (w 0x107c4b989db10a6 0x6cc20d449593e2 0x16ac1188a11021e 0x2c5220dc41f13e2))) (q (q (w 0x31c1ce8a1102de 0x16ae4f889311176 0x18ac2d5858f0a2d 0x1af424a84410836) (w 0x1cb44f880a5083e 0x29a44bf441b8ca2 0x19ac20d458f895e 0x66c33888ae8837)) (q (w 0x86c10945ab82de 0x1612060c4c90182 0x1324060819b0b56 0x4041aa8727095a) (w 0x15d43b9840b0812 0x135c28f85c30b7a 0xe74158841f09ca 0x199439680a50ff2)))) (q (q (q (w 0xddc1bf837d064e 0x1f4442183bb089a 0x19ac20d84510b1a 0x43c11884028427) (w 0x1aa431789d705a6 0x1894421421b883e 0x139428f85bd0ee6 0x106c109821b0b1a)) (q (w 0x1fe2118c41f014a 0x1cb411885ab93e2 0x8c6052841b0b1a 0x18963ed86c512fd) (w 0x84c10d84a30461 0x2972109c0a50836 0x13343c4898f095e 0x2144109421b854a))) (q (q (w 0x1c9c06084ac8463 0x10243e8810106aa 0xac420f87730816 0x12b2060c4d7073a) (w 0xc3c152821b14da 0x16f428f851b059a 0x93c1be837f0182 0x210c272844d09ae)) (q (w 0x67414f85ab04aa 0x199411884510b1a 0x27c405282b1083e 0x170a060c72d0426) (w 0xa7c1d7421b882e 0x2842118c4dd09be 0x21144b98417836a 0x334305441b93e2)))))) (q (q (q (q (q (w 0x181c58a84a38bd6 0xb5c0b781bb073a 0x25cc24a84651086 0x1cb410980c1083e) (w 0x12561098ab9014a 0x18bc52b8a691621 0x1c9c2c783368ca3 0xd36328834d021e)) (q (w 0x1f440b7849d12c1 0x156c4f4830e893b 0xe2c0368595059a 0x1f4424e89611622) (w 0x12b410084c90cde 0x210c1ce84d7069a 0xdf41bb85ab09ca 0x12542c682550656))) (q (q (w 0x294158841f0182 0x306396821313e2 0x16ac2728a0508c9 0xb4c052841f12e6) (w 0x84e39680c10d5a 0x84c23281b30725 0x30405287030dbe 0x30438186df038e)) (q (w 0x270c29c4213814a 0x147c31985db0b86 0xb5c0b781ab037a 0x1b7c20f861508ca) (w 0x30420d84e51572 0x71c3968213014a 0x29406087030dbe 0xfb439640a5852a)))) (q (q (q (w 0x71e0ba8b268183 0xc1a109c0c10149 0x2c844e442558b7a 0x5040ca8766860f) (w 0x50637086a90bee 0x1b4a1a6c94d0df5 0x1c3c312819b00f2 0x20c203cc711123e)) (q (w 0xe2e31789d71432 0x19bc26f853b15c9 0x116c26284e50b46 0xb4c0ca83939132) (w 0x17dc37481410837 0xad20a0c6e10d52 0xe7413884090eee 0x147c27284dd09be))) (q (q (w 0xb4c1aa84690b7a 0x116a15ac6af0e1e 0x12562348599165a 0x134c2f1819b03fd) (w 0x6540e982430492 0x133c16984950c06 0x19bc4a48287056a 0x74e1438141098a)) (q (w 0xad416980790cdd 0x222430140798d5e 0xb4c22d82b30b46 0xfd41ee841f165a) (w 0x11440e98079128a 0xefc226837f06fa 0x1cb41fa82870282 0x107c05283dd0426))))) (q (q (q (q (w 0x1c0420d834c80f3 0x1e42fd86ad0df6 0x84c1ee841f0282 0xa1c052872d07ea) (w 0x1b7c1c586a880f3 0xad453c41418dc2 0xe74441863a83a7 0x143c33784dd1162)) (q (w 0x153c3b984d3098a 0x287c2d185990486 0x5040e98ac508b6 0xe4a0e9c41f07ba) (w 0x1bec3808ad305a6 0x50418381d30d5a 0xf7420f828700f2 0x84c1df844d06fa))) (q (q (w 0x1e6052872d07ea 0x50622d88890b45 0x1aa42fb82d3032a 0x9fc2d141d38dc2) (w 0x130453f427f88b6 0xfd41ee841f04fe 0x9fc260894484ff 0xf741fa81d3127e)) (q (w 0x84c3968079083e 0xa944aa4079814a 0xa943d689c083a7 0x270213fc29f033a) (w 0x64c2ec82a51002 0x6742fb827f078e 0x27444f0427f853e 0x209a159c2a50f5a)))) (q (q (q (w 0xe3c3948475054a 0x67414f827f0566 0x19ea13fc37f083e 0x168c2a78157019a) (w 0x18bc0be810f08b6 0xad61ee841f0bee 0x168c2a786f912f9 0x24bc337845b0942)) (q (w 0xc1e20f850d098a 0xc1c1a6c38f066d 0x11441ee827f056a 0x24fc1df844d0b1a) (w 0xacc4a6427f87ea 0x2a0a159c19d053e 0x131437f866f0a0a 0x116c2d1854f129a))) (q (q (w 0x17ec159863302fa 0x1cb41fa827f0dbe 0xf74158841f127e 0x1e4052821308a2) (w 0x296109893e80f3 0xa7c152880113c1 0x13041a642138bc2 0x1e4052827f8fa2)) (q (w 0x2961a687d080f3 0x14a203cc0790529 0x18ba159c4d305fe 0x1d3a15ac6df162a) (w 0xb444fc42ff8666 0xedc30942d18212 0x18d2183c6e10dbe 0x299c357861702ea)))))))) (q (q (q (q (q (q (q (w 0x1e6c0c1879c82eb 0xc84462434d931a 0x233c0788afa8717 0x27c43648931050e) (w 0x137a1c9c4e90a2e 0xea427a43c789ea 0xac414388bb09be 0x1e439684e90a2e)) (q (w 0xaac24f84b08837 0x233c0788475820e 0x27c436484959262 0x127627481fd0a2e) (w 0x12741c584c10b55 0x2b1c357449d89d2 0x1fcc23a449f859e 0x1bec58a863488eb))) (q (q (w 0x2c544c382b48963 0x31c2588951018e 0x41c17e89a8856b 0xad449f8ac50542) (w 0x122c1a2893108ea 0x1274223844b110e 0x107c20d88bb073a 0x13a428b81fd13e2)) (q (w 0x137215ac0790e5a 0xbf61438941075e 0x26a41a2c2f7050d 0x13a40fe8231053e) (w 0x1e415882b50e5a 0xad61f586c88463 0x1e7a1d7ca5f0d51 0x14ec15b8271050e)))) (q (q (q (w 0x185c084897f0b2a 0x106e1f686e10e1e 0x1e7c14285150565 0x13a40f582b1050e) (w 0xefc227837d00f2 0xace118872d07da 0x14ec2348a3f0571 0x11a610385a30b32)) (q (w 0xebe22d8a7f075d 0x23542048a53060d 0x1dcc14384dd073a 0xf7415983af0b32) (w 0x7ac166841b07ea 0x1cb41f684e9077e 0xace20f80790462 0x1ba454c846908b5))) (q (q (w 0x11d60848862860f 0x11a62cc84690c3a 0x11a4183860508b5 0x144453982fc860f) (w 0x1444183866f09d2 0xac420f841b0566 0x7ac16683f507ba 0xfb403c84e9077e)) (q (w 0x502159c2310e5a 0x107c1ee86150312 0xefc0f582cd0df6 0x17ec1f6807909d2) (w 0x1ab4118872d07ea 0x107c0a086ac85fb 0xefc0f582cd07ba 0x18540c4807909d2))))) (q (q (q (q (w 0xacc37d83f50bf6 0x506118872d07da 0x504183c5111299 0xfb415986df0df6) (w 0x50603c872d0462 0x102435888890b29 0xe741aa82cd05f2 0x1afc38d85ff0f22)) (q (w 0x221c38586fd0dca 0xfb403c841f0282 0x8c439683f107ea 0x1c44128830a8283) (w 0x4bc05b80b90982 0x61c431856d0a82 0x17f430b86af0212 0x1c2436386530dc2))) (q (q (w 0xb341fa84e907da 0x28fc4318612816f 0x92c0ca879284a3 0x17ac307861f0567) (w 0x1664264866f08ea 0xf7405b84c1075e 0x2de16683f509d2 0x74e27482f703a5)) (q (w 0x946128847514b1 0x166422d82a5151d 0xbdc17981d304a2 0xfb41ee80b70a22) (w 0x2de16683f509d2 0x7ac227836f05fa 0x1e40a084e9077e 0x8c439683ed083e)))) (q (q (q (w 0x2dc36f86fb060e 0x107c22781eb06de 0x1e427483ed077e 0x2de0a082310e5a) (w 0xbe433782b30d61 0x1e4436a84c9059a 0x221c260870b0bfe 0xfc40a080b70896)) (q (w 0xefc39683ed07ea 0x107c03c823107ba 0x9bc391844c80f3 0x1e205bc31d063e) (w 0x2a5203cc2b10e3e 0x188c39886410136 0x2c0c2e3409b8dde 0x5060c3818b0bde))) (q (q (w 0x165c566880915e1 0x5060a981410bd6 0x74e2f681870c0d 0x3840b5807315dd) (w 0x74a0a0c92b0282 0x21520e3cb25038e 0xfbc23241d38776 0x94608288b48463)) (q (w 0xd5420488390b29 0x1a84352860d0d26 0x1722159c6990d2e 0x19c2ea85e9103e) (w 0x1f4439383550706 0x164419685750b06 0x57420583d90b2a 0x2bec26c8a270202)))))) (q (q (q (q (q (w 0x13140d281a90cde 0x24141ce816f07da 0x2adc1c1415d850e 0x16442a78583145a) (w 0x1b41aa84090b2a 0x5744b087d10e4e 0xe741f6846502de 0x2934262866f10a6)) (q (w 0x5bc429839d0566 0x107c03c83ed08ca 0x5764b984510e5a 0x183431489ed0ba5) (w 0x18ba159c6990d4a 0x18ea17bc61310fe 0xbdc1aa861d10fe 0xb8c11642f78812))) (q (q (w 0x123411c84150402 0x18e431384d303d2 0x128c0ad4239876a 0x156c2a78239121e) (w 0x241404d82f70b2a 0x12841598a4d050e 0x21440de81bb0cde 0x214c1ce815d098a)) (q (w 0x11941be837f02de 0x1e420f8aff08aa 0x1cb422883ed12e6 0x1a4c0f186288137) (w 0x1dc44f3415d8d2e 0xcdc257872683c7 0x16f414a82398a36 0x289c080840b0ee6)))) (q (q (q (w 0x7c215ec1a9057a 0xc0c11081f183ba 0x4ac02180490586 0xaf40ae8a27148e) (w 0xe741f685ab09ca 0x136427684cd10a6 0x214c1d483ed0b56 0x18543ff86ac8093)) (q (w 0x16ac27280490e0e 0x25cc03c841f02de 0x26c228872d07da 0x1dcc2de82388093) (w 0x293452782f702bb 0x16ac42984e5073a 0x11940248851037a 0xfb44b9841f0136))) (q (q (w 0x1304024c4510e5a 0x17840f485d08137 0x290c16f8a2f0aae 0x8e62e787d11292) (w 0x7a43a580670e81 0x1cbc39986910bd2 0x173c11c86ef0d76 0x1144337816f0352)) (q (w 0x18f443589e680cf 0x289a11cc9a505be 0x1a92095c2110256 0x1a6430686930472) (w 0x1e420f80670256 0x19e337820102de 0x84410689690395 0x19c42881bd0566))))) (q (q (q (q (w 0x135c25684c90cde 0x16ac27284ed09b2 0x11941be816f0136 0xe741d4824f08aa) (w 0x27c4024885303a6 0x25cc228872d07da 0x27cc4bb404980f2 0x26e453889080cf)) (q (w 0x21ca095c7550cb5 0x74e1ea83d9073a 0x2902100c39d0ee9 0x26b4162420d80f2) (w 0x145c0a281af1202 0x26e4245846512ce 0x11141f689f10882 0x13941a582c48423))) (q (q (w 0xa544218afb09b2 0x1dd43b983dd0b7a 0x24fc39383550812 0x1cf449f4239850e) (w 0xf7428784d30486 0x8e41ce884309ba 0x1cc3254239850e 0x66c50481691256)) (q (w 0x1f4411c86af0c8e 0x11341be858d083e 0x169c14386630422 0x1cb41068049022a) (w 0x2464504849e8473 0xbac070885f0596 0x5bc0b4891302ce 0x131408a85a70472)))) (q (q (q (w 0x198c396820d0422 0x2b8a11cc049050e 0x16541ee81d30a9e 0x2584204877500da) (w 0x25f42ae85d08487 0x168c135854f0942 0x143c22d8a8709a6 0x138c26e83dd07ea)) (q (w 0xe44121839d1086 0x24fc143872706aa 0x107c33782438fa2 0xdf4193858d120a) (w 0x1cb41068211089a 0x8e414386630092 0x60c4a342b3898a 0xaf649f8ad512c2))) (q (q (w 0x1cb410682110566 0x8e414386630092 0xace08a85a68473 0x2ae211cc2391499) (w 0x14341b442f787da 0xbf617b869b089a 0x226c337892f0485 0x163448282a7083e)) (q (w 0x1134286837d064e 0xa1c33182fd0422 0x1243968079098a 0x158c37d42118472) (w 0x1cb4143866305ee 0x12411c82110dbe 0x1a5c28586a28423 0x45c0e582c28473))))))) (q (q (q (q (q (q (w 0x26e453809b0eaa 0x17dc0ca876f0e95 0x45e37086a90dd6 0x28b20f1c1e30fb5) (w 0x269c2324243819a 0xbf608a896485ef 0x16f428d84e5078d 0xe741d484090ee6)) (q (w 0x8e420f83ed0d6a 0x1a943518355095e 0x8e614386970d42 0xb14080815d0815) (w 0xe7457d84e509b2 0x26c199883d0e9e 0x28420aec9f1050e 0x111420f815d028a))) (q (q (w 0xa541f689f10882 0x1cb403c8239099a 0x72a0aec0490422 0x39404d4307841e) (w 0xb940da830f099a 0x24141f689f102ba 0x1e402482110472 0x8444a182870e5a)) (q (w 0x26e09a830e80f3 0x210a03cc0791499 0xf5a072c3bb077e 0x2c144bb415d87da) (w 0xb1c48082c50952 0xfb40a28135035e 0x5741f689f11422 0x12403c872d041a)))) (q (q (q (w 0x57626089428093 0xaaa024c0790092 0xeec1e288bd03fa 0x8460d4846480f3) (w 0x8e6303818b0b95 0x189a18fc0db1059 0x21820c1c6810306 0x1f240d38729034e)) (q (w 0xfb41c9434b834e 0x59c0e0816c86d3 0x252c0fd80988383 0x19340e081bf03ee) (w 0xc9c1bf83f50772 0x154422785ab05da 0x224c48284dd03d6 0x83426282871282))) (q (q (w 0x1cb41b4838b09d2 0xefc03c41c18092 0x1934246897a80f3 0xbb426682870f3e) (w 0x1e40f5852505d2 0xda4274820d03be 0x1e60e080490e5a 0x3943cf8a6503d5)) (q (w 0x1cb4274820d050e 0x2a7a0e0c38b0092 0xa840e0436f9352 0x1e41fa89f103fa) (w 0x12439684e906d2 0x145c0fe849480f3 0x11cc27483ed0d92 0x1243968079020e))))) (q (q (q (q (w 0x27643c989448383 0xf7408b85cf123e 0x57c03988a4822f 0x57e04c881100de) (w 0x1c340f482cf0f41 0x7a62e786810d5e 0x57c16681170cdd 0x13040fb84a903f6)) (q (w 0x113c1bf84c9083e 0xbb44d481fd07ea 0xe2c07281eb05d2 0x1e4083820d0382) (w 0x45e396804909d2 0x1ab43078a3d0c55 0x7a41d787930b46 0x7ec04c85cf0942))) (q (q (w 0x5d40df84c103ee 0x7f41ee83f5022e 0xba4176837f1352 0x3940f5844f059a) (w 0x132433781c10716 0x41c274820d083e 0x1e6024872d00f2 0x1b2452380e31261)) (q (w 0xe2c2d540e58356 0x228c484830f01ca 0xa9c561821f03ca 0x22b428b81fd053e) (w 0xb9c4ea879106fa 0x13a410680790a22 0x52203cc0490e5a 0x3bc07881cd0232)))) (q (q (q (w 0x2bec13c893105fe 0x12f4143822b0f3e 0x1e4445685170916 0x252a072c4e905de) (w 0xb2409a813f03fe 0x15e413b82a10fb2 0x41c25a84a51352 0x122c223848f01ca)) (q (w 0x13a422588ad0a2e 0x3961778791110e 0x87c0f2809b1145 0x122c072829f1586) (w 0x221c456848f0a2e 0x111c17788b90f22 0x13a403c844b0892 0x126024820d0e5a))) (q (q (w 0x2400780130dd9 0x2dc26e84e90db2 0x1260248319062e 0x2a4a03ccb0f0471) (w 0x12e4195809b8632 0x2de3c0884909d2 0x33e06780d10c4d 0x134a068c4291651)) (q (w 0x24cc42b40e58fea 0x45e274843f086a 0x27c428b848b0d91 0x13a404d811707da) (w 0x186c16b869e8137 0x92c17d874a822f 0x14c0a5415f80da 0xf7c1f0857c8383)))))) (q (q (q (q (q (w 0x7a6334840283cb 0xc420ffc9710635 0x1242106c3b10796 0x1d340ad421f9262) (w 0x1e34184422b80c6 0x6401d80008473 0x56411b8235013a 0x1b42a38743145a)) (q (w 0x4540cd81668003 0xee09f80908033 0x27623080a301fd 0x118a051c12111e1) (w 0x1ec18f413f9326 0xb260dc8036846b 0x12da174c1a302cd 0x89c04c42ef833e))) (q (q (w 0xbfe03987ea85f7 0x7c648a891703e1 0x1b02110c22105f5 0x22ec28b42fb8626) (w 0xc6617282c68623 0xc6e289828f0559 0xcaa18fc1f70131 0x1b4518436995ae)) (q (w 0x108441a8ab28707 0xebe1ff88368727 0x12f21d8ca1d0d92 0x4fa1dac1e109e6) (w 0x2bc1d6413f835e 0x19620d7c3bb0826 0x78426089330526 0x7dc536429384ee)))) (q (q (q (w 0x237c0b343b9861e 0xf164cb8166877f 0x1aba1e3c72508c9 0xe9428043cb9502) (w 0x8a429284be87af 0x8ce125823287bf 0xee2128c9ed04a1 0x4d401d42838506)) (q (w 0xffe17682c28077 0x180220dc1b70131 0x10fe31c870d02fa 0x17f431a817b0795) (w 0x87410a43cb958a 0x9ac04942158126 0x9ae16f81e2843b 0x139a01fc03f058d))) (q (q (w 0x53a224ca2d0f56 0x15404a403f807e 0x19b44978a2a80ab 0x24ea226c1530bba) (w 0xd6c1c343cf879e 0x1186042816c889f 0x183c31581730ba9 0xf94318407980f2)) (q (w 0x11ce0908ace88d3 0xa4a23ac4e909b9 0xc942774293898a 0x6660cc8a02864b) (w 0xd82012c3130049 0x10a459543618f62 0x12360dc83c68917 0x210a247c17b12b5))))) (q (q (q (q (w 0x7ec01a44918626 0x5060b78140806b 0x5ac01383cf08c9 0x7ee03d83870352) (w 0x1a1e7c3f51361 0x8aa24ac2a3053a 0x6bc270422b8492 0x127617382c50fae)) (q (w 0x1512147c28f0a55 0x149a212c427084a 0x11e423b87210092 0xbce17988d0884f) (w 0x138212cc25904b9 0x2ad42fe425d8d56 0x14fc2be447794ee 0x81410580b900a2))) (q (q (w 0x14615c812f0262 0x138a05cc6610815 0x1c1a097c3a904f2 0x14143c34131930a) (w 0xe6449f42058ad6 0x11aa105c3371466 0x16a44d044798782 0xcfc10644a18a92)) (q (w 0x14bc1148848841b 0x4040d686f68453 0x1a0424785fc867f 0x128e1ce8250891f) (w 0x1a92254c39d10fd 0x12b63d9860d05be 0xeaa258c4210529 0x267c23243ab84f2)))) (q (q (q (w 0x177225ac97103f6 0x295430b86af0316 0x29c0e784e2896f 0xd9c1ea84191232) (w 0x12e655f83a5107a 0x12fe01681a101fd 0x1cb2267ca0108b5 0x135e1af84d3915a)) (q (w 0x9c449082870972 0x2afc20c8101056e 0x13be1d286cf0e32 0x73439688ad1361) (w 0x279440983670152 0x9c415b81010fc2 0x139426e84e1050e 0xe94277841f0a3e))) (q (q (w 0x16fc2b286cf0e32 0x86e10d852084e3 0x3fa15bc85d12bd 0x276c306428d851a) (w 0xd9e4e18699020a 0x17420fec4e903f9 0x19fa277c67502fe 0x7f41b744f39492)) (q (w 0x14363f080488a17 0x143e38981970bcd 0xee228ac0051239 0x9de16282c704ee) (w 0x125a1dcc39d0811 0xdba1b8c37106e6 0x14bc0fe89f10516 0x17f40c785f286df)))))))))) (q (q (q (q (w 0x61c30b43738bd6 0xebe1d784308a2f 0x20fa1b7c22906dd 0xa9432642e185c2) (w 0xb86274849d05c2 0x59224ec4ef0c4d 0x85206cc07301b2 0xb7c30d421594b6)) (q (w 0x88418044ef8e5e 0x8b41be814e8603 0xfbc12f422d80be 0x5d4246807884bf) (w 0x2a8441e4079838e 0x44c0378164891b 0x148606d82e88a3f 0x52292c8471295))) (q (q (w 0x37c07089bb0326 0x2a1c1fa88848a4f 0x14140bb81890c72 0x14a639685070cfa) (w 0xfc429cc9330d69 0xe9436787190872 0x14a43fd870c8a7f 0x141c33e850502de)) (q (w 0xe9429c45418e5a 0x1516138859a8a73 0x1c34397845b022e 0x14e41ee83ed116e) (w 0xac429f861b0a82 0x1cb428286cf0e32 0x141c33e83a5083e 0x130c02445398a02)))) (q (q (q (w 0x1404283867d0a72 0x1dcc16982548a73 0xd5415284090d66 0x13b452689e10842) (w 0x29841ce83a509ca 0x130449987270d6a 0xac4280836f0e5e 0x211c38684c30dce)) (q (w 0x1cb429c85070cfa 0x11c459642558a0a 0x1dd430d816f0326 0x293421083550916) (w 0x130c373839d074a 0x1cbc1fa8a8707ba 0x14e428083e7016e 0x1cb4283867d07e2))) (w 0x131433782070a0a 0x5bc4c10e4e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8377647825138995449960361045000223),(3,1026919682631073927),(6,1026919682631073931),(8,73450656238788712510881960),(10,657604719695413264),(11,2535548817783202240660741470543901),(12,842260552030011537),(17,118761685377159),(18,972895730300936330),(21,1121530463943221474),(23,65289410570967669760229511),(26,968357492835819654),(27,68917073743771113484451993),(28,20771479611373918284407259527203119136),(29,8154168030943002083464),(31,66497856896837421186105483),(36,1094496220117393614),(39,66800715464475091397607563),(40,1925026923132544780176493977511391988094770153046390546448),(42,6494033124651959435403),(51,7969961829223145652376),(58,788223404620783751),(59,968387732895309959),(60,105563720744993),(77,9335174031211086225629),(78,557138306314228841378277933192),(81,1058448728715944075),(82,16107815009),(88,14161494195),(90,703177750965524787600633831443),(91,8892308040652130050103),(92,27808651527870649867649038),(96,15101272279),(97,534854175943384603354314457224),(103,117658348617751),(104,4612095886679368613917),(108,5903674260600472608903),(114,8892393620596298514584),(131,1139547611231772898),(134,122407096840658888262115334),(139,837755300987322429),(143,8634062628074900676755),(147,1094495119531794579),(149,601709588411321238805166506118),(151,1094498968694907027),(152,9298212975317508284491),(159,1026944423119003801),(160,557138004341023851702978617377),(166,76472675473257231524511897),(174,15772418254),(175,34155069282441135797829663),(186,1008911880251736097),(193,1008893182312103969),(204,87421711753363),(215,121510397894811),(224,66496823744058005491163275),(227,864778000343957537),(228,1026919682631073959),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(233,534855082268526168386226962446),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(239,15369502872),(241,309519165923766780676683456544),(242,123314123386405014953541657),(243,2089335797133173826439968242941962),(244,1292601816894627872),(245,76473561110659443088392348),(247,837768498281513018),(248,5111642646223656232253288860467334),(249,1621361843598065703),(250,96218677321870),(252,594269253716565678909459382412),(253,1013423729169129617),(254,1139547611231617193),(255,343042014815730608744134884917125695242379),(256,63774416067403188022100000),(258,9799024774),(261,16107962512),(262,4206308057702352912402),(264,123709554942097),(265,1121502420624261136),(266,70728580684588718048231560),(269,37782916774041237999403034),(270,596756014348905416957197648008),(271,1080992018103337110),(272,851275448067432584),(274,986391134678106271),(276,1139547611231649965),(277,19646778751849431402987537),(278,507612242114560930430376452250),(280,123709487841433),(281,11142342363015744405542),(282,968387730009694353),(284,1012731670813146649328397598752),(285,102816485351599),(289,86441110935733452277014553),(290,122105197422654854925770786),(295,1026942225236975816),(296,37782289539703984942719001),(297,1089990971155439762),(298,1085486268995297335),(300,878308042290372783),(302,1099011913835561111),(303,123709487783969),(308,1085473625149415478),(309,309519165923766780675810918429),(311,138555110088899),(312,1032515443088190984919223599163),(313,2170465435547780508135207559380998),(314,11289920815357093109778),(315,73450656126184428645122202),(317,102266662445202),(318,1089973925906169995),(319,15772270689),(320,517249969341432039186687935647780430217282),(321,8412584595705744941216),(323,1917155),(324,1094498968963571893),(326,7969808679346279465096),(327,139102986404021),(329,133606837543093),(330,2064508),(345,968376734893449369),(346,76472970819354333613318338),(347,68917073721247615507734673),(350,123158188507169),(351,1080977173152276544),(356,68917073743771113484394641),(359,1008889889078911009),(360,27808651491859996669722653),(368,5132066197314092957398323938295978),(372,869282149592932502),(375,1013412731167154326),(376,7121294485151041167390),(377,1139544311153041589),(379,68917073748280760425775261),(381,14497112150),(382,7932942221043364503687),(383,58034306050206611356115008),(384,623979815212880189109231034504),(387,7158178969948368552070),(392,75264635255014367493210306),(393,14497276099),(396,869297543829495962),(397,134704738599080),(399,761196307687768200),(402,9335147007963584798933),(407,986376289995923603),(411,1966192),(412,113263121064070),(413,117661167575174),(415,66497856833785376866967579),(418,1139544861378617517),(420,1094502817254269082),(421,8855446074959766757535),(422,1117015865776390177),(423,972888033719558280),(428,4928935048016985983931044556177439),(432,1053963273782313099),(435,8043618172539943247899),(436,4624914337871612715603280488677516),(437,8634062630277010899082),(438,1053962173263995018),(439,1139547611231650008),(440,199018786078797),(441,8265006121922442043416),(442,1292568831210020889),(444,130306826453197),(449,23878683261842879380979743),(453,1008927827197239452),(454,85222285762590),(457,37783211994024354503131168),(463,12470512451469814947858),(469,1099011914439549075),(470,981902380739747986),(471,68917073748282959448973457),(472,9335079445720152088721),(474,9335174029561348718773),(475,12765583798204147130397),(476,1558361475721683018),(478,8966135553199758000274),(479,5903674262249538633782),(482,5903674260600472551478),(483,15100805273),(485,1008911880251703329),(487,9187573043827760636039),(491,14698602707),(495,130307833176253),(497,67706967134359789363265632),(500,8412692696941886718105),(507,9187505493132019597506),(508,8412728726838417309849),(509,9187505488733100589209),(511,1139513522008727722),(513,1441220604597854240),(514,9150598488137263218840),(518,7708172341677700124820318760296474),(519,1292583126337929242),(520,8154447284910385840270),(522,810742502202261534),(523,9187505493130476003485),(525,7121235930108675588232),(530,122407429003680743806222365),(531,9335083945472898482290),(534,56825306493165181198278795),(536,8412728729038447247554),(540,8412710713539151020189),(542,1139544862318362829),(543,1008893188150968353),(544,8412728729037172129949),(548,23879015370789649801011222),(550,37221913397625977273618626792856477718),(551,986402131606552718),(552,1135030266232520860),(553,1094495120471548054),(560,932332544376094855),(564,1013429227600052344),(565,1135043461982617780),(568,9187564022331163779088),(569,842260551895662620),(570,1139547611231699154),(571,8264852999535111446559),(572,1135043461982658740),(580,13282196222757367775272),(581,37782879876059936313393181),(582,76171477315281166639186055),(583,67705454140998943064186894),(584,972895731106562248),(586,1026926829456531591),(588,34156139382775536758947882),(589,8892109854235006476430),(590,864777999537848353),(591,1008911879848984609),(592,10588913037351588585514),(593,63775449080547921094746137),(596,12766097227253968789533),(598,1135009371148263485),(600,138544975421531),(602,5111731788788256146312184233951377),(603,1008911880117420065),(604,73450914502215694894686402),(606,9335151511563211866284),(607,65287861012938631364616327),(615,8276094665860160089353458796740640),(617,1026940026482163906),(619,71032804604064705405345986),(621,1121529913650340019),(627,12322780866295170981919),(629,1121529913046376658),(631,1134992874849968189),(633,981886976972283931),(634,12483715218),(636,2031830),(638,115),(639,1982678),(640,242),(645,76473745663674070930456748),(646,8966113033551817031834),(647,9150593946049359388705),(648,139104932995265),(650,1094492920776671379),(651,8264843959344669401113),(654,1445724207648178236),(655,5903674262249538723979),(656,968380033428308121),(658,9187559533578634772624),(659,64985629549024475609833505),(660,945809251753009181),(662,9335115471767922434203),(663,1139547611231649980),(664,122406174417886809864421391),(665,3514653),(666,76471679376098848704438396),(667,3481969),(668,132505982689335),(669,3547451),(670,37782916774058281973399612),(673,3547421),(674,874059118059662309732135698491),(675,3383583),(678,932333094467485835),(679,3547423),(680,42041784876348427154792627861454028955),(681,58035339135439730027274273),(682,788217906391629963),(684,3481903),(688,3383607),(690,3416379),(692,309519165923766777377276010522),(693,80273610948710),(698,3547457),(699,1053944571010342955),(700,1859759),(701,8855279415932480438384),(702,15052993570294320398402),(703,1013416029702013078),(704,3383631),(706,1080987068757311552),(708,3514715),(711,309520072839559989372977274906),(713,986403780672577675),(715,702641815480746012),(718,878307482668359705),(719,3514721),(720,12953419929),(723,968361341596418201),(725,1121530463741739208),(726,968361891486376071),(727,16644571309),(729,1135030266030686301),(730,86444025976190899132301334),(732,1121529913046393045),(733,68008571363929545369591948),(735,3416445),(736,264946977058585753522872246294),(738,3383659),(742,136355885326525),(743,1080969473349263407),(751,477896845173195353846318374943),(754,1080977169931051024),(759,684627416971264024),(770,8855139800491848491041),(772,1053922586415644778),(776,123709555318987),(780,810742502202245148),(786,309519165923766794971609792538),(795,7084391984856363483200),(802,56523185741240115067994166),(805,864771402066083904),(807,927821796849270862),(810,1008886590141939808),(815,9003105611335123452051),(817,133605831188693),(818,1094493471136538771),(823,1425454),(830,1753174),(838,10551803340134145040398),(842,6862904954082770862138),(846,9298276039463032750258),(858,8966135552100313743546),(868,9335079445721964413122),(869,23879015370781403396653070),(875,9335151511563212128460),(877,1134987379708313724),(878,87421443252359),(888,995415378779332754),(889,214),(892,10551947470165694996494),(911,16309051578),(914,15101272217),(915,1917034),(917,2398346971400487747601),(918,248),(923,1094495120471548102),(924,1562817794536857632),(925,10551947470165694996502),(927,2398292919958622093326),(929,3383599),(930,1589788262728417302),(931,131951059845217),(932,103366643630123),(933,1441214007527989280),(937,1008911880251637793),(938,8965991420966902775942),(939,563003285641371677),(940,139104596893867),(943,1013416029701955726),(944,1002758937318736161087940681743),(945,720663361889706131),(946,123708548317337),(948,136904298463385),(949,968361891486441614),(953,3383643),(957,1139531664957218976),(958,8634067138824709456076),(962,75264044968212307621019794),(963,80273610948662),(965,932347937941610635),(967,842261101920067731),(968,16980418748),(969,29319845722916825407553568),(970,7084265876919165763648),(971,842260551895662682),(972,14430003350),(974,16644833376),(975,1139547611231699122),(977,986406526632845459),(978,3416411),(979,1139547611231748312),(980,9335079445721561710752),(982,1085473624679514269),(983,1139543209829310624),(986,14508844000472858901004302),(988,16644415640),(989,2398292928205429145614),(990,4612208486566060326944),(992,11142315338119445266446),(993,57128054056024804384047118),(994,990912328639144095),(995,932333094467453063),(997,1134992874514653275),(998,986376289995858059),(999,1094495120403849351),(1000,1687630),(1001,3481963),(1002,869298093987979409),(1003,1139544860908855483),(1006,972895730905194646),(1007,1013428127551529110),(1008,1094495120404332698),(1009,68917073748282960992985282),(1010,7084252354570109820987),(1011,118211594215559),(1012,8412710711340798935190),(1013,864770300876283968),(1014,8412728726839155589314),(1015,968389382498336903),(1016,32342344752912628957028366),(1017,68916704736828746720600217),(1019,105565130129560),(1021,136904298913952),(1022,106115020226720),(1023,4612208486566060097565),(1024,106114483200145),(1025,720663361889640587),(1026,9150598488137598763160),(1027,869297544030929050),(1028,1013397337668722827),(1030,1094498968963555482),(1031,1013412731167121555),(1033,120410617782426),(1034,18136064199188913963876366),(1035,123709823656081),(1036,1292566082363932698),(1037,1121520016703504534),(1038,9298276039463033012434),(1039,1441220604597633053),(1040,13356005721448725102666),(1041,9298212957725321977899),(1042,711654513233231905),(1044,12765709902292852490266),(1045,29319845736440270149648410),(1047,10551893412126692425745),(1049,932332544376094859),(1051,123709554892945),(1053,869297544030838929),(1056,15101296673),(1058,75264635363107906382389448),(1059,136904298954967),(1060,1139547611231781084),(1061,1058469622188753101),(1063,981886983818403975),(1064,123709555220639),(1067,9003105606939157643476),(1068,15101239456),(1069,869297544366383261),(1070,123708816728209),(1075,1121520016971981005),(1076,64683988425964372960100495),(1078,27808651527870649867649046),(1079,309520072064724675183499501597),(1080,1860037229746470938),(1082,1139544860908806301),(1083,118761685827607),(1084,1013428124329910414),(1085,1085473625619144864),(1086,118207567044691),(1088,79171683098703),(1090,972895731106177177),(1091,9335079443521531822237),(1093,14020088509751939129436),(1094,1139516820409286813),(1095,1085473625686122641),(1097,1139544311555875029),(1098,1139544311555645621),(1099,7564079388915934544008),(1102,8264857502583775559738),(1103,5132029044302060292531397067882630),(1104,1950141653927059482),(1108,123709823656093),(1109,131956429406262),(1110,9187505488733838868674),(1111,11806479192865622065184),(1112,86441553765684210439553055),(1113,73450582456301171074187318),(1114,10551785325185745502233),(1115,626472924476817990714052501698),(1119,932347937874485393),(1120,932333094467485841),(1121,113257281798241),(1123,103916332540050),(1124,869298093987979421),(1126,8966104026902922125513),(1127,9335174022963675021472),(1131,6973661988515122126990),(1132,113256207663121),(1133,869283249439776822),(1134,131955220553782),(1135,716158662817660982),(1136,79172421148726),(1137,131955220938806),(1138,123159127916598),(1139,131947905335313),(1140,131956428365878),(1141,702630265709109302),(1142,79171347406902),(1143,113257281404945),(1145,986403780672577695),(1146,102816485294234),(1147,98967590600758),(1148,133605831155925),(1149,981904030141407378),(1150,120957017260086),(1151,842260551895662646),(1152,1094478076094660755),(1153,869298643206905910),(1154,1121529913046163637),(1157,1855536378965327904),(1158,106114416058422),(1159,10551947455322220896270),(1160,1008893188419747873),(1163,9298023808193931911324),(1165,1094498968359354514),(1168,1094498968963571890),(1169,8966135553749580988562),(1173,968376734960574611),(1174,48060409819999336426815512),(1175,1008893188151312417),(1177,1974499),(1179,117657945956491),(1180,123151745146919),(1182,720663362090942603),(1183,1835104),(1184,1099011912761753775),(1185,16107962574),(1188,1572928),(1189,131956429406352),(1191,87),(1193,1080987069696950302),(1194,1008905284121591904),(1195,229),(1196,12987070831177165439005),(1198,968361891486474387),(1199,8412728725738905682080),(1200,1294366),(1201,792729753094307974),(1202,968370137823658119),(1205,986391685037899935),(1206,4543737650481146651058823999266847),(1208,9298172442926029996188),(1210,1139547611231781052),(1211,7969961829221736317074),(1212,123709555220625),(1215,12765628834750780792858),(1216,990912328639144093),(1220,8412728719690920362137),(1221,1121502421631352862),(1224,869293696008462390),(1225,68917073748269213271957657),(1226,927828388281180175),(1227,716156463526002742),(1228,123709823377553),(1229,7084252339176946802713),(1230,123152886448207),(1233,711653963477475462),(1235,68917073748281861346967709),(1237,65893947393870761792094364),(1239,1099011914909573335),(1240,1094495120471548039),(1241,1012654900665982928595003260938),(1242,1058466323049701515),(1243,1094495120404078731),(1245,968361341193633816),(1246,810742502202212376),(1247,1026919682631098536),(1248,927840490828922958),(1253,1139516821147631786),(1254,80273610948663),(1255,98967590600851),(1257,309517351944682983435171766286),(1260,702645114417979425),(1262,225322920576877649162462814222),(1263,932333094467510411),(1264,98967590600806),(1265,16980517057),(1266,8966144560948835467414),(1269,23878056036510077672480790),(1271,292759816382890001),(1274,869298093786661009),(1275,123708548309145),(1277,10551749296938616569873),(1279,1013416029702013070),(1283,788217906391629969),(1284,87421711687819),(1285,8412728714190879137937),(1286,9187505493131147100320),(1287,9187505493132153733280),(1288,9187505493130475733149),(1290,76473745596118425776169105),(1291,123709823656095),(1293,968380033428299918),(1294,123709823328401),(1296,8006679649495561674892),(1297,66497856833787026402869393),(1298,8412728725188478501021),(1301,14508844000472858901004305),(1302,10551893420373096783894),(1304,19647073926784454924427278),(1305,1179664),(1306,9664471119),(1307,13825605729),(1308,16644276252),(1309,15033376864),(1312,1523770),(1313,1277980),(1314,7637672708777528352904),(1315,981871590655615111),(1317,76472675437228434505547921),(1318,1785946),(1320,166029410197518),(1328,134156727894202),(1329,7600716159789227188321),(1333,58035339139943329654644769),(1335,32342344752912630030786589),(1336,1581209),(1337,9335151511563211907253),(1338,869298093987930257),(1339,711654513232846881),(1340,1974318),(1341,14362878105),(1342,869297544030847121),(1346,711652310518341665),(1347,1245208),(1348,8855247897882786537551),(1349,869298093786652817),(1350,810742502202146832),(1351,54408008319310178454085665),(1352,1139516820207952017),(1356,7600761203479598972961),(1358,264946977058585738679398121486),(1361,9298140900131283918875),(1362,131951060000865),(1363,67705712670180088998838368),(1365,139103321718941),(1366,10551947454772330766350),(1368,981870487519322139),(1369,12987070831177367224352),(1373,15237573604870793191453),(1374,1094495670428688538),(1375,1094495670428688586),(1380,842260551761551505),(1381,788217356233130129),(1384,56825306493165181198278796),(1386,864777996719628321),(1387,7416311777693990502540),(1388,6493961063209630810252),(1390,113263053447302),(1391,133605830647955),(1395,932356186828955787),(1396,1859791),(1397,13577312604388730609711),(1398,8080547705979137163423),(1399,702645114417717281),(1401,932333094467477639),(1402,114852565058373786924490781),(1403,44131105699797613446176793),(1406,1013430876934234265),(1408,1013430876934512799),(1411,968387730076852359),(1412,5111761502066994175337067939487770),(1418,27808651527885493341773846),(1421,8265069192107898028065),(1430,105563317608481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c27180a90a29 0x19f449980b70a2b 0x130c15885010a0e 0x2cb4109861a816f) (w 0x2dc386453f8326 0x14e4283867d108e 0x95405bc5050e5a 0x624238861a84ab)) (q (w 0x14145438193165a 0x15aa238c16f0e5a 0x186c24d851f0046 0x1acc0cb818f0bc2) (w 0x199423880db054e 0x1404283867d0a0a 0x2b52238c16f0e5a 0x2dc238843f054e))) (q (q (w 0x141c33e88470e1a 0x954282872d0a72 0x7a414b85b488e3 0x1c5c366861b002e) (w 0x5e28286390cae 0x184132805b15b1 0x7a441781590bc2 0x1acc00b86390dce)) (q (w 0x1cbc23884c314e2 0x1c3428082550452 0x14e4283867d108e 0x293200bc5050e5a) (w 0x5c080810f157a 0x141c33e85050c72 0x2ac200bc5390a02 0x102a0f4c1010b4e)))) (q (q (q (w 0x293421081e90e72 0x36c4428453073a 0xfd453886b3002e 0x141c33e88470e1a) (w 0x14e412a82290e5e 0x11c428285010e5a 0x78418282aa802f 0x7a600b825503ba)) (q (w 0x84c30d811700a1 0x116c1c483e10722 0x1dcc2a1853b0b32 0x1304393897f0b2a) (w 0xac421081e90d66 0x130c37387170d9a 0x141c33e88470e1a 0x14e412a82290e5e))) (q (q (w 0x11c428285010e5a 0xa1a028c017150e 0xe9405b85150972 0xac428085070cfa) (w 0x130c29c85050d9e 0x2ac417a88c8816f 0x7a4359826300a2 0x95428280b7149a)) (q (w 0x1704260872680a3 0x10840288639019a 0x5c54380b7149a 0x954114872f08e2) (w 0x141c33e88470e1a 0x1b9c29c872d0a02 0x124200bc5050986 0x14619183e70742))))) (q (q (q (q (w 0x1c3400b88c3066d 0x2ba435a40b78a0a 0x15144ac41e9874a 0x10e430d81170a52) (w 0x22dc1ad872f157e 0x7a41ee83f1115a 0x1c6439682b1016e 0x141c33e83a50d9e)) (q (w 0x2de282870d0a02 0x1acc2a481ab0b69 0x186c08b87ff04e2 0x119420f843702de) (w 0x13a4143872f0972 0x97435a80c709ca 0xe9405b83ed1036 0xac428085070cfa))) (q (q (w 0x2de28286cf0e5a 0x186c08b842910dd 0x12442341e98562 0x1404283867d016e) (w 0x5c19b899d0e5a 0x14fa109c5050dce 0xfb438682298312 0x1cb41fa8a870a0a)) (q (w 0x231a12ac5070cfa 0x13a423a84df0752 0x9965748a6084bb 0x140427482130562) (w 0x2b541ac42718e5a 0x2dc52685010c72 0x9c439786b305a6 0x33439d42978a0a)))) (q (q (q (w 0xac413285008557 0x22d431c42658426 0x6ac30d8ab1150e 0x100c35981b5054e) (w 0x146c2e185750a9e 0x117c232841f02de 0x1414138872f016e 0xd66396826509ca)) (q (w 0x1f5403d81a711ad 0x278415582610c72 0x1d1c15382a5150e 0x84c00b84030d66) (w 0x1cb4280826509da 0x9c439780b7149a 0x8a454342ab8a0a 0x15aa114c72d0a0a))) (q (q (w 0xcd40f485e10a3e 0x1acc1ec839d032e 0x8a415380db110a 0x1404283867d0cca) (w 0x84c05b8a4d0e5a 0x139428282710e5e 0x10fa0f4c16f04ca 0xaac0f48297054e)) (q (w 0x170c2a785750e5a 0xd6438684210a36 0x99427280b7149a 0x7a628282710e5e) (w 0x12bc114c4c70e4d 0x84c00b833703d2 0x7a628282710e5e 0x166c2df888b0451)))))) (q (q (q (q (q (w 0x954386842108b6 0x13940f483dd07da 0x84c138872f04ca 0xcdc39680b7149a) (w 0x5c283867d0a0a 0x7a612e852e816f 0x152109c19d1279 0x213a02ac06f034e)) (q (w 0x3840b5816d033a 0x9560ce895c8453 0x223a12ec1b3056d 0x214114426585ca) (w 0x1d9421884628453 0xa5e0dd898884e3 0x19ba155c6650a01 0x26bc02442b78996))) (q (q (w 0x29821acc4cb0af2 0xa7c274850b068a 0xf8628385f8874b 0x28242d6895d0bdd) (w 0x2a140b785f107c2 0xb3c2fe830506e6 0xdce4908500859f 0x1962e880650cf5)) (q (w 0xf860d784d90fad 0xf9e3ac84e90f71 0x18fc2f381810e25 0x11d427483448807) (w 0x7740f082af07c2 0x29ec1f382c3100e 0xb820eec2e709fe 0x25d425e8107094a)))) (q (q (q (w 0x774173879109d2 0x41e27c84ff0a22 0x27fc49b80210111 0x33454341dd8afe) (w 0x119420085ba855f 0x5cc40c868c85c3 0x1402081c0630206 0x13c4539434589c6)) (q (w 0x1d7c09689fe87c3 0xc9c194845487cf 0x17ca193c4b5102e 0x177c20a42cf859e) (w 0x172c0bd85c68653 0x6440bf85ec8873 0xfb4428417f8872 0x10fe26f85008873))) (q (q (w 0x1402238c4dd0a01 0x1d54280449189c2 0x129627485008937 0x14021d0c3a10a01) (w 0xea428043a38746 0x12d626c85008753 0x140213cc2790a01 0x203428044bd8fc2)) (q (w 0x137640e850089b3 0x140226fc8490a01 0x224c2804325864a 0x138e331850089c3) (w 0x1402274c5b90a01 0x22dc28044ed8e6e 0x13fe42b850089e3 0x1402093c1270a01))))) (q (q (q (q (w 0x2334280451591f2 0x147e49185008a37 0x1402144c2890a01 0x2414280402b8056) (w 0x9f626a827c8a53 0x140229cc5510a01 0x2404280453b9166 0x15063cf85008a7f)) (q (w 0x14022a1c9410a01 0x26c428045458d3a 0x155e4d785008aa3 0x14022adc9750a01) (w 0x246c280426f84de 0x158e4db85008abb 0x14021a4c3490a01 0x2254280457593ca))) (q (q (w 0x163632f85008b07 0x1402297c52f0a01 0x2b7c28043bd877a 0x12602485008b37) (w 0x14022d3cabf0a01 0x136c28045a98e3e 0x4ae095850089b7 0x1402008c0110a01)) (q (w 0x1e9c280447588ea 0x26e04d85008b6b 0x94a149c2930a01 0xf3c280425389aa) (w 0x13562758500879f 0x1402275c50b0a01 0x143428044b98972 0xbce17985008a17)))) (q (q (q (w 0x140213bc2770a01 0x4bc28041fd83fa 0xeae1d58500825f 0x14020f4c1e90a01) (w 0x114c280436f86de 0x1236246850088a7 0x1402028c0510a01 0xd64280450d8f9e)) (q (w 0xe961d2850086b3 0x28721f0c3e10a01 0x20ac52643af875e 0x12d41ff81c88a03) (w 0x15e42c18539084e 0x7261d0823f0996 0x24fc0e485b30a01 0x5ac0b7810105fa))) (q (q (w 0xf740f6808301c2 0x143f38253073a 0xa40128965024a 0xa401280c10006) (w 0x30422f40258006 0x149439640298092 0x3840b581a90092 0x49426584c50106)) (q (w 0x13144a540c192ca 0x7b606081c98996 0xa542a184e50b1d 0x293419b87270fa2) (w 0x132c26484c50b66 0x15e408080090a82 0x3044b2812505fa 0x8ec00340c18e5a))))))) (q (q (q (q (q (q (w 0xb04120807504b6 0x944b281df0182 0x5ac0f681a71596 0x252a012c08301c2) (w 0x13143968439140e 0x1cb426284390696 0x9bc0ed40758996 0x20e0e783e10a52)) (q (w 0xd140b182c112c5 0x73c18b82590f32 0x47409084c50106 0x20e01284c900ea) (w 0x1b6c27284290b1d 0xc1c0e689cb087e 0x193c262857b0106 0x1e5c0e786090996))) (q (q (w 0x40408e812108e6 0x1d601284c900ea 0x47409089cd11fd 0xf5c1b54083804a) (w 0x50c14880c48183 0xf5405980f70786 0x24ac13c853f0752 0x14142b580b381be)) (q (w 0x2ca062c083004a 0x9406287870106 0x7c42918358818b 0x941eb87c5028a) (w 0xb2c2aa807d00ea 0x20c062820f058e 0x28240cf81c881ef 0x155403e807503e2)))) (q (q (q (w 0x31410782c70596 0x32012c0250106 0x9f4265842703ea 0xbb403e80f711ea) (w 0x31410782c7004a 0x13ec23440258106 0x1f62d68aa680eb 0x2432041c997077d)) (q (w 0x1e1a062c2f91446 0x174436e832f0f9a 0x174207bc6270be2 0x6ac576411d8762) (w 0xb5c16f86730cea 0x1f520a1c679059a 0x189c33a82a51206 0x1e1a0b1c17d032a))) (q (q (w 0x7262d682551412 0x77e34784f70d0d 0xc3c4c881ed853e 0x19d42e8860b05f2) (w 0x5bc0ca81930312 0x84415a84f883e3 0x19d42e88627142a 0x182c0c3818502e2)) (q (w 0x17c40f88681088e 0x24320f8c6790d0a 0x110c14b41f59522 0x7d42e8818d0d02) (w 0x83e0f886790d0a 0x62c08ec11d0d01 0x62e33c8685031e 0x1a140bb81730239))))) (q (q (q (q (w 0x83c313411d8cf2 0x7c40c58675023a 0x24343d788e6841f 0x7c40b781970cea) (w 0x83c30584470d02 0x364039803a8477 0x24402989968077 0x1bc1e2423f82ca)) (q (w 0xcc01d88df047e 0xee3428679110e 0x2644120c05b0835 0x60c33a829d121a) (w 0x8ec2e880330076 0x83c3058887088e 0x5bc33c868503e2 0x264407c82408077))) (q (q (w 0x19d414e80c5121a 0xec401d816f0306 0xc6a062c6790d0a 0x265c25f852b03ee) (w 0x14c46f8137027a 0x7d404b8091047e 0x1bc0398082812f 0x53447b4083812e)) (q (w 0xb401888df1496 0xec0b780c50106 0x19d40fa86268107 0x20c305818b023a) (w 0x182c0c488fc8107 0x20c2f8803b02de 0x1f541478990812f 0x266434040c585f2)))) (q (q (q (w 0x31433a819501f3 0x25c04185f10076 0x189c0be88fc812f 0x5bc04185f1012e) (w 0x1dec48640838076 0x118c34081930be2 0x20c2e8803b02de 0x19d40cb88fc812f)) (q (w 0xec0b78097018b 0x13e201dc0830ba2 0x88415380fd110a 0x6242f8816f1516) (w 0x5dc313818d0ba2 0xba4057890d0c16 0x17c436e89970f0e 0x189c0c685d10312))) (q (q (w 0x20e305868102ee 0x13e404bc29f1321 0x1bc02b8a1b012a 0x17440bb86270106) (w 0x1a040c485f1031a 0x15e0b7860b1082 0x29c42f8818901f1 0xfe457e40838c16)) (q (w 0x6140c685f10d02 0x19e434280830ba2 0x1742041c0570c16 0x5cc2f886810592) (w 0x20c313817102ee 0x182c33c868500ae 0x6340bb80f680af 0x5bc34084510312)))))) (q (q (q (q (q (w 0x20e30580570076 0x3de041872510a1 0xc9c02480971009 0x5bc01d80570866) (w 0xb8204bc08301ee 0x1244028097054a 0x5bc219837f064e 0x3dc04180570076)) (q (w 0xec42c8454812f 0x5bc04b808300ae 0x8441f584f881ef 0x19e434280f70862) (w 0x25c506808300ae 0x20c0b786790d0a 0x25e1e385f080af 0x20c02b85d1030a))) (q (q (w 0x1bca02bc16f0c16 0x20c0b885f104be 0x15e02b86270c16 0x25a041c9910131) (w 0x63c340816f030e 0x15e30580570cea 0x1e1a04bc29d1321 0x1e1a07bc06f00e6)) (q (w 0x3e602180a70042 0x20a07eca0b0305 0x3da08ec16f053a 0x19d40c1809112ba) (w 0xfbc1f4805d023a 0x15c0b786790d0a 0x2b441458300827b 0x3ec07a80190222)))) (q (q (q (w 0x19e434280fd01eb 0x19d402b803b02de 0x7dc14588f68223 0x16bc04c8151029b) (w 0x19e43428a11088a 0x2420b9c05702de 0x5cc0c1818781ee 0x19d407d816f0222)) (q (w 0x60c07a81868223 0x19e4342811107f2 0x19d402b803b02de 0x1741fd84f88077) (w 0x15c33c86850076 0x16c08e403b827a 0xee02b803b121a 0x2ec09b80d90f0d))) (q (q (w 0xec0b7899701fe 0x19d407e805700a6 0x19e4342805b121a 0x3e40a440d980ae) (w 0xa8c4c88903011e 0x3bc02b816f053a 0x16bc0a68098811f 0x60c0538a1115a2)) (q (w 0x19e434289970f0e 0x19d4077805702de 0x52a047c0d9011e 0x11c02180e90a16) (w 0x23c005806f00e2 0x3bc02b816f0042 0x3640b7809101b2 0x5bc06c80908017))))) (q (q (q (q (w 0x284418f82ac811f 0xc1404780f70306 0xa3406c86790d0a 0x5bc00580ff0176) (w 0x19d2047c0570076 0x2c146808f0106 0x2e0b7803b01b2 0xcac3c380450459)) (q (w 0x1a140a480bf0176 0xee02b816f0cf2 0x78401d89030559 0xa2c568403b80ae) (w 0x15c01d88f7017a 0x19d4400890c8077 0x15c01d88df0306 0x234018802d0066))) (q (q (w 0x1d8a01dc00b0116 0x19d40c180f711be 0x15c0b7803b054e 0x1a14505800b005a) (w 0x282a01dc0570cf2 0x20e34280570cf2 0x19d40c188df02d1 0xb402b816f1206)) (q (w 0x20c01d800b0062 0x3b421689968063 0x15c0b788df02ca 0xc401d800b005a) (w 0xec04b80948017 0x2c0c1867502de 0x16c48640318106 0x60c33a80570062)))) (q (q (q (w 0x1a02005c0830016 0x23243138181006e 0xbd40a8822300be 0x5bc33c8685121a) (w 0x31400585d100ae 0xc600585d102de 0x65c34089f70881 0x19e43428675093a)) (q (w 0xc400585d100ae 0xee2228296806f 0x2bcc46f854d0f0d 0x189c0cc816f00bf) (w 0xc401d86810302 0x2c2e886850cf2 0x1a0446c803700ae 0x15c01880370076))) (q (q (w 0x2c2e886850cf2 0x9a4233894a8063 0x2f400588c901f6 0x59c018813b0272) (w 0x31402b899702de 0x5bc4cb81670276 0x15c018800b0ba2 0xee09f8680806f)) (q (w 0xdc08980ef02cd 0xde018805702de 0xdc31381810075 0x1744342867900ae) (w 0x264c42040378016 0x15c0b786790d0a 0x60402f86268077 0x2ec01b803b0d02)))))))) (q (q (q (q (q (q (q (w 0x5bc00585d10062 0x2844396400b80ae 0xde33c86850063 0x23da01dc05702de) (w 0x72427c405f854a 0x64c2e8899102c6 0x19d40b7817d0c4e 0x17c401d8681032a)) (q (w 0x19d40f680570016 0x1a0400585f1032a 0x15e12e8a248017 0x15a005c03b0015) (w 0xee33c86850366 0x15e0da82f71151 0x19e4342819f0061 0x22bc169851c8063))) (q (q (w 0x13942528691095e 0x21dc39d40838016 0x110421b83310cfe 0x15b41f6854708be) (w 0x1a1412b88af0de6 0xc4313800b0cf2 0x22e345803b0ba2 0x111c046c8470de5)) (q (w 0x105c33a808b0d22 0x23bc33986790d0a 0x22e01d85d10d16 0x117c047c4370091) (w 0x130c04bc6f307da 0x1cb2045c72d0116 0xfb43794097812e 0x25e26180968133)))) (q (q (q (w 0x8aa046c08d0e59 0x1bcc19888770e92 0x110422e8145026a 0x2c33c8685011a) (w 0xec2e880310c4e 0x199c01b81b50cea 0x1a2c477808b0996 0xc601d85d1012e)) (q (w 0xde0d882e504ed 0x1a7a01dc0990e59 0x12ec396855b05da 0x1ae2045c0170a0a) (w 0x141c33e408d8a1e 0x28242d6864a812f 0x65428b409992ba 0x2ec4cd86ae8177))) (q (q (w 0x29dc31a40bb859e 0x2a340c68618817b 0x36628c8534818b 0x1faa074c2ff0f29) (w 0x1e54074864b00de 0x166c054857481d3 0x134a054c51f06e6 0xf5c40986850cf2)) (q (w 0x1a2c10e85d081df 0x3d6342838f0722 0x6ac0a187bd0ce9 0x137450680f112ee) (w 0xc421a860b0d22 0x11c02080f50d02 0x146c3c383470cf6 0x107c077855109da))))) (q (q (q (q (w 0x106425e88130656 0xf5c33c800b09b2 0x9e42ab84e50512 0x1a1414380a906e6) (w 0xde4296881281df 0xfb43f684dd0866 0x3e628a837307ae 0x3ee1eb847503bd)) (q (w 0x3ec348874512b1 0x1f1430581010c4e 0x31c00589810832 0x1a041ee83d707b6) (w 0x1a1405484ed01f2 0x26d407740fb8cf2 0x204c45685510f0e 0x9e41eb86790aea))) (q (q (w 0x3be34280a906e6 0x2440498991037d 0xf6c3f7801f00ca 0x55c0ac80c700c2) (w 0x4942a386270016 0xf3c1ee845b0b32 0x115c29d837f0aa2 0x3bc080811b0252)) (q (w 0xa241eb800b09ba 0x107c22c86850152 0x22843f4406589c6 0x19422d843b0b46) (w 0x15441ee80f90d02 0x4a4092853b0c4e 0x2a41eb86790016 0x77a032c41f0d0a)))) (q (q (q (w 0x40403240ef81de 0xdec07a406581de 0x3e4195867b0d02 0xccc19a801f0a2a) (w 0x4a429d850d0aa2 0x1942d3841901f6 0x19e41b982890152 0x135a00fc3d70d0a)) (q (w 0x15442d386850cf2 0xce2032c01f050e 0xd0c1e0832b06b6 0x2b41ed84530922) (w 0x12c0328787014e 0x1a1433c85a70832 0x1f8c474406587ae 0x19ec33c868500ca))) (q (q (w 0x7c574801f1266 0x3d6574801e81df 0xe3c34083af11c1 0x29c3c3812312ee) (w 0x1a2c14384a70a16 0x114c07a867b1266 0x7c03280ef0aa2 0x7e342867907ae)) (q (w 0x1963fe826d0c09 0x5432a81970c95 0x12b43f286ba814f 0x3d61f7888481df) (w 0x1d4a07cc071070d 0x43c20740fb88ca 0x11941e540fd8e76 0x117a089c16f0223)))))) (q (q (q (q (q (w 0x6b40e0411d8822 0xeb4191833a8247 0x3bc2568692826b 0x1c4449c844c81df) (w 0x4e61eb86f2826f 0x4ee33f80fd0ce5 0x28ac09ec3991271 0x132c19b866f049a)) (q (w 0x46409181439466 0x38c2618961018e 0x245a091c0ab0006 0xb2a0a4c4b50dae) (w 0x24c0db81490096 0xcac4d580330122 0x3e41ae804d0082 0x50c4ab831700e2))) (q (q (w 0x4e406381230067 0xe842618961098e 0xc07186f307a2 0x130c01940938156) (w 0x1cac51940338742 0xb3417285850cde 0x130c265803f0247 0x3b40198a450232)) (q (w 0xf44063809301d6 0x1bcc4b08139098e 0xce055800301c6 0x14c0d68ad7049d) (w 0xfe4ab807101f2 0x132c0268123058d 0x14e2618119070e 0x1ed4519813d066d)))) (q (q (q (w 0x11433783190b9e 0xfc02980610102 0x16aa01fc4c30232 0x11441c5872d094a) (w 0xf340638033007e 0xf4426189610272 0x2ac00180e30de6 0x290458a8a4c8067)) (q (w 0x14e20f803f873a 0x2dc1b784b10d01 0xfc3968a41149a 0x4e44b0803300a6) (w 0xce06386f3079a 0x3e41ae804106d1 0x46413b403f80e2 0x5bc3a9891105ca))) (q (q (w 0x255c01f404192ae 0x14e05b8a40807f 0x5bc005803f0082 0xc5c00180e30066) (w 0x1bcc1d083d10156 0xfe02987868067 0x130c19b8399026d 0x374265866f1466)) (q (w 0x258405580c7040a 0x291a020c6f30066 0x12d416582c30266 0x1cb428285ab0276) (w 0x16ac3964071873a 0x55a040c2cb096a 0x1a7c0408101081e 0x225c03886ff01fa))))) (q (q (q (q (w 0x8541a8836d0642 0x8426180770996 0xf341ce80c7003a 0xcc4b084c70272) (w 0x2ac10286f30082 0x3cc07140718066 0xe1c1b68897003a 0xcc09c83d10156)) (q (w 0x5bc3798041098e 0x844e6401d80e2 0x2c01980ab003a 0x18441b6401d80e2) (w 0x21a019c11d070e 0xcc01080e3106e 0xf441e680ab0996 0xce263801d0de6))) (q (q (w 0xc07180f108c9 0xf3400e80ab0066 0x7f43fb40038de6 0xddc22a872d0a82) (w 0xeec1c3811d050e 0x117c0d5819f02c2 0x36c1e683d108ca 0x7626386f30006)) (q (w 0x2ac1024033927e 0x1c600180e10083 0x3ba03bc3991465 0x12bc29e82cd058e) (w 0xe2c1b787cb052a 0x1dc526872d1412 0x1c9c19b83a10656 0xd94025835d009a)))) (q (q (q (w 0xc5c1e6807106c6 0xd4400e8003073a 0x1bcc4ab84c30066 0x125c23d81168067) (w 0x14dc3e982c709a2 0x102429e8591059a 0x93414a85b3095e 0xcdc519866f06de)) (q (w 0x1c9c265872d149a 0xe2c0b4819d034e 0x1340b4832b033a 0x81403f804b06ba) (w 0x2ac1ce83170986 0xf340708351003a 0x1bcc001803307ae 0x7637983a112ae))) (q (q (w 0x38400e83650409 0x7600180ab0de6 0x2ac1e880270269 0xc00e8ae70272) (w 0x10407086f2803b 0x84a001c003003a 0x13c0a7401d80fe 0x255c12e402780b2)) (q (w 0x1064ab832a8067 0xfa2025c9570d91 0x255c3f6404f92ae 0x1c64ab884480b3) (w 0x3203bc95707ed 0x255c003400d92ae 0x1fe4ab88ac800f 0x233a040c95709e1))))))) (q (q (q (q (q (q (w 0x255c3f9408792ae 0x2ae4ab88868127 0x15d2075c9570f09 0x255c50840ed92ae) (w 0x3ce4ab89be81df 0x10c207cc9570569 0x255c4d340fd92ae 0x4664ab8440822f)) (q (w 0x4fa008c9570021 0x255c4af411d92ae 0x4ce4ab84948247 0x9c209ac95709d5) (w 0x255c141413792ae 0x4f64ab8a0e8277 0x1ea209fc9570749 0x255c506414392ae))) (q (q (w 0x15e4ab80568293 0xda0a5c957082d 0x255c054403792ae 0x5364ab87e28153) (w 0x118a0a7c5050d99 0x3e60de821101f2 0x19da0a8c049108d 0x10f403f414f829e)) (q (w 0x117a0b0c4a506de 0x115c3be41638092 0x53c06489b282cb 0x60611784cc82e7) (w 0x90a0b0c04902c1 0x11820bdc17b06ea 0x5e4315418381c2 0x5fe0bf85f30baa)))) (q (q (q (w 0x61e316859d0be9 0xf5c25c884b00b1 0x56c3b0815680b3 0x45c231415b829e) (w 0x6ec3b4411788ca 0x35e06b83d48317 0x15f20c7c14f04e5 0x53c1404197829e)) (q (w 0x4360a7810c836b 0xe20dbc14f03cd 0x53c2984039829e 0x6fe0a781e48377) (w 0x1092000c14f0001 0x53c26741c1829e 0x77e0a98476829f 0x2f20f0c15306cd))) (q (q (w 0x29ac2a940bd83be 0xd8c09c841c83bf 0x79e05486f283cb 0x7c626381ed850e) (w 0x10620f2c1e50252 0x4bc05441f587ae 0x4c455186ca83ef 0x4de0d281368263)) (q (w 0x216c172813b058d 0x7f410f413b822a 0xa8c19441fd8b6a 0x24bc0b787ad053a) (w 0xfbc071420f88b2 0xa32108c7990626 0x1f1a109c0dd005a 0x262a10ac0150a4e))))) (q (q (q (q (w 0x87653b892f1002 0x87e396817d08b2 0x27644ae801d0429 0x1a54306401d82de) (w 0x16b405b816908e6 0x5bc10f801d00f6 0x760c481930016 0x183441d829f151d)) (q (w 0x45418c40b7854a 0xa7c40080f303de 0x1cb41528189016e 0xa7c00b8a88816f) (w 0x2c14f88011382 0x1cb405b82a5003a 0x37c01a8220802f 0x2a2c13080550b2e))) (q (q (w 0xa942d680650c32 0x5bc00e8a990e5a 0x2a3200bc0170312 0xa7c2f287ad054a) (w 0x1cb400b89d9003a 0x1cb410e816f0326 0x5e543845902fa 0x195200ec95d00f9)) (q (w 0xac4495889d1006 0x5c49f40358b5a 0x2bc40d872c80ab 0x54c1f3812d071a) (w 0x1e8c0e780a880cb 0x1d4580407d82de 0x217418a81fb011e 0x2c03e80650066)))) (q (q (q (w 0x1960b785ad00aa 0x1ec03ac04908c5 0x5a406f81cf0152 0x16b402a80650afe) (w 0x24ac102406582de 0x5bc03285ad00fb 0x3e401e81fe80cb 0x3c50487cd1012)) (q (w 0xf602a816f00ca 0x179a032c4fb0015 0x2a1c3fd8621030a 0x1940b78055007a) (w 0xbea01ec05500ae 0x19401e831d08d2 0x175a01ec0550792 0xf8a02ac62d02f2))) (q (q (w 0x15e00b816f1002 0x15c00b82a50f39 0x24009821080af 0x15e01e80570066) (w 0x2400980e30f31 0xa7c3ce40138066 0x99c130801312aa 0x4e01e801700ae)) (q (w 0x4c54381711471 0x5bc3fd803d12c2 0x4e01e8013017a 0x1540b784450245) (w 0x4c4978825150e 0x4c4978463007a 0x8c4009c16f007a 0x29d4009401782de)))))) (q (q (q (q (q (w 0xf417a85a0807b 0x1684009403d8026 0xf601e826100ab 0x186420a817712a9) (w 0x5bc15189f500af 0x19601e80170026 0x2a02bc2a300ad 0xb8c02b40af80a6)) (q (w 0x5c01e8013015e 0xa84396403d80ca 0xf601e80578026 0xbd4151896d05e1) (w 0x37401740659222 0x194187402f87e6 0x4c00b803d00ae 0x83c4aa406582de))) (q (q (w 0x100a05bc91104c6 0xf400982a71476 0x19405b8aa5002e 0x4c15182a70806) (w 0x5e02b8017007a 0xe1400a83a907b5 0xf606d876b15e6 0x196044850d0091)) (q (w 0x19540c6844b0b2d 0xf41ed80930752 0x1dac0218af3070a 0x36c3cc82310a42) (w 0xf60b78013002e 0x19409285790151 0x1dac021803d0092 0x5c009852102de)))) (q (q (q (w 0x8f444680c4807b 0x1960b782a3127e 0x131c143859b1399 0xbcc03281330112) (w 0x2c118803d0ef6 0x14840b7876b0086 0x273a01ec013002e 0x150439640658546)) (q (w 0x2a4403281cf04f6 0xa7401e85ad01b2 0x14840b7876b0086 0x273201ec013002e) (w 0x16b4290804300ca 0x288415540658ed6 0x2a2c130822703b2 0x1e64290804300ca))) (q (q (w 0x19606d876b0b5a 0x24e0e781cd0a89 0x252c3d6887b0259 0x19428680050462) (w 0x36c3e385210086 0x1242002c1330ed6 0x2b415583f508f2 0x1402a81d90752)) (q (w 0x5bc3b580430016 0x36c3cc803d0a42 0x1602b8013002e 0x2202009c3ef0139) (w 0xfd40468a3b09ee 0x1cc0428b1b0046 0x6c0098017800a 0x4e0b780e102ce))))) (q (q (q (q (w 0x4c14683ef002d 0x5ac00d80e102de 0x127a009c0e102de 0x5bc2d687c700ea) (w 0x5e00980e1000a 0x2bbc2ea81850c1d 0xf60b785ac8037 0xfb41f2828709b9)) (q (w 0x114c1eb814d00b2 0xf424f8143002e 0x140b780e10026 0xccc1a740138012) (w 0x17402d8041000e 0x8c04840078012 0x5bc07d816f005a 0x5bc0888013000a))) (q (q (w 0x44a00bc013000a 0xba011c013000a 0x242338119028e 0x3fc05f8006805f) (w 0xbc3a9802d0426 0x5bc00b802301ba 0x5d2003c013000a 0x140b7800708ca)) (q (w 0x2b5438640078026 0x141fa834c802f 0x1e009800707de 0x8e0e3803302fd) (w 0x2400280070796 0x64449640078026 0x1a9c2eb879901ea 0x141e48317001e)))) (q (q (q (w 0x6c5434009800e 0xfd41b74013800a 0xbe00183d28037 0x8a01ec7df0662) (w 0x1415e4023830e 0x14011825f0087 0x3a435b40238086 0x64443c89bc8087)) (q (w 0x2240ed81d703b2 0x192c0128009002a 0x5bc05780231256 0x502004c007000a) (w 0x2412f8999011e 0x24ac00380050c96 0x26057802302de 0x59c06d81170025))) (q (q (w 0x2400781211012 0x260b780af0046 0xbbc45f8af71375 0x24ac004878b0c96) (w 0x140b780af0046 0x97c0a0400f800e 0x243c5864b001e 0x8c4958007000a)) (q (w 0x59a004c16f015e 0x12dc06d803503be 0x1c002816f0176 0x1e00480af0046) (w 0x127c00e81950131 0x2400382b3059e 0x5bc00280af0046 0x3840cd807c800b))))))))) (q (q (q (q (q (q (q (q (w 0x24a003ca090032 0x257401f400983b6 0x1c504819b0b5a 0x3e25984de800f) (w 0x1352009c19d0275 0x16fc57a40158746 0x5e28180168033 0x53a00ec1b31555)) (q (w 0x73c1b94023837e 0x8cc32e403f839a 0x108c16840558386 0xd141b081cc80af) (w 0x102c43e8ab280b3 0x15242a387a50b32 0x1f74020405b8842 0x1b40984065809e))) (q (q (w 0x12400d407d8dde 0x22c423f84a08037 0x1314337882300fa 0x1f639786ef0e62) (w 0x3e007807f06dd 0x1f41aa87391051 0x290408787270fa2 0x1bcc143804903d2)) (q (w 0x1cb413f80a5149a 0x204188407d927e 0x1bca040c3d7094a 0xff407e4085803e) (w 0x25a044c979102e 0xc3a046c00b000a 0x1cb40d8829f1322 0xe6410d85d1059a)))) (q (q (q (w 0x1a4421084af1612 0x1a043378727040e 0x1a2c0f684f30cfe 0x15041d4827a811f) (w 0x1cb404bc6f308ea 0x14c143808f07c2 0xe3c26587d0811f 0x23e345808f127e)) (q (w 0x16fc2cc81b51565 0x15242a38397072a 0x14c047409982ae 0x27626388dc811f) (w 0x23e029808f0d02 0x79c27940a5898a 0x2652056c053050e 0xd5c0db40b78986))) (q (q (w 0xaec41487c10142 0xb542b287a50ab2 0x20542a4854b042e 0x2dc37c89dd0172) (w 0x144433f86910842 0x1a0c056872d03ce 0x19bc10380530d0e 0x54c1438727014a)) (q (w 0x24fc04784c1011e 0x192047ca41011a 0x104198804f005e 0x1060298084805f) (w 0x104014c0290de5 0x1bca027c08f098e 0x14c018406582a2 0xec23240a1811e))))) (q (q (q (q (w 0x15a415b40a5811e 0x4fc30582950852 0x2904393803b149a 0x23c3968053066e) (w 0x10405081e1009e 0x23c01d8978815b 0x2dc02988e2816f 0xb5c14a40ad815a)) (q (w 0x15dc39681030a22 0x14c339860b0ba2 0x2b402784c50cde 0x23c05281bd0142) (w 0x15040588474809f 0x182c0848b08811f 0x277c4ae87868143 0x19bc34884210142))) (q (q (w 0x131c14384cb011e 0x19cc379872d0452 0x1a0433f804f0c4e 0x23e02981f10986) (w 0x8da052c3a701ad 0x23c45540ad88fa 0x22aa058c4c100a6 0x122c30540b793c6)) (q (w 0x19bc47285770392 0x7b433f84c50de6 0x1c9c45580b70d22 0x189c339867b0162) (w 0x23e027808f00a6 0x118a058c20714f1 0x124580404b8096 0x21a40b440b787da)))) (q (q (q (w 0x144c58081af02ce 0x47c27a855d087e 0x6ac14380a9099a 0x2e62bc866e8153) (w 0x163205dc22f03f1 0x8bc44f40bd845e 0x316117812a817f 0x19ba06cc22f03b9)) (q (w 0x1433e4025804a 0x37e1f0809681bb 0x236402984c70d11 0x23c0d385d10d02) (w 0x38e029804f0c4e 0xa1c396851101bd 0x7b206fc0e30926 0x2562074c0e30926))) (q (q (w 0x167c05a83b7041a 0xd4c2b385330b12 0x13f405880d10572 0xb5c0d185f10d06) (w 0x6743058109085e 0x38c34888db0d16 0x189c340800b011e 0x19fc0298673009e)) (q (w 0x2e02980df01d2 0x19ec33c808911c1 0x22405b86f28113 0x14c313868b098e) (w 0x1304396800b009e 0x6ac33c80868113 0x1cb4005804f0c4e 0x10a4312408780a6)))))) (q (q (q (q (q (w 0x19ec054867f0212 0x182c33982d70316 0x1a2c04386910062 0x13c31380890d12) (w 0x23e005872d00a6 0xadc33f84290141 0x21c348808f027a 0xc430586790ce6)) (q (w 0x13c02986270356 0x21e044872d0016 0x1a44058848b0cfd 0x130c288813d0cf6) (w 0x1cb40448689010e 0xc430586790ce6 0x13c02986270356 0x1c2f0400b8016))) (q (q (w 0x21e08e8078809f 0x3e00780810091 0x3ba044c1b301dd 0x68449b408f833e) (w 0x2961fa80a48143 0x150404b82850769 0x2060408160812f 0xef2054c00303f9)) (q (w 0x120424c40b1839a 0x2d6125823308fa 0x16fc05bc1b508b5 0x16c41cb83950b3e) (w 0x102a068c4d10b6e 0x151c3b9815b013e 0x1ae035810d0376 0x16642de8395016d)))) (q (q (q (w 0x23ec378836e813f 0xc3ef8070816f 0xc94143847509fe 0x25c34840df894a) (w 0x1a0434586890072 0x2c33a86730d06 0xa1c39682b700a6 0x1c201cc4c3098e)) (q (w 0x20c379803b007a 0x19cc34586890496 0xadc029800b0cea 0x130c263872d0072) (w 0x21403e4039815e 0xe402988dc807b 0xdba038c0530d02 0xe40a8407d8802))) (q (q (w 0x1cb4379804100e2 0x20e0dc876880e3 0x19d401c80530079 0x12201ec0530016) (w 0x14c1f6845f003e 0x1bcc01e80390e5a 0x25e2608070807b 0xf6029803d0c4d)) (q (w 0x5a011c3890045 0x5bc06e807901de 0x5e005872d007a 0x5c379800711d9) (w 0x14c34080390cf6 0x15c2bb8a78802f 0x19fc04b868906aa 0x1a0400b860b0082))))) (q (q (q (q (w 0x19cc005867500e2 0x2e02980390cf6 0x10400580390051 0x5e05b84748017) (w 0xac4005c5a90015 0xe624d800a8053 0x2a01ec1290015 0x49400540418236)) (q (w 0x15e090800a80a7 0x2a038c1150015 0xb1c00540978586 0x2de162800a815f) (w 0x9d206ec2cb0015 0xb9c00540e38052 0x3be171800a81d3 0x2a079c2790015))) (q (q (w 0x1e3c00540f585d6 0x3ee322800a81f3 0x2a07ec80f0015 0x23fc00540ff824e) (w 0x4262c9800a8207 0x2a086c5290015 0xa444e410f92d6 0x44631b800a8053)) (q (w 0x2a089c92b0015 0x2f40054115936a 0x45e53e800a817b 0x2a05fc0bf0015) (w 0xacc00541199592 0x4e009800a8237 0x2a062c0c50015 0x1f1400540a38146)))) (q (q (q (w 0x47e576800a823b 0x2a090c2930015 0x4bc005412391e6 0x49e1d5800a824b) (w 0x2a094c8750015 0x41c005412b84ca 0x4b6112800a820f 0x2a097c1df0015)) (q (w 0x22fc0054037806e 0x2ce059800a8263 0x2a012c0250015 0xd400541338f16) (w 0xa2424680928017 0xd8201ac3d703ee 0xf5c01a846b09c6 0x250a01ac2890aae))) (q (q (w 0xa2049ca79056e 0x943794029825e 0x1a4416f830a804b 0x4be33a80310c16) (w 0x114a00ec01d02fd 0x33e06380cf07da 0x19a09dc3ed0aa1 0x3b41b9814901e2)) (q (w 0x19e1f6886707ae 0x24c39680b90de6 0xe409d86f281e3 0x2e422f8413068a) (w 0x3c401e80930e5a 0x19205cc0930076 0x24c39680b9056e 0x71c044817e8127))))))) (q (q (q (q (q (q (w 0x2e64b884048113 0x242a012c0250125 0x45c4e040938842 0x15432440f1854a) (w 0xa7c0784055838a 0x4ee1ca81be81e3 0x8e209ec2d90611 0x166409fc023048e)) (q (w 0xf7404941418ada 0xd5427381d30b02 0x2bac38e409380da 0x9aa0a3c46d08de) (w 0x2840b44149885e 0x29a037c06f02da 0x1ec25b849f0332 0x4cc0b381690042))) (q (q (w 0x3bc006407b82de 0xa94022829f015e 0x1cc0b4400d82d2 0x16b2039c1a7008b) (w 0x69c46040a1834e 0x1160d48044814f 0x2be396800f0de5 0x1f4200ec01d00f1)) (q (w 0x1d2c2b68547145a 0x2a1c000802280f3 0x92c3e88295127e 0x1d2c2b9859f0ada) (w 0x14dc02a814712a6 0x1d2c2b685710e86 0xf2c01280af1292 0x4fc3484001866e)))) (q (q (q (w 0x8e34186810be2 0x24fc54387170281 0x29440118505052a 0x151c2ac856d0b32) (w 0x1b439f8a2d0a96 0x626080008047 0x1a44018881f0c15 0x1e4260833680ab)) (q (w 0x2aec2b64079804a 0x154526839d0c16 0xabc067881b0062 0xa543798079018e) (w 0x44a480af0e5a 0x123a000c08d12c2 0x20419b824b071e 0x1cb43e8802500da))) (q (q (w 0x33401140559292 0x120c0a089ea8047 0x1e651684490a8e 0xcb41ee820107b5) (w 0x1e4063809303a6 0x1a1c526842106aa 0x8c3218683003e 0x1c9c14a893f150e)) (q (w 0x1543e8802500da 0x1bcc4a483cb0002 0x204396402392c2 0x156012815f066e) (w 0x704186813d0489 0x2a742a3833d0ada 0xd54082890f0d96 0x7c018867f0c16))))) (q (q (q (q (w 0x15432186830d12 0x25243e8802500da 0x13ba02ac0230002 0x5ec4f78a330066) (w 0xce01282af0a0a 0xc433f89d30c15 0xcc3448691003e 0x25243e8802500da)) (q (w 0x8c0008a8700aa 0x64b0808d0de6 0x26c21e807706dd 0x4440b44023894a) (w 0x38410240338086 0xf5c05980ed022a 0x1843e1404380a6 0x940b680b701ba))) (q (q (w 0x43c0a2816880ab 0x204c026804702ca 0xf5c25e81f50182 0x13c277404780a6) (w 0x1dcc1dc8470809b 0xc243de856d09ca 0xd542108391009a 0x1c9c14a8a4d0a0a)) (q (w 0xee4188404f800a 0x15b41ee84e50ee6 0x1440f87570ffe 0x1744003860b0842) (w 0x1a4433f83550722 0x11c499804f0d12 0x1f44260808100a2 0x252400086f3127e)))) (q (q (q (w 0x158c06040079286 0x1cb2023c053021e 0x10c3794007800e 0x544003404f8002) (w 0x59a027c6f3009e 0x1160d4804501ce 0x604027c04f0e59 0xf7c0724077804a)) (q (w 0x14c42380470692 0x13c03b86f30242 0x639680070002 0x1cb40008065000d) (w 0x290a003c4c70003 0x13e20f84230252 0xb3429780ab03d5 0x24fc526804f0f26))) (q (q (w 0xf741f889490496 0x155c00180df03fa 0x9400084a508ea 0x1c14384e1066e) (w 0x1bcc00084c30e5a 0x19400e83ca80cb 0xcd4286844e803b 0xdcc4bb803900fe)) (q (w 0x1960f283d7024a 0x400382870de6 0xa6c0e880e280ef 0x16941a081f30912) (w 0x56c575810b0abe 0x151c2b0853702ae 0x1d2c32b856d0ae2 0x9427e80cd0a0a)))))) (q (q (q (q (q (w 0x101c0f14079895e 0x121c0ea882105b6 0x2d4575820308f6 0x171429b815702b6) (w 0x15b42b885470e86 0x94125830d095e 0x103203fc6830c86 0x55416d839b0856)) (q (w 0x63c2c3819700c6 0x121c0b983710f76 0x824242847b08fa 0x16fc29b80b515d6) (w 0x15c43a187730b8a 0x92c186856d0ade 0x1fc06480cb095e 0x1e432186830d0e))) (q (q (w 0x1c9c14a8a87149a 0x258401280010702 0x744a48337000e 0x426180770a12) (w 0x22427c401d8e5a 0x7600e80050796 0x79403bc461017d 0x1da03cc02500a6)) (q (w 0x13c41581011066 0x7f452683dd127e 0xc03c801701be 0x129423a80bd073a) (w 0x13e2618287004a 0x79406281830de5 0x74003802500a6 0x1340f140778002)))) (q (q (q (w 0x1bcc49f83990842 0x1c393804f052a 0x130c19b8077149a 0x944a48001003a) (w 0x13bc20f81e2809b 0x1414026808f108e 0x13c14a86f3004a 0x7426183371292)) (q (w 0x13600080070e4e 0x108409888eb03c5 0x13c14a893f0416 0x1dc52680070e4e) (w 0x400e84c3066e 0x1de02680251292 0x182c2b7841f0031 0x1dc018812f108e))) (q (q (w 0xcdc393824b009a 0x252402786f3052a 0x401280070986 0x6046872d003a) (w 0x4083800f0e59 0x944f18180800f 0x492003c0070002 0x25dc4d1850b094e)) (q (w 0xf5c22985510972 0x1cb40ae83ed02c6 0x144c4bb400f8de6 0x6609283d70aae) (w 0x274c519812b0c35 0x293449f85050722 0x6040038019052a 0x1c9c012806d050e))))) (q (q (q (q (w 0x763798001001e 0x1bcc143801902a1 0x1f44007801d0033 0x28cc095860a803b) (w 0x19fa026c39113a6 0x1a02026c04d010a 0x1a44344804d0032 0x1c00e89950cf6)) (q (w 0x3c01280010302 0x7f2003c72d12c2 0x11d41be800301d6 0x3a4297855b00ca) (w 0x131c14381250986 0x1c3968001020e 0x40401b861a8007 0x3e066886d04a2))) (q (q (w 0x11c41ee84e50725 0x28cc007839d12ee 0x18e437f83990842 0x14140928065095e) (w 0xa545438337127e 0x130c00187270de6 0x400384c7050e 0x186c25186fe801f)) (q (w 0x49403289770c72 0xa54543803b0a0a 0xc007814b0de6 0x400384c7050e) (w 0x25dc254867e801f 0x189c092806507da 0x182a00cc0310c16 0x760808105006e)))) (q (q (q (w 0xe7a01bc4210131 0x4ec1c9882b0766 0x56403481730b16 0xdc06380c900b6) (w 0xe642108a33003a 0x1a0c32184fd004a 0x764a786f3095e 0x6f42a789fb0ba1)) (q (w 0x182c2328595020a 0x1a0401880190076 0x1bcc032867f003a 0x17c434886890d16) (w 0x131c143800f0c4e 0x401285090986 0xe3968003000e 0x115c09684b50239))) (q (q (w 0xd7c25580150056 0x1cc4a54007894e 0x136c051812d0396 0x14c003812301fe) (w 0x130426380030026 0x2202003c001020e 0x3e373856b00e6 0x6ac02184c700e9)) (q (w 0x49c02240198002 0x131c08f80d90b9a 0x6ac0128053142e 0x2a00ec0b90002) (w 0x252c0d380f1071e 0x13042638003066e 0xa94008400b8002 0x252c0d38117053e)))))))) (q (q (q (q (q (q (w 0x131c260800b000e 0x1e39680010006 0x3c51981a70019 0x4943e885050722) (w 0x1c0008003050e 0x15ac0508a348017 0x2c02b87d10a0a 0xc0038287024a)) (q (w 0x82a005c93f0002 0x284519400d814e 0x15c282856b0732 0xcdc1438125001a) (w 0xc00584c3127e 0x1e37980070002 0x2e02380e90069 0x312003c0070e59))) (q (q (w 0x15fc4ff89370042 0x1bca006c001004a 0x1d2007c0010872 0x2e14381ab0016) (w 0x4cc0a18b070011 0x6ac08980190016 0x2e2004c00f0002 0x72005c00d00a6)) (q (w 0x40d581070026 0x4c005800f0012 0x40d58009020e 0x1e0018007001e) (w 0x2600384c10139 0x2e0d3811700bd 0xe6419b84c311b1 0x1a04086800b0ba2)))) (q (q (q (w 0xc00482870e5a 0x2600380010d02 0x1c0d5801f00e9 0x2e00080030012) (w 0x2c1c08b0701f5 0x240d580070226 0x23437980030002 0x29408a803e8003)) (q (w 0xe00083cf07ae 0x9415f815f0fa1 0x254c49f88dd066e 0x1bca003c4c1098e) (w 0x131c0a840038006 0x1cb400380030de6 0x41d480d68007 0xe0468002800f))) (q (q (w 0x31c06980ed0cf9 0xa1c09c84748013 0x4241bb84568017 0x2941b9803900b2) (w 0x5400083cf07ae 0x2e00582870de6 0xd4401784490fa1 0x13b425e8813065a)) (q (w 0x9400083f507ae 0x243798287002a 0x214001800b0082 0xfd4054801a8013) (w 0x150423a80f3002e 0x9c102400b8002 0x2540488219005a 0xdc03081010176))))) (q (q (q (q (w 0xcdc12580070e7e 0x40d6802509fa 0x21c42b6400780ba 0x1eec3a5839d02aa) (w 0x1c063829907aa 0x186c0f1802f059a 0x52421087d10e2e 0xa541c18505095e)) (q (w 0x1c9c49f8a4d0416 0xfd419b84e90496 0x2c4a480250002 0x243798509050e) (w 0xfd447d40078006 0x150423a813501e6 0x3608680010116 0x186c2618a6f0fa1))) (q (q (w 0xcfc519400f804a 0x1f440368391153a 0x108400080250092 0x130c008c0f5149a) (w 0xa5428289e1001e 0xaa4393893f149a 0x1c006810d0002 0x1bcc0048003050e)) (q (w 0x1d0c03580ac800f 0x1214243809f03aa 0x78c06882db05ba 0x92c3488421095e) (w 0x142427e868b0016 0x9433f86830c86 0x130c00d400d8d0e 0x42a080f3002e)))) (q (q (q (w 0x443f8860a801f 0x19fc01289950cf6 0xaa447b84c30de6 0x434006800f0d22) (w 0x19d43408689050e 0xc0008009000e 0x1e15e872d12c2 0x19a004c07d0001)) (q (w 0x10d4005400d807a 0xa1c39680230012 0x2004c0070006 0xe2005c0070106) (w 0x41e78373001a 0xc14380070de6 0x15b42a38aac8007 0x28c4018812f0c16))) (q (q (w 0x28cc52680630492 0x1c00589490006 0x258439680250012 0xe0038001010e) (w 0x141c08180f702d1 0x1e00080f90dba 0x2601c81cf0779 0x5bc03d8af30051)) (q (w 0x1b740378a628017 0x22006c0010232 0x1952004c05700a6 0x72a006c06f001a) (w 0x402a80dd01aa 0x14c3e6800f8072 0x4600086dd0342 0x1441ec8add0185)))))) (q (q (q (q (w 0x68406d811b07ea 0x4e00081190dba 0x4c004806f001d 0x131c00081190dba) (w 0x46401983370496 0xc00081a10dba 0x1cb4263894b004a 0x4c003867c8013)) (q (w 0x2c2003c0010342 0x4400382350266 0xcdc39680330496 0x40d086dd0232) (w 0x2414380250006 0x1b7400640098416 0x1b7419b80290002 0x5bc07c800b000a))) (q (q (w 0x252c00180010012 0xc00080090016 0xc003872c800b 0x24fa003c0050986) (w 0x142618007146e 0x6943b2804a800b 0x1e0008003000a 0x69409b80750de5)) (q (w 0x260008003000a 0x37404b80710605 0xe40e581d903b6 0x1c0048af30266) (w 0xc00281a501fa 0xa9c00040038002 0x19e2000c72d0006 0x436780010a0a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h91 h92 h95 h111 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1023,Z2268,(R Z3934 u115 115)⟩,⟨Z342,(R u18 Z1306 18),(R u59 Z2609 59),(R Z4041 u91 91)⟩,⟨Z618,Z1548,(R u63 (R u59 Z3031 59) 63),Z4128⟩,⟨Z786,Z1958,Z3680,Z786⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1113 82),Z2332,Z3959⟩,⟨(R u1 Z426 1),(R u92 Z1436 92),(R u119 Z2729 119),Z4060⟩,⟨Z658,(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),Z4148⟩,⟨Z808,Z2093,Z3763,Z808⟩⟩,⟨⟨(R u65 Z227 65),(R Z1176 u95 95),Z2368,Z3980⟩,⟨(R Z509 u66 66),Z1490,(R u127 (R u119 Z2834 119) 127),Z4082⟩,⟨Z707,(R u40 (R u34 Z1811 34) 40),Z3451,Z707⟩,⟨Z829,(R u98 Z2157 98),Z3875,Z829⟩⟩,⟨⟨Z300,Z1222,(R (R Z2484 u111 111) u128 128),Z4012⟩,⟨Z556,Z1527,(R (R Z2961 u123 123) u125 125),Z4105⟩,⟨Z755,Z1887,Z3572,Z755⟩,⟨(R u82 Z910 82),Z2241,(R Z3912 u115 115),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1039,(R (R Z2297 u47 47) u61 61),Z3942⟩,⟨Z349,(R u82 Z1323 82),Z2671,(R Z4045 u91 91)⟩,⟨Z628,(R (R (R Z1629 u28 28) u31 31) u64 64),Z3071,Z4133⟩,⟨Z790,(R u40 Z2013 40),Z3697,Z790⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),Z2339,Z3965⟩,⟨(R u65 Z446 65),(R u92 Z1440 92),(R u119 Z2739 119),Z4067⟩,⟨Z664,(R u98 Z1742 98),(R (R Z3225 u125 125) u128 128),(R Z4154 u115 115)⟩,⟨Z812,Z2106,Z3803,Z812⟩⟩,⟨⟨(R u65 Z237 65),Z1190,Z2374,Z3987⟩,⟨Z513,(R Z1498 u125 125),(R u127 (R u119 Z2847 119) 127),Z4086⟩,⟨Z718,(R u98 Z1839 98),Z3462,Z718⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,Z3896,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z314,Z1226,Z2488,Z4019⟩,⟨(R Z564 u91 91),Z1533,Z2992,Z4109⟩,⟨(R (R Z774 u95 95) u111 111),Z1900,Z3596,(R (R Z774 u95 95) u111 111)⟩,⟨Z935,Z2253,Z3917,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1069,Z2307,Z3948⟩,⟨(R Z401 u104 104),(R u82 Z1331 82),(R Z2696 u115 115),(R Z4049 u91 91)⟩,⟨Z645,(R u34 (R u1 Z1668 1) 34),(R u92 Z3112 92),Z4137⟩,⟨Z794,(R u40 Z2020 40),Z3738,Z794⟩⟩,⟨⟨Z184,Z1132,Z2356,Z3970⟩,⟨(R u65 Z452 65),Z1447,Z2776,Z4072⟩,⟨Z695,Z1777,Z3325,Z4161⟩,⟨Z817,(R u34 Z2119 34),Z3827,Z817⟩⟩,⟨⟨(R Z270 u2 2),Z1197,Z2378,Z3998⟩,⟨Z522,Z1503,(R (R Z2881 u55 55) u64 64),Z4093⟩,⟨Z723,Z1852,Z3488,Z723⟩,⟨(R u18 Z891 18),Z2211,(R Z3901 u91 91),(R u18 Z891 18)⟩⟩,⟨⟨Z330,Z1235,(R u34 (R u18 Z2561 18) 34),Z4030⟩,⟨(R u92 Z597 92),Z1538,Z2998,Z4115⟩,⟨Z778,(R u40 (R u34 Z1906 34) 40),Z3617,Z778⟩,⟨(R (R Z967 u91 91) u115 115),Z2257,(R Z3923 u91 91),(R (R Z967 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z3954⟩,⟨(R Z405 u104 104),(R u59 Z1361 59),(R (R Z2722 u55 55) u61 61),Z4055⟩,⟨Z652,(R u98 (R u65 Z1695 65) 98),Z3177,(R Z4142 u115 115)⟩,⟨Z804,(R u40 Z2031 40),Z3758,Z804⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1155 u31 31) u55 55),Z2362,(R Z3975 u115 115)⟩,⟨Z472,(R (R Z1471 u31 31) u61 61),Z2793,Z4077⟩,⟨Z703,(R Z1795 u115 115),Z3337,Z703⟩,⟨Z821,(R u98 Z2145 98),Z3848,Z821⟩⟩,⟨⟨Z282,Z1210,Z2435,(R Z4006 u115 115)⟩,⟨Z543,Z1512,Z2948,Z4100⟩,⟨(R (R Z748 u31 31) u47 47),Z1874,Z3540,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z902 82),(R (R Z2221 u111 111) u123 123),Z3906,(R u82 Z902 82)⟩⟩,⟨⟨Z334,Z1280,(R u98 (R u82 Z2587 82) 98),(R Z4037 u91 91)⟩,⟨(R u92 Z605 92),Z1542,(R u63 (R u59 Z3024 59) 63),Z4122⟩,⟨Z782,(R u98 Z1937 98),Z3632,Z782⟩,⟨(R u82 Z1008 82),Z2262,Z3929,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1027,Z2269,Z3935⟩,⟨Z343,(R u92 (R u82 Z1316 82) 92),(R u59 Z2614 59),(R Z4042 u91 91)⟩,⟨Z621,Z1552,(R u63 (R u59 Z3035 59) 63),Z4129⟩,⟨Z787,(R (R Z1984 u47 47) u55 55),Z3684,Z787⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1114 82),Z2333,Z3960⟩,⟨(R u65 Z437 65),(R u92 Z1437 92),(R u119 Z2730 119),Z4061⟩,⟨Z659,(R u98 Z1736 98),Z3222,Z4150⟩,⟨Z809,Z2096,Z3764,Z809⟩⟩,⟨⟨(R u65 Z231 65),Z1182,Z2369,(R Z3983 u91 91)⟩,⟨(R Z510 u66 66),(R (R Z1495 u95 95) u125 125),(R u127 (R u119 Z2840 119) 127),Z4083⟩,⟨Z709,(R u98 Z1827 98),Z3456,Z709⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2158 98),Z3879,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z308,Z1223,(R (R (R Z2485 u104 104) u111 111) u128 128),Z4014⟩,⟨(R Z559 u91 91),Z1528,(R (R Z2964 u123 123) u125 125),Z4106⟩,⟨Z761,Z1893,Z3589,Z761⟩,⟨(R u82 Z914 82),Z2242,Z3913,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1043,(R (R Z2299 u47 47) u61 61),(R Z3944 u91 91)⟩,⟨Z380,(R u92 (R u82 Z1325 82) 92),Z2690,(R Z4046 u91 91)⟩,⟨Z631,(R (R Z1630 u31 31) u64 64),(R u59 Z3073 59),Z4134⟩,⟨Z791,(R u40 Z2016 40),Z3706,Z791⟩⟩,⟨⟨Z139,(R u82 Z1121 82),Z2341,Z3966⟩,⟨(R u65 Z447 65),(R u92 (R Z1441 u91 91) 92),(R u119 Z2742 119),Z4068⟩,⟨Z666,(R u98 (R Z1745 u66 66) 98),(R (R Z3226 u125 125) u128 128),(R Z4155 u115 115)⟩,⟨Z813,Z2109,Z3806,Z813⟩⟩,⟨⟨(R u65 Z238 65),Z1191,Z2375,Z3988⟩,⟨Z517,(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2852 119) 127),Z4090⟩,⟨Z719,(R u98 Z1840 98),Z3464,Z719⟩,⟨(R u82 (R u65 Z862 65) 82),(R u59 Z2173 59),Z3897,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z317,Z1227,(R Z2537 u115 115),Z4022⟩,⟨Z592,Z1534,Z2994,Z4110⟩,⟨(R (R Z775 u95 95) u111 111),Z1901,Z3613,(R (R Z775 u95 95) u111 111)⟩,⟨Z936,Z2254,Z3918,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1070,Z2309,Z3949⟩,⟨(R Z402 u104 104),(R u82 Z1332 82),Z2700,Z4050⟩,⟨Z646,(R u98 (R u65 Z1689 65) 98),(R u92 Z3113 92),Z4139⟩,⟨Z795,(R u40 Z2021 40),Z3739,Z795⟩⟩,⟨⟨Z185,(R (R Z1151 u31 31) u55 55),Z2357,Z3971⟩,⟨Z455,Z1455,Z2787,(R Z4073 u115 115)⟩,⟨Z700,Z1781,Z3327,Z4164⟩,⟨Z818,(R u34 Z2125 34),Z3829,Z818⟩⟩,⟨⟨Z275,Z1199,Z2379,Z3999⟩,⟨Z531,Z1504,(R (R Z2911 u104 104) u128 128),Z4094⟩,⟨Z724,Z1860,Z3495,Z724⟩,⟨(R u18 Z894 18),(R (R Z2217 u111 111) u123 123),Z3902,(R u18 Z894 18)⟩⟩,⟨⟨Z331,Z1259,(R u98 (R u82 Z2577 82) 98),(R Z4034 u91 91)⟩,⟨(R u92 Z599 92),Z1539,Z3004,(R Z4118 u115 115)⟩,⟨Z779,(R u40 (R u34 Z1917 34) 40),Z3618,Z779⟩,⟨(R u18 Z974 18),Z2258,Z3925,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),(R Z3955 u115 115)⟩,⟨(R u1 Z408 1),(R (R Z1362 u28 28) u31 31),(R (R Z2724 u55 55) u61 61),Z4056⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),Z4144⟩,⟨Z805,(R u40 Z2033 40),Z3759,Z805⟩⟩,⟨⟨(R u1 Z211 1),(R u119 Z1159 119),Z2363,Z3976⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),Z2794,Z4078⟩,⟨Z704,(R Z1796 u115 115),Z3339,Z704⟩,⟨Z822,(R u98 Z2148 98),Z3866,Z822⟩⟩,⟨⟨Z287,Z1211,(R (R Z2458 u47 47) u64 64),Z4008⟩,⟨Z545,Z1513,Z2958,Z4102⟩,⟨(R (R Z749 u31 31) u47 47),Z1880,Z3543,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z903 82),(R (R Z2222 u111 111) u123 123),Z3908,(R u82 Z903 82)⟩⟩,⟨⟨Z335,(R Z1282 u91 91),(R u59 Z2596 59),(R Z4038 u91 91)⟩,⟨(R u92 Z607 92),Z1545,(R u63 (R u59 Z3025 59) 63),Z4124⟩,⟨Z783,(R u98 Z1938 98),Z3639,Z783⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2265,Z3930,(R u92 (R u82 Z1010 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1032,Z2273,Z3936⟩,⟨Z344,(R u82 Z1319 82),Z2653,(R Z4043 u91 91)⟩,⟨Z622,Z1606,(R u63 (R u59 Z3036 59) 63),Z4131⟩,⟨Z788,(R u119 Z2003 119),Z3688,Z788⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),Z2336,Z3962⟩,⟨(R u65 Z440 65),(R u92 Z1438 92),Z2733,Z4064⟩,⟨Z660,(R u98 Z1739 98),Z3223,Z4152⟩,⟨Z810,Z2102,Z3799,Z810⟩⟩,⟨⟨(R u65 Z232 65),Z1184,Z2370,(R Z3984 u91 91)⟩,⟨(R Z511 u66 66),(R (R Z1496 u95 95) u125 125),(R u127 (R u119 Z2841 119) 127),Z4084⟩,⟨Z713,(R u98 Z1828 98),Z3458,Z713⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2160 98),Z3881,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z309,Z1224,(R (R (R Z2486 u104 104) u111 111) u128 128),Z4016⟩,⟨(R Z561 u91 91),Z1529,Z2965,Z4107⟩,⟨(R Z772 u111 111),Z1894,Z3591,(R Z772 u111 111)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2250,Z3914,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1058,(R (R Z2300 u47 47) u61 61),Z3945⟩,⟨Z385,(R u92 (R u82 Z1328 82) 92),Z2691,(R Z4047 u91 91)⟩,⟨Z633,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u59 Z3074 59),(R Z4135 u115 115)⟩,⟨Z792,(R u40 Z2017 40),Z3733,Z792⟩⟩,⟨⟨Z172,Z1126,Z2343,Z3968⟩,⟨(R u65 Z449 65),(R u92 (R Z1442 u91 91) 92),(R Z2751 u125 125),Z4069⟩,⟨Z669,Z1746,(R (R Z3227 u125 125) u128 128),(R Z4156 u115 115)⟩,⟨Z814,Z2112,Z3816,Z814⟩⟩,⟨⟨(R u65 Z239 65),Z1192,Z2376,Z3992⟩,⟨Z518,Z1500,(R u119 (R Z2855 u115 115) 119),(R Z4091 u115 115)⟩,⟨Z720,(R u98 Z1841 98),Z3465,Z720⟩,⟨(R u82 (R u65 Z864 65) 82),Z2200,Z3899,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z320,Z1228,(R u34 (R u18 Z2557 18) 34),Z4025⟩,⟨Z593,Z1535,Z2995,Z4112⟩,⟨(R (R Z776 u95 95) u111 111),Z1903,Z3614,(R (R Z776 u95 95) u111 111)⟩,⟨Z949,Z2255,Z3919,Z949⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1072,Z2320,Z3951⟩,⟨(R Z403 u104 104),(R u59 Z1356 59),Z2710,Z4052⟩,⟨Z647,(R u98 (R u65 Z1692 65) 98),(R u92 Z3117 92),Z4140⟩,⟨Z796,(R u40 Z2025 40),Z3741,Z796⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1153 u31 31) u55 55),Z2358,Z3972⟩,⟨Z460,(R (R Z1469 u31 31) u61 61),Z2788,Z4074⟩,⟨Z701,Z1790,Z3328,Z4167⟩,⟨Z819,(R u34 Z2131 34),Z3830,Z819⟩⟩,⟨⟨Z276,Z1200,Z2380,Z4000⟩,⟨Z539,Z1507,Z2912,Z4096⟩,⟨Z735,Z1866,Z3496,Z735⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2219 u111 111) u123 123),Z3903,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z332,Z1260,(R u98 (R u82 Z2583 82) 98),(R Z4035 u91 91)⟩,⟨(R u92 Z601 92),Z1540,Z3017,Z4120⟩,⟨Z780,(R u40 (R u34 Z1918 34) 40),Z3619,Z780⟩,⟨(R u92 (R u82 Z998 82) 92),Z2259,Z3927,(R u92 (R u82 Z998 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1108 82),(R (R Z2328 u111 111) u125 125),Z3956⟩,⟨(R u1 Z417 1),(R u92 Z1432 92),(R (R Z2726 u55 55) u61 61),Z4058⟩,⟨Z656,(R u98 Z1731 98),(R (R Z3199 u61 61) u64 64),Z4145⟩,⟨Z806,Z2064,Z3761,Z806⟩⟩,⟨⟨(R u65 Z225 65),(R u119 Z1165 119),Z2364,Z3977⟩,⟨Z497,Z1478,Z2802,Z4079⟩,⟨Z705,(R u40 (R u34 Z1800 34) 40),Z3341,Z705⟩,⟨Z823,(R u98 Z2151 98),Z3873,Z823⟩⟩,⟨⟨Z288,Z1213,Z2474,Z4009⟩,⟨Z547,Z1515,(R (R Z2959 u123 123) u125 125),Z4103⟩,⟨Z751,Z1882,Z3553,Z751⟩,⟨(R u82 Z906 82),Z2223,Z3909,(R u82 Z906 82)⟩⟩,⟨⟨Z340,(R Z1285 u91 91),(R u59 Z2603 59),(R Z4039 u91 91)⟩,⟨(R u92 Z611 92),Z1546,(R u63 (R u59 Z3029 59) 63),Z4126⟩,⟨Z784,(R u98 Z1948 98),Z3641,Z784⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2266,Z3931,(R u92 (R u82 Z1011 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1038,Z2285,Z3940⟩,⟨Z347,(R u82 Z1322 82),Z2654,(R (R Z4044 u91 91) u115 115)⟩,⟨Z625,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u63 (R u59 Z3037 59) 63),Z4132⟩,⟨Z789,(R (R Z2006 u104 104) u111 111),Z3696,Z789⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1119 82),Z2338,(R Z3964 u91 91)⟩,⟨(R u65 Z443 65),(R u92 Z1439 92),(R u119 Z2738 119),Z4066⟩,⟨Z663,(R u98 Z1740 98),(R (R Z3224 u125 125) u128 128),(R Z4153 u115 115)⟩,⟨Z811,Z2103,Z3801,Z811⟩⟩,⟨⟨(R u65 Z233 65),Z1187,Z2371,Z3986⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R u127 (R u119 Z2846 119) 127),Z4085⟩,⟨Z715,(R u98 Z1829 98),Z3460,Z715⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2161 98),Z3895,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z310,Z1225,(R (R Z2487 u104 104) u128 128),(R Z4017 u91 91)⟩,⟨(R Z562 u91 91),Z1530,Z2989,(R Z4108 u115 115)⟩,⟨(R (R Z773 u95 95) u111 111),Z1898,Z3595,(R (R Z773 u95 95) u111 111)⟩,⟨Z924,Z2252,Z3916,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1063,(R (R Z2302 u47 47) u61 61),Z3946⟩,⟨Z400,(R u92 (R u82 Z1329 82) 92),Z2693,(R Z4048 u91 91)⟩,⟨Z634,(R (R Z1656 u95 95) u128 128),Z3111,Z4136⟩,⟨Z793,(R u40 Z2019 40),Z3735,Z793⟩⟩,⟨⟨Z176,Z1129,Z2345,Z3969⟩,⟨(R u65 Z450 65),(R u92 (R Z1444 u91 91) 92),Z2755,Z4070⟩,⟨Z694,Z1763,Z3317,(R Z4157 u115 115)⟩,⟨Z816,Z2115,Z3826,Z816⟩⟩,⟨⟨Z244,Z1196,Z2377,Z3994⟩,⟨Z519,Z1501,Z2859,(R Z4092 u115 115)⟩,⟨Z721,(R Z1850 u104 104),Z3467,Z721⟩,⟨(R u82 (R u65 Z866 65) 82),Z2205,Z3900,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z328,Z1230,(R u34 (R u18 Z2560 18) 34),(R Z4028 u115 115)⟩,⟨(R u92 Z594 92),Z1536,Z2997,Z4113⟩,⟨Z777,Z1905,Z3615,Z777⟩,⟨(R (R Z965 u91 91) u115 115),Z2256,Z3921,(R (R Z965 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1087 18),(R (R Z2323 u111 111) u125 125),Z3952⟩,⟨(R Z404 u104 104),(R u59 Z1357 59),(R (R Z2721 u55 55) u61 61),Z4053⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),(R (R Z3118 u123 123) u128 128),(R Z4141 u115 115)⟩,⟨Z797,(R u40 Z2028 40),Z3756,Z797⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1154 u31 31) u55 55),Z2359,Z3974⟩,⟨Z471,(R (R Z1470 u31 31) u61 61),Z2789,Z4075⟩,⟨Z702,(R Z1793 u115 115),Z3335,Z702⟩,⟨Z820,(R u34 Z2137 34),Z3831,Z820⟩⟩,⟨⟨Z277,Z1202,Z2381,(R Z4005 u115 115)⟩,⟨Z542,Z1510,Z2946,Z4098⟩,⟨(R (R Z747 u31 31) u47 47),Z1872,Z3536,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z901 82),(R Z2220 u123 123),Z3905,(R u82 Z901 82)⟩⟩,⟨⟨Z333,Z1268,(R u98 (R u82 Z2586 82) 98),(R Z4036 u91 91)⟩,⟨Z604,Z1541,(R u63 (R u59 Z3023 59) 63),Z4121⟩,⟨Z781,(R u98 Z1936 98),Z3620,Z781⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2261,Z3928,(R u92 (R u82 Z1007 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1109 82),Z2329,Z3957⟩,⟨(R u1 Z421 1),(R u92 Z1433 92),(R u119 Z2727 119),(R Z4059 u115 115)⟩,⟨Z657,(R u98 Z1732 98),(R (R Z3200 u61 61) u64 64),Z4146⟩,⟨Z807,Z2088,Z3762,Z807⟩⟩,⟨⟨(R u65 Z226 65),(R u119 Z1168 119),Z2367,Z3979⟩,⟨Z498,Z1479,Z2804,Z4080⟩,⟨Z706,(R u40 (R u34 Z1810 34) 40),Z3380,Z706⟩,⟨Z826,(R u98 Z2154 98),Z3874,Z826⟩⟩,⟨⟨Z293,Z1214,(R (R (R Z2482 u104 104) u111 111) u128 128),Z4010⟩,⟨Z551,Z1516,(R (R Z2960 u123 123) u125 125),Z4104⟩,⟨Z752,Z1886,Z3560,Z752⟩,⟨(R u82 Z909 82),Z2236,Z3911,(R u82 Z909 82)⟩⟩,⟨⟨Z341,(R u18 Z1297 18),(R u59 Z2608 59),(R Z4040 u91 91)⟩,⟨Z613,Z1547,(R u63 (R u59 Z3030 59) 63),(R Z4127 u115 115)⟩,⟨Z785,(R u98 Z1949 98),Z3661,Z785⟩,⟨(R u82 Z1012 82),Z2267,Z3933,(R u82 Z1012 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
