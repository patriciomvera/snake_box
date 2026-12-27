import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 113262180548666) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 58827831894059) (lf 13893157006) (lf 3490073)) (node (node (lf 6493974569610265067656) (lf 15436054630) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284441139) (lf 5973401685) (lf 3162439)) (node (lf 50029859659795) (lf 1531963) (lf 63229100089443) (lf 3506553)) (node (lf 88521357598865) (lf 12027736546106405347394) (lf 62129722695729) (lf 15369207836))) (node (node (node (lf 13490135177) (lf 15704342595) (lf 13490135177) (lf 13490135177)) (lf 7315234859) (lf 50033618214931) (lf 3162407)) (node (lf 99516339658901) (lf 3825639475) (lf 119311374647496) (lf 3490135)) (node (lf 51131384569883) (lf 102816283967642) (lf 2007269) (lf 3539327)) (node (lf 1482921) (lf 729161) (lf 2007157) (lf 15369224222))) (node (node (node (lf 112711552966797) (lf 14362124374) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 7852433491) (lf 3326257)) (node (lf 100615985504407) (lf 9002857885867424759956) (lf 120410617757850) (lf 3342691)) (node (lf 8117414157133615939724) (lf 4228341815) (lf 66527500755017) (lf 9664593936)) (node (lf 12282306727) (lf 99740291179273090748661770) (lf 1693419988130136120) (lf 917539))) (node (node (node (lf 13892722831) (lf 15435874405) (lf 13892722831) (lf 13892722831)) (lf 96768768655502) (lf 1761367) (lf 3391803)) (node (lf 119307280490633) (lf 100617260679318) (lf 778331) (lf 3441009)) (node (lf 87971601793174) (lf 614467) (lf 129207851638955) (lf 126454038577176)) (node (lf 11879653543) (lf 14832738507) (lf 3285391) (lf 11677925422)))) (node (node (node (node (lf 1630345) (lf 15369453626) (lf 1630345) (lf 1630345)) (lf 90068884478223274941366282) (lf 925775) (lf 3359007)) (node (node (lf 792721505079378056) (lf 15704490090) (lf 792721505079378056) (lf 792721505079378056)) (lf 63225878470707) (lf 5973401625) (lf 3195211)) (node (lf 85232590957988797898440714) (lf 11584834534455804051498) (lf 133606435250403) (lf 3375485)) (node (lf 10805813401) (lf 13893181639) (lf 64329148555347) (lf 133051376877596))) (node (node (node (lf 1812062219) (lf 1015875) (lf 1812062219) (lf 1812062219)) (lf 90673421238059478307651596) (lf 102158438002440724053245970) (lf 3424553)) (node (lf 116560313417877) (lf 7852204085) (lf 50033349713947) (lf 3490139)) (node (lf 86322065875085) (lf 68723570860061) (lf 1612345848116297766) (lf 9663963152)) (node (lf 1876149) (lf 14564270279) (lf 68727329415253) (lf 133051511095326))) (node (node (node (lf 17043571204107) (lf 14362214486) (lf 17043571204107) (lf 17043571204107)) (lf 34637904994319) (lf 6241820693) (lf 3424565)) (node (lf 118209782161559) (lf 31339772796951) (lf 8389369947) (lf 3457383)) (node (lf 18144022454295) (lf 4228309023) (lf 108807456308923179341512744) (lf 85772107743256)) (node (lf 127005875364007) (lf 129207314784459) (lf 68727329235005) (lf 100067235512366))) (node (node (node (lf 11745353871) (lf 917605) (lf 11745353871) (lf 11745353871)) (lf 62125695688745) (lf 12617996333166656897046) (lf 3522875)) (node (lf 7969714099905612644488) (lf 66524279136281) (lf 6376087639) (lf 3359091)) (node (lf 1318945) (lf 1679561) (lf 129207784521898) (lf 10201530392)) (node (lf 12416589993) (lf 14832738445) (lf 3449251) (lf 113261912113206)))) (node (node (node (node (lf 1368215) (lf 133053390143546) (lf 1368215) (lf 1368215)) (lf 129205167038635) (lf 925769) (lf 3490079)) (node (node (lf 3422724115) (lf 16241328242) (lf 3422724115) (lf 3422724115)) (lf 102816619602099) (lf 5973385241) (lf 3490127)) (node (lf 120409073901723) (lf 103916399648939) (lf 1876069) (lf 3473789)) (node (lf 319523) (lf 127008023109831) (lf 1666395641519816754) (lf 95668115193886))) (node (node (node (lf 5033385995) (lf 15369617486) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 133605361361107) (lf 3326251)) (node (lf 30238650343447) (lf 12685058227) (lf 12765570287405265141786) (lf 3408225)) (node (lf 121506572230797) (lf 11658900734476825231388) (lf 127008828350631) (lf 9664225296)) (node (lf 56628003282983) (lf 1663051) (lf 112434528969722038816768052) (lf 12214255651))) (node (node (node (lf 25840603750411) (lf 14630559834) (lf 25840603750411) (lf 25840603750411)) (lf 11142112670088899641358) (lf 16443416787) (lf 3473719)) (node (lf 14429905047) (lf 11437260579666835947542) (lf 8389369933) (lf 3391851)) (node (lf 86441664369572614550798358) (lf 12685025441) (lf 1925227) (lf 100065759117336)) (node (lf 1384489) (lf 128657491853515) (lf 1711436585126035516) (lf 117659421818926))) (node (node (node (lf 927837191354318991) (lf 983141) (lf 927837191354318991) (lf 927837191354318991)) (lf 11879702701) (lf 119311441649815) (lf 3350935)) (node (lf 7969822190145161560200) (lf 11511308765289616048152) (lf 6376054815) (lf 3539315)) (node (lf 2214846489) (lf 1876173) (lf 68726792478797) (lf 95667980976156)) (node (lf 15637749897) (lf 5302214671) (lf 3383707) (lf 15369420854)))) (node (node (node (node (lf 1188989885655154697) (lf 14362001475) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 128655344107691) (lf 50033618231379) (lf 3227941)) (node (lf 3422773267) (lf 102266796671155) (lf 8120901657) (lf 3342675)) (node (lf 119859250970779) (lf 103366643826858) (lf 958565) (lf 3408255)) (node (lf 434217) (lf 1646665) (lf 134156727894226) (lf 113260301500446))) (node (node (node (lf 9887797121271134814221) (lf 133054732320846) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12684992653) (lf 133055538430163) (lf 3457327)) (node (lf 47830836371475) (lf 12416622741) (lf 120960977617098) (lf 3514795)) (node (lf 121508719730837) (lf 103916399599773) (lf 127008761233574) (lf 9664503824)) (node (lf 10847144912192706764834) (lf 58829979639883) (lf 66528306077753) (lf 14630469667))) (node (node (node (lf 9961593097067841052682) (lf 14630649946) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 97318524477583) (lf 14564368533) (lf 3277113)) (node (lf 84628054252200188107210772) (lf 101717107957911) (lf 121510733389981) (lf 3309933)) (node (lf 88521357615255) (lf 1515681) (lf 1630362445917470762) (lf 117657945423896)) (node (lf 3825606697) (lf 7315497035) (lf 3187075) (lf 126455514972206))) (node (node (node (lf 79724190736521) (lf 128658296356966) (lf 79724190736521) (lf 79724190736521)) (lf 11879686289) (lf 118761685926038) (lf 3227973)) (node (lf 32437673631771) (lf 101717107875993) (lf 761889) (lf 3408249)) (node (lf 2214797329) (lf 47834058006599) (lf 110016382146554406048989228) (lf 113260167282716)) (node (lf 25841543503883) (lf 13893189830) (lf 3211535) (lf 133053121708086))))) (node (node (node (node (node (lf 1171593) (lf 117660227125306) (lf 1171593) (lf 1171593)) (lf 58827026554891) (lf 113813011087502) (lf 3522841)) (node (node (lf 720655664502898824) (lf 15704391786) (lf 720655664502898824) (lf 720655664502898824)) (lf 63225610018867) (lf 66526426882133) (lf 3211591)) (node (lf 32437673615371) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3539321)) (node (lf 10805829785) (lf 12027736550504451858498) (lf 7584161841) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 917571) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 63227757748243) (lf 3211559)) (node (lf 117108525703317) (lf 4094074931) (lf 119311240331416) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 1892455) (lf 83572547584016)) (node (lf 1876137) (lf 860233) (lf 68727597867123) (lf 126454441230366))) (node (node (node (lf 112161729937549) (lf 15369683030) (lf 112161729937549) (lf 112161729937549)) (lf 26941189349415) (lf 6241853525) (lf 3162419)) (node (lf 118208171548823) (lf 1499191) (lf 1810525) (lf 3359079)) (node (lf 8117414155484147122316) (lf 4228341807) (lf 66527500754985) (lf 133050571571216)) (node (lf 127005875314855) (lf 99740291233316286277107722) (lf 1693419987324829752) (lf 16241279011))) (node (node (node (lf 96217938927759) (lf 15436914790) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 48934106587207) (lf 3440955)) (node (lf 119309428007061) (lf 1515577) (lf 778327) (lf 3457393)) (node (lf 87971601793166) (lf 680003) (lf 129758144512202) (lf 128653061865496)) (node (lf 12416524455) (lf 15906480331) (lf 3293443) (lf 11677958190)))) (node (node (node (node (lf 1237135) (lf 126456320278586) (lf 1237135) (lf 1237135)) (lf 90068884532266470469812234) (lf 647185) (lf 3408159)) (node (node (lf 792721505079361672) (lf 16241279088) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225610002451) (lf 66526426882121) (lf 3244363)) (node (lf 102815008792731) (lf 11584834534455804051482) (lf 128658297356515) (lf 3391869)) (node (lf 10805813393) (lf 127008023060679) (lf 64329148424243) (lf 10469965852))) (node (node (node (lf 2885804043) (lf 117661569302606) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 102158438020455122562727954) (lf 3162411)) (node (lf 1237015) (lf 7852236853) (lf 12765570287955625001034) (lf 3244381)) (node (lf 103914386186389) (lf 68723570810909) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 125356406571176) (lf 15638012103) (lf 68727329415221) (lf 10604183582))) (node (node (node (lf 25840603766799) (lf 133055269191766) (lf 25840603766799) (lf 25840603766799)) (lf 25841409253391) (lf 7852433429) (lf 3359031)) (node (lf 12282224791) (lf 31339772698647) (lf 6241869853) (lf 3178857)) (node (lf 18144022454287) (lf 4228243487) (lf 128108541542600) (lf 86871619387416)) (node (lf 15503581351) (lf 129207314800843) (lf 1711436585663037532) (lf 102266258800686))) (node (node (node (lf 13892837519) (lf 1876080) (lf 13892837519) (lf 13892837519)) (lf 62125695688721) (lf 12617996333166656798742) (lf 3178813)) (node (lf 7969822190145161576596) (lf 66524279119897) (lf 6376087631) (lf 3391859)) (node (lf 18144022470681) (lf 1745097) (lf 1941613) (lf 10201563160)) (node (lf 11879653513) (lf 15906480269) (lf 3482023) (lf 117659958689846)))) (node (node (node (node (lf 1630359) (lf 12483231802) (lf 1630359) (lf 1630359)) (lf 129205167055019) (lf 598033) (lf 3522847)) (node (node (lf 1812127763) (lf 16241361010) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 66526426865689) (lf 3162451)) (node (lf 102265185861787) (lf 103916399648923) (lf 827491) (lf 3506557)) (node (lf 352291) (lf 14430101703) (lf 1666395641519685682) (lf 100066161770526))) (node (node (node (lf 5033517067) (lf 126457662455886) (lf 5033517067) (lf 5033517067)) (lf 12685025453) (lf 133605361377491) (lf 3457325)) (node (lf 47830836387863) (lf 12148170901) (lf 121510733439179) (lf 3440993)) (node (lf 103914654638221) (lf 12685107381) (lf 127558852821190) (lf 113259361976336)) (node (lf 56628540153895) (lf 50033081294923) (lf 112434676543674628493180980) (lf 12482723875))) (node (node (node (lf 43432789794827) (lf 15369715802) (lf 43432789794827) (lf 43432789794827)) (lf 11142112669538808283150) (lf 14295916693) (lf 3506487)) (node (lf 1253401) (lf 11437260579666835849238) (lf 8389369885) (lf 3441003)) (node (lf 86441664369572614550798350) (lf 1548465) (lf 59930565173323) (lf 102264782405656)) (node (lf 3288670247) (lf 1679437) (lf 778303) (lf 119858445107246))) (node (node (node (lf 1187857) (lf 1876088) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 118211661586583) (lf 3547567)) (node (lf 1269787) (lf 12416639157) (lf 6375989279) (lf 3309941)) (node (lf 2214846481) (lf 1876181) (lf 68726792478765) (lf 100066027552796)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 3211529) (lf 126456051843126)))) (node (node (node (node (lf 10268844169) (lf 14630469699) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 63228026200147) (lf 3260709)) (node (lf 5570256915) (lf 133053122248883) (lf 66526426767385) (lf 3359063)) (node (lf 1286173) (lf 103366643826842) (lf 1876195) (lf 3441023)) (node (lf 434221) (lf 598087) (lf 134156727894194) (lf 117658348077086))) (node (node (node (lf 95118293082253) (lf 13825409102) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 1744981) (lf 3522863)) (node (lf 47832446984211) (lf 16443187381) (lf 120960977617050) (lf 3539297)) (node (lf 6936696433977169445004) (lf 12685058205) (lf 1908841) (lf 15369109520)) (node (lf 100617059377319) (lf 50033081278475) (lf 66527500640313) (lf 1876003))) (node (node (node (lf 9961593105863934074890) (lf 133055537627226) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 792729753094504590) (lf 16443482325) (lf 3309881)) (node (lf 84628054252200188107210760) (lf 101167352135846) (lf 121510666338508) (lf 3285391)) (node (lf 88521357615247) (lf 1450145) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 7046832169) (lf 761933) (lf 3195139) (lf 128654538260526))) (node (node (node (lf 97316511015053) (lf 15435956326) (lf 97316511015053) (lf 97316511015053)) (lf 11879653521) (lf 118761685827734) (lf 3260741)) (node (lf 50029859676187) (lf 12416622745) (lf 729121) (lf 3424633)) (node (lf 88521357631641) (lf 56630687899719) (lf 130307900154029) (lf 117658213859356)) (node (lf 58827026571307) (lf 113813011087502) (lf 3244303) (lf 12214796342))))) (node (node (node (node (node (lf 1237129) (lf 119859250413626) (lf 1237129) (lf 1237129)) (lf 58827831861259) (lf 647245) (lf 3244315)) (node (node (lf 792713258540826760) (lf 133056611369066) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225878454323) (lf 5973401673) (lf 3342663)) (node (lf 50029859659787) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 10805829777) (lf 118211393167559) (lf 1657386792527921200) (lf 128653330300956))) (node (node (node (lf 110511187435657) (lf 16241279043) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 63228026183699) (lf 3309863)) (node (lf 117110136316053) (lf 7852171315) (lf 1794139) (lf 3391835)) (node (lf 85837127663781805736280076) (lf 68723570860085) (lf 57731273482279) (lf 85771570872336)) (node (lf 1482925) (lf 598025) (lf 66528306159701) (lf 128653464518686))) (node (node (node (lf 112161730035853) (lf 126458199326806) (lf 112161730035853) (lf 112161730035853)) (lf 34637904994347) (lf 7852466261) (lf 3277107)) (node (lf 12282175639) (lf 34638441930803) (lf 6241869909) (lf 3408231)) (node (lf 8117414157133615890572) (lf 4228341791) (lf 66528037642313) (lf 9664659472)) (node (lf 15503532199) (lf 120410416455883) (lf 68727329366109) (lf 983075))) (node (node (node (lf 113810124972175) (lf 15704342629) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 48934106587159) (lf 3473723)) (node (lf 119309428007049) (lf 66524279136309) (lf 778319) (lf 3482023)) (node (lf 87971601760398) (lf 811075) (lf 129758144512170) (lf 10201464856)) (node (lf 11342766217) (lf 13758980237) (lf 3326211) (lf 102266795671606)))) (node (node (node (node (lf 1368207) (lf 128655343566906) (lf 1368207) (lf 1368207)) (lf 102816082665643) (lf 7583948817) (lf 3440927)) (node (node (lf 1543675923) (lf 983152) (lf 1543675923) (lf 1543675923)) (lf 92484965266054652776169490) (lf 66526426882073) (lf 3342667)) (node (lf 120407194837147) (lf 11584834534455803985946) (lf 133056343867619) (lf 3416479)) (node (lf 10805780625) (lf 14430052551) (lf 63228563054643) (lf 10469998620))) (node (node (node (lf 5033287691) (lf 119860592590926) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 120410953392339) (lf 3244331)) (node (lf 17044108140563) (lf 93091568025198314593337364) (lf 12765570287955625000986) (lf 3318163)) (node (lf 121506572230805) (lf 68723570745373) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 1368103) (lf 15638143177) (lf 68727597867093) (lf 10604216350))) (node (node (node (lf 43432789811215) (lf 14362280022) (lf 43432789811215) (lf 43432789811215)) (lf 11142112670088899674150) (lf 14564368595) (lf 3408183)) (node (lf 14429708439) (lf 30239992635415) (lf 68725718605853) (lf 3309929)) (node (lf 18144022421519) (lf 12685090977) (lf 1049465172316979368) (lf 10200834072)) (node (lf 15503646887) (lf 119860593524939) (lf 1711436585663037500) (lf 11677491246))) (node (node (node (lf 13892968591) (lf 16241279077) (lf 13892968591) (lf 13892968591)) (lf 11215841098488869093392) (lf 12617996332616565440534) (lf 3244349)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 6376087583) (lf 3424627)) (node (lf 18144022470673) (lf 1876169) (lf 68727060930667) (lf 86871887822876)) (node (lf 15637815465) (lf 1695823) (lf 3514795) (lf 119858981978166)))) (node (node (node (node (lf 1630375) (lf 12483264570) (lf 1630375) (lf 1630375)) (lf 102266259734699) (lf 925713) (lf 3178789)) (node (node (lf 3422740499) (lf 1015928) (lf 3422740499) (lf 3422740499)) (lf 133603213615283) (lf 8120901705) (lf 3277139)) (node (lf 119857371906203) (lf 103916399583387) (lf 860261) (lf 3359103)) (node (lf 417827) (lf 15503843527) (lf 1666395090623021106) (lf 102265185058846))) (node (node (node (lf 80396297311661228071944203) (lf 128656685744206) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11879686285) (lf 119861130461395) (lf 3408175)) (node (lf 47832447000599) (lf 16443154611) (lf 121510733439131) (lf 3473761)) (node (lf 103914386137229) (lf 12685107373) (lf 127558852821158) (lf 117657408552976)) (node (lf 56628540203047) (lf 58829174317131) (lf 134706483601589) (lf 13825064995))) (node (node (node (lf 43433863536651) (lf 126458467762266) (lf 43433863536651) (lf 43433863536651)) (lf 97318524510375) (lf 14832836821) (lf 3522871)) (node (lf 31338296188951) (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3457387)) (node (lf 86441664369572614550765582) (lf 1548449) (lf 59930564976683) (lf 10201096216)) (node (lf 3825541159) (lf 630859) (lf 25636356158) (lf 11677769774))) (node (node (node (lf 2214731791) (lf 1015909) (lf 2214731791) (lf 2214731791)) (lf 97318524493969) (lf 118761685926086) (lf 3178821)) (node (lf 17044376608787) (lf 12416639145) (lf 761945) (lf 3252619)) (node (lf 2214830105) (lf 125358554317000) (lf 68727060930637) (lf 102265050841116)) (node (lf 1400875) (lf 43435743043599) (lf 3490059) (lf 128655075131446)))) (node (node (node (node (lf 11342585993) (lf 1876035) (lf 11342585993) (lf 11342585993)) (lf 3288703019) (lf 63227623530515) (lf 3309861)) (node (lf 1220629) (lf 133053390684339) (lf 119311441764505) (lf 3424599)) (node (lf 33537319477275) (lf 103366643761306) (lf 1908965) (lf 3473791)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 134156727763122) (lf 119857371365406))) (node (node (node (lf 112710479126669) (lf 13825441870) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 5973385299) (lf 3178801)) (node (lf 47832447049751) (lf 12685058197) (lf 120960977551514) (lf 3162467)) (node (lf 8117288054694580748428) (lf 12684992669) (lf 66528037642343) (lf 126453501706256)) (node (lf 11745435815) (lf 58829979607051) (lf 1693419988130267224) (lf 15435874339))) (node (node (node (lf 10671497359) (lf 14630715482) (lf 10671497359) (lf 10671497359)) (lf 96768768688294) (lf 14832803989) (lf 3326265)) (node (lf 119307280507017) (lf 101167352135830) (lf 121510666338460) (lf 3375473)) (node (lf 88521357582479) (lf 103366442483872) (lf 1630361895557480490) (lf 10201374744)) (node (lf 7046897705) (lf 893005) (lf 3227907) (lf 11677859886))) (node (node (node (lf 97316511015049) (lf 133056342933606) (lf 97316511015049) (lf 97316511015049)) (lf 797232803100295312) (lf 118211594469526) (lf 3293509)) (node (lf 50031738724379) (lf 12416524441) (lf 1585318752055656480) (lf 3449251)) (node (lf 88521357631633) (lf 56630687948871) (lf 130307430383788) (lf 119857237147676)) (node (lf 58827831877675) (lf 113813011087502) (lf 3178773) (lf 12214829110))))) (node (node (node (node (node (lf 1368201) (lf 12483076154) (lf 1368201) (lf 1368201)) (lf 90067113590792198824411146) (lf 647241) (lf 3490077)) (node (node (lf 792721505079378060) (lf 15704457322) (lf 792721505079378060) (lf 792721505079378060)) (lf 32439284424723) (lf 8120901719) (lf 3162443)) (node (lf 50031738740763) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 88521223381137) (lf 127007486189767) (lf 1990771) (lf 10469900316))) (node (node (node (lf 1006739467) (lf 983107) (lf 1006739467) (lf 1006739467)) (lf 7315365933) (lf 102157552558725185994768402) (lf 3326247)) (node (lf 116560313385109) (lf 4094107701) (lf 51133398278171) (lf 3440987)) (node (lf 121506840682651) (lf 68723570860077) (lf 1612345848116297798) (lf 86871082516496)) (node (lf 1876141) (lf 7047159881) (lf 66528306159669) (lf 10604118046))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 34637904994343) (lf 7852499029) (lf 3309875)) (node (lf 14429659287) (lf 31339772796967) (lf 6241869901) (lf 3424615)) (node (lf 1302559) (lf 4228309039) (lf 66528037642281) (lf 9664692240)) (node (lf 12282355879) (lf 129206509478091) (lf 68727329366077) (lf 1015843))) (node (node (node (lf 113811198713999) (lf 15705350250) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688749) (lf 12617996333166656897094) (lf 3506491)) (node (lf 6789122479188201341064) (lf 66524279136297) (lf 778271) (lf 3539313)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 129758144315562) (lf 133051108442136)) (node (lf 15637749927) (lf 15906611405) (lf 3350935) (lf 12214362166)))) (node (node (node (node (lf 1630351) (lf 12483166266) (lf 1630351) (lf 1630351)) (lf 129204361732267) (lf 925773) (lf 3473695)) (node (node (lf 1812111379) (lf 1015920) (lf 1812111379) (lf 1812111379)) (lf 92487031319405306755432466) (lf 8120901717) (lf 3457359)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 133056612303075) (lf 3441021)) (node (lf 725166411895472272) (lf 15503794375) (lf 1666395641519816786) (lf 10603487262))) (node (node (node (lf 2885902347) (lf 13825253454) (lf 2885902347) (lf 2885902347)) (lf 11611234445) (lf 133605092925651) (lf 3309867)) (node (lf 30238247673875) (lf 12416622771) (lf 12765570287955624935450) (lf 3375457)) (node (lf 103914386186381) (lf 11658617006051033448476) (lf 128108608413863) (lf 102264245534736)) (node (lf 30239724216359) (lf 15638012041) (lf 68727597867061) (lf 11677319203))) (node (node (node (lf 43433863553039) (lf 14362312790) (lf 43433863553039) (lf 43433863553039)) (lf 11142112670088899674126) (lf 14832804051) (lf 3424567)) (node (lf 118209782210711) (lf 11437260579666835947558) (lf 8389369941) (lf 3359083)) (node (lf 17044242358287) (lf 1548473) (lf 128108407095464) (lf 95667712540696)) (node (lf 1035927981531660455) (lf 128656686547147) (lf 1711436585662906428) (lf 113261375242286))) (node (node (node (lf 113811198828687) (lf 16242221170) (lf 113811198828687) (lf 113811198828687)) (lf 11216124826914660876304) (lf 119311441748167) (lf 3309885)) (node (lf 7969822190145161576584) (lf 11511025036863824265240) (lf 6376054863) (lf 3473779)) (node (lf 2214846493) (lf 1745101) (lf 62129722712109) (lf 10469269532)) (node (lf 15637881001) (lf 5302214727) (lf 3547567) (lf 12214640694)))) (node (node (node (node (lf 891803995751956616) (lf 13825065027) (lf 891803995751956616) (lf 891803995751956616)) (lf 128654538801323) (lf 1728595) (lf 3195173)) (node (lf 5570224147) (lf 133603213631667) (lf 5973286937) (lf 3293523)) (node (lf 119859250954395) (lf 102816351084699) (lf 893029) (lf 3383707)) (node (lf 811043) (lf 15503909063) (lf 133605898215603) (lf 10603749406))) (node (node (node (lf 9887797112474236461066) (lf 13825343566) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 15906250925) (lf 133055269994707) (lf 3440943)) (node (lf 30238650327059) (lf 12685090997) (lf 120410684874907) (lf 3490145)) (node (lf 121506572181645) (lf 12685107357) (lf 127558852591782) (lf 119856431841296)) (node (lf 10847144907794660253730) (lf 58829979623499) (lf 134705476960436) (lf 14362001443))) (node (node (node (lf 43433863667727) (lf 128657491050586) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510351) (lf 16443449557) (lf 3211577)) (node (lf 48932092911641) (lf 101717107957927) (lf 121510733455517) (lf 3539307)) (node (lf 86441664369572064459407374) (lf 1515697) (lf 1630362445917470794) (lf 113259898847256)) (node (lf 7046766631) (lf 6241755211) (lf 3162371) (lf 15369355310))) (node (node (node (lf 3288604689) (lf 1876092) (lf 3288604689) (lf 3288604689)) (lf 11879702673) (lf 972895731106496662) (lf 3195205)) (node (lf 17044376608779) (lf 12416639129) (lf 6241853473) (lf 3375481)) (node (lf 2214830097) (lf 1630279) (lf 68727060930605) (lf 10469531676)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 3326221) (lf 12214730806)))) (node (node (node (node (lf 11342651529) (lf 15435874371) (lf 11342651529) (lf 11342651529)) (lf 4094009387) (lf 63228026216531) (lf 3326245)) (node (lf 10182981059645553156114) (lf 1482805) (lf 119311441666201) (lf 3473751)) (node (lf 51129505521691) (lf 846779546229620890) (lf 1941733) (lf 3506559)) (node (lf 1417385) (lf 7047028807) (lf 133605831098546) (lf 10604027934))) (node (node (node (lf 112711552868493) (lf 119861129461846) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488486540) (lf 6241820755) (lf 3211569)) (node (lf 10671562903) (lf 16443154581) (lf 990912328639266970) (lf 3309923)) (node (lf 8117414157133615939732) (lf 851282596235411612) (lf 62129454243881) (lf 128652524994576)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 1693419988130267192) (lf 15704342563))) (node (node (node (lf 11745239183) (lf 14630748250) (lf 11745239183) (lf 11745239183)) (lf 96768768688270) (lf 16443416725) (lf 3359035)) (node (lf 101715094446217) (lf 101167352037526) (lf 121510666272924) (lf 3408241)) (node (lf 720663361889681550) (lf 581699) (lf 130307900334283) (lf 15369175064)) (node (lf 89464347826477860678582280) (lf 630797) (lf 3260675) (lf 133052584837166))) (node (node (node (lf 97316510998665) (lf 15436021862) (lf 97316510998665) (lf 97316510998665)) (lf 1466419) (lf 1777753) (lf 3342661)) (node (lf 32437673615379) (lf 833265998702641304) (lf 1859683) (lf 3473785)) (node (lf 10805829789) (lf 12027664488512367419458) (lf 7584194665) (lf 10469810204)) (node (lf 32438747488267) (lf 13893189774) (lf 3375385) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ea44bc43308e9 0x149a44cc88d0812 0x14a244dc35f06ca 0x93a44ec191032e) (w 0x1c5c361489f8096 0x182638b86089143 0x1b1c451c6fd0c6d 0x14f424c8760914b)) (q (w 0x223424c8764914f 0x22ae03383fe9153 0x1bea456c0f30635 0x1bf437048af8dfa) (w 0x2c20048b18df6 0x22d628485329167 0x1aca45bc49f06e9 0x16f245cc6fb0dfa))) (q (q (w 0x41c40548bb8a7a 0x182435748bd90aa 0x1752460c155117f 0x18442f688c38e3e) (w 0x1752463c155118b 0x1bdc464c5f10e2a 0x233638b86f69197 0x1c52467c04707fd)) (q (w 0x1c562ea86af0e2e 0x149c468c8a10ded 0x197a469c53d1176 0x105439e465f8e2e) (w 0x105439348d590f6 0x187246cc7a711af 0xd9c0ce867d0d5a 0x237646585c091b7)))) (q (q (q (w 0x14b446fc5eb0d91 0x238e46588ba91c3 0x12e2325c8cd0c95 0x232c2df48cd8796) (w 0x23961bb83f89197 0x153a473c39107f1 0x10cc25c48e983ce 0x23b6459847c91d7)) (q (w 0x184a477c3c707fd 0x18420046138bde 0x23ce109826291e3 0x1d1247ac1b50499) (w 0xa5c16e48f7882a 0x23ee0e382de91f3 0x100247ec41510b1 0xa5c18c48ff801a))) (q (q (w 0x216426587869203 0x24161bb84009207 0x194200490780ce 0x242e02389049213) (w 0x11ea486c0ab05b9 0x138c41f490f818e 0x41c0a9491189c2 0x1384273879c9227)) (q (w 0x245e100824e922b 0x190a48cc1cb0a6d 0x33c0b346438e0a 0xeac297854c9237) (w 0x153615d85b68a5f 0x24762d783250b99 0x247e13485470b09 0x14f42e188b10b09))))) (q (q (q (q (w 0xabc14c48b18ada 0x248e1ac81649243 0x1df43bc83cb0f09 0x249e0e48534924b) (w 0x24a6385870d0d61 0x58a495c0c302c9 0x17c4384492d80de 0x24c635c86b6925f)) (q (w 0x1a42347c6e50d1d 0x17a432746918d72 0x24ce1a087948bd3 0x1abc351c7170d45) (w 0x24de2f68666926b 0x182c49cc70d0cc1 0x24de49b86a89277 0x22da38dc71b0ba9))) (q (q (w 0x17ac31c48b7893a 0x24fe27187d0927b 0x25063cc84f11055 0x250427984ef0f35) (w 0x250613f830a89df 0xb4c4a1c5ed0ca5 0x1bf434e49458c22 0x1a6a4a3c60d0d3b)) (q (w 0x17a4306469b8e2e 0x252e372871c9293 0x94431cc5d50c72 0x18ee2f7863a929b) (w 0x253e3f584870ff5 0x18424a8c70d0e15 0x1c1c30b45ed8bda 0x6aa308c19d0cae)))) (q (q (q (w 0x1784322495384e2 0x6aa2f0c61b051e 0x19d41b3461b9086 0x255e43b81aa92ab) (w 0x179e0ce85e70c3d 0x187e28d85210b35 0x200a4acc11102cd 0x84c2b3495b89c6)) (q (w 0x257e037816692bb 0x10024b0c70d0d49 0xe1420049638722 0x193e451864e92cb) (w 0xaf422e81390151 0x1e441a287ca8273 0xd2c1a187949147 0x72413148a39146))) (q (q (w 0x25a629e852a92cf 0x25ae27184e70f35 0x1ea44b6c5010f49 0x25c615980a892df) (w 0x25ce28d85210b31 0xc6238fc6b90e3d 0x1b8a4bac3330522 0x121c3f046e38bd6)) (q (w 0x8ec2b349778fa2 0x168c2e04979845a 0x25f638b86ce92f7 0xe54200497f8dee) (w 0xca4100830c9303 0x67c0d282fe9307 0xec420b84c0930b 0x1bb637e86ec930f)))))) (q (q (q (q (q (w 0x10024c4c7170dd1 0x1b4200498b8726 0x5824c7c393131b 0x5a0bdc0c302f6) (w 0x105439b49918726 0x6d442a499390b2 0x262436e49958fda 0x1bac386864c932f)) (q (w 0x1ba649786e88c9b 0x2122497c6f70b85 0x4c2004999882a 0xabc15b831a9337) (w 0x267e4a886f8933b 0x175a327c64f04a5 0x430a89a18e0a 0x7ec10189a3833a))) (q (q (w 0x269e02e8736934b 0x1eaa4d4c4990b81 0x1c3437549ab8b46 0x26b64c486f68dd7) (w 0x80412949af8b22 0x26ce22c80a89363 0x1eb24dac1830ead 0x175c00049ab9356)) (q (w 0x5fc0b145d78bb2 0x17c436785588bb3 0x1b3e00a84008be3 0x59a4dbc5a30b25) (w 0x8ac10c49b99336 0x204c10087e09377 0x26fe2728838937b 0x20ea4e0c4e50fd1)))) (q (q (q (w 0x139441e49c389ca 0x271e08884ba938b 0x272627084e51059 0x1d2a23bc37708ed) (w 0xa2418749cb85d2 0x6d412949cd8ba6 0x17be2f78668939f 0x26a2334c3cb0ac5)) (q (w 0x6d429649a985d2 0x143628d850c93a3 0x5924e9c65f0e11 0x134c2e549d580d6) (w 0x17ae2f5865093af 0x100a328c56b0ac9 0xf2c1ff49d98796 0xb3c326859293b7))) (q (q (w 0x2776271882a8c9b 0x277e27289110796 0x20da4f0c4150e65 0x14f42e149e3882a) (w 0x1394273879893cb 0x6b40fa826293cf 0x27ae109825e93d3 0x7ae0f081eb1321)) (q (w 0x1cd24c8c4150f4d 0xa242ca49999332 0x6144f0883693db 0x277627289dc93df) (w 0x1b524e7c5d3139d 0x157433286d58dca 0x8cc12f4665939a 0x78412f49cd845a))))) (q (q (q (q (w 0x17ae2f586c893e3 0x1b424f9c2890615 0x60c3ac46d18e1a 0x17bc18449f585d2) (w 0x27e6272880093ef 0x222a4fdc06b1391 0x139441949fd882a 0xba427289b493ff)) (q (w 0x1c1434949b59386 0x1a1a500c6750d27 0xefc33a86878e0a 0x168c41e4a0386ce) (w 0x281e1e584c0940b 0x1302504c56d0ba1 0x1bf43634a0b8866 0x283600a847c8d8f))) (q (q (w 0x11541ba4a0f8022 0x284e03783fe9423 0x11f2332c5010cc9 0x26b42c94a158726) (w 0xdd24d6c5a30b82 0x12342e04a17889e 0x286e36a855a9433 0x100a50ec00b07f5)) (q (w 0x268433a4a1f80de 0x268a4d0c3670002 0xb82510c281050e 0xcd418e4a23852e) (w 0x142e28d850a944b 0x1f3a513c4e51069 0xdbc26f4a2989ca 0x10cc23c44dd89ba)))) (q (q (q (w 0x243e45b890e89bf 0x12ec515c45b0b31 0xf2c1fc4a2d8862 0x17862f0819c945f) (w 0x28c626083e10975 0x28ce27880b302a1 0x237251ac70d0c15 0x1c5427e4a378b46)) (q (w 0x28ee4b087189473 0x132451ec5d50956 0xeec4d04a3f89c2 0xf3c25c4a418766) (w 0xb444a481549487 0x291e2b68556948b 0x2926083834502a1 0x268251aca350d49))) (q (q (w 0x542525c4210832 0x21a526c34501f2 0x11f2527c08b0006 0x13242574a518722) (w 0x27c64f8826294a7 0x24d6256893509f9 0xf042f286710d19 0x6040b24a558002)) (q (w 0x1caa52cc06514af 0xf141ff4a5b882a 0x297e14b859a94bb 0x5f4530c10b02c5) (w 0x4340b14a6380ca 0x250e4a186a094cb 0x299e15d82af0b39 0xff2534c94905a1))))))) (q (q (q (q (q (q (w 0x10243ee43fd808e 0x29b624c84fc94d7 0x1a82537c1710e9d 0x11ac38fc5d50e3e) (w 0x29ce4628a4894e3 0x28e253ac7190ba9 0xbe416f4a7789a6 0x132451c42f98382)) (q (w 0x1c2c386871894f3 0x172c53ec5d514f7 0x19fe33f836694ff 0x1732540c01b01cd) (w 0xd243e44a838e12 0x14cc00a8534950b 0x15f40cf854f150f 0x1b22544c36f0a12))) (q (q (w 0x14f429385d51296 0x23442e1494b8fba 0x1f643ee853d0a4e 0x1c7638e85d491a3) (w 0x1a824a5c94b0fb1 0xd2453846a18d72 0x29ec2e84a71817a 0x29ac3e74a7b8baa)) (q (w 0xc3c2f787209517 0x10243e74a8d8baa 0x2a460b08790951f 0x1c8432ac6730ca9) (w 0xba4549c5d505a2 0x4c23c4a95816a 0x3c1fc447588ea 0x2a665458a9787fe)))) (q (q (q (w 0x287650a83931439 0x1be454dc8bb0fb9 0x13242e5870b0e1a 0x1f643f187e10b42) (w 0x166422b847512ee 0x15ac3e98a990abe 0x1ae438985d08e17 0xc2a35bc4fd0d6e)) (q (w 0xf2c5454a9d8652 0x592385c70b1532 0x29c43c88a9f830a 0x18420083770026) (w 0x1f743e484150e56 0x2a8e32a82d49543 0x1c2e38587d71511 0x16642cf82b50b6d))) (q (q (w 0xf8c54b8a8e9513 0x1c2c552c3750fba 0x4416e470b8fae 0xa5c3e44aa785b6) (w 0x2a22554c8a30692 0x4fc3b84aab8a12 0x5a419180f3023a 0x228c0c28086955b)) (q (w 0x2a84395829700c2 0x28fc11b823d082a 0x10243e787d70afa 0x16ca550c4e10fba) (w 0x141c46988d10552 0x100435f86f306ee 0x1cac33e80610d5a 0x104420a840f06ce))))) (q (q (q (q (w 0x1f643ea87af0f9a 0x10243e78aa10fba 0x161c3ee87e112ee 0x10ec1d884170aa2) (w 0x1f442af84510b36 0x1f5c1f18375085e 0x5422afca990e16 0x10c455248d3817a)) (q (w 0x1f5c385855f0fa6 0x1af438286748abf 0x1ab4379467586ce 0x1c2e1b385b30cfa) (w 0x11a2550c53d0a4d 0xb6a552c6b30d3a 0x19e41b34aaf85ea 0x2ac61ca85328cf3))) (q (q (w 0x14ec5434ab38a9e 0x2ade1ca8538956b 0x1f745478ab3038a 0x1f5c2af85091567) (w 0x14cc47485388abf 0x19843868a7491d3 0x14e255cc30d0cc3 0x2a5a55dc39511fe)) (q (w 0x29bc3c84abd8762 0xc3e083830e94df 0x59255fc3c7152d 0x2afc5474ac18306) (w 0x2b1608384ae9587 0x12e233ec67d06cd 0x13fc2cc4ac78792 0x1f7456183749593)))) (q (q (q (w 0x5bc27e4ac38fae 0x280650083669597 0xb42354c6b90d51 0x238c3ee4acd817a) (w 0x4145254acf8fb2 0x19451f8a530f22 0x2a5c200872b0762 0x1c343528415081e)) (q (w 0x17541bb837b0e32 0x1ebc3e687dd1296 0x1a963e887d90faa 0x1f2a386caa90f21) (w 0x2c0b147198682 0x592554c1611297 0x29643a74ad18196 0x105406a80ab0e56))) (q (q (w 0x1abc34f84fd08d6 0x1b0c36487170dca 0x1f7429e88d10a4e 0x1ac20040d58fb2) (w 0x1c3406a83770d3f 0x1f3c4bb84c90d4a 0x16742cc84ff14d6 0x3563f187e10fa2)) (q (w 0x173a352c3cd0ac5 0x1c3c27e8a53155a 0x1a9e26486b30d4e 0x1b0e37e86fb1535) (w 0x2a2c3618abd0d4d 0x117c22d87e312ee 0x1f8456180d50b42 0x198418540d58fb2)))))) (q (q (q (q (q (w 0x1f240678a148cc3 0x11f2353c8d105d2 0x1a9e3538377019a 0x1e44386817114f1) (w 0x1f7420487cf0d4e 0x11fc45b874f0fc2 0x16642ce84ff08ea 0x354561836f0fae)) (q (w 0x1b0e54287908d4f 0x1a9c364c45708e9 0x3563f180d51586 0x1f3c353c3cb152d) (w 0x1f7406a87d30812 0x1bee1e58a1c81ab 0x28a449f84e10fa6 0x28ec25640d581aa))) (q (q (w 0xcdc18d470d8baa 0x14243eb8ab28e2f 0x6b429440d581aa 0x14be28e852e91a3) (w 0x16da2a6c5210a99 0x14742a545b78a42 0x153e28e854e8a97 0x24522bec51f0af9)) (q (w 0x64c104491593f6 0x152628a85488413 0xe0a2d9c5190b65 0xd841e1438386be) (w 0xf061b083c08787 0x82a1dfc361077d 0x14642d8420b8326 0xa3e0ca828e8b63)))) (q (q (q (w 0x15e2146c1950519 0xd8c21545798a2e 0x109e1b184268857 0x81a214c3630851) (w 0x6440dc42078326 0x6de0c881b68373 0xdfa1c0c35f0701 0x65c282437f86be)) (q (w 0x140e0cb85028a0b 0x2922283c1970a0d 0x31417c493f89da 0x27ee2708a5285f3) (w 0x279a4fac9f51099 0xd2446949b5936a 0x28ee1b08a5491a7 0x29124d2c1931349))) (q (q (w 0xd845204a458692 0x29262708a789483 0x24d2525c3631495 0x178c000493589c2) (w 0x17962f280008bc7 0x22edc5db0001 0x177c00045dd8bba 0xd62fa80348003)) (q (w 0x6722efc6150339 0x18640ce45f58c2e 0x67630e819c8c2b 0x8a20efc62903bd) (w 0x192415642298c66 0x185e33b8366855b 0x17521b3c67b06cd 0x1bf40ef45d58e42))))) (q (q (q (q (w 0xab637e82ac83bf 0x1802114c6e50451 0x1ae430346018d72 0xd635c80348c0f) (w 0x1af2301c6730c05 0x1c1434046198e0a 0x188638286208c3b 0x1a22314c7050c55)) (q (w 0x1c1c2ed462b8e0e 0x17d638385f48bb7 0x177230bc7070c2d 0x1bd430a45dd8dea) (w 0x18ce37a86788c2b 0xd9a000c6db0001 0x1ab434b43678db6 0x178e35685e28c93))) (q (q (w 0x17da339c6ad0cf9 0x19c431345f78ce2 0x18c633886308c4f 0x1972320c6710c81) (w 0x19c42f2465d8ce2 0x14161b285048bcb 0x141a281c3650a05 0x144c282450786ca)) (q (w 0x140e28985028a0b 0x143a283c5130a0d 0x79c297450f8a36 0x19c627888d28a5f) (w 0x29c233bc3431305 0x53c1fb467989e2 0x1a7434784b108da 0x29d438d871d12c2)))) (q (q (q (w 0x19f60e682988cf7 0x2a72340c3970869 0xe8446d468981fa 0x15042a188da8d2f) (w 0xc6c11682168d5b 0x178c32346b98642 0x1af62278a2a8c8f 0x11462cd84510b3d)) (q (w 0xfe236dc1530f21 0x1b5438e46e587a2 0x1f6c3ee8a470deb 0x1c1605c85e48dfb) (w 0xec41ff470782aa 0x234e1bc89a08e43 0x297a4c1c4171591 0x179434c4a2b8b42))) (q (q (w 0x295620b859c94a7 0x57a52cc1ad0a6d 0x15b453d415f8156 0xefa538c7db0fba) (w 0x12ea53cc5590066 0x2a160798a7b882e 0xe5c23e4a8b88d2 0x230c2f681509537)) (q (w 0x2ab62128a40953b 0x172a559c9510d89 0x8c42be4abd8ad6 0x158c564c5691587) (w 0x2b5605a846895a7 0x1b62486c27f1219 0x89c2bcc5790ce6 0x2b5e02e81648db3)))))))) (q (q (q (q (q (q (q (w 0x140445d897f148d 0x242c235497f8b46 0x2b6e25b8a9695b3 0x236a56ec99b02c9) (w 0xe0256fc5770aea 0x2b4a570c5e50d0a 0x105c23c4ae38796 0x3ec26684ac95cb)) (q (w 0x3cc13f831a95cf 0x2bae007847c95d3 0x6aa1c1c6830705 0x28042144aed8fae) (w 0x28f61dc8a3c9403 0x2bbe29d81ad0a69 0x12b2578c56d0b95 0x16b42e54af3882e))) (q (q (w 0x2bde284856295eb 0x16f42e182a90b65 0x11ac04b842a8b67 0xe641b34af988ce) (w 0x2be420b869501aa 0x1f7c3e687d508ce 0x2bf602e816295f7 0x135631986ab09a9)) (q (w 0x18ce1cb80c708f9 0x29ba355c3e50105 0x2a6a537c0cd018e 0xddc23d4aff81a2) (w 0x24a649484fc9603 0xdac06a4b038b9e 0x2bc2582c7d71556 0x25c40764af18b46)))) (q (q (q (w 0x8c41b4857c960f 0x142457b85690abe 0x2c262d0859a8abf 0x2c2e29c83ab0a69) (w 0x2a9a552caa509f9 0x134c5654b0d8a9a 0x43c08887710f22 0x2bdc1f086a49597)) (q (w 0xe5c23d4b0f8a12 0x2c4e158829a9623 0x166a58ac321063a 0x29f42e74b17852a) (w 0x2c6e1be84669633 0x2c7619a82110639 0x164a58fc0ab15c9 0x12f2590c27f082e))) (q (q (w 0xa5c16d4b23879e 0x2c2627f8b08964b 0x19fa593c10d0ee1 0x135c1ba4b2989a2) (w 0xf9c56144d989b2 0x2c42561c5630ad2 0x33423d4b2b819a 0x1e445378160965b)) (q (w 0x2bf2597c1690fa2 0xa72598c10d02fa 0x2cce17082df055e 0x12e259ac0d11621) (w 0xa6c18c44b9886e 0x177c3148206966f 0x1c6c376858e9673 0x2cf629d85329677))))) (q (q (q (q (w 0x2c6a556c41b1559 0x1c7e38f8b1b883e 0x2cfe14b82110631 0x14125a0c0b102a1) (w 0x19d42834b438cea 0x2d1e01d8080968b 0x2a9a5a4c4350b31 0x53c2564b4b852e)) (q (w 0x141c30c85de969b 0x12ac1d888e4969f 0x239634d86a308ce 0x2b8c561836f0971) (w 0x5240798a9096a3 0x1aa423484ad0156 0x2cba548c1690d42 0x5c40ba8791164e))) (q (q (w 0x2cbe1c88532964f 0x1cac0328a6f02c9 0x5a40b881790f22 0x2d56032816296a7) (w 0x2332501c0331405 0x2a4451c4b57889a 0x1ac36d4a919186 0x107c54846db808e)) (q (w 0x2d6e118821496b3 0x22ce1c988b308f5 0x2d764aa86870781 0x2d4256ac48915a9) (w 0x136425e4b518796 0x16ac141859096bf 0x105c005847c8b57 0x13f435786a30956)))) (q (q (q (w 0xf1c45b874f16a6 0xe4447384010762 0x11fc53587cf0fae 0x2d861c0846696a7) (w 0x22ca5b1ca6f08f5 0x2d4e53587cf16a6 0x239a5abc45516ad 0x31c3a74b658796)) (q (w 0x2d9e23f849908f6 0x14aa5a9cb530fa5 0xa9c1bb8adf03aa 0x172c24a848f16ce) (w 0x168c56785cf0b7e 0x14f43d787cd0faa 0x1c2437b87dd0fb2 0x1f8c38d86c71192))) (q (q (w 0x1a9c3f08b530fbe 0x12f25a9ca6b0f9e 0x2b6e1e588cd15b6 0x2d643e983cb1531) (w 0x1f4453587cf0fbe 0x23fa54ccb5312ee 0x168c2e748ff8722 0x2d661d688e896a7)) (q (w 0x23243848af10fc5 0x13f25b3c7db0fba 0x2d9c3f048b99172 0x11f254cc7df1532) (w 0xec42558a6f082e 0x22dc5b14a6f87f2 0x1d3c3eb83f9078a 0x1a0a593c461164e)))))) (q (q (q (q (q (w 0x6cc2944b638c2e 0x2f40aa41b38a86 0x239620f88e48a87 0x28fc5b3c0610e41) (w 0x29bc1c280d5082e 0x291c4c184aa81ab 0x2dae51187ca96d3 0x2db633986f30b61)) (q (w 0x28425b7c0470801 0x1aa45374b7187c2 0xe443f18a491186 0x28e2537ca6b0f9e) (w 0xe4453787d3164e 0x2a42537ca6b0f9e 0x2c163e88b05082e 0x19fc5b483bd0bc9))) (q (q (w 0x172c20784110b42 0x108438486a90da2 0x23244618a750832 0x2c143ed856d1522) (w 0x1f743d787cd0faa 0x157a582c7d10fc6 0x29e437e455f8796 0x255430c86870a0a)) (q (w 0x172c20784110b5a 0x232453a87090da2 0x1f4c2af87db0ada 0x1f542918a6f160a) (w 0x161c53587cf0f9a 0x2a643f087e30fba 0x88c0ec826c8abf 0x1f6c538856d0b0a)))) (q (q (q (w 0x1cac33f80d50c82 0x170c20a840f0822 0x16b436e86f70d52 0x292456788c91186) (w 0x29ac3e787cd0faa 0x3563ee87d90a7a 0x2b3a320c4330df5 0x190428585990b42)) (q (w 0x1f3c06a87d30866 0x2a643f087e314d6 0x88c2c240d58abe 0x75456f819d0ba2) (w 0x103c20885290ce6 0x1b1c2cc85c309fe 0x16bc36e86f70e12 0x1c6c20b84190b42))) (q (q (w 0x1f545488acf1192 0x1f6429e87af0f9a 0xddc57d46fb8fba 0x16b4350840f07f2) (w 0xf2c3ee8acf1186 0x161c53587cf0fa6 0x88c0ec85e687f3 0x104433f85850b86)) (q (w 0x16b436e86f7081e 0x2b3c4648a710b5e 0x1bec1fc87db0ada 0x1f6429e80d50fa2) (w 0x1f343ea87e30abe 0x1f843ee8a990f5e 0xfe629d853681ab 0x172c155844516d9))))) (q (q (q (q (w 0x22cc3e8455f8ba2 0x35423f8a6b0f9e 0x35606a87e1090e 0x128237dc3d111cd) (w 0x1b92250c36906de 0xa621c2c369070a 0xec420146e58562 0x285e1f08a1694df)) (q (w 0x1bca322c6450519 0x23fc29c4a718ce6 0x104450148ff8722 0x29d437e86d10ab2) (w 0x29ac3e687d50a02 0x280e3ed87dd0ada 0x1c6c34e838108d5 0x156c016815294f3))) (q (q (w 0x29e2548c2050206 0x19fc4aa861d0e0a 0x134426784f50822 0x29e62618ada8e0b) (w 0x1f3c06a84c90fa6 0x23fc3ec4a9994d6 0x1f3c54c850f1406 0x132426884cf14d6)) (q (w 0x2a663f187df01aa 0x29ea567c3950805 0xe043e584671596 0x1c144aa8a910c3a) (w 0x1ebc3e687d50822 0x1f4c26884cf0986 0x15b453580d50992 0x1a842f688c90d5e)))) (q (q (q (w 0x13d453a86d11186 0x1f4456d87db1406 0x29ac3e787dd1532 0x1f4c26884cf0986) (w 0x1f8c3ef80d50992 0x1f3c53c80d48e0b 0x10543ee4a0394d6 0xdd4035896494f3)) (q (w 0xf1425d87d7085a 0x1c143c8810d097a 0x1f3c26184d30ee2 0x1f8c26487d314d6) (w 0x57c2344a7b81aa 0x1cac350806502fa 0x29ac3e78a791186 0x29ec3e887d3021a))) (q (q (w 0x130c08684bb082e 0x1dc438287910fa6 0x1f8c06a84c909a6 0x23b20afc0d509ea) (w 0x29ac3e784330726 0x1f8c26487d302be 0xec437e470581aa 0x1f3c2918505152e)) (q (w 0x1f74208867514d6 0x161c50187cd0faa 0x1f4c0af84cf09a2 0x19d606a87e30992) (w 0x1c1c3e4810316d5 0x1b6c0068791017a 0x100433f804700d6 0x119c055837706f6))))))) (q (q (q (q (q (q (w 0x1ebc3e687d508d2 0x9fc0158a8c8dfb 0xdd434a84510002 0xddc1c4809715f2) (w 0x1e44200815102a6 0x43c08686db0f96 0x1bf420b84bb01e6 0x17b43508a97078a)) (q (w 0x1f64501850b1186 0x1ebc3e687d70cea 0x1f442c384d1099e 0x29ac3e7815f0e0a) (w 0x13243e984d30ee2 0x13d406a84c30fc6 0x113421c415f81aa 0x1b6e5ac85328ceb))) (q (q (w 0x35606a84f902bd 0x119a0afc41f08d1 0x2c452246fd883e 0x1ade26986b68e0b) (w 0xa32476c4d31605 0x163c2c8841d058a 0x177c36086430a06 0x592146cadf0bce)) (q (w 0x2c8418d42c580ca 0x58220ec10f0976 0x16b456f46438196 0x15141464a038b5e) (w 0xcb419583290a8e 0x172c2e085bd1176 0x26242d185cf15e2 0x22bc35889510d5e)))) (q (q (q (w 0xbb42e1428d8d66 0x103c33f4a6b8a8e 0x3f42564a7b8bce 0x2a6628488e89523) (w 0x84c13081cb0a15 0x2bee2618a389597 0x1fa2581c4150e59 0x10543fb4b058812)) (q (w 0x2c9e20487f69643 0x2c0a5acc59d0ff1 0x1fdc59387e900ca 0x2dae59387e896d3) (w 0x1d425b6c2a70339 0xc825b9c7fb0932 0x12645244b758426 0x2de613b826096ef))) (q (q (w 0x1fdc20484010fd1 0x17425bdc01316d2 0x2dec54f4b7d8652 0x2b7a54fcb690e5a) (w 0x2a7a5b4c5450a8e 0x168c5ac4a9f9642 0x2c0c3fb4b218b42 0x2dee24c8a3896b3)) (q (w 0x2dfe07f81030bc9 0x2e0608081050bc5 0x2e0e18e82b10641 0x2c0a5c2c10f0639) (w 0x16625c3c7e900ce 0x98222bc457089a 0x142422b4b8980be 0x2e360168a3a9717))))) (q (q (q (q (w 0x98a5c7c01504c5 0x10024ddc2611376 0xa5418c4b9180de 0x15941f183cc9727) (w 0x29c42d94b958ad2 0x2e5e3f881aa94e3 0x2b2657b85091591 0x2e2c54383ad06e9)) (q (w 0x260c5234b8b8a12 0x2e660df825c9307 0x2e6e19a8333172d 0x2e7617d82fd172d) (w 0x2e7e07d84ed02a5 0x1db21c3c38706e9 0xca43b64ba182ee 0x19dc4e98a089747))) (q (q (w 0xe4c4784ba58652 0xdd422a84ba974f 0x2eae36385289753 0x23644f38ba712d5) (w 0x279e008847a92d7 0x25aa5d6c63b049d 0xd6c130496b89ce 0x2ec61ad825e975f)) (q (w 0x26ea33ac67508f5 0x4c0088a1f13be 0xa624efc96b019a 0x2ece2cf8599056a) (w 0x17325dac36f0945 0x3340b24bb78ae6 0x1a44ee896b1773 0x10cc2cf4bbb92d6)))) (q (q (q (w 0x166415a859e977b 0x87c4d142b58866 0xad414c859e977f 0x6144f042b58866) (w 0x13944f7896a93c3 0x28c45d44bbb9776 0x270c4da897a9753 0x2f060e482de92f7)) (q (w 0x2eec4b5806f1371 0x167c332884a9787 0x7d410c81a50532 0x142c5d888470fd6) (w 0x21141d883cb096e 0x71c00a81cb143e 0x3cc271895b175e 0x2f0c08889df02ca))) (q (q (w 0x19964b58bbb00de 0xe4c50a84b7143d 0x2f0c08889df0cca 0x19964b58bbb00de) (w 0x20fc4efc06f1315 0x19944b58bbb09c6 0x24540b2466589c2 0x2446488896b019a)) (q (w 0xe4c50a844d08f5 0x287e27f855c922b 0x2b725d8c06b1301 0xb844e04add80d6) (w 0x158a5ddc27f0512 0x100a5adc56916b6 0x13944f14bc38026 0x13944b5805d0e66)))))) (q (q (q (q (q (w 0x14b25e2c96b00d6 0x5944b54bc786ee 0x2e944ad4bc9978a 0x3cc08884d31092) (w 0xf2c4238163109e 0x2f14488896b0806 0x138c33287d113ba 0x256c532877a92b7)) (q (w 0x2f14488896b0026 0xdd2488cbc909c6 0x334488495b8716 0x1cba488c96b1792) (w 0x18a42ef49dd84d6 0xd7c5b1837e978b 0x2f26375859296c7 0xb3a5e5c63b0499))) (q (q (w 0x2cbc4314bcd8512 0x1002597c51b0a3a 0x144c4d1446f88de 0xe4429b4bcf86ca) (w 0x2f4e272883097a3 0xeae1d683ab08f5 0x1b125eac1b50a05 0x278448846c58da2)) (q (w 0x262c272896b106e 0x5fc272877893c3 0x1396488896b0652 0x1bb42c885a31385) (w 0x8042e983090cc6 0x139627286651452 0x574272800d1775 0x14044b5891113c2)))) (q (q (q (w 0x261c2ca44e593fe 0x18d436886eb0aba 0x2c5231ac501139e 0x11c4e0863503ea) (w 0x25ac48889e102b6 0x27244df86651452 0x198e5a989c28c6b 0xc74006834d05bd)) (q (w 0x13944fc863502b6 0x24444b5815d138a 0xd364df89ff13c2 0x198c2e385c11385) (w 0x11ec17184c308fe 0xec400782df097a 0x94c2ae8559035a 0x1bdc384834d03ea))) (q (q (w 0x1bbc4c4863b0daa 0x174c31a85950de2 0x1994514815b008e 0x25ac0ae8aeb082e) (w 0x27fc28089e11222 0x27144df84e513f2 0x9fc35c434d9392 0x26fc27289f9069a)) (q (w 0x24444f0815b0cca 0xd362a889c512d6 0x25ea272cac30979 0x18d64e78637115e) (w 0xb8423d89c108fe 0xc840fa800d001e 0x28a40ad804704fe 0x27144df89ff0cca))))) (q (q (q (q (w 0x25ac0ae8aeb0866 0x18de4e489e11222 0x2702331c39b0a55 0x199451480470c6a) (w 0x10cc4e289bf13fe 0x24444b5815d15d6 0x18d623f89c913c2 0xb7c17189ad1385)) (q (w 0x3c23d847f0c6a 0x26fc20b81f5001a 0x5745758433138a 0x27244f0891112d6) (w 0x19442e646358c6e 0x168c2c989890e12 0x271428689bf082e 0x18d418e83230c6e))) (q (q (w 0x2bac219834d144e 0x27840ad89c902ba 0x15f21a6c96b1222 0xd344e146358476) (w 0xa244da864c869b 0x28a448885d3036a 0x3459946378cca 0x270c2d186368c9b)) (q (w 0xd344fc864d1382 0x26fc20b89ff138a 0x25ac0ae8aeb0866 0xd364e489e11222) (w 0x14e231bc47f1601 0x2ea2328c00d001e 0x199623e84790716 0x14dc1d581830945)))) (q (q (q (w 0x2c44007800d085a 0x27240ad8bd30cca 0x25ac4f0815d069a 0xeac2a5415b9222) (w 0xd361aa831a82bb 0x25ac4f0806b02b5 0xeae009853882b7 0x10b620a81850e69)) (q (w 0x138c0ad891112d6 0x1bc606582de8ccb 0x10da488c99f0b99 0x1ac0b3496b889e) (w 0x56c271884892f7 0xc94184415b8cca 0x1002332c3410502 0x168c42f49878012))) (q (q (w 0x26b62b685cc933f 0x15a24dac5010b21 0x1c9a1f1c56507c6 0x1cca4dfc04f00ae) (w 0x26fe4df87990096 0x270620a84090e65 0x270e1a583470f25 0x11a24e2c057118d)) (q (w 0xf404549c9817a 0x27862048798939f 0x21ea4fcc4091061 0x289e41989ff8812) (w 0x20043cc80f90ef1 0x2c0626984fc9453 0x29125d4c9e10f4d 0x10244154a45817a))))))))) (q (q (q (q (q (q (q (q (w 0x18d418e4bbb9092 0x175231ac3e30aca 0x178c31749f793ee 0x9dc3a14207840e) (w 0x2f5e43781aa97a7 0x6aa4a9c27312a5 0x1a40b24bd99012 0x24cc3c94bdb817e)) (q (w 0x1c661a387189267 0x2f7612f800d04b9 0x2f7e1a483450fc9 0x2a3a361c9c30d85) (w 0x2f6c05f87dd13aa 0x2a3e54f83471387 0x2f725efcbdf1265 0x1e840d58be1841a))) (q (q (w 0xd245f08b9c97c7 0x2a3c3618bdf17c6 0xbec17e835706b2 0x10343cc4a8f85ee) (w 0x12d4227843897c3 0x2f9e3d081aa97cb 0x26ac4d7c9af0b7d 0x9fc14b87a912de)) (q (w 0x24442df4be98f56 0x26ac2cd87a89223 0xc6419189110b42 0x1e943d6856d17d2) (w 0x1c9a5f4c7ab0a7a 0x11442a64beb881a 0x1ba45a94bed8b36 0x22e42e04bef8b22)))) (q (q (q (w 0x2fc628485349173 0x97215bc2b70631 0x2b5a0f4c1e903c6 0x105440741818302) (w 0x2fd6034816697e7 0x273610689cd0639 0x278a15bc2af056d 0x105439249e38816)) (q (w 0x132c3c64bf78f0e 0x10543974bf98992 0x10244074bfb901e 0xfe01f808a97fb) (w 0x2ffe416840910b1 0x30063c584990e91 0x300e42e84990eb5 0x2fea602ca790e55))) (q (q (w 0x1a402e8c050686 0x301e067835902ca 0x30265ec8341172d 0x302e1a08c07153d) (w 0x1b042824bf397e6 0x2ee2607c5e7181b 0x2fcc397818500c6 0x301c60587e50e32)) (q (w 0x2fce0348bb88e33 0x301e50780150ce9 0x2fca605c4090e81 0x28c41e74c1186b2) (w 0x105444143cf8982 0x30560e382e09827 0x19d6007867515d5 0x102c39b4c178222))))) (q (q (q (q (w 0xd1c3f64c19905a 0x10243ab4c1b8fa6 0x20ec2058744983b 0x1df4269885e983f) (w 0x102c4164c2197f2 0x309650288389847 0x222c613c4150e85 0x30ae47b888c9853)) (q (w 0x1d0a616c5a31109 0x22e2617c7470b46 0xd1c6024c318ba6 0x113421c8a23153e) (w 0x174608847d08f6 0x4440b2800d001e 0x1c641ac80cd02c2 0x1fdc1a387dc8e33))) (q (q (w 0x1fac1a387d09867 0x30de1be87e8986b 0x2a9261cc5010fe5 0x5843614aa58ba6) (w 0x1cb24a5c6c31296 0x1f3a61dc72b068e 0x39a61ec7e9068e 0x30f24d9c0ef1366)) (q (w 0x14f43ec84091762 0x13f435988af0b86 0x174c0ba82e90932 0x30ea61ec3470d86) (w 0x1d3c05f8181082a 0x2fe43b887e1187a 0x306c54f8c33068e 0x1b0c4a5810b0222)))) (q (q (q (w 0x1d9420a87229297 0x5940088b7917f3 0x2f6e4a5806917b6 0xece1dd83b31495) (w 0x26ca60dc40b0ead 0x7c0de82610016 0xd741998b9b1367 0x9dc5814b9b9296)) (q (w 0x2a3c3fb8b9b1867 0x23625cdc94b0ea2 0x26cc5f34c3b84ee 0x30ec1ae83350666) (w 0x2e6c1a4874b151e 0x58a4d9c94b17b6 0x1d2c5cdc10b00d2 0x26cc4a587510692))) (q (q (w 0x30f6034894a97b7 0x30fe5f38349172d 0x2c00180e70566 0x95c13882730632) (w 0x252c61e833706ba 0x31065ed8a8f1366 0x9dc46c834916b1 0x2a3c4d9833706ba)) (q (w 0x3104530894b17b6 0x2e6c4a549b39366 0x2e561098b9494c3 0x5925cdcc3d02c5) (w 0x1a44798bdb8022 0x31060348262987b 0x220a52ac5a114a9 0x20d413b873f081a)))))) (q (q (q (q (q (w 0x4c008840104c2 0x252c61e806902ca 0x36404e82c0987b 0x1aec61886030b42) (w 0x132c60f84fd05d2 0xb062e9848902ea 0x1de4392840d0f0d 0x1cd2160c2c1081b)) (q (w 0x3064160882b0816 0x442008c41062e 0x59405580cd0026 0x29844d98a9f06ae) (w 0x9dc0348b9b0222 0xb064a589530666 0x278e4f18c0b0e65 0x1cec2058a131061))) (q (q (w 0x9dc160837107a2 0x30f42a88b9b0222 0x248c1ae42c19296 0x2f7413083150022) (w 0x252c0348b9b0582 0x1fdc1a487a68583 0x29861a48b869427 0x12640ba89ab1861)) (q (w 0x2e1e3d5876d0f52 0x284a5cdc56d0f49 0x9dc605c727082a 0x9dc5818a12983f) (w 0xd24160894b06ba 0x31061998357187b 0x105c25a89350fd9 0x3cc2618c311642)))) (q (q (q (w 0x1b402f89c0896b 0x10743f649c19596 0x134c26489890ee6 0x168c2e08c310dee) (w 0x12d44e0859b0ff2 0x284c3fe81710932 0x1fec620831b17ba 0x30f417182af0576)) (q (w 0xb044d9894b0666 0x102453044b58692 0x284c17f81e304c2 0xb044d9894b01a6) (w 0x84c5ee49c1896a 0x254450487f514c3 0x126426984fd0d62 0x284c3fd877302e2))) (q (q (w 0x27041ae8323066e 0xb044d9894b0ba6 0x26ce1a487fd0692 0x26cc1388273187d) (w 0x12d6160894b096a 0xb0425a8c1f1295 0x27060e582609367 0x14f429486c50ab1)) (q (w 0x72c2cd87a312de 0x17c1308acb035a 0x1e942b684150e4e 0xaec15b81f50426) (w 0x1eac199835d055e 0x6f45c446c58f5a 0x307e1068be71643 0x235c60f805f04bd))))) (q (q (q (q (w 0x12d44a58a130d8a 0x96a160c9b30582 0x12d613a81bd00be 0x1b16005801104c1) (w 0x8dc0cf81a517c5 0xc641198bdc9297 0xf6c34b49b3852e 0x172c11181d9054e)) (q (w 0x7a234bc5850b9a 0x161260fc19f0432 0x1b442ac4c3d8a7a 0xee42574c4194ea) (w 0x311608784ba9887 0x7bc623c3ad0a9d 0x312e10085589893 0x22d2626c4c90f39))) (q (q (w 0xb7a627c3ad0752 0x1a045444c5183de 0x1e84340c3cd06de 0x2e8a629c509072a) (w 0x24e407983090286 0x83c4518a75151a 0x31445f3822f045a 0x16d422f82990f5a)) (q (w 0xdd435e84310b32 0x2a1c2778c530792 0xe5c1c780150026 0xe5428487a10f2a) (w 0xdd20a1c27f03ea 0x14243d083c9145a 0x50c18b838f0d02 0x50e1ca85090f42)))) (q (q (q (w 0xe3c1ba83c90869 0x50c2cf8451072e 0x153a0a1c5090f42 0x15942be8a87033e) (w 0x14240a183e3071e 0x117e1b7857c8287 0x153c0f6808517d5 0x117c1ba83eb0f4e)) (q (w 0x1e8454386510012 0x2bdc11883950f32 0xe3c28481430ad2 0xa540e582148287) (w 0x2bc2f042318b36 0xb4c167826704d2 0x1c0c31d8655049a 0x1b0c17483010b7e))) (q (q (w 0x72c3c98791042a 0x6b43cf878f039a 0x1d2a057c7ab03ea 0x1e9c36d80af01da) (w 0x22d429d8587000e 0x4415f85a1053e 0x69411882bb0f42 0x2be28481430a72)) (q (w 0x8c62cd84510b6d 0x2bc5f382110cfa 0x22d4284853903ce 0x19f429c40af8286) (w 0x7244a58298857f 0x50c15f438f834a 0xb9c5e242bf8a12 0xb3c015820b05ca))))))) (q (q (q (q (q (q (w 0x18ec32a824d04a2 0x1c9c13585850dce 0x1e4c3618651010a 0x1e4415f8301052e) (w 0x16dc2cd827f071e 0x1eac2a7836b075e 0x14ec2a8879f0f1e 0x22d429c81e7035a)) (q (w 0x6943d3856b0286 0x15f411e82370436 0x1424057856507c6 0x1404470871c815f) (w 0xafe54780ea8287 0xd041808a9f17bd 0x121c2448768871f 0x13be24c875888bf))) (q (q (w 0x20aa2dac45f109a 0x1e9a33ec7570912 0x1ba42e6468197c2 0x1ba655985288dcf) (w 0x16d2381c4890ecd 0xa7416d48e19822 0x2bde24c87aa9567 0x33c47d4ba38e96)) (q (w 0xd145d188e10b6a 0x12643f048e1871e 0x23861a188e10e9e 0x2f160b2800d05bd) (w 0x1f245f0c1830182 0x30447d47c9951e 0x23843e48a8f153e 0x235a060c3430682)))) (q (q (q (w 0xcf41ae4341831a 0xacc4b88be712a6 0x6ec1a082bf08a6 0x32423c82dd05be) (w 0x1eac3d384870f36 0x30449988a30f42 0x11fc1a288e1151e 0xcec5f340c18602)) (q (w 0x2bc3d442bf867a 0x7b40f382608f93 0x5ae0b58b4083cf 0x6aa470cc130e7d) (w 0x6fe28d850b037e 0x24ce26184bb1841 0x15fc50182e70b85 0x2d062e785d10822))) (q (q (w 0x1dca608c3e50281 0x9ec5cb4c1381f2 0x2840784b9784f2 0x19fc02885e498a3) (w 0x116405084a298a7 0x2e7617b8b9c98ab 0x2b12277c48709dd 0x13c44e44ac589da)) (q (w 0x57e274815e9393 0x30520c0c0bf0301 0x13b45734c1581a2 0x244e276891295cf) (w 0x150a58dc4eb1635 0x65c5e7454389e2 0x2a264b98a88979f 0x2d72500c3631401))))) (q (q (q (q (w 0x13ac38f4b5d86c2 0x81e0c982068e3f 0x2b7a62bc00b15d5 0x14545b44adf8a2e) (w 0x280e28b8a0296d3 0x1c1a356c5150d59 0x13cc33d470789e2 0x2b562718ad48cf7)) (q (w 0x1bf2489c3451225 0xd242a146fd89d2 0x28f62758a3c8a87 0x23921a0c1830681) (w 0x17ec02d44e989d2 0x5bc3c648e58bba 0x316e26184ba98b3 0x1ada62ec5010a51))) (q (q (w 0x102c3a346b78ba6 0xca435b4c5f907a 0xbcc0d54c618182 0x1b042834c6385ea) (w 0xbd41798aec98cb 0x20f41be888098cf 0x31ae00582de98d3 0x153a476c5d311d9)) (q (w 0x1c9a636c5351616 0x17c034806d0d02 0x20ea340c261068a 0x195c1774c6f8816) (w 0x14f444a46578bea 0x71c3404c719102 0x19c2004681871e 0x31d60c588d698e7)))) (q (q (q (w 0x1f3c395806515a1 0x5a463bc409082a 0xe3c06085d309fa 0x1a043ee83011146) (w 0x2b6c3e74c798686 0x130c26484090fa6 0x1dc459887d295b7 0x31e460284d30992)) (q (w 0x14f42e187011262 0x1f7418088a30182 0x2cc61a186810fc2 0x5fc321c10d0c85) (w 0x134c26487710fa6 0x10245d887ce98f3 0x228c3ec8c7b8fba 0x2cc41a186810602))) (q (q (w 0x2cc61a186810fc6 0x280a63ec2150ac9 0x318417688ed0826 0x1dc43a7872b0652) (w 0x5a40bf8183030a 0x1f8c3e687af0182 0x1f8418088a31662 0x3061a186810fba)) (q (w 0xf9409782390089 0x1941ff8163010e 0x102420a87cf0e56 0xb8c3ee80c106ba) (w 0x1a0418088a31662 0x31dc3ee40c18686 0xd0c18088a306b6 0x2b421a1c0c1071e)))))) (q (q (q (q (q (w 0xd6c393873300de 0x71c378441384ee 0xe3c1a284128d03 0x105420483430182) (w 0x15941f1857c8827 0x21f429e88908de3 0x21e429e88869147 0x318643981aa9663)) (q (w 0x31de2e78a030ba1 0x212c63fc5a3109d 0x320e1dc855c9903 0x21ac4a982f30d01) (w 0xe3c06083430826 0x3061a284130f4e 0x25d21a1c4991861 0x236a1a2c1a5042e))) (q (q (w 0x32416e438f85da 0x1a0614b8bec8827 0x30c611881c30a15 0x1732642c41f0b1d) (w 0x1ba62b685010dd2 0x21da643c51b18c5 0x3226439886f0b46 0x146c0d54c8b8356)) (q (w 0x323e14881aa991b 0x324644785a31115 0x14f42c889970b09 0x87c59c49978a02) (w 0x1854336832e9673 0x1db41a487728c2b 0xb040c58c0a8cdb 0xd245814c0b97be)))) (q (q (q (w 0x19b40c58c0b1927 0x32565098bdf0582 0x168c3fd4c9789a6 0x1ea264dc7f91933) (w 0x326c1a48c9d9356 0x327e08a831c9937 0x32863f483490f31 0x2b3a651c53d0b7d)) (q (w 0x10245094ca580da 0x6f458b8c3e994f 0x97c1308acb041a 0x326c3618bdf00da) (w 0x2b2e6538ca10b42 0x22bc1a089a90e95 0x1eac56585cb0e1e 0x325c5098bdf0582))) (q (q (w 0xd040c74acb8f26 0xb043618acb04ee 0x325408d8a1317be 0x2b2e5098c93031f) (w 0x84c3fa87210ab5 0x2b2c033825f03ea 0xd2461986af12fa 0x2f7c3618a13031e)) (q (w 0x2dca390cca71942 0x13f420a872d031a 0x174c0c783490e42 0x284c5ef82c102d2) (w 0xd243fa418f992e 0xf2c64f47218f4a 0x15b4390821312ba 0x329c650818f0ad6))))) (q (q (q (q (w 0x2f7c1918c950236 0x14320c7ca130d86 0x1b414a82630396 0x2f7c18c8bdd12a6) (w 0x972565c51b0d86 0xccc1a88c3f037a 0x15941608acb066a 0x1c845ef856b0426)) (q (w 0xd463618a130ada 0xd44565cca71941 0x1b0c036825e86a3 0x2b2c5ef82c106b6) (w 0x2c5e21985989597 0x17925b9c43308e9 0x1cb207ac0f701ea 0xec465084151156))) (q (q (w 0x1c244be855b0812 0xd440c78a131412 0x2b2c109872103ea 0x2c0a07bc6c317be) (w 0x3dc269866d0316 0x3de5ef8a130582 0x3282581c10f0979 0x284c36184091156)) (q (w 0x25f42ad83b111ae 0x63c5098a090e12 0x84c39081f506a2 0xd243618bdf1596) (w 0xd24605418f81ee 0x134c0c740f781ee 0x323a07bc0f70cda 0x63e190831d0672)))) (q (q (q (w 0x54006840113c1 0x2a3c3d380c505be 0x323a19cc0f70e96 0xd741a8c27904f6) (w 0xcdc4c887270316 0x3043ca80f70f42 0x1c8614684fc8cdb 0x1e5c2e987ab1746)) (q (w 0x34c3d3879f0f1e 0x1e5407b82970f52 0xce43b681750182 0x2af411f466d8cda) (w 0x1be41a8803b12a2 0x264424c85c10e4e 0x1eac4d582bf191e 0x19b417182f5170e))) (q (q (w 0x1e5407b82970f52 0x19b619c87a10182 0x6ac17a81c105b5 0x3dc18c8333066a) (w 0x19b43d080c10f2a 0x22ae2088a028cdb 0x174c24c892915e1 0x13fc34087a891af)) (q (w 0x25f44a8855915e2 0x1e5407b86af0d62 0x24a62b687ab0182 0x2f9c115822f149d) (w 0x5a407b82f305ea 0xb6a4c8c1790e4e 0xd445534a13839a 0x264455ec35d149f)))))))) (q (q (q (q (q (q (q (w 0x5d4393876d066e 0x1e5407b816902f2 0x2a9a4c8c7a10182 0x14e43d14acb991e) (w 0x26ac2c888bb09fe 0xb7c3d4827f0026 0x2b2c0e08b2505b6 0x3043ca80f70422)) (q (w 0x2c963d587a70f42 0x172c3d484ff1455 0x1e942b688d70ab2 0x26244a888af164a) (w 0x1abc35886b312fa 0x174c5d184fd0f56 0x34c060879501ee 0x235e4c881f50f4e))) (q (q (w 0x73429b801305bd 0x22ec2de87a30a76 0x70464782dc9457 0x235c3364b258022) (w 0x24a43d248d78672 0x2f9c24c821109fa 0x235c17982f50f56 0x1e9c33681f51322)) (q (w 0x3043ca80f70ba6 0x2c4b343398672 0x15944d9850d1782 0x3043ca82131296) (w 0x163c21e86968cdb 0x1b7438485bd0b7e 0x1b4c4be88af0dda 0x1e5c4b7853d0ab2)))) (q (q (q (w 0x1e942b6879f0f1e 0x2fa43d148d78f52 0x1e9c171850f18da 0xcd418c82d71202) (w 0x3043ca82f317ce 0x1e7421285d69253 0x1db401c810f006a 0x19fc2fb85e70656)) (q (w 0xf6c295839b12aa 0x9ac12382450492 0x172c48f8585087e 0x26244a886e30b26) (w 0x1be437f87011142 0x26ac48885bf0dee 0x15a42b583b10f5a 0x148c29e850d0aca))) (q (q (w 0x1e543cf878f0f2e 0x1ea410d87ab0182 0x1e8c4a5879101e6 0x164427f8c6d0aca) (w 0x2e8c2e086f71312 0x9fc16b89291356 0x2a3c1718319063a 0x24043d487ab0f4e)) (q (w 0x1e541798be7066a 0x179c59440358182 0x1eb42d685af0672 0x17042e18a6b0a8a) (w 0xb8c3cf878f0f2e 0x2e8c10d87a70e96 0x1db201cca8f0f56 0x134c1d8879d1606))))) (q (q (q (q (w 0xce42ad84c30992 0x3043ca87ad0ada 0x1bdc4be82478f4e 0x7d410887a50072) (w 0x1e541798be7006a 0x174c53640358182 0x11f41d48a108073 0x134c3b6424988f2)) (q (w 0x12340af45698316 0xd617a80348dff 0x1e5401a83590581 0x3dc3d640358182) (w 0x24a60068c6a9223 0x24421c4c38907f5 0x2faa4a5c035154e 0x1b43cc87a7096a))) (q (q (w 0x323c119825c9323 0x24444a587a11322 0x265a119c0c10f2a 0x9943d289918ada) (w 0x259c12d88f30f46 0x9fc3d587a70466 0xa5c3d489ab0f5a 0x3043ca89111296)) (q (w 0x259e29e87a68467 0x164437788df0a52 0x323c3d1866d12de 0x8cc0d681bb0392) (w 0x1eac01a87a11356 0x252c14b87a904fe 0x6ee06087951222 0x2d4a119c1c11221)))) (q (q (q (w 0x16444c4870909a6 0x3043ca863509fe 0x1ea44d587ad0f56 0x914123466d8eda) (w 0x1e4429a853b0b0a 0x25bc3d187a70ada 0x25f44c486e30b22 0x15b42e687090e22)) (q (w 0x8cc33687a50a1e 0x1eb44d587a7191e 0x1ea40dd8337066a 0x252c13f82970626) (w 0x244406087950f42 0x14f437441bb8646 0x259c3d542338b46 0x1e540dd8318848b))) (q (q (w 0x110c34b42478182 0x22ec3d6856d15e2 0x262437186f70e12 0x25bc2c889af0dde) (w 0x1e7c3c787970f4a 0x6ec48087a90f56 0x9fc06087951222 0x91e12287a7048e)) (q (w 0xc4e37882370ac9 0xc4c1ae83411745 0xd437088af1176 0x2404291850d0f56) (w 0x3043ca89110376 0x1c9a221c2470f4e 0x15a42c2866d84d6 0x2f7419c856b0f22)))))) (q (q (q (q (q (w 0x6ec01a835d0aca 0x91c3d684430626 0x6ec48085230a1a 0x1e9c06087951222) (w 0xeac16f4245848a 0x1e8c01a81cd048f 0x28aa221c911048a 0x244401a80c51746)) (q (w 0x1bdc0e682df0ad3 0x110c27f85911312 0x1e8c3d3831904fe 0x1ea43d58035048a) (w 0x1e5448881bb1202 0x24043d489ab0182 0x3043ca89110376 0x9161d884c08377))) (q (q (w 0x110e19981c117cd 0x31b2374c41718b5 0x235c3d18711839a 0x143c3d689ab0f56) (w 0x7d43d08c8f163a 0x1ea40dd83170f4e 0x1e54488894b052e 0x262420e48d78182)) (q (w 0x15a43b6879d0dee 0xb7c26184d30992 0x1eb44d587ab0672 0x1ea418887a7006a) (w 0x24444a581c1052e 0x235c0dd80c10f2a 0xb7c0e18c8e806b 0x29f45a941bb85ba)))) (q (q (q (w 0x110e19a84428673 0x15a62568a550b9d 0x230c46486a90e12 0x252e0ad833891af) (w 0x2f9c17a844305b5 0x1eaa221c3350666 0x1ea40ad84d30672 0xc8c01a8443052e)) (q (w 0x110e3d683370eda 0x1e624b3c2731731 0x1c245a0496f86fa 0x1e3c3cb88c90dee) (w 0x31da4d7c0350f3e 0x26bc24a88c90e12 0x2f9c0e8878f0f2e 0x1e4c3d383350666))) (q (q (w 0xcdc3b684d30f56 0x110c01a83230f5a 0x2bc3d2444382b6 0x84c4b349af8f52) (w 0x2da424585bc9367 0xa241684a1195be 0x1b9e37385909457 0x7a615b81e91919)) (q (w 0x14e40f780130375 0xfda52ac1c30a6a 0x1d4a53ec8c30d22 0x6aa594c0c10582) (w 0x219c0d54b418ebe 0xbd46468230970f 0x2f7e41881aa9733 0x2fa641981b50fd1))))) (q (q (q (q (w 0x2fae06a80c10f95 0x54c48980f90ef9 0x30ce28088549817 0x30fe06083470fc9) (w 0x316e05e80b10eb1 0x31ae3f282010fe9 0x1d9a63bc0ab08f1 0x1c8a5bdc15b16f6)) (q (w 0x2f32649c17702ea 0x41c3b64bcd8182 0x3ec3ba4c9581fa 0x1d4405987ea992f) (w 0x2c43b04c5b98b6 0x218c0d54c9b836a 0x32861d8855a993f 0x21fa5e5cbcb0ba9))) (q (q (w 0x12ea653c7fb036a 0x32a62198a310492 0x1c72655c3db1341 0x2f41694cad8182) (w 0x9340158bbe995f 0xb8c1ae4bbf84a2 0x198606086609963 0xd3c1798b3f1731)) (q (w 0xc641a98bdc9967 0xd644944cb58426 0x32de0658aa902ce 0xb74170800d1245) (w 0x2c9416f42e18196 0x2c9614382d49247 0x16842f385770b99 0x13fc283859b0d82)))) (q (q (q (w 0xc2c01782089973 0x15f265dc0c10612 0xaa40ce43eb87d6 0x136a65ec51903aa) (w 0x32fe09f813b007a 0x21e2660c34b0069 0x94448b87f5036a 0x33162b68c4a9987)) (q (w 0x331e18c82d704b9 0x332606082c11001 0x982665c2970b39 0x12c0a94ccd837a) (w 0x2d2a668c107199f 0x30d44018cd38d02 0x232266ac2410182 0x2a5c4154cd782b6))) (q (q (w 0x33661d888490812 0x15ac2a98563108d 0x2b8a2a9c3b109fe 0x2124204882b157e) (w 0x29fa66dc83f157f 0x16bc5a74cdd8ad6 0x17441128b4f8b46 0x133c33942258b9e)) (q (w 0x84417c8aca99bf 0x2802565c8430aca 0x338619c85cf0b5a 0x75413b824d0fa1) (w 0x123c0c68adf06ba 0x238c17182a70b6a 0x338419185c70b7e 0x28fc4fd81f50136))))))) (q (q (q (q (q (q (w 0x20fc39a85650992 0x2afc20a856b0aa6 0x20642c28411081e 0x211c27f87b71082) (w 0x1b8c427884d0a7a 0x230c354871d127a 0x1c6c4578a7512a2 0x2d122a9c84902b6)) (q (w 0x16fc24784950b46 0x132466d4abf8b86 0x211c27f87b7044a 0x2afc0ec8a7512a2) (w 0x56c38d88af081e 0x2134424853d109e 0x2d162a988191082 0x238c24784950ce5))) (q (q (w 0xa9c111819d169e 0x103c55f81d9168a 0x206438d88af0aa6 0x212429e87b71082) (w 0x154e427815b109a 0x2d16109831317b9 0x1cd4032818515a1 0x2b4620484151056)) (q (w 0x2d3e2d08a5f1901 0x134c41f86430ef5 0x2b4466046438992 0x2d14568c7d1186a) (w 0x21242a980c11006 0x1faa2a9c4ff108e 0x67417b81d3059e 0xc8c111827f06ba)))) (q (q (q (w 0x6343398a090b36 0x123c27a85a10b5e 0x20642e185bf0b6a 0x104442687b71082) (w 0x99420a8735081e 0x32860fa8ca099b7 0x3386033825f07fe 0x90c295837711e1)) (q (w 0x33843e88cd90ab6 0x20ac39a858504ca 0x105437188df0daa 0x15b40ad871d0812) (w 0x213429e8553109e 0x60c1604cd99092 0x338e5a785b501ee 0x30440185bf1162))) (q (q (w 0x14f42c286e1115e 0x2124427856d109a 0x3dc4fa82c09163 0x200c1718b4b0fd6) (w 0x170a4fac84f0182 0x200c42685bf19c6 0x1cd2671c84f0182 0x102420a882b19c2)) (q (w 0x99467186f712fa 0x1f4429e89f51162 0x213c66a88490ada 0x154c280884b19b2) (w 0x82a2a9c4ff109a 0x133c33f48b18056 0x7d437849f589a2 0x32ec1848cd58436))))) (q (q (q (q (w 0x93445882509977 0x33662688cde9163 0x31416f4cdf8822 0x337c2e84ce3839a) (w 0x14e4007826099bf 0x154c42284ff0392 0x339e35f850499cb 0xf6c22385a31685)) (q (w 0x28242e685850746 0x16bc6074ce98ada 0x72c55b4ceb8b46 0x33be20889f499db) (w 0x724636819f14a9 0x33c60dc824c94ab 0xc725a1c4111685 0x328608784bd1942))) (q (q (w 0x3392577caef0499 0x13fc0e48c6d04e6 0x2afa672c553108a 0x79c6364abf881e) (w 0xc9c2f34cf38a6a 0x9fc140884b1972 0x14d40d682cf179a 0x2afc360853b0a8e)) (q (w 0x211427f87b70a06 0x1bdc38485d50caa 0x154c424884d19ae 0x56c42788191082) (w 0x338613b8ce099eb 0x102420a882b0e6a 0x1fac67a8cf78ada 0x212465686d519ca)))) (q (q (q (w 0x3372672c84f02b6 0x7d40fb856519d6 0x151c66c862719e2 0x33d435f86c10a8a) (w 0x1edc4238503157e 0x1bdc656893d09fe 0x21042a9884d19ae 0x213c0ad88491032)) (q (w 0x161266ecce50fa2 0x33742b6820115de 0x32b449e8ce50fa2 0x56c2a9884509fe) (w 0x335c36e884f1092 0xc9c2bb8cde95df 0xb9c17285e699bb 0x7241d58bc099bf))) (q (q (w 0x247448f85e699cb 0x9340fa85650ad6 0x33943e88247035a 0x337c3f58cad127a) (w 0x140c35f86c119ba 0x1edc4208819108e 0x56c2a9884509fe 0x1b744268849109e)) (q (w 0x2bbc1718cd70e12 0x67466c8a7e99bb 0x104419385470b72 0x15b4674891d0b0a) (w 0x1b743848aef19ba 0x1edc420881919ae 0x2124427815b0aa6 0x2ad455f4aef909a)))))) (q (q (q (q (q (w 0x210440c8cd70dee 0x213c2a9884509fe 0x20aa55ac84d1092 0x1614204853b1562) (w 0x13fc2b688c90dba 0x213c0ad8553108a 0x15dc66f4ab19092 0x91c29d87eb0b0a)) (q (w 0x13fc3db88410a6a 0x21244278553108a 0x22c255fc2e3109a 0x6b431c824d19aa) (w 0x18c466b86dd157e 0x2ad45a286c10fa2 0x200c55888470a06 0x56c2a984ff15de))) (q (q (w 0x2afe66c85ca9563 0x213c66d8c810b7d 0x2122577c84d1092 0x175432a8aef0b06) (w 0x1bdc3848ab502b6 0x2ad627f8ab119ae 0x9fc1448cb91901 0x88c2bb8cbb0b9a)) (q (w 0x1fac2f782e519be 0x2d1467288030baa 0x13fc3db88410482 0x2124427815b108a) (w 0xb8c66b8709109a 0x211c5588ab503b2 0x154c28186c10c62 0x336424a85bc8c63)))) (q (q (q (w 0x89648e82250b02 0x200c565856b0b99 0xa9c1758759044a 0x337c67585e70fd6) (w 0x1b0431887d104ce 0x206442385030d7e 0x154c27f87b71082 0x1bdc4268849109e)) (q (w 0x7641718cd70e12 0x2122112cab1156a 0x213c38e86d519ee 0x88c5b6463182b6) (w 0x16e453f85cd19b2 0x16f23f5c1d90a8a 0x99c6758a7f09ea 0x15b43f586310fa2))) (q (q (w 0x1edc4208819044a 0x2124427815b0aa6 0x335c38486f7109a 0x8965588ab503b2) (w 0x200c27f8b4515a2 0x13d642382250182 0x200c07b842d0581 0x2a3c5f0442d8182)) (q (w 0x20ac531877a8c63 0x24c427e840902ea 0x61432185cb0e26 0x1d6427784150e6a) (w 0x2d3c3e88cc10c62 0x13fc421842d14aa 0x200c2e98553108a 0x15b442682250182))))) (q (q (w 0x896424884f09ea 0x14e4636800f03cd 0x280227ac9270392 0x171c2c245d38136) (w 0x190e02389da8b8f 0x18862ef862119e1 0x1dea389c56107fd 0x1844c047b7821e)) (w 0x249e03181628fd7 0x2e222f8c5f10ded 0xc8c1ae4a558396 0x14c7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(26,10603716638),(28,12987052814028199165977),(31,7563957798873827778696),(87,1094503917570736158),(96,516155),(106,95663820357678),(122,15089733908563597959195),(123,100066162352191),(156,14832607381),(161,34760565381074805980643366),(173,95),(174,128108541436054),(175,12618090910408166268950),(181,708130114515642441191771029529),(189,968361341596418201),(192,10671562897),(199,68915671624569631903293594),(206,14905419600110310195234),(217,13208413748962376736809),(219,1324114368627277863),(220,1324114369164148775),(221,69823878640316744065187990),(223,8634098642579275219111),(239,127243279689435022388150280),(243,128104850071694),(244,8375664084311025746090),(245,7933032294136094572686),(259,19949416053143706691321866),(260,10994736874783114616842),(261,10994736881380184383498),(274,14362107990),(276,128452353101016640017219596),(280,133605830852786),(281,309521584070648513799190446118),(290,120410617364555),(291,1040455771086053542),(292,8412710711340798935190),(326,3936251688831021646868733900778557884997058589),(327,11289920815357093109778),(342,127243722429311588778786836),(346,8966135553749580988598),(347,102816753819818),(351,851272699154243614),(352,102816552321087),(354,932333094467453073),(368,12282380447),(380,12282306713),(391,94904034426425421198606367),(393,129207784317098),(412,37783396492988639789695036),(416,88520954617886),(417,36574286102333437243555865),(418,1053945129424298158),(422,102816283893914),(424,8412557571359201697937),(435,14794739153262386675778),(447,1468220762757857351),(448,1468229558850879559),(449,1765467134794203207),(450,1053962174002225353),(451,8523422699330979070151),(452,113813011112078),(455,164713282643592123120496281013406914592793),(469,127008760971415),(473,247615514129579598823826194466),(479,12175256455500821782538),(480,12175328513094859710474),(481,12175328519691929477130),(487,1053962723422486682),(497,129207784546474),(501,15906209933),(508,127006881923177),(510,113813011087375),(518,113260167823388),(521,968375087236792473),(526,916142128071780891859564265587),(531,12470404365078758055954),(532,12470512451469814947858),(533,12470512453668838203410),(534,7896026187406930264127),(545,103916399476766),(552,133605831123122),(555,133605831155925),(559,10201276503),(567,977399330801049742),(570,14497276114),(571,972895731106103367),(592,14564376781),(602,96218677321873),(604,8929215044004330766538),(618,2515266406971510306941989988876316),(620,1026942225773822109),(622,14832844956),(623,1094495120471548054),(626,1058470171944501402),(628,124829228345221518832894039),(631,117657945710681),(634,127008761110703),(641,194620672491619),(642,194621209362531),(643,194621209395299),(645,15705358563),(646,16242229475),(647,16242262243),(663,15637995687),(673,10551929453568162258958),(676,13282160193960348811304),(677,15638249672),(678,16443408569),(679,15638003880),(681,117654657196118),(687,517249969341432039186687935647780430217282),(692,63145348115199028344674593087513133082),(700,2271899778577775247328590166507564),(702,15906472108),(725,13651153627726985224245),(728,13724918087124272185396),(729,931043344219167655751412547668),(730,14362542169),(731,16443408564),(739,111225787617547597250011184),(745,282280555275775397087943393307),(746,28991799358),(747,1751936541212688394),(748,87421711761550),(749,1769950939722170378),(750,1787965338231652362),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,1823994135250616330),(754,1842008533760098314),(755,15089887040847405711394),(756,3449143),(757,2941239),(758,3514655),(759,3547451),(760,1697916440328028202),(762,14499591230488700059682),(763,3350797),(768,3514649),(769,3547417),(771,3514653),(772,3383583),(776,11548112178695171801122),(777,3547423),(778,247606446115881701997610811420),(779,14499591248083033849922),(780,3187043),(781,963869287847886934),(782,3187015),(783,16309330098),(784,3367551376800435427685103380448792050972033058),(787,3350823),(788,3186987),(789,3219787),(792,100615985504319),(793,127008023134361),(794,1058470169796755610),(795,118207567044679),(796,20334755902),(797,3547439),(800,1094503916765896911),(801,129207314800655),(802,14757656497436332810258),(803,1382641371768307722),(804,3318099),(805,3088695),(806,1089973376687194255),(807,11474154062865580212238),(808,15503999119),(810,3547447),(811,247605237042488134778759692312),(814,3350841),(815,3383611),(816,423371354281492506),(817,1612345848116092966),(818,11585118260682304167978),(820,1062978719844098255),(822,5829819707764255350814),(824,10551929453568162258970),(825,14942313105852063088706),(826,1089990971020722319),(827,94905289007684416478355482),(828,396364600662482975),(829,225331384312137681361747558431),(830,963883580156223566),(831,15052993570294320398402),(832,1094498966815842487),(835,3187019),(836,94905288935628472513347613),(839,3481935),(840,3514703),(841,3187027),(843,34714767393885933500583382057903757640672481845282),(845,3383639),(846,3449175),(847,13893157023),(848,3514711),(849,3383643),(850,8707921672962785788108),(851,15772377295),(852,3514715),(853,7564079388915934544008),(854,2454431560583041301546289728946210),(859,37782916756028488824389661),(860,1053945129088696474),(862,133605831188693),(865,100067236364351),(866,11812593815),(867,3449191),(868,134704604553426),(871,13892903054),(872,3416427),(874,3481963),(876,2271899778577775247328590166507581),(877,1040456873416532166),(881,3481969),(882,103916332564659),(883,37783212025555599678210098),(884,120406858768467),(885,3416435),(886,3449203),(888,129207784276138),(890,24361287742),(893,8634116677871190270156),(894,12618090910408166268998),(895,103367622207080622914215958),(897,1089954680358510679),(898,232749654376493142173167067150),(899,67962582269071984779177599206112215050),(901,2515308503280075497729613917339700),(902,3468402267056396288026),(904,127008761110696),(905,1058470720894754958),(906,23690199102),(907,102816283861146),(908,118209916428351),(909,28186492990),(910,28454928446),(911,34760417753075723381891134),(912,11419330893280856308712226697502011262335289917469),(987,8080637777419780669468),(996,1058472916629209118),(1013,15503843473),(1099,1094495120471548102),(1100,1687672),(1101,196819561537603),(1102,196819561537571),(1103,91276186993368266130579473),(1104,3383655),(1105,1089997561312190569),(1106,2941231),(1107,8486186887577791701081),(1108,10201464921),(1109,309521584144435491191057088546),(1110,103366643826715),(1111,3449209),(1112,6126025544605040431963892701560870),(1113,14497276111),(1114,1094503917638443206),(1115,1026940026482163865),(1116,36574286111356581564579872),(1117,13872496542763753201752),(1118,8486484160886587252763),(1119,2892063),(1120,106691171848117653227094030),(1121,28723363902),(1122,19261014078),(1123,3468267126628559273998),(1124,27716730942),(1125,4464634540575399854136),(1126,1058466873409683663),(1127,13893189647),(1128,1612380482799722594),(1129,16617114724944771795730637837180223498),(1130,15436218470),(1131,4929066278123741773621262914387994),(1132,10604380190),(1133,2028448957264014187371642338213922),(1134,4464634535077439062072),(1135,3481959),(1136,15704653930),(1137,36574286196931022201487422),(1138,193138595101796551330933891082),(1139,127008023109834),(1140,1040456873416392902),(1141,1094495670428688586),(1142,37783211903933668177215517),(1143,129206509478030),(1144,13893157009),(1145,1058448728514674830),(1146,91277699689437103546294314),(1147,9664659569),(1148,1094477526137757846),(1149,101167352111254),(1150,14630469649),(1151,127008761372879),(1152,1094478076094898346),(1153,119857237327965),(1154,13892698183),(1155,113811198713927),(1156,113812742332561),(1157,13892116495),(1158,101167351095319),(1159,1026938926232289433),(1160,100066161844254),(1161,10551947470165694996494),(1162,118211795869846),(1163,91277847263391892245962766),(1164,127558852591791),(1165,968374535870169230),(1166,14020088512500382261301),(1167,13577348635934796931113),(1168,102266998014131),(1169,8412557571909225906326),(1170,7490080713748104462364),(1171,788217906391629969),(1172,12349530255),(1173,968361891486441614),(1174,932341340871843994),(1175,1855549573910167608),(1176,3514721),(1177,115459191160925),(1178,3394610785512663023642),(1179,2842939),(1180,3416379),(1181,2580767),(1182,3481903),(1183,10551947470165694996502),(1184,11585361456711785209882),(1185,2810167),(1186,10588710352276196474902),(1187,2810143),(1188,2547999),(1189,4612231017210392854588),(1190,3468267135425726169102),(1191,117659958714422),(1192,3416445),(1193,125356406612143),(1194,14315123807345938333762),(1195,98967590600828),(1196,986391133402873998),(1197,8523422700980582056135),(1198,1062978718233223343),(1199,932341340804694166),(1200,3416411),(1201,127008023109774),(1202,118211393167502),(1203,127005338452137),(1204,13208413754460270542886),(1205,133055739773139),(1206,8633787858466026315806),(1207,7600770183740147687454),(1208,116560246309013),(1209,16309330130),(1210,102816619602090),(1211,117659421843502),(1212,129206173802669),(1213,113810125045910),(1214,3383659),(1215,309521584070648513799190675530),(1216,15503843470),(1217,896342341883292443312474710090),(1218,101717040799896),(1219,13892698249),(1220,3383667),(1221,14430101646),(1222,13893157039),(1223,14430101679),(1224,2535600817009057893946719939739696),(1225,14630912090),(1226,8486484158686758821927),(1227,2454458798891753094050231674617904),(1228,14362476630),(1229,13892771982),(1230,102816753819802),(1231,981851247072927834),(1232,247613398103517356855681761290),(1233,247607957051759260403119570954),(1234,264949393987766175309473579026),(1235,981872139538481168),(1236,1693419988129865753),(1237,86869271273502),(1238,14020088509751939129404),(1239,1040418382992457758),(1240,91277847263391892178780174),(1241,1058472918575866025),(1242,13651113095330943262770),(1243,13651153631026661179442),(1244,113810125045902),(1245,1053944579131490446),(1246,837765196256469035),(1247,927828394320977935),(1248,127005405601934),(1249,87971601784878),(1250,28412671625756449282711574),(1251,990912328639144095),(1252,12617969311018801094687),(1253,5829855740959857762334),(1254,842269349196808334),(1255,7563957791726800871560),(1256,13208332681418425950255),(1257,3121467),(1258,113810192195734),(1259,1711436585663037469),(1260,1058466322848465038),(1261,129207314800782),(1262,6862837375892594237487),(1263,118211392954527),(1264,113260301787166),(1265,1687696),(1266,13872496541113814548536),(1267,118761685827751),(1268,96216797241383),(1269,1058448728581857422),(1270,13651108582383788974135),(1271,113260503490638),(1272,96218677321870),(1273,94904919870141509616984090),(1274,15053106169082238533698),(1275,3468267142023601340458),(1276,15369617521),(1277,1558314196654440474),(1278,16241278993),(1279,15435874383),(1280,282280555275775397087943393298),(1281,2535600817311215543840439949131810),(1282,927808051544481870),(1283,1058466323049865370),(1284,14020088508102268911676),(1285,1094495120404332698),(1286,118211594215574),(1287,14430126247),(1288,4192710258614144095408718211193115768867061794),(1289,127005942538418),(1290,118211594543254),(1291,1026942225236975816),(1292,13872496542762007986201),(1293,1914089222441615402),(1294,118211594543306),(1295,1630427866859126826),(1296,2028404386284037923462673126932490),(1297,1094477526070509718),(1298,102815948423322),(1299,15436726374),(1300,7600896314770914394139),(1301,93695994050526330485137430),(1302,1094498968963555482),(1303,129207314800838),(1304,120410617782426),(1305,86441406115155582617075737),(1306,2842911),(1307,37783396492988639521259576),(1308,423388948413792288),(1309,32039412254177977467813898),(1310,3948017612972844769342),(1311,562999986703908926),(1312,247615514018881117783834509330),(1313,8634067138824709456076),(1314,232759023588511171590498803726),(1315,13356005721448725102666),(1316,562999987106463776),(1317,247615514129579597174357114890),(1318,86441664356061815668711446),(1319,8412557571909225947281),(1320,1040449725517127830),(1321,1526756559844163594),(1322,127005405601937),(1323,716156463458951310),(1324,127558852591655),(1325,95667176218670),(1326,120410416455822),(1327,1099011914909311159),(1328,129205167063215),(1329,101166882226237),(1330,986376289995956366),(1331,133604757151925),(1332,10588710352276196573206),(1333,13872496541112807530521),(1334,12987052815129656950809),(1335,113812742193227),(1336,511805285337479959051515661745160391819330),(1337,28413114347620815381717014),(1338,27918057534),(1339,4612109405175033364509),(1340,11677319185),(1341,2292159898610594674281011726319650),(1342,3468343710914586329102),(1343,4612208495364099768382),(1344,6789122479188201341073),(1345,1855551773738893372),(1346,120960976576539),(1347,15571149026),(1348,133605831114962),(1349,846817485871376203669716557846),(1350,3468267141473241481242),(1351,12416393279),(1352,104575551798932480008347677),(1353,3468267139824309649430),(1354,36573474423075646063656985),(1355,1695946),(1356,8966176092744169619654),(1357,127008023134358),(1358,3468267126628559306774),(1359,12215115830),(1360,13208413754460270772294),(1361,15975159621249294188566),(1362,27808540869951695685419030),(1363,12349530290),(1364,10738720922),(1365,8966176092744169717970),(1366,284756435538809092576119423010),(1367,100617260703910),(1369,8929061902373466046630),(1371,127008761307302),(1372,3468267142023601274906),(1373,15503999183),(1374,68915708536079875419930769),(1375,1002846284386229907804389965890),(1376,87421443293326),(1377,129207784677578),(1378,12765561280205473407007),(1379,1058466873409683661),(1380,1094503917571113162),(1382,93694961032856553415655455),(1383,127007486197902),(1385,129207784538314),(1386,1540278906819895321),(1387,87971601760401),(1388,103370794952484059514847247),(1389,8670753409705712525358),(1390,13892845727),(1391,2535581007851665260734022372622370),(1392,252563344724350999822212415498),(1393,1058470171944542412),(1394,118761685434451),(1395,12765709898993713274909),(1396,103366642786331),(1397,118211594076303),(1398,810743601982406702),(1400,114852565094406983399596124),(1401,12766097210211606159386),(1402,14020088512500382531669),(1403,86867391528985),(1404,6937420966373282454330931436748870),(1405,995347200601473056),(1406,87971601793169),(1407,127008023134391),(1408,12987070829527897997341),(1409,990912328102273181),(1410,113261912399926),(1411,534854176828931903333271257224),(1412,133602609111139),(1413,127008761258150),(1414,134704402981042),(1415,73450951463264434129682638),(1416,127008090284182),(1417,133053592027315),(1418,1089973926376063130),(1419,1099011914909573335),(1420,4612208487667383910460),(1421,103367400792108542938767439),(1422,129205167038618),(1423,118761684885527),(1424,96768768680081),(1425,8634067138824441004186),(1426,93694038682141518159069203),(1427,12214460470),(1428,819743103312715800),(1429,127008090284191),(1430,118761685827743),(1431,125908511481958),(1432,1053968764226060393),(1433,1089973376687325334),(1434,127008090284215),(1435,8929070911221921120426),(1436,2028392006581302911773276692037642),(1437,4280162592940142247998),(1438,127008761233513),(1439,8966176069101918019757),(1440,810742502202212376),(1441,282284484875057021382134693954),(1442,129207784399023),(1443,53199119357155448965939336),(1444,9003105606939157643476),(1445,133603213639863),(1446,856682920336854876226505072655),(1448,8929282601847367581903),(1449,14020088512500852293692),(1450,932333094467485841),(1451,1058466323519676623),(1452,12214992950),(1453,1058470170803519662),(1454,262473514573395310948597170186),(1455,8412701696994047139994),(1456,6937391252185562137352696987500616),(1457,30226318708691662164000839),(1458,1058472920723677391),(1459,13892722763),(1460,2535600816102142132265419658395682),(1461,13825916982),(1463,13893156879),(1464,1026942225639629000),(1465,133605361385687),(1466,1058448728716075162),(1467,4612231004014239809561),(1468,96218408689806),(1469,73145620441881706022551584),(1470,14020088505352482938909),(1471,15089733922307694649371),(1472,14942272563556993196059),(1473,102816485294234),(1474,986391685037899933),(1475,1053941280395296874),(1477,8966176092744169758924),(1478,32039412254177977467813903),(1479,109413152407694),(1480,113812742463647),(1481,1094478076094881962),(1482,8670987648019868377263),(1483,819754100107386934),(1484,8965950886371300622508),(1485,8633787863964255625246),(1486,101716369547318),(1487,86441553689108172293513230),(1488,711654505246343185),(1489,86871619870750),(1490,309519165923766777377276010522),(1491,14430101649),(1492,13825720350),(1493,1896072624640639014),(1494,15975159617400802197518),(1495,96218408820878),(1496,15503843487),(1497,1094498968359354550),(1498,119310770569368),(1499,14020088509751536091181),(1500,118208238706830),(1501,14362984534),(1502,1094498968963571890),(1503,3367548648892281095422663763606074239930875922),(1504,1040432681274695830),(1505,113813010702478),(1506,828762947488833686),(1507,1612398074918617126),(1508,1878064824006098994),(1509,3468267135425726201894),(1510,11437499272096421175334),(1511,3652689537967054798858),(1512,1044962121573064870),(1513,1089968428347703312),(1514,13060772240176380764199),(1515,1089970077414260850),(1516,837768498281513018),(1517,91819959640206),(1518,11812593834),(1519,927840490828922958),(1520,101167351980185),(1521,56523923687580202316316702),(1522,133055739748507),(1523,810742502202261534),(1524,8486430115490425069607),(1525,102266259095598),(1526,133605830893746),(1527,309521584107551004197323767858),(1528,1094503917638443174),(1529,118209245347999),(1530,96217939001494),(1531,10470162460),(1532,10201727000),(1533,12483428410),(1534,12482895930),(1535,14631419994),(1536,85772108242972),(1537,119856968712281),(1538,11678122030),(1539,1089990971020861590),(1540,6863008549519725232191),(1541,5801308935653081399160779732934670),(1542,224308023312483),(1543,282281160255261575416230772770),(1544,66498484158208914712928410),(1545,6715317436811363737627),(1546,118209782366383),(1547,73147945028897312072712335),(1548,119860593033306),(1549,113259898404881),(1550,113259899133976),(1551,1053944579802652841),(1552,14631010397),(1553,119860592590865),(1554,1089984367642452046),(1555,133050571571313),(1556,16241524850),(1557,1179768),(1558,8929278042715825545322),(1559,1089950282781990928),(1560,73450877442072918235619495),(1561,8486484121854260568154),(1562,963870387493060671),(1563,7600878270131204579382),(1564,8486321992267675230262),(1565,97318524403742),(1566,13577348635934797389872),(1567,102266795712559),(1568,3984978658963770294314),(1569,104576031423286146071388186),(1570,990912328639144093),(1571,15638143144),(1572,15638143161),(1573,13355929156955920621615),(1574,981871588574732318),(1575,1094503917571219657),(1576,65288783476248604570755208),(1577,16617053857906804222925970538349346831),(1578,977391082450165909),(1579,14430126223),(1580,85770228736031),(1581,963870386016215063),(1582,13208386729564038815782),(1583,13825605756),(1584,98967590600824),(1585,125356742205612),(1586,224308023345251),(1587,833266548055834670),(1588,1035941172315086919),(1589,8633913996085943459883),(1590,127008760987814),(1591,13825409041),(1592,126452159619177),(1593,113812742463633),(1594,725166411962261534),(1595,118761685925911),(1596,6752292044732422135854),(1597,127005271253038),(1598,8707921672960638042284),(1599,963836848563445846),(1600,1089988765688963158),(1601,13355924648408021327914),(1602,13651113095330339184727),(1603,124806986391724),(1604,16242221173),(1605,1089970077414260853),(1606,124806650757288),(1607,8412557571359201657000),(1608,133049028092016),(1609,83572547657757),(1610,711654509138894875),(1611,6862891406993494630427),(1612,819723859510845494),(1613,69518842685763405895426071),(1614,133051511119902),(1615,1035926881885814886),(1616,896335087443214807461178212459),(1617,13872496542763753201720),(1618,127007486197935),(1619,1035927977906790439),(1620,8966144560948835467414),(1621,247616118481759394950677676042),(1622,28454928443),(1623,93694961032856553415557151),(1624,103365905481785),(1625,8966176068552027988146),(1626,129205167079599),(1627,12282224794),(1630,14905496164052754554914),(1631,539805937133561809179447034001),(1632,10603716655),(1633,6125867125761139547940346212507662),(1634,109412398870107956040917039),(1635,56826413437437686773571754),(1636,927841589534507071),(1637,1099011913835569335),(1638,96768768680078),(1639,708130114515606412944642097169),(1640,5801001906877113450976767297970193),(1641,133605830910135),(1643,3383358),(1644,14942425704639981224002),(1647,123617129618052973334986786),(1648,13356375050705580163179),(1649,127005942538393),(1651,222109000056931),(1653,2535600817310809674953263623241762),(1654,127008761307311),(1655,15053106176229534048322),(1656,6126015639875800311292665824362536),(1657,1040455770481934478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3102558c6d50ab1 0x27d255ac56d03ea 0x13bc2e04acb8bca 0x2b4616d82e305ee) (w 0x2d8a577c7eb0e69 0x2d8a5a7c48f092a 0x2d3c47185ad0822 0x2134207815b1082)) (q (w 0x237c5508409109e 0x21340ad82250e3a 0x2db666f867e969f 0x1dea5a7cb4f1089) (w 0xc8c19b8a0909a6 0x134c3db883e9713 0x2bbc41547b78992 0x20ae5a78409082a))) (q (q (w 0x10443398cd915e9 0x672577c709081e 0x25f43848aef123a 0x2bbe133856d198a) (w 0x98257ac2590801 0x21225a7c929038e 0xd6c5ee482b9056 0x32d614b8cb49883)) (q (w 0x29844d982711919 0xb044ba8cb50a1a 0x26ce1098b451882 0xa5c65980cb11f1) (w 0x23b60ba88ec91f3 0x42c620c17f1551 0x23b465ac77b1967 0x1d6427788f91902)))) (q (q (q (w 0x1f4461a8cc10c62 0x20ac06088031366 0x6fc12e48ed909a 0x24041188353066a) (w 0xc6a47cc29712ea 0x1c245c485d10f6e 0x23e40fa855912fa 0x3044018225052e)) (q (w 0x23b4423842d0ada 0x2b423dbc82b1092 0x9fc11988af035a 0x173437388450e1e) (w 0x212c2878c8109ea 0x10b42b682250f6e 0x212442688ed108e 0x5d435b42339056))) (q (q (w 0x18c43ac84ef196a 0x10b411987d11982 0x213447688470ada 0x20ac06088031092) (w 0xb040c289988467 0x20ac060880301ee 0x71c16d442d909e 0x210c18c820d18c6)) (q (w 0xc8c41580c11006 0x13be216884f0466 0x2f7437781f51561 0x212c64089530b22) (w 0x13bc13f82970522 0x212442688470ada 0x200c11288431366 0x10b4427882b0182))))) (q (q (q (q (w 0x3304170842c89df 0xb8641584ef0fa2 0xb8c1a8818506b9 0x1bdc20a85c10e6a) (w 0x212c64085911312 0x2134170827f052e 0x330431885b51092 0xc8c21684ef0fa2)) (q (w 0x304401884f0466 0x89642182251056 0x231a119c1030bad 0x3e43bd42e18156) (w 0x15b45588cac885b 0x18c600a8b9089df 0x11462cf84510869 0x15562e88555095d))) (q (q (w 0x15a64a889610ad1 0x112c04683a11341 0x13f42e783df004e 0x494091815302a2) (w 0x181c2f689310e12 0x134c18586670cbe 0x139c060832901f2 0x2364b08af2804f)) (q (w 0x2372091c4cb1521 0x27ca092c15b0b6a 0xf2c5ad43df8182 0x2dc17389a28897) (w 0xb9c0d782ce89cf 0x94c0a782d48c0f 0x312c58485cc8cbf 0x8ce07f82328ccf)))) (q (q (q (w 0x197c19381af0bbe 0x18ec54683090cca 0x3042ea85ef0caa 0x1b9e05b85d68d6f) (w 0x7dc0ff81af1441 0x30410089f68ddf 0x1d6600280808e1f 0x1dee2ef86190a05)) (q (w 0x16423dbc27f0e1d 0x1afc0ce85030b4e 0x1f4602885e28b4f 0x15a2421cc5b0f35) (w 0x41c4a084c9020e 0xee456245698182 0x8ac11b8566908b 0x21361008308846f))) (q (q (w 0x13ba476c6c51781 0x1b442ae48f98a02 0x23224a0c50114ea 0x2ac16f49758182) (w 0x268e1298155035a 0x1e3206ec0dd0105 0x31ba4d9c7890b46 0x191c14749f3890e)) (q (w 0x2254264885c851f 0x27de20a888e8c8f 0x4224f9c9f309f9 0x982084c5dd0c0a) (w 0xd8c236460580da 0x2641474ad186be 0x29a43384099832a 0x13242e7428f817a)))))) (q (q (q (q (q (w 0x2bce2bd856694d3 0x220a584c4091115 0x2bca5c4c8350812 0x1b41314af38422) (w 0x13f42438744986b 0x134c62f49f393e6 0x27ce4f98c63881a 0x3dc48883490ff9)) (q (w 0x20e4205874281ef 0x2b9e20f8ae69223 0x13f420a84871119 0x320602688c698df) (w 0x308e27e84c91845 0x20f258cc4c91631 0x32e64478cb58812 0x118462d80b50e95))) (q (q (w 0x1aa423284ac9977 0x3356025825088cb 0x314a4a6c1b51299 0x2e7c212843d07aa) (w 0xe8430984ad095e 0x29d42ea8a3912c2 0x2244629c0fb0996 0x209c43887c50f16)) (q (w 0x230c2328a9c99b7 0x25cc43744659472 0x1f7c58d87d899bb 0x21623e7c7d30f9e) (w 0x1cda58dc88f0992 0x1eb2672c7470992 0xfc44fd4c4d989a 0x1e1c07d885899d3)))) (q (q (q (w 0x1196083846499eb 0x16f267bc27f0cc1 0x1fb267cc5190a2a 0x1b6267dc83f017a) (w 0x1b662e585cf07ba 0x29d44b083d5095d 0xec0a04cfd898e 0x340606f808a99ff)) (q (w 0x1ff2681c47f01dd 0x41c3f24d059492 0x34260f282de9a0f 0x94a4dec9bd110d) (w 0x101c4fa48a5914a 0x193e32782d49a17 0x1982686c5310a15 0x102c4d34d0f8512))) (q (q (w 0x34461f48082934f 0x12b2689c1ad1795 0x14b2556c4af155a 0xa5418d4d1586fa) (w 0x20d42b688369a2f 0x2ff65fe88009a33 0x346e144841f0b29 0x1f04434882311b5)) (q (w 0x2224264885691b7 0x347e20488389a3b 0xcc2684cd0901dd 0x18441784d2193f6) (w 0x12fe26184be8c23 0x348e13f8cdf1525 0x12c2187c201061d 0x6aa692c105077a))))) (q (q (q (q (w 0x5bc3ba4d278456 0x34ae0da8c5c9a53 0x1df402b816f1815 0x34b6402882d0f3a) (w 0x202c4078ca31025 0x5bc0b987249a5f 0x19b633687a69a63 0x1cba699cb9f1a59)) (q (w 0x31643d64d3582e6 0x203c100888298b3 0x205448987ac9a6f 0x32458384129a73) (w 0x6840d2827c960f 0x34c45d087269a77 0x200402b87949743 0x27764ee880e9a63))) (q (q (w 0x293269ec51f0355 0x34cc3ba4d3f82de 0x200a605cc0b1a67 0x5cc668442d885a) (w 0x1aa42f68ac519ca 0x350652487ec99a3 0x2d0263acc750f4d 0x5cc0b8872304f2)) (q (w 0x5c40b787489a87 0x1d2c0ba876c9a8b 0x21ac0d54d479a8a 0x352e1be887a9a93) (w 0x35363ab84991075 0x302a6a7c8a90812 0x41c4094c0b9982 0x214c0d54d5190ba)))) (q (q (q (w 0x355624c88129aa7 0x102c3a284990e45 0x6aa6abc4fd1a9a 0x5e43924d598e76) (w 0x2252649cc930e92 0x34ca6adc76b0932 0x1d4a699c7951a62 0x134c3c54d559aaa)) (q (w 0x1de4269883c9abb 0x13f42648c5e9abf 0x223c269878698bf 0x357c6b1c4091ac3) (w 0x339420a8b1a9acb 0x355c2648d5a9637 0x35a613c8d489acf 0x317a6aecd5d1129))) (q (q (w 0x333c3cd4c5f9ace 0x353c27e47358e6a 0x5cc0bc874a999f 0x1c9c0b887229a9f) (w 0x10245ef4d679a9e 0x346441e4bdf9a92 0x35b62c284091ad7 0x1de216bc2d718d9)) (q (w 0x1e1a6b7c75702ea 0x10246b8c76502ea 0xa3442d4d6f9ade 0x1df442f87b910b2) (w 0x6e240dc81b10ba 0x11740534d7383a6 0x2b2a22ec13b0282 0x2a74208805101fe))))))) (q (q (q (q (q (q (w 0x1ed44178837118e 0x33044644d75902e 0x9e41ae4d778d5e 0x2f5a6bdc18b1af3) (w 0x1a745454d7d8676 0x2cc545c71b153a 0x231c34e8ad89aff 0x9e45a34ad98e36)) (q (w 0x29fc2bf85bc9b03 0x223a6c1c71b115e 0xcec6a94d858812 0x10546724d87867a) (w 0x23f647e8ce49b13 0x5c451c84c31afd 0x111c5384d7f8912 0x362e2848cd294e3))) (q (q (w 0x35fa6c6c335167d 0x27144164d7f9982 0x12240b88cb91492 0x33046bf8ad90166) (w 0x2b66059848902e2 0x91e0e18509048d 0x12f426085971585 0x283650682de9aff)) (q (w 0x20ac6c7c43301a2 0x2bfa6c8cad91982 0x115c5444aff8866 0x2c5c3648a8888af) (w 0x153257fcaff0a16 0xec4f146c98d92 0x128c26c8459028a 0x32a423e8113071a)))) (q (q (q (w 0x167464682d909be 0x10cc4b986c90b32 0xbcc4158359069e 0x2b640698cc11b22) (w 0x363c56c8bba88b3 0x2bfa22cc45905ea 0x116411284330c82 0x24fc696445995b2)) (q (w 0x333c35d86131a66 0x34b22ccccc11842 0x184c3518c0b169a 0x166466786bb0d5e) (w 0x308a320ccc11842 0x317c672885f1806 0x126449a4aff9aae 0x2f6463084c9020e))) (q (q (w 0x2d360b88d5312ae 0x1c42605cd3910bd 0x230457f4c238a12 0x35ea460ccc1137e) (w 0x16644608c5f867a 0x230604489e28b33 0x19045a68c5f13c5 0x16625a6c17101a6)) (q (w 0x25cc50681ab0156 0x2a9c1498b4d082e 0x2b6422c8bbb01a6 0x46465f459982e2) (w 0x190405389e312e7 0x2eec0698417085e 0xbcc0b88ad908b2 0x29e2cc834f06b2))))) (q (q (q (q (w 0x2bac23e80091181 0x29c364859d05b2 0x2eec2cc835906ae 0x70416f40a795b2) (w 0x2eec05382f501a2 0x2c6c27e40a795b2 0x2054083885e8383 0x126447b88a885b3)) (q (w 0x344112459981a6 0x1b6c23d464195b2 0xe4459785970d93 0x1002460c52314a2) (w 0x70247bc3931252 0x5c466087150b32 0x308451c41c188b2 0x20ac5d381c088b3))) (q (q (w 0x29e0538ad91982 0x12c39b81070e5d 0x2aba0e0c15502a2 0x20aa2ccc1a11862) (w 0xbcc5cc4aaf81a2 0xa5c6c68b4b15d7 0x3440e68a229637 0x20ac118850b169b)) (q (w 0x2e6614b8b1b068a 0x2b646608241014e 0x134c07c8ba4814f 0x2254013878a974b) (w 0x204c41387c510e2 0x203c48988589863 0x13f467284150096 0x223c51b888a997f)))) (q (q (q (w 0x34ce2048d5e9a5b 0x28dc41e4d3989fa 0x2cbc3644d579072 0x22ec3c146c98722) (w 0x80444449b39366 0x271441b4d7b902a 0x20046ba883c9b1b 0x35dc27e8d8d0812)) (q (w 0x23e44464d759982 0x224443f8887137a 0x255247cc813112a 0x20dc26785d7080e) (w 0x223c41187c110d2 0x2b2c41e49bd87b6 0x104441787b5102e 0x10e24dec9bd0812))) (q (q (w 0x54a226c44d145e 0x1b22565c253005e 0x18ec56546c98a46 0x14446185d50bda) (w 0x20441718a369597 0x6b408182df102a 0x26f40288acb02a6 0x230c51c80ad0bda)) (q (w 0x5c466088991aea 0x2ccc32686ce9aeb 0x19040538d750c9b 0x11ec00a8b329aeb) (w 0x20ac3208d7508fe 0x19060538ad91982 0x20ea599c2150de1 0x355c41d4d75938a)))))) (q (q (q (q (q (w 0x35de0e682de9aaf 0x2232299c51d0a65 0x355c2048d8f9a5a 0x3446bb8d5785c6) (w 0x2b640538cc11056 0x11ec226850e9aef 0x20ac1c886c914a2 0x2b646608d77155e)) (q (w 0x3445dd444d814e 0x27146af46c995b2 0x278c4de8c5f015a 0x6b45ef8a391596) (w 0x5c455382df0522 0x190466086c91aae 0x22ec43146c9814e 0x35246308c8f1916))) (q (q (w 0x30bc45d49bd8522 0x2abe3a288d50e82 0x323c64588e310c5 0x2b2e1488d4918c2) (w 0x105437b8ba7155d 0x23dc1718d8f1192 0x330422686c91056 0xd72226c0a715b2)) (q (w 0x34e2364c3370316 0x9ec3648d8d0e2a 0x6ea38accc113c6 0xbd40d1819f01a2) (w 0x1c54055892291ef 0x113417a81a3033e 0x24ca38ac1710c82 0x2abc239827b0d92)))) (q (q (q (w 0x3cc023804b0802 0x232454e88c70dee 0x248c17a80ab1472 0xbd441588f70e2a) (w 0x3304226819f0346 0x19040538ad902e2 0xf5401889a0814f 0x54c23d837707ee)) (q (w 0x35d402b80ab015a 0x124423f81711a9a 0x209c06985b5092e 0x113624c88710f8a) (w 0x11ea239c39108f5 0x1a4422680d10726 0x33042da88c30bda 0x29e053847f01a6))) (q (q (w 0x20b2226c8c9125d 0x54402b8d31020e 0x1132248ccc102aa 0x29c5d444978a7a) (w 0xb5e16b8bec8c83 0x28242e5832719d5 0x1b8c4a88cc5123e 0x1abc35a86b112fa)) (q (w 0x13ba358c56d09fa 0x1ac426884cf1686 0x161c05787a50402 0x1eb43cf878f0f2e) (w 0x1ac629187a70f56 0x2b7c2e683270339 0x1044267870919b2 0x28e446482ed05d6))))) (q (q (q (q (w 0x1e3c3cb89ab146e 0x1eac24c87ad0f3e 0x1c56133819c8d6b 0x1b741768c3d19b2) (w 0x11342d785c50822 0x14f44718a391192 0x1ad43d486b10f46 0x1e7c3c787971982)) (q (w 0x1e9c3d584990f5a 0x179c1338cf08d63 0x247c48e86c10c4e 0x18ec36e87090a0a) (w 0x8042ea88c909de 0x161c05787a50ada 0x1e7c3c78cc10586 0x148c3d387ab0f5a))) (q (q (w 0x26ac27c8d82815f 0x1eb466080af0f52 0x1ac43d387ab0932 0x2f9a057c0a70f2a) (w 0x2a8235acaa70526 0x31f427f88f7920a 0x24163d388ef0afa 0x24143d287b70b31)) (q (w 0x1ad413d835d0646 0xb8c3d48c5f00c2 0x1c6c22689ab0d8e 0x2bc3d1853d11c6) (w 0x5a46a38d4f0e4e 0x1eac24c87a70d62 0x34c66082410c82 0x29c2057c0a70f2a)))) (q (q (q (w 0x238c37b840f0822 0x190629e88c91472 0x1894133821f19e1 0x336456f819d0b9a) (w 0x18ec3848411099e 0x232451c82ed05d6 0x1eac4d58a370baa 0x33041618ba30f4e)) (q (w 0x1e7c3c7879701a6 0x1eb40578b4b0f52 0x284a176c523014e 0xcdc393835d06a2) (w 0xbb40b48d471a9e 0x2bc05387a101a6 0x1eac4d588e285db 0xbb43d18af70f4e))) (q (q (w 0x2bc6608b4b0f52 0x2ad43d242ed814e 0x1a046c5890109fe 0x33043d38a370f52) (w 0xbcc5f3833505c6 0x1eac24c80af05ea 0x1ac605387ad05da 0x1a0659f850b0d01)) (q (w 0x12643588a370f52 0xbd45f387ab066a 0x1eb417682e305e6 0x29e05780a71982) (w 0x351a057c4150e8d 0x2a9a176cb410676 0x317c358cb410526 0x10545d287230e92)))))))) (q (q (q (q (q (q (q (w 0x1dac3a98c230ec6 0x1c3a3cbc0a70eca 0x9ec0c5835d0646 0x91c3b184150e46) (w 0xb6c13f80270e92 0x1d343ae87970386 0x1d4c3b587650eaa 0x8046894247814e)) (q (w 0xa4c3b1826505b6 0xbb45a08c2306ba 0x5a405387531982 0x2cca176cd4718be) (w 0x1c3c3b147978a12 0xd7413f83230f2e 0xbb40e1827b05b6 0x5cc6a3872318be))) (q (q (w 0x9043a9824702d2 0x105439d41c3814e 0x1e1a123cd490356 0x208c3e08869004e) (w 0x1054176c88f101e 0x12c17082dd04fe 0x221c5d2878a8f2f 0x9fc33347b7911a)) (q (w 0x29d438787090da2 0x199e1ae83231192 0x70a482c33f06b9 0x10b439a41c399c6) (w 0x15b42d3442d9982 0xbbc0cd891d050a 0x151c66c865b0337 0x1c2437585bd0a8a)))) (q (q (q (w 0x232453a8d830dee 0x1d9c3b485a3146e 0x1d543a9876b0eca 0x2a7239ac75d0e9a) (w 0x1fc07980e70156 0x31f2491c145027e 0xcf4497cc8d1a7a 0x338c39a4a138676)) (q (w 0x330405385230386 0x134c6c141c38586 0x1c943a08747185e 0x357451c47358f2e) (w 0x1cd66608ba10e6a 0x268a142c2850b4d 0x19da4d1c1730096 0x2fe233bc60b1272))) (q (q (w 0x2cd42da4a71814e 0x70e67181c308fe 0x11e4075845312e1 0x204a4b8c0c90826) (w 0xd723dbc8950f6e 0x5416f4ab584ca 0x2bde0648ad988f6 0x32fa59fc0c91419)) (q (w 0x23244f186af0796 0xd7413e8237118a 0xbe40c482411426 0xf2c6688736918b) (w 0x8dc0d54b438762 0x2a9c509829306ba 0x10243998b4305f2 0x1d0439d872f1186))))) (q (q (q (q (w 0x90466088c502e6 0x30aa399ca710312 0x2316112873b890e 0x8ac1898597167e) (w 0x2a9c509835d04fa 0x23125a1c1890482 0x11fc5a18d090192 0x1cce53881890e66)) (q (w 0x1c963a384d30e49 0x2e843cbc7971472 0x20aa462c7331982 0x9fc618848715ee) (w 0x2314415c47f154e 0x29c466087331742 0x9f411583128e67 0x2cca462ca1306ba))) (q (q (w 0x1cd40c488c5033e 0x70c399850d14e2 0x1cec21647358482 0x7d44d1442d9742) (w 0x67c24386f10e8a 0x10b40c488c5044a 0x18ec39a847f15ee 0x143446185d50bda)) (q (w 0x29c466082410e66 0x10441b3442d8386 0x16b42d782ef0cb2 0x103c37b88bb089a) (w 0x16d21b3c8c90a7a 0xd9c3ad847f16e6 0x9ec1ae83230ad2 0x317c0c586b103a2)))) (q (q (q (w 0x29d43aa875d0586 0x1da43b085d50bde 0x243469f46598eca 0x1d746a28749004e) (w 0x31f2013c7550e9a 0x16fc24786970ad6 0x1d9c29e85a311c6 0x317c32c87650a1a)) (q (w 0x1bdc38485ed004e 0x1d8446488c30dba 0x1d543a9876b0ed2 0x3304120875d0e9a) (w 0x196621681c3014e 0x1cce5538293125d 0x1cd61208c5f05f2 0x1cee3c5816f1861))) (q (q (w 0x330451c81131265 0x10242b489248227 0x5bc62c87870eea 0x175453a85ef0226) (w 0x25e411d85650b2e 0x9e41ae8323045a 0x1cd42a88aa70e66 0x904216818d1982)) (q (w 0x9ec48241138cb2 0x21a462c1a1033e 0x44a11cc2391252 0x165c59f8225090e) (w 0xd74116823b0aca 0x1ccc13f82790e76 0x90439a88c5154e 0x44e2168659031a)))))) (q (q (q (q (q (w 0xc4a399c29d154d 0x694158835d042a 0x44c2868aa70e66 0x70c1208659031a) (w 0x9ec3334113885a 0x1d9435882b18ada 0x33045388c5f0316 0x44c3b1876b0ea6)) (q (w 0x3e433b442d814e 0x1d92013c749004e 0x10b43b3850109de 0x1d8c3b08201004e) (w 0x44c05387530ed6 0x15b461e40278386 0x1d1c39f8741085b 0x105469b89a28cb3))) (q (q (w 0x17b431d86590ccf 0x232446185d50dba 0xcf41ae826511aa 0x2a9c14982471856) (w 0x1c3c39f46778312 0x12c17046b18e5e 0x78432c82df02e6 0xb8646486dd04ca)) (q (w 0xd7419186670d61 0x17542f6863b05c2 0x1664615827f1186 0x199e0c4867711aa) (w 0x1b741918ab51879 0x218c2b688c90e1e 0x35245c38bd912ae 0x9fc1498c610356)))) (q (q (q (w 0x317c17c8677954e 0x70c66081890cce 0x1e5a333c0270226 0x2e840138cc11056) (w 0x2e943c146b18cce 0x21ec405888110f2 0xd9c2e2891e8f2f 0x28e467c889b0c82)) (q (w 0xbb4415853d1176 0x9fc2c380a70586 0x232437b86dd154e 0x1edc3cb871b0d8e) (w 0x44c6608667004e 0x1c3c3ba42ed8386 0xc8c176816f0f0a 0x9fc33b827906ba))) (q (q (w 0x1ac40c688c5154e 0x44c0e18cc10cce 0x13e449142ed804e 0x21f443c8af10986) (w 0x2324384887b1102 0x121c57b82248ccf 0x2bec491467788fe 0x220c64889b48d63)) (q (w 0x15b461647759116 0x245c0a58a8c8f6f 0x35ec40a85d50c76 0x30f445d87b71112) (w 0x199c33b86b10eea 0xd7447c826504fa 0x9fc0d2833b0142 0x6241208aa70e66))))) (q (q (q (q (w 0x1bac46486f70dba 0x168c4d6466794ea 0x21ec440887d10f2 0xd9c2c488928d63) (w 0x1b1c29e88bb0a52 0x232437b8cf90e36 0xa8432d82ee86cf 0x34b43ba8b5319b2)) (q (w 0xdec1b3888f1116 0x894568846908d6 0xb0c16e84130156 0x1bac46186a10e12) (w 0x232437b8cf914ea 0x23e433b86b1053a 0x6b40f0835d0646 0x199c0d081d11566))) (q (q (w 0x9040c488c90e12 0x70c08980a71982 0x213a14ec2ed004e 0x134c05580c91516) (w 0x28e44d9864d0986 0x1cec4158d3908b2 0x1bdc3578aa704fe 0x13ec4d943679192)) (q (w 0x1bac3ba836702de 0x1e5c4648a750dee 0xa74553827f0e76 0x44c660802705da) (w 0x338c3a540278386 0x1e92089c027014e 0x317c39a86b50562 0x6243d384150e4e)))) (q (q (q (w 0x1eb4053874b1982 0xd720e1c0270f2a 0x231435a82790472 0x1e9c1a084150e4e) (w 0x9c053874b0386 0x1e9c33b88e28387 0x29c3a587ab1356 0x1e8c66081c30f52)) (q (w 0x1882013c0270226 0x1c2448f891d15de 0x1b5c4be863b0dba 0x1d8c100856d198a) (w 0x148c16b84ff0a12 0x1d343ae8cc10586 0x2d0410d87690eaa 0x1d4c3b582f505e6))) (q (q (w 0x29c01382f70eca 0x9a400c81de8227 0x16bc2f9819d0362 0x103c2df86170ce6) (w 0x1bdc2478495082a 0x14f4464871b089a 0x33043b281130ec2 0x1d543a6875d05c6)) (q (w 0xbcc5a0821b0ed2 0x9c17b876b05ea 0xa1456f4019814e 0x168c19c85cd19b2) (w 0x29d437588c90e12 0x67456f8abe8227 0x24742b681128363 0x14f42a381b1064a))))))) (q (q (q (q (q (q (w 0x125437b87090b7e 0x1d9451b88c9091e 0x330400c87670b46 0x1d543a6875d05c6) (w 0xbcc5a0821b0ed2 0xbdc3a9876b05ea 0x20ca00cc0a7004e 0x102441a40278812)) (q (w 0x293449f877c8227 0x70e05387688363 0x338a0efc56d14fd 0xa160e1823985ee) (w 0x1d1214ec2f71695 0xb7c1a881ad19aa 0xd7413280c5154e 0x21cc17b83370312))) (q (q (w 0x1a1c10183be8563 0x15b44aa8a470ab2 0x89444384810a02 0x103c41d897116a2) (w 0x21740c6847f0742 0x336c6158a390812 0x18ec36882b11aba 0x143444885d514ea)) (q (w 0x209c438887f053a 0xbdc142888d112a 0x70e00c8cc10386 0x1d14101ca4f0d91) (w 0x1da417b88730f16 0x29c0e1816f02e6 0x4416d41c38032 0x6ee62f83510376)))) (q (q (q (w 0x1d7c20a87230d92 0xa1605387650032 0x9045cc845f1471 0x333a158c0191982) (w 0x1abc2da876316ca 0x232451c81df0eb6 0xac43b385a318a6 0x1d94142874909a6)) (q (w 0x1d343ae81c31982 0xa16053876b0eaa 0x6420a82030e45 0x80e05387650ebe) (w 0x15ac3b18669199d 0x29fc0ef875b0d5e 0x14342d18c531192 0x1d242698b4b0ece))) (q (q (w 0x330414287650406 0x1d343ae81c30032 0xa16053876b0eaa 0x134c3ad810f0e91) (w 0xa5c158831b0992 0xbd45a083350ed6 0x64053828505e6 0xb5e23f8b348563)) (q (w 0x168c092ca37024a 0x70c66082b10ece 0x29c14282e30ed6 0x1d9c2d188ca8563) (w 0x1d8429e82ed8d02 0x2d0419a87650562 0xa1417182f305ea 0x1dac0e180191982))))) (q (q (q (q (w 0x2c3ac4285814e 0x2d0401d81cd1446 0x362c1a285991a86 0x5cc3918169052e) (w 0x6ec1ae42b19a8a 0xb8c09241bb866e 0xac43b385a30376 0x5cc391876b0ebe)) (q (w 0x2d02092cd4502d2 0xb8c17982f505da 0x4943b0853d0406 0xa146a283370eca) (w 0x29c66082410ed6 0x1e02092c1c30032 0x8e4092420389a6 0x6ac1018af0850b))) (q (q (w 0x2f5c4ab8d49170e 0xac632c873c8407 0xbb607981530096 0x358219cc7810355) (w 0x1bdc51c8aaf082a 0x121c4cc43679192 0x2b0c25c445986ce 0x9f225cc36f0792)) (q (w 0xd722b5c3130422 0x2b622c4c3370312 0x11641b380c908fe 0xbdc2b585890be7) (w 0x63a30bc2f90a1a 0x9f40d3822b05da 0x90417b858904ca 0x232436e82f70be6)))) (q (q (q (w 0xa7430b88c30bda 0x640e18125050a 0x23520c7c2411982 0x185c17b858905c2) (w 0x640e18285053a 0x4940c782411982 0x2c1c22980ec84fb 0x11fc16f847903ca)) (q (w 0x9f422c83670192 0xa1414e82f7031e 0x330400c81c3024a 0x31400d8d0281db) (w 0x63417b8c5f137a 0x121c4b88552818b 0x26f4431859108fe 0x9e41a88bd71916))) (q (q (w 0xa4413f818d05ee 0xcd418886f0831f 0xbdc062818f06ba 0x218a062c18d0a1a) (w 0x2f5c6458b87136a 0x9fc3648c5f06a2 0xcd41ae41e58522 0x3140f28203031e)) (q (w 0x63417b8aa70522 0x1c2437580ed05f2 0xa744648a750dee 0xa146608019024a) (w 0xcd46bc40c58386 0x196417c856a81db 0x1b7411c850d0e7a 0x2e842c482651192)))))) (q (q (q (q (q (w 0xa740b982f71982 0x640e18125018a 0x13ec565418f8482 0x5a40768cc1154e) (w 0x63c14282f90032 0x49417b80c5053a 0x49646c80c58032 0x1e840c684431579)) (q (w 0x3143a5812505ee 0x193200cc0a70032 0x3045fd40a78196 0x1d942448848818b) (w 0x63e5048858824b 0x278a0e1c9f70e8d 0x29dc5fb41e58802 0x24dc34442038386))) (q (q (w 0x2f1211ccc030246 0x9f600c817f0196 0x80a142c0cf1419 0x8e214ec27d1926) (w 0xb7426f841704fe 0x35542da80cf050a 0xa7423f8d5b1802 0x8e6062827d0032)) (q (w 0x278a13ec0cf1789 0x29e11c8019014e 0x28e211cc0cb15ad 0x61411c42859ade) (w 0x2f8400c80a7053b 0x27544f140a78032 0x29a065c0cb05c3 0x10cc62b40a786b2)))) (q (q (q (w 0x6405380ca85db 0xfaa053c019053a 0x64465e423d847a 0xbe61618cba853b) (w 0xc2a188c27b1ad1 0x304186430b8182 0xc260608308861b 0x245a1a8c0c10d11)) (q (w 0x138409143678182 0xfae2768d248247 0x2ce20b5c34902d5 0x145c2bc44598326) (w 0x13c62788a4489db 0xa3a2a9c1950ddd 0xd1c4a6428f8692 0x15e60608a8c8ad7))) (q (q (w 0x28822f9c0c11985 0x13cc4e24617832a 0x18860608ab889e7 0x193a326c4e318dd) (w 0x13ac53e464f868e 0x138e27189f28ccf 0x206a32fc34b0cbd 0x13842b4467790a2)) (q (w 0x1a1e0c1892a8ad3 0x32ba344c17f14c9 0x30451546b18692 0x181e1a386068d6b) (w 0x310a36bc3491599 0x30442646ef89d6 0xc3e060830e8e67 0x13ca270c4e11631))))) (q (q (q (q (w 0x13ac55644f38696 0x58460b816489d7 0xb740ac834c8e6b 0x620acc359052e) (w 0x1dd443d434d996e 0xdbc591473b911a 0x10de1e78437089e 0x19dc49a841f1851)) (q (w 0x8942da820309fa 0x3cc0c1818502d2 0xd340888c2102b2 0x56600c817f014e) (w 0x2aa2101c22b042d 0x564065434d8222 0x56400c82390032 0x566494891a8197))) (q (q (w 0x5640678111180d 0x641ac80cf05be 0x29c39a80cb014e 0x56600c80cb019e) (w 0x2bac19a81cd0d01 0x56414b8a2305ba 0x6405380cb019e 0x1cbc0bc87528033)) (q (w 0x32e0878716814f 0x1cfa067c96f0f45 0x5661008d3704d6 0x7362268a3718e1) (w 0x1e34025816d173d 0x33043d6874710be 0xcd41998c608473 0xcd41998bd68cef)))) (q (q (q (w 0x1d6619b8b848e6b 0x34ec3afc33b06b9 0x57c1be88548eeb 0x144c607479788d6) (w 0x15b4662891f123a 0x206e11d86f08f6f 0x1bfe34d86ff0fa5 0x21bc435899110c5)) (q (w 0x9fc6478c8910ee 0x213600981e49057 0x20ae647882b10cd 0x200a431c4d30385) (w 0x14042f84803890e 0x432245f18ada 0x11340e688a28c8b 0xcd410986f0839b))) (q (q (w 0xccc19a8aec90ef 0xc8c5a948a397d6 0x7360e68d8e918b 0xb6a427c487109d) (w 0x1b7413f88a111a2 0xcc15384589197 0x15642e685bf03aa 0x254445785290aae)) (q (w 0x1b7c37088a112fa 0x14042d185850dba 0x1f7c3ed853d0ada 0x1f543f087e30fb2) (w 0xd1411846df8fba 0x1cf2370c2970a16 0x327a468c87b04d6 0x352464585bf0a7a))))))))) (q (q (q (q (q (q (q (q (w 0x265c4658c3c91f3 0x168c280853d0ada 0x2044407880d1016 0xdfa465c0c1102a) (w 0x2dfc294839f0d0a 0x203c28081431902 0x208c441887b0e82 0x2a7438d86c71116)) (q (w 0x1f8e00c87e2920b 0x6542fa86230371 0x144c28b8c4a8373 0x88c15181d30372) (w 0xd9c187830d04a6 0x24e4368893d0402 0x6e6083860b0c1e 0x1eac3d1803511c5))) (q (q (w 0x7d4184430f8f4e 0x86412e490d8646 0x186c2438c608433 0x22342438848922f) (w 0x200e40188129237 0x26ea491c2770189 0xa3401c4925835a 0x1dc43a784d30932)) (q (w 0x1054395818b031a 0x1ebc3e687dd0fbe 0xe63f080d50faa 0xe2146c4d30e41) (w 0x2d2c0b487e30032 0x13a43e9403986b2 0x1f7c63c834d0f9e 0x5bc14644e98d36)))) (q (q (q (w 0xa8c0e98458851b 0x164429485590066 0x15b4280897f0b9a 0x14f43ea86df0fb6) (w 0x1bdc4c4897d1142 0x1f6445d86f912a2 0x1f743f087df0b46 0xa8e56d84fc83a7)) (q (w 0x1d3c17b8a4f0b11 0x74c151845982e2 0x1054395828d0ee2 0x1c0449884e90f22) (w 0xc043ec88bb0dee 0x1f544bb82250072 0x1f743e687af0fae 0x1f843ef85a301aa))) (q (q (w 0x1c42274c7e30032 0x105439581bb05ea 0xa343b887d70a1e 0x1ebc3e687dd0fbe) (w 0x1b7e3f080d50faa 0x1bdc059810f0dfd 0x319c2e0874f163a 0x1cac0dd82e305ee)) (q (w 0xa343b886df14f2 0x168c2748c7b0f22 0x1ebc3e687dd0fbe 0x1f8406a87d50fae) (w 0x1f8c112801912ee 0x1c6413e44e98072 0xa8c22c872a8dbf 0x1c043b88931082a))))) (q (q (q (q (w 0xc042de81d3051a 0x1f343d787d70faa 0x14f43ef85a301aa 0x74e3f087dd0fb2) (w 0x1d3c06482f715b1 0x1e440e9847f0932 0x643f080d50dbe 0x32627480390fc6)) (q (w 0x1f743eb81bb14b5 0x132420e87d28377 0x5c41a189890986 0xbdc2e0874f0dee) (w 0x1dc419b81bb05c6 0x1f343d787d5051a 0x1f8c3ef85a30fba 0xb5c06a86df0f22))) (q (q (w 0x13a406480190fc2 0x2c6c37040c98072 0x16bc2a28a7a8377 0x29ac2e085c30b5a) (w 0xb8c17b88af0e9e 0x8ac2ac835d0da6 0x240427f821b03ea 0x228c1188aed0ada)) (q (w 0x362c2cc83450fb6 0x1ebc3e687dd0376 0x644bb87e10faa 0x32414b80390fc6) (w 0x2d340dd80c88073 0x2faa01cc0c90072 0xd7201cc0390032 0xd645a740c984f6)))) (q (q (q (w 0x20ac43941bb86b6 0x9c413982db191e 0x74e36281c704ca 0x21dc109831306b9) (w 0xe428681bb03a6 0x23e20ddc03911f6 0x2e1c64f89570be2 0x8345eb8c611a92)) (q (w 0xd3c5308cc703ea 0xb8c179835705ea 0x2baa0ddc0390376 0xa5c5a5834f0d02) (w 0xa444a941bb8376 0x7260e482db11da 0xd3c643820d198d 0x13d428d81c906ae))) (q (q (w 0x204a0ddc0390376 0xac20e4c0c11196 0x86e61581d3882a 0x1c7437586e30e76) (w 0x994146c1c914ea 0xa460dd803904ee 0xa8e0b88d4f0e45 0xa4418982571099)) (q (w 0x9fc286803904ee 0x954378828c8523 0x9dc138826505be 0xa4428681bb0072) (w 0xddc0f2429184fe 0x1a8424382b188d6 0x1bc40e48c2b1186 0xb6c055825904aa)))))) (q (q (q (q (q (w 0x994112829105ba 0x6ec01c827704e2 0x327418742918a1a 0x105432c42d79746) (w 0x95406882de85e7 0x99413f828d0626 0x86c48240d18a1a 0xa3438e81950dc6)) (q (w 0x6b412a86f10392 0xb6c05582d70546 0x9f406882dd0826 0x6ec286829108c2) (w 0x9dc138835b04ca 0xa4c12340d18072 0x726139827704e2 0x2ac46186a10561))) (q (q (w 0x96416e8277018a 0x6ec06881c905b6 0x30ac11284870072 0x3052062c03904ee) (w 0xe406880c50392 0x2132062c039169e 0x23b45e082771252 0x278a062c0c50072)) (q (w 0x71c130805f00da 0x316062803906ae 0x34604481330109 0x4ce3df882115bd) (w 0x295a0ddc2a715bd 0x22ac61e41c780c6 0x14f444d889d11c6 0x1c6c36388c90dba)))) (q (q (q (w 0x121c23c82248393 0x61c09d421b88fe 0x95623f8c76848f 0x9660ca81970b29) (w 0x1e6213ec31304bd 0x3134146c7a50dde 0x1af426d42918f3a 0x27ec1ea86ac8527)) (q (w 0x11344b085af0b5a 0x2852151ca7511ba 0x3a2158c9150872 0x14cc36d42d788a6) (w 0x19cc0fd819c85b7 0x26da0fdc817106a 0xbe442142dd882e 0xbd632586b485bf))) (q (q (w 0x1af45448a171585 0x4ce2b6813285f3 0x71a187c0cd15ad 0x12343ab43138186) (w 0xd1605f89d48687 0x1121acc06b1371 0x8d60418089046a 0x2cb2209c95b112d)) (q (w 0x15b42ad441d8726 0x3bc15c80a888a7 0x1bbc42f42b981d2 0x215a22cc889107a) (w 0x2c23d418f831e 0x28f43d244e9801e 0x12b227ac79d0f32 0x1d1a299c15b020e))))) (q (q (q (q (w 0xc145044599809a 0x1aa4384855b0dde 0x32b446188c90daa 0x17c60ad856d0182) (w 0x192e011827b0115 0x1a0642c88450f4d 0x56c0608cf711ad 0xda41b584da8d5b)) (q (w 0x6d431c825286d7 0xf9c149463982b6 0x17c2149cb0f0a12 0x3f435645f18772) (w 0x17c434046d38652 0x12b40798c408be3 0x29d44b08475082e 0x14cc5d4815b0182))) (q (q (w 0x13742618475082e 0x56c0608a7512c2 0x1d5c0b88cce8d03 0x2ffa36dc15b0f32) (w 0x24e42b446818d02 0x1b865cd87a68dbf 0x56c53a808d18ad 0x2344d3882c811b)) (q (w 0x1a1c061816101e6 0x348a37cc189011b 0x255433f859d0dce 0x16b41de84170822) (w 0x360c56285330b42 0x1ab441b8961064e 0x1e643f4810714ea 0x205c3da883b106a)))) (q (q (q (w 0x31426d83d3105e 0xdac22a84a30df2 0x304340847f09ba 0x220a299c15b0986) (w 0x29d420489610be2 0x1be4299815b0182 0x13741b584550946 0x2ffc26180c10d02)) (q (w 0x9940e488368a67 0xa8c17182e706ba 0x3043568323064e 0x56c08387b5102e) (w 0x20ec3cc88330fd2 0xa8c27381568393 0xc9419383bb07e2 0x1fdc0838569158a))) (q (q (w 0x21a43e0882310f6 0x72420487a7111a 0x17b453a89611272 0x2ffc0ad80c11186) (w 0x128c0628189011a 0xa4c0ad847f0182 0x130c26e836b0a66 0x23665c868108aa)) (q (w 0x1d8a0e4c38d121d 0x28f4498888714da 0x2a1a151c15b1186 0x5421c6c51b0a3a) (w 0x287a273c15b128a 0xa5c58645338402 0x16844c1429794be 0x29d40ef8a3d0da2))))))) (q (q (q (q (q (q (w 0x18e22b4c15b0772 0x6d439645f180ae 0x8340d546818e7a 0x1ab618e831b052a) (w 0x13d4148848f0ba5 0x29d44b087ab0f3e 0x56c20284071472 0x11de20b84768523)) (q (w 0x85a2e9c48f1401 0x42c0bd46f98076 0x1184279829082f7 0xe5c48c42918b0e) (w 0x20d468c85588dff 0x72c29c4701907a 0x30fc2b44711872e 0x203440a880f17d6))) (q (q (w 0x315a2b4c15b1002 0xd74093831b0b2e 0x153c13981e703de 0xe5c0e587110a6e) (w 0x15a238ccbfd066e 0x15a60ad8beb0032 0x1bd60ad86f50e01 0x258435f8b810959)) (q (w 0x1e6437a8a750a0a 0x7ec0ad88170f6a 0xf4c23e84170822 0x1b6c48f890f018e) (w 0x1abc36e85af0b5a 0x346441b88c914fe 0x1ed441e88311076 0x56c1cb8523105e)))) (q (q (q (w 0xa440418d6683f7 0x13a405580c7000a 0x1c32148c4c31622 0x128c063847d082e) (w 0x49c098829108aa 0x7ec1cb836b01e6 0x4c60ad84c30b0e 0x11540fdc0c70945)) (q (w 0x23a2148c47508fa 0xcdc098831b0b2e 0x15a45a686c301aa 0xe5c14884c3011a) (w 0x136c1b8815b06d6 0x15a46598291089e 0x23426e836b0e32 0x4c65ff83970986))) (q (q (w 0xa8a2b4c2fd0b11 0x15a422e86db02d2 0xc6c356829512a6 0x258435784ad01e6) (w 0x334c07b8a751192 0xa8e0ad83370a16 0x11765f4865f0fd1 0x15c43c86390fe9)) (q (w 0x7d413f845d147a 0x12b4079831d0636 0x1c744b085e9127a 0x13d406a8a750e36) (w 0x32cc151829701ee 0x136c1b883e9066e 0x137404684c317fa 0x142c35e8a89082e))))) (q (q (q (q (w 0x4c65ff815b0262 0xa5e227845508e9 0x2ff2151c26716d9 0xf844ae4455811a) (w 0xa5c26d445d87ce 0x13d622a813108ba 0x1534004847101cd 0x11d42ce82910946)) (q (w 0x49c09684ad082e 0xcdc261831b01e6 0x93a093c15b052e 0x15a40418265137e) (w 0xa4425180090312 0x165c0d5847518ae 0xbe4579856703ea 0xfa41f382971966))) (q (q (w 0x24f4093829507c2 0x35453a871d12c2 0x136c0ad8cb30d86 0x1154098836b052e) (w 0x136a093c4f509ba 0x332a096c37106e6 0x49a148c44f08b6 0x56c27a812d0072)) (q (w 0x21ec0da87f68073 0x1fdc2f887a6824f 0x2294294412d90f6 0x1f4c0fa81b500ae) (w 0xf9c1f0845d0ace 0xa5c29e84ff09b6 0xbe43ce80f710aa 0x32cc1b5829310b2)))) (q (q (q (w 0x214c09884dd10ba 0x1fb40468805105a 0x643e942938072 0xa4c14884db08ba) (w 0x2340988039100a 0x123c46d401982b6 0x2360ad870c8073 0x312098c18513c5)) (q (w 0x309441d40c582b6 0xc2c4e98b528523 0xa5e0ad88b88527 0x5520a8c15b02a1) (w 0x56c233415582b6 0xf9e0ad84fc85f3 0x55a0a9c15b02a5 0x56c257415782b6))) (q (q (w 0x11560ad84ac87d3 0x11aa22dc15b0955 0x56c236445d82b6 0x11a60ad846888cf) (w 0xfda235c15b0961 0x56c46343f782b6 0x11c60ad8a3888db 0x2a4a251c15b146d)) (q (w 0x56c54a44ab82b6 0x12be0ad88dc895b 0x1c6a258c15b0ba9 0x56c53a44db82b6) (w 0x13d60ad88c289bb 0x15e227ec15b0e39 0x56c57c454d82b6 0x15e60ad8a9c8acf)))))) (q (q (q (q (q (w 0x3522eac15b12e9 0x56c5b040d582b6 0x1b0e0ad8a908be3 0x2cea0a1c15b0285) (w 0x56c47146db82b6 0x5ae0ad816a8deb 0x1982386c15b14fd 0x56c656466182b6)) (q (w 0x13be0ad84ee8e33 0x1c3a2aac15b0aa9 0x56c35b470f82b6 0x1c6e0ad89408d6f) (w 0x119238ec15b1795 0x56c2b5446582b6 0x1c860ad8cfc8ad7 0x333a310c15b0c41))) (q (q (w 0x56c382472b82b6 0x1e460ad8d0e8e0b 0x732320c15b0c81 0x56c24b41cd82b6) (w 0x77e0ad81de892f 0x6c23cbc15b0f2d 0x56c0e041b182b6 0x1ebe0ad8b008383)) (q (w 0x11323e7c15b15fd 0x56c248444d82b6 0x1f4e0ad8a768923 0x29ca142c15b0509) (w 0x1a8422e415b82b6 0x316c16f87928fab 0x11c20089be85bf 0x1f661be84668faf)))) (q (q (q (w 0x1f6e0a8893f192d 0x268233ac00b0ce9 0x26823eec43f0136 0x542224c449011e) (w 0x23e05680d9011e 0x2f5a056cb091071 0x100468f47e185f6 0xbf43f047e39116)) (q (w 0x2c00987e28fc3 0x20ae2f684f48fc7 0x340409d483182ae 0x9e401d833d18be) (w 0x2843258bd69087 0x8c6be48459086 0x1f8442280e70276 0x3245eb48459086))) (q (q (w 0x1f8405081350193 0x1fc3af8bd6909b 0x211442680e70046 0x1d0c3c488430fc2) (w 0x5843d4817302de 0x39a3afc7e302d2 0x4bc094835d00fe 0x2dc41ff8d1e9087)) (q (w 0xcec1ae814500fa 0x3ac011802517ae 0x1f84445886f01ce 0x4ac05080c880fb) (w 0x1f63f0884300fa 0x2f404380471061 0x22c07284791096 0x1fe4680814517ca))))) (q (q (q (q (w 0xcf462f8a8f05ee 0x3cc03e82790076 0x21e1bb845c80fb 0x5bc3a1807d0f11) (w 0x1d7c3f1816902e6 0x604035891080fb 0x5a403e87a902ca 0x2b5c3a1407d8fc6)) (q (w 0x1d9c0b881790f52 0x1f60b487e300fa 0x32606082c11021 0x22a17bc95109b9) (w 0x153209ec13d01c2 0x9ec042475f8402 0x1f860c18160810b 0x227a3f1c3a9145d))) (q (q (w 0x210e0a38cc104d6 0x232422c5a31431 0x107c235484d883e 0x21de51a846a90df) (w 0x11a244dc2b7166d 0x884186489f928e 0xa2416a48a1844e 0x41c43b89129147)) (q (w 0x2296025815290ef 0x17cc405856b0fc9 0x22ae20f84548be7 0x201245cc93b0619) (w 0x136a0d8c1b10fb6 0x2cc23447db8dda 0x133436940b3891a 0x230e35084668da7)))) (q (q (q (w 0x107c463cbc909b9 0x64c0cb855c9193 0x235e02b81569197 0x11ac0ab83f508cd) (w 0x238e07d816a91bb 0xf9a474ca1b09f9 0x2c07448ed8992 0x22c044812911f3)) (q (w 0x4dc04548fb8036 0x240619b831c826f 0x2416106827117b9 0x2a0a487c6d509f9) (w 0xe1a488c56d19ae 0xe1e1ff8401078a 0x30d248ac4cb07d1 0xee447449198396))) (q (q (w 0x3d607a815291d3 0x1f92494c2170631 0x1e4a497c0c10582 0x5644ee493382e6) (w 0x26820acc25104a6 0x2b1404b843d005a 0x54c35487210d86 0x3e42bc84f50bda)) (q (w 0xefa361c4710742 0x121433f43bf87aa 0x3f448a43d58902 0x1f563ea84f4922b) (w 0x168c386493786fa 0x10041d48b709277 0x1a8427a43a987fe 0x15724a0c2f9127f)))))))) (q (q (q (q (q (q (q (w 0x33ec3ce490f921e 0x150a4a2c6fd08ba 0x251e3fc87a900fa 0x253642c8107101d) (w 0x16424adcaa30961 0xa242a6495d8b46 0x1c8c174874492df 0x11744a186b492e3)) (q (w 0xd942ab88209287 0x10f4215497586c2 0x212a233c45d08ce 0xdfa4bbc0bd12c6) (w 0xd2401a4979873a 0x22fe45f815092fb 0x136a4bfc18d0115 0x5c43b049839756))) (q (q (w 0x122439149898f46 0x11c437484689323 0x112374c4db0d3a 0xbdc504404587ca) (w 0xf961c8822485ef 0x278a4cbc2130ac9 0x20ac489499984ee 0x1bb40e9873a9343)) (q (w 0x74e27e84db0dc6 0x20c2232c4c908c9 0x1172418c14712fa 0x269e24489a3816a) (w 0xb0c1608015175d 0x9824d6c06f1722 0x26b403789230c62 0x27bc6644631806a)))) (q (q (q (w 0x18c601a86310586 0x1f2c16081851809 0x18c41a382c30182 0xd40628a9f006a) (w 0x1f2e06280f68c63 0xb12318c631028e 0x121c1f342c5830a 0x9ec17e835c9247)) (q (w 0xd1c47a49ad831a 0x26ce205863091eb 0x7020e4c3690391 0x51c24841c18696) (w 0x56e060815a8697 0x23ea248c34909cd 0xd8c3ee44e7830e 0x3d61a480f48fbb))) (q (q (w 0x6e21a4c4611289 0x30436141b98182 0x7261b681c88d87 0x18d21b6c3470c71) (w 0x330409646358426 0x18e63388224825b 0x23ee17e82fb0355 0x2516204841500b5)) (q (w 0x221a4dcc06d1999 0x26f63d789bb890e 0x2aa205fc0bf17e9 0xe544c649c5821a) (w 0x1f6605e87d8872b 0x1a6c2a1890b08b9 0x1a6e35d86af0c26 0xb6a4c6c4331535))))) (q (q (q (q (w 0x2eda4e9cb2b072e 0x163464149ef864e 0x107c4db49f388d6 0x16662cc87ac93ef) (w 0x1a92506cc6308e1 0x2ddc3d546a58afa 0x284e3a5879d0f5a 0x285e3ad80b10fd9)) (q (w 0x200250cc2e9095d 0x286e3cc882d020e 0x286a107c20f17b9 0x26250fc94d0812) (w 0x229c2df4a218542 0x229e26d88af095e 0x288e3d18ca30f55 0x13d2361c4cb0d85))) (q (q (w 0x20f2395c72b1262 0x15c41b4a2b8992 0x46409f4a358f4e 0x28ae515882c946f) (w 0x50251cc37d05f1 0x25ac2604a45807a 0xbac1c7496b897a 0x29a21c7c4930936)) (q (w 0x6ee24784950376 0x1e8a249cd4b106d 0x30dc24dc7f3017a 0x293623482f91392) (w 0x1fdc3f98c3d0ff5 0xbe452680ce949f 0xbe668583e6819f 0x351a526c4431359)))) (q (q (q (w 0x125c3d54a57866e 0xd745d182e30f4e 0x1e8c52b803502d2 0x2f8a01ac27714aa) (w 0x2f9a52ac35d05f6 0x293452a8333066a 0xd60b4803504ee 0x2a82526c01b168d)) (q (w 0x188252ac37d0a02 0x341c3f64a578402 0x20fc52a885494b7 0x231a41fc85d10ae) (w 0x295620f884d15d2 0x306252fcb630a4d 0x1036238840d0996 0xdb2265c3ed13c5))) (q (q (w 0x2c9202ac1ff00aa 0x7542944a618176 0x127423c4a6583ba 0x279c585442f885e) (w 0xe2e284838b189e 0x279e40685011015 0x98a535cc390fe9 0x23d2536c06f0d9e)) (q (w 0x1f8c1ba4a718402 0xe9422447e396ae 0x112634883f6874b 0x54a105c62f0415) (w 0xccc68b4a739056 0x29de1998b9294eb 0x29e620f810708d5 0x16542c8841f133d)))))) (q (q (q (q (q (w 0x21b46428840933f 0x210628c851310a2 0x1cdc3a289f70e8d 0x288e4d58a2293ef) (w 0x2244449842d1109 0x2c4cd442d90fa 0xf861f08a969337 0x1a7a53dc3c716b5)) (q (w 0x10fc214469f8726 0x28ec354846b07d2 0x10a6318872109ea 0x10245fb8ba70ef1) (w 0x23c43bc4a3b8f0e 0x3082478c40917ee 0x89253ec4c3097a 0x115c23a4a3b9476))) (q (q (w 0xeae00883aa88af 0x29fe32881cb19e5 0x2f43a48ac10ed9 0x1e2c243845d134e) (w 0x24fc51d80c50ee6 0x1d26007801306ee 0xd1c0b28baf0ee1 0x4c00787490f96)) (q (w 0x1d260628773002a 0x1d263a488f10f0d 0x7c61d781f10a9d 0xebe29e84870899) (w 0x24ea1f2c3e50801 0x206c2b247718afe 0x23d43e88ce69037 0x1412478c20106ce)))) (q (q (q (w 0x67430c87d106da 0x23c413382690bbe 0x1f82478c201198a 0x28ee07987e18186) (w 0x5d424480b51549 0x59c0bf81169507 0x143208bc0cd02ca 0x27ac4a9827d14ee)) (q (w 0x1024318427d8426 0x18c2545c0c1101e 0x2a2c16081850996 0x1562265c7cb018a) (w 0x11c2545c193032e 0x26cc3a14a8d99de 0x1fe4064897d030a 0x61457e40c9818a))) (q (q (w 0x224425687669367 0x61418781811096 0x3143fc80c91852 0xba444844ad84fe) (w 0x2c406484aa951f 0x9fc06287f9151e 0x1eba547c4ad0f52 0x6346144a91890e)) (q (w 0x158456788389527 0x31b402380570a1e 0x6d431d887d049e 0x7d438e84b1035a) (w 0x2a4c1ae8265162a 0x1f7c0648a8f0ece 0x2c4c25687a90ff2 0x31414d82af0342))))) (q (q (q (q (w 0x2a3e5d388388343 0x184c425815300ae 0x3242bc84b1017a 0x1f407980c50ff2) (w 0x1d0c41588a49527 0x1ea43ef80c91526 0x1f40d080f3095a 0x184c06484b08343)) (q (w 0x5b60b688a4895b 0x19c402b8a8f1095 0x5b43a1807d02a6 0x3143fc87df0192) (w 0xac441c416d895a 0x43c02b884b0156 0x1c5c0a9867102a2 0x3143fc80c900fa))) (q (q (w 0x1f7c256816d0f12 0x1274054416d8342 0x212c05580ef01ce 0x51c064894702aa) (w 0x2d9443e42b180fa 0x2a440da88391096 0x24f435782530812 0x11c158860f0c12)) (q (w 0x216c01180890d72 0x7d420a80fb0e86 0xccc1aa834f06a6 0xc8444587890e6a) (w 0x224c03e87170636 0x1f7c064816d01e6 0x22440d080c50ff2 0x1ea40c08c2882db)))) (q (q (q (w 0x2c4236416d82da 0x1d9c06287f90192 0x6740fc85d68563 0x19cc4aa824f0122) (w 0x160c152854701b2 0x180c2238411081e 0x12ac50c844d0c76 0x126417484b108e2)) (q (w 0x21b441287c31122 0x1d9c06287f90192 0x2ee2048c7df02da 0x1d0c4258065030a) (w 0x102420a87031072 0x222a032c0c908e2 0x275420640918122 0xc3c0b081110216))) (q (q (w 0x61461341f98192 0x212c448849903f2 0x1ea404880ab016a 0x1d9c06287f90562) (w 0x24603e888b02da 0x17620fcc4d31125 0x1940fc87890216 0x222c0b6804700fa)) (q (w 0x22b42bc40658122 0x184c4718789066e 0x2c40d080c90962 0x1ea403e80c50ff2) (w 0x216c0b6876700ca 0x324079857883f3 0xac44ed86b88563 0x2c402381a103f2))))))) (q (q (q (q (w 0x1f441c80c50ff2 0x24403287a900ae 0x1960b687670fbe 0x172c24a844516c5) (w 0x25a421484c90ada 0x22444458893151a 0x179443e8695036a 0x2f405b89770002)) (q (w 0x1b1c4a8804700a2 0x13744d085790e42 0x20943e1807d09b6 0x3143fc80c910da) (w 0x1ea43ef81071072 0x24642d80651022 0x269c169837714b1 0xd120b6c0b505d2))) (q (q (w 0x7e641c81a18306 0x224a158c4991121 0x1f406482b11492 0x24442d81f90ece) (w 0x14430b40919612 0x99c134836d0d6e 0x112c442842d0402 0x1ea43f5887d0a1a)) (q (w 0x10543a1818d068a 0x1fe443688250f86 0x2445848839018a 0x224c40887190dc6) (w 0x24603287df1116 0x18841148029006d 0x160c2f381f7049e 0x2a34226891f0bee)))) (q (q (w 0x16bc2e285c9082a 0x126417484d309a2 0x2443b38b7b1352 0x136c371893d115e) (w 0x222c44888930e32 0x1fe4032881100fa 0x21b441287c3018a 0x14da01bc7df0192)) (q (w 0x19629d85bb010e 0x11aa03ec01313b1 0x1aa40808579012e 0x61c09e408789ea) (w 0xdf4243845c8123 0x4400588f2827b 0x30f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(12,1094496220117393614),(19,126457662546022),(26,6899870500373311791134),(27,16241770610),(28,299615342713873994420368801832),(31,7563957798873827778696),(34,111611974221965),(42,3800385095994014294027),(50,846820808462146878622522613782),(62,1058466322848080014),(66,761188061149233288),(67,3357640721874572009491),(70,414381199000584218),(71,5801462419665033234209012604674067),(72,544759208005242478348265988236),(76,34456821090472030252523530),(83,837753103238774817),(86,16242032754),(87,9664692337),(89,12618117929806504124441),(95,96217939001497),(96,516155),(98,183),(100,16241279039),(101,120409074057373),(103,846820507706706249576388157522),(104,6973661979718022447240),(106,11677450286),(110,65590129361330985631858828),(118,842274296999182481),(122,8296213649545309759541139105619982),(123,12215107647),(132,222849156487367541195838472202),(137,128656685801578),(139,981902928750305422),(145,1558295504352665629),(146,117657945636953),(147,1035927977369919527),(150,69519949954314326900072490),(152,13825745055),(153,579393721486876025016562384936),(155,66799645508284469707153544),(156,14832607381),(158,12618117938602933084182),(161,4243233078742872473638),(168,10551816850933027127318),(169,10551816850933027127310),(170,10551816850933027094542),(171,10551816850382935736334),(172,747786512751654489700100784142),(173,409860003831472150),(174,128108541436054),(175,12618090910408166268950),(181,10551785325185745502233),(182,6937351677399448699154331171479577),(189,968376734893449369),(192,10671562897),(195,129205167054999),(199,114856586921469712085499964),(205,20289922478887239231637468218397757716482849823606105885130776),(206,14905419600110310195234),(208,13892837529),(216,708167595791297905581151739926),(217,13208413748962376736809),(219,1324114368627277863),(220,5821316506247402456388216608251918),(221,4237311749011205341691789795334883080027832354),(223,8634098642579275219111),(224,708167595791243854139286085654),(225,1179772),(227,788217356233130129),(228,14430052505),(230,8929260026116077764664),(233,599233709660722367635246170160),(239,4612208498113751253054),(242,13288734862),(243,128104850071694),(244,8375664084311025746090),(245,7933032294136094572686),(248,1908873),(253,977399330868101271),(257,128654740144299),(259,19949416053143706691321866),(260,10994736874783114616842),(261,14905446625006609326090),(263,129204428857517),(268,8633913992795529773222),(269,115458788237401),(274,1753174),(280,133605830852786),(281,14351864159359312584731),(282,7526992243785515253896),(283,129206173704365),(284,86446239594516636052193327),(286,1941645),(290,120410617364555),(291,56825306493165181198278796),(292,8412710711340798935190),(298,118211593576471),(300,203417369329699),(318,8671005667914660831374),(322,7600761203479263510590),(326,856725236946700783730016108570),(327,26296202859679909463449626),(328,133054732345422),(329,309521584070553912365539541018),(331,4464634533977927385120),(334,1819518574713471015),(337,1349348908758004822155200623788803111046733858),(342,127243722429311588778786836),(346,8966135553749580988598),(347,102816753819818),(348,65289816399338940839149704),(351,851272699154243614),(352,102816552321087),(354,113810125013137),(363,65289853522512868277403784),(364,981886981669904411),(365,127008761389254),(366,13651540942794041221170),(367,963870386419859479),(368,87971601760400),(374,133605361377423),(377,111229809129357254522101808),(378,13909362977973501091862),(379,4612194984015327379516),(380,1010265462141132818458998226976),(388,1414163272303001642),(389,1414163272303001626),(390,1414163272302936090),(391,118208238706833),(392,98967925956720),(393,968370137823649937),(412,810742502202245148),(416,88520954617886),(417,7600743172038122463310),(418,113810192195737),(420,846816880043695580120248672326),(421,708167596529302768272017711126),(422,120409073909919),(424,11585118278274758623261),(428,13892837530),(435,11142315338119512449038),(437,14832845001),(438,463901001343385614),(447,1468220762757857351),(448,1468229558850879559),(449,1765467134794203207),(450,1053962174002225353),(451,8523422703179605336206),(452,113813011112078),(453,1094503917571203273),(454,1892581),(455,2454419176951112886146214660423705),(458,15503843503),(466,2028471240184499819158772492877833),(468,1026942225639661710),(469,15503999127),(471,4464621029226292166712),(473,247615514129579598823826194466),(479,1486237360290619402),(480,12175328513094859710474),(481,12175328519691929477130),(487,1053962723422486682),(490,15052993573043837698114),(495,11585073225236054728730),(496,14832754893),(497,129207784546474),(498,127007485706326),(499,193520221224992),(500,1558296054712582170),(501,12765628834200420605963),(507,1504245711217672206),(508,127006881923177),(510,113813011087375),(518,65894057930196370969837600),(521,601708682971479263127449272524),(526,118761685901471),(531,12470404365078758055954),(533,12470512453668838203410),(535,1094492921246458006),(539,8929278094399113904282),(545,103916399476766),(548,1932087675817869326),(549,8670987648569691291822),(550,544992735422562360),(552,1094498968896454834),(553,13356005721448724906026),(554,1558296054712647706),(555,133605831139538),(556,104580717454789896468922394),(557,1558296054712647754),(558,1540279456911376406),(559,10201276503),(562,37782289562225833249341471),(563,846853145309220564801958363154),(564,1540279456911474710),(565,1558295504352788506),(566,279240771163570190),(567,977399330801049742),(568,50583440965664),(569,1040450275608486038),(570,14497276114),(571,972895727079022663),(584,16926990787607296603275286),(585,1035941171509780551),(587,4464621029226359275576),(589,8486322015906839584791),(592,14564376781),(593,4612231017210124419128),(597,279253966913945622),(599,544999332492329016),(600,3539006),(602,96218677321873),(604,8929282601847367581901),(607,986403780672307293),(613,63),(618,2515266406971510306941989988876316),(620,1026942225773822109),(621,3440702),(622,3407934),(623,1094495120471548054),(624,563013731203137596),(625,12987435655186334015520),(626,1058470171944501402),(627,7969786159699009413265),(628,14497276047),(629,7017998479299053705295269300813850),(630,277331515939597768003812868140),(631,4612194984015730008106),(632,26296202859679909463449614),(633,355810211233259542),(634,3506238),(638,3473470),(641,194620672491619),(642,194621209362531),(643,194621209395299),(645,15705358563),(646,16242229475),(647,16242262243),(663,15637995687),(665,13356465085309967097903),(673,10551929453568162258958),(676,13282160193960348811304),(677,15638249672),(678,32438948806682),(679,15638003880),(681,247607957310063223079140941863),(682,7708172341677700124820318760296474),(687,517249969341432039186687935647780430217282),(691,846853145309220565352855535686),(692,842269898684211353),(693,463901001410535438),(700,279240771163602966),(702,15906472108),(708,842274297200484505),(716,711647914283884559),(723,549957784193497929607120731413282958934050),(725,13651153627726985224245),(728,13724918087124272185396),(729,931043344219167655751412547668),(730,14362542169),(731,16443408564),(739,111225787617547597250011184),(745,2454453842597238586166346861051922),(746,3383355),(747,1751936541212688394),(749,1769950939722170378),(750,1787965338231652362),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,1823994135250616330),(754,1842008533760098314),(755,15089887040847405711394),(756,3449143),(757,2941239),(758,3514655),(759,3547451),(760,846849518089030855946956030024),(761,747786514375157185341655736334),(762,14499591230488700059682),(768,3514649),(770,113811266068646),(771,11437526291494759424041),(772,3383583),(776,297135834677144667480610062360),(777,3547423),(778,247606446115881701997610811420),(779,247607957310063223078939590666),(780,3187043),(781,963869287847886934),(782,3187015),(783,16309330098),(784,32989308600346),(787,3350823),(788,3186987),(789,3219787),(792,639039),(793,127008023134361),(794,1058470169796796570),(795,118207567044679),(796,10552501410720838311962),(797,3547439),(800,20605488388512722794080810532782719008),(801,129207314800655),(802,163425616602537183590800834570),(803,14630715485),(804,3318099),(805,761196308224680076),(806,1585317652208025617),(807,16624574905800796888285198),(808,15503999119),(810,3547447),(811,247605237042488134778759692312),(812,111229809129357253850562576),(814,3350841),(815,6288294709540321106910483858055195),(816,32989308665882),(817,1612345848116092966),(818,11585118260682304167978),(819,3357663246472329019406),(820,1062978719844098255),(822,711647909250457630),(824,10551929453568162258970),(825,14942313105852063088706),(826,133055538454671),(827,103916399558776),(828,396364600662482975),(829,225331384312137681361747558431),(830,963883580156223566),(831,15052993570294320398402),(832,8486322008206566809616),(835,118208171548814),(836,120407194837134),(839,3481935),(840,3514703),(841,3187027),(843,34714767393885933500583382057903757640672481845282),(845,874048232893662331517752565782),(846,3449175),(847,14430101663),(848,3514711),(849,3383643),(850,8670987648019868516524),(851,15772377295),(852,3514715),(853,7564079388915934544008),(854,73450656103665879947215002),(856,11437373169657520111647),(858,11437499272096421175318),(859,20771215838525594552040946039781605407),(860,1053945129088696474),(862,133605831188693),(865,247615513354708236595070492701),(866,11812593815),(867,3449191),(868,842274297200484497),(871,13892903054),(872,3416427),(873,1094443435035156509),(874,3481963),(875,11437373169657520209951),(876,63140865388219903370051416335550316610),(877,522480785270915134),(879,126039482375444899532595231),(880,1053929182612791326),(881,3481969),(882,103916332564659),(883,117570471175457090184601610),(884,66194370617440249982484502),(885,3416435),(886,3449203),(887,12765628834750780792858),(888,129207784276138),(890,4464634545523806371902),(892,8633859946850014077069),(893,8634116677871190270156),(894,12618090910408166268998),(895,127558852731055),(896,13356496664934795034666),(898,16926990841650492131713038),(899,67962582269071984779177599206112215050),(901,2515308503280075497729613917339700),(902,563013732344234046),(903,481918149437308975),(904,127008761372847),(905,1058470720894754958),(906,1000289707586574404256400736290),(907,102816283861146),(908,3473467),(909,4243233078743140909098),(910,279249568330498086),(911,34760417753075723381891134),(912,50032946954266),(914,85771571404816),(917,927825092296556576),(921,11585037196439035723823),(925,13651680614313188261938),(932,1277980),(940,120409073991837),(943,481917599077490714),(952,37783396492999086022819902),(954,6789217066325919375504),(957,262474119626695491017844785186),(968,517946946456313882),(971,846820508149126327687409426454),(983,1585335794216992797),(987,34714767716475112885402438281566097306805923577890),(996,1058472916629209118),(997,1294399),(999,12987489725870190493728),(1000,122406174417886809864421391),(1001,562998336093945885),(1002,396364600662540310),(1003,891799597302013967),(1004,103366957998188231465033759),(1005,3039294),(1006,247616118444883924500303011850),(1008,118208171557017),(1009,8670996655769617293516),(1013,15503843473),(1025,117660227149882),(1037,129207784415402),(1045,2351166),(1048,247715023680618510),(1055,7261682063566961941832633420562511),(1056,1666464917665529957),(1057,11142342353119804121105),(1058,113643639274792352479641625),(1062,4243165518152533000218),(1063,117656066662489),(1073,9664438301),(1079,12765664862997775466522),(1083,27506087995559712257204238),(1099,1094495120471548102),(1100,1687672),(1101,8929070911222122463402),(1102,196819561537571),(1103,1292581477406097430),(1104,1414190210337841178),(1105,93695994050526330417889302),(1106,86440483710397902728937489),(1107,69518842983038919419347000),(1108,10201464921),(1109,12765664863547799822362),(1111,3449209),(1112,6126025544605040431963892701560870),(1113,14497276111),(1114,1094503917638443206),(1115,1026940026482163865),(1116,1292566082363932698),(1117,13872496542763753201752),(1118,8486484160886587252763),(1119,13023680556810107043862),(1120,8966158069548157657238),(1121,1932092074401251350),(1122,14020376745076430102620),(1123,522480784197009458),(1124,4280162589091381624882),(1125,199018785882147),(1126,1058466873409683663),(1127,13893189647),(1128,1035907085977919535),(1129,16617114724944771795730637837180223498),(1130,15436218470),(1131,86441110967258649601458198),(1132,10604380190),(1133,33853022344527157685223464),(1134,471007626116393116615566973361070117437462),(1135,3481959),(1136,15704653930),(1138,193138595101796551330933891082),(1139,127008023109834),(1140,3984978655114472964138),(1141,1094495670428688586),(1142,1585335794418778144),(1143,129206509478030),(1144,2219279537822230558385116416974771931246406522015295201298),(1145,1058448728514674830),(1146,11142297321521979711530),(1147,108206498447133502014808162),(1148,7969714099905478385800),(1149,125356742115481),(1150,119856431865946),(1151,127008761372879),(1152,102815746990234),(1153,119857237327965),(1154,12550791341),(1155,113811198713927),(1156,113812742332561),(1157,13892116495),(1158,1414234198319259698),(1159,481939041164967978),(1160,4612208498113751007292),(1161,10551947470165694996494),(1162,1558295503815794717),(1163,963869287847886937),(1164,127007485976746),(1165,14362214489),(1166,14020088512500382261301),(1168,102266998014131),(1169,1585333595462623264),(1170,1053944579131293735),(1171,788217906391629969),(1172,8633923006042299809964),(1173,968361891486441614),(1174,932341340871843994),(1175,100066296062006),(1176,3514721),(1177,819741997224173585),(1178,3394610785512663023642),(1179,3800425643785434152982),(1180,3416379),(1181,4612231017211466842174),(1182,3481903),(1183,2809918),(1184,396364601467912254),(1185,284752808613717738307371589654),(1186,1216034024884133898),(1188,2547999),(1189,4612231017210392854588),(1190,981886980864598043),(1191,117659958714422),(1192,3416445),(1193,125356406612143),(1194,14315123807345938333762),(1195,98967590600828),(1196,986391133402873998),(1197,279253416822489110),(1198,13651153631026661310514),(1199,932341340804694166),(1200,3416411),(1201,127008023109774),(1202,118211393167502),(1203,127005338452137),(1204,13208413754460270542886),(1205,1089991520709853338),(1206,8633787858466026315806),(1207,517946396431958042),(1208,684626312023171088),(1209,4422090236999097585002861508591761),(1210,199027308986435),(1212,1468222412562219079),(1213,113810125045910),(1214,10603716663),(1215,792717656788664456),(1216,15503843470),(1217,468430992672538662),(1218,101717040799896),(1219,13892698249),(1220,1035914785915191329),(1221,14430101646),(1222,1094501717742641302),(1223,14430101679),(1224,684626314170916880),(1225,14630912090),(1226,8486484158686758821927),(1227,1062978719843836079),(1228,13825876143),(1229,1695895),(1230,102816753819802),(1231,111833681639768119432634418),(1232,3357586677029776121870),(1233,12617969311017995788313),(1234,264949393987766175309473579026),(1235,1540278906014588953),(1236,1693419988129865753),(1237,86869271273502),(1238,103365435662481),(1239,1040418382992457758),(1240,91277847263391892178780174),(1241,10671571089),(1242,13651113095330943262770),(1243,13651153631026661179442),(1244,113811266068649),(1245,128649974718551),(1246,106394105765322096820617245),(1247,927828394320977935),(1248,127005405601934),(1249,87971601784878),(1250,120407261962397),(1251,990912328639144095),(1252,12617969311018801094687),(1253,5829855740959857762334),(1254,842269349196808334),(1255,7563957791726800871560),(1256,13208332681418425950255),(1257,127008761372831),(1258,113810192195734),(1259,1711436585663037469),(1261,129207314800782),(1262,837748699420827695),(1263,118211392954527),(1264,113260301787166),(1265,1687696),(1266,13872496541113814548536),(1267,8634112156672665083962),(1268,96216797241383),(1269,1058448728581857422),(1270,13651108582383788974135),(1271,14020088509751536082989),(1272,96218677321870),(1273,60154584807748857885839356254906302490),(1274,15053106169082238533698),(1275,111833681743350910123655184),(1276,15369617521),(1277,1558314196654440474),(1278,16241278993),(1279,15435874383),(1280,282280555275775397087943393298),(1281,2535600817311215543840439949131810),(1282,927808051544481870),(1283,1058466323049865370),(1284,14020088508102268911676),(1285,1094495120404332698),(1286,7600761199080948351008),(1287,14430126247),(1288,4192710258614144095408718211193115768867061794),(1289,8043492068445533765662),(1290,118211594543254),(1291,8043600154838469697559),(1292,4464634531777159290905),(1293,8043708259925788049435),(1294,118211594543306),(1295,8043708259925787664411),(1296,34456821090474779031592970),(1297,113647513257681019443019806),(1298,102815948423322),(1299,15436726374),(1300,7600896314770914394139),(1301,119860592615502),(1302,1094498968963555482),(1303,129207314800838),(1304,120410617782426),(1305,86441406115155582617075737),(1306,927828392173494287),(1307,544759510679549847462653173908),(1308,12618036865563303231567),(1309,118208171548699),(1310,3948017612972844769342),(1311,562999986703908926),(1312,247615514018881117783834509330),(1313,8634067138824709456076),(1314,66498484090639526938230929),(1315,13356005721448725102666),(1316,562999987106463776),(1317,247615514129579597174357114890),(1318,53199119357155449502834830),(1319,13577839566227331530800),(1320,1040449725517127830),(1321,1526756559844163594),(1322,465521976333532556917394300990),(1323,481918149437284378),(1324,127558852591655),(1325,8043618185727237677083),(1326,120410416455822),(1327,59485062437019639940397353020015870024),(1328,93694961032858202682998803),(1329,101166882226237),(1330,1612345298024603689),(1331,133604757151925),(1332,1711436585662898236),(1333,8634112154473641828406),(1334,113811198918815),(1335,113812742193227),(1336,91277847448039477437923375),(1337,279240771163602958),(1338,133603213615258),(1339,133603213615274),(1340,104576326557677776622018591),(1341,8670987641972487307438),(1342,111061144649821),(1343,15503999151),(1344,6789122479188201341073),(1345,27808503953935104232103961),(1346,120960976576539),(1347,15571149026),(1348,133605831114962),(1349,199018853261347),(1350,1010196855158147830483431964704),(1352,12987070844371237863453),(1355,1695946),(1356,8966176092744169619654),(1359,12215115830),(1360,13208413754460270772294),(1364,10738720922),(1365,8966176092744169717970),(1368,1914089222441812010),(1371,127008761307302),(1373,15503999183),(1378,12765561280205473407007),(1379,1058466873409683661),(1380,1094503917571113162),(1385,129207784538314),(1386,1540278906819895321),(1390,13892845727),(1391,2535581007851665260734022372622370),(1392,252563344724350999822212415498),(1393,1058470171944542412),(1394,118761685434451),(1395,104576695600647841765384221),(1400,114852565094406983399596124),(1402,932353986396545191),(1409,990912328102273181),(1410,113261912399926),(1413,127008761258150),(1416,127008090284182),(1418,1089973926376063130),(1419,1099011914909573335),(1422,129205167038618),(1423,118761684885527),(1424,96768768680081),(1427,12214460470),(1428,819743103312715800),(1431,125908511481958),(1432,1053968764226060393),(1435,8929070911221921120426),(1438,127008761233513),(1440,810742502202212376),(1442,129207784399023),(1443,53199119357155448965939336),(1444,9003105606939157643476),(1448,8929282601847367581903),(1449,14020088512500852293692),(1450,932333094467485841),(1452,12214992950),(1453,1058470170803519662),(1454,262473514573395310948597170186),(1455,8412701696994047139994),(1457,30226318708691662164000839),(1459,13892722763),(1460,2535600816102142132265419658395682),(1461,13825916982),(1463,13893156879),(1465,133605361385687),(1466,1058448728716075162),(1468,96218408689806),(1470,14020088505352482938909),(1471,15089733922307694649371),(1472,14942272563556993196059),(1473,102816485294234),(1475,1053941280395296874),(1476,15705161834),(1477,8966176092744169758924),(1478,32039412254177977467813903),(1479,109413152407694),(1480,113812742463647),(1482,8670987648019868377263),(1483,819754100107386934),(1486,101716369547318),(1488,86871888756769),(1489,86871619870750),(1491,14430101649),(1492,13825720350),(1494,15975159617400802197518),(1496,15503843487),(1497,1094498968359354550),(1498,119310770569368),(1500,118208238706830),(1502,1094498968963571890),(1503,3367548648892281095422663763606074239930875922),(1505,113813010702478),(1507,1612398074918617126),(1510,11437499272096421175334),(1511,3652689537967054798858),(1512,1044962121573064870),(1513,1089968428347703312),(1514,13060772240176380764199),(1516,837768498281513018),(1517,91819959640206),(1518,11812593834),(1523,810742502202261534),(1524,8486430115490425069607),(1527,309521584107551004197323767858),(1528,1094503917638443174),(1529,118209245347999),(1531,10470162460),(1533,12483428410),(1534,13825949754),(1535,14631419994),(1540,6863008549519725232191),(1541,86446239720618523787264014),(1542,224308023312483),(1544,66498484158208914712928410),(1545,6715317436811363737627),(1549,113259898404881),(1550,113259899133976),(1551,1053944579802652841),(1552,14631010397),(1556,16241524850),(1559,1089950282781990928),(1561,8486484121854260568154),(1562,113811198918822),(1565,97318524403742),(1566,13577348635934797389872),(1570,990912328639144093),(1571,15638143144),(1572,15638143161),(1573,13355929156955920621615),(1574,119857371389982),(1576,65288783476248604570755208),(1578,977391082450165909),(1579,14430126223),(1580,86871888592929),(1581,963870386016215063),(1582,13208386729564038815782),(1583,101166680875153),(1584,98967590600824),(1586,224308023345251),(1588,1035941172315086919),(1589,8633913996085943459883),(1590,127008760987814),(1592,126452159619177),(1593,113812742463633),(1594,88521290522654),(1598,8707921672960638042284),(1599,963836848563445846),(1601,13355924648408021327914),(1604,16242221173),(1605,1089970077414260853),(1606,124806650757288),(1608,133049028092016),(1609,85772108693537),(1610,711654509138894875),(1612,819723859510845494),(1613,69518842685763405895426071),(1615,1035926881885814886),(1616,896335087443214807461178212459),(1617,13872496542763753201720),(1618,127007486197935),(1619,1035927977906790439),(1620,8966144560948835467414),(1621,247616118481759394950677676042),(1624,103365905481785),(1625,12550660253),(1626,13825441905),(1628,1687676),(1634,109412398870107956040917039),(1638,96768768680078),(1643,3383358),(1644,14942425704639981224002),(1646,15369650290),(1647,123617129618052973334986786),(1648,13356375050705580163179),(1650,119856431865872),(1652,12765709898993511907343),(1654,127008761307311),(1658,981870488190181403),(1660,206716307021912),(1661,8043744286519219970071),(1663,66497856833787026402918545),(1664,55919313131750608111542412),(1666,6715024718779040317472),(1670,128658095792295),(1672,8154384206473894936712),(1674,13208332681419566997542),(1676,1053955570891857998),(1677,111829881506892948957519927),(1678,128657491050589),(1680,7018496128474099116123375454617626),(1683,1026919682966642856),(1684,837755296490463263),(1685,108203104088588605979025455),(1687,13872987473606244515896),(1688,7600896314764337471503),(1689,113260167569501),(1690,837748699420696607),(1693,99517682008208),(1696,65893172346838456392400928),(1699,86871888822305),(1704,981886981401468955),(1705,981883686357368922),(1708,810742502202146832),(1711,113260167405646),(1712,10469900381),(1713,10469744719),(1714,13825704029),(1715,86871620321313),(1717,128656685768782),(1718,13577857593820316500016),(1720,85772108431393),(1721,1324114369164222503),(1727,8966176086145354850458),(1728,6383294111765278867592),(1730,1015887),(1731,981888633891168346),(1732,119856432029789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268a0fcc2e905a5 0x27f45e94229891a 0x108405c88dc8563 0xac61588036869f) (w 0x1d9c3d480ab038d 0x121c0b686790faa 0x25a443e83911096 0x6b41bb852f1116)) (q (w 0xdc03382610802 0x136c363869d0bd2 0x3143fc82b10192 0xde61480ad1122) (w 0xf2c1c9806d0805 0x7b40f08536815b 0x47c08e8b528193 0x5b6194894a823f))) (q (q (w 0x231a0f0c5a31221 0xa244a58791094e 0x131c4aa41ed8b46 0x80435b42b1898a) (w 0x1d5c204876486a7 0xa0414388f086ab 0xd4c31d86d50512 0xda214c4b109fa)) (q (w 0x2a14463442d977a 0x3072246c28912de 0x128a253c765174e 0x27146b344ad89f6) (w 0x324a253c169094e 0x5a42538d47061e 0xb3c15385de894f 0x7fc30b86e70cc2)))) (q (q (q (w 0x15ac1b68269043a 0x2ac52887611936 0x1d743aa874d1062 0xec446784b10caa) (w 0x13d420b86a907d2 0x3145948751011a 0x129c3ad810702d2 0x1d943a584090eae)) (q (w 0xda297c169061e 0x41c3c885bb8dbe 0x9b429e85c68b8b 0x2fc431f8761114e) (w 0x7bc0f18c1f0bea 0x1b743ae874d03a2 0x9b6171874f19ae 0xdc1368a671681))) (q (q (w 0xd741718985095a 0x17141918327064a 0x1dac264808d082e 0x1cc3a782770eca) (w 0xc3c3a581070602 0x1da4253875b09ba 0x5a40628b290ea2 0x9b427c852e84db)) (q (w 0x1d14026883a84db 0x1eac0b987448a5f 0x171e32687448b8b 0x17663b280b50fed) (w 0xda2fac37714dd 0x17d4296459f8b3e 0x17de0b7878a8beb 0x30d400a8af517b9))))) (q (q (q (q (w 0x180e13b8744802b 0x5433b84b513c5 0x283c131460f863a 0x193603688988c7f) (w 0x29ca330c3f107d1 0x644327467780ae 0x220a327c193032a 0x168c36d46df9662)) (q (w 0xd3e080834e8db7 0x25bc144824b12b5 0x13c5f44703868e 0x10cc01b404f8d02) (w 0xa5614a80368867 0xda2cdc59b006d 0x142401b459d8b3a 0x143e2c3850e8a13))) (q (q (w 0xa6a2cbc597006d 0x161c21c429b8b0e 0x10c621880368873 0x143239aca0b006d) (w 0x28b401b450d8b0e 0x1d3e54480368e87 0xda3b3caab006d 0x1af401b4789916a)) (q (w 0x1ea644b80368d7b 0xda3e1cb49006d 0x161c5a847df9532 0xad615a80368ff3) (w 0x2c52408cac9006d 0x2e2c01b48258b0e 0x212e2c38c2e9073 0xda118c231006d)))) (q (q (q (w 0x2c5c01b485b96e6 0x21f62c38c8890db 0x322a442c5871921 0x2ecc01b488b8b0e) (w 0x137e26f80369123 0xda449cca9006d 0x161c0e6445188a2 0x225e4608036839b)) (q (w 0x1cea453cd7f006d 0x161c25c473b8b0e 0x19d62c386748973 0xda00cc019006d) (w 0x1ab401b48ad91d6 0x104e20980368d5b 0xa42369c6d3006d 0x161c21b42918b0e))) (q (q (w 0x226e2c3889a886f 0xda45ac587166d 0x161c0e9461f8c3e 0x23062c3896a83a7) (w 0xda1c5c38b006d 0x29dc01b48cf94ea 0x238e4c6803691bb 0xda2c3c5871081)) (q (w 0x115c01b442f885e 0xde176803688af 0x4c2176c3b913e5 0x1a4066816513be) (w 0x23ae21983ce9083 0x133419485550619 0xc4c4f140fd81fa 0x13f42808ab08627)))))) (q (q (q (q (q (w 0x18c441988350aab 0x23a4619855891e3 0x217248fc4fd0daa 0x132c06a4947890e) (w 0x20340a1880a92b7 0x25de08c814092d7 0x1e924c6c53d18b9 0x1d7a4d1c78502de)) (q (w 0x2a7c3c949d98512 0x27ce0ba87d293bf 0x11c207bca9f01ed 0x1ff24fec0f708fe) (w 0x27f63b989fd09a6 0x5dc3c9830f0e59 0x1dcc4fe816902de 0x282e1b48bb493fb))) (q (q (w 0x1fb20b6c4d302d9 0x21343f28793069a 0x5b40b4816f023e 0x1dcc23f87d309a6) (w 0x3dc3fe8cd70e12 0x3de3fd89fd044a 0x311208fc93f02bd 0x16f420b87710986)) (q (w 0x9fc64c89b70fee 0x11fc3fd80cb0ffa 0x1bb466b86f701ee 0x21ba49fc92f09b6) (w 0x13243fe49fd805a 0x28b63b885bc941f 0x1fdc50787fd1932 0x1bdc3fd892f08fe)))) (q (q (q (w 0x24fc3f6892f19ae 0xc9c1928656927f 0x128c4a585bd03ba 0x11fc3d887ef1932) (w 0x11c40b887fd0ff6 0x24bc66b86f708fe 0x17342bb87f6941f 0xe8c33f85e7064e)) (q (w 0x1f9c3d887ef05d6 0x1bdc2de81dd0e12 0x66a175c47f19ae 0x151433f86730cba) (w 0x77417587f70dea 0x128c26884cf0b7a 0x1fbc50787fd1932 0x1fec23f87e70f62))) (q (q (w 0x1bb466b87090dee 0x1f943c9892f09b6 0x5c44ef419b927e 0x2a7c0b7879283bb) (w 0x24be5cb808a85d7 0x2c12175c2eb0ee5 0x5a407387f71336 0x24fc0508b96927f)) (q (w 0x24fe17581690112 0xbac0b4813506b9 0x5a400580e6941f 0x283c045493f927e) (w 0x2845cb893f02d2 0x24ba49fc2eb127e 0x2e7401d816905f6 0xbae00d893f05d6))))) (q (q (q (q (w 0xbac3968a9f1265 0x24be13f859c85d7 0x77617581dd0ea1 0xbae055847305bd) (w 0x2d12239c4170e9d 0x12c2b549338a12 0x25415285e0927f 0xb3a2f0c2cf05a6)) (q (w 0x6c0784a0f836e 0x1c0c41840f191f6 0x12ac06b811e94cf 0x5bc3be40d7816a) (w 0x6bc134825094e7 0x29d60a686e70bbe 0xa9c1988223049d 0xa742c84a77860a))) (q (q (w 0x1c3c0fb8a858a06 0x1afc3378a770612 0x52c07f81b50bc6 0x299c25582d50206) (w 0x17bc32a863b0512 0x29de26d86ed0962 0x2f34544cbd50b21 0x29d435f82a70556)) (q (w 0x25bc0fb81ff0bc6 0x2dc0a4875f0f22 0x18ec32a86ed14ee 0x52614484b109b6) (w 0x1eba44fc89f02a9 0x1e4c3fe87cb117e 0x12ec4e3877301e6 0x11f405581dd188a)))) (q (q (q (w 0xad43d4847f0866 0x1af4219874e8f97 0x1f2c1c98b6a8d7b 0x7ec23e46bd8d7a) (w 0xdbc1e4850b072e 0x216c45686bd06d2 0x260452141fb8866 0xf2c5b543698a12)) (q (w 0x1af41b4850b0e9f 0x7ec2198037115a 0xda62d0892e83f7 0x7ec3f880370751) (w 0x149a0fdc85b16d6 0x17c21bdc3a306f6 0x132c68243a9883e 0x77423f87ed0d7b))) (q (q (w 0x66c0c58b588f97 0x5fc4e2419b81ee 0x1f2c07b819b117f 0x4fc159829a81ef) (w 0xba4251419b8636 0x2d408f885f10ba 0x128c16488c68f97 0x1da420f811f0b46)) (q (w 0x24be3a8875b0ed6 0x13d200fc01f01cd 0x2ec44cc48c39186 0xd724e0c0691382) (w 0x209244dc0c51136 0x15b42aa49c7818a 0x147c28d86689487 0xa6430f466993f2))))))) (q (q (q (q (q (q (w 0x2cbc4fc4a778352 0x19cc337832e951f 0x10441db80fb0446 0x28fc0468be7187a) (w 0x1f0c20b8841151e 0x2bc42d785ad19ba 0x214c26481df05ee 0x14441b985210a36)) (q (w 0x1b744398301103a 0x255c2b68cd70e12 0xcbe0d481a70346 0x27240b4834d0f41) (w 0x105c30d89171246 0x146c5788cdd10da 0x255c06287f10a42 0x21cc0d481a70346))) (q (q (w 0x1a7466b87090d5e 0xcdc650434d89b6 0xd3426184d30f02 0x255c2b684dd0da2) (w 0xd360d481a70346 0x9fc20782a3059d 0x187c0da8c3d0822 0x77c5788c9f0b5a)) (q (w 0xcbc26480d5150e 0x146c2b6834d10a6 0x20743dd851d0a22 0x68c4ab80c50fe2) (w 0x1b7443981a9034e 0x12c432a8cd70e12 0x146c20086a48547 0x19a402381a706e2)))) (q (q (q (w 0xdb40da896906ee 0x3541c681f5193e 0xa8c43389970aca 0x147c28d84db0d8e) (w 0x69c0d180c50fe2 0x132c43588730352 0x1404445859081ab 0x1fc453b8289165e)) (q (w 0x302426d86ed1012 0x6a406281a701aa 0x15144fa42a38346 0x2bc44f785bd19be) (w 0x21cc48b887d0946 0x1fc440e87bb0a22 0x6a40d38c0912ae 0x175438486f70346))) (q (q (w 0x35453b886b1012 0xa8c4fc432f818a 0x6ea151c86b065e 0x1bdc38485bf05ce) (w 0x175429e86f51276 0x1fc440e87bb165e 0x21cc604880910d6 0x31406a8a7710fa)) (q (w 0x219c57188530992 0x255c28d83710546 0xcbe0d481a70346 0x214c19788c90c35) (w 0x30241b8851b15c6 0xa240d181a9034e 0xa8c43388090fe2 0x31406a8a7710fa))))) (q (q (q (q (w 0x24fa06ac86b13f2 0x2dbc23641a384d6 0x22520d3c3ed0c62 0x5cc39b41a9909e) (w 0x5cc025846c84d7 0x77c3d6404b8e7a 0x10a43a342a3989a 0x1cc439c87290e7e)) (q (w 0xf1421a432f8e5e 0xa2469a434d86de 0x7040ee81b505aa 0x17a427a85ed0096) (w 0x6d4451404b89b6 0x12c3d187930f2a 0x204a025c4db0bd2 0x13c5d641c192d2))) (q (q (w 0x1ff2027c71d0962 0x24bc3e581dd1a82 0x3541ba43718996 0xdd606a88b686e7) (w 0x6aa1c6c0d50ecd 0x35426c41ab81aa 0x144606a87de89b3 0x20e228dc0d512a5)) (q (w 0x354124451d81aa 0x147e06a88928493 0x1ab2290c0d516bd 0x354209461b81aa) (w 0x187e06a8d268827 0xe1a334c0d511f5 0x35413e438781aa 0x19be06a87e284fb)))) (q (q (q (w 0x4ea06ac0d501e1 0x2d40fc40f18142 0x27540098b908277 0x26c529842a83f3) (w 0xdf449b88c3087a 0x26e23685790052 0xf6c06c83a501b5 0xd8c1b289ec81b7)) (q (w 0x10ae5858372874b 0x1ab61b183650db5 0x2a0a36dc4871281 0x20a43aa877709a6) (w 0x21040c1817f1032 0x2742398c36312fa 0x14223aac36506be 0xe4416d88270d5a))) (q (q (w 0x291c40f88211166 0x13f436386d50eaa 0xd1c1b2836109b6 0x1b6a356c8291046) (w 0x209c1a3836306be 0xd1e3e686ad1032 0xd1c1b1c409102d 0x1f6c1d243479046)) (q (w 0x1ab6284844a874b 0x209a36dc50911fd 0xd7c26d86c71542 0x208c40f875586ca) (w 0xe92318c3ed0c62 0x3043aa43a58182 0x1d563ff8823103e 0x11c2bf88f312e9)))))) (q (q (q (q (q (w 0x149c29683f7035a 0x13f4363868f0daa 0xd941b0835f09b6 0x205c411881f068e) (w 0xb021afc7550c62 0xb061a382c30e62 0x1ffa161c75506be 0x2462060c0c10582)) (q (w 0x291c41442c18426 0xd7e41084fd0daa 0x208c1b283610582 0xb061a382c30182) (w 0xd8c16083a50ffd 0x33b41a342c19046 0xd8c16182c10a12 0xd941b0835f1046))) (q (q (w 0xad2060c0c11046 0x1f9a160c5091266 0xe32060c0c1018a 0x4140a942c3886a) (w 0x11dc2ca434780a6 0x1740b3435f8a4e 0x926259824882cf 0x25ea1b0c3cb0e69)) (q (w 0xc3c4254363819a 0x126450c87cb18fe 0xd9406281dc86cb 0x28b21b2c16902f2) (w 0x77425682e70376 0x1d942d1893b018a 0xd943ad876b0e9a 0x30466b86f70e12)))) (q (q (q (w 0x35c18782248377 0x1d1406281dd0512 0x2174409876902f2 0x54206bc1690376) (w 0x1f7423441799172 0x1ac40148a208377 0x1954338854305aa 0x223a1b2c0c10c26)) (q (w 0xe3652484711b12 0x1c2a1d2c3f308b9 0x10d606084c7098a 0xddc1c886790449) (w 0x12ce284823088ef 0xe2e1cb838b0a21 0xe5c16d859708f9 0x2e040a842db9622))) (q (q (w 0x29bc1f444c78182 0xa40808ae08a23 0x11b42bc88c3090a 0x14b6060841f023e) (w 0x243c2ab8221040d 0x137436885010952 0x8860608101020a 0x1504293839d0b79)) (q (w 0x11ac0148caa8953 0x120c520866708b6 0x132c060841f0916 0x65c68a87bc8907) (w 0x132c4c145278322 0x283420589908aaf 0x132c415457f8996 0xd1c37382b08c63))))) (q (q (q (q (w 0x13d423885ed080e 0xe0a333c4cb0182 0x1a441fb85db080e 0xe0e26580c109ea) (w 0x5421fbc0c111a5 0x1a3e26582d11292 0x223a348c4cb147d 0x22a385c4cb1492)) (q (w 0xc4662a80e10622 0x51407984eb0031 0xcdc01e8311048e 0x6043d3816f0f0e) (w 0x1f0444784c9080e 0x127c1f6885910d2 0x1e1a188c16906ea 0x5cc0bb87a702f6))) (q (q (w 0x1c2c188874102f7 0x11fc42c84f50d52 0xe3442c43118996 0x132c3a0817b08fe) (w 0x1364608852082f7 0xcdc0c4817b021e 0x278a0bdc375093e 0x5ee0bd84e91316)) (q (w 0x13ae3c3816f0f4d 0x22341748171052d 0x1e9a14bc4c308fe 0x178c14e470b82e2) (w 0x30405e86d705aa 0x132c26e47318996 0x246c44285c089bb 0x14044414735911a)))) (q (q (q (w 0x1d9e19183088eab 0x1dde12e890d06b9 0x246c44280650b79 0x335a032c849111a) (w 0x1e8635787818996 0x2132238c4cb08e1 0x35c41f347bb8996 0x4ea3e1c8a91206)) (q (w 0x12ba3e6c4cb036a 0x28d441844af8996 0xe8c21a47db8f4e 0x170c1f388ed054a) (w 0x182445786af0b82 0x132c0a8868f0c1a 0x9462658250854b 0x932127c4cb049d))) (q (q (w 0x132c129424d8996 0x546265815084a7 0x54a0aac4cb02a9 0x132c0ab41538996) (w 0xb4626582d082af 0xb3a169c4cb05a5 0x132c16a42cf8996 0x10d6265846c85ab)) (q (w 0x28ca236c0c11349 0x132c25145c18996 0x1f7e2658a488947 0x19ea255c4cb0955) (w 0x132c258467b8996 0x136e26584da8963 0x13f227ac4cb09e9 0x132c51e44fd8996)))))))) (q (q (q (q (q (q (q (w 0x177606085dc8fc7 0x178a000c0c10001 0x3042f245e38182 0x132c06087068bcb) (w 0x135606084d48e0f 0x2552339c0c10ce5 0x30433f47e78182 0x175e06085d68cff)) (q (w 0x15e22edc0c10bb5 0x3042af45798996 0x1fc60608ade8abf 0x2da238fc4cb0e3d) (w 0x3045c047ff8182 0x205e0608a029013 0x81a40cc0c116fd 0x132c0a142078182))) (q (q (w 0x1a5e06086968287 0x22c237ac4cb0de9 0x304276481d8996 0x207e0608a1089db) (w 0x1c32410c0c119b1 0x3045df470d8996 0x132c4a548238996 0x20a606089f4904f)) (q (w 0x1f4235bc0c10d6d 0x30437347d18182 0x185e06086168dcf 0x1c6a119c0c10465) (w 0x3042a9471b8996 0x1c76265871c8aa7 0x422270c4cb09c1 0x30436c41098182)))) (q (q (q (w 0x1c8626587208db3 0x190204cc0c10131 0x732320c0c10996 0x132c24b41cd8996) (w 0x77e26581de892f 0x1f4a226c4cb0899 0x132c14247d38996 0x236265808c850b)) (q (w 0x23a0d8c4cb0361 0x132c0ac408f8996 0x3d606080f482b3 0x24da415c4cb1275) (w 0x132c48848398996 0xf5606083d49093 0x23a2425c4cb121d 0x304361484d8996))) (q (q (w 0x1ba626586e88d87 0x11923eac4cb0fa9 0x30447244658996 0x214e2658a0c909f) (w 0x74a433c4cb118d 0x132c20641d38996 0x1cae265872a881b 0x28621c7c0c1071d)) (q (w 0x132c530486b8996 0x21ce26589a090db 0xbe243ec4cb1425 0x132c52a42f98182) (w 0x1dc626587709127 0x1912451c4cb1149 0x132c54646458182 0x132c04348a58182))))) (q (q (q (q (w 0x3042658428810f 0x7b626581ec8853 0xac233bc4cb0ced 0x132c24642b18182) (w 0xd3e265834e891b 0x782256c4cb0959 0x3041a941e18996 0x12e265804a86a7)) (q (w 0x5b2027c4cb009d 0x132c1d7416d8996 0x22c62658a42875f 0x27ca151c4cb0545) (w 0x132c46148b78996 0x47e265811e9173 0xbda461c4cb11ad 0x132c2aa42f78996))) (q (q (w 0x231e265891e8aab 0x25aa469c4cb1361 0x132c2f048d78996 0x3042658a748bc3) (w 0x23a62658a0e91cb 0x5223e5c4cb0f95 0xcba0a4c0c10996 0x132c44f432f8996)) (q (w 0x4ee265813a913f 0x26e06084cb0135 0xd1a060c0c101b5 0x132c06b40db8996) (w 0x5e6265817881af 0xe321a3c4cb06c9 0x132c46443658996 0x131e26584c6871b)))) (q (q (q (w 0x882296c4cb0a59 0x195416942218996 0x1fdc4ad81270962 0x33d4481808c8997) (w 0x344445648c990b2 0x102c3a0818d0d56 0x20dc42d803706ea 0x10cc23e8009142a)) (q (w 0x23ee3d7888e8d57 0x1824357885b08fe 0x1fdc355876502d6 0x1abc47d416b818a) (w 0x5ac05581510c12 0x45442d84eb08fe 0x4560a380f30f0e 0x223445482e90549))) (q (q (w 0x3143fb886902e2 0x2ac063816b8eca 0xc44572808c854b 0x223c2648ba7106e) (w 0x5aa355c85902f6 0xa9435587650162 0x1fdc08a810f10b2 0x1f0a08ac0f3018a)) (q (w 0x44427a89311966 0x20da152c1150f4e 0x1a1c1a284e90622 0x1e9c08882a50306) (w 0x5ec4644115822a 0x285420b840100c2 0x1e9c18888370726 0xa9606381150fc2)))))) (q (q (q (q (q (w 0xcdc0c48a4502f5 0xe4c20b80191192 0xdcc152847b08f2 0x1f8406387a7085e) (w 0x12aa0bdc1150392 0x5ac67a871704fe 0x216444682e90162 0x5ae06287f70eca)) (q (w 0xd8c6b881670819 0x5ac3d38cb3019a 0x5ae0bd81151152 0x167432a827f05a1) (w 0xa5c1f385a10d76 0x1e9c446870b05d2 0x31c06684c30eca 0x147c25d847f0156))) (q (q (w 0x4540b5843310b6 0x15e208ac0c50fee 0x263c4ad416b81e6 0x12bc1b484aa82f7) (w 0xa960b786c2852f 0x1c9a188c305049d 0x2362197c741065e 0x1a8427a436382e6)) (q (w 0x1ff4194862086d3 0x256c63587730fca 0x1a1e0558154881b 0x1f9a355c4330975) (w 0x150433146c38bae 0x125c31b89688a83 0x25a42f582d28c6f 0x1ea426f83770156)))) (q (q (q (w 0xe6c1ed87dc8bd7 0x1b7429285848cc7 0xc2a292c7810e3a 0x1742385c309005e) (w 0x4223d4c3271142 0x426014808f811e 0x5441f381050181 0x5c430085ed1262)) (q (w 0xba43ab40c18162 0x175c2ef47c39076 0x324c03486889143 0x359a344c2771ace) (w 0xeba02fc06900be 0xcec112835d05c6 0x26246b38d4704da 0x1d4c36281cb02ca))) (q (q (w 0x1d9402f826113d6 0x1e9a02fc76902d2 0x3562464c74102e6 0x224247dc33d0676) (w 0x195425849038a12 0x243e079896e921b 0x52c0af84f70f75 0x12045204911829a)) (q (w 0x107c1a7867b090a 0x1a842f6837d0e3e 0xf5233dc4f50d52 0x112427a4917880a) (w 0x124c114444986fa 0x282c33744938eca 0x2c4347466f9166 0x1b9c158491985d2))))) (q (q (q (q (w 0x21d42f680db080e 0x256a48fc4c90f8e 0xef42f2492f9332 0x1c841f484250cfe) (w 0x13d435480fb011a 0x1096079808c87d3 0x11c2499c4c91055 0x24ee3f38937891e)) (q (w 0x1b9c333848f0fcd 0x199e27a85ed01b6 0x1eaa49fcd290f29 0x2ea24a0c76902e2) (w 0x1264226494982e2 0xb3a4a5c74512e2 0xc3c4f14953836a 0x25ae1878ce492ab))) (q (q (w 0x25264a4816912a9 0x21aa4b8c49910d5 0x3344ea486b8b46 0x125c3d3497582d2) (w 0x1844b187a312f7 0xba40b88ba31ace 0x7744a489751282 0x2de44ad4949818a)) (q (w 0x25f60b48bb892eb 0x18ec19281ff11c9 0x299c258879112de 0x239606281dd0292) (w 0x52447283270f21 0x41c472c0c503ba 0x3144c28c5e9307 0x1dac2dd84dc9323)))) (q (q (q (w 0x1b241ae87530646 0x2322ddc75b04f6 0x2d8c0a588bb0882 0x13ec27c8409081e) (w 0x14f4295856b0a82 0x1b1c3c086f7036a 0x282c37d44fb89b6 0x1d8460e86db1166)) (q (w 0x1d6c3ae846109f6 0xd7413b895b04ca 0x16ec5a0833b0eca 0x1d2c06281dd0ed2) (w 0x359c4c88169094e 0x16722a0c9491a8e 0x1d4a2ddc2bb055e 0x9b64a48d6704da))) (q (q (w 0x13ec65182670bc1 0x78c5e88761036a 0x1d7423081d103de 0xb8c253875b0e9a) (w 0x267420b842483df 0x4540f782ff0b76 0x1bdc32a826d0602 0x1d2c4ad87810962)) (q (w 0x150406281dd0ed2 0x129c3ad876b0992 0x343420041ef9292 0xaec157805f0b36) (w 0x19c13081e305fe 0x252406281ef04ee 0x25241aa85411ace 0xa24264829280bf))))))) (q (q (q (q (q (q (w 0xcdc3a9876b020e 0x12b43b541e38646 0x1da402f81ef85c6 0x2d0413d835d1292) (w 0x78c6b3899102d2 0x351c3a5876900be 0x7744a484a70eb6 0x15dc30a426d818a)) (q (w 0x12b4413893305ce 0x1d343ae876b0992 0x7746a387650236 0x1d944ad8983018a) (w 0x1d740b4835d04ee 0x78c08d8d670e9a 0x3140ee8d470e96 0xabe1ca895a83c7))) (q (q (w 0x17c14f81ef03c5 0x9b4253875b0ed2 0x1ac60d405f9292 0x17c187872312fa) (w 0xe2a02fc1691292 0x14642ef41e38cea 0x7dc0ff85910bae 0x2f3c0f7c1930512)) (q (w 0x7dc0ff861684db 0x12c42f7830b0c42 0x8cc0fb85de8577 0x52414488e50d6e) (w 0x1a0a0a4c0c503ba 0x34c441842ff8bb6 0x1b9c418442594ce 0x4e409a8090894f)))) (q (q (q (w 0x31c073812b01de 0x9ec4d6802305fa 0x255a048c16900be 0xd740a082fb0076) (w 0xcec19e89568273 0x13ec08c813889f7 0x4e60b4805f0122 0xbec6a9803b12ed)) (q (w 0x4e42648d8706ba 0x130c048816900be 0x51407184e88273 0x34040a245418076) (w 0x4a41ba88f88b37 0xd742cd803d00f2 0x2934334805e80f3 0x5a41ae84c300f2))) (q (q (w 0xec334407980be 0x17c1ae80790282 0x219a03cc4c302d2 0x4a620b82891116) (w 0x4a425d80f30f21 0xcf46468bd9056a 0x4e403c83230676 0x24406281dd0986)) (q (w 0xad44138c6080f3 0xcec19e84fb191a 0x1e404880c50646 0x219c23f8b1e8253) (w 0xa242d184af0956 0x318415a895717b2 0x24406281dd191a 0x4a41ae82fb05c6))))) (q (q (q (q (w 0x150209cc05f02d2 0x6c0e48b4709b2 0xd7402f8139095f 0x25ca094c1690252) (w 0x4e651b8479089e 0x4e41ba80e5139d 0x46467f8c8c8273 0x11e421c81370462)) (q (w 0x4e405180e301be 0x3141ae82fb1242 0x2440b4805f018e 0xa4c63040df8252) (w 0x323411881070512 0x361c37284fb17b2 0xc8c19d833d057e 0x77403c812901be))) (q (q (w 0x2d1a03cc091018a 0x150206fc01b0cea 0x6c5d38b470032 0x12bc19b858901be) (w 0x162419b82fb0356 0x2440b4805f00f2 0x37e13c81aa80f3 0xbec05080c71501)) (q (w 0x1e4048816901be 0x105c2cf407980be 0xce40b78be68123 0xae416b847881bf) (w 0x46401f83748233 0x17c0b480c70036 0x1e44d680df04f2 0x95435a403f80be)))) (q (q (q (w 0x11fc2f541198946 0x4a636984970f3a 0x4a209bc32b104d 0xbdc4d787a3036a) (w 0x4a626984ad0652 0x6d431b80ab05a5 0x1eac4d58bee8273 0x13fc2b287a484ab)) (q (w 0xa243d3825505ee 0xa4e372823084ab 0x10cc2d086e50b39 0x1b4c384879d0b9e) (w 0x95415cc3230f02 0x8ec62c893f09a6 0x3140ee8335045a 0x1e43b6803f0646))) (q (q (w 0x1e4221833e8477 0x1d2201fc23b007e 0xfc03c823b82de 0x956269882a807f) (w 0x4a417384110fe1 0x1c242e885cf0b5a 0xca43c787ab0f02 0x5b43d5412989a6)) (q (w 0x9dc094895a82db 0x134c0b682b906ba 0x3140ee81690f2a 0x17c01f82fb053e) (w 0x1e462c874909d6 0x4a603c874902de 0x7d43e488f50f45 0x69414a88dd1252)))))) (q (q (q (q (q (w 0x2a220b6c95b0666 0x1b04314881d058e 0xcb41738cdf0bbe 0x168c41384ad15e2) (w 0x1c2431d86ed02da 0x134c3c084b109b6 0x7743cf878f0f56 0x3164180829f018a)) (q (w 0x9dc4ad874904ca 0x13ac0b4833306ba 0x17c01f82fb0252 0x1dec2c8403f80f2) (w 0x5bc01f41298c0e 0x129a01fc0790e92 0x7dc0d785df0466 0x18ec127825103fe))) (q (q (w 0xbec3ba40798962 0x5a402f803f1742 0x5b44c789e282db 0x7c0d5416d807e) (w 0x11ea00fc0c70cd2 0xdd407480098012 0x514063801f0082 0xfc5d0805f02d2)) (q (w 0xcf400f404182da 0x5b401f8ba10082 0x11ea00fc16900be 0x31c1c983e106ea) (w 0xfc02f801f13c6 0x31340b98ce4803f 0x1d1c0b987ac8083 0xae6063805e81d3)))) (q (q (q (w 0x17c0b4800901dd 0xc9415640098572 0xf1c11b42ad8b5e 0x5c29b80710be6) (w 0x12c431d8251035a 0xfc1c989e280e3 0xafe1b1873c846f 0x73c00b80470ad6)) (q (w 0x77445a831905b6 0x99419e82b9018a 0x6ac138895b0c3e 0x73e01f816d1742) (w 0x8dc0e787d700e1 0x3841ba82b9018a 0x994004849f0a9e 0x5a41ae827112b6))) (q (q (w 0x5b400f81ab067a 0x1c602f803f1742 0x1cba0e7c363065d 0x5340a5859d0e06) (w 0x26fc46c846f02e6 0xb9415642c7808e 0x1c9c39780790aa6 0x93c0c9825109b6)) (q (w 0x1e620a84b10c76 0x1bdc67c88c9058e 0x11fc2e282650f02 0x1bdc67c8078855b) (w 0x3140ee88c90f02 0x16f42d184b280f3 0x2342163c53b02ba 0x16f429485a30716))))) (q (q (q (q (w 0x1744410819c85af 0xb5c2a28581123a 0x94c0fa86f109fe 0x1b1c16381f3035a) (w 0xcbc37b87090c76 0x136c13387390e52 0x23240b987810962 0x11c4c589be858f)) (q (w 0x19b416389dc85af 0xd7419182d700f2 0x2740b48299055a 0xae406281dd0b8a) (w 0x5b45d080a30b6e 0x24070803f08fe 0x7440cf801f00be 0xb6c15f407980e2))) (q (q (w 0x93c0fa88b50632 0x5b4258856b0c76 0xcdc15c80c503ba 0x26fa04ec03f1742) (w 0x2720b6c04703d6 0x1e42c4816d04ca 0x2e8402f82b900e2 0x15842904079807e)) (q (w 0x9840ae865103c6 0x8645d081f304ba 0xd742c4812b037a 0x67c03c895b04e6) (w 0x2424f80e100e2 0x2e8402f801f02d2 0x11ea004c2b9007e 0x7c00480e3046e)))) (q (q (q (w 0xfc07482b900be 0x30c18782e08013 0x2602f800902d2 0x34ec07382bd06b9) (w 0x329c0ac401f85f6 0x14dc28681cd16b6 0x2a407382e31892 0x12dc258863b003e)) (q (w 0x11fc24e8111021a 0x13a433a8c5712b6 0x1a4001800d001e 0x11c06180c5061e) (w 0x1e9200fc7e11256 0x256a01fc79514ae 0x754308405f84b6 0x1e6033895a80e3))) (q (q (w 0xc3a041c1690105 0x11bc23e409d82fa 0x88c2e840a988f6 0x19cc2c2819d09f2) (w 0x10442d6840f102e 0x1bdc17382e50b7a 0x1e0422689510dba 0x2e1a061c48709ba)) (q (w 0x5a419e833b0c96 0x9ec00580d081c3 0x39c19e833b170e 0xbf401180e1026a) (w 0x5a419d833d170e 0x34620088348047 0x1a8422e83770812 0x39c27a847f0156))))))))) (q (q (q (q (q (q (q (q (w 0x1ec03f888318a2 0x2e1c17d80a106ba 0x2411281690076 0x37201dc023135a) (w 0x35203dca810016 0x2e1c050807b18be 0x8c4d6816918be 0x3944bf407b8076)) (q (w 0x9e401d824709ce 0x26b403d82fb170e 0x2e1c13c8d010046 0x26b40b4807b05f6) (w 0x592011c03b0046 0x1e9402e8083000a 0x8c3b1816902e2 0x10241fd8834800b))) (q (q (w 0x1a844d383771106 0x89406287f509ea 0x5a44e283d10012 0x1e94002805d007a) (w 0x2384011876302e2 0x5d40c08762800b 0x1e144d181770e7e 0x6044704005800a)) (q (w 0xee4dd88468047 0x1ee2bc8b1f0119 0x105c03fc9b71111 0xa2426e86eb08ea) (w 0x221c06287f5101a 0x1374375807e8107 0x10245ae407f882e 0xf7411384ed0062)))) (q (q (q (w 0x1a4403d8495091e 0x168c3ef84e10b96 0x32c42b88891a3a 0x11d420b807f04fe) (w 0x8c3d2800510ca 0x20c3c08709110e 0x20e17385be80ff 0x123c36c81330ffe)) (q (w 0x1f4c4eb84d3092a 0x1443287bf0b46 0x4dc3c087090dee 0x1fc3c2888909a6) (w 0x1fe44380c50fea 0x143c44188ff0225 0x1bd42d1888881ab 0x221c06a88791106))) (q (q (w 0x1aaa03fc07f08fe 0x34743c282b5021e 0x1423887d30986 0x102452f40d59112) (w 0x123c3f386190a0e 0x219406a840f092a 0x220c285888708c2 0x21e426d86c70dbe)) (q (w 0x215a06ac07f018a 0xdd402383c51226 0x20d4459896311ce 0x8c3d280050812) (w 0x13d42f6880d01aa 0x294408940dd9106 0x1fc4418433018e 0x1c5c3c240e181aa))))) (q (q (q (q (w 0x105c49a80f301f6 0x11fc0028a51112e 0x1aec30986871166 0x11fc0238d1d07ce) (w 0x215c5c488b312c6 0x1fc06a80dd01c2 0x1fe01187a5000a 0x14444869b11d9)) (q (w 0x1fc42380bd10ae 0x8c3d280c50fea 0x2e2403f88471376 0x248c192807081ab) (w 0x1abc1ef87a905aa 0x182449c89510bd2 0x19c4147860b0c1a 0x1c22038c289017a))) (q (q (w 0xc9c45040dd8f02 0x221c17382e516a6 0x1c407f810301ba 0x211c406888901a6) (w 0x1fd401187a500fe 0x1efc4328005018a 0x24c4491888680e3 0x1403886d70ca6)) (q (w 0x3143fa880d0512 0x1fc42380230f4a 0x34e1cd87dc80e3 0xa405e89431392) (w 0x194c350828f09e2 0x1efc4dd82890dae 0x1fd4406800510ca 0x211c01187a5018a)))) (q (q (q (w 0x222403884d100fe 0xee03f803a81bb 0x11741bb83f301a1 0x346023860d0d3a) (w 0x1a844e480d308b9 0x344338810309ea 0x211c05e80050076 0x1efc01187a500fe)) (q (w 0x3143fa880d10ca 0xee444807109a2 0x20a41ea839b08b9 0xc942f340d389a2) (w 0x34c40c83df064e 0x17a434e82d503aa 0x150c305860d1272 0x222403880dd0076))) (q (q (w 0x21943df880d0512 0x1fc42380bd000a 0x8c3d280c50fea 0x66c26189228077) (w 0x62419b810f110e 0x1fc42380c5000a 0x1e12038c0d50076 0x18243578071137a)) (q (w 0x1fd442380050ce2 0x222401187a5018a 0x121c238407180fe 0x221c03f8847000a) (w 0x62419b819a81a7 0x34c26184d30f0a 0xec444807101e6 0x9cc2b4403b818a)))))) (q (q (q (q (q (w 0x5041178b87042e 0xcdc0878295063a 0xd72038c1890196 0x2f72069c2fd04e6) (w 0x34c5c38271045e 0x20642bc40d38312 0xdcc1cc882901bb 0x12ec25e8835069a)) (q (w 0x28c069895b09e6 0x1efc09f81410142 0x211c05e800510ca 0x1e9406287f500fe) (w 0x1c440681890046 0xec26184d30f0a 0x34433840a381aa 0x20a423f8819113e))) (q (q (w 0xdcc010839901de 0x105c218899b069a 0x13cc25d84bd106a 0x1443287bf12b6) (w 0x862618847017a 0x9cc10c81bf0525 0xcec5c382fd0042 0x3143fa80a3067a)) (q (w 0x62403f80230f4a 0x134c3c28071101a 0x5ac06a803b0986 0x1fc42380bd000a) (w 0x8c3d280c50fea 0x3cc37440219112 0x1aec30986710077 0x8400283e701aa)))) (q (q (q (w 0x1e9406287f5017a 0x26ec03f88470046 0xb52010c07f108e 0x10d432a8047124a) (w 0x126444340238962 0x21e2038c0210ec6 0x102424b8835072a 0x221c17480711106)) (q (w 0x3143fa80210ec6 0x143ef888880e3 0x28e0828b5c80ff 0x1d8c443849900fd) (w 0x172426a407f8042 0xf9c22383a307b6 0x22bc35789a90b86 0x154c306860902f2))) (q (q (w 0xba4347849102a2 0x221a068c0b10932 0x1d8c06287f512e2 0x1e042ff40d38042) (w 0x8cc2fe809f01b2 0x126417480050f7e 0x3143fa80b1110e 0x16b407f80210ec6)) (q (w 0x34444480d30b5e 0x221c038895b00fe 0x3143fa87a510ca 0x1c600280210ec6) (w 0xa430085ed011d 0x246416887050ca6 0x1c440680cb04fe 0x143df87a50162))))) (q (q (q (q (w 0x126406287f505d2 0x1e140108763110e 0x215c45f807f10ae 0x2222038c78500fe) (w 0x221c24c80050fa6 0x86010876300e2 0x212a038c1010af1 0xb52018c02f0062)) (q (w 0x754126407f8512 0x24144ad408f83b2 0x346106895a813f 0x256a069c9cd12b5) (w 0x1a841d240d594fe 0xdea06cc4f5086a 0x3861d985e518ca 0xe6c01483db0375))) (q (q (w 0x15e421a84710d42 0x1ee442884f50faa 0x1ed433140e3823e 0xa406c8471105e) (w 0x1a842348579086a 0x13d4350845d09ea 0xea430e82b081cb 0x11c435086fd0736)) (q (w 0x1c7c3ce411389ea 0x4ae3cd87a30f32 0x101c2b386930fcd 0x11c434e83db099e) (w 0x1e5c416413389b6 0xfd45234135823e 0x4fe138820e826f 0x5660db85e30c49)))) (q (q (q (w 0x1c844378b8d02a5 0x5ae27a86a90bda 0x176c02981031061 0xb5417381b70c46) (w 0x12c432a82890d6a 0x1fe05e807e82db 0x200c0bcc7df1029 0x121c3ef417d900a)) (q (w 0x67e20a884e833b 0x1c841ea80b90bc9 0x94a089c1130a5a 0x21ca0ddc1930322) (w 0x1f9452d811313fa 0x1bac12c84f50d52 0x14b2089c41f09ba 0x161c12c8113017a))) (q (q (w 0x89420f84dd0dd6 0x121c23286408227 0x1fbc32087fa837f 0x14f406141d18fe6) (w 0x7ae05e8b6a83c7 0x83620489231075 0x26e43f809b1075 0x83e07284870f8a)) (q (w 0x86645c827f0121 0x141c113c5e50d81 0x91e67c8870846f 0x199a126c42910ad) (w 0x201c40987e5080e 0x247c3fe425b880a 0x54c2bc86610992 0x19fa138c4f50bda))))))) (q (q (q (q (q (q (w 0x174c3f1428f891e 0x204c4068923080e 0x101426488ed100e 0x406083810105b2) (w 0xa4e05e838b0449 0x20c20dcc1b91225 0x200a14cc47716de 0x18ba156c47f1166)) (q (w 0x245a15cc2090bc6 0xaf606c85791032 0xaf215fc4311205 0x21c43e287fb017a) (w 0x248c106888c858f 0x105c24389c8841b 0x19fc24782f885af 0x23a216dc405080e))) (q (q (w 0x337c2df8bcd03ae 0x27bc1a982db0c4e 0x14e20ebc2890b46 0x1aaa170c07f035a) (w 0x11c42bc84c301e6 0x11fc52880ab05f3 0x89217ec8b30866 0xec2bc43298a3e)) (q (w 0x2f4195c4870077 0x37405b85e4865b 0xce618382d4865f 0x2602196c32d0449) (w 0x331444a433b808e 0x23c219ec887111a 0x12a452f433f918e 0x1534262858d0b16)))) (q (q (q (w 0xb40158ac508d6 0x13d435487810dee 0xf021a6c4db0d8e 0x16c04385f90c56) (w 0x21442ef405b909e 0x2e321b1c1070466 0x1eec53c80b907ae 0xe4e029815286f7)) (q (w 0x9c21cdc64302a5 0x9c627a86a9020e 0x12ea1d1c4111051 0x1734261830305ba) (w 0xb7607985a31056 0x2ce20b80b30449 0xca605580bd0651 0x10bc1d2c96506e5))) (q (q (w 0x1fcc05888ef0ec2 0x4f44ff43a98156 0x1f7c23f807a8767 0x145c2e643c78992) (w 0x1b44ed43d18a32 0xf761f586e687af 0x1c7c1be834f0905 0x13d435486a10bda)) (q (w 0x20e42458a4a869f 0x11ac224814d00a6 0xf6c0a6c009044a 0x55a1efc6ef0772) (w 0xeec07043e1808e 0x13d4354852707be 0x89421084db0d8e 0x101451c814d0012))))) (q (q (q (q (w 0x241128487069e 0x38627a86a90d42 0x1f1a0a6c3c71079 0x64c0cb87bf09de) (w 0x7540c88158869f 0x20d407e877882b3 0x7564768bfe81fb 0x217a1ddc53b0f11)) (q (w 0x1e0406e86af05b6 0x20b40ad88510f72 0x40206ec15b10ba 0xe2c3c085790d5e) (w 0x37606e88051002 0xb6c19788190725 0x21743dc885110be 0x17b43c086af04e2))) (q (q (w 0xe4e062810189ea 0xe4c4168a1b0299 0x96c40043df828e 0x3741ef87b3100a) (w 0xaf441640dd818a 0xaf60ad87b910a2 0xaf440180d91001 0x37606e8225017a)) (q (w 0x37415ec0c516d5 0x3fc3dc816c81bb 0x56c1a58d511436 0x13d42f681470af2) (w 0x169c4ec88e88697 0xf1c198819905ca 0xe4c41d882f054a 0x176c2f1866b0c46)))) (q (q (q (w 0x64c10f802b0dce 0x41c439896f0f22 0x136c37685e90a46 0x20b20ccc0b70512) (w 0x2f411281990202 0x37429180c50696 0x175c158893a81bb 0x101406d825b00e2)) (q (w 0x204c4028801080e 0x17b406e88070f66 0x1fb206dc0c509ea 0x3143f287e904e2) (w 0x31406d8b6a81bb 0x166439c81d681b7 0x18b413b82090a5e 0xac02385dd04be))) (q (q (w 0x54c0c981f5043e 0x2dc0a3896f0f22 0x175438486f70d5e 0x136c2f484f50bda) (w 0x16a444a419992b6 0x146420387e70b4a 0x105c12c85930466 0x75e26d86ed08f2)) (q (w 0x19fc2c985a51129 0x1f0440c87dd1052 0x10242388247080e 0x40c20281d708fe) (w 0xa2405585230332 0x1bb42ea86f70816 0x1024137419989b6 0x234c1b381af0446)))))) (q (q (q (q (q (w 0x18f41c183c30e1e 0x206411981030d1a 0x15c0dd8677080a 0x12c4205863b0332) (w 0x2f425285230512 0x2f41128bfd016e 0x5b4301419981b6 0xb540d6819104c2)) (q (w 0x11c02680ff12b6 0x10d42bc84f30bd2 0x5b6291828909b6 0xa2c2f282db1029) (w 0x9dc13081ad05aa 0x14c026895b0e5e 0x13cc35785e9008e 0x201c3c084db086a))) (q (q (w 0x6640b688130f66 0x164427f871080a7 0x1bb440082890522 0x7fc113416d89b6) (w 0xd4c35b85910a06 0x1ed4417883d0522 0x66626d86ed0512 0x2dc112816d12b6)) (q (w 0x14c4008523017a 0x188c0cc81b682db 0xa407f82e70bb6 0x10d42bc84ab05aa) (w 0xa2426d85e902da 0x14c41d88010f6a 0x357c23840538a46 0x2f4471822482db)))) (q (q (q (w 0x66606d80530156 0xf3a0dbc50914fd 0x75e06284330582 0x89406c8487058d) (w 0x3142bc80f303ae 0x256a06ccbfd01b6 0x66402980d909e6 0x11fc26b841281b3)) (q (w 0x10cc17c86ab1462 0x3cc514832b044a 0x36441d81470af2 0x14e06d80530332) (w 0x1ad407f815905a9 0x14c15e40d98512 0x163c2d18c0a80a7 0x54c6a888ff09fe))) (q (q (w 0x13d426d85ed0dda 0x11c5288417028e 0x2ac05e822512c6 0x28bc28740db80a6) (w 0xe444b180db0ca2 0x36e02980bd044a 0x258c112848701c5 0x10d42bc80471aa2)) (q (w 0x69a0acc0db00a6 0x69a0ccc0530722 0xa2415681d788ee 0x10d402389db0046) (w 0x7fe06d815900a6 0x1f44153865b05e1 0x8043e2870f011e 0x122414486b501fe))))) (q (q (q (q (w 0x75c1128803090e 0x18ec02389db0042 0x12c421a85790bd2 0x5640cc805309b6) (w 0x36e0ff895b01b6 0x44e06281130fd9 0x5661b38d7311a5 0x5644ad806716b1)) (q (w 0x40c2ed86231302 0x1a9c3fa833b02a6 0xfb429180b90226 0x13d42f687e50f62) (w 0x22cc11284b10c76 0x36c062805301ee 0x1f541bb81a68227 0x22cc1128113129e))) (q (q (w 0x31406d805301ee 0x17c41cc837281b7 0x1a141e284170862 0x3cc40c84bd0976) (w 0x2a443fe411387da 0xcec0a941598ee6 0x121c49184c30226 0x1e0435787b10a46)) (q (w 0x31427a86a10bda 0x1fb423287fc8227 0x14c08980c50fca 0x3143fd87e501b6) (w 0x32944ad4113844a 0x105c43b81b90762 0x29443f687f5008e 0x44c0fd838b12c6)))) (q (q (q (w 0x36c02985230156 0x296a089c0c50fca 0x1fec11285790656 0x7ec0ad87ec8333) (w 0x1f9406d81130332 0x1d0c1c34113818a 0x84100884b09fe 0x3cc1ff89db0762)) (q (w 0x14c2a18671008e 0x18c411280db0226 0xe5402941a792b6 0x7fe19588128373) (w 0x89405e81b9034e 0x36c17e41a78226 0x75a0d3c1a700a6 0x6e605e8053090e))) (q (q (w 0xfe422642098226 0x82442e4227835a 0x89405e81a702b6 0x6e4112415b8226) (w 0x56e0ad88130226 0x263c328853312b5 0x258c01088e70762 0x13740eb86d10526)) (q (w 0x22cc23f811301b6 0x5e206dc05302b6 0x14c0ad88b308fe 0x14e06d81a7100a) (w 0x232c42585e51819 0x36e26e86d10402 0x2c42089c3431075 0x168c42e415b8156)))))))) (q (q (q (q (q (q (w 0x14720bcc59110be 0xddc1a441a78942 0xba417a89a88373 0x21743ad885f0b46) (w 0x24e407e4209942e 0x2ada07ec95112c2 0x17a4287807f035a 0x774004822509b6)) (q (w 0x30a12dc0c500a6 0x203c40a8477167a 0x201c3d98813055a 0x774004822504b6) (w 0x96e28780c500a6 0x11dc45c841f128d 0x47a137c0bd06ee 0x243a08fc805055a))) (q (q (w 0x108c1548a0703de 0x16542c881af082e 0x12ac2f486ed00fe 0x9c605e828909b6) (w 0x7741568477145d 0x774004822504e2 0x14c062844b09fe 0xb8212dc25b12b6)) (q (w 0x2411284db0bd2 0x9c6062805303ba 0x2164154816f0291 0x9c427f8d1b0b22) (w 0x1fc35a8191035e 0x161c2f480bd0512 0x2411284db0dda 0x47c062805303ba)))) (q (q (q (w 0x3140ee80bd04de 0x96c0298009044a 0x329208fc39512b6 0x5e20a4c50f0796) (w 0x140c0f741799a36 0x136c376824f06ce 0xd720f7c4b10c76 0x90e13282430ece)) (q (w 0x7bc28182a90b21 0x2064360824306ce 0xb8c327807f035e 0x17a4376863b0bde) (w 0x12c4255814b01fe 0x51c144842509b6 0x77405e81690a46 0x14c0048225018a))) (q (q (w 0x7be08f8bfd023e 0x171407484ff12b9 0x1ddc139827718da 0x17bc171807f035a) (w 0x12c425585e90dda 0x5a40a3828909b6 0x89406281dd017a 0x47c0298bfd0012)) (q (w 0x2a1208fc1ef12b6 0x20640fb85e30d82 0x1ccc385830901fe 0x136c37682890f22) (w 0x7be0c884b10bde 0x7bc533814b0621 0x17bc31d81690486 0x2f425582e30962))))) (q (q (q (q (w 0x136c2f4807f0512 0x3140ee8009044a 0x4bc334835c83df 0x4be00d8081168e) (w 0x1ab40a381cf12b5 0x14c0ee87eb072a 0x9320e7c11f018a 0x253416c864f10a2)) (q (w 0x89405e814b020e 0xf641ea42438012 0x100c62584770a2e 0x36c35f83b10a0a) (w 0x65414387d10bca 0x137436885230ebe 0x2f44188051008e 0x96e17186d6849b))) (q (q (w 0x932135c10704d5 0x2411280050486 0x11dc1dd424d83ba 0x193c42889470186) (w 0x41c4a682d91aa2 0x8940ee80bd0296 0x6a2137c24d0012 0xec414c894713f6)) (q (w 0x13d43548a7b1022 0x93413780bd0a12 0x89406281dd12b6 0x73c08f80530012) (w 0xddc2988218849b 0x9840d6840105aa 0x136c2f4806704ee 0x11c23b81e480cf)))) (q (q (q (w 0x9ac2e28831090e 0x77405e814700ce 0x14c0048225018a 0x19e0e7811f049a) (w 0xed428b84810fcd 0x1c0462583791392 0x13042828467082e 0x20641d886c10d32)) (q (w 0x3fc32780db0466 0x2f4079814b0206 0x13d435080050402 0x2411284dd0da2) (w 0x10a441e40db894a 0x1f6c461834f105e 0x2f40a380db039f 0x89427a85ed000a))) (q (q (w 0x19c08f85230012 0x31402981dd12b6 0x51c12181ce81b7 0x89427a85ed017a) (w 0x77400280db0012 0x256c0338053018a 0xb54183825281b7 0xf241b98b0b035a)) (q (w 0x2f4079814b09ca 0x12c431d84db0bd2 0x3ba0e7c009044a 0x6b416982e30022) (w 0x14741b98b0b004a 0x1d5c5ad85090792 0x20c446189bf02e2 0x2f40b48147039e)))))) (q (q (q (q (q (w 0x13d42f6850912b6 0x2411284db0bd2 0x19c02982bf03ba 0x96062811f01b6) (w 0x2d6a0e7c10717fd 0x142441e89fb0762 0x230c41684f50d52 0x2f427a85ed039e)) (q (w 0x2411280c503ba 0x36c4ad806700a6 0x1dda012c025023e 0x12ac16a82e3035a) (w 0x12c42f784db0bd2 0x272424083f681b7 0x145c26084171172 0x15742ac83b1076a))) (q (q (w 0x1a8405e8195060e 0x3cc26e86d109ea 0x13fc38080ff0206 0x1b440028a7f060e) (w 0x774004822509ba 0x7961718a62839f 0x6b40fa82d3061a 0x20c4023826104be)) (q (w 0x136c2f480bd02d2 0x2411284b10bde 0x36a10cc0c503ba 0x8640b480bd039e) (w 0x77400482251332 0x14c0128067018a 0x51c4cc8219143e 0x6dc012806700a6)))) (q (q (q (w 0x2002012c11f004a 0x5cc39787eb0812 0xa5a029c053004a 0x14c4074067882e) (w 0xb8c2554025804a 0x31ac27787fc80a7 0x47e53587f50fee 0x6d443083531101)) (q (w 0xa244ec865f0322 0x136c2f48201023e 0x31401284b10c76 0x6d403f411f8042) (w 0x2411281dd03de 0x1841c441b7818a 0x4bc16f41cf8a42 0x73c079857900c2))) (q (q (w 0x7be0a380c50316 0x9940f78c130819 0x33142ad85250762 0xad45b587fd0ada) (w 0x1fcc26e86d1023e 0x8043fb88430e5a 0x12c431d895b0042 0x7be06280250a16)) (q (w 0x8ce43084291101 0xc0c30b83d110e9 0x6d4134826705aa 0x40c1a7823314e2) (w 0x196c24482f08487 0x1ba4195808f0cca 0x1f04265888f0fa2 0x8410080c50486))))) (q (q (q (w 0x136c2f487810e12 0x2f425885ef0c76 0x150c33880ff01e6 0x90e4ad84f50bda) (w 0x93613482670c2d 0xad4112824303dd 0x314285895b023e 0x8cc43d41ef804a)) (q (w 0x8041b6864f0487 0x99465882d284df 0x90c138ca71036a 0x1d7c52b81950646) (w 0x136c2f4826f0296 0x7740b484b10c76 0x90e0ee80bd018a 0x31415a822503de))) (q (q (w 0x47c01080250a16 0xf1c112411f92b6 0x296c3f687fd08ca 0x9be062811f03df) (w 0xb643dc88510851 0x14a2143c107129a 0x8cc12685150a26 0x1c740ca84db0d8e)) (q (w 0xf1c42c42338402 0x1441198293911e 0x1d7c0a98225059a 0x17b414386710af2) (w 0x84012826f09ea 0x8fc11f12b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(2,15704342561),(4,1761313),(10,13892968618),(12,995415378846400626),(15,968361891486441587),(16,1917034),(17,579412159892778200177200848918),(18,15503671327),(19,126457662546022),(24,58830448975883),(26,6899870500373311791134),(27,120410952818802),(28,299615342713873994420368801832),(29,8080070268882895757334),(31,70729023347852956301246490),(32,981871589849800737),(34,111611974221965),(37,4665494006918778561878724394213398),(39,69520835506133846121111594),(41,101708516966422),(42,3800385095994014294027),(45,144294845125146091801228233523530016350218),(47,792727004046802990),(50,7627032831783261316381347590643734),(51,36574212297353739012333590),(56,409845160357314579),(60,113809185431598),(61,65289926773522866186215450),(62,1058466322848080014),(63,93695994163116321102151711),(65,13872496542763148828713),(66,761188061149233288),(67,409868250168680467),(70,50583642456090),(71,1360118426701742121),(72,124256760250451),(76,4206118886174890352650),(77,38219483352334750725247834153239699478),(78,118208171581585),(79,12550774830),(81,17614299410440977953203345825040949275),(83,837753103238774817),(84,968387732626915470),(86,1058466323385409711),(87,9664692337),(89,12618536832744187748377),(95,96217939001497),(96,8701401335480732963349955216662553),(97,2535600816101957642308332955123745),(98,183),(100,127006882013353),(101,120409074057373),(103,846820507706706249576388157522),(104,102815948431406),(105,842268248410013742),(106,15503999022),(107,65893320073948621328580641),(108,51509917566327511716527200114661572618),(109,53199193144077861693833238),(110,8043708259918808350751),(111,6641602578040927518753),(112,38217759305424247794047677438665941018),(113,65890700316498841330507798),(114,7600454922966447415318),(116,86871083286561),(118,842274296999182481),(120,56826191963904516446953612),(122,1012721392360838498943123038222),(123,119309226369078),(126,1032512722525215793708379258939),(128,65893172139656930144813087),(132,26127463994133958726140578880025575451838367604751),(137,927825092095434830),(138,118210050277488),(139,981902928750305422),(140,6288079354822128305727094372368439),(143,8633913991688232370207),(145,1558295504352665629),(146,117657945636953),(147,1035927977369919527),(148,276895188119542529707702894009510433681369394770706466),(149,569518312424578215683681878046),(150,69519949954314326900072490),(151,53198639728297634660753550),(152,13825745055),(153,2535583481011882170359681764605984),(154,846820508149536170096974290966),(155,896306371543924375888534757391),(156,7261870225915882372859095769604143),(157,11437526309087280939033),(158,12618117938602933084182),(159,15772016813),(161,517972787932479526),(164,8523418199579642159219),(166,64987363272715135667658778),(168,1288047087694594070),(169,1288047087694594062),(170,1288047087694561294),(171,1288046537603203086),(172,106392187443558265813123104),(173,127008090284055),(174,128108541436054),(175,12618090910408166268950),(179,87421510402193),(181,19109802600157536914418208596644020242),(182,927827291051507744),(188,916141519771542938264768274482),(189,14430101550),(190,981902378993664032),(192,10671562897),(195,129205167054999),(199,114856586921469712085499964),(204,64684394357862901943099414),(205,544750443698991235197847158899),(206,563016479982411808),(207,34155032303373048640299018),(208,13892837529),(209,4169428061659701960721),(211,1058472920589451378),(212,14362312793),(213,12081004712),(216,86446239720617418101612566),(217,13208413748962376736809),(219,11437499272095817015327),(220,846816880670992988658742263895),(221,166029410197518),(223,20106885910747251276208120742554107935),(224,108205723553268118529196070),(225,1179772),(227,788217356233130129),(228,14430052505),(230,1035894442466934840),(231,8080606260468861059217),(232,569507428771373394846848303136),(233,70730646598314587626815536),(234,12987489725868378095648),(235,69823103431138356519755798),(238,12214255649),(239,563013732679901276),(240,4612231017211802509372),(241,2535600816101920748820185536020513),(242,96767761162297),(243,128104850071694),(244,8375664084311025746090),(245,927841584635174935),(246,37783396492986988374745143),(247,65893320177480281373278239),(248,1908873),(252,113811198836895),(253,986406528108871734),(255,66195551204541422834540566),(257,128654740144299),(259,2140029502325308669962),(260,539796868861546427330301714463),(261,14905446625006609326090),(262,1585380324706803744),(263,569514681957248100459239170070),(268,6494042076318359871514),(269,115458788237401),(272,2332742054721546706461536693772315),(274,1753174),(275,8523287541306391724071),(276,12618117929805699014681),(280,124256894992498),(282,7526992243785515253896),(283,4206335084794386464778),(284,86446239594516636052193327),(285,10469253151),(286,1941645),(289,569507428144062469461218959391),(290,120410617364555),(291,25233760344),(292,8154447287109207810198),(294,279804674200949834574637424650),(295,1360113478899417102),(296,1360113478899384334),(297,1360112928808026126),(298,563016481593196573),(300,203417369329699),(301,11437814539463432749087),(309,8043428966921513721883),(310,503637011892226689829007205183768970280970),(312,51513710589879608631645259159558283286),(318,1058472368820052110),(322,927827295346589784),(326,856725236946700783730016108570),(327,15053088154683460649032),(328,113257550340174),(329,8043748751632048054298),(330,102816485367922),(331,63473070155292609173970966),(333,100067639189619),(334,1819518574713471015),(337,8043492048657747632158),(338,3689758674745876013085),(343,15503843374),(344,1747451637243011144),(346,8338914727845095194738),(347,102816753819818),(348,32038231518424479794610186),(349,30225359365397192252915738),(353,8671010166018542305394),(354,113810125013137),(359,1396146674501828646),(360,1396146674501828630),(361,1396146674501730326),(362,1396146124410372118),(363,12618523272465000882207),(364,981886981669904411),(365,123323420671536547930693664),(366,7708231791210006797421539622346779),(367,963870386419859479),(373,69823436008529866393845783),(374,7343088965789655503642497999257626),(377,111229809129357254522101808),(379,563012083009683516),(382,69823546725036846611693599),(383,179772432990218),(388,1414163272303001642),(389,1414163272303001626),(391,118208238706833),(393,968387181327671449),(404,8080367521303252688919),(405,8080218887670598983702),(406,8080637741129185624095),(407,123614842019113204191584266),(412,93693927983656080322551830),(413,15503843343),(414,13356496617655794884655),(415,579425459663894030720105799722),(416,88520954617886),(418,113810192195737),(419,8782565635006407006921444039057430),(420,846816880043695580120248672326),(422,90553455138721376729238961282622902478793427701063691),(423,128650444234787),(424,11585118278274758623261),(426,13825671192),(428,13892837530),(431,61484056442545548688442607980019204146),(432,8670956121173276180594),(433,539759690702924679678257258523),(434,981863889711595552),(436,343),(437,14832845001),(438,463901001343385614),(440,8043600154840147886167),(441,14228750536),(442,119311441690777),(445,3858185466848698294028083097479201133080797199),(447,1468220762757857351),(448,1468229558850879559),(450,1053962174002225353),(453,129208120172658),(454,522480784801194034),(455,299611715936415142285970522137),(461,86446867058562749476102170),(465,1837537375028019293),(466,968390482010407054),(468,39050737862767529169879832186316906519),(469,15503999127),(471,544997684231725112),(473,12618608840857921118230),(479,1486237360290619402),(480,12175328513094859710474),(483,7932662951678455308314),(487,1053962723422486682),(490,1837523629521952844),(491,129207314800815),(494,7890714022669808629503864802107415),(496,1288108110589935638),(497,129207784546474),(498,127007485706326),(499,193520221224992),(500,19109822904851572910340543666798714909),(501,12765628834200420605963),(510,113813011087375),(526,118761685901471),(531,12470404365078758055954),(533,1040455772965273766),(534,1017933926738837618),(535,968391028141899890),(537,120410953375858),(538,17594266599438),(539,8634062632476034154611),(545,103916399476766),(549,8670987648569691291822),(550,66527433523256),(552,1017933376915914866),(553,13356005721448724906026),(554,1558296054712647706),(555,124259244064882),(556,104580717454789896468922394),(557,1558296054712647754),(559,10201276503),(563,846853145309220564801958363154),(564,1540279456911474710),(566,32342455257719094366240786),(568,6174736416),(569,124259041951827),(571,8523328116583991533599),(582,66499000275189672045895722),(585,846820507706571121248212541495),(587,544997684231733304),(589,8486322015906839584791),(593,563016481593032760),(596,113652235457531251960594505),(597,30790016974870),(600,432),(602,96218677321873),(604,8670987648570161209459),(607,986403780672307293),(611,122414291183437625738649622),(620,121510733349021),(621,420),(622,416),(623,986407080079573106),(625,12987435655186334015520),(626,1058470171944501402),(628,14497276047),(629,86871888494625),(631,4612194984015730008106),(633,355810211233259542),(634,428),(638,424),(641,194620672491619),(642,194621209362531),(643,194621209395299),(644,129208120270962),(645,15705358563),(646,15436898419),(647,15705333875),(648,104579721240502737086144538),(653,12081045679),(659,1612415116274950179),(662,2332729671694228797331117286088726),(673,10551929453568162258958),(676,13282160193960348811304),(677,15638249672),(679,15638003880),(682,517973337956999210),(683,57181517660198),(687,63140865398124028221031242144504447048),(692,842269898684211353),(693,463901001410535438),(700,17594266632214),(702,15906472108),(703,62265435778930713914105888),(707,1666451723256750181),(708,842274297200484505),(715,124808731189362),(725,13651153627726985224245),(728,13724918087124272185396),(729,931043344219167655751412547668),(730,14362542169),(736,10551929440923711389721),(738,86871083253793),(739,12987156412214738083872),(746,3383355),(747,213857293451274),(748,819738702582046743),(749,216056316706826),(750,218255339962378),(751,14315123789751604543522),(753,222653386473482),(754,224852409729034),(756,3449143),(758,3514655),(759,3547451),(762,108206498447123605403295782),(763,85769960300575),(770,113811266068646),(771,11437526291494759424041),(775,842269348995481720),(777,3547423),(779,30225322453892447099748362),(780,3187043),(781,6936818041063652671602),(783,98967926169768),(784,32989308600346),(793,127008023134361),(794,1058470169796796570),(796,10552501410720838311962),(797,3547439),(799,968389380351017102),(800,307045703955184262902748741664),(802,17531416866987304116437002),(803,14630715485),(804,3318099),(806,11745222776),(808,15503999119),(810,3547447),(811,247605237042488134778759692312),(812,111229809129357253850562576),(814,3350841),(815,6288294709540321106910483858055195),(820,12416549017),(822,711647909250457630),(823,1058466323385409688),(824,10551929453568162258970),(825,1824012830304206920),(826,119861197004915),(827,355810211233259546),(828,396364600662482975),(829,284757342565251230070105980959),(830,963883580156223566),(831,1837523629186318408),(832,8486322008206566809616),(836,986385636918493217),(841,3187027),(843,4237642504136466491770432380115204790121078818),(846,3449175),(847,14430101663),(848,3514711),(849,3383643),(850,8670987648019868516524),(851,15772377295),(852,3514715),(853,990912328974418034),(856,11437373169657520111647),(858,11437499272096421175318),(860,1053945129088696474),(862,819705165866516512),(865,30226244885683268952932362),(866,11812593815),(867,3449191),(868,842274297200484497),(871,13892903054),(872,3416427),(873,563012631691485213),(874,3481963),(875,11437373169657520209951),(880,1053929182612791326),(881,3481969),(883,14351814606019314769930),(884,8080367507011749019670),(886,3449203),(888,129207784276138),(890,544999334170386520),(892,8633859946850014077069),(895,127558852731055),(896,13356496664934795034666),(899,1012721393541430119660534218762),(902,68727262249052),(905,1058470720894754958),(906,1000289707586574404256400736290),(907,102816283861146),(908,3473467),(909,517972787932512298),(910,26391433527334),(911,4243215057748501389391),(912,6107537434),(914,85771571404816),(917,113259898961952),(920,51509958094007308731010578846201298954),(922,1693471115353915448),(925,13651644583309428523058),(929,1017933926604423282),(932,1277980),(935,1058466322579898422),(938,1053905542240329827),(940,120409073991837),(943,481917599077490714),(952,4612231017211802493020),(960,413),(968,517946946456313882),(976,353),(983,1585335794216992797),(987,34714767716475112885402438281566097306805923577890),(989,517964540790104090),(993,927825091356991543),(996,1058472916629209118),(997,8043298378478862655513),(998,93696215596118192817561625),(999,12987489725870190493728),(1000,14942074387581001416719),(1001,68725382578205),(1004,103366957998188231465033759),(1005,62265509385714092705267734),(1007,68725584363552),(1011,1747451636638908488),(1013,15503843473),(1016,309519165997517732022256468002),(1020,8670987648570161225843),(1028,1824007879146070043),(1036,1842004685469507611),(1037,129207784415402),(1039,511805451490984386646572047264783700131874),(1040,1824026575273435208),(1041,50180385232885341968731617219062284306),(1042,842273197286178931),(1044,1837537374155546696),(1045,563016481593196636),(1048,247715023680618510),(1052,463919145969901590),(1055,7261682063566961941832633420562511),(1056,14429839519),(1057,11142342353119804121105),(1058,113643639274792352479641625),(1060,563013732679901244),(1061,58830449360938),(1062,486447589735653418),(1063,23575750736072334194630666),(1065,927827294809686048),(1069,120411020517490),(1073,9664438301),(1075,63779392602162),(1077,4612231017210124361753),(1078,11437373171306787553299),(1086,981871590386171934),(1090,66528306159728),(1096,1017928976990388338),(1097,56826413126651923451830359),(1100,1687672),(1101,6936818041613542752371),(1102,196819561537571),(1104,30225064149929771279728650),(1105,10551749296938616569873),(1106,15053106176229534007328),(1107,8670956114024571551858),(1108,10201464921),(1109,12765664863547799822362),(1110,990912328974811250),(1111,3449209),(1112,4612203994514123972650),(1113,14497276111),(1114,6936818044912748806259),(1115,68725382553625),(1116,47834259308566),(1117,13872496542763753201752),(1118,8486484160886587252763),(1120,986405979695562867),(1121,10551893420373029634070),(1122,14020376745076430102620),(1124,86871083188257),(1126,1058466873409683663),(1127,102816485163122),(1129,11142315338119445266446),(1130,15436218470),(1131,70730646787462470421659686),(1132,10604380190),(1133,33853022344527157685223464),(1134,102816485294194),(1135,3481959),(1141,8634062633025789968498),(1142,1585335794418778144),(1143,129206509478030),(1144,70730646877534465519370282),(1145,1058448728514674830),(1146,11142297321521979711530),(1147,108206498447133502014808162),(1149,851272699087028240),(1150,119856431865946),(1151,127008761372879),(1152,102815746990234),(1155,113811198713927),(1156,113812742332561),(1157,13892116495),(1158,311),(1160,103367400738063144695619599),(1162,1558295503815794717),(1165,14362214489),(1166,14020088512500382261301),(1167,1062180664589825552016178667543),(1169,1585333595462623264),(1171,788217906391629969),(1172,8633923006042299809964),(1174,932341340871843994),(1175,13825876014),(1176,3514721),(1177,563016481593196635),(1179,66526628192288),(1182,3481903),(1184,86871620124705),(1186,1216034024884133898),(1187,119852807954519),(1189,5608458773932340879376),(1190,981886980864598043),(1191,117659958714422),(1192,3416445),(1193,11437445227251558137903),(1194,118211325722783),(1196,986391133402873998),(1197,1425454),(1199,932341340804694166),(1203,127005338452137),(1204,13208413754460270542886),(1205,8043748778028850454544),(1206,8633787858466026315806),(1207,517946396431958042),(1210,91269197053998),(1212,1468222412562219079),(1213,5829716119477885009950),(1215,792717656788664456),(1216,15503843470),(1218,101717040799896),(1219,13892698249),(1220,1035914785915191329),(1221,14430101646),(1222,108203325485551235583762470),(1223,14430101679),(1224,95118293139601),(1225,14630912090),(1226,8486484158686758821927),(1230,102816753819802),(1231,111833681639768119432634418),(1235,1540278906014588953),(1237,86869271273502),(1238,103365435662481),(1239,1040418382992457758),(1241,10671571089),(1242,13651113095330943262770),(1243,13651153631026661179442),(1244,113811266068649),(1247,927828394320977935),(1248,15503581343),(1249,87971601784878),(1250,120407261962397),(1251,102815746965619),(1252,12617969311018801094687),(1253,5829855740959857762334),(1256,13208332681418425950255),(1257,127008761372831),(1258,113810192195734),(1259,1711436585663037469),(1260,4243233054552609906714),(1261,129207314800782),(1263,12214255646),(1264,113260301787166),(1265,1687696),(1266,13872496541113814548536),(1267,8634112156672665083962),(1268,96216797241383),(1271,14020088509751536082989),(1272,96218677321870),(1275,111833681743350910123655184),(1277,1558314196654440474),(1280,282280555275775397087943393298),(1282,927808051544481870),(1284,14020088508102268911676),(1291,8043600154838469697559),(1294,118211594543306),(1297,113647513257681019443019806),(1298,102815948423322),(1299,15436726374),(1301,119860592615502),(1303,129207314800838),(1306,927828392173494287),(1308,12618036865563303231567),(1309,118208171548699),(1315,13356005721448725102666),(1317,247615514129579597174357114890),(1319,13577839566227331530800),(1320,1040449725517127830),(1324,127558852591655),(1325,8043618185727237677083),(1326,120410416455822),(1327,59485062437019639940397353020015870024),(1330,1612345298024603689),(1332,1711436585662898236),(1333,8634112154473641828406),(1334,113811198918815),(1337,981870486713802783),(1342,111061144649821),(1347,15571149026),(1349,199018853261347),(1352,12987070844371237863453),(1355,1695946),(1360,13208413754460270772294),(1364,10738720922),(1373,15503999183),(1379,1058466873409683661),(1385,129207784538314),(1386,1540278906819895321),(1390,13892845727),(1395,104576695600647841765384221),(1400,114852565094406983399596124),(1409,990912328102273181),(1410,113261912399926),(1413,127008761258150),(1416,127008090284182),(1422,129205167038618),(1424,96768768680081),(1427,12214460470),(1442,129207784399023),(1443,53199119357155448965939336),(1449,14020088512500852293692),(1450,932333094467485841),(1452,12214992950),(1453,1058470170803519662),(1454,262473514573395310948597170186),(1459,13892722763),(1461,13825916982),(1466,1058448728716075162),(1468,96218408689806),(1470,14020088505352482938909),(1473,102816485294234),(1476,15705161834),(1479,109413152407694),(1480,113812742463647),(1482,8670987648019868377263),(1488,86871888756769),(1489,86871619870750),(1491,14430101649),(1492,13825720350),(1496,15503843487),(1500,118208238706830),(1505,113813010702478),(1507,1612398074918617126),(1510,11437499272096421175334),(1511,3652689537967054798858),(1517,91819959640206),(1518,11812593834),(1524,8486430115490425069607),(1529,118209245347999),(1531,10470162460),(1533,12483428410),(1534,13825949754),(1535,14631419994),(1552,14631010397),(1565,97318524403742),(1566,13577348635934797389872),(1570,990912328639144093),(1571,15638143144),(1574,119857371389982),(1580,86871888592929),(1581,963870386016215063),(1582,13208386729564038815782),(1583,101166680875153),(1588,1035941172315086919),(1592,126452159619177),(1593,113812742463633),(1594,88521290522654),(1598,8707921672960638042284),(1601,13355924648408021327914),(1606,124806650757288),(1609,85772108693537),(1610,711654509138894875),(1612,819723859510845494),(1617,13872496542763753201720),(1625,12550660253),(1626,13825441905),(1628,1687676),(1634,109412398870107956040917039),(1638,96768768680078),(1647,123617129618052973334986786),(1648,13356375050705580163179),(1652,12765709898993511907343),(1661,8043744286519219970071),(1672,8154384206473894936712),(1676,1053955570891857998),(1680,7018496128474099116123375454617626),(1685,108203104088588605979025455),(1687,13872987473606244515896),(1688,7600896314764337471503),(1689,113260167569501),(1699,86871888822305),(1704,981886981401468955),(1711,113260167405646),(1712,10469900381),(1713,10469744719),(1714,13825704029),(1715,86871620321313),(1717,128656685768782),(1718,13577857593820316500016),(1720,85772108431393),(1728,6383294111765278867592),(1730,1015887),(1732,119856432029789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c00482430449 0x8401280c512b6 0x282420b84be823f 0xc1c18283b10b2a) (w 0x1fcc53588b1148e 0x1c1c452423381e6 0x8940cc894f029e 0x840818233056a)) (q (w 0x1c243fb87b10fde 0x1bb427a85ed0f02 0x142c26e86d109b6 0x66606287fd004a) (w 0xec45b58b8f0805 0x29ac4588a4703ea 0x1fdc3f9811f0042 0x9426e86d1018a))) (q (q (w 0x19741774233808e 0xebc48e88a503b2 0x17043fd894f149e 0x54c11982b5044a) (w 0x843fe856d0332 0x1b743fb87ef0fe6 0x13d42f687810e12 0x66601280c50a16)) (q (w 0x25c155853f1141 0xc2c2ca859106be 0x17bc26d86ed0d8e 0x7ba119c0ab0962) (w 0x21fa0ccc0c50332 0x94440856d05ba 0x136c37687810e12 0x164422084268487)))) (q (q (q (w 0x90c280826f8b2a 0x1bb405e88190d32 0xa2407f810709b6 0x7f42aa4243869e) (w 0x14042c8829d0ade 0x1ad416a85e301b2 0x17a4120834f0486 0x3fc08184db0dda)) (q (w 0x1bb4144873b0512 0x157a06cc02509b6 0xec425e84c3081e 0x1c24277855b0a26) (w 0x15b426e86d10f02 0x7f439888488487 0x17a41218307060a 0xcac07f810309b6))) (q (q (w 0x3cc05e86e9090a 0x1ba4010834f0352 0x1ba448d80f3017a 0x36415a8225017a) (w 0x47c010850b018a 0x36607980250332 0x102418283bf0ab5 0x1c243468829031e)) (q (w 0x214426e86d10f02 0x1ee420888190ada 0x40c06c894d05b2 0x20a06cc021020e) (w 0x177c43f85a30a8e 0x21ec4308881064a 0x434a826f0a02 0x87c0c982050bae))))) (q (q (q (q (w 0xad43c8828912de 0x1e0437b80c5094a 0x20e11284db0dda 0x63e42a83c71101) (w 0x11fc0d9864708e1 0x146415582330bbe 0x87c10285910dce 0x1e44144896f0a02)) (q (w 0x15e426d86ed0d8e 0x17742fd8944840b 0xb4015855a8467 0x1374368856d0466) (w 0x90e27a85ed02a6 0x123c50083dd0fcd 0x1c8444a8641092a 0x814121885f10ea))) (q (q (w 0x1aa41208021069e 0x2dc27a85ed0ce2 0x20c0c782930af2 0x19c42bc8225016e) (w 0x47c010850b01b2 0x940cc84f50bda 0x9fc04889c88107 0x21fc06d848705ba)) (q (w 0x21ec39e856d04ee 0x8428588551102 0x2f408f817302d2 0x1e0438481dd044a) (w 0x136c37684f50d42 0x9406280830012 0xec438d4091820e 0x105c39884c103fa)))) (q (q (q (w 0x1fc2ca85910322 0x2411282890a02 0x40c07980c503ba 0x31cc41d40d981fe) (w 0xdf444882d70b8a 0x774112814706ee 0x16c20ccc0c50012 0x1bcc0ef82f7064a)) (q (w 0x192427b8481090e 0x2f40cc84670cf2 0x13d435081dd044a 0x1bb406c80ff020e) (w 0x31400484db0bd2 0x27243a184728333 0x77400482250352 0x241c41b41fd818a))) (q (q (w 0x223448d813d0cf2 0x3640fe81991192 0x47c010850b028e 0x1a840ee8225017a) (w 0x136c37685e909ea 0x9406280830012 0x354206cc09101e6 0xb643dc885103c6)) (q (w 0x24406c8199929a 0x20c00481dd044a 0x862048c107018a 0x1fa06cc73d04ee) (w 0x136c2f4896f13d2 0x7f605e8831008e 0x99413b86590e89 0x3643c086dd0432)))))) (q (q (q (q (q (w 0x47c041809102e6 0xf2c0134083804a 0x21ec079850d09ca 0xcb41b080268123) (w 0x9406287f310fe 0x22f443d80f30122 0x1232048c083004a 0x2ac12484090522)) (q (w 0x6b45bc89e281b3 0x36421a82d5008e 0x7d414484db0bd2 0x1fc0c8823281b3) (w 0x90406c82250a86 0x13d42f680ff0206 0x4fc37884db0bd2 0x3cc27283c90796))) (q (q (w 0x1fe04180250a1a 0x20dc19782db1119 0x1fc3e08869111e 0x3cc04184e50796) (w 0x1754357850d0206 0x86c2de407f804a 0x26dc2d180c7082e 0x2446a882090a7a)) (q (w 0x136c37685d50dee 0xb644a68289018a 0x150a06cc10700fe 0x1ee406c82250466) (w 0x41c120807f129a 0x13d42f680ff0206 0x296c3a784e480ff 0x94062850d00fe)))) (q (q (q (w 0x1caa03fc0f30106 0x1d2426184d90392 0x83a06cc3610d56 0x36411280bd07ae) (w 0x123c52f40d9804a 0x1b044528507092a 0x136c36381011032 0x103c08388510f72)) (q (w 0xf54452411f8a7a 0x35442078819023e 0x253416c87b910a2 0x3e4079855101b2) (w 0x20c03f8091020e 0x1a9c5b5407f818a 0x20c062807f14b6 0x24620787e680ff))) (q (q (w 0x64c015821f0571 0xae3c8896f016e 0x1fdc20489db0fd1 0x17b40a980470056) (w 0x154406284f50af2 0x36603f80830482 0x130c45685610c7d 0x10cc26f847f08e2)) (q (w 0x1a9c0f5411f856a 0x54c023811f044a 0x13d42bc85ed0156 0x20c03f80c501b2) (w 0x47e1e387fc81b3 0xfb41a6841500b5 0x1fcc3fd80dd0a7a 0x1fb439087b10fde))))) (q (q (q (q (w 0x13d42f681530056 0x154412080250af2 0x19ec0b5405b818a 0x1fdc3f6805b0172) (w 0xac3f987ef0f62 0x13d42bc85ed02a6 0x20c2a88025018a 0xae06c807f0482)) (q (w 0x20f202dc98f1059 0x16e02d83c7131e 0x36405e82250202 0x2e603f80c50af2) (w 0x6fc062811f0449 0x1fbc3fb87ed0ff6 0x9406280b90fe6 0xae01580d900fe))) (q (q (w 0xb5203fc5ed0735 0x226205cc4f317d2 0x7dc0ec8bcf05ca 0x6d41b6856b179a) (w 0x1b0434c826f0a06 0x3fc0a781bb1032 0x18ec37685510206 0x2e405e84a50962)) (q (w 0xa24041850d0896 0xac4ad84db0bd2 0x20ea06cc0c5004a 0x2f3415385df0c0e) (w 0x2fa402881f70dce 0x1e444b787b5105e 0x2e406c867702a6 0x256c04180c50896)))) (q (q (q (w 0x136c2f484f50bda 0xa24012850d0056 0x99440d835c81b3 0x7d4171818d0ad6) (w 0x2f3439b814f142e 0x26540d182d50cbe 0x31408388bd129a 0x18ec26d85e912b6)) (q (w 0xa24012850d0962 0xa941e08d2081bb 0x2234438885d081e 0x3fc303826c81ff) (w 0x2f34335868b054e 0x7dc12585d70bba 0x25bc05b80510326 0x19dc2bc81530f22))) (q (q (w 0x154414480d901ba 0x1aa42f6895b0106 0x136c37685e909ea 0x93447a40d98056) (w 0x20bc41b80dd860e 0x11c4ed80b91066 0x40c194843509e6 0x18ec26d85e901e6)) (q (w 0xdd43ab40b98962 0x11c426188cd158e 0x89426f843308fe 0x15e433880ab0162) (w 0x13d42f680b90cee 0xd8c1728d508173 0xc1c0fb8269059e 0x17a40a7836d0ad6))))))) (q (q (q (q (q (q (w 0x944ca88bd09b6 0x3fe08387b9018a 0x214407f80dd05a9 0x40c45e894d132a) (w 0x136c2f480c5020e 0x37601284b10c76 0x20ea07fc197046d 0x20dc5f485290a7a)) (q (w 0x19dc26d86c71066 0x2a40da8bc68203 0x89407f81010752 0x2ac05b804700a2) (w 0x3742bc81530ce2 0x154406280d90172 0x13d42f6895b0106 0x9401584db0d8e))) (q (q (w 0x296c2258b048173 0x2d7404385e481b3 0xe9421d84110cfe 0x1fb4390837b044a) (w 0x11c02888ef0896 0x19dc2bc81530fd2 0x13d42f686a901b2 0x944ad85510a1a)) (q (w 0x3143fb87b10fde 0xf2c0e78b5881b3 0x1fa40f584f281bb 0x1dcc0fd822501ba) (w 0x37607980f914b6 0x2c9c3f4807f09e9 0x36406e81ef018a 0x20c015895b0172)))) (q (q (q (w 0x10c078402b818a 0x1a245d088fb0356 0x36c0b4827304ee 0x4fc06281dd02d2) (w 0x10c07981fc8087 0x89405e81470972 0xa2428681730012 0x6da021c0c503ba)) (q (w 0x10e021895b121a 0x20ec29e80c31079 0x89420487b5105e 0x1fe06281dd0012) (w 0x1fc48d8839106d 0x77411280bd144e 0xf5c03fc0c50012 0x2e604180250056))) (q (q (w 0xdb206cc025144d 0x276a06ec1b50672 0x1cf406c80f180c2 0x89405e814b01ba) (w 0x256c041817303ba 0x2405c84db0bd2 0x36601280c50056 0x14a4532853d05e1)) (q (w 0xa043e880ff0cb6 0x2fa416a82d310da 0x3143ed88330f6a 0x136c36385e9028e) (w 0x14427a85ed1186 0x276c06ec0bd1062 0x256c06c8831008e 0x15440b880430172))))) (q (q (q (q (w 0x89405e80250106 0x31401581dd0012 0x36c13b826a8087 0xa240db895b03fa) (w 0x77411280bd02d2 0x2426d85e90086 0x22f205cc0c50056 0x77411281070332)) (q (w 0x31401580090086 0xddc28840d9804a 0x121c44086790992 0x13d4354885510fe) (w 0x89405e8831008e 0x36e06281dd0012 0x6b431081e505a5 0x17a412f826103ea))) (q (q (w 0x78c11240f989b6 0x1d1c46481018012 0x9dc39c87290b8a 0x51c03f80db01f2) (w 0x20c4023817302d2 0x7740048225017a 0x15142d9407f818a 0x175c26486f30562)) (q (w 0x108420c85110fa2 0x121c33c846906ee 0x1ef443d885510fe 0x1a843c086f710c2) (w 0x14402384f50d52 0x2411280bd1062 0x208a06dc0c503ba 0x145415d86170446)))) (q (q (q (w 0xa0407f855714ca 0xb54169886d032a 0x37402880db036a 0x364418807f12b6) (w 0x17a4363863b0172 0x20c2a884db0962 0x2411280bd004a 0x5c402180c503ba)) (q (w 0xe7c1bf402b8056 0x203440588d718ba 0x1654110826e8087 0x2ff41f68043059a) (w 0x42ed86950d06 0x202c3d980bd016e 0x136c37686c70fca 0x640689e70062))) (q (q (w 0x67a021c02b17f9 0x9043d980230516 0x203421a89e70062 0x1c40cf402387da) (w 0x8c021407f900a 0x9406287e50002 0x6120802b101e 0x1f7c4098411051d)) (q (w 0xac4028807102a 0x2ff41c2837307a6 0x201421781050bca 0xca405b82250ea6) (w 0x1ecc05580bd0162 0xac40780c50fca 0x892011c00101e6 0x142c06282b503fe)))))) (q (q (q (q (q (w 0xfb403f80250056 0x8c21a802917fa 0xac40787b30002 0xddc05440018482) (w 0x2dc12188148047 0x1ecc12080010af2 0x203c062880d0fca 0xbfc1bf40018056)) (q (w 0x204a021c0bd016e 0x136c363880d131a 0x202c06287e5036a 0x10c295407f804a) (w 0x4142b584110b06 0x136c36387b3029e 0xad4402880b036a 0x3143f280bd044a))) (q (q (w 0xac03f80250a16 0x20c1e388148107 0xad44028bfd07da 0x9428580bd044a) (w 0x256c03f80c50fca 0x20e015880f0002 0x14404cc2a10131 0x15e421a82d505a6)) (q (w 0x256c0da807f0106 0x17a43f2880b0002 0x203c01280c509b6 0x292c04640018056) (w 0x27ec2648411076e 0x205203fc4f50d52 0x1ecc40388130202 0x9406287e51016)))) (q (q (q (w 0xac0008083901e 0x23604c82d28003 0x26623e83770381 0x68c3978ba717f9) (w 0x2f4112880f1016 0x4141e340a98fca 0x14a421980ff100a 0x26626d86c70132)) (q (w 0x179402d81051009 0x11fc33f840909be 0xb2c651844d088a 0x104429e840f0132) (w 0x2a44ad8813102a 0x2ac05e80b7044a 0x1f9440587b3100e 0x1bdc40780010aa2))) (q (q (w 0x94062802b0f02 0x6d404682d480b7 0x1c40cf808d8052 0xa41f689db100a) (w 0x15e421a8bfd008e 0x203c26d85e900b6 0x1f94012880b0f66 0x20c000802b018a)) (q (w 0x178c105405b8056 0xdb42b5802f043a 0x1f9a017c0b7029e 0x201421d87210822) (w 0x23bc373844b074a 0x54c02380511a62 0x201c0a38241005e 0x42a8880b0f66))))) (q (q (q (q (w 0x17b4407805b0a1a 0x2f4112802509ea 0x26601580c50fca 0x1b1c208804312d1) (w 0x2b440240a989b6 0x204c05480ad820a 0x9440587b307da 0x1f9405e8225101e)) (q (w 0x2644ad802b018a 0x2a60158bfd0002 0x202c409802312d1 0x2ac26d86c7101e) (w 0x11c3f280bd044a 0x13d42f680a902a6 0x2ff401280c50056 0x9dc39740238056))) (q (q (w 0x54c023804904c2 0x103c3f386e7015a 0x34bc2088497088a 0x202c3d988071026) (w 0x17b43c086f7101e 0x2f4112802509ea 0x6b4000809912b6 0xac3f280230596)) (q (w 0x8e0158bfd018a 0x1c412087b3033d 0x402389db100a 0x10d42bc802907da) (w 0xa6011802b101e 0xb8c62f857d18f9 0x6d402582d311de 0x276c0d8802912b6)))) (q (q (q (w 0x43f2880b028e 0x13d42f6805b0a1a 0x10d402384db0bd2 0x94062802b0046) (w 0xac041802b17fa 0x54404681548003 0x2792011c6130caa 0x20cc41d87c30226)) (q (w 0x3f441e4025906e 0x176c2fc4029905a 0x22cc112402b80b2 0x3134476892308fe) (w 0x1eb43d580f10f3a 0x1844c380888093 0x1eac3d18c3d04ca 0x1b843c086dd0fd6))) (q (q (w 0x2d543d387ad0092 0x13d4498800101e6 0x1eb45b389fa8093 0x1aa4000804b8f3a) (w 0x166353804909ea 0x242202dc27701f1 0x164041c2c50026 0x1eac243897a80b3)) (q (w 0x9c415a82c9044a 0x18ec06287a30a16 0x43ca84b10caa 0x13743688ce0811b) (w 0x1edc291808c8133 0x27643af8323064e 0x1b8404c895b007e 0x1e543d587a70f5a)))))))) (q (q (q (q (q (q (q (w 0x1c2436e80010f1e 0x12426e86d10f02 0xfe04180590042 0x20c27a86a90095) (w 0xfe0008049007e 0x1264ea806b00f9 0x401f8add11b1 0xfe00080c513be)) (q (w 0x1caa025c0011751 0x11fc27440598626 0x334187816510a6 0x27146b2406b938a) (w 0x12c4aa8225041a 0x1f601f84f51262 0x236515840b12d5 0x16204cc06316f1))) (q (q (w 0x7c4c24059811a 0x854115822d06ba 0x1645ad83cd07c6 0x1f4025850d018a) (w 0x2644f1401f807e 0x2ffc38f8a26811b 0x8345158647090e 0x7c11284f51262)) (q (w 0x138a00fc03f00fa 0x5840b2810d00ba 0x1944e28d3280bb 0x2ac25582d5035a) (w 0x1ac112820d00ba 0x1a8449886550dee 0xa2427a84b10f02 0xfc00f804b17fa)))) (q (q (q (w 0x2ea433a8116803f 0x19600f8001007e 0x191c24381d51b09 0x1aba03ec20d1456) (w 0x8940be807d0baa 0x7e01f801f00ca 0x140c3608cdf0231 0x16441938417044a)) (q (w 0x168c0f689b7071a 0x12c432a82890a46 0x5e2032c4db0dda 0xfc5d440a98512) (w 0x20ec50289b4815b 0x2e639d84091066 0x1bb40108bfd0512 0x33600f803f09b6))) (q (q (w 0x143c00089d31751 0x33601f801f019a 0x36610689c51abd 0x101426789ef11b5) (w 0xb9c1728885080e 0x102439a888d111e 0x2ea4106807d01b2 0x45fe80cd044a)) (q (w 0x1bdc27a89310042 0x7c01f87810e12 0x2b600080ac803f 0x894046801100b9) (w 0x13d4498803f17e6 0x1641124011815a 0x24c4056801100fa 0x242008c03f09ea))))) (q (q (q (q (w 0x1662088641091e 0x103c41089370ce5 0x141c35f861900b2 0x444ad81b50a52) (w 0x20dc41d84110a7a 0x7c01f8833105e 0x4626d86c70aa2 0x278c05581c70bb1)) (q (w 0x13d435083b30812 0x1645f9822480b3 0x2ee202cc03f018a 0x154361405d806e) (w 0x2ff420280bb087e 0x149c51382471472 0x1a84243820d0766 0x136c36387810dee))) (q (q (w 0x15627a8931080e 0x1b4c4f1809d0f0d 0x10244078859111e 0x256c02a822500ba) (w 0x2b400f803f00b2 0x4601f88990022 0x1561d5865102c9 0x2b400f80110a12)) (q (w 0x7e0c089e28023 0x20f46af8b7d0ef1 0x200441e8d19138a 0x27146b04059807e) (w 0x1ac112820d0812 0x24c43848ba900b2 0xfc00084f50f02 0x2744f140598022)))) (q (q (q (w 0xa626e88010052 0xee44548a3b13f5 0x102444788590fbe 0x24c403e82250052) (w 0x427a8ba90d52 0x4401f80590042 0x1afc282884a8023 0x4cc41083ef06fa)) (q (w 0x24c420384871246 0x444ef402989ea 0x2d72008c001018a 0x1c8420880330836) (w 0x325448a812312de 0x13d4354879f0eda 0x15441f6801118ea 0x43ce87a70f2a))) (q (q (w 0xfe63a876c8067 0x70a019c6a70065 0x1d2402cc5b50fa6 0x5fc0c281830cde) (w 0x1cda02ec0110066 0x2162035c74706a2 0x1ac20a888f06a2 0x17bc5fb8bfb0512)) (q (w 0x11fc459406b8962 0x61402e806a811b 0xce008803302fe 0xfc02ec4d316f9) (w 0x1e0438487ad0dc2 0x4401fc0010f2a 0x15b402e406b8066 0x1c92048c0af00bb)))))) (q (q (q (q (q (w 0x107423f8471082a 0x22dc23f841c813b 0x2743b28787111e 0x223c09288b6813b) (w 0x2745fb80910eca 0x843c0870917f6 0x5fc0c281830066 0x12c019c01100d6)) (q (w 0xce01980110262 0x1d2c3d182e912f5 0xd043e487ab1746 0x401980110f4e) (w 0x1c8c29e894a8097 0x1ae46a84150e8a 0x27644788a9116d 0x5fc03587650f0e))) (q (q (w 0x440258183030a 0x16447f89e28097 0x60c0c2817f0e92 0x4402587c90a12) (w 0x242019c0010066 0x1d92025c7810e12 0x2fec5fb804b013a 0xfc0c1818502fe)) (q (w 0x4601980210022 0x1d2c3d58ba310d5 0xf9c3538c208067 0x19f201fc4f51262) (w 0x212a025c8530afe 0x1bb42ca8417048a 0x2342da405989b6 0x2364b4849280d7)))) (q (q (q (w 0x2463e6853d0ec9 0x256a04ec27712b5 0x1b44ad40ad8426 0x2be0e5895a80db) (w 0x256a05dc1bd12b5 0x9744ad406980d2 0x3661208216819b 0x256a06dc26312b5)) (q (w 0x18c4ad40dd84e6 0x1be037895a80c7 0x256a078c25712b5 0x27c44ad40f984ea) (w 0x3fe5c8895a81fb 0x256a081c51b12b5 0x2e544ad4107896a 0x44e479895a821b))) (q (q (w 0x256a08bc95f12b5 0x79c4ad41198d8a 0x48e670895a823f 0x256a092cccd12b5) (w 0x2f744ad413183d2 0x51e30d895a8267 0x1be20a5c2410d71 0x1bfc4ad41558482)) (q (w 0x5ae493895a82c3 0x256a0b8cb7512b5 0x24b44ad41798c6a 0x5fe120892882fb) (w 0x256a0c9c2410405 0x26e44ad40bf817e 0xd601a895a832b 0x256a0cbcb2112b5))))) (q (q (q (q (w 0x2d144ad419994da 0x6c613e895a833f 0x256a0dbc60512b5 0x183c4ad4187830e) (w 0x6fe326895a837b 0x256a00ac01512b5 0x27044ad41c19082 0x72e61d895a838f)) (q (w 0x256a0e7c96712b5 0x7e44ad413f827e 0x5260a4895a83ab 0x256a04cc09912b5) (w 0x24112405b80b6 0x78e08087ac83b3 0x1e8c3d3879f0f1e 0x4400081e58f56))) (q (q (w 0x1dc03a825083cf 0x440b481d480eb 0x20c0f3407783ce 0x7ae394810083d3) (w 0x1d43a387450e82 0x7a41a285b5048e 0x1e0437b8009036a 0x5a40f384b10c76)) (q (w 0x235203ac01100ee 0x1d60f380750106 0x1de04c806317b5 0x20ec3da81011079) (w 0x1da204cc82f106e 0x1b1c1be89a7011a 0x76426d80990d3a 0x60403b808d836a)))) (q (q (q (w 0x1d40f3801102d2 0x1d4513807513c6 0x594055805a80eb 0x16e0b5806301e6) (w 0x18e0b48345014d 0x4a40fb83270611 0x19542f786ed05ca 0xa2425884db0946)) (q (w 0x29e24487ca80ef 0x5220b5c1691551 0x26bc2d187f900ee 0x1e3c29180090042) (w 0x76424387ad0f3e 0x1e9c2b6812280ef 0xb401541498f5a 0x14d40d688d310da))) (q (q (w 0x331410084ff0ab6 0x1c6436a893d0ada 0x1cc0a484b10caa 0x30c36a853b11b2) (w 0x1e3c1f680770e32 0x1eac3d687a70f3e 0x1944d7402b83b2 0x1963cf878f0f2a)) (q (w 0x236438487b70245 0x26ac19386e30daa 0x15b417b87190f02 0x1e7462680650546) (w 0x1eac3d68ba90056 0x43ca878f0f4e 0xae03a85230022 0x1024400808300c5))))))) (q (q (q (q (q (q (w 0x18e0158011101e 0x440b489c50055 0x1ce0d0876a80cb 0x1cc02e83451ae1) (w 0x1943a4816902ea 0x12401087810e12 0x18c015801102d2 0x1760b489c48093)) (q (w 0x1963b581810e8d 0x7c039c5b50509 0x5d40bb806509a6 0x44004805d0e92) (w 0x1d2024c0490056 0x142202ec02b1762 0x94a032c4ff0152 0x19402a407783ea))) (q (q (w 0x7640b484db0dda 0x18c01580750022 0x35a032c0210092 0xac27c89e30302) (w 0x126008804900ba 0x13fc19e82e9052d 0x2d456a841700aa 0x16c0c085b506aa)) (q (w 0x137436884db0d3a 0x5a400481d90aa2 0xac03a804913c6 0x4402e806500c6) (w 0x31400089de8023 0xddc11340018022 0x146428985908023 0x1261e588c08057)))) (q (q (q (w 0x15628481f1150d 0x21ea02dc47f08e1 0x44114405d8eaa 0x12c432a82e90276) (w 0x236a008c4f50d42 0x1a8409a40638ae6 0xc04000406589ea 0x4286819e80eb)) (q (w 0x37405d80cc8153 0x2b404f88dd191a 0x2a60548001033e 0x156c26183b11605) (w 0x21fc440856d1056 0x9fc39d80590a02 0x13f436a810f0196 0x16600084db0dda))) (q (q (w 0xec41bb806d0805 0x237c280884b1542 0x95205ac1f509fa 0x2d605a88810ada) (w 0x35e43f88b11129 0xe205ac1f5016a 0xa0c2b885730952 0x155444287af0366)) (q (w 0x2234447805d0e76 0x1d2405a87f710f6 0x1bdc357802100b2 0x1bb427e88df0f02) (w 0xd201cc1f509b6 0x2e843a4803582de 0x7d401c800500b2 0x102438040398002))))) (q (q (q (q (w 0x9c27e86d50a02 0x212c1f880f4816b 0x1e9c447805d05b6 0x1fdc3e08869106e) (w 0x184c3c086af016a 0x35c44640b58962 0xd601a8ba081eb 0x1643a480f5016a)) (q (w 0x401c81f50042 0x1e413282f28073 0x26340d680db019a 0x1e63ac800080b3) (w 0x10d40498031040d 0x87402f804702a6 0x2ea46b681ad04ca 0x1b74280853d131a))) (q (q (w 0x237c25886130f02 0x2d4013807509fa 0xd601a80008063 0xa0c4eb848f00c5) (w 0x101420387af0366 0x223c02e873b110a 0xc43fb883710f6 0x237c3c087090d5e)) (q (w 0xc626d86ed09fa 0x1e43a480351132 0x2a401c8021002a 0x17e45887ac8073) (w 0x2031c2950001 0x84400040938666 0x2b60568000819b 0x2087c10f0001)))) (q (q (q (w 0xc5c00041118222 0x42e08580008247 0x209ac3370001 0xc74000413b8632) (w 0x5d618f80008293 0x20f3c31b0001 0x34400041e98642 0x7b619a800081a3)) (q (w 0x20f7c3150001 0x271c00041f7963a 0x7f6512800083f3 0x2086c10d0001) (w 0x34c00041138226 0x7fe622800081a7 0x2100c99d0001 0x110c0004203856e))) (q (q (w 0x4c60988000840b 0x2103c5890001 0x3b400042098d92 0x51e0a3800081db) (w 0x2105c5690001 0x52c000420f9966 0x84645a80008297 0x20b8c1710001)) (q (w 0x2404000417982f2 0x85638b80008427 0x20bfc17f0001 0x2094000409f813e) (w 0x8664498000842f 0x210dc8cf0001 0x1d4322421d91ba 0x67e0cf8000843f)))))) (q (q (q (q (q (w 0x20d8c1b10001 0x61c00040cb8196 0x6f60de8000830f 0x2110cb830001) (w 0x66c00042239136 0x89e4ac80008337 0x2114c075068d 0x1d40844001822a)) (q (w 0xbe03a802e8213 0x6aa011c0750045 0x29ac2ca407581fa 0x25605b8095012e) (w 0x1d611080d300e9 0x86c0a381030329 0x65204bc10f026a 0x34410d81ab01ba))) (q (q (w 0x3f60ac87fa81a7 0x1eac3d68a910ed9 0x10b411280fd0ce2 0x25c06980f30246) (w 0x221c2298894822b 0x1abc3098114828f 0x2a428587810962 0x48c47541158072)) (q (w 0x3e40cb4159885a 0xcac0c8809a81f3 0x12c425280bd0452 0x1eb401487a48137) (w 0x26c3cf87990f56 0x2dac014c1f5094a 0x4542858159044a 0x115a04dc0a90072)))) (q (q (q (w 0x1b403a41158866 0x56604d801480eb 0xe4054850b0229 0x121c05e80e48323) (w 0x3960de8149040a 0x3cc0cac6711751 0x12c45b5861301ca 0x26c0ac8191044a)) (q (w 0x39601a87488137 0x25e04d8039012e 0x117c243820b0f15 0x105c0d580cf01ba) (w 0x56606883cf0436 0x7640ac810f0e91 0xd608d803482b3 0x2a401a836902b1))) (q (q (w 0xe601c809b012e 0x1e0c3b7877f0201 0xd42758c590f16 0x26c0ee803900f2) (w 0x1f6441d4039818a 0x253c24387ab10fe 0x6da04bc225019e 0xfa2036c06d0d9e)) (q (w 0x217c43a8495091e 0x1d245a984710f8e 0xc8c10281351842 0x74a04dc7810e12) (w 0x9fc0368265013a 0x8407a809b03ce 0x14340cf81f50072 0x22042b689328137))))) (q (q (q (q (w 0x22c43fe40cf90aa 0x4d41ae41598fe6 0xb8c1bb840101e2 0x1d2424381cd0692) (w 0x764002803501ea 0x13d4350809b02d2 0x14340cf81f50072 0x136c37680b88137)) (q (w 0x6240c587ce8173 0x2e413f81e681e3 0x67c05a8749026a 0x19205ac0f50a1a) (w 0x121c20f812b19f6 0x19600481d9012e 0x1a8401080f5016a 0x26c286819f09ea))) (q (q (w 0x33a04dc03903ea 0xc8c0ba405980b2 0x1cec4478a6904fe 0x8402c8859110a) (w 0x1bb40de850d033e 0x1c2427e88df09b6 0x1d2202cc7810dba 0x67c01880b58426)) (q (w 0x8403281bd0a1a 0x14340cf84f50d42 0xe404d8059037a 0x19605b884e80b3) (w 0x1d603a805901a5 0x1f3c001866903e5 0x46407c812502ba 0x40c0d580bb01a2)))) (q (q (q (w 0x1e0435780d10436 0x1abc02c807d044a 0x26e03a80390f02 0x2ee06e820b0e91) (w 0x262416f813d0049 0x960ee81d90012 0x34410d80bb0355 0x26c01a8899004a)) (q (w 0x1e0427a86f70d42 0x278a02cc07500b2 0x1d40fe81ab020e 0x23da02cc0590442) (w 0x54c0c780470a02 0x13f446f84b10c26 0x26e4d582a280eb 0x6e203ac0750449))) (q (q (w 0x11c03a8401090e 0x12c4309809b02a6 0x246a03ac4f50d42 0x216444787df078e) (w 0x8407a80750f4e 0x3cc01c80ad03ea 0x2f40e8407580b2 0x15e40bd8225090e)) (q (w 0x1fdc0008638819f 0xef4289807e81a7 0x156c2ac822519f6 0x33c2b6817b1516) (w 0x13f436a81f50af2 0x19a404e835c80ff 0x1fc43e88d90682 0x7bc06880f30072))))))))) (q (q (q (q (q (q (q (q (w 0x2b4010807500b2 0x33e06987a680ff 0x15e41de841500c9 0x1fec0a3885d02a6) (w 0x8403f87c50f56 0x13f436a81f507da 0x12c43098075019e 0xe402c80f3015a)) (q (w 0x19e4485815680cb 0x4043d34075817a 0x1d43c787a30f5a 0x12c43098487048e) (w 0x1d60ec87810dee 0x25042fb809d025d 0x1d43d581bf0b8a 0x1940ee816901e6))) (q (q (w 0x216200ac01500b2 0x63c16682ed131a 0x15e41128d6b0172 0x3d45b5807d067e) (w 0x16407980211752 0x13d435487810d5e 0xe427e86d511be 0x19605681f5002a)) (q (w 0x4d4078892f0445 0x1e0435780310e92 0x43403280211132 0xc601c80150a1a) (w 0x2ea40a980470361 0x16407984b10c26 0x247c22c4065802a 0x2274121885f107a)))) (q (q (q (w 0x237c27a86a90a7a 0x1d62bc80b709fa 0x1d43e282431129 0x63c5c48579016e) (w 0x2ea45b5807d044a 0x1e0430986af019e 0xe401880650962 0xc600a805901e6)) (q (w 0x434416883f10b1 0x92032c50d083e 0x8740df8c8d0176 0x2b4086813f0362) (w 0x1943c086f7006a 0x237c27a86a1012e 0x9600481d909fa 0x40442a8ce91065))) (q (q (w 0x20c4634856d1516 0x13d435480bd0cf2 0x76424384fd0daa 0x1e3c0f187a280cb) (w 0x38441b406580ca 0x1f0443d87a710b2 0x2264243824700ca 0x1e0437b8025000a)) (q (w 0xc40ee81d901e6 0x5602c8039002a 0x39a012c0471315 0xc605681870406) (w 0x1c3201ccd6b11e1 0x1c1a02cc5190a2e 0x1eec1ea83eb029e 0x56062801480cb))))) (q (q (q (q (w 0x16d203ac11102f1 0x2ac08886e90306 0x444112811702fa 0x44421b80150382) (w 0x5428681c100ea 0x5a40be843680ff 0x1434088807500fe 0x59203ac0150382)) (q (w 0x3fc036801306b6 0x892036c01500de 0x1be3c086af00fa 0x1d4036807f8382) (w 0x270c1aa406d802a 0x75411281dd014e 0x1d403681c102d2 0x2fc2da406d802a))) (q (q (w 0x89a03ac1110382 0x1d437480ab00d2 0x5408881c1044a 0x5a4034816280eb) (w 0x54088807500d3 0x142c091845080eb 0x3fc0e08013022e 0x1b403a80a90332)) (q (w 0x5403a807f002a 0x1a600a80690027 0x30840e089c300e5 0x1d403481d50216) (w 0x31400a801302d2 0x1e8c02f87a48027 0x217c4588856802b 0x213202fc85910aa)))) (q (q (q (w 0x1eb43cc879d0dc2 0x5643fb40698f4a 0x543d3406d8fea 0x1ff40f087f6802b) (w 0x44a03ac7fb0fea 0x6aa001c003000e 0x522003c0d101f2 0xc8c0f3407f83ea)) (q (w 0x29e06b8886812f 0x253c20f80bd1171 0x1a841128349128e 0xabc00940a989ea) (w 0x143c06a80128173 0x89205fc1710177 0x29f410684090002 0x24c436a83b10e02))) (q (q (w 0xd427a84fd1096 0x8c43a4802109fe 0x2fc0b8821b042a 0xd60f481f50172) (w 0x1f205fc0ad0175 0x278a03ec4f51262 0x2fc03182af000e 0x23f2003c0350026)) (q (w 0x33e243847106ca 0x7f2068c007042d 0x73c0d540d3800e 0x34401a806301a6) (w 0x311a003c013000e 0x216c01b8161023e 0x54c0238016806b 0x13d42bc85ed0156)))))) (q (q (q (q (q (w 0xd601a8012802f 0xe5c0f8801700d1 0x2b40fa80af02c2 0x4c00380f3006a) (w 0x83201ac0bf0172 0x35427f87011ac6 0x89400981f5021e 0x13f436a84f51262)) (q (w 0x2b400380b9006a 0x2e401a822500fa 0x1f608780e4806b 0x144ba8c830e6d) (w 0x2bc27f8701009a 0x2400981f508a2 0x20c402384fd0daa 0x2b409181d9017a))) (q (q (w 0x7d405c806901e6 0xd4003807d03ba 0x153a002c0ad017e 0x5c0e540358192) (w 0x2bc00180db001e 0x1c07980130266 0x24c6464007800a 0x1c05d400f813e)) (q (w 0x359c0018030800f 0xd7409d809d0566 0x67c6468131001e 0x5a400981cf013e) (w 0xe05d8007000a 0x73c10e809f0355 0x31400280030026 0x11fc07d807a8007)))) (q (q (q (w 0x1db4266828c800b 0x4a003c7ad0f3a 0x1a02001c003038e 0x94c33681271086) (w 0x13f449e89bf009e 0x740308084801f 0x264c07d89fa8027 0xec402280130472)) (q (w 0x17b43a48205152e 0x79c0d584f50d52 0xc06686a7042a 0x7b406c40138536) (w 0xc14d801303ce 0x5e3f886968027 0x1caa018c0450115 0xc6018818d1aca))) (q (q (w 0x8f4610897f0e55 0x5bc018856309ca 0x743a4850d040a 0x3340d5801304f6) (w 0x4c00781e7042a 0x3e14d800303ea 0x21e4440809703c1 0x4b402b80a706da)) (q (w 0x3c03680150072 0x4c0fa80030536 0x22246388d2a801f 0x3c10b40139102) (w 0x4e00987fc801f 0x1eb444081a30e8d 0x92c16a40158ffa 0x10d40178152803b))))) (q (q (q (q (w 0x23c3e887148063 0x13f449e836d0e3a 0x6ec0184039836a 0x13f449e84f50bda) (w 0xa0c17282ce8063 0x1a4c4048426808b 0xe9c2a486cb0d9a 0x128c2df8867087a)) (q (w 0x1bdc0d782cb059a 0x16fa026c5a30f02 0x94c23682e703b6 0x116026804504a2) (w 0x212c2b9802d1141 0xb6236836d0aaa 0x262c41b87b50071 0xb5405b80bd044a))) (q (q (w 0x6d40238057059e 0xe626d85e90062 0x151421f83db0ce5 0x140c2c2882b0d7e) (w 0x4a42c882670aee 0x1e0436e85a3136e 0x136c376802b0bd2 0x21ec440887f009f)) (q (w 0xa7c01c80698f7a 0xae26d86ed0056 0x19b41ae818d0065 0x1e8c3d688f504ca) (w 0x79c0fa827f0056 0x3c04982210402 0x154400184fd127a 0xe60fa82208057)))) (q (q (q (w 0x15d42bb838f0cad 0x1bd4047843d0d2e 0x326429e89b71946 0x1ee3f787b10ff6) (w 0x79c0fa827f0ffa 0x1b7414f80930442 0x24f43c087090dee 0x1fdc26d86ed09fa)) (q (w 0xc007802b0fe6 0xe445880208057 0x1f627e88df0026 0x1cec0d9828b0059) (w 0x2234447805d1106 0xa7c03e87c110d2 0x136c37684fd11be 0x12f4499805e805b))) (q (q (w 0x13f436a855b0762 0x21e457884c30ada 0x1e04384887b1102 0xb6016887f0072) (w 0x1b201cc39f0085 0xac016809300fe 0x1c72015c00f0006 0x24f4127402d836a)) (q (w 0xb4034405f89fa 0x79c1ae827f04ca 0x154414f80930402 0x5a4007822103ea) (w 0xae001802b03ba 0x3c0d280d90441 0x3aa007c0030056 0xbec0c68375014a))))))) (q (q (q (q (q (q (w 0x1cf43b088ef074a 0xe74021402b9066 0x1ed437a804392d2 0x9451a82911076) (w 0x2c4112802b036a 0x19dc27e88df0ce2 0x11c2bc80ab1146 0x13d42f6815300a2)) (q (w 0xae001800f01e6 0xec4043821f00f5 0x1bc43f68ad303ea 0x1fa43fb86a711de) (w 0xac3d887f30ffa 0x19dc0a9804700a2 0x69400780f30a1a 0x1b7427a85ed053e))) (q (q (w 0x24f43c087090dee 0xc26d86ed09fa 0xe7424780168057 0x14f44b482e70dea) (w 0x6d43d589ab1446 0x1e8c3c987ad0f4e 0x237c015878f0f3e 0x13f436e86f70e12)) (q (w 0x5e14f80030f02 0xae56983b113f5 0x20cc35388ef10aa 0x25e44b440699102) (w 0x1a14148883b1176 0x9451a87b50bca 0x2dc1128069036a 0x1aa433b850d0ce2)))) (q (q (q (w 0x13f446f87810dee 0x54c02880470af2 0x3c07984f50bda 0xac3f640258006) (w 0x1ff43f486a711de 0x1aa40a98047004a 0x143427a86770bda 0x96001800f01e6)) (q (w 0x288a015c81b0421 0x19b44d687ab1396 0x7bc066802d0356 0x1bdc3d387a303ea) (w 0x943c9802b0f02 0x3c2868003002e 0x20cc5d3873c802f 0x19c411288a30cee))) (q (q (w 0x3cc00184f50bda 0x274401c8528804b 0x13f446f87c100ba 0x14fc236402b836a) (w 0x263407a85ab0a2a 0x4c01085011a56 0x19dc27e88df0056 0x15e426d86ed012a)) (q (w 0x13d42f6815300a2 0x5c01281b501e6 0x15aa009c003001e 0x1e9469587a70b06) (w 0x1e8c00b84fd11be 0xff4012c0030026 0x1b543d38a470762 0xddc3d6896d09fa))))) (q (q (q (q (w 0x6d400b87a50286 0xae00180130f46 0x1e643d381370049 0x25b427e86d50056) (w 0x5c3d281430f5a 0xc00987a3036a 0x291c12585f48027 0x136c36387f700da)) (q (w 0x1fcc53584dd0da2 0x1fa43fe80470fea 0x4c3c9867702a6 0x5c07984b10c26) (w 0xf92009c003001e 0x5e25886130ce2 0x9611280bd0869 0x128c17282c9009d))) (q (q (w 0x7e201cccb50057 0xe4447804d00ee 0x3cc588847f1132 0x2ac05b81bb02a6) (w 0x12c421a863b0c26 0xc2a8852308c2 0x85201cc013004a 0xe45d4404d84fe)) (q (w 0x79c6af88c48073 0x13a02ec83d042a 0x17413f84ab05ca 0x1ed42a8815101e6) (w 0x1e0438484f50bda 0x11fc0ad404f907a 0x1544291804f0056 0xae02b883d0f6a)))) (q (q (q (w 0xac11280bd009d 0x20ec0098523146a 0x2ea401c800300ae 0x5040aa81488057) (w 0x223444280448073 0x32e420488691106 0x148c3c086f70caa 0x2dc258863b0376)) (q (w 0x17b40a98543086a 0x66a022c00309ea 0xc8c3bc804f8312 0x20ac2e684c30242) (w 0x35ac148883b0eae 0x2c40798045107a 0x13d42f6843502a6 0x66a022c7810e12))) (q (q (w 0x3cc09087790316 0xc8c2618003137e 0x2dc2f283a280bb 0x28d4028805d0af2) (w 0xa442e687b5105e 0x35ac41587810e12 0x11402b883d1076 0x2ea4001802b0026)) (q (w 0x116087819a8057 0x11fc2ca804d007d 0x23fc459841709fe 0x2ac11280f314a2) (w 0x17b421a854302a6 0xfe26d86ed09ea 0x225413f899f07c9 0x1e3435f8503042a)))))) (q (q (q (q (q (w 0x276c42f80fb098e 0x11c00b80f3029e 0x1f1c2918551007e 0x136c37684f50bda) (w 0xcac296885e809b 0x23fc11280bd112a 0x148c3e3804d0a1e 0x23fc012404d87da)) (q (w 0x75a012c03f0a1e 0xbfa01fc8b308fe 0x118c038838104b2 0x38c0548947073a) (w 0xfc11284db0dda 0x148c00b814f13b6 0x94028804707da 0xfe00980030056))) (q (q (w 0xec413f801d0ab5 0x11c00183ff0296 0x137436884b10caa 0x53c01080f30ada) (w 0x9401f8047002e 0x76009802b009a 0x53c00e891b03ad 0xfc28788ff002e)) (q (w 0x4c0158025008e 0x217c0d4815e802f 0x1f7c517879c803b 0x961c888b308fe) (w 0x1eaa01fc6a70055 0x1e6c01f879d033a 0x4c3d6802b004a 0x1143b64025802e)))) (q (q (q (w 0x81401989d70682 0x26ac0ef84c30057 0x26c3d687810e12 0x943d287a70dc2) (w 0x2dac00bc0170f5a 0x1204051845a804b 0x107c1d0840f0f76 0x1a9c3f684c90fbe)) (q (w 0x1aa41f687ef0f26 0x94459822509ea 0x154400b87fd01ee 0xbac261804e8067) (w 0xc8c1958923021e 0x1e4c03a87fb01fa 0x22cc11284f51262 0x103c032403f81ee))) (q (q (w 0x1af4264841f0a5a 0x1e4c291803f0fda 0x17b41f687ef0f62 0x8943fb84f50d52) (w 0x1fd43fe80f71166 0x4c01287f70066 0x2302009c0c5002e 0x13640d68b0b0ac2)) (q (w 0x4d413f819b05aa 0x5a408780cb00f2 0x2f411d81dd0012 0x764258865503ba) (w 0x2b9c3a440178026 0x822012c1d914e6 0x12ac4fb826505c6 0x8540fa827f00be))))) (q (q (q (q (w 0x15c46180f3016a 0x1bb427a85ed017a 0x5cc08d81d909b6 0x20b451582188067) (w 0x4d40ec80330522 0x77405e801d004a 0x76427a86a90d42 0x4c00b80258012)) (q (w 0x43c21b40178006 0x4c00b80090476 0x5e0018013004a 0x15c012c0991065) (w 0x7640ee80bd1062 0x3c07980030026 0x4a00bc0c5002e 0x2402440338476))) (q (q (w 0x260201fc10f0026 0xfc2878b0b001a 0x43c09a819b09b2 0x31400981690066) (w 0x43c11d4033802e 0x4c0628033001e 0x1d2407d87ba8067 0xfe0ec8a731842)) (q (w 0x6b41ae80350a6d 0xdac25582d505c6 0x5a410a819b04fe 0x195409a80c503ba) (w 0xcec41840358962 0x77405e803501e6 0x2a41bb81d9018a 0x2401f80c5002e)))) (q (q (q (w 0x217200bc0130066 0x1ee442a88590202 0x13d4350801d1222 0x2426d86ed0b0e) (w 0x3140ee80bd1062 0x31400780f303b2 0x3e0098033002e 0x3134267881f0055)) (q (w 0x1dc42a382e50986 0x1bdc38480c30946 0x7743cf878f0f02 0x121c4d587ad018a) (w 0x3c3d381d90f56 0x16d41b8400f8026 0x26cc4f14013844a 0x6141874017801e))) (q (q (w 0xae007801d93c6 0x444015801f0025 0x5e062800f002e 0x3a00fc00f0d3e) (w 0x2112015c01706b2 0x217c3ad885d05d2 0x1a8c45788ab0fda 0x16d41f386af0d66)) (q (w 0x68461080c5044a 0xac07981110216 0x5e0078017003e 0x1cda009c0c50025) (w 0x7643dd877d02ee 0x308407980130302 0xac00481110216 0x1aaa007c00f002e)))))))) (q (q (q (q (q (w 0x8c2584013821e 0x4e2618012802f 0xf1a00fc4331439 0x1d343b58761005e) (w 0x1f32015ca170162 0x4440b5402f921a 0x13cc01188328067 0xd6001800f0962)) (q (w 0xfe00784090001 0xc01f82df09e5 0x17b4084403f818a 0x10d42bc87d30bfe) (w 0x1e0427a84990182 0x20ec3e1883d0162 0xfc41787b50eae 0xfe5d480c516d6))) (q (q (w 0x11600785091575 0xfc03580b103ad 0x1d6c17e8c5a808f 0x11c3b588ed03ae) (w 0x1ac06287810d5e 0x1db2023c00f007e 0x22dc238879b0026 0x1eac3d6887d0022)) (q (w 0xfc03580470e96 0xb7c3744011801e 0x1dcc0fd810f044a 0x1d4435e88b70fda) (w 0x3c03580110ffa 0x7a008c03f018a 0xfa009c00f0796 0x1f7c42a401f8d4e)))) (q (q (q (w 0x8a023c88100d6 0x4c25880470056 0x4401f800f0006 0x11a015c551018a) (w 0x3c00184b10046 0x31416f8011007e 0xea00fc02b003e 0x45411282df0b6a)) (q (w 0x4400f850b001e 0x10c000401f818a 0x1da41e387df020a 0x2c450b874d0ed6) (w 0x11c0da802318b6 0x136c25886c7003e 0xfc1f6800f0006 0xa00fc0c50022))) (q (q (w 0x200bc00f002e 0x17a4363879b0272 0x1eac26d802f05d2 0xc00f874b0f46) (w 0x2ca008c011001e 0x1dcc3f681ff03f6 0x11c43e987df0986 0x1ff426d869d0932)) (q (w 0x443c987510ff6 0x59a008c0c5001e 0x3c1c5401f8156 0x7434f80108057) (w 0x7c374401d8022 0x444112820f0096 0x308408883590022 0x83c00e85b508e2))))) (q (q (w 0x9ec04440118022 0xf240e2842a803b 0x18c45381ab0e86 0x3c28480cb021e) (w 0x1a941b782c2803f 0x240078509003e 0x2344c4401f8022 0x3140ee8003003e)) (q (w 0x446a38d671322 0x9ec0298208803f 0x5fc13f80630356 0x3c001801f0077) (w 0x31400482df03ba 0x351c6b38991026a 0x1f8022 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429339760),(1,46),(2,64983157415072377203843101),(3,856725237389638850569404923930),(4,1761313),(7,115),(8,1245216),(9,129207314866383),(10,69519949954331922106556463),(11,463901000336662550),(12,995415378846400626),(14,761196307687784584),(15,13825720472),(16,1917034),(17,1072090532207275337998464704534),(18,1035941169227816993),(19,126457662546022),(20,38884584373197632362838682817102536736),(21,15772475607),(22,463901001410535466),(23,4464575984431777832985),(24,32040334496790677473714190),(25,14698143777),(26,8486430045668349566998),(27,120410952818802),(28,579422436242333207234568396847),(29,4746549364698865356339840006086678),(32,981871589849800737),(34,15772475599),(42,129208119533682),(44,8389435484),(45,14563377184),(49,12148170866),(51,36574212297353739012333590),(55,119861130412064),(57,963883580425175132),(60,14698234013),(65,13892837521),(72,767568768002666126775368998959),(73,1548469),(97,2535600816101957642308332955123745),(98,183),(101,14698299549),(102,15772000427),(103,981863891724853280),(108,128654404575279),(111,6641602578040927518753),(116,86871083286561),(118,101166680899729),(128,309521583996816497656566399009),(135,14698127515),(138,124259512541298),(154,1548445),(157,12617924778),(165,128654807089199),(166,64987363272715135667658778),(182,927827291051507744),(191,1053945678844493871),(192,10671562897),(201,128654740119599),(202,86445796872620927898353690),(208,13892837529),(211,1058472920589451378),(212,14362312793),(213,12081004712),(225,1179772),(228,14430052505),(236,704545),(238,12214255649),(239,563013732679901276),(242,1035914779405066270),(243,12617924762),(245,2920976504509837357546060751577104),(246,1548461),(251,15772000410),(254,11611226266),(258,12684869662),(259,101166882201753),(262,1585380324706803744),(263,1302685),(269,12147966066),(270,12148097138),(274,1753174),(280,124256894992498),(282,7526992243785515253896),(291,25233760344),(301,11437814539463432749087),(360,1396146674501828630),(367,963870386419859479),(441,14228750536),(442,119311441690777),(469,15503999127),(487,1053962723422486682),(496,1288108110589935638),(535,968391028141899890),(537,120410953375858),(552,1017933376915914866),(554,1558296054712647706),(568,6174736416),(571,8523328116583991533599),(589,8486322015906839584791),(597,30790016974870),(600,432),(621,420),(622,416),(629,86871888494625),(634,428),(644,129208120270962),(645,15705358563),(677,15638249672),(687,63140865398124028221031242144504447048),(715,124808731189362),(738,86871083253793),(739,12987156412214738083872),(756,3449143),(758,3514655),(777,3547423),(783,98967926169768),(793,127008023134361),(803,14630715485),(808,15503999119),(810,3547447),(820,12416549017),(827,355810211233259546),(851,15772377295),(852,3514715),(856,11437373169657520111647),(872,3416427),(875,11437373169657520209951),(905,1058470720894754958),(932,1277980),(960,413),(976,353),(1013,15503843473),(1052,463919145969901590),(1069,120411020517490),(1073,9664438301),(1107,8670956114024571551858),(1111,3449209),(1113,14497276111),(1121,10551893420373029634070),(1124,86871083188257),(1130,15436218470),(1132,10604380190),(1165,14362214489),(1169,1585333595462623264),(1176,3514721),(1184,86871620124705),(1191,117659958714422),(1192,3416445),(1193,11437445227251558137903),(1220,1035914785915191329),(1224,95118293139601),(1238,103365435662481),(1264,113260301787166),(1265,1687696),(1284,14020088508102268911676),(1301,119860592615502),(1320,1040449725517127830),(1324,127558852591655),(1326,120410416455822),(1349,199018853261347),(1352,12987070844371237863453),(1379,1058466873409683661),(1443,53199119357155448965939336),(1461,13825916982),(1488,86871888756769),(1491,14430101649),(1492,13825720350),(1505,113813010702478),(1552,14631010397),(1580,86871888592929),(1609,85772108693537),(1672,8154384206473894936712),(1699,86871888822305),(1712,10469900381),(1715,86871620321313),(1728,6383294111765278867592),(1732,119856432029789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1dac3b280910185 0xbc2f4875d0e9a 0xc022898909b6 0x250406281dd03b2) (w 0x264401d801f0022 0xc6b38d47026a 0x2416f81dd001e 0x1ca00fc0c50022)) (q (w 0x42017c0091842 0xba019c01f0066 0x83c0088c930106 0x216a008c033003e) (w 0x2f401a401f801e 0x5a019c225005f 0x5344164017817a 0x30c2dc81de806b))) (q (q (w 0xd5c044403b83b2 0x154008818d01de 0x19444f1803f801e 0x142401581a70756) (w 0x10cc3194043801e 0x202023c011001e 0x7f42cb822f0ca2 0xc007814b079e)) (q (w 0x9e4008801b031a 0x6ac328801c8093 0x52c1e780490b2e 0x63400780030436) (w 0x65200ec0110036 0x3cc5b584b10c26 0x3140238225003a 0x1b5c4f040498086)))) (q (q (q (w 0x15640fa813b04fe 0x13ac2b681dd09fe 0x137436884db0bd2 0x74087804918b2) (w 0x11c06282250042 0x3b417181ed0086 0x222025c011031a 0x63413c804b0ca2)) (q (w 0xf82025c0110036 0x9ec1028089017a 0x36410e80df135a 0x77427a85ed0096) (w 0x74079810f0092 0x63402382250036 0x10c00780c50022 0x2b1a00ec9e30006))) (q (q (w 0xdc00d83751a22 0x6340078433003e 0xeb42a5401f8022 0x3400581f301de) (w 0x6ac13d80890022 0x440c6801b0cd2 0x3c0fb821b0017 0x2ea40178b6a801b)) (q (w 0x31400f8225003a 0xde4a9849a805f 0x9fc25884ab0caa 0x3b406682e30276) (w 0x440c6800303da 0x1e8a021c0c503ba 0x7d4132802d02de 0x2c049821d06ba))))) (q (q (q (q (w 0x43c02187490cd2 0x634001800f001a 0x7c112801d0022 0x36062802f03ba) (w 0x654079802903f9 0x8945b584f50bda 0x3c00e850b022a 0x86c00580c5001a)) (q (w 0x2dac2f6819501e6 0x142c08a822509ea 0x314006800f003a 0x9fc01b82d0803f) (w 0x694076823105c6 0x440c6800f0006 0x36410e4029818a 0x12c432a80290016))) (q (q (w 0x894001801f03ba 0x3c00e850b022a 0x364f180c5001a 0x69c1d58651007d) (w 0x7600785090056 0x20b200fc031004d 0x16610816d000a 0x1402b801f0005)) (q (w 0x7e00680030e92 0x9e4066857b047d 0xf40a280a10016 0x31c0e4842f06e6) (w 0x400c801f026a 0x440c68551001e 0x3400e8b6b1752 0x2ea45b58033018a)))) (q (q (q (w 0x1eaa00fc0c5003a 0x20e2013c7a30202 0x2f4204887b1236 0x3140ee81d90012) (w 0x7c0ee802503ca 0x764f180c5003a 0x400684090009 0x1e841064005801e)) (q (w 0x30843a48005044a 0xa002c00d1752 0x4d4008818d0072 0x3cc33b8034803f) (w 0x3c0018019003e 0x3400e8ba900de 0x5bc0034005800a 0x13ac5048749023a))) (q (q (w 0x1aa40108c2118b2 0x1426e895109ea 0x3b2003c00d003a 0x79c0d5827f04b6) (w 0x26b40c6800f0436 0x19c22a40198022 0x76451584870076 0x20bc41e84f50d52)) (q (w 0x20dc41d882d0f6a 0x2f400c80f31186 0x7740ec8021001e 0x12c432a84f50bda) (w 0x7400180c5000a 0x2ea40038135001a 0x604008400593c6 0x2942002c9e3000a)))))) (q (q (q (q (q (w 0x4c08a850b018e 0x1e008800f0866 0x12006c7eb0009 0x1e7c01340138d4e) (w 0x2d1a00cc16f0f1e 0x36430f801b00c2 0x32c03c89ad00c6 0x6340078003026a)) (q (w 0x297411a401d8022 0x4c00e801b00c2 0x4e008818d000a 0x103c2b680590abd) (w 0x246c0d48487090a 0x2544112802108e2 0x3c002804509ba 0x7e5d38004803b))) (q (q (w 0x253c3d5801710fd 0x8940068471090e 0x4c61080c5003e 0x15845e180e6802f) (w 0x874050845102fe 0x3604005866900c6 0x5c09a801b00c2 0x3c001800d003e)) (q (w 0x4c008818d000a 0x31400c81dc8017 0x13ac3a487eb18b2 0x5fa006c00b000a) (w 0x18c10e84510e26 0x6c0308d810356 0x240068135135a 0xc0c680130016)))) (q (q (q (w 0x260028011001e 0x1e0c3b980bd0045 0x31400780030eda 0x358426980148017) (w 0x72006c0c50006 0x1c3a4800910c6 0x2a442e34013800a 0x24c400581c3001a)) (q (w 0x89400984f50962 0x2e0048005000e 0x3084006c05b1165 0x171a009c0050016) (w 0x89427a80cf1262 0x2c6108013002b 0x248c2e3400b8012 0x8bc49881410986))) (q (q (w 0x2400180d909ea 0x43c03c8189026a 0x440028007044a 0xf2c45340078016) (w 0x32c08780070027 0x1e0058005001e 0x60078d890001 0x191c00080cf0449)) (q (w 0x400680048003 0x1c0048001002a 0x195436b88d88003 0x64c10384b105c6) (w 0x7740ec80110006 0x32c13f8079018a 0x4c00480011742 0x1400780cb021e))))) (q (q (w 0xe00480011742 0x2364358847714b1 0x30c29d80410076 0x121c2b682471516) (w 0x3a40ee81d91192 0x1b4425886550b8a 0x843c086f709ba 0x3140048005008a)) (q (w 0x2352001c0030002 0x121c0b9824703d6 0x22bc0ec88c911b2 0x3a42e2800309b6) (w 0x314004800103ba 0x880050342 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h40 h48 h55 h59 h61 h67 h95 h96 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4053,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1038,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3437⟩,⟨⟨Z400,(R Z4157 u126 126),Z400,Z400⟩,Z1236,(R u48 Z2224 48),Z3642⟩,⟨Z631,Z1447,Z2499,Z3863⟩,⟨Z808,(R Z1769 u3 3),Z2872,Z3954⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4093,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u18 Z1083 18),Z2077,Z3498⟩,⟨Z497,(R u18 Z1290 18),(R (R Z2270 u112 112) u124 124),Z3722⟩,⟨Z681,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1810 34) 40),Z2965,Z3974⟩⟩,⟨⟨⟨Z293,Z4116,Z293,Z293⟩,Z1129,(R u34 Z2125 34),Z3551⟩,⟨Z544,Z1337,(R (R Z2328 u111 111) u125 125),Z3774⟩,⟨Z721,(R u63 Z1566 63),Z2655,(R Z3914 u120 120)⟩,⟨(R u67 Z951 67),Z1875,(R (R Z3094 u59 59) u64 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4141,(R u67 Z333 67),(R u67 Z333 67)⟩,(R (R Z1180 u95 95) u119 119),Z2170,Z3591⟩,⟨Z606,(R (R Z1393 u95 95) u123 123),(R u63 (R u48 Z2385 48) 63),Z3828⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2745,Z3934⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z3324,(R Z4032 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4058,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1046,(R u48 (R u40 Z2019 40) 48),Z3460⟩,⟨⟨(R Z404 u104 104),(R Z4161 u126 126),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1248,(R u48 Z2230 48),Z3663⟩,⟨Z643,(R Z1469 u61 61),Z2525,Z3873⟩,⟨(R u96 Z815 96),(R u67 Z1779 67),Z2920,Z3958⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4101 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1100,Z2088,Z3510⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1303 18),Z2294,Z3739⟩,⟨Z702,Z1510,(R (R Z2616 u55 55) u59 59),Z3898⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2971,Z3978⟩⟩,⟨⟨⟨Z302,(R Z4120 u120 120),Z302,Z302⟩,Z1137,(R u34 Z2135 34),Z3566⟩,⟨Z548,Z1344,(R u48 Z2332 48),Z3789⟩,⟨Z725,(R u63 Z1572 63),Z2670,Z3918⟩,⟨Z961,Z1886,Z3196,Z4017⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z4145 u120 120),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1189,(R Z2193 u59 59),Z3596⟩,⟨Z613,Z1404,(R u63 Z2394 63),Z3833⟩,⟨Z777,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),(R Z3938 u124 124)⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),Z3333,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4062,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1058,(R u48 (R u40 Z2028 40) 48),Z3465⟩,⟨⟨(R u1 Z414 1),(R Z4165 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1262,(R u48 Z2236 48),Z3686⟩,⟨Z660,Z1478,Z2541,Z3877⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,(R (R Z2934 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4107,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),Z2096,Z3525⟩,⟨Z518,(R u82 Z1319 82),(R Z2302 u61 61),Z3759⟩,⟨Z706,(R Z1526 u32 32),Z2636,Z3904⟩,⟨Z924,Z1852,Z2989,Z3983⟩⟩,⟨⟨⟨Z314,Z4125,Z314,Z314⟩,(R Z1154 u55 55),(R u98 Z2151 98),Z3577⟩,⟨(R u67 Z558 67),(R Z1364 u59 59),(R u48 Z2343 48),Z3803⟩,⟨Z747,(R u96 Z1646 96),Z2700,Z3923⟩,⟨Z970,(R (R Z1903 u69 69) u97 97),(R (R Z3201 u61 61) u64 64),Z4023⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4149 u124 124),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1210 96),Z2205,Z3613⟩,⟨Z617,(R Z1420 u32 32),(R u63 Z2401 63),Z3841⟩,⟨(R u48 Z784 48),(R u98 Z1740 98),Z2761,Z3943⟩,⟨(R u82 Z1012 82),(R u40 Z1962 40),Z3341,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4081,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R (R Z1074 u69 69) u81 81),Z2065,Z3491⟩,⟨(R u1 Z423 1),(R (R Z1282 u73 73) u81 81),(R u48 Z2242 48),Z3706⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨(R u18 Z891 18),Z1799,(R (R Z2959 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4111,(R Z273 u2 2),(R Z273 u2 2)⟩,(R u82 Z1119 82),(R (R Z2115 u73 73) u97 97),Z3540⟩,⟨Z525,(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨Z716,Z1534,(R (R Z2646 u119 119) u123 123),Z3910⟩,⟨(R Z941 u3 3),Z1866,Z3086,Z3997⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z4129 u120 120),(R Z322 u3 3),(R Z322 u3 3)⟩,Z1161,(R u98 Z2158 98),Z3585⟩,⟨Z588,Z1370,Z2364,Z3816⟩,⟨Z751,(R u128 (R u96 Z1651 96) 128),(R (R Z2722 u55 55) u61 61),Z3929⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),Z3318,Z4028⟩⟩,⟨⟨⟨Z380,Z4153,Z380,Z380⟩,(R u96 Z1222 96),(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨Z621,Z1428,(R u48 (R u40 Z2450 40) 48),Z3859⟩,⟨(R u48 Z795 48),Z1751,Z2776,Z3949⟩,⟨Z1026,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3384,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4054,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1039,(R (R Z2010 u111 111) u119 119),Z3439⟩,⟨⟨(R Z401 u104 104),(R Z4158 u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1239,Z2226,Z3644⟩,⟨Z632,Z1453,Z2511,Z3864⟩,⟨(R u96 Z809 96),(R Z1770 u3 3),(R u40 Z2878 40),Z3955⟩⟩,⟨⟨⟨Z184,(R Z4095 u120 120),Z184,Z184⟩,(R u18 Z1087 18),Z2080,Z3500⟩,⟨Z498,(R u18 Z1293 18),(R (R Z2275 u112 112) u124 124),Z3733⟩,⟨Z694,Z1500,Z2594,Z3895⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1811 34) 40),Z2966,Z3975⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4117,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1130,(R u34 Z2128 34),Z3553⟩,⟨Z545,Z1341,Z2329,Z3784⟩,⟨Z722,(R u63 Z1568 63),Z2656,Z3915⟩,⟨Z952,Z1877,(R (R Z3096 u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨Z334,Z4142,Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),Z2172,Z3593⟩,⟨Z607,Z1394,(R u63 (R u48 Z2388 48) 63),Z3829⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3935⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3325,(R Z4033 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4059,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1048,(R u48 (R u40 Z2020 40) 48),Z3462⟩,⟨⟨(R Z405 u104 104),(R Z4162 u120 120),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1251,Z2231,Z3665⟩,⟨Z647,(R Z1470 u61 61),(R (R Z2537 u81 81) u97 97),Z3874⟩,⟨(R u96 Z817 96),Z1780,Z2922,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4103,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),Z2089,Z3517⟩,⟨Z512,(R u18 Z1306 18),(R Z2297 u61 61),Z3745⟩,⟨Z703,Z1519,(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1828 98),Z2972,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z308,Z4121,Z308,Z308⟩,Z1141,(R u34 Z2137 34),Z3572⟩,⟨(R u67 Z555 67),Z1349,(R u48 Z2333 48),Z3793⟩,⟨Z726,(R u63 Z1573 63),(R (R Z2694 u120 120) u124 124),Z3919⟩,⟨(R u67 Z962 67),Z1892,(R (R Z3198 u61 61) u64 64),Z4018⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z4146 u120 120),(R u67 Z344 67),(R u67 Z344 67)⟩,Z1192,(R Z2195 u59 59),Z3598⟩,⟨Z614,Z1410,(R u63 Z2396 63),Z3835⟩,⟨Z778,(R u98 Z1736 98),Z2753,(R Z3939 u126 126)⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z3335,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z4063 u124 124),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1064,(R u48 (R u40 Z2029 40) 48),Z3467⟩,⟨⟨(R u1 Z417 1),(R Z4166 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,Z2239,Z3697⟩,⟨(R (R Z665 u69 69) u73 73),Z1479,(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1790 67),(R (R Z2935 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4108,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1113 82),Z2102,Z3531⟩,⟨Z519,(R u82 Z1322 82),Z2307,Z3760⟩,⟨Z711,(R u96 Z1527 96),(R (R Z2641 u119 119) u123 123),Z3906⟩,⟨Z926,Z1854,Z2990,Z3985⟩⟩,⟨⟨⟨Z315,Z4126,Z315,Z315⟩,(R Z1155 u55 55),(R u98 Z2152 98),Z3578⟩,⟨Z565,(R Z1366 u59 59),(R u48 Z2345 48),Z3805⟩,⟨Z748,(R u128 (R u96 Z1647 96) 128),Z2706,Z3924⟩,⟨(R u18 Z971 18),Z1905,(R u63 Z3246 63),Z4024⟩⟩,⟨⟨⟨Z353,(R Z4150 u124 124),Z353,Z353⟩,(R u96 Z1213 96),Z2211,Z3620⟩,⟨Z618,(R u96 Z1421 96),(R u63 Z2402 63),Z3848⟩,⟨(R u48 Z786 48),(R u98 Z1742 98),Z2762,Z3944⟩,⟨Z1021,(R u40 Z1965 40),Z3352,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4083,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1076,Z2070,Z3493⟩,⟨(R u1 Z424 1),(R (R Z1285 u73 73) u81 81),Z2243,Z3716⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨(R u18 Z894 18),(R u40 (R u34 Z1800 34) 40),(R (R Z2960 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨Z287,(R Z4112 u124 124),Z287,Z287⟩,(R u82 Z1120 82),Z2117,Z3543⟩,⟨Z528,(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3764⟩,⟨Z718,(R u96 Z1538 96),Z2647,Z3911⟩,⟨Z948,Z1867,Z3091,Z4002⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4130,(R Z323 u3 3),(R Z323 u3 3)⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3586⟩,⟨Z590,(R (R Z1389 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3823⟩,⟨Z752,(R u128 (R u96 Z1652 96) 128),(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨(R u18 Z983 18),(R u40 (R u34 Z1916 34) 40),Z3319,Z4029⟩⟩,⟨⟨⟨Z382,(R Z4154 u120 120),Z382,Z382⟩,(R u96 Z1225 96),(R (R Z2221 u111 111) u123 123),Z3637⟩,⟨Z622,(R u96 Z1432 96),(R u48 (R u40 Z2453 40) 48),Z3860⟩,⟨Z804,Z1754,Z2789,Z3950⟩,⟨Z1027,(R (R Z2006 u104 104) u111 111),Z3385,(R Z4048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4055,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1043,(R u48 (R u40 Z2013 40) 48),Z3445⟩,⟨⟨(R Z402 u104 104),Z4159,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1242,(R u48 Z2228 48),Z3651⟩,⟨Z633,Z1455,Z2512,Z3866⟩,⟨(R u96 Z811 96),Z1777,(R (R Z2881 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,(R u18 Z1089 18),Z2083,Z3505⟩,⟨Z501,(R u18 Z1297 18),Z2276,Z3735⟩,⟨Z695,Z1507,Z2598,Z3896⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1812 34) 40),Z2968,Z3976⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4118,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1131,(R u34 Z2131 34),Z3559⟩,⟨(R u67 Z546 67),Z1342,(R u48 Z2330 48),Z3786⟩,⟨Z723,(R u63 Z1569 63),Z2664,(R Z3916 u124 124)⟩,⟨(R u67 Z953 67),Z1880,Z3194,(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z335,Z4143,Z335,Z335⟩,Z1182,Z2174,Z3594⟩,⟨Z611,Z1398,(R u63 (R u48 Z2390 48) 63),Z3830⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3936 u120 120)⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z3327,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4060,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1051,(R u40 Z2021 40),Z3463⟩,⟨⟨(R u1 Z408 1),(R (R Z4163 u120 120) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1256,Z2233,Z3670⟩,⟨Z648,(R Z1471 u61 61),(R (R Z2538 u81 81) u97 97),Z3875⟩,⟨(R u96 Z820 96),(R u67 Z1781 67),Z2932,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4104,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),Z2091,Z3521⟩,⟨Z513,Z1311,(R Z2299 u61 61),Z3756⟩,⟨Z704,Z1520,(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨Z917,(R u98 Z1839 98),Z2977,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z309,(R Z4122 u124 124),Z309,Z309⟩,(R Z1151 u55 55),(R u98 Z2145 98),Z3574⟩,⟨(R u67 Z556 67),Z1355,Z2339,Z3799⟩,⟨Z729,(R u96 Z1644 96),(R Z2697 u124 124),Z3920⟩,⟨(R u67 Z963 67),(R (R Z1900 u69 69) u97 97),(R (R Z3199 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4147,(R u67 Z345 67),(R u67 Z345 67)⟩,(R Z1203 u32 32),(R Z2196 u59 59),Z3601⟩,⟨Z615,Z1414,(R u63 Z2398 63),Z3837⟩,⟨Z779,(R u98 Z1737 98),Z2755,Z3940⟩,⟨(R u82 Z1009 82),Z1958,Z3337,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4064 u126 126),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1070 u69 69) u81 81),(R u48 (R u40 Z2031 40) 48),Z3488⟩,⟨⟨(R u1 Z420 1),(R (R Z4167 u124 124) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1268,(R u48 Z2240 48),Z3703⟩,⟨(R (R Z666 u69 69) u73 73),Z1481,(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1791 67),(R (R Z2938 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨Z218,Z4109,Z218,Z218⟩,(R u82 Z1114 82),(R (R Z2112 u73 73) u97 97),Z3538⟩,⟨Z522,(R u82 Z1323 82),Z2309,Z3761⟩,⟨Z714,(R u96 Z1528 96),(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨Z935,Z1855,Z3001,Z3993⟩⟩,⟨⟨⟨Z316,Z4127,Z316,Z316⟩,Z1156,(R u98 Z2154 98),Z3579⟩,⟨Z571,(R Z1367 u59 59),Z2354,Z3806⟩,⟨Z749,(R u128 (R u96 Z1648 96) 128),Z2710,Z3926⟩,⟨(R u18 Z972 18),(R u40 (R u34 Z1906 34) 40),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4026⟩⟩,⟨⟨⟨(R u40 Z362 40),(R Z4151 u126 126),(R u40 Z362 40),(R u40 Z362 40)⟩,Z1214,(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨Z619,(R u96 Z1425 96),(R u48 (R u40 Z2446 40) 48),Z3854⟩,⟨(R u48 Z790 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2767,Z3945⟩,⟨Z1023,Z1971,Z3368,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4088,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u18 Z1077 18),Z2074,Z3495⟩,⟨Z459,(R (R Z1286 u73 73) u81 81),Z2253,Z3719⟩,⟨Z674,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z288,(R Z4113 u126 126),Z288,Z288⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3545⟩,⟨Z531,(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3765⟩,⟨Z719,(R u96 Z1540 96),Z2652,Z3912⟩,⟨(R u67 Z949 67),Z1872,(R (R Z3092 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z4131 u124 124),(R u67 Z331 67),(R u67 Z331 67)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3587⟩,⟨Z600,(R (R Z1390 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3826⟩,⟨Z755,(R u96 (R Z1653 u95 95) 96),(R (R Z2726 u55 55) u61 61),Z3932⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1917 34) 40),Z3321,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z385,Z4155,Z385,Z385⟩,(R Z1231 u120 120),(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z628,(R u96 Z1437 96),(R (R u48 Z2458 48) u64 64),Z3861⟩,⟨Z805,Z1763,(R (R Z2805 u120 120) u126 126),Z3951⟩,⟨Z1032,(R (R Z2007 u104 104) u119 119),Z3412,(R Z4049 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4057,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1044,(R u48 (R u40 Z2016 40) 48),Z3456⟩,⟨⟨(R Z403 u104 104),(R Z4160 u124 124),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1247,(R u48 Z2229 48),Z3661⟩,⟨Z634,Z1464,Z2513,Z3868⟩,⟨Z814,Z1778,Z2912,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4099 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1094 18),Z2086,Z3506⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1299 18),Z2283,Z3737⟩,⟨Z701,Z1509,(R (R Z2615 u55 55) u59 59),Z3897⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2969,(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,Z1134,(R u34 Z2134 34),Z3560⟩,⟨(R u67 Z547 67),Z1343,(R u48 Z2331 48),Z3787⟩,⟨Z724,(R u63 Z1571 63),Z2665,(R Z3917 u126 126)⟩,⟨(R u67 Z960 67),Z1881,Z3195,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z336,Z4144,Z336,Z336⟩,Z1186,(R Z2191 u59 59),Z3595⟩,⟨Z612,Z1403,(R u63 (R u48 Z2392 48) 63),Z3832⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z3328,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z4061 u120 120),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1053,(R u48 (R u40 Z2025 40) 48),Z3464⟩,⟨⟨(R u1 Z411 1),(R (R Z4164 u120 120) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1260,(R u48 Z2235 48),Z3684⟩,⟨Z654,(R Z1473 u61 61),(R (R Z2539 u81 81) u97 97),Z3876⟩,⟨(R Z825 u112 112),(R u67 Z1782 67),(R (R Z2933 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4106,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1108 82),Z2093,Z3524⟩,⟨Z515,(R u82 Z1316 82),(R Z2300 u61 61),Z3758⟩,⟨Z705,(R Z1521 u32 32),Z2630,Z3902⟩,⟨Z922,(R u98 Z1841 98),Z2978,Z3981⟩⟩,⟨⟨⟨Z310,(R Z4123 u126 126),Z310,Z310⟩,(R Z1153 u55 55),(R u98 Z2148 98),Z3575⟩,⟨Z557,(R Z1363 u59 59),(R u48 Z2341 48),Z3801⟩,⟨Z735,(R u128 (R u96 Z1645 96) 128),(R (R Z2699 u120 120) u124 124),Z3922⟩,⟨(R Z965 u81 81),(R (R Z1901 u69 69) u97 97),(R (R Z3200 u61 61) u64 64),Z4022⟩⟩,⟨⟨⟨Z346,Z4148,Z346,Z346⟩,(R Z1208 u32 32),Z2198,Z3603⟩,⟨Z616,(R Z1415 u32 32),(R u63 Z2399 63),Z3839⟩,⟨(R u48 Z781 48),(R u98 Z1739 98),Z2757,Z3941⟩,⟨(R u82 Z1011 82),(R u40 Z1959 40),Z3339,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4079,(R u67 Z139 67),(R u67 Z139 67)⟩,(R (R Z1072 u69 69) u81 81),Z2064,Z3489⟩,⟨(R u1 Z421 1),Z1274,(R u48 Z2241 48),Z3704⟩,⟨(R (R Z669 u69 69) u73 73),Z1490,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),(R u67 Z1792 67),Z2958,Z3967⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4110 u120 120),(R Z269 u2 2),(R Z269 u2 2)⟩,(R u82 Z1115 82),(R (R Z2114 u73 73) u97 97),Z3539⟩,⟨Z524,(R u82 Z1325 82),Z2320,Z3762⟩,⟨Z715,(R u96 Z1529 96),(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨(R Z940 u3 3),Z1860,(R (R Z3017 u124 124) u126 126),Z3995⟩⟩,⟨⟨⟨Z320,Z4128,Z320,Z320⟩,Z1158,(R u98 Z2157 98),Z3582⟩,⟨Z584,Z1369,Z2362,Z3809⟩,⟨Z750,(R u128 (R u96 Z1650 96) 128),(R (R Z2721 u55 55) u61 61),Z3928⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),Z3317,Z4027⟩⟩,⟨⟨⟨(R u40 Z373 40),(R Z4152 u126 126),(R u40 Z373 40),(R u40 Z373 40)⟩,(R u96 Z1216 96),(R Z2218 u111 111),Z3633⟩,⟨Z620,(R u96 Z1426 96),(R u48 Z2448 48),Z3858⟩,⟨(R u48 Z792 48),Z1746,Z2768,Z3947⟩,⟨Z1025,(R Z1984 u55 55),Z3380,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4091,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u18 Z1081 18),Z2076,Z3496⟩,⟨(R Z484 u2 2),Z1288,Z2258,Z3721⟩,⟨Z675,(R Z1498 u125 125),(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,Z1126,(R u34 Z2122 34),Z3546⟩,⟨(R u67 Z543 67),(R u82 Z1334 82),(R Z2327 u125 125),Z3773⟩,⟨Z720,(R Z1551 u126 126),Z2654,Z3913⟩,⟨Z950,Z1874,(R (R Z3093 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4132 u126 126),(R u67 Z332 67),(R u67 Z332 67)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3589⟩,⟨Z605,(R (R Z1392 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3827⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1663 1) 34),Z2732,Z3933⟩,⟨Z995,(R u40 (R u34 Z1918 34) 40),Z3323,Z4031⟩⟩,⟨⟨⟨Z391,(R Z4156 u124 124),Z391,Z391⟩,Z1235,Z2223,Z3641⟩,⟨Z630,(R Z1444 u124 124),Z2488,Z3862⟩,⟨(R u96 Z806 96),(R Z1768 u3 3),(R u40 Z2871 40),Z3953⟩,⟨Z1037,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3432,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
