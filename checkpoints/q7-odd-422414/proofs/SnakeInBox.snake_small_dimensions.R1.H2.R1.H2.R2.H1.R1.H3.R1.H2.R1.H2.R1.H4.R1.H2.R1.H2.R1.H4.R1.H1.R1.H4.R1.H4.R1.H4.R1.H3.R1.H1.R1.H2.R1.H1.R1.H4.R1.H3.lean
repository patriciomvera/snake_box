import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577877 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12214829110) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 1712273) (lf 3244315)) (node (node (lf 11745239183) (lf 16241279072) (lf 11745239183) (lf 11745239183)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3342675)) (node (lf 14563877015) (lf 1414163272303001642) (lf 1892455) (lf 85771570872336)) (node (lf 1368227) (lf 14430036103) (lf 1908913) (lf 10603986974))) (node (node (node (lf 10134560903) (lf 14362001472) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 1089988771796639938) (lf 3211559)) (node (node (lf 3422724115) (lf 15436054630) (lf 3422724115) (lf 3422724115)) (lf 7852236853) (lf 121510733439179) (lf 3473761)) (node (lf 85232590957988797898440714) (lf 35738222026781) (lf 1044962122311188646) (lf 9664692240)) (node (lf 1026919682631073954) (lf 15638012103) (lf 133605831098546) (lf 548899))) (node (node (node (lf 1812062219) (lf 1876163) (lf 1812062219) (lf 1812062219)) (lf 3288719375) (lf 16443416787) (lf 3424567)) (node (lf 17044108140563) (lf 101717107957927) (lf 68725987057749) (lf 3309933)) (node (lf 51131384569877) (lf 175926223011896) (lf 7181459531) (lf 133051108442136)) (node (lf 127005338427527) (lf 129207314768011) (lf 68727329366109) (lf 983075))) (node (node (node (lf 42332338626571) (lf 128657222615126) (lf 42332338626571) (lf 42332338626571)) (lf 35737416622121) (lf 119311441748167) (lf 3547567)) (node (lf 118207768879239) (lf 66524279136281) (lf 1859683) (lf 3375481)) (node (lf 10671546511) (lf 1646787) (lf 13429720636300764741676) (lf 15369207836)) (node (lf 15637749927) (lf 14832771277) (lf 3350935) (lf 133052584837166)))) (node (node (node (node (lf 1335435) (lf 117660227125306) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 63228026216531) (lf 3408159)) (node (node (lf 96217938911367) (lf 15436914790) (lf 96217938911367) (lf 96217938911367)) (lf 133603213615283) (lf 66526963769369) (lf 3490135)) (node (lf 17044376608787) (lf 103916399648939) (lf 7047274535) (lf 100065222246416)) (node (lf 368681) (lf 5436416071) (lf 1990771) (lf 128653464518686))) (node (node (node (lf 13355835527) (lf 1876032) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 5973385299) (lf 3309867)) (node (node (lf 5570224147) (lf 16241328242) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 990912328639266970) (lf 3162467)) (node (lf 102814874558603) (lf 68723570860061) (lf 66527500755017) (lf 95667712540696)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 68727597867093) (lf 14362001443))) (node (node (node (lf 5033385995) (lf 15705071722) (lf 5033385995) (lf 5033385995)) (lf 11142049619144025096206) (lf 14564368533) (lf 3277113)) (node (lf 47832447000599) (lf 101167352135846) (lf 68725987057693) (lf 3244399)) (node (lf 12684861595) (lf 1597507) (lf 130307900334283) (lf 10469269532)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 1711436585663037500) (lf 100067235512366))) (node (node (node (lf 1171471) (lf 14630518874) (lf 1171471) (lf 1171471)) (lf 11215841098488869093392) (lf 118761685926086) (lf 3260741)) (node (lf 118209782210711) (lf 66524816023593) (lf 133606435250403) (lf 3506553)) (node (lf 10671595665) (lf 1745097) (lf 1067481769849749676) (lf 10469965852)) (node (lf 8560118009301034123400) (lf 14027415695) (lf 3383707) (lf 12214337590)))) (node (node (node (node (lf 1006706695) (lf 15369453626) (lf 1006706695) (lf 1006706695)) (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 3522847)) (node (node (lf 6420178585566483398790) (lf 16242221170) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1089973376486105250) (lf 119311374647496) (lf 3440987)) (node (lf 50031738724379) (lf 103366643826858) (lf 6912794663) (lf 13087408144)) (node (lf 1417379) (lf 5973352521) (lf 1666395641519685682) (lf 11677319203))) (node (node (node (lf 7305658333200028598407) (lf 983104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 6241853525) (lf 3211569)) (node (lf 1220629) (lf 16443220149) (lf 1810525) (lf 3359079)) (node (lf 120407194820747) (lf 68723839311901) (lf 15638257833) (lf 10201096216)) (node (lf 100617059377319) (lf 14698520779) (lf 134706483601589) (lf 786467))) (node (node (node (lf 10403045515) (lf 1597560) (lf 10403045515) (lf 10403045515)) (lf 96218744414351) (lf 1761367) (lf 3506491)) (node (lf 30238650327047) (lf 100617260679318) (lf 121510666338460) (lf 3359091)) (node (lf 8117414155484147122316) (lf 811075) (lf 129758144512170) (lf 102265050841116)) (node (lf 7046766631) (lf 5436448781) (lf 3162371) (lf 13087653934))) (node (node (node (lf 25840603750411) (lf 128657491050586) (lf 25840603750411) (lf 25840603750411)) (lf 11879702673) (lf 118761685827734) (lf 3211591)) (node (lf 963870386017198214) (lf 94300641405253634983526424) (lf 827491) (lf 3375485)) (node (lf 10604478608) (lf 1630279) (lf 201217742258222) (lf 95668115193886)) (node (lf 58827831894059) (lf 13960298638) (lf 3522833) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 12483231802) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 133605092925651) (lf 3260709)) (node (node (lf 10035389090457605750792) (lf 1876092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7852171315) (lf 1558296054712647754) (lf 3318163)) (node (lf 50029859659787) (lf 102816283967642) (lf 128108608413863) (lf 126453501706256)) (node (lf 1876137) (lf 5973286921) (lf 134156727894226) (lf 12482723875))) (node (node (node (lf 900812294115631238) (lf 14630469699) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349415) (lf 6241820693) (lf 3309875)) (node (lf 117108525703317) (lf 1396146674501828646) (lf 53332555816989) (lf 3342697)) (node (lf 981871590655615114) (lf 103916399599773) (lf 7315742795) (lf 10201333784)) (node (lf 127005875314855) (lf 120410282221707) (lf 1693419988130267224) (lf 15704342563))) (node (node (node (lf 13624369291) (lf 14362083414) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 12617969311018801217558) (lf 3408193)) (node (lf 87421443301511) (lf 35737953558569) (lf 1585320401323098192) (lf 3539315)) (node (lf 157232243326990) (lf 1859779) (lf 1941613) (lf 117658213859356)) (node (lf 7046897705) (lf 100344827939109294114947084) (lf 3260675) (lf 11677769774))) (node (node (node (lf 9731956875) (lf 827488) (lf 9731956875) (lf 9731956875)) (lf 32439284424723) (lf 53332287348809) (lf 3391821)) (node (lf 48932092846101) (lf 1531963) (lf 1876195) (lf 3506557)) (node (lf 319523) (lf 15503794375) (lf 1941713) (lf 10603749406)) (node (lf 102816082665643) (lf 53331750395921) (lf 3375385) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 12482773050) (lf 1138823) (lf 1138823)) (lf 129204227498123) (lf 1728595) (lf 3391773)) (node (node (lf 96217938911371) (lf 983136) (lf 96217938911371) (lf 96217938911371)) (lf 92487031319405306755432466) (lf 66526963769429) (lf 3359063)) (node (lf 14564139161) (lf 1414163272303001626) (lf 7047274595) (lf 86871082516496)) (node (lf 1400995) (lf 15503777927) (lf 15638077617) (lf 10604027934))) (node (node (node (lf 11208302727) (lf 14630469696) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 1089990970819895490) (lf 3309863)) (node (node (lf 5570207763) (lf 133056611369066) (lf 5570207763) (lf 5570207763)) (lf 7852171285) (lf 121510733439131) (lf 3490145)) (node (lf 87421711769739) (lf 68723839311931) (lf 127558852591782) (lf 85772107743256)) (node (lf 1368103) (lf 14564335817) (lf 2007157) (lf 1597475))) (node (node (node (lf 2885804043) (lf 15435874371) (lf 2885804043) (lf 2885804043)) (lf 3154468903) (lf 14295916693) (lf 3506487)) (node (lf 17044108140551) (lf 101717107957911) (lf 53332555767837) (lf 3342701)) (node (lf 10478164998020038606868) (lf 175926223011888) (lf 7181459499) (lf 10201530392)) (node (lf 127005875298439) (lf 8634058123378647646346) (lf 68727329235005) (lf 1335416))) (node (node (node (lf 42333143965709) (lf 133055269191766) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622097) (lf 119311441748119) (lf 3178821)) (node (lf 118209782161559) (lf 35737953542169) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 87421577519247) (lf 1679555) (lf 15906726093) (lf 126454307012636)) (node (lf 12416589993) (lf 15906513101) (lf 3449251) (lf 11677925422)))) (node (node (node (node (lf 1597579) (lf 119859250413626) (lf 1597579) (lf 1597579)) (lf 129205167022219) (lf 50033618214931) (lf 3440927)) (node (node (lf 10671480967) (lf 15704342629) (lf 10671480967) (lf 10671480967)) (lf 133603213631667) (lf 66526426767385) (lf 3539287)) (node (lf 17044376608779) (lf 103916399648923) (lf 57731273252903) (lf 102264245534736)) (node (lf 434217) (lf 5973286983) (lf 64329148424243) (lf 133051511095326))) (node (node (node (lf 11208417415) (lf 15435874368) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 6241820755) (lf 3326251)) (node (node (lf 3422773267) (lf 16241361010) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 120960977617050) (lf 3228003)) (node (lf 120407060603019) (lf 68723839311925) (lf 66527500754985) (lf 100065759117336)) (node (lf 56628540203047) (lf 1663051) (lf 68727597867061) (lf 14362632278))) (node (node (node (lf 5033517067) (lf 16241279043) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 16443482325) (lf 3359035)) (node (lf 30238650327059) (lf 101167352135830) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 14832345243) (lf 581699) (lf 130307900137643) (lf 10940022812)) (node (lf 8486322024707295297670) (lf 7315497035) (lf 1711436585662906428) (lf 102266258800686))) (node (node (node (lf 17043571204107) (lf 14630559834) (lf 17043571204107) (lf 17043571204107)) (lf 11879702701) (lf 972895731106496662) (lf 3293509)) (node (lf 118209782145159) (lf 66524816023577) (lf 8634112179769926238370) (lf 3539321)) (node (lf 10671562897) (lf 1745101) (lf 876647) (lf 10469998620)) (node (lf 1400875) (lf 14027382927) (lf 3211529) (lf 12214362166)))) (node (node (node (node (lf 1543577607) (lf 126456320278586) (lf 1543577607) (lf 1543577607)) (lf 8633913990596238000266) (lf 102158438002440724053245970) (lf 3178789)) (node (node (lf 1187857) (lf 983141) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 119311374549144) (lf 3490139)) (node (lf 32437673615379) (lf 103366643826842) (lf 13208337187768711561254) (lf 117657408552976)) (node (lf 1482915) (lf 7047094345) (lf 1666395090623021106) (lf 11678277678))) (node (node (node (lf 22541666230281) (lf 1015872) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 7852466261) (lf 3162419)) (node (lf 10182981059645284720658) (lf 1499191) (lf 53332555817045) (lf 3178857)) (node (lf 120409073901723) (lf 68723570810909) (lf 1049465172316979368) (lf 13087473688)) (node (lf 96218610196615) (lf 15772262603) (lf 134705476960436) (lf 1335392))) (node (node (node (lf 11476787339) (lf 1015875) (lf 11476787339) (lf 11476787339)) (lf 96768768688294) (lf 48934106587159) (lf 3522875)) (node (lf 47830836371463) (lf 1515577) (lf 121510666272924) (lf 3391859)) (node (lf 1302559) (lf 1630403) (lf 1062978719843958954) (lf 10469507100)) (node (lf 3825606697) (lf 7315628109) (lf 3187075) (lf 117659421818926))) (node (node (node (lf 25840603750407) (lf 133055537627226) (lf 25840603750407) (lf 25840603750407)) (lf 1466419) (lf 118211594469526) (lf 3342663)) (node (lf 963870386419851398) (lf 101717107974297) (lf 860261) (lf 3391869)) (node (lf 10604445840) (lf 56630687899719) (lf 1941737) (lf 100066161770526)) (node (lf 58827831861259) (lf 13960265870) (lf 3178773) (lf 12214599734)))) (node (node (node (node (lf 2617434119) (lf 12483264570) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 133605361361107) (lf 3309861)) (node (node (lf 14027202705) (lf 128658296356966) (lf 14027202705) (lf 14027202705)) (lf 4094107701) (lf 1558296054712647706) (lf 3375457)) (node (lf 50031738740763) (lf 1548349) (lf 127008828350631) (lf 128652524994576)) (node (lf 1482925) (lf 7047028745) (lf 134156727894194) (lf 12483584058))) (node (node (node (lf 900812294652559497) (lf 14631329882) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288719403) (lf 7852433429) (lf 3326259)) (node (lf 117110136316053) (lf 1396146674501828630) (lf 68725718605909) (lf 3359083)) (node (lf 981886983818403978) (lf 103915929829532) (lf 7315742763) (lf 15369175064)) (node (lf 127004935774343) (lf 15772377291) (lf 1693419988130267192) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 14362124374) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 1540279456911474710) (lf 3440961)) (node (lf 100615985504407) (lf 35737953558553) (lf 193520556802136) (lf 3309941)) (node (lf 1288046537603203086) (lf 598083) (lf 68726792478797) (lf 119857237147676)) (node (lf 11879653543) (lf 14027432139) (lf 3285391) (lf 15369355310))) (node (node (node (lf 96216999387271) (lf 1876064) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 66526963769431) (lf 3457357)) (node (lf 10330573028832560988180) (lf 33539064487963) (lf 1908965) (lf 3539325)) (node (lf 352291) (lf 13490512007) (lf 1941681) (lf 13087522846)) (node (lf 96218878664843) (lf 53331750363153) (lf 3424537) (lf 128655075131446))))) (node (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 50033618231379) (lf 3522845)) (node (node (lf 10671480971) (lf 1015904) (lf 10671480971) (lf 10671480971)) (lf 102816619602099) (lf 66526426865689) (lf 3408215)) (node (lf 7969822186296669536392) (lf 1414163272302936090) (lf 57731273482279) (lf 10939924496)) (node (lf 1466531) (lf 127008023044231) (lf 1712305) (lf 15369224222))) (node (node (node (lf 10134610055) (lf 786496) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 1089990970954113218) (lf 3326247)) (node (node (lf 1812127763) (lf 15704457322) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 120410684874907) (lf 3514795)) (node (lf 102815008792731) (lf 68723570860085) (lf 127008761233574) (lf 86871619387416)) (node (lf 30239724216359) (lf 15638077641) (lf 68727597867123) (lf 1335363))) (node (node (node (lf 5033287691) (lf 15436636262) (lf 5033287691) (lf 5033287691)) (lf 3154468879) (lf 14832836821) (lf 3522871)) (node (lf 30238650343447) (lf 100617327796375) (lf 68725987057741) (lf 3162479)) (node (lf 10478164998020038606860) (lf 175926222979120) (lf 7181262891) (lf 10201563160)) (node (lf 6715398561535624495238) (lf 1679437) (lf 68726792364093) (lf 1015843))) (node (node (node (lf 42334217707533) (lf 14362280022) (lf 42334217707533) (lf 42334217707533)) (lf 35737416605713) (lf 119311441649815) (lf 3195205)) (node (lf 100615985488007) (lf 66524816023605) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 87421510402190) (lf 1745091) (lf 15906726061) (lf 128653330300956)) (node (lf 15637815465) (lf 15906611405) (lf 3514795) (lf 11677958190)))) (node (node (node (node (lf 106663500660870) (lf 12483035194) (lf 106663500660870) (lf 106663500660870)) (lf 6862972516324592599178) (lf 63227757748243) (lf 3473695)) (node (node (lf 11745222791) (lf 15705350250) (lf 11745222791) (lf 11745222791)) (lf 837769598330101922) (lf 119311441764505) (lf 3359067)) (node (lf 32437673631771) (lf 102816351084699) (lf 6913024071) (lf 9664200720)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 1666395641519816786) (lf 10604183582))) (node (node (node (lf 13355901063) (lf 15704342592) (lf 13355901063) (lf 13355901063)) (lf 12684992683) (lf 7852433491) (lf 3359023)) (node (node (lf 5570256915) (lf 1015928) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 120960977551514) (lf 3309923)) (node (lf 120409073885339) (lf 35738221912093) (lf 13282128667113555558440) (lf 102264782405656)) (node (lf 56628540137479) (lf 50032947060747) (lf 112434528969722038816768052) (lf 14630469667))) (node (node (node (lf 9597722763) (lf 16241942642) (lf 9597722763) (lf 9597722763)) (lf 97318524510351) (lf 16443416725) (lf 3391803)) (node (lf 47830836371475) (lf 828762948696850582) (lf 121510733455517) (lf 3342703)) (node (lf 14832345229) (lf 614467) (lf 129207851638955) (lf 95667980976156)) (node (lf 1384489) (lf 6241787981) (lf 1711436585126035516) (lf 11677466670))) (node (node (node (lf 17043571204103) (lf 15369715802) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 118761685926038) (lf 3342661)) (node (lf 819742003801809030) (lf 66524279021593) (lf 8929260084949279064226) (lf 3187075)) (node (lf 10537345169) (lf 1876181) (lf 876591) (lf 10603487262)) (node (lf 32438747504683) (lf 13624729743) (lf 3244303) (lf 13087719478)))) (node (node (node (node (lf 2617319431) (lf 128655343566906) (lf 2617319431) (lf 2617319431)) (lf 8633913991695749628042) (lf 102158438020455122562727954) (lf 3195173)) (node (node (lf 44533509398543) (lf 1876088) (lf 44533509398543) (lf 44533509398543)) (lf 3825639475) (lf 119311240331416) (lf 3539291)) (node (lf 50029859659795) (lf 103366643761306) (lf 128108608643271) (lf 119856431841296)) (node (lf 1417385) (lf 5436416009) (lf 134706483716275) (lf 12214255651))) (node (node (node (lf 9740205152083120300038) (lf 14362001475) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906349229) (lf 5973385237) (lf 3195187)) (node (lf 10182981059645553156114) (lf 31339772796951) (lf 53332555817037) (lf 3211625)) (node (lf 120409073868939) (lf 68723570745373) (lf 1925227) (lf 117657945423896)) (node (lf 127005338443943) (lf 13758980235) (lf 66528306077785) (lf 15435874339))) (node (node (node (lf 13624270987) (lf 1597564) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 48934106488855) (lf 3350935)) (node (lf 47832447049751) (lf 35737953558581) (lf 121510263619740) (lf 3424627)) (node (lf 157232243359766) (lf 1663171) (lf 129758144315562) (lf 10469531676)) (node (lf 7046832169) (lf 6241755149) (lf 3195139) (lf 119858445107246))) (node (node (node (lf 9961448974183116652550) (lf 14630715482) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 32439284441139) (lf 1777753) (lf 3162443)) (node (lf 1253401) (lf 101717107875993) (lf 893029) (lf 3416479)) (node (lf 10470228112) (lf 12027736542807803314182) (lf 15906709713) (lf 102265185058846)) (node (lf 90068884478223274941366282) (lf 13557612686) (lf 3277077) (lf 12214640694)))) (node (node (node (node (lf 4764917767) (lf 548928) (lf 4764917767) (lf 4764917767)) (lf 3020251149) (lf 133605361377491) (lf 3326245)) (node (node (lf 1543675923) (lf 133056342933606) (lf 1543675923) (lf 1543675923)) (lf 3825639445) (lf 1558296054712582170) (lf 3408225)) (node (lf 50031738707987) (lf 35738222026805) (lf 127558852821190) (lf 133050571571216)) (node (lf 1876141) (lf 14027399367) (lf 134156727763122) (lf 524323))) (node (node (node (lf 1138699) (lf 786499) (lf 1138699) (lf 1138699)) (lf 26941189316623) (lf 14564368595) (lf 3359031)) (node (lf 117110136348821) (lf 1396146674501730326) (lf 68725718605901) (lf 3178861)) (node (lf 981886983952621706) (lf 35738222010417) (lf 59930565173323) (lf 126454038577176)) (node (lf 100617059360903) (lf 14698504331) (lf 1693419988130136120) (lf 16241279011))) (node (node (node (lf 7453250302387237781643) (lf 15369683030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 1540279456911376406) (lf 3506497)) (node (lf 118208171548823) (lf 66524816023607) (lf 193520556802128) (lf 3342709)) (node (lf 10671579287) (lf 630857) (lf 68726792478765) (lf 10469769244)) (node (lf 12416524455) (lf 14832738507) (lf 3293443) (lf 126455514972206))) (node (node (node (lf 9731956871) (lf 15435874400) (lf 9731956871) (lf 9731956871)) (lf 63225610002451) (lf 53332287348761) (lf 3162451)) (node (lf 10330573028832560988168) (lf 33539064422427) (lf 1941733) (lf 3383707)) (node (lf 417827) (lf 127008023060679) (lf 15906513073) (lf 117658348077086)) (node (lf 129204361732267) (lf 1712333) (lf 3490073) (lf 133053121708086))))) (node (node (node (node (node (lf 1597575) (lf 13087752250) (lf 1597575) (lf 1597575)) (lf 129205167055019) (lf 63228026200147) (lf 3359007)) (node (node (lf 11745222795) (lf 15435874405) (lf 11745222795) (lf 11745222795)) (lf 133602945179827) (lf 66526963769417) (lf 3424599)) (node (lf 1269787) (lf 1414162721943142426) (lf 7047274567) (lf 95667175669776)) (node (lf 1859747) (lf 8486466154191170060422) (lf 129757943038128) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 827456) (lf 11208351879) (lf 11208351879)) (lf 4094009357) (lf 1744981) (lf 3244331)) (node (node (lf 3422740499) (lf 15704490090) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 120960977617098) (lf 3539297)) (node (lf 120407194837147) (lf 68723570860077) (lf 1908841) (lf 10939990040)) (node (lf 56628540153895) (lf 15638143177) (lf 66528306159701) (lf 1597603))) (node (node (node (lf 2885902347) (lf 15704342595) (lf 2885902347) (lf 2885902347)) (lf 3154436111) (lf 16443449557) (lf 3211577)) (node (lf 47830836387863) (lf 828762948696850582) (lf 53332555702301) (lf 3211631)) (node (lf 10537361557) (lf 1441187618913452080) (lf 13355929156955920744490) (lf 86871887822876)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 1711436585663037532) (lf 1335420))) (node (node (node (lf 918828891648401546) (lf 14362312790) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416572945) (lf 118211661586583) (lf 3227973)) (node (lf 118208171532423) (lf 35737953443865) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 10671595673) (lf 1679561) (lf 15906480301) (lf 133051376877596)) (node (lf 15637881001) (lf 14027415751) (lf 3547567) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 8633913991695816810658) (lf 63228026183699) (lf 3490079)) (node (node (lf 11745353871) (lf 16241279077) (lf 11745353871) (lf 11745353871)) (lf 1089971177462849698) (lf 119311441666201) (lf 3391835)) (node (lf 50029859676187) (lf 846779546229620890) (lf 6913024039) (lf 9664225296)) (node (lf 1384611) (lf 4899528713) (lf 1666395641519816754) (lf 10604216350))) (node (node (node (lf 13356032135) (lf 16241279040) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 5704933397) (lf 3522863)) (node (lf 5570453523) (lf 16443187381) (lf 120410617757850) (lf 3342691)) (node (lf 102815008776331) (lf 68723839311917) (lf 15638257865) (lf 10201071640)) (node (lf 88859811084653856798556166) (lf 12175328511995280900106) (lf 112434676543674628493180980) (lf 14631067738))) (node (node (node (lf 13624254603) (lf 983107) (lf 13624254603) (lf 13624254603)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3440955)) (node (lf 47832446984211) (lf 101167352037526) (lf 121510733389981) (lf 3482023)) (node (lf 14832607389) (lf 680003) (lf 129758144512202) (lf 100066027552796)) (node (lf 3288670247) (lf 7315529805) (lf 14020088509751603462204) (lf 11677491246))) (node (node (node (lf 25840603766799) (lf 126458467762266) (lf 25840603766799) (lf 25840603766799)) (lf 11879702697) (lf 972895731106496662) (lf 3162439)) (node (lf 963857191877664902) (lf 94298575369917379513745432) (lf 8929278099347788546210) (lf 3219847)) (node (lf 10604478616) (lf 1026937276964864194) (lf 843823) (lf 10940039198)) (node (lf 58827831877675) (lf 13960298694) (lf 3457297) (lf 117659958689846)))) (node (node (node (node (lf 1543626759) (lf 133053390143546) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 120410953392339) (lf 3227941)) (node (node (lf 10035389090457605750796) (lf 1015909) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4094074931) (lf 1794139) (lf 3244381)) (node (lf 32437673615371) (lf 846779546229620890) (lf 128108608643239) (lf 9664462864)) (node (lf 1482921) (lf 7047159881) (lf 133605898215603) (lf 12215148598))) (node (node (node (lf 84122371432583) (lf 14362894422) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 7852499029) (lf 3277107)) (node (lf 99516339658901) (lf 30239992635415) (lf 68725987057755) (lf 3309929)) (node (lf 837756402579759242) (lf 103916399665309) (lf 7315742819) (lf 119856968712216)) (node (lf 100616656707719) (lf 129207314784459) (lf 66528305946681) (lf 15436374118))) (node (node (node (lf 11476885643) (lf 119861129461846) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 1540279456911474758) (lf 3375425)) (node (lf 47832446984199) (lf 66524279136309) (lf 53332555800657) (lf 3506547)) (node (lf 157232243359758) (lf 1728707) (lf 129207784521898) (lf 13087506460)) (node (lf 3825541129) (lf 7315496973) (lf 3227907) (lf 11677728814))) (node (node (node (lf 96216999387275) (lf 14630748250) (lf 96216999387275) (lf 96216999387275)) (lf 63225610018867) (lf 53332287348821) (lf 3342667)) (node (lf 48932092846103) (lf 101716906541208) (lf 958565) (lf 3441021)) (node (lf 1335331) (lf 14430052551) (lf 15906709681) (lf 10603724830)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 3326229) (lf 15369420854)))) (node (node (node (node (lf 4765048839) (lf 1597504) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 981902380739748034) (lf 3162407)) (node (node (lf 1812111379) (lf 15436021862) (lf 1812111379) (lf 1812111379)) (lf 7852204085) (lf 1558295504352788506) (lf 3440993)) (node (lf 50031738707979) (lf 35738222026797) (lf 127558852821158) (lf 9664659472)) (node (lf 1876149) (lf 14564270279) (lf 1099011914909499570) (lf 1335360))) (node (node (node (lf 2885787659) (lf 1597536) (lf 2885787659) (lf 2885787659)) (lf 3288719399) (lf 14832804051) (lf 3408183)) (node (lf 1237015) (lf 1396146124410372118) (lf 68725718605853) (lf 3244397)) (node (lf 1286173) (lf 1441187618913452080) (lf 59930564976683) (lf 128653061865496)) (node (lf 127005875364007) (lf 15772246155) (lf 1693419987324829752) (lf 16241680498))) (node (node (node (lf 15944059559947) (lf 126458199326806) (lf 15944059559947) (lf 15944059559947)) (lf 35737416622125) (lf 1540278906820018198) (lf 3522881)) (node (lf 100615582834823) (lf 66524279136297) (lf 193520556769360) (lf 3252619)) (node (lf 10671579279) (lf 11953940565911115726914) (lf 68726792233005) (lf 10469810204)) (node (lf 11342766217) (lf 15906480331) (lf 3326211) (lf 128654538260526))) (node (node (node (lf 10671497359) (lf 15704342624) (lf 10671497359) (lf 10671497359)) (lf 92484965266054652776169490) (lf 66526426882121) (lf 3293523)) (node (lf 10330573028832560971784) (lf 32439015923739) (lf 2007269) (lf 83572547584016)) (node (lf 811043) (lf 15503909063) (lf 1908945) (lf 119857371365406)) (node (lf 102815948431499) (lf 1712329) (lf 3522841) (lf 12214796342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc2457c3a306dd 0xe741f848b187ee 0x1bf435848b387ea 0x22d637e86068d63) (w 0x22e60aa88b78cae 0x195a45dc4890e79 0x22dc1a148bd8dfa 0x230608d8154917f)) (q (w 0x230e43a878d1032 0x197a462c0530121 0x231e1a2865f8bce 0x22ee44f88bb10f9) (w 0x183c1a285e50cb9 0x232e37386e49193 0x233e2dd88cd8cb6 0x46c40648d1868a))) (q (q (w 0x2356274851c91a7 0x18b246bc48f06dd 0x1b9c34f462d8dfa 0x137c46dc6e511b3) (w 0x1a6a46fc5bd11bb 0x238e0ac88e1916a 0x1a6a472c6fd0dc1 0x238426f48e78dfa)) (q (w 0x192e37e864a91d3 0x23b618288eb8d36 0x63433586990c35 0xd12478c35f11df) (w 0x552479c5bd119a 0x239431e48f591d2 0x23de0b3877c91cb 0xb2a47cc3bb094d)))) (q (q (q (w 0x107425348fb85a6 0x23fe01283f291fb 0xfcc480c3db115d 0x24161da836e9207) (w 0xfdc2f4869b09bd 0x179c30849078d06 0x242e08d81571213 0x96a486c1eb0aa1)) (q (w 0xa2c165490f840e 0x37c0de82ce9223 0x245614583109227 0x230248bc37107e9) (w 0x2fc165491981aa 0x247608d81569237 0x12b2481c90307e9 0x247e1de83f500a2))) (q (q (w 0x1cd425c81670eb1 0x137423d848910ae 0x614006492189be 0x18ce37686329247) (w 0x24960c682810c26 0xae2493c0e902c9 0x111c2cc492985ba 0x14ca495c41908da)) (q (w 0xcfa496c3a10a32 0xabc2d9492f8646 0xe741d184709263 0x24d61fe836e9267) (w 0x1542aa4937873a 0x3140ac493984ae 0x24f6152828c9277 0x56249fc64b0cad))))) (q (q (q (q (w 0x1b7c33349418c16 0x132e265835f0d2e 0x562333c1bf0a3d 0x250e1a18697916e) (w 0x251637986f50d39 0x1eac006494789ba 0x23c3e44949906e 0x25362f486f09297)) (q (w 0x19744a7c6a50d45 0x19024a9c4dd12a3 0x255615e85e38bc6 0x19624abc8e109b9) (w 0xd0c4acc6f30dea 0x2576095800c92b7 0x1a6c4afc6fd0d19 0x258e2f2865092c3))) (q (q (w 0x1824326c6f50c99 0x258e4b1869292cb 0x201c3cd895d1015 0x20ec3d7800c92cf) (w 0x259c09681290f5f 0x25a64af86f092cf 0x324b5c9530685 0x324b6c7c710aa)) (q (w 0x323cfc81f0f3e 0x323d9c7b3107e 0x48c3cdc8070f36 0x17d4365861892df) (w 0xfba4b8c0b3031a 0x123446b497386fe 0x25d620e846891af 0x1f5a4bbc9510685)))) (q (q (q (w 0xd5c2534979811e 0x1bf431e497b86aa 0x25fe46685bc92fb 0xaf44c0c97d0cad) (w 0x261613983029307 0xaf44c3c5e50c85 0x1b9c34349898c1e 0x11744c6c60b1317)) (q (w 0x264637e8682931f 0x178c30549938dc2 0x183c4c382be932b 0x1fb43cb800c932f) (w 0x18be2f3862e8f2f 0x20843f782dd10c9 0x266e0df82d09333 0x1fcc3f7847b0ffd))) (q (q (w 0x267e4c8869a933b 0x1bca4d0c4dd08ba 0x179430749a38dea 0x183e45e86828bcb) (w 0x269641282dd1105 0x23c12b49a78fe6 0xa0c2ed86369353 0x1eac0d045db8c32)) (q (w 0x198c1af47ab90ba 0x22643e381a09357 0x26b62b7852c8f8f 0x17860c685e10c39) (w 0x18761af829d11dd 0x96a477c08704b5 0xc44160800d00a2 0x1172160c1f9062a)))))) (q (q (q (q (q (w 0xef425646838d06 0x13e427f859a935f 0xc4c02b83109363 0x26d6042879e9367) (w 0x26de0c0818505a1 0x5924dcc20704a5 0x26f609789bb8106 0x26fe1a9835708e5)) (q (w 0x15524e0c12f0019 0x23c0b249c3840e 0x271e2748550938b 0x1a144e4c6f50d1d) (w 0x273627485a09397 0x148a4e7c4090935 0x25024e8c1b50a62 0x242320c6410dce))) (q (q (w 0x25061f983ef00aa 0x5624e9c353070d 0xef425349d5931e 0x27660df852293af) (w 0x16c4edc1bf04b5 0x21c1f983f1070e 0x277e204886e93bb 0xc843b549e1913a)) (q (w 0xc843b149e38646 0xc8440b49e59026 0xcc43f249e78ece 0xcc445349e98e9a) (w 0xd6429249eb8eca 0x23240ac49ed86a6 0x1e4c3e8800c93df 0x26fc4db800c93e3)))) (q (q (q (w 0x13e427f8598936f 0x27d6102825693e7 0x159c2c349f7810e 0x6040e3456787fa) (w 0x1642aa84ee838f 0x11ec3f149f98016 0x15b443f49fb8fa6 0x21a24ffc7d713fb)) (q (w 0x28063ae8885097e 0xea61ff852f0751 0x280e11682350aa9 0xfca35dc6fd0d75) (w 0x98c1a24a058706 0x1b5637386d4940f 0x1bf43684a098c9e 0xd02506c6571417))) (q (q (w 0x1bd431f4a0f92b2 0x25343684a118da6 0xfdc1f946d18b96 0x15a627e8568929b) (w 0x284e15282ad0625 0xd0250ac9a30dc5 0x24fc1814a178cae 0x174250dc3411433)) (q (w 0x43098a1d8dda 0x149c2dd4a1f831a 0x288e2d385bc9443 0x1e32512c4890b79) (w 0x1bd43694a278b4a 0x229416e882c8da7 0x289e513878e9453 0x17462e985d10001))))) (q (q (q (q (w 0x322e9c39d13a5 0xb41f94a2b81ca 0x28be2d28590945b 0x28c615e88e50b7d) (w 0x28ce1fa85d307e1 0x135251ac22b0425 0x28d412c4a37829e 0x10fc26a4a3584b6)) (q (w 0x6040c1825a9473 0xb743a14a35946a 0x24fc1824a3b85b6 0x20640f887e2947b) (w 0x1f2416e87cc947f 0x290e16d87e69483 0x4b44ae808d0419 0xffc1b74a4580a6))) (q (q (w 0x179e2f38652948f 0x13b2329c2e11449 0x1bc2276c18709f2 0xefc1fa4a258c96) (w 0x15c02c85569493 0x29361dd83f49497 0x155a527c3451049 0xd12528c05300aa)) (q (w 0x236c2df4a5385ba 0x68c0f5825a94ab 0x2966103825694af 0x1dda52dc1670eb5) (w 0xb744284a5d85ba 0x9ec2c94a5f903e 0x8b4118825694c3 0x29960ed825694c7)))) (q (q (q (w 0x299e51a805704b5 0xfca534c27b0605 0x4cc18c4a6b87fe 0xd541ab84ae94db) (w 0x19f6376867c94df 0x1bb433a4a718cc6 0x29ce428800c8ceb 0x29d6045808f13e1)) (q (w 0xaf253bc5270a41 0x9cc1654a798346 0x29f6170883094f7 0x59253fc3790a39) (w 0x11c2540c08b0056 0x12940b24a8386ee 0x2a1e20e84ae950b 0x11ca544c37f07e9))) (q (q (w 0xdba545c02b005e 0x24cc2368a8d888a 0x23c1f84a8f87c2 0x2a4e1bb83ee9523) (w 0x12aa4dac08b1369 0xec41b74a9587ba 0x2a661c08472952f 0xfd254dc19505ed)) (q (w 0x12042de4a9d8116 0x1b463688590953f 0xfd2550c20904b5 0x7740e34aa3811e) (w 0x32552c2d10596 0x1732393c7330e4e 0x198a2f4c5e90de2 0x198e1af8001143a))))))) (q (q (q (q (q (q (w 0x1cce13a8279143d 0xb420c7c18f0019 0xa2c18c4a1d8516 0x2a9e2f38302943f) (w 0x2aa642b81110eb1 0x136a275c4f909d5 0xdac269497792ee 0x107423644d189a2)) (q (w 0x2ab622585989557 0xfba557c41b0956 0x1bc3844ab18776 0x176c0c64ab38f92) (w 0x2ad64c6845a8bb7 0x136a55bc0eb0019 0x2aee0aa8ab991c2 0x2a1c25381070962))) (q (q (w 0x2a542574abd883a 0x2afe0638154952b 0x13b2560c28b0b41 0x1bd43044ac38a36) (w 0xcc17680fc958b 0xe941ce852285db 0x2b1e2748598874b 0xaea564c9650609)) (q (w 0xcc41a046418c82 0x25fe4bf83409597 0x17a624c85e90d19 0x166429385a30b71) (w 0x267c26f4acd8a3a 0x1a3a568c45d159f 0x1274460868f958a 0x7ec0d04ac58236)))) (q (q (q (w 0x2b4e0e081b5001a 0x2b5615582b10621 0x55256bc8e902ad 0xdfc2394ad9821a) (w 0x2b7625b849c95b7 0xfc2532ca6504b5 0x136a56fc05900a2 0x2b8e24d8ae192c2)) (q (w 0x1a4c2c686a50dad 0x177c32a867695cb 0x1f2a573c001075e 0xa2c2cd4ae98516) (w 0x16c42b281a095d7 0x2bbe1df855695db 0x1a22578c2730b39 0x168c5784987930e))) (q (q (w 0x2bd618d831495e7 0x9cc15d4af78f96 0x2bee4ca82ba95f3 0x236426d4afd82aa) (w 0x2bfe22e88d98d0e 0x1a943218511057d 0x1f92580c0d50d46 0x2c1626d8b03896e)) (q (w 0x116c583c98d02b1 0x263e4c781549613 0x82c50f4b0b81aa 0x2c3e298851e961b) (w 0x1a6c5824b118372 0x181e46086070dfa 0x1bcc37a869d09b5 0x12dc589c5c7160b))))) (q (q (q (q (w 0x1dc430387ca962b 0x1a0e37e86828c0f 0x1f92580c69b1602 0x136a58bc5a3162a) (w 0xd7a580c0d51602 0x6ec587466d8cda 0x6545764b0f8342 0x13a42cc85b1161e)) (q (w 0xc642bc8ade95db 0x1f5a587c20b0516 0x1f5a587cb0f0c0e 0x2adc3948b0f0912) (w 0x11b405f80e301d2 0x1f8c3e88793088e 0x104c5818ae2956f 0x42ef86550d02))) (q (q (w 0x1ca430380c30182 0x1e443e7846d091a 0x1dc408d8451084e 0x2fc3034b038f96) (w 0x15e41f846079606 0x181e01e8607010a 0x11b4581c0e30e51 0x1f5c30384750912)) (q (w 0x2adc2ce828b001a 0x16243e887930fc6 0x16ec28482bc8c0f 0x1bd4371863f1482) (w 0x156425b85c70de6 0x2fc2d187dd0f92 0x111c23687d70fca 0x136c473863c8de7)))) (q (q (q (w 0x2ade06288e78576 0x2704587c08502c9 0x25642e649c19246 0x1f3419183411633) (w 0x2adc3b889c10f96 0x1f443c987e5096e 0x270617082730ab2 0x34076808507e9)) (q (w 0x123439489c108ca 0x1f243e8879308ea 0x239a4e0c6f30b3a 0x1f9425b87c91482) (w 0x2ade23680bf04e6 0xfc434d83f709b9 0x18f403486fd1637 0x1f2452082bb0c82))) (q (q (w 0x1dc43f284b70c7b 0x2adc244872901ba 0x9cc4e0846d017e 0x181c3f186f30b3a) (w 0xfba303c7d70faa 0x181c3e883870af2 0x1bce0648ad08c0f 0x248a344c6a50d11)) (q (w 0x23ac26e49c18416 0xc0c51285cc956f 0x3409a87cb0652 0x25743a6810704e6) (w 0x1f942ce87930fa2 0x12bc25384b10896 0x32303c5590c0e 0x27ec3eb495d877e)))))) (q (q (q (q (q (w 0x1f443c9895c963b 0x197c56546078c0e 0x1912590c6a7163f 0xb423646458cc2) (w 0xfdc1f74b2388d2 0xfba593c371164b 0xfd2594c3f10052 0x2a641c08b2b804a)) (q (w 0x181c2bc8b28965b 0x2c7458b87d6965f 0x16642238b23162f 0x15643ea8b2f0a92) (w 0x2c8426d46078c0e 0x2c861948302963b 0x181e30383bb165d 0x2cbe2df85091251))) (q (q (w 0x1f2a598c50708b9 0x1be42e64b338622 0x2bfa59ac6a30d4a 0xdfc2344aff8192) (w 0x13a42cc8447166f 0x15643ea8b170c0e 0x2c5e30384e90b32 0x2abc25380590019)) (q (w 0x2bb42cc844b162e 0x1f6c3c9860709d2 0x2ca41c346078fa2 0x2704106438787de) (w 0xac0e34aed80a6 0xdba58bc2c90596 0x1f443038b398ac6 0xc8c59946078fb6)))) (q (q (q (w 0x251c2e64b338636 0x10642bc8386928f 0x1f443ed856306de 0x27ec26d4b3b8c0e) (w 0x126434686fd0d36 0xdbc20c87e5096e 0x1f6c59d83ab07be 0x1f5c30384030fa2)) (q (w 0x2cee06a81548dfb 0x1bf43ea841b1671 0x1bf630387d10fb6 0x16bc33586990db5) (w 0x78c1674b3986be 0x2cfe4c5845a967b 0xb41684b418d3e 0x2d160dc851e9687))) (q (q (w 0x12625a3c69b09b5 0xe0c2924b4995c2 0x2d3615883129697 0xefc2ab8aed07e1) (w 0xfca576c4e9001a 0xe0c2928b4f804e 0x1e4c2bc84e915da 0x11042cd85650fa2)) (q (w 0x1f443ed856306de 0x181e37e84e90c0e 0x127237ec5a30b95 0x38c24a4aed8236) (w 0xd7a5a8c46908e6 0xaac2d9466b8cd6 0xd025a9c5990b42 0x236c2dc4b5585d6))))) (q (q (q (q (w 0x2ca4029800c96af 0xecc1fe855507e2 0x1f441b786070f26 0x29c41af4b598fb6) (w 0x1a4e352869294e3 0x1a325adc135095d 0x35415d468d917a 0x2d760338150917b)) (q (w 0x43c100820b0e9a 0x55418d87cb020e 0x1be430885cb1182 0x1a8c35386a50cc2) (w 0x16fa308c4b709ba 0x1f2452082bb08aa 0x15341fb838688ab 0x53c39483150de6))) (q (q (w 0x2c043b8812502ce 0x1f743e8828b0f92 0xc0a379c2730fa6 0x2d7e08d84db11d6) (w 0xfdc18088eb09b1 0x2d862aa838703d6 0x2bfc5b1c1670e51 0x52c0b24b658f92)) (q (w 0x2d940a5ca2b14ea 0x2d7c3b88b61077e 0x134c37987cb0646 0x125c30387d10f26) (w 0x1f5c25b82730fa6 0x1f2c1918b5e8de7 0x9cc58087c90516 0x2c743a64b01896e)))) (q (q (q (w 0x290457f87290172 0x2bfe3e687d30f92 0x29d40b281470275 0xc8c5b083bf1456) (w 0x113c57f828b0f96 0xdac3e887930de6 0x12dc139849716b2 0x27ec3e68b010ee2)) (q (w 0x181c3f185990fae 0x51e3ee87d30b3a 0xc542a68a9d1381 0x53e3e88125029e) (w 0x29045b180c911cd 0x2d841df814b0f92 0x134c0a787cb0646 0x1f4c30387d10f26))) (q (q (w 0x52e3e687d704e6 0x50c14581110f95 0x1ba4321860508aa 0x1a8c35386a50cc2) (w 0x1d344f484db0a0e 0x53e3e684b704e6 0xbac26d850714a9 0x2c40a780b90e52)) (q (w 0x51c1b8814b089e 0x27ec3e68b010ee2 0x2d641b587d7096e 0x1f4c24b87dd0fc6) (w 0x2c63f285990b3a 0x2e625b869f09b5 0x28ac0b281670275 0x2b043b8872914ea)))))))) (q (q (q (q (q (q (q (w 0x1f345208b0105d6 0x2e437386e50b7a 0x16542a8854f00b6 0x168c24b87d10f26) (w 0xb2c05f8b30828f 0x16e42de82d31482 0x2e437386870dca 0x1f943eb89fb028e)) (q (w 0x1f8c30380b10b46 0x2cba058c7d30fba 0x51e3e687c91482 0xefc0838a7502c9) (w 0x1f2c1918b610606 0x19440a3828b01b6 0x1a8c35286e90c86 0x1f34580877109b6))) (q (q (w 0x1f443eb8493096e 0x1f4c3ee87e30c0e 0x16743f2827308ea 0x2c65ac80b1088e) (w 0x374071863d0ee1 0xc8c180414b817e 0x1a8c35286510f9a 0x52c394848909b2)) (q (w 0x14c3e583f107ee 0x342aa81eb0416 0x1e4c2368b2312ba 0x1f5c3f186070fa2) (w 0x2ba20a5c59d04e6 0x190c1a081470646 0x1a8c352865d0dd2 0x1ca43e682eb09b6)))) (q (q (q (w 0x9cc0a5847511ae 0xdac3e887db0b3a 0x12dc3ee87e316b2 0x18420a3c0b10fae) (w 0x14c1f883f70802 0x3741df87710aaa 0x1e4c2448729001a 0x2c0a0a7c0bf0fa2)) (q (w 0x11563e68a4105d6 0x16f437286e70171 0x2c8c0a784550927 0x111c226844b08da) (w 0x181c3eb81470b46 0x2c43f18b5906d6 0x23341a040b18fca 0x1f2a0a7c5bf028f))) (q (q (w 0x12bc4f4830d16c2 0xeec25884cd0aaa 0x1f5c4fd87cd11f2 0x181c3e8859d04e6) (w 0x113605887d516b2 0x1134269c44b11f1 0x113605887d516b2 0x23e425884450295)) (q (w 0x2c43ea844d0fca 0x2c43ea84d316b2 0x15341fa40b196b2 0x11361d9836e8297) (w 0x1b9456683830019 0x1e4c4fd80b90dce 0x1f5459b87e30fa2 0x16c22387e50776))))) (q (q (q (q (w 0x13a42a78599138e 0x2e63eb80b10c0e 0x1132269ca250b95 0x153c3e887db0172) (w 0x2c630380b109d2 0x13b205cc2eb12fd 0xd4c561444d86b2 0x13ae0c384ea89db)) (q (w 0x712148c1850521 0x6040e541c58302 0x107e1ab841e8397 0xa3a277c18709dd) (w 0xd5c211428f830a 0x8360c1820c8847 0x84a107c183041d 0x60c10842138306))) (q (q (w 0x10861ab84208423 0x722212c3570849 0x13ec49641c98302 0xa360c2828c8c23) (w 0x16ca31ec4ff1261 0x60c10a45b389fe 0xf0e1aa83c2842b 0x14ca343c3551201)) (q (w 0x61449e453389f6 0x1a8e0428a74830b 0x14b20fac17b03e9 0x13dc2d7452d89e6) (w 0xebe1a683ae8b5f 0x16b20fbc17b03ed 0x5f414145ad89ee 0xa060be82808507)))) (q (q (q (w 0x158213fc17d04fd 0xd3c20a456189ea 0x10461a78410882b 0x6ba209c34f0825) (w 0xd2c1ba41af82f2 0x13960bf84e486eb 0x139a271c17f09c5 0x13cc4d6417f82fe)) (q (w 0xea61bc83a889cf 0x24da372c0831541 0x1f0c53946f386a6 0x1f0e0be89248f27) (w 0x2a3a473c1831489 0x60c5694901937e 0x24b61a68ae6924b 0x27e2498c00b13b9))) (q (q (w 0x6441604937830e 0x17762ee80008583 0x22efc5df0001 0x175c00045d58baa) (w 0x62ec80008baf 0x6322ecc6130319 0x185c0c646138c2a 0x185e30c818c8c2b)) (q (w 0xd7a0c6c61b0319 0x19a41af46198cca 0x186e33d83d886bf 0x15c21ecc67907b1) (w 0x1b1c2b846658d92 0x19e636685708cd3 0x180a2b8c6c50ae1 0x1bd41ec46038dea)))))) (q (q (q (q (q (w 0x17ee37385fa87b3 0x186a2f7c6cf0bdd 0x1a942fe461b8d9e 0x17c633085f08bfb) (w 0x18122ffc6610bfd 0x1bb435446058cc2 0x19be376866e8cc3 0x15c230fc6ed0c3d)) (q (w 0x1bbc31a45718dda 0x175637785d48c6b 0x1862309c6ef0c25 0x1b7c35546198dde) (w 0x175e36f85d68cf7 0x230ac6df0c29 0x1b2c30b40018d96 0xd7e365835e8c2f))) (q (q (w 0x177233fc6990cfd 0x1a6433545dd8d32 0x17de32a85f68cd7 0x18aa312c6550c49) (w 0x195431d462b8caa 0x177e32a85de8c77 0x320c0c1810019 0x61c00641938326)) (q (w 0x5de0bb800c830f 0x320c1c1830019 0x1e9400641918322 0x1a663b7800c8cab) (w 0x32352c7b70019 0x1d2c00646a98f7e 0x1b163dd800c8d57 0x682006c7050019)))) (q (q (q (w 0x240d04005800a 0x6863d381a08013 0x138a272c35109c9 0xd440bf44e386a2) (w 0x139627884e482ff 0x5fa271c4f109c5 0xd64275417f89e2 0x13be27c84ee8d8f)) (q (w 0x61a308c1e10c21 0x1e8c0bb418786b2 0x19561a4865482ef 0x1a620d0c8410341) (w 0x211435246998ef6 0x1aa642686a88d4b 0x1b12355c7570d55 0x1c4400646c59092))) (q (q (w 0x1b260018930801b 0x1f22365c057126d 0x14c4f842cd859a 0xdc41f746cd87e2) (w 0x1b7e0e1828c8d9f 0x612373c1111641 0x28942e441858586 0x1bb601382d08587)) (q (w 0x1bbe00480051245 0x23c237ac3210681 0x842382c5290a56 0x1c4618c8313045a) (w 0xc1424e853f0b9d 0x173e32689c91346 0x18e23a5c68f02ad 0x264c22d46398bba))))) (q (q (q (q (w 0xec41c3476f8b7a 0x1e962b587dc8f47 0x2ab23d3c56b0fbd 0x11042d047b7887e) (w 0x55c3b847bb8b36 0x210602a83c28f7f 0x127a498c3f307de 0xcbc2f049378d1e)) (q (w 0x17344b4849c927b 0xca425f811112bb 0x27760728186935b 0x1aba4fcc40315b5) (w 0x14c1084a2b8bbe 0x29561d58972948b 0x148a539c4030b39 0xdc453ac5270346))) (q (q (w 0x2a760348156951f 0x2cfa47dc27311f5 0x27c2550c60b0902 0x3ac4f84aad8386) (w 0xc8c09687ca9587 0x2b4e56583410e9a 0x126a573c65f0681 0x3243b7496992d2)) (q (w 0x2bfe347849a8edf 0xca408889690b95 0x163429e85c692d3 0xd0229ec9a30932) (w 0x256c2e54b01916e 0x2a860638aa092b7 0x602581c0c908b5 0x9cc48d4b21804e)))) (q (q (q (w 0x1dbe170876e9237 0x2c2235bc66b0d6d 0x1b02597c481018e 0x8a4360c5610cd6) (w 0x2cfe35a852c9663 0x28ac2714b598c26 0x2d7e286858c9457 0x1544f84b6188ae)) (q (w 0x2d961dd84ac96c7 0x12ac02c8b2313e1 0x2ca44f84b67894e 0x2dae2528adf16d3) (w 0x2db615d858b0b79 0x27c25b7c0390209 0xf2c4964b71940a 0x25a625f896896e7))) (q (q (w 0x27c25bac2730b1d 0x268c2e44b778262 0x2dee08384ac96f3 0x11b25bec1071675) (w 0x1b543484b7f8806 0x2b9657284989703 0x137a5c1c02908e5 0x104a5c2c65d129e)) (q (w 0x267c22b441394e2 0x2e260ec852c970f 0x12625c5c4e10b25 0xeac24c4b8d8806) (w 0x2c427484030a9e 0x2e464d185c6971f 0x15825c9c42308d1 0x2e562e385cb0452))))))) (q (q (q (q (q (q (w 0x147235fc6bf0ac1 0x7125cbc37d0a5e 0x13a45cb4b9981c6 0x2d4a5cdc607172f) (w 0x13a42a74b9d89d2 0x11740548414973f 0x106c0584ba188ae 0x2e8e3ed87d106de)) (q (w 0x2e262dc8b890b79 0x147235ac6190d6a 0x10425d2c58d09c2 0x10462c7858d015e) (w 0x2e9e2b183b70a9d 0x2e225b3c41d16cd 0x2e565ca8b8986ba 0x13525d4c8d908ad))) (q (q (w 0x172a5d5ca870256 0x254426d4bad960a 0x2c25d8c341175f 0x2e763ed8b9d06d2) (w 0x2eaa208ca710821 0x2c41e0836706d2 0x2ab42914a71883a 0x6ba5d5c5b90a4e)) (q (w 0xe8428f4bb38c46 0x2d0426d4bb58a4a 0x2ede19089769683 0x136a5dcc2b10b65) (w 0xe142384bbb8992 0xc54153828e977b 0x5525e0c319177f 0xb8415d495792ae)))) (q (q (q (w 0x9cc1458bc38f92 0x2f1e02d8314978b 0x82c5e4c1290629 0x2f3607089f09797) (w 0x12ac2ce81071309 0x2f46270858c979f 0x13725e9c28b0591 0x13341b74bd58992)) (q (w 0x189c0fa44cf899e 0xca44a34bd78c2a 0xbc0e249478992 0xa425ecc51f0a3a) (w 0x2f6e16882cf054a 0x1a1a5eec0e50386 0x158c2a74687887a 0x2f86567845a97bf))) (q (q (w 0x22be22283e1115d 0xd0a5f1c3230681 0x38c0b74be58646 0x188631081ae82df) (w 0x25da5f3c28f0621 0x283c2e54be98646 0x2fb62018b4897d7 0x552573c31b15cd)) (q (w 0xf841b74bef818a 0x2dee2588b7a97e3 0xd025f9c28b0625 0x107c2cc4bf58656) (w 0x2c5e1458b1697ef 0x2fe60bf86610bb1 0x115c24c83ab0d9d 0x2d1c5fdc99112be))))) (q (q (q (q (w 0x2ffe1bf851c97fb 0x30061f7839f070d 0x1efa601c43d11f1 0xdd2602c0690d46) (w 0x177c496867306ba 0x74024835d814a 0x116c22b84990936 0x41c5bb87be925b)) (q (w 0x1a422b8403095e 0xfbc1f88b2906e2 0x9a430986308f7f 0xe0447f847084d3) (w 0x23fe03c83f48c63 0x2dde03e807913e1 0x154c01286a31189 0x100c24c83ab07ea))) (q (q (w 0x153a603c46908e2 0x1a6c4af8c0707ce 0x2e42603c3f709ba 0x1374603869d0ab2) (w 0x19d41d74b9187ee 0x741ae46759356 0xd76024845708b6 0x301e225844111f1)) (q (w 0xfca581c47d1605 0xdfc4b9863116c6 0x302e1e384989813 0x27c2606c4cf0959) (w 0x100c2398c0f804a 0x1a6c4af8c118932 0xfcc1d583bf09b6 0x304e23a837f12e6)))) (q (q (q (w 0x116c22b801d06e9 0x30562048bfc803b 0x2e52496c4091259 0xf3c26e4b958b4a) (w 0x306602983f0982f 0x2e4260dc3bf0aae 0x282c5b04b918b4a 0x11146014b619322)) (q (w 0x304e6098c089807 0x12242388bcd0e51 0x11d45ca4c1d88ea 0x100c35986bd166e) (w 0x268c465858d0ae2 0x1a7434f84e11416 0x15fc26e8bff0d36 0x14d42808c1307ee))) (q (q (w 0x163a2b8c7e50b4a 0xb4c22a8a4114f6 0x232c2dc85bd0a06 0x136c34d869f1416) (w 0x1af61d98bde88ab 0x29ee60d863113e1 0x11d453d84011721 0x15c43ee844d08aa)) (q (w 0x1f5c3ea87e50b4a 0x2cda22ac7e30fc2 0xffc1b784171806 0x1f6c3e8897307fa) (w 0x2da22b8c4550776 0x153c2bc83bb1836 0xeec2b8844d14f7 0x2dac256445588aa)))))) (q (q (q (q (q (w 0x172a2b8c3bb11f2 0x27a45d64945928a 0x133c3f285a50f9a 0xeec1f783790ae2) (w 0x1f6c3e88c150faa 0x245a5b4c7d30fc2 0x100c0838457180a 0x2e461dd88f9095a)) (q (w 0xcac16e840d04fd 0x16342c786350646 0x138433485cb0b7a 0x1f943e6854f0b4a) (w 0x24b43ea83bb0af2 0x257c50589a31196 0x1a6c34e869f1322 0x14045b483f709b2))) (q (q (w 0x14d43f087910f9e 0x2d845a3427f8fa6 0x1f7420487e50b4a 0x1f541dd8a7a881b) (w 0x27ec13f844d081a 0x1f843eb84550fa6 0xc5cc427f8fc6 0x122460e84710e52)) (q (w 0x9c4f8440d88ea 0x25cc1f98455877a 0x16942e5463586fe 0x133c3f289e914f7) (w 0x2e325b0c7db0fa2 0x2d1c1b58b5112be 0x15401383c3038a 0x25cc52a83f3074e)))) (q (q (q (w 0x2ffc0f0840d1812 0x1f5c3f1837f0a4a 0x14942bf86350faa 0x2e9252ac37f17fe) (w 0x115c2bf8b6986e2 0x26445058bfb0b4a 0x2e362048b470fca 0x16e446dc8db09b5)) (q (w 0x12aa5cac51d0a4e 0x2d8419189e912ce 0x136c34e89a30b96 0xe0c1bc84570806) (w 0x26442d28b9506e2 0x1f545a387e50f9a 0x29543e989fb171a 0x1f4427787e30fae))) (q (q (w 0x1f7c3d287e104fe 0x236c329427f84fe 0x295606a815892cf 0x1f0a5a3cb6908ad) (w 0xeac1f84b61852a 0x2e361bb80b096d3 0x7125cac38313e1 0x1b6c2d64b99804e)) (q (w 0xf745464ba58cd6 0xef455e877087bb 0x2af605f8ac301d2 0x23e45968a7113e1) (w 0x3012538c41d0776 0x29042de4ac3820e 0x2b0c2574bdf8b46 0x29d42df4ac387ea))))) (q (q (q (q (w 0x1f24520892914eb 0x304e3e682730516 0x168c2de8bab1481 0x2b0e56183bd0b3a) (w 0x2eae15084331749 0x171a60ac3bf07e1 0x11a25d5c5cd1756 0x11841f74b8d971a)) (q (w 0x2c260ec3b30162 0xde41b78c1f887a 0x1f4427488d50d7a 0xecc1f74c218fb6) (w 0x291a612c3fd1847 0x18c43664a4787fa 0x181c1b7855507fa 0x2e3420c87db0fa2))) (q (q (w 0x2a4e1ff8a928d9b 0x2e363ea8bfd0fa5 0x1492463c8c70d4d 0xfca5fec9f1004e) (w 0x21061bf89731082 0x2f343ea8bed15b5 0x25cc1d583b50762 0x12543ef87a508ea)) (q (w 0x1f5c1b3836b183a 0x2e3c3ea4bcd84fe 0x2e3e5388b9b172e 0x210420e8c0f15b5) (w 0x25cc1f98055171e 0x10640584b8f86fe 0x2e5e3ed87d106de 0xfbc02a83ab1821)))) (q (q (q (w 0x2e5c1b4839f1206 0x1f443ed8a710faa 0x257c5c787dd0f4e 0x1f5c5e684db0d36) (w 0xaf2538c47504fe 0x3a43e482e114ea 0x2b6c05f88c10ee2 0x2af45e14a7586fe)) (q (w 0x2f143e58a750faa 0x13ac1398adb017e 0x191446585990b3a 0x1ca420c84471212) (w 0xdbc5cb86a70d3e 0xff41ff84d911ae 0x1f6c3e88a7107ee 0x11d43f1827f0fae))) (q (q (w 0xd9c1b584908e53 0x17540e7862094e3 0xf406b8929068a 0x287449187c91482) (w 0x9cc3c887cf0fa2 0x161a310c7cd017e 0xc8c12e85cd0ab2 0x188453ac7cb17ca)) (q (w 0x145428d845d0f9a 0x24c420583710706 0x14044c8849717f6 0x30145b845158fca) (w 0x1f544eb84ab020e 0x16642ce8b9d0a2a 0x11d42238445087a 0xfbc22a8930888b))))))))) (q (q (q (q (q (q (q (q (w 0xe7c61085231206 0x1f4422284910a5e 0x29c43e9827f0fb6 0x242432f87e30e52) (w 0x268c34d86a70c8a 0x11d43eb84db0d3a 0x2f9457b8342888b 0x15342c3825d0f9a)) (q (w 0xda41d38b530a92 0x127420181070162 0x1f6c1dd87d517f6 0xeac4af84750fca) (w 0x11143ee8c010f4e 0x136c353869b0cbe 0x11d413f87d70fa2 0x1242222c7290fa6))) (q (q (w 0x14ec1804455983e 0x188228ac3230b9a 0x146c15d84570152 0x1f2452083710706) (w 0x14543e5828b1826 0x167413985990f9a 0x16642758a718a02 0x179c4c889a31196)) (q (w 0x10f43ef865f0c8a 0x1a6c34e869f088e 0x136424884550d4e 0x1f4c22283f707fe) (w 0x1f5c3e884750e52 0x11163f287e304fe 0x2cdc6048419148d 0x24c222ac7db0fa2)))) (q (q (q (w 0xecc5cb472986ee 0x2d8c1f746cd8d9a 0xffc1bb863107e6 0x11543ee87a70d9a) (w 0x2e545fe83f288ab 0x2af62748c1b0d9b 0x2af41c383bb1719 0x2c420189fb0fa2)) (q (w 0x35401382cc870f 0x16fc3b888c505a6 0xfd428385970d46 0xeac1ae854f0aaa) (w 0x116c24c8371017e 0x257c465849b08ae 0x1a6c34f87d51322 0x10041fe84d91746))) (q (q (w 0x181c201838707ee 0x1e443e785350162 0x2cca058c9fb0fa6 0x16542e5819b0422) (w 0xdac53885a30b66 0x191432f87e50fbe 0x1a6c4c886a70bce 0x1a7c465869d1346)) (q (w 0x14543e542cd89b6 0x2b0c1398c1306bb 0x1543e682cd1262 0x1f7c1f983ef159a) (w 0x179c32289090fca 0x232c34e89a30d4e 0x2f7a166c4db0d3e 0xd721c3c59d05a2))))) (q (q (q (q (w 0x2fc1c382730c42 0x2b043e4435d8f9a 0x9cc28a89290f96 0xd740d1851b0b42) (w 0x115c22e80a90f9a 0x140416683710706 0x191432f87e50fbe 0x1a6c4c886a70bce)) (q (w 0x1a7c465869d1346 0x2a5c3df42cd89b6 0x100c5fd87d50836 0x1a6c4848991059a) (w 0x1f6c3e884db0d4e 0x1e9405889fb0fa6 0x172a166c0b10fbe 0x1f2c191851515e6))) (q (q (w 0xc6c4d98aac8b2b 0x168c2de85cb1482 0x1f742ca8c130b3a 0x2cca2cac7cd0ad6) (w 0x17343518027118a 0x12641d5853907ea 0x100c20d85970faa 0x1f7428e85230b2a)) (q (w 0x1f222cac7cd0ad6 0x9cc494851515d2 0xd740d1851b0f76 0x117422b80a90806) (w 0x15fc2ca83710706 0xff41b784010f9a 0x191432f87d10fb6 0x257c4c886a70bce)))) (q (q (q (w 0x1a7c465869d1346 0x136434d856b0fba 0x2c43ef82cd07ee 0x2a64fd87d30fca) (w 0x2c6274852f14fd 0x3543e58a1f0f91 0x1dc2166c159123a 0x2d4c2a682cd0d46)) (q (w 0x2fec24e8403020e 0x1a41d583bb0faa 0x257c3ed83f307de 0x167431e82ca859b) (w 0x2f2c491435d8516 0xd041c3831b13d2 0x1f441ae8a410396 0x2fc2018a750f9a))) (q (q (w 0xe841bd845d08ae 0x1f9405882cd06e2 0x1f344c883ff06d2 0xfbc0118b628163) (w 0xde41d4852307e6 0x1f7c2b587dd0a5e 0x24244d188cb0162 0x1a6c34e869f0cbe)) (q (w 0x27ec3e984db0d4e 0x111422a80a907fe 0x2a63f1827f0fae 0x24b2058c8db0b7d) (w 0x136c34d899112be 0xb363a5849a84ff 0x137a1aec2730b25 0xfdc46e438788f6)))))) (q (q (q (q (q (w 0x14c420643a98b72 0x10361bf8bff0a4a 0xfd2222c3711299 0x26445c844558706) (w 0x137c353869b1212 0x12c42b883f70fae 0x159410645158152 0x14522cac54f0aae)) (q (w 0xdbc20b87d313f6 0x15c447c83fd07fe 0x1f5425887db0fa2 0x15c63eb80a9096e) (w 0x1f8c31a85a50751 0xdfc5ff85250a4e 0x2a425b87d50f4a 0x1f4c3ef87e50fae))) (q (q (w 0x1e9420687e28753 0x1f7c3eb87d30752 0x16e41c986b48753 0x103634d86e109be) (w 0xe0c20189d713e1 0x16e4293851d168e 0x1efc1de86cc8c0f 0x1ba44a784df07ee)) (q (w 0x12dc3ea84b10c0e 0x10345058991116a 0x130426285010b4a 0x1f643e787d70152) (w 0x1f4427783a90fc6 0x1e943f087e50ae2 0x27ec3f285710fbe 0x15c427783a908a2)))) (q (q (q (w 0x1f943f087d70fa2 0x15c635181648753 0x9405f894d11e9 0x1dc44f883811532) (w 0x275c2558107024e 0x12c45b3841d08ea 0x1f541d484c90e9a 0x1f5c05487e5096e)) (q (w 0x18860e18b4a8c0f 0x18d60e183830a45 0xffc2978b4f0a45 0x106c4f8836f0706) (w 0x12b425583bd0762 0x2f3a35ac7db0fa2 0x1f8c20685a30b86 0x301430488b50c9a))) (q (q (w 0x1f3c3ec83f316d6 0x4b43e581070a02 0x1ad409589f10706 0x1d341d484c1098a) (w 0x1f9425b87d50992 0x103605484b10fae 0x18dc18182950501 0x1f34000832315a6)) (q (w 0x24242f3815700d6 0x1a9c06a80cd0cbe 0x100426f88f50e0e 0x1dc4007840d07ee) (w 0x4ac09387cb13e2 0x1f3c35a8107025a 0x181c3e985890f22 0x1f54264874d0752))))) (q (q (q (q (w 0x12c43eb87e5096e 0x14543d343a98152 0x181c3e983a90fba 0x1f5c3f284b70faa) (w 0x1f5c30389fb0152 0xea621e84228153 0x153c2a883bf0419 0x14565ab84de881b)) (q (w 0xdba303c1db0389 0x14dc2e446b587c6 0x1c1e204845a8d9b 0x25fa3a5c40908ad) (w 0x248c18947918b4a 0x12644e5845e8f4b 0x1efe4b183048f4f 0xaf23e5c0c50c81))) (q (q (w 0x13245d647d18c8a 0x1f66088849a8faf 0x13aa3edc02b0301 0x13ae10382590382) (w 0x11c23eec5a512b5 0x26744bb47df8702 0x13741fb83f30702 0x253c3f988010992)) (q (w 0x136a3f2c3430cba 0xfdc1f98381133a 0x1fcc40084c909ba 0xc6c18a87e691bb) (w 0x256e25b8800925b 0x258e18a831b12ee 0x27a62aa857b04ad 0x116c3f7846707e9)))) (q (q (q (w 0x12c426d869b1322 0x2fc25784ad0806 0x27c61de813102ca 0x2fa24fdc0850f2d) (w 0x1f9c4008a41896e 0x16c12b825d12c6 0x29d6104855494e3 0x1fe42b587fb0af2)) (q (w 0xdc456887ef06fe 0x29c41f883f507ee 0x27c43f88165017e 0xc8412e897694ff) (w 0x1d3c3f382570972 0x29fc091812f00ae 0x1ff253fc9f10fe2 0x12dc2bc827f173e))) (q (q (w 0x2a2440083f10fde 0x15bc3fd87f9077e 0x1fc453f87c90ada 0x1e543f589fb13e2) (w 0x231c26f49f18f2e 0x28c4b84a7f85d6 0x88c07c8435053a 0x5140a1849b03a6)) (q (w 0x18144af83410686 0xc84353869b0cbe 0xa761fb8ade81f3 0x12e44f880f909ba) (w 0x4c43a787e70fe2 0x1e540838123025e 0x18724b8c7970fea 0x74c11183d1086a))))))) (q (q (q (q (q (q (w 0x24b21e8c1450286 0x1fa221ac34317ca 0x12b43f8461d84c6 0x2c72496c4b1096e) (w 0x16743fe4a978992 0xcc42648976955b 0x27ee04589fa957b 0x2b2c561c2eb0ffd)) (q (w 0x132426d86a70cbe 0x5a4395874f0fd2 0x3743954ad382d6 0x2bce103831895d3) (w 0x2f9257bc3210685 0x2ba258ec4b712a6 0x2ba63ff899d0912 0x1732599c4e90aad))) (q (q (w 0x7ac12b4b478652 0x10f44814b57860a 0x2d8e54c838108e2 0x20025b3c40107e5) (w 0x2d8c3f7847d15a6 0x5ac39587f70fda 0x2b4a5b5c9fb0fe6 0x1cac40087ff0912)) (q (w 0x5745b54ad382d6 0x1fa43f989710e12 0x1fdc3f68b6296d7 0x25c40ae899d13f6) (w 0x99c14c87c296e3 0x2fa42e5830304ca 0x102c20488010646 0x1fd409287e715c6)))) (q (q (q (w 0x1a9c2f38b6b020e 0x2dc426d869d1346 0x17442f980b2971b 0x102c20287d70546) (w 0x51402f814315c6 0xcc426d86a70c0a 0x1d3c0ba80f51002 0x1e543f587ef171a)) (q (w 0x3c5b58093020e 0x1fb45b18b7112e2 0x25c40ae89fb0fee 0x23ac46e405f92b6) (w 0x1f2412b81eb060a 0xc843f2825d0c3a 0x4cc09387e70e9e 0x27ec4b8805f0fe2))) (q (q (w 0x1fcc3f48b6b020e 0x2ce58c8be480bf 0x50e2d185a51559 0xeb4030855f07b1) (w 0xd7c30b8415097a 0x17cc2fa867d0ba2 0x10bc05185a5016a 0x116c2de838f0546)) (q (w 0x232c17680fd01f6 0x1a7434f85ff1322 0x137c56886a70d36 0x1ffc175894d08fa) (w 0x24c0ba813f1002 0x2fc3fa87950fd6 0x1fbc016800f0fd2 0x59406c872b01ce))))) (q (q (q (q (w 0xd1a030c9fb00be 0x2b4c38440a385d6 0xc62030c7f300c2 0x2ba44f842ed8416) (w 0x1fa44fd805f02ca 0x1ffa02fc7f300c2 0xeec3f840618b4a 0x1e420083f0871f)) (q (w 0xf6604383f0875b 0x101624482eb1761 0x1fea205c56f0ff1 0xfdc594442f8ada) (w 0x2ca23f2c4dd0c3b 0x24240ab8ab30802 0x237602f87730d4e 0x122439580e10fbd))) (q (q (w 0x137c23a87ff133a 0x187608388dd0c3a 0x187449688dd0fc9 0x44c08b85de91bb) (w 0x1fc4606874e929b 0x1fdc3f681190216 0x133a085c05f0ee6 0x56425680691166)) (q (w 0x42405287f10e9e 0x1dcc3fb87ed022a 0xffc594410980be 0x25c61728bf492b7) (w 0xcac1a0829f0b95 0x97c13085d8853f 0x176417487fe93e3 0x27c41a18345065e)))) (q (q (q (w 0x256c08585d1053e 0x197c48489a30212 0x23743f286a70d3a 0x1fac3e4861d125a) (w 0x42600787f50f2a 0x42e1918a3d17c9 0xe3e25b838f1259 0x1cc0ac801b0491)) (q (w 0x17643e4861d8ba2 0x7ac1038119022a 0xa7c24e832f05d2 0x268c1a18345086a) (w 0x197c317890912be 0x1a9c34d869d0fce 0x1e543f584dd163a 0x1ffc02f87730fea))) (q (q (w 0x45430e85d8886b 0x127419782e90232 0x268c1a18345053e 0x197c317890912be) (w 0x1876353869b0d3a 0x11d44ce86310f2d 0x187410387c88c5f 0x1fd43ca87eb03d6)) (q (w 0x1f9c4b1805f0ee6 0x18bc4bb84db0646 0xe3c3ff843507ee 0xeec3f883bf0756) (w 0x17440078922871f 0x17340e982250bb2 0xc5418c831b0682 0x1fd43ca87eb0fda)))))) (q (q (q (q (q (w 0x197c34e89a3053e 0x235c23644358d4e 0x34c06187ef0e56 0x17440398159017e) (w 0x10d410387c913e2 0x1fdc3f6838f053e 0xecc3fa87950fd6 0x1a9c484865f077e)) (q (w 0x464083869d1346 0x1f9c24c8403022a 0x257c1d58add0236 0x1dcc1dd87f10d36) (w 0x30e40087e900be 0x137426d83f70c5d 0x10d62a6825a871f 0x187608a81190bb9))) (q (q (w 0xd02317c4b9176d 0x632171c31d05c6 0xc6246ec25f04c2 0x256e18a892d854e) (w 0x258e3fd856b0ff1 0x1e5a4fdc57d07e5 0x1632556c7f70012 0x2343cb4ab38b4a)) (q (w 0x2c662b687c915a7 0xfbc02a83bb0ff6 0x1fb425b87f11206 0xe8c1cf83690fee) (w 0x30c26c4b6b9002 0x9c127860696e3 0x161c2a483ee8c0f 0x1fe4291851d0c0e)))) (q (q (q (w 0xe7c1d383a307e6 0x240c04387968a93 0x1fec2b687c90382 0x1fdc3f685230a92) (w 0x1fe41cf83a706d2 0xfbc06184da8a93 0x2dac1d1839f08ea 0x1fcc2a4856b0ff6)) (q (w 0xfbc02a8b188a93 0x2b8a58cc7fb07e6 0x145564b6b8972 0x2e3e0838304971b) (w 0x10f42cc4b918956 0x12dc13f4b95888e 0x12dc061838e972f 0x2ac43f888010fe6))) (q (q (w 0xe3e58c83ef077e 0x29ea58cc4e11565 0x81c18a4b9b8646 0x2e8e2748b94973b) (w 0x270c353890b0fcd 0x1fcc1fb857909be 0x4244624bc380d2 0x15e42aa88010fd2)) (q (w 0x1dcc1fa8bc30802 0x12dc5b841098fe6 0x1fcc08483f71002 0x42602f838f08ea) (w 0xe3c2a48c031269 0x230249ac7ed0fee 0x1fc255ac409156a 0x16e2084c9350212))))) (q (q (q (q (w 0x147429387ff0b4a 0x1fe43f687fd09de 0xc1a49ac7fb0ad6 0x151608d8aed0a8a) (w 0x2dc628b858304b1 0x2ab45e1c26b04ad 0x2dc429181c1124a 0x24964e887f70fda)) (q (w 0xa24492808715a5 0x167413985450fce 0x15b43e48935172a 0x10f4223856b0ff2) (w 0x1fdc2a483fd06de 0x200425b85e70fda 0x1a6c4af869f1196 0x1fcc1fb84df0d4e))) (q (q (w 0x11d408487fb071e 0x197c18d80a2924b 0x1fa435381510ffe 0x97426f872b02ea) (w 0x13c0b282570202 0x2a8c1e1805900b6 0x125c49287731296 0x1f2445783f708ea)) (q (w 0x11243f984010ada 0x4243fd83fd06de 0x1fb43fb8549071e 0x7045b885228147) (w 0x2b3425383e90f2e 0x112449a88008893 0x1a7c465856d0f92 0xfdc3f9847509be)))) (q (q (q (w 0x10f405187f10ffe 0x1fe42a483fd06de 0x22bc08487fb0ad6 0xe3e3f687f7071e) (w 0xef4224c08707e9 0x1f2405187f1071e 0x28e08487fb0ada 0xff41b7843d13ad)) (q (w 0x21c1f888af0a92 0x1552084c7ed0fee 0x161412b438f87c6 0x1ff45788544924b) (w 0x257c0b2874b0ee6 0x1a6c05f85e71322 0x12dc26c89a10d4e 0x28c1b884751002))) (q (q (w 0x151621e844707ee 0x24d63fe8acf0e95 0x15c3fd85450fcd 0x1fbc4928209040a) (w 0x1fc404380a306fe 0x15241fe836f0fe6 0x96a2a2c7ed0fee 0x8244a5ca650392)) (q (w 0x1fe42b587fb155b 0x21c00183f10a8a 0x29c43f941098212 0x1fc402c84750fd2) (w 0x4260438109077a 0x1a1436980610b19 0x300c3f8874b0812 0x158c3fe836f1002)))))))) (q (q (q (q (q (q (q (w 0x306c2aa84e109d2 0xdc42a487f70fda 0xdfc3f787fb077e 0x15b42b780a30ff2) (w 0x306423a81090f92 0x1f242b687fb077e 0x2e8c49a45458212 0x1fe4051837108ea)) (q (w 0x1fcc1b78c030fe2 0x1fbc2a283f707fa 0x15bc3fd87f906fe 0x1fb408487c90ada) (w 0x42605185490fee 0x136a26cc4b709b1 0xbc12d4545896e 0x2ca42c28258926b))) (q (q (w 0x13b2538c029005e 0x29c43cb4acd8b12 0x200425b84db0186 0x1d2c5d187fc8187) (w 0x1fe41bf87ef0922 0x264406187c90ade 0x200425b84db0d36 0x28c1b8854908ea)) (q (w 0xe043cb40c38212 0x30c3f88c030922 0x1fcc08480a30a92 0x124629d85c88187) (w 0x1e5a2a4c5a51289 0x1fec2b587f90706 0x28e08480a30186 0x30e03480c713a9)))) (q (q (q (w 0x147a084c27104b1 0xc8c3c847c9836a 0x275604783f2928b 0xf0a538c43d083d) (w 0x272c22b4acf87b6 0x1fdc5c64ad3893e 0x2dc60f081c895e3 0x1e5a5c6c1b504a5)) (q (w 0x1f41f94bc595be 0x1442544bcd8702 0xef41f783f5115e 0x2fa61ff83ee97bf) (w 0x28c25f6c7db08e1 0x147429285270346 0x28f651e834297eb 0x8c45fdc2a70675))) (q (q (w 0x96c162831897fb 0x260e4c183449803 0x1eca602c3a908e1 0x2a044914c0981ce) (w 0x12b421f8bf0981f 0x30461ce8bf1895e 0x16842cc82ab0519 0x2b3e56783f29827)) (q (w 0x1a1c2384c1d9546 0x2a64551868787e6 0x10742d04c1f8702 0x166415585a09843) (w 0xa342d04c27883a 0x2f02613c41d184e 0x6fc1674c29840a 0x60c0c0825a9857))))) (q (q (q (q (w 0xd4c1aa8aa2985b 0x23c0738c1e985f 0xdfc02d894a983f 0x260a618c3f307e2) (w 0x7840e2498385b6 0x11c2619c51d0a4a 0x30d61c08a99087a 0x149226ac3e509a9)) (q (w 0x30441f84c3786fe 0xdfc6194c1187ea 0x30ee1dd85569873 0x65c0ee82910595) (w 0x164261ecbdb038e 0x9ec2c84a099412 0x30fe2ac85548b23 0x2222620c27b0571))) (q (q (w 0x310e27c84fb17fe 0xdfc544868715b5 0x10f423089028d0f 0x31161bf852288c3) (w 0x11c202ec14d00b9 0xae20a6c3a70742 0x1492623c65712fa 0x11c2624c0270052)) (q (w 0x24cc394437d86fa 0x98c5f2472986ce 0x312e07289489267 0x12b261fc1eb187d) (w 0x31365ad8421087e 0x5d2627c00301e1 0x2da2628c093027e 0x3944914b6987ee)))) (q (q (q (w 0x1722629c2cf0592 0x10fc2104a15942a 0x6ae0d5887c98ab 0x29aa62bc16b0e2d) (w 0xc941804a6b86f6 0x22c5024c5984ea 0x31762d2887698b7 0x317e2a883df0aad)) (q (w 0x116a0d5c1ab0fe5 0xcc43ae4c6181aa 0x31962b2855098c7 0x3543204c678402) (w 0x31a62ee86288c83 0x224400480050d51 0x60c0c0825298d7 0x31b60d08009000a))) (q (q (w 0x95c12980511641 0x31be09783149643 0x1a62638cb210629 0x31ce3c280050012) (w 0x1e7a50aca150b75 0x20a40fc8205000a 0x14004879e98eb 0x9ac5904c779052)) (q (w 0x6f406f82d098f3 0x166c3dd863c98f7 0x20c044819298fb 0x10242d2896898ff) (w 0x236e46d85bc92d3 0x1d4a640c3830061 0x13a42924c8382ce 0x321e274851e990b)))))) (q (q (q (q (q (w 0x94a644c2ad0621 0x107a645c1e303ba 0x7f451a4c8d887e 0x298c18a4c8f84b6) (w 0xa946444c9183f2 0x12dc25c876a9913 0x203409787b29927 0x1da42448722992b)) (q (w 0x21d42448736992f 0x5360a685329933 0x326e40684b90ea1 0x39c64ec08902c9) (w 0x32862d288da993f 0xb42651c0e9136d 0x12dc5714ca5837a 0x32a60a88174994f))) (q (q (w 0x324c3ad84c910ed 0x1c842d2871c9927 0x236646c87069957 0x29ca656c2070aad) (w 0x324c5004a738b46 0x32be0e082589403 0x311c19f4cb19892 0x940158258988f)) (q (w 0x31ca65ac9231967 0x155265bc26f04d6 0x15bc3b84cb98aca 0x6fc3c34cbb8f0e) (w 0x32f62b6856b0152 0x84a65fc1fd18c9 0x322c660c25900a6 0x7760f181dd032a)))) (q (q (q (w 0x4da661c7bb06dd 0x15ac3c44cc580b2 0x332609684aa998f 0x2352665c4b70efd) (w 0xa32666c3a7073e 0x306c34c4ccf8372 0x13a41d98b9f07c6 0x12dc23d8ba899a3)) (q (w 0x106c3bf878f0f02 0x147a5d4c77d0806 0x27046398531199e 0x1dec5cf8557045e) (w 0xefc34c4ccf89d2 0x2ea42cc85b1199e 0x1e34668836f0f76 0x1dec1bf838306f2))) (q (q (w 0x2ea61b884e90f0a 0xdba3b7c4810edd 0x1eec667c5630a5e 0x2e7c6198c73050e) (w 0xc02d82090406 0x14940f087850ef6 0x80e5d488d509d2 0xa2434c81c10419)) (q (w 0x30941b74cd18b36 0x23543c2877b0a5e 0x80c0cd8cd10b62 0x33462748ba90a4a) (w 0x16ca36fc6df0d31 0x1b7c669c59b0f76 0x334463982010406 0x2354274852503c2))))) (q (q (q (q (w 0x3245fa42039752 0x1e04392847b05c2 0x30cc0158023020a 0x1b7e3be87730a4a) (w 0x1a64027805902a1 0x26b43a386df0382 0x1dd420c841b0efe 0xa9c15282a90b32)) (q (w 0x1eec2d882870512 0x1e3463987b71746 0x1dec3c78c65199e 0x235429281e10f0a) (w 0x15642ab83ab1752 0x80e27482030aa2 0x1e9a36fc3bb07e1 0x6f401849ad8812))) (q (q (w 0x1ce2018c08901ca 0x220a5d4c47b0902 0x333e5d4874308fa 0x334642c84890e69) (w 0x60266ac4890e49 0x33444324cd78262 0x26dc4a44cd9999e 0x1d0423e888099b7)) (q (w 0x337e029825299bb 0x30c2670c2910591 0x82449c4c31810e 0x337e66f82589273) (w 0x2492671c2030f15 0x22ca492cadf00ae 0x27d2672c3670786 0x30bc0c049f58106)))) (q (q (q (w 0xc54102892299cf 0x12ac5004ce98626 0x18ac33b4ceb8962 0x25ae190896a8cef) (w 0x1f6a277c35909dd 0x118c53847db86ae 0x2dde0408b7694e3 0x3342625c0e91895)) (q (w 0xd541ee4ba99752 0x33460fe8cb887bb 0x1b2a652c0eb1949 0x27cc5a946cb89f2) (w 0x104e1a7841296a7 0x19d25d2c4f71749 0xc6184675869a 0x2fc65378bf09863))) (q (q (w 0x1e8a230c35708c1 0x2c5ef47a386ce 0x2d8e0038b6297bf 0x1bba382c4f30e09) (w 0x1c27546ef8342 0x30760478c1c89d7 0x1d207cc11101f1 0x2e0a03ac5d70bda)) (q (w 0x6f45ed45ed804a 0x33b600181369707 0x12aa677c33117d5 0xc09d4cf18962) (w 0x33d61dd8c1099e7 0x1466017851916e1 0x2a8a67bc00b0f3d 0xb2a2e9ca910ba6))))))) (q (q (q (q (q (q (w 0x941674cf9854e 0x31dc0fd819099f7 0x2b4267bccf7050e 0x16c5194cfd817e) (w 0xdc41d58ad299ff 0x15c5904ad387e2 0x184c32382ee9a03 0x191e2d287d685df)) (q (w 0x165c2264d038652 0x341e0458a6a9a0b 0x314c684c1bd0301 0x342e0728c2c98a7) (w 0x343604680870d31 0x28b2687c02d1245 0x243c94d11811a 0x28ca689c895000a))) (q (q (w 0x304268ac003077e 0xdc45684d17877a 0x219a68dc8251a33 0x20ca68ec8630b4a) (w 0x15f42a74d1f896e 0x348e0fe82529a43 0xfca2b4c3df0ad1 0xb2a308c2590c22)) (q (w 0xa2c63e4d2581c6 0x34a6204858c9a4f 0x225444885a51131 0x25b42d28c6a9a57) (w 0x34ac00280090f26 0x1400481869a5b 0xa143774d2f89f2 0x1d9c25f88729a63)))) (q (q (q (w 0x115604684549a67 0xfca69ac20718e1 0x10742cc4d37805e 0x34ee20e8b229a73) (w 0xc5269ec3c116b5 0x95a69fcd310672 0x34fc18c4d4184e2 0xcdc142830e9a7f)) (q (w 0x350e01682ce861f 0xa2c5e9802b0595 0x6dc69882ca9a8b 0x14434c4d478056) (w 0x26fc1cf8a8c9a93 0x29da546c46d08e6 0x9c67d4a7786e2 0xc640288a6299f7))) (q (q (w 0x35360de825a9a97 0xc42187c129061d 0x946a44d4b9a96 0x353e07187249a93) (w 0xb226a8c2330aa1 0x100c6784d53837e 0xb3c0dc8d3099e3 0x29cc2e54d558596)) (q (w 0x152426d4a738936 0x1e2c10187889aaf 0x12040648a308407 0x9ec15d4a3185c2) (w 0x32246458d2e9ab3 0x343e68782c89917 0x1c9a5a6cb4d15d5 0x28241834d5b81ca))))) (q (q (q (q (w 0x12b425381070806 0x23c60eb88f09413 0x223400480050d89 0x357e00281829abb) (w 0x35862b7856d1135 0x35726b1c10d0eb5 0x1b543054d658ad6 0x20526b3c58f0dab)) (q (w 0x46c6b14d698ada 0x35ae2b588129ac7 0x22226b6c56f0d49 0x7ac1294d6f8ade) (w 0x31439a4d718346 0x143d94d7381aa 0x46c3a34d758012 0x43c3a84d778222))) (q (q (w 0x1cac06387ee9af3 0x21ec6ba4d739ae6 0x2400286a49aeb 0x1bc48e4d7b9112) (w 0x2a5454684aa9afb 0xe9c4ba4d7f883a 0xef449143a18742 0xf742258d3b0b3a)) (q (w 0x29bc54383a106de 0xe8620e84ab152a 0xaf21d3c2630685 0x341418c43dd81aa) (w 0x2d6c09a820b0aae 0x3416200858692eb 0x15426c0c2db0681 0x351c1674d838af6)))) (q (q (q (w 0x1eec2a682569b0b 0xfcc1fa8a470b0a 0x11c0fa4d87811a 0x60a6c4c3010606) (w 0x1bc4f74d8b81c2 0x10242c84d8d84c6 0x16b431d86dc8b23 0x2d4a2d6c2990502)) (q (w 0x363e1ac835706ca 0x2a6a6c8c28b0b39 0x1efc24e4a9b8336 0x364e53280a88f7f) (w 0x1f4a6cac1b304b1 0x1bc0ab4d978ada 0x18442a58d049b33 0x1004040825707e2))) (q (q (w 0x168c2cd8d1c8a97 0x152c389461184e6 0x341612e882104ce 0x2fe62d285ab17f1) (w 0xc6c1918d351011 0x366e4108867106e 0x253c33583f909b9 0x172c17286f9031a)) (q (w 0x3676243848317d6 0x6342e4895912e1 0x3674262866b0d82 0x152c389826517f2) (w 0x219c3d4885b106a 0x218412e8d9b1042 0x219442c84870906 0x17341128bf89b3b)))))) (q (q (q (q (q (w 0x34146ce4d9f8b96 0x3416430856f0fa6 0x219429582e9029d 0x367612e8d9b1042) (w 0x367c6d0c4c10cd5 0xfe41fd89a3031a 0x25fc28a86e305ca 0x1c4c1328bf90b72)) (q (w 0x216c41a85030a96 0x219c42c88650f52 0x367412e8d9b1042 0x3414430856f0fa6) (w 0xa1c62387ee8dc7 0x168c68e859b04e6 0x196c465850f0b76 0x14ac1748c6d067e))) (q (q (w 0x2194270885d039a 0x13142af85cc9a0b 0x2fe40bf86ad0cd6 0x5fe24384830b4a) (w 0x153c6cec3bb10ad 0x172c6cfc559096e 0x268c0bf8da38b92 0x216c41a83430cb2)) (q (w 0x219c42c88650f52 0x13844308d9b1042 0x1b8c4108d9b1a0a 0x341643084e1197e) (w 0x2aa425b8aed11ed 0x195c4af86df10ae 0x20241d58be50216 0x7ac12682070a9e)))) (q (q (q (w 0x34146c1857b0b0a 0x216443084e119b2 0x23de371882110ce 0xfdc473c8e70dbd) (w 0xeec26f8557095a 0x12dc32e8857129e 0x20dc4bb83430962 0x208455e8759197e)) (q (w 0x2aa66cd886710b2 0x153c4048a411b39 0x2aa46c1857b040e 0x216443084e111ee) (w 0x1b8e371882110ce 0xa0c4be80a70579 0x23de19f8c470cae 0x23dc139829319a5))) (q (q (w 0xcac49e4aa9988e 0x1b8c2b787d2927b 0x16fc466833e8dc7 0x81c6c18c70867f) (w 0x20dc18d83231012 0x168c5758d1c919b 0x1b8e2b586e29a0b 0x19b26cecadd1b39)) (q (w 0x155a6d2c4c50982 0x82c56a4da78782 0x24445e98cd30fb6 0x349c575828b1582) (w 0x36862628da09223 0x169453d8d9f0b91 0x73414387aa9b3f 0x319449485e10fde))))) (q (q (q (q (w 0xc040f5824303da 0x168c2d5859b04e6 0x368c19187a910b6 0x21943328d9f10c6) (w 0x19644be864b1346 0x1abc43084e10cae 0x216437184e30cf6 0x36a64048be50646)) (q (w 0x266468e85a51551 0x68c0df85c90fde 0x360c12988650ab2 0x217c27082070aa2) (w 0x138c357863b10c2 0x2aa66d482f90dc6 0x147c0bf8527067d 0x266447b81a3034a))) (q (q (w 0x20d42d58d050fde 0x217c27087a910b6 0x1b8c27186af0c76 0x1f4c6d482f910b2) (w 0x367c6d188651552 0x216443084e110ca 0x2ed20bfc6591346 0x106c47b836f0346)) (q (w 0x34142cc87ef1332 0x20dc42e85a30b56 0xbe4371885f09c2 0x171a19fc86510c6) (w 0x121c6d0866b182e 0x216c41a85bd0906 0x24a247bc86510b2 0x166c3f78273034a)))) (q (w 0x23dc2d18d1d1a0a 0x25f4356886505d2 0x232c32c89a30cae 0x1f4c32e894f0cb6) (w 0x21846d484e1119a 0x1abc42d832f0bc2 0xcac3d486e309c6 0x17f82fe))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(14,103375185313602399407587400),(24,7305734908138730094727),(46,66800604784012299213062283),(47,12215115830),(48,819723859510845494),(58,163421989087055435124835434502),(81,14564114486),(84,1425454),(88,4464580493531446706232),(89,37782916774043986845720624),(92,4464634531777360658457),(97,5276165169681594048537),(124,7159938205905548295122350609023005),(132,96218408689806),(133,4611978784841981575194),(161,63475320946320323218677814),(163,207262304403512),(165,1058470720290775182),(166,1049465171444301974),(167,4464580488581832212536),(183,968374535803076759),(187,9262120995),(191,794822187364726973565571178544),(192,106663836205190),(193,106664104640646),(194,102266997989527),(195,15234842758),(198,14905419600110310195234),(199,106663970422918),(200,106664238858374),(201,106664775729286),(208,107214464712872),(213,1035927976296177703),(215,10847144907794660253702),(226,819750800968704134),(227,1035923583082487942),(228,1035927981128999046),(229,1035927981531652230),(238,1053944579802652841),(250,10994736874783114616842),(251,10994736881380184383498),(257,1040418382992457758),(262,837765199746654346),(263,1053944579064430763),(264,1053937981860438154),(265,1053944578930204810),(266,1053944579064422538),(308,247603725700719154157431570448),(319,19109802627395240610011181250073083938),(320,11289920813158069854226),(321,11289920815357093109778),(326,102266796671155),(327,133053122248883),(328,133053390684339),(334,10403012689),(335,14020966716625669070901),(352,480377561656164984347566645382),(353,1418702609883955260),(358,3394610782210705539086),(369,1441187618846318617),(374,1058448728715903115),(375,2028399433919380983149711151349784),(391,6899906541816393212043),(415,27953661036868362605215426924227720415351734239280),(430,1666430276136091730),(431,14794739153262386675778),(442,1468229558448218118),(446,1040450275608436886),(451,1585333595798167632),(455,1058460825156141226),(464,8966167083895043580058),(466,127007620407462),(467,1441187618913378321),(468,133055538471123),(470,13557178507),(471,1486246156249423882),(481,1053962173263995018),(488,25942769225122153660684405521167855167062856146970),(492,114362766712971),(494,11437373169657520111647),(514,4464548965583463874585),(517,126456051449903),(518,8707921672960638042284),(520,503637179181652529255754080857739783372866),(521,282280555275775397087943393298),(522,12470512453668838203410),(527,119861130461395),(528,133055269994707),(529,133055538430163),(530,133055538446547),(535,128655074705455),(538,8670992143371077992590),(546,9530122311),(548,111063963394187),(550,16242229475),(554,127007150432391),(560,1026940026482221198),(584,14020088509751536091179),(585,37783396497493888617611320),(613,2028478672963555933725056765018140),(615,8412710713539151020189),(616,14832844956),(617,1418702609883824188),(618,130306960687260),(620,12987070831177367224400),(625,194620672491619),(626,194621209362531),(627,1621353595046060072),(629,68613440138143526198296711),(630,133056142303399),(631,16242262243),(650,4464634540575601393744),(652,128106460790951),(662,1621353597059530792),(665,128108541313192),(670,69293514628534381390676508779802746962),(674,1585335794821455960),(676,13023964332520536506428),(677,129204428857489),(688,1639370194860736556),(691,127557107581101),(692,130307833028780),(696,87421510402094),(712,111829918476942290041921591),(714,8670987639222433071242),(726,36272091640008663909163026),(727,13724936101522781667380),(729,16443408564),(743,8458074324795364698291946002014234),(744,14351864145614343323654),(745,8486466155289070788742),(746,14499438098204019736582),(747,14647012050793696149510),(748,14315123789751604543522),(749,2312442300355490579888528234397714),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(753,3449143),(754,3514655),(755,3547451),(756,37782916774058281973399612),(758,118211594018951),(759,3481873),(760,3547409),(763,3350805),(765,3449113),(766,3514649),(767,3547417),(769,3416349),(770,3547421),(771,100067437764751),(775,2810177),(776,8338892158165280538675),(777,14499591230488700059682),(778,14647165183078376472610),(779,14794739135668052885538),(780,14499591248083033849922),(781,128452353245149422426865676),(782,122407096840658888262115334),(783,3186983),(784,127008761110663),(786,3350823),(789,3350827),(790,3383599),(791,29319808829428677921341469),(792,118761685909639),(793,3186995),(794,127558852468871),(796,11326598117525976858630),(797,3350835),(798,16443408569),(800,3209985700644520189966),(802,3547447),(803,37783396492990288788684829),(805,3383611),(806,3416379),(809,13872496542762679066649),(810,9262121027),(815,3547457),(816,3187043),(817,2028448957264014187361744988487686),(818,217710416674862),(819,1044962122311065775),(820,215511393419310),(821,14942313105852063088706),(822,15052993570294320398402),(823,3187015),(826,32040223946946570214768650),(827,2711851),(828,224307486441518),(829,3252579),(830,3187027),(831,3318099),(833,1860035030454681622),(835,1040456872677785742),(836,3514711),(838,2842945),(839,2842911),(841,3514715),(843,176473696813070),(844,86870680715294),(849,10671480878),(850,126453099315302),(852,133050169081970),(853,85771169087516),(856,3383655),(858,8744783628215627874498),(859,13318999627365622546498),(861,3383659),(862,15772434637),(863,1783485382936592428),(864,269902968788159846498022473772),(866,128652122570858),(867,15705358563),(868,7896143322233626288267),(869,1090000867430719627),(870,14020088509751536410684),(871,13960298567),(872,37783212025546802511446066),(873,3416435),(874,3039519),(879,129207314808974),(881,117654657196118),(882,1058442130840871051),(883,11585118278274758623261),(886,824256598411174023),(887,1026919683100868776),(889,125358554357959),(890,1441187618846343197),(894,1711502556964552764),(898,2454431560583041301546289728946210),(899,12618090910408166268950),(904,8633918497494601515146),(915,83572145831960),(916,1053962174002176150),(921,16616688732438838669006218255830958086),(933,12618090910408166268998),(951,4464634531228745654297),(968,37783396492985339442855992),(969,9262121080),(971,100064820248630),(973,102263843504186),(975,9262121024),(977,8486488679886492377282),(978,7158183480143924772998),(979,27808651550416138681237526),(981,963869287847886934),(983,119856029548634),(985,9262121056),(987,133605831188693),(989,133605831123122),(991,27808651491857247890653210),(993,282280554095039643588122443794),(995,98967590600828),(996,1044962122311000233),(997,2066283061724846432270),(1000,1950089428668301334),(1003,4612208489316382900253),(1004,12765561280206010277917),(1005,116009685147786),(1006,37783396492987538466111536),(1007,118761685434503),(1010,1585378128569311324),(1056,8634116677871190278348),(1111,1026942225639678146),(1112,13557153873),(1113,13557637262),(1114,3383583),(1115,2629919),(1116,176473696845846),(1117,126454038577241),(1118,11437373169657520209951),(1119,157784281153584),(1120,1288079525166702614),(1121,10552519497145815859222),(1122,6420237140058287759494),(1123,194068164837424),(1124,157784281120816),(1125,3449209),(1126,581900130668931617958685843517),(1127,1445722008624889912),(1128,4464634540573453647920),(1129,837722313356206107),(1130,1094503917638443206),(1131,8412692696941886718105),(1132,34760196396652087829258262),(1133,4464634536726975152184),(1134,122105197422654854925770786),(1135,4464634536726706651192),(1136,2892063),(1137,194065882857486),(1138,3088695),(1139,581898014827471957710263787675),(1140,157786428866640),(1141,2892091),(1142,1589803657770385434),(1143,96218677297291),(1144,16617053857906804222971016431100248073),(1145,4464634531777360625712),(1146,3579064711049407315990),(1148,129207382008018),(1149,100615380738099),(1150,1094495670428688586),(1151,111063963148427),(1152,8412710711340798976150),(1153,8412692695292216623246),(1154,8412670172346411663499),(1155,188580270710872),(1156,3547423),(1157,1950108670390165518),(1158,129758144512043),(1159,1058448728514674830),(1160,1094503917235429559),(1161,828762948495417479),(1162,1094478076094898346),(1163,13557153863),(1164,10551947485560669921311),(1165,101167351095319),(1166,1288079525166702606),(1167,120960977518731),(1168,106393515870361244291309648),(1169,106664641511558),(1170,96217670467723),(1171,968374535870169230),(1172,11437526296992653131814),(1173,1094498968695120022),(1174,851283146058317978),(1175,11806479192865622130736),(1176,1053962173532438726),(1177,11806479192865622056977),(1178,896312544523829383),(1179,1292583126337929242),(1180,1062978716488294539),(1181,1288059732078305294),(1182,123617277192009961460531234),(1183,2629947),(1184,7674737343057508827270),(1185,2398346971950243561486),(1186,37783396492985339442847800),(1187,4612172460518827057181),(1188,117657006293078),(1189,8486322025257252274310),(1190,123615100291544634567647238),(1191,3514721),(1192,2892097),(1193,176478126571600),(1194,1896046233139855382),(1195,3579082725447916797974),(1196,3121473),(1197,102816485294234),(1198,37782916774058281436413978),(1199,3383643),(1200,2892123),(1201,128658296979510),(1202,2580767),(1203,36574286124867380446683161),(1204,37783396492986990186684445),(1205,29319845686888028321480733),(1206,9262121084),(1207,6862904954082770862138),(1208,1441220608355999797),(1209,127008023118026),(1210,8671005662967865237643),(1211,3579082729848245289008),(1212,87420771762222),(1213,14765744323),(1214,3383607),(1215,4464634531777360658488),(1216,2629943),(1217,2398324453952576495638),(1218,1414228693312036890),(1219,2810167),(1220,1292563883072208918),(1221,3449175),(1222,2810143),(1223,3247018808625449877526),(1224,3383639),(1225,3088727),(1226,2547999),(1227,1292563332980850710),(1228,117659958689849),(1229,1040432131183337622),(1230,117659958714422),(1231,2892119),(1232,29319845722928921377816598),(1233,3416445),(1234,6442917943),(1235,12214599737),(1236,96768768688287),(1237,14315123807345938333762),(1238,34760011924705551143452694),(1239,120960977158283),(1240,16309330098),(1241,103366643826827),(1242,10671480896),(1243,968374535266058374),(1244,1058448728581857446),(1245,788217356300238987),(1246,842269348257251467),(1247,14430003350),(1248,8670843515787550220422),(1249,1062978718233223343),(1250,96217939001494),(1251,1094504467595583658),(1252,3416411),(1253,2842967),(1254,1094503917571162290),(1255,12765664863547799822362),(1256,127006881996969),(1257,1035945575462789254),(1258,114362498277535),(1259,120960977617035),(1260,1044962120432017583),(1261,1040432130981970062),(1262,1022417731398590602),(1263,8486484121853924925523),(1264,8929260079443331440723),(1265,85766269542459),(1266,8486340029205837258813),(1267,8929061886975671803965),(1268,1058456974851915918),(1269,1053928081825734717),(1270,15503745190),(1271,2398328957551734079502),(1272,117269494144196338226946082),(1273,16309330130),(1274,842269899086880907),(1275,102816149790859),(1276,127008022642771),(1277,130305416896654),(1278,15704260655),(1279,15704899680),(1280,14631010397),(1281,129206173802669),(1282,127007552815239),(1283,1441187618644942865),(1284,544759813427198308464242081834),(1285,3383667),(1286,3039553),(1287,209461327659064),(1288,3039543),(1289,102816753819802),(1290,37783396497499936803749944),(1291,226503757889592),(1292,1445688469694595098),(1293,2398346977999235465242),(1294,1094477526070509718),(1295,1094477526070542490),(1296,1693481561117065272),(1297,13872496542212319518776),(1298,3121467),(1299,86869271273502),(1300,128649974456375),(1301,262474119589653374185372729350),(1302,114359343890567),(1303,13651153631026661179442),(1304,4464580488031405129753),(1305,1035945575596540038),(1306,8633913992245169733770),(1307,121510263619773),(1308,121510196510876),(1309,83567246254135),(1310,2398346977998698528794),(1311,837765196256469035),(1312,37782510941183410327478320),(1313,6863008486290155315225),(1314,1053937981860438159),(1315,125358554357954),(1316,129205904982155),(1317,129207784136843),(1318,129207314727054),(1319,175928303353904),(1320,129207784038539),(1321,1441218405574565936),(1322,1288077325875011598),(1323,96216797241383),(1324,1058448728581857422),(1325,981872140209569820),(1326,711635265403674654),(1327,13086695479),(1328,13651108582383788974135),(1329,103915594293390),(1330,96218677321870),(1331,8633913992245169840270),(1332,11585073225236054728730),(1333,13490045063),(1334,986391134678106271),(1335,14698438810),(1336,119861331779735),(1337,7708172377343631389729685710012442),(1338,1062978718233125003),(1339,1040455769877454919),(1340,1396207697464320022),(1341,14020088512500852293692),(1342,35188197744665),(1343,36573585108053584224059417),(1344,91819892490375),(1345,118761685852310),(1346,8080624275417260540046),(1347,1094495120404332698),(1348,127008023068814),(1349,118211594215559),(1350,8412710711340798935190),(1351,127000640020519),(1352,114362766712991),(1353,14430060745),(1354,120410617782426),(1355,4612122915974116999197),(1356,118211594076295),(1357,12416557208),(1358,157239759593498),(1359,13872496542762007986201),(1360,10588976081698453446681),(1361,111063963394207),(1362,8486326530506415587462),(1363,1950091627960090650),(1365,1094495120471548054),(1366,71032878224384719387189382),(1367,1094498968963555482),(1368,129207314809030),(1369,13651153631026661310546),(1370,34759975017706603835285526),(1371,173179591688272),(1372,157786428899416),(1373,3579082729845963309078),(1374,4612122915974116933661),(1375,1288077324264357913),(1376,1094498968359362743),(1377,819690870134980633),(1378,3394610777814538117142),(1379,1099011915513651410),(1380,1292566082363932698),(1381,1441220604597829661),(1382,124807925784691),(1383,8634058122828555862154),(1384,3579064714900986707990),(1385,515043205641529215043431448602),(1386,134702725243050),(1387,3579064711049407315982),(1388,1288061931101593622),(1389,127008023134358),(1390,12765709902292852490266),(1391,13959913611),(1392,190771777732696),(1393,3579082731499056414746),(1394,35063091961364546388115530),(1395,238056951521336),(1396,6715330998190666883126),(1397,1099011914909311159),(1398,12765561280205473407007),(1399,129207784259723),(1400,819754099772031030),(1401,1058448728716075162),(1402,102815746965565),(1403,1441187618846277661),(1404,1396214294534086678),(1405,1292563883072307222),(1406,2066283061724846440470),(1407,1292583676697788442),(1408,157784281153592),(1409,12618009843415447429145),(1410,209463475404888),(1411,188568324718606),(1412,3247018815222519611406),(1413,3247018808627060531226),(1414,8966176068551893532811),(1415,87421510402187),(1416,127008761110697),(1417,4612208495364301095000),(1418,4612208495364301086808),(1419,73450729886136926427529384),(1420,13651613000388079149138),(1421,1855594106681303132),(1422,37782510941179012280967216),(1423,1950127362490695709),(1424,873795096478564507),(1425,118761685926023),(1426,13557612625),(1427,13556654151),(1428,13960298631),(1429,111063963197575),(1430,118211594502279),(1431,4464503924087350042638),(1432,269902968788159846498022473789),(1433,1094503917571096746),(1434,1589839395187032124),(1435,127008090284242),(1436,2515308503280075497729613917339700),(1437,1288077325875011610),(1438,824256049930616982),(1439,1765468785135386664),(1440,3579082729849721864214),(1441,896316943107408007),(1442,1044962122311065769),(1443,14020088505352482938909),(1444,3579082731499056414794),(1445,127008760971399),(1446,73450582312183786861117594),(1447,114362498211975),(1448,7933054830278254051511),(1449,133605831114962),(1450,1441218405574606873),(1451,94907170881870340119027738),(1452,259998239548003133278107533346),(1453,986403780672577675),(1454,4462635249165255837419295248351370),(1455,13651113095330674655303),(1456,282280554205729115229634494482),(1457,1026938922607952007),(1458,129207382007962),(1459,13288743054),(1460,9530122315),(1461,3579078226249758515226),(1462,7626953570371634206016490371997718),(1463,4381495706021261461097490666356870),(1464,1049465169229701254),(1465,32947139632030936394186758),(1466,1666430276203339874),(1467,9731956782),(1468,1878069771875745852),(1469,120410079993883),(1470,1288114711418036255),(1471,118761685434451),(1472,3039579),(1473,8929061901823173116039),(1474,176478126538832),(1475,1589819052812550214),(1476,113652309244507546731610189),(1477,1666456664415027250),(1478,1040428282691272873),(1479,1414215499172503594),(1480,94908794393544593559216170),(1481,8929206035155875692742),(1482,133605831155925),(1483,20771520173717849972199756823441981474),(1484,819750800968704143),(1485,114852565094406981989965883),(1486,1058449279075868826),(1487,1094504467595583690),(1488,846853145309220565352855535686),(1489,1094503917571219669),(1490,297140974714950986839901093940),(1491,129207784661197),(1492,117657945710681),(1493,517249969341432039186687935647780430217282),(1494,4612208489316651565116),(1495,176478126571608),(1496,3579082729848245289016),(1497,14905428604010761609222),(1498,127008761258150),(1499,29319845722916825340444701),(1500,16443408573),(1501,1585335794821431325),(1502,1040450275608019079),(1503,8929066404873313271962),(1504,1089973926376063130),(1505,96218878656654),(1506,936848788454162486),(1507,914334090999840907),(1508,846779545692643467),(1509,1058449279075721355),(1510,118211459817607),(1511,777500098112323837167787278395),(1512,1666456664482406482),(1513,1094477526137757862),(1514,1585335794821365789),(1515,2150183021712667094620374800023562),(1516,8560329705972183711912),(1517,1089973376687325334),(1518,8929264565456209174663),(1519,8412701705241055772811),(1520,3579064714901121007638),(1521,1441220604597854264),(1522,1441220604597854256),(1523,8929070911221921120426),(1524,13557637318),(1525,4612208486566060326968),(1526,7969961822627082592394),(1527,1288059732078313497),(1528,8412701700842472407194),(1529,1094478076094898330),(1530,571996609764109550677930729494),(1531,9003105606939157643476),(1532,2535600817310957248905853299654690),(1533,103915862720668),(1534,103915862761628),(1535,127558852821207),(1536,56524034363538295227605134),(1537,129207314882773),(1538,8929206034605851328662),(1539,134705946779861),(1540,968361341193633888),(1541,12765561280206010458189),(1542,68916852301775236653883546),(1543,7158142936752497836170),(1544,8412701696993644462222),(1545,1094498968359354550),(1546,129206576070795),(1548,114362766680203),(1549,129207784571019),(1550,8634058120078233428106),(1551,1026938924285812871),(1552,1094498968963571890),(1553,129206576586950),(1554,15772262598),(1555,8966135553749580988598),(1556,8929066404873044705419),(1557,1040432681274695830),(1558,873794544507895942),(1559,13087662239),(1560,968388281309192331),(1561,8523413684433464967302),(1562,118211795402887),(1563,127008761372838),(1564,8523413693779313803398),(1565,129207784661162),(1566,73148498426729119146492038),(1567,129206173147179),(1568,11437499272096421175334),(1569,15369691238),(1570,127558852731046),(1571,19647258430258388293517350),(1572,127008760782983),(1573,824246153117778006),(1574,73148092724470733335642251),(1575,963870386017198219),(1576,10200784913),(1577,7158165463547801493642),(1578,133055739773139),(1579,87421442850832),(1580,11585118260682304167978),(1581,127007552954503),(1582,981851247072927834),(1583,129207784546474),(1584,12617969311018801094687),(1585,702630267789516861),(1586,129207784284330),(1587,129207784399021),(1588,11031450212346624032774),(1589,1089970077414260850),(1590,8412526042313250930856),(1591,846779545692659851),(1592,7158183480145401471146),(1593,810742502202261534),(1594,6899893027719043416128),(1595,98967590600768),(1596,873794546588532891),(1597,824256600088977543),(1598,133605830893746),(1599,873797845257543823),(1600,8523143442064859005063),(1601,87421442588700),(1602,1094503917571063974),(1603,1094503917638443174),(1604,102816753819818),(1605,8375664084311025746090),(1606,121510666354899),(1607,6862977020473640075402),(1608,842269349196808334),(1609,119857237205085),(1610,716157561896435770),(1611,702645111263797276),(1612,981868288160776281),(1613,837755298839748666),(1614,788217356300238983),(1615,968370137823658119),(1616,37783396492990289057349688),(1617,968374535870038150),(1618,968374537145409671),(1619,4612122917624928157722),(1620,66497856748214234832306316),(1621,1089950282781990928),(1622,1058470170803527855),(1623,1040428282691043463),(1624,1040455770549117063),(1625,96768768532615),(1626,7158142941701373878410),(1627,810745251451093022),(1628,129206173671594),(1629,126455515430942),(1630,824250551633797150),(1631,129207784300717),(1632,70729023428980979902275750),(1633,73450656274812013314064562),(1634,914332989542072475),(1635,128653464494110),(1636,990912328639144093),(1637,8043492053604476100638),(1638,1094503917571219657),(1639,10201276503),(1640,129206173687981),(1641,133605830852786),(1642,5829855740962542395422),(1643,8080547694432385982598),(1644,14362542169),(1645,824241204443005014),(1646,1089954680358510679),(1647,96768768655499),(1648,8929061902373466046630),(1649,1058472916629209118),(1650,1053962173062168714),(1651,788221754682196102),(1652,7158183480145334190214),(1653,115459191160925),(1654,837756402579759239),(1655,4612208486566060294173),(1656,120406858768467),(1657,981886983818403975),(1658,8670996655768073355406),(1659,601694174053664785228046057536),(1660,851281496925184150),(1661,101167351849095),(1662,5571353607808490274886),(1663,8486466138244425801862),(1664,873795096478441611),(1665,37783396492990288788676637),(1666,68312204856963839812345942),(1667,13490184327),(1668,873798944769237130),(1669,58639654547857848767987850),(1670,96217871802398),(1671,60151217691291348639080586),(1672,114360954577031),(1673,98967590600824),(1674,1058472370631721099),(1675,8412701692592913498251),(1676,7342241038884607229974),(1677,7342200505937735188502),(1678,1089988765688963158),(1679,53332555817024),(1680,1058470171273412785),(1681,1058442681200779430),(1682,968375087236792473),(1683,1094498966815842487),(1684,13651113095330339184727),(1685,16242221173),(1686,1089970077414260853),(1687,124806650757288),(1688,8412557571359201657000),(1689,8929206002164486258781),(1690,8670843516337842946223),(1691,114360417632391),(1692,1099011914909573335),(1693,1094495120471548039),(1694,1058466323049701515),(1695,68915671624569631903293594),(1696,96218677125262),(1697,896317493198766215),(1698,1094477526137757831),(1699,68915671629080378624761991),(1700,711653963410300958),(1701,6899884020519922909323),(1702,824254950485901447),(1703,7932924197298468274200),(1704,1058470169125691562),(1705,1040432681274720431),(1706,69823878640316744065187990),(1707,37783396492990289057349692),(1708,11437499272096421175318),(1709,6752224486891466080280),(1710,1053941280395296874),(1711,68915929865476964667949194),(1712,15705358383),(1713,981870484633411611),(1714,1053941280395296871),(1715,1292596872448065586),(1716,128655343173679),(1717,126456320319546),(1718,126453099315247),(1719,15436914735),(1720,96768767647783),(1721,963870386016215063),(1722,98967590600800),(1723,711654509138894875),(1724,6862891406993494630427),(1725,1035926881885814886),(1726,10551947470166701629457),(1727,8966144560948835467414),(1728,1441187618913443865),(1729,129207784317098),(1730,68915671629080378624622727),(1731,601709891897204290067337961607),(1732,777516413555760094553181634604),(1733,7932973744041330139274),(1734,2398328957001978265617),(1735,1990851),(1736,1099011913835569335),(1737,93469830922286),(1738,792729753027199111),(1739,117659421990998),(1740,1288055334031802385),(1741,8670933581732514545725),(1742,7018295619366963385894823965311002),(1746,123315045737123898500644930),(1747,1058470171944239243),(1748,529894556476918292332935651376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577877,get4 s2577877 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577877 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23de0e180df059d 0xb9c3f787351292 0x1d642f08bcb05b2 0xc6c1958331065e) (w 0x216c1a282d30686 0x36a40bf8aa98f52 0x138c357886110be 0x19ec332417f8dc6)) (q (w 0x14b2332c6e309c6 0xb944bf85bb090e 0x98412f89f117f2 0x1acc3d4885b0cca) (w 0x232c37184e30cc2 0x5fc42c88650cb6 0xcac4f887d28ccb 0x1ea442d86651b36))) (q (q (w 0x1b8c271866110c2 0x343a332c17f04ba 0x6fc615852519be 0x1f4c1a082d31332) (w 0x97442f84e1106e 0x1b8c0bf86650646 0x19ec4b889f08cf7 0x19843d4885b10ca)) (q (w 0x19940bf86e309c6 0xd040df89988cf7 0x1f4c1038d9b04a6 0x2024432897113e2) (w 0x1ea442d86650cf6 0x138c330886110be 0x5fe0bf825d0dc6 0x2522332c58919c1)))) (q (q (q (w 0x149466f82590052 0x1b8c42f84e1037e 0xc0430885c88cf7 0xc8c27085430a6e) (w 0x219432c89a30c96 0xcfa308c17f0cae 0x4b4256863b0762 0x139442b87590d5e)) (q (w 0x169425884b70992 0x216429b85c90b9a 0x219432c89a30dc6 0xcfe308880902fe) (w 0x3c31281cf035d 0x9cc49186af1252 0x34142cd84e50fde 0x27dc2d18d1d0b4a))) (q (q (w 0x15b429b87d30b92 0x138441b833f04ba 0x19644d1897d0dc6 0x20240bf865710ca) (w 0x2abc1b7433f8c22 0x215c1e28bb5025a 0x24a424c866b0346 0x9cc20186ad090e)) (q (w 0x166427287ef09b6 0x16a468285c30b36 0x20d42d18d1d0b4a 0x138441b885d10b6) (w 0xcc43ac86e310be 0x18ee0e08b4a8c4b 0x12b41de86b39292 0x12c425b8857025a))))) (q (q (q (q (w 0x14dc3e986250b8e 0x138442c856d0a82 0x257c4be86e310be 0x19744a786591346) (w 0x20240bf865710ca 0xcfc19887590c22 0x19ec4cc8340867f 0x139433089f10fa6)) (q (w 0x1ea442d85a50b56 0x139612e88650dc6 0xd041698d531331 0x1394366817e8a6f) (w 0xcfc404832317ca 0xc04139853689cb 0x179c2b685430fa6 0x202419184e50df6))) (q (q (w 0xcfc0bf86e310be 0x32cc66f894889cb 0x365c29bcc2b037e 0xd0412e82d31332) (w 0x5fc371885f0686 0x160429b4541867e 0x1b8c42f84e10cce 0xd1416989991b2e)) (q (w 0x1f2219fc17f067e 0x32c44a445438a62 0x20dc308cc71040a 0x365c371885f09c2) (w 0x150418d833f04ba 0x2bba0bfc17f09ca 0x9cc180894903d6 0x6c0d7433f8b36)))) (q (q (q (w 0x5fe0bf886689cb 0x150616f82d70bc1 0x352a0bfc17f1041 0x2b42094625840a) (w 0x1b360968b648cf7 0x61a371c1970519 0x1ea6487808d010e 0x215a3e4c20911dd)) (q (w 0x23be25884b711f2 0x132442b86cd0eb1 0xc1a557c4b1096e 0x41c6ce4b4b83d6) (w 0x2d961d5854d062a 0x61a5fcc0bf05a1 0xc6c16989b31a8a 0x305e1458343068a))) (q (q (w 0x1ea2682c07d1409 0x305c4cc47a9837e 0x305260bc821068a 0x283c2e44d0f80f2) (w 0x187e30f81ae941f 0x352e528820904ad 0x8246cec08704ad 0x36862ef8da49b3f)) (q (w 0x23ba6d1cb291291 0x34742c685cb0806 0x219c42c817f10c6 0x104c24c48ef90ca) (w 0x4741e78483090e 0x42c58e8a41096e 0xeac1dd81eb10ae 0x216c2ac854f0aa2)))))) (q (q (q (q (q (w 0x195c4af886510b2 0x104e410886717ca 0x2346d4ca6b06dd 0x166419f88570836) (w 0x17242e685a3096e 0x20dc42e86bd0826 0x268c32b864b0646 0x21644338be50cb2)) (q (w 0x250a6d5c5891042 0xc043be827317f2 0x9640f58069011e 0x195c325832304a6) (w 0x2fe6410886717ca 0xb4c1798ba90b7d 0x9ac3d582870592 0x232c4328bf904de))) (q (q (w 0x20844338be50cb6 0x156449c89489b5b 0x93c1f94daf837a 0x144c1b88daf0b0a) (w 0x1ac40bf8dad0346 0x23bc6d584e910be 0x195c50586591346 0x2084433832317ca)) (q (w 0x344462580ee8a27 0xa1c16482d105e6 0x9bc13585850f56 0x172a358c7c917f2) (w 0x215c52084b70b6a 0x36bc2c2824f0dbe 0x23bc43285130d62 0x195c50586591346)))) (q (q (q (w 0x2164433832317ca 0x2344a445139042 0x2ca22dac7c904b2 0x16144a4808d086a) (w 0x72221ac7c90b6a 0x9bc2c2824f1a6e 0x25240178d868b6b 0x24a413985b51272)) (q (w 0x144c3f784350346 0x219441b885d0ab2 0x23bc6d584e912fa 0x195c50586591346) (w 0x2084433832317ca 0x4ac5238da2886b 0x2f3c1dd84ad0836 0x12dc26488570eb2))) (q (q (w 0x17242e685a30962 0x282c4d188ef086a 0x2f9432b86590c96 0x219c41b885d0646) (w 0x126221ac82110b2 0xeec42b8add0cf6 0x15641e785550756 0x144e433885910b6)) (q (w 0x366c5b2857b1385 0x121c28985cd0636 0x2abc26d84dd0906 0x81c42c886510ce) (w 0x16d61e089748a27 0x257c4d1894f0a25 0x305c32b86590cba 0x144e2c484351012))))) (q (q (q (q (w 0x94c12b80271291 0x81c2898d831a96 0xc42289c4351012 0x195c18d8a0b16ea) (w 0x1ea44cc834517d6 0x208442c817f155e 0x347421a8809040e 0x1134433886310ca)) (q (w 0x2de432c467b8a26 0x23342a883430ab2 0x81c2898d1d0cf6 0x208443384351012) (w 0x15bc42f443590ca 0x10d43e984e90a27 0x106c6248da88cf7 0x12dc2cc833f10ae))) (q (q (w 0x268c2e485cd0b46 0x104c32b86590c96 0x216441b885d17ca 0x219c41083230b12) (w 0x10d43e985130d7a 0x144c3e9433f8cf6 0x27043dd4413886a 0x2ed4292836f0706)) (q (w 0x28140cb81c48d63 0x924139806919a6 0x7ac35881a30572 0x248c66941c59222) (w 0x2f640cb81bb0d63 0x7142a885730a3e 0x2abc26e83f71836 0x1f4c41b885d0d7a)))) (q (q (q (w 0x25f431687ef086a 0xd1432e894f0cae 0xcfc40489111332 0x219c42c88210cf6) (w 0x268c47741bb8826 0x71632b86591416 0x219c410832317ca 0x1f944a4433f8376)) (q (w 0x20841a2865d129e 0x70c4a4443590b2 0x10d416989990592 0x2164557854d0416) (w 0xf3c2b0443590ce 0x2aa426e85c70d86 0x282c32f894f0de2 0x14d443386d90dae))) (q (q (w 0xc4233dc8591042 0x19ec2c78273086a 0x2abc3ee831b065e 0x218c4328d1d02fe) (w 0xcfc40488670376 0x10d620988591042 0xe0c502857f0a39 0x1d645e589491892)) (q (w 0x10d43ee831b0662 0xcfc4048413155e 0x219c42c81bb10c6 0x217a0ddc8651042) (w 0x6ec19fc8610ad6 0x252402d83d88827 0x10d642c84dd07ee 0x12dc42b89af1291))))))) (q (q (q (q (q (q (w 0x219c42c84350962 0x23451a4435820e 0xc3d4c1c10cf7 0x7ac21a83048f93) (w 0x10d643388210646 0x146c466c58507e5 0x330a477c25b04ae 0x311c1bc83b504e6)) (q (w 0x1fbc4cc851d07b2 0x23bc0d185810b0a 0x21c12d825713b6 0x253c3e484351292) (w 0x2f9432b865d0c96 0xc8c0dd883710ba 0x202420988671042 0x12ac083810a8fdf))) (q (q (w 0x172442b84030a76 0x268c25884b70b1a 0x195c32c87dd1416 0x1fbc5f288631a3a) (w 0x2024191856d0fa6 0x2194410885902fe 0x1f7643381bb10c2 0xe0c27585810a45)) (q (w 0x8144a481c1011a 0x234043894889d7 0xc62275c4eb11de 0x9ac49287ab0512) (w 0x25244fb8205010e 0x1f7427585430c76 0x6ec4308d970826 0x6ec2b588608827)))) (q (q (q (w 0x21c49283188fdf 0x163c1398949040a 0x347443187dd02fe 0x1fbc42f863b10ca) (w 0x23be0dd841309de 0x33a416481291245 0xc6c19881bf0eb2 0xd141a182d31332)) (q (w 0x18ec47786d90cbe 0x20843ee8867106e 0x217c0dd841309de 0x6ec4308d970fde) (w 0xf3c1fd86c08377 0x172c2e684dd0b52 0x19744a786591346 0x106c5238b288827))) (q (q (w 0x215c4a483bb11f2 0x20dc42e84b1096e 0x9623eec86710b2 0x23be04687ef837a) (w 0x104c1a089991292 0x152c38982650fba 0x216c41a88611b3e 0x219c191825d10ca)) (q (w 0x3672209c82110b2 0x192c4a78949086a 0x266221ac6570cba 0x152e1a082d30a6e) (w 0x15ac42f87c9086a 0xc8c12e84130a6a 0x104e41088671012 0x6ea21accfb0fdd))))) (q (q (q (q (w 0xc8c0e244138826 0x25223e4c8671042 0x10d443087dd9b3e 0x1fbe169899904ba) (w 0x6ec43087c90682 0x1f2641088670646 0x12dc29d8b9110ad 0x172c2e484030962)) (q (w 0x192c50589a30b1a 0x21640bf86570cb2 0x218c43388210646 0x217c2a588651a3a) (w 0x6ec12e87c90ad6 0x104c41088670646 0x343c4a444139012 0x217c2008d050a97))) (q (q (w 0x1c4c2b6856f10c2 0x6ec20987d304c6 0x9c3ee44139042 0x2184103825304ae) (w 0x1f2620981bb04ba 0x217c4fb84eb0d65 0x6ec12e87c90ad6 0xde466144eb8826)) (q (w 0x1af460d8c331246 0x100468284e91222 0x15bc389886110be 0x21743e982630ada) (w 0x6ec2758821106e 0xeec59444eb8826 0x2abc3f78bea8d67 0x216441084130376)))) (q (q (q (w 0x219c27588651a3a 0x23dc2a547c990c2 0x15bc389885f0802 0x6ec3e487d304c6) (w 0x1cd41a082d31332 0x13ac43081c516aa 0x25220e2c8651042 0x15bc42f84011a0a)) (q (w 0x219c19887591796 0x98c38984130636 0x9740e28d9b0fa6 0x71641081bb10c2) (w 0x12dc2628a0b0821 0x2fac32b8483090e 0x1f4a208c3410f22 0x15ac2b6885f0a6e))) (q (q (w 0x20d420882d31332 0x6ec12e817f10b6 0x219468e88591042 0x71443384eb10c6) (w 0x217c30887d282ff 0xc6c41b856b0ada 0x71429a84ef02fe 0x6ec12e841309d6)) (q (w 0x6ee1de83f082ff 0x45c2e841c580f2 0x104e30a86be8823 0x13ae2b183b30aa9) (w 0x28cc29bc02f07e9 0x16843dd841e8a97 0x173429f849c8c23 0x268c4e48a728a7f)))))) (q (q (q (q (q (w 0x1afe03482588c2b 0x1742389c1a31251 0x12dc4ab473581a2 0x9c5b847c98236) (w 0x22d432b8d808fa7 0x12e43ec47dd97de 0x247403482568fb3 0x21660838b4a8fdf)) (q (w 0x217632b864b14d1 0xae2488c3b307e1 0x10420d2c2df034a 0x32c39a44118226) (w 0x25d625b85ca8e6b 0x26662ec866109c5 0x1df24e0c4a50aad 0x46c30a49c39ae6))) (q (q (w 0x31f41654a73896e 0x294402b8c109553 0x26145394aaf8aae 0x8cc2aa49858236) (w 0x2ac5b04a738456 0x32d25a5c3050602 0x6fc61582c919be 0x230448d830296cb)) (q (w 0xd0c32b88b50c96 0x79c5a2491b8236 0x16fc21985ae968b 0xab416444338b76) (w 0x6c46704b71854e 0x2de605f82ce96eb 0x35f25c8c05514e5 0x1daa55cc4b71572)))) (q (q (q (w 0xd025e7c7670b4a 0xb743a74bf985ba 0x18e631c8282982f 0x311e45684b710e9) (w 0xd0465ac5c30b79 0x34de32b8d1d8dc2 0x227a6bec0230209 0x98c5294d878ad6)) (q (w 0x2ebe25b8baf14a7 0x365e352856b0d89 0xf725e4c2051791 0x23412d4995932a) (w 0x175c30081209b37 0x19ac1e785cc8243 0x3502300c2d511ba 0x15b4452407780ee))) (q (q (w 0x368e2b7889e91bb 0x9626d4c56b1149 0x23412c4dab84de 0x36be45b81569b5b) (w 0x36c61a5834f08bd 0x8f46d9c2590151 0x8f612e80690346 0x2ae0be80ab0c71)) (q (w 0x2a231cc08d195d 0x94c0544db59642 0x36e613383449b6f 0x1e226ddc56f0151) (w 0x15b40544dbd8ada 0x35457d8b3a9b7f 0x370e2b7886e9b83 0x22826e2c08714c9))))) (q (q (q (q (w 0x1bc4a14dc78ade 0x372e6df87649b93 0x31826e6cc910151 0x2fec18c4dcf9322) (w 0x1d8a6e8c207062a 0x68c4874dd38a4a 0x375e142833a9bab 0x20b26ecc26f1b29)) (q (w 0x98c6e44ddb9b7e 0x37762aa8d609b93 0x2aea6efc47b09b5 0x15b44164abb821e) (w 0x378e25b88d89bc3 0x2b0e51d8ac30e55 0x29f651d8a7d0e5d 0x482058c4b70161))) (q (q (w 0x3243924de58f5a 0x2a26f3c4511ae6 0x9041a24de993b6 0x37b60d882589bd7) (w 0x246af426d84da 0xdc43a54d5f8342 0x2aee25c8aba9bdf 0x1c224f9c9f31121)) (q (w 0x294a6f8c71f05ba 0x6041644df392a2 0x37de6d4889e9beb 0x37e639084b70e29) (w 0x1e3a6fdc4b71045 0x8ec1a14ccb9996 0x22d43268657060a 0xb745d84dfd8c12)))) (q (q (q (w 0x80c3c34bb188f6 0x38062b7887c9bff 0x247412082450215 0x380e191811b1bfa) (w 0x381627b84f30b71 0x3492703c3211bf9 0x3543f84e0984e6 0x75c2ec485790ae)) (q (w 0xf3c59841d78ba2 0x1472598c5c70b96 0xf72705c35906a6 0x2552706c3451302) (w 0x25b24aac60b047e 0x70c6404e0f896e 0xde01b80df00fa 0x1bba640c93d1b49))) (q (q (w 0xc09e42ab8556 0x384e08d87e69c23 0x22926fac9231be9 0xd4c6194a3f947e) (w 0x349270ac359000e 0x126270bc2f3050e 0x11ec2df4e198d1a 0x305c3b44e1b85ba)) (q (w 0x2bc416e8d12982f 0x2400286aa9c3b 0x9ec20485929c3f 0x229c25b88709c43) (w 0x2c1aa85949c47 0x47c2ee4e2586b2 0x8ac6af411d823a 0x389e0868156823f)))))))) (q (q (q (q (q (q (q (w 0x1e3a714c6ef0c21 0x1e1a715c81b123a 0x34bc7144e2d8ade 0x2400287ae9c53) (w 0x122440c4e2f90da 0x2ccc1178b9e9c63 0x1d1424488ac9c67 0x38c6718872c9c6b)) (q (w 0x219a71bc4c90ed1 0x22b271cc74508fa 0x2dc46704e379c6e 0x38ee58686c699c3) (w 0x345271ec3bb0b29 0xfdc6824e3f94a2 0x210c5cb889c9c83 0x2e5e43788a10f6a))) (q (q (w 0x21da721cb9516a5 0x46c43b4e2b9c56 0x1a44714e459036 0x1c5408d870a91c7) (w 0x391e0ac815500de 0x61a24ac36b0929 0x4ac2544e4981d6 0x23fe1df88fe9c97)) (q (w 0x155a726c37f08e1 0xd544814e4f8416 0x39461bf8a891207 0xfd264dcc9b1015) (w 0x15bc39e49039206 0x395601781c69ca7 0x395e56c88c10eb5 0x6e472cc1e50a3d)))) (q (q (q (w 0x396e0c185568373 0x1f5a70fc7611c3d 0x37d23ebc5a508f6 0x1a1a72ec355077e) (w 0x23c6864e5f810a 0x35260b18d489a1b 0xe826adc0db1ab5 0xacc6f343a189f6)) (q (w 0xd8e1b187a29bcf 0x33e23d1c2851699 0x13d43604b4d855a 0x104e27a84128d83) (w 0x303267cc8391bc9 0x5f43994c0d94de 0x1cce043892482fb 0x3012492c0e50305))) (q (q (w 0x357a602c5ed0052 0x4445b5422f845e 0x2a9e553869496d7 0x14f64e486d30a79) (w 0x33162558cc5094d 0x20d26f2c3570b31 0x6c44dc4e619b62 0x202423d880c9373)) (q (w 0x25a64b4875c9013 0x2d960df89ed16c9 0x398e453856b1141 0x227265eccbd0f11) (w 0x1aa2732c8a30ad6 0x3452733c5c90b4a 0x11ec4334e69810e 0x35ac40a4867910a))))) (q (q (q (q (w 0x1d8c2b587649ad7 0x21bc2b588709cd7 0x39be037871a9cdb 0xd961a9836516a1) (w 0x2dd2738cc970eb9 0x4341814b75832e 0x2dfa73ac3291ce7 0x35840544b7f88ea)) (q (w 0x227c2b787e29cef 0x33143db8b528fc7 0x2441fa4e79883a 0x1c1a9800b06aa) (w 0x6c466082529cf7 0x344c23d8d749983 0x1a45264e7d8f56 0x100c25888f89cff))) (q (q (w 0x3a0e40488189d03 0x28d2742c4b910e9 0x7e46af4e878346 0xd841ab83649d13) (w 0xd9602d825686c3 0x334a745c1b119bd 0x2c343d1c6c70f46 0x112c2ce4e8d8516)) (q (w 0x336e0718cda8897 0x363c0c38d271be9 0x12dc58289749d1f 0x3a4e03c8d149d23) (w 0x30b274ac12b1819 0x38c4a44e97985e 0x4bc09487469d33 0x3a7606d86989d37)))) (q (q (q (w 0x2d0274fc1250d55 0x12bc25684030962 0x11ec236817e9683 0x312c4db4ea188ea) (w 0x312e74c8726936f 0x127424d842d0ce9 0x3a661048da6885b 0xbda393ccdb0e4d)) (q (w 0x37d40c7819301ea 0x1c9e22883610e4e 0x2c6a5abc5e716ad 0x126c1b7895f076a) (w 0x11c4201841906ee 0x20c4934b1b88da 0x3a8e097879299b7 0x3002752c56b1059))) (q (q (w 0x39dc10289bd0106 0x3006746844d1c7e 0x34523eac56f0fa9 0x15ac3b887891a1a) (w 0x1dc660087870ade 0x352a600c085124d 0x331c6a5c5510af6 0x11343c38cbb040a)) (q (w 0x331a753c7711802 0x30043c38ea7161a 0x31946eb47718ee2 0x31961058319062a) (w 0x11226ebcea51055 0x1d2c24c83710756 0x136c34d899112be 0x35040b84ea58812)))))) (q (q (q (q (q (w 0x39dc1028d41810e 0x11343b8815318ca 0x319602d8c188ee3 0x27dc6e2826b0011) (w 0x3a9e102856b111a 0x27dc6e2826b1af5 0x39dc102830f1d4e 0x82c577430f8ee2)) (q (w 0xc3e746844d061e 0x15b442f847b172d 0xc3c05487270ade 0x155c1aa89228ee3) (w 0x226a577c2070632 0x14f43a5858d0a1a 0x1a6c34e89911416 0x12dc2d2840909b6))) (q (q (w 0x143619f8e631cca 0x1436286847b067d 0x1dc4187844d15de 0x163625b8ca08a7b) (w 0x14f23b8ce631cca 0x1e8a29ec30f0e4e 0x1e8e1458319040e 0x14f61878e8f0a79)) (q (w 0x14f45cbc7d510dd 0x32845778e6c9943 0xc3e29e830f089a 0x21bc18787a30fa9) (w 0x113471f430f8a7a 0x3a470187868a7b 0x204c0548c3d1142 0x39dc29e856f1056)))) (q (q (q (w 0x398a29ec30f0152 0x11ec7328ea5096e 0xba46dc47a382fe 0x1dc617587708fab) (w 0x1dc439e4c3d8e7e 0x375c0718c3d0ad6 0x9745208e628ee3 0x30f60438c6504ae)) (q (w 0x268c4538e231735 0x30f41fb84df0d3a 0x16942e74b9b8ad6 0x1a747318323096e) (w 0x226c61e83f709be 0x2f6c65e811b1736 0x14f43d18cdb0ee2 0x39946eb830f1ad6))) (q (q (w 0x41417980088b9f 0x1dc12b803904d6 0x10041798b6e8073 0xe40fd8c651abe) (w 0x2f6c21184430362 0x38c04387291d42 0x15ac446873f0073 0x22ea03bc48908ea)) (q (w 0x11d403b88890072 0x14f418787a30b9e 0x1de1048d4a8073 0xe6226853d0072) (w 0x2d2c0bd853b17ad 0x25c470282e9044a 0x268c46583410b9a 0x2904191865f0bce))))) (q (q (q (q (w 0x375c353869d0d3e 0x398c29ec4b709b6 0x1ca6159847b0b9f 0x173e11b803d0b9d) (w 0x1dc645d856b0e7d 0x1e8e08d80871635 0x2c2b588890f0e 0x22343d1878896df)) (q (w 0x12dc3b880e316de 0x122423a8cdb0016 0x1ca40bf85cf1cc6 0x162401e82b31ad6) (w 0xe41878e77046e 0x1ca62b788128b9f 0x9845a547a38152 0x2f941a0825f0476))) (q (q (w 0x20ac32f85e70646 0x136c2b786a7110e 0x30043c34b6f896e 0x5fc2b7882b1c06) (w 0x16241598b6f08f6 0xc3c01c87a30152 0xe46e380a88073 0xf642be85548073)) (q (w 0x2e6e10483bf1b3e 0xe2600c26f1d15 0x3a4201cc5cf1736 0x1ac22e7c5a50646) (w 0x25b2358c1870326 0x1e7c3cd86a90b9e 0x2c961d58b248b9f 0xe40bf847b0b9d)))) (q (q (q (w 0x35946bd430f861e 0xe4393830e8b9f 0x30f66c786b0861f 0xc3a650c9371239) (w 0x94a01cc039187a 0x1eba187c26f0362 0x15bc0548e6d1cd2 0x2e6c7364d4b90de)) (q (w 0xe46a58b970e4e 0x352e1e08c4c8073 0x16d43934d6595de 0x367e0b08d0a8b6b) (w 0xe46cb83bd1899 0x38fe2b7889c9b73 0x352c745cd6d0151 0xe42268db91aca))) (q (q (w 0x173e64885ce9a97 0x35967328d571cc5 0x15418c82850b9d 0x12b43938c01040a) (w 0x33a418d8d650962 0x352c01c8a6f1cee 0x352e01c8d4b0b6a 0x12c473285a50da1)) (q (w 0x15425784ad0806 0xc6413982850b9e 0x1c9c7318c01040a 0x39dc674831b067e) (w 0x352c23d803914de 0x16d423d85128b9f 0xe46a585cf0152 0x2bbc1038da68b6b))))))) (q (q (q (q (q (q (w 0xe422685cf0b6a 0x173e2b7882a8b6b 0xc8c6ab46d18152 0x153c27e8c1095df) (w 0x35846b683c114a2 0xe4054844d14de 0x15642588b129a97 0x2c4e1dd854f095a)) (q (w 0x11343cf80771bad 0x12b41de8d969b4f 0x35ac1918d650962 0x16945894d659cc6) (w 0x12c45828e669627 0x1dc2a784ad0ab2 0x2c4c40b83230776 0x2c166d38d65089a))) (q (q (w 0x3594582807712d9 0x291a582cda7089a 0xd5c51983f1082e 0x2c4e2b5888d010e) (w 0xe42da8b051a95 0x222437983d88b6b 0x11c420b83bd1626 0x3a643b880e31d42)) (q (w 0x11ec244817f0e4e 0xe46a585b508ea 0xc8418245b5889a 0x1dc67468e8e8de7) (w 0x12b4582c3bd0d61 0x2c4e01c85b514de 0x25dc6a5c2630e31 0x5fc352847b1d26)))) (q (q (q (w 0x228419183bb150e 0x15bc6b0882b1026 0x2c4c3b884b10152 0x2c123b8c0390b6a) (w 0x2c1601c84af14de 0x264422b83710891 0x5fc23d84db0d36 0x100c20e84a10d62)) (q (w 0x2c4c2588771160a 0xe601c85b514de 0x39aa250ca4707dd 0x39b22dace630662) (w 0x39da286c7270a1a 0x143628680390e66 0x35843b8cd410151 0x365c02b81310256))) (q (q (w 0x1c9a286c0390a1a 0x10246534b059496 0x1ebc354896d1292 0x2c4e2268a4b020e) (w 0x2c14589847b1291 0xe4226850d1496 0x252419887d6960b 0x1c9c354896d0f3e)) (q (w 0x292c582812d0d56 0x1f5e286844d0072 0xeec4bdc97b1cb5 0xc8c2d28bad0962) (w 0x1e6c354896d0f3e 0x2c4e2268a4b089a 0xd8475081831381 0x11ec244817f1896))))) (q (q (q (q (w 0x1f5c5828a4b1626 0x143622680390a1a 0x28ca3ebccc70f0d 0x26da4e0c05900a2) (w 0x334a4dbc4510262 0x107c393805715aa 0xa2c5608aeb0f76 0x28ce363850d0072)) (q (w 0x143401c89c11879 0x398c29e8d6a9583 0x38d229ec03d1cda 0x2c7256ac7c71c2e) (w 0x39b46b58dd7053a 0x31e412e853d15aa 0x14402b8c0104ae 0x162401c82b30e4e))) (q (q (w 0x39dc11b8ac106c2 0x3a3a14eca330a1a 0x4ac73c453d826a 0x14f456089b70e4e) (w 0x143401c86c7053a 0x65c6448b16853b 0x4a44d98a030676 0xa2c747805900ae)) (q (w 0x1c9e5b78dc68a7b 0x5fc23d8b970f46 0xe4159853d0152 0x28ce286829d0b12) (w 0x2c6a393c2b30e4d 0x22ec45080e3096e 0x1e8c39384750ade 0x14452584f9172e)))) (q (q (q (w 0xd842c481070d62 0xa74519853d0152 0x27a21b0c0390a1a 0x1ac402c805100ae) (w 0xe41b087279b1e 0x1b7a1b0c50d053a 0x14402b85550af2 0x14f471286b100b2)) (q (w 0xd84286829d0072 0xe4286829d0e4e 0xa762008d0e8073 0x7121b0c0390fc5) (w 0x2e6c45241c58802 0x227c3c983610ad6 0x23ec18143618072 0x143632e86510682))) (q (q (w 0x14f61dd8bf11561 0x29342ca83830899 0x3512393c0030776 0x6f433d47a39a4e) (w 0x96c0f18e888fc7 0x108c54c48fb84b2 0x4c45874423986a 0x28ce0478e9693d3)) (q (w 0xfca560c2050631 0x4d46264ad580aa 0xd4c1aa83ee960b 0xd5c1a984689627) (w 0xb4406d82f6962f 0x63c0c089231bea 0x4d42564b1b8326 0x2b7c25643b98772)))))) (q (q (q (q (q (w 0x21460a4b1d877a 0x2fb40c38c3696df 0x41c5344b9786fe 0x2c161de8b04975b) (w 0x270a61accb31869 0x2fc56d49c39bce 0x25cc1df8b96987b 0x8144a54c4b8c62)) (q (w 0xd641ab8c12989b 0x28ae1a88a2a98f3 0x11c253eca7d0fd1 0x126a663c029004a) (w 0x23043478d0f8236 0x350607389228d1f 0x14326b2c2e117e9 0x179c5a54da78d26))) (q (q (w 0xb7c0d382bc9b73 0x261632689849bcf 0x2b845764e258c12 0x396e61580a895c3) (w 0x13e40cc84fb17b1 0x1cee0b3873a9ccf 0x10ca4c4c98902a9 0xb942ec44338dba)) (q (w 0xc845808ad88dbb 0x39e656183449603 0x3a2614481f90ddd 0x112a746ccb31779) (w 0x3a24189444b887e 0x248c3884e89862a 0xe140e085249d27 0x248c0c183109d2f)))) (q (q (q (w 0x4a40c34ea59792 0x3aa60928c9e9d4f 0x31c2755c2050305 0x3ab61a0825d0636) (w 0xd12219c5e10865 0x9744c14ead9d5a 0x2fcc02b89149d5f 0xc0c5128a7a97e7)) (q (w 0x3ac66528182944b 0xb4416982731435 0x353250dc1bf1856 0x95c0544d4d804a) (w 0x3ad652a878a9d67 0x1dca6f2c3591bc9 0x350a4e1cd731386 0x4443df4d43805e))) (q (q (w 0x26364c6845e9ae7 0x95a75bc0270391 0x35e23e9c2530fa6 0x25ca6bcc1551182) (w 0x946024eb98762 0x3aee6638b96980b 0x2f8a573cae70d4d 0x2bda75ec91d116e)) (q (w 0xfca57bc10d1b5e 0xef43544daf80f2 0x1f7a75fc3f1140a 0x4b469f4ec181d6) (w 0x2dd60f18b749a7f 0x198a761c00301dd 0x198a215c42b015a 0x75a331c439013e))))) (q (q (q (q (w 0x2e1450340138026 0x3ec04f815483af 0x364354409f8182 0x3b160418bc28183) (w 0x21ca176c12f05d9 0xb743fe4ec78236 0x3b2e1798c6a9d93 0x2ac2766c56d1145)) (q (w 0x12721cfc3a3073e 0x73c49e43a392c2 0x3b3e1a2834112c3 0x2a92768c4b70931) (w 0x185434e46ed8dda 0x3b560de890e9da7 0x208a76bc99108b5 0x21c4914ed98e0e))) (q (q (w 0x2b3c1fa4edb9b36 0x94c5c8825a959f 0xb1610282c51a62 0x20c25c8c0eb0f3d) (w 0x34241674edd8072 0x3b7e25b88249a13 0x8146488a650011 0x1a144e484989dc3)) (q (w 0x3b960df85249dc7 0x95a773c0e70f3d 0xbcc1654ee997fa 0x3bb64c6815a9dd7) (w 0x127a777c56b10f9 0x9bc0544ef18812 0x30e1b880c29de7 0x3bd600480051859)))) (q (q (q (w 0x2f0e77a81fd1785 0x84c001808719fd 0xc67f4ef7841e 0x2cea522c211148a) (w 0x3243f44cff92ca 0x87c1824ef98e5e 0x2b0c53e4efb8452 0x2b0e33380a894fb)) (q (w 0x328277ec2650bc1 0x2140dd4ca18236 0x21f42b5887e8377 0x395c6bc880a9dff) (w 0x395e1038eac9af3 0xebe1d7867703e9 0x127c10d804b0792 0x1a4c18383031a1e))) (q (q (w 0x164c36c86d70bce 0x354c054421b8236 0x281c72b80a88793 0x3c061dd84ae8cef) (w 0x39660da8e591719 0x3ade12b8eb704a5 0x176a781c2db13dd 0x12e424e4297852e)) (q (w 0x3c1e0e08d9a9e0b 0x1c4a5acc1d516b1 0x149c4684f0984e6 0x133c36648d184ba) (w 0x1346268844e8d9b 0xfca303c60707e5 0x2346ca4f0b80fe 0x173429c849c9b2b))))))))) (q (q (q (q (q (q (q (q (w 0x13a41ce8cc29e1b 0x2674323439d91aa 0xcdc63646478fe6 0x61c6194cc38672) (w 0x9c2bf85229e1f 0x3c3e1f783f51e1e 0x3c3c02883ff17e1 0x399e1fa83ef1cce)) (q (w 0xca45a38c3f0609 0x30fe6cd80a8968f 0x3c3e23b84790cd9 0x243c579802b1245) (w 0x3c4e2b587fa9e23 0x11f426f899f0e0d 0x12e41d184dc9e2b 0x3c160888f048747))) (q (q (w 0xd0413282670db9 0xfec4d546dd8686 0x31244ed4f1787f2 0x3c6e45c83409e33) (w 0x1efa550c4091541 0x102477147bf8646 0xb744014ee38e96 0x3ad43fe4f1d9032)) (q (w 0x2a242c183649d6b 0x20c0748c3117fe 0xbb41058bbe86cb 0x268c248830085db) (w 0x259473a44918c9a 0x3c7e1378b8c977f 0x3c8622e89871ab1 0x3c8e6ac898117c5)))) (q (q (q (w 0x253c32b84df149d 0x1052527c64312fa 0x10a622e845f0852 0x1d9c43983b71819) (w 0x3c9676680a8876f 0x46c5628b2512ad 0x3c9e3438862964b 0x632794c98d02a9)) (q (w 0x33d44394f2b863a 0x2fc06a8f269e5b 0xde45f44f279122 0x2abe1dd8aae9e5f) (w 0x2d52798c25b0151 0xeec4594b55970a 0xb6c06289ee970b 0x3cd60478eb49e67))) (q (q (w 0x81c12b81db121d 0x3ce616d87ca9e6f 0x38ba637c20b18dd 0x2a2717c2f505e6) (w 0x263452a4f3b840e 0x28e42574f3d81aa 0x9ac3774a39895a 0xa1418782531e7f)) (q (w 0xd0c4ac89749e83 0x1bfe23e86fe92b3 0x20bc76cced91041 0xe3e1ed838e9e87) (w 0x1e027a2c2051e81 0x318c4124f479996 0x4d40948a0098c7 0x1e1c6e487189e93))))) (q (q (q (q (w 0x81c2a84f4b9056 0x3bae1438eea9e9b 0x18427a7c47b1775 0x22e43c64f518516) (w 0x287416980bf0682 0x1a5c3c648b997a6 0x287416980bf0682 0x32422e469797a6)) (q (w 0x276a7aac47d1ea7 0x3a46858e690412 0x2702685c08f185e 0x276c4e04f578006) (w 0x26c56f4f5980ae 0x33046364f5b9a02 0xd4c1aa83f498db 0xfd41ed83f29983))) (q (q (w 0x2efe5df8ad887b7 0x71e0e38e55169d 0x25d25a7cc490121 0xc0c687cd0f0b16) (w 0x182432689c91346 0x395625b891d0236 0x10645238ad50941 0x2a927aec37f166e)) (q (w 0x38c17a80090c4a 0xe43a18e171a4a 0xa2c4d88e8f1eba 0x16c6084f5f9b1e) (w 0x21d476984dc9ec3 0x2b7c7a4813507ee 0x22769c8ad020e 0x146c5e98b7105ea)))) (q (q (q (w 0x16c52383f50f76 0x287c632822d00a6 0x3a3c5f9831b1da6 0x5fc66c847b06c2) (w 0xa2c4d884751ebe 0x33f450e422d9b1e 0x1eec1b8851b02fe 0xfdc52383f51512)) (q (w 0x26c4632805300b6 0x26825e9cd8f0516 0xdc428d8a1d017e 0x2a241fa87bb02fe) (w 0x16402883f7148e 0x2f4c18c8adf1e92 0x3a3c6c7828b1362 0x161a116c361045a))) (q (q (w 0x9ac2b28a0307d2 0x5346ba82c114c6 0x334c17a8aa50d8e 0xa2c70b8d2501c6) (w 0x814522414d9b1e 0x270450f8b0d03fe 0x8b439c814d0f66 0x319456f8318829b)) (q (w 0x27dc6e480a88583 0xb0420085850e2e 0x1ecc3c08bf30636 0x159614580bf01b6) (w 0x266c55484e913fd 0x209439c814d0aca 0x27f20a6c28b045a 0x2a42b7887d073a)))))) (q (q (q (q (q (w 0xff42c2857f13ee 0xa2c4d88e8f0582 0x10f46c8422d9b1e 0xb047ae8a47088e) (w 0x363c14589b11d1e 0xc6c1fb8b548acb 0x12241458bf30582 0x197c1d349a19d1e)) (q (w 0x27dc35380a9074f 0x10042c284df0e3e 0x2fcc160831b07ee 0x268614589a11d1e) (w 0x15fc1ce89f71bb5 0x26c416083fd0b0a 0x33644d08e8f1b1e 0x53407a828b0aca))) (q (q (w 0x38ec3dd414d845a 0xb0418d8a471da6 0x53401c8e8f17e6 0x363c14589b1045a) (w 0x27c0388cf8829b 0x1a5c45c8a4d0a8a 0x940548cd90f1a 0x26e4075802d01ca)) (q (w 0x22d42fd894f143a 0x19740db81e3027e 0x1419d86570cb6 0xbe418d82ad0682) (w 0xb4c007828b1362 0x3d454d88ad1062 0x3b0466c422d9a8a 0x19744a784df08ea)))) (q (q (q (w 0xfdc200871f0cee 0x8b448a854d1652 0xb4c3d18d8f01ea 0x36ea116c8311a8a) (w 0x1b1c116874318f6 0x8b63d1828b113e 0x148c012857f1409 0xb060e18383143a)) (q (w 0xe76017802d1439 0x20ac2b2c1bd1b75 0x944878dba8d2f 0x20ac34b88b9943a) (w 0x245234bc7a30d8e 0x15344d0c4df15ce 0x33641f983f507ee 0xb4c06f80eb004a))) (q (q (w 0x26824e0c39d1a8a 0xfdc0bf854d08f6 0x9c0e38b6307ea 0x270416881b7037a) (w 0xa2c4d8822d0d2e 0xb043638d4505a6 0x71e0a6839d0f46 0x21f445c856510f9)) (q (w 0x1e8c16086c7038e 0x4d4354414d829a 0x8b60458164838f 0x4cc04480e502c9) (w 0x6dc17a82c68517 0x13f411741b781be 0xb0676b8656845f 0x373a1cecdaf1281))))) (q (q (q (q (w 0x37c74e46978806 0x26860978e9e9173 0x3b124e0c00b1a01 0x2c5c5f649f783f6) (w 0x291658b8c4a9407 0x2f5a0d0c1a11de9 0x13cc5ac417b82f6 0x2a6e0288f5889e7)) (q (w 0xe72552c00b1eb5 0xd3c215439d8006 0x2aa60978ee08857 0x10b2573c1791d9d) (w 0xcf4300442d89ee 0x2abe0058aae8c03 0x2aa254dc0031535 0x2c7ae4aa98106))) (q (q (w 0x98c45f8156961b 0x36464e48bf80de 0x2d564d480a8962f 0x11ec46d4b5984ba) (w 0x2b0609a8ac097a7 0x13ca52eca5d0ee5 0x25446ef4bd784be 0x2fb63bb87810682)) (q (w 0x1afa625c23d07b9 0x394450146bf84ba 0x30dc624837f0006 0x1ad41f84c7b9872) (w 0x4443ae46b59166 0x389c0868ac8993b 0x98414f861699f3 0x38e425b873699fb)))) (q (q (q (w 0x114426f84dd08fa 0xc8c712891c9a03 0x1cdc06287f09a8b 0x1d1432988009aeb) (w 0x20626e7c885115a 0x2cf26edc72d05d6 0x14409e41db83b6 0xa5614a80aa967b)) (q (w 0x1f9a712ca5d0f19 0x111c2d94e399e3a 0x38ee16e8be28b67 0x206a747c1c904b1) (w 0x3a764f187510662 0x1360268b3d02a1 0x96a59ec26f1e7d 0x98c38a4e9f9db6))) (q (q (w 0x12b462a84ae9d8b 0x2ce19180b298ab 0x104a767c3c70ce9 0x82474f4ed38452) (w 0x3b5e6a981bf1246 0x8be2a7822f0aad 0x209274ac3bd1d29 0x4c43cf4edb9dba)) (q (w 0xfd41c18c111dc3 0x1f4277ac829103e 0x12dc26e86a714fa 0xef412d88230346) (w 0x2a243f4879f00b6 0x23c06e80e7124e 0x1f4605489c5017e 0x2ec0b3810109a1))))))) (q (q (q (q (q (q (w 0x20bc0d08c4f0b62 0x100c2048a6513b6 0xf0c24c89f700b6 0x2a404788290756) (w 0x20c205dc4971042 0xdc422e810188f6 0x26444af80bb07ea 0x23c25b84dd0d36)) (q (w 0x2ee41080bf0152 0x13346648e870579 0x1e7a266c17514fa 0x367c3f484cd162e) (w 0x2a8c22d83bd0806 0x1a6c1b886451322 0x40426f8ad10d4e 0x1f4441080bb1046))) (q (q (w 0x375c523840107fa 0x20a440f89c5017e 0x2ee054808f07ee 0x7046eb41018a6a) (w 0x344454244cd946a 0x20ca268c08f07e2 0x20b411b87d18202 0x27de3cf84d1104a)) (q (w 0x4cc25285371469 0x14de047879f13ee 0x344441687d11049 0x1f4611b89c51e02) (w 0x1f44099808f0999 0x7ac47684dc899b 0x20cc12d88250652 0x23e41fb802f0962)))) (q (q (q (w 0x23c26686df149a 0x1d4c0998803020e 0x13363cf87d1024e 0x27140168a4d0a6d) (w 0x14de266808f0f3e 0x291c2a7841b0899 0xbc12c8a350afa 0x129426883f50706)) (q (w 0x4cc7708131099a 0x13360478829103e 0x207c2668d170a6d 0x117a266c08f1052) (w 0x2922268c2bf130e 0x39c61c8187136a 0x20ac1bf856d105a 0x9fa29bc0a90ade))) (q (q (w 0x1e74412883108f6 0x2a42b7856d1046 0x9cc4cd47d1903a 0xbcc4898df491db) (w 0x243c0178ce69227 0xc8c13d88aa93ef 0x3482524c305060e 0x9fc4054a8587ce)) (q (w 0x1e644028817101a 0x339e69988aa962f 0x34863fc80d50f0d 0x5ea699c08d1709) (w 0xc0c18080470432 0x1c94175878c9b3f 0x353e0748d4e9d0f 0x1a621e8c39107a1))))) (q (q (q (q (w 0x2b545494ee19646 0x245256ac377148e 0x5fa48acbf30422 0x3c7623a847b1a76) (w 0x1272265c3d30995 0xc5674f3f8d1a 0x43c6bb87509eb3 0x5526b1cd631016)) (q (w 0x36043a14aff95fe 0x384c3f84d779062 0x1e3424087249b03 0xfcc02a8b968e4b) (w 0x1d4a709c63112e6 0xf4426d4f5b85d6 0x1a6c1a1834109ba 0x182445a86030cae))) (q (q (w 0x3d6c39143d18642 0xd641aa85569eb7 0x3d7e72b8f5d840e 0x3d8e20c848d08d9) (w 0x1e027b2c9510a89 0x15527b3c7f31b82 0x3dae1dd8f698af6 0x96c4a5802f1eb1)) (q (w 0xe7c1b74f59811e 0x3754401439f9806 0x230415e8dd580d2 0x3db648486451276) (w 0x1a9c7b7c5451065 0x29f441884891eda 0x3db639787e9018a 0x356400c80410241)))) (q (q (q (w 0x24ec0aa809f057a 0x1bac48485ff0c8a 0x20cc2d28bbb0b7a 0x314244879d103a) (w 0xaf46ac8dd4813f 0x31448486451276 0x484353809e8243 0x29f43f488311eda)) (q (w 0x1694419409f8e5e 0x2eee37586530243 0x1c46eac3950cc5 0x3f407d82bd0032) (w 0x17fc322893b02aa 0x136c1e68bbb1212 0x1e7440e882709be 0xaf2038c0c50912))) (q (q (w 0x2424322893b048e 0x27c05480710d4e 0x1fa4418872f018a 0xecc250407194fa) (w 0x39341bf88d7091a 0x2eee12680a8813f 0x20ca269c4d30609 0x2a27b6c7530652)) (q (w 0x20ac2b78f71811a 0x9c0148c851ee7 0x3dd61798c768053 0x3cf27bbc92315e5) (w 0x21c6dd4f7980d2 0x20c26ddc0290f3e 0x29443cf4f7b9bbe 0xa46dd882b09d2)))))) (q (q (q (q (q (w 0x3df6043879e94a3 0x11226ddcdbb1055 0x2e5c1bf8f7f877e 0x3e0e67a88229f03) (w 0x5544608069020e 0x35440f882914aa 0x16462d285909f0b 0x33365d18ccd06dd)) (q (w 0x3e1e35385e70601 0xf9e5cf83e711a9 0x41c3bb8c0f0f75 0x96456e8aed0a9a) (w 0x1a6c054895f04ae 0x207c23d84d90ade 0x13661df83ab096e 0x2fc77387c90eed))) (q (q (w 0x208420c882508e6 0x13661df882509b2 0x2cb42398ee71189 0x331c3cf4b2d87ea) (w 0x2cb61fa8b2d087a 0x1132607c3810f3d 0x2cb412885231b76 0x291c2bf8c0f07ea)) (q (w 0x1554200881f1052 0x173a596c5790a9e 0x82402980a91512 0x2cb62bc8555165a) (w 0x15e42bf83e70b9d 0x125c25b87d087cf 0x1bc56b47d1904a 0x303e38688250eee)))) (q (q (q (w 0xfdc60789b51de9 0x18e43cf4c0f820e 0x208423d8c0f0152 0x153c59686cb089a) (w 0x20942c283bb17e2 0x20a41ff84011062 0x6fc76e4c0f8af2 0x1a43f48259037a)) (q (w 0x1a9c4848ad71676 0x3bd6418847b09be 0x375c79b8f851005 0x295403482590392) (w 0x1a9c4848edd0fd2 0x3e16418847b09be 0x26ac2af80650c35 0x17442ef85d91b4a))) (q (q (w 0x2b403582d706e6 0x29541ee8ad11bce 0x1fa41d580d518c2 0x68c01781bd07ea) (w 0x3e14007808d04b2 0x1e7440e88271056 0x191448486a11066 0x137c34d89910d4e)) (q (w 0x19677a883108f6 0xeac334855d0a8d 0x176428e83f509c2 0xb7c1b885d10baa) (w 0x2b4035806d05ae 0x318452a83dd15a2 0x6fc0f587e901aa 0x209c12c82570346))))) (q (q (q (q (w 0x8dc419879d103a 0x264435386451212 0x11ec26f869b0d76 0xfac4ec40ad8a02) (w 0x2b40348a550fd2 0x11ec26f86a71212 0x109c03240ad87ee 0x1ddc77a80ad148e)) (q (w 0x16141fb881f1052 0x1c3441888250afe 0x174c26c8f4280cb 0x59454080bf13a6) (w 0x20ac412847b08a2 0x200c266882304b2 0xeac2a540ad94b2 0x375c056810715ba))) (q (q (w 0x291c1ff84cd1046 0x1144419881f1052 0x137c34d895f1322 0x20941fb883108f6) (w 0x2b6047858504b2 0x20cc49c89c10175 0x22465740bb846e 0x19405680bb0f3e)) (q (w 0x100441285790b0a 0x291c61a879e80cb 0x194410881f1052 0x2a246eb40ad8b0a) (w 0x21c49c8d9d00b6 0x20842bc8585015a 0x1f44411406580ca 0x20b41f3882f181e)))) (q (q (q (w 0x19405488330ada 0x2cb41f48686815b 0x15b42b7882d1056 0x2ee03280a91052) (w 0xb5e05d80e90a6d 0x2cb426e83bb1bf5 0x15b445a882d0d36 0x208405d80bf02b2)) (q (w 0x20941fb806f015a 0x1c3403280a91066 0x1ddc03282d68177 0x100405688210176) (w 0x2b60de810880cb 0x2ee3cf807d16cd 0x20ac2b781090151 0x1f405d8383005e))) (q (q (w 0x133c47c40bb8f3e 0xda467a841b19da 0xdce08d849e85af 0x2a21f3c3ab0812) (w 0xfae3cf8de10fc6 0x1ddc26cc0e50459 0x20ca29bc1070236 0x1a6c7b7454b95ba)) (q (w 0x209423e854b12be 0x271409d81670e5e 0x208c29b83ab01ca 0x152e3cf88030776) (w 0xb1c2e9c2f3023d 0x1cbc13980df036e 0x24242f38abf060e 0x2cf20dbc1eb1052)))))))) (q (q (q (q (q (q (q (w 0x20bc2d085d5850e 0x1a5424f84030812 0x14dc2a58777036e 0xeac1dd854d1046) (w 0x23412c88031052 0xfac3cf81bd1b36 0x9bc489811e8a97 0x19442f28abf0e5e)) (q (w 0x207c4148273060e 0x7ac04682591006 0x186e3cf81bd1b36 0x1a9c4128d1f1ef5) (w 0x23412c8803036e 0x6de3cf81bd1b36 0x1dda350c0651521 0x152c41186a1036e))) (q (q (w 0xb430d82d0836f 0x6dc2668a4d0eee 0xfac3cf808d037a 0x41c29b8f82836f) (w 0x2340db881f1052 0x6de1f588030f3e 0x1b4429bc0651409 0x9c0148bda8a97)) (q (w 0xfac0db854b004a 0x4842dd40298f3e 0x20c42c98a0b0dc2 0x149c27082d304e6) (w 0x18d45a78cfb05a2 0x26d401280271ee6 0x53441784090f3e 0x14dc2e740278052)))) (q (q (q (w 0x2ec3cf80a9004e 0x3b52013c8231042 0x19459440bb811a 0x1e7c05d80270776) (w 0x375a013c8210052 0x9c0a684ef0c42 0xa6410879f0052 0x2afc39f856b0e79)) (q (w 0xd143eb8657116a 0x23ec50982f3020e 0x19612c825d05a6 0x1cf444f8a7f10f9) (w 0x1cfc53f887e8243 0x333c090856b114a 0xb1c06f8d1107ee 0x23412c825d050a))) (q (q (w 0x53405d84ef0c42 0x9bc0d04121837a 0x9646cd81f90242 0xa2c03281bd011a) (w 0x13bc310808d037a 0x2232032c14d0176 0x13bc31088890ad6 0xcfa090c14d0176)) (q (w 0x13bc310812100ca 0x1362032c14d0176 0x18846b041218266 0x194054814d09de) (w 0x15fc31a41b78052 0x2282145c3bb1652 0x1c643b188bf0662 0x4b408380a90ade))))) (q (q (q (q (w 0xa2c71683bb18aa 0xa403280a9036e 0xb42032c121029a 0xbc0168557061a) (w 0xa2c5268c55089a 0x48603e814d0776 0xfcc01781091ced 0x484277862100fa)) (q (w 0x1960328401029a 0x48645083310ec5 0x16ea032c00300c9 0x197c37086771956) (w 0x31720dbc6d91416 0xa2e2c9858f0812 0x386450341b7836e 0x1c7c4418c470812))) (q (q (w 0x3d920dbc1b710ea 0x22044558a0708f6 0x6dc439871d1152 0xeac16882d304e6) (w 0x2814594802519f6 0x2ec054817f0afe 0x188429384e109de 0xa400381c30c6a)) (q (w 0x6de032814d0006 0x1bb44988c671a61 0x29ac1bd808d004a 0x1134299857f06ce) (w 0x1940f384fb029a 0x34a442d437b836e 0x13dc278886b111e 0x136623d845687d7)))) (q (q (q (w 0x33ec6a1857f07e5 0x7a4698437b86f6 0x36146a380210592 0x2a42c28c671ade) (w 0xfcc1fa83c30176 0xc67d8d4307b6 0x5340db844d00ca 0x12dc5e9402186f6)) (q (w 0x21ec44c88951a56 0x197c33b41e990da 0x377c2d286a71cca 0xa145a1437b97a6) (w 0x6f405d88fb159e 0x227a05dc003011a 0x12dc2b7871906f6 0x2a47008dc71b86))) (q (q (w 0x53400381e90176 0xa40bf802105a6 0x860db80650006 0x217c44f838710f9) (w 0xb440f38d308177 0x820dbc4fb059e 0x12dc45041e98802 0x2784142c47b1692)) (q (w 0xeac6d1856f10fa 0x19401084011652 0x2a428980651b86 0x7a45024065829a) (w 0x2b4010807d00ca 0x2302032c02100fa 0x1c8203ecbe3116e 0x9451640ad80de)))))) (q (q (q (q (q (w 0x1e1c701886e83d3 0x24ca289c56f06f7 0xc3f145378cbe 0x186e0758a988a97) (w 0x155a05ccba90171 0xefc53a46a1830e 0xefc63285548da3 0xc0438c4c8ddb)) (q (w 0xf841f285868fa3 0x1f8e1038f0687cb 0x324a42dcb3b0e8d 0x33aa44cc4b1095a) (w 0x1f9247dcc93083a 0x2aa23f2c65d129e 0x81400189a112b6 0xc6c5f98e9c9227))) (q (q (w 0x2ccc4ed8dca9273 0xe402c805700a2 0x26d600187690eba 0x1d742588c93135e) (w 0x26443678456935f 0xf8423d8ddf0d36 0x12bc51c87590806 0x26d41de84ad150e)) (q (w 0x1b3e4d787690eba 0x6fc1ec858519bd 0x1d7401c856d0e9a 0x18421ecc0030ed2) (w 0x2c4470f82871c2e 0xf643b284e91c66 0x1d7401c84050e46 0x1d4c49c80030ed2)))) (q (q (q (w 0xcea49cc6cf135e 0x3d144d9862516e2 0xeb43804625837e 0x1c8a1d6c7531b92) (w 0x1d1c07480db0172 0xcec5a680bf075a 0x24e45e787530636 0x171a1d6c0a90ed2)) (q (w 0xc542ac86f11e92 0x163c10585551416 0x34c458884e109de 0x1dac1d689b304e6) (w 0x189449c8bcf0ece 0xc3b4875d0072 0xf643b243ad8ec2 0x7fe1d681ff1972))) (q (q (w 0x2a445f81c50e01 0x41c028874713b6 0xe464988990262 0x3a7400187690eba) (w 0x2f6a1d6c75303fe 0x155c071847109da 0x11ec64b876502fe 0xeb46ab83d908ea)) (q (w 0x1d9c3b5875d0ed2 0x1d4c0ff8e9d1272 0x5fc7048300875b 0x11ec64b82d30bce) (w 0x172c6ab8beb0df6 0xeb40f580571132 0x2f3c0ff87511d3a 0x1d743b489390ece))))) (q (q (q (q (w 0x1d920ffc7530ed6 0x2fac2b682d31cba 0x2a43a9876b0b4a 0x7fc02d805513b6) (w 0xc3b4875d0072 0x1d1c06d8b0e875b 0x1d9c367875b1c06 0x1643b58751075a)) (q (w 0x16c02a89db0152 0x1c8c001803903fe 0x1d4c3b4875d080a 0x287c1d6876687b3) (w 0x7fc02d805907b2 0xc6c18a8e9c875b 0xeb41de8c9287b3 0x7fc02c805b07b2))) (q (q (w 0x5fa0ffc7530eba 0x29a459d876711fa 0x4d409887510e8e 0x192c1de8899020e) (w 0x1d3c1a08657116a 0x12c43a981ff182e 0x28e21d6c75d1926 0x3a741dc8f49178e)) (q (w 0x12c464983ad0636 0x372a1d6c7530eba 0x1d4c74e82050416 0x2a42bc8ddc8773) (w 0x5fc3998adf1512 0x1640288e9b1b82 0x9cc1dc8315020e 0x1d3c18d8e9d1366)))) (q (q (q (w 0xee63a981ff182e 0x1d842b78b0d0ec5 0xf64618874c87b3 0x19644d18a7b0ece) (w 0x11d426e83f70ed6 0x253c6ef817f09b6 0x305c1dc83410cba 0xeb43b4875303fe)) (q (w 0x2c8c0bf41ff8eba 0xee62b78762875b 0x1aaa1ecc3711ef1 0x1f941a045cb83fe) (w 0x8b2312c75d0b96 0x13a42ca46cf81b2 0x15bc2b687630eca 0x305a391c1ff0152))) (q (q (w 0x3a445e98e9d1ea2 0x1d4c3b5875b1402 0x1da43ae847b08a2 0xe245738da48fcb) (w 0x100c13984571252 0x1d543af8ceb0626 0x1da43ae847b0ed6 0x41c099885a9273)) (q (w 0x242432289911272 0x1bac370831b0cbe 0x2f4c2de897f11be 0x1d4c3d1874f182e) (w 0x1d7423d81ff0d56 0x1d8a3f2c7e50ed2 0x37c47b82cf0aca 0xb4c7ad8c170acb))))))) (q (q (q (q (w 0x1d4c3f28e9d12fe 0x1d7423d81ff0d56 0x15947ad47e58ed2 0x36822b2c76905a6) (w 0x137c0238389014a 0xc0422b845b1bbe 0x192c4c8894f0606 0x216e23d86570cba)) (q (w 0x2f8c2b2c565182d 0x1d7c3a88e9d10b6 0x1dac00787550e92 0x7fc35587530eba) (w 0x100c2cd82730ed2 0x216e3f285a30b32 0x68c28583711ba5 0x232c49484571c36))) (q (q (w 0x195c32d897d1322 0x1da43ae847b0ea6 0x142c1c684f29273 0x232c49484571c36) (w 0x1a6c34f86451322 0xcbc2e184db0d4e 0x305c49c8341068a 0x100c42d87a30e9e)) (q (w 0x16ac2cd859904e6 0x1d2423d87e50b46 0x1d4c3ae876b0ed2 0x1742285c1ff0d56) (w 0x2b8c5a480a50092 0x2d4c20e875b1402 0x73c05f85d91256 0x1d243af89290576)))) (q (q (w 0x1d7400787690eaa 0xcbc195850b02fe 0x1e8c60b874f0ed6 0x1d4c0ff86ab1d3a) (w 0x1b8465a84da8b33 0x1664321897d129e 0x305c3ae876b0ed2 0x7fc3558e9d0f46)) (q (w 0x3845b145998ea6 0x1d8423a8e71198e 0x1f967218b228b87 0x1dac2cc88c70a89) (w 0x10743ad84030eba 0x305c285817f0fca 0x7fc3558e9d0f46 0x5998ea6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(9,16616688727486171559200523809223426057),(14,103375185313602399407587400),(16,963873136876585095),(19,1058463572458291264),(20,117660026224704),(24,7305734908138730094727),(27,1040432129505370247),(28,1035928528602734689),(38,4462669911486872341406305186078859),(46,66800604784012299213062283),(47,12215115830),(48,819723859510845494),(50,117660295028871),(56,71031107201812666079772703),(58,163421989087055435124835434502),(59,129207784300683),(62,37782289463144991978414102),(79,71032915325060443387666582),(81,14564114486),(84,1425454),(85,282270278373146871828672757766),(86,648586519216644111),(88,37783396443450693089165368),(89,4612172457769041354800),(92,64683139704580399499280409),(93,1585393527033741392),(96,8928940288138948984946),(97,7342448204467465871385),(124,7159938205905548295122350609023005),(128,517506996904778819903873876014),(132,96218408689806),(133,4611978784841981575194),(142,122407096840672632358789126),(143,1026919682966642856),(144,1035913683047817277),(161,63475320946320323218677814),(163,207262304403512),(165,1058470720290775182),(166,16308986039),(167,4464580488581832212536),(183,968374535803076759),(187,9262120995),(189,262473513392659557448776220682),(190,2028404386284037923462673126735878),(191,1753174),(192,106663836205190),(193,106664104640646),(194,102266997989527),(195,15234842758),(198,14905419600110310195234),(199,106663970422918),(200,106664238858374),(201,106664775729286),(208,8412526041763293757582),(210,11437526291494759424041),(213,1035927976296177703),(215,10847144907794660253702),(219,8597025012095827361942),(220,1040455771018895529),(221,120410483187851),(226,14698029195),(227,8929210522808557289586),(228,1035927981128999046),(229,1035927981531652230),(235,29319698112935438443733009),(237,100617193595030),(238,1053944579802652841),(244,13959880839),(250,10994736874783114616842),(251,10994736881380184383498),(255,10470121500),(257,1040418382992457758),(262,837765199746654346),(263,1053944579064430763),(264,1053937981860438154),(265,1053944578930204810),(266,1053944579064422538),(269,2332739577330310856679650824142879),(278,87421510402183),(279,1058470170803470504),(286,3288653839),(308,247603725700719154157431570448),(310,824254950418817166),(319,19109802627395240610011181250073083938),(320,11289920813158069854226),(321,11289920815357093109778),(322,569488991840890959220353679434),(325,111833681639768119432634418),(326,102266796671155),(327,133053122248883),(328,133053390684339),(330,282270278373169389826809610246),(331,2312442301262406305528384630046738),(334,15771771019),(335,14020966716625669070901),(341,1103507265045233832),(352,1445703864736694294),(353,1418702609883955260),(354,4766930814040091064588401508540555),(358,3394610782210705539086),(363,40380067302790532243946849354548101255),(369,1441187618846318617),(374,73148682898672905106964619),(375,2028399433919380983149711151349784),(391,100617059385513),(415,128658297241686),(430,1666430276136091730),(431,14794739153262386675778),(432,126456119214177),(433,1035948325181456589),(434,69823804979436289380245643),(441,12765556771658043711519),(442,1468229558448218118),(445,569518310358178057068713828399),(446,1040450275608436886),(451,1585333595798167632),(455,129206643695786),(462,936857585822449803),(463,8670996655769617268930),(464,1094502817254269082),(465,3579078221851175133210),(466,127007620407462),(467,1950094376806244369),(468,133055538471123),(470,118761349767254),(471,32039338462682140754927626),(475,4908925024818504155233116794601500),(476,126454306562076),(481,1053962173263995018),(484,1040432681274720302),(488,47688082829932397457944366957449158682),(492,7342448203917374709791),(493,13758939278),(494,11437373169657520111647),(498,127558181560496),(499,104579573292723340455665695),(501,1666464917665529957),(514,4464548965583463874585),(517,126456051449903),(518,8707921672960638042284),(520,117570471193471488694116358),(521,32947139636544433371283490),(522,12470512453668838203410),(527,119861130461395),(528,133055269994707),(529,1089990971020722311),(530,133055538446547),(532,846853145309220564801958363154),(533,2028471242300489109506482273075206),(534,7018003432872599576236663391862794),(535,128655074705455),(537,511805285337479959051515517612377982173218),(538,828762948562706567),(546,9530122311),(548,111063963394187),(549,133605495578802),(550,16242229475),(554,127007150432391),(560,1026940026482221198),(584,126035128903319903525101618),(585,37783396497493888617611320),(586,119310770569368),(592,1026937276830630082),(613,2211030263823540322784191168659484),(614,120408268595264),(615,8412710713539151020189),(616,26297162157928486757777430),(617,37783211921946417352228890),(618,130306960687260),(620,12618117935304398225478),(625,194620672491619),(626,10847144907794660253719),(627,1621353595046060072),(629,15772262570),(630,133056142303399),(631,16242262243),(633,31738066224962816346259490),(645,1094498964734664732),(646,129361814882671981649944602),(649,69521278119894779873943599),(650,4464634540575601393744),(652,128106460790951),(662,1621353597059530792),(665,128108541313192),(667,15975443353523980722193),(670,8670996655768476369050),(671,7708172341677700124820318760296474),(672,123617129618052973334986786),(673,127008761045161),(674,1585335794821455960),(676,13023964332520536506428),(677,1053944579668435079),(688,1639370194860736556),(690,702635763267215388),(691,127557107581101),(692,130307833028780),(696,87421510402094),(710,37783396492990288990240824),(712,916113412467674390415538610231),(714,8670987639222433071242),(716,73450582172519963556200476),(726,36272091640008663909163026),(727,13724936101522781667380),(729,16443449524),(730,1053968767111405629),(737,968359690852048924),(741,10470080540),(743,15435563055),(744,14351864145614343323654),(745,68915597837597185557201049),(746,8966144541155210436783),(747,14647012050793696149510),(748,14315123789751604543522),(749,2312442300355490579888528234397714),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(753,3449143),(754,3514655),(755,3547451),(756,37782916774058281973399612),(758,118211594018951),(759,3481873),(760,3547409),(763,3350805),(765,3449113),(766,3514649),(767,3547417),(768,284361177655804617240852458975203837999482091549876258),(769,3416349),(770,3547421),(771,936857586359476391),(775,2810177),(776,1094498968896454834),(777,14499591230488700059682),(778,1032515441575152628765896966170),(779,14794739135668052885538),(780,14499591248083033849922),(781,118211594346631),(782,122407096840658888262115334),(783,14352026281799475060742),(784,127008761110663),(786,61056509689056674575745052),(789,3350827),(790,3383599),(791,29319808829428677921341469),(792,118761685909639),(793,3186995),(794,127558852468871),(796,127005405601927),(797,127008761045127),(798,16443408569),(800,3209985700644520189966),(802,3547447),(803,529893347551166240492519604253),(805,3383611),(806,3416379),(809,13872496542762679066649),(810,9262121027),(815,3547457),(816,3187043),(817,16617236399593237087901235419493253126),(818,6863017558368784269427),(819,1044962122311065775),(820,215511393419310),(821,14942313105852063088706),(822,15052993570294320398402),(823,3187015),(826,32040223946946570214768650),(827,96722736412686113875361809),(828,224307486441518),(829,8633913992245169700999),(830,3187027),(831,3318099),(833,1860035030454681622),(835,1040456872677785742),(836,3514711),(838,2842945),(839,3394610782212584628246),(841,3514715),(843,15237960912789815353375),(844,86870680715294),(848,1058456974516109446),(849,10671480878),(850,126453099315302),(852,133050169081970),(853,85771169087516),(856,133603683025030),(857,129207314808967),(858,8744783628215158063246),(859,13318999627365622546498),(861,3383659),(862,15772434637),(863,96218407903247),(864,32947139672586426409041964),(866,128652122570858),(867,15705358563),(868,7896143322233626288267),(869,1090000867430719627),(870,71032804604055358147092637),(871,87421510426759),(872,129758144094347),(873,3416435),(874,3039519),(878,960738189015586725194300145681),(879,129207314808974),(881,102266796662953),(882,1058442130840871051),(883,11585118278274758623261),(886,129758144364683),(887,1026919683100868776),(889,11584848044703789326362),(890,1441187618846343197),(894,1711502556964552764),(895,5608458770086332391440),(898,2454431560583041301546289728946210),(899,12618090910408166268950),(904,8633918497494601515146),(905,11437733493362508881970),(913,8966027449213830529052),(914,711652309981650974),(915,73148683042790293212610695),(916,126456319918127),(921,11745321099),(922,117570471175457090184601610),(925,125904752975896),(933,12618090910408166268998),(951,4464634531228745654297),(952,765698808541700142),(968,37783396492985339442855992),(969,9262121080),(971,100064820248630),(973,102263843504186),(975,9262121024),(978,7158183480143924772998),(979,27808651550416138681237526),(980,8634116660276319305863),(981,963869287847886934),(983,119856029548634),(985,9262121056),(987,133605831188693),(989,133605831123122),(991,309512818472836928721450778650),(993,282280554095039643588122443794),(995,98967590600828),(996,37782510941179011878084630),(997,2066283061724846432270),(1000,1035930730847658123),(1001,8597218666330316988586),(1002,1441218405574451217),(1003,128658296782878),(1004,12765583798204147130397),(1005,116009685147786),(1006,2398346975798534291481),(1007,118761685434503),(1009,1058472918575865991),(1010,1094498968695095431),(1015,86444690144583331139248159),(1028,963872582959571002),(1056,8634116677871190278348),(1067,8043744286519219970071),(1068,1414224301640867890),(1070,11843327642267988451354),(1075,117656066662489),(1100,909812896971366493),(1111,1026942225639678146),(1112,13557153873),(1113,13557637262),(1114,3383583),(1115,2629919),(1116,824242854582894622),(1117,126454038577241),(1118,11437373169657520209951),(1119,2398346971400487780369),(1120,1288079525166702614),(1121,10552519497145815859222),(1122,6420237140058287759494),(1124,157784281120816),(1125,3449209),(1126,13289005198),(1127,1445722008624889912),(1128,8596979942010934272056),(1129,837722313356206107),(1130,1094503917638443206),(1131,8412692696941886718105),(1132,34760196396652087829258262),(1133,4464634536726975152184),(1134,15704457263),(1135,4464634536726706651192),(1136,2892063),(1137,194073399123990),(1138,3088695),(1139,581898014827471957710263787675),(1140,157786428866640),(1141,2892091),(1142,1040432130981806131),(1143,100617126535303),(1144,16617053857906804222971016431100248073),(1145,4464634531777360625712),(1146,3579064711049407315990),(1147,1040432681274515591),(1148,129207382008018),(1149,8966085979514969268317),(1150,1094495670428688586),(1151,129205905006731),(1152,8412710711340798976150),(1153,1026940026280788110),(1154,8412670172346411663499),(1155,188580270710872),(1156,3547423),(1157,1950108670390165518),(1158,129758144512043),(1159,1058448728514674830),(1160,129206576586894),(1161,8412557566959812698140),(1162,73450877464594764998754476),(1163,13557153863),(1164,10551947485560669921311),(1165,455617246170867498827846647839),(1166,1288079525166702606),(1167,120960977518731),(1168,106393515870361244291309648),(1169,106664641511558),(1170,7158160953350030549130),(1171,968374535870169230),(1172,11437526296992653131814),(1174,851283146058317978),(1175,11806479192865622130736),(1176,1053962173532438726),(1177,11806479192865622056977),(1178,896312544523829383),(1179,1292583126337929242),(1181,1288059732078305294),(1182,123617277192009961460531234),(1183,2629947),(1184,7674737343057508827270),(1185,2398346971950243561486),(1186,37783396492985339442847800),(1187,4612172460518827057181),(1188,117657006293078),(1189,8486322025257252274310),(1190,123615100291544634567647238),(1191,3514721),(1192,2892097),(1193,176478126571600),(1194,10588683330128273858582),(1195,3579082725447916797974),(1196,37783211944481458322112560),(1197,102816485294234),(1198,37782916774058281436413978),(1199,3383643),(1200,1012672734756945604285275889698),(1201,128658296979510),(1202,2580767),(1203,36574286124867380446683161),(1204,386275075653531635507761176635),(1205,29319845686888028321480733),(1206,9262121084),(1207,6862904954082770862138),(1208,1441220608355999797),(1209,127008023118026),(1210,14020088509750865256508),(1211,3579082729848245289008),(1212,87420771762222),(1213,71032730821593108833190022),(1214,3383607),(1215,4464634531777360658488),(1216,2629943),(1217,2398324453952576495638),(1218,1032515439619671655611281924127),(1219,2810167),(1220,2066283055127776673814),(1221,3449175),(1222,1292580927314640918),(1223,3247018808625449877526),(1224,3383639),(1225,3088727),(1226,10588822942266880737311),(1227,1292563332980850710),(1228,262474119626695491017844785186),(1229,1040432131183337622),(1230,117659958714422),(1231,2892119),(1232,842260551895662620),(1233,3416445),(1234,6442917943),(1235,12214599737),(1236,96768768688287),(1237,14315123807345938333762),(1238,34760011924705551143452694),(1240,16309330098),(1243,8080642278820653785222),(1244,8670811988390934077609),(1245,788217356300238987),(1246,842269348257251467),(1247,14430003350),(1248,96768768565387),(1249,963870386419859479),(1250,96217939001494),(1251,1094504467595583658),(1252,3416411),(1253,2842967),(1254,1094503917571162290),(1255,12765664863547799822362),(1256,127006881996969),(1257,1035945575462789254),(1258,114362498277535),(1259,120960977617035),(1260,1044962120432017583),(1261,1040432130981970062),(1262,1022417731398590602),(1263,8486484121853924925523),(1265,85766269542459),(1266,8486340029205837258813),(1267,8929061886975671803965),(1268,120407194779787),(1269,1053928081825734717),(1270,15503745190),(1271,2398328957551734079502),(1272,117269494144196338226946082),(1273,15369650290),(1274,842269899086880907),(1275,71031734548770148672716938),(1276,127008022642771),(1277,130305416896654),(1278,15704260655),(1279,15704899680),(1280,14631010397),(1281,972895730300936330),(1282,127007552815239),(1283,1441187618644942865),(1284,544759813427198308464242081834),(1285,3383667),(1286,3039553),(1287,4612208495362153349176),(1288,3039543),(1289,102816753819802),(1290,37783396497499936803749944),(1291,226503757889592),(1292,1445688469694595098),(1293,571983612963129057768741756954),(1294,1094477526070509718),(1295,1094477526070542490),(1296,1693481561117065272),(1297,13872496542212319518776),(1298,309521584070553912365539541018),(1299,86869271273502),(1300,128649974456375),(1301,32040297801453765893636102),(1303,13651153631026661179442),(1304,4464580488031405129753),(1305,96217938870406),(1306,8633913992245169733770),(1307,121510263619773),(1308,986400482137440410),(1309,83567246254135),(1310,2398346977998698528794),(1311,1053944579064004651),(1312,37782510941183410327478320),(1313,6863008486290155315225),(1314,1058472920522350800),(1315,125358554357954),(1316,94909605356646480700850202),(1317,129207784136843),(1318,129207314727054),(1319,1400667867993014320),(1320,133606434529344),(1321,11806461178466844139537),(1322,1288077325875011598),(1323,96216797241383),(1324,1058448728581857422),(1325,981872140209569820),(1326,819742001720664094),(1327,13086695479),(1328,13651108582383788974135),(1329,103915594293390),(1330,96218677321870),(1331,8633913992245169840270),(1332,11585073225236054728730),(1333,13490045063),(1334,986391134678106271),(1335,14698438810),(1336,119861331779735),(1337,129206173704365),(1339,1040455769877454919),(1340,1396207697464320022),(1341,14020088512500852293692),(1342,12215058489),(1344,91819892490375),(1345,118761685852310),(1346,1058470171273388209),(1347,1094495120404332698),(1348,127008023068814),(1349,118211594215559),(1350,8412710711340798935190),(1351,127000640020519),(1352,114362766712991),(1353,14430060745),(1354,120410617782426),(1355,4612122915974116999197),(1356,118211594076295),(1357,963870937316548747),(1358,157239759593498),(1359,13872496542762007986201),(1360,86744892187379471762055193),(1361,111063963394207),(1362,96217670492299),(1363,1562782060006227994),(1364,8412557569709665673355),(1365,1094495120471548054),(1366,71032878224384719387189382),(1367,1058471271926030475),(1368,129207314809030),(1369,13651153631026661310546),(1370,34759975017706603835285526),(1371,173179591688272),(1372,309514329630174494103362068497),(1373,3579078226246335963158),(1374,4612122915974116933661),(1375,1288077324264357913),(1376,986391134678147211),(1377,1044962122311065646),(1378,3394610777814538117142),(1379,1099011915513651410),(1380,1292566082363932698),(1381,1441220604597829661),(1382,124807925784691),(1383,1053962172860842122),(1384,3579064714900986707990),(1385,515043205641529215043431448602),(1386,8412683688093163208843),(1387,3579064711049407315982),(1388,1288061931101593622),(1389,127008023134358),(1390,12765709902292852490266),(1391,13959913611),(1392,29319845736440269612998687),(1393,3579082731499056414746),(1394,35063091961364546388115530),(1396,6715330998190666883126),(1397,1099011914909311159),(1398,12765561280205473407007),(1399,309521584070576447957808717883),(1400,819754099772031030),(1401,1058448728716075162),(1402,102815746965565),(1403,2398342468350616248334),(1404,1396214294534086678),(1405,1292563883072307222),(1406,2066283061724846440470),(1407,3394610782210705539094),(1408,2398342472748662759446),(1409,12618009843415447429145),(1410,1089991520709730443),(1411,188568324718606),(1412,3247018815222519611406),(1413,3247018808627060531226),(1415,87421510402187),(1416,127008761110697),(1417,1704131),(1418,4612208495364301086808),(1419,4908882922159794449636719311118394),(1420,13651613000388079149138),(1421,873798943695257734),(1422,120960977600651),(1423,1950127362490695709),(1424,873795096478564507),(1426,59845407153655641257795606),(1427,13556654151),(1428,13960298631),(1429,111063963197575),(1431,4464503924087350042638),(1432,63140865388218089759925032312006836290),(1433,1094503917571096746),(1434,1589839395187032124),(1435,127008090284242),(1436,2515308503280075497729613917339700),(1437,1288077325875011610),(1438,1026919683100909743),(1439,1765468785135386664),(1440,66196141802114400809312278),(1442,1040455771153162409),(1443,7708093146764150929878369727389722),(1444,3579082731499056414794),(1445,52174511276858908223245567086349860904),(1448,7933054830278254051511),(1449,133605831114962),(1450,96768433053742),(1451,130872714015405558066536474),(1452,93469159071790),(1453,986403780672577675),(1454,4462635249165255837419295248351370),(1455,13651113095330674655303),(1456,282280554205729115229634494482),(1457,1026938922607952007),(1458,1040432681274704047),(1459,13288743054),(1460,9530122315),(1461,3579078226249758760989),(1462,7626953570371634206016490371997718),(1463,129206576210059),(1465,32947139632030936394186758),(1466,8929061901823307538601),(1467,9731956782),(1468,101167352037399),(1469,120410079993883),(1470,1288114711418036255),(1471,118207567044691),(1472,3039579),(1473,8929061901823173116039),(1474,129207314751630),(1475,1589819052812550214),(1476,113652309244507546731610189),(1477,1666456664415027250),(1478,1040428282691272873),(1479,1414215499172503594),(1480,968374535333167168),(1481,8929206035155875692742),(1482,133605831155925),(1483,8523368657783845109894),(1484,819750800968704143),(1485,15772016779),(1486,1058449279075868826),(1487,1094504467595583690),(1488,846853145309220565352855535686),(1489,1094503917571219669),(1490,297140974714950986839901093940),(1491,129207784661197),(1492,117657945710681),(1493,517249969341432039186687935647780430217282),(1494,11585253399457786454071),(1495,2535600811265774694448609651712017),(1496,36573585126071831024336951),(1497,14905428604010761609222),(1498,127008761258150),(1499,29319845722916825340444701),(1500,16443408573),(1501,97318255845422),(1502,1040450275608019079),(1503,4611951758295274070038),(1504,1089973926376063130),(1505,71032804491454371071328398),(1506,936848788454162486),(1508,846779546028187787),(1509,1058449279075721355),(1510,118211459817607),(1511,1089956879851757596),(1512,1666456664482406482),(1513,4464634536726975143992),(1514,1585335794821365789),(1515,259998238514953939953316651042),(1516,8560329705972183711912),(1517,1089973376687325334),(1518,8929264565456209174663),(1519,8412701705241055772811),(1520,3579064714901121007638),(1521,1441220604597854264),(1522,1441220604597854256),(1523,8929070911221921120426),(1524,13557637318),(1525,4612208486566060326968),(1526,47757034401222688613269534),(1527,1288059732078313497),(1528,8412701700842472407194),(1530,571996609764109550677930729494),(1531,9003105606939157643476),(1532,1441218405574606903),(1533,103915862720668),(1534,103915862761628),(1535,127558852821207),(1536,100617059377291),(1537,129207314882773),(1538,1089990971020664967),(1539,134705946779861),(1540,968361341193633888),(1541,12765561280206010458189),(1542,8412701696994047139994),(1544,8412701696993644462222),(1545,1094498968359354550),(1546,129206576070795),(1547,819740898450939932),(1548,114362766680203),(1549,129207784571019),(1550,8634058120078233428106),(1551,1026938924285812871),(1552,1094498968963571890),(1553,129206576586950),(1554,15772262598),(1555,8966135553749580988598),(1556,8929066404873044705419),(1557,1040432681274695830),(1558,873794544507895942),(1559,13087662239),(1560,968388281309192331),(1561,8523413684433464967302),(1563,127008761372838),(1564,8523413693779313803398),(1565,129207784661162),(1566,127008023134231),(1567,93469629538350),(1568,11437499272096421175334),(1569,15369691238),(1570,127558852731046),(1571,119854821285981),(1572,127008760782983),(1573,93694961005834405492809743),(1575,963870386017198219),(1576,10200784913),(1577,7158165463547801493642),(1578,1089991520709853338),(1579,87421442850832),(1580,11585118260682304167978),(1581,127007552954503),(1583,129207784546474),(1584,12617969311018801094687),(1585,85770296361021),(1586,13960044683),(1587,129207784399021),(1588,11031450212346624032774),(1589,1089970077414260850),(1590,579424854020289055635369484460),(1591,1058449279075737739),(1592,7158183480145401471146),(1593,810742502202261534),(1594,6899893027719043416128),(1595,98967590600768),(1596,133603750527158),(1597,69823878815974173909106862),(1598,133605830893746),(1599,873797845257543823),(1600,20771215915288153484462613428554760226),(1601,87421442588700),(1602,1094503917571063974),(1603,1094503917638443174),(1604,102816753819818),(1605,8375664084311025746090),(1606,121510666354899),(1607,6862977020473640075402),(1608,842269349196808334),(1610,716157561896435770),(1611,702645111263797276),(1612,981868288160776281),(1613,981886983817895994),(1614,702614324535320603),(1615,968370137823658119),(1616,3357676757270472679438),(1617,968374535870038150),(1618,968374537145409671),(1619,4612122917624928157722),(1620,66497856748214234832306316),(1622,1058470170803527855),(1624,1040455770549117063),(1625,96768768532615),(1627,810745251451093022),(1629,126455515430942),(1630,1053942929327112222),(1631,129207784300717),(1632,1597582),(1633,68915745429563624255717533),(1634,8117553796211801309340),(1635,118761685377159),(1636,990912328639144093),(1637,981871586695684126),(1638,73450914551760238665105602),(1639,10201276503),(1640,129206173687981),(1641,133605830852786),(1642,5829855740962542395422),(1643,8080547694432385982598),(1644,14362542169),(1645,7932924206644854997131),(1646,1089954680358510679),(1647,96768768655499),(1648,8929075414271926919334),(1649,1058472916629209118),(1650,1053962173062168714),(1651,1089990967061004381),(1652,7158183480145334190214),(1653,115459191160925),(1655,4612208486566060294173),(1656,120406858768467),(1657,981886983818403975),(1658,8670996655768073355406),(1659,601694174053664785228046057536),(1660,2213875024314985848846),(1661,101167351849095),(1662,545876061361665667304111665923973613715490),(1663,1418681715068755994),(1664,12987489696179685089360),(1665,37783396492990288788676637),(1666,127007552839815),(1667,13490184327),(1668,7158165463547801419914),(1669,1058446529491361943),(1670,11745222686),(1671,517286689366230118061172669833153459150879),(1672,114360954577031),(1673,98967590600824),(1674,1058472370631721099),(1675,8412701692592913498251),(1676,7342241038884607229974),(1677,7342200505937735188502),(1678,1020159311048953521966351392824),(1679,53332555817024),(1680,8486322015906839584791),(1681,1058442681200779430),(1682,968375087236792473),(1683,1094498966815842487),(1686,1089970077414260853),(1687,124806650757288),(1688,8412557571359201657000),(1689,1058466322445623431),(1690,8670843516337842946223),(1691,124523971651311920491274296),(1692,1099011914909573335),(1693,1094495120471548039),(1694,1058466323049701515),(1695,68916852234211894783967389),(1696,7932973748439779303562),(1698,601676641603635984366515249166),(1700,85222285762590),(1701,8486150848332190588975),(1702,824254950485975175),(1703,968374535332282392),(1704,1058470169125691562),(1705,1040432681274720431),(1706,69823878640316744065187990),(1707,37783396492990289057349692),(1708,11437499272096421175318),(1709,824246153117777944),(1710,1053941280395296874),(1711,1026919682631098536),(1712,15705358383),(1713,8043618172539943247899),(1714,571996609764109550677863374870),(1715,1292596872448065586),(1716,128655343173679),(1717,128658297012282),(1718,126453099315247),(1720,96768767647783),(1721,27808651491857247890653213),(1722,8043600154838469697559),(1723,1441235451695824951),(1724,10552519497145680912406),(1725,1035926881885814886),(1726,65288783413194361027068039),(1727,8966144560948835467414),(1728,8043618185727237677083),(1729,129207784317098),(1731,15436021867),(1732,777516413555760094553181634604),(1733,7932973744041330139274),(1734,2398328957001978265617),(1735,1990851),(1736,1099011913835569335),(1737,93469830922286),(1738,96768768680071),(1739,128658296619142),(1740,1288055334031802385),(1741,96218677297287),(1742,96768768688267),(1743,52174349017582079009859655311515041832),(1745,15436021807),(1746,123315045737123898500644930),(1747,104881067035475740862144538),(1748,15704457319),(1749,96218610188430),(1750,96768768655495),(1751,114362498031755),(1752,188022327369750),(1753,96768164479022),(1754,873795096142897198),(1755,96768433111086),(1756,71946777714159531832689697108019986472),(1757,1094503917503504448),(1758,128653464035358),(1759,1425515),(1760,3209985700644520189978),(1762,96218677321867),(1763,15436054575),(1764,2398346971400487747601),(1766,842268248410013742),(1767,1693453525650997364),(1768,8670811983992618975386),(1770,136128400686889749762659555718424179056646),(1771,15705358400),(1772,96218609991815),(1773,837753097937174585),(1775,1585333595798208599),(1776,15703998511),(1777,37783175050993312446734358),(1778,16376553667),(1779,11437526317883373985814),(1780,1040432130646196270),(1781,1441187618644942863),(1782,824255500577480846),(1783,12618469225971206258775),(1784,819734301381173264),(1785,13023946287331674546193),(1786,873799495061684358),(1787,15705358456),(1788,981863890114289680),(1790,10588723865274370351130),(1791,711631420401696798),(1792,15435825199),(1793,4612095881731566329887),(1794,206716307021912),(1795,10588723864723809083418),(1797,15571148995),(1798,26296534905579585715617823),(1799,621570422366511195),(1800,981886983952621703),(1801,8523368657784785125570),(1802,127006680727726),(1803,1094492919233421465),(1805,113643491624268673533354039),(1806,6715425585332478287929),(1808,111829881506892948957519927),(1809,1053962166686457949),(1810,100066161795102),(1811,1288061931101593614),(1812,73450656238788712510881960),(1813,10552519497145815891982),(1814,126454440779806),(1815,8043613682685285965914),(1816,837753100084912186),(1817,1094503917571096749),(1818,83571206004825),(1819,85769960824925),(1820,102266795671609),(1821,11806479223652350386231),(1822,8670987648568281907338),(1823,133056342933551),(1824,127003324899409),(1826,981886981669904411),(1827,86446239720610822038478870),(1828,1022435325195247754),(1829,8117553796212875042955),(1830,127008090284182),(1831,1058470170803527819),(1832,8523422702080295075982),(1833,126454038126616),(1834,309519770017737200168606097422),(1835,96722736412686121257410616),(1836,1040455770481967273),(1837,1040432681274490926),(1839,8523422700977024843915),(1840,188030850195478),(1841,15705358460),(1842,133056612319346),(1843,8523382161436170436782),(1844,1058472370631991435),(1845,128658296766492),(1846,128658297274458),(1847,8633724803119682150415),(1849,11584825526706189361181),(1850,11585118260681968443421),(1851,15705358510),(1852,1441251946517766192),(1853,107214061944976),(1854,963869287847886937),(1855,129207314726927),(1856,129207313866835),(1857,117660227149882),(1858,981850695974756381),(1859,711652308370792478),(1860,73450656103665879947215002),(1861,126455515267206),(1862,8523368657782637453447),(1863,69519950035413760782483590),(1864,4612208489316584456252),(1865,70729318626425204192133254),(1866,1026941124986773643),(1867,1040455773166362759),(1868,1058470171944280203),(1870,102265050898493),(1871,873796745746006182),(1872,945838393240854617),(1873,842260551895662712),(1874,7158183480145334214790),(1875,1022419930287661190),(1876,7932942221043364503687),(1877,873801143792525446),(1878,96721223748140282277273656),(1879,6530440166308080459798),(1880,64986920965243517535608970),(1881,96768432914478),(1882,86447125146319662665621518),(1883,8486322025807343861928),(1884,1040451924875935949),(1885,8523368657783845150858),(1886,37782289463144991978414094),(1887,8929264583599828615282),(1888,118761685704839),(1889,963857191877664907),(1890,8043428983966091583535),(1891,8929205979070312210459),(1892,8929043853335708835897),(1893,73146838206245638688153714),(1894,133056611369007),(1895,32040223946949318993838090),(1896,12765709902292852555850),(1897,32947139636549381710479394),(1899,71032915171921012888821894),(1900,103371201321300479883870230),(1901,126456119214144),(1902,1035928528602538048),(1903,68725718605888),(1904,7969961829221736202270),(1905,34760011924706101771714630),(1906,1040455772025577647),(1907,968361341193633856),(1908,6973675500414187045006),(1909,1094475326912929942),(1910,26297162157915291007500302),(1911,15435915360),(1912,12765664862997775466522),(1913,11879653422),(1915,8634112172070593200299),(1916,819738700904136727),(1917,1414190210337841178),(1918,1012665177679242374300435759121),(1919,15705358432),(1920,129207314825370),(1921,19647073926775658361569294),(1922,12765583798203610259485),(1923,127005338452103),(1924,11437787561850562945079),(1925,114362498146449),(1926,940939006552453628518105317402),(1927,123314123386405015691821122),(1928,581890458266250536892253716618),(1929,128655075106870),(1930,34760196392146288641253398),(1931,117269494288329120636485649),(1932,8523413676186657964167),(1933,2398346976348290105366),(1934,8966103982366392066137),(1935,127005338452137),(1936,284752808613717738307371589654),(1937,37783174906860530037088278),(1938,133056611860594),(1939,73148535122020941823205399),(1940,3210102802479893921814),(1941,1000285777286429109445917474850),(1942,599234011818615493126381256794),(1943,15503802569),(1944,93469629595694),(1945,2398324453952106733582),(1946,708174849198727253695167913998),(1947,1058448728514699406),(1948,2398324455051618361358),(1949,129205167022126),(1950,3210102802481504575502),(1951,1445706064028319770),(1952,68915671624574580175487142),(1955,119857371389982),(1957,69519064447542895225200662),(1958,1062978719843836079),(1959,12987070844371909402653),(1961,12617969311017995788313),(1962,12618009843414642122777),(1963,126458199761035),(1964,70730646931614499184394399),(1965,702645112874147868),(1966,129205704024239),(1967,11806974655902626881592),(1968,68916852265730494031839371),(1969,1094492921246458006),(1971,55011954395986316409323546),(1972,129206173704362),(1973,129207314555050),(1974,85766202433595),(1976,9597673518),(1977,126453434867776),(1978,6826119560573618430016),(1979,71031550081329411241623686),(1982,96216865095744),(1983,129205905252491),(1984,71032915271017247859400838),(1987,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577877 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d242cc80490155 0x278c19585c315c6 0x1d7400785890eaa 0x1d6c50084030ea6) (w 0x7fc35587e5083a 0x1263b5850b02fe 0x257c24c83ab0c49 0x12420183410cae)) (q (w 0x1f9420e875b1402 0x142c0bf81ff0d56 0x1aac3a985650ea6 0xe40e4404983fe) (w 0x1d320efc02303be 0x312c52a450b8ade 0x197c4848645068a 0x1aaa2ccc6eb0acb))) (q (q (w 0x19ec3a645c381be 0x70c3b28a1d0ada 0x70e0ff804909d2 0x15bc3a68b3d1b59) (w 0x1d8c3b082d1050e 0x6f428546258386 0x70e0e187630c4a 0x3634380840103d1)) (q (w 0x32ca285c0bf0ea6 0x1d1c285874d119a 0x37c01680e51eb6 0x172c3b481c3004a) (w 0x142e2a387648387 0xc441d5854d03d6 0x171418d86bb094e 0x25fc37084b11402)))) (q (q (q (w 0x13843b485bd11b6 0x305c3b5875d0092 0x16742d187530386 0x11d423d83ac8a8f) (w 0x25fc2a38e9c875b 0x1da42ce85a3075a 0x1d4c0e18c170eba 0x115c0448916875b)) (q (w 0x195c3ac87231322 0x2f8c78e841d094a 0x1da43a881370276 0x70c60b876b0eba) (w 0x100c0ff86ab0ea6 0x15943458c608277 0x1d6c5008ae2894b 0x12943ac45c58eba))) (q (q (w 0x1714099841d0e8e 0x1d4c0e18c170e9e 0x5fa252c403020e 0x129423a847b0fbe) (w 0x1da435583ad0276 0x1aaa09dc1ff0eba 0x11d423d817f0fbe 0x17160ff875d0ed2)) (q (w 0x22641d5854d0a15 0x1aec4a784db0b82 0xd044bf86570cba 0xc6418981eb0636) (w 0x1d7402484e10ed2 0x1d4c0e18c170ed6 0x3c28383748a17 0x1d6433886ab08ae))))) (q (q (q (q (w 0xe4c26288fb0c32 0x253c2df84df09b6 0x19742d489911196 0x2f8c4bf86570cb6) (w 0x171428587511d3a 0x1da43aa875f0806 0x305c0ff876b0eba 0x4ee09d87530386)) (q (w 0x7fc09d83ad0d55 0x22411f874c8277 0x24a43a381651246 0x197c3228565068a) (w 0x1d5c67584db0d4e 0x70c60b874f03fe 0x165c75082730ea6 0x1da43ae80490276))) (q (q (w 0x142411f861e875b 0x16fc19781d50bb2 0x232c1a083451252 0x1a7c2d5865f0c8a) (w 0x142e26d88db0d4e 0x1d4474e8a1917c5 0x3c2858a010266 0x41c6e086ab0e8e)) (q (w 0x1dac3a4875f075a 0x70c60b874f03fe 0x165c75082730ea6 0x1da43ae80490276) (w 0x7fc54c86aa875b 0x4ec2cb83ad02fe 0x34dc28540498092 0x248c15d800f12fa)))) (q (q (q (w 0x1d243af875704e6 0x7fc3b5875d0ed2 0x1d4c0e18c170e9e 0x347209dc049017e) (w 0xeb634589910cbe 0x3a7418984a50a8d 0x129609d87530636 0xeb420e845b0eb1)) (q (w 0x12405f876b1402 0x25fc2d1859d0806 0x70c60b8769094a 0x253c26d813b0ea6) (w 0x1d7425283410cba 0x4ee3a981c3182e 0x5fc0e1c0e10d55 0x12409d847b192e))) (q (q (w 0x1260ff87690eba 0x70c23883810b95 0x7fc23d8c9702fe 0x28ba09dc4750ed2) (w 0x195c22981c39416 0x4ec3ae44a59e46 0x142e07286aa8277 0x594168830d04b5)) (q (w 0x1aaa2a3c089037a 0x18ec355456599f6 0x197c72b84ef1cd6 0x1e442de8e9d0dd6) (w 0x7fc3ab876b179e 0x4ec3b480490ece 0x34222e0c7530b2f 0x170e0ff87570b86)))))) (q (q (q (q (q (w 0x305a2e2c0df1705 0x17041698f5b0b86 0xee22e0c7530ed2 0xb4c3a685cb11ee) (w 0x1d4c60b87691eb6 0x1b7c3b243b98b82 0x237c2b68a0107ee 0xee43ae8bcf11b6)) (q (w 0x1da402485c10e9a 0x1acc35543b98276 0x15b450083f70eca 0x1d745e788db11be) (w 0x4ec3b4804903fe 0x1242cb874c8093 0x159460b40498ea6 0x7fc1dc804905a6))) (q (q (w 0x233c5f140498ea6 0x119c609413b85a6 0x25445f141ff9866 0x2aa4102892c8773) (w 0x160c303456599d2 0x165e1bf8bff186e 0x2e642e0c02b16c5 0xdba2e1cc371872)) (q (w 0x2140c345cb87b6 0x181e27c8e510116 0x172e1bf8c430b95 0xb440ed82a5023d) (w 0x11f45a4461f98a6 0x19c614386108c4b 0x592125c24b0c3d 0x1224058461f817e)))) (q (q (q (w 0xd0c4c082be8163 0x96c4e281a3017e 0x1ffc4ed889e8cf7 0x2294047867b0ad6) (w 0x20c44d4878d04ba 0x41c51f81eb0f1a 0xbf640c82fd05fe 0x5640aa806d0821)) (q (w 0x266c79387fc85ff 0x5540ab80bf00d2 0x20bc1a18657116a 0x22404186a88cf7) (w 0x1aee1c186a88d57 0x3145f782e115f5 0x1d2666e84de8e47 0x1aa23a6caaf1c79))) (q (q (w 0x71476687578d66 0x22aa3acc7e10802 0x2e5c431475f896e 0x337452288628f47) (w 0x27405a47df88ea 0xe6c2d480fd01fe 0x16f42fa8acb09e6 0xa7c67e82eb0162)) (q (w 0x1ef412f88ab1152 0x140443987e1111e 0x268c35385ff0cbe 0x136c34f88cb0d3a) (w 0xbac45445a9905e 0x197c2d483450fcb 0x1d7c41784db0d4e 0x16a63f08e3f10e6))))) (q (q (q (q (w 0x16a43afc4891151 0x20ba2d4c7590e82 0x1adc27347598fca 0x22a42de85bf086e) (w 0x1974465894f09b6 0x1f7c3ac8a070cb6 0x212c1fb83f907f6 0x1c744178741111e)) (q (w 0x22742b688a30b52 0x75a273c7e10ade 0x22a40ebc2eb0912 0x1d043f084e70d6f) (w 0x139e2d4871d105e 0x1b6c05a8a970b5d 0x16f4336866b0bee 0x3fc4548439013a))) (q (q (w 0xfec3ef84db01fa 0x223c42583f707f2 0x17ec46580330316 0x3b3432e894f0cb6) (w 0x1c742b7889d140e 0x1d042d484e705ce 0x1c7435b882f0fc2 0x1d0441787e10b52)) (q (w 0x393443140339102 0x15143ab8872813b 0x383207fc88108f6 0x341435442e7848e) (w 0x228c44e829d0802 0x10e63f0856d0ade 0x1d9c0838331117d 0xeec1ff86cd17e2)))) (q (q (q (w 0x1f8442688911156 0x139e21c871d105e 0xc8c2d4c107117d 0xeec1ff88ab17e2) (w 0x20bc44884e7102e 0x139e3f084390e3a 0x3c922d7c0e11c99 0x2b7c62a44e789ce)) (q (w 0xeec35989730122 0x139c2b7889d0dbe 0x3c9421c81530fc2 0x2c5c57a89768123) (w 0x11ec45584b71482 0xfc44b988c510c6 0x98c0a988811652 0x3c9445488730a6a))) (q (q (w 0x1c74048856f113a 0x139e3f0882f0872 0x2c5c4bb831b0f49 0x220442684b71482) (w 0x21cc792853504c6 0x10e438e80910ade 0x218a2fbc7e1105e 0x25dc05f847b013e)) (q (w 0x220442688911286 0x3c9403782630066 0x10e438e856f113a 0x3ad204fc7e1105e) (w 0x17dc35380211212 0x2204431847b01fe 0x205c454806f02a6 0xefc43988ab1c06))))))) (q (q (q (q (q (q (w 0x1c740488f2509ce 0x863f0882f0872 0x841bf88d71c25 0x213444884e70766) (w 0x15bc44e8f250066 0xeac56e40218fc2 0x1aa43048b291392 0x8409481071b32)) (q (w 0x205c04f83310ece 0x220445584b71c06 0x1c7404888a910e6 0x863f0882f0872) (w 0xcbc05281190025 0x5640ab8099053e 0x17c44d18a070686 0x1a9c34e865f1212))) (q (q (w 0x1bc13184b709ba 0x841fb88ab0027 0x10e438e809110e6 0x1f84447884b0f7a) (w 0x1d9a010c82f1102 0x5ac38e409182ce 0x2461988090813f 0x843c58033105e)) (q (w 0x1e2c0b3803289cf 0xe9c38e45f18042 0x132426e84390d4e 0x22043f085f10ece) (w 0x24445583f7105e 0x1e2c41780331156 0x3fc3d140918042 0x22745b78c5b1152)))) (q (q (q (w 0x21cc2a2856f08ea 0x843c58881109a 0x3b3432e894f0122 0x1f8441784e70686) (w 0x3b345b7875681ff 0x244010878b0fc2 0x3fc131809e8123 0xcc41787e10122)) (q (w 0x8645580210f16 0x13bc019c63b0d51 0x8442681611e22 0x5847888e65024a) (w 0x5d40928021109a 0xac0f48dad0136 0x5d2048c0c10042 0x244354409b8212))) (q (q (w 0x213444885648123 0x24409780030042 0x1a412e89428123 0xb1479b89b9105e) (w 0x2e745798bc10636 0x8410280bf1122 0x243c2768448813f 0x27c525805900a2)) (q (w 0x27e048878b0042 0x39944ed859701e5 0x367404384ef0042 0x27c01082050006) (w 0x27e35480918122 0x39940f485830a41 0x32cc015802d09de 0x27e04f80ff8042))))) (q (q (q (q (w 0xb160158025121d 0x84048809f0d52 0x27e17082bc8123 0x105c3548d3306dd) (w 0x3a6442688911e02 0xe9e4318ba70042 0x2fc49281590f15 0x192c18082731336)) (q (w 0x7ac1a08657116a 0x94c66f82d300d2 0x21340df8b6504b2 0x31aa21cc021089a) (w 0x84277854304d6 0x39d44b28e2689cf 0x9741a1882e8be3 0x158431586c28bef))) (q (q (w 0x18c29d856183ea 0x5142e6821d007e 0x22ac26488808c57 0x18c1d7466d8ece) (w 0xc1424e821d007e 0x180c32689c9028a 0x18e2408f52807f 0x3bec0fa80a718d1)) (q (w 0x1aa210ec3050606 0x339c4ae43af8256 0x156445583bb10e6 0x113465683ab1e9a) (w 0x52418d81070042 0x843f181c68d6f 0x97433d41c78d6e 0x104a33dc31b0042)))) (q (q (q (w 0xa7c11183d705b2 0x5142e68e570686 0x22d430189a30cae 0x6fc0ab87fd0c12) (w 0x19ec52c825300d2 0x1e2c35b81c719ce 0x41c29a884d0f7a 0x20bc0a487670636)) (q (w 0x22ac1858021040e 0x11344fd8f4c828b 0x95c354802f0382 0x5140af812f04b6) (w 0x1e2a0a2c021040e 0x84034808f02ae 0x52479381548293 0x6fc76488a882bf))) (q (q (w 0xeba0e3c0211cca 0x71c67a8a4d005e 0x104a111c84d1122 0x17341e382250a72) (w 0x2b7425b829f09ba 0x2f5214fc34103a6 0x88c36f876707ee 0x96414f8873038e)) (q (w 0x195c37881490682 0x192c2f28693129e 0xc8c12e83050ca2 0x1ef4440882f0216) (w 0x32443141c78042 0x71e0e388aa8447 0x3b2a14fc2f31dad 0xa9c63543af85ea)))))) (q (q (q (q (q (w 0x841038af3171a 0x1ff41d78c2a854f 0x2fc06380d50e82 0xb7470643d78042) (w 0x19ee0e388168c07 0x266a35bc47b1151 0xc8c45546c3854a 0xfd402d8ace8db7)) (q (w 0x395c5f188168eaf 0xe23acc021109a 0xb743fe8b65086a 0x84417875905a6) (w 0x1e8e16e8758886b 0x213416c8d090ff9 0x1e9604882d30042 0x1f7e0de81bf0071))) (q (q (w 0x146612c851907e5 0x1f8601080691e69 0x843f1c6390d51 0xe0404683f48fcb) (w 0x13b42ab485b8776 0x279c1a144ed9546 0x3c1434a865f105e 0x13b41d583bb10e6)) (q (w 0x974010808f04b6 0x25da44cc13f05f2 0x218c4f386b70cda 0x23c4ed8597105e) (w 0x4fc44c84ef1cca 0x19b617c825d0042 0x165c41782231305 0x96c4ed81a30ffa)))) (q (q (q (w 0x842778e65011e 0x1a3456e422384ba 0x21cc41788ab17ca 0x96c27683ab0776) (w 0x88c12e8021011e 0x19b43b381670e82 0x2e72111c1c703d6 0x35f2346c337024a)) (q (w 0x5d455e890f08ea 0xaa445586a90d56 0x20bc04889bd0622 0x1a343b382071912) (w 0x5146e848998042 0x9c4635868d1132 0x974010826f04d6 0x4cc35d8ace828b))) (q (q (w 0x514732808f138a 0x5160108091137a 0x20bc12e8a411155 0x27141b288630d6e) (w 0x51440b8223020e 0x1a3673284ef0042 0xef41fb8d191545 0x1adc34688731d7e)) (q (w 0x13bc354836510c6 0x3fc05f8e65011e 0x205c1118107138a 0x1d9a07fc021028a) (w 0x3040b382090cda 0x41c355816501fe 0x840a288170446 0xfdc3a488628cdb))))) (q (q (q (q (w 0x253c3548d11193e 0xd140d1865d0dca 0x1ff441782db1306 0x2fc33687411a16) (w 0x41c07f86ab02ca 0x9740a288170446 0x32cc35440ff8042 0x8407f89a90412)) (q (w 0x7ac08381c6828b 0x844d48207102e 0x5940a289c482cb 0x1aa20a2c0ff0042) (w 0x22aa0b2c02113ea 0xaf44be865717c6 0x41c30f882f05b6 0x1ff40b28817038e))) (q (q (w 0x5147328639037e 0x23c0f582590346 0x1d0407f80211352 0x8404889c4828b) (w 0x88e0178ace82cb 0x1aac354820704b2 0x27d40b281331642 0x59607f8021109a)) (q (w 0x844d481eb038d 0x187e0b2881701fe 0x3d84439466d820e 0x23c4e281110182) (w 0x205c336861f1352 0x5140b3876702ca 0x84426889101fe 0x6fc54480f28183)))) (q (q (q (w 0x18e466f808700b6 0x399431c80c10d52 0x1f8c73240ff8042 0x1adc56841458042) (w 0x1ff443183711e4e 0x6fc34383f707ea 0x337c0438c6500b6 0x8444880ff028a)) (q (w 0x3fe73280c10f16 0x1f920a2c47b11d1 0x3fc73280211b3a 0x205c08d8f2c81ff) (w 0x2cec75a806914b2 0x1e2c010884d1122 0x5963fe80ff0182 0x844268e8d1f01))) (q (q (w 0x187e0b2886301fe 0xe3c11a85170b0d 0x81c153825318be 0x3fc010884d1a6a) (w 0x43408d83b6846b 0x235c2478235102e 0x22440ab893b0e82 0x3fc060878b109a)) (q (w 0x187c0b288630ffa 0x33d4763815e82cb 0x296440b884d1122 0x1e2c010816500d2) (w 0x57e3fe80ff0182 0x59645584351151 0x57c45a865701fe 0xe9c1eb815882bf)))))))) (q (q (q (q (q (q (q (w 0x21cc32b8439116a 0x22ac08d87590646 0x20bc060878b038e 0x9640348b6505a6) (w 0x81c40b81fd03d6 0x3fc0af81bf04a6 0xe4454415f8042 0x7f6010815f11de)) (q (w 0x22d443987e1074d 0x1e8c16e86571d7a 0x1ff445580c10f16 0x8d64548069102e) (w 0x7ac439811b038d 0x2134448825719ea 0x3fc060878b0042 0xa9c11a882e854f))) (q (q (w 0x3fc0af844d102e 0x81c5e0415f83fa 0x3fc01081fd02be 0x22d432b816481ff) (w 0x399407f81070292 0x29640f5867a8293 0x39940a4802104ae 0x1f8a0a4c0ff020e)) (q (w 0x52407f80211382 0x89c1cc88f081ff 0x26426e843107aa 0x18342f78ad7012e) (w 0x25e0ab88b50d36 0x1d9c40b8bc90f49 0x22ac55e8be51902 0x223c42587bd09ae)))) (q (q (q (w 0xc6c12e882f068a 0x9c438e83fb0bee 0x22a204cc0ff0042 0x20bc1a2814985d2) (w 0x171a0afc0ff04ba 0x223c4258bab0b6e 0x136c0af8ed31156 0x25c1fd83f90132)) (q (w 0x195c34d85f7068a 0x55c30488b51346 0x1e2c447884b0f7a 0x20bc29a825d0182) (w 0x31ac14982710e3a 0x3fc010826b04de 0x154401789fa812f 0x243c28086a9089a))) (q (q (w 0x1d9c33c82071792 0x2f94198893d102e 0x1ef42fb831b1156 0x14d412e8237111e) (w 0x26607f8021105e 0x140408281df05e1 0x2dc3248735121e 0x185c2ec88170cf2)) (q (w 0xcbc191893d0ece 0x223c42587bd0662 0x3043c58021046e 0x2fc16982930a6a) (w 0x8c354415f8e82 0xcdc05b8bc9020a 0x3040b841658042 0x77e07f802104e2))))) (q (q (q (q (w 0x5960108165121d 0x29c21885b70b59 0xc0c2e685c9056a 0x77c0b28817043a) (w 0x8dc42587bd02be 0x9bc635882f0a6a 0x11d4035806d04d6 0x19644d1864b05a6)) (q (w 0x55407b8741017e 0x1c7404c8657116a 0x1a407f802104e2 0x22ac060878b012e) (w 0xc0a07bc82f0292 0x189c2eb80a70db6 0x212c3de81c703ea 0x5543258021046e))) (q (q (w 0x526060878b116a 0x57e060816502e1 0x8c0ef80b70209 0xa0428082b31296) (w 0x42ef86370cf2 0xc7c12d8303014e 0x205c0e3814903d6 0x8dc42587bd02be)) (q (w 0x9bc63582930a6a 0x1ac036806904d6 0x11d4138871d012e 0x22d40aa80bf0c96) (w 0x20bc07b83450cae 0x1e2c07f825d0042 0x1d7c3a040238182 0x369426e40238046)))) (q (q (q (w 0x121c2418f170bbe 0x1ff445487350196 0x22ac3af8741075e 0x22d44a781550046) (w 0x3dc1a286570cba 0x974447884b0f7a 0x1ac036826b105e 0x84138871d012e)) (q (w 0x8e060878b01fe 0x15141fb86df10e5 0xc6c5e540f789be 0x2645f288170f4a) (w 0x1a9c32f85f7068a 0x97455e876701ee 0x8c45580ff105e 0x29ca011c09700d2))) (q (q (w 0x205c08d88730776 0x1e2c0108231173a 0x8c08380ff0182 0x33d41268f6a812f) (w 0x2134448811b10e6 0x8c060878b020e 0x2e7204cc0ff0042 0x26440b8207125a)) (q (w 0x3fc010826f18d6 0x8e04b8023020e 0x284c6158c290065 0x399427384ef0042) (w 0xce048802301fe 0x399423a86b70139 0x93c61b40978046 0x23435440998d0e)))))) (q (q (q (q (q (w 0x137a04ec021010e 0x262c34d845d088a 0xca07bc60b116a 0x27407b8155020e) (w 0x25c04c886307ae 0x1e2c01088910122 0x139c0cd84ef0182 0xce01180ff1cca)) (q (w 0x253c2608f1709bd 0x2f94191865d12ee 0x3dc17f88ab0123 0x974447884b0f7a) (w 0x84138871d105e 0xf5c35b8033102e 0x1e2c07f84e70336 0x25e0118e650182))) (q (q (w 0x25c03486db1285 0x974060878b07ae 0x20bc73284e70336 0xcc40b80ff0046) (w 0xdfc77285968067 0x13bc732803310c6 0x220401080ff0046 0x8e1188c8a8043)) (q (w 0x87c02583cb0ac1 0x195c4af80b3093a 0x8c188403397ca 0x8e0df82531aa6) (w 0x81c0df881f1d3d 0x3534525879e812f 0x25c4cd8af30046 0x3da41294023840e)))) (q (q (q (w 0x1e7c4ed8055037e 0x25c104879e812f 0xc6528026812f 0x3b0c0134097812e) (w 0x8c0df815317b6 0x1b9458d402781ea 0x207c013877717ba 0xa42013c023037e)) (q (w 0x171404b881f053e 0x1f3401180270e5e 0x32c40f38cf6804f 0x2660df8b6504a6) (w 0x47c63b8233138d 0x13a4143809903ca 0x25c0df8829190e 0x1542bb85528133))) (q (q (w 0x3a5c6a886ef0326 0x25c414881f0cce 0x276c011809916ea 0x5642d28d66813b) (w 0x1ddc05f88311066 0x207c3778c7f17b6 0x25c13981bf1052 0x1a401180990042)) (q (w 0x3040cd82908183 0x25c4ed809d09c2 0x276011809916ea 0x2741048b9117b5) (w 0x27604c8023037e 0x2745b2818517b5 0x8c04b8099004e 0x84a011c7cd037e))))) (q (q (q (q (w 0x14c62480278322 0x25e01184ef103e 0x16c04cc58307e1 0x6fc04b8259146a) (w 0x1f3401184ef0cce 0x33a40dc8cb2812f 0xc241868d31036e 0x20a440f809703f2)) (q (w 0x8c2778667037e 0x64c63a40978f9a 0x306204ec81f040a 0x9c66f805b0b06) (w 0x2d1404e8667103e 0x25c4cd8d53005a 0x6fc01184ef1dca 0x21c4ed40278f9a))) (q (q (w 0x31dc0c987cd004e 0x6fc129881f04d6 0x8c2778f191cb2 0x3df2013c7cd004e) (w 0x2d9204bc7cd011a 0x346a04ecd530baa 0x12045488aa307ee 0x1cbc544882101de)) (q (w 0x30602d8003017e 0x20a404e82f31062 0x9bc63b82871336 0x25c12c89db0456) (w 0x3d63e68027037e 0x1ddc4108403165d 0x28d44928eb11b22 0x266c418872f01ea)))) (q (q (q (w 0x31dc14382af05e6 0x964115809d04de 0x20a440f809713b6 0x9c01187cd037e) (w 0x2740f18f748047 0x964115882901de 0x6fc01380290006 0x1f34011806913b6)) (q (w 0x25c06d80c0812f 0x8c03489db0052 0x76c67b40978f9a 0x9644ed80271336) (w 0x20c207ac7cd037e 0xa400180f5012e 0x276204bc02300d2 0x1a412c81e506fe))) (q (q (w 0x30475840f5837e 0xa1c70b88311336 0x8ac04b80f518ee 0x8c03489db04b2) (w 0x9c3e681bf103e 0x25e08887528047 0x2b52060c65f17c5 0xdfc70940f586d2)) (q (w 0x4161398d5281ff 0x2a20a4c12f0ac9 0x3214010415f858a 0x61625b87be82cb) (w 0x9ec62082390601 0x71e61080208373 0xaaa0edc9850041 0x1bc67c41df89fe))))))) (q (q (q (q (q (q (w 0x79e062872c83cb 0x11220fac5a10041 0x7f61bf879300b2 0x87644f82071b51) (w 0x225410e85c11b35 0x307c09e421d811a 0x2340018895149a 0x4f610e8df70702)) (q (w 0x1024057832d0bb5 0x117c1a182d905aa 0x262c32b8831057e 0x262430588b50bc6) (w 0x68c1b880d51676 0x1da412d83f50ffe 0x16454d886510ea 0x1e3409a8129010e))) (q (q (w 0x3c1c751879303fa 0xbe408387c11126 0x7f64288b2104ba 0x127410ecc471105) (w 0xfd430483ab1392 0x366c3ff802f1676 0x3d5c3c98065011a 0x21d40fe810708a2)) (q (w 0x15ac65688a4843f 0x1643e8814d089a 0x293410f4227913e 0x227c09e88651b52) (w 0x1e4c6cd802f011a 0x1e4a09ec1fd044e 0x371453281fd811a 0x36740468190843f)))) (q (q (q (w 0xc54689823114c6 0x87e10f885112b6 0xe8c441413d827a 0xfcc43a83ab07ee) (w 0x96c017876907ea 0x343475181250266 0x87c083813d0f1a 0x87e04381fc827b)) (q (w 0x89e4e489a31e19 0x104a115caf30151 0x1a475e4231844a 0x46c19183028467) (w 0x9ec16a8d9e846b 0x9ac691423983a6 0xef42678e4a849b 0x9c64e3802084af))) (q (q (w 0x82148ccd50f19 0xa1c0104293883a 0xa261448020850f 0x8214fc5b10041) (w 0x167401042a78b36 0xabe2cf80208557 0x13ba15ac4e90041 0x162414742c58b12)) (q (w 0xbc620c8020851f 0x1082196c41b0041 0x1624212438f8b12 0xe8e2c486ca8733) (w 0x11321d3ca870041 0x2d4c01043af8b12 0xf5650e8020876f 0x821ebc5891725))))) (q (q (q (q (w 0x1edc010441991aa 0x10763dd80208837 0x2f72210cb9f0041 0x2fdc01044258b12) (w 0x10d65ca80208863 0x8221ccba30041 0x16245ed4445984e 0x139e2c48c28889b)) (q (w 0x82274cc7d0041 0x334c01044ef9a4e 0x154e69d80208a2f 0x34b22b0cd390041) (w 0x2bac01045658b12 0x166e6c780208aef 0x822cecd910041 0xe84010459f9826))) (q (q (w 0x16866bf80208743 0x822d6c6110041 0x2ccc01045b18c2a 0x175670b80208b83) (w 0x822ebc58917cd 0x2b1c01045ef9c66 0x18362c48ce08bef 0x82308c5891809)) (q (w 0x162421146158d62 0x187e2c487268847 0x82313c5891609 0x3a24010464991fa) (w 0x19e663c80208cdb 0x8233dca1f0041 0x3794010468d9c52 0x1aae64380208d53)))) (q (q (q (w 0x82176c58905d9 0x16245e0414d829a 0xea62c483a88d63 0x315235bc9b10041) (w 0x245401046bb8b12 0x1b6e2c48a488d97 0x8238ecd450041 0x333401046718ce2)) (q (w 0x1d0652880208e4f 0x821f5c58907d5 0x16245c141ff83fe 0x17162c485c48e93) (w 0x823accaab0041 0xb5c010475f9ec6 0x1d9e6dd802085af 0x9a276c58909d9))) (q (q (w 0x27401040278b12 0x16264e68020813b 0x82225c44b0041 0x23c34340219dd6) (w 0x1e8e43d8c1e8f17 0x395a2a3c0e70a8d 0x21d4736865f05ba 0x136c57186a71046)) (q (w 0x17c08380070f46 0x100c23a81c10a8e 0x280c64f81331516 0x3aa45008003005e) (w 0x220a2a3cc9f0266 0xe0460e47a39d0a 0x4cc2a3890f0006 0x28ca2a3c089193e)))))) (q (q (q (q (q (w 0x28ca3d2c547025e 0x328c3cb47b78a8e 0x252c27c85968f77 0x151c66d891313ea) (w 0x81404187a5027e 0xc640418ee90f6e 0x1e943db8205062a 0xca429f83048a8f)) (q (w 0x209225fc111097e 0x30c454480590202 0x20c4168833046e 0x404773878a8203) (w 0x20a43c541019052 0x20a472f453f9dce 0x155421f84d48f4b 0x208c1e084ad095e))) (q (q (w 0x200c41987530dce 0x12b226ac2090a8e 0x3e0202ec3c100ba 0x174411854508ea) (w 0x207c0ae84d5104a 0x82404180031066 0x190c31f894f0c9a 0x9ec3d280bf057e)) (q (w 0x1b940d185471006 0xad403b405d8a7e 0x176080853f00ba 0x40600180831559) (w 0x1a9a0aec1231375 0x25dc26d825d16ae 0x28cc02d89a889ab 0x26ea29fc08f1512)))) (q (q (q (w 0x164544436586ca 0x3562041c08306ca 0x28ca1b2c65712fa 0x21d2041ce970106) (w 0xc023d2c86908f6 0x2f40a842c38586 0x377c4cf874a817b 0x1da23dbc4b908f6)) (q (w 0x56a3dec8830fb2 0x2a8455f47bf932e 0x12561b384948f9b 0x169453d84cb0b91) (w 0x1f662ac80b28997 0xfc428c85690b0d 0x2f4a28cc0810802 0x15a640c880d1c72))) (q (q (w 0x21d23f0c26b0151 0x7ec6ce47e38f7a 0x6540fc8eb683f7 0x25e04b88228fcb) (w 0x21d23fecc9d10d1 0x51c2dd41118222 0x4443b4414785ba 0xaec27282b88223)) (q (w 0x205e07087b289cb 0xede20d8293076d 0x20863cb80a30aa5 0x11141db84ab026a) (w 0x16441043b78526 0x208614986490956 0x4c41fb89570ee5 0x3c040838797178a))))) (q (q (q (q (w 0xa4c59b86c70fe6 0x154c41084b1076e 0xede0518759017e 0x1d666208a111c41) (w 0x139a410c2070589 0x70412d44e7825e 0x1bfc38b48298112 0x183e3078a068dff)) (q (w 0x28ca417c4091605 0x3aac4ed44e789ce 0x212e0478c2f00ca 0x139c78388210c75) (w 0x169451044e79096 0x212e7ae8d349043 0x1e6a426c4e70151 0x3a747b648638262))) (q (q (w 0x22347a680a890cb 0x13f427c856b0ade 0xa9a440cd7b10e7 0x25f4620488f84e6) (w 0x10346df888c9123 0x13e41dd854e881b 0x1474444489989fa 0x1a2422b887306e2)) (q (w 0x227627d84f90c86 0x32439dc73b0f09 0x1d8444e82bb117a 0x31dc70e8e7d152e) (w 0x100c35b827310f6 0x6742b087ab13e6 0x15dc3fb8199033e 0x22322b0c4f909fe)))) (q (q (q (w 0x22022bbcdbf1132 0x13e42bb87858cce 0x67c0ce819909f6 0x16662cc85bc9103) (w 0x139c3d58e7d18e6 0x13e4439888917fe 0x159444a87f709f6 0x31dc70e87c70ac2)) (q (w 0x6744408199033e 0x68c1ee45618aee 0x25f428f87ab18e6 0x195c4448bff09ce) (w 0x13ec12e834510e6 0x6740cf819918ee 0x310c73e44e789f2 0x67c0cc88df10e6))) (q (q (w 0x22541fb887b033a 0x13ec27385870aca 0x13f40cf819d0332 0x66463b82b31c3a) (w 0x1fda273c19d033e 0x13ec27c84e70f0a 0x139e0cf819d0332 0xeac3d58e7d1dc5)) (q (w 0x36fc446822f1886 0x67c444851d06e2 0x13ec0ce819909f2 0x21b42b7887b096e) (w 0x6740cc87c70ac2 0x139e27380a9033e 0x139c21888731885 0xdb427f84f90ac2))))))))) (q (q (q (q (q (q (q (q (w 0x46c39d876086db 0x12dc0c28d73080a 0x7ac1d583bb10da 0x15ac4468551045e) (w 0xc8c43d84fd09f2 0x6740cf819918ee 0x10c62a58038830b 0x1f1c1b681851021)) (q (w 0x22540cf819d0332 0xdb427e840c830b 0x1ada206c4f9033a 0xc02273c19f051a) (w 0x1244326888d121a 0x159413d8c410c7e 0x199c3fb8e1d09ce 0x222428f81a3081a))) (q (q (w 0x13f427d84f9030a 0x31dc1b688110646 0x67c0ce81990f8e 0x6660758748830b) (w 0x32ea0cec0eb0845 0x1aec1cc419f9a1a 0x1546a48dbf0406 0x1e321b6c0250d32)) (q (w 0xfdc3818d4f03ae 0x1ddc34c805512e6 0x67c012836d0152 0x22e4392436d9a1a) (w 0x5343138398881b 0x22e468a87d689cf 0x3d1c3d3419f833e 0x141c52683ab0efe)))) (q (q (q (w 0x1b842df87d707ea 0x116c3c68e871322 0x3bc206802d004a 0x100c05f819f1d86) (w 0x67e3be87870eee 0x1e3427cc47b15a1 0x276c1fb875706e2 0x22e43be80bf0d92)) (q (w 0x338c20f83690f02 0x80a27dc19f0732 0x21c27d42039b7e 0x22e40cf83990406) (w 0x80c54d8f608407 0x34344ed83571172 0x152a27dc185033e 0x194016863b0296))) (q (q (w 0x34344ed84fb01de 0x264c2df414b833e 0x3a1c29384fb88b6 0x3bc20686350f1a) (w 0x1ddc20180bf1d86 0x2b420cfc19f0efa 0xfc423d837107ee 0xa741b6878d07ea)) (q (w 0x1df405f8dbf0f12 0x80c1de814b0f02 0x5ca0a5c19f1172 0x67e0a580e381c6) (w 0x67c101c4011b5d 0x118c760869908ce 0x2414250414b8296 0x35b207ac18501ea))))) (q (q (q (q (w 0xfd403c8b77172e 0x38c2318ec106ae 0xdb608d8936833f 0x103638a870b1c8e) (w 0x15bc6b083bf0d49 0xdb61b688c089fb 0x2e5c5b384fd16ed 0x67c2318ec106ae)) (q (w 0xdb4401419f81c6 0x80c07144ff9046 0x13f405440e3833e 0x29342a58e76833f) (w 0x38c0778065004a 0x60c61d8d968407 0xd5c10180df030e 0x204c1bd8dc68407))) (q (q (w 0xb021bdc0a90ade 0xb24169834519b2 0x5cc1368005050e 0xdec12c8c8f04ba) (w 0x3bc032802502fe 0xa43ed8403017e 0x61407182030732 0x61c49185ac84db)) (q (w 0x80c1cc826d01be 0xfd2101c0e306ae 0xdac0b2826d8786 0xdba160c41f0732) (w 0xf6c16283a5065a 0x14941ab8a4d03d2 0xb041bdc185004a 0x80c2928187004a)))) (q (q (q (w 0x2032101c7db01c6 0x276c1b0886906da 0x52c0018403017e 0x16c1d580e309ce) (w 0x1bca160c20300aa 0x21c4405875b03e2 0x19344e4849f1046 0x14766bc8d630c12)) (q (w 0xc6c2068dc909fd 0x2a428e815102da 0xefc02780590582 0x3b0c20180bf0756) (w 0x107c2218c8d0296 0xb06071820309ce 0x2052206cdbf10e1 0x1341fa44ff9b7e))) (q (q (w 0x36fc4168dc90636 0x1c6a28ec4490152 0x112428e85619b7e 0x15bc7a5451d82da) (w 0x231402685c10636 0xc0b6851d07ea 0x3d2a28ec4490152 0x17042b7882b13ca)) (q (w 0xc1fa8079118a 0x1d9203cc4490152 0x36fc41688151c0e 0x14746bc8d6300f2) (w 0x139c16084490152 0x323420f83990886 0x38c1018ec3017e 0xcb425040798296)))))) (q (q (q (q (q (w 0x80c03c83bd06ae 0x10fc48f42c1830a 0x80c03c82c1071e 0x1a4583407981c6) (w 0x100c1ab8c1108be 0x128c0bf83bd06e2 0x41c79440e3830a 0xdc420180e3095a)) (q (w 0x39ba071c17f077a 0x38a101c0a91b7e 0x1e4233814b017e 0x5b40a68d7881c7) (w 0xdc422f868b1212 0xb061cc817f0806 0x5fc054898d1c8d 0x30042e9809c871f))) (q (q (w 0x21c4ed81bf04b2 0x6141b88403071e 0xda44e982c1029a 0x2fc071841f0732) (w 0x119c01680ef0296 0xe6434640e380f2 0x64c0c88467031e 0x1e4016835701c6)) (q (w 0x36fc36242c1830a 0x41c4ed8cf5071f 0xe4584898f00d2 0x63c0c187931cfa) (w 0x1ecc0c981911292 0xdc42018357030a 0x119c01680e30582 0x1e605f814b00f2)))) (q (q (q (w 0x200a071c8671159 0x2f820a5c8651d3a 0xb06452887f08f6 0x29340f483f71dde) (w 0x5fc0798025005a 0x128e05f840300f2 0x116c251847b1b0d 0xfdc160869b1322)) (q (w 0x940168a4d03d2 0x100c03c817f01e6 0x15ac05d44a3817e 0x100c05f82c10946) (w 0x7a41fb8a4d02fe 0x1e40798025005a 0x3cc016802b06f6 0x16140f4437b80f2))) (q (q (w 0x11ec5a444a39966 0x227c142887c8a3b 0x37e426e428590de 0x15bc14245658e2e) (w 0x128c05483f50756 0x594012817f0806 0xb41bd83990056 0x9b2142c07901e6)) (q (w 0xa14012802d0006 0x107c1b5807901e6 0x3d430a40f386f6 0x119c07082f106ae) (w 0x291c318426d81e6 0xd5c178826d01da 0x614079846300f2 0x1bc1318f0284db))))) (q (q (q (q (w 0x1d1440087211066 0x347c5298c46850b 0x13721bdc9a709ba 0x2002251c8251a3e) (w 0x1e543f587f30026 0x98c4f7837b0fea 0x22d432b869b0946 0x1bc4a0815907ee)) (q (w 0x63c75b437b846e 0x1f4475583af1b06 0x238c1fa44a39f02 0x1c5c6fc83bf09ba) (w 0x25041bd83f7001a 0x128e1ab84a30152 0xfdc34d837b0ac9 0x8dc7238941116a))) (q (q (w 0x1e6c25b8b2486f7 0x2a47bf87b312da 0x21d21bdc4a306f6 0x1b4c4378c331632) (w 0x1a40ac86090ade 0xefc7bf83f50152 0x100c1bd87af10ee 0x30cc5138bd086f7)) (q (w 0x15bc34d87871416 0xfbc05483f709ba 0x332c34c83bf1efe 0x384201837b0f02) (w 0x9b403c80bf02e6 0x9b6079846308ce 0x15641d5831b0bd1 0x1e6c2a88557062e)))) (q (q (q (w 0x12dc57f868f020e 0x248c3d987af12da 0x3846c58699030e 0x3cc2018357017e) (w 0x1c6038877686f7 0x3b4251c4011799 0x9b4079807906f6 0x3cc233826d11fe)) (q (w 0x105c1dd84a084db 0x3cc233835704da 0xd5c250426d830a 0x614079841708ce) (w 0x291c0f48d9686f7 0x1f6c61b841706ae 0x9b4162837b077a 0xdee0c280f30526))) (q (q (w 0x172a2bbc26d0fad 0x14043ed8ebb074a 0xd5c23384631c26 0x384c1788a46874b) (w 0xd5c2bb846708c6 0x36722e5c18501e6 0x30e468687570b2e 0xb1461b8a030056)) (q (w 0x118c03c85770b96 0xdec13680f308ce 0x21c3ab8d9c8aef 0x165e1628c390b2e) (w 0xeac6b5836d1cd9 0x72c3e884498892 0x2fc0158a030b2e 0x9b42bb80790806))))))) (q (q (q (q (q (q (w 0xdec079846308ce 0x2fc2248e768397 0xdec23385770806 0xb1407981cb186e) (w 0x2cac6cb444984da 0xdac22483c30aef 0xdec231846707ae 0xb1407981cb186e)) (q (w 0x30dc2bb444984da 0xdac1e182c50396 0x3cc231846707ae 0x39da1ebc26d06f6) (w 0x30dc22483d70fa2 0x3cc03c82c50396 0xbc407a407984da 0xd5c079846700f2))) (q (q (w 0x365c0128ace8397 0xe941bd826d08ce 0x3cc0e5807905e2 0x61452381e880f3) (w 0x1e4074817e81e7 0x7ec0df8ef68397 0x9b604789a904b2 0x6141ab8d17083d)) (q (w 0x137c4cf845886f7 0xf5e16982c8874b 0x340a081690a15 0x136c1a08a0701f6) (w 0x264432f85ff0d36 0x2fc1b884590d16 0x11f451980a90806 0xd5c49183d70396)))) (q (q (q (w 0x1f6c6ad80e90052 0x13f2224c07901ca 0x2a44ee84490a4a 0x1e407287db1466) (w 0x3430784588893 0xfc41f7807f06e2 0x2a420180bf0892 0xf5c0e5847d1466)) (q (w 0x3a401483571246 0x1e407287db1ab6 0x1a9c32f8a0680ff 0xfdc20084df001a) (w 0x2a423e83d700fe 0x1f6c6ad80291246 0x3a407283571466 0x137a03fc1cb00f2))) (q (q (w 0x11621ebc3f719b2 0xf5c1f9837119b2 0x195c32e8991129e 0x32a2224c0850806) (w 0x107c646804f0886 0x2140dd8adf07e2 0x100c667845a8a17 0x142c1eb869b1322)) (q (w 0x98c22483430636 0x1bfc5f040938126 0xf5e20183f70802 0x136c50081691bf1) (w 0x333c22c89910d36 0xf5c0dd83f306e2 0x72c06d8403017e 0x6ee03c807f010a))))) (q (q (q (q (w 0xe921ebc9d906c1 0x160c1eb837119b2 0xdec1b486c907ee 0x2a46858a9b04da) (w 0x36c20180bf0126 0x139c04281cb01ca 0x6ec03c80e900fe 0x208c68f86248127)) (q (w 0x6ee20183ab077a 0xfd41fb83710749 0x1cbc23e81bb07e2 0x2fc03f80850126) (w 0x72c03c80db0806 0xbac060868a80ff 0x2214667888308b6 0x1ce43d984e7101a))) (q (q (w 0x3a40e5807f104a 0x100c05f80db01ca 0x314401a407f80f2 0x184c2fa85eb016a) (w 0xe6c21d80a10c2e 0xaec0ea82210542 0x39e45fc80fd01f6 0x1a2c32f85ff0c8a)) (q (w 0x220c22d876f09f6 0x1ec420180bf199e 0x1ce441282db10f2 0x1144078800f0fe6) (w 0x20c619403580fe 0x3d417882c51dfe 0x39c2338c09077e 0x1e41ab803502fe)))) (q (q (q (w 0x20c61c403580fe 0x24e03f807901ce 0x3060f4890708b5 0x2fc0bf80f119b2) (w 0x325a0ddc07f0806 0xc6c64c84b902a2 0x1a6c1a084df09ba 0x68c79841518cae)) (q (w 0x5444be82bd09fa 0xf0c02c804f00b6 0xfa4221843f082e 0xd5c1fb8a4707fa) (w 0x27540cf404f830a 0x2fc1628093009e 0x1e40dd846701ce 0x3d407f8d96809f))) (q (q (w 0x119c02782f1148e 0xd5c0dd80e708c6 0x13e01a818500f2 0x24e4a78ae909bd) (w 0x19741a28a0716b1 0xfdc20087090126 0x1e5c042805b07e6 0x1fc03c80e708ce)) (q (w 0x3c423e80c08127 0x13c395809302fe 0xd403f8403017e 0x375a027c07f14fa) (w 0x29f4418848917ea 0x3b9c07a82f1058a 0xd41ab80bf08ce 0x13c3f4872f00f2)))))) (q (q (q (q (q (w 0x241c0f4409380fe 0x5fc078847d1606 0x13c39787e90126 0x13e01a807f0806) (w 0x3a2a01ac1bb0069 0xd40738b971466 0x13c1dd83bf14e2 0x107a01ac07906ae)) (q (w 0x2062027c36b0762 0x252c0cf40938fc6 0x63c0c9868c8183 0xeec1df83990322) (w 0xd406e80d906ae 0x30207fc18500f2 0x3061e1805b010a 0xdc428d888f09a1))) (q (q (w 0x161449841518346 0x96c4d4805f02a2 0x16c04284410806 0x12e428e41518786) (w 0x36fc4388765114a 0x59c060815113fe 0x3641d58403017e 0x107c1cc807f02fe)) (q (w 0x1e401a80dd009e 0x28cc1c7404f81fe 0x36402783bd01fe 0x304201ac079006a) (w 0x13e0c2803506ae 0x8bc060cdbf1ab9 0x6440c78193030e 0x13c012808f010a)))) (q (q (q (w 0x9601a807906ae 0xdc4233845f02fd 0xfd2027c403017e 0x9403c8163006a) (w 0x64c3a680c081ff 0x28cc0c38191031e 0x4cc09880ff005a 0x61403c8357004a)) (q (w 0xb0404288b0804b 0x126a060cdbf0d8a 0x21a440687fd1402 0x59c0a4809309f2) (w 0x3045488a3307ee 0x1e42018357017e 0x3c40bf8371006a 0x27240168467004a))) (q (q (w 0x61403f804f0d0a 0x65c2ba8bd8809f 0x107460d8e4f051a 0xad421081830412) (w 0xda44e9804f0b82 0x119c0168399083e 0x9401a807f06ae 0x940b083f4804b)) (q (w 0x240a012c079006a 0xd60c28465091a 0x235a027c18506dd 0x6144804079830a) (w 0x260c280088127 0x22ba002c1850009 0x61426740c1830a 0x3fe0c28c1e81e3))))) (q (q (q (q (w 0x2d8a0a4c18517bd 0x6143434151830a 0x58e0c28bf082c3 0x1bba0cfc1851821) (w 0x61423041bb830a 0x8860c28a468397 0x2a32136c1851a61 0x6146aa42a1830a)) (q (w 0xd5e0c285a08583 0x39421b4c1851abd 0x614606436f830a 0xe660c284a086f7) (w 0x19b21d2c1850a79 0x6145e143c3830a 0x6860c281a087af 0x34fa1f4c1851551))) (q (q (w 0x614661441f830a 0x110e0c286cc8883 0x2aba08fc185023d 0x6146364449830a) (w 0x11860c28f4088b3 0x1ad2231c18518f5 0x61474a4465830a 0x133e0c28b3c8943)) (q (w 0x1c9a268c18519e9 0x6142e144e7830a 0x92e0c2824a89f3 0xb5a27ec1850e99) (w 0x6141cf42d7830a 0x2760c2809c873f 0x1e2a12bc18504ad 0xa942744185830a)))) (q (q (q (w 0x27e064809e854b 0x3f2274c0d51601 0x142e1e680fb1baa 0x2a46df856f1bfd) (w 0x14f679e88348a3b 0x15d61a783511565 0x20e441a80d506d9 0x2cdc0128e4c8aef)) (q (w 0x2e346ca8eaa8b2f 0xa241a48dbf099e 0x7ec31c86548b43 0x165c41a45c3899e) (w 0x6ec2e18dbe8b97 0x19522d0c2890b42 0x170e78383190e66 0x28122e9c383159d))) (q (q (w 0x17a604686390b0a 0x16846df85c31d56 0x11ec2e545a18692 0x282c37085bd08ea) (w 0x214c16e85a50aea 0x170e40e884f107a 0xc843aa45a18b42 0x2714083816714d2)) (q (w 0x35406487790e62 0x179c3448db1017e 0x9ec2c986d90dae 0x213a2f5c34f06a2) (w 0x20f441c8b6b08f6 0x59c0e08cd70eaa 0x3244e2873114ce 0x14d41a78349017e)))))))) (q (q (q (q (q (w 0x16846df808f100a 0x70466b88388c1f 0xd340838a67093e 0x1d52309c34f0692) (w 0x213c0b382dd0dea 0x29e230bc805103a 0x313c3988a3505b6 0x272430989c50c2e)) (q (w 0x1a2c342865f0c8a 0xacc047860f1b62 0x16846df881d0a6a 0xbec45e460f88a2) (w 0x2cec17d83408c27 0x213a17dc81d117a 0x242432282fb05ba 0x3546d8868b0cbe))) (q (q (w 0x2074307877905f7 0x20e2307c5a1100a 0xf6c75c80691942 0xd241a6807907fa) (w 0x185e2cb837f069e 0x13cc46585bf109d 0x1c3c13a82650c16 0x20479c8f331276)) (q (w 0x14041ad87a100d2 0xb6c2cb84751b7e 0x183c41a86170e62 0xd6e40e85a1100a) (w 0xd6c1f9840102e5 0x20d430b815306fe 0x5ce2d088050c1e 0x1cc41adc1a31305)))) (q (q (q (w 0x160c05f80dd188a 0x14fc0c289d504ba 0xdfc0b9877901fe 0x20746df860f106a) (w 0x2a416d8dea82e7 0x1106220884a8b43 0x162465f854303bd 0x77e14982b50bee)) (q (w 0xd2472b8be31009 0x77c76888388a87 0x195c4af8a0b0aea 0x213c42982dd0a86) (w 0x211c1a7834d103a 0x29820efc83d02e6 0x20d22c4c34f06a2 0xbee40e859705f6))) (q (q (w 0x17de15a86bd09cd 0xeec307cc030731 0x86c41a883906fe 0xbec2fb827b0bd6) (w 0x211c1a783510692 0x86e40e823702e6 0x20141038f1f0881 0x11060b988470436)) (q (w 0x1a479e81df1069 0x211c1a7834b14b2 0x185c41a41df82e6 0x1f7423a87311616) (w 0x201408682fb0642 0x2074220875503be 0x28342a141df8696 0x214c13882dd0aea))))) (q (q (q (q (w 0x211c103857b109e 0x77e0ef881d02e6 0x77e0ef821b1009 0x17dc27e85970aed) (w 0x77c1a78349069a 0x5cc42382b505f2 0xd3c1a683728437 0xe7c06a85ca84e3)) (q (w 0x7ac12284eb02b6 0x242413d8349060e 0x77c3e786d90bce 0x1b5c34982711072) (w 0x5cc423821b0b12 0x3c41bc839882b7 0x3c042568755087e 0xeec0ad8107021a))) (q (q (w 0x1b5c34982711072 0x211c1a4821b0b12 0x25cc29e415b82e6 0x12b4034843f0442) (w 0xd2c1dd84d11e02 0x5cc423834f0692 0x165c1bf860e8437 0x39fc77642fb8776)) (q (w 0x20d432a80d50706 0x86c083813505f6 0x211c1a783490696 0x56e0ad880502e6) (w 0x20742d0816d0e61 0x1d5479e806f0e1e 0x197c4e4849f021e 0x354730868b0d0a)))) (q (q (q (w 0xd3c1a6834b08a2 0x56c41c81df0f9e 0x77e25b8b48821f 0xd3c1a68853107a) (w 0x20d410dc59708ea 0x43e0ad8839021e 0x197c0b486770e1d 0x115c54b868b0eaa)) (q (w 0x213c41e82dd08f6 0xd241a5881d10a6 0x1de40b98847069e 0x3c24153410f821e) (w 0x16f429385a30d56 0x264432286e11c36 0xb7423d84570d16 0xd2c40e884f107a))) (q (q (w 0x5cc42382b5069e 0x43e087883482b7 0xd2408785f70b2d 0x38ea087c173108e) (w 0x12dc24c86950cbe 0x2074427883d10a6 0x111441c834f069a 0xacc0b98847056a)) (q (w 0x20d2087c10f100a 0x1f3a087c10f02b6 0x170c087415b8a86 0x15bc0ad8846821f) (w 0x1b640adc65f0ad6 0xb9c2dd0aea 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(2,98967590600839),(4,98967590600843),(6,79174099320848),(9,170157800778035604002412226907182364614673),(14,103375185313602399407587400),(16,824258247879999602),(17,127005874454574),(18,1728663),(19,1040432126954569774),(20,117660026224704),(24,7305734908138730094727),(25,20771337597365770280435595472303120410),(26,977399326908276878),(27,1040432129505370247),(28,1035928528602734689),(31,69288159443515199456957111334787563537),(36,1277980),(38,4462669911486872341406305186078859),(39,116561924391106),(46,69823399002447880066170935),(47,12215115830),(48,819723859510845494),(49,12618117929805699014681),(50,117660295028871),(56,71031107228854606017339456),(58,163421989087055435124835434502),(59,129207784300683),(60,977399330331181209),(62,37782289463144991978414102),(63,14161469591),(65,1040455773166362783),(72,64470093344386203849763575853694189585),(73,995413729243439254),(75,981870484969185307),(76,128106662076558),(77,788221204725170318),(78,1040432681274695794),(79,11437526309087280939033),(81,14564114486),(84,1425454),(85,282270278373146871828672757766),(86,648586519216644111),(88,37783396443450693088903193),(89,4612172457769041354800),(92,64683139704580399499280409),(93,1585393527033741392),(94,66498779238556251163148428),(96,121510599205058),(97,7342448204467465871385),(113,14362312793),(120,995415927595483293),(121,116561252900999),(122,968390481406345355),(123,10589070662788589477910),(124,7159938205905548295122350609023005),(127,118209245339783),(128,8671005642625087955083),(130,1040432681274695731),(132,96218408689806),(133,4611978784841981575194),(135,15502696503),(136,981870488727281691),(142,122407096840672632358789126),(143,98967926169768),(144,1035913683047817277),(157,55917431388194360284160059),(158,102816082641016),(161,63475320946320323218677814),(162,1292599620019085392),(163,4464634540573453680695),(164,986407629500235915),(165,12483526717),(166,12550856818),(167,4464580488581832212536),(168,118207567478919),(173,15975443374415238668344),(174,788217356501565579),(175,1058448726903808046),(176,127008022642830),(177,986403230916870298),(178,1058472919313989746),(183,968374535803076759),(185,37783396492993585914322999),(187,9262120995),(189,262473513392659557448776220682),(190,2028404386284037923462673126735878),(191,1753174),(192,106663836205190),(193,106664104640646),(194,1040449723167924374),(195,15234842758),(198,14905419600110310195234),(199,106663970422918),(200,106664238858374),(201,106664775729286),(204,7932937721842857205875),(206,981902928548782195),(207,986399382088925326),(208,810744151738220686),(210,11437526291494759424041),(213,1035927976296177703),(215,10847144907794660253702),(219,8597025012095827361942),(220,6369444173129812637842476311650351),(221,98968060395688),(225,15237573621365682618418),(226,14698029195),(227,1017933926738837618),(228,1035927981128999046),(229,119311441748110),(235,36573585072016539659739153),(237,1032479775902164654429017956383),(238,1053944579802652841),(239,4612122917624928157770),(242,18136064221712409658892305),(243,6862873374452841963543),(244,13959880839),(250,124258908258418),(251,10994736881380184383498),(253,96768768712843),(254,96216865128568),(255,4685796232327918672648607372460146),(257,1053937979980242959),(262,837765199746654346),(263,1053944579064430763),(264,1053937981860438154),(265,1053944578930204810),(266,1053944579064422538),(269,127008022159427),(270,14630715485),(271,11745222776),(272,14228791490),(273,8634058103033588433031),(275,126035128862779262621941786),(277,1058448728715903022),(278,87421510402183),(279,1058470170803470504),(280,32947139636544433706827810),(281,43223710147104724562149407),(282,94905288935630121780789279),(284,427413762655321143917864083924467887513646),(286,3288653839),(293,480376050129910541992489828490),(294,129204361732262),(299,8080619770170714595467),(308,247603725700719154157431570448),(310,842273747646120104),(312,1558295503346032671),(319,19109802627395240610011181250073083938),(320,11289920813158069854226),(321,11289920815357093109778),(322,55011733251250554369466390),(323,100617462112370),(324,102816485367922),(325,111833681639768119432634418),(326,102266796671155),(327,100067639189619),(328,711652310518538270),(329,120410953375858),(330,282270278373169389826809610246),(331,2312442301262406305528384630046738),(334,15771771019),(335,134704470073458),(336,995413729243398294),(338,124257230561394),(339,134155586650226),(341,134154512908402),(343,1099002567986659442),(346,129208120270962),(352,8523238036351483216022),(353,37783211994004011390222378),(354,15705333875),(358,3394610782210705539086),(363,4766908538977807615124014367826034),(369,1441187618846318617),(371,215421213946507966182945185807),(374,71031291804385585078034547),(375,2028399433919380983149711151349784),(376,118211795902578),(381,1058472920723677378),(382,8633913962000344662043),(383,963203791195364248658964037649),(391,100617059385513),(406,120410819158130),(415,128658297241686),(427,986406526230118514),(429,6161505284834560516118),(430,1666430276136091730),(431,14794739153262386675778),(432,126456119214177),(433,1035948325181456589),(434,11843327641718031310870),(436,98967590625448),(438,3357676757270472679446),(439,1040450825364340878),(442,1468229558448218118),(445,986399382491603098),(446,1040450275608436886),(451,1585333595798167632),(455,128654538522758),(460,116561790156994),(462,936857585822449803),(463,1058466323519602882),(464,1049459124130234482),(465,1062974317032202355),(466,1058466322378703002),(467,986406529451376754),(468,119861331779699),(470,103670001262959567227592760),(471,15436898419),(475,986406528108871734),(476,1589839392301080632),(481,6936818041063652671602),(484,1040432681274720302),(488,47688082829932397457944366957449158682),(490,842273746773524594),(491,8670843511938991063182),(492,7342448203917374709791),(493,13758939278),(494,11437373169657520111647),(498,127558181560496),(499,104579573292723340455665695),(500,842272098110136459),(501,1666451723256750181),(514,4464548965583463874585),(517,126456051449903),(518,128657491607642),(520,117570471193471488694116358),(521,32947139636544433371283490),(522,12470512453668838203410),(524,1058473471284658290),(525,124259646742642),(526,124259109585010),(527,8080516178031825715357),(528,1062978720179503218),(529,981902926334189683),(530,8523233532200489115763),(532,846853145309220564801958363154),(533,2028471242300489109506482273075206),(534,7018003432872599576236663391862794),(535,128655074705455),(536,70730646787499860863950945),(537,511805285337479959051515517612377982173218),(538,124259378307186),(540,1058472920589443186),(545,8670956112926066827421),(546,8338914727845095194738),(548,129207784661131),(549,121510330515570),(550,837770147146154099),(554,127007150432391),(556,70729023460508926341406892),(560,6899906540717217235110),(561,8523413693781327134894),(562,1067469673476931726),(584,126035128903319903525101618),(585,37783396497493888617611320),(586,14564303000),(592,120409946300555),(593,14429593735),(594,436943330768375441550184389349291197915186),(607,940939013525403961419945697309),(613,4237311749011185027091816076414821594164592668),(614,120408268595264),(615,98968060436655),(616,1058466321975689358),(617,37783211921946417352228890),(618,3549773284930045095105665733976090),(620,12618117935304398225478),(625,194620672491619),(626,767611684168065468537604784168),(627,8671010165468115255410),(628,26296534919090934823247901),(629,15772262570),(630,71031845175188647159521395),(631,1017916332539568242),(633,31738066224962816346259490),(636,8523413693779313803432),(637,36573843362474465589395478),(638,1058470171944370350),(639,128655344123962),(645,25577393817150391245302906748612830453105021763590),(646,129361814882671981649944602),(649,69521278119894779873943599),(650,4464634540575601393744),(651,124256894992498),(652,8633895978397020291217),(654,95668115750942),(662,1621353597059530792),(665,128108541313192),(667,15975443353523980722193),(671,8523364132742466101382),(672,123617129618052973334986786),(673,96722736327083636229152824),(674,1585335794821455960),(675,118210050777247),(676,13023964332520536506428),(677,1053944579668435079),(681,986407080079450226),(688,128654538571792),(690,1585386925266173968),(691,127557107581101),(692,6863008514329983770682),(696,87421510402094),(698,1666400589724934211),(710,37783396492990288990240824),(712,916113412467674390415538610231),(714,8670987639222433071242),(715,15503917271),(716,299616551602849656650003308575),(717,1597554),(718,1098993770350174322),(719,1017928976990388338),(724,5718783429814243287057),(726,1017933376915914866),(727,1040450275608043655),(728,1032495794575179479632694444058),(729,16443449524),(730,1053968767111405629),(736,1058472919582457970),(738,6863013050369298194547),(743,15435563055),(744,14351864145614343323654),(745,8634116677866290757767),(746,968374537346556018),(747,6936818044912748806259),(748,14315123789751604543522),(749,2312442300355490579888528234397714),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(753,3449143),(754,3514655),(755,3547451),(756,15503581319),(758,118211594018951),(759,1058472919582482546),(760,4611951758295274070030),(763,1058472920589287538),(765,3449113),(766,3514649),(767,3547417),(768,284361177655804617240852458975203837999482091549876258),(769,36573216069575573567225887),(770,3547421),(771,8523418198480667705503),(774,6973707030560253460595),(776,981902925864427635),(777,767549120744280908782603853851),(778,106661890015346),(780,14499591248083033849922),(781,118211594346631),(782,122407096840658888262115334),(783,71032472414028946530689139),(784,127008761110663),(787,986405978688807027),(789,63144090313623758366343919647932497937),(790,3383599),(791,29319808829428677921341469),(792,118761685909639),(793,3186995),(794,127558852468871),(796,127005405601927),(797,127008761045127),(798,16443408569),(800,3209985700644520189966),(802,3547447),(803,529893347551166240492519604253),(804,990912328974811250),(805,3383611),(806,3416379),(809,13872496542762679066649),(810,9262121027),(815,3547457),(816,3187043),(817,16617236399593237087901235419493253126),(818,6863017558368784269427),(819,1044962122311065775),(820,215511393419310),(821,14942313105852063088706),(823,3187015),(824,8338910223695510675570),(826,32040223946946570214768650),(828,107214867447922),(829,842273747041992818),(830,3187027),(831,3318099),(833,1860035030454681622),(836,3514711),(841,3514715),(843,15237960912789815353375),(844,86870680715294),(848,1058456974516109446),(849,10671480878),(850,126453099315302),(852,16376160370),(853,1058473471284396146),(856,842273197286178931),(857,129207314808967),(861,986405979695562867),(862,15772434637),(863,96218407903247),(864,32947139672586426409041964),(865,8523229028602338467990),(866,128652122570858),(867,15705358563),(868,7896143322233626288267),(869,70729097265501268822294642),(871,87421510426759),(872,129758144094347),(873,3416435),(874,3039519),(877,94904919883651758474739738),(878,960738189015586725194300145681),(879,129207314808974),(881,102266796662953),(882,1058442130840871051),(883,11585118278274758623261),(886,129758144364683),(890,1441187618846343197),(894,1711502556964552764),(898,2454431560583041301546289728946210),(899,12618090910408166268950),(904,8633918497494601515146),(905,11437733493362508881970),(910,309519467786282299260091490318),(913,4464359791307088150553),(916,126456319918127),(921,11745321099),(922,117570471175457090184601610),(928,129202213765184),(932,6863013050369096867955),(933,12618090910408166268998),(939,1053962172861079694),(940,284755831075917288663650066470),(943,968391028141899890),(947,1058472365866762304),(952,765698808541700142),(968,37783396492985339442855992),(969,9262121080),(971,100064820248630),(973,102263843504186),(975,9262121024),(977,119854821253149),(978,119852807954519),(979,27808651550416138681237526),(980,8634116660276319305863),(983,119856029548634),(985,9262121056),(987,36574249231378683204780061),(989,968361340321185846),(990,12765849526525684760635),(991,16624574865262352122691598),(993,282280554095039643588122443794),(995,98967590600828),(996,37782510941179011878084630),(997,2066283061724846432270),(998,36574249204354882658844697),(1000,1035930730847658123),(1001,8597218666330316988586),(1002,1441218405574451217),(1003,128658296782878),(1004,8744319691473646215216),(1006,2398346975798534291481),(1007,824254950284402785),(1008,11879686190),(1010,8486344547104082747565),(1015,86444690144583331139248159),(1022,981870487116668955),(1028,963872582959571002),(1035,968358042658750560),(1040,13873000950870357991480),(1044,1040427732599824519),(1047,103367400765086945107173401),(1056,8634116677871190278348),(1062,8523359635189078581294),(1067,8043744286519219970071),(1068,1414224301640867890),(1069,1058466323385147527),(1070,11843327642267988451354),(1073,8080511661237051899962),(1075,117656066662489),(1096,15237528551280588808230),(1113,13557637262),(1114,3383583),(1115,2629919),(1116,824242854582894622),(1117,126454038577241),(1118,11437373169657520209951),(1119,2398346971400487780369),(1120,1288079525166702614),(1121,10552519497145815859222),(1124,157784281120816),(1125,3449209),(1128,8596979942010934272056),(1129,837722313356206107),(1132,34760196396652087829258262),(1133,4464634536726975152184),(1134,15704457263),(1135,4464634536726706651192),(1136,2892063),(1138,3088695),(1139,581898014827471957710263787675),(1141,2892091),(1142,1040432130981806131),(1143,100617126535303),(1145,4464634531777360625712),(1146,3579064711049407315990),(1147,1040432681274515591),(1148,129207382008018),(1156,3547423),(1157,1950108670390165518),(1159,1058448728514674830),(1160,129206576586894),(1164,10551947485560669921311),(1165,455617246170867498827846647839),(1166,1288079525166702606),(1168,106393515870361244291309648),(1169,106664641511558),(1171,968374535870169230),(1172,11437526296992653131814),(1175,11806479192865622130736),(1177,11806479192865622056977),(1178,896312544523829383),(1181,1288059732078305294),(1182,123617277192009961460531234),(1183,2629947),(1184,7674737343057508827270),(1185,2398346971950243561486),(1186,37783396492985339442847800),(1187,4612172460518827057181),(1188,117657006293078),(1189,8486322025257252274310),(1190,123615100291544634567647238),(1191,3514721),(1193,176478126571600),(1194,10588683330128273858582),(1195,3579082725447916797974),(1196,37783211944481458322112560),(1197,102816485294234),(1199,3383643),(1200,1012672734756945604285275889698),(1201,128658296979510),(1202,2580767),(1203,36574286124867380446683161),(1204,386275075653531635507761176635),(1205,29319845686888028321480733),(1206,9262121084),(1207,6862904954082770862138),(1208,1441220608355999797),(1209,127008023118026),(1210,14020088509750865256508),(1211,3579082729848245289008),(1212,87420771762222),(1213,71032730821593108833190022),(1214,3383607),(1215,4464634531777360658488),(1216,2629943),(1217,2398324453952576495638),(1219,2810167),(1220,2066283055127776673814),(1221,3449175),(1222,1292580927314640918),(1224,3383639),(1226,10588822942266880737311),(1228,262474119626695491017844785186),(1229,1040432131183337622),(1230,117659958714422),(1231,2892119),(1232,842260551895662620),(1233,3416445),(1234,6442917943),(1235,12214599737),(1237,14315123807345938333762),(1238,34760011924705551143452694),(1243,8080642278820653785222),(1247,14430003350),(1248,96768768565387),(1249,963870386419859479),(1250,96217939001494),(1252,3416411),(1253,2842967),(1255,12765664863547799822362),(1256,127006881996969),(1257,1035945575462789254),(1258,114362498277535),(1259,120960977617035),(1261,1040432130981970062),(1263,8486484121853924925523),(1265,85766269542459),(1266,8486340029205837258813),(1268,120407194779787),(1269,1053928081825734717),(1270,15503745190),(1271,2398328957551734079502),(1272,117269494144196338226946082),(1275,71031734548770148672716938),(1276,127008022642771),(1277,130305416896654),(1278,15704260655),(1279,15704899680),(1280,14631010397),(1282,127007552815239),(1283,1441187618644942865),(1284,544759813427198308464242081834),(1285,3383667),(1287,4612208495362153349176),(1290,37783396497499936803749944),(1291,226503757889592),(1293,571983612963129057768741756954),(1297,13872496542212319518776),(1298,309521584070553912365539541018),(1299,86869271273502),(1300,128649974456375),(1301,32040297801453765893636102),(1303,13651153631026661179442),(1304,4464580488031405129753),(1305,96217938870406),(1306,8633913992245169733770),(1307,121510263619773),(1308,986400482137440410),(1309,83567246254135),(1310,2398346977998698528794),(1312,37782510941183410327478320),(1313,6863008486290155315225),(1317,129207784136843),(1318,129207314727054),(1319,1400667867993014320),(1321,11806461178466844139537),(1322,1288077325875011598),(1323,96216797241383),(1325,981872140209569820),(1326,819742001720664094),(1327,13086695479),(1331,8633913992245169840270),(1332,11585073225236054728730),(1333,13490045063),(1334,986391134678106271),(1335,14698438810),(1336,119861331779735),(1337,129206173704365),(1339,1040455769877454919),(1341,14020088512500852293692),(1342,12215058489),(1344,91819892490375),(1345,118761685852310),(1346,1058470171273388209),(1348,127008023068814),(1349,118211594215559),(1351,127000640020519),(1352,114362766712991),(1353,14430060745),(1354,120410617782426),(1355,4612122915974116999197),(1357,963870937316548747),(1358,157239759593498),(1359,13872496542762007986201),(1362,96217670492299),(1363,1562782060006227994),(1368,129207314809030),(1370,34759975017706603835285526),(1371,173179591688272),(1372,309514329630174494103362068497),(1373,3579078226246335963158),(1374,4612122915974116933661),(1376,986391134678147211),(1377,1044962122311065646),(1378,3394610777814538117142),(1380,1292566082363932698),(1382,124807925784691),(1383,1053962172860842122),(1384,3579064714900986707990),(1385,515043205641529215043431448602),(1387,3579064711049407315982),(1388,1288061931101593622),(1389,127008023134358),(1390,12765709902292852490266),(1391,13959913611),(1392,29319845736440269612998687),(1393,3579082731499056414746),(1394,35063091961364546388115530),(1398,12765561280205473407007),(1399,309521584070576447957808717883),(1400,819754099772031030),(1403,2398342468350616248334),(1404,1396214294534086678),(1406,2066283061724846440470),(1407,3394610782210705539094),(1412,3247018815222519611406),(1413,3247018808627060531226),(1415,87421510402187),(1416,127008761110697),(1417,1704131),(1418,4612208495364301086808),(1421,873798943695257734),(1422,120960977600651),(1423,1950127362490695709),(1427,13556654151),(1428,13960298631),(1432,63140865388218089759925032312006836290),(1434,1589839395187032124),(1436,2515308503280075497729613917339700),(1437,1288077325875011610),(1439,1765468785135386664),(1440,66196141802114400809312278),(1443,7708093146764150929878369727389722),(1444,3579082731499056414794),(1445,52174511276858908223245567086349860904),(1448,7933054830278254051511),(1450,96768433053742),(1453,986403780672577675),(1454,4462635249165255837419295248351370),(1455,13651113095330674655303),(1456,282280554205729115229634494482),(1458,1040432681274704047),(1459,13288743054),(1460,9530122315),(1462,7626953570371634206016490371997718),(1463,129206576210059),(1465,32947139632030936394186758),(1468,101167352037399),(1469,120410079993883),(1470,1288114711418036255),(1471,118207567044691),(1472,3039579),(1474,129207314751630),(1475,1589819052812550214),(1476,113652309244507546731610189),(1477,1666456664415027250),(1479,1414215499172503594),(1480,968374535333167168),(1485,15772016779),(1488,846853145309220565352855535686),(1490,297140974714950986839901093940),(1491,129207784661197),(1492,117657945710681),(1494,11585253399457786454071),(1495,2535600811265774694448609651712017),(1496,36573585126071831024336951),(1497,14905428604010761609222),(1498,127008761258150),(1499,29319845722916825340444701),(1500,16443408573),(1501,97318255845422),(1502,1040450275608019079),(1503,4611951758295274070038),(1510,118211459817607),(1513,4464634536726975143992),(1515,259998238514953939953316651042),(1516,8560329705972183711912),(1521,1441220604597854264),(1522,1441220604597854256),(1524,13557637318),(1525,4612208486566060326968),(1526,47757034401222688613269534),(1527,1288059732078313497),(1530,571996609764109550677930729494),(1532,1441218405574606903),(1533,103915862720668),(1534,103915862761628),(1535,127558852821207),(1536,100617059377291),(1539,134705946779861),(1540,968361341193633888),(1541,12765561280206010458189),(1546,129206576070795),(1547,819740898450939932),(1549,129207784571019),(1550,8634058120078233428106),(1553,129206576586950),(1554,15772262598),(1557,1040432681274695830),(1558,873794544507895942),(1559,13087662239),(1560,968388281309192331),(1561,8523413684433464967302),(1563,127008761372838),(1564,8523413693779313803398),(1565,129207784661162),(1566,127008023134231),(1567,93469629538350),(1568,11437499272096421175334),(1570,127558852731046),(1571,119854821285981),(1572,127008760782983),(1575,963870386017198219),(1579,87421442850832),(1580,11585118260682304167978),(1581,127007552954503),(1583,129207784546474),(1584,12617969311018801094687),(1585,85770296361021),(1586,13960044683),(1587,129207784399021),(1591,1058449279075737739),(1592,7158183480145401471146),(1595,98967590600768),(1601,87421442588700),(1604,102816753819818),(1605,8375664084311025746090),(1608,842269349196808334),(1610,716157561896435770),(1612,981868288160776281),(1613,981886983817895994),(1616,3357676757270472679438),(1618,968374537145409671),(1619,4612122917624928157722),(1622,1058470170803527855),(1627,810745251451093022),(1630,1053942929327112222),(1631,129207784300717),(1632,1597582),(1634,8117553796211801309340),(1635,118761685377159),(1636,990912328639144093),(1637,981871586695684126),(1639,10201276503),(1640,129206173687981),(1643,8080547694432385982598),(1644,14362542169),(1647,96768768655499),(1649,1058472916629209118),(1650,1053962173062168714),(1655,4612208486566060294173),(1656,120406858768467),(1657,981886983818403975),(1663,1418681715068755994),(1664,12987489696179685089360),(1665,37783396492990288788676637),(1666,127007552839815),(1667,13490184327),(1669,1058446529491361943),(1670,11745222686),(1671,517286689366230118061172669833153459150879),(1672,114360954577031),(1673,98967590600824),(1674,1058472370631721099),(1680,8486322015906839584791),(1682,968375087236792473),(1687,124806650757288),(1694,1058466323049701515),(1696,7932973748439779303562),(1701,8486150848332190588975),(1702,824254950485975175),(1705,1040432681274720431),(1707,37783396492990289057349692),(1708,11437499272096421175318),(1712,15705358383),(1713,8043618172539943247899),(1714,571996609764109550677863374870),(1716,128655343173679),(1717,128658297012282),(1720,96768767647783),(1722,8043600154838469697559),(1723,1441235451695824951),(1724,10552519497145680912406),(1728,8043618185727237677083),(1729,129207784317098),(1732,777516413555760094553181634604),(1733,7932973744041330139274),(1734,2398328957001978265617),(1737,93469830922286),(1738,96768768680071),(1739,128658296619142),(1741,96218677297287),(1743,52174349017582079009859655311515041832),(1745,15436021807),(1746,123315045737123898500644930),(1747,104881067035475740862144538),(1749,96218610188430),(1750,96768768655495),(1753,96768164479022),(1754,873795096142897198),(1755,96768433111086),(1756,71946777714159531832689697108019986472),(1758,128653464035358),(1759,1425515),(1760,3209985700644520189978),(1763,15436054575),(1764,2398346971400487747601),(1766,842268248410013742),(1767,1693453525650997364),(1771,15705358400),(1772,96218609991815),(1773,837753097937174585),(1775,1585333595798208599),(1776,15703998511),(1777,37783175050993312446734358),(1779,11437526317883373985814),(1780,1040432130646196270),(1782,824255500577480846),(1783,12618469225971206258775),(1784,819734301381173264),(1785,13023946287331674546193),(1786,873799495061684358),(1787,15705358456),(1788,981863890114289680),(1790,10588723865274370351130),(1792,15435825199),(1793,4612095881731566329887),(1794,206716307021912),(1797,15571148995),(1798,26296534905579585715617823),(1799,621570422366511195),(1800,981886983952621703),(1802,127006680727726),(1805,113643491624268673533354039),(1808,111829881506892948957519927),(1809,1053962166686457949),(1810,100066161795102),(1811,1288061931101593614),(1813,10552519497145815891982),(1814,126454440779806),(1815,8043613682685285965914),(1816,837753100084912186),(1818,83571206004825),(1819,85769960824925),(1820,102266795671609),(1821,11806479223652350386231),(1824,127003324899409),(1826,981886981669904411),(1828,1022435325195247754),(1831,1058470170803527819),(1833,126454038126616),(1834,309519770017737200168606097422),(1835,96722736412686121257410616),(1837,1040432681274490926),(1841,15705358460),(1843,8523382161436170436782),(1844,1058472370631991435),(1845,128658296766492),(1846,128658297274458),(1849,11584825526706189361181),(1851,15705358510),(1852,1441251946517766192),(1853,107214061944976),(1856,129207313866835),(1857,117660227149882),(1859,711652308370792478),(1861,126455515267206),(1863,69519950035413760782483590),(1864,4612208489316584456252),(1865,70729318626425204192133254),(1867,1040455773166362759),(1868,1058470171944280203),(1871,873796745746006182),(1872,945838393240854617),(1874,7158183480145334214790),(1875,1022419930287661190),(1877,873801143792525446),(1878,96721223748140282277273656),(1879,6530440166308080459798),(1881,96768432914478),(1884,1040451924875935949),(1886,37782289463144991978414094),(1888,118761685704839),(1889,963857191877664907),(1890,8043428983966091583535),(1895,32040223946949318993838090),(1896,12765709902292852555850),(1899,71032915171921012888821894),(1900,103371201321300479883870230),(1901,126456119214144),(1902,1035928528602538048),(1903,68725718605888),(1904,7969961829221736202270),(1905,34760011924706101771714630),(1906,1040455772025577647),(1912,12765664862997775466522),(1913,11879653422),(1916,819738700904136727),(1917,1414190210337841178),(1918,1012665177679242374300435759121),(1919,15705358432),(1920,129207314825370),(1923,127005338452103),(1925,114362498146449),(1927,123314123386405015691821122),(1929,128655075106870),(1930,34760196392146288641253398),(1931,117269494288329120636485649),(1933,2398346976348290105366),(1935,127005338452137),(1936,284752808613717738307371589654),(1937,37783174906860530037088278),(1941,1000285777286429109445917474850),(1943,15503802569),(1944,93469629595694),(1947,1058448728514699406),(1949,129205167022126),(1950,3210102802481504575502),(1951,1445706064028319770),(1955,119857371389982),(1959,12987070844371909402653),(1962,12618009843414642122777),(1963,126458199761035),(1964,70730646931614499184394399),(1966,129205704024239),(1967,11806974655902626881592),(1971,55011954395986316409323546),(1976,9597673518),(1977,126453434867776),(1979,71031550081329411241623686),(1983,129205905252491),(1987,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577877 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdce1a7834d1da1 0xdcc41c85530ca9 0x2e6c2a1865712be 0x20f440e856f0f9e) (w 0x3c2220c47510a6 0xa4c1dd88f91526 0x14f40ef88388a7b 0xd342208a970eaa)) (q (w 0x20f440e834f0692 0x15ac423444190a6 0x110642184410a87 0x11ec22b815b0d15) (w 0xb740b98441106a 0x2074427883d10a6 0x43c421834f0696 0x24c05f8956821f))) (q (q (w 0x58c42c85568127 0xad427e415b8776 0xd3c1a584d882e7 0x165c21a84628883) (w 0x2340a84435856a 0x154e6df884689b3 0x24e25883f70125 0x41c4db8adf0ef2)) (q (w 0x1fac1de89d7074e 0xc149883d021e 0x43c30d87ea8aef 0x15de2bb86550526) (w 0x15ee220899f1bbd 0x33442ab830f1a5d 0x20741d688528b13 0x1686220857b08f6)))) (q (q (q (w 0x43c3f586b30071 0xb4c04e88430a86 0x1a6c26f83f70b42 0x20d423d84411322) (w 0x43c3f5883d0aee 0x1acc58e86548a87 0x137c1fb85430aa6 0x110425889910d36)) (q (w 0x15dc41a847b0af6 0x11022a1c84f107a 0x214c41e83731396 0x20d442785431072) (w 0x17da2e1c5970aef 0xb022e5c5c30692 0x266c10786cb055a 0x83a156c2870336))) (q (q (w 0x18f45dc809d0d96 0xab453882ab088e 0xbda107c19b050e 0x1672081c1dd0206) (w 0x27408183d514e2 0x83c2d98dbf037e 0x170c2a1810f0fd6 0x13ba081c5cb108e)) (q (w 0xdcc41e41dd9916 0x2014497865712be 0xb4c12e826b03ba 0x20740df809d04a6) (w 0x150c41c810f0fd6 0x211c0818dbf10a6 0x13643e741038b96 0x1fac01c80eb0ade))))) (q (q (q (q (w 0x40c4278843021e 0x11c2081c83d0aee 0x1954545802f0752 0x49c0928123089a) (w 0x43c3f580e90206 0x214c23a81de8247 0x210c17d85971072 0x1f3c6df856f108e)) (q (w 0xd3c1a4834d011e 0x1fac091892703bb 0x15d44294123821e 0x1a14369884f0206) (w 0x59c398847d08ae 0x48c41a834f0696 0x7740b04123907a 0x77608787eb01d2))) (q (q (w 0x214c264857b109d 0x48c3aa81dd106a 0xbcc04d41df907a 0x1f7c427409b858e) (w 0x23c091883d0136 0x1f3c2b588471a16 0x26e08787eb0ade 0x26c1eb826f1bd9)) (q (w 0x15bc42387cf011e 0x43c3f583490ad6 0x26c0ef88428137 0x20d4220884e8137) (w 0x20120eec1dd0247 0x4cc5c286df02b6 0x2714083849f1072 0x211c3e78d0b011e)))) (q (q (q (w 0x210c1d7856b0ade 0x179c344869303ba 0x9cc2c986d90dae 0xd3c1a8834d0136) (w 0x20f4081810f0fd6 0x26e1908e72811f 0x12dc57285a5109d 0xd3c1a8834d10a6)) (q (w 0xe20adc83d0206 0xeec656884f0e92 0xebc41e815b1072 0x1f3c2b588470206) (w 0x43c3f588430ade 0x15e4473813683bb 0x32b42a78557197e 0x20e41dd8e991e02))) (q (q (w 0xebc047834902b6 0x1f3c2b588470206 0x1fac0ee807f0ade 0x48a0adc843021e) (w 0x1a44034898b02c2 0xdb41388ca1017e 0x23c3bc834f069a 0x1c3a0eec15b107a)) (q (w 0x1a403786df0802 0x3c020efc08f0ef2 0x2fc03f8155020e 0x83e797837a80ff) (w 0x389c0ab8755020e 0x48c345890903be 0x77441c83bb05f6 0x20f404787790692)))))) (q (q (q (q (q (w 0x25ca0eec80502b6 0x1aec0efc5970182 0xeec0818349095a 0x195417d806484a7) (w 0x1fac1a48253026a 0x7760ee815b021e 0x86e41c821b02b5 0x214c1b989cb0245)) (q (w 0x20f40ee88390436 0x354a0eec2370aa6 0x1a1416986d306ba 0x213c41a81230b42) (w 0xd4429a82c5186e 0x6fc41e8103069e 0x1fac0ad81dd0f9e 0xb4c615421b821e))) (q (q (w 0x3dfc2938e490b7e 0xdfc2cb8c4508ea 0x48c42781bf186e 0x1b5c50586890dc2) (w 0xd3c1a882730b26 0x7743e7883d0206 0x211c08787eb02b6 0x1afc0ac41038436)) (q (w 0x94e32f8909068a 0x276c12e806913dd 0x329432a820919be 0xb4c129868b0246) (w 0x40c4cd8d53017e 0x20f440e808f0ef2 0x1f3c08787eb037e 0x86c423815b03ba)))) (q (q (q (w 0x40e05f88ec811f 0x6f474c8f5d0301 0x48e1bc804e821f 0xde40adc3b3009d) (w 0x6d46d541dd86a6 0x86e4648156836b 0x25b2138c417009d 0x4dc25642ad81ce)) (q (w 0x243c79b81c88583 0x32444ad81a08393 0x542103c2071e6e 0xeec1d342f78116) (w 0xd2e073822c8693 0x9c615089bf04e1 0xa521a6cac902a9 0x295415f83dd0082))) (q (q (w 0x23c48486451676 0xd3e08d834c852b 0x29041a28a430e59 0xd462a286a70cbe) (w 0x23c25a84b31671 0xdb615a851686bb 0x26fc02784e706f9 0x312421c836e86e7)) (q (w 0x11b21b7c2b5177a 0x26fc273837305e2 0x10841f18c1a86e7 0xdbc4df818300b6) (w 0xdce15a837318be 0xdf64128ca71045 0x5fc1eac0bf02c1 0x25f41ee82bd0843))))) (q (q (q (q (w 0x91c12083450cae 0x25544f7443980d2 0x255452a444182b2 0x10e606a843913de) (w 0x81a223c47d09bd 0x295459d8069020e 0xac1c28164893f 0x8042eb402b86de)) (q (w 0x266c054436f8672 0xd040e98b4a89df 0x150e32f85e70686 0x154e04782ff1e2d) (w 0x9cc4d186fd0555 0x35456c8bbf0c12 0x23846ef43298652 0x15de75280a88aeb))) (q (q (w 0x2ac2296c6b90a59 0x26a1ecc4d107b2 0x1bd204dcad912ca 0xb6c503436586ca) (w 0x12dc4a98be28af7 0x2fe445b8a548b3b 0x16c62d886588b43 0x18222d9c49f0151)) (q (w 0xa641ae45c3844e 0x1a6c2de84db0a8a 0x182c45a83891196 0x2cec58588f51b82) (w 0xe4c1ae45cb81aa 0x16fc26d85450532 0x22d4465869b0b7a 0x55447a8afd0c16)))) (q (q (q (w 0x604780008baf 0x177a2eec08f0bb9 0x23c1af45df811e 0x17ae047866a86bf) (w 0x1862307c08f1355 0x23c2e84617811e 0x18660478ba48ba3 0x9fa30dc08f0c39)) (q (w 0x23c4a6427f811e 0x189604787048c3b 0x369231ec08f0d81 0x23c39a463f811e) (w 0x5f6047817c8cab 0x1802208c08f0821 0x23c5984601811e 0x2ae04780aa8cd7))) (q (q (w 0x198a08ec08f0239 0x23c7874663811e 0x19de0478f168cdb 0xf4203ac08f00e9) (w 0x23c00943d1811e 0xbfe04782fe8027 0x132a048c08f0121 0x23c28544cb811e)) (q (w 0xaac3228af8811f 0x136a285c5a30d4e 0x17ec34d80fb0282 0x1f745f7860b116a) (w 0x358a0a0c2db018a 0x66c1b745fb82a6 0x176159805c86df 0x1a162cb83a915b5))))))) (q (q (q (q (q (q (w 0x4c44f48025095d 0x8841f84687877a 0x1a261de800b00a2 0x98c57b468d865a) (w 0x36fc40a87650e36 0x792347c0a90a3a 0x1ddc401875303e2 0x52c347870d105a)) (q (w 0x5342e083790942 0x88463281c50d0e 0x1a4257832d0732 0xef40cf80870152) (w 0x37f471341e58016 0x1c5c01c871e83e3 0x1552250c00304c6 0x15bc6b088a10fb2))) (q (q (w 0x31940a684a10e52 0x3b6c00582210152 0x7140cf808703ca 0x12bc196800b0006) (w 0x7961de84ad0962 0x12861de800b033d 0x79402883bd1165 0x33141f08ade8d1f)) (q (w 0x4ac0a6868d0d0e 0x5bc150469183ca 0x13c20d86c71a2a 0x331434780510d22) (w 0x5340f2868d0256 0x20b20b7c00b0d0e 0x106e3c4871b117e 0x276c05481c50ada)))) (q (q (q (w 0x1440a5816f0b82 0x79408380570256 0x5be1de814d0d0e 0x21c333809919bd) (w 0xb1427f8099837e 0x36fa0f2c3bd02de 0x229227fc3bd0132 0x19744a784df08f6)) (q (w 0x21fc1fb817f1266 0x1a3641683f11512 0xdfc56d841701e9 0x1e246e480bf0d76) (w 0xc8c3468051010a 0x2c27f88a7105a 0x5bc16280990152 0x7142b081e5077a))) (q (q (w 0xef40b782c50132 0x3d421e81488133 0x526005837f0b2e 0x5bc0a486270131) (w 0x11447ab86ba8133 0x39da0f2c16f077a 0x434049443d810e 0x337c49384a9197a)) (q (w 0x13244b5825d1382 0x398c73580a91dfe 0x95c6b58dd71ac2 0xfc41fb8221082e) (w 0x7940bf8a930016 0x26421e83bd0132 0x95e299856683cb 0xc645fd8bfd032a))))) (q (q (q (q (w 0x3c40298271062a 0x12b4549819f004a 0x794313813516b6 0x5bc1de800b0132) (w 0x1c5c45f878080a7 0x22fc3c74099904a 0x1c020f2c8330e42 0x1d4a138c70b128e)) (q (w 0x1d1a21ec803128e 0x10f445f8775128e 0x156404c81e504e2 0xe8c0a583f70152) (w 0x41c0958adf1536 0xebc0a486270d76 0x71402984490d0e 0x5c2029c16f077a))) (q (q (w 0x5260958687038a 0x5be06a898d1675 0x1e320f2c4c917d5 0x67a138ce2517da) (w 0xef400580870e66 0x205471d88a48747 0x10f645387fb105a 0x1d9413d82030be1)) (q (w 0x229c3fd88150f12 0x11246b044519b7e 0x12b400581df075e 0xe8c05483bd074e) (w 0x147479e87fa83bf 0xe8c73383711b7e 0x5fc250808500d2 0x100c0ef86bb00a6)))) (q (q (q (w 0x39da1d3c3bd095e 0x377a1d3c3a70746 0xdc43ff899d170e 0x5fc110839907b2) (w 0x12c421f83a70a3a 0x1aec2578403095a 0xe8c250808503be 0x12a600583bd00a6)) (q (w 0x12a43f9822107b1 0x100c21f83a70a3a 0x5fc25784ad0d76 0x2c250808503be) (w 0x77e1d18053077a 0x1c5c0d5806f0f7d 0x2fc0e2851d0126 0xa4c22582a104e6))) (q (q (w 0x11941f183b70c92 0x155436f8d15075e 0x14c1de800b0892 0x15c08383a30152) (w 0x35840ef813100a2 0x1e02049c3a30152 0x15542ac878f128e 0xe8c054856d0f12)) (q (w 0xef41f883f700ae 0x1dd4095874700a2 0x6ae0ef81350262 0x1d92150c68903bd) (w 0x15b43fd88a70652 0xcb44eb84b11ad2 0x4ac1d180a90542 0x144544817f026a)))))) (q (q (q (q (q (w 0xef42e081ab00a6 0xa8604981df00ae 0x4ac1d181c508a1 0x77c1508131026a) (w 0x9ec5df413180a6 0x255c3ae880d110a 0x5bc20188f90962 0x4d4095810701aa)) (q (w 0xfc41fb83f506e2 0x2a240bf82a10356 0x77c02883bd0262 0x251c40040938126) (w 0x24c3a787e70fe6 0xfdc09885550ab2 0x4ac028813507e2 0xef402981df00ae))) (q (q (w 0x2a427e8d6080a3 0x61c028897a80a7 0xa4c255405780a2 0x9f42e8860e8127) (w 0x3282095c2bb1446 0x29cc12b41318806 0x25cc376820d032a 0xd9c1fe856309d6)) (q (w 0xb745b641358766 0x74c10c8b60832b 0x6fc04081088357 0x1ee03d8108838b) (w 0xc0a084c0eb02a1 0x96a0e9c301008e 0x21741a141df80d2 0x95e021817a841b)))) (q (q (q (w 0x9f61938efb0b99 0x253c22d8cf109b5 0xa8632b865d1322 0xe5400884b50cc5) (w 0x3f407d84db09be 0x10432185fd129e 0x3143e582bb15fa 0x4408c808e8083)) (q (w 0x55449d84db09be 0x17f42f2894f01fa 0x162c5714011818a 0xd7c1418119096a) (w 0x17cc2fa86330ba2 0x54050843b016a 0xa6407e80fb0736 0xe4c09580aa802b))) (q (q (w 0x137c08c8019096a 0x1a9c0aa893b09b6 0x542fc85ff116a 0x194c2df82bd0532) (w 0x10400886e90c86 0x2a2008c489018a 0xeec02b40158482 0x167a047c6b30083)) (q (w 0x34bc11740a1856a 0x4ae6608182816b 0x60c095825113d9 0x4ac2ca82148257) (w 0x4ae0c18355030e 0x3b940958201071d 0x4ae0c3818306a6 0x382c1aa85730a9d))))) (q (q (q (q (w 0x61c1a98ee50422 0x7d2095c12b0306 0x94466042018512 0xd4c0c38c330a4a) (w 0x3a2c095c12b0306 0x21440a28a54842b 0x153c2bc8b12828b 0x60c1aa822f830e)) (q (w 0x150a095c12b1b2e 0x149c5ff4225844a 0xb144be86e10b7e 0xa0e282858e84a3) (w 0xc1a14cc6c31855 0x1c8a194c92914ae 0x24fc5fc435f84f6 0x35c4183438f94d2))) (q (q (w 0xe6e32186511252 0x206471889670e59 0x208c08d88028747 0xaf40d18c44874f) (w 0xf66308802a877b 0x5921f1ca6f1a81 0x26642c7443b88ce 0xd42cb41a5834a)) (q (w 0x248c28b403582c2 0x2e045174161830e 0xea4239443f8936 0x28d405443a988e2) (w 0x96c0f1811e8893 0x11d42cb411f84b2 0x1d60d6807483c7 0x269a0d6c02508d1)))) (q (q (q (w 0x13a225c2d31a4a 0xf8c536445186ee 0x11c40e5847287c7 0x119631583048397) (w 0x135c1f983711e41 0xe2426f446787ee 0x131431f866d08ba 0x295400c82be88d3)) (q (w 0x11c606a88b512fa 0x2f4a239caf90555 0xaea250c4db0a16 0x169445344a98c8a) (w 0x196c46585bd095f 0x1b8413981c289af 0x33242de83130806 0x27ac21e85a5025a))) (q (q (w 0x2fe418d88a71c46 0x20b425882b309ae 0x135e13d82be8387 0x208c43b8abd10d1) (w 0x7e405444ff8eb6 0x246436a859083f3 0x142e38388748a0b 0x1512038c0711049)) (q (w 0x144451843b98772 0xe541ae45118a0e 0x15147028a9f0546 0x1b8407d80fd09b6) (w 0x1a2c4c885ff0d36 0x3ee0648f5515a2 0x2a2151cead0151 0x395c3ba4207840e)))))))) (q (q (q (q (q (q (q (w 0x9fc5af874a8a2f 0x264425b84090b4a 0x14962a2869b1416 0x178c4c5819508b5) (w 0x3d7c05441959196 0x202c6f1881a8a67 0x2e8433e860e8a87 0x150e2a1880c8ac3)) (q (w 0x21a22b3ccad0151 0xcf411c457391a6 0xcf60838ad68473 0x150a2c5c8b71ebd) (w 0x65428545439d06 0x262c76c850b9316 0x165617a8d128b23 0x310224fc58b093d))) (q (q (w 0x162e29385bf11ca 0x17c61aa812b0aad 0x17c226bc0d509ad 0xc8c3ce45f1800e) (w 0x11ec2d285251d22 0x17d606a8ab48be7 0x1f5c69080d51e25 0x9ae13587e48bf3)) (q (w 0x145e3bd8e3b0a2d 0x206a2ffc11f1855 0x20344058e83162a 0x128434b869a8c23) (w 0x35416e85d68943 0x15d62ba89188c4f 0x7c215462b896e 0x318415e84df0712)))) (q (q (q (w 0x45c4be894f08ba 0x195c32e83ad098a 0xc8c71d8bb11e36 0x2cd46ef401f85ba) (w 0x7e23d801e8713 0x17c61ac800b0be1 0x17fa319c99514a9 0x29a22ffc1bf0532)) (q (w 0x20c43ff88ad0646 0x198e05f8a1a8ca7 0x4122fdc5fb1af2 0x193403e823505a6) (w 0xe3a082c8c10c12 0x198c08246878646 0x175a082c11b0646 0x225c71a8745018a))) (q (q (w 0xdcc21d859e8cc7 0x175c4c488670346 0x10ee44b8885056a 0x2fc06a837302fd) (w 0x167c03e843a8b3f 0x1e4221dc2dd0236 0x21d439b8c9905d6 0x8240ef89428b3f)) (q (w 0x30ac491825d017e 0x38bc2e28d5316ca 0x17ea0efc1bf1076 0x22d44d184cb027e) (w 0x195c32c848b090a 0x167c1758be312fe 0x169419181df0e6e 0x21ac0df824d10ee))))) (q (q (q (q (w 0x80a09fc8751016 0xfba0efc06916ce 0xeac1fb898b1bde 0x24746508ad70c16) (w 0x3d9a101c4090236 0x267423d827b05ba 0x122e56983f2890b 0x1b743ea831f1e55)) (q (w 0x1ac32f85d10bba 0x10041c387090d4e 0x80c034848b07ee 0x1fd43ca80cd01a6) (w 0x12142fa8ab50fe6 0x1ae204811b02a6 0xba403c83c50825 0x8a446d832b1bb6))) (q (q (w 0x203458a84b71d22 0x1e64403859708ea 0x9fa114c5351032 0x1e644068e83096e) (w 0x140429a822902fe 0x3b8a114c8190b4a 0xdc40bf84b70a72 0x30dc4068e830c22)) (q (w 0x20546df81bf1dca 0x206c2d28229058a 0x2a2114c8031032 0x22b41e2ce03020a) (w 0x2b456b44859062 0x1f1a056c3f70802 0x4141268e490532 0x6fc77289d11efe)))) (q (q (q (w 0xf644b6429986fe 0x380c05683f3073a 0x46c0a982990152 0xa662cb847506fe) (w 0xa641ecc3c51109 0xa745c88ada8533 0x2ae41be870d0806 0xa6401388251066)) (q (w 0xa662cb84750236 0x17fc056c0ad0151 0x2ad403480bf0916 0x46c23d82030be6) (w 0xf6441244cb8812 0x14d414c817f0996 0x20b41e288a68533 0x9640348202878b))) (q (q (w 0x160444280e302fe 0x6fc0828667186e 0xf142b68dbf004e 0x8a42428299058a) (w 0x11d4249880c804f 0x150a101c8190b2e 0x1694101817f01aa 0x20643f38e391036)) (q (w 0x1a42104203804e 0x179448e88c11232 0x46c3ff86530ca2 0x1e41108c228453) (w 0x21543a28259891a 0x207c12c872e8533 0x28c1af82990d0e 0x20ca1ecc59706fe)))))) (q (q (q (q (q (w 0x5fc03587e90a0a 0xb74128892880d7 0x1a448586ea84a3 0x1cbc2d280350b72) (w 0x68c29382511066 0x9ec1af8c3717fe 0xf6423a80a3058a 0x46c114806b0b2e)) (q (w 0x30da013c0270406 0x100473d42038302 0x11ec58542299626 0x94645287fb10fe) (w 0xefc33885ef0169 0x139c2cb8615056a 0x2c4431086bd0b36 0x1d5c4ed40b5856a))) (q (q (w 0x152c3cd835f810e 0x2d440a837f1b7e 0x337c49143d9804e 0xd1405f825d1336) (w 0x94e0df865f04a6 0x10864068e830a89 0x27416982530d4e 0xf646df881b0a96)) (q (w 0x9c05a8803102a 0x3b941af818687b3 0x4c45a8435f8a96 0xd9c1b583ab00d2) (w 0xdfc420897307e6 0x2fc47a89fc8263 0xfdc11082f115b6 0x165c23a811b0262)))) (q (q (q (w 0x2d41bf835f0152 0x2cfa098c3d9004e 0xfec1ae86170316 0x136c1c384b3096a) (w 0x38c44285bd0b7e 0x1a9c3758897115a 0xb4c08282530e42 0x7142a5809d0046)) (q (w 0x4160bf8501046e 0x4c40828dbf0789 0x41601380b507b2 0xd641a98ee50451) (w 0x4160a981050263 0x8841cc83df0b0d 0x123403c825d0a4e 0x232c39683450b7e))) (q (q (w 0x1a9c34f80110cbe 0x203c23a8545152e 0x1f9c71c880d0f32 0x62e40188191036) (w 0x272440b8e0f15d9 0x2474201860915b6 0xeac034808d1942 0x25cc1f98495076a)) (q (w 0xd761bf85971082 0x2fc47a807d1109 0x1e41788a7d15b6 0xd741fb83fd0442) (w 0x46c2cb85f708ea 0xfdc61e895686cf 0xdf41ae84b70806 0x46c2cb8475104a))))) (q (q (q (q (w 0x17dc0c583671066 0x414013859706fe 0x386c0ea85da86bb 0x232c1978345117a) (w 0x4542d5865f0c8a 0x2f4c353869f1762 0x3a0c21084b70b96 0x1e64407817f101a)) (q (w 0x1f9c71c83679032 0x41401388031036 0x22b421d880086fb 0x1dc31d8614876b) (w 0x189c40043c5856a 0xf6644b80e3110a 0xf6475e8add134d 0x18244e48aed043a))) (q (q (w 0xfbc03483ab123a 0x22b221dc11b07e6 0x170c48c43d987b2 0x121608d87ff043a) (w 0x12dc2a282270d39 0x89e08d899d0fe6 0xb74249c0d500f9 0xf641918485044e)) (q (w 0x46c21d837104a2 0x20c4315882484a3 0x94421dc7e91066 0xdf4082817f04a3) (w 0x1216013835d078a 0x269a113c2270ff5 0x89c06a807d0f92 0x89e08d83d90646)))) (q (q (q (w 0x209406a847b11e9 0xfdc11387e91062 0xdf408d83c5090a 0x414013835d02fe) (w 0x100c2f6818686bb 0xeac03484631942 0x25cc1ce83f306d6 0xf161bf81531082)) (q (w 0xa1403e87c91049 0xbc453e8adb017e 0x10041fe822100f2 0x165c05483c507ee) (w 0x165c1bf818b086a 0x62e082835d004e 0xa1621d8e030769 0x9441fb82271bc1))) (q (q (w 0x62c0bf837d050a 0x414013835d0152 0x215452f8232804f 0x207c4038cc10fda) (w 0x1e42013c105004e 0x16043d28b6505a6 0xb1461b866702fe 0x21dc19181bf027e)) (q (w 0x167a082c8751016 0x165c1bf886904b2 0x5b44a0413f9076 0xc8c3c882d311ee) (w 0x2dc0268c1482db 0xb2430686651246 0x2b3460d87ae809b 0x20ec0b68383009a))))))) (q (q (q (q (q (q (w 0x12c4681875b0b3e 0x1e4416988691aae 0x21d409f817f0f4a 0x1a9a026c80b0646) (w 0x10041c387150a6e 0x21d4434804d07ee 0xc8c09f817f0152 0x41420681531016)) (q (w 0xdfc1af404d90ee 0x33420a801c820b 0x183c2a9866f0cfa 0x377c1fc83fb0982) (w 0x1eb443487a5070e 0x4140bf887510d6 0x1a2c3538657116a 0x1c5416982530682))) (q (q (w 0x14040e2809d0a96 0x202c43b83231076 0x21c46df804d016a 0x9c411804d016a) (w 0x11d40d1858a809b 0x4fe2cb8c3717fe 0x3c8c3c881e310ad 0xb7440588770646)) (q (w 0x208c43a804d0fe2 0x93c2c3416d804e 0x21044b983f307be 0x36fc26f8c4507ee) (w 0x16fc43888690a4e 0x165c1bf84750bee 0x7c434418b9076 0x253c0c5817f10ae)))) (q (q (q (w 0x38ec32d865d1196 0x1fc416e816d10ee 0x202c4118875009a 0x9e01387ad10d6) (w 0x13623a85971d05 0x5fa0b6c06915ad 0x62e23a847b0b2e 0x5b20e2c42703b9)) (q (w 0x5b62cb803508ea 0x19b20eec5ff0151 0x40c18041e38bc2 0x195c45a864b02b2) (w 0x177431441038682 0x8ce2ef863e844f 0x93e6a985e91245 0x94602880370f25))) (q (q (w 0x1c7c45f81070d75 0x1d0a129c0a90776 0x1b7c1f78cd90186 0x93c129840104a2) (w 0xbec0bf80510776 0x206442888ad0646 0x93e0df844c8187 0xde471380f10ed1)) (q (w 0x1b7c1f7808f00d2 0x1fc12782530802 0xb4c5f18657116a 0xbec45683230186) (w 0x30e1dd88511032 0xfdc31a85270a29 0x9461dd808f00ae 0x12c4078814b1aad))))) (q (q (q (q (w 0x2b2128c5a504a2 0x15c08380250e92 0x3c41bd88f9011e 0x93c00a40ad8776) (w 0x2edc1e8807f02ae 0x1dac160810d0962 0x206c3e28897015a 0xbec0bf847b04a2)) (q (w 0xeec797805102a6 0x1442f487b2802b 0x134c12281f0815b 0x1d74160810d0962) (w 0x1694406832302a6 0x41c200809883e3 0x7c4078837b011e 0x203419180ad0152))) (q (q (w 0x3cbc0988015110a 0x1441dd81530186 0xfdc19e4015804e 0x194a04cc61f00d2) (w 0x1da41bd810719fe 0x9ec0bf80d50136 0x214440c87ff05f6 0x9c1dd8f2f002a)) (q (w 0x2d043058b7c815b 0xbec0bf80d5032a 0xeec403804d0fce 0xbec42d822e8187) (w 0x37020f8c0510776 0xdec13d82dd020e 0x8be191814b1002 0x11ec6ab8bb11001)))) (q (q (q (w 0x12c4117c22f048b 0x7c40bf845500ae 0x12b20f8c3bb1e5e 0x12c404780570132) (w 0xbec0bf822f08f6 0x54c06181f10452 0x9c1dd8f2f002a 0x3547914099815a)) (q (w 0xbec0bf80ad910a 0x203441f87f3134e 0x5600a80270132 0x4aa04cc0d50329) (w 0xad42e084fd0c76 0x9c1dd8051002a 0x20cc23d8250802b 0x207c17d8f2f02fe))) (q (q (w 0x209441880c38776 0x5b20f8c015004e 0x123c1d283f7020e 0xeec2cb837f12e6) (w 0x23d45938b0a82db 0x11ec06a8b41020e 0x1fa4038816d02fe 0x2094418815303e2)) (q (w 0x5b601383bb002a 0xad427e84550f3d 0x541dd805102da 0xcb40504015804e) (w 0x5b677280a88143 0x7c644587b90465 0x8a631080510405 0x165c05182dd027d)))))) (q (q (q (q (q (w 0x1884028879a827f 0x1443c9422f858a 0x94e16282338c42 0x188402882d31be9) (w 0x96616281530262 0xb14310805112d9 0x11ec1178259128a 0x54c098822902fe)) (q (w 0x40a12cc253058a 0x16940348a150a76 0x221451a82d30646 0x199c0df8df50a4e) (w 0x94c12c887f13fe 0x1440a98131045e 0x602081c2c50c42 0x21440288c371d2e))) (q (q (w 0x17745d984d6845f 0x195c08b897d08e2 0x94e13d8343041a 0x17341e7855d03c5) (w 0x78e37d86a709ba 0x85c13285190e3d 0x78c26d425984ba 0x24244c5869b08d2)) (q (w 0x9a417f860b116a 0x224c12c85e10bb2 0xc8c06a88a50f82 0x1ffc16a82d9115a) (w 0x834089825284b3 0x1ffc3e082d904b2 0x22b479188ad0646 0x36fc117817f01aa)))) (q (q (q (w 0x220c45287ff0ada 0x40c16285011032 0x2fd2106c027002a 0x165c1bf807903ce) (w 0x11a20f3ceb9100e 0x5fc06a83dd12c2 0x19144a7834503ce 0x1ba41fb83ad0cbe)) (q (w 0x16f446f88db0dd6 0x38e440d85a50f22 0x1e64406804d0fce 0x5408182c5101e) (w 0x389a0f3c20d004e 0x6342ee8ad9002e 0x195c0f781f3116a 0x5e0868343147a))) (q (q (w 0x1a46ef8467070d 0x35404c86410d3e 0x1443cb409984f6 0xb743fd8dbf0f52) (w 0x834013810300a2 0x264400422f802a 0x1fca04cc47b128a 0x5fc1178099015a)) (q (w 0xb1410681e7027e 0x2b601380150206 0x40e03c83f71d71 0x1446df87a90f3d) (w 0x2b400a882d004e 0x8a47248ada815b 0x61a0f3c0510526 0x36fc106c0510a96))))) (q (q (q (q (w 0x8cc00a88a5004e 0x40c3a1422f804e 0x2144086814111ea 0x35da081c59708ea) (w 0x136c24786a70cbe 0x11d442884b101e2 0xfdc6888dbe8467 0x24c3c9810711ea)) (q (w 0x1da445683230466 0x11d456d80bf0206 0x229440c85970526 0x1ffc0138051002a) (w 0x19b420a8b088207 0x6342f0806d0cfe 0x131c261826902fa 0xb640f781f3002e))) (q (q (w 0x15b413c827507a2 0x26c56c84e9069a 0x5e06a810d0642 0x1a431982591285) (w 0xffc29183f30346 0x1ffc06a83790a5e 0xd3204dc8ad0646 0x95425581eb020e)) (q (w 0x148c1108583065a 0x2340e08383140a 0x36fc04d80f10f26 0x1da445683230ada) (w 0x40c0bf80d5002e 0x21443e08893092e 0x1ffc00a88a51032 0x220c117802700a2)))) (q (q (q (w 0x152c3cd4017815a 0x26e02888151b7e 0x56422e837103bd 0x1a9c34d89091322) (w 0x83415281608207 0x5f6028854b013a 0x37241c38e410e35 0x36fc054847b0206)) (q (w 0x98c20880908207 0x1cfc01b871b0836 0x1b140078103018e 0x222c3dc88a70646) (w 0x26c0be80a91b7e 0x5fc028801508f6 0x9c0a9813103ce 0x3c0be89fe801f))) (q (q (w 0x5401381530262 0x892007c017015a 0xe244bb86a70a76 0xa3201bc3231bbe) (w 0x50c2d1844f0552 0xfdc293832d0a2a 0xf6c5028523009e 0x2341c181c114d6)) (q (w 0x36fc01b84b10f2e 0x267440080a302fe 0xedc3f387f50ff6 0xfdc0f4403780a2) (w 0x11d408388f5030e 0x3b2048c0bf0b2e 0x2a5462280791516 0xa4c56d80910742))))))))) (q (q (q (q (q (q (q (q (w 0x1440a984450b2e 0x11ec2508dde8123 0x3dc59d409b81aa 0x1e6c255808d020e) (w 0x206c1d68c610806 0x35423d82dd00a2 0x2344b640ed8962 0x2cec78d80f70646)) (q (w 0x2812081c0d500a2 0xcb44b6808d0442 0x41c15084ab17c6 0xb7402880ed0206) (w 0x3b625880d508f6 0x26c07684390151 0xdc16e809102fe 0x5c007859b002a))) (q (q (w 0x11ca01bc027015a 0x2b6c2de80bf0b46 0x26e2cb829308ea 0xdd40e8847f0b7d) (w 0x1a043118429035e 0x44c30e85dd0ce6 0x2cec1ee8019022e 0x26c0bf80d50b42)) (q (w 0x22d44be89911196 0xc8c71d86570cb6 0x1fcc4d3856d110a 0xdc43f880d0f62) (w 0x3c00a84970a02 0x3e01380ad002e 0x54416856d0045 0x166c0484017801e)))) (q (q (q (w 0x9c0568825002e 0x1a45024019801e 0xcb4584879f0442 0x3c201bc0510806) (w 0x1d4c1b883f307fe 0x56456c845d00d2 0x1a9c34d89091322 0x24623d84b11bbe)) (q (w 0x2cec07b808d0f3d 0xdc04884ab020e 0x640bf847b01aa 0x200c056859b1b7e) (w 0x209400a882d1062 0x14400780170fd2 0x1d24054400f804e 0x179412e839a802f))) (q (q (w 0x95a00cc91d0436 0x192c4948307034e 0x42401c402792fa 0x2460cc8038806f) (w 0x6608d82dd0031 0x2b64be864b0651 0x96a076c10709a1 0x2cec0bf40f78eae)) (q (w 0x4c611885c88207 0x2f9412e88ef06c1 0x268c68782348287 0x195c32c864b12be) (w 0xf1c21641998646 0x13744ba80450722 0x253c3788aed0a8a 0x194c328864b0d26))))) (q (q (q (q (w 0x46c72a81990286 0xc8c0078875188e 0x4aa022c819115a 0x1445f2825d11de) (w 0xc145bd85cc8287 0x195c32c864b1346 0x216c0838102835f 0x17342588057095a)) (q (w 0x194432585e50de2 0x2f940a187ff0472 0x15640f581af17c6 0x1141dd854f0aae) (w 0x22b42b783230152 0xebc449889f1032 0x1492022c535001e 0x15e3cc817f1d06))) (q (q (w 0x142415e80bf1d41 0x232c24c85bb0806 0x1a6c34f864512be 0x18f426e83cb0d4e) (w 0x121c24185c70cd6 0x9a2081c4b711b6 0x16ec295862507f2 0x1bdc4a788cb09ba)) (q (w 0x120c2b781030df2 0x1372081c4b711b6 0x19744d1894f0cd6 0x121c08183450cb2) (w 0x236c195832f0906 0x2443f38e3917d6 0x1e6440784b700ae 0x204c2b780a90b4a)))) (q (q (q (w 0x1acc2be88ee8207 0x216c3cd41d18072 0x3a0422d41e780a2 0x3a0c06a8569075a) (w 0x79c71c87e702fe 0x202c1dd854f03a2 0x16942b780a90206 0x3c1d7881b1026)) (q (w 0x2d720f3c0450a6a 0x2dc25883fd0636 0x122c3a2876b147a 0x18bc0f581a115c6) (w 0x97413784090f9a 0x38c6cd807b049a 0x3844477808d02fe 0xe404887df0006))) (q (q (w 0x2de722887702a6 0x178c00c823d1251 0x155c0f586db0c9e 0x73c12b401984f6) (w 0x179c48e89290db6 0xc7413d89090c8a 0x620e7c38f063e 0x73c34a8aed0756)) (q (w 0x195a00cc0a90a6a 0xb7410d8345004e 0x2042518e8e804f 0x6340e682670e42) (w 0x18942df84870bd6 0x6437584b50966 0xc7c013825d039e 0x9ec16e838f063a)))))) (q (q (q (q (q (w 0x2a405b806b1002 0x391444b87c50ade 0x3c1d788771142 0x660f380450a6a) (w 0x167c2b780df002d 0x6740bf85f310de 0x5e19185350072 0x8644b882e902f5)) (q (w 0x6645f587f50086 0x39544ac868709a6 0xc8c2d2811b096e 0x195c2848890804f) (w 0x1fc416e8e3b028e 0x1ae19185a510de 0x5c0358e03004d 0x11429a800f0032))) (q (q (w 0x216c095401783ce 0x14416e809902fe 0xe24549817e8033 0x12b451c84b106f6) (w 0x1bec2f38305020e 0x200403083230b92 0x15640e881eb0032 0x14c1dd854f0aae)) (q (w 0x1140f38017174e 0x1fba00bc00f075e 0x7ac019890904ba 0x169453d84d30df6) (w 0x4c200cc0a90646 0x246c11a864b0de2 0xc8c3d8844b04e6 0x1ce417482e505a6)))) (q (q (q (w 0x155a013c88305d6 0x195c0f5895f07ce 0x1eca022cbe50216 0x114035c25d11de) (w 0xebc013817f1cd2 0x1fcc00c84bd0b4a 0x21a42b980a90d0e 0x2214007887d0ade)) (q (w 0x14d400b880d1106 0x3bec294863c804f 0x268c46585c90b76 0x195c32c865b0c96) (w 0x12f425d802717c6 0x14d443485730032 0x221419188830b4a 0x5c43e856f101a))) (q (q (w 0x50c4d34019801e 0x15640f581af17c6 0x641dd854f0aae 0x22142b783230152) (w 0xebc00b880d10fa 0x3c7318017801e 0x3c00b8df68033 0x358421880a8804f)) (q (w 0x34424881f0808b 0x196408b8113072e 0x51c4a28f2317d6 0x9ec16e8e3b0d0e) (w 0x9c2d2804512c6 0x5c6b580190646 0x3c00b8eff001e 0x189200cc833002f))))) (q (q (q (q (w 0x3cf40bf40278982 0x2fa454987e906e2 0x1a47b9837b1dba 0x13441dd87530806) (w 0x41c1d3810d1e02 0x3c6eb8803103e 0x10c5b94081802e 0xc1c56e85c701a2)) (q (w 0x1a4c378815502ae 0x1b5c50589090bce 0x5ea021c4b70db2 0x16ec025c04b05be) (w 0x2724465830715ba 0x266304860b0c9a 0xe0418381eb1295 0x11d437d846b0bce))) (q (q (w 0x2de25b8b150b8e 0x3104183804b15b9 0x1a6c32285e712be 0x289419383250d4e) (w 0x18f2025c4b704f6 0x137426d83cf0722 0x2fc03480b70096 0x140c04c815502ae)) (q (w 0x101c021858f0a1e 0xc941938403081e 0x1fa413d8a25087e 0x12dc2f9817f0122) (w 0x169440188270f3a 0x20ac2b780a90ad6 0x192c37885c68087 0x9ec50483070962)))) (q (q (q (w 0x7ac2ac81d10fd2 0x208c1dd85570a9e 0x200c1d780810086 0x375c41880190b4a) (w 0x5c415856f0152 0x5e00b8825001e 0xb3a00cc1a71251 0x50400840438fbe)) (q (w 0x1e64407872d1c62 0xa1c08f404b9032 0x3ac0de8ca5059e 0x10c3ef811e8103) (w 0x10c14382d08087 0x136405440438fbe 0x2662a580a88123 0x23a05bc0431109))) (q (q (w 0x377c1c384b107ee 0x18240ed888281d7 0x6aa086c3231182 0xc145f18be5014e) (w 0x22d43268657046a 0x29e08d83230c12 0x1a408483611105 0x224c08680a702ae)) (q (w 0xacc40c88750236 0x47e47780a8814f 0x4c66f382970575 0x195405580190bb1) (w 0x46408a813101a2 0x13dc27a85c88033 0x161468880428157 0x10e01c88ef011a))))))) (q (q (q (q (q (q (w 0xefc3cd4141901a 0x11d41fb83f10c62 0x5642a284dd00d2 0x50e25b85e5129e) (w 0xd044b8832f0031 0x35aa00cc65d0c86 0x100c60541438286 0x2fc32a846d0c1e)) (q (w 0x137423a84870906 0x203425b85450286 0x5043f38799101e 0x2064409856f0152) (w 0x253c210894f0d26 0x203c40581190032 0x2a40a087e70f32 0x6640c88130ade))) (q (q (w 0x144268808d0f35 0x35ac40381070032 0x66409856f0152 0xcbc05785e30261) (w 0x3c6c57e8aff0c16 0x2dfc2a240af82aa 0x22d44e4869b0936 0x56a098c4b70c12)) (q (w 0x1a40e583f106ee 0x1d7c110813102ae 0x12c25b80af017e 0x20643cc880f100e) (w 0x643f38367101a 0x15bc05481411c72 0x206c40c8d6b1026 0xd22025c00f002e)))) (q (q (q (w 0x201c057c53d026e 0x2384075414380a2 0x54c0a1817f1676 0x64025880b101a) (w 0x206c0a087e71c72 0x204c6b5856f0152 0x6600b800f1032 0x1142025c0431109)) (q (w 0x1a405f81cb0ebe 0x21540a98e2b02aa 0x142421941419c8a 0x178c46589891bce) (w 0x2fc26c896c8287 0x1f1444b860b0286 0x2a47318b9b05ba 0xc7c18e88a10ade))) (q (q (w 0xecc1fe83f08287 0x54c715814100d2 0x22d40a18a168283 0x200416e8e450282) (w 0x22842b780a90096 0xf640bf41419cc6 0x391444286630282 0x12c40082dd10ee)) (q (w 0x22b4450856f0152 0x12e00780170032 0x2ba0a0c1070541 0x50e028885502a6) (w 0x1fc01c808d016d 0x2fe43098b3a80ff 0x191403f880105ba 0x3ac353865f1212))))) (q (q (q (q (w 0x2a40a1817f110a 0x12c4508e630ade 0x6400b800f115a 0x1fe488804e8097) (w 0x13741bb875f07ee 0x1a7403481cb1aee 0x1c743ff80bf0cb2 0x3c053810d03b6)) (q (w 0x5c00c804b0646 0x602053c87510a2 0x97405f82cf11de 0x2f8c5f288c305a6) (w 0x54c0ed86590c12 0x2de43a88510646 0x8641e384130b99 0x268c16c82d50066))) (q (q (w 0x1f41a78957158a 0x1ffc48c80d50c12 0x29c0bf8e69016e 0x8742b7811b0152) (w 0x1f0444f88751106 0x12c1918017001e 0xda019c5350032 0x246a01bc039011a)) (q (w 0x2043d9406b80d6 0x1ac1698ebd00d2 0xc8c5cd803710d2 0x134c10c82688103) (w 0x151426e85b7012a 0x76c32c869d17ca 0x1fd43ca84b70e3a 0xb741728d810fe2)))) (q (q (q (w 0x1372046c32305d2 0x121c241863f0aa6 0x1b4284861d029e 0x25f445a8159057a) (w 0x2ac32e894f0cae 0xc8c5f186591346 0x1e4541804e80db 0xaf40368074812b)) (q (w 0x195c4be88b502b2 0x1b6089811717c6 0x1b405f84d90c29 0x21bc2cd80a91736) (w 0x19640ed87f10f5a 0x54c289808d17c6 0x13ac228406d8646 0x1a40f5875f0396))) (q (q (w 0x55c18280bf1aea 0x192c0ed806d1e36 0x2f8c32b8659116a 0x54c2898323011a) (w 0x88403f406d8b36 0x72c03ac75f06ee 0x1f7403480bf0e72 0x1fcc4d38ebd00fa)) (q (w 0x20403688690ae6 0x2a419180330b36 0x3c00c804b0a26 0x1962036c01702a6) (w 0x1144b18e3b03b6 0x1b46fb8e6d1dfe 0x12c1918017001e 0xb4c035406d8032)))))) (q (q (q (q (q (w 0x7ac18783d680d7 0x192c39c83050042 0x195c03480bf018e 0x1ac5f18ebd00fa) (w 0x166c02188690ae6 0xf2c118406b8646 0x12dc520838915c2 0xb7417287f10f2a)) (q (w 0x1f623d832305d2 0x21ac3f88857003d 0x11ec03e83b90f5a 0x1fcc4d38492803f) (w 0x39a4035801f10d2 0x2a400b85350066 0x3c00c804b0a26 0x7e036817f02a6))) (q (q (w 0x12dc0228bb112c5 0x7c6fb8e6d1dfe 0xc8c007806d02fe 0x2ba00fc0190096) (w 0x7f4268403380a2 0x61a035c05110a2 0x7ac28685571a9a 0x41c0aa834d0bca)) (q (w 0xa1c0d881ba80db 0x165203ec2cb059e 0x31c3a1807d0042 0xcc0bf806d017e) (w 0x3344028885102a6 0x4da03fc06b0776 0x14442881530a7a 0x17342f084688103)))) (q (q (q (w 0x15545f285590432 0x268c4c586570d36 0x22d416c82d503d6 0x3c6c1a686090c16) (w 0x2040bf80d51676 0x1ac083807f0ffe 0x220c2b783bb0152 0x224c3e0889f1bee)) (q (w 0x50478d406b8646 0x940368f0080ff 0x2061dd8051017e 0x564046c06909a1) (w 0x1b61dd805100da 0x8417a83690b11 0x22d403680c70e72 0x1f41698be30cae))) (q (q (w 0x10c019817f0102 0x334419181530b36 0x166c30a40218776 0x2d02019c05110b6) (w 0xc12036c155020e 0x18dc10c8001022e 0x33406982810f86 0x179c5f28d9f00da)) (q (w 0x3ac353865f1212 0x269c3fa8795133a 0xc8c17482dd05ca 0x232000c3bb0a6a) (w 0x1fcc59d8a55020e 0x22d44a780eb107e 0x45f186570cba 0x8dc010803302fe))))) (q (q (q (q (w 0x64025801f00d6 0x58a000c00f002e 0x10041ff87190b52 0x8435981868043) (w 0x15bc02883bb00a6 0x7c19180010152 0x600780190096 0x5fc23d85f900fd)) (q (w 0x258c2228e3b05ba 0x43638eff008a 0xc8c007815300d6 0x5c00f80190096) (w 0x2b1200cc8330003 0x7e25b87c916d2 0x3140e580750e5d 0x207c3b3801f017e))) (q (q (w 0x7c2ba817e803f 0x15bc05480430fd2 0x208c4158803096e 0x3c4188019104a) (w 0x46eb80170002 0xb5c3cf4019801e 0x8843a0881f00a2 0x1d0440f81530dbe)) (q (w 0x375c00c8001002e 0x80a000c00f0002 0x2384036400f830e 0x2c2474084da802f) (w 0x3ac23d80168033 0x38400740178776 0x21dc2d28874803f 0x2e9c02740218b1e)))) (q (q (q (w 0x252a022c2b50142 0x252025c3f5126a 0x13c1bb8079035a 0x1ae0d1809e80a7) (w 0x1b606b8a2b1c41 0x206a03ac09f0e6d 0x192203ec80b0842 0x1fe75c83b107c2)) (q (w 0x5dc040c47b0a49 0x340a046c7930f5e 0x3884010409588f6 0x2e2c525402184f6) (w 0xf0425384ad0806 0x165c45d40a18d32 0x2a4405440a788ea 0x2862d780a0815f))) (q (q (w 0x310205bc3f7156d 0x22b417085bf0a12 0x1a9c32287451142 0x21da066c69f1196) (w 0x3362070c745105e 0xa0c2dd410d814e 0x44e13d85a51882 0x2a208bc2090151)) (q (w 0x704054411b837a 0x5060d980a8826f 0x842044c0890151 0x8140544143846e) (w 0x54e0df80a8828f 0x2a2043c0870151 0x1b94054415b8d92 0x5ee11b8bd882ef)))))))) (q (q (q (q (q (q (w 0x2a20ccc94b0151 0x3fc05441a79862 0x6ae60e80a881ff 0x30ca0d6cc2d0151) (w 0x8dc61c41af846e 0x6ce61780a88363 0x2a20decc710151 0xc405441bf996e)) (q (w 0x70666f80a88063 0x2a20e5cd0d0151 0x275405441cd8e66 0x74664580a8839f) (w 0x2a20edc23709f9 0x8dc30f41e7861e 0x7c65cd80a883df 0x2a20f9cc010151))) (q (q (w 0xf0c054407780ee 0x80e11b871083fb 0x2a2102c2371d25 0x68405442098fa6) (w 0x8361f480a88343 0x2a2108cdd90151 0x3c1c05442199e3e 0x8be31c80a8844b)) (q (w 0x2a2118cac10151 0x11640544233954a 0x8f623080a8846b 0x2a2126c2370739) (w 0x365405442539a16 0x95e26680a884ab 0x2a212cced70151 0x133c054425b9d3e)))) (q (q (q (w 0x9a64fb80a884cf 0x2a2137c23709f1 0x8dc0ff42758da2 0x9e67ac80a883ff) (w 0x2a2125c24b0151 0x1f4405442819eee 0xa1631d80a88507 0x2a2143cdad0151)) (q (w 0x87c054429789da 0x4f609e80a8843f 0x2a204ec09d0151 0x3aac05442a18fbe) (w 0xaa626a80a8854b 0x2a20c2c1850151 0x9ac05440838106 0x7ee0fd80a884d7))) (q (q (w 0x2a215dcf7f0151 0x404054405d80ba 0xb0641480a88203 0x2a2164ca330151) (w 0x57405442cb8a8e 0xb3e53380a882bb 0x2a2168c2370a39 0x17a405442d78a7e)) (q (w 0xb8611b843485bf 0x2a2087c10f0151 0x72405441b5836a 0x4d611b81348393) (w 0x852172c5170151 0x1ec0544215846e 0xba624f80a880f7 0x38520b9c23702e5))))) (q (q (q (q (w 0x3dc05442f1846e 0x93e12780a881ef 0x2a20efc23703bd 0x115405442378f52) (w 0x12e02580a885eb 0x2a2082c1050151 0xdc054417d82fa 0x10e02180a8806f)) (q (w 0x2a2056c0ad0151 0x21468a40338066 0x138471082b4810b 0x18c547809e8153) (w 0xc164a780ea85ff 0xb0a08ec11d0319 0x155c2a781eb0ab2 0x3d1c5f5418d8776))) (q (q (w 0x634161c78f0646 0xc8c13d83af144e 0x38943bb87750f1e 0x5fa183c0010566) (w 0x15bc4a7803301d6 0x38943c68be30cba 0x1e0400087770eea 0x1852019c0010f0e)) (q (w 0x1734318855904ea 0xfdc23a877d1346 0xee428982710cb2 0x38943bd8be30b3a) (w 0x1ddc3c083230efe 0x1dd43c780331e8e 0xce15983070002 0x28ea017c02f050d)))) (q (q (q (w 0x41c2b8427182ce 0x35640568275817e 0x14e3af8052860f 0x404187c0ff0591) (w 0x25c0a5803e8653 0x5ac0b3870d0ea6 0x16fc284809f0e5e 0x15bc12b88231006)) (q (w 0x52c232870c867b 0x59c0b58753012e 0x268c465833d14fa 0x1a7c30286450bce) (w 0x11ec6ef86a70d3a 0x208c25b832902fe 0x14d4159856f04ae 0x20cc412882b0066))) (q (q (w 0x59c53e40979006 0x16fc1fc8624867b 0x38d439085a709be 0x1b840b381691b9e) (w 0x52c18f831d0d36 0x15c4083838f015a 0x1a8c16e82b3055a 0x2b640d827b0f8a)) (q (w 0x278c1b28275071d 0x377a13ac2dd0ed6 0x334064844708ce 0x38c13a81670e8a) (w 0x1a8c16e80ad02fe 0x2802056c8a11036 0x1bd45d8865d060a 0x33616e876b13c6)))))) (q (q (w 0x1a8c0d9812709a1 0x21dc28880fa860b 0x3340b38745060a 0x2b4187817f01c6) (w 0x25c16e881b1142 0x2b615980330202 0x29344318a85005d 0x40c40584d10dbe)) (q (w 0x1a8c0d98535075e 0x2c428380fa805f 0x59c182872d1016 0x5fc4048a970ea2) (w 0xb74409802f061e 0xacc0198101012e 0x2f815a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(2,98967590600839),(4,98967590600843),(6,79174099320848),(7,1040449724442820742),(8,164713282907300581937537245383196120678425),(9,20771215915287549316696197796276199441),(10,129208119935007),(11,71032472121252635862097942),(12,7139990078496119806574480054206478),(14,103375185313602399407587400),(15,8523364142636594290826),(16,111833681612737175081148471),(17,127005874454574),(18,1728663),(19,20771641865699894035115444214281109538),(20,117660026224704),(21,1058472920454586482),(23,581901338561490354685205733422),(24,7305734899341093560366),(25,1058472368752803895),(26,127008022667406),(27,8486470648439713308718),(28,1035928528602734689),(31,69288159443515199456957111334787563537),(32,129207382007942),(33,8486326499166307229742),(34,581901642010786204912797007986),(36,1277980),(37,8486412101098090381358),(38,127006075985978),(39,116561924391106),(40,1794187),(41,7933018792681987555442),(43,4340896206659468125182211444662330),(46,8523364123389167329326),(47,12215115830),(48,819723859510845494),(49,12618117929805699014681),(50,117660295028871),(53,11437733493363985276953),(54,4125794409231288888138392282597397246993645578),(56,8670789456647290773568),(58,767588716422459951173956198438),(59,129207784005678),(60,977399330331181209),(61,91269196996654),(62,1585386929964662842),(63,1040451924875911282),(64,309521584070616983103435628578),(65,1040455773166231598),(66,1058472370631860363),(67,9597706286),(68,87420772081710),(70,539783570013492929499159601239),(71,129207382008016),(72,118207567421486),(73,990912328974418034),(74,37783396492990288721567773),(75,8671005644820486553655),(76,1053944579668107310),(77,7626953603620931740164171552456759),(78,1040432681274196014),(79,11437526309087280939033),(80,4125957765538992014025039784228984939442749470),(81,14564114486),(83,118207701368921),(84,916146661986501892092209881143),(85,208915598712892),(86,581901338561503878680844623918),(87,114362766581806),(88,37783396443450693088903193),(89,4612172457769041354800),(90,1058472920656306290),(91,173187107922012),(92,64683139704580399499280409),(93,1585393527033741392),(94,66498779238556251163148428),(96,121510599205058),(97,4766938251351844032236234696564800),(102,4766752531631564545289711679660087),(112,846816878936737813310948958263),(113,14362312793),(117,12987566294208600612951),(118,1058466321975590939),(120,995415927595483293),(121,116561252900999),(122,968390481406345355),(123,8634058120077629308974),(124,7159938205905548295122350609023005),(125,20106885871129542798877226544669319193),(127,118208171401262),(128,8671005642624014049326),(130,70730683825120789283659822),(132,118209782071431),(133,4611978784841981575194),(134,10201383001),(135,71032730817071915744944174),(136,981870488727281691),(137,62481221061005004897964556338986418231),(139,129204093018158),(141,100616522227758),(142,2028466283285891480484579008274438),(143,100617126207534),(144,1035913683047817277),(145,1040448075846967490),(149,11476746374),(152,86748360332910008484978714),(154,1058464123690893359),(155,127004801294382),(157,55917431388194360284160059),(158,102815746687022),(159,571996610391573586907226447931),(160,92919940833326),(161,1053936882281431087),(162,58938712766420623657525262),(163,102815813951534),(164,14698111115),(165,12483526717),(166,12550856818),(167,4464580488581832212536),(168,118207567478919),(169,127005875298350),(173,7896143322233625993262),(174,716158662482157614),(175,1058448726903808046),(176,873797293018497138),(177,986403230916870298),(178,1058472919313989746),(182,1040455772025577518),(183,3210102802481504575514),(185,8671010166566418268207),(187,1058437182568620078),(189,8560329705972183662639),(190,579425761932188418366986141742),(191,1753174),(192,106663836205190),(193,106664104640646),(194,1040449722094108718),(195,15234842758),(197,127001713975385),(198,581900130853173873764865630258),(199,106663970422918),(200,106664238858374),(201,106664775729286),(202,1042382087327481035551121268758),(204,8486322022506594091054),(206,981902928548782195),(207,986399382088925326),(208,810742502202130478),(210,276895188119542529707702894009510433681369394770706466),(211,968388281308897326),(213,8634058120077159514158),(214,873776402297569326),(215,8523413684433464639535),(216,8523413693779313475631),(217,13087531054),(218,127004935569454),(219,8597025012095827361942),(220,6369444173129812637842476311650351),(221,98968060395688),(222,7158183480145401430062),(223,810745250309324830),(224,96768164454446),(225,4746383463504526401794694638403639),(226,1058472919649804373),(227,1017933926738837618),(228,71032878246906565814698030),(229,9596944414),(230,10403012654),(231,114362498146350),(232,8375664084310824402990),(233,1414163272303001611),(235,36573585072016539659739153),(237,1058470171944370223),(238,1040432129304018990),(239,1053951167610216463),(241,4817131121846527992575238000453777203944292386),(242,37783211944467164335374365),(243,100616723832878),(244,13959880839),(247,71032472414011353874718767),(248,15771721774),(249,100616656478254),(250,124258908258418),(251,10994736881380184383498),(252,102815948431406),(253,96768634216494),(254,6936818037214422122542),(255,4685796232327918672635961847726127),(256,1017928977057489010),(257,8633918497493259206703),(258,70729318626414208002080815),(259,1058448727105191982),(260,8597218666330316947502),(262,842272097036230702),(263,1040451924003102874),(264,92918263111726),(265,1053944578930204810),(266,94017506295855),(268,127005002899502),(269,2398328957551734112270),(270,14630715485),(271,9597550638),(272,14228791490),(273,8634058103033588433031),(274,127005002620974),(275,1346594981489491974),(276,8523413695980551815351),(277,1058448728715903022),(278,87421510402183),(279,127005405274158),(280,986391134677852206),(281,85221883076654),(282,70729023460508926341382190),(283,8634116660273836253230),(284,52174531574135881825906638357912756270),(286,6899906540716881657902),(290,450646748549109799296241770556),(293,480376050129892520996306501678),(294,936857584748552239),(295,8523233532199884972078),(296,2620652018126056513180446455410931532984754264),(297,1058446528417554478),(298,96768365748270),(299,120407194075182),(300,71032915171921012888485934),(301,873796745410428974),(307,98968060436526),(308,71031734548761351438811182),(309,1035930730847641646),(310,842273747646120104),(311,8523413693779313754159),(312,716158656777232439),(314,3225289401754037674122418844000302),(316,70730646931614498848759854),(318,114859537981668596111482906),(319,2332739578539458082276755523690530),(320,71031550081317865295757358),(321,1035930730847363118),(322,127008760717358),(323,96768164421678),(324,102816485367922),(325,111833681639768119432634418),(326,102266796671155),(327,100067639189619),(328,711652310518538270),(329,120410953375858),(330,8782565635006407006921443971874822),(331,71031845152668999217995822),(332,8670947113973417213976),(334,15771771019),(335,134704470073458),(336,824250549150687278),(337,96721223748137526451699758),(338,873801143523786798),(339,134155586650226),(340,2880342351894699334834249099755546),(341,134154512908402),(342,968361341193633916),(343,1099002567986659442),(346,129208120270962),(349,129205904957486),(352,1040424983082360878),(353,65892286862577877102559262),(354,15705333875),(356,87420436529198),(357,118210050646062),(358,3394610782210705539086),(359,8633913987296629211182),(360,86869069389854),(363,8523364132741392154670),(367,15503253550),(368,8671010164367126577199),(369,1441187618846318617),(370,53173886588880328869149864648606335006),(371,215421213946507966182945185807),(372,581888338956221946707763904543),(374,71031291804385585078034547),(375,2028399433919380983149711151349784),(376,127006680727599),(378,127007150104622),(379,118208171524231),(381,1058472920723677378),(382,8633913962000344662043),(383,846844687145160997130964754457),(386,1058466319626903598),(387,4605525860052842460426990441696887740956033070),(391,118208171425838),(404,8671005660767499575342),(406,120410819158130),(414,100066229723193),(415,128658297241686),(420,1058466323384975474),(421,118208171556999),(424,3772978842397303845547785587269680),(427,986406526230118514),(429,6161505284834560516118),(432,126456119214177),(433,1035948325181456589),(436,98967590625448),(438,1058472918106128498),(439,8670811987840976789619),(441,1058472920454709362),(451,1585333595798167632),(455,36574249087246450819522586),(460,116561790156994),(463,1058466323519602882),(465,56220658944749553590943799),(468,981902929555538035),(470,103670001262959567227592760),(471,15436898419),(476,37782510941183410327478328),(478,93700311349833677452795926),(484,1040432681274720302),(490,127008022577175),(492,4340886302836664024722484458938394),(494,11437373169657520111647),(497,542282723869648829649492566154),(498,127558181560496),(501,1666451723256750181),(514,4464548965583463874585),(517,126456051449903),(521,32947139636544433371283490),(524,1058473471284658290),(526,124259109585010),(527,8080516178031825715357),(529,981902926334189683),(530,8523233532200489115763),(533,2028471242300489109506482273075206),(535,128655074705455),(542,1441280536102748266),(544,19647110851797799667941390),(545,8670956112926066827421),(546,8338914727845095194738),(548,8633913987295756763182),(563,23596129642475155042909435547246583830),(581,62869381905153601038860314),(593,14429593735),(594,436943330768375441550184389349291197915186),(596,1950089428668399638),(599,1053908841110855786),(607,940939013525403961419945697309),(616,1058466321975689358),(625,194620672491619),(626,767611684168065468537604784168),(629,15772262570),(631,1040432131183132718),(633,31738066224962816346259490),(637,36573843362474465589395478),(639,981870486714253360),(645,1042411403778606690308607893526),(658,2535600816706494325583344736854050),(662,1837526379173314600),(665,11806974655895244832814),(670,8670956121172403789938),(672,123617129618052973334986786),(674,1585335794821455960),(676,13023964332520536506428),(688,56826809262115181792102282274938617926),(690,1585386925266173968),(691,1058470170803527726),(696,87421510402094),(699,7158183480144126066734),(701,11806208971389616201745),(710,37783396492990288990240824),(712,1042411407431183614644270325782),(715,15503917271),(716,299616551602849656650003308575),(717,1597554),(718,37782510941179012280967224),(719,539787800921775141481546784828),(726,1017933376915914866),(728,794811307032386466852062593050),(729,86446866914381592246206495),(730,1053968767111405629),(743,15435563055),(744,1751918947952836614),(745,8634116677866290757767),(746,968374537346556018),(748,14315123789751604543522),(750,1823976541990764550),(752,15089887040847405711394),(755,3547451),(757,1824012830304206920),(760,1925315),(761,309521584070616983103435628603),(766,3514649),(768,34712057819312087065533747433459632737751801389090),(769,36573216069575573567225887),(771,8523418198480667705503),(778,106661890015346),(779,1769969634775760968),(780,36272091640008665385730100),(781,14942272545964605792262),(786,299613227610234533879222730786),(790,3383599),(793,3209985700643714883598),(794,127558852468871),(798,4021867635813772754988),(802,3547447),(803,529893347551166240492519604253),(804,990912328974811250),(805,3383611),(810,14351814606019314769930),(815,3547457),(816,3187043),(820,215511393419310),(822,15052993577442018517068),(823,3187015),(824,8338910223695510675570),(826,32040223946946570214768650),(827,14315123814493300858897),(828,107214867447922),(829,842273747041992818),(833,1860035030454681622),(834,1040451375119646835),(844,86870680715294),(848,1058456974516109446),(849,10671480878),(850,126453099315302),(852,16376160370),(853,1058473471284396146),(856,842273197286178931),(857,129207314808967),(861,986405979695562867),(862,15772434637),(866,128652122570858),(867,15705358563),(871,87421510426759),(873,3416435),(879,129207314808974),(881,102266796662953),(883,11585118278274758623261),(886,129758144364683),(905,11437733493362508881970),(916,126456319918127),(940,284755831075917288663650066470),(943,968391028141899890),(952,765698808541700142),(969,9262121080),(977,119854821253149),(978,119852807954519),(979,27808651550416138681237526),(985,9262121056),(987,36574249231378683204780061),(989,968361340321185846),(990,12765849526525684760635),(995,98967590600828),(1003,128658296782878),(1008,11879686190),(1022,981870487116668955),(1040,13873000950870357991480),(1062,8523359635189078581294),(1114,3383583),(1116,824242854582894622),(1117,126454038577241),(1125,3449209),(1128,8596979942010934272056),(1132,34760196396652087829258262),(1133,4464634536726975152184),(1134,15704457263),(1135,4464634536726706651192),(1141,2892091),(1145,4464634531777360625712),(1156,3547423),(1168,106393515870361244291309648),(1169,106664641511558),(1171,968374535870169230),(1172,11437526296992653131814),(1175,11806479192865622130736),(1182,123617277192009961460531234),(1186,37783396492985339442847800),(1187,4612172460518827057181),(1188,117657006293078),(1191,3514721),(1197,102816485294234),(1199,3383643),(1201,128658296979510),(1204,386275075653531635507761176635),(1205,29319845686888028321480733),(1206,9262121084),(1207,6862904954082770862138),(1208,1441220608355999797),(1210,14020088509750865256508),(1212,87420771762222),(1214,3383607),(1215,4464634531777360658488),(1216,2629943),(1217,2398324453952576495638),(1219,2810167),(1224,3383639),(1230,117659958714422),(1232,842260551895662620),(1233,3416445),(1234,6442917943),(1235,12214599737),(1238,34760011924705551143452694),(1249,963870386419859479),(1252,3416411),(1255,12765664863547799822362),(1257,1035945575462789254),(1263,8486484121853924925523),(1266,8486340029205837258813),(1270,15503745190),(1271,2398328957551734079502),(1272,117269494144196338226946082),(1276,127008022642771),(1277,130305416896654),(1278,15704260655),(1280,14631010397),(1282,127007552815239),(1285,3383667),(1287,4612208495362153349176),(1299,86869271273502),(1300,128649974456375),(1303,13651153631026661179442),(1304,4464580488031405129753),(1307,121510263619773),(1309,83567246254135),(1312,37782510941183410327478320),(1317,129207784136843),(1318,129207314727054),(1319,1400667867993014320),(1321,11806461178466844139537),(1322,1288077325875011598),(1325,981872140209569820),(1326,819742001720664094),(1332,11585073225236054728730),(1333,13490045063),(1339,1040455769877454919),(1341,14020088512500852293692),(1342,12215058489),(1344,91819892490375),(1346,1058470171273388209),(1348,127008023068814),(1355,4612122915974116999197),(1358,157239759593498),(1363,1562782060006227994),(1373,3579078226246335963158),(1374,4612122915974116933661),(1377,1044962122311065646),(1383,1053962172860842122),(1389,127008023134358),(1390,12765709902292852490266),(1391,13959913611),(1399,309521584070576447957808717883),(1400,819754099772031030),(1407,3394610782210705539094),(1415,87421510402187),(1416,127008761110697),(1418,4612208495364301086808),(1421,873798943695257734),(1423,1950127362490695709),(1428,13960298631),(1443,7708093146764150929878369727389722),(1444,3579082731499056414794),(1450,96768433053742),(1453,986403780672577675),(1463,129206576210059),(1468,101167352037399),(1476,113652309244507546731610189),(1479,1414215499172503594),(1492,117657945710681),(1494,11585253399457786454071),(1495,2535600811265774694448609651712017),(1496,36573585126071831024336951),(1498,127008761258150),(1501,97318255845422),(1510,118211459817607),(1513,4464634536726975143992),(1515,259998238514953939953316651042),(1521,1441220604597854264),(1522,1441220604597854256),(1525,4612208486566060326968),(1532,1441218405574606903),(1535,127558852821207),(1539,134705946779861),(1540,968361341193633888),(1546,129206576070795),(1547,819740898450939932),(1554,15772262598),(1563,127008761372838),(1565,129207784661162),(1567,93469629538350),(1568,11437499272096421175334),(1571,119854821285981),(1572,127008760782983),(1575,963870386017198219),(1579,87421442850832),(1580,11585118260682304167978),(1581,127007552954503),(1585,85770296361021),(1587,129207784399021),(1591,1058449279075737739),(1595,98967590600768),(1601,87421442588700),(1604,102816753819818),(1610,716157561896435770),(1613,981886983817895994),(1632,1597582),(1635,118761685377159),(1637,981871586695684126),(1639,10201276503),(1643,8080547694432385982598),(1644,14362542169),(1649,1058472916629209118),(1650,1053962173062168714),(1655,4612208486566060294173),(1657,981886983818403975),(1664,12987489696179685089360),(1665,37783396492990288788676637),(1666,127007552839815),(1667,13490184327),(1694,1058466323049701515),(1701,8486150848332190588975),(1707,37783396492990289057349692),(1708,11437499272096421175318),(1712,15705358383),(1714,571996609764109550677863374870),(1717,128658297012282),(1722,8043600154838469697559),(1729,129207784317098),(1732,777516413555760094553181634604),(1733,7932973744041330139274),(1734,2398328957001978265617),(1737,93469830922286),(1739,128658296619142),(1745,15436021807),(1747,104881067035475740862144538),(1753,96768164479022),(1754,873795096142897198),(1755,96768433111086),(1756,71946777714159531832689697108019986472),(1758,128653464035358),(1763,15436054575),(1766,842268248410013742),(1771,15705358400),(1775,1585333595798208599),(1776,15703998511),(1780,1040432130646196270),(1784,819734301381173264),(1785,13023946287331674546193),(1786,873799495061684358),(1787,15705358456),(1788,981863890114289680),(1792,15435825199),(1798,26296534905579585715617823),(1805,113643491624268673533354039),(1809,1053962166686457949),(1810,100066161795102),(1814,126454440779806),(1816,837753100084912186),(1819,85769960824925),(1820,102266795671609),(1821,11806479223652350386231),(1831,1058470170803527819),(1833,126454038126616),(1837,1040432681274490926),(1841,15705358460),(1845,128658296766492),(1846,128658297274458),(1852,1441251946517766192),(1859,711652308370792478),(1864,4612208489316584456252),(1875,1022419930287661190),(1879,6530440166308080459798),(1881,96768432914478),(1888,118761685704839),(1889,963857191877664907),(1890,8043428983966091583535),(1895,32040223946949318993838090),(1903,68725718605888),(1904,7969961829221736202270),(1912,12765664862997775466522),(1913,11879653422),(1916,819738700904136727),(1918,1012665177679242374300435759121),(1919,15705358432),(1920,129207314825370),(1925,114362498146449),(1930,34760196392146288641253398),(1937,37783174906860530037088278),(1943,15503802569),(1944,93469629595694),(1949,129205167022126),(1950,3210102802481504575502),(1951,1445706064028319770),(1955,119857371389982),(1959,12987070844371909402653),(1962,12618009843414642122777),(1976,9597673518),(1987,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577877 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c0c6897510dd 0x40e1d7827b0b4a 0x21bc0b3850900e9 0x386c07583b91402) (w 0xc3c0bf847b1762 0x19744be88cb129e 0x38ec19186570cb6 0xacc08080ad005e)) (q (w 0xbe04b82dd0066 0x1d8c08384b1168d 0xeec29e83490c92 0x3740294075908a) (w 0x1d443785451176 0x1d6422817f026a 0x11ec07583b910dd 0x253c2b7810300ea))) (q (q (w 0x192c50589a31196 0x196432d865d12fa 0x1ca471d83230cae 0xb74019802f1b8e) (w 0x26442b0402f812e 0x2ec44bf8657086e 0x2e3a03ac2dd17f2 0x6642b880ad83d6)) (q (w 0x12a081c0ff1812 0x2b61dd84d1015a 0x28043fe803f18ad 0x203429a81670eba) (w 0x14240a7411390d2 0x44c39c8ba9013e 0x25e4081817f015a 0x25f4325856f0202)))) (q (q (q (w 0x38ec19186570cb2 0x203441f887d110a 0xacc04b82dd005e 0xca40bf402f8066) (w 0x9f204bc2b30066 0xf3c0b3863d0222 0x17341c88477199e 0x21d410e859d0a8a)) (q (w 0x268c4a786a3015a 0x195c32c865d0c96 0x214444185350682 0x153a081c8ad0646) (w 0x1a8c36f83bb0af2 0x1b7c05b80ac8227 0x2f9477e866c815b 0xfc26e865907f2))) (q (q (w 0x2b443a811101f2 0x1da471b816b0e3e 0x14d415986a302ce 0x214444987c11106) (w 0x44201fc8ad0646 0x59c71b82a9015a 0xb6416a803f0d46 0xacc04b81031476)) (q (w 0xc8c42888830066 0xbc41888ad1032 0xbe017889f0ade 0xce27b84f10b1d) (w 0x2fc3258bad0ae1 0xc8c5f18f230cae 0x25e08c8ece807f 0xfd2056c0530e89))))) (q (q (q (q (w 0x1a405bc3710756 0x257c0ac845f0932 0x1a9c34d89091322 0xb6c06484a881f3) (w 0x38607087450d16 0x1cbc77c847d11b1 0x8b2081c75302ce 0x1dda09ac1e919e6)) (q (w 0x313c0ae414f84ae 0x66651382c2831b 0x16408b829702ed 0x45e4a2878e80b3) (w 0xa4450584b10141 0x251432b8beb08ea 0x289c0cc8e3b0646 0xacc3c68a5d0f1e))) (q (q (w 0x2863c0827b0eee 0x5fa08bc47b022d 0x1e3452e81170142 0x2863c087770566) (w 0x18a427281891b11 0x1dd208bc5dd0c46 0x28601780150142 0x12dc1fb808f1015)) (q (w 0xe8c047c8df0962 0x206440681671c62 0x1d420bbc2b31c72 0x16940bb814b03ca) (w 0x20644018e391036 0x3be20bbc2b3101a 0x1bac3228d5902ce 0x5fc2d2847b0b7a)))) (q (q (q (w 0xcf4159805d1066 0x5fa0ccc8310566 0x1d4c02e8833012a 0xbc41888250332) (w 0xab204ac0a102ee 0xfc0c2837f0576 0xc14070419985ba 0x9ec23d894502ce)) (q (w 0x12944a240e185ba 0x5fc07088851c76 0x38616e827b0332 0x5e400d80a5022d) (w 0x192c6208d5903a6 0x2fe41c7865712fa 0x14d416e80e10296 0x5dc13d802f0a02))) (q (q (w 0x22b200dc0950142 0x8e2052c271007e 0x3864b584dd11d6 0x2bc0e781c50c2d) (w 0xfdc1fc83fb0cd2 0x28ec0b5871f01c2 0x1da44568e37007e 0x6c4498883014a)) (q (w 0x140429a8177012a 0x29da00dc0a1005e 0x115c0548e1b0346 0x264450588cb1252) (w 0x25632b865b12fa 0x1984271823f0eb1 0x2fe41a2831d13e2 0x140429a8409012a)))))) (q (q (q (q (q (w 0x1aea04ac2dd04f6 0x24ba052c1270776 0x197c32285e70372 0x282c0d240a98646) (w 0xc9c353869b0c8a 0x16947488545064a 0x14d417d88331046 0x9ec413879d0a02)) (q (w 0xeec093820e815f 0x340c411875301c3 0x2bc0bf88330be6 0x6c29a88250316) (w 0x543bb88311006 0x23c46d40af805e 0x2034026881b0b4a 0x27e2047c8191c72))) (q (q (w 0x282c5b78593055a 0x294c0eb865707ee 0x49e2008f0a822f 0x221414c81170e42) (w 0x4fc23a84e1128a 0x9ec159859706fe 0x38443b411785ba 0x225c07180cd012a)) (q (w 0x2560bf88850f8a 0x2a422986d9145d 0x5fc04a89451e46 0x9ec01782dd022e) (w 0x3e1a04ac01b0142 0x21d452085450476 0xc8c2cb82fb08ea 0x1e4c04581ee819b)))) (q (q (q (w 0x74c03640e180a2 0x195c06786d90c96 0x9ec5f18f230152 0x157c059406d8646) (w 0x19842f585e113e2 0x1372054c6ad0d5e 0x1bc45f280b38c02 0x1b5c505865f129e)) (q (w 0x2a427180210db2 0x11e403682d905aa 0x21d410e827f08ee 0x22b4066817f01c2) (w 0x2543e088931106 0xacc047827b0142 0x2bc01785010a6a 0x6a415f401b8036))) (q (q (w 0x17c400d402181ae 0xac0ff83728037 0xa1430a402b856a 0x1b615a8077056a) (w 0x5ec0cb828d06d9 0x1b415a80450a5e 0x1b8c0bd40458cf2 0x168c29382a7011f)) (q (w 0x11ec15a8bd30b7e 0x9cc3738c82812b 0xde40d740a1883a 0x2a6110804f18b6) (w 0x232c04a8a7d0142 0x1514353869f0bce 0x208c23d86bd096e 0xad440188251066))))) (q (q (q (q (w 0x338c036802b02fe 0x2860228679002a 0x12dc34f88cb0129 0x203440d880b00fa) (w 0x19e4036802b02fe 0x149c047407d808a 0xacc015817f1c36 0x6c01782b5083a)) (q (w 0xd1411f82b8811f 0x23c375865f0c8a 0x1b415a841d04e6 0xbc00d82b30cf2) (w 0x1af4054408f85ba 0x1b415a808f012b 0x5467182b30cf2 0xae2047c02f0036))) (q (q (w 0x25f432583010486 0x38ec20e865704e6 0x23c44280950646 0xad405082dd00fa) (w 0x54671867900da 0x1f6159802f0036 0xfdc62d8b6f0c29 0x2cc1a1408f8b3a)) (q (w 0x28632b869b0de2 0xc0418181ed0239 0x864be864b0042 0x1a6c05084790a89) (w 0x23c16c82d50042 0x254213841d04e6 0x224c44188ad0646 0x87440c88310f82)))) (q (q (q (w 0xad4022807d10ea 0x19e4036802b02fe 0xbc00d801519c6 0x149c35540158566) (w 0x261c15e401b8346 0xae76f81028043 0xbe39f81670ec9 0x632022c001144d)) (q (w 0x181c2cb406d82ce 0x23e1a8880a80fb 0x25635182cf0ae1 0x2a602882370591) (w 0x10243db80b71691 0x5fc054880b1936 0x540b380350ea2 0x3aca057c6a3101a))) (q (q (w 0x112410981a31d5e 0xc7c27940b3802a 0x9ec4be8306816f 0x273a066c6a305ba) (w 0x21d40888321154e 0x59c05487690f46 0x3860b389e4819f 0x1cb406480211ea9)) (q (w 0xb7401f4021901a 0x398c0008df70fae 0x546b58d611bae 0x141c2948074807f) (w 0x2ec470d847b098a 0x1b1c24b844502fe 0x196c4658eff007e 0x38ec32c89a30156))))))) (q (q (q (q (q (q (w 0x35ac1918df70566 0x40e00a8e631bae 0x5fc0d380ff1b2d 0x388c2ce8ddf07ee) (w 0xb7444d81031cda 0x38ec32e894f1dfe 0xacc6b080010fae 0x37dc6b58dd71cc6)) (q (w 0xdc40e74103802a 0x13141c98075022f 0x2ec470d847b07ee 0x125c222817f0176) (w 0x232c77f803f0d8e 0x2ac32e894f0cb6 0x1f5c71d86591346 0x37dc1598d610002))) (q (q (w 0x398c6eb8d6b0646 0xfe081856b002a 0x12fc08681671cd5 0x15ac01f8e6d0a8a) (w 0x257c4d1894f0206 0x195c32c865d0c96 0x37dc3eb8eff1c76 0x35ac6eb8e630002)) (q (w 0x24f4296403f802a 0x208c015817e8157 0x62c0a7805d1a06 0x20c43bb88250ada) (w 0xacc401882d1066 0xae000803f002a 0xeb41fb811700c5 0x236c46f817f0e5a)))) (q (q (q (w 0x13404180af0b4a 0x38e440687750ada 0xacc40a881b1032 0x541628001007e) (w 0x32423340638056 0x1a6c1c38ddf0e8a 0xb74066817f02ce 0x1e3c04182750d46)) (q (w 0x2be1628885115a 0x68c17e88210a3d 0x232c6208a690602 0x195c32d897d0c96) (w 0xb14000803f17c6 0x336191827b002a 0xacc06680831c49 0x541628001007e))) (q (q (w 0xf4c23f842a8107 0x29ec4a28a2f141e 0xcc0bc82fd0b4a 0x3104534830103a6) (w 0x25f43258a0b1346 0x3c8c32b865901ae 0x9ec000801517c6 0x33c51d40338646)) (q (w 0x5fc0198e2505ba 0x5415980af0106 0x9ec0158001007e 0x62c4a2403380c6) (w 0x27f445388a51452 0xac03180330ada 0x1122015c03f002a 0x59c036872f00d6))))) (q (q (q (q (w 0x257c4d184bf0ea6 0x1a6c34e86450bce 0x208c0bf85450d4e 0x62c0a786a300ba) (w 0x20cc4188777104a 0x541598803105a 0x23a019c001007e 0x3044b7825d0126)) (q (w 0x165c07f82d7039e 0x201c01f82b306fe 0x13ca02ec1671036 0x25f41c6865712e2) (w 0x27c0108a311306 0x112405981a3042e 0x1740bf806d0192 0x2a5c3a881670e5a))) (q (q (w 0x20343ba804d0d46 0x1e6440d88191c72 0xfc28080150566 0x86019802b0002) (w 0x9743a2835b1e61 0x2a2401a805b017e 0xc3c0c280ff05ae 0x2a4500404d8d46)) (q (w 0xfc0b3814b1762 0x2da02dc015110a 0xe1c5fc82e3072a 0x17f44a7865701fa) (w 0x28c44c1864312fa 0x17606482dd013e 0x68c04a8c4f0891 0x5fc02d874500ba)))) (q (q (q (w 0x1e3c0c586a3009a 0xacc3e28885115a 0x401f8501002a 0xfca026c0210066) (w 0xe4c03a83710396 0x136c0bf83f7079a 0x1dfc2df809b09be 0xee44be88cb129e)) (q (w 0x62c32b865b0cba 0x1e343c1878117c6 0x401f82b31c4a 0x8402683230056) (w 0x293c1de405b8066 0x97453e83f70b06 0xd405f81cf08ea 0xdfc2cb80ff05ae))) (q (q (w 0x17615986a3030a 0xfe430c853b18b1 0x38dc26e8beb0b9a 0x11dc23c88a50e3e) (w 0x195c325832308f6 0x19744a786591346 0x2a5c024406397c6 0xfe44a3406380c6)) (q (w 0x9945f2406b8ab6 0x78c336865f0bc2 0x144095406d8646 0x9740888b55045e) (w 0x1ac0368abd0552 0x37c444987c11c6e 0xb5416c8a29182e 0x59c0b5806305ba)))))) (q (q (q (q (q (w 0x18e35183230566 0x1cdc04a8cd70ae1 0xdc422e8f55017e 0x137c1fb81cf18b6) (w 0x195c32e8991129e 0x29f466c8be30772 0x13402e817f00c6 0xfc01580330042)) (q (w 0x16c0d982b3002a 0x14416f861480c7 0x59c3ae84bf10d2 0x16fa035c87f0366) (w 0x1ac66c873905fe 0x26444af89a31196 0x196432d897d0c96 0x269c4418be30cae))) (q (q (w 0x16c02e817f00c6 0xac0198021009a 0x861598015007e 0xfdc0288c5b0c29) (w 0x253c1dc84df10e2 0x2294514865d0316 0x20b440a88a7087a 0x15b44fe82d105e2)) (q (w 0x400a82b30042 0x30fa00ac03f0056 0xc08d811f0496 0x396c06f82588043) (w 0x772015c2d31d0e 0x1440d6403384a6 0x8d201fc1b30d46 0x14407b404d83f6)))) (q (q (q (w 0x33944e9405b8892 0x1a8c019405d959e 0x5400087728067 0x1dfa031c01500be) (w 0x1e3c292810b01da 0x3cc423d825d03d6 0xa840bf811f1ee2 0x14d403180370072)) (q (w 0x1dec3ba87770f1a 0x43c080010eda 0xdc00087d6806f 0x1ae1b08efe806f) (w 0x15c40d406d8132 0x15e40c880d1016 0x220c442896910d1 0x15c402c82c880eb))) (q (q (w 0x20e031803704a6 0x21dc54284090915 0x336401d810b0062 0x3cc412e816703d6) (w 0x1ec1088cf30052 0x20c08d811f1a0e 0x14d4351817f00ae 0x1641d78113020e)) (q (w 0x18c01b82530ae2 0xc40ce87ba8063 0x1641d78113002a 0x18c01b82530ae2) (w 0x1e02018c06300da 0xc4000878d0086 0x1f84026403780c6 0x6b2004c1f30012))))) (q (q (q (q (w 0x8430a403b9982 0x860d9825303e2 0x17540ae823302e9 0x19c435180e9124e) (w 0x1b1c01f803b0012 0xdc35180210132 0x3ba018c0630062 0xeec12782f51172)) (q (w 0x54c4f682fb00a2 0xb0a01bc0630062 0x1dd402280370056 0x40a989ed0046) (w 0x18c01980630062 0x4ec6fa402b8062 0x8c028878f008a 0x2b0c293809913da))) (q (q (w 0x18c0a9802b058a 0x43ba878d0062 0xb4c02282c28067 0x2644f680231bea) (w 0xc403181530056 0xce01980010eea 0xde0e0858302b5 0xdc22486a30065)) (q (w 0xb145618c37176a 0x18c01881530056 0x860108ce28057 0x240ee82f31d85) (w 0x26404e8699010e 0x54c4f6817d020a 0x18c01580010042 0x1a0c32b40098062)))) (q (q (q (w 0x9741b88cd9068a 0x36cc02d80bf01b6 0x5fc00486a3012a 0x4010817d020a) (w 0xb4c0a989ed0046 0x18c018802b013a 0x860008e2d0013 0x543fc856f0011)) (q (w 0x227c01c887c8057 0xac004856f0063 0xde07282f68067 0x1cf201dc7290011) (w 0x75c32f834301c2 0x2ec38c86a704c6 0xdc01483f70802 0x15bc43e889f0006))) (q (q (w 0x84019802b0012 0x5a46a58a40807f 0x1acc09a886f1142 0x227c43e847b007e) (w 0x5fc004803b0ade 0xac00180370052 0x246b080210066 0x1e3c6658aee8043)) (q (w 0xa6671877b05f6 0x355c3bf84b10081 0x5fc3c783230a4a 0x338c3c0818b0052) (w 0x1dd43b687770a6a 0xa600080210f1a 0x355c29782511995 0x62c3c786350646)))))))) (q (q (q (q (q (q (q (w 0x8467187810052 0x1dec3bb87750f1a 0x36f400080150ee6 0x1a12000c0010012) (w 0x14940bf802981d2 0x1e7441980c31046 0x840c580010a6a 0x1441ac8b1a8057)) (q (w 0x84212800903b6 0xa401040338002 0x72014c0330002 0x19dc32b866f1322) (w 0xbac0eb834507f6 0x59c6fc874504c6 0x10242598a0102d2 0x1f1444b887704fe))) (q (q (w 0x429a85010012 0x62c014817f0066 0x76031802b0042 0x340c2f98a5b0b3d) (w 0x15c0bf801d0646 0xcc29a80010052 0x18c01580210316 0x59c05c8738803b)) (q (w 0x1d444283230b4a 0x15c0bf801d104a 0xcc29a80010052 0x4446d3401d80c6) (w 0x43406d81670f7a 0x311c204832304fe 0x20c43e08883115a 0x5fc02b801d10ea)))) (q (q (q (w 0x14d428080330052 0x7601080630002 0x8400481730169 0x2200ec063003a) (w 0xba014c01d1bc2 0x229c4a28d0305d6 0x62c014856d102a 0x4010801d0012)) (q (w 0x27f400e800911ba 0x316a014c01d0012 0x166c58d86350afe 0x18c000802100a2) (w 0x8ec6dc40018052 0xee4353825f04c2 0x229c26d83231482 0x222c40a88711c46))) (q (q (w 0x240c58de1002a 0x8400e80090ada 0x27f446e80010052 0xa9a000c01d0012) (w 0x2635481871246 0x5604580e702a1 0x20ca00ec0390f65 0x8641888251e9e)) (q (w 0x61a014c2f90001 0xeec02585671ee2 0x5340008f3b0506 0x41dd8567075e) (w 0xbe14480008057 0x2019c3370001 0x3cec00040378416 0xfe09680008077))))) (q (q (q (q (w 0x2020c1330001 0xc340004043825e 0x1361858000808b 0x202bc1290001) (w 0xc440004059824a 0x18e18a800080b7 0x2036c3170001 0xc6400040758626)) (q (w 0x20e01481f680f7 0x2043c1f90001 0xc24000408f828e 0x25619c80008127) (w 0x325204ccb5b0001 0x6f4000409b8052 0x27e6e68000813b 0x2054cc890001))) (q (q (w 0x34f400040af84da 0x2d60e880008167 0x205bc9a10001 0x3a9c00040b98aee) (w 0x30615180008177 0x2061c1fd0001 0x81400040c98406 0x33e7278000819b)) (q (w 0x206bc67b0001 0x83400040db8456 0x38620f800081bf 0x2072c4430001) (w 0x31bc00040ed85da 0x3de0a6800081df 0x207ec2310001 0x1ac400040ff847a)))) (q (q (q (w 0x41663380008207 0x2085c5330001 0x6dc000411184d2 0x45e14080008227) (w 0x208ec2830001 0x57c000406580ca 0x4964ad8000823f 0x2094c13d0001)) (q (w 0x9ac000412d854a 0x4ce1658000825f 0x209ac84d0001 0x724000410f821e) (w 0x4f610380008277 0x209fc0290529 0xdbc00041478b66 0x53610080008297))) (q (q (w 0x420a7c3e30001 0xba400040118052 0xa66c981a08003 0xeac0254151813e) (w 0x20047a7874e82b7 0x3dc4084415d8ffe 0x1524731410980ca 0xfdc25884dd1bee)) (q (w 0xe0420b83f30956 0x59e779825482bf 0x398c6eb84c90489 0x1401980491bee) (w 0x13c0af817f02ce 0x3dc4535819f0762 0xc6c01d812f025a 0x12601d8eff00ea)))))) (q (q (q (q (q (w 0x169426482dd19dd 0x37dc7318e6b1bae 0xfc77f807592c6 0x13a024c03b0092) (w 0x3dc41108a6b06c6 0x7d4196812b02e7 0x1b1c02481c7011e 0xa7c15740498076)) (q (w 0x59c0b98005065a 0x3c42da4173838e 0x13c20b815f0956 0x1662078c19f0762) (w 0x398c16e847b0b4a 0x5fc3eb89631bee 0xec5358dd701e2 0x124022812d1ee2))) (q (q (w 0x30a078c03b1dfe 0x24c078892302ce 0x1260478049008a 0x2bc403482dd0435) (w 0x97401481bf18ee 0xfc03a40299de6 0xac77f80490206 0x3f40b98d96807f)) (q (w 0x28da03ac6c7025e 0x264256832d07ca 0x8240a0818f00aa 0x36dc6da809d1d66) (w 0x1d401782670376 0x4bc024802b007e 0x3fc1d7810e8057 0xfe01d80db01ae)))) (q (q (q (w 0x64c08f811b058d 0x2bc02d833b0152 0xfc0a48db50fc2 0xfe01d81e701c2) (w 0xfc024c10900d5 0x743c9402b8056 0x3dc41118286807f 0x248c7b8815080ab)) (q (w 0x4b2035c12500f6 0x88a03acd8b0122 0x16c491825b1ee2 0x246048813a8127) (w 0x26609c811f0175 0x2460988a9d0121 0x56408380690279 0x1314013409d82aa))) (q (q (w 0x268c46585c70b76 0x196432d832f0656 0x169416e810b141e 0x1eb443788771046) (w 0xfb409e40278fe2 0x1274201810708de 0x40a054c3ab0932 0xe044fd40af8076)) (q (w 0x55c4b68db500d2 0x5fc45a80af020e 0xb7408580010cae 0x2a205dc03b1066) (w 0x24244af809d017e 0x11ec37d86f102fe 0x12dc58a85c708ea 0x2ec40040a98b4a))))) (q (q (q (q (w 0x155c2ac80270152 0x4a408e83af0aa2 0x14c6ba40278076 0x5fc45a809d017e) (w 0xb7408580010cae 0xec27587f11046 0x2fc06280ac8153 0x42c32b88b5013a)) (q (w 0x582056c83305ba 0x9408f8099029a 0x4a405680918122 0xec08e806b020e) (w 0x15141ec88328133 0x11ec0a388b50d36 0x41c275809902fe 0x9c054811d00d6))) (q (q (w 0x266015803b0252 0x47403581070121 0x1a40ad40918076 0x24244af815715ba) (w 0x5fc6ef86a70d36 0x26440084b70122 0x9c03581070152 0xec094802b023a)) (q (w 0x11d4770817e804f 0x126c2a28ddf0806 0x195c32e895f129e 0x41c712877705ca) (w 0x1dfc665878f00d6 0xec09480270ee6 0x1892013c02b023a 0x171c2dd84bd0976)))) (q (q (q (w 0xcbc19589a31196 0x42c50786590cb6 0x16942ac89a7104a 0x1ec443e83af0aa2) (w 0xec0948869110a 0x31402987388123 0x5fc45a809d017e 0x209408580010cae)) (q (w 0xec2758091134e 0xac01387810fe6 0x1cfc2b5810c8003 0x2b3c1c08d96804f) (w 0x15409640919776 0x25f438940918122 0x16c32b827304b6 0xc6c04882dd0182))) (q (q (w 0xb745e98beb067e 0x398c2d284b71bae 0x16e08e8df71cda 0x44b1802b0002) (w 0xcfc03a80268123 0x9e6fb847b0912 0xc6c12e80550171 0x39ac32f8bf9068a)) (q (w 0x39b42a28a970d4e 0x1342d8405585ba 0x1ac060831b020e 0xb7402a80270126) (w 0x39b473184b71bae 0x474000802b1bee 0x3bfc00089630122 0xe409440018002))))))) (q (q (q (q (q (q (w 0x72013c03b0212 0xebc000810900ee 0x3dc00080271106 0xe46fb401d8002) (w 0x74024402b8212 0x15c0c940018002 0xe602080ae803b 0x11ec6ef81950d3d)) (q (w 0x12ac25882571bee 0x15c405f802500be 0x4cc01c804102fe 0x401c8eff0002) (w 0xec6c18b548073 0x16c02f4049875e 0x3bfc00080390092 0x4f201cc0010092))) (q (q (w 0x12608081170112 0xbc49181670341 0x15c404f802503ea 0x12436386a300a2) (w 0x13600080390082 0xeac500849d09fd 0x257c351803b0096 0x5fc23d89210d36)) (q (w 0x164083804d0266 0x4a40248db504ba 0x4440e783f70076 0x15600081010d46) (w 0x318c4128f3f068d 0x21a44d288851402 0x1a8c02583ab00aa 0x164083805f009a)))) (q (q (q (w 0x40248db504ba 0x1142d640498076 0x17401685710d8e 0x9e40d581330d46) (w 0xe40268049023a 0x9c01540398002 0x26c09e8efe804f 0x43518109004e)) (q (w 0x5743f940018072 0x2004323874e804f 0x1e9427f402b8ffe 0x12616e86328073) (w 0x12e00082df0259 0x36dc09b87711245 0x1ec0dd8267012a 0x12c10c8063024a))) (q (q (w 0x28044e7404d8002 0x64401440398072 0x41c0a48db50326 0x36d202ac001044a) (w 0x4e202bc04d0096 0x1f84014801d039a 0x894094805500ae 0x4025804d020e)) (q (w 0x44c0168192803b 0x2c4428f816d06d2 0xec043808f058a 0xa6000801d02a6) (w 0x27bc28f8a2711a1 0xf2405f82d3016a 0x87c12e87e109de 0x37a46db80ff00d2))))) (q (q (q (q (w 0x740a980230052 0x7600e80f70002 0xac415580250ae1 0x4d2011c02f0186) (w 0x96000801d0266 0x21c1b486a30369 0x582014c01d0002 0x7406f80290582)) (q (w 0x8a014c0250002 0x740128029032e 0xb7c02186148047 0x7400080250046) (w 0xae200ec5cf0003 0x2aa011c27705aa 0x186c4374025872e 0x100c2718f010d5a))) (q (q (w 0xadc5058a2f0b1e 0xd144f7821b0cae 0x1ed429a81a9047e 0xa616e85a50ade) (w 0x1441cf8cc70429 0xee0008c3b09a2 0x2fe42dd80250b79 0x9616e86570dc2)) (q (w 0x12dc2ec832f17d5 0x8c08c887d0caa 0xec437815702b2 0x1af4014804902fe) (w 0x25f445a82dd075e 0x221c45085a5004a 0x8e000856f0f6a 0x159201dc56f0001)))) (q (q (q (w 0x922024c3f70802 0xd1432b862d0052 0x2f34352402985ba 0x1c64024817f053a) (w 0x91c03784d107ba 0x25f4000878700d2 0xd1432e894f0cae 0x89c041404b85ba)) (q (w 0x62406580d1008e 0x8c0ac821b0052 0xd1432b88b50096 0x1e1c3da85350002) (w 0x2284415889f05ba 0x98412080228053 0x20ac3c380010052 0x102c000856f113e))) (q (q (w 0x8e0008d610002 0x16ec01281d50689 0x195c44f85a505ba 0x55c30588b51196) (w 0x20ac45088870f6a 0x5ba012c023020e 0x128c352402993be 0xfcc1b8802902fe)) (q (w 0x1bc38c84010dbe 0xebc525802500d2 0x15bc01181070002 0x102c0008e2d0002) (w 0x8e0008d610002 0x90415e89811cf1 0x1372012ca3b048e 0x11dc57f8499012e)))))) (q (q (q (q (q (w 0x940384029896e 0x1a40118001006a 0x31455d8010804b 0x21dc44288ad05b6) (w 0x1f1444b82991066 0x16343a1401188ea 0x11040628d750e72 0x309403c80711476)) (q (w 0xdfc2cb84750022 0x46011800105f6 0x20cc07181951159 0x1b7c2008170806b) (w 0x11e1dd8f2f01ca 0x282010c0210ea5 0x38dc198847908ee 0x305c3e088930032))) (q (q (w 0x8422082dd134e 0xeec79780e5006a 0x1a6c30580d50002 0x660bf8a55116a) (w 0xa441289a70881 0x1e942048f3d0716 0x22d434d89c9006a 0x164430486d307d6)) (q (w 0x5fc52a860b01aa 0x14d400080110032 0xf5401240118046 0x8a00cc0690046) (w 0x22b2010c069008e 0x20c2012c8330c06 0x1e7441188250102 0xd630188748053)))) (q (q (q (w 0xfcc1d583710f4d 0x1a407c804907e2 0x180c10e404780de 0xa401a8409008e) (w 0x5fc01080d5004a 0x4412382410032 0x3412008c5350002 0x6638f87930802)) (q (w 0x32010c1d90b71 0x293436f83830802 0x784137400d80a2 0x1102012cc3717fe) (w 0xd62b6882d1452 0x20b4023ca291c19 0xd42b682470482 0xb14012817f01aa))) (q (q (w 0x4601180110002 0x150420986b91711 0x16e414d833503b2 0x232c6ab88db0b8e) (w 0x1a7434f84c91346 0x39423d80eb0e8e 0x1df43c08a270f1a 0x14041dd82fb1e5e)) (q (w 0x8c3c787830eda 0x236a024c5350022 0x11d4513878d1c4a 0x8c2cb87811e8e) (w 0x1e32025c0490022 0x1e3c3b687810102 0x1dfc025877d0a6a 0x446de80110092))))) (q (q (q (q (w 0x8417740118002 0xcd419988cb17a6 0x31c34f84c90662 0x5c075874f0056) (w 0x1ffc030899d01ca 0x1fd43ca83bb1e5e 0x28c2cb817f1002 0x2043ff40178fe6)) (q (w 0x1e543f980170fe2 0x28c2cb817f1002 0x443b9842f0a6a 0x332008c0010046) (w 0x33a00bc00100a2 0xe7c0ce4021877e 0xebc010803f1d82 0xae2bc85548047))) (q (q (w 0xfe1df8037049a 0xdfc17d819d001e 0x8a007c0110002 0x4400783af0d7a) (w 0x253c2a289fc801f 0x149c23a85b90dd2 0x2ffc2cb85a510e2 0x358445288a70452)) (q (w 0x15b4008800f058a 0x4ac350400f8002 0x26b2011c3bb00a2 0x45433a85d101a6) (w 0x4c16683f90cee 0xfc38f837100de 0x11e43c9803d053a 0x21d413f840908ee)))) (q (q (q (w 0x20c44568883043a 0x15b42b787c11126 0x194011817f0002 0x20ca009c011001e) (w 0x2343d940298052 0x2de201ec17f12da 0x24241a0815905a6 0xc6c14586d90cbe)) (q (w 0x1ec031806904e6 0x146c2bc8adf182a 0x8401f855509c2 0xa401e83bf006e) (w 0x15b40bf80230026 0x4400780650002 0x194000856f0062 0x1b12009c011001e))) (q (q (w 0x2044fe403180a2 0x2184453803110e2 0x19400988a50f72 0x44000856d001e) (w 0x1e474388da801f 0xbec61284751e8e 0x1e043c6837f0b2e 0x204011877e8027)) (q (w 0x1e04009877d00ca 0x1db43c6878f144e 0x14d4008800f0eee 0x36f400780011c5a) (w 0x40a007c001001e 0xe141d440118306 0xa3c0cd81428027 0x1b2011c0c90206))))))))) (q (q (q (q (q (q (w 0x108a018c12b1246 0x3b4008403d81ce 0xefc0154011801e 0x3c58d803716de) (w 0x39c02080128057 0x36466c850a8027 0x6c46b04037817e 0xfe0008011058a)) (q (w 0x11ec0e184af17a5 0x27f43fd8a29114a 0x15b401f817f0022 0x2c3c3dd40118002) (w 0x4201fc2b301d2 0x204452402b8056 0x1ee44308871114e 0xfc01589fd002e))) (q (q (w 0x42b6800f0022 0x1a7c01b87f08023 0x36405f8d0111b2 0x102427d401782fe) (w 0x12c400b88691106 0x14c40028033017a 0x43453e80290a4e 0x5fc05f8a810a42)) (q (w 0x7a41fb834b00ca 0xc03380d902ea 0x8b4016812706d6 0x21f478a873c800b) (w 0x52c2a6800510de 0x5d40118103014a 0x5fc09383f507ee 0x3cc06c802d03d2)))) (q (q (q (w 0x8b41a58065017e 0x3c00880030116 0xe000856d0ade 0x1f1c61b808d1291) (w 0x64c0c881810d4a 0x10c04d8187031e 0x3b12002c00f0082 0x220a008c0391de2)) (q (w 0x9c2b284dd14a6 0x1a544af865f0d36 0x5fc50080290022 0x10041fa80650756) (w 0x28141c1801307ee 0x22c02c8041020e 0x15bc2b68003000a 0xf2008c00f0002))) (q (q (w 0x2c7a009c00f0082 0x11e434a895f0142 0x9fc4e788a10242 0x4c032885f0ff2) (w 0x1af425c804f084e 0x1ed4415887d0ec6 0x441d7886f110e 0x341c02c8041020e)) (q (w 0x15bc2b68003000a 0x3582008c00f0002 0x1404580110ba6 0x15b400180430082) (w 0xe00780010ade 0x1b8415e801b0b7d 0x3d5434589910c8a 0x11f415a8d6506e2))))) (q (q (q (q (w 0x39c095814e800b 0x10414983570166 0x466f08000801f 0x260a009c24105cd) (w 0x5e2208241048e 0x3dc00082e10021 0x14412401b8006 0x6c0bf856d105a)) (q (w 0x3144188a7d0002 0x1cbc00180f70fd2 0x1600085cf0eee 0xad40068c490c29) (w 0x48a006c0510006 0x449181af083a 0x6ea00dc00301ee 0x10640b2802f03c2))) (q (q (w 0x6e00d83830b5a 0x1102011c1050d7a 0x1cfc3fd81df018a 0xc07b82e106fe) (w 0x1fea013c0010ada 0xa62b6873f002e 0xad400680210045 0x9c4e18d8d0052)) (q (w 0x1407b8a7d0002 0xc00082d10006 0x1cf40628016801b 0x29f4000856f0ff2) (w 0xc07b800d000a 0xc1688000800b 0x1062002c005001b 0x185462d83830afe)))) (q (q (q (w 0x5e00182b50042 0x2426d80511c45 0xfdc2d1894f18b6 0x15ec0eb88f30cba) (w 0x1d940b4871b04c6 0x229c08689fd152e 0x15b4416873f114a 0x140402f8a7d002e)) (q (w 0x1400180f70002 0x8e00085cf0013 0x9e0018b0f0c29 0x22c0c381831875) (w 0x2014c04109a2 0x15bc053402b9b46 0x3bc018402d8002 0x2a5c20280b70636))) (q (q (w 0x15bc450886f096e 0x3e001800f0002 0x3a017ce010001 0xac00a8a7d005a) (w 0x240118005005e 0x4729800301ee 0x2f5c73c400f8012 0x1a9c1c685ab0cbe)) (q (w 0x2c42a280fb17a6 0x1ed4450886f096e 0x21f424080030002 0xa40bf80010ade) (w 0xac002800f010a 0x3dc0048a7d0046 0x240008e530006 0x3dc00480010816)))))) (q (q (q (q (q (w 0x40048d610006 0x155402282aa800b 0x15e40b1832d180e 0x185459483ff0442) (w 0x2600183bb00a2 0x9435e80210035 0xc00082b5020a 0x128c30a400f8012)) (q (w 0xc6c68719053a 0x42b7889f05ba 0x1bb41c086148037 0x14c1fe8563184a) (w 0xc002801b017e 0x3c000801d0816 0x1cc123813e8037 0x11ec2a284410d4e))) (q (q (w 0x21f443788a105ba 0x406a803b113e 0x5fc00e840b0006 0x24000800f0036) (w 0x2600180f7001a 0x15b41238241008d 0x1e2006c0d5006a 0x14001859700fe)) (q (w 0x660288018801f 0x6416e80130001 0x35401a806f0022 0x24000800f02fe) (w 0x3e0048001085e 0x15b44388e231691 0x7c56d840313fa 0x12341cc80f50756)))) (q (q (q (w 0x42cb837f08ea 0x3e004800f000a 0x5fc6f0800d0001 0x10bc0048001001e) (w 0x46b080090002 0xc00082d10012 0x5c004c00301ee 0x14436780cc801b)) (q (w 0x4603e8024801f 0x24009c16b0009 0x40068de0802f 0x3743af80108033) (w 0x4600280030002 0x140008041001d 0x1c6c6f98dde801f 0x15b44fe88a51c46))) (q (q (w 0x440bf8013001e 0x402f800d0032 0x3e00e800d8012 0x9c35e8043030d) (w 0x1406e801500a6 0x11ec5d740058006 0x21f4450871910de 0xa42b787f9113e)) (q (w 0x3c002817f010a 0x5c00680090002 0x3dc00680011ac2 0xe1ac80018006) (w 0x2002c0070001 0x2c000400786a6 0x2e1aa80008013 0x2124006c5f10001))))) (q (q (w 0x2007c0010ada 0xfd2008c00f0366 0xfba009c00b000e 0x2005c00b000e) (w 0x4a008c0110ef6 0xfdc005401380d2 0x365c2bf8bfe802b 0x1400480030016)) (q (w 0x5143f6400b801a 0x2c41b8d9702da 0x4c0088015107e 0xc00780070002) (w 0x680050012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h73 h80 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577877 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4049 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,(R u120 (R u103 Z2047 103) 120),Z3445⟩,⟨⟨(R u103 Z336 103),(R Z4138 u112 112),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1259,Z2233,Z3706⟩,⟨(R u80 Z598 80),(R (R Z1469 u31 31) u61 61),Z2594,Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1790 103),(R u128 (R u120 Z2903 120) 128),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4068 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1087 18),(R Z2114 u73 73),Z3500⟩,⟨⟨(R u1 Z414 1),(R Z4157 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1306 18),Z2307,Z3761⟩,⟨Z643,Z1503,(R Z2643 u119 119),(R Z3917 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z3989⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4090,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1139 55),(R u98 Z2151 98),Z3575⟩,⟨Z513,Z1369,Z2341,Z3816⟩,⟨Z690,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u55 Z2712 55),Z3937⟩,⟨Z962,Z1898,Z3194,(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z251,Z4119,Z251,Z251⟩,Z1187,Z2198,Z3620⟩,⟨Z547,Z1404,Z2488,Z3858⟩,⟨(R u80 Z755 80),(R u98 Z1730 98),(R Z2776 u56 56),Z3954⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3328,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,Z2076,Z3462⟩,⟨⟨Z343,Z4142,Z343,Z343⟩,Z1268,Z2242,Z3722⟩,⟨Z619,Z1478,(R u55 Z2601 55),Z3901⟩,⟨(R u18 Z890 18),(R u34 Z1800 34),Z2912,Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4072 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),(R u34 Z2119 34),Z3524⟩,⟨⟨(R u1 Z421 1),(R Z4165 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),(R Z2324 u111 111),Z3765⟩,⟨Z652,Z1510,Z2655,Z3922⟩,⟨Z934,Z1850,Z2977,Z3995⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4094,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1150 u31 31),(R u98 Z2158 98),Z3585⟩,⟨Z522,(R (R Z1389 u95 95) u123 123),Z2345,Z3821⟩,⟨(R u80 Z700 80),Z1659,Z2732,Z3941⟩,⟨Z967,(R u34 Z1910 34),(R (R Z3199 u61 61) u64 64),Z4017⟩⟩,⟨⟨⟨Z300,(R Z4124 u112 112),Z300,Z300⟩,(R Z1205 u56 56),(R (R Z2217 u111 111) u123 123),Z3637⟩,⟨Z557,Z1412,Z2525,Z3863⟩,⟨(R u80 Z805 80),(R u98 Z1736 98),(R Z2804 u126 126),(R Z3959 u124 124)⟩,⟨Z1021,(R u103 Z1988 103),Z3341,(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4058,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1072,Z2086,Z3467⟩,⟨⟨Z347,Z4148,Z347,Z347⟩,(R Z1286 u73 73),(R (R Z2270 u112 112) u124 124),Z3737⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),(R u55 Z2613 55),Z3905⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨Z139,(R (R Z4077 u96 96) u124 124),Z139,Z139⟩,(R u82 Z1113 82),(R u34 Z2128 34),Z3546⟩,⟨Z459,(R u82 Z1332 82),Z2329,Z3784⟩,⟨Z659,Z1516,(R u120 Z2680 120),Z3926⟩,⟨Z948,(R u103 Z1880 103),Z3001,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4100 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1167,Z2170,Z3595⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3833⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3945⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),Z3317,Z4021⟩⟩,⟨⟨⟨Z314,Z4128,Z314,Z314⟩,(R u120 Z1218 120),(R (R Z2221 u111 111) u123 123),Z3644⟩,⟨(R Z562 u73 73),Z1418,(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1746,(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3963⟩,⟨Z1038,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3399,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4063 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),Z2093,Z3493⟩,⟨⟨(R Z378 u16 16),(R Z4152 u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3756⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),Z2630,Z3912⟩,⟨(R u82 Z909 82),(R u34 Z1814 34),(R (R Z2959 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4083,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1130,(R u34 Z2135 34),Z3560⟩,⟨Z498,(R (R Z1363 u31 31) u59 59),Z2333,Z3800⟩,⟨(R Z666 u73 73),Z1534,(R u55 Z2703 55),(R Z3931 u112 112)⟩,⟨Z952,Z1887,(R (R Z3092 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4115 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2192 u47 47),Z3615⟩,⟨Z543,Z1399,(R (R Z2456 u47 47) u64 64),Z3841⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2753,Z3950⟩,⟨(R u18 Z985 18),Z1929,Z3323,Z4026⟩⟩,⟨⟨⟨(R u103 Z330 103),(R Z4133 u112 112),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1247,Z2228,Z3672⟩,⟨Z581,Z1447,(R u98 (R u82 Z2577 82) 98),Z3878⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1778 103),(R u128 (R u120 Z2899 120) 128),Z3967⟩,⟨Z1051,Z2026,Z3432,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4050 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1059,Z2064,Z3452⟩,⟨⟨Z340,(R (R Z4139 u112 112) u124 124),Z340,Z340⟩,Z1260,Z2235,Z3716⟩,⟨(R u80 Z610 80),(R (R Z1470 u31 31) u61 61),(R u55 Z2595 55),Z3897⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1791 103),(R u120 Z2904 120),Z3973⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4069 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1088 18),(R Z2115 u73 73),Z3505⟩,⟨⟨(R u1 Z415 1),Z4159,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1308 18),Z2309,Z3762⟩,⟨Z646,Z1504,(R (R Z2645 u119 119) u123 123),Z3918⟩,⟨Z917,(R u98 Z1836 98),Z2965,Z3990⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4091,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u55 Z1142 55),(R u98 Z2152 98),Z3578⟩,⟨Z517,Z1370,Z2342,Z3817⟩,⟨(R Z694 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u55 Z2713 55),(R Z3938 u124 124)⟩,⟨Z963,Z1903,Z3196,(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z262,Z4121,Z262,Z262⟩,Z1190,Z2200,Z3632⟩,⟨Z548,Z1406,Z2511,Z3859⟩,⟨Z761,(R u98 Z1731 98),(R u120 Z2782 120),Z3955⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3333,(R Z4032 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4055,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1069,Z2077,Z3463⟩,⟨⟨(R u103 Z344 103),Z4143,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1274,Z2243,Z3724⟩,⟨Z620,Z1479,Z2604,Z3902⟩,⟨(R u18 Z891 18),(R u34 Z1801 34),Z2922,Z3978⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4073 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),(R u34 Z2122 34),Z3525⟩,⟨⟨(R u1 Z423 1),(R Z4166 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3769⟩,⟨Z653,Z1513,Z2656,Z3923⟩,⟨Z935,Z1852,Z2978,Z3996⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4097,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,(R u98 Z2160 98),Z3589⟩,⟨Z524,(R (R Z1390 u95 95) u123 123),Z2351,Z3823⟩,⟨(R u80 Z701 80),(R u34 (R u1 Z1663 1) 34),Z2736,Z3942⟩,⟨Z969,(R u34 Z1911 34),(R (R Z3200 u61 61) u64 64),Z4018⟩⟩,⟨⟨⟨Z302,Z4125,Z302,Z302⟩,(R u120 Z1212 120),(R Z2218 u111 111),Z3639⟩,⟨Z558,Z1413,Z2537,Z3864⟩,⟨(R u80 Z808 80),(R u98 Z1739 98),(R u63 (R u55 Z2817 55) 63),(R Z3960 u126 126)⟩,⟨Z1023,(R u103 Z1991 103),Z3352,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4059,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1074,Z2088,Z3488⟩,⟨⟨Z353,(R Z4149 u124 124),Z353,Z353⟩,Z1288,(R (R Z2274 u112 112) u124 124),Z3739⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),(R Z2618 u59 59),Z3907⟩,⟨(R u82 Z903 82),(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨Z158,(R (R Z4078 u96 96) u126 126),Z158,Z158⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3553⟩,⟨(R Z483 u2 2),Z1341,Z2330,Z3793⟩,⟨Z660,Z1519,(R Z2697 u124 124),Z3927⟩,⟨Z949,(R u103 Z1881 103),(R (R Z3017 u124 124) u126 126),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4101 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1177 u95 95) u119 119),Z2174,Z3596⟩,⟨Z530,Z1394,(R (R Z2379 u112 112) u126 126),Z3835⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),(R Z2749 u119 119),(R Z3946 u96 96)⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3318,Z4023⟩⟩,⟨⟨⟨Z317,Z4130,Z317,Z317⟩,Z1235,(R (R Z2222 u111 111) u123 123),Z3651⟩,⟨(R Z564 u73 73),Z1423,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),Z1754,(R u128 (R u120 Z2896 120) 128),Z3964⟩,⟨Z1043,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3412,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4064 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),Z2096,Z3495⟩,⟨⟨(R u80 Z399 80),Z4153,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3758⟩,⟨Z634,Z1500,Z2636,Z3913⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4084,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u55 Z1133 55),(R u34 Z2137 34),Z3561⟩,⟨Z501,(R (R Z1364 u31 31) u59 59),Z2335,Z3801⟩,⟨(R Z669 u73 73),(R (R Z1552 u96 96) u126 126),(R u55 Z2704 55),Z3933⟩,⟨Z953,(R u103 Z1892 103),(R (R Z3093 u59 59) u64 64),Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4116,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3616⟩,⟨Z544,Z1400,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3848⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1714 34),Z2761,Z3951⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z3324,Z4027⟩⟩,⟨⟨⟨Z332,(R Z4134 u112 112),Z332,Z332⟩,Z1248,Z2229,Z3675⟩,⟨(R Z588 u16 16),Z1453,(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1779 103),(R u128 (R u120 Z2900 120) 128),Z3968⟩,⟨Z1052,Z2029,Z3434,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,Z2065,Z3458⟩,⟨⟨(R u103 Z341 103),(R (R Z4140 u112 112) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1262,Z2239,Z3718⟩,⟨Z615,(R (R Z1471 u31 31) u61 61),Z2598,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,(R u128 (R u120 Z2905 120) 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4070 u96 96) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),(R Z2116 u73 73),Z3506⟩,⟨⟨(R u1 Z417 1),(R Z4160 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),Z2320,Z3763⟩,⟨Z647,Z1507,(R (R Z2646 u119 119) u123 123),Z3919⟩,⟨Z922,(R u98 Z1837 98),Z2966,Z3991⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4092,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1145 55),(R u98 Z2154 98),Z3579⟩,⟨Z518,Z1381,Z2343,Z3818⟩,⟨(R Z695 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u55 Z2716 55),(R Z3939 u126 126)⟩,⟨Z964,Z1905,Z3197,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z263,(R Z4122 u124 124),Z263,Z263⟩,Z1196,Z2205,Z3633⟩,⟨Z555,Z1407,Z2512,Z3860⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1732 98),(R u120 Z2783 120),Z3956⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3337,(R Z4033 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4056 u112 112),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z1070,Z2080,Z3464⟩,⟨⟨(R u103 Z345 103),Z4144,(R u103 Z345 103),(R u103 Z345 103)⟩,(R Z1282 u73 73),Z2253,Z3733⟩,⟨Z621,Z1490,(R u55 Z2606 55),(R Z3903 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4074 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1107 82),(R u34 Z2125 34),Z3536⟩,⟨⟨(R u1 Z424 1),(R (R Z4167 u124 124) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3773⟩,⟨Z654,Z1514,(R Z2670 u56 56),Z3924⟩,⟨Z937,Z1861,Z2989,Z3997⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4098,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1158,(R u98 Z2163 98),Z3591⟩,⟨Z525,(R Z1391 u123 123),Z2362,Z3825⟩,⟨(R u80 Z712 80),(R u34 (R u1 Z1666 1) 34),Z2745,Z3943⟩,⟨Z970,(R u34 Z1916 34),(R (R Z3201 u61 61) u64 64),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z305,Z4126,Z305,Z305⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3641⟩,⟨(R Z559 u73 73),Z1414,Z2538,Z3866⟩,⟨(R u80 Z814 80),(R u98 Z1742 98),(R u63 (R u55 Z2821 55) 63),Z3961⟩,⟨Z1025,(R u103 Z1997 103),Z3385,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4060,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1075,Z2089,Z3489⟩,⟨⟨Z363,(R Z4150 u124 124),Z363,Z363⟩,(R u18 Z1290 18),(R (R Z2275 u112 112) u124 124),Z3741⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2623,Z3908⟩,⟨(R u82 Z906 82),(R u34 Z1812 34),Z2947,Z3983⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4081,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1120 82),(R u34 Z2132 34),Z3555⟩,⟨(R Z484 u2 2),Z1344,Z2331,Z3794⟩,⟨Z664,Z1520,Z2700,Z3929⟩,⟨Z950,(R u103 Z1882 103),Z3085,Z4005⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4102 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),Z2179,Z3613⟩,⟨Z531,Z1395,(R (R Z2381 u112 112) u126 126),Z3837⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),(R (R Z2750 u119 119) u125 125),Z3947⟩,⟨(R u18 Z983 18),(R u34 Z1923 34),Z3319,Z4024⟩⟩,⟨⟨⟨(R Z323 u39 39),(R Z4131 u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1236,Z2223,Z3661⟩,⟨Z565,Z1428,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R Z1769 u39 39),(R u120 Z2897 120),Z3965⟩,⟨Z1046,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3417,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4065 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1082 18),Z2102,Z3496⟩,⟨⟨(R u1 Z408 1),Z4155,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1302 18),(R (R Z2300 u47 47) u61 61),Z3759⟩,⟨Z637,Z1501,(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z194,(R Z4085 u112 112),Z194,Z194⟩,Z1135,(R u98 Z2145 98),Z3572⟩,⟨Z504,(R (R Z1366 u31 31) u59 59),Z2337,Z3810⟩,⟨(R Z670 u73 73),Z1617,Z2706,Z3934⟩,⟨Z960,(R u103 Z1893 103),(R (R Z3094 u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨Z244,Z4117,Z244,Z244⟩,Z1182,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨Z545,Z1401,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3849⟩,⟨(R u80 Z751 80),(R u34 Z1719 34),Z2762,(R Z3952 u112 112)⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z3325,Z4028⟩⟩,⟨⟨⟨(R u103 Z333 103),(R Z4135 u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1251,Z2230,Z3697⟩,⟨(R Z590 u16 16),Z1455,(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R u120 Z2901 120),Z3970⟩,⟨Z1053,(R u120 (R u103 Z2040 103) 120),Z3437,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1064,Z2070,Z3460⟩,⟨⟨(R u103 Z342 103),Z4141,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1265,Z2240,Z3719⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u55 Z2600 55),Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),Z1796,(R u120 (R Z2908 u119 119) 120),Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4071 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1093 18),Z2117,Z3521⟩,⟨⟨(R u1 Z420 1),(R Z4161 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨Z648,Z1509,Z2647,Z3921⟩,⟨Z926,(R u98 Z1839 98),Z2968,Z3992⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4093,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 Z1148 55),(R u98 Z2157 98),Z3582⟩,⟨Z519,(R Z1388 u95 95),Z2344,Z3820⟩,⟨(R u80 Z698 80),(R (R Z1632 u16 16) u64 64),(R Z2725 u61 61),Z3940⟩,⟨Z966,(R u34 Z1906 34),(R (R Z3198 u61 61) u64 64),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4123 u126 126),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1199,Z2211,Z3635⟩,⟨Z556,Z1411,Z2513,Z3861⟩,⟨(R u80 Z804 80),(R u98 Z1735 98),(R u120 Z2795 120),Z3958⟩,⟨(R u82 Z1011 82),(R u103 Z1985 103),Z3339,Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1071,Z2083,Z3465⟩,⟨⟨(R u103 Z346 103),Z4147,(R u103 Z346 103),(R u103 Z346 103)⟩,(R Z1285 u73 73),Z2258,Z3735⟩,⟨Z622,(R Z1494 u95 95),(R u55 Z2607 55),Z3904⟩,⟨(R u82 Z901 82),(R u34 Z1803 34),(R (R Z2934 u59 59) u61 61),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),(R u34 Z2126 34),Z3543⟩,⟨(R u1 Z426 1),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3774⟩,⟨Z658,Z1515,(R u120 Z2679 120),(R Z3925 u96 96)⟩,⟨Z940,(R Z1875 u39 39),Z2990,Z3998⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4099 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1161,Z2166,Z3593⟩,⟨Z528,(R (R Z1392 u95 95) u123 123),Z2364,Z3830⟩,⟨(R u80 Z713 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3944⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),(R Z3202 u61 61),Z4020⟩⟩,⟨⟨⟨Z308,Z4127,Z308,Z308⟩,(R u120 Z1215 120),(R Z2220 u123 123),Z3642⟩,⟨(R Z560 u73 73),Z1415,Z2539,Z3868⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2824 55) 63),Z3962⟩,⟨Z1032,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3395,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,Z2091,Z3491⟩,⟨⟨(R Z377 u16 16),(R Z4151 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1293 18),Z2276,Z3745⟩,⟨Z632,(R Z1498 u125 125),Z2624,(R Z3909 u112 112)⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2958,Z3984⟩⟩,⟨⟨⟨Z172,Z4082,Z172,Z172⟩,Z1129,(R u34 Z2134 34),Z3559⟩,⟨Z497,Z1355,Z2332,Z3799⟩,⟨(R Z665 u73 73),Z1532,(R u55 Z2701 55),Z3930⟩,⟨Z951,Z1886,Z3087,Z4006⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3614⟩,⟨Z532,Z1398,Z2446,Z3840⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),(R (R Z2752 u119 119) u125 125),Z3948⟩,⟨(R u18 Z984 18),(R u34 Z1924 34),Z3321,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z329,(R Z4132 u126 126),Z329,Z329⟩,Z1239,Z2224,Z3670⟩,⟨Z575,(R (R Z1446 u96 96) u124 124),(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨Z830,(R u103 Z1777 103),(R u120 Z2898 120),(R Z3966 u96 96)⟩,⟨Z1048,Z2011,Z3420,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4066 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),(R Z2112 u73 73),Z3498⟩,⟨⟨(R u1 Z411 1),(R Z4156 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1303 18),(R (R Z2302 u47 47) u61 61),Z3760⟩,⟨Z638,Z1502,(R (R Z2642 u119 119) u123 123),(R Z3916 u124 124)⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R Z2963 u125 125),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4086 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u55 Z1136 55),(R u98 Z2148 98),Z3574⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),Z2339,Z3813⟩,⟨Z671,(R (R Z1628 u31 31) u64 64),Z2710,Z3935⟩,⟨Z961,(R u103 Z1894 103),(R (R Z3096 u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨Z249,Z4118,Z249,Z249⟩,Z1184,(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨Z546,Z1403,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3854⟩,⟨(R u80 Z752 80),(R u34 (R Z1729 u2 2) 34),Z2773,Z3953⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),Z3327,Z4029⟩⟩,⟨⟨⟨(R u103 Z335 103),(R Z4136 u112 112),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1256,Z2231,Z3704⟩,⟨(R Z591 u16 16),Z1464,(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1789 103),(R u128 (R u120 Z2902 120) 128),Z3971⟩,⟨Z1057,(R u120 (R u103 Z2043 103) 120),Z3439,(R Z4048 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
