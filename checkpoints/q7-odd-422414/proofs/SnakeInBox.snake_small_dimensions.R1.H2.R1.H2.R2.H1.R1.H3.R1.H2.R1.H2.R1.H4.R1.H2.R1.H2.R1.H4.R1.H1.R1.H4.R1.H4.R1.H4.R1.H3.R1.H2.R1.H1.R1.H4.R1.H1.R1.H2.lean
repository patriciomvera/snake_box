import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2577927 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12885450816) (lf 155655) (lf 155655)) (lf 3288702989) (lf 62128917192721) (lf 3490065)) (node (node (lf 113811198697611) (lf 138554169589866) (lf 113811198697611) (lf 113811198697611)) (lf 6863008549520194945170) (lf 1558296054712647706) (lf 3342675)) (node (lf 102814874558603) (lf 68723839311931) (lf 1941733) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 134706483716275) (lf 11677319203))) (node (node (node (lf 4764852231) (lf 15033983072) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 8855446076609772716176) (lf 3326245)) (node (lf 3422773267) (lf 12416622741) (lf 68725987057749) (lf 3162467)) (node (lf 10478164998020038606860) (lf 139100905971869) (lf 1080992018976014504) (lf 10201096216)) (node (lf 11342766215) (lf 129207314784459) (lf 1103514964915290292) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 13825253454) (lf 10403029131) (lf 10403029131)) (lf 62126769446957) (lf 5973385237) (lf 3391803)) (node (lf 12282224793) (lf 66524816023607) (lf 139103322218701) (lf 3408241)) (node (lf 10671595665) (lf 680003) (lf 62129722712109) (lf 100066027552796)) (node (lf 12416524455) (lf 14027432139) (lf 1711436585663037500) (lf 15369355310))) (node (node (node (lf 43432789811215) (lf 128657893703776) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607913) (lf 53332287332377) (lf 3260741)) (node (lf 1777817) (lf 1414163272303001642) (lf 1585320401323098192) (lf 3391869)) (node (lf 15100747921) (lf 1876181) (lf 1657386792527921232) (lf 95668115193886)) (node (lf 129204361732267) (lf 936862535504150670) (lf 1974497) (lf 131953610063926)))) (node (node (node (node (lf 1138823) (lf 123158187999296) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 123709085573321) (lf 3522841)) (node (node (lf 113811198828687) (lf 16241328242) (lf 113811198828687) (lf 113811198828687)) (lf 4094074931) (lf 990912328639266970) (lf 3473755)) (node (lf 120407194820755) (lf 68723839311925) (lf 15571108038) (lf 131951059927056)) (node (lf 1417385) (lf 14564270279) (lf 134156727894194) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 15704342595) (lf 13355835527) (lf 13355835527)) (lf 792729753094504590) (lf 16309199059) (lf 3162411)) (node (lf 1269907) (lf 3825655859) (lf 105181121517887267174711324) (lf 3178857)) (node (lf 12684861581) (lf 1441187618913452080) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 12282290311) (lf 120410416439435) (lf 942135) (lf 983075))) (node (node (node (lf 11476787339) (lf 133054732320846) (lf 11476787339) (lf 11476787339)) (lf 62126769446929) (lf 16443416787) (lf 3277117)) (node (lf 12282224787) (lf 66524816023577) (lf 139103053652125) (lf 3539313)) (node (lf 12953313433) (lf 1728707) (lf 68727060930605) (lf 13087506460)) (node (lf 15637815465) (lf 14832771277) (lf 16980549853) (lf 11677925422))) (node (node (node (lf 43433863667727) (lf 138553498501216) (lf 43433863667727) (lf 43433863667727)) (lf 1466419) (lf 66526963769369) (lf 3211591)) (node (lf 50029859676187) (lf 103916399648939) (lf 1843417) (lf 3539325)) (node (lf 1008911880251736208) (lf 13893181639) (lf 16175177961) (lf 10603749406)) (node (lf 102816082649227) (lf 1712209) (lf 3162371) (lf 105565599039546)))) (node (node (node (node (lf 1204363) (lf 133053792796736) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 123709085573265) (lf 3440927)) (node (lf 7600842271574581174406) (lf 4094074901) (lf 120410617757850) (lf 3318163)) (node (lf 120409073868947) (lf 106115557187765) (lf 15168225446) (lf 85772107743256)) (node (lf 1876141) (lf 15638143177) (lf 68727597867123) (lf 13825064995))) (node (node (node (lf 13745036271623) (lf 16241279043) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 14698569875) (lf 3457327)) (node (lf 14161240211) (lf 12416639155) (lf 123709890977949) (lf 3359083)) (node (lf 1302559) (lf 1441187618913452080) (lf 130307900137643) (lf 131951596797976)) (node (lf 3825541159) (lf 8043708269824413548682) (lf 8121131065) (lf 102266258800686))) (node (node (node (lf 13624500363) (lf 14630559834) (lf 13624500363) (lf 13624500363)) (lf 106114751783081) (lf 14564368533) (lf 3440961)) (node (lf 1302663) (lf 101717107974297) (lf 9298167940976811278492) (lf 3252619)) (node (lf 15101075615) (lf 1646787) (lf 132507057873069) (lf 15369207836)) (node (lf 1400875) (lf 8707854109071898132620) (lf 16980353213) (lf 12214362166))) (node (node (node (lf 87420906365063) (lf 16241279077) (lf 87420906365063) (lf 87420906365063)) (lf 102816619602099) (lf 14564368537) (lf 3359055)) (node (lf 32437673615371) (lf 103366643826858) (lf 16309379299) (lf 86871082516496)) (node (lf 352291) (lf 13893165191) (lf 132506789224625) (lf 123155906297886)) (node (lf 6862972516324592599178) (lf 62127843434569) (lf 3326211) (lf 119859250413626)))) (node (node (node (node (lf 1597587) (lf 13826023502) (lf 1597587) (lf 1597587)) (lf 1360113478899417126) (lf 132505178546321) (lf 3178789)) (node (lf 114908697059465) (lf 12685058227) (lf 68725987057755) (lf 3473761)) (node (lf 8043618172539877081226) (lf 139100906021045) (lf 13282196222757233557544) (lf 95667712540696)) (node (lf 10846928731713944436742) (lf 99739700883462732043010058) (lf 112434528969722038816768052) (lf 15033720928))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 62125695688745) (lf 1744981) (lf 3309875)) (node (lf 46731190542357) (lf 1515577) (lf 121510733389981) (lf 3539307)) (node (lf 1302683) (lf 1581233) (lf 129207784521898) (lf 86871887822876)) (node (lf 7046832169) (lf 5436448843) (lf 66528306077785) (lf 113261375242286))) (node (node (node (lf 86321394720907) (lf 133055537627226) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607919) (lf 1777863) (lf 3547567)) (node (lf 1253401) (lf 864792845495894168) (lf 1585320401323098192) (lf 3449251)) (node (lf 12953297041) (lf 1745097) (lf 9298226494919463764140) (lf 10469965852)) (node (lf 90067113590792198824411146) (lf 1504246261309030414) (lf 1139544861982818492) (lf 123157516910646))) (node (node (node (lf 113810124972175) (lf 16912449637) (lf 113810124972175) (lf 113810124972175)) (lf 102816619585683) (lf 1008925627771322520) (lf 3539279)) (node (lf 50031738707979) (lf 1548349) (lf 893029) (lf 102264245534736)) (node (lf 1400995) (lf 7047028807) (lf 7852679219) (lf 131951999451166)) (node (lf 1417261) (lf 62128917192781) (lf 3547567) (lf 131953878499386))))) (node (node (node (node (node (lf 286727) (lf 13087801408) (lf 286727) (lf 286727)) (lf 7315365933) (lf 123709085573325) (lf 3375385)) (node (node (lf 96217938911367) (lf 133057014022256) (lf 96217938911367) (lf 96217938911367)) (lf 8929043885775664726162) (lf 1558296054712582170) (lf 3211609)) (node (lf 120407060603019) (lf 68723570860085) (lf 2007269) (lf 119856431841296)) (node (lf 1384611) (lf 5973286921) (lf 134706483585203) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 1876035) (lf 13355786375) (lf 13355786375)) (lf 97318524477583) (lf 1728595) (lf 3162407)) (node (lf 5570256915) (lf 16443187381) (lf 68725987057741) (lf 3195235)) (node (lf 10478164998020038557708) (lf 139100905906333) (lf 1925227) (lf 13087473688)) (node (lf 100617059360903) (lf 120410282221707) (lf 1135041811574325428) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 15369617486) (lf 11476770955) (lf 11476770955)) (lf 35737416572945) (lf 6241820693) (lf 3473723)) (node (lf 1302681) (lf 66524279136281) (lf 123709890863261) (lf 3457393)) (node (lf 12953313437) (lf 811075) (lf 68726792478797) (lf 102265050841116)) (node (lf 11342766217) (lf 14832738507) (lf 1711436585662906428) (lf 128654538260526))) (node (node (node (lf 43433863553039) (lf 131956428636256) (lf 43433863553039) (lf 43433863553039)) (lf 132503030800529) (lf 66526426865689) (lf 3293509)) (node (lf 14563877013) (lf 1414163272303001626) (lf 15101305049) (lf 3416479)) (node (lf 15101075609) (lf 1026937276964864194) (lf 1657386792527921200) (lf 100066161770526)) (node (lf 102815948431499) (lf 114363102478478) (lf 1974465) (lf 133053121708086)))) (node (node (node (node (lf 1204359) (lf 15369502784) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 132505178595529) (lf 3391773)) (node (node (lf 6420178585566483398790) (lf 138554706460786) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094107701) (lf 120960977617050) (lf 3490139)) (node (lf 102815008776331) (lf 68723839311917) (lf 15571108006) (lf 133050571571216)) (node (lf 1482921) (lf 15638012103) (lf 134156727763122) (lf 12886237248))) (node (node (node (lf 1368199) (lf 15705071722) (lf 1368199) (lf 1368199)) (lf 96768768688270) (lf 133605361361107) (lf 3326251)) (node (lf 1466515) (lf 3825655847) (lf 123709890978005) (lf 3211625)) (node (lf 14832345229) (lf 175926223011896) (lf 1630362445917470762) (lf 10201374744)) (node (lf 6715398561535624495238) (lf 129206509461643) (lf 205616728391734) (lf 1335416))) (node (node (node (lf 13624270987) (lf 13825409102) (lf 13624270987) (lf 13624270987)) (lf 106114751783085) (lf 14295916693) (lf 3350935)) (node (lf 1302675) (lf 66524279021593) (lf 9298167940976811344076) (lf 3309941)) (node (lf 15100797081) (lf 1859779) (lf 110016824868412175078228012) (lf 113260167282716)) (node (lf 15637881001) (lf 15906513101) (lf 16980549821) (lf 138550143057966))) (node (node (node (lf 87420906365067) (lf 15705350250) (lf 87420906365067) (lf 87420906365067)) (lf 32439150206995) (lf 66526426767385) (lf 3342663)) (node (lf 50031738724379) (lf 103916399648923) (lf 1843409) (lf 3383707)) (node (lf 1008911880251703440) (lf 1646791) (lf 16175177905) (lf 13087522846)) (node (lf 129205167055019) (lf 53331750412365) (lf 3195139) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 12885884992) (lf 1335435) (lf 1335435)) (lf 15906218125) (lf 132505178595473) (lf 3473695)) (node (lf 1187857) (lf 7852236853) (lf 1810525) (lf 3375457)) (node (lf 120409073868939) (lf 106115557187757) (lf 1908841) (lf 86871619387416)) (node (lf 1876149) (lf 15638012041) (lf 68727329415253) (lf 13825761358))) (node (node (node (lf 22541666230281) (lf 16241942642) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 16309182611) (lf 3506479)) (node (lf 14161436819) (lf 12416639143) (lf 139103053766869) (lf 3391851)) (node (lf 19193389082) (lf 12953559217) (lf 129758144512202) (lf 133051108442136)) (node (lf 7046766631) (lf 8634004080183119200394) (lf 8121032793) (lf 105564793733166))) (node (node (node (lf 7453250302387237781643) (lf 15369715802) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524493969) (lf 16443482325) (lf 3473729)) (node (lf 1499295) (lf 106115288719529) (lf 9298154428528259072156) (lf 3277175)) (node (lf 10537345169) (lf 1679555) (lf 139104127639757) (lf 128653330300956)) (node (lf 32438747504683) (lf 1695823) (lf 139104664527069) (lf 13087719478))) (node (node (node (lf 96216999387271) (lf 16242221170) (lf 96216999387271) (lf 96216999387271)) (lf 133602945179827) (lf 15101272265) (lf 3408207)) (node (lf 50029859659787) (lf 103366643826842) (lf 8929278099347788546210) (lf 10939924496)) (node (lf 417827) (lf 13893165191) (lf 16174948529) (lf 10604027934)) (node (lf 8633859947400709554314) (lf 62128917192783) (lf 3350935) (lf 123157785346106)))) (node (node (node (node (lf 873787397950750854) (lf 14630469699) (lf 873787397950750854) (lf 873787397950750854)) (lf 1360113478899417102) (lf 8265082710607389065360) (lf 3195173)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 53332555816989) (lf 3490145)) (node (lf 1286173) (lf 103916399599773) (lf 16175145161) (lf 100065759117336)) (node (lf 100617059377319) (lf 120410416455883) (lf 139104664576213) (lf 1876003))) (node (node (node (lf 1812062219) (lf 16913031292) (lf 1812062219) (lf 1812062219)) (lf 35737416622097) (lf 7852433491) (lf 3391797)) (node (lf 954862087250813074) (lf 35737953558581) (lf 139103053766813) (lf 3244397)) (node (lf 10671579279) (lf 1597507) (lf 1941613) (lf 10469269532)) (node (lf 7046897705) (lf 6241755211) (lf 66527500640313) (lf 119858445107246))) (node (node (node (lf 774704907479523466) (lf 14630715482) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030849681) (lf 1728711) (lf 3178821)) (node (lf 1261038683667202056) (lf 864792845361676440) (lf 193520556802136) (lf 3187075)) (node (lf 15100780689) (lf 1876169) (lf 9298240007367613317292) (lf 138548935098396)) (node (lf 90068884532266470469812234) (lf 1504245711217672206) (lf 2072817) (lf 12214640694))) (node (node (node (lf 113811198713999) (lf 16913309820) (lf 113811198713999) (lf 113811198713999)) (lf 133603213631667) (lf 1794139) (lf 3162451)) (node (lf 102815008792731) (lf 35738222026805) (lf 958565) (lf 105562780467216)) (node (lf 1466531) (lf 5973352521) (lf 64329148424243) (lf 133051511095326)) (node (lf 4094009387) (lf 53331750395921) (lf 3383707) (lf 133053390143546))))) (node (node (node (node (node (lf 548871) (lf 113262583201856) (lf 548871) (lf 548871)) (lf 11879686315) (lf 132505178595533) (lf 3424537)) (node (node (lf 113810124955783) (lf 16107110512) (lf 113810124955783) (lf 113810124955783)) (lf 8929061900174174208146) (lf 1558295504352788506) (lf 3359067)) (node (lf 120409073885339) (lf 68723570860077) (lf 15638225095) (lf 123154966773776)) (node (lf 1417379) (lf 99135754527527676485877768) (lf 133605898215603) (lf 12214255651))) (node (node (node (lf 1171591) (lf 1597541) (lf 1171591) (lf 1171591)) (lf 792729753094504590) (lf 12470512450370236071954) (lf 3211559)) (node (lf 5570453523) (lf 16443220149) (lf 68725987057693) (lf 3309923)) (node (lf 12684861595) (lf 9298023808193998979228) (lf 59930565173291) (lf 113259898847256)) (node (lf 12282355879) (lf 129206375243915) (lf 991347) (lf 16241279011))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 62126769446953) (lf 14564368595) (lf 3506491)) (node (lf 1253511) (lf 35737953542169) (lf 139103322218653) (lf 3482023)) (node (lf 15100797085) (lf 1630403) (lf 68726792478765) (lf 105563585773596)) (node (lf 15637749927) (lf 15906480331) (lf 1711436585126035516) (lf 131953073193006))) (node (node (node (lf 43432789794823) (lf 133055940280416) (lf 43432789794823) (lf 43432789794823)) (lf 132504104607889) (lf 66526963769417) (lf 3342661)) (node (lf 1269787) (lf 1414163272302936090) (lf 1843421) (lf 3473789)) (node (lf 864778000343957648) (lf 1630279) (lf 1657386792527724592) (lf 102265185058846)) (node (lf 129205167038635) (lf 114363102445710) (lf 1843393) (lf 12214796342)))) (node (node (node (node (lf 1335431) (lf 128655746220096) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 114912858284177) (lf 3359007)) (node (node (lf 7600770206283894702214) (lf 16912449656) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3825639445) (lf 120960977551514) (lf 3539291)) (node (lf 120407194820747) (lf 68723839311901) (lf 127558517047462) (lf 9664659472)) (node (lf 1876137) (lf 14564335817) (lf 133605831098546) (lf 1335363))) (node (node (node (lf 1630343) (lf 16107044931) (lf 1630343) (lf 1630343)) (lf 96768768655502) (lf 133604958691475) (lf 3359023)) (node (lf 1728659) (lf 3691405351) (lf 123709890977997) (lf 3309929)) (node (lf 14832607389) (lf 175926223011888) (lf 1630362445917274154) (lf 15369175064)) (node (lf 1384489) (lf 129207314768011) (lf 8121131113) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 138552290541646) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 14832836821) (lf 3375425)) (node (lf 1499283) (lf 94300641405253634983526424) (lf 8265136760400524181660) (lf 3342709)) (node (lf 12953313425) (lf 696393) (lf 139104396091627) (lf 119857237147676)) (node (lf 15637749897) (lf 15906611405) (lf 16980484317) (lf 102266795671606))) (node (node (node (lf 96216999387275) (lf 16107044965) (lf 96216999387275) (lf 96216999387275)) (lf 63225878454323) (lf 12691900403601361141784) (lf 3424585)) (node (lf 32437673615379) (lf 103916399583387) (lf 1859683) (lf 83572547584016)) (node (lf 1008911880117485712) (lf 13490512007) (lf 16175145169) (lf 113260301500446)) (node (lf 129204361715851) (lf 62127843434573) (lf 3260675) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 138551351017536) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 132505178579089) (lf 3490079)) (node (lf 10035389090457605750792) (lf 93091568025198314593337364) (lf 53332555817045) (lf 3408225)) (node (lf 6862900449933387776138) (lf 106115557187741) (lf 66528037642313) (lf 10200834072)) (node (lf 1026919682631073954) (lf 1663051) (lf 68727597867093) (lf 14630469667))) (node (node (node (lf 40133852274697) (lf 983107) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688749) (lf 133605361344659) (lf 3522863)) (node (lf 15944596496403) (lf 12282388647) (lf 121510733455517) (lf 3457387)) (node (lf 157232243359758) (lf 1581245) (lf 129758144512170) (lf 10201530392)) (node (lf 3825606697) (lf 8634058123378647646346) (lf 8121032761) (lf 11677491246))) (node (node (node (lf 9887797121270329483274) (lf 128657491050586) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849705) (lf 16443416725) (lf 3506497)) (node (lf 1499271) (lf 106115288719513) (lf 9298167940976408625308) (lf 3309943)) (node (lf 12953297049) (lf 1745091) (lf 139104127639725) (lf 131951865233436)) (node (lf 58827831877675) (lf 1504246261309063238) (lf 139104664395965) (lf 113261912113206))) (node (node (node (lf 113809185431687) (lf 983141) (lf 113809185431687) (lf 113809185431687)) (lf 133603213615283) (lf 15101272217) (lf 3457359)) (node (lf 50031738740763) (lf 103366643761306) (lf 827491) (lf 95667175669776)) (node (lf 811043) (lf 1630343) (lf 1085497268139327664) (lf 15369224222)) (node (lf 8633913990596238000266) (lf 53331750412305) (lf 3482023) (lf 15369453626)))) (node (node (node (node (lf 1006706695) (lf 14631329882) (lf 1006706695) (lf 1006706695)) (lf 1360113478899384334) (lf 8855446076609906966672) (lf 3260709)) (node (lf 1204243) (lf 16443154611) (lf 68725718605909) (lf 3514795)) (node (lf 51131384569877) (lf 139100906021037) (lf 16175145129) (lf 102264782405656)) (node (lf 11745435815) (lf 129206509478091) (lf 139104664576181) (lf 1335397))) (node (node (node (lf 2885902347) (lf 119860592590926) (lf 2885902347) (lf 2885902347)) (lf 62126769446959) (lf 6241853525) (lf 3211577)) (node (lf 12282175635) (lf 35737953558569) (lf 139103322218709) (lf 3285391)) (node (lf 10671579279) (lf 581699) (lf 68727060930667) (lf 10940022812)) (node (lf 7046766601) (lf 5436448781) (lf 2072701) (lf 123156980039726))) (node (node (node (lf 1171471) (lf 138553095848026) (lf 1171471) (lf 1171471)) (lf 132504104607917) (lf 14497235142) (lf 3195205)) (node (lf 1261056277933662228) (lf 1531963) (lf 193520556802128) (lf 3219847)) (node (lf 15101075613) (lf 1745101) (lf 1974385) (lf 10603487262)) (node (lf 102816082665643) (lf 113813078204559) (lf 2072801) (lf 15369420854))) (node (node (node (lf 96217938911371) (lf 131957099724906) (lf 96217938911371) (lf 96217938911371)) (lf 133602945163411) (lf 51133398212635) (lf 3277139)) (node (lf 102814874558611) (lf 35738222026797) (lf 1876195) (lf 9664225296)) (node (lf 1859747) (lf 7047094345) (lf 7718330419) (lf 10604183582)) (node (lf 7315234859) (lf 62128917192777) (lf 3244301) (lf 12483231802))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119859653066816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 114912858316945) (lf 3490073)) (node (node (lf 113811198697607) (lf 138554572243056) (lf 113811198697607) (lf 113811198697607)) (lf 3825639475) (lf 120960977617098) (lf 3391835)) (node (lf 102815008776339) (lf 68723570860061) (lf 15235342503) (lf 128652524994576)) (node (lf 1482915) (lf 14027399367) (lf 134156727894226) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 1876163) (lf 11208351879) (lf 11208351879)) (lf 96768768688294) (lf 14698586323) (lf 3309863)) (node (lf 12013707411) (lf 1499191) (lf 68725718491165) (lf 3342691)) (node (lf 14832345243) (lf 1581121) (lf 59930564976683) (lf 119856968712216)) (node (lf 11745419399) (lf 129207314800843) (lf 991287) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 131955220676686) (lf 10403045515) (lf 10403045515)) (lf 62125695639569) (lf 14832804051) (lf 3522875)) (node (lf 1499289) (lf 66524816023593) (lf 139103053717661) (lf 3506545)) (node (lf 10671562897) (lf 1663171) (lf 68727060930637) (lf 10469531676)) (node (lf 12416589993) (lf 13758980237) (lf 16980549869) (lf 133052584837166))) (node (node (node (lf 43433863536647) (lf 15033368672) (lf 43433863536647) (lf 43433863536647)) (lf 8855301943827363070096) (lf 53332287234073) (lf 3162439)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 15101272273) (lf 3506557)) (node (lf 1008911880251736216) (lf 1468213065706651654) (lf 1657386792259289136) (lf 105563719991326)) (node (lf 129204227498123) (lf 113813011087502) (lf 138554573062336) (lf 138550679928886)))) (node (node (node (node (lf 1597575) (lf 131954281152576) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 132506252353743) (lf 3408159)) (node (lf 7600842271574581174410) (lf 7852204085) (lf 990912328639266970) (lf 3244381)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 15570878630) (lf 138548129792016)) (node (lf 1482925) (lf 15638077641) (lf 2007157) (lf 1597603))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 16309248211) (lf 3408175)) (node (lf 12013756563) (lf 101717107957927) (lf 139103322218715) (lf 3342697)) (node (lf 8117414155484147122316) (lf 175926222979120) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 3288670247) (lf 8634058124478226456770) (lf 8121131097) (lf 100067235512366))) (node (node (node (lf 13624369291) (lf 123159932829786) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 16443449557) (lf 3408193)) (node (lf 12282224775) (lf 106115288719541) (lf 9298167940976811344028) (lf 3162487)) (node (lf 15100797073) (lf 11953940565911115726914) (lf 132507057873101) (lf 123155772080156)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 16980484285) (lf 105565330604086))) (node (node (node (lf 113809185431691) (lf 16108003440) (lf 113809185431691) (lf 113809185431691)) (lf 92487031301390908245950482) (lf 15101272277) (lf 3162443)) (node (lf 50029859659795) (lf 102816351084699) (lf 13060808269526108487714) (lf 85771570872336)) (node (lf 319523) (lf 1695943) (lf 16175145137) (lf 119857371365406)) (node (lf 129205167022219) (lf 53331750412361) (lf 3293443) (lf 113262180548666)))) (node (node (node (node (lf 1335443) (lf 13825065027) (lf 1335443) (lf 1335443)) (lf 26941189349391) (lf 132506252353737) (lf 3522847)) (node (lf 10035389090457605734408) (lf 12416622771) (lf 53332555817037) (lf 3440993)) (node (lf 8043492070650799079562) (lf 103916399665309) (lf 66528037642281) (lf 10939990040)) (node (lf 1368103) (lf 58829979639883) (lf 68727597867061) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 1597560) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416622121) (lf 8929206032956583854226) (lf 3162419)) (node (lf 29139004497941) (lf 101167352135846) (lf 139103053766861) (lf 3506539)) (node (lf 19193389070) (lf 1581241) (lf 129758144315562) (lf 138548666662936)) (node (lf 3288670217) (lf 8634058124478159274122) (lf 8120901689) (lf 13087653934))) (node (node (node (lf 9887797121271134789642) (lf 131956025983066) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106114751783057) (lf 1777875) (lf 3522881)) (node (lf 819742003801768070) (lf 864792845495992472) (lf 1843297) (lf 3342711)) (node (lf 15100780697) (lf 1679561) (lf 8855504637150434525356) (lf 133051376877596)) (node (lf 58827831894059) (lf 1504246261309063182) (lf 139104127525053) (lf 119858981978166))) (node (node (node (lf 96217938927759) (lf 1876088) (lf 96217938927759) (lf 96217938927759)) (lf 133602810945683) (lf 14564270233) (lf 3490127)) (node (lf 50031738707987) (lf 102816283967642) (lf 860261) (lf 100065222246416)) (node (lf 1368227) (lf 1646665) (lf 1990771) (lf 128653464518686)) (node (lf 8633913991695749628042) (lf 62127843434513) (lf 3514795) (lf 128655343566906)))) (node (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 1360112928808026126) (lf 8855446076609906933904) (lf 3309861)) (node (lf 1812111379) (lf 12685090997) (lf 68725718605853) (lf 3539297)) (node (lf 10478164998020038606868) (lf 139100906021021) (lf 15638012073) (lf 105563317338136)) (node (lf 12282306727) (lf 113813212455051) (lf 134706483601589) (lf 15704809578))) (node (node (node (lf 9597722763) (lf 123159127523406) (lf 9597722763) (lf 9597722763)) (lf 62125695688721) (lf 7852466261) (lf 3359035)) (node (lf 1253523) (lf 35737953558553) (lf 123709890928797) (lf 3375473)) (node (lf 10671595673) (lf 614467) (lf 62129722712141) (lf 95667980976156)) (node (lf 11879653543) (lf 7315628109) (lf 1711436585663037532) (lf 11677769774))) (node (node (node (lf 25840603766799) (lf 15369764960) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833297) (lf 1777753) (lf 3227973)) (node (lf 1261056277933662216) (lf 33539064422427) (lf 193520556769360) (lf 3375485)) (node (lf 12953264273) (lf 1876173) (lf 62129454063665) (lf 10940039198)) (node (lf 96218878664843) (lf 114363102478534) (lf 2072769) (lf 128655075131446))) (node (node (node (lf 113810124955787) (lf 15704457322) (lf 113810124955787) (lf 113810124955787)) (lf 133603213598867) (lf 1558296054712647754) (lf 3293523)) (node (lf 120407060603027) (lf 35738222026781) (lf 1908965) (lf 13087408144)) (node (lf 434217) (lf 5436416009) (lf 134706483716307) (lf 138549069316126)) (node (lf 4094042157) (lf 53331750363153) (lf 3457297) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ef2447c42f08b9 0x1eca448c705047e 0x1bea449c23f0492 0x224e44986f5047a) (w 0xd8a44ac3f307a9 0x1bac3064897871a 0x193244dc64d1133 0x226c196489d8dd6)) (q (w 0x218c2348730913f 0x3d409948a1910a 0x216c3be87fd1147 0x229e024808a914b) (w 0x195a454c0a905e5 0x22b619788ab8bf2 0x185419785f70ca9 0x22c607a87f2915f))) (q (q (w 0x1422459c38d08f1 0x11dc1b148b589e2 0x22e6375862c916f 0x4dc45dc8990d25) (w 0x137a45fc4df117b 0x1bac31f48c19176 0x1de420086f08c7f 0x198c348861e9187)) (q (w 0x231e1a788c58302 0x18b2464c8c10265 0xe9c243462d913a 0x23360e285209197) (w 0xf92467c42f090d 0xf0444b48d1804a 0x1afa46ac3e511a7 0x10341b148d78dd6)))) (q (q (q (w 0x13c429948d9880e 0x185e2fc861691b7 0x152c32f86d10d75 0x1a74300454b869e) (w 0x7ac11746018d8e 0x23760e882f48d77 0xcba46fc8b90d7d 0x1b1430948e1847a)) (q (w 0x13c429a48e38c62 0x239e20084de91cb 0xf9a474c0f50269 0x72c15b48d591aa) (w 0x86a475c19f0a1e 0x16ec2b348ed83ae 0x1a4c35f832f09be 0x69c28745bb8c9a))) (q (q (w 0x5ec13f801a91df 0x23ce20883e491e3 0x23d62d284f110b1 0x186431bc6db0c6d) (w 0xca247bc18104de 0xa8c2d148f98602 0x165c18185c091f7 0x8e428b856291fb)) (q (w 0x8ac025853691ff 0x240e47181349203 0x1932482c2970501 0x18c410e49078c7e) (w 0x4dc30989098bea 0x24360d2850a9217 0xcb4487c89b026d 0x1b8437186949223))))) (q (q (q (q (w 0xbca48ac4dd1227 0x1f400d4917863e 0x24663d787d30f0e 0x195448dc69d0d35) (w 0x19d248fc4dd123b 0x1a7433b46758d8a 0x1372490c6330cef 0x1b8c32749239176)) (q (w 0x1a6c26e49258dc2 0x195419649278bee 0x6a494c69b0bee 0x1a12495c0ff0206) (w 0x24be349892d8dd6 0x183c498c6e30c81 0x1e2449587f09267 0x1e5c00d492b8fda))) (q (q (w 0x3f40808797903a 0x1b7a495c92b020a 0x20ec00d4935925a 0x1e2c00d49378f5a) (w 0x208400d478b9006 0x1e2400d47998f32 0x10241b147898fda 0x24ee1b783de9273)) (q (w 0xd8a49cc4ad1271 0x123225ec4c1097a 0x24fe25b893d8736 0x18c245bc471116d) (w 0x242432946318bea 0x250620183629213 0x250e00a80190229 0x25161a38349090d)))) (q (q (q (w 0x18324a3c26905c5 0x17e4364460d91ae 0x1f5232bc6570ace 0x6a4a4c84b0b4e) (w 0x18d23c3c7d30f0e 0x77c11546358bf2 0x253625b83629297 0x18524a7c6e30dc1)) (q (w 0x1b7430d45f78bee 0xd3a30ac1810c7a 0x1eb40ca463d8cb6 0x169c3be47ad90f6) (w 0x17cc31049518ec6 0xa3446245f38302 0x140c2c4428d869e 0x134178462189fa))) (q (q (w 0x12417b48c585e6 0x87445c869292a7 0x255e1b7880492ab 0x256640985a51021) (w 0x256e3e785a71025 0x1f644aec5a710cd 0x2586057801a92bf 0x8b24b1c9090659)) (q (w 0x1bac3384965834a 0x1a1a4b4c69312cf 0x13c42c6496b8dc6 0x25be1b783e492db) (w 0xf644b8c6750c25 0x67428e850e92e7 0xf7c025808a92eb 0xea4243497787ca)))))) (q (q (q (q (q (w 0x25ee0d2850e92f3 0x1d6a4bec1a5045d 0x1f2a4bfc30105fe 0x14424c0c73f061a) (w 0x4da4c1c3450696 0x18541664985915e 0x1edc00d42cd90ea 0x1e4c00d46158f06)) (q (w 0x140c2c347939032 0x7a4115498789fa 0xbc24c5c0811313 0x10824c6c31104e2) (w 0xf941f3838d0782 0x26462fa86c2931f 0x1d3c434849f109d 0x14041e5855a9327))) (q (q (w 0xd641ae8420932b 0x266637586b0932f 0xb924cdc37307c9 0xb5a4cec30703ae) (w 0xcba16bc2d90316 0x237c2b142d99212 0x158c46b86b0933f 0x227435849a18a56)) (q (w 0x268e492832a8d63 0x15624d2c9990dbd 0x1b6c2f449a78a02 0x60400386190bd3) (w 0x86c316832c9353 0x26b610281f49357 0x190632086e30c5d 0x26be15f82c10e69)))) (q (q (q (w 0xcac483c90705c9 0x1ff40eb87c89363 0x1ebc16087b29367 0x26de087848a936b) (w 0x191a4dcc40b06c5 0x18fc36f45f98bf2 0x13402785388c8f 0x26f61d383e69377)) (q (w 0x26fe024804b0a71 0x19c24e0c54d0a69 0x17d432948d791ae 0x270e19785f58d86) (w 0xb0441b49c58aca 0x12cc4a642c19006 0x12424e3c487129b 0x122a4e4c1110862))) (q (q (w 0x1b1435a49cb8222 0x8aa321c643139b 0x8aa4e7c2070416 0x190c17249d1837e) (w 0x1b8c35946438a5a 0x237e46f821a8d67 0x274e1a383490921 0x19ee32d86db0cf5)) (q (w 0xe6432d86db0cdd 0x12ac49c4399869e 0x1f1411d87088cdf 0x171249cc215047a) (w 0x13ac1f249d58a7a 0x2766161881293af 0x12424edc2a305b5 0x14f42b249dd885e))))) (q (q (q (q (w 0x267e4cf821c93bf 0xd8a4f0c36f07cd 0xc1c3a249e3895a 0x279e226836293cb) (w 0x99a4f4c36907bd 0x11cc1b149eb831e 0x62416d49ed88de 0x27c6223836293df)) (q (w 0x142a4f9c4ab13c5 0x10244a049f58356 0x27de04483e69283 0x6a4fcc40f07bd) (w 0x171238bc7230e2e 0x196a2fdc5fb0dbe 0xc41a780070bd2 0x37c05c80b5006a))) (q (q (w 0xa942d140b581ba 0x60c00d40b98baa 0x175613d82f68307 0x13422f4c92909b5) (w 0xf9a267c4cf06ba 0x1a7436344d1809e 0x24a622985868cb7 0xf7a4fdc42b0916)) (q (w 0x22ec26d49fd874e 0x124c500c13313ff 0x10bc4ee848701ca 0x12441e1848a9407) (w 0x281e13d858c940b 0x37a504c6e30c1d 0x143a019c0330596 0xb92165c38f070e)))) (q (q (q (w 0x13c1d94a0b9266 0xcaa506c48b090e 0x160c2d04a0f861a 0xf342ac4583853a) (w 0x16862fd86848ab3 0x25a426c45fb88fe 0x14a2508c3f307ae 0x28243434a138a7a)) (q (w 0x3d424188a30d0f 0xe5c07484829413 0xbd402883b2942b 0x285e0828a050922) (w 0x11fc35a86c50d11 0xbc235ac3970a5e 0x4d250cc29d054a 0x39c0994a1b9182))) (q (q (w 0x287e24c8482943b 0xc924e8c9d1045d 0x25da510c5e50bba 0xf8a511c3e5004e) (w 0x136a512c04f008e 0x9ec3d84a27925e 0x28ae2a985329453 0x162232dc65b0d35)) (q (w 0x1544290469b84f6 0xf52516c59f032a 0x1cfa517c4df12d2 0xfcc2b04a318936) (w 0x28d60f785d49467 0x67c51bc51d0a15 0x28ee1f784de9473 0x136a51ec46909b5))))))) (q (q (q (q (q (q (w 0x1b843718a3f8d2a 0x290e24c85bf1483 0x1582522c5a70f5d 0xd3a523c4db0cb6) (w 0x68451b46658cca 0x142a0d0c1950ab6 0x28b451bc509005e 0x167c2cd81a10312)) (q (w 0x6861ae84f10b0e 0x1712524c0c70e31 0x7bc4784925924a 0x1a7c4558a0e9497) (w 0x293e016845c949b 0x29461f1802907bd 0x294e1b8802507cd 0xa02526ca4d09b5))) (q (q (w 0x292c2ad81951472 0x291251cc4f10412 0x65428e850b033e 0x19cc44a87c50aa2) (w 0x12642df86e10dc6 0x1b8629d87c10f06 0x28b428582b50355 0x17842ad4a2d89e2)) (q (w 0x1b843de8a2d0312 0x1ee451c8539072a 0x11741b2836f0156 0x1f040d0835d0f6e) (w 0x113c2cf858f0f06 0x166c3e587c90b1a 0x1b863dd84f10b0e 0x27ec243804f12c1)))) (q (q (q (w 0x161c2c684530dc2 0x1f043c184f10342 0xfcc26e41a18f6e 0x258645d81348dc3) (w 0x168a516c3f30ac9 0x28e62c3858d053a 0xd8c2a98a5589e2 0x6863db87c10342)) (q (w 0x137a48ac9150b89 0x158436186c50d32 0x295e0b087188d87 0x142a52cc2d3056d) (w 0x10a41b14a5b833e 0x197e32f834e94bb 0x16fa52fca2708fd 0x116c2884a618b5a))) (q (q (w 0x29961b9851094c7 0x233628488cd0a21 0x1702533c5130ac1 0x116c0d04a698b62) (w 0x29ae3e084f1119a 0x1f04535854f14b9 0xb9a0d0c1a10f6e 0x56c37a4a5d81ea)) (q (w 0x29b607a848294d7 0x1174537c0c708f1 0x198e331834e94e3 0xcaa539c4ed0b0d) (w 0x2fc38c4a758592 0x25a426e4a7788d2 0xfd40308a7987ae 0x19ee33d834e94f7))))) (q (q (q (q (w 0x1242345c69d0d15 0x124c26e4a7d8226 0x1a1644e868494ff 0xec244eca0f0e7d) (w 0x2a0629a853300a2 0x1ecc4da82c91491 0x2a0e1f48566936b 0x6a542c31505e5)) (q (w 0x122c543c0af149e 0x27d2544c0510762 0x7c413e81890a42 0x2a241b988f10036) (w 0xd742278453119a 0x27d6028858d0b0e 0x2a26174820703e1 0x1f043c185e113e9))) (q (q (w 0x177451c49f58f6e 0x13c429987c113ea 0x27ea4fac1a111ca 0x16343db8783150e) (w 0x1edc1d88587089e 0x11724fdc35d00a2 0x113c4fd8a8786de 0x13c4299858711ca)) (q (w 0x4bc51849fb8342 0x29dc05780a709b2 0x1bac34983750036 0x23341b288950ce2) (w 0x1edc3e087830f92 0x2a243dc87c507e6 0x170a053c7830b1a 0x176c51c46718c8e)))) (q (q (q (w 0xe741e387bb014e 0x27ec1b183a10786 0x1edc3e089f50f7a 0x13c42998051072a) (w 0x4d2053c1a111ca 0xafc19746eb80c2 0x1844b981348f07 0xa160bd828492e7)) (q (w 0x13ca0d5c1770355 0x5ec14144f382fa 0x10de1a484368507 0x7d20f8c17903e1) (w 0x5e40f941f582f2 0xec61a383b083e7 0x23ea140c17b0501 0x140c2d148fb8a06))) (q (q (w 0x7de0bc81f68b47 0x155a1dac3470769 0xd1c1d945578a02 0xebe1a383ae8767) (w 0x234a1dbc347076d 0x13fc29048d3868e 0x156e280855a8a43 0x26b2482c17b1209)) (q (w 0x140c2c149ad82f2 0x2e622980b88b07 0x76a1b3c33d06cd 0x13dc28c41db82e2) (w 0x166627d85988a33 0x1092137c17304dd 0x5c40ec44258682 0x6660b7819883b3)))))) (q (q (q (q (q (w 0x23da277c17509dd 0x1ea416648f782e6 0x17be2f78006859b 0x1a2f8c5f1000d) (w 0x17b400345eb8bd6 0x17b630c8180800f 0x60230cc61b0301 0x187c0c0461b8c3a)) (q (w 0xa5631d82948303 0xd3a30ec65d069d 0x19b41c2434f8cc2 0x187e36985aa870b) (w 0x16aa31dc6d50b55 0x1b3c2d5465d8dae 0x182e371860a8b57 0x181214ac6e30529))) (q (q (w 0x1b641c246058db2 0x17fe36285fe870b 0x1822303c69d0c0d 0x1b6c35046098cb2) (w 0x198636d86668cb3 0x18a2311c6db0c45 0x1b6c2d546298db6 0x199e36e86a28b57)) (q (w 0x18622f5c6dd0bd5 0x1b7430e46198dba 0x197e368865e8c3b 0x186a003c6bd000d) (w 0x1af41a7461b8d7a 0x19b6348867e869f 0x198a2f7c6910bdd 0x192c31546638d22)))) (q (q (q (w 0x17c632585f08c57 0x6a0bbc1770035 0x5f400d4187830e 0x5e60bc801a82fb) (w 0x6a0bdc17b0035 0x1e3400d4185830a 0x19fe3ce801a8c97 0x6a348c75f0035)) (q (w 0x1e8c00d469d8f4e 0x1a8e39e801a8d43 0x6a35ec7ab0035 0x1bcc00d46c58f3e) (w 0x3600681948037 0x652009c0130329 0x1e3c0ca4017802e 0x13d41a184ee832b))) (q (q (w 0x13ce27e84f289df 0x2e22c1c4490b05 0xd2c0be40b98a06 0x192e19d864a82fb) (w 0x65233fc8250cfd 0x1dac3484195904e 0x1a76419869c8d23 0x1a8a350c82f0d41)) (q (w 0x20dc35e46a38e92 0x1b1641586c48d7b 0x233200dc6ff0035 0xec40bc85e106e6) (w 0x1441b1842b085a 0x1b3e0d48280885b 0x1b46059837502f5 0x142c058802f02ed))))) (q (q (q (q (w 0xa9429081f105e6 0x16242d1818b031e 0x17742f088cd0da2 0x1f043db842d06ba) (w 0x14cc4728051014e 0xb8a216c1a109e2 0x34c3d746d39262 0x1b5e30b88a28dab)) (q (w 0x170236cc2b11209 0x5ea36dc2e30c8e 0xcaa36ec013001a 0xb2419746e385fe) (w 0x1bfe02681f28de7 0xbdc179820703e5 0x1cf600880b103e7 0x15923afc2df0a59))) (q (q (w 0x183a3c6c32d0bea 0x111c49446d38da6 0x1624224858c8f1f 0x1e764b881348893) (w 0x12c1da479f87b6 0x12123d1c3e507be 0x269450947a78d0e 0x260427683970b8a)) (q (w 0x12ac25f878f0f76 0x1eae3e5853d0926 0xfdc37a815b1139 0x1adc455867707aa) (w 0x17843e28a130d72 0x1ecc3e185dd0f96 0x20963e485e5136a 0x1d8407a83010db5)))) (q (q (q (w 0x1ebc50380d30f62 0x161c134858f0b4e 0xd9441284ed0892 0x28343dd839708ba) (w 0x1eac3e5853d0f92 0x1ecc2f087c50f72 0x1f041b185dd0bca 0x11bc21687c30f6e)) (q (w 0x1edc3e083630852 0x1eae18585f28db7 0xcb2412c46f150d 0x2092415c8931302) (w 0x1f041b186db0852 0x24d424146db8f6e 0xc1c24f80eb0b8a 0x22761b288cc904b))) (q (q (w 0x228c2d386d50ec1 0x241624f8a148dab 0x2852494c42314e5 0x1cfc4c0849f0b42) (w 0xfdc4e245a18b7a 0x1c6437a88930592 0x1bd63d9815702b6 0x53c45588930659)) (q (w 0x127c2e287610dd2 0x1bd439f89810b42 0x1ecc3e287c90a7a 0x10b43e185e50bc2) (w 0x26d450745a18b7a 0x127c2e286e91156 0x1ecc2de873f1302 0x288c28746f58f92)))))))) (q (q (q (q (q (q (q (w 0x26442b1836f0a26 0x224c164832f0ca6 0x1bd40ab815b0e32 0xcb237ac7c90f66) (w 0x1cfc4c0849f124a 0x1bd40a781451126 0x17843d987c50a7a 0x16843dc84030bca)) (q (w 0x16f421687c30db6 0x1bd60308a6a8b43 0xe541cb893b0f71 0x5c0068614924b) (w 0x108c2c549a58026 0x1e763ce83d6938b 0xfdc3ce49f580c2 0x17743e549fb80c2))) (q (q (w 0x17409a45a18b42 0x29ae29e88249463 0x1852539c6b30a51 0x1ec253bc0cd01aa) (w 0xcac39f8301020a 0x1ebc52482c9141e 0x14a435c85a71156 0x121c51c839509da)) (q (w 0x1f1429e842f140a 0x17742f087b30f96 0x1f0c3e087c90bca 0x1eec256835d085a) (w 0xf52216c6db0b42 0x16943e445a186ca 0x10b4524c7c70db7 0x29ce53986729513)))) (q (q (q (w 0x2a2e29e83970bf5 0x2a3637488ab0661 0x4cc547c89b0655 0x158446b83d49523) (w 0x2a56104855a9527 0x9c0bb4a978a72 0x2a6e02586149533 0x122c054804f0c29)) (q (w 0x231a54eca4f090e 0x15822a4c5490a8e 0x195c1974a9f8a7a 0x3a424f84808caf) (w 0x224c37987189543 0x56c0ae81570f66 0xd9c1a684248de7 0x28c2f8866b0d02))) (q (q (w 0x11fc24180210076 0x1f044d24681912a 0x19ee33d8424934b 0xd9a551c39708fd) (w 0xf5c44a8aa58042 0x17c43354aa787e6 0x13241b14aa98042 0x108c23f4aab898e)) (q (w 0x14cc1ca847e955b 0x2abe05384f10846 0x8433580a30be1 0x11fc241803d807a) (w 0x14b45088aa7112a 0x291c3e18515072e 0x1e043da853b0342 0x13bc539466b87e6))))) (q (q (q (q (w 0x198c33486a5154e 0x108c22e4a738c3a 0x225423f8aa786ca 0x117405684369563) (w 0xdac28d8508886f 0x13c41b585089567 0x2ade1ab8a80956b 0x1eba55cc3970f85)) (q (w 0x11a438c85a7018e 0x2aca55ec7c91577 0x2b060d08abf89e2 0x2b0e1ba81a90a21) (w 0x29c1d284330c2a 0x13c455f85331502 0x2a941ea43a58f6e 0x225401e8aa587ae))) (q (q (w 0x14b4508847f0906 0x144c45a87c3072e 0x19ac523837706d6 0xfcc3c087b50a76) (w 0x13c455b8aae807b 0x2842335c47b0f6e 0x19ac3e183970d02 0x259c4968999007a)) (q (w 0x1ed41f984d90d26 0x1f1c3e483d30f02 0xe9201ecabd0db6 0x246c26d43a59582) (w 0x1a062ca85be8cd7 0x2a92557c66b0d6d 0x19f43348425069a 0x8405180070bd6)))) (q (q (q (w 0xf5c241847f0076 0x1a4c4b3892d07aa 0x23743d8400789b2 0x170c180852f05f2) (w 0x28e43d987cb09da 0x26644a785e30bb6 0x10ec26d86930d2a 0x28c211867b0872)) (q (w 0x1f04241847f01ca 0x1f0c1cb87b50f7e 0x11ec3e387af074a 0x136c349892d07a6) (w 0xe5c00383ef07d6 0x169c3d783a50f86 0x1ed455e803d0f8a 0x11ec3e483d30f02))) (q (q (w 0x682003c6db0f8e 0x2a941cb87c3156a 0x144c28a861d0cd2 0x1ed43df853b0ac2) (w 0xd5c44e8894807b 0x13c42998a81072a 0x2a9455c80a387a6 0x1f243e087b7007a)) (q (w 0x19a43e283f308f6 0xf63da87bf0c3a 0x113c1d2c4290b0d 0xe962cd83a48877) (w 0x1c24c85db0f95 0x22d435f8a668cfb 0x29cc55287c312ce 0x187433483f30f8e)))))) (q (q (q (q (q (w 0x16223c0c7b50f7e 0x2376139889d8b3a 0x22d42aa851f134a 0x1e041cb87c309e2) (w 0x14ec3e3837706d6 0x29cc28a86c28f03 0x1e040d087c3072e 0x1f1c3da87bf0a76)) (q (w 0x1f2c24a84970db6 0x1ebc55e80070932 0x1f141f987c90b4e 0x264401e46c38cfa) (w 0x137c349869912ce 0xf63e283f306ee 0x1ecc17c89b50655 0x1efe2bf8a708f03))) (q (q (w 0x23343c085d90b36 0x1f0c1cb8a2f06ca 0x1a4c45589670146 0xf42ef84df0d3e) (w 0x19f43e283f30d86 0x1f2c55e85a70f5e 0x124c24b8499092a 0x11ec36d87c7000e)) (q (w 0x135c3e487c10f6e 0x197c34784a8800f 0x10bc55f80a6807b 0x153c1d085328147) (w 0x19f61f984de8953 0x121c245804f14ed 0x16943d787c7085e 0x1eec24987c90b4e)))) (q (q (q (w 0xeec294468f800e 0x10bc54e46c3877e 0x299e2f986ae936b 0x170a539c36b08b9) (w 0x285c3d84a419482 0x170c17c83011302 0x1ecc26d8695129e 0x16f421787b70bc6)) (q (w 0x247426d40a38146 0x1ecc1808a178656 0x162c13d87b10bc6 0x1ebc051858f0b62) (w 0x16943e3842f0b4e 0x29541ac80a68147 0x29842b04a9d8f82 0x253c54e87c30a7a))) (q (q (w 0x136434c86951322 0x16f405187c507e6 0x1f1c217868f07a6 0x1c3dd87c90b4a) (w 0x22d41c8845c8147 0x29c2053c0a706d6 0xd5c1ae83950b42 0x16861e98a0d090e)) (q (w 0x3943d880510ba9 0x18540998a1d1406 0x1cfc06980cd0ec2 0x259c05385a10976) (w 0x136434f86930c2e 0x1f2c2ed87c507e6 0x1f1c21780d50146 0x1edc2d385a50f5e))))) (q (q (q (q (w 0x1c3dd84d70f92 0x1e3e48abb0d1e 0x28e08983ad0919 0x123e08983ad091d) (w 0x156a2d0c39507ad 0x14e40d0820906ae 0x142a0d0c4f111b6 0x168a347c5110716)) (q (w 0x129426d4ab5854a 0x236c1e18a80956f 0xa641414a8189e2 0x4ca141c2f705ea) (w 0x40417a4ab99246 0x251a562c1ef1583 0xe545564ac781ca 0x1cf20d0c1a1153a))) (q (q (w 0x20ac3d9473d8166 0x295c4c08a749057 0x156a415c7b31056 0x1bcc4154a5783ca) (w 0x14e452b85328de7 0xc4c0f282f49057 0x2a762a3856094af 0x2ab61ac836b086d)) (q (w 0x2a8409b86f50e7d 0x117421180d30ec2 0x24b42d387af06d6 0x1f14379864d1132) (w 0x1f244da85e10f76 0x292421684730f96 0x1ef427280070f7a 0x6843e146f5800e)))) (q (q (q (w 0x179437a41a18a7a 0xada37ac0070f7a 0x177437a4ac984f6 0xd8a003c0070f7a) (w 0x2b2e25c86f5896a 0x14cc29c83cd1529 0xf5c46b8564952b 0x244e48985c4959b)) (q (w 0x245625283071229 0x142c284802f0355 0x2b460658614959f 0x225a569c54f0a65) (w 0xd8a44bc44d0792 0xc041954ad58aa6 0x2b6607f848a95af 0x28aa56dc3010659))) (q (q (w 0x144c2844a2b8742 0x2a261ac8a8895bb 0x2692493c3e9124d 0x170a190c3210646) (w 0x79417843239346 0x10d42c649a384f6 0xe241c888b4934b 0x297e2118a5e95bf)) (q (w 0x2ac64b3892d1561 0x2b861f984dd0d26 0xbca571c3c906c5 0xfcc54f4ae584f6) (w 0x2ba632c85ec95cf 0x232a575c36f0a11 0x8240f84aed888a 0x2b46568876095df))))))) (q (q (q (q (q (q (w 0x1852468c37111a1 0xf92578c07500de 0xdbc49d88d11536 0x2bce32d85649537) (w 0x2b4257acacb0919 0x185c568c025026e 0xeac02e84db0d3e 0x1ee41b7893b07ca)) (q (w 0x2a6a57bc45f000e 0xf8a54dca87015a 0xeac29c8af98092 0x2bb62268aec95f7) (w 0x1c3dc8af71535 0x2b4e1ce8ad295ef 0x2bee57d88d10c29 0x133257ec38f1199))) (q (q (w 0x9142f94aff86b2 0xa1c47b4b018482 0x284c494847e9607 0x198c36585989253) (w 0x279e1e189e68d97 0x249652383e91249 0x13c445a8afd15ed 0x1c3dc836f0f82)) (q (w 0x16b4492892895ef 0x26644a785bf0b1e 0x14f43498695125a 0x1f1457b87c309b6) (w 0x1ef452487c90f96 0xea450187608f87 0x1c3dc8a7701a6 0x1f0c492c7bb148a)))) (q (q (q (w 0x1f0e3e48a490f7a 0x2334219838f15f5 0x1f0427880a7116a 0x12c53b40a786de) (w 0x24a61b7893b07ca 0x166c4518a290b15 0xe340698a710ec2 0x2a0a501c36f150e)) (q (w 0x2bc4449832f0b6a 0x177c1ca87b307ce 0x280c211843308fe 0x185c49689911252) (w 0x1a7c34986991156 0x1c3dc836f1492 0x1ef426d85a70f5e 0x1f243e287bd124a))) (q (q (w 0x1b2a3e1ca490f86 0xf8a149c293087e 0xa4c2df49298756 0x44424842938b8a) (w 0x2af43e14a29886a 0xe741ef47c38f7a 0x26e620289b8873b 0x15fe543857f15d5)) (q (w 0x1e8a456c8ad0d3d 0x12c5684a7786de 0xdbc49d83e500ba 0x1ef426d869f0c2e) (w 0x2a0e22f80070f72 0x249255ec27b1489 0x162c55e87b10daa 0x1a7c214844f0c2e))))) (q (q (q (q (w 0x101420584d906c6 0x1f043db8a8307d2 0x1ee43e18a490f7a 0x102e22f87c9000e) (w 0x2a1c54d84291371 0x1c3dc87c10f6e 0x1ec613f82f68dab 0x1f0c524840b0da9)) (q (w 0x1b561e189f08817 0x18543e480d51489 0x10bc4bc848b01fe 0x1ee4252873f0926) (w 0x12643dd8a49000e 0x1f0e3de840b0f96 0x2b62492c1a914c9 0x103444949f1886a))) (q (q (w 0x2a6e0568a869507 0x2af628483911199 0x24ea568c1bf0355 0xc842ec83cb078a) (w 0x2334538858511d6 0x176c3e0835706ba 0x2a0c2b2432186de 0x1764214853b06c6)) (q (w 0x185c4c887811406 0x137c34f86991156 0x1edc1908a7707d2 0x126c39f84930f82) (w 0x177c3de840b0f76 0x292405387c50f92 0x1f0c2ed80070f72 0xf2e3df88cc8643)))) (q (q (q (w 0x29dc1c6838f0afd 0xc842cd83cb06ae 0x176c053836f0f82 0x1c3dc87c31492) (w 0x1ef455d87c9148a 0xfa446440a78f92 0x943b083e50643 0xdbc054861501a2)) (q (w 0x117c4bc848b01ca 0x124c3de89b5085e 0x1ee40538a490816 0x196c2b340a7800e) (w 0x102e10985568797 0x15fe1b4843308b9 0x29a30ac8f105e5 0x11cc216478182b6))) (q (q (w 0x1ef605386db0f8e 0x10b41b488d112ed 0x25040a286db0f8e 0x1f0400387b91512) (w 0x1e0605387810f6e 0x24b44a781a10b89 0x127c379864d0c9e 0x1f1c39f87cb0f76)) (q (w 0x1f242f087c50db6 0x29c2f287b31302 0xda444741a18f02 0x1ee43de81a10de7) (w 0x1b6c3e3842d000e 0x17740534007814e 0x19dc35b4007800e 0x100457988e6814f)))))) (q (q (q (q (q (w 0x10b62528a408343 0x15221e5c3cb09bd 0x159a36dc5970b2a 0x13c446647818a26) (w 0x168c0c7855a8f6f 0x2b40bb45c78b8e 0x69c11647b98056 0x1d0425287e68f7b)) (q (w 0x1bdc3f081410bb6 0x1f323dfc3f507e6 0x1d023e0c2f905ea 0x126424d87e7063e) (w 0x1ebc48c822a8f87 0x137a3e2c231047a 0x1c6c1f482c9115a 0x1f263f280c314ee))) (q (q (w 0x8ec37b841314ed 0x1f1411587e10f5e 0xea41d587c90462 0x27843c38051073e) (w 0x1f923e4c78700fe 0x22b619785670b6a 0xcac475c2c90fc9 0x1f343a0871b05fe)) (q (w 0x1bdc0f48141028e 0x1f1411e82490f5e 0x1a644558991115a 0x1e1c1f984df0d3e) (w 0x136a3e2c7c90faa 0x1f243ea84df0f7e 0x11a4061871a8f7f 0xa324c0c7e5115b)))) (q (q (q (w 0x6d410083bd0882 0x1f7a08fc121023e 0x48629d853d0a6e 0x8061968adb0f81) (w 0x18d410081d10435 0x178c3e742019156 0xa3611f823b0fc2 0x124c24c848d0fad)) (q (w 0x11062528a4c877b 0x1c6a3e0c58b0fc5 0x26d60a487e508d2 0x1f5409083f70ac9) (w 0x1b22501c07f0096 0x1bdc0248a030402 0x4ec0128787029e 0x1f3c3f387e1047a))) (q (q (w 0x1742f285dd0bc2 0xef426e413b8196 0x1f12100c2010d3e 0x176c3f287e1115a) (w 0x17410087e7077b 0xfd414680470096 0x4ec3ec807f0faa 0x32c3c3806b0dee)) (q (w 0x4844da81a08f8b 0x177c2f187e70fc2 0x1bdc14687c50f9e 0x1e1c035804b0092) (w 0x486065813b0fb2 0x48209dc3910a1d 0x7ac17b4121804a 0x20c06589188f8b))))) (q (q (q (q (w 0x5e2090c1210f5e 0x13c429c48ad809a 0xf9c20383b49233 0x26d62ee87e6880f) (w 0x1522501c3070b89 0x1f0228bc5150a2e 0xc1c216858f0b22 0x2b405582f30f9a)) (q (w 0x1f942ef87e7066a 0x1f644c081430e82 0x1eda2a4c1390bca 0xddc01a838506ca) (w 0x1b6c3f185170fbe 0x16542c885970a7a 0x1f443ee842d0b8a 0x253c34b87db0f0a))) (q (q (w 0x1a7c30480330d2a 0x178c3f0840109c2 0x1f9c0a18741094a 0x1bdc0a4871b0bbe) (w 0x1f644c087e5029a 0xa344ef40338bca 0x7bc0f487df0f5e 0xc1c019403585ea)) (q (w 0x15243c380350f9a 0x138434c8991066a 0x1bdc2f187e10802 0x50c3a084a5029a) (w 0x4e44c085df0fce 0xce06885e50fb2 0xd625385470b89 0x1f341c2c1ef05ed)))) (q (q (q (w 0xc413485f104d6 0x145c05b80db052a 0x19942b285670b72 0xd405a846b08c6) (w 0x1e143e889df0fbe 0x1814327894f0fb6 0xcc432989910ca2 0x52c38d87e50592)) (q (w 0x1bdc2f087e10492 0x17743f3830d029e 0x5143a080330f9e 0x4e406587870072) (w 0x25bc3ea403181a2 0x1f8437b803107ee 0x4842f0814f09d6 0x1f3c06587c88063))) (q (q (w 0xc43ec80d10066 0xd601887d91302 0x30c4558a750e35 0x1f944c087bf0d3e) (w 0x1f3c06580310fb2 0x277a05ac0d10066 0xef43e740db8bea 0xc43ec80d10066)) (q (w 0x18c10041218196 0x7a41fa87af051a 0x50417a86f700a2 0xc3418087410f9a) (w 0x2d417c81210fce 0xd43ea80cb0f0e 0x1f3c06880310fb2 0x285a018c1390066))))))))) (q (q (q (q (q (q (q (q (w 0x86a019c4690592 0x3c42f840358c5a 0xa3c2e140b581da 0x17b2076c3090656) (w 0x17ba078c233046e 0xd8a077c0ef01e6 0xcaa079c4c3097e 0x602090c2fb058a)) (q (w 0xbda100c233046e 0xa3617a826b8532 0xa3e013822315a1 0x8b214ac4ed15b9) (w 0x13c421d433180e6 0x10b604083e6877b 0x8ba231c44d13c5 0x121a235c22d135a))) (q (q (w 0x142a253c48d0162 0xf041da4517833a 0x151e13a82f0876b 0x152608581070f0d) (w 0xbca2cac96907ad 0x13c454b45f184fe 0x23c44d245f591b6 0x16fa328c7d30f0e)) (q (w 0x67411345b98b72 0xbd405782f08d2f 0x1efe075899c8db7 0x27523e0c0e90269) (w 0x191e183899d0c8e 0x1f261b8807507c9 0xf9c44b80470911 0x1172244c3a907be)))) (q (q (q (w 0x75c46f49ad8f72 0x241c19648df93be 0x278e14c8324920f 0x2ac0bd4a458416) (w 0x12342238ae29493 0xa741404a4d8922 0xf92541c58d0b0e 0x10bc2c643b5876a)) (q (w 0x161c14e858c9513 0xa042c64a97885e 0xa0a55dc42f152e 0x36c56d428383d2) (w 0x5dc11740db8492 0xd1c4fb4ad182f2 0x7140d549f7868a 0x1c120d5c5090a22))) (q (q (w 0x8f411d88630826 0x190632082e095b3 0x2b7629c8aef0a65 0x2932571c36f0a21) (w 0x2bbe1f383e3070e 0x6aa578c36b06c5 0x196c2704af386de 0x8fc37c44e193be)) (q (w 0x18a631485ec95ef 0x2bee27e84ff15d5 0x8623c1c23d0f05 0xe54297462d8c5a) (w 0x2c161b7850e95fb 0x1442583c2110ab5 0x158a013c0270052 0xbe44d54b098a26))))) (q (q (q (q (w 0x2c3601685109617 0xf1629a83c50a71 0x2c3e03180690de1 0x2c3c3b6805f0e01) (w 0x2c461fb8566961f 0x16561f9859509bd 0x1fbc3b680e70e95 0x1de407387549627)) (q (w 0x154429a4b158ff2 0x270e11e89c28aa3 0xbd258bc3f307ad 0x2c1e1e28535160e) (w 0x2c6640280690ecd 0x21cc009800d0d39 0x944125800c9637 0x4c0068788963b))) (q (q (w 0x5dc1134b1f8fea 0x654009800d02f2 0x89c0238a989643 0x5c58f4a998456) (w 0x2c8e08582f4963f 0x2c82592c6db1531 0x2c9417a4b21802e 0x1dd459081dd164b)) (q (w 0x4c3484b278ed6 0x1dd400b8775001a 0x127c54689d49653 0x5c3c54b2b861a) (w 0x2cb6405800d0026 0x23ee2c4844911f5 0x2cbe03e80830f15 0x142a598c4f10a21)))) (q (q (q (w 0xa7c1784b3389e2 0x71c0e08226966b 0x2ce62aa8534966f 0x2cee0ee89cf05e9) (w 0x89259ac2971669 0x211a112c1c70382 0x1d6a59ec3f50802 0x1c4259fc4990936)) (q (w 0x1c9a5a0c75908d2 0xf5a5a1c85b08d2 0x1a9c2774b4592ce 0xe5c1ea4b478be6) (w 0x2d2e1cb83d69693 0xece2488a050765 0x21725a6c3f509bd 0x2cfe59f874d094a))) (q (q (w 0x27125a7c04b13b9 0x2cfc4c949c58b1e 0x2d4629e87769327 0x1ef25a9ca4f01ad) (w 0x943de4b55804e 0x2c9a5acca4916af 0x8441078189031e 0x2d6e081848c964f)) (q (w 0x1442994b5d875a 0xd5c20f4b5f8a6a 0xd7420d441d883a 0x107e02682f28837) (w 0x2d8603780750d21 0x2cdc116804903e9 0x7060e381c10312 0x4525b1c5a50ef9)))))) (q (q (q (q (q (w 0xe5c3b74115809e 0x2d9e1cb848296cb 0x122a20cc41906c5 0xe442904b69820a) (w 0x9ba5b6c1cb16d7 0x189c31c819902fe 0xb9400f80a10bde 0x18fc10c821b05c2)) (q (w 0x75c194864d1172 0x86c01d82e482ff 0x193431cc8b90c7e 0x5fe0eb832902fe) (w 0x14aa31cc1d70c71 0x12643b74b6f83ae 0xa040088adc96e3 0x1474285819f033a))) (q (q (w 0x17d41048a4b1652 0x13c43b588db0a72 0x2dd628e857496e7 0x84c108812f0e71) (w 0x1dfc29d855b104a 0x2dde2908ace904b 0x25425bcc18903c2 0xdd43484b7b84fa)) (q (w 0x2dee0288b7b16fb 0x2dfe1ba84330d21 0x13c40288b7b0b1a 0xeb40558b7c96f7) (w 0xf141b583630892 0x13c43b5877516f6 0x2c9c13d8ace96fb 0x154429088250eca)))) (q (q (q (w 0x11243c785351652 0x1dac3ba83c506c6 0x67c4a8482589e2 0x6242ad851d0a16) (w 0x161c2cf8455104a 0xec40278429074a 0xdac1b18b7d0ede 0xe545bd8535078a)) (q (w 0xdbc27887750ed6 0x161c2cf8b7288ab 0xd742248429074a 0x116c51c482589e2) (w 0x2441283630aa6 0x115446d87750ed6 0x2b5451c455389e2 0x1dac1ba8b7f104a))) (q (q (w 0x115446d84f10eea 0xd8a22ac36b0aa6 0x17d22a7c54f0a36 0x16742a7852106ae) (w 0x2ca413985890892 0x7b40f388db0356 0x1dd43b5800900a2 0x22d42788511038a)) (q (w 0x69c0f841e788aa 0x162405982750d22 0x1ee451c45538b0e 0x63c2a9859f0b3a) (w 0x13c428887750ed6 0x1a422a9c1e708aa 0x11242d1459f8d9e 0x9f40d546cf8b12))))) (q (q (q (q (w 0x167e288859f0016 0x7842cf84330b19 0x154c59481e503ce 0x22d42788511038a) (w 0x6a44a841e188aa 0x14440f381e10d22 0x25420f0c45509e2 0x16742c481e784e6)) (q (w 0x14440e285551652 0x78429a8455116a 0x2c9c140455389e2 0x267a412c18f034a) (w 0x26c3788b0f047e 0x144c2cf89bf0756 0x11542888197116a 0x78429a853b0a72))) (q (q (w 0x25422cfc76109e2 0x1624412859f04f6 0xd641c783930b46 0x22d428881c50a42) (w 0x83c0c7877908aa 0x154c1e2855b0426 0x154e27881e10a6a 0x153c59481e70891)) (q (w 0x1dd43b585530aa2 0x115445a8511038a 0x79e27881e10a6a 0x153c59482770891) (w 0x7143ba876b0aa2 0x14d422a88b50a22 0x154e0f384f103c2 0x155451c83590f6d)))) (q (q (q (w 0x1dd405982771652 0x115445a8511038a 0x79c27881e10a6a 0x15542d141e78aa6) (w 0x16742ad459f9652 0x1624224859f031e 0x14d41e2855303ce 0x22d428881c503c2)) (q (w 0x4620f0c4f108aa 0xe3c29041e7809e 0x154e234871288ab 0x89a2cec3971101) (w 0x2ac142459f8092 0x2044b74285856e 0x20960f689008ec3 0x1dea2cfc59f0459))) (q (q (w 0x267e2d2890183c2 0x2b560e481c50459 0x289402685730455 0x2dce03e8988964f) (w 0x2dee27e819d1641 0xbcc17a81e91491 0x124c245899296fb 0x1874002819896ff)) (q (w 0x146435486ab0c46 0x1f52002c4f70366 0x1f525c0c7e107e6 0x11cc2314b8380d2) (w 0x13ce1a584f288c7 0x15623dcc3490f71 0xd1c4f345598a02 0x1b561a486d493cf))))))) (q (q (q (q (q (q (w 0x1b725b0c07916c1 0xd2436846dd802e 0x153e280854e8da3 0x28e2506c9451419) (w 0xd0433d4a39930e 0x1b2e27d86ca8cf7 0x1222526c9d31499 0x240484489802a)) (q (w 0x1441d8408f811e 0x1b72048c5330a6a 0x4414146dd832a 0x2cae1248b2a8507) (w 0x2c7a5c2c2090aad 0xc341914b1f8fea 0x21341fa870e970f 0x5400c878a9713))) (q (q (w 0x1a544a789d49717 0x2cbe0648b2e971b 0x9f459681df0309 0x14aa0efcb8b04e6) (w 0x13454c4b8b8a7a 0x142c3478520971f 0x14cc02881f09723 0x299c28c4b938a6a)) (q (w 0x3240678ad094cf 0x1c141fb883e819f 0x2e5e0d282b6972b 0x2e6629a83c50ab5) (w 0x4c5cdc01715a1 0x92c1288195163a 0x4c00b86bc963b 0x12425cec877001a)))) (q (q (q (w 0x6825cfc4f30b0a 0xe5c2424ba18a7a 0x2e961cb852e9747 0x35a5d3c0a9022d) (w 0xe4c01b4ba98152 0x2eae023808c806f 0x2c8618983111641 0x63c4c686ff05e5)) (q (w 0x9ec47d46ff8622 0x2ebe0cf8ac8975b 0x2525d8c4c313d9 0x5c0be40958c02) (w 0x180627e800d0026 0x216a5d9c01702ed 0x19225dac759093e 0x13c08b461b8c36))) (q (q (w 0x20aa324c6db05ea 0x20ae1a5834706a6 0x293a5dbc42f0b0d 0x2e343704bb9885e) (w 0x2eee1d68a7c971b 0x48a5dec25b0455 0x9ec178405580aa 0x2efe0158ac88247)) (q (w 0x2e625e0c3750a1d 0x31c3894bc38626 0x2e641078534978b 0xc440cf8b28978f) (w 0x27142e14bc98626 0x2f2415b49c58902 0xc4c1888b2905a6 0x2f2e5b1877a9793))))) (q (q (q (q (w 0x1a5a5e4cbc904f6 0x44454c4bcd84a2 0x2f265e48950979f 0x2f463bd81e10eed) (w 0x2f4e59a8b370c01 0x2f56026805113b9 0x1cb400980170e2d 0x162a5ebc72d001a)) (q (w 0x340bc4bd98e7a 0x18043674bdb802e 0x343c94bdd85a6 0x2f7e42180170026) (w 0x23a45f0c0e70e99 0x75c3214be3826a 0x2f8607a8be08c87 0x1e225f2c3971411))) (q (q (w 0x75c3ef4be78b3e 0x343cc4be98f9a 0x1f925f5c013002e 0x2fbe4448bed8b52) (w 0x2fbc2d285a70fc5 0x2fc62d2873297df 0x21945f9c5a510cd 0x3ac07a873897eb)) (q (w 0x2fe62d2885a97ef 0x23a25fdc0e90e85 0x2faa5fec21b11c6 0x5c58d4beb90be) (w 0x86c49083d69637 0x2ffe2d287fc9243 0x1d5a600c05f17f9 0x17c4744c038b4a)))) (q (q (q (w 0x301e0eb8c00980b 0xe2e1c58391111d 0xe1e1c3838d111d 0x279c3c78505111d) (w 0x274c4ee838b06c6 0x1416217848b140a 0x302637080691179 0x2272605c06907b5)) (q (w 0x79459c489d84ea 0x2ce611e832c83cb 0x2f1a606c2bf0655 0x156a607c5350ad6) (w 0x6cc28c43cf879e 0x2fc06281789823 0x3056034883e9827 0x4da60bc0691215))) (q (q (w 0x17c4c24c1980d2 0x224c4074c1b8476 0x14f45b748939272 0x307600882809273) (w 0xd2c1a483551471 0xc4c0f18122983f 0x1de03b8bbc9843 0x198a4f7c18f13dd)) (q (w 0xc243d54c238942 0x2a761fc8a9c8f57 0x1992366cb010d99 0x2862612c4a30942) (w 0x2b2436787b903de 0x2eb434d827b140e 0x28ee2328a3a984f 0x862611c4a31845)))))) (q (q (q (q (q (w 0x1a9427746418c82 0x16442cb8b469853 0x29960d38a648b2f 0x86410d801f0331) (w 0x15841c084de968f 0x2b545c84c2b87fa 0x16e426c4c2d8a16 0xe62617cc230b73)) (q (w 0x126425184a107e6 0xadc0148a488733 0x7240e58ad50b3e 0x24340d285111722) (w 0x277c61583988943 0x253c4c8891b13aa 0xcb432786530caa 0x10fc26d43998a7a))) (q (q (w 0x17b43118b46887f 0x272e21a89ca8c47 0x22ac4a78a690651 0x1702360c6c90d82) (w 0x158c2d685b5151a 0xefc2a546c18d82 0x2a360f6822a8a97 0x1b44c44b47937e)) (q (w 0x30c624c84dc9313 0x1a02619c0810455 0x2a741fe86631846 0x1a0636f86bf0ac2) (w 0x1a042af8515185d 0x23f40c045158dbe 0x266448d86df0a2a 0x8d429e89390d6e)))) (q (q (q (w 0x157e1d487b88a2b 0x19aa340c3a714a1 0x170c19186e70b6e 0x16c42d78a168647) (w 0x12c424643238646 0x19ae1248b108b5f 0x29462e285270905 0x27164a7896b1389)) (q (w 0x30c254ec05d0459 0x17dc0994c2f8802 0xc1c07382e30c8a 0x3d424c8ab89863) (w 0x30de3438a14986b 0x19346064c398dd6 0x30f60998c3b9132 0x30fe19582a905c5))) (q (q (w 0x18fc10c82ad05c1 0xaac3204c419172 0x310432688f90552 0x12642e142a98602) (w 0x23e65578b6e8c83 0x2abe285853b1611 0x86a059c0b30501 0x3d44e24b0991c6)) (q (w 0x12641914c418932 0x26fc0268aee9887 0x251c6204c458a72 0x2944172494781ea) (w 0x31061cb8a6c94a3 0x11b2623c34f0c3d 0x14da236c61d0d06 0x14b2341c205041e))))) (q (q (q (q (w 0x75c29e86390732 0x8f4196864d1332 0x105420c43998602 0x10660eb82e0882b) (w 0xb9417080a11605 0xadc2cf8b588143 0x72c52d4639834a 0x2c0e2da856294b7)) (q (w 0x2d6614c829f056d 0x2712624c06911d1 0x9f44d249c5893e 0x312e0cd8284934b) (w 0x313624c89ff1809 0x16463ab85910eb5 0x313e446849910b5 0x2b02628c49913fd))) (q (q (w 0xd942874ac183d2 0x87a62ac3d918a7 0x242a471c13711c6 0x316611d8c5780be) (w 0x1ef262dc22d000d 0x90c1974c5d810e 0x186c18742bd857a 0x186e2008886861f)) (q (w 0x244262fc08113a1 0x2cec0034c6180be 0x3196043822e98c7 0x1c22630c23b18c1) (w 0x1c2659e870107e6 0x20f259ec0e91401 0x136c26f849907ea 0x774126822a98cf)))) (q (q (q (w 0x2e0e5c1876298d3 0x23ae4d788eb0e35 0x26be4d789d90e3d 0x8b24ecc19718a5) (w 0x1cd2629c2530336 0x169443b4c6b97e2 0x6540098bda98db 0x5c009811697b7)) (q (w 0xc7418c8bea98df 0x97c13186dc97d7 0x22142a6887e84bf 0x153624d8b3c84c7) (w 0x6aa59ec98710e5 0x2c6a638c00f068a 0x18c4d54b1b90e6 0x8f45164c738476))) (q (q (w 0x31d60bb82b6945b 0x31de370865b1465 0x1c0a50fc397143d 0x1dfa63cc70f0932) (w 0x3a442b4b7196e2 0x24744704c7b8eaa 0x1c3263fc6e118fb 0x169c3eb4c818b4e)) (q (w 0x169c3f34c8390b6 0x30dc3e04c85911a 0x1d62643c49b186f 0x12941914c898b4e) (w 0x323630b87c09917 0x1bda142c19f0509 0xb7c10d4c819902 0xc044a34c8f865a)))))))) (q (q (q (q (q (q (q (w 0x85c1724c919262 0x324e32a8645065a 0x1422644cc890e81 0x24da64ac34b068a) (w 0x249c32a4c978932 0xa7614e86dc924f 0x1e4a64cc0f50f99 0x31d264dc10301fe)) (q (w 0x26cc43f4c7582f6 0x327e1558c16993b 0x31c2650c5a51091 0x193461f4c718696) (w 0x30fe30788991262 0x328e19e833f0f3d 0xbca652c5a91201 0x14f44234ca784ea))) (q (q (w 0x5c3514ca9908a 0x1a82655c013001a 0x32b6009800d002e 0x1e84436882d118d) (w 0x220424c8854918f 0x32c64cc852e995f 0x17be07b80f90bdd 0x2972659c3570f6d)) (q (w 0x126c3a24a5d83ae 0x32de24d8a14996b 0x4d265cc20517b5 0x16945f64cbb81ce) (w 0x32f6646868c97db 0x32fe1cb80e913f5 0x20f43b7806917c5 0x248c3e04be38fe2)))) (q (q (q (w 0x1efc42d4cc18936 0x1ff443f888d0eb2 0x1df4073899c8f7f 0x330e3fe888d0eb2) (w 0x21f23e0c7c117c5 0x1dfa662c7f903ae 0x237a663c7ff11d2 0x20fc3828b9500c6)) (q (w 0x32f665e89049993 0x332e3f780690ec9 0x1d8a57bcaf70ff1 0x1f043a14ca5994a) (w 0x1f342d387fc8f83 0x4dc07386d2999b 0x301463c46d3860e 0x301634585f714da))) (q (q (w 0x1f84667c5a71109 0x4c006879699a3 0x21bc6564017802e 0x1c94234884a995b) (w 0x216c07a87fc99a7 0x5e429801699ab 0x1bb266bc4690ff9 0x334c1fa870d08d2)) (q (w 0x236a66cc4db09ba 0x1bb266dc9190412 0x11a44464cdd82b2 0x332c3e04cdf8e6e) (w 0x335c38e47c18eca 0x3386252875899af 0x338e3a584a51099 0x137c26d84991711))))) (q (q (q (q (w 0x336424c8cde9713 0x33844464b899712 0x3396650884a99c3 0x228258dc5a51635) (w 0x136c26e8cd307e6 0x18c3814ce789ae 0x8fc10e4ce9907a 0x33a642b870319d2)) (q (w 0x2032157c2af1721 0x33ae1ca839719b6 0x33b609a868716cd 0x22fe5878709117d) (w 0x32bc42b823f1741 0x2e862de849918f2 0xa12677c05f0e05 0x13c461342858316))) (q (q (w 0x268e18989a299e3 0x13c45c882b51511 0x4cc45d8ce699e7 0x22ee24380e50926) (w 0x124267ac5e319e5 0x113426a48bb9176 0x135c22f88bf02b2 0x22ec44783a3141a)) (q (w 0xadc2c6850702ee 0x10bc06a8c1f019a 0x4cc0348b1299ef 0x1a7c5658617026e) (w 0xad42878ce706d6 0x13c50685050926 0x5ec4c388bb0746 0x33e613e842f01aa)))) (q (q (q (w 0x33da67dc43b1471 0x33d467bcc1f19f2 0x33d619b80d90bc6 0x29645248bd51731) (w 0x6240cf80d509e2 0x178c67b8cf9983e 0x33d606c8cf505a6 0x17c200823f11bd)) (q (w 0x12240be8abc91bf 0x3541b78a87019a 0x10bc4c385e30913 0x26564ca853699ef) (w 0x2f8a67accf719e9 0x1a7c30b87c11146 0x2f8e24c8c088f83 0x1eb458f84991411))) (q (q (w 0x1f046734b1f802e 0x2d0a3e0c4d71326 0x33de66b8cdf186a 0x1f040ac8709117e) (w 0x21745a18c668f83 0x319e66c8b8918f2 0x24c43498a3d0f7d 0x135c4c9860f1132)) (q (w 0x331e663885c8f7f 0x162422d8cb30b8d 0x32ce28084f10852 0x33d43e0c5e30f81) (w 0x16145314cfd81b2 0x1184233867a94c7 0x297424084db014a 0xee4498896b0d26)))))) (q (q (q (q (q (w 0x282461a860f1132 0xee607a84991146 0x136c63c8ba10c35 0x2974383461b89be) (w 0x4dc02f87030df2 0x186c34f86170bf2 0x1ffc07a885c8c37 0x21fc46f870c8cf7)) (q (w 0x335c66f84691142 0x186e06c84d70c36 0x1fdc42a8c351101 0x137402f8c789413) (w 0x22643188693043e 0x228c6774cff8c26 0x33be0eb8cff026e 0x1be45d0823f09c1))) (q (q (w 0x33bc3ff8cd70ff2 0xfa422a88b51412 0xadc1b781971446 0x11544bb44e1842a) (w 0x1172511c36f0a1e 0x265c4df88b30b0a 0x22ce1d5897707ce 0x2d0c4508c2f0e19)) (q (w 0x36426b8cdf08d2 0x138415a8a229743 0x33f406a80d9042a 0x2a1a270c5e319ea) (w 0xd8c214858b089e 0x27841f283c1081a 0xdbc15b817700de 0x2dac543440d95f6)))) (q (q (q (w 0x103415a8a630a1e 0x138406680d506de 0x103667e85e3183e 0x1032270c3c90995) (w 0x17445e440d866e 0x29660cf8a5899df 0x1e2449b83b90f2d 0x1be21dcc67f0d8a)) (q (w 0x4cc02f870301ea 0xdbc459467f826e 0x36426b821514b2 0x3540c185e319fa) (w 0x22ce0668c1f081a 0x22cc67fc06f13c1 0x35406681830756 0x22ce60f840d19fa))) (q (q (w 0x14ba680c35d08f1 0x26442b38137042e 0x1a6463d87bf1332 0x232450481590d26) (w 0x144c22f83e909be 0x11741f284ed072a 0x298c57189e10a1e 0x9a430d806f06de)) (q (w 0x35406683b9056a 0x178c67e8cf50aee 0x85e20688b314b2 0x23121dcc2cf17b9) (w 0x309c066817d066a 0x9ec4d183b9177e 0x33406a817c8773 0x1b3c3008c21081b))))) (q (q (q (q (w 0xee613d83b90dfe 0x85410b827b14b2 0x30d41f4893a842f 0x5dc49b8797068e) (w 0x39c323461b8f12 0x33dc46047bf894a 0x24ec02e83e9026e 0x186e30d83ab13c2)) (q (w 0x21fa459cb1b1739 0x169438648c19986 0x17c504c70b1347 0x296634f8617026e) (w 0x298e42483f50e15 0x1ff44468c310eb1 0x2f762d288829637 0x136c26f83f319c5))) (q (q (w 0x26f467784de9843 0x288c4bb861b07d2 0x288e10a88bf06de 0xeb42498b5b19c1) (w 0x29642008ba109ba 0x11a4450870d0d7a 0x228606c84d71446 0x12646708b5d10b5)) (q (w 0x33fa511c88d0926 0x288c604884b0756 0x3282511c8850d7a 0x2c7a52ccbdd07e6) (w 0xe541a38187030a 0xf9449d89fd00de 0x137c1f48a5906de 0x115430d850e963f)))) (q (q (q (w 0x32841b783e5137a 0x185c09b805d00d2 0x11a458f461b8d3e 0x3644508a230c36) (w 0x228622a83e48c37 0x1a4425836f15d6 0x85464e88e300ba 0x288e52c84de937b)) (q (w 0x185c09b80691941 0x24ea511ca230d3e 0x11545438aad0abe 0x2bec5758abd119a) (w 0x288a2afcb9106de 0x65c4de855f08d2 0x35430d84f31722 0x186e2f18217019a))) (q (q (w 0x85c30d82d30509 0x1bfe13886fe8c37 0x2634188841f030d 0x264c4ff441f84e2) (w 0x295c07281130266 0x135c206860102b2 0x23140f78bc2931b 0x26345c882b502ee)) (q (w 0x33406a882b083e 0x45c1a388ba931b 0x231417987b902ee 0xad4459831302b2) (w 0x263427986ff1722 0x22fc06680d5042a 0x295c3008b06822f 0x22ce27f85088dff))))))) (q (q (q (q (q (q (w 0x45a45dcbdd1109 0x36410b861b0bc6 0x278402386fe822f 0x103420f83ab03de) (w 0x354066834b09e6 0x85c08b841f8abe 0x221208bc5e30c36 0x185c60c46ff8b4a)) (q (w 0x22ec610869f19ca 0x24ea45fc8bf02b2 0x13cc1d581ef132a 0x60c45f898d95c6) (w 0x67c4c180d5019a 0x186c08b85e30312 0xfd45a24117842e 0x168424648bf8d26))) (q (q (w 0x184c5a1892b0cea 0x4dc249849919c2 0x1a466f82dd1812 0x334c06a85a187e6) (w 0x11a430d80d9110a 0x85c20f85e3022e 0x212a20fc5e30c36 0x35452485a1131a)) (q (w 0x67c15b8837110a 0x14e22d0c2d30312 0x178c2d0498d83de 0x186c08b8469083e) (w 0x2eca08bc0d9042e 0x85e0098195001a 0x1a466580f51079 0x45a20fc1370266)))) (q (q (q (w 0xd1c46a41178bbe 0x186e1b785a193c2 0x2ba246ac0d50d79 0x23f447f84ef046a) (w 0x1ddc29e893913be 0x253c3be85a5133e 0x1a6434a89991322 0x1de41f984df0d26)) (q (w 0x1dfc3b9875d0bc6 0x8d608b876d0eca 0x1df2157c2af11f5 0x8d608b823508d2) (w 0x27542df83050b2d 0x26444a7893911fe 0x1a4c34c86951332 0x12222cbc53d09b6))) (q (q (w 0x165c5b88489885e 0x1d743ba81e10eee 0x1de43be877f0ee6 0x1df42348b630ef6) (w 0x45c3b282350bc6 0x2fdc17141e18bbe 0xbc405488ac846b 0x9ec5df8bc905e6)) (q (w 0x45c0f08bcb0ed6 0x2dc4244876c8b2f 0x246c26f84db07e6 0x74429e852b0d6e) (w 0x33c409184ed0eee 0x1de42d2877b175a 0x2ca418987750bc6 0x11a40f082d3059e))))) (q (q (q (q (w 0x45c3bf85970efa 0x56438841178bbe 0x78646f86ed0f7e 0x25522cbc96111cd) (w 0x16fe02f88e7047e 0x2e4c1398cb30b19 0x30c23b9c4f117ae 0x564367871104d2)) (q (w 0x16fc3768773031e 0x8542788b91032e 0x178c39887370e3a 0x16fc0f0872e8b7f) (w 0x178c39887370e3a 0x33e43e041e1822e 0x16fe0cf84f115c6 0x16fc39788df19b9))) (q (q (w 0xadc1348c310e22 0x178c39881e1033e 0x31c08b871d0e6e 0x3fe07f86bc83c3) (w 0x45c0f080c718d5 0x183c498899c83c3 0x1c9c1ca8c048eeb 0x1dcc67986c719b6)) (q (w 0x100411f85bf0aca 0x1cc438e82150dda 0x1c5c5af853b0bc6 0x13c406a8117019a) (w 0xeac38b45bf82b2 0x31aa363ca9b1276 0x1b1a2dfc1170b7e 0x302455c872507d2)))) (q (q (q (w 0x30c413482b70352 0x16fc38884a501ce 0x45c38e87370e62 0x31c2f181e108be) (w 0x1cbc46f86ec894b 0x31c38e87370e62 0x1efc0ac8b408b7f 0x1c7439b87310e5e)) (q (w 0x7842f184a50b7e 0x45c2df815f022e 0x2f120f0c4a50bc6 0x188a0f0c1e1022e) (w 0x1b7c47f88fd0a2a 0x1ae44cc86350d7e 0x1cbc0eb853d1272 0xa9c15784ed09e2))) (q (q (w 0x1cd439087150e56 0xb4c1678bd703f2 0x178c398871d0e6e 0x2fc408b81e105aa) (w 0x45c0f082d50e6a 0x228c3a641e18bbe 0x45c39a41f9943a 0x2ebc1dc42af818e)) (q (w 0x78410a85a50e66 0x2fc2167c117055e 0xb4c15782150772 0x45e08b81e1059e) (w 0x67e0cf81c90a15 0x14e208bc0c7022d 0x240c10d41e182f2 0xb3e3a88caa855f)))))) (q (q (q (q (q (w 0x1d5208bc5df022d 0x2452169c6ef0802 0x34c08b42d58a7a 0x1c34031884a822f) (w 0xde0e680368773 0x224a0e6c213079d 0x13fc2824213842a 0x129605588a8879f)) (q (w 0x2f62282c4f714cd 0x13e42a5451584fe 0x16fe4e98af48a97 0x106a363c081164d) (w 0x126c377441b86b2 0x8245ed47158e06 0x1c5638a84da8413 0x122c243827d0229))) (q (q (w 0x1dd409a472b8b1a 0x1dd61a485868ee7 0x75c662823f0e0d 0x1f061088b988f7f) (w 0x2c92449c1a51721 0x1df2415c1eb1056 0x224c00348a99636 0x6944c18638915b)) (q (w 0x136a47ec00711bf 0xd5453848ff8932 0x62c6254903868a 0x2b8c0e2855e922b) (w 0xe54467455f95d6 0x191c32184931326 0x218418380e70a7a 0x218c3a787f30ee2)))) (q (q (q (w 0x1224427464390d2 0x33244304489980e 0x29cc1b146478fe6 0x1f2c08b88689273) (w 0x1cac3c78a388f97 0x40cc472b885e 0x5cc30c88f70c4a 0x13d427c8b6e8003)) (q (w 0x7fc14481af0002 0x23b452e82e5043e 0x24c4359863103ae 0x607a860f0c26) (w 0x541a3808b07cd 0x2d9a0b9c00f068a 0x3ac24d86e1125e 0x2fdc5f0876e835f))) (q (q (w 0x3341598be68513 0x3ac5b3461981aa 0x23de08b8bf48c4b 0x255603480011891) (w 0x23de00385e511ed 0xbcc46280a902f1 0x9ec60f8123177e 0x177c19a833711ee)) (q (w 0x253c29d8a0292c3 0x7e463a860f16be 0x1cac4c980d5019a 0x178c321874f09e2) (w 0x177c3e587f31042 0x23dc0698771066e 0x258400381170bca 0x218424486468c87))))) (q (q (q (q (w 0x1c143f9885f10c6 0x2d7c4c88aae8913 0x242c63a8613032e 0x13c406a80cd026e) (w 0x1c14448805f0912 0x34c3b8864302b2 0x20842ef87cb066e 0x1c08b85e310c6)) (q (w 0x122647b85e512c2 0x190e1a883491205 0x2d3a323c19b0b3d 0x1cae5ea822b1532) (w 0x18e23e5c06d1519 0x12240d289830672 0x22460bc8b988913 0x19f219bc3370911))) (q (q (w 0x2eb463a44899236 0x129a47bcc1f02fa 0xfcc5a44903874e 0x66c1128ac892c3) (w 0xc74089804718de 0x7a409182f70632 0x24fc1b1499584f6 0x744585493f86d2)) (q (w 0x1a8a4cec2f705e6 0xcb24dec10701f6 0x22ac470462d8c5a 0x24a603789289407) (w 0xf2c34f85b51405 0x159a501c23d09be 0x8f42d985b71386 0x288e1d38adc9387)))) (q (q (q (w 0x159a52bc49b0dc1 0x1c5a52cc32f0b6a 0x36416d4a67818e 0x299c63a8183030e) (w 0x32d440340d98c86 0x299e25d848a8c87 0x1cd2539c2ff0065 0x54c3864a8d82a6)) (q (w 0x41c08586bc955f 0x2bd60288af895d3 0xc8a57cc06d1779 0x2c6e24c8b0b8602) (w 0x2d1a323c2550c8d 0x1b3a58fc1ed181e 0x5e40c3817b1382 0x66c11349c182fa))) (q (q (w 0x26e41ef419b84aa 0x7864a281e0964f 0x1632594c2311531 0x1db2057c0af0162) (w 0x24a25a0c77716ce 0x1e3c26549298826 0xe9c52689fc968b 0x68c043846a969f)) (q (w 0x2d6e0f482f68347 0x167a5b7c04b07c9 0x252c0094b998462 0xe8c243494b963a) (w 0xd141a383de963b 0xd241a2845c9743 0x2f0e09781649767 0x24225e4ccb10c99)))))))))) (q (q (q (q (w 0x2af2484c8e1047a 0x5f457148b39166 0x2a6e1b78a9b135a 0x158a55ecb1d1419) (w 0x10a45434b1d847a 0xa1652d82849797 0x296e1a3839b13d9 0x11cc43b883706c5)) (q (w 0x24ec1e18a7688e7 0x28e436a8a9497b3 0xfdc06d46d58f1e 0xd742158a0c81b7) (w 0x22460c2889097bb 0x2f9e0bb81831721 0x2bc2448c17d1121 0x1c42578c88f1766))) (q (q (w 0x645414bf1861a 0x195a5fac34b0692 0x12046414c05847a 0x1a610c64d125a) (w 0x26bc3e74c2792fa 0x21345b3885c9897 0xf0c1d74c7b9102 0x1e4c5f287969943)) (q (w 0x1b1606a86910d8a 0x1202655c5a710fd 0x228c343848181ea 0x32c618080328d0f) (w 0x1f7a20dc41b09c1 0x32c439344e19956 0x32ae427885b100e 0x244e29e83011225)))) (q (q (q (w 0x1de2342c68516cd 0x2d9a620c8571882 0x266449683970ebe 0x32c612780068ebf) (w 0x134a659c5a70f0d 0x2a0427883cd0f1e 0xd5c1ac84ca89a7 0x22fe45f84dc996b)) (q (w 0x219a031c3f500c6 0x195448d85a71712 0x34c01888eb15ae 0x133a661c4cf027e) (w 0x5046614cc9827e 0x32aa661c5e1099e 0x17842498cc31992 0x32ac069895a9957))) (w 0x32ae2f084cf0286 0x32ae65580d31909 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(2,36271648783038509220282407),(3,1425454),(6,1026919682631073927),(9,1026919682631073931),(11,981883686357368922),(13,657604719695413264),(19,15167774855),(24,12215115830),(25,4464548965583463874585),(26,1445681871819456526),(27,128103306305670),(30,2515266406971510306941989988876316),(42,47193029763942231168648880212066566154),(49,3579082724901046837265),(59,1085463728873529489),(71,927837191354318991),(72,8707921672962785788108),(74,13614057440757258764296),(80,52174511276858908223245567086349860904),(81,1058466873409495179),(83,2974031),(87,133605830647955),(89,950361788171845811),(90,123615100291544634567647238),(92,16443482301),(103,7158160955549053730954),(108,8265006136765447225478),(109,37783101309046415268732945),(118,14020966716625669070901),(119,122407096840658888262115334),(120,117269494144196338226946082),(121,8412728729037172129949),(127,8080381054647694049400),(138,7490215850328657715346),(139,106115153797167),(143,25942769225122153660684405521167855167062856146970),(144,1441187618846318617),(145,1094478076094898346),(157,119310502117542),(185,932352336927637648),(187,873790146729820294),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(191,155186539079191546771280519075977541050402),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,107214464712872),(204,1324087979945549830),(205,1085468127255675049),(207,124257096310953),(208,4169450602750334599185),(209,70729798237272470224715911),(213,1017922379652120710),(215,34156102444244244965580829),(224,1053944579802652841),(230,138554573168781),(236,10994520702001000833034),(237,10994736881380184383498),(239,4929100957977402469016370397888576),(240,581900130890490747562029564038),(242,1139539913509134509),(243,8043694749126906568850),(248,837765199746654346),(249,8633918497494601515146),(250,1053944578930204810),(251,1053944579064422538),(252,1288149350664855583),(256,122105197422654854925770786),(260,1067478468093370536),(265,1080969473349263407),(267,1026919682631073959),(274,833262149740863630),(282,94906506713487256108621874),(303,8892357563211104788625),(305,1139541005906608234),(309,851283146058317978),(311,11289920813158069854226),(320,837769598330101906),(321,8929066404873044705419),(322,1089995367121346729),(324,981871590654828571),(326,102816485294234),(327,100067437764751),(329,517249969341432039186687935647780430217282),(330,13288415331),(334,1103507265045233832),(340,37781330205429361757511722),(343,1771099123350428139534),(350,1441187618577784849),(352,107215269077047),(357,14027399334),(358,36269877760486248263516184),(359,810742502202245148),(361,8855139796093801996316),(362,37783101309056311880015901),(363,105565532897432),(364,2398328957552807952398),(391,2515266397298923014271456770277404),(400,941305654340214810),(401,4612231007314788229180),(408,792729752825897095),(411,1581239),(423,14794739153262386675778),(435,179225227747334),(450,1058448728715903115),(451,133605361328329),(453,133606300934345),(460,2535581007247792759327058047754287),(462,1058460275534569670),(466,139104530219221),(471,1053962173398221003),(472,981897982156300426),(473,8634062630277010899082),(474,70730204160228680669446282),(475,1053962173398212746),(476,927820696128970767),(478,133606435135701),(482,129207784546474),(485,4169432588351825379376),(487,133606300934298),(515,579421832554398342737652990090),(517,1080994218401955981),(518,15235211402),(522,8892357580805304238225),(524,11585037196439035723823),(525,76170591772482038329360528),(526,1080987069898670224),(527,86446239810705911779287071),(530,1522279351851835410),(534,932356186829086859),(539,1089990971088339142),(541,133605831155925),(543,1585331396774953045),(544,4612122915974116999197),(548,133605831123122),(554,131957033410728),(561,8412728729038447386818),(565,8633913992245169733770),(566,297135835857880420980431011864),(569,1013429227398725752),(576,12765561280206010277919),(580,1932106369059192911),(583,8670960626972128403595),(592,1080988168403476655),(594,12617998483),(595,120960977551507),(596,1085496717980950733),(606,9335079445721964413122),(615,1135030266232520860),(616,932353984919879819),(617,623995230714338377293253591196),(624,15704965226),(631,23757471843),(633,16242262243),(642,36271648728982117673140258),(650,9003105611335123452051),(651,127558516859049),(652,1621361843598065704),(656,131957033337000),(675,1094478076094881962),(676,6899902026121131114550),(677,307042076882487431396084695084),(678,436899197539835933),(679,8892398125847945052354),(680,1085496717980573866),(681,5829855740962542395422),(683,1080994218401956012),(684,1135037413930541228),(685,1135039063399170220),(687,133057014939855),(703,1094493470600011923),(705,16443400371),(712,9298248970029465772060),(714,4169401058206027431950),(715,34155733468797385222266894),(716,13724918087124272185396),(718,9298212923638247186507),(719,96768768655499),(720,8412692695292820635790),(721,138554908508340),(725,213863065600054),(727,1013430326238879898),(732,7708187196958688130282974519984208),(733,124523824041332732282282032),(735,8412701696994047139994),(739,1103513866007642316),(746,1094477526070542490),(756,3579082729848245289008),(757,14499438098204019736582),(758,14315123789751604543522),(759,122407096840672632358789126),(760,1094478076094660755),(761,15089887040847405711394),(762,9298253519816232632522),(763,3514655),(764,3547451),(765,37782916774058281973399612),(767,3481873),(768,124806650757288),(770,3449113),(771,3514649),(772,3547417),(773,3416349),(774,3023135),(778,73449401725068866288173190),(779,3547423),(780,6863022061968143278138),(781,1026940026280861838),(782,14499591248083033849922),(783,219910379552822),(784,16309330098),(785,50180385215554181418736295569766285346),(786,104576031414278396255363101),(788,11031603344631304355874),(789,3350827),(790,2398346971951317467174),(792,3481903),(794,3547439),(795,3186995),(796,873799495061995695),(797,222109402808374),(798,14315123807345938333762),(799,3383611),(800,14020088509750865256508),(801,8043645193034236928064),(803,1085468127255666827),(804,65893947393870761792094364),(805,80273610948675),(808,601707171482019217629267410998),(811,4169432579004432842800),(812,3187043),(813,3023201),(814,224308426063926),(815,14647165200672710262850),(816,3187015),(817,14942313105852063088706),(818,15052993570294320398402),(819,3219811),(821,13577312602188029632529),(822,3318099),(823,68917073748282960456048834),(824,1418702609883824188),(826,3481935),(827,3514703),(829,9298140900131283918875),(830,1585329197751664719),(831,10552519497144875737119),(832,1058466322915647623),(833,129206173704365),(834,11843291631065303212058),(835,414381199000559647),(837,3514715),(839,15168250022),(840,711649014735487006),(843,96768768688297),(845,1099011914909311159),(846,1089951383434608754),(848,1080944184179867760),(849,702641815480746012),(856,2974017),(857,3416427),(858,32342381650910976496230442),(861,1058448728514674830),(862,80273610948728),(864,37783396483989135304392752),(865,1630361895557636173),(866,4746623651378051235136907747491899),(867,1085481321395085451),(869,297140974714950986839901093940),(870,112736502093620529255030818),(871,1135040711928217778),(872,116011832860810),(873,4611951758295274070030),(874,623995230898868873924032831688),(875,238050374803487),(876,102266997989522),(877,103366643761299),(878,1026919683100868776),(880,1585329197751697487),(881,1441187618846343197),(885,1288072926217846801),(889,1094495120471482569),(890,68916926165314924583600285),(895,16107069552),(900,1080977169931051089),(906,106393515609144217955926032),(907,684627416971264024),(917,73450324089288103625375883),(926,1053958323832209555),(943,1022571117394871315027036971067),(944,114363102257291),(953,309517350763947246979794550798),(954,134156727894211),(960,1657452763560935472),(961,11806425149669825175577),(963,819735405792378934),(964,837749804301860922),(965,864771402066083904),(966,4169450593402942357552),(967,133605831188693),(969,927821796849270862),(971,981864992377716826),(972,1008886590141939808),(974,2951834876848101343246),(975,2914918868503522131982),(977,8634058125577939419334),(979,1292583126337929242),(981,123617277192009961460531234),(982,1135006073687965820),(984,1094477525197996179),(987,8966198612941329727686),(988,14161338506),(990,96768768458887),(991,594281947880267333963476230187),(992,76171182140359338062487722),(993,57128644878783260614418486),(994,1058448728716075162),(996,114363102011527),(997,1058442681200550027),(1042,1062978716488294539),(1045,76171182131326297667141807),(1095,133605361385670),(1096,76171182131329593450250374),(1097,1080988167665213608),(1098,12322934001327489499206),(1099,1026942225639678146),(1100,3383583),(1101,2629919),(1102,1139544311555645621),(1103,157784281153584),(1104,8855486607906504507534),(1105,157236270161951),(1106,1288149352678932600),(1107,6420237140058287759494),(1108,9297996769552193486898),(1109,3547457),(1110,1080988167665156142),(1111,157784281120816),(1112,8264979067335235330075),(1113,131956563714246),(1114,133606435258566),(1115,1026940025743884441),(1116,3383599),(1117,16242311280),(1118,23689682958),(1119,29319845686895725909254158),(1120,777502515631768517173306130479),(1121,8855148803293056737310),(1122,103366643826827),(1123,594245071879327059109264850984),(1124,436897547735523354),(1125,1058466873409683663),(1126,1080989270062727366),(1127,133605428519114),(1128,13960339591),(1129,1026940026280878283),(1130,100615112966264),(1131,3023183),(1132,8412670175645416308881),(1133,133606502392010),(1134,1139544311555612853),(1135,101167352119471),(1136,1441214007528063023),(1137,211692274780987406),(1138,133606502391978),(1139,1585329197751664657),(1140,1288079525166702606),(1141,100065759207481),(1142,11142315338119512449038),(1143,127556637810823),(1144,8965991420966902775942),(1145,1013423728900579470),(1146,1058470721632542810),(1147,76171292595615206279823494),(1148,267427390867315568903002218543),(1149,1135040711928258738),(1150,101167352119342),(1151,1585335794821455960),(1152,129203220398110),(1153,1058466873409659027),(1154,104576695564619044209549341),(1155,2398346977998698528794),(1156,4169256925423617753102),(1157,216198623187427342),(1158,127558516924591),(1159,21542199310),(1160,292766964349394958),(1161,106692315775975039995224123),(1162,8929061902373466005673),(1163,1139513522008596634),(1164,133606435012778),(1165,3514721),(1166,2892097),(1167,176478126571600),(1168,24181431311148993462222862),(1169,157786428899408),(1170,124258706972807),(1171,176485642805340),(1172,1085496716705276043),(1173,707150362641645626),(1174,3383643),(1175,2892123),(1176,3416379),(1177,2580767),(1178,3121499),(1179,1134987379708313724),(1180,8412688191693394641090),(1181,13960339658),(1182,990912328437964954),(1183,626466576730749234180510990490),(1184,8412728724089973891266),(1185,878304192523108507),(1186,14765744323),(1187,8458542304514273450104985848602655),(1188,13825917006),(1189,68915892971990466314748043),(1190,9335079443522806939842),(1191,3416445),(1192,12215107614),(1193,842270997189091467),(1194,282282671080404632232341659679),(1195,109414292504640),(1196,16241918016),(1197,12886392896),(1198,15033172023),(1199,15033876576),(1200,100949475383920686996774982),(1201,2398346971951317434382),(1202,100617126535310),(1203,3383631),(1204,2892111),(1205,3416411),(1206,133606435078322),(1207,13960339598),(1208,2744607),(1209,2951834874649078087697),(1210,132504440135849),(1211,62871780463815627174445190),(1212,990912328639307915),(1213,127556637876399),(1214,100617059385486),(1215,1134992872366907451),(1216,819742549866127414),(1217,1597606),(1218,292764765326139406),(1219,16309330130),(1220,842269899086766219),(1221,932347939015483531),(1222,1058470170803527819),(1223,72543814295617704243101838),(1224,3481969),(1225,1135030266030686301),(1226,5132051337498636936644635561001099),(1227,1080987070167130256),(1228,3383659),(1229,114363101986951),(1230,56523849801464234482458638),(1231,129203220455454),(1232,34156139382775536758947882),(1233,9664618512),(1234,1094498968963309715),(1235,1135037413930401964),(1236,2028404384168011861222355525255174),(1237,2398346971951317467150),(1238,972886384183664778),(1239,105563317280823),(1240,2398346977999235399706),(1241,837765196256469035),(1242,123707272953910),(1243,990912328639144095),(1244,8892357580805304344770),(1245,129207784136843),(1246,6899798441129537486876),(1247,129207784038539),(1248,73451135930684825226264710),(1249,4464621021529241034799),(1250,1032515441575152628214060523546),(1251,76472970792326687528386754),(1252,120410080764051),(1253,1094495670428459155),(1254,3481963),(1255,103915594293390),(1256,96218677321870),(1257,14698438810),(1258,14020088508102268911676),(1259,123708951281806),(1260,15569838119),(1261,1103487474238554264),(1262,133605361270938),(1263,13577366650333239574576),(1264,13893189774),(1265,9298023808193931870364),(1266,7084252354570109820987),(1267,1026942225639629000),(1268,114363102478537),(1269,8855301946026721869968),(1270,1026944424662892738),(1271,105565532823704),(1272,1094495670428213395),(1273,8412728729038447247554),(1274,2951834876848101343249),(1275,113812541137055),(1276,1085491219147604166),(1277,4169319985712931749905),(1278,1058466322915647686),(1279,157786428899416),(1280,436899747295649818),(1281,36574175444400738629328943),(1282,120410617782426),(1283,1094498968359362743),(1284,16241524752),(1285,1292566082363932698),(1286,8634067138824709456076),(1287,1441220604597829661),(1288,34155733486843123370377230),(1289,13356005721448725102666),(1290,104576031414278396255133725),(1291,3579082729848245289016),(1292,134702725243050),(1293,3579064711049407315982),(1294,157234122448925),(1295,104576695564622343550132250),(1296,1013413832088191132),(1297,71032730817082911062605962),(1298,114363102093451),(1299,190771777732696),(1300,1094495119531794579),(1301,1139539913509396685),(1302,111225344855148633803726895),(1303,3579064711052628934726),(1304,157239759593498),(1305,13577312604388730871887),(1306,8966176068551893532811),(1307,15571107975),(1308,1135040711928479954),(1309,1585333595798102089),(1310,1585333595798208537),(1311,228704928890968),(1312,4612208489316651565116),(1313,4612208495364301086808),(1314,9298023808193931911324),(1315,34156139369260889183813712),(1316,106664641511558),(1317,73450914385104509913620614),(1318,8412701700842472407194),(1319,14497235079),(1320,63145348290970494991996903881989120026),(1321,13893189767),(1322,9298253517066983866578),(1323,12987016787981838704669),(1324,111232981865750740874043440),(1325,8412728727938801459403),(1326,94904624852840169098043423),(1327,7784962898852928225354),(1328,14020088512500382638172),(1329,8929151952371149709393),(1330,124258706907271),(1331,1139531116342124698),(1332,14020088512500382269497),(1333,37783101309053012942479389),(1334,12765561280205473407007),(1335,1008925627771322551),(1336,8265096223605025980599),(1337,36573585126059735993524249),(1338,1441218405574606873),(1339,1053962173532463308),(1340,3579082725451138416654),(1341,3579082724901046706193),(1342,986403780672577675),(1343,193528878342224),(1344,73450951463258936370118850),(1345,8966135548799832473746),(1346,869297544366366874),(1347,14497235151),(1348,133605831172274),(1349,309519165923766794971811274812),(1350,86321394548760),(1351,157784281153592),(1352,292766964886265882),(1353,34156139369251542462447686),(1354,9298240006267967611082),(1355,133605831172277),(1356,7158129430352400441490),(1357,972891331985752198),(1358,96768768655375),(1359,13577366650333239771216),(1360,12765709898993713274909),(1361,12765628834750780817487),(1362,12323893258702270578760),(1363,14496194631),(1364,98832305488410670100766730),(1365,9335079443521531822237),(1366,133055538462921),(1367,86321931419664),(1368,1022603758613384357447966777418),(1369,16175087817),(1370,138554908508349),(1371,1585335794821431325),(1372,436899746758778906),(1373,8966135553747634798738),(1374,8634067138824709456011),(1375,133606837936329),(1376,846779546028187787),(1377,15168102535),(1378,1058449279075721355),(1379,1414228699687387195),(1380,1094477526137757862),(1381,8412710713539151020189),(1382,34156139261164601313984526),(1383,1044959370579132584),(1384,7158124910807975280774),(1385,1085496717980852429),(1386,128104850071694),(1387,1441220604597854264),(1388,67707557569739948162424879),(1389,1441220604597854256),(1390,8670987639222433071242),(1391,133606435135689),(1392,65286163660250381290168394),(1393,15168299174),(1394,1094478076094898330),(1395,111225787599529900205940815),(1396,842260551895662712),(1397,15571108047),(1398,1058466323519676623),(1399,68916852324294334302339214),(1400,8966144560948903051468),(1401,1017927327454445702),(1402,114363102224523),(1403,8855274904080005603375),(1404,1085463728873414795),(1405,1876175),(1406,1630414672719790122),(1407,8265136760399987286172),(1408,123616834470152191827386402),(1409,13577348635934797013040),(1410,15570952358),(1411,76171182131347188388020378),(1412,1292559484488859662),(1413,4612231007314788229179),(1414,15167963271),(1415,927828394320977935),(1416,13577312602188029493265),(1417,7600896314770914394139),(1418,8855274911783164182555),(1419,12322934001327489499150),(1420,7600923336362504347663),(1421,4612231007314721120315),(1422,13577312604388730609711),(1423,1135036313881665675),(1424,68915893012529460567990440),(1425,846779545692659851),(1426,7158183480145401471146),(1427,72846193301955953345216706),(1428,7158124924002987294769),(1429,309519165923762277076787503121),(1430,864790096045736000),(1431,7084373979254215532608),(1432,133606434980006),(1433,133606435258534),(1434,102816753819818),(1435,101716571013289),(1436,1441214007528095791),(1437,842269349196808334),(1438,15369650290),(1439,1135026963334570077),(1440,856725236946700783730016108570),(1441,981868288160776281),(1442,76171292771278136769462476),(1443,1058470169058599051),(1444,12322906976431257542726),(1445,12322906976431257542670),(1446,1585320401054588945),(1447,71032804604059206840533146),(1448,8633787863964255625246),(1449,7969939295830436675730),(1450,124256626532487),(1451,11812593799),(1452,103916131229862),(1453,842270998598467723),(1454,1058466873409249419),(1455,129758144512139),(1456,932325396946477086),(1457,10604142622),(1458,8043492043707663343646),(1459,12765628834750780792858),(1460,990912328639144093),(1461,131957033476264),(1462,131957033476281),(1463,936862535571259531),(1464,9298140884736309698590),(1465,842269899086880907),(1466,1085497266528452777),(1467,8855455078859748524200),(1468,72544220164515873135370411),(1469,8375632554165831827623),(1470,7158183480145334190214),(1471,9298167934925336166493),(1472,8855364996965891448886),(1473,7600878300365559554063),(1474,1080994218401956011),(1475,4612208486566060294173),(1476,106394770212925612774662235),(1477,13356005721448725102634),(1478,37783101309056312685486140),(1479,7158129430351393734795),(1480,131956563312806),(1481,8707921672960638042284),(1482,8265069165717538734161),(1483,101167352135855),(1484,96218408640561),(1485,4624869764775942602002249773301894),(1486,98967590600824),(1487,8634098664021563957402),(1488,13960339651),(1489,12765628834200420999194),(1490,13355924648408021327914),(1491,981871590655615114),(1492,819742004003143814),(1493,7600770212331275804806),(1494,9298253512116429856951),(1495,1094477526137757865),(1496,8412728729038312980637),(1497,1769667),(1498,981870489063325789),(1499,134156727894235),(1500,133605361385607),(1501,1058466323049701515),(1502,1085463728873414798),(1503,1094477526137757831),(1504,15570616455),(1505,4462605538603796465946735408185484),(1506,100615917387800),(1507,9298240006267967250602),(1508,1445714310835290154),(1509,133605160034511),(1510,106114617524393),(1511,66195846802871445708161179),(1512,86869069873182),(1513,8375664084311025746090),(1514,133605361016971),(1515,810742502202212376),(1516,1053963823471001807),(1517,1026919682631098536),(1518,8966171583096624423118),(1519,927840490828922958),(1520,981870484633411611),(1521,37783101264017017004220447),(1522,3948017612972643278879),(1523,8855455075558797426822),(1524,8633913996085943459883),(1525,9335061411529963667552),(1526,1491059),(1527,1982646),(1528,5756068766864579731480),(1529,15033327712),(1530,133603750527158),(1531,711654509138894875),(1532,14630674522),(1533,6862891406993494630427),(1534,27505239328232134907518990),(1535,12483190842),(1536,27505239328232134907518993),(1537,133051376934940),(1538,4169432579004432842799),(1539,32342123247851515010080785),(1540,4169401060405050466335),(1541,12322780866295170981919),(1542,1441187618913443865),(1543,1135036313881682090),(1544,1621361843598065703),(1545,106664104763530),(1546,8265069139324829949967),(1547,355810761995763743),(1548,157235464757279),(1549,292764765259030545),(1550,837769598330101899),(1551,16913424579),(1552,11843791580102031720474),(1553,122408351372412926619615298),(1554,123315045737123898500644930),(1555,100616723611694),(1556,27112915043),(1557,13578388967448719925321),(1558,1080988167128268942),(1559,12987070839973862924305),(1560,562982392370028573),(1561,932341891634380939),(1562,4612122917624391098399),(1563,32342160285471891861512206),(1564,264946977058585738129508089873),(1565,1292568831210217497),(1566,2398346975798534291481),(1567,10588723865274370416666),(1568,7018307999974621793804271076630587),(1569,4612231007314721120316),(1570,581900735574761486513669161099),(1571,297140067504077441804152619062),(1572,10551947481162623344671),(1573,864791194214334521),(1574,309514329630174494103362068497),(1575,1135026960918650973),(1576,1292601819042373720),(1577,824254950418817166),(1578,12323469967616364896270),(1579,216198623187427345),(1580,292759816852725777),(1581,96768164479022),(1582,113811266068615),(1583,932341341543014539),(1584,292766964282286097),(1585,842268248410013742),(1586,932341341542989959),(1587,106394770266998495654314081),(1588,842269349196734606),(1589,16241590296),(1590,1876083),(1591,564566551012904980684949651611),(1592,13087719598),(1593,2914878330610391531537),(1594,7158165463545855164550),(1595,4169450606599229636687),(1596,9298140877039728304144),(1597,856730678146176996341057290266),(1598,1589832795231289391),(1599,34155733486838174628380719),(1600,12214992912),(1601,14631223386),(1602,16912924796),(1603,32342344752912628957028366),(1604,12215091228),(1605,4612231007312976248861),(1606,1950108668511100942),(1607,792372901440366748789819793422),(1608,1032515439619671655611617468447),(1609,129357461045743320324849679),(1610,1900739),(1611,76167713706561583562072155),(1612,6863008500583537827867),(1613,8080601732130087682126),(1614,1053944579064004651),(1615,2914842299064660647967),(1616,1053963823470985419),(1617,355821206282387470),(1618,129204831371294),(1619,1094478076094881946),(1620,8855491110951476633678),(1621,76171218961780544252403771),(1622,1080962878159519856),(1623,9298212975316300472413),(1624,132503030833198),(1625,819735405792379001),(1626,1135030266232520905),(1627,104576031436796394391986205),(1628,1026919682966642856),(1629,1288061931101593614),(1630,37782879876059934434238478),(1631,34156102417216046910119953),(1632,3579078221848289452046),(1634,8855491099955487432747),(1635,86447494243346119557873678),(1637,7600896314764337471503),(1638,12483739706),(1639,16107044919),(1640,16107618416),(1641,927825092632322126),(1642,981886981401468955),(1643,837753100084912186),(1644,12987435652987310841948),(1645,133606435012781),(1647,1134990677303369817),(1648,1134992876058189917),(1650,16242032718),(1651,12987588805061992259676),(1652,747788327321254800621033611302),(1653,73449327870485795447595072),(1654,32342160285471891861487630),(1655,23690600479),(1661,1135040711928520914),(1664,1008925627301560472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577927,get4 s2577927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x330e41f83231095 0x2c6c3be4cc98602 0xf345a24b1b8ee2 0x1baa5a2ca8109e2) (w 0x36266ec3f51246 0x3660d280d50b3e 0x21fa671cbe510c1 0x330c671832317ca)) (q (w 0x36258dc3011636 0x2c6a661c00704b6 0x330c37d4b1b8926 0x3d44048cdd1892) (w 0x1a3430b895b019a 0x1d9c40680f516ce 0x2d142498b1b100a 0x216a58dc5e11956))) (q (q (w 0x330e42788071616 0x178c2f084931636 0x96c4b28c849637 0x331c624805d000e) (w 0xb7463d868d0c2e 0x217407a8cdd0e1e 0x124c434884d0efe 0x2c6c65585e1168a)) (q (w 0x24e64c3893892cb 0x11744b383651691 0x2a2c4ea84230dbe 0x257c66884e107e6) (w 0x2c6e27285e69517 0x32ae2f28c7b92ca 0x1a54523894f14c1 0x5543848c6719a6)))) (q (q (q (w 0x32a4423884b02b2 0x1ea42824159907e 0x277c1c081b90b72 0x1afc36f84d90ac2) (w 0xfcc29e875f0d26 0x33442708303060a 0x56419b8a8b12be 0x25942498cab099e)) (q (w 0xcdc641415998f6 0x17ea0accc7b02b2 0x5620dcc423072a 0x14ec0dc430389a6) (w 0x124c54089390bea 0x56418184bf0986 0xad436741b992ca 0x13c42ad868f031e))) (q (q (w 0x202c4ad80f31502 0xc0c26181b90602 0x5645a2896502b2 0xc0e0ae84d28373) (w 0x5645a281b902b2 0x83c04d8ce88373 0x18d41d8804b000e 0x22d43748393071e)) (q (w 0x65c0d285c50ab6 0x14ec1e681cd06d6 0x2a0436a8a950d1e 0x124c18088f51906) (w 0x2d120e6c85b10a6 0x6e40e688070606 0xa520acc96502b2 0x2d242948ae706ca))))) (q (q (q (q (w 0x1b944b389991322 0x275429e83f30dbe 0x2ac36c41b9872e 0x275449a8b66839b) (w 0x183c4988946852b 0xc165a887788607 0x1c3a1c7c069000d 0xe5c570439382b6)) (q (w 0x21a45a28881097f 0x221c42e84931956 0x5660ac884d12ca 0x1dc2261ccc91009) (w 0xc0419184d399c6 0x17ee5138a6c8ac3 0x20244068767072e 0x28fa2b0c45f0ac2))) (q (q (w 0x204c433877d1922 0x130c22f813f0ac2 0x11e45a284cf0926 0x5646558cb5089a) (w 0x130e65584931986 0x257a2b0caa30eed 0x55423c468f866e 0x113465a84cf0dab)) (q (w 0x130e26181591956 0x1b6641e83f310ad 0x284a3afcc4110f9 0x4fc3bf48f5872e) (w 0x213444083970bf6 0x11e45a2885d10d2 0x32d4267845f0926 0x32ac2618159089a)))) (q (q (q (w 0xb240eb89b082b3 0x17740ac44c385fe 0x20f4343876c8bf7 0x322431284e08d0f) (w 0x2b3a312c92d1906 0x24d627e818d09fe 0x25224a3c5db02b1 0x6bc4af496581a6)) (q (w 0x26c66688c8909c2 0x203a4e1c9c31405 0x6be4068745035e 0x334427084bf12bd) (w 0x259424980d3097f 0x289e0698c8292cb 0x25964a385fb12ca 0x252451fc0c70e49))) (q (q (w 0x212c3a582ff0066 0x1cba530c83f100a 0x2d9c3a9887f14e6 0x31c6738693125a) (w 0x2fdc4d884d3035e 0xfcc55c41af94c2 0x213c3b7885717c2 0x124c4a381af107a)) (q (w 0x16320d7c9650bf6 0x20fa4d8ca830156 0x1a1a269c49309a6 0x12042b046878926) (w 0x1a4c0638ce68ac3 0x1a1c25f8561125a 0x131c49c842309a6 0x17ec24981590992)))))) (q (q (q (q (q (w 0x6be4a381af12ca 0x8c411e80d9000d 0x22ac4c880cd14b2 0x1b8434f86991906) (w 0x201c427885707e6 0x251c0d7883d10b6 0x8b20d7c4930bf6 0x173454044c784b6)) (q (w 0x13320d7c1af02b2 0x2a0427883cd074a 0x134e1ab8afe899b 0x5622fdca8f1439) (w 0x6be0d786878bbe 0x3dc58b8aa91549 0x2d041cb8b4901f2 0x15841a0875d0eee))) (q (q (w 0x1894349456187e6 0x297a312c94909b6 0x29bc4af4939872e 0x6bc271844d09a6) (w 0x2594063862492cb 0x134c23c845f0926 0x13340d784e3089a 0x18960d7815909c6)) (q (w 0x1c06989550ee1 0x21844af85a712f6 0x2b7c433883f0aee 0x217c55583910712) (w 0x56431284c5035e 0x13bc0b8852e92cb 0x3e407b86670bd6 0x2d9c19e80210cd2)))) (q (q (q (w 0x24b44cc8895154a 0x284426c869312ce 0x2524668839707e6 0x31f4003402189c2) (w 0x1c94164897b09b6 0x3de402884b108e 0x24b462485610ebd 0x1a7c349861712ce)) (q (w 0x1c24980d309b6 0xe2401080f712f6 0x124c23c83770722 0x86226845f0aee) (w 0x210c4c3893910d5 0x117c2498021116e 0x13242628947035e 0x864b281590c4a))) (q (q (w 0x3de2268adf08f1 0x3dc45b85011501 0x132426281af0042 0x320a010c1590c4a) (w 0xb2463f800712f6 0x22dc1c883890e4e 0x201c42788571556 0x84429883d10b6)) (q (w 0x251c31284c50992 0x860d781590926 0xcba07bc97b000d 0x1a1c01040f991d6) (w 0x56631c80068043 0x34c00c80150d89 0x161c60f85d30a66 0xd2c1a4834717ea))))) (q (q (q (q (w 0x8624982dd0042 0x1be40d7c0e91871 0x1fbc3fb87430eca 0x132627284ce86ef) (w 0x1dfa267c5a70e81 0x21343ad8881142a 0x1df407481328ac3 0x1f402945d38eb2)) (q (w 0xc22f5c2f50f12 0x7a406987fd0b4e 0x18a2f5c5eb02f2 0x1c37c87f3072e) (w 0x1c32312c7ef0fee 0xe5c4af85a700c6 0xc4003894909c2 0x32c06885eb01a6))) (q (q (w 0x32d422684788bd7 0x5042f58a268ccf 0x4b465080210926 0x13242f0812b024e) (w 0x9d40ee86dc8257 0x19a61cb8a7a8bd7 0xbd2343c0ab16a5 0x3332362cac11826)) (q (w 0x1b160b586c5018e 0x36230acac10c29 0x2d5c30a8ccd019a 0x4b401086c504b6) (w 0x4ac26485e1024e 0x1a7c30b841e81b3 0x1d943f98cd709b6 0x17dc09b89508d8b)))) (q (q (q (w 0x1c118821b0c66 0x15645ba86dc8bef 0x24d42fb8c1303c6 0xbcc0e8827504f6) (w 0x5ac587862505ea 0x4b401084930836 0x1c26485e1024e 0x3b407841e38256)) (q (w 0x196445586df065e 0x13d4277868d125a 0xe5c35a847f02ea 0x252421188eb09c2) (w 0x74413d868712b6 0x54c36282f505e6 0x842bb849303c6 0x13242f08127025a))) (q (q (w 0x36606c812b000e 0x3643f88ae51905 0x1324093812d0042 0x1784070866681b3) (w 0x136c4af40d981b2 0x1ffc5728c8481c3 0x84096812701b2 0x186431c40d98992)) (q (w 0x17ac17940ed84b6 0x69c19840f185ea 0x5d647881f28257 0x2b9402680fd02f1) (w 0x178c06c41e38246 0x1b7c2dc8ae681b3 0x1adc4cc891b0d7e 0x23d2198c3f30a7a))))))) (q (q (q (q (q (q (w 0x2c6a20dc689139a 0xdd447744f581b2 0xdd40d385108b73 0x3f40bc82f08bd7) (w 0x2b0430a85f791e2 0x1a1c00881f28c2b 0x247c3c141f396a6 0x4fc0a087250e12)) (q (w 0x4042fb4619908e 0x18962898c768bef 0x18ac3c4803903b1 0x28e42f586a70866) (w 0x13b427781fb0f1e 0x6e41988a130a5a 0x1ff43f983970a7a 0x1fbc3fb87ff0ff2))) (q (q (w 0x6e610a85770926 0x143c290802515a9 0xc5430a8375034e 0x33320dcc15d0372) (w 0x7663f98007022e 0x1b520f9c15503e5 0xbcc2c281f3089a 0x11e425f41f3862a)) (q (w 0x7cc3c7894902aa 0x78c0a185f70926 0x32d40dc81d9062a 0x13d401080d902ba) (w 0x31423c41f38992 0x18ae527844d0bef 0x49c17985851199 0x18ac01081d9062a)))) (q (q (q (w 0x132c1af8cb506ea 0x32d40dc862b088e 0x36427a84c902ba 0x2c920dcc1f30042) (w 0x1484295825103a2 0x69c2f58bc109da 0x320a0ecc3150c2a 0xcc40ec87bb022e)) (q (w 0x14f40ae8cb5109e 0x1fc442a885710b6 0x124c0dc883d10ba 0x13d406c84c90042) (w 0x45e09380f081b3 0x2d120dcc1e902f1 0x1f6206cc0d909ca 0x7663ea87e10dc2))) (q (q (w 0x33320f9c1ed0819 0x332c64342518042 0x1fe2198c7ef0eca 0x2afc29d88b50c4a) (w 0x1fbc2498a8106d6 0x36401087f51556 0x1d1461b880c8993 0x13d62ee80d88997)) (q (w 0x2612295c5a710ed 0x362312c0610492 0x30c23c462b8bb6 0x320c25f844d0c73) (w 0x13d426984931292 0x169c42d44bf8c56 0x1b844978cb68ccf 0x13846688c8912a2))))) (q (q (q (q (w 0x12fc4a4866712be 0x12fe27a84930c56 0x2854315c0310ec5 0x1f843708693125a) (w 0x1d043ec87df0bb6 0x124c25f87d70faa 0x2ac225fc4f501b2 0xe5c37086930c72)) (q (w 0x3642ee84cc89eb 0x31fa25fc4bf099b 0x22143be823d193e 0x16e428f81168c73) (w 0x31fc44241178c2a 0x4fc30c89af0b4e 0x169c31c884a8a3f 0x45c003895d0a3e))) (q (q (w 0xc7c249852b1556 0x147e06c85db098a 0x2ac4003845f1405 0x2aac1f98693022e) (w 0x1f7c3f081d9072e 0x1f543f287dd0fb2 0x124c540851f0fae 0x12fc2628251063e)) (q (w 0x256c06c85cd0bb6 0x1dda08bc0d90bbe 0x3b43fc41d996ca 0x1c49686930dc2) (w 0x1d941bb8331142a 0x3b63a187ef0fee 0x13d4349844d1561 0x3b42ed87f90dc2)))) (q (q (q (w 0x124c2ee87f309a6 0x1fbc1cb811701b2 0x3b601087f70fe2 0x1c741648c7f01ed) (w 0x2b8423b83910712 0x2aac3f985db0ff2 0x1fdc1cb80ed098a 0x1fc43f787fd0fd2)) (q (w 0x36401084930fea 0x13409140ed822e 0x103434d40f795ca 0x9ec2e885c9118a) (w 0x3b608b80d901da 0x13243f94251899a 0x3b406c8251098a 0xb2454740ed8042))) (q (q (w 0xc7c0938ae48663 0x36408b80ed04a2 0x32ca06cc117066e 0x3c00a8019140e) (w 0x1fb441b834b0692 0x2222010c02101b2 0x2ab206cc5a70b52 0x5e2076c0f31762)) (q (w 0x1a08bc0d5019a 0xd2c3ba41278456 0xdde4a189d284a3 0xe4609988a317f5) (w 0x24ea25fc061026d 0x9454d44c98736 0x134e11e8984899b 0x13d6034823d193e)))))) (q (q (q (q (q (w 0x147e03082491221 0x1992076c4b101d9 0x24822e4c46108ce 0xf622e6c39703ae) (w 0x22e44b3821d13b2 0x23a444d8ad68c33 0xae411881588c73 0x8c411f81588ccf)) (q (w 0x2ce4333832a82b3 0x45c1134667865a 0x34c3f146a78b3e 0x178444146c581b2) (w 0x1d7e2ee888a8dab 0x25f43bac05d1309 0x1a742cf81e90462 0x1c0d280d5019a))) (q (q (w 0x222439982c91836 0x3643f183371022 0x282406386c50ef6 0x1f8a3ddc0d90fc6) (w 0x1d7a441c0d9018e 0x1fec44c864d15ae 0xcdc40887330592 0x247e44480d90fc6)) (q (w 0x2164497c3a913c1 0x228c34e884900ba 0x35406684bf026e 0x1eec3fd8883123e) (w 0x1dec06c87e31412 0x1fee0b087bb8d8a 0xb6616c823d0da9 0x1dec1b7884900d2)))) (q (q (q (w 0xcdc40882c90d8a 0x6943e381971112 0x212236ac0d90fc6 0x220e02e806911e6) (w 0xb6248fc06f07c9 0x6943e386d51106 0x1b143bd87bb032e 0x20443fd87330592)) (q (w 0x222406c87e3066e 0x1b560ad87ba85b3 0x20441648a0f0ebd 0x222406c87e3066e) (w 0x24e644c81368ebf 0x1b543ab890f0ebd 0x1b143bd87fb0e66 0x21223afc05d0dab))) (q (q (w 0x1fee034888306de 0x96c5c881f309e5 0x1c629897d045a 0xb643af86d50ff6) (w 0x1b143bd80d90fc6 0x25bc42442d98f76 0x1cca362c05d00d2 0x1f8c4448469018e)) (q (w 0x1b5616c886501b2 0x13723afc06907b1 0x20423ddc3eb092e 0x1fee06c87e3066e) (w 0x2c5a34ec0cd0d39 0x1444f0481192e2 0x1a7606a869c9107 0x2612487c1c71229))))) (q (q (q (q (w 0x31c3bd87330592 0x17444487fb01a6 0x694113823112fa 0x1dea48ac0d90fc6) (w 0x3643f180d3130a 0x96c38549478ff6 0x2614449884900c2 0x13cc11889e10592)) (q (w 0x1443bd8733121e 0x1240f481ed0b3e 0x245434e80d3018e 0x3643f18889034a) (w 0x2c2409b490f8ff6 0x1dea4aec05f122b 0x1dee06c87e301a6 0x157a4b2c1b10431))) (q (q (w 0x1a744f083ab09e6 0x212402e80d90fc6 0x243c3e3877b00d2 0x1f1c03488490826) (w 0x1f1c362877b121e 0x137a362c77b121e 0xf941f4896f8daa 0xb64432806f06de)) (q (w 0x1a4c06c87e30d3a 0x1dec36281371132 0x27362308c46930f 0x13741dd846908ce) (w 0x27321ddc3d709be 0xa4410049cd88d2 0xb2453a894701ba 0x1f1c3fd87a50c76)))) (q (q (q (w 0x19343088605121e 0xeec1f783eb139a 0x184c33a88990d26 0x2124362877b026e) (w 0x1f8c0638733130e 0x20c406c82d910ca 0xb24444494790e2 0x251c331844301ba)) (q (w 0xfbc1f589cd09b6 0x21c44c388490776 0x1fec16c88651062 0x3643f180c70e66) (w 0x184c33a86110c0a 0x1b1409b88990d26 0x24fc42c43bb8ef6 0x25dc5128439092a))) (q (q (w 0xffc61186651116 0x137c26d83e914c6 0x21cc34e80d50daa 0x3643f188311066) (w 0x17cc09882d910ca 0x242c0d8828b0302 0x25740fd87a51836 0x21c43fd8c610476)) (q (w 0x17c09b88990d26 0x243c3e383bb0e16 0xfec4b740d98ef6 0x4dc44c869301b2) (w 0x1dec1dd870b00be 0x243c3e382d910ca 0x7ee30b813681b3 0x141216cc5ab0bd9)))))))) (q (q (q (q (q (q (q (w 0x259431143bb8376 0x37404f813287f7 0xe160858384813f 0x2ea1ffc011171d) (w 0x4bc228829b01c6 0x4417a82f30086 0xe244fe40bb8202 0x1b463440e3871a)) (q (w 0x3194040817a8537 0x9e405482f6871b 0xed61da83e684f3 0x10e608880ad0765) (w 0x4a20dc41b1209 0x14160f48b3b13a2 0x14422d5c3f5117d 0x29141154623834a))) (q (q (w 0x4c0068b9a8d3b 0x21846038770801b 0x20402946c58e0a 0x1b561d48a2515ea) (w 0x1c2e10181fd05c9 0x1e2a399c8eb1895 0x6400d477b8152 0x1e9c474401b802a)) (q (w 0xe443f847a581ea 0x22ac33341f983f2 0x1f1e1d384908723 0x26123f1c31505e9) (w 0x3c23fdc069193e 0xcb417c813301ca 0x2c92418c8ab0c2e 0x92e0ee83130496)))) (q (q (q (w 0x8f447080690069 0x72402e8c54806b 0xc4e0ce8697045e 0x1372419c4990dc1) (w 0x126c24148498802 0x21960d38c6490b3 0xf92147c28f07c9 0x4dc3b1407980f2)) (q (w 0x87c3df8af690e3 0x3ac42c4873843a 0x7fc14889a890b3 0x27c06e81b7003a) (w 0x7609b80df065e 0x279a04fc41713e5 0x105e1f183e50712 0x45624381150915))) (q (q (w 0x89c59b820b1959 0x741954889853e 0x89402382f6803b 0xbe4547422583d2) (w 0x20bc08b8b369117 0x22fe65682b1044a 0x2cd2487c1e91669 0x20bc45f890f022e)) (q (w 0x77444482f0905f 0xadc15982b1105e 0x9ec45d42b1834a 0x69456442b18562) (w 0x33406a86a0856f 0x215c07a87f8905f 0x15c4028822a9113 0x1f43b08aeb13c2))))) (q (q (q (q (w 0x8442eb85589177 0x86611e82188ab3 0x2c022ebc2550d2d 0x7b429c48bf85f6) (w 0xe9c622490f8756 0x251e3268b38927f 0x44088873d0765 0x257666b867c8e7b)) (q (w 0x7ac11581bf0d75 0xc7c07d82f492cb 0x10544dc808e92df 0x10560f78b22811f) (w 0x316a4c3c3e91335 0x1baa4d4c231047a 0x1b724e6c249113e 0x66c11389d9849e))) (q (q (w 0x8f44ef419b84e2 0x66e0f4819a93fb 0x2052501c22f000d 0x1dc2504c887047a) (w 0x25c46054a1196e2 0x2e544314a159832 0x4044c947098e12 0xeac27949938226)) (q (w 0x2432513cae313c2 0x12643344a5f89fe 0x29865d088188cd3 0x298e40286691011) (w 0x607a80010269 0x1a537c8990265 0xfdc1ec4a73849a 0x158c1be83ba94eb)))) (q (q (q (w 0x26641ca8a1286fb 0x33c0f6897c94f7 0xf9a067c08913ee 0xf924fbc345068e) (w 0x19021e0c3e70782 0x253c17184810af6 0x3d4307893112d6 0x2da2240c49911d2)) (q (w 0x124c24c883d085e 0x1d2c0f182f90066 0x201423482c90882 0x212c06a8a3f066e) (w 0x307c2f0883f109a 0x2dbc593457b8bb6 0x2a1c21486419372 0x1244414a3f86de))) (q (q (w 0x13c02389e09503 0x2a0613d8a8105ee 0x176c54080cd11ed 0x942b6899a9517) (w 0x2a2c0d483730a1e 0x2ca4003457b8af6 0x22643268b39065a 0x394085876d0266)) (q (w 0x9ec13c82f70f26 0x2a2e19b88051032 0xadc003823d0c59 0x35417c8a8b03a2) (w 0x65c19b8805108e 0x1e4a547c57b0566 0x2a3c54ac8c5094a 0x1e4a547c0d504f6)))))) (q (q (q (q (q (w 0x3bc41e4793819a 0x205c3b6813317aa 0x66431380d30f22 0x19344d5801f1132) (w 0x1c59c823d0c5a 0x2f7c0d68793044a 0xa7c54581d1040e 0x2a3c5648a9505f2)) (q (w 0xcdc1538847100a 0x7e06a857b04f6 0x9ec2c485cb1759 0x1ce44e2877e81df) (w 0x193c44c81350ede 0xd2450341998c9a 0x12940d6c17902fa 0x1ee456442078246))) (q (q (w 0x81c2068a0701de 0x7e06a801f1502 0x25da077c5010411 0x11bc2394209923e) (w 0xa7e08589bc844b 0x81a1ffc01507fd 0x2ecc4d6420781ee 0x15ee4bc8abc88e7)) (q (w 0x10e2313c2dd0f7d 0x4c420f44398022 0x360ca800c883f 0x1caa0cac0090411) (w 0x42c2824209802a 0x18b600a893e8a0b 0x1412104c0110411 0x5451f450580fa)))) (q (q (q (w 0x8ec44f81348e57 0x8444d3479380be 0x227e0898b5a8f7f 0x31740e480871141) (w 0x4da450c37311de 0x8c454e48119022 0x2430d8472927f 0x2bcc571802706de)) (q (w 0x32ec0738a0a934f 0x216c482887e935b 0x21fa4dec88d0eb2 0x1c3442d8bb5035e) (w 0x6120d7c88d0eb2 0x132a4e2c0d5019a 0x201c40488050c86 0x1dc451e877c8997))) (q (q (w 0xc0418188e88c87 0x15862b0885c8607 0x220442e89550ffd 0x1ff2440c84d0efe) (w 0x1c6a51ec71d0592 0x2a0639a8a3f8b4e 0x1a5a545c31f0c29 0x1a547c5170392)) (q (w 0x3d43f74a9598d2 0x2e8a54ec76d107a 0x126c0194aa381ea 0x2aa660e81f0954b) (w 0x462555c9690dc1 0x9fc2c64ab19376 0x11c08c4abd8866 0x2c008808c8233))))) (q (q (q (q (w 0x16762ce885c9583 0x1836624860d1459 0x218c3828b9513e9 0x21841cb8771107e) (w 0x168a4fac84f107e 0xe5c2944a2d889e 0x2b86641894909c2 0x29e29480a707ad)) (q (w 0x107a294c6d70d71 0xe443744af58c2e 0x23fc57a869e8723 0x1de257ac7f119ae) (w 0x16563b687710b2a 0x322257bcc150ee1 0x12644264aff8936 0x1de403488469613))) (q (q (w 0x22ac197895a9637 0x108c5504b238d3e 0x1a4c4cc8ae09543 0x11a438f4b2589ba) (w 0xcac3588ae09653 0x2cd6276895b09e2 0x25fc3a1830d0ffd 0xfc08c812e92ff)) (q (w 0x2c26584883c8233 0x2a1a4ecc25513b1 0xe341174b418b0a 0x2d1611d8702871b) (w 0x2d462a681531911 0x219c5a8814712a1 0x4ac4784b518bba 0x238411880071312)))) (q (q (q (w 0x1a7c45585df1646 0x2d444754b5b84f6 0x23ae13d883716b6 0xc3c2a680c312a1) (w 0xcb40d082bb0a82 0x92415e8b2301f2 0x1a7c45588eb0e1a 0x219c16e85df0b7a)) (q (w 0x1f9443a87a90bba 0x3bc29c41a184f6 0x9540e740ef8a66 0x8f400341cf833a) (w 0x203c1f98804857b 0x2a40be858c861f 0x293c1d6848b1492 0x3092299c8cf085e))) (q (q (w 0x14e626d84df07de 0x124c2e2853b0ae9 0x171621783cf0916 0x23ae38982c90ef9) (w 0x2f125a8c0c701a6 0xdec08f4b5b81a6 0xdee0e88ba4823f 0x22ac4c88b030651)) (q (w 0x24ea194c6e90dca 0x2a1c223894116de 0x32fc3ef46e586de 0x2c0e3f087410dee) (w 0x2d960748bf70e85 0x13143a887490979 0x2f845b287f0898b 0x1d2c17f880496cb))))))) (q (q (q (q (q (q (w 0x2dbe0d2800696cf 0x1c9a5bac15b0e05 0x303439a4b8f9146 0x32643eb4b959026) (w 0x29be537864c9737 0x2ab25d1c23d0ac9 0x12c54d4aad93da 0x2ec6468893b07ca)) (q (w 0xb243a083370e89 0x47c26d42c38586 0x1a4c196832b09ba 0x183c44c860b0c9a) (w 0x27740104bc585fe 0x1d640a0870c97bf 0xb0e161871097f7 0xe041c180950acd))) (q (q (w 0xe0e27880ae812b 0x102a603c3f3145d 0x102e2ec812f0bb6 0x177c4098733142d) (w 0xd741aa8361116e 0x199a50bc2f908be 0xd5444284db123a 0x3272606c3371026)) (q (w 0xcac17082b911be 0x1a7c11888ab0bf2 0x204c3fe84db0bd2 0xbe450b833704f6) (w 0x17a613483bd08be 0x102c54c88f9000d 0x1ff460682ff0eb2 0x117c1aa827b04fa)))) (q (q (q (w 0x10ec276887f08a2 0x177c4098b850a76 0xef42ed8557041e 0x113c22685d906ba) (w 0x68405582808817 0x22140c7840b09b6 0x177c2ed85571026 0x117c1ae85e90bb2)) (q (w 0xef443f844f089a 0xc7c57f418f90b6 0xbac245885b031e 0x2b820c7c445089a) (w 0x13641f4899914ee 0x14f436f86e71236 0x63c4468c4f13aa 0xbac21d848b09da))) (q (q (w 0x117c1ae80ab0502 0xef443f8445089a 0x23fa0c7c29905f2 0x204c4d7832b123a) (w 0xbe40c788850bc6 0xd8445b87e508be 0xaa20c7c35d06aa 0x17bc61441a183ae)) (q (w 0xb945d280670afa 0x18fc4cc88ed0832 0xd8a033c1d71172 0xb92140caed01c6) (w 0x169440942eb8ce2 0x102e47887c486c3 0x151a20cc311194d 0xeac21643118622))))) (q (q (q (q (w 0x136654d836f088b 0xef61de8adf06c5 0x7ea2a3c0f50909 0x226c451455780be) (w 0x68a2f4cad70afb 0x8f41e541a38012 0x124c2468b3e8797 0x2cfc2178b7e8bdf)) (q (w 0x8c411e81268ce3 0x53c06d86ee824f 0x179c5db874d046a 0x9a449883270aba) (w 0x1acc50984ed0b12 0x17042c8858f072a 0x1d643ad853d129e 0x1d0c2ea84ce81b7))) (q (q (w 0x253c2e0859101b6 0x14f4028804f0eb2 0x199c64440db8eb6 0x1d2406d82358c9e) (w 0x8d63a4823481b7 0x28d439c8c490e85 0x169444c875701a6 0x1c11e832d0c9a)) (q (w 0x144027875912fa 0xc9e1d6874d0096 0x3222267c97d1911 0x36e06d8753064e) (w 0x1d4c33386b111e9 0x12843a684ed09e2 0x1d242d2875713ba 0x32243ad855d0eb2)))) (q (q (q (w 0x34c5fb432781b6 0x1d4c48c81d105ca 0x1d1c39d863f00ce 0x1d5c4a389dd0e9a) (w 0x36c64487590b4a 0x19e1938007047a 0x14f40bf832914d1 0x16943ab89190ea6)) (q (w 0x11c09384cf000e 0x1d1c39d8067009a 0x3224153875b0eb2 0x44c0cc406781b6) (w 0x1a44ce8b3901ca 0x1d5c069827b0e72 0x1d0c64487590b4a 0x133a06dc23d00ce))) (q (q (w 0xc9c0ccc1e9008e 0x19c3a180db000e 0x36e0c589ea80cf 0x2414f828d0a09) (w 0x9c4644429f83d2 0x2592138c319118a 0xc9e0f485370096 0x32244ca84f30941)) (q (w 0xc742e782cf064e 0xa7c138819905ea 0x15743a4875103d2 0x2f844ee87568333) (w 0x1ce437789cd0b4a 0x11c03e804b00da 0x1d0c3ac8c8912fa 0x1d320ccc0670332)))))) (q (q (q (q (q (w 0x13b42798ba513ba 0x322411a86b30942 0x13402881ed0ea6 0x6642ae874903a2) (w 0x173c02782f48333 0x1d6211ac8e51232 0x664003874f1386 0x19c2ee874f07e6)) (q (w 0x25fc07b8c0280cf 0xbe4138c7590333 0x17744e1874e859f 0x19c3ac8c89059e) (w 0x1d3c2ee8270859f 0x19c17c82cf07e6 0x16cc24442719912 0xfcc19786570caa))) (q (q (w 0xb3c06382c2859f 0x6942cf82310eb2 0x9c439f85dd0e9e 0xbe464481991912) (w 0x3222033c75900ce 0x19c3a28199866e 0x1c16989c280cf 0x15743ac808100de)) (q (w 0x17743a780670e96 0x133a138c5df0e8a 0xfa44e1873f009a 0x1d141388aef07c6) (w 0x1d442ee85df0e9e 0x19c3a587590e92 0x49c4bf878c84e3 0x6660cc83e90e8a)))) (q (q (q (w 0x2bbc1f1804d0226 0x19c3a587490ea2 0xb3e138875b0a7a 0x12442d2842f0ead) (w 0xb3e3ac82cf008e 0xa041b186f30ead 0x14dc22383cd0b4a 0x11c02487c7091a)) (q (w 0x1d2c3ac87490ea2 0xb4e167875300ce 0x44c29b853b0331 0xb4c57783e3009a) (w 0x19c3a587490ea2 0x66613882cf0ea6 0x24643a180010ea5 0x16943a087570baa))) (q (q (w 0x1c39c87590b4e 0x11c024808100fe 0x1d34033874b00ba 0x19c3a589e10332) (w 0x7e416188ae8333 0x1d140638739024e 0x1d5c19b80d30baa 0x12c1d485a51912)) (q (w 0x1d2c0cc804f00a2 0x25fa033c75900ce 0x233a0ccc2f901ee 0x124c59f8671009e) (w 0x32243ab81990646 0x17843a787590b4a 0x178c3a285db0eb6 0x3222033c0670eaa))))) (q (q (q (q (w 0x666219858d04fa 0x2c32138ccfb149d 0x6a464442c38056 0x19c0cc86a3161a) (w 0x9c0d38c2c8333 0x142c0e58b90804f 0x664033840c8353 0x247433e40679912)) (q (w 0x19c601419991c2 0x1f0429a40678eb2 0x69c0128228859f 0x1f5c217857b0f0e) (w 0x170c2938493090a 0x2943f285b10b82 0x2fb406c826f013a 0x8c412185ed0c6e))) (q (q (w 0xcac0e881d5050e 0x193417282e315b6 0x2264498896b129e 0x1f6c3c281330c1e) (w 0xc043c980070a46 0x29461f8132814b 0x32c35e40a58602 0xbd2114c0d103ab)) (q (w 0x122c5418bb70172 0x249c2ba40b9885e 0x29142f3895f0656 0x174427288130e66) (w 0x124c1e780c3066a 0xeb42ac82f905ee 0x2f5417a8491025a 0x169c114810d0916)))) (q (q (q (w 0x16a406c82a7085e 0xce407c8812825b 0x14bc4d982090462 0x1a7c34988ab1332) (w 0xeb443f83950186 0x32c5ea80b909da 0x10bc0868491025a 0xa9c2d480d90452)) (q (w 0x2f2456b42438b4e 0x32144098733193a 0x33642ed85e300ee 0x30c272895f19ce) (w 0xea41ca848b0926 0x2e427683ad10fe 0x4b43fe80cb17aa 0x8a4217810d0922))) (q (q (w 0x169c15385a901b2 0x116c54140778486 0x195a121c1ab025b 0x204c399886707e6) (w 0x8c4131884b0a26 0x243c45a85df0bba 0x90c58f8b4716be 0x344061822908b6)) (q (w 0x32c29185a71506 0xa9c2d480d909e2 0x9be0318bfa84c7 0xc944af811b189e) (w 0xcd442585e1000e 0xeac5838b1f0422 0x8d420a8299072a 0xe144c681ef16be))))))))) (q (q (q (q (q (q (q (q (w 0x169c068822915d2 0x16a406c84f100ee 0x2e52131c263054e 0x5340a3881305fe) (w 0x1a4c26e83f50e1a 0x2164346892d1156 0x98c43f83970936 0xa9c03b8c830b4e)) (q (w 0x144c0968508828f 0x16a406c82490cae 0x247456b412d854e 0x176c6428b89050f) (w 0x257c1fa812d19a2 0x5140a088130e66 0x320c3ac8bfb0286 0x169c3fe80c300ee))) (q (q (w 0x4b615380cb07a6 0x1ccc5da8685141d 0x17740a88c851026 0x46c075814712be) (w 0x21fc03b8c83025a 0x1ff415380c304c6 0x22ec22a412d8b4e 0x2bac579876115aa)) (q (w 0x7a4135429981a2 0x179a135cb7d0a0a 0xcd42e58325028a 0x1c320c5c1890316) (w 0xb4e1f483f70136 0x22ac2ef87831025 0xf5429e8679190a 0xbd402182d31526)))) (q (q (q (w 0xdc29081c90316 0xe5c06187350a26 0x1dc641826310fe 0x161c1b58365000e) (w 0x4e413581ab08b6 0x4b4068883710ee 0xa9c11482991096 0x169c44285a901b2)) (q (w 0x256c0a683b8806f 0x22ac31a8783043e 0x10c16983d50cf2 0x62c0cb82f503a2) (w 0x2b3c28581bf0386 0x30c39a8885006e 0x320c131887f072e 0x161c1b2800700ee))) (q (q (w 0x4e413581ab08b6 0x4b4068883710ee 0xa9c11482991096 0xde2d480d90b4e) (w 0x1ccc6278b8704dd 0x178c4af8c851026 0x163c01b85e10bb6 0x1c0d5845b0b0e)) (q (w 0x34443b883704d6 0x98c43f83970186 0x4b409c80771906 0xa9c11482991096) (w 0xde2d480d90b4e 0x204c399828719b1 0x1d640a1813f0282 0x169c153884b028e))))) (q (q (q (q (w 0x1d640a18b94825b 0x120c42c852f05be 0x1a4c455892d1332 0xe541f484dd0d3e) (w 0xdbc4f083e50186 0x98c43f8c83025a 0x313c642803709da 0x169c03b82a70bb6)) (q (w 0xbd40c782f6825b 0x4e402889b90e56 0xdbc4f083e50452 0x1dc6418877106e) (w 0x1ff415385db190a 0x16a406c85a7025a 0x2dc2fe8054828f 0x1514365865f0c16))) (q (q (w 0x1184233864f0a86 0x11045078b87166a 0x1c0318bfb061a 0x1cd4399803904d6) (w 0x34406182290272 0x20d443a8877106e 0xe5c40985a901b2 0x169c131887f1096)) (q (w 0x51c15380771906 0x313c09687fd0bc6 0x321401b85a700ee 0x257a02ac2a70bb6) (w 0xa9c02a80638bc2 0x2de2ee8c8480ab 0x1ccc644870d1656 0x52c0a2814f1026)))) (q (q (q (w 0xa9c03b8c8302a2 0x154442826310fe 0xdec093412d8b4e 0x339c3498b231332) (w 0x169c40988851096 0x13720a3c2a70e66 0x1441f481271646 0xdbc4f080790452)) (q (w 0x46c24d816d028e 0x98c43f80771906 0x154442803709da 0x169c409812d12be) (w 0x25a03cc2a70e66 0xe428c8057037a 0x150435e86ab0bfa 0x344065861d0cbe))) (q (q (w 0x10f423386c30aca 0x21244cc89910bfe 0x2c8c326865309be 0x1004124865701f2) (w 0x1cd4399807917f6 0x98c43f883510ea 0x154442803709da 0x204c153812d12be)) (q (w 0x30c2ef80578b4e 0x1a4c53d89e080f3 0x320c2008c2f164a 0x169c43f853d054e) (w 0x1c340a68056812f 0x1e46428c4f012e 0xa9c096895f0186 0xdc276826300ee)))))) (q (q (q (q (q (w 0xde2d38055110a 0x7444b78a571911 0x259c3598693174a 0x212c1cb8b170ce6) (w 0x98c43f80771906 0x257c01b805d0b4e 0x5d202ac2a70bba 0x224042807f15d2)) (q (w 0x20dc2d480d900aa 0x15601b82630b4e 0x8a202bc07f0451 0x2e944d9807980fa) (w 0x15458b86730d66 0xe5c02e85dd12be 0x21fc01b80571096 0x1dc64185a704c6))) (q (q (w 0x169c0ea4055854e 0x2b342928920810b 0x1c3400383f7047e 0x174035807d0113) (w 0x17ac0388088812f 0x1542768097010a 0x15c425839700ba 0x169c131887f006e)) (q (w 0x15615380771906 0xa9c02a85db19a1 0x18c62785aa80ab 0x15c425839700ba) (w 0x169c131887f006e 0xa9c02a80771906 0x1ae035822880c7 0x169c01b80630e1a)))) (q (q (q (w 0x169c035803680c7 0x11fc0a18bb480d7 0x1af41a6809d084a 0x1aa454f80830a32) (w 0x1afc4ad80070cda 0x8fc352865912d6 0x19cc4b382470492 0x2d2c56684ef012e)) (q (w 0x1ac38683f7014e 0x321403188850a7a 0x15c425839700aa 0x98c43f803700ba) (w 0x169c3be80771906 0x38202ac5a9054e 0x281424589ed0926 0x39407a891b1906))) (q (q (w 0xa9c56d80a50caa 0x117c2d38877106e 0x1ae2ed8c8480af 0x964386881300ae) (w 0x169c3be82a704b6 0x256a02bc23100c6 0x176c64281a10bc6 0x1c43f8231054e)) (q (w 0x169c2d480d909e2 0x3d4052806a80e3 0x1c34409842f1906 0x1c412d825900ae) (w 0x21fc031877d054e 0x169c2d480d909e2 0x122c1b586f480af 0x320c217888f140a))))) (q (q (q (q (w 0x39407380f50eb2 0x9643868813014a 0x20dc031877d04b6 0x364278887f10ee) (w 0x321402b85a70b52 0x320a035c2a70bb6 0x1de56580719802 0xd642f08af11969)) (q (w 0x364153807706ae 0x230443b88370b52 0x17c476862f1262 0x18c2d3887f0efa) (w 0x233c038407785ba 0x1acc297839500ee 0x1c3402f88ed0c5e 0x32740d0895b04ca))) (q (q (w 0x176c642806b000e 0x13b4278887f00ae 0xb742d480d9054e 0x8c403185a70efa) (w 0x7446078c9c80af 0x300454b8c8280d7 0x98412e870d173a 0x1ac154895b04ca)) (q (w 0x36415385db190a 0x169c3be82dd0b52 0x1c02b823100c6 0x2b8c2b8828e80d7) (w 0x3212038c36f15d6 0x1bac2ed8c3f0602 0x320c07a80711096 0x1c345ce8813152e)))) (q (q (q (w 0x96c12a824f04b2 0x364153805700d6 0x18c2d3877d0b52 0x1ae1808c3e80af) (w 0x3d42f188131146 0x18c2d3877d1906 0x1de2ed82a7190a 0x20e571802b15e5)) (q (w 0x122a042c3c106c5 0x1dc2178abb015e 0xb742d480d9054e 0x10bc054848a8113) (w 0x2f742f08478812f 0xfa4464895e813b 0x31404e88d10bc2 0xac287845f0716))) (q (q (w 0x25c35e83751772 0x10bc245857b01ca 0x13c42d3877d054e 0x22403b85a901b2) (w 0x2b7c4f3407780c6 0xdbc1ef8bb117b2 0x225c5e540898042 0x25e01080891372)) (q (w 0x253c2c58ac70b89 0x1a7c34a858f0bf2 0x321418084db1482 0x17842ed881312be) (w 0x124c02b845f0bc6 0x21dc03b8097085e 0x36415385a7106e 0x2f1450e40578b52))))))) (q (q (q (q (q (q (w 0x32244af881301ce 0xdac56589f30bc6 0x18c3be8057111e 0x124c3d4883510ea) (w 0x20dc43b8077012e 0x16a406c82a70b4e 0x32240738ab880af 0xe1c04f8acb12be)) (q (w 0x18c3be805707d2 0x21dc03b80970926 0x36415385a7106e 0x2bec4d340578b52) (w 0x1de098805480c7 0x2161b78afb0109 0x162a04bca870852 0x1a2c23f409d8156))) (q (q (w 0x1741118c54813f 0x29e46b8b10814b 0x7ac1678bc71055 0x49e3168a2281c3) (w 0x122c1ca849314f1 0x29fc243412d8922 0x1e7444c83950d26 0x50e09680e5026a)) (q (w 0xed20a3c9331975 0x143a0a5c3e700a2 0xe720a6c1c9037e 0x82c5e941518806) (w 0x6941138b9705e2 0x12fc4b8831282db 0x63e023877a8317 0x14dc341856b04cd)))) (q (q (q (w 0x2cdc0d28227066e 0x25f4025806d172e 0x2c4428980a48343 0xcdc0d0878a814b) (w 0x200c08b41a1819a 0x35419b81a103da 0x2d540e581de8343 0x69419b88df044e)) (q (w 0x2cb410788e4837b 0x9cc0de81c91972 0xcdc4058b3309e2 0x1ecc4ac81a1034a) (w 0x2f44f741a1866e 0x6f619b81f5030a 0x29d20e1c33712b1 0x3343c540a7814e))) (q (q (w 0x1ecc043808103ab 0x32f43a241df866e 0x2f7c40a88070232 0x2d6415085db079e) (w 0x12c12785d50026 0x2b04046859f0092 0x63c402880b0ece 0x2cba0fac337004a)) (q (w 0x72c0fa4223866e 0x88c0ef81a1101a 0xcdc3d981a50386 0x4642f084ca8397) (w 0x2d641508bdf13ba 0x11c12785d50026 0x191c2cf80490096 0x72c4bd8029011a))))) (q (q (q (q (w 0x2b043b381a11016 0x1ecc0d281c30446 0x2762009c33703be 0x4665cb88df04e6) (w 0x70c3d9880b0026 0x2d5c3c54013866e 0xcdc3d981a50b3e 0x2d2c44788068397)) (q (w 0x29c35f836512ce 0xfdc2898b6d1622 0x20220fac6fb101e 0x204c2d988e70bba) (w 0x1a4c35f89df102a 0xd940538a7512ce 0x203411881f512f6 0xfdc3d981c30342))) (q (q (w 0x77c4028013101e 0x2b040e583370df6 0xcdc0ef87b30446 0xfdc0c58766814f) (w 0x884009880f100a 0x77c11180a711be 0x62e19b87b30df6 0x1d1467585af100d)) (q (w 0x205429e86d3159a 0x1fa4407880d0bba 0x7d64ee88068397 0x72c404881119d6) (w 0x63c025818b165a 0x31d40ac826904e6 0x29c5cb8ac9004a 0x2b04009880f07ee)))) (q (q (q (w 0x77c40282230ece 0x6843d981a51006 0x4e19b86fb0386 0x19cc3598ba503e9) (w 0x1444ab836514ea 0x2e5c0168a49009a 0x7240e384ed12f6 0x200c4078267033e)) (q (w 0x1bec0e181a1101a 0x8b44be820503a2 0xcdc3d981a50026 0x34c5ef8bc2805b) (w 0x10c0288883066e 0xb441508b59009a 0x954596880b0232 0x8b44be8205005a))) (q (q (w 0x1ecc0e181a50026 0x4c4be8117066e 0x4e19b87b31006 0x34c40280610ecd) (w 0x1744be81171106 0x1ecc40186fb0026 0x14a45d24013866e 0x2f544f08807100a)) (q (w 0x1fa44be81d100a2 0x1034103876700da 0x68440680d501a6 0x6940d484ed16b2) (w 0x2cb40e18273172e 0x1ecc12d824d04a6 0x6943538013066e 0x4e19b88030f66)))))) (q (q (q (q (q (w 0xb619b80d503a9 0x362021c9db0b15 0x177439b40a78b4a 0x1cd419b8a3e82b3) (w 0x16c41c885c08317 0x6861b78bb0831f 0x1c6a0e1c269172d 0x2bc20e3c07701a6)) (q (w 0x72e37280210956 0x1cba0eac0d51501 0x158c449853d09e2 0x167c4c882310392) (w 0x199c0d287170ca6 0x1c8c1808a81019a 0x72628987310e3e 0x31ac2f081d502b2))) (q (q (w 0x233c39341598e3a 0x1c9450988f5072a 0x2c1427689990e5e 0x694486864d1666) (w 0x1cdc1808a810cce 0x1c7c39181590bba 0x17843988c6b0e3a 0xdac4f9802082b3)) (q (w 0x2a040d2897b160a 0x754391872d0392 0x56438e8c6b0bc2 0x72c54d80208393) (w 0x72439b84c1095e 0x754391872d02b2 0x2e3a0acc4e918d6 0x30643928a87085e)))) (q (q (q (w 0x1cdc56d864d1132 0x56438c823d0bba 0x1c740e387130e3e 0x13a42f0873118d6) (w 0x2eec5e7840a82b3 0x1cbc003823103d6 0x19344ea8b39065a 0x4cc3078899129e)) (q (w 0x13a43918bb9085e 0x1c4c38f85e10e62 0x7262498159038e 0x841e9801f1501) (w 0x31ac39b81590392 0x9ec44f87168393 0x10e20e5cbb9019a 0x72c5a986870f8a))) (q (q (w 0xe543928a15000e 0x27cc4ee836506d2 0x3a4393888f085e 0x1c4c391872d0e22) (w 0x13a40728159038e 0x84204808881d3 0x3a4044c4b101e6 0x1c8c39681c918d6)) (q (w 0xc34044871081d3 0x1cb439b871f01d2 0xc3438880ed0e46 0x1c8c396873701d2) (w 0x130455640898e3e 0x12bc3968723097a 0x944eb40e98112 0xda42bf801f01ae))))) (q (q (q (q (w 0x12bc074802107a6 0x1c8c3968089097a 0x2260ac81c709d2 0x3a64c480d50e2d) (w 0x1c07087cb0819 0x1c9a076c231047a 0x9ec299896d1542 0x169432680d9125a)) (q (w 0x1cc439180ed065a 0x1a076c737061a 0x1b04118823d01d2 0x3b4397853d019a) (w 0x56c388830d1502 0x5640e387130e3e 0x177439b85e10e62 0x22639a84e90112))) (q (q (w 0x3542788b5f0e2d 0x14f406c872f019a 0x1c6c36085a50a76 0x3540f140e98b4e) (w 0x169c38d872318d6 0x1cd412480e905f2 0x9240748bf10e62 0x1cdc39a80890dda)) (q (w 0x1cc438f81590bba 0x3a60c580898bc2 0x362076cb3101b1 0xef429940f39512) (w 0x1bdc03087d482b3 0x1c34030884a8317 0x7264738714838f 0x3620e5c5030539)))) (q (q (q (w 0x13c21641d58b1a 0x2194054836f0d7a 0xf942b8845483bf 0x22dc5a041f58a12) (w 0x20dc43b83c103ea 0xdbc01b82f701ae 0x30cc4be87e517de 0x240088c5f0102)) (q (w 0x21943d886bc83eb 0x1af2102c1f517de 0x25f40438223819a 0x77e0ef81f5040a) (w 0x257a0fac3111295 0x216c4de8cb70bba 0x1a32102c87f0eb2 0x7d440982051062))) (q (q (w 0x2fbc118819d1232 0x21dc4be83ff045e 0x44c02381df1096 0x42c3be804f0202) (w 0x81606688d483eb 0x1af40d38025045d 0x91e2278ab48453 0x2a4114424d8b96)) (q (w 0x1ec411441f583ea 0x8a610281f517de 0x184c4c886750149 0x66c44283f7026e) (w 0x8c402e81a510ee 0x1f43be806d0e1a 0x25f40d2822705ee 0x8a40fa81df1096)))))))) (q (q (q (q (q (q (w 0xccc4888812814b 0x8bc113805d0462 0x20940d7419b85f2 0xc74108829b0412) (w 0x6be5ce820b0636 0xbd40d7819d0335 0x1f945f78055051a 0x7d40ef884b014a)) (q (w 0x66e0f580a58452 0x1b435e41af8872 0x12c53e41df80e6 0x7d6012842f011a) (w 0x7a40bc822116a9 0x66c2798837014a 0x1e40d781df03ea 0x7a40128178835f))) (q (q (w 0x24c5608837014a 0x1ec406c409380f2 0x8460668bee83eb 0x13b45d281fb0d71) (w 0x2940e88211157a 0x216c049870d03be 0x21fc02e884b035e 0x1e603c877d0336)) (q (w 0x11742c5824d0949 0x1af4108827f0866 0xdbc03c8081010e 0x1ccc507407980f2) (w 0x29602e86388127 0x66e07a830105c5 0xb920d7c3170c01 0xc0424041df8602)))) (q (q (q (w 0xfd449184be8423 0x8a647280d88443 0x362126c5530ef9 0x9cc06c424f885e) (w 0x97613a80d884b3 0x362130c27701b1 0x161c06c42638b12 0x9be2c580d884cb)) (q (w 0x362139c4f101b1 0x15dc279427591e2 0xa1e2c080d884ef 0x362147c58501b1) (w 0x10a406c42998b36 0xa7621580d88537 0x362150c43501b1 0x9ec06c42a98866))) (q (q (w 0x9fe13f80d884f7 0x36213ec27d01b1 0x281c06c42cf93ba 0xb4e51c80d885a3) (w 0x36216fca4b01b1 0x15dc21b431394aa 0xca61d280d8864f 0x36219ccabf01b1)) (q (w 0x1e3c06c434d916a 0xdee22480d886d3 0x3621c2c8db01b1 0x28a406c4387911e) (w 0xe963db80d88723 0x3621dcc43b01b1 0x27c406c43c18de6 0xf5655d80d8879b))))) (q (q (q (q (w 0x3621efca9701b1 0x15dc14143e38bea 0xffe32880d88507 0x362205c5f101b1) (w 0x2eb406c441591f6 0x10a636780d8884b 0x362215cbb901b1 0x2efc06c442f976e)) (q (w 0x10d634d80d88867 0x362091c12301b1 0x2ebc06c44379592 0x112660f80d88877) (w 0x362227ca8301b1 0xf3c06c445597aa 0x120e44e80d8879f 0x362243c51501b1))) (q (q (w 0x237406c438b8716 0x129648c80d88913 0x36225ec9cb01b1 0x15dc2af44c199b6) (w 0x133e2bb8ce48997 0x362272c9a501b1 0x23dc06c44e99382 0x82610480d889df)) (q (w 0x362142c5770509 0x8406c40af815e 0x13c630a80d88043 0x362279c9b101b1) (w 0x233c06c450597ba 0x3de07b80d88a2b 0x3620f1c1e301b1 0x2bc406c40f181e2)))) (q (q (q (w 0x149e5fa80d88a4b 0x3620bac17501b1 0x94406c45298baa 0xade15b80d884a3) (w 0x36229acb3301b1 0x7c06c453795ca 0x6b60d680d8803f 0x289a103c20701b1)) (q (w 0x188406c45418aee 0x151654580d88a87 0x362299c53301b1 0x2af406c455397be) (w 0xc0e18180d88ab3 0x36211ac23501b1 0xc4406c44198832 0xe0e1c180d88623))) (q (q (w 0x36204ec09d01b1 0x90c06c43bd877a 0x25e04b80d88487 0x362138c27101b1) (w 0x46406c40b98172 0x10e02180d88233 0x362053c577014d 0x15401840d982b2)) (q (w 0xbd22aec13102b3 0xcd4205c40b0372 0x2fb42ef80d10892 0x2e4209cc139066e) (w 0x3ec09c83250bb6 0x5dc0c1818702fa 0x41c08580d1030a 0x41c0dc817b05e2)))))) (q (q (q (q (q (w 0x22ca07dc10b01a2 0x8ac64a8bb30ade 0x344083817d027a 0x4f607d83450216) (w 0x4f417785a903a9 0x152407d834902fa 0x344083810b01a6 0x41e12783b281f7)) (q (w 0x32c09ec0d30f0d 0x9aa0c2c0d100ee 0x54068824f167a 0x3ec0c280d30506) (w 0x180411a8b1e85df 0xa0c03e89651676 0xeba192c1e9051a 0x13f41af826700e2))) (q (q (w 0x4e414f8b7313a2 0x46c069832505de 0x4a4029831b0282 0x7a403e80fb05ea) (w 0x1f409c869d030a 0x6140f482f505ee 0x2a945eb412981f6 0x21dc5f58b2d002e)) (q (w 0x288403389d104d6 0xbe40948545063a 0xa0c17a828d05de 0x7a400a813901a2) (w 0x30c07d80d300fa 0xc1c5284017830a 0x159203ec0eb093e 0xd5c68040c386fa)))) (q (q (q (w 0x4a6134826e81f7 0x763e787330039 0x4e63e7873315ad 0x11745d8829b1281) (w 0x9ae44c84be830b 0x39407a893d0fad 0x27b4237861b1462 0xdbc44c818509c6)) (q (w 0x1f740ab81390c9a 0x2fb40a287630fa6 0x17743f387cd0bca 0x23a40ad818a853f) (w 0xa7c3e681450ec6 0xbbe0ad86f68317 0x93c24580e50dd6 0x2fb425881450ec6))) (q (q (w 0xa7c3ea818b0fae 0x19340ab81388317 0x5743e6818b1132 0x384567418b936a) (w 0x3e4135864c853f 0x1d8c2f287cf0492 0x55c2f087e1028a 0x38613980e081f3)) (q (w 0x3843ef853d0d81 0x1f4c45084f105f2 0x62c2ee87e50fce 0x17943e7824917da) (w 0x3e43ea85e10fc2 0xe5450987de8317 0x22cc49d839d09da 0xdbc0c284e713da))))) (q (w 0x62c3d785570d72 0x1f4c3ee80f90faa 0x1f843f381450ec6 0xbbc5f685dd0bc2) (w 0x1f3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671080314557490545287182),(2,36271648783038509220282407),(3,1425454),(6,8412526041763293757582),(9,12281446446),(11,12550791327),(13,107212048482320),(14,239478555724428118903257212394758866155740775017816074),(15,102816619053134),(16,121510666289266),(19,131956563370119),(22,12282052672),(24,12215115830),(25,4464548965583463874585),(26,34155069282441685553725471),(27,10671472695),(30,2515266406971510306941989988876316),(33,63475689912756135013843058),(42,450590),(43,16173719607),(49,1017930077911302318),(51,1277980),(53,10588994084000791715866),(56,1085491768903254193),(59,1302583),(60,102816082419832),(62,940939013525403961419945697309),(65,124258706964654),(66,954876933879382158),(68,123707944271896),(71,596756015529632172603612577935),(72,8707921672962785788108),(73,96721149938633341898596381),(74,34155438284886500071055374),(75,7969925794929575051378),(78,134154512654450),(79,1932094823784398922),(80,52174511276858908223245567086349860904),(81,1058466873409495179),(82,43223710147104724562149407),(83,991347),(87,124255217016946),(89,950361788171845811),(90,123615100291544634567647238),(91,15100985468),(92,68312389301879434160259186),(93,8117544776917985763467),(97,7464223873909382364845528995692578),(103,1058459724167897247),(108,71032804608569403806072946),(109,1080969475833340048),(112,9298240006265349988466),(113,1058466323519627465),(116,15100739608),(118,129205905178738),(119,1058470170803470504),(120,68915708536074926610923634),(121,124259512238194),(123,846779546564911218),(124,123707273224246),(125,123159866613912),(127,8080381054647694049400),(131,8634062628074497851506),(138,66499000698567076326113426),(139,106664910217354),(140,8892357565410396463218),(143,3166841946426044148030950735741819418986127386),(144,1441187618846318617),(145,846779546565165170),(147,71032804635591001771557038),(148,134154512384051),(149,96768768483463),(150,66196436950019579625201678),(156,96721149938633341898547254),(157,119310502117542),(158,716152614362857526),(161,66196436693305054948745230),(163,1418666320295337998),(165,8634058125027579355278),(166,13289005225),(168,1058469621383405766),(172,12215115806),(182,8375664083211715469482),(185,932352336927637648),(186,579414578187675272741955616882),(187,873790146729820294),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(191,155186539079191546771280519075977541050402),(192,14905419600110310195234),(193,873791246241448070),(195,873797843311214726),(199,3935240586946198995415515133345849),(202,7674777888649368551563),(204,34155733468823776118898735),(205,94905288935630121780789279),(207,124257096310953),(208,118761216139458),(209,8634008573885799587975),(212,131956563452070),(213,1017922379652120710),(214,56524034345510701504708722),(215,8375673092609590755485),(220,7158178969948368552070),(222,579414578150831340135570817158),(224,1053944579802652841),(225,101167352111155),(227,927820696128839695),(228,106393515609144219029741656),(229,134702188298408),(230,12483764403),(231,8892375579808369025160),(234,124258908258418),(236,8634058098081557733406),(237,10994736881380184383498),(239,11585118263981107396634),(240,581900130890490747562029564038),(241,58639839069354975934070898),(242,1139539913509134509),(243,8043694749126906568850),(248,837765199746654346),(249,1058470719284175019),(250,842266599142613106),(251,1053944579064422538),(252,1288149352678916127),(253,29058392078),(256,122105197422654854925770786),(258,12282052728),(259,846779546564870258),(260,986385087162572914),(264,309519770017737202917385166862),(265,1080969473349263407),(267,1026919682631073959),(268,11142342363015744405542),(272,436899746691670033),(273,100614576062584),(274,123709622419576),(276,129758144053362),(282,9335110950025212026994),(289,68311171816772767816138866),(291,138554908549309),(293,873804443132747949),(294,711652310518538270),(295,14698569842),(296,16376160370),(300,100617462112370),(302,102816485367922),(303,8892357563211104788625),(304,99517816004722),(305,134155586650226),(306,134155586912370),(311,134154512908402),(312,1135031365005271154),(313,15772442738),(314,7158178972145177116786),(315,15705333875),(316,102816619511955),(317,102816619585650),(318,100617327632498),(319,102816350888050),(320,71032804604064704868483266),(321,6899902034917157068915),(322,1017915782649421939),(323,134705409581170),(324,981871590654828571),(326,102816485294234),(327,124808731189362),(329,517249969341432039186687935647780430217282),(330,309519165923766794971609792538),(332,139104664330354),(333,14295916658),(334,120410819158130),(335,623994324020023210314044981416),(336,120410684416114),(340,14161174642),(343,1771099123350428139534),(344,1080966727188471920),(347,842274297670393970),(350,95665095450673),(352,107215269077047),(353,1851527),(357,14027399334),(358,36269877760486248263516184),(359,120410080493682),(360,1017928977057505394),(361,1135031365140103282),(362,37783101309056311880015901),(363,105565532897432),(364,297140067503942320619312709666),(367,71031550081331611405697138),(373,37783211921946417352228890),(385,309519467786282299260091490318),(386,8855491084563197567006),(391,8855365002463449587776),(392,869297544567799922),(393,9298217484420600447090),(400,941305654340214810),(401,4612231007314788229180),(403,981903480251269235),(404,139103389261938),(408,1292599617871380505),(411,1581239),(412,132506923376754),(422,129208187142258),(423,14794739153262386675778),(432,12885844032),(435,179225227747334),(436,124259646742642),(443,986395533261389980),(445,124259109585010),(449,129203019341938),(450,129758144315506),(451,120411020378226),(453,128107803123826),(454,62569069307998211073687698),(455,95662813470735),(456,986399381619105906),(457,1135030811692597264),(460,2535581007247792759327058047754287),(466,8855495626650765803634),(472,981897982156300426),(473,8634062630277010899082),(474,8634058125027579117706),(475,1053962173398212746),(476,124259378307186),(477,36271648728984866989113378),(478,8670996654669233143922),(480,986407079543119986),(482,129207784546474),(485,34155991763778153507987503),(486,990912325082046578),(487,128107802738802),(490,8338914711901907861618),(495,124259512262770),(497,9298240006266491060338),(509,50180385222982426264936842372453842978),(511,559615093345517799776568885302),(515,579421832554398342737652990090),(517,58639839069350577686233202),(518,15235211402),(522,1135031363327901810),(523,8412710712440176369806),(524,869297544567668850),(525,309519165923793816569373777949),(526,1080987069898670224),(527,10552519508142810587167),(530,9298176929482153582706),(532,1135031362992357490),(533,120411019862130),(534,932356186829086859),(535,134155586986098),(537,842274297670066290),(538,1099002566443196530),(539,842274297670320242),(540,1053962723153895571),(541,842274297670344818),(543,1585331396774953045),(544,4612122915974116999197),(546,1058459725174530187),(548,16913031282),(551,8338874179505261527154),(554,120407999996018),(561,8412728729038447386818),(565,8633913992245169733770),(566,297135835857880420980431011864),(569,118760544723082),(576,309519770017737200168606097422),(577,1139534963089514610),(579,9003065053099081228402),(580,1139534962821079154),(583,8670960626972128403595),(592,1080988168403476655),(594,129206173646962),(595,120960977551507),(596,1085496717980950733),(606,990912327095312498),(608,129206173671538),(609,299613830671079185656737644569),(610,1139534415615557660),(611,1085463728604979342),(612,120410483581133),(613,131956563632243),(614,972891331985793162),(615,13825368142),(616,932353984919879819),(617,4169256925423617695758),(620,8670942605975475314822),(624,15704965226),(626,1017933924591100018),(628,72846451475274652586131570),(631,76169226542244210798542962),(632,58639839069350577887559794),(633,1017928976990388338),(634,4169319980766740209695),(642,8634067138824910782578),(650,120960977551474),(651,127558516859049),(652,1621361843598065704),(655,4169319980767075622929),(656,131957033337000),(658,8412701704691434225778),(659,107214867447922),(660,842273747041992818),(661,1876023),(665,8670960626972531114098),(666,129208186880114),(667,846779546565034098),(668,1010265462141132823407404638274),(672,932336391861395571),(673,15369388146),(674,76471716269595242729095282),(675,12765556771658043711519),(677,307042076882487431396084695084),(678,436899197539835933),(679,8892398125847945052354),(680,1085496717980573866),(681,995408780903792754),(683,238047421784081),(684,124257364500594),(685,1135039063399170220),(686,1491103),(688,7018337715373481954044637315301468),(701,1053963273782313099),(702,176477723648031),(705,16443400371),(714,594278926303651126678300901390),(715,34155733468797385222266894),(716,13724918087124272185396),(718,9298212975317508284491),(719,96768768655499),(720,8412692695292820635790),(721,138554908508340),(732,15570690183),(733,124523824041332732282282032),(735,8412701696994047139994),(739,1103513866007642316),(740,123314123386405014953541657),(742,264946674421302480245042307086),(745,1288116365316522075),(747,132502896591017),(756,4612095881731566403615),(759,9298068826046585380957),(761,15089887040847405711394),(763,1008925627771322503),(764,3547451),(765,2398346977999235309597),(770,3449113),(771,3514649),(772,3547417),(773,3416349),(774,2292179709580933188941698881151007),(779,3547423),(780,124830150524792067640909838),(781,1026940026280861838),(782,14499591248083033849922),(783,219910379552822),(785,124258102993071),(786,4169319980766807187473),(787,72544182901655031775617067),(788,11031603344631304355874),(789,12214255646),(792,3481903),(796,37782289463144991978414094),(797,222109402808374),(798,14315123807345938333762),(799,3383611),(800,72846193301955953076748427),(801,12987516721075648184345),(804,65893947393870761792094364),(805,80273610948675),(813,3023201),(814,224308426063926),(816,3187015),(817,14942313105852063088706),(818,15052993570294320398402),(819,11806790006114720686140),(820,37782879903088132489469969),(821,13577312602188029632529),(823,68917073748282960456048834),(826,3481935),(827,3514703),(829,9298140900131283918875),(830,1585329197751664719),(831,10552519497144875737119),(832,1058466322915647623),(837,3514715),(839,15033966688),(840,711649014735487006),(843,96768768688297),(848,1080944184179867760),(857,3416427),(858,32342381650910976496230442),(861,1058448728514674830),(862,80273610948728),(864,37783396483989135304392752),(866,4746638492149973699033488326787119),(867,1085481321395085451),(870,112736502093620529255030818),(872,116011832860810),(874,8080610766818475344011),(875,238050374803487),(876,8855419053355559501905),(877,103366643761299),(878,1026919683100868776),(880,1585329197751697487),(881,1441187618846343197),(885,1288072926217846801),(895,16107069552),(900,1080987069696835665),(901,1414190210337841178),(921,105565331324985),(926,8634062628076712738963),(943,12322785372643577421855),(953,309517350763947246979794550798),(954,644050484600373279),(960,1657452763560935472),(963,819735405792378934),(964,837749804301860922),(965,864771402066083904),(966,4169450593402942357552),(969,2398346971400487780369),(971,981864992377716826),(972,1008886590141939808),(974,2951834876848101343246),(975,2914918868503522131982),(977,8634058125577939419334),(978,3357676757270472679438),(979,1292583126337929242),(981,123617277192009961460531234),(982,1135006073687965820),(988,14161338506),(989,1585320401255915597),(990,96768768458887),(991,1135037413930401981),(993,57128644878783260614418486),(994,1058448728716075162),(995,1058466323049865370),(996,114363102011527),(997,1058442681200550027),(1009,869297543829495962),(1021,2914878327861679611935),(1047,131953677385840),(1049,12987070839973862924367),(1074,113811198918791),(1080,1288129559589732366),(1081,747788327911460538984306098190),(1088,41875428490876228158385511652596826159),(1092,8855419042361449373723),(1093,157792602693688),(1096,76171182131329593450250374),(1097,1080988167665213608),(1098,12322934001327489499206),(1099,1026942225639678146),(1100,3383583),(1103,986391134678147211),(1104,131955288301703),(1105,157236270161951),(1106,1288149352678932600),(1107,6420237140058287759494),(1108,9297996769552193486898),(1109,3547457),(1110,1080988167665156142),(1111,157784281120816),(1112,8264979067335235330075),(1113,131956563714246),(1115,1026940025743884441),(1116,3383599),(1118,23689682958),(1119,1012669107979486760398422941730),(1120,777502515631768517173306130479),(1121,8855148803293056737310),(1123,594245071879327059109264850984),(1124,436897547735523354),(1125,1058466873409683663),(1126,1080989270062727366),(1128,13960339591),(1129,1026940026280878283),(1130,100615112966264),(1132,8412670175645416308881),(1135,101167352119471),(1136,1441214007528063023),(1137,211692274780987406),(1139,1585329197751664657),(1140,1288079525166702606),(1141,711652308370792478),(1143,127556637810823),(1145,1013423728900579470),(1146,109412398870107956041179215),(1150,101167352119342),(1151,1585335794821455960),(1152,129203220398110),(1153,1058466873409659027),(1154,104576695564619044209549341),(1155,2398346977998698528794),(1156,4169256925423617753102),(1157,216198623187427342),(1158,127558516924591),(1159,1058470171138973835),(1160,292766964349394958),(1161,106692315775975039995224123),(1162,216198623455862798),(1163,1139513522008596634),(1165,3514721),(1167,936862535235281035),(1170,124258706972807),(1172,1085496716705276043),(1173,707150362641645626),(1174,3383643),(1175,120410415939723),(1176,3416379),(1178,15369420974),(1179,1134987379708313724),(1180,27716214798),(1181,13960339658),(1183,96218407903247),(1184,8412728724089973891266),(1185,878304192523108507),(1186,14765744323),(1188,13825917006),(1190,9335079443522806939842),(1191,3416445),(1192,12215107614),(1193,842270997189091467),(1194,282282671080404632232341659679),(1197,12886392896),(1198,106392334999492059604836410),(1199,15033876576),(1200,100949475383920686996774982),(1201,2398346971951317434382),(1204,2892111),(1205,3416411),(1209,2951834874649078087697),(1210,132504440135849),(1211,62871780463815627174445190),(1212,990912328639307915),(1213,127556637876399),(1214,100617059385486),(1215,1135009371148263485),(1216,819742549866127414),(1217,1597606),(1218,292764765326139406),(1219,113808984039505),(1221,932347939015483531),(1222,1058470170803527819),(1223,72543814295617704243101838),(1224,3481969),(1225,9298167922280885215325),(1227,1080987070167130256),(1228,3383659),(1229,114363101986951),(1230,56523849801464234482458638),(1231,129203220455454),(1232,34156139382775536758947882),(1233,9664618512),(1236,747675611052908593),(1237,2398346971951317467150),(1238,2213875024314985848846),(1242,123707272953910),(1243,990912328639144095),(1245,129207784136843),(1247,129207784038539),(1249,4464621025927287545903),(1250,106664910233738),(1251,76472970792326687528386754),(1252,120410080764051),(1254,34155069282443883503108113),(1255,103915594293390),(1256,96218677321870),(1257,14698438810),(1258,14020088508102268911676),(1259,123708951281806),(1260,8892357563211104788655),(1263,13577366650333239574576),(1264,13893189774),(1265,9298023808193931870364),(1266,7084252354570109820987),(1267,1026942225639629000),(1268,114363102478537),(1270,1026944424662892738),(1273,8412728729038447247554),(1274,4868357728522676066379758568210458),(1275,13893132430),(1276,1085491219147604166),(1277,4169319985712931749905),(1278,111225787599529898595065903),(1279,157786428899416),(1280,436899747295649818),(1281,93469629595694),(1282,120410617782426),(1284,9298239982621621100591),(1285,1292566082363932698),(1286,8634067138824709456076),(1287,1441220604597829661),(1288,9298167939323516395550),(1289,13356005721448725102666),(1290,355825057190502431),(1292,134702725243050),(1293,3579064711049407315982),(1294,157234122448925),(1295,104576695564622343550132250),(1296,1013413832088191132),(1298,114363102093451),(1301,1139539913509396685),(1302,138554908549300),(1303,3579064711052628934726),(1305,13577312604388730871887),(1307,15571107975),(1309,1585333595798102089),(1310,837753097937174585),(1312,4612208489316651565116),(1313,4612208495364301086808),(1315,34156139369260889183813712),(1316,106664641511558),(1318,8412701700842472407194),(1319,14497235079),(1321,13893189767),(1324,111232981865750740874043440),(1325,8412728727938801459403),(1326,94904624852840169098043423),(1327,125909249482927),(1328,13960241230),(1329,4543769840547211261093262703976465),(1330,124258706907271),(1331,1139531116342124698),(1333,37783101309053012942479389),(1334,12765561280205473407007),(1335,21542199322),(1336,8265096223605025980599),(1337,97318390079534),(1339,1053962173532463308),(1342,986403780672577675),(1346,869297544366366874),(1347,14497235151),(1350,86321394548760),(1351,124256559382697),(1352,292766964886265882),(1354,842268247806033966),(1356,7158129430352400441490),(1357,972891331985752198),(1358,8043708259925788049435),(1361,104576031409769848825667615),(1363,14496194631),(1364,56221766037669437796352171),(1365,1508768004086399055),(1367,86321931419664),(1368,71032730812567764683939986),(1369,16175087817),(1370,138554908508349),(1371,1585335794821431325),(1372,436899746758778906),(1377,15168102535),(1378,1058449279075721355),(1381,8412710713539151020189),(1384,7158124910807975280774),(1385,1085496717980852429),(1386,128104850071694),(1387,1441220604597854264),(1388,67707557569739948162424879),(1389,1441220604597854256),(1390,8670987639222433071242),(1393,15168299174),(1395,111225787599529900205940815),(1397,15571108047),(1398,1058466323519676623),(1401,1017927327454445702),(1402,4422075381112908714375707175018527),(1403,8265069173412978876431),(1404,1085463728873414795),(1405,1876175),(1406,1630414672719790122),(1408,123616834470152191827386402),(1409,4868357715826667284900997350473759),(1410,15570952358),(1411,76171182131347188388020378),(1412,9298140911124588765262),(1413,4612231007314788229179),(1415,927828394320977935),(1416,13577312602188029493265),(1417,7600896314770914394139),(1418,8855274911783164182555),(1420,7600923336362504347663),(1421,8855364983772758269967),(1422,13577312604388730609711),(1423,1135036313881665675),(1424,68915893012529460567990440),(1425,1589876233792323632),(1427,72846193301955953345216706),(1428,7084234337974791905344),(1430,864790096045736000),(1436,1441214007528095791),(1437,842269349196808334),(1438,15369650290),(1441,981868288160776281),(1442,8043428983966091583535),(1444,12322906976431257542726),(1445,12322906976431257542670),(1446,1585320401054588945),(1447,71032804604059206840533146),(1448,100609676484638),(1451,11812593799),(1453,12281167896),(1454,1058466873409249419),(1456,932325396946477086),(1457,10604142622),(1458,8043618172539943247899),(1459,7600923335263932358715),(1460,990912328639144093),(1461,131957033476264),(1463,12282290222),(1464,9298140884736309698590),(1466,1013429773462618128),(1467,8855455078859748524200),(1468,72544220164515873135370411),(1469,8375632554165831827623),(1472,8855364996965891448886),(1473,7600878300365559554063),(1477,13356005721448725102634),(1478,37783101309056312685486140),(1480,131956563312806),(1481,8707921672960638042284),(1482,11806780981873505435703),(1484,96218408640561),(1485,8043618185727237677083),(1487,8634098664021563957402),(1488,13960339651),(1489,13577312604387119996975),(1490,13355924648408021327914),(1491,981871590655615114),(1492,819742004003143814),(1493,7600770212331275804806),(1496,972891882614472898),(1497,1769667),(1501,1058466323049701515),(1502,1085463728873414798),(1504,15570616455),(1505,4462605538603796465946735408185484),(1506,47688082829932397457944366957449158682),(1507,9298240006267967250602),(1510,106114617524393),(1512,86869069873182),(1517,1026919682631098536),(1521,37783101264017017004220447),(1522,3948017612972643278879),(1523,8855455075558797426822),(1524,8633913996085943459883),(1526,1491059),(1529,15033327712),(1532,14630674522),(1534,27505239328232134907518990),(1535,12483190842),(1538,4169432579004432842799),(1539,4169401058206027432006),(1540,4169401060405050466335),(1541,12322780866295170981919),(1543,1135036313881682090),(1544,1621361843598065703),(1547,355810761995763743),(1548,157235464757279),(1549,292764765259030545),(1552,11843791580102031720474),(1553,122408351372412926619615298),(1554,123315045737123898500644930),(1555,100616723611694),(1557,13578388967448719925321),(1559,12987070839973862924305),(1560,562982392370028573),(1562,4612122917624391098399),(1565,1292568831210217497),(1566,2398346975798534291481),(1569,4612231007314721120316),(1572,10551947481162623344671),(1574,309514329630174494103362068497),(1575,1135026960918650973),(1576,1292601819042373720),(1579,216198623187427345),(1580,292759816852725777),(1581,96768164479022),(1582,113811266068615),(1585,842268248410013742),(1590,1876083),(1591,564566551012904980684949651611),(1592,13087719598),(1593,2914878330610391531537),(1594,7158165463545855164550),(1596,9298140877039728304144),(1600,12214992912),(1601,14631223386),(1602,16912924796),(1603,32342344752912628957028366),(1604,12215091228),(1605,4612231007312976248861),(1606,1950108668511100942),(1607,792372901440366748789819793422),(1609,129357461045743320324849679),(1610,1900739),(1611,76167713706561583562072155),(1613,8080601732130087682126),(1614,1053944579064004651),(1617,355821206282387470),(1618,129204831371294),(1623,9298212975316300472413),(1624,132503030833198),(1629,1288061931101593614),(1630,37782879876059934434238478),(1632,3579078221848289452046),(1634,8855491099955487432747),(1637,7600896314764337471503),(1638,12483739706),(1639,16107044919),(1640,16107618416),(1642,981886981401468955),(1643,837753100084912186),(1646,3579082724898160984081),(1647,1134990677303369817),(1648,1134992876058189917),(1654,32342160285471891861487630),(1655,23690600479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17620c2c0571999 0x3143cc418b898a 0x4ee1c4813a84d7 0x12dc1de87dd0a49) (w 0xbbe3e987dd0966 0x2ae1ea80ab01e5 0x1f8437b825f0135 0x26e3ee83f307ea)) (q (w 0xee412785dd05a5 0x11e41c5850c84bf 0xac1c3825f0772 0x122c08983ff018a) (w 0x1f62192c24f0156 0x10ac22f825f1402 0x44c08783ff0ec6 0x28da1afc4930156))) (q (q (w 0x115405c437d879e 0x3cc13f837d0f0e 0x3941af40b98156 0x26c51740b98172) (w 0xd8c3ea87d9078e 0x117c1dc825f11a6 0x10ac1b683710046 0x44c1b283ff004a)) (q (w 0x14542458325072a 0x3cc1ef80ab0172 0x8e12787dd0fa6 0x1f3a04dc4d708f1) (w 0x284c3f085e30126 0x2264359864d136a 0x26c3ec81330c1e 0xd741d087df018a)))) (q (q (q (w 0xe5401184ed06ae 0x10ac24580e50a2a 0x26dc3b18b690e82 0xc844cd4093849e) (w 0x122c0728273141a 0x117c01280230137 0x1f6412789b70ec6 0x1f4c3ee809313da)) (q (w 0x3ec04d40938856 0x1d8c08a80f90fb2 0x117c04980c501a2 0x8c00580250856) (w 0x2a43c34093849e 0x1454245804f0126 0x163c0944093849e 0x1f341838a4105c6))) (q (q (w 0x2ae43b1409b8fce 0x154c072809b021e 0x2b2c4a689e70e82 0x17e41f98493049e) (w 0x118c3ec867d0d3e 0x1f543e987dd0126 0xac5e0409b88be 0x35a05cc11302fa)) (q (w 0x2e408380090062 0x46c26a82ef0872 0x1f4c231844d0046 0x26c1ab84770716) (w 0x1f7a05cc7dd0126 0xb3c1ca8a13077a 0x1d0425d81050fce 0x266401184ed0172))))) (q (q (q (q (w 0x118c3ec867d0d26 0xd5c22f87d50fa6 0x26e04d87dd0126 0x1f9c50982730fbd) (w 0x18aa05cc7e109da 0x2e425d8741143a 0x266434f86170046 0x118c3ec867d0d26)) (q (w 0x24c22f87d50fa6 0x1f8404d87cd0fba 0x344086813c8137 0x3940548ab90ec6) (w 0xfcc04d83950aa6 0x118c3ec84930fc2 0x1f543e987dd0126 0xc409987628137))) (q (q (w 0x136c34f861701ca 0x1f4c3ee84630fb2 0x2e6049849308be 0x12ec2f181390fcd) (w 0x22dc3158a1d0e82 0x93c3e680b9140a 0x136c34f86171156 0x1f4c3ee84630fb2)) (q (w 0x26c049849308be 0xec2f1801c8173 0x22dc38d8133026e 0x1f443c287db0786) (w 0x1a7c30486171156 0x1f7423187d909b6 0x24c249845f0fa6 0x7604d80310ec6)))) (q (q (q (w 0x1bdc5c184c70f5d 0x337409a80250056 0xe4453e80e502fa 0xc43b1801d0aa6) (w 0x93c3ea809b0172 0x136c34f86170046 0x1f4c3ee84630fb2 0x76049849308be)) (q (w 0xea40be80cb10e1 0x136c34f86170046 0x1f4c3ee84630fb2 0x74049849308be) (w 0x1d8a01dc02500ba 0x289409a817d0212 0x9401d82cf01ca 0x225c011841700ba))) (q (q (w 0x1f6426d869f0c2e 0x117c3e987dd08c6 0x7600e80930926 0xee00e824f150d) (w 0x1d8a04dc2730045 0x1ba430b8a1d1302 0x1f6424985c31482 0x2b2c3a0830713e6)) (q (w 0xe1c1b5894d0fce 0x1f4c04987dd003a 0x9a4618862a8173 0x1f3405c858f04de) (w 0x1f9c5658741049e 0x741c3836b129a 0x24e3e980930fba 0x12c50a822f0f5d)))))) (q (q (q (q (q (w 0x1e1c53e8455072a 0x24c01884390ec6 0x8c127809b0a0e 0x741c383650856) (w 0x286a00ec03b0faa 0x54c37b402381ca 0x24e56a800c8077 0x205204dcc4f10cd)) (q (w 0x10d205cc97f13ca 0x42627e850318da 0xc0417f818b10f5 0x1404281835b05f2) (w 0x14f40c7817e821b 0x1eb443b886b0b4a 0x243400385dd1726 0x1e6c28084ff09fa))) (q (q (w 0x43415388271046 0x64c0c68b2d0fea 0x178443781090322 0x17844378893057a) (w 0x64c0c68b2d09fa 0x7f40ed410d8322 0x46e29587dc821f 0x24343ee410d821a)) (q (w 0x4a627f84fd0b52 0x31b409cc4350235 0x191209ec50309fa 0xb8424c8397013e) (w 0x9a421188531086 0x150c59e842f15f6 0x2e4c43581d70b4a 0x217c2808503000e)))) (q (q (q (w 0x4f43fa8301021a 0x6440c687ad165a 0x27e27e88770326 0x64c2a180b31679) (w 0x243402b87dc8167 0x1fd427f84fd013e 0x214a04fc5db027a 0x2bac217884312c2)) (q (w 0xd9410c86330cee 0x13f42858509032e 0x43442f84ff0a06 0x6440c9818d165a) (w 0x21ac0eb809f10de 0x1fd428084fd1726 0x297a04fc191000e 0x31b404f80b309fa))) (q (q (w 0x2ce49a8109013f 0x13f405981290271 0x46a04fc09f0a06 0x251204fc09f066e) (w 0x682059c9430962 0x27c22b83491282 0x4365b1829a8213 0xcdc0b581098212)) (q (w 0x27c320411b818e 0x27c46c81a08253 0x4f64e1877c8273 0x4e4461897d000e) (w 0x1dc43b380510096 0x4a43bc83370212 0x115c06a8691021a 0x4261a4845b015a))))) (q (q (q (q (w 0x4e603788d907c1 0x1a4408681090236 0x2b41a480d508b6 0x1bc54d4109813e) (w 0x115c06a834913c2 0x27141338226821b 0x2043dc81790306 0x35419b80ad0692)) (q (w 0x60e3c08b048237 0x184c0cb8cc51322 0xfa409b890b122a 0x17400f81a1094a) (w 0x84c22b80d5114e 0xcdc1e9811b000e 0xd245938109021a 0xb2c526418b813e))) (q (q (w 0x242c0cb809f0342 0x84c0c58047064e 0x2c9c08d80070116 0x115c06a83370692) (w 0x27c02e8109021a 0x244417c8bc28237 0x62e08480c7066e 0x27e40c58183101d)) (q (w 0x4dc3098991066e 0xfc003890b032e 0x112c223842d008e 0x46c02e8109021a) (w 0x31c19b83e902d6 0x115c1a481a1021a 0x84c4fc816a807f 0xcdc2168007007e)))) (q (q (q (w 0x261201fc10d018e 0x31d411382b90462 0x1ee40bc878b0116 0xd2402e803f0117) (w 0x43406a8337015a 0x1e9a01fc9e10212 0x1be433f810d81ea 0xd8400f411b8e06)) (q (w 0x201c02f87a50fd2 0xe5421183d30df6 0x42419b8a9b0752 0xfc22b80d50692) (w 0x1504165809682d7 0x316417b811a812f 0x5ac04b8197056a 0x2a6c1d48051009e))) (q (q (w 0xf941ca84230692 0x42422b80d5007e 0x43608688a28237 0xd24568805112f9) (w 0x46c00380ad01aa 0x12c045411b807e 0x2b41a4811b00ba 0xfc06a8109066e)) (q (w 0x4261a48a9a8117 0xf9208dc45701aa 0xacc22b8349012e 0x46e08d808b00de) (w 0xa6c0b5c2770995 0xd241f288d90826 0xfc1d5808b00de 0x35408d8c75013e))))))) (q (q (q (q (q (q (w 0x4e201fc0ad0692 0x116c01f408b813e 0x2e44bf87e8807f 0x136413981aa8173) (w 0x115c01f8349018a 0xac076411b88b6 0xfc08d80d708b6 0xafc4c2411b815a)) (q (w 0x1c3c40a805f0476 0x2fb202fc7370fce 0x2b8a08dc11b007e 0x93c13b81398f72) (w 0x10b403141838236 0x109c22d803f0306 0x60e08d824f04ee 0x9dc0c183a90271))) (q (q (w 0x21209cc11b049e 0x2ec43dc84cd0596 0x2161a4845b08ae 0x1f320c1c03f12a1) (w 0x62e2d487d7021a 0x1c4216898b072a 0x1c6239827715e6 0x62c015828315e5)) (q (w 0x1bc1f38395009e 0xac3d18071132e 0x60c01f842308e6 0xc9c1ae811b04ee) (w 0x2b8c09c845708b6 0x32038c11b04ee 0x25c3f181bf01b6 0x2040a5898b1676)))) (q (q (q (w 0x62e04f8bb10202 0x6360cb8c571901 0x84c0c68953012d 0x1c579828f150a) (w 0xa6c0948bb10316 0x2406b810102a6 0x46c0c18071015a 0xfc22b845b0272)) (q (w 0x236448f40978692 0xbda056c09f0692 0x2040248af3051e 0xcd417a40498012) (w 0x5a402483e700a2 0x12402384d08093 0x1c414d8097015a 0x320a024c03f08b6))) (q (q (w 0x1bda04bc03f0272 0x189c11f82e7055a 0xab452e40ad8ace 0x144c05687e110fa) (w 0x1744398197160a 0x10b400380f513c2 0xe5449889910c62 0x228c086860f0c26)) (q (w 0x2b41ca808a815b 0x108c04b8ccd021a 0x1241a4829b0252 0x116c08d818300e2) (w 0xfa40d04049807e 0x21422b83490092 0x2242024c0710536 0xa6a038c5dd0bc2))))) (q (q (q (q (w 0x27c1a4894117da 0x12401f83490342 0x126069803f88ae 0x115c01f80d10211) (w 0x22e4e187e4810b 0xde03f80370061 0x25e4ef865b185d 0x12401f80370109)) (q (w 0xfe2008096806f 0x27c22c84710b41 0x1f3461a87e68093 0x2163b187d90fae) (w 0xd8a04bcab504dd 0x27c45b40ad813e 0x42604f894c81a3 0x27b208dc09f1281))) (q (q (w 0x27c4664139813e 0x60e04f831282a7 0x2b2a0c5c09f112d 0x27c1d2418d813e) (w 0x64604f86dc831f 0x19ba0c9c09f138d 0x27c59041a1813e 0x76e04f8c6e837f)) (q (w 0x186a109c09f17b5 0x27c2df4219813e 0x8ee04f8b26845f 0x296a12fc09f169d) (w 0x27c0784267813e 0x9a604f852481e3 0x3213fc09f13e5 0x27c46c400d813e)))) (q (q (q (w 0x85e04f82168507 0x2762047c09f011d 0x27c1de428f813e 0x49e04f8126855b) (w 0x362140c09f0501 0x27c08c40d9813e 0xace04f84628233 0x1052049c09f0125)) (q (w 0x1eac195409f852e 0xb2e2d28834857b 0x2a1a170c5a71069 0x15cc4cd42e7806e) (w 0xab2177c08718ba 0x8ea183c27315a6 0xcfc2a3423b95da 0x114c06c43138682))) (q (q (w 0xce4254842f015a 0xdbc11d40d984e6 0x18a11dc3a705ce 0xc9613982e70772) (w 0xe9c0c980e30781 0x2aac44a40e3849e 0xcf424984af103e 0x85c5c84193867e)) (q (w 0x7ac24181e5151e 0x1d1a070c27301c2 0x2aa0a2c0eb028a 0x15ea0f2c27301c2) (w 0xe1c206836b04fe 0xcec2508273049e 0xc9e17087d10bc2 0x28142bd80a90c95)))))) (q (q (q (q (q (w 0x9cc193813909c6 0x35419d85e10942 0xc9e17087d1049e 0x1da440b80691945) (w 0x145407280d30736 0xcec09c82b3140a 0xb843e887b5049e 0x9fc299857a866b)) (q (w 0xe1c066836b0c96 0x93c06a8327066a 0xc9e17087d10676 0x1d1c0eb82ff120d) (w 0x39408981030fd6 0xb843e883371002 0x33432543359052 0x20e40c9857b0673))) (q (q (w 0x19cc35988291426 0xc9c40f889501aa 0xd0c416833d067e 0x64e12782e10fa2) (w 0x192c22a83ad0949 0x3540c9827309ca 0x2ae20c9c2e10fa2 0xce21adc49307d2)) (q (w 0x34c3b4835b144a 0x232c3e38a5301ca 0x207c17087d1074e 0x64c40b824f064e) (w 0x1ed411e833486bf 0x1043b4835b0daa 0x15ec16780e501a6 0x33406a864b0752)))) (q (q (q (w 0x93c0c9881706be 0x1f4419b8801105a 0x106193881f05c2 0x34c512835b0ed1) (w 0xea44bc82cf01ca 0xc9c40f82e10fa2 0x2ef43da4193849e 0x1bf43cf8069066b)) (q (w 0xcf4072804719ba 0x207c3b48041067e 0x285419a435b864e 0xb3c02582210dfa) (w 0xcfc19e876906b6 0x11540208327103e 0x452020c193102e 0x124c2bd8b5d091e))) (q (q (w 0x1f4400880d30082 0x1f42020c24f05c2 0x1f4419c82e101aa 0x207a020c04105c2) (w 0x95411641938bc2 0x207c17c8c428443 0x20e432585e101ee 0x20042ed80cd01aa)) (q (w 0x20d4020881b066e 0x206a116c2e10fa2 0x200418080411886 0x64c17087d1066e) (w 0x8b43f585db1072 0x34c3b44193906a 0x1b40dc897c845b 0x147c50a86fd0f6a))))) (q (q (q (q (w 0x81c325876905f2 0x7c06a80cd01a6 0x200419d833f067a 0x20b417087d1066e) (w 0x1e943b443278326 0x52a03fc05d00fe 0x2041b7897d088a 0x205c02082e10fa2)) (q (w 0x34c1898768866b 0x75c29786b70d16 0xb843e88343067e 0x10440d83270fd6) (w 0xeac4f043398f6a 0xcd440b83391052 0x206c1a0833f00fe 0x205c19387eb0082))) (q (q (w 0xdbc20688b280ff 0x1f4440b807f05ce 0x77a03fc19305c2 0x17744be883903a2) (w 0x17e407a83371002 0x20b444a881f0d1a 0x19d460587b50326 0x10440d83130d12)) (q (w 0xcf403f83270fd6 0x8b417087d1067e 0x12120efc2e10fa2 0xc4c3b48341028a) (w 0x1741ed867312d6 0xcfc19e807f03be 0xc9c3f580411036 0x301c2348834828b)))) (q (q (q (w 0x51440f813f0e42 0xc4c07587690e8e 0xf6c339896b090a 0x1fac03f81df00ba) (w 0x206c0c9882d064e 0xd0419f833d0082 0x62c49d40418596 0x4da03fc48d05ce)) (q (w 0x22ac30b832f127e 0x5161b789d6827f 0x17840c9c8b308e5 0x77e00480ed04e6) (w 0x17744598b1f08e5 0x9cc0d580ed0bc2 0xd640c141df83be 0x72c2a88555031e))) (q (q (w 0x714139826503aa 0xa6c11480ed069a 0xad42e382628397 0x8a41e281cb0a9e) (w 0x77c1a680ed04e6 0xd5c1f141cb802a 0x12241bd854f0a42 0x1441c280ef04b2)) (q (w 0x71413980150396 0x3be0ef80ed069a 0x3bc07682730325 0xdac05640ef8bc2) (w 0x3bc1a28273078a 0x113a0e5c29b0327 0x2e4429082b5053e 0x8a42f0855b0312)))))))) (q (q (q (q (q (q (q (w 0x64c1bd8359078a 0x2dda0e5c1cb04e6 0x156c5e3822b0312 0x9f41d883dd0bc2) (w 0x129411481cb0022 0xdec1ac80ef078a 0x6262ee82730326 0x10a41ba82a9030d)) (q (w 0xd1413981830da2 0xe1402885dd01de 0x24c28b41938312 0x9845bc8aa90426) (w 0xdcc16f807104fa 0xdec04885e107ba 0x1440c9835906ba 0x3bc1a28273070a))) (q (q (w 0x17841f140718312 0x1c429885dd06ba 0x116c0c140718312 0x1c603885dd01de) (w 0x3c2048c19d0441 0x4940914093835e 0x48e457813481df 0x2b2092cc3b1831)) (q (w 0x104c3e44183884e 0x64e32187128313 0x3b20d7ca0b0265 0x22ca015c02b06ea) (w 0x13c58340ed86de 0x72e0f784a504e6 0x1f820efc33719a1 0x8866678011105e)))) (q (q (q (w 0xcb419581b50141 0x221a050c8ab0bf2 0x1e4c00342298bba 0xf6020803c8457) (w 0x198a116c041069d 0x10431e42598082 0x996020866484c3 0xa4a14fc0410c39)) (q (w 0x10405a42938082 0x5fe020817e816b 0x3092165c0411845 0x1041cc42df8082) (w 0xc4e020854a85c3 0x11b2193c0410b91 0x10408f43358082 0xce60208538823f))) (q (q (w 0x14a2020c0411789 0x222c60c40ef81de 0x136a19dc0d5040e 0x181434980dd023a) (w 0x30f409986111132 0x7c668411d857e 0xb2416c433d87a6 0xcec0da8233058a)) (q (w 0x1de458d82f91222 0x34c10380070e62 0xa9c15880d5018e 0x203c19e884719a2) (w 0x6d63d0886d03be 0x6120efc13116c9 0x7bc11a4185854e 0xac6023892e846b))))) (q (q (q (q (w 0xac41d4801500fd 0x1fc48181e080ff 0x786253807f02fa 0x2aa158c24f0915) (w 0x35464242d98ab2 0xcfe21187a4867b 0xd064ce80e50245 0xae419b833b1029)) (q (w 0x15821a1c7ff003e 0x44c0278993094a 0x14a40778279126e 0x238c30781d112d6) (w 0x10dc21981971832 0xf4c09884d70686 0x13e3ff801f00d2 0xd0416480c70e6d))) (q (q (w 0x21a42f08a09111a 0xcdc40a827b009e 0x1c3ff801f00d2 0x5b40f48116809f) (w 0x7a13cc27b1076 0x1dfc13c80070676 0xae419b881501a6 0xcee3ff8279884a)) (q (w 0x81a027c2dd009d 0xadc02742078866 0xca027c2dd0676 0x53c434888d0bde) (w 0x1c639870f0282 0xbdc0e881e900a2 0x30417c810b0e6e 0x3242198207126e)))) (q (q (q (w 0x13c3bf801f04f2 0x13e19b881504f6 0x14628c82590d59 0x14da039c073098d) (w 0x39444482f90b4a 0x226432a81330656 0x203c23d86030c0e 0x16940da40c9866e)) (q (w 0x42e23d87791112 0x6dc24b8495118d 0x1a4c19784db03fe 0xdfc44c82910c9a) (w 0x42c46481331522 0x1de406480df01ba 0x32619b880f08d2 0x37e34083a703c1))) (q (q (w 0x7da085c52702f1 0x16a43e9862315ba 0x5e41a3834502fa 0x7dc26081f08283) (w 0x5f40a0810b0c46 0x42e0bc8347068a 0x6b4053c0a7106d 0x85a0a0c1790216)) (q (w 0x325428881dd038a 0x50a0a7c3450356 0x9740ea41ad87e6 0xd240be814f0b52) (w 0x5043c3810b02f2 0x50623a80d68217 0xdda059c0b313a5 0xa020a7c9450976)))))) (q (q (q (q (q (w 0x132c173834b01f6 0x35400c810a82f3 0x73c0034117822e 0xa2c1c083ba836f) (w 0x1a4c196832f0cfa 0x9dc55941c58c9a 0x14641898a32839f 0x7120f8c2450482)) (q (w 0xcb42b385650406 0x2264001864d03e2 0x1984355813506ce 0x98414f849908fa) (w 0xf5c5a587bb09ba 0x19e434f86c907b2 0xfcc233846103f6 0x8c410088fc8007))) (q (q (w 0x7de2ab869e83e3 0x7fe40380f50fd1 0x9ba100c0bf04d5 0x1a101c2a3052e) (w 0x3a439442459142 0xd4c1128bb281d3 0x9ae0eb800684c3 0xdac05f81090229)) (q (w 0xb9a13cc24f070e 0xe8c11740498092 0x5f40bd8428845f 0xa4663c87048503) (w 0x1a14bc3f70b99 0x2be4003429f80f6 0xade12d80068547 0x101a0c3c1870501)))) (q (q (q (w 0x2600487c906e6 0x138219dc0bf02f9 0x92c0034341866e 0x7760ee80068497) (w 0xd0e30b8c19000d 0x9621a6c2fd0659 0x136c3dd81f10886 0x1a4c090832f01ba)) (q (w 0x1a06ec64d0c06 0xc6c0784027804e 0x38400340938126 0x48628983ca81c3) (w 0x224a0f8c8b1109d 0x55c3a94285850a 0x5c40b7821e869f 0x17426381c682df))) (q (q (w 0x176c108888c82e3 0xf4c0d281710423 0x1c0348210843f 0x216c43387fd043e) (w 0x8462d2836117da 0x73613981cd0829 0x87e2cf81bd044d 0x19a437c825b0256)) (q (w 0x69408c81cd0fee 0x3d45cd867b0fda 0x131a1acc18503e2 0x1fdc37c8ced00ba) (w 0x46424c81cd19ba 0x1fcc66687ff034a 0xd7e0e6811886b7 0x32141808c4312bd))))) (q (q (q (q (w 0x87a1b1c95b0fca 0x48c31c8231067a 0xa445f2421f8572 0x17403084c70e0e) (w 0x4641af8983043e 0xd6c1b181a50026 0x84410a85db06b2 0x31c57a421f830a)) (q (w 0x3d45cd867b0523 0x1ffa0f8c3d303e2 0xa463f98ccd0522 0xcf640983031119) (w 0x337c39b82c901b9 0x1a4c51d830310f2 0x205423488fe81bb 0x73406380dd0e3e))) (q (q (w 0x3a206ec693067a 0x18e4074c0c70592 0x374404886710d2 0x1a41e9829106c6) (w 0x1fcc50f87f681bb 0x21fc6578b0a839b 0x7344aa8861101a 0x18c40b780dd1102)) (q (w 0x183c309889912d6 0x1a42ed81f1026a 0x4c40c2821f000e 0x4da06ec21107a6) (w 0x2d4548406580ca 0x246c51d82df00ca 0xcac32686551132 0x21443ca81190572)))) (q (q (q (w 0x21743f8830110b6 0x107c198872680cb 0xc8c0328007018e 0x320c2ed885d0602) (w 0x201c42d87f107a6 0x19610880dd109e 0x3344888b990d79 0x2d60d2817101aa)) (q (w 0x70a032c5e100c9 0x24c42f4819b0572 0x6f206ec8a30c1e 0x4ac113898306be) (w 0x69408c85db0b3e 0x194267416f84b6 0x23fc48d8c9282e3 0xc0422f80070902))) (q (q (w 0x223417380f501ba 0x16941b088670ffa 0x17842ed81710337 0x2324433417197da) (w 0x5dc57141c388be 0x2e842098172839b 0x2134584832283e3 0x1d2c26180888423)) (q (w 0x1c40ad8161108a 0x1e4c3808211107e 0xc0442580dd000e 0x2a744a48805109a) (w 0x5c403281310fde 0xab417342118bb6 0x87e1398ad30892 0x206040814b12f9))))))) (q (q (q (q (q (q (w 0x1e220a5c1a30f12 0xa462098189123e 0x1a7c47f85e10fe5 0x1c14886f90aae) (w 0xdbc066845f0296 0x84410f87ff05ce 0x5f20a5c1710bb6 0x2060d186230102)) (q (w 0xe5402e833f14e1 0x24ec1f2835706ba 0x1b12148c36f14ee 0xfa420988c915b2) (w 0x117c07a81310522 0x313440442df85ce 0xb7c20988150df6 0x20400385e10522))) (q (q (w 0xb9c1b780cd08be 0x5c42ed8211043e 0x188c0f8414b8296 0x29b216fc34b068a) (w 0x25ac05f8201192e 0x17404388e90c1e 0xf9407d839f072a 0xdbc1738a771276)) (q (w 0x23242f488688403 0xfa420280d10e66 0xb9c183845f0402 0x33344ad85e101ea) (w 0x52c10885db02e2 0x77c05c8a908403 0x18c012833a8607 0x6541f2835d01f6)))) (q (q (q (w 0xdbc173813114ee 0x17a461a880880c7 0x1014068873300be 0x1c03183e90826) (w 0x33342f0832505ce 0x80410885db02e2 0xb04052405f8296 0x1fb44fb87d31076)) (q (w 0x8440a5805f1006 0x334040405f8bb6 0x2fe410f808186de 0x6245a240a5907a) (w 0x65402e87971356 0x1c0a0a5c00707ca 0xfa420984df03ee 0x178422f884f0296))) (q (q (w 0x4c4173836f019a 0x1c0eb8007100e 0x2fe410f8855014a 0x20f42ed885d0602) (w 0x17c40387f100ca 0xcd202fc05f1906 0x10f40018497012a 0x221450d824919ba)) (q (w 0x169443a81c70e1a 0x2fcc267870901ea 0x1960f9897c8007 0x1284032806d0819) (w 0xa1413b81a51306 0x86c0fe81c4812b 0x18344c886310ace 0x22643d483f3047a))))) (q (q (q (q (w 0x31242d286ff0c26 0x133c04a800700d2 0x2ffc5fc800317e6 0xeea001cbed00be) (w 0xbec4c8866b06f2 0x2734309812305fa 0x23a412483f712e6 0x1ea407a81c70e1a)) (q (w 0x193444c81f8814b 0x20dc3ac82ff0cce 0x169444280a502b6 0xc02f8bff099e) (w 0x286a001cbf917da 0x1c344c7840100ba 0x1920a5c45f10ce 0x1254189406580f6))) (q (q (w 0x1a7c36484db0186 0x8f450d81fb07fa 0x27841d5840c82e3 0x5c417d86668313) (w 0x48c44c81d30c9a 0x62402e88e917fa 0x52c0328007047a 0x117c13b85bd0a46)) (q (w 0xdbc26580f50336 0x216c41b886705ce 0x17c2d286ff0f52 0x228a032cbff0006) (w 0x15f419741719132 0x6260c484ca8337 0x132c112815104ed 0x5462d282e706de)))) (q (q (q (w 0x2fb4001805f00ca 0x19602e80488007 0x322001c00306c1 0x215c09887310592) (w 0x17c4428cd110c6 0x32602f8cd1018e 0x255400380dd0451 0x21f44428cd10b4e)) (q (w 0x1fe442b80c900e2 0x326001805f108e 0x257409fc13f0d3d 0x1c0d280c7147a) (w 0x1ff43f983f31386 0x7142b341d38fde 0x2c0432e41c587e6 0x199c17e82fb038a))) (q (q (w 0x184c44c89910c9a 0x212c43382a71146 0x7ce43a87a9106e 0x89c2cf85230379) (w 0x28cc0d288df0626 0x8c41208bb301aa 0x125422f85b3000e 0x28ec4e18c350b76)) (q (w 0x26441f986e10cfa 0x228c44c86930c26 0x25f40368798837b 0x27d45d281d101aa) (w 0x334276827310c2 0x208407a81310942 0x1c07488e080db 0x1acc32681bd00da)))))) (q (q (q (q (q (w 0x7cc451860f1132 0x8c40cd406d83a6 0x1034392859f0592 0x206425081a5018e) (w 0x60424a825881d3 0xff42db82c709b6 0x1c4e188e107f2 0x199c17e82fb01d2)) (q (w 0x210440c864d0d26 0x1b441f81710f22 0x14a036c1d303e6 0xe5402c81ed137e) (w 0xaa408686bd1562 0x9cc01584f30846 0x2a9c5a440538262 0x3224029887f1546))) (q (q (w 0x126c22f896b0cea 0x2ae4464860f0c26 0x333407a895f1146 0x1f9405284f5000e) (w 0x33344a4895f07e6 0x2a4445f826480a7 0x125c2db84650b76 0x2ae44648899092a)) (q (w 0x1f6c3c280f51146 0x33341f980530b4e 0x14e036895f1292 0x19f202cc2730941) (w 0x1c9c5a182c9027e 0x1c0d280c710b6 0x213c64186d91386 0x17c029883d10b6)))) (q (q (q (w 0x28f2029c0c90006 0x56c181406d818e 0x177403686250df2 0x2e2036c0530192) (w 0x167433389fb0726 0x69406e85dd1306 0xc02980710192 0x1cba06ec06d01ea)) (q (w 0x21fc16482ff069e 0x1c4aa88e11672 0x32444c864d01ba 0xa9c001805300e2) (w 0x1b603688a300da 0x37618085dd1099 0x374074c57d0ccd 0x32403688190fde))) (q (q (w 0x8c4360406d80a6 0x1e5c180853d0b3e 0x177406680d510ba 0x215442d87f1034a) (w 0x2c445ba40dd80e2 0xd436481df0b6a 0x1a40eb81fb055e 0x215406e8007047a)) (q (w 0x1b441e87f110b6 0xc02980710192 0x1ccc3718758806b 0x2264326816102b6) (w 0x252405288a300db 0x177453587e6814b 0x2942d380f90e82 0x320c4a48ccd072e))))) (q (q (q (q (w 0x14c038803509c2 0xa4201ac0030192 0x117c45982730642 0x222443182e706de) (w 0x1d43c440538ff2 0x10041f281950df2 0x20400389c307d2 0xdbc06688b304e6)) (q (w 0x2963fe87f305ce 0x9cc064c0ed05cd 0x37601a800300be 0x327411e83fb11c1) (w 0xbf417d8081000e 0x2264318864d0cce 0x1ea443a82a70c26 0x14c05288a5106e))) (q (q (w 0x4c402f8003006a 0x4bc3a740ed81ba 0xbe417f81e7008a 0x17448389e1076a) (w 0xa0c00081d708a2 0x270c0c586c510c2 0x1c1f4834b047a 0x33404082911166)) (q (w 0x37407682e706de 0x4c402980a501ea 0xd4153800300be 0x1740008006808b) (w 0x1fe443e81450102 0x134a029c071054e 0x11d402e8007147a 0x1c417381450102)))) (q (q (q (w 0xc042ee888c814b 0x3a641b80e901bb 0x22411e82c90245 0x20423a805d000e) (w 0x3d407482e7028a 0x1140388053014a 0x11601a800300be 0xf9438180750f2d)) (q (w 0x270c1f48401032a 0x1ae457e4053800e 0x17408d81fb1276 0x14c427814508de) (w 0x2154040800703ae 0x33445984ed04e6 0x216c42b82e706de 0x4c4022881d0fe2))) (q (q (w 0x11601a800300be 0x14e0d2898300b1 0x1241da801101ad 0x1bda008c07b0012) (w 0x263c2d3805d0b2e 0x117c1b78cd10296 0x270c0e1405992be 0x44003806307d2)) (q (w 0x3344098895f00b2 0x320c07a82e706de 0x1ccc31c80b68023 0x440a2847500ba) (w 0xdbc17388b304e6 0xc02f8c83199a 0x2ca2008c045006a 0x1a4c404867d018e))))))))) (q (q (q (q (q (q (q (q (w 0x3124406889900e2 0x201c153801312aa 0xc402895b0fd2 0x17c008880f1026) (w 0xf941908808806b 0x2034000805d028a 0xdbc064845f04e6 0xc00982a705ce)) (q (w 0x443f481ff100e 0x444ad803500be 0xbfc05a822a8003 0x155c003400381ce) (w 0x146c1b5869f12f6 0x46249818d09ba 0x1d640088b5d11a9 0xfd40a184310006))) (q (q (w 0x20dc3fe8867038e 0x42d284cf1346 0x1f2c08b82268007 0x1372008c25b034a) (w 0xce201ac3eb0946 0xb142f98045864e 0x2b5c5468059806a 0x176c11b8233111a)) (q (w 0x18c43268693191e 0x1ea443a86131132 0x39c3ac8137000e 0x17e2d28011099e) (w 0x9b4031c0590599 0x2b5c17182370466 0x176c446830115b6 0x2264498864d0d26)))) (q (q (q (w 0xa9c02f81350c1e 0x1c3d48875099e 0x1c03485a50022 0x133c3fe88670022) (w 0xe5f680030b4a 0x1af2008c6bf0389 0x122c06a805f8862 0x254003407b96ba)) (q (w 0x1bac09a89a300d2 0x4444c807b01ca 0xbf417f87590976 0x1c2a03dc8850f52) (w 0xefc189803d01ce 0x1b8433e8381087a 0x18fc4c8891b0ace 0x1e3432686530caa))) (q (q (w 0x148c23d807b0cce 0x21d4098814f0b7a 0x1c3201ec88507e6 0x8f41248007012a) (w 0x42d28885007a 0x133c5f68bff0006 0xf400185e6807b 0xf614280068007)) (q (w 0x362001c00317e5 0xc00085db0892 0xab4194826880f7 0x9cc098814f1456) (w 0x1ec00185e70002 0x19341a680108007 0x14d44dd83ce8023 0xac07982b51492))))) (q (q (q (q (w 0x20dc11d407b84e6 0x25600180010b4a 0x97c02e83e90045 0x62449d845f08ee) (w 0xe9c0bc82e706de 0x254001800110ce 0x1f1a011cbed0b4a 0x299408582a10706)) (q (w 0x8c13984a5024e 0x400183a700fe 0x2011c3610007 0x8c001880300f6) (w 0x812001c00312b6 0x29bc3334023875a 0x1d6405c809581ce 0x1ff400084b1095e))) (q (q (w 0x193444c8cba814b 0xbfc003866700d2 0x134023875912fa 0x1af4052848d16ba) (w 0x4c405980cd01aa 0x400180230ffa 0xc42585e1110a 0x1ea011cbed0b4a)) (q (w 0x4c400080030166 0x9cc0558023008f 0x27a2011c0010046 0x63a026c27f0342) (w 0x10241b9840f02a2 0xe9c02680df03c2 0x400180b30046 0x11c1b080038262)))) (q (q (q (w 0x422001c00312b6 0xbaa011c2771566 0x39c2bc80b5193a 0x169444687591152) (w 0x8c05c80478262 0x124c001800117fe 0x32ec311838e8047 0x1d641b580e70082)) (q (w 0x133c43a87a910ce 0xb54446404d8b4a 0x21fc3ac83f30212 0x133c37f804d10ce) (w 0x9dc0118bff0b4a 0x41bb84930006 0x20ea011cbed0262 0x1fb441b88211616))) (q (q (w 0x1ee00181ce809b 0xb84052c623000d 0x219c43f888d06d6 0x9dc2d286ff10ea) (w 0x63403d8bed17fe 0x401184bb009a 0x219a011c4930006 0x2e42d2804719c2)) (q (w 0x11e0018bff0bb6 0x40c245822f0305 0x35407f848a809b 0x2b0c026805f00f7) (w 0x8c02382770b4a 0x2acc05380010006 0x8e5f6800304ee 0x11e3fe82ff0129)))))) (q (q (q (q (q (w 0x8f400888b90435 0x219c4428c9d00d2 0x1c3d4884b0ffa 0xc13b82850b4a) (w 0x13e451940118046 0x445f6402389ee 0x2494111401186c2 0xc000807f04ee)) (q (w 0x3340bb404d97da 0x17e492807f15c6 0x4600885a50099 0x13606883e90991) (w 0x1c340e383f50285 0x10fc11640959096 0x187c31d82cb0b86 0x8cc050869f0dd2))) (q (q (w 0x50c4d583ef07d6 0x5bc0038c9d00d2 0x176c4468301012a 0x219c3fe8875049e) (w 0x4008884b054e 0x15ec03d40a18006 0x1d642f384bb049e 0x40508885008e)) (q (w 0x11e00188370022 0x1ee03f840d00bd 0xa8413e80bd0085 0x68c08c817d0382) (w 0x1ec023404380fe 0x1f92023c8370002 0x2322050c047030a 0x321439a827908be)))) (q (q (q (w 0x39c17f82d5187a 0x1ff441b81310eb2 0x293a053c3f30fca 0x15ec35e83570bee) (w 0x93c28283cd141a 0x1b84489888c8167 0x29c05984930976 0x212c43f88670ffa)) (q (w 0x4400080a1110a 0x1cd2050c0470006 0x39c08e88c9009a 0x136173845f106e) (w 0x11dc34f88ab1729 0x20dc249818d09b6 0x1343f240a788be 0x2ce0128986809b))) (q (q (w 0xf3407286bd1192 0x117c03f84bb14ce 0x4ca05ec24f05ce 0x29c15880e500d6) (w 0xb9c05e888d0602 0x28402687590fca 0x443fe8867008e 0x2e464540478002)) (q (w 0x1fcc02385db0ffe 0xd0c34f404d8e86 0x12c66b84db12fa 0x41c063849308aa) (w 0x35449582cf0562 0x4402687ef08f6 0x13600187f30002 0x6944be845508d5))))) (q (q (q (q (w 0x50c02e8ccb000e 0xfcc3f78131049e 0x1fbc3f9804d0ff2 0x13600080110006) (w 0x46415c85fb00cd 0x124c066811480d7 0x1a4c19585b709b6 0x1c60c88990c9a)) (q (w 0x11c2ed80b900d6 0x44098824f009a 0x1ac13540a18002 0x21145898b67035e) (w 0x4400181310142 0x31c16d40a1809a 0x93c08c81c10406 0x15ec0be82d2814f))) (q (q (w 0x306205ec505079a 0x12e4134845f13fe 0x176c05e8493096a 0x213206cc24f01aa) (w 0xac453384931616 0x29c00380d91936 0x13402380030142 0x44000824f01aa)) (q (w 0x1c57b87728143 0x4c43a780e700d6 0x65c471406b8602 0x75c28d836b0a1e) (w 0x2f4003818d15ee 0x176c434806b014e 0x35405088611042 0x40018131049e)))) (q (q (q (w 0x1a035c04d0022 0x4ec13440a182de 0x15ec25b81090966 0x93c06680d502fa) (w 0x37e0d284a1014f 0x102073c131029e 0x2c5408a8cbb0926 0x1e8443682210eaa)) (q (w 0x4c4034814307e6 0x75c11e89068083 0x21145898b67108e 0x3ca020c1310082) (w 0xf342bd817b02fa 0x354020824f0976 0x1c098814f049e 0x179c001800101ce))) (q (q (w 0x106035804d0022 0x245206fc82101bd 0x4c457b81d7047a 0x1c06f85e681cf) (w 0x104430886301ce 0xc000804d00d6 0x169c00e40418022 0x40088041009b)) (q (w 0x27c1404041808e 0x68c08c804309ca 0x53c224404380fe 0x27e098807b00d7) (w 0x10600080110082 0x2a446480b302f9 0x2ce173845f01ca 0x4402380410099))))))) (q (q (q (q (q (q (w 0x26b43a240418002 0x442ed80d90172 0x1fa40eb88090002 0x2c644028003101a) (w 0x11e02080130262 0x11c187824f0285 0x201440480010022 0x10400981311632)) (q (w 0x4008806b00f6 0x46020895b0262 0x56c3ac81471181 0x32740348c731346) (w 0x223418080b5000e 0x1ff426781310bb6 0x3744d540138b4a 0x1c64e8069047a))) (q (q (w 0x1ff40098885050a 0x4413b85a5099e 0x42009c3610006 0x177400840418bc2) (w 0x12b41598268808f 0x103416940b58956 0x93c05a85050af6 0xc02380b980d6)) (q (w 0x4c400080130022 0x11e2ee80b88027 0x409882df00bd 0x544009800304ee) (w 0x4a001c0130022 0xe0008003013e 0x1b4099401397da 0xe5407289fb0e1a)))) (q (q (q (w 0x334405a85150562 0x444a48ccd009a 0x4009806b0006 0x256a020c0410262) (w 0x1452001c0410006 0x10617380b504ce 0x4098801300d6 0x219a000c0030022)) (q (w 0x1702001c885035a 0x2fb2008c4fb09f2 0x177c04d4013866e 0x335434783f31572) (w 0x6142d3894919a2 0x3212036c5e5066e 0x2e0204fc4990bbe 0xcdc3ec80850bc6))) (q (q (w 0x1b42f281310bbe 0x322407f810680db 0x95c16a82090256 0x7941f980950682) (w 0x1346688c85049e 0x1a3c2f185df066e 0xcdc66685e500da 0x15c1278002810b)) (q (w 0x1c034804d199a 0x16a42f28337010a 0xe19b894900da 0x1b400180130039) (w 0x5f40e64003866e 0xcdc04f84da80af 0x1a3a036c2e708be 0x2264349806d0bca))))) (q (q (q (q (w 0xc00e87d71146 0x21619b87cd0026 0x113426d8cef0431 0x1fc05982b10926) (w 0x1a3c04ac2e708be 0xcdc03580ab0082 0x1ae00980030262 0x320c03686d70d3d)) (q (w 0x1f405b406d866e 0x183c498896b129e 0x1a3c0ae8c890ba6 0x32413984e100da) (w 0xcdc2d38c83030a 0x4c03580850262 0xe19b8ccd0006 0x4e05f80c500ad))) (q (q (w 0xde01b8a4903a9 0xd2c1a8834502a5 0xe6c1e4851480d7 0x8fc01f406d8992) (w 0x1f622f82e6807f 0x2f9a042c00300a9 0x7ac003409f82fa 0x21e04380068157)) (q (w 0x1a059c1a7000d 0x89c00340b791de 0x32612a80068173 0x1a06cc1e9000d) (w 0x94c00340dd833a 0x39e10a897681bf 0x1a074c98b000d 0x274400340ed939e)))) (q (q (q (w 0x3fe4ba800681eb 0x1a081c7bd000d 0x8540d5410995a2 0x45634b8006821b) (w 0x1a08dca99000d 0x167c003411d8d76 0x49e5de80068247 0x1a095c6c7000d)) (q (w 0x2b54003412f96ae 0x4ee0df80068267 0x121a09fcb7b000d 0x12840034147842a) (w 0x53e27880068297 0x5d2078c0f1000d 0x16e40034153842a 0x36006800682bb))) (q (q (w 0x1a0b7c7c5000d 0x85439e4171921e 0x5e62eb800682eb 0x1a0c0c865000d) (w 0x8540ca4183913e 0x23e10a808e830b 0x1a067c0cf000d 0xa3c003418d871a)) (q (w 0x6565478006831f 0x90a041c2150105 0x5b4003419b842a 0x1e603c800682db) (w 0x1a08cc119000d 0x8540b9419d8a8a 0x6860dc800682e7 0x1a0d1ca65000d)))))) (q (q (q (q (q (w 0x5c00341a58816 0x69e1778006802f 0x1a0d5c2150649 0x24c00340918122) (w 0x6be5e680068127 0x7c2039c073000d 0x85463841b9842a 0x2060408006837b)) (q (w 0x1a021c043000d 0xc315400780a6 0xa52001c085066e 0x32c0cd4053893e) (w 0xda042c2730056 0x6ac13981a302e2 0x14f418580c2806f 0xc00080548197))) (q (q (w 0x44cf877c80ab 0x33c5f641718006 0xf45f6419b82e2 0x24020d1c19b04ee) (w 0x1d8a003c0070062 0x1d8c040805500f6 0x40d1800700d6 0xc2003c0550006)) (q (w 0x34c00381a380aa 0x9dc5714007800e 0x7060018000837f 0x18aa01ec2770079) (w 0x6fa0e1c0550382 0x66e0e18b6f0336 0x202067c0cf1201 0xc00080cf0086)))) (q (q (q (w 0x66c2ed8b6f1306 0x15a003c1c3000e 0xfa446187c9030a 0xdbc3bc876b1386) (w 0x100c46880e68087 0x1dc40a2813916c2 0xdbc17380cd0086 0x10e3b1876b0efa)) (q (w 0x176c3bf8b711615 0x1dac3be876300f6 0x43b287670086 0x1ee02a80070006) (w 0x1ec040c5e10ee1 0x1d9c02a80070086 0x68c003c0030002 0x2982003c00701a6))) (q (q (w 0x136a021c1730822 0xa2c065407b8526 0x5f40bd82628197 0xf4c02140cf84a2) (w 0xc00087628087 0x43b340e780aa 0xfcc09e41398006 0x5ce3b687790ee2)) (q (w 0x4f407381710079 0x1db43bc877107e6 0x1c00181390002 0x1df42348b5a807b) (w 0x26444d48a588273 0x1a7c34c805d1156 0x76409c867d0b2a 0xc3b3814b014e))))) (q (q (q (q (w 0xfcc3be8b6f0ed6 0x39c3b687790ee2 0x7040038171007a 0x1d9a01ec0030bce) (w 0xc01e81c102e6 0x154018803d800e 0x29c069803c814f 0x22e5c0808a807b)) (q (w 0x1b02053c0d30fc1 0x1dfc1188301060a 0x2dbc2ee809f0246 0x1d9c4cf80cd01aa) (w 0x1df43b187790eca 0xc000803d00aa 0x48e06981a281cf 0xbfc0bf40e781ce))) (q (q (w 0x5840ad88eb0e72 0xa5c37841398eba 0x2f443b78139161e 0x16944cf8047047a) (w 0x1de43b287670eda 0x1c02a877d0ec6 0x39c0018001007a 0x2fa407589068273)) (q (w 0x7404282ff0fae 0x3e45f6823d0e82 0x15400187cf0f9a 0xf4073813901a6) (w 0xf602a8139014e 0xc00080d30ed5 0xf602a803d0fa6 0x124c508824f0179)))) (q (q (q (w 0x1df43bf83010646 0x43b887670eca 0x2162ed80070006 0x212050c5a50141) (w 0x1df401e85a5133e 0x354001800102b6 0xc00080550ec6 0x1540638762810b)) (q (w 0x1dfa053c0030002 0x1d9c3b28ad70bb6 0x2d3205ec03d0006 0x195448d8081049a) (w 0xf405388eb017a 0x1bc4003876d0ece 0x2060018001010a 0x1df40b280a10079))) (q (q (w 0x20405380550ec6 0x64a01ec0030002 0xa2415880470926 0x2f440eb82e501ca) (w 0x16944cf863f1236 0x23ac371864d0caa 0x1ce417f803d014e 0x1543b1877d0102)) (q (w 0xc00087670eca 0xd40224001800e 0x609180008007 0x974000400785ba) (w 0xf618c8000806b 0x2022c3170001 0x2ac000404783de 0x20613a800080ab)))))))) (q (q (q (q (q (q (w 0x2042c1130001 0x41400040a18222 0x2ae0808000814f 0x205ec3150001) (w 0xbc400040e781fa 0x3f617a800081d7 0x2080c2f30001 0xbdc0004105863e)) (q (w 0x44e13d80008223 0x2091c1dd0001 0xba400040d981b2 0x4f618e80008273) (w 0x20a5c31b0001 0x3a4000416585da 0x5c6168800081d3 0x20b9ca190001))) (q (q (w 0x2b1400040a38146 0x5fe3e1800082f7 0x20c9c1f50001 0x474000419b8db6) (w 0x68e6318000823b 0x20dfc4250001 0x10d400041c19776 0x71632480008387)) (q (w 0x20e3c4370001 0x4ec00041cd8876 0x51e0a380008277 0x20e7c4bd0001) (w 0x13bc00041d3952a 0x53e0a7800083ab 0x207bc0f70001 0x3c400041d783c6)))) (q (q (q (w 0x54e0a9800081e3 0x20ecc98d0001 0x2ec000416f82de 0x5d60ba80008177) (w 0x20eec24b0001 0x60c000401f803e 0x77e4c980008307 0x20f0c5590001)) (q (w 0x106400041e3846a 0x79e188800083cb 0x20b6c16d0001 0x1e400041e9851a) (w 0x6760ce800080f3 0x43a0d0c1a10001 0x6940004007800e 0x5e00b8000821f))) (q (q (w 0x2070c0e10001 0x3bc00040938126 0x6964e4800081df 0x20e5c1cb0001) (w 0x6d4000404f809e 0x7ae1038000836b 0x32000c9170001 0x68e0d180f581ea)) (q (w 0xb641ef82710501 0xda42bd41ed849e 0x10bc12781ed0b46 0xbc1da41ed87be) (w 0x8e0118840805f 0x2040c68087005d 0x74a017c0eb0336 0x7a40d14087853e))))) (q (q (q (q (w 0x68e55a82628337 0x24143ea41d38272 0x3e43ef87410fce 0x68c07541ef8fae) (w 0x28b404e41a386f6 0x177c0f282e70552 0x172c154826e813b 0x276080809d0bce)) (q (w 0xb9c154846f012d 0x68404e81010bba 0x2e3204bcbed048a 0x3214641894902fe) (w 0x1e42d3804d19a2 0x1a3c1a0813f18b6 0x7942f283330852 0x40417c816f0bbe))) (q (q (w 0x320c24d86b4813b 0x257c2708949020e 0x9bc131842309da 0x179c00085cb00ce) (w 0x27408080d902de 0x744091809717da 0x4fe15083b28003 0x12742cc87a90d99)) (q (w 0x27542e085a70576 0xcac19681ef0022 0x2664455868b0dbe 0xe5c29686b90d6e) (w 0x2524083853d1906 0x256c6688c8509c2 0x3644a880010bba 0x27408082f902de)))) (q (q (q (w 0x744091809717da 0x52c02282168003 0x600081108023 0x3c41ba814d025d) (w 0x36409c8bed0102 0x32f43eb40978002 0x25242d3809d809a 0x3a44a88c8509c2)) (q (w 0x2e403380b302ee 0x38409e820b0296 0x1e402e80fd0326 0x3a604b8bed0336) (w 0x169c4a48b031905 0x37c03c819d12a2 0x12c5cf80dd031a 0x5340148287019e))) (q (q (w 0x3840cd8193022a 0xd40748191032a 0x33e04b8bed0002 0x179c4f185a701f1) (w 0x3a40c881af019e 0x1e407e8001006a 0x604b8bed0336 0x25e0d783330275)) (q (w 0x205437d8a63100d 0x91c13740cf901a 0x5a2074c2a905ce 0x176c07440938126) (w 0x69c0d0810f0102 0x3a606c800117da 0x1cc2f185e10125 0xa407f40938166)))))) (q (q (q (q (w 0x74c04980ff8122 0xecc09f829d0342 0x3a406c80010bb6 0x24e5f6810100aa) (w 0x15b402d83d10159 0x574039851b0ad2 0xaa414d81a10166 0x48c02282a504de)) (q (w 0x2640db404581b2 0x2fc3df82d70aea 0xaa41378ab506ba 0x32407f808d0342) (w 0x11410980910a3a 0x42ed85e30042 0xedc5f681010246 0x3a4049805501b2))) (q (q (w 0x20407f80f0808b 0x2fb402280d90272 0xa8c0b440458002 0x52c05c80b30102) (w 0x7a40888191031e 0x1784022817901fa 0x60008bed0bc6 0x914022c0a90341)) (q (w 0x69c022405b8002 0x2daa02dc00100b6 0x10ac012815d0266 0x4039c0a10342) (w 0x26a42b3409197da 0x26643ce86bf00ba 0x320c1f98ba5072e 0x256c4af84e11292)))) (q (w 0x574276851312a2 0x6d402280b3004e 0x15400081d101ca 0x2fb42ee85df00b6) (w 0x458122 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,873798393872465966),(1,123323420671525002857275417),(2,36271648783038509220282407),(3,1342132619454013450),(4,8634058125024022347911),(6,810742502202130478),(8,103915124482205),(9,113812473847946),(11,1302574),(13,107212048482320),(14,120408737988662),(15,12281856078),(16,121510666289266),(17,1657437920154132577),(19,131956563042350),(21,15771689074),(22,12282052672),(23,4746623651680688653531369612132398),(24,12215115830),(25,4464548965583463874585),(26,12148170866),(27,1058459724906152050),(29,819741454112309264),(30,16980091061),(31,37783101309056312618115089),(32,1013430326574727282),(33,1013423728699359279),(34,76473413401579070629855278),(35,15771984011),(36,13892788366),(38,120408738046066),(39,138550747037810),(40,36271648855100501573304360),(41,309519165923762284773637333018),(42,15771983918),(43,932351785292611718),(44,479138343840596640478417246265181223534617),(45,7637825844910499282990),(47,1017933926202097847),(49,32154429981206925804014531940548238101941433204770),(50,13892788239),(51,1277980),(53,1966275),(54,120410416455794),(56,129207717544050),(57,72543629724574381622837294),(59,1302583),(60,9597550638),(61,517287686287239341286995271216470185050184),(62,1695833),(63,14698537099),(64,873796743262683250),(65,124258706964527),(66,14698111115),(67,113811064496174),(68,123707944271896),(69,594273485251816488272923115567),(71,72845602992627645978632239),(74,8375808211589635252255),(75,106115557048366),(77,1135030266030391389),(78,30242472504923240408244693318156656654),(79,1080970572995838086),(80,14698111123),(81,129207382007947),(82,124258102992942),(83,14698127515),(85,10537361547),(86,116561924391106),(87,124255217016946),(89,11208286254),(90,1013431426891661426),(91,127556637483054),(93,990911227650875531),(94,12953559197),(97,7464223873909382364845528995692578),(101,61147023404446352143169496717835239458),(103,5111746643766496111485817281052703),(104,119310703411353),(108,11476754478),(109,1080969475833340048),(110,11342766126),(111,97318121644078),(112,131957166850094),(113,9335110967619881549938),(115,10537361555),(117,12617924778),(118,103915459821614),(119,100616723734642),(121,124259512238194),(122,810742502336348206),(123,103366375071858),(124,123707273224246),(125,123159866613912),(129,96766553808942),(130,16980091037),(132,7157994304219489812526),(133,94018043199622),(134,1017922379651792943),(137,12282388594),(139,12282323082),(140,1085468677547900974),(141,7158129427602614665262),(142,129203757498414),(143,386577386038335467288713041540026365878298),(144,70424098393610355521101871),(146,23878683284364725808521241),(147,1085460978416599086),(148,8892285520461749043339),(149,1085481320052777006),(150,66196436950019579625201678),(160,8302012214354600149126),(161,66196436693305054948745230),(162,15101190286),(163,1099006961804787759),(167,7158183463649907982382),(168,131956496523379),(169,70729318477786623937232943),(172,12215115806),(174,15570362414),(178,12684976283),(181,131957100503155),(182,1022417732673814574),(184,124258908299378),(185,16443154602),(186,1053962723153567791),(188,132502561038382),(189,129205234016395),(190,124804368777350),(192,113810863087662),(193,120408469757998),(194,7674777888648294653999),(195,9298032791750934839410),(196,8855495615104752402547),(197,121510599205058),(200,98968060395688),(204,34155733468823776118898735),(207,124257096310953),(208,873792345753042990),(209,1135031362858074226),(210,14698496147),(212,131956563452070),(213,1058459724100288559),(214,66196436765371994835509262),(215,106114281971758),(218,16107061360),(220,1085481322737287215),(222,13087719471),(223,1135031363327942770),(224,129207314825355),(225,134155586691186),(226,8043694750227223527580),(227,101167352037490),(228,106393515609144219029741656),(229,1135039063264419954),(230,101167352062066),(231,120960977100914),(234,9297983252155033763954),(235,7158183477945102811250),(236,129207784521867),(237,65893098771575330949005467),(238,106665581322286),(239,1135030261802688605),(240,15167807602),(241,139103992635506),(243,106115020177522),(245,103366442541170),(246,76170960729882059406229618),(253,29058392078),(267,98967590600871),(285,1085496717511090370),(294,711652310518538270),(295,14698569842),(304,15101091960),(305,134155586650226),(311,134154512908402),(313,15772442738),(315,15705333875),(332,139104664330354),(335,113809185431598),(344,120960977158258),(347,132503030603822),(350,1012731670813146649329471389730),(353,1851527),(357,14942425704640249831496),(371,1769679),(391,8855365002463449587776),(401,4612231007314788229180),(404,139103389261938),(411,1581239),(416,15705055338),(432,12885844032),(445,124259109585010),(449,129203019341938),(451,120411020378226),(482,129207784546474),(487,128107802738802),(525,309519165923793816569373777949),(526,1080987069898670224),(544,4612122915974116999197),(554,120407999996018),(615,13825368142),(624,15704965226),(628,72846451475274652586131570),(634,4169319980766740209695),(652,1621361843598065704),(678,436899197539835933),(683,238047421784081),(686,1491103),(701,1053963273782313099),(705,16443400371),(773,3416349),(779,3547423),(780,124830150524792067640909838),(788,11031603344631304355874),(792,3481903),(820,37782879903088132489469969),(826,3481935),(839,15033966688),(848,1080944184179867760),(857,3416427),(862,80273610948728),(864,37783396483989135304392752),(880,1585329197751697487),(895,16107069552),(900,1080987069696835665),(921,105565331324985),(943,12322785372643577421855),(954,644050484600373279),(977,8634058125577939419334),(981,123617277192009961460531234),(1021,2914878327861679611935),(1049,12987070839973862924367),(1096,76171182131329593450250374),(1100,3383583),(1110,1080988167665156142),(1118,23689682958),(1130,100615112966264),(1136,1441214007528063023),(1139,1585329197751664657),(1145,1013423728900579470),(1146,109412398870107956041179215),(1150,101167352119342),(1151,1585335794821455960),(1152,129203220398110),(1156,4169256925423617753102),(1157,216198623187427342),(1160,292766964349394958),(1162,216198623455862798),(1165,3514721),(1172,1085496716705276043),(1174,3383643),(1180,27716214798),(1181,13960339658),(1186,14765744323),(1188,13825917006),(1191,3416445),(1192,12215107614),(1197,12886392896),(1199,15033876576),(1201,2398346971951317434382),(1204,2892111),(1218,292764765326139406),(1224,3481969),(1232,34156139382775536758947882),(1233,9664618512),(1249,4464621025927287545903),(1278,111225787599529898595065903),(1281,93469629595694),(1287,1441220604597829661),(1288,9298167939323516395550),(1290,355825057190502431),(1296,1013413832088191132),(1298,114363102093451),(1313,4612208495364301086808),(1315,34156139369260889183813712),(1321,13893189767),(1336,8265096223605025980599),(1337,97318390079534),(1339,1053962173532463308),(1367,86321931419664),(1369,16175087817),(1370,138554908508349),(1371,1585335794821431325),(1395,111225787599529900205940815),(1397,15571108047),(1415,927828394320977935),(1422,13577312604388730609711),(1425,1589876233792323632),(1445,12322906976431257542670),(1448,100609676484638),(1457,10604142622),(1463,12282290222),(1472,8855364996965891448886),(1473,7600878300365559554063),(1477,13356005721448725102634),(1489,13577312604387119996975),(1491,981871590655615114),(1492,819742004003143814),(1493,7600770212331275804806),(1497,1769667),(1521,37783101264017017004220447),(1526,1491059),(1529,15033327712),(1538,4169432579004432842799),(1540,4169401060405050466335),(1543,1135036313881682090),(1544,1621361843598065703),(1547,355810761995763743),(1548,157235464757279),(1549,292764765259030545),(1552,11843791580102031720474),(1555,100616723611694),(1557,13578388967448719925321),(1576,1292601819042373720),(1601,14631223386),(1602,16912924796),(1603,32342344752912628957028366),(1604,12215091228),(1606,1950108668511100942),(1610,1900739),(1618,129204831371294),(1624,132503030833198),(1630,37782879876059934434238478),(1632,3579078221848289452046),(1640,16107618416),(1648,1134992876058189917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577927 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x8c409a805d0205 0x14f435c89a10c2e 0x254464284e11716 0x9c0ae84ed0a26) (w 0x320a013c05503a2 0x321427089490836 0x19c27689510123 0x9c0d0814f015e)) (q (w 0x59407281b500e6 0x2fb402d80550002 0x15bc0814027808a 0x684022c02502ba) (w 0x15601380010142 0x40b28045029d 0x3645d38bed004e 0x27a013c0550002))) (q (q (w 0x422022c0e70156 0x15bc05b4055811a 0x25c0c880ea80b7 0x1ce0d781e703ba) (w 0xf428388f30bcd 0xd40b980eb04c6 0x21c14f8a0301ea 0x284042809e810f)) (q (w 0x1142ee8168811b 0x9c0c08073010e 0x46a049c00117da 0x25e01380010152) (w 0x2662f384eb1449 0x264017820b1441 0x24c2f3809701b6 0x6040228087011a)))) (q (q (q (w 0x38401380730002 0x244668402f97da 0x3ac131803d09da 0x29cc0ed803502e6) (w 0x2544022806701be 0x2340178027012e 0xf65f680e10002 0x2ea41b5847708b9)) (q (w 0x17642c18299015a 0x177420e802107a2 0x714075820f041a 0x280c06e821701da) (w 0x2eac039809701b6 0x234022802f007a 0x860138bed0002 0x320c4ad830d00a5))) (q (q (w 0x334464284e11292 0x11404680670042 0x9c039800101ca 0x865f6802f01c2) (w 0x8405980251405 0x303c08d4021804e 0x61a017c38304e6 0x176c0c0812b0152)) (q (w 0x40138bed0042 0x33c610832c807b 0x2c402a818303be 0x3ac13782f90846) (w 0x3401a817312a2 0x8c415b8cb11756 0x5e403980e5012e 0x842ed802f0bc2))))) (q (q (q (q (w 0xf4000802717da 0x280c014805a801b 0x3400580b30236 0x600080270042) (w 0x22b40d4819f11f9 0x169403c400b96de 0x2c13b811d001b 0x45a010c00116de)) (q (w 0xa60b6802781b2 0x400580210226 0x8601380008017 0x4010800d184d) (w 0x46401481be801b 0x2c2ed800d0226 0x1a000c0170002 0x1862003c1fd0c52))) (q (q (w 0x2384602864d0a26 0x1c061400b847a 0x3645e8832800f 0x27c37084930145) (w 0x6b421880d5117a 0x133c433800100d2 0x865f685a50dfe 0x334082817b11a9)) (q (w 0x169442d8cc10eb2 0x4267806907e6 0x1bfc0108bed17e6 0x865f683370bce) (w 0x2fb4013c33706c1 0x177406a88908053 0xc2c0d88006805f 0x305c48a89850612)))) (q (q (q (w 0x8f40fd86c91222 0x22343d4887500d2 0x1bfc01c85230b4a 0xa4066802f099e) (w 0x2fb401085dd0002 0xe04028400796c6 0x159c21e853f0376 0x2c26f84dd1746)) (q (w 0x7ec1f9869f0d92 0x169443f887510ce 0x9c267823d00d2 0x1bfc003800117da) (w 0x258c06589088017 0x1eac2e04021847a 0x6cc00286af0b26 0x2c741f883ed1822))) (q (q (w 0x223429e89fd0042 0x21fc3d488750bba 0x7ec2d286c90dd2 0xa426782a700d2) (w 0x2c003800117da 0xaf2002cb630dfe 0xc119823700b2 0x3062001c64d0d26)) (q (w 0x1cd2003c0031132 0x6c4031400b818e 0x2a010c28b0616 0x1ea419b8361000e) (w 0x176c446886710ea 0x45f680050b4a 0x244401089848017 0x2264349800b182e)))))) (q (q (q (q (q (w 0x403482a7026e 0x21d43d4833706c2 0x176c2d2888d10ce 0x142f08bed000a) (w 0x268a002cb63099e 0x1af434f88e700de 0x3340fd845f01aa 0x544433818905ce)) (q (w 0x2fb400285a50dfe 0x2c02e81888017 0x140b5800517da 0x216c47f888c8017) (w 0x33402b402190ce 0x1a7c2ab89a31252 0xb9c11d845f0042 0x17842ed80010b4a))) (q (q (w 0x108c538402781aa 0x29dc1ca835d08fe 0x24b44d184131276 0x26c34f86930aae) (w 0x2acc1b785db0042 0x216c173845f04ee 0x9dc02f85e10b4a 0x2c5f68001004e)) (q (w 0x22002cb63000a 0x34c002400980ea 0xe9c0d2400597da 0x9cc1b5810c8017) (w 0x35a010c0050002 0xac002827303c2 0xb0c04f4027800a 0x176c13981e303c2)))) (q (q (q (w 0x9340cc4029800a 0x3064000402f8ee2 0xac201ac005003e 0x2ad40f54039814e) (w 0x9cc0e181bf06f6 0x9c01ec0050226 0xe1c40340278052 0x137c5a5836508be)) (q (w 0x11600280010ebe 0x427a808b12bd 0x176c4a48005036a 0x24e4001405192b6) (w 0x1fec43a87350f52 0x23fa001c0690b4e 0x1c3eb84691646 0x1f6c38d801d0fca))) (q (q (w 0x257c64280030f0a 0x252400080050e66 0xe4a8805112b6 0x56c64440078bba) (w 0x306c642870d061a 0x415f85a7024a 0x1f5c65e874080a3 0x1f7c3f3801d01f2)) (q (w 0x14000806900a2 0x224003895b1292 0xe4a88003004e 0x1a402285db061d) (w 0x19d4002801f0002 0xd444c86930c26 0xc0138809101a 0xae40cb81c6800f))))) (q (q (q (q (w 0x411e88e1043a 0x176c0da4045800a 0x19340038045000a 0x1a430988990c62) (w 0xc00f8001006a 0x176c3bc4007800a 0x7c0008b51005e 0x1c3b380050006)) (q (w 0x201c2498038800f 0x2adc47f84db0e8a 0x202438f881308d2 0x1a4c0028007009e) (w 0xbe00180351132 0x71c0e6801102cd 0x3dc17c832b0572 0x193406a80cd03aa))) (q (q (w 0xbc00280351132 0xca008c003000e 0x75c22a82f91422 0x33439c81d501de) (w 0x1df412680d50882 0x1c4c002804f16a2 0x1c00887670ee2 0x15ec0be40078006)) (q (w 0x2d412780f302ea 0x68a008c0050002 0x23d429684ed03a2 0x203a017c3970a7a) (w 0x44403802f0bc2 0x20342ee804f01aa 0x1c002801f0226 0xc01a860f0d66)))) (q (q (q (w 0x112008c767004e 0x184c44c86310c9a 0x7c000803500d2 0x75c39c402f800a) (w 0x1b0417c830d01aa 0x1774027853d0efa 0x4411e802f0eee 0x1400085e1036a)) (q (w 0xe00380270006 0x1e001803100ee 0x4600280b50561 0xe00380d30005) (w 0x1e1e9801f12b5 0xf940e7802500ad 0xfa424987a3030a 0x195448d84df09b6))) (q (q (w 0x3ec00388e112be 0x117c1b78001036a 0xf4c00f873305ce 0x4da012c0050006) (w 0x1c001402f98a2 0x2544334007800a 0x7c041804d0082 0xce000800507a6)) (q (w 0x9411e87750289 0x6ac0038733036a 0x400283d3003e 0x178407d40258006) (w 0x1c3401ac41314ee 0x1bda01cc2e70b4e 0x306c0128039006a 0x40d580070e66))))))) (q (q (q (q (q (q (w 0x141e9801f05ce 0x7c4a880030066 0x1e002800307a6 0xc1e9801f02b1) (w 0xe0038131000a 0x8e428c40078bbe 0x30ac16585650d5a 0x302401183f315ce)) (q (w 0x226434986131322 0x1f5a00fc53d1832 0x36002801d001a 0x1a3c64285a7003d) (w 0x142f181b5066e 0x1c00080030682 0xc19b8949004e 0x7c2f28002803f))) (q (q (w 0x3e404e8740803f 0x1f7c3f0800d0fb2 0x2e0c3ea87e50fce 0x9c0038337003e) (w 0x1400185e30002 0x1e001833712a2 0x360028337006d 0x32240c380bd0175)) (q (w 0x15340c58009028e 0x290c53b870d0b1e 0x320c29e80fb007e 0xcc2d38cd105ce) (w 0xcdc000868f190a 0xd0403e85e30bbe 0x1400385e5001a 0xc19b89510006)))) (q (q (q (w 0x16b41f48a468013 0x3ec24c8a4314ee 0x14f401982e71906 0x1f943f387e10fb2) (w 0x341a080090ec6 0x177c2f185e500fa 0x1e0038003066e 0xe9c0058a531121)) (q (w 0x1dc003400980fe 0x1c19b80308017 0x202001c00b0006 0x93c079802b0382) (w 0x22003c00504e6 0xf2004c00501c6 0x784448400b8bb6 0x72c00282730056))) (q (q (w 0xaac4c2400d800a 0x11c1e2401f9216 0xca4010809f015a 0x14139802b03c2) (w 0x8e1ca8a148043 0x844a48be31909 0x257c6688c830356 0x1c00280011202)) (q (w 0x84014803c8043 0xd9401181d88043 0xac0f0810d09d2 0x9cc01080011292) (w 0x41398083000a 0x840058ca5000a 0x8605f80028017 0x1c2011c1610005))))) (q (q (q (q (w 0x2e0058005000e 0x8f44a48065003d 0xc4ad8cd109ea 0x12c009401f8002) (w 0x96001893b0092 0x1f844e183e91702 0x7c3e787d90fca 0x9e2ed801f8002)) (q (w 0x15d4249853b00f5 0x183c4a783cf0562 0x283a014c8990d26 0x33841868ab7023e) (w 0xa407280a71912 0x2264305864d0d26 0x1ea443a8c850c1e 0x30641f48231009a))) (q (q (w 0x1a40a183eb07de 0x256c4af89490ff6 0x93c00f80270002 0x1b40684029800a) (w 0xc002802905ce 0x1d6200ec005003a 0x1a46438669155e 0xa62d380030002)) (q (w 0xdbc23881290025 0x3214014894905ce 0xc4af84e11906 0x2c013801d003e) (w 0x1f54334803a8027 0x23c01240298006 0xa4173804908e2 0x1d0400087d70006)))) (q (q (q (w 0x1f5c24c8323061a 0x1f643ef87e50fce 0x9c00e80130f9e 0x4e4a8800b003e) (w 0x4c00ec0c70005 0x4a00fc5dd0027 0x2140be40238046 0x7b406280210022)) (q (w 0x4c0058003000a 0x55c6444011803e 0x320c6428949197a 0xb9c0118b0f09c2) (w 0x2c001800108ea 0x2544008801f0026 0x3042ae800b803a 0x177c005c0030016))) (q (q (w 0x2c0af80028023 0x1a3c09689488027 0x7b4062817d010a 0x4419b8003049e) (w 0x4587800702ea 0x2c2f180130e12 0x440064007800a 0x342f1800a801b)) (q (w 0x20cc4b48b4a801b 0x1a3c64289491906 0x4419b8005036a 0x2c0068341000e) (w 0x4c3848001161e 0xc0a4800b0bc6 0x2840be40078016 0x4040815301e6)))))) (q (q (q (q (w 0xc00480c5000a 0x320a000c00700fe 0x72434f8951191a 0xb9c02e845f0d1e) (w 0xcdc00181b50092 0x2c03380010026 0x2c0aa8007000a 0x52400585e30006)) (q (w 0x2c0b1800b0006 0xe1a580018006 0x2002c00f0001 0xd24000400786a2) (w 0x2e1a280008013 0x2006c3550001 0x64000400f802a 0x4e1a380008023))) (q (q (w 0x42a00ac3530001 0x6600780050022 0x2eca00ec06b0001 0x400280110282) (w 0x453881bc803f 0x2400680070016 0x6e093801a8043 0x251405385db09a9)) (q (w 0x34000801d0922 0x360048013002a 0x2ecc41d845f005d 0x20843b5801d0bb6) (w 0x36000800d103a 0x206402e80610035 0x640028001003a 0x43b58021001a)))) (q (q (q (w 0x16940b8810c801b 0x24001800d04c2 0x26000800b000a 0x2400680a5003d) (w 0x432004c0030016 0xc002800901a6 0x2600480170016 0x3600481b90001)) (q (w 0x2bac1f481210059 0x2ecc22f893b0106 0x3c00686a11042 0x400980030012) (w 0x402180050022 0x34c04140058012 0xe0018009000a 0x4c00583e70011))) (q (w 0x4c49d8008800b 0x24001829e8017 0x15b464a4003800a 0xc000800b0842) (w 0x742f08007002a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h75 h80 h95 h107 h111 h115 h119 h124 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577927 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4065,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1088 18),Z2031,Z3397⟩,⟨⟨Z342,Z4161,Z342,Z342⟩,Z1282,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨Z652,Z1504,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z2947,Z3981⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4086,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,Z2063,Z3496⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),Z2341,Z3765⟩,⟨(R Z695 u16 16),Z1545,(R Z2699 u124 124),Z3926⟩,⟨(R u115 Z953 115),Z1886,(R Z3015 u124 124),Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1197,(R u34 Z2132 34),Z3591⟩,⟨(R u75 Z544 75),Z1401,Z2369,Z3827⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1668 1) 34),Z2757,Z3944⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R (R Z3199 u61 61) u64 64),Z4027⟩⟩,⟨⟨⟨Z309,Z4136,Z309,Z309⟩,Z1226,Z2236,Z3637⟩,⟨(R u80 (R u75 Z598 75) 80),(R (R Z1469 u31 31) u61 61),(R (R Z2461 u16 16) u64 64),Z3874⟩,⟨(R u80 Z821 80),(R u98 Z1742 98),(R (R Z2880 u55 55) u64 64),Z3963⟩,⟨Z1053,(R Z2007 u119 119),(R u128 (R u127 Z3298 127) 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4070,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z2042,Z3439⟩,⟨⟨Z346,(R Z4165 u124 124),Z346,Z346⟩,(R u18 Z1293 18),(R Z2324 u111 111),Z3738⟩,⟨Z657,Z1513,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3914⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1178 u119 119),(R u107 Z2093 107),Z3517⟩,⟨(R u75 (R u65 Z443 65) 75),(R u59 Z1345 59),Z2354,Z3793⟩,⟨(R u80 Z711 80),(R (R Z1628 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨(R u115 Z963 115),Z1893,(R u63 (R u59 Z3031 59) 63),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4111,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1202,(R u98 Z2151 98),Z3602⟩,⟨(R u75 Z550 75),Z1413,Z2375,Z3832⟩,⟨(R u80 Z809 80),(R u98 (R u65 Z1694 65) 98),Z2768,Z3948⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),(R u128 Z3215 128),(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z320,Z4140,Z320,Z320⟩,Z1235,Z2242,Z3644⟩,⟨Z622,Z1478,(R u128 (R u80 Z2480 80) 128),Z3879⟩,⟨(R u80 Z827 80),(R u107 Z1777 107),(R u128 Z2896 128),Z3967⟩,⟨Z1063,Z2011,Z3317,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4076,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),Z2046,Z3463⟩,⟨Z351,(R u18 Z1305 18),(R (R Z2328 u111 111) u125 125),Z3756⟩,⟨Z663,Z1527,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3918⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2966,Z3993⟩⟩,⟨⟨⟨Z146,Z4097,Z146,Z146⟩,Z1182,(R u107 Z2103 107),Z3540⟩,⟨(R u65 Z450 65),(R u75 Z1370 75),Z2359,Z3801⟩,⟨Z724,(R (R Z1632 u16 16) u64 64),Z2736,Z3936⟩,⟨(R u18 Z972 18),Z1900,(R u59 Z3075 59),Z4018⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4125,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1213,(R u98 Z2158 98),Z3616⟩,⟨(R u107 (R u75 Z556 75) 107),Z1423,Z2379,Z3854⟩,⟨(R u80 Z813 80),(R u98 Z1730 98),Z2783,Z3954⟩,⟨Z1023,Z1955,(R u128 Z3219 128),Z4036⟩⟩,⟨⟨⟨Z331,Z4147,Z331,Z331⟩,Z1262,(R u107 Z2253 107),Z3680⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),(R u115 Z2525 115),Z3897⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1790 107),Z2904,Z3972⟩,⟨Z1070,Z2017,Z3327,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1151 u31 31) u55 55),Z2056,Z3488⟩,⟨Z386,(R u82 Z1319 82),Z2332,Z3761⟩,⟨Z670,Z1533,(R Z2671 u51 51),Z3922⟩,⟨(R Z941 u51 51),Z1874,Z2989,Z4000⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,Z1189,Z2117,Z3560⟩,⟨Z472,Z1394,Z2364,Z3809⟩,⟨(R u80 (R u75 Z751 75) 80),(R u128 (R u80 Z1652 80) 128),(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),Z3085,Z4022⟩⟩,⟨⟨⟨Z275,Z4130,Z275,Z275⟩,Z1217,(R u107 (R u75 Z2205 75) 107),Z3620⟩,⟨Z565,(R Z1445 u124 124),(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨(R u80 Z817 80),(R u98 Z1736 98),Z2804,(R Z3959 u124 124)⟩,⟨Z1044,(R (R Z1983 u47 47) u55 55),(R Z3228 u125 125),Z4041⟩⟩,⟨⟨⟨Z335,Z4151,Z335,Z335⟩,Z1273,(R Z2275 u124 124),Z3688⟩,⟨Z638,Z1500,(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R u59 Z2916 59),Z3977⟩,⟨Z1076,Z2025,Z3339,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4066,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1094 18),Z2039,Z3432⟩,⟨⟨Z343,Z4162,Z343,Z343⟩,Z1285,(R (R Z2300 u47 47) u61 61),Z3726⟩,⟨Z653,Z1507,(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨(R u82 Z901 82),(R u34 Z1814 34),Z2948,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1161,Z2064,Z3498⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2343,Z3767⟩,⟨(R Z697 u16 16),Z1546,Z2700,Z3927⟩,⟨Z960,Z1887,(R Z3017 u124 124),Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4107,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1199,(R u34 Z2135 34),Z3594⟩,⟨(R u107 (R u75 Z545 75) 107),Z1404,Z2370,Z3829⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1669 1) 34),Z2761,Z3945⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R (R Z3200 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨Z310,Z4137,Z310,Z310⟩,Z1227,Z2239,Z3639⟩,⟨(R u80 Z604 80),(R (R Z1470 u31 31) u61 61),(R u128 Z2473 128),Z3875⟩,⟨(R u80 Z822 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2881 u55 55) u64 64),Z3964⟩,⟨Z1057,(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3299 127) 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),Z2043,Z3452⟩,⟨⟨Z347,Z4166,Z347,Z347⟩,(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3739⟩,⟨Z658,Z1515,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3915⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z3988⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4094,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R (R Z1179 u95 95) u119 119),Z2096,Z3525⟩,⟨(R u75 (R u65 Z446 65) 75),(R u59 Z1350 59),Z2356,Z3794⟩,⟨(R u80 Z712 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨Z964,Z1894,(R u59 (R (R Z3042 u43 43) u51 51) 59),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4112 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1210,(R u98 Z2152 98),Z3613⟩,⟨(R u107 (R u75 Z551 75) 107),Z1414,Z2376,Z3848⟩,⟨(R u80 Z810 80),(R u98 (R u65 Z1695 65) 98),Z2778,Z3949⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R u128 Z3216 128),Z4033⟩⟩,⟨⟨⟨Z328,Z4144,Z328,Z328⟩,Z1241,Z2243,Z3651⟩,⟨Z628,Z1479,(R u128 (R u80 Z2481 80) 128),Z3881⟩,⟨(R u80 Z828 80),(R u115 (R u107 Z1780 107) 115),(R u128 Z2900 128),Z3968⟩,⟨Z1064,Z2013,Z3319,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4077 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1121 82),Z2047,Z3464⟩,⟨Z353,(R u18 Z1306 18),Z2329,Z3758⟩,⟨Z664,Z1528,Z2647,Z3919⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2971,Z3994⟩⟩,⟨⟨⟨Z158,Z4098,Z158,Z158⟩,Z1184,(R u107 Z2106 107),Z3542⟩,⟨(R u65 Z452 65),(R u75 Z1375 75),Z2361,Z3803⟩,⟨(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47),(R u128 Z1647 128),(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨(R u18 Z974 18),Z1901,(R u59 Z3079 59),Z4019⟩⟩,⟨⟨⟨Z244,Z4126,Z244,Z244⟩,Z1214,(R u98 Z2160 98),Z3617⟩,⟨(R u107 (R u75 Z557 75) 107),Z1425,Z2380,Z3855⟩,⟨(R u80 Z814 80),(R u98 Z1731 98),Z2787,Z3956⟩,⟨Z1025,Z1958,Z3220,Z4037⟩⟩,⟨⟨⟨Z332,Z4148,Z332,Z332⟩,Z1265,(R u107 Z2254 107),Z3682⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),Z2539,Z3899⟩,⟨(R u18 (R u1 Z838 1) 18),(R u115 Z1791 115),(R u128 Z2905 128),Z3973⟩,⟨Z1072,Z2019,Z3328,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4083,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2059,Z3489⟩,⟨Z402,(R u82 Z1322 82),Z2333,Z3762⟩,⟨Z671,Z1534,(R u115 Z2679 115),Z3923⟩,⟨Z948,Z1880,Z2997,Z4002⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4102,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1190,(R u34 Z2125 34),Z3564⟩,⟨(R Z509 u66 66),Z1395,Z2365,Z3813⟩,⟨(R u80 Z752 80),Z1659,Z2753,Z3941⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),Z3091,Z4024⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4131 u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1218,(R u107 (R u75 Z2211 75) 107),Z3632⟩,⟨(R (R Z586 u11 11) u16 16),(R Z1446 u124 124),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3866⟩,⟨(R u80 Z818 80),(R u98 Z1737 98),Z2805,Z3960⟩,⟨Z1048,(R (R Z1984 u47 47) u55 55),(R u128 (R u127 Z3292 127) 128),Z4042⟩⟩,⟨⟨⟨Z336,Z4152,Z336,Z336⟩,Z1274,Z2276,Z3697⟩,⟨Z647,Z1501,(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2922,Z3978⟩,⟨(R u18 Z1081 18),Z2026,Z3341,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4067,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1103 82),Z2040,Z3434⟩,⟨⟨Z344,(R Z4163 u124 124),Z344,Z344⟩,Z1286,(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z654,Z1509,(R u115 Z2623 115),Z3909⟩,⟨(R u82 Z902 82),Z1824,Z2958,Z3983⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4089,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R Z1176 u95 95),(R Z2088 u43 43),Z3500⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),Z2345,Z3773⟩,⟨(R u80 Z700 80),Z1552,Z2707,Z3928⟩,⟨(R u115 Z961 115),Z1888,(R u63 (R u59 Z3019 59) 63),Z4011⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1200,(R u98 Z2145 98),Z3595⟩,⟨(R u107 (R u75 Z547 75) 107),Z1406,Z2371,Z3830⟩,⟨(R u80 Z807 80),(R u98 (R u65 Z1689 65) 98),Z2762,Z3946⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z3201 u61 61) u64 64),Z4030⟩⟩,⟨⟨⟨Z318,Z4138,Z318,Z318⟩,Z1228,Z2240,Z3641⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),(R u128 (R u80 Z2477 80) 128),Z3877⟩,⟨(R u80 Z824 80),Z1746,(R (R Z2883 u55 55) u64 64),Z3965⟩,⟨Z1058,(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3300 127) 128),(R Z4048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),Z2044,Z3460⟩,⟨⟨Z348,(R Z4167 u124 124),Z348,Z348⟩,(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3741⟩,⟨Z659,Z1516,(R (R u115 Z2644 115) u123 123),(R Z3916 u124 124)⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4095,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R (R Z1180 u95 95) u119 119),Z2100,Z3536⟩,⟨(R u75 (R u65 Z447 65) 75),(R u59 Z1356 59),Z2357,Z3799⟩,⟨(R u80 Z713 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨Z970,Z1898,(R u59 Z3073 59),Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4113,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,(R u98 Z2154 98),Z3614⟩,⟨(R u107 (R u75 Z554 75) 107),Z1418,Z2377,Z3849⟩,⟨(R u80 Z811 80),(R u34 Z1720 34),Z2781,Z3951⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R u128 Z3217 128),Z4034⟩⟩,⟨⟨⟨Z329,Z4145,Z329,Z329⟩,Z1242,(R Z2247 u43 43),Z3654⟩,⟨Z630,Z1481,Z2488,Z3895⟩,⟨(R u80 Z829 80),(R u107 Z1781 107),(R u128 Z2902 128),Z3969⟩,⟨Z1065,Z2014,Z3323,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4078,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,Z2053,Z3465⟩,⟨(R Z378 u16 16),Z1311,Z2330,Z3759⟩,⟨Z665,Z1529,Z2664,Z3920⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2977,Z3997⟩⟩,⟨⟨⟨Z159,(R Z4099 u124 124),Z159,Z159⟩,Z1186,Z2109,Z3543⟩,⟨Z460,(R u75 Z1381 75),Z2362,Z3806⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u128 (R u80 Z1648 80) 128),(R (R Z2748 u119 119) u125 125),(R Z3938 u124 124)⟩,⟨(R u18 Z981 18),Z1903,(R u59 Z3080 59),Z4020⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4128,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1215,(R u98 Z2163 98),Z3618⟩,⟨(R u107 (R u75 Z558 75) 107),Z1426,Z2381,Z3856⟩,⟨(R u80 Z815 80),(R u98 Z1732 98),Z2788,Z3957⟩,⟨Z1032,(R (R Z1979 u47 47) u55 55),Z3222,Z4038⟩⟩,⟨⟨⟨Z333,(R Z4149 u124 124),Z333,Z333⟩,Z1268,(R u107 Z2256 107),Z3684⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨(R u18 (R u1 Z840 1) 18),(R u115 (R u107 Z1792 107) 115),(R Z2908 u119 119),Z3974⟩,⟨Z1074,Z2020,Z3335,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4084,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1154 u31 31) u55 55),Z2061,Z3493⟩,⟨Z406,(R u82 Z1323 82),Z2335,Z3763⟩,⟨Z690,Z1535,(R u115 Z2680 115),Z3924⟩,⟨(R u115 Z950 115),Z1881,Z2998,Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4104,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1191,(R u34 Z2128 34),Z3582⟩,⟨(R u75 Z541 75),Z1399,Z2367,Z3823⟩,⟨(R u75 Z761 75),(R u34 (R u1 Z1663 1) 34),Z2755,Z3942⟩,⟨(R u18 Z986 18),(R u34 Z1918 34),Z3177,Z4025⟩⟩,⟨⟨⟨Z300,Z4132,Z300,Z300⟩,Z1223,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3633⟩,⟨(R (R Z588 u11 11) u16 16),Z1447,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3868⟩,⟨(R u80 Z819 80),(R u98 Z1739 98),Z2859,Z3961⟩,⟨Z1051,Z1997,(R u128 (R u127 Z3293 127) 128),Z4043⟩⟩,⟨⟨⟨Z340,Z4158,Z340,Z340⟩,Z1277,Z2285,Z3703⟩,⟨Z650,Z1502,(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),(R u59 Z2927 59),(R Z3979 u124 124)⟩,⟨(R u18 Z1083 18),Z2028,Z3375,(R Z4063 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4069,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),Z2041,Z3437⟩,⟨⟨Z345,Z4164,Z345,Z345⟩,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3735⟩,⟨Z656,Z1510,(R u115 Z2636 115),Z3913⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4090,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1177 u95 95) u119 119),(R u107 Z2091 107),Z3505⟩,⟨(R u65 Z440 65),Z1341,Z2349,Z3774⟩,⟨(R u80 Z701 80),Z1606,Z2710,Z3930⟩,⟨(R u115 Z962 115),Z1892,(R u63 (R u59 Z3025 59) 63),Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4110,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1201,(R u98 Z2148 98),Z3596⟩,⟨(R u107 (R u75 Z548 75) 107),Z1412,Z2374,Z3831⟩,⟨(R u80 Z808 80),(R u98 (R u65 Z1692 65) 98),Z2767,Z3947⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R u128 Z3214 128),Z4031⟩⟩,⟨⟨⟨Z319,(R Z4139 u124 124),Z319,Z319⟩,Z1234,Z2241,Z3642⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),(R u128 Z2478 128),Z3878⟩,⟨(R u80 Z826 80),(R (R Z1770 u43 43) u51 51),(R (R Z2884 u55 55) u64 64),Z3966⟩,⟨Z1059,(R (R Z2010 u111 111) u119 119),(R u128 (R Z3316 u124 124) 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4075,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1115 82),Z2045,Z3462⟩,⟨Z350,(R u18 Z1303 18),(R Z2327 u125 125),Z3745⟩,⟨Z660,Z1525,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3917⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2965,Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),(R u107 Z2102 107),Z3538⟩,⟨(R u65 Z449 65),Z1369,Z2358,Z3800⟩,⟨Z722,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R u18 Z971 18),Z1899,(R u59 Z3074 59),Z4017⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4124,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,(R u98 Z2157 98),Z3615⟩,⟨(R u75 Z555 75),Z1421,Z2378,Z3850⟩,⟨(R u80 Z812 80),(R u34 (R Z1729 u2 2) 34),Z2782,Z3952⟩,⟨Z1021,(R u98 Z1950 98),(R u128 Z3218 128),Z4035⟩⟩,⟨⟨⟨Z330,Z4146,Z330,Z330⟩,Z1259,(R u107 Z2250 107),Z3661⟩,⟨Z631,Z1490,(R Z2512 u51 51),Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u115 (R u107 Z1789 107) 115),(R u128 Z2903 128),Z3971⟩,⟨Z1069,Z2016,Z3325,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,Z2054,Z3467⟩,⟨(R Z379 u16 16),(R u82 Z1316 82),Z2331,Z3760⟩,⟨Z666,Z1532,Z2665,Z3921⟩,⟨Z917,Z1866,Z2978,Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4100 u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1187,Z2115,Z3553⟩,⟨Z471,(R (R Z1389 u95 95) u123 123),Z2363,Z3808⟩,⟨(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47),(R u128 (R u80 Z1651 80) 128),(R (R Z2750 u119 119) u125 125),Z3939⟩,⟨(R u18 Z982 18),Z1904,(R u59 Z3081 59),Z4021⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4129,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1216,(R u107 (R u75 Z2200 75) 107),Z3619⟩,⟨(R u75 Z559 75),(R Z1443 u124 124),Z2435,Z3857⟩,⟨(R u80 Z816 80),(R u98 Z1735 98),Z2802,Z3958⟩,⟨Z1038,(R (R Z1982 u47 47) u55 55),Z3223,Z4040⟩⟩,⟨⟨⟨Z334,(R Z4150 u124 124),Z334,Z334⟩,Z1271,(R u107 Z2258 107),Z3686⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2912,Z3976⟩,⟨Z1075,Z2021,Z3337,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1155 u31 31) u55 55),Z2062,Z3495⟩,⟨(R u1 Z411 1),(R u82 Z1325 82),Z2339,Z3764⟩,⟨(R Z694 u16 16),Z1536,(R u115 Z2683 115),Z3925⟩,⟨(R u115 Z952 115),Z1882,Z3001,Z4008⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4105,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1192,(R u34 Z2131 34),Z3589⟩,⟨(R u107 (R u75 Z542 75) 107),Z1400,Z2368,Z3826⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1666 1) 34),Z2756,Z3943⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),(R (R Z3198 u61 61) u64 64),Z4026⟩⟩,⟨⟨⟨Z308,Z4134,Z308,Z308⟩,Z1224,Z2223,Z3635⟩,⟨(R (R Z590 u11 11) u16 16),Z1455,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3873⟩,⟨(R u80 Z820 80),(R u98 Z1740 98),Z2878,Z3962⟩,⟨Z1052,(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3294 127) 128),Z4045⟩⟩,⟨⟨⟨Z341,(R Z4160 u124 124),Z341,Z341⟩,Z1280,(R (R Z2297 u47 47) u61 61),Z3704⟩,⟨Z651,Z1503,(R u98 (R u82 Z2583 82) 98),Z3905⟩,⟨(R u18 Z891 18),(R u34 Z1812 34),Z2946,Z3980⟩,⟨(R u18 Z1087 18),Z2029,Z3395,Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
