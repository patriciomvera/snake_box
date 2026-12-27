import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 13825409102) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 3288719403) (lf 6241853525) (lf 3277107)) (node (lf 1243039680132481045) (lf 1396146674501828646) (lf 53332555816989) (lf 3309929)) (node (lf 14698373275) (lf 103916399599773) (lf 1925227) (lf 117657945423896)) (node (lf 56628540153895) (lf 1679437) (lf 112434528969722038816768052) (lf 11677728814))) (node (node (node (lf 109962438312073) (lf 133055537627226) (lf 109962438312073) (lf 109962438312073)) (lf 35737416622097) (lf 1761367) (lf 3350935)) (node (lf 10256777044238889312262) (lf 66524279136297) (lf 53332555800657) (lf 3424627)) (node (lf 1288047087694594070) (lf 11953940565911115726914) (lf 129758144315562) (lf 113260167282716)) (node (lf 3825606697) (lf 5436465223) (lf 3162371) (lf 15369420854))) (node (node (node (lf 2080514059) (lf 983141) (lf 2080514059) (lf 2080514059)) (lf 11289920813158069854242) (lf 53332287348821) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 893029) (lf 3416479)) (node (lf 35736342732825) (lf 126457663258823) (lf 843823) (lf 10603749406)) (node (lf 58827831894059) (lf 53331750363153) (lf 3277077) (lf 133053390143546))) (node (node (lf 936845489248239752) (lf 4094107701) (lf 119311240331416) (lf 3244381)) (node (lf 50031738724379) (lf 1548349) (lf 128108608643271) (lf 119856431841296)) (node (lf 319523) (lf 14027399305) (lf 1666395641519816786) (lf 13825064995)) (node (lf 3288702989) (lf 12470512453668838203458) (lf 3522847) (lf 14362001475)))) (node (node (node (node (lf 319495) (lf 14362124374) (lf 319495) (lf 319495)) (lf 3154468903) (lf 6241820693) (lf 3408183)) (node (lf 14295441557) (lf 101717107957927) (lf 68725987057749) (lf 3244397)) (node (lf 51131384569877) (lf 35738222010417) (lf 59930565173323) (lf 126454038577176)) (node (lf 100617059377319) (lf 6241787981) (lf 66528305946681) (lf 128654538260526))) (node (node (node (lf 352267) (lf 1876064) (lf 352267) (lf 352267)) (lf 97318524526737) (lf 1540279456911474758) (lf 3506497)) (node (lf 100615985504407) (lf 35737953443865) (lf 1585320401054597152) (lf 3342709)) (node (lf 10738720918) (lf 1745101) (lf 68726792478765) (lf 10469810204)) (node (lf 12416524455) (lf 647239) (lf 3260675) (lf 12214796342))) (node (node (node (lf 5301985297) (lf 128658296356966) (lf 5301985297) (lf 5301985297)) (lf 133602945179827) (lf 53332287348761) (lf 3293523)) (node (lf 119309428007061) (lf 1414163272303001642) (lf 1941733) (lf 3539325)) (node (lf 53330676293661) (lf 7047028807) (lf 1941713) (lf 10603986974)) (node (lf 129204361732267) (lf 14027448521) (lf 3424537) (lf 13825065024))) (node (node (lf 1237141) (lf 12416622771) (lf 1558296054712582170) (lf 3440993)) (node (lf 50031738707979) (lf 68723839311931) (lf 127558852821190) (lf 128652524994576)) (node (lf 368681) (lf 8560262142083443769480) (lf 134706483716275) (lf 15435874339)) (node (lf 90673421238059478307651596) (lf 133605361361107) (lf 3260709) (lf 15704342595)))) (node (node (node (node (lf 4765048839) (lf 133055269191766) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 16443416787) (lf 3211577)) (node (lf 30238650343447) (lf 101167352037526) (lf 68725987057693) (lf 3211631)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 13355929156955920744490) (lf 10201563160)) (node (lf 100067236446375) (lf 14027432139) (lf 1693419987324829752) (lf 102266795671606))) (node (node (node (lf 5033517067) (lf 983136) (lf 5033517067) (lf 5033517067)) (lf 11879702673) (lf 1540278906820018198) (lf 3195205)) (node (lf 14429708439) (lf 94300641405253634983526424) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 35736342749213) (lf 47834058006599) (lf 15906726061) (lf 133051376877596)) (node (lf 11879653513) (lf 13960339658) (lf 3350935) (lf 113262180548666))) (node (node (node (lf 5301854215) (lf 133056611369066) (lf 5301854215) (lf 5301854215)) (lf 12550856883) (lf 66526426865689) (lf 3424599)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 57731273482279) (lf 86871082516496)) (node (lf 53330676293649) (lf 7047159881) (lf 1908913) (lf 128653464518686)) (node (lf 1053944579064430763) (lf 14027399313) (lf 3375389) (lf 827456))) (node (node (lf 1269911) (lf 12685090997) (lf 120960977617098) (lf 3162467)) (node (lf 102815008792731) (lf 68723570860061) (lf 127008761233574) (lf 85772107743256)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 134156727763122) (lf 1015843)) (node (lf 15906218155) (lf 14698602707) (lf 3309863) (lf 117661569302606)))) (node (node (node (node (lf 110511187435657) (lf 14630559834) (lf 110511187435657) (lf 110511187435657)) (lf 11745444006) (lf 16443482325) (lf 3440955)) (node (lf 30238650327047) (lf 66524279136309) (lf 121510666338508) (lf 3342703)) (node (lf 8117414155484147122316) (lf 680003) (lf 129207851638955) (lf 100066027552796)) (node (lf 1384489) (lf 15906611405) (lf 1711436585663037532) (lf 117659958689846))) (node (node (node (lf 95118293082253) (lf 15704342629) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 118761685926038) (lf 3342661)) (node (lf 31338296188951) (lf 101717040857256) (lf 133056343867619) (lf 3187075)) (node (lf 53328528793625) (lf 127007486189767) (lf 876647) (lf 95668115193886)) (node (lf 8560118009301034123400) (lf 53331750412365) (lf 3383707) (lf 12483076154))) (node (node (node (lf 5436219409) (lf 16241361010) (lf 5436219409) (lf 5436219409)) (lf 1482805) (lf 119311441764505) (lf 3391835)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 6913024071) (lf 9664200720)) (node (lf 88521223381137) (lf 15638012103) (lf 1990771) (lf 11677319203)) (node (lf 3288703019) (lf 63228026200147) (lf 3359007) (lf 16241279040))) (node (node (lf 1728667) (lf 16443220149) (lf 1810525) (lf 3359079)) (node (lf 120409073885339) (lf 68723570810909) (lf 13282128667113555558440) (lf 102264782405656)) (node (lf 1876149) (lf 129207314800843) (lf 66528306159701) (lf 11677491246)) (node (lf 15906349229) (lf 1744981) (lf 3457325) (lf 15369617486))))) (node (node (node (node (node (lf 73735) (lf 13825441870) (lf 73735) (lf 73735)) (lf 3288719399) (lf 7852466261) (lf 3309875)) (node (lf 1243039680132513813) (lf 1396146674501828630) (lf 68725718605909) (lf 3342697)) (node (lf 981886983952629915) (lf 103916332548268) (lf 7315742819) (lf 119856968712216)) (node (lf 30239724199943) (lf 5436448843) (lf 112434676543674628493180980) (lf 11677769774))) (node (node (node (lf 106507) (lf 14630715482) (lf 106507) (lf 106507)) (lf 35737416605713) (lf 48934106587159) (lf 3375425)) (node (lf 10671562903) (lf 66524279136281) (lf 1585320401323098192) (lf 3506547)) (node (lf 87971601793174) (lf 1679561) (lf 129207784521898) (lf 117658213859356)) (node (lf 7046832169) (lf 663631) (lf 3187075) (lf 126456051843126))) (node (node (node (lf 2080514055) (lf 1876088) (lf 2080514055) (lf 2080514055)) (lf 11289920815357093109794) (lf 66526426882133) (lf 3244369)) (node (lf 84628054252200188107194376) (lf 33539064487963) (lf 958565) (lf 3441021)) (node (lf 53328528777241) (lf 126458200129735) (lf 647215) (lf 113260301500446)) (node (lf 58827831861259) (lf 12396576851988690042896) (lf 3326229) (lf 12483231802))) (node (node (lf 936845490254913676) (lf 3825639445) (lf 1794139) (lf 3318163)) (node (lf 32437673615371) (lf 35738222026805) (lf 128108608643239) (lf 9664462864)) (node (lf 352291) (lf 15638143177) (lf 1666395641519816754) (lf 14362001443)) (node (lf 7315267629) (lf 120410953392339) (lf 3178789) (lf 14630469699)))) (node (node (node (node (lf 581639) (lf 15369683030) (lf 581639) (lf 581639)) (lf 385067) (lf 7852433429) (lf 3424567)) (node (lf 99516339658901) (lf 828762948696850582) (lf 53332555767837) (lf 3309933)) (node (lf 85837127663781805736280084) (lf 35738222010401) (lf 59930564976683) (lf 128653061865496)) (node (lf 127005338443943) (lf 7315529805) (lf 1693419988130267224) (lf 133052584837166))) (node (node (node (lf 614411) (lf 15435874400) (lf 614411) (lf 614411)) (lf 11879702701) (lf 12617969311018801217558) (lf 3522881)) (node (lf 118208171548823) (lf 66524816023593) (lf 12986944727638820388896) (lf 3252619)) (node (lf 10671571094) (lf 1876173) (lf 68726792233005) (lf 15369207836)) (node (lf 11342766217) (lf 114912858300615) (lf 3285391) (lf 12214829110))) (node (node (node (lf 3154370571) (lf 133056342933606) (lf 3154370571) (lf 3154370571)) (lf 12550840499) (lf 66526426882121) (lf 3342675)) (node (lf 119309428072601) (lf 1414163272303001626) (lf 2007269) (lf 3383707)) (node (lf 35736342700049) (lf 5973352521) (lf 1941681) (lf 10604027934)) (node (lf 129205167038635) (lf 114912858284177) (lf 3490073) (lf 14362001472))) (node (node (lf 1269909) (lf 12685058227) (lf 1558295504352788506) (lf 3490145)) (node (lf 10404224882845128286218) (lf 68723570860085) (lf 127558852821158) (lf 133050571571216)) (node (lf 434217) (lf 1663051) (lf 133605898215603) (lf 15704342563)) (node (lf 11879686315) (lf 14698586323) (lf 3309861) (lf 16241279043)))) (node (node (node (node (lf 22541666230281) (lf 14362280022) (lf 22541666230281) (lf 22541666230281)) (lf 96768768688294) (lf 14832836821) (lf 3277113)) (node (lf 47830836387863) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3244399)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 130307900334283) (lf 86871887822876)) (node (lf 126455515512999) (lf 14832738507) (lf 68727329366109) (lf 12214337590))) (node (node (node (lf 15944059559947) (lf 1015904) (lf 15944059559947) (lf 15944059559947)) (lf 11879686289) (lf 119311441748167) (lf 3227973)) (node (lf 14429905047) (lf 94300641436780481642561560) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 53328528793629) (lf 56630687948871) (lf 130307900154029) (lf 10469965852)) (node (lf 12416524425) (lf 13960339654) (lf 3449251) (lf 117660227125306))) (node (node (node (lf 5301985311) (lf 15704457322) (lf 5301985311) (lf 5301985311)) (lf 133603213631667) (lf 66526963769417) (lf 3490135)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 7047274567) (lf 95667175669776)) (node (lf 88521357631641) (lf 7047028745) (lf 15638077617) (lf 133051511095326)) (node (lf 128654538801323) (lf 941365585509941392) (lf 3391773) (lf 1876032))) (node (node (lf 1466519) (lf 12416622741) (lf 120960977617050) (lf 3228003)) (node (lf 120407194837147) (lf 68723839311925) (lf 1908841) (lf 86871619387416)) (node (lf 1876137) (lf 120410416455883) (lf 133605831098546) (lf 100067235512366)) (node (lf 12685025453) (lf 16309215443) (lf 3244331) (lf 119860592590926)))) (node (node (node (node (lf 110512261243017) (lf 15369715802) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 14832803989) (lf 3506491)) (node (lf 47830836371463) (lf 35737953558569) (lf 121510666338460) (lf 3482023)) (node (lf 8117414157133615890572) (lf 811075) (lf 129758144512202) (lf 102265050841116)) (node (lf 3288670247) (lf 15906480269) (lf 1711436585663037500) (lf 119858981978166))) (node (node (node (lf 112710479126669) (lf 15705350250) (lf 112710479126669) (lf 112710479126669)) (lf 63225878454323) (lf 118761685827734) (lf 3162439)) (node (lf 48932092846103) (lf 101717040857240) (lf 133056612303075) (lf 3219847)) (node (lf 35736342749201) (lf 127008023060679) (lf 876623) (lf 100066161770526)) (node (lf 1400875) (lf 53331750412361) (lf 3211529) (lf 15369453626))) (node (node (node (lf 44533509398537) (lf 1015928) (lf 44533509398537) (lf 44533509398537)) (lf 3825639475) (lf 119311441666201) (lf 3440987)) (node (lf 1269787) (lf 103366643826842) (lf 6913024039) (lf 9664225296)) (node (lf 88521290514576) (lf 13490512009) (lf 64329148555315) (lf 12214255651)) (node (lf 4094009387) (lf 63228026216531) (lf 3408159) (lf 983104))) (node (node (lf 1728691) (lf 9002857885867424759956) (lf 53332555817045) (lf 3178857)) (node (lf 12550660251) (lf 68723570745373) (lf 15638257865) (lf 10201071640)) (node (lf 125356406571176) (lf 119860593524939) (lf 66528306159669) (lf 113261375242286)) (node (lf 8707709976289488486540) (lf 5973385299) (lf 3211569) (lf 126457662455886))))) (node (node (node (node (node (lf 2617319431) (lf 119861129461846) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 5973385237) (lf 3326259)) (node (lf 10537345173) (lf 1396146674501730326) (lf 68725718605901) (lf 3359083)) (node (lf 1286173) (lf 103916332482716) (lf 7315742795) (lf 10201333784)) (node (lf 56628540137479) (lf 6241755211) (lf 134706483601589) (lf 15369355310))) (node (node (node (lf 2885787659) (lf 14630748250) (lf 2885787659) (lf 2885787659)) (lf 35737416572945) (lf 48934106488855) (lf 3408193)) (node (lf 12282175639) (lf 35737953542169) (lf 1585320401323098144) (lf 3539315)) (node (lf 87971601793174) (lf 1745097) (lf 1941613) (lf 119857237147676)) (node (lf 7046897705) (lf 5302214727) (lf 3195139) (lf 128655075131446))) (node (node (node (lf 3154370577) (lf 1015909) (lf 3154370577) (lf 3154370577)) (lf 102816619602099) (lf 53332287348809) (lf 3162451)) (node (lf 88520954929289) (lf 33539064422427) (lf 1876195) (lf 3473789)) (node (lf 35736342732817) (lf 1646665) (lf 1648375744579616814) (lf 117658348077086)) (node (lf 90068884478223274941366282) (lf 14027448525) (lf 3211543) (lf 12483264570))) (node (node (lf 936845490254913672) (lf 7852204085) (lf 1558296054712647754) (lf 3375457)) (node (lf 50029859659787) (lf 35738222026797) (lf 128108608413863) (lf 15369109520)) (node (lf 417827) (lf 14564270217) (lf 1666395641519685682) (lf 14630469667)) (node (lf 7315365933) (lf 133605092925651) (lf 3195173) (lf 786499)))) (node (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 385063) (lf 14564368595) (lf 3506487)) (node (lf 117108525703317) (lf 101167352135846) (lf 68725987057741) (lf 3342701)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 7181459531) (lf 133051108442136)) (node (lf 127005875314855) (lf 5436448781) (lf 1693419988130267192) (lf 11677925422))) (node (node (node (lf 2885902347) (lf 15704342624) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 1540279456911474710) (lf 3547567)) (node (lf 118209782161559) (lf 66524816023577) (lf 1859683) (lf 3375481)) (node (lf 1318945) (lf 125358554317000) (lf 13429720636300764741676) (lf 126454307012636)) (node (lf 15637749927) (lf 114363102478534) (lf 3293443) (lf 12482773050))) (node (node (node (lf 5301854219) (lf 15436021862) (lf 5301854219) (lf 5301854219)) (lf 133603213615283) (lf 66526426882073) (lf 3359063)) (node (lf 119309428007049) (lf 1414163272302936090) (lf 1892455) (lf 83572547584016)) (node (lf 53328528744465) (lf 7047094345) (lf 15906513073) (lf 15369224222)) (node (lf 129205167055019) (lf 14027448465) (lf 3522841) (lf 14630469696))) (node (node (lf 1466517) (lf 12148170901) (lf 121510733439179) (lf 3514795)) (node (lf 10404369013426366930954) (lf 33539064438813) (lf 1044962122311188646) (lf 9664659472)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 134156727894226) (lf 16241279011)) (node (lf 12684992683) (lf 16309199059) (lf 3326245) (lf 983107)))) (node (node (node (node (lf 9740205152083120300038) (lf 14362312790) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11812593834) (lf 16443449557) (lf 3359035)) (node (lf 30238247673863) (lf 1515577) (lf 121510733455517) (lf 3285391)) (node (lf 8117288054694580748428) (lf 581699) (lf 130307900334251) (lf 10469269532)) (node (lf 126456052383911) (lf 15906480331) (lf 68727329235005) (lf 12214362166))) (node (node (node (lf 24740957921293) (lf 15435874405) (lf 24740957921293) (lf 24740957921293)) (lf 11879653521) (lf 118211661586583) (lf 3260741)) (node (lf 118209782210711) (lf 101717107974297) (lf 133606435250403) (lf 3506553)) (node (lf 18144022437905) (lf 98531217785703672605851654) (lf 15906480301) (lf 10469998620)) (node (lf 15637881001) (lf 13893189830) (lf 3514795) (lf 119859250413626))) (node (node (node (lf 9961593105863934033926) (lf 15704490090) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 16308953267) (lf 66526963769369) (lf 3539287)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 7047274535) (lf 100065222246416)) (node (lf 88521357631633) (lf 14027399367) (lf 1712305) (lf 10604183582)) (node (lf 128655344107691) (lf 1728595) (lf 3490077) (lf 15435874368))) (node (node (lf 1728663) (lf 16443187381) (lf 120960977551514) (lf 3309923)) (node (lf 12550643867) (lf 68723839311917) (lf 66527500755017) (lf 95667712540696)) (node (lf 1482925) (lf 129206509478091) (lf 2007157) (lf 102266258800686)) (node (lf 15906250925) (lf 16309248211) (lf 3309867) (lf 13825212494)))) (node (node (node (node (lf 109961364504713) (lf 126458467762266) (lf 109961364504713) (lf 109961364504713)) (lf 35737416622125) (lf 16443416725) (lf 3522875)) (node (lf 47832447049751) (lf 35737953558553) (lf 121510666272924) (lf 3359091)) (node (lf 1302559) (lf 630857) (lf 129758144512170) (lf 10469507100)) (node (lf 3825541159) (lf 1695823) (lf 1711436585662906428) (lf 12214599734))) (node (node (node (lf 112161729937549) (lf 16241279077) (lf 112161729937549) (lf 112161729937549)) (lf 63225878470707) (lf 118211594469526) (lf 3342663)) (node (lf 48932092846101) (lf 101717040758936) (lf 827491) (lf 3375485)) (node (lf 53328528793617) (lf 127008023109831) (lf 876591) (lf 102265185058846)) (node (lf 32438747504683) (lf 53331750412305) (lf 3244303) (lf 126456320278586))) (node (node (lf 114909770817673) (lf 4094074931) (lf 119311374647496) (lf 3490139)) (node (lf 32437673631771) (lf 103366643761306) (lf 6912794663) (lf 113259361976336)) (node (lf 88521290481808) (lf 14564335817) (lf 64329148424243) (lf 12482723875)) (node (lf 3020251149) (lf 12470404365078758056002) (lf 3440927) (lf 1015872))) (node (node (lf 945853788618670228) (lf 1499191) (lf 53332555817037) (lf 3211625)) (node (lf 14698143899) (lf 95509714830349899516968988) (lf 15638257833) (lf 10201096216)) (node (lf 1368103) (lf 128656686547147) (lf 68727597867093) (lf 117659421818926)) (node (lf 1433647) (lf 6241820755) (lf 3162419) (lf 128656685744206))))) (node (node (node (node (node (lf 188423) (lf 14362083414) (lf 188423) (lf 188423)) (lf 401455) (lf 7852499029) (lf 3359031)) (node (lf 12147957909) (lf 1396146124410372118) (lf 68725718605853) (lf 3178861)) (node (lf 33537319477275) (lf 103915929829532) (lf 7315742763) (lf 15369175064)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 134705476960436) (lf 126455514972206))) (node (node (node (lf 221195) (lf 827488) (lf 221195) (lf 221195)) (lf 11215841098488869093392) (lf 47834326425623) (lf 3440961)) (node (lf 14429659287) (lf 66524816023605) (lf 1585320401323032608) (lf 3309941)) (node (lf 10738720922) (lf 1876169) (lf 68726792478797) (lf 10469769244)) (node (lf 11879653543) (lf 647243) (lf 3227907) (lf 133053121708086))) (node (node (node (lf 5301854225) (lf 1876092) (lf 5301854225) (lf 5301854225)) (lf 12282405043) (lf 66526963769431) (lf 3277139)) (node (lf 119307817394327) (lf 32439015923739) (lf 1908965) (lf 3506557)) (node (lf 53328528777233) (lf 5436416071) (lf 1941737) (lf 119857371365406)) (node (lf 102816082665643) (lf 114912858316945) (lf 3375385) (lf 548928))) (node (node (lf 7674638256168252833928) (lf 7852171285) (lf 1558296054712647706) (lf 3408225)) (node (lf 50031738740763) (lf 35738222026781) (lf 127008828350631) (lf 126453501706256)) (node (lf 811043) (lf 15638012041) (lf 1666395090623021106) (lf 786467)) (node (lf 7315234829) (lf 14430150867) (lf 3227941) (lf 15435874371)))) (node (node (node (node (lf 4764917767) (lf 128657222615126) (lf 4764917767) (lf 4764917767)) (lf 97318524510375) (lf 14832804051) (lf 3522871)) (node (lf 1237015) (lf 101167352135830) (lf 53332555702301) (lf 3162479)) (node (lf 121506840682651) (lf 1441187618913452064) (lf 7181459499) (lf 10201530392)) (node (lf 127005875364007) (lf 7315628109) (lf 1693419988130136120) (lf 11677958190))) (node (node (node (lf 5033385995) (lf 16241279072) (lf 5033385995) (lf 5033385995)) (lf 11879702697) (lf 1540279456911376406) (lf 3178821)) (node (lf 12282224791) (lf 94298575369917379513745432) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 18144022470681) (lf 1630279) (lf 15906726093) (lf 128653330300956)) (node (lf 12416589993) (lf 114363102478534) (lf 3326211) (lf 12482797626))) (node (node (node (lf 3154370567) (lf 15436054630) (lf 3154370567) (lf 3154370567)) (lf 16308936883) (lf 66526963769429) (lf 3408215)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 7047274595) (lf 85771570872336)) (node (lf 53330676293657) (lf 5436416009) (lf 1908945) (lf 126454441230366)) (node (lf 102266259734699) (lf 14027432081) (lf 3244315) (lf 786496))) (node (node (lf 1728661) (lf 16443154611) (lf 120410684874907) (lf 3539297)) (node (lf 10671595675) (lf 68723570860077) (lf 127558852591782) (lf 9664692240)) (node (lf 1417385) (lf 58829979607051) (lf 134156727894194) (lf 983075)) (node (lf 11611234445) (lf 133605361377491) (lf 3162407) (lf 1015875)))) (node (node (node (node (lf 92919001391241) (lf 14630518874) (lf 92919001391241) (lf 92919001391241)) (lf 11812593830) (lf 14564368533) (lf 3391803)) (node (lf 47832447000599) (lf 35737953558581) (lf 121510733389981) (lf 3309935)) (node (lf 8117414157133615939732) (lf 614467) (lf 130307900137643) (lf 95667980976156)) (node (lf 126456052433063) (lf 14832771277) (lf 68726792364093) (lf 113261912113206))) (node (node (node (lf 42333143965709) (lf 15436914790) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 118761685926086) (lf 3293509)) (node (lf 1253401) (lf 101717107875993) (lf 128658297356515) (lf 3539321)) (node (lf 35736342749209) (lf 118211393167559) (lf 1067481769849749676) (lf 10603487262)) (node (lf 15637749897) (lf 1712209) (lf 3547567) (lf 12483035194))) (node (node (node (lf 1187857) (lf 16241328242) (lf 1187857) (lf 1187857)) (lf 16308986035) (lf 66526426767385) (lf 3359067)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 57731273252903) (lf 102264245534736)) (node (lf 88521357598865) (lf 14564270279) (lf 129757943038128) (lf 10604216350)) (node (lf 1417261) (lf 63227757764691) (lf 3522845) (lf 15704342592))) (node (node (lf 1466523) (lf 12685058197) (lf 120410617757850) (lf 3342691)) (node (lf 14698127515) (lf 68723839311901) (lf 66527500754985) (lf 100065759117336)) (node (lf 1876141) (lf 129207314784459) (lf 68727597867123) (lf 11677466670)) (node (lf 12684992653) (lf 1089990970954121427) (lf 3326251) (lf 13825253454)))) (node (node (node (node (lf 109962438246537) (lf 128657491050586) (lf 109962438246537) (lf 109962438246537)) (lf 35737416622121) (lf 9003002018649834406036) (lf 3309885)) (node (lf 47832446984199) (lf 66524816023607) (lf 121510263619740) (lf 3391859)) (node (lf 2080595991) (lf 696397) (lf 1062978719843958954) (lf 10469531676)) (node (lf 7046766631) (lf 5436465227) (lf 1711436585126035516) (lf 12214640694))) (node (node (node (lf 112161730035853) (lf 16242221170) (lf 112161730035853) (lf 112161730035853)) (lf 11289668611578937106466) (lf 1777753) (lf 3162443)) (node (lf 84628054252200188107210772) (lf 101716906541208) (lf 860261) (lf 3391869)) (node (lf 53330676293663) (lf 117661570236615) (lf 843855) (lf 10603724830)) (node (lf 58827831877675) (lf 53331750395921) (lf 3178773) (lf 128655343566906))) (node (node (lf 936836693155217544) (lf 7852171315) (lf 119311374549144) (lf 3539291)) (node (lf 50029859676187) (lf 102816283967642) (lf 13208337187768711561254) (lf 117657408552976)) (node (lf 88521156264080) (lf 15638077641) (lf 63228563054643) (lf 524323)) (node (lf 7315234859) (lf 12470512451469814947906) (lf 3490079) (lf 13825065027))) (node (node (lf 1220629) (lf 31339772796951) (lf 68725987057755) (lf 3228009)) (node (lf 120409073901723) (lf 103916399665309) (lf 1049465172316979368) (lf 113259898847256)) (node (lf 30239724216359) (lf 128657491853515) (lf 68727597867061) (lf 119858445107246)) (node (lf 26941189349415) (lf 7852433491) (lf 3195187) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb242ec3ef086d 0xedc1d8485f86ba 0xed41aa83b090c3 0x219602286e690c7) (w 0x176233cc6cb0cf1 0x219e31185d98d96 0x115438448698242 0x21b6365862290d7)) (q (w 0xec2437c0e70241 0x16dc3154871878e 0x20aa439c3130c57 0x1ac2435c84d10d6) (w 0x21de31388758d66 0x13a243cc0e70f6d 0x116c196487b896a 0x21fe359866890fb))) (q (q (w 0x220e25488818d62 0x4fc25448858b1e 0x22262ec8664910f 0x1992445c6cb0d59) (w 0x1b2c30a488d8d96 0xb34447c6650c2b 0x18dc33185ea9123 0x2256190889382da)) (q (w 0x225e2c788770625 0x11c2445c88b0c0d 0xcbc1da489986f2 0x227614a828e9137) (w 0x217a44fc3ef08e1 0x228e1d988a18722 0xcb2452c3910765 0xa3a1e3c3c70796)))) (q (q (q (w 0xa4a453c0a504aa 0x22a612a857309ce 0x1782455c6650951 0x6ec28e45e18b6e) (w 0x22be0e68218915b 0xeca458c253051d 0x94c16c48b3876e 0x22de04e886e916b)) (q (w 0x10a445cc32f0765 0x4a403881269177 0x1ce40e6873c917b 0x2306047828e917f) (w 0xed2461c0fd08e5 0x6d414648a39146 0x1b8a462c18d09de 0x17f2463c13f0276))) (q (q (w 0x9042f185fd8d72 0x2d409548c982da 0x233614f82809197 0x233e1ac84e509fd) (w 0x161a468c2e90619 0xf1419648d384ea 0x85246ac3550682 0x23660e488d78456)) (q (w 0xb2446dc6150c45 0x237609f82e9061e 0xc8433086ab0c65 0x63c27544938926) (w 0x1afc36086668cc3 0x2386055812891bf 0x19aa471c5b90d79 0x239e31488e58cda))))) (q (q (q (q (w 0x16cc30548e9894e 0x23ae44484a68c17 0x23b635f86c10c49 0x1b2c32b48ef8622) (w 0x186a479c66511e3 0x1b0430b48f58b6a 0x197247bc5db0c2f 0x3dc3da48f591ea)) (q (w 0x23c435e48f981ea 0x23f6474831091f7 0x5b42e086950bd1 0xcf41d640818102) (w 0x21f622c887c91ff 0xa12480c6cb0c0d 0x21dc2c749039116 0x241e4808622920b))) (q (q (w 0x8dc1654909850a 0x24362da860c9217 0x1942487c5df050a 0x244e2ee89118d66) (w 0x1b2c3264915885e 0x177248cc6ad122f 0xa7c409491b8c16 0xa4a48ec7cb0f32)) (q (w 0x111c3d4491f831e 0x1992490c79d0f32 0x1b0435f4923922e 0x177e2da85de924b) (w 0x1e743e7829f1061 0x184435d85e4924f 0x19ac253492982da 0x16ac30045b58b6a)))) (q (q (q (w 0x5ea2d5c5e90486 0x18bc190492b9016 0x24be423817a925b 0x17b2498c54109f1) (w 0x224a2d8c16d0b62 0x8622f6c32104c6 0xa260e382d90512 0x492449c64d085d)) (q (w 0x24d607d89338146 0x24de26284cb0add 0x10e249cc8e70621 0x734290493b87e2) (w 0x24fe25a851c927b 0x85a4a0c0fd0249 0x1b0432c4943831e 0x15ca4a3c64f128b))) (q (q (w 0xcf41d94949896a 0x253619b83b29297 0x253e0c584fd09dd 0x8624a8c18f09dd) (w 0x14fc3a14953831e 0x14ec3a849558e9e 0xb9c39a49578e86 0xb9c3e0495985d2)) (q (w 0xbdc3c7495b8e62 0xbdc42a495d8e2e 0x150c3e4495f8e5e 0xac24b1c77712c3) (w 0x20324b2c8411252 0x205a4b3c7f10a7e 0x15b24b4c72701be 0x147a4b5c4c50996)))))) (q (q (q (q (q (w 0x147e1ba81c90a66 0x14ce1e285350aad 0x14d622c83e70871 0x25b60528251051d) (w 0x25be3be84470f19 0x1e044b8c53d1059 0x20cc243881692e7 0x13ec1b449758e4e)) (q (w 0x7e429049778792 0x1b2c342497983da 0xaf40b882ba8d0b 0xaf611083128577) (w 0x1a824bdc21b042d 0x25f630c86a18d66 0x188c4bfc6cb0d39 0x260e0a981249303))) (q (q (w 0x23b418749858156 0x262617b89878b3a 0x262e34f86c10c11 0x238c34e498d8502) (w 0x12ae44084aa8d3b 0x1ab2471c0ef0249 0x16cc361498f8c2a 0x14da2d9c6b10b3a)) (q (w 0x9c416d49918992 0x2494357499384d2 0x265e1b5889a932b 0x266618788db0595) (w 0x178c4cdc6b90b41 0x16324cec16d0002 0x15e42c7499f89e6 0x268e22a858e9343)))) (q (q (q (w 0x1a7a4d2c5770ea9 0x222c2c7469f8d82 0x158c4c58286934f 0x26ae1b2801e9353) (w 0x26b6429829f0fad 0x24d2c9a50ead 0xd0a2d0c5a30b42 0x15dc2b245a386aa)) (q (w 0xa144458590935f 0xed42d183b09363 0x26ce0f581d48b47 0x1c3a24fc40f093d) (w 0xb324dac29d053e 0x7043c649b791b6 0xa7c3bb41c18f86 0xf2419649b98ee6))) (q (q (w 0x16de2db861c9377 0x268a30ec3790a35 0x2c409549a38546 0x115425589a2937b) (w 0x26fe047812a8957 0x12e24e0c0af0255 0x185435e44b9898a 0x271614f83129387)) (q (w 0x8624e3c8810b21 0x8524e4c17d0376 0x1d409549cb839a 0x273e14f873e939b) (w 0x11da4e8c23d0acd 0x1b8a4e9c10107e2 0x11ca4eac749008a 0x7cc10a49d78202))))) (q (q (q (q (w 0x8524edc1ed13b3 0x8f416541a7834e 0x277e1e483b293bb 0x18bc322c6b90c89) (w 0x278e2ba858e93c3 0x200a31fc6b90c7d 0x3f441149e58aee 0x27a61bc847693cf)) (q (w 0x6e2276c4f309d9 0xa124f5c35b06b2 0xa8c3ed49ed82fa 0x27c619c84e893df) (w 0xafa4f9c3390765 0xfbc23b49f584ea 0x27e619e83b493ef 0x16324fdc3370659))) (q (q (w 0x104c19649039206 0x27fe19b83ac93fb 0x1f22500c0fd0255 0xa443c94a038092) (w 0x1e4a502c2950546 0x5bc15f4a07847a 0x282e360864e9413 0x64a506c44d0b1d)) (q (w 0xa4c0c9c28f0352 0x16e435e859e941f 0x44cd862e8b73 0x8e44ce462f8642) (w 0x284613c85869337 0xb7a509c2530525 0x3843914a1584a6 0x131425b4a17900a)))) (q (q (q (w 0x24e649c84a4896f 0x126e24d83290939 0x15b250cc3ef0871 0xfa42398a1b8832) (w 0x287e1bc83ac943b 0x288621e83570871 0x12922d5c5ab02d9 0xe4c2394a239112)) (q (w 0x24c0904a2588ee 0x28a61298572944f 0xa3a515c4e70971 0x1b042ed4a2d848e) (w 0xd7c1aa84ee945f 0x28c647b82cc86bf 0xc3a519c2f7061d 0xe6429b4905920a))) (q (q (w 0x28d607f82da8a6f 0x16e623285b90cad 0x3fc23b851905bd 0x28e61ad8020946f) (w 0x28ee21789230951 0x21bc32cca2f0cb1 0x163a517c0e708d2 0xb62185c4a50616)) (q (w 0x12a251ec26f04f2 0x3740904a3f9112 0x290e0aa88bc9483 0x289c04984491229) (w 0xcb41f1837a948b 0x292619e843c948f 0x862525c47f08d1 0x7ac2ab41a7834e))))))) (q (q (q (q (q (q (w 0xec2526c5310a3a 0x23cc2524a4f86d6 0x1a8a529c46714a3 0x295632e85610cda) (w 0x190252bc1b3003d 0x41b885af0c42 0x296e129877494b3 0x28c52ec1570251)) (q (w 0x2986129856e94bf 0x49a531c0f1024d 0x2ac52e4a6581e6 0x1614298817a94cf) (w 0x29ae11b857094d3 0x194a091c1570245 0x15d4535490d921a 0x1dd417082dc94d7))) (q (q (w 0x29be48d828294db 0x21fe328887f0949 0x19b430684dd050d 0x482538c09d0cd6) (w 0x24540904a3f947e 0x13f42754915813a 0x12a253ac18d14e7 0x199c2524a778776)) (q (w 0x29c4365889294f3 0x224e04e84a50cca 0x1bd231cc6390641 0xa5405c812d01a6) (w 0x193c2c784a5085e 0x1afc36086af0cce 0x10743c7847f0b32 0x1e3a05cc575082a)))) (q (q (q (w 0x282c2174a7188fe 0x2e42cc808f0d7e 0x282e2ba878f08fe 0x1bd2534c16f14d1) (w 0x22343034a7b815a 0x167a303c283094a 0x15241d8488d91da 0x29fe1db84a694fb)) (q (w 0x1e1a540c8df0b31 0x53c51d4a838a7e 0x4b40924a85812e 0x194e3368652950f) (w 0x29f4544c53f0ef5 0x1cc21c4a7d8f0e 0x135c21382869517 0x162c23287730172))) (q (q (w 0x182432b825500e6 0x1af436086cb0d5e 0x149423f85990d7e 0x15cc11b857506d6) (w 0x144c2b6878f0f1a 0x2e63bf87870f02 0x1e02213c6bd0b31 0x2e63be80b912de)) (q (w 0x2a2c05c807708e5 0x15b42b984150832 0x28ca05cca7d0a26 0x49a26bc66f0c56) (w 0x18b43074a7d825a 0x19b4363859e8c1f 0xbc41654a8d8cd6 0x164426a88cc951f))))) (q (q (q (q (w 0x2a4e269842e9523 0x1dca54ac87f085d 0x13ac0be818d050e 0x1824298817b09fa) (w 0x11fc2cc86bf0d82 0x1e0404785250f0a 0x10542c285750872 0x15b43c78573046e)) (q (w 0x282a35fc0b9096a 0x13a4197878112de 0x1df4534817b09fa 0x1e14292877f0d7e) (w 0x12d42b6878d0b0a 0x1dc50e46bf8172 0x12d42b986bf1417 0xd0421b40b98172))) (q (q (w 0x2e4297832c8d7f 0x9bc2c340b98f0a 0x12d4534c56d0ae6 0x41c08b8716952f) (w 0x41e09682e101b6 0x48254cc3b30ef5 0x198c3534a9b813a 0x2a7619085830c6e)) (q (w 0x2a7e33489110859 0x1bd2550c075051d 0x4fc0a7873911c2 0x6342754aa3825a) (w 0x18ce3198320954b 0x13cc553c33f09d1 0x2aae13c82da9553 0x1e1429783ed0659)))) (q (q (q (w 0xedc52740b98172 0x196c2518465155b 0x194436586b30cca 0xdd41d8464d8c9a) (w 0x2abe2ba859c8d97 0xc82558c0e708d1 0x22042c546378c6e 0x2ad61e283b09567)) (q (w 0x29c37a4ab786ea 0x10fc22a84391573 0x1e1455b832c9577 0x2afe5448786957b) (w 0x2af63c38abd1511 0x19724f0c9e10641 0x21b432b465d8cda 0x21b604e82828caf))) (q (q (w 0x26e414184250b21 0x4fc44944258ee6 0x2a1428c88609127 0x54c08886f505ba) (w 0x224c39c80f114c6 0x1df43c382530ee6 0xb2a542c77b046e 0x4fc07384a5111e)) (q (w 0xb2444784a29583 0x14841d881bb076e 0x2b1605181289587 0x2a5604b814f1529) (w 0x1bd4563c1531589 0x2a563b98a951593 0x2bc094810f0255 0x2b0439c8a951597)))))) (q (q (q (q (q (w 0x1274542877505d2 0x11fc11b877d08c6 0xba45604a858f02 0x224c3b982530eea) (w 0x1292449c47f046e 0x1b420f44d789ae 0x1ddc55e8329150a 0x15b4541878112de)) (q (w 0x53c3034a858ae2 0x1dcc4dc8ac9012e 0x1df424e8acb0eee 0x1dd224ec781046e) (w 0x1094085825301c2 0x18b435a860d0bae 0x134c335866f0cda 0x1c5c4ae8149094a))) (q (q (w 0x10963bb847f046e 0x53c25284d3138d 0x109404686f5055a 0x2a1424e841f00fe) (w 0x25bc3bb88930e72 0x2af4194878108fe 0x1df423187870f1a 0x146a20fc78f0ae2)) (q (w 0x2a4094442586f6 0x292c083859c893b 0x19a432d86c3094a 0x9544dc410788fe) (w 0x41c35986b10b1e 0x15a428d836b0c0f 0x2ab425145698aea 0x11fc083c669020e)))) (q (q (q (w 0xa3c0478a92950b 0x162c2c782951372 0x2a1435986510d62 0x1e044b78a890ad2) (w 0x15d420e84190f1e 0x1e3455e80b9083e 0x2a4220fc77d0f0e 0x15a63bb87731372)) (q (w 0xb2c328c0db0255 0x94c054877505d2 0x1ad4306861b0ad2 0x544252866b0cda) (w 0x224c39c8a5f0da6 0x1e0422f847f0eee 0x10fc3be87870f1a 0x10542b8878f046e))) (q (q (w 0x15c220fcabd083e 0xba452d445f9516 0x1ad4306830f0ad2 0x1294335866d0c52) (w 0x1bd43bb82ad029e 0x8dc22f843f10fa 0x2af419487850ae2 0x1e0423f87870f1a)) (q (w 0xab453d4569883e 0x41a335c7771372 0x19ac2c786b10d66 0x106435f84391576) (w 0x15a42ba8415083a 0x1e3455e878108fe 0xc3a083c78f083e 0x15a62c8841f90ee))))) (q (q (q (q (w 0x257416a8ac30ee9 0x11e424a852108ee 0x14fc3bd889906f2 0x8dc3c0896f0eee) (w 0x1e1c55e80b90ae2 0x2a22358c1070efe 0x2af435884191132 0x1ac6083877f0f0e)) (q (w 0x117a449c8990d7d 0x1ac455f88990826 0x117e55e81070efe 0x117c20a84191125) (w 0x2af4083877f0d62 0xb440f681ce820f 0x25bc279858a88bf 0x15ca358c78d154e))) (q (q (w 0x224e194837b1416 0x15d42b9896f0c0d 0x10da303c78d0ada 0x1dfc3038a0b867a) (w 0x10643c7889306f2 0xdac2b68415083a 0x41c05c84b50a36 0x270c2ce46078f02)) (q (w 0x1e143038a689127 0x2412083c107096a 0xa741894607855a 0x2a160d5802094f7) (w 0x234a467c4c7119d 0x132c2c348d38996 0x13fe26384fe8b0f 0x712508c4191421)))) (q (q (q (w 0x12fc27c41c582c6 0x160e261858289f3 0x16021b8c31706e1 0x59412145818986) (w 0x9060b282408487 0x14b211fc165047d 0xc641f0452d8982 0xf7618c83dc87c3)) (q (w 0x61a1efc31907bd 0xc5419a418782c2 0x12c60b384b0866b 0x12ca257c167095d) (w 0x12fc49844b382ce 0x14d605385349263 0x23224bbc33912ed 0x1dbc4b248c982ca))) (q (q (w 0x28161568a0492cb 0x252cc31714b1 0x16bc00045ad8b5a 0x16962d280008b5f) (w 0x22d3c5a70001 0x178c0b640018b52 0x178e2f2816c8b53 0x5b22f2c5e702d9)) (q (w 0x17ac0b645e78bd2 0x7a62fc81e882db 0xc822f4c6310641 0x1a4c2a243218c6a) (w 0x17e634885448bd7 0x1512318c6970a89 0x1a3c2a246358d32 0x174e36085d28a8b)))))))) (q (q (q (q (q (q (q (w 0x7a22e4c6b30b91 0x19b42e541e98d36 0x175633685d48b97 0x175a2e6c62d0b99) (w 0x1ae433845d78c5a 0x18ee35c863a8c5b 0x15122f7c6b90bdd 0x1aec2ff45458d72)) (q (w 0x169635d85a48bff 0x17a22f1c6bb0bc5 0x1aac33945e98d76 0x19c6355867e8cdb) (w 0x17922d3c6ab0b4d 0x1aac31945e58d56 0x634a80008c67 0xc822f3c6950bcd))) (q (q (w 0x198c32443218d2a 0x16b633185ac8c93 0x170a31bc6630c6d 0x18842fb45c38c42) (w 0x181631086048bef 0x12c22d7c6210b5d 0xc6c25744b18636 0x12ce18d84b2895f)) (q (w 0x12ba258c4bd0961 0x12f425944af897a 0x12ee26284ba8967 0x2842310c1ad119d) (w 0x4e452246638996 0x112c22186368ce7 0x1a3e19783ac8cff 0x166a348c0e1151d)))) (q (q (q (w 0xb9c18746939386 0x13d427b88948d2b 0x1a6603a8a0e8d2f 0xb7c16d81ed03a5) (w 0x180a355c0790d37 0x246421646038b5a 0xdcc1d846b38b1e 0x1aee29c87868d73)) (q (w 0x2a6a360c8750b21 0x103c50d489581be 0x15bc2088572919f 0x286e17a85b09423) (w 0x2aa2522c3d51491 0x16bc33b4a89895a 0x2a464a5877a951f 0x8dc549c3d50ae1))) (q (q (w 0x13cc0be84ee952b 0xa3a55ec32f1553 0x227255fc255015e 0x3e43ba4ac1846e) (w 0x15d42b64ac385d2 0x2b2e47d84669593 0x24c23389470859 0x1aca566c3db089a)) (q (w 0x2b2c2ce46b3812e 0x1662565c2f101c2 0x249423285610a12 0x1abc478897f0a13) (w 0x1672567c5770d5a 0x121c17b88ef91de 0x25c2164ad18aee 0x230611b88c095a7))))) (q (q (q (q (w 0x163a359c2a30d65 0x18dc34045b38b66 0x1584544858a95ab 0x14b431b868a9513) (w 0x13e256cc1e515af 0x2b762f18adb8cfa 0x1582547ca8f095d 0x2b862148adf89b2)) (q (w 0x10e2571c37908e9 0x226c2144ae580e2 0x11be23783b09137 0x2b2a573c38714b1) (w 0x24942cd4acb890e 0x2bae06d847495d3 0x10e2576c0db1535 0x121c2334aef87aa))) (q (q (w 0x1ec34c4af181be 0x2bce350865a8d33 0x24e252aca5508c9 0x27841ef4af58292) (w 0x10a41d084a287bf 0x196c4a289110cce 0x128c491842895ef 0x2bdc232839f074a)) (q (w 0x2be60d284f895ef 0x10e257dc3db15ed 0x53c1874afd8156 0x10ec03a843695ff) (w 0x16740f2852c9603 0x1a242964b038b32 0xcec27d84e8960b 0x15dc185859c960f)))) (q (q (q (w 0x292a185c7770f1e 0xf5455d4b09874e 0x2c2e16d82370aca 0x1dd458580db1611) (w 0x24942ce82e105d2 0x199433388f112fe 0x2a8c2bb83a3094e 0x1e344b787770f1e)) (q (w 0x13e418e8b029613 0x9842d886830d1a 0x162c2c781e5034a 0x249443a85990b3a) (w 0x2c2e25186670cd2 0x19dc11b84af0ac5 0x26e433585b1051e 0x79417981a5052a))) (q (q (w 0x16642ce858b0b1e 0x19a44bf892510ea 0x2a8c25286650cce 0x1df43bb878f0aee) (w 0x14fc29d8b0915f6 0x29c43c687590f06 0x2c2625a8b0695f7 0x41a586c2b5051d)) (q (w 0x1e24587c78b07e6 0x2c245414b118a76 0x14ec3c48b111627 0x2c4657d896f0f16) (w 0x1dda58ac53b0f11 0x2bec5874aa39546 0x2c5457d878b1626 0xc9454b8a82961f)))))) (q (q (q (q (q (w 0x2bec3c587850172 0x2c3c3be8af707aa 0x1e1a589cb151622 0xc8c212853f096a) (w 0x1e2c231839d020e 0x2c4c58a8af707aa 0x2c4457d8b0f0efa 0x2bee55184a495ef)) (q (w 0x2bda587c4b50a35 0xcec2774a7194e2 0x18e402685ae95ef 0x2c4e1f084289623) (w 0x2c5e05c84fb10f5 0x4b458cca650e71 0x1e3a58dc4a9110e 0xfd45344b1d8912))) (q (q (w 0x1e1405c8b1f864a 0x2e629d8789096a 0xe841dd89e11625 0xcb41f481069643) (w 0xddc58f8b238f0a 0x1e1425a80b9161e 0x11ca05cc53b0f12 0x2be42c74b1f81e6)) (q (w 0x3dc2394af98b16 0x10a4593c3d5164b 0x17a433e8af89653 0x1e0c59483310cfb) (w 0x239458d4b2b8ef2 0x1ddc1d18b2b0d6a 0x12344b7877d08f2 0x1c5c3c6878b0aee)))) (q (q (q (w 0x1dfc05c878f0922 0x2c6e538853f0f0e 0x221c1ea8b1f0e71 0x19f41a283bb1512) (w 0x1a7c33486ad0eee 0x2c6c3278911122e 0x124424685770e2e 0x1e0c05c878b0f1e)) (q (w 0x11e43c6839d0ef2 0x1dfc29f878712de 0x1dca05ccb1d14e2 0x159411b827f051e) (w 0x1582544c295011e 0x1ab44bf8b1b87ba 0x24b432285770cfa 0xfbc5848106963b))) (q (q (w 0x2c7433a84ae963f 0x21f45724b1d8c6e 0x1e14238847306ee 0x14bc1bb851a95cb) (w 0x239455184a89657 0xf3c2ab4b2d8d6a 0x73c02381eb0da6 0x11d407980f90e72)) (q (w 0xcb429783770a42 0x162c2798b2507c6 0x2c741a283bb165a 0x124424685770e2e) (w 0x11e43bc87830f0a 0x1e2458f878b0842 0x1dfc29f87870a76 0x29c43c6878f0912))))) (q (q (q (q (w 0x33402f4b1d8172 0x1e241f88ae480bf 0x1bd423c877f0a76 0x2c7453880b908aa) (w 0x249458140b98f1a 0x18cc33e86890d5e 0x19c434440cd8aee 0x1ab4338cb0315f2)) (q (w 0x10a43278917124a 0xeec1dc80cd07ae 0x15dc29d853f0742 0x2b9618e8af8819b) (w 0x3345854b1d9606 0x1e3c29d853f0aee 0x1e343ac87790f06 0x10b2066c0b90efa))) (q (q (w 0x24645904b0b9512 0xee41dd853f0cfa 0x6942d88682965b 0x163c57c81e504c2) (w 0x1ab42cc859d0b16 0x10a43278917124a 0x2cb41fc8a9707aa 0x2cb61dd83a10a7e)) (q (w 0x52409f8b190e2d 0x19a4252812d0eee 0x2cb42be8b211222 0x1de43c187850772) (w 0x1e3c3be878d0eb2 0x1e2c05c853b0f12 0x1dfc29f8787019a 0xd1456e4b1994e2)))) (q (q (q (w 0x1ac40f28261034a 0x16642ce858b0b1e 0x1e1c3c687590f06 0x2c3c1bb8b228d63) (w 0x2c5e43d8b1709f6 0x10a435883d51591 0x19a448b892510ea 0x1e3c25186650cce)) (q (w 0x12d43be839d1632 0x14ec3c48b17065e 0x3343c5853f0f0e 0x336538877f0172) (w 0x19a449288750ce1 0xee457d85770cce 0xc7c58d46718776 0x18b434484af1606))) (q (q (w 0x5b42d485e50c92 0x163c0f281a504c2 0x21d42ce85990b16 0x199c334897f124a) (w 0x15dc33884a30cca 0x1e2c21087590f06 0x1e1c29d8789163e 0x1e343c7877f0a7e)) (q (w 0x33653880cd0172 0x167418fc8df0949 0xc3c47384a48c93 0x2c0c34e8b1a8ce3) (w 0x19d43458645095e 0x1b4a344c637125a 0x129c39c83d1027a 0x6c47280ab06d2))))))) (q (q (q (q (q (q (w 0x158405681910d46 0x13ec256843b09de 0xee41968b070676 0xf541f186890702) (w 0x1e0c3c285011576 0x111c229843f0ef2 0x115437a877f089e 0x1e2c58a84cd0aee)) (q (w 0xda64f08b1a8037 0x2aea00dc01b1505 0x25bc05c801b07de 0x1e340668a710efe) (w 0x5c0dc401b8f1e 0x3362f881868173 0x6e6278835909d5 0x2bd2344ca9f0949))) (q (q (w 0x9e42c346b185ce 0x2c3c1c9842493c3 0x23ac0904a71896a 0x1dcc151828291d7) (w 0x2aee042807c9507 0xa3a564c07908e9 0x6c3c04afb80ee 0x15c406d890a8037)) (q (w 0x1ec3554b0388e6 0x2c56170859c8d57 0xc3a58bc2530519 0x12541964b19852a) (w 0x17cc0e24b1f892e 0x55409345f38bca 0xbc454684a69643 0x6442754b2d8922)))) (q (q (q (w 0xc44561895c965f 0x228620688a09587 0x217a598c52f0a35 0x11c242fc413072e) (w 0xba41874ac99592 0x2cd617483109667 0x2cde16c807705b9 0x2ce609c80931475)) (q (w 0x4a259dc2510525 0xdac2354b3d825a 0x2d061748938967f 0x4825a1c3f50ae5) (w 0xe5c1964b458122 0x2bae23c8aea968f 0xa025a4c25305b5 0x1ec2b74b4b846e))) (q (q (w 0x18b42d44b4d8ada 0xdac3474b4f8966 0x2d4619e88a28d1f 0x23c4214868f08c9) (w 0xde41d8468f922e 0x1ae635c832c96a7 0x22625aac33d09d1 0xdcc5644b57881a)) (q (w 0x18f418e833496b3 0x3c01785af14b2 0x10b4214846508ce 0x2d6e0f881ce863b) (w 0x89e11385e30bf5 0x11942fdc36b0769 0x24b431f837096bb 0x1064208889896bf))))) (q (q (q (q (w 0x2b4e2248ad296c3 0x1b4a5b1c02f16bd 0x54438b87391486 0x27e239cc149027e) (w 0x2b0c3c74b6586f2 0x2d9e58f84749587 0xcd2548c01b1521 0x3e2168429001e)) (q (w 0x2c7218ec3db0639 0xcdc5804b1d8aee 0x245c4bf8ae096d3 0x2d5e2098b5695c3) (w 0x226e44c83d51135 0x10fc22a8ab90875 0x282c21f8b1c9573 0x15141ea867b0d0e))) (q (q (w 0x25fc49288750ac2 0x19943338669095a 0xedc2a784a716aa 0x6c3bd84cd1522) (w 0x1e3c2bb8aa30a02 0x158c11b828e8a8b 0xa5433589b90d0f 0x21d42c5858f099e)) (q (w 0x1294332866912fe 0x2a461ba8b308cd7 0x1bd454885350659 0x19ac21f845516d2) (w 0x15dc2a287870972 0x1dec3c28aa30f1e 0x1e343c587810036 0x146c2a48b528a8b)))) (q (q (q (w 0x1ab435e830a8cd7 0xf6c347830b8cca 0x11d2551c01b0ef6 0x11be1bc889908de) (w 0x1dfa46fc8df0b39 0x1dec3c58aa316a6 0x226a551c77d0036 0xa7c11f489b86f2)) (q (w 0x158c2ff82e905e6 0x12b42fc859d0b1e 0x1e3c3bb851b0aee 0xc743bf83790a92) (w 0x23c44bf892510ea 0x19943338669122e 0x133455183b70946 0x14043c587590ef2))) (q (q (w 0x17fe3be801b0ef6 0x1e3c2bb8ae10615 0x19aa3acc78707b6 0x1d643bf866b86f2) (w 0x1df44b785ff0972 0x1e0400d877b0a8a 0x11922a2c78d0f16 0x1d6621485ff932e)) (q (w 0x2a62551c08900f9 0x15dc2ce4a998036 0x2c7c3c7895d15c3 0x153c4a54b1d8f0a) (w 0x2a242c74b3196aa 0x25fc2bb8acf085a 0xf6c185878f122e 0x22042524a898f12)))))) (q (q (q (q (q (w 0x257447c8472959f 0x24942ce8b1d05d2 0xf5439c84a50cce 0xecc19783390852) (w 0x1e3c3bb89170aee 0x1dfc00d877b0616 0xc24561430b9512 0x54423a859d0b1e)) (q (w 0x1b4c58e85770756 0xf243c7877709d2 0x249443a854f079a 0x19bc33386690c56) (w 0x1dfc18583b70946 0x2cc43be896f1512 0x1e343c0801b0ef6 0x1aec3c585450976))) (q (q (w 0x2182185c5450f12 0x1574141454586f2 0x21861ed868e8da7 0x41a4aec25b1191) (w 0xedc4a54a89866e 0x18dc35385809587 0x2cc61c989fc963b 0x2dae2ba89b90b1d)) (q (w 0x26e44668aa90b21 0x1ddc11b82530ee6 0xfcc05984389553 0x2a26544843696db) (w 0x2dbe1fa810108ed 0xcb45b8c37510e1 0x41c21983ac96e7 0x15d458a4b7586ea)))) (q (q (q (w 0x2dde2068106962b 0x26ea5bcc3750759 0x2dee1d889bb878a 0xf943c28ab50659) (w 0xf244ff4a899512 0x2ad61f9843893ff 0x1dfc3be864d1175 0x22ee439866e8c9b)) (q (w 0x2df6194878516a1 0x12dc53484330765 0xc8c1948b7516fa 0x6c3bd830b0f0a) (w 0xcb41f2810696eb 0xd5c4514b7d8f0a 0x1e145be832516ff 0x2e0e29c87889703))) (q (q (w 0x2dd44a587871702 0x2dd600d877b0616 0x292404780b31505 0x15b42b884b7046e) (w 0x1bd41f284150c1e 0x21f41968b7d0cde 0xedc1e283c90946 0xc2c3c0878516ea)) (q (w 0x10fc3c6801b0ef6 0xc8c194845c9507 0x167c292855696eb 0x2cd4174821b1703) (w 0x1ddc12b8b858eea 0x6c3bd83b309c2 0x10342b685710f1e 0x2dfc22e4b87882a))))) (q (q (q (q (w 0x1dec1858785170e 0x19bc3158a830036 0x1e042528667124a 0x29b41884b7f887e) (w 0x155c10d8777166a 0xd8c53485130a32 0xf5406d8107064a 0xde43bf868f08d2)) (q (w 0x1e3c00d877b0f0a 0x2e0c1b588f1087e 0x18ac5bf87870762 0x1e04252866f0cca) (w 0x10fc00d877b0616 0x1dda536ca830efa 0x2dfe3c087398e72 0x29b25bbcb7708b9))) (q (q (w 0x141c1644a6d96fe 0x1dd25bfc2e90b3e 0x1ddc5c3cb7f04ae 0x16dc4928571046e) (w 0x199c20a840d0f12 0x128c22e8b770cde 0x2a0c53683b70792 0x1dec1858781087e)) (q (w 0x26ea536c78f0036 0x1e14505894b07ca 0x2a241ba8b7c9507 0x2a241e4894c9513) (w 0x1dec54187871706 0xde43264a838036 0x41c1ea896f0762 0x245c47887588c9b)))) (q (q (q (w 0x128c59186650efe 0xf5432683b7078a 0x1df400d877b020e 0xba42ce410792de) (w 0x15c41498b6a8c9b 0x1d6411b8b868eb3 0x1dca544c777011e 0x2dfc46687751452)) (q (w 0x5f42738573046e 0xcbc21787771512 0x183c3c787891532 0x199448b866f0b6e) (w 0x19a443a8667124a 0xfa435c4b23894a 0x2c8c1ea868f0efe 0x1dec3c284a50cca))) (q (q (w 0x25bc3be87390036 0x41c3c486bb020e 0x2dfc535859c8d1f 0x1bd235cc77505d2) (w 0xa5415689b912da 0x2aa42b885750b1e 0x14e43c386b90eee 0x2d743bf46b98eee)) (q (w 0x1dec35c83d507d2 0x296c3b946b98036 0x284411b88cd16fe 0xf54544817d09ce) (w 0x1ae4197842f0852 0x1dec1e2832d0eee 0x16dc30787850036 0x249447889170cde))))))))) (q (q (q (q (q (q (q (q (w 0x1e1c33488750cce 0xedc25186650a72 0x1e3c08387890d1e 0x27c2083c96f0efa) (w 0x1ae625a868f89f6 0xa3a37ac25705bd 0x1dd6129857111a6 0x1dd40cb82570eb1)) (q (w 0x10a404783d5170a 0x2a641978359085e 0xf24192878f0d72 0x1ddc48b801b0ef6) (w 0x14e44f98786832f 0x249443a81970f12 0x199433386690c56 0x25bc3be84a50cde))) (q (q (w 0x1dec54181070792 0x1e0453687390036 0xeca083c78d0616 0x23c418e4197879a) (w 0xc2e2528665122e 0x15c211fc601047d 0x12a218ec2db162a 0xedc44146b9888e)) (q (w 0xcf455c47598b16 0x1e1e19788b28eeb 0x12a433289171135 0x11e423783b70f02) (w 0x25bc00d877b020e 0xf2419683e30efa 0x1e142378899078a 0x41c23f877f08f2)))) (q (q (q (w 0xf8e00d877b0f02 0x1e344a585770eb1 0x1e0435d8b5509e6 0x1dec3be87890f1e) (w 0x1dd43c6446f8036 0x1e043be846f0d76 0x11be3c4801b0ef6 0x12a42c5834d0cf9)) (q (w 0x2c2a3acc6650d5a 0x2ca23bac58f164e 0x12a41db83b3065e 0x11e43ba86b511ca) (w 0x11fc3bf84910e2e 0x25fc48b801b0ef6 0x123426685770eb2 0x1de43c081070912))) (q (q (w 0x12ec237878d0f06 0x1aec3c5878f07c6 0x25bc3c783e30f12 0xf8c25d846f0842) (w 0x6e3c7878b0f02 0x12a21f1c153024d 0xfd4592446f9166 0x124438b801b0d77)) (q (w 0x1e043c7847f0efe 0x11ba00dc10708f2 0x1d450541078cca 0x12a2237c33d0876) (w 0x1c452447599586 0x2acc254477580f2 0x1e0e31d800e8ef7 0x6e3c087390035))))) (q (q (q (q (w 0x10a239cc3db0859 0x15dc482478187b6 0x1e2612b82da8f0b 0x10c244dc0af0249) (w 0xb32459c465128e 0x8dc146496f91ea 0x27c624886489373 0x27ce24881470c91)) (q (w 0x16ca52dc31f0b31 0x38423345b38aee 0x23be2bb88ee94d7 0xb8449c847f0f55) (w 0x14ec3cb4a6d85ba 0x11fc5a04a838f4a 0x22ee45d84a89513 0x2f420282630101))) (q (q (w 0x43408581a103c2 0x18ac2eb830f0622 0x2482040c2e70cde 0x23c423383d515fa) (w 0x10142f640bd887e 0x42c0d081e1071a 0xc3c18881e1821a 0x38405e86230ba2)) (q (w 0xd2c3cf875b0f2a 0x1c64521873a817b 0x5440a4813f0daa 0x1016110879284c7) (w 0x11e423f84750f35 0x135e24884d68ba3 0x24e22f6c64707c1 0x1e4254cc2f70922)))) (q (q (q (w 0x2aa617082e905b6 0x28cc559c2ad0f51 0x1244252866f0c56 0x55437b87190f26) (w 0x2ac37b4ab982ae 0x2c2e0e682de9587 0x2c5623f88e91669 0x1ea449084551585)) (q (w 0x2c8e11882169587 0x1e72593c3b30f2d 0xbc42cf4b298902 0x2d760dd82149683) (w 0x2dde3b98b6b859a 0x1eac3d484551571 0x1e740ab86f7025a 0x2ae636a80710252))) (q (q (w 0x86c20285b716ed 0xb9c25286b10cde 0x2f404084a6880b 0x1e4459482e7080a) (w 0x3ec38c815f0f36 0x1e7c3ad80ef01fa 0x2f655c805701b6 0x1e5c202c53f0f45)) (q (w 0x1e4c05e88bc9653 0xb542b840bd8f3a 0x22364468b3496ef 0x3bc38c81450f25) (w 0x1e6a05ecab9017a 0x1e7423c847f1186 0x2ae605e812b00ea 0xc742ba864d0f21)))))) (q (q (q (q (q (w 0xc763c980bd0ae2 0x19363c980bd1551 0x1e6a554c5770f51 0xc743d34b7d86f2) (w 0x24943d482ad0b66 0x2ae432684a50cce 0x1cc56186f70f56 0x4b409580a300ea)) (q (w 0x1e743c980bd024e 0xc760298796817b 0x19c22d9c9910aad 0x1e92326c455055a) (w 0x38c2d74ab98a7a 0xa9c179830e9707 0xc3c132859c970b 0x87c2d4426585e6))) (q (q (w 0x26dc59a4b87843a 0x2df42e84b8985d2 0x13c4ce45d188fe 0x2e2e02785a096fb) (w 0xbd415580e516f9 0xc44189826508d2 0x199c31588f1124a 0x10ea5bec66f0cca)) (q (w 0x1bdc053853513f6 0x1e8421f892108aa 0x7343b949fb8f52 0x1e7c3ad879516fa) (w 0x1e4453680bd0e76 0x27ec49c84a505d2 0xdd41b585d10f52 0x174613183790f36)))) (q (q (q (w 0x16742bb82570f4d 0x249416e82df05c2 0x2e2c5c34a6d8cce 0x99453681cd0ee6) (w 0x1e7c3ad87950ba2 0x199c492866f0c56 0x39c3c880e501b6 0x1994478836b1496)) (q (w 0x2f439d83790f36 0x17463d487ab0f26 0x8624fdc9fb0949 0xa941874a6d8a32) (w 0x87c0b642a585c6 0x9ac16f4b7d843a 0x11c36a4b8b85ba 0x2e3e3d0817a971b))) (q (q (w 0x16c25c8c5770ac1 0x163c17a86830556 0x21d45c2859d15f2 0x199c334862b124a) (w 0x1e4c09f84a50cde 0x1d6c2bb80bd0e76 0x1e9c1a2843f0f3e 0xd5c29f87a310f6)) (q (w 0xd8c29d87a50f56 0x1cea5c9c7a90f3a 0x220c33e4b95808e 0x12342448151077a) (w 0x1e4c36a879d0a7e 0x10fc3cf87950462 0x2e4c2a18773068a 0x1e9c3d587a90aee))))) (q (q (q (q (w 0x1e8c29d87a510f6 0xd161b183570a7e 0x155c27485150429 0x1e943d18773068a) (w 0xd8c29d853f0a86 0x228a1a2c35d06ae 0x1e5c1ab83250f42 0x14ec5934345868a)) (q (w 0x1204529467d8f4a 0x2c9e06d82cc9107 0x10342b64b9388e6 0x2cac1968b97882a) (w 0x7343c84b99896a 0x23c41d382151562 0x1cec23f84a50cca 0x1e7413187ab017a))) (q (q (w 0x150c3b982310f26 0x124414a89869737 0x1c64182895904f6 0x3dc03b8b8f0f22) (w 0x85c0e481cd0316 0x1e4c13187ab042a 0x2e6423987a70aee 0x1e841188b9b0f36)) (q (w 0x104c33e8345087e 0x1e8c2068415082e 0x1ea42a187730a7e 0xecc3cb879d0f56) (w 0x1cec1d98797171a 0x11c3cb4b8d817a 0x11941b583ad173b 0x1184053843d07aa)))) (q (q (q (w 0x23c41a28b8d08ba 0x4f423f84a50cca 0x2e7e21f80bd0e76 0x2cac3d384ad1721) (w 0x25fc5cf879b1732 0x4f41de84a90cca 0x1e8c05e873b087e 0x10f41ea87a90a7e)) (q (w 0x11743d58461014e 0x1e841968b790f2e 0x2e665c683450cfa 0x1e6c59584e3042d) (w 0x1b541188b9b0aae 0x14fc3d1843f1732 0x1e5c29785430ee6 0xd145c6832d16f2))) (q (q (w 0x138e3ce867d0f42 0xf3c36a80bd1729 0x2b825c6c4e30cfb 0x3c45ca4b9985d2) (w 0xf4c5cd879a972b 0x138c42f843f08e2 0x2e34196840d073a 0x8525c6c7a1068a)) (q (w 0x15542a784e90a32 0x1dcc29f87a309c6 0x8525c6cb8d0a86 0x73416e4b9f8462) (w 0x24f42a682149743 0x12d45cb454d839a 0x11fc2e888869747 0x1b543d58793027a))))))) (q (q (q (q (q (q (w 0x1e741da83b7079a 0x2e343cb84e3087e 0x228a5d2c0bd0e76 0x2e343cb87a116ae) (w 0x2e345d2879a971b 0x2e962bb858a971b 0xf14231837f0769 0x2e343d2853b0f2e)) (q (w 0x28c0954ba789c6 0x15c25d5c0fd1753 0x13a25d6c47300ee 0x1e6c5d684bb0a9e) (w 0xcb420a840d174e 0xd1429d8797078a 0x2e343d285390f46 0x138e3d084e310be))) (q (q (w 0x2e360d381950431 0x128a5d3c0bd0e75 0xac52c4bad88fe 0x6840f188c8975f) (w 0x2cd4165859f061e 0x11fc13280e705d2 0x2ece2ac8a2a9763 0x1e4428d82171762)) (q (w 0xec42a685490aaa 0x174405e873b0f3e 0x249433785b70c56 0x1e4c13184a50cce) (w 0x1e9a2a6c7ab08fe 0x1e6422e87811746 0x1dcc2a087a3067a 0x129433289170a9a)))) (q (q (q (w 0x1eac3c9847f04c6 0x138c1978345087e 0x1e6c5ab845c8a9b 0x2caa2e8c3450a9a) (w 0x138c2e8833d0972 0x15343cd8b57065a 0x1b522e8c7a1068a 0xbc42ba887113e6)) (q (w 0x1eac38c87910ae2 0x27dc07b810100ee 0x174422e837907de 0x15343cd8b57065a) (w 0x15361a2843f0f42 0x1e722e8c2ad0b1d 0x141c2cd454d8a9a 0x85c4d9821890e3))) (q (q (w 0x2ec613880ce93e7 0x27ec46fc57711bd 0x1c642b884910f4e 0x3dc03b826305d2) (w 0x11cc3d487ab0f26 0x105420689d70f22 0xd143d08373065a 0x1172131cac90f3a)) (q (w 0xcf41a282630826 0x15343d285390f46 0x139410b426389c6 0x2dd41bf83b093f7) (w 0x1e9429c87a3067a 0x2ed613184e30a9a 0x19943d389170f01 0x1eac2738bad0ada))))) (q (q (q (q (w 0xedc1978555042e 0xcb43ce8415081a 0xd1421f87a1078a 0xcf43cc853d0ee6) (w 0x15343d285390f46 0x2ed4131879b09c6 0x7345ca82dc84c7 0xb8417b87910e32)) (q (w 0x19bc3158311166a 0x1b541de81510952 0x153610d82310f26 0x40403b830504f5) (w 0x62c5c782bb01ee 0x144c55384eb10fa 0x2e6c3cd847108e6 0x14c439d80470daa))) (q (q (w 0x1eac2a68557017a 0x1e8c29d87a5087e 0x1e5c2a187730a7e 0x105420b841304c6) (w 0x1e841a2832d081a 0x1bdc43e833e84f7 0x1e9c2bb858f055a 0x1e94271843f1746)) (q (w 0x1ea429f87a30a76 0x1e5c3d08345065a 0x10fc443888104c6 0x9ec3c983b70f56) (w 0xaee0c584ea84f7 0x27ea13dc27b174d 0x10fc3d5827b0a9a 0x1e8c29d87a509c6)))) (q (q (q (w 0x1e5c2a187730a7e 0x27ec2ab427b84c6 0x150c3b9853f0f46 0xc1629d87a50a5e) (w 0x1dcc182854d0f55 0x19f429d87a50a86 0x1e5c271843f04f6 0xdfa131c79d04c6)) (q (w 0x23cc232427b8722 0x251c2144305894a 0xe541bd434588d6 0x652271c5230a3a) (w 0x1243cb454d835a 0x22060c582128cfb 0x45408b81f70079 0x23ce17b8712807b))) (q (q (w 0x228a4fdc23d0ac5 0xf241d644338866 0x13cc0be89b0972b 0x11ca5cdc4e909e2) (w 0xe441e94bb58826 0x2ed65da832c976f 0xc425dcc0b11401 0x9ac1834bbb936e)) (q (w 0x2efe1748986977b 0x2d1a484c9090625 0x2d1e23b8475081e 0x2f061da83b106aa) (w 0x9ee1da827b0765 0x22861d988a10875 0xd024a0c0b11281 0x2f0e21e843906ae)))))) (q (q (q (q (q (w 0xfbc2b94bc587e2 0x2ed65128bb4978f 0xc4c5e4c21b0429 0x2f360c782909797) (w 0x642484c29d1211 0x2f3e27484f1035a 0x146a5e8c4f71339 0x4925adc52316b6)) (q (w 0xcf42784bd38162 0x2f5e19e8bce97ab 0x15925ecc97d0ac9 0x14942904565847a) (w 0x8f41404bdb86d6 0x131c5aa883697bb 0x22845244bdf898a 0x10ca450c33d13f2))) (q (q (w 0xcf42774433881a 0xd8c1ac843a93f3 0x188c480828097c3 0x2f9602486e297c7) (w 0x10f421c833b1769 0x2f9e21f843a976b 0x2cd25f4c4610871 0x3f44e64beb8442)) (q (w 0x15d422685d097db 0x2fbe039828c8ba3 0x26542cd4bf18522 0x2fce0ab86e2932b) (w 0xb225fac0750ae1 0x4aa5fbc23905d6 0xd0a5fcc28f00ee 0x15d44824bfb86b2)))) (q (q (q (w 0xcc01a899c97fb 0x14741ca85228067 0x12402986d0806b 0x1d0c02286dc933b) (w 0x14c3a4499d933a 0x300604e842c97ff 0x1b62601c2f70e4d 0x30163e7873f027a)) (q (w 0x1ec43a180dd0e41 0x302624884a4980f 0x6a605c5310a39 0x14c39f4c0d933a) (w 0x16b42fa4c0f8f92 0x304e07e89329823 0x163260ac74d02f5 0x71c0bd4995932a))) (q (q (w 0x5ea60cc7d3182f 0x28444694c1b8fa6 0x1a745704c1d8ade 0x6bc0d48216983f) (w 0x308e07d812a9843 0x15dc5654c258146 0x1dc1494acb87b6 0x2bf40658128984f)) (q (w 0x30ae567858e9853 0x11da616c9db05b9 0x6e419f4c2f80f6 0xd9c1ad84ee9863) (w 0x30d625a84f09867 0xb6261bc4b509d5 0x1e42b84c3984e2 0x6bc0d482129877))))) (q (q (q (q (w 0x30b60e38c2c987b 0x1cd261cc2691871 0x1eda61fc47f0902 0x2a46144c4181f6) (w 0x1ccc22a86f09853 0x208c22a87029887 0x1edc240871a988b 0x2f4e0778bd2988f)) (q (w 0xdf2624c3f31785 0x30aa1bec477144a 0x11fc5294c4b8aee 0x19f633e86d4989b) (w 0x30fc39284911049 0x313e4f287fe987f 0x15ec3b88697109d 0x1ce2628c4bf0aee))) (q (q (w 0x9b416c487f90fe 0x138e0e684e284db 0x2a4a629c1cd0a45 0x30fc4ba4c558aea) (w 0x30ee61d878892eb 0x30525f1cbe30619 0x302a62bc22f0456 0x5ec25c8c598392)) (q (w 0xf4a62dc255048e 0x640684c5d8652 0x3186508832c98bf 0x21ca631c3d10659) (w 0x3e423948738436 0x319e23f874698cb 0x21ea634c3c516f1 0x2d6a635c36306ae)))) (q (q (q (w 0x112c5b14c6d8316 0x10a423284670886 0x166435e891711e2 0x1d1c08c8713090e) (w 0x1d2c3a083f500f2 0x161c13c83d50e8a 0x29a40378b4d0aea 0x14941cc839b0eae)) (q (w 0xca41c08375161e 0xe7425a85010e9a 0x31b4275439b8eaa 0x7c412b8c1509fa) (w 0x2d8e25a8b0f0a46 0x13cc348898f0b15 0x7bc08c8b2f0e26 0x8dc0e7845f02de))) (q (q (w 0x13f42ab445f8e7a 0x117c62c8c57182a 0x233439f445f8a2e 0x1b24275860f02fa) (w 0x149460a859909fa 0x111c22f851d1816 0x1cec11b874908fe 0xeac12b825500ee)) (q (w 0x10743a3875716c6 0x15b444c85750b0a 0xcb44678a1107da 0xce43a287550736) (w 0xcbc25a874d067a 0x117e0c58a728737 0x263e25a8c15039e 0x2ed41bd832914d1)))))))) (q (q (q (q (q (q (q (w 0x7245978359067e 0x1dc039898f02de 0x1d3403d824f04aa 0xcb21acc39b096a) (w 0x150c45f498f943a 0xe6c3a183590582 0xc8c1fa842486b3 0xd642b983f3067e)) (q (w 0xd661cd84b50a2e 0xc9453483f506f5 0xd6401a839b0e9a 0x2ed419f48bf896a) (w 0xe6c1f4807700e6 0xd445f832d1422 0xdec25a874d06b2 0xe6c25a8359006a))) (q (q (w 0x15b42c28b62806b 0xd6625a8a1107ca 0x29a245fcc1d051d 0x12d43a683f306b2) (w 0xd61cd833f006a 0x1cea1acc44d0d65 0x1bcc22686b3051e 0x1ec03a806f01aa)) (q (w 0x15d453488d307aa 0xcec1ad8745169a 0x1d5401a832506ae 0xdea01ac4b50e9a) (w 0x13ec196439b8652 0x30545a685850a5e 0x13c40d6874d03e2 0x1ace01a887b096a)))) (q (q (q (w 0x29ce232847f0e91 0x21d42c584470e91 0x1d1c3a28a730cb6 0x1d5c1ea83f507e6) (w 0x1d542ba858514d2 0x13cc25a874d169a 0x2c3c1b5803510f6 0x28442c346b38d66)) (q (w 0x1acc03d8a738ade 0x9545e74b2f896a 0x2d8c597857296c7 0x6b43598c150392) (w 0xd443d84b509e2 0xd42a3887a8d67 0xd625a86b30a3a 0x1c122a3c3db1165))) (q (q (w 0x20c2359c447089a 0x2cbe359870f0892 0x2d8e40384550e01 0x226a62bc4550de5) (w 0x204a613c0af184e 0x166a636cb2f16c6 0x1124417469d8d3a 0x12dc2b94c6f8e1a)) (q (w 0x31ce0dd821098e3 0x218a63ac0350ea5 0x2d1263bc32306fe 0x1cc16d4b45825e) (w 0x11e4239897498f3 0x19062fb864098f7 0x1d2263ec35b003d 0x231e46386d102a2))))) (q (q (q (q (w 0x1b5263fc1bb0a41 0x52447e4b9d973a 0x132429b48fd85ce 0x231e4638c048a6f) (w 0x29a2359c6b316c5 0xc641ef4a6992d6 0x2c762618b1c87bf 0x2d7a59cc4491671)) (q (w 0x52454c4b5f862e 0x1a5e25f86969533 0x30ea5b1c57918a1 0x53c3264c0584ae) (w 0x20607080808c9b 0x1562d385bd00a9 0x11ca2dec7bb02f5 0xcfc43d4c3b88f2))) (q (q (w 0x32061bc8bc098a3 0x1bba272c4e50a99 0x85a641c803077a 0xe441bd4c8582fa) (w 0x321e077889a86f7 0x2bc644c2550525 0x9ec63b83429917 0xcbc1b58344991b)) (q (w 0x50c38e4c8f8762 0x178c30882ae9923 0x2bc57d889a855f 0x184605481248bc7) (w 0x1472649c03900c5 0xbc45704c95839e 0x218e1bc8862992f 0x13c264cc84302f5)))) (q (q (q (w 0x2bc57d4c319862 0x2fe60578bf895f7 0x326e40885771029 0x164264ec1c711ad) (w 0x7241094acf959e 0x26461ca8990993f 0x23ee57888fb0b39 0x2bc610b86210765)) (q (w 0xa3a650c07105b5 0x94c60e4ca3815a 0x20fc2bb8846994b 0x5ea653c17b1086) (w 0x9140bd4ca9898a 0x1ccc24388229957 0x40461782da995b 0x32be1f7856c985f))) (q (q (w 0x32c62918a2b0769 0xb7a16bc0f505ad 0xd5c4fe4cb380e2 0xb624fec439087a) (w 0x1ce265ac23705c2 0xcbc2764cb7889a 0x32e60c4821689db 0xa3265dc0b3051d)) (q (w 0xf5461d4cbd831e 0xa440c68caa9877 0x31542ce4cbf851e 0x237c2524c5588ce) (w 0x1d4c01a875091bf 0x113404b89b09983 0x2d45e649b18546 0x331611e82829987)))))) (q (q (q (q (q (w 0x32a234ec69d0ac5 0x2982663cc39187a 0x25341964aab9556 0x1aae3558570929b) (w 0x36c1ea8bd9059d 0x5ea5ecc47508e2 0x1fe40bd4cc99076 0x150429e88489997)) (q (w 0x333e06e8724999b 0x333a668c6a10bb9 0x65410b4ccf81ce 0x33560be8c7299a7) (w 0x335e04e80910e01 0x336607080e70e25 0x1e6266dc0df0e35 0x335e66b86f70126))) (q (q (w 0x4d609a81390dc5 0x5ea66ec4550945 0x20dc0bd4cdf9052 0x28944fe847299c3) (w 0xd7442e4ce387de 0x2741424ce586aa 0x33a60e681a699cf 0xfd416f85191451)) (q (w 0x1fd25b7c10116de 0x10544694be597ca 0x2ffc3fa4ceb8ae2 0x33b61bb852097ff) (w 0xc3a677c3cd0aad 0x1472678c29d026e 0xb40e24cf38a96 0xa3a67ac2c90596)))) (q (q (q (w 0x2fd267bc25517ea 0xf6c2b24bf580e6 0x17dc346852c8acb 0x77c1c785f7838a) (w 0xb242ce8209005a 0x25fc2db86bd0596 0xba42b1869d0d4a 0x160430286a88d3b)) (q (w 0x1ff22c0c25f0482 0x23ea67cc5430a7a 0x15c247dc2f7090e 0x1ec5454cfb84a6) (w 0x28260ba8a0899fb 0x30a67fc96f08d1 0x1a2c2964d018106 0x2bc428b8cee8d17))) (q (q (w 0x2bc61e682150762 0x8dc2ba856f1935 0x1b7c57889669a07 0x86c3e584cd044a) (w 0x15dc2bf8b4e9a0b 0xba44e587b2969f 0x129a683c7cb102a 0x5b44728637077e)) (q (w 0x261c2ce82a70d8e 0x34260a88453089e 0x5b42cd88ed1709 0x3424246863715ae) (w 0x1b7c0a88223169e 0x20243f0896715e2 0x341c3e588150ec6 0x114c227880f0436))))) (q (q (q (q (w 0x2d3a684c813100e 0x342e2ce859f03c6 0x1df42668d051a11 0x18da684c80f0a82) (w 0x5b46858d0d8912 0xa9c1df83c1124a 0x162c482877b0d5e 0x1b7c0a88223169e)) (q (w 0x1f844b384cf15e2 0x204c26687631012 0x341c3e58815100e 0x15043be8d050436) (w 0xab457f4d05901e 0x34166848d049a17 0x8dc1248be30f31 0x16342ba8c9b0ade))) (q (q (w 0xc34313887509b6 0x66427b82ab02f6 0x342640984ad1016 0x18dc246852b0b3d) (w 0x15dc5a784b30cea 0x2012259c453089e 0x11fc28d8d0f86f2 0x166c2ce8d118a4a)) (q (w 0x189449284b31a27 0x2bc436f81510622 0x204c3b188090fc2 0x341c3e58815100e) (w 0x34244b384ad101e 0x34143e584cd1a0e 0x342640784ad18b2 0x11fc55883e30e89)))) (q (q (q (w 0x23c45a98805142e 0x2e24311896701b6 0x1ecc0a8836b166a 0x6ec0e686df0a36) (w 0x33cc118854b0aaa 0x13342568c6d1a12 0x1f2c40a8807101e 0x15142544d099a0a)) (q (w 0x11fc314880511ca 0x1b7c0a889390622 0x205440387cb15e2 0x259a68ac9671a0e) (w 0x544544880506f2 0x73436f851b0f66 0x345467982310a96 0x203c26684ad1a12))) (q (q (w 0x34143e58815100e 0x34261218be29a0b 0x1df250dc2f31435 0xc32682cd050a82) (w 0x85243bc59110ee 0x345e0e68d1599e6 0x1d1268cc2e90f66 0x346e096813f117a)) (q (w 0x34762ba8a611935 0x5243a28a630e45 0xc4c68fc12d027e 0x3412690c8d10f66) (w 0x346c59a4d058a72 0x343e5258d0e9a47 0x349624684890c71 0x329451480751161))))))) (q (q (q (q (q (q (w 0x29de2298a769453 0x18da686c48d1a19 0x167c2ce838b0afa 0x346c53b8d0d094e) (w 0x201c40487e10bd6 0x34442cd4d2785d2 0x24aa688c57715c2 0x16c43cc81990492)) (q (w 0x8240de8c0b119a 0x15bc11b82c90376 0x1d8c40485750afe 0x34444088d1305d2) (w 0x204c69385430fe2 0x240430a892511ca 0x12b431186250c52 0x19b433b8675101e))) (q (q (w 0xba44038d05095e 0x11fc60988049a4f 0x349c6914c138b3a 0x154410b4d23900e) (w 0x1e62694c661031e 0x348c3d94d2b990e 0x203c2568d169a47 0x13cc43b4d2d9a46)) (q (w 0x5f40bf84eb0966 0x34743cc891d1a12 0x1d8c40487e10afe 0x19dc302880d095a) (w 0xb044038d05095e 0x204c696877d1a46 0x1fc44098d111a26 0x201c40784ad0a86)))) (q (q (q (w 0x18944928d2d0efa 0x4fc49a87448967 0x16641c584a7025a 0x113c2298d0d0c6e) (w 0x20243f0858f18da 0x2332302c813100e 0x15bc3cc823702fe 0x18142ba8c9b1a3a)) (q (w 0x240433a88130556 0x21d431289250c46 0x1df431488e50c4e 0x203c69184ad1a32) (w 0x19dc40482f50b62 0xbcc3b18d05095e 0x25b438044b38966 0x16c414d82a90f32))) (q (q (w 0xa5418882f305ea 0x347c3b188091a42 0x201c69184b30c0b 0x12ce68284af0cee) (w 0x17ac2cf8a771a19 0x1df40e6851d0a4a 0x203c25688090fc2 0x3414257866d0cea)) (q (w 0x114c27c45eb9026 0x2d3c15389050b1a 0x17ac10f821d170e 0x18b433d87631012) (w 0x18944928d05095e 0x18a4472862710ea 0x12cc4038d1f1026 0x1df22f5cd270f66))))) (q (q (q (q (w 0x17ac68382f3170e 0x18b440787631012 0x12cc10d8d05095e 0xc3c4a1891c8bd7) (w 0x1df44038d1b0cdb 0x17ac174821b101a 0x233233dcd050966 0x1b2411c860f040a)) (q (w 0x1d143918c131a56 0x342c09f81490e02 0x2d3c5c2812d100e 0x19ec10f821d170e) (w 0x1d8c40482e91026 0x12cc68284af0c5a 0x63c48e467b8bd6 0x7346838213061e))) (q (q (w 0x347c5c28b870efa 0x19ec3d988071026 0x20343b188090bd6 0x3414257862d101e) (w 0x2032259c4b30436 0x1c8a2f5cd051286 0x166a33dc7451a56 0x143c28182c91a06)) (q (w 0x249430a82e9095a 0x12cc31188130c4a 0x326c12b856e90ef 0x12b4281859b0aea) (w 0x12cc4098625124a 0x263a5a7c8770f66 0x20141c081b901f2 0x2334232863702fa)))) (q (q (q (w 0x8dc1ea867508a6 0x15b42588799094a 0x15f468e85950ade 0x1f842ba8c9b0aee) (w 0x2034256880b1012 0x347c17b87231a0a 0x319403d82da931f 0x11e423f880501f2)) (q (w 0x1434281898f0b32 0x24944788901100e 0x204c31488e50c4a 0x21dc3d984b30c46) (w 0x2d3c17b872305c2 0x4fc0a4867a90ef 0x2cd414f867b825a 0x2474187498f91a2))) (q (q (w 0x2e1c3be8d1b0bd6 0x15dc2bf84b10c5a 0x204c68287631012 0x32f448e44b18436) (w 0x17ae68d830f052a 0x12c425985030b35 0xba44038813131e 0x17aa258c8770f66)) (q (w 0x143c3be82c9046e 0x12c436485b70a7a 0x20343d982e9100e 0x12c643b84b31a0a) (w 0x250c281c53d0ef9 0xc44187821b123a 0x341440688071a3e 0x143e25888770966)))))) (q (q (q (q (w 0x341440684ad1a51 0x201c690891d0a06 0xb6a43bc4b310ee 0x2d3e07a898f8496) (w 0x8540e3845f1256 0x341440684ad1827 0x1c8c43b821b0a06 0x12c428782e105ee)) (q (w 0x340c344b18966 0x143e0be88ae8967 0x16c2258c4b11029 0x1f2a43bc2a10532) (w 0x3e457144b18962 0x24ce077893295c7 0x22ba681c3d50ac1 0x2b8c3914d05831e))) (q (q (w 0x11e423f8491100a 0x34260dd82ce95c7 0x27ee4088c9b13f5 0x146416e80db1a1d) (w 0x144c1d84d0f86d6 0xa5465088b08a27 0x94c188831305c2 0x34461fa89d69163)) (q (w 0x2fbe0c78bef1799 0x1f2c18988b11239 0x201435d87229163 0x344e23c847f0922) (w 0x34762ce857519ed 0xa5448e818f162d 0xb6c07a87229a47 0x1d12693c2e105ee)))) (q (q (q (w 0x36c50b80e71642 0x2b2250bc80519fe 0x29dc1904d2b86f2 0xf7444c86470fe2) (w 0x11fc2468489100a 0x15842ce83d508f2 0x20243f088111936 0x204c40a88070962)) (q (w 0x15d4689859c9a5b 0x6ec16482370ade 0x1f2c1748807127e 0x344c2cf4d2f902a) (w 0xba44038d2f0a4a 0x1192697c8150f96 0x113c2298d3187be 0x2c54544847f0716))) (q (q (w 0x146c1b58379100a 0x204c40388090a4a 0x205459a862311e2 0x15d45a64b158f96) (w 0x34bc4b38b150b36 0x2494311861505d2 0x346c40a8b350c4a 0x2c562ac87cb100e)) (q (w 0xad456b81d71951 0x1c042be84530716 0x167425284a71a3a 0x20243f08d130c9a) (w 0x346c2808813102a 0x34760c487cb100e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(7,846849518089030855946956030024),(13,1425454),(25,2028404384167864260245419238465542),(26,1094503917570736158),(30,66498447071048940483936400),(42,23576488659887274198122502),(47,65591900392882198163890316),(64,58654213782778251633642296189116481565),(92,70124486732194071539032209),(94,12215115830),(102,14905428604010761609222),(131,15201049470717697654816),(145,716157013416132753),(154,79167052046361),(182,14905419600110310195234),(195,10847144907794660253702),(201,8486326530506415726742),(203,13893157009),(211,11745444009),(220,127008761258150),(224,837765196256469035),(226,10994736874783114616842),(240,212523165492200682788326650029407069528578917757329434),(244,128452353101016640017219596),(275,247603725700719154157431570448),(287,1801471740409708595),(288,1378164161762459699),(289,1378164162030895155),(305,14564114486),(306,114859759342597481028821024),(310,846779546430947477),(317,128657491878086),(324,6936818046562217615533),(338,11806208973589042167833),(343,2028399433919380983149711151349784),(349,1044962122311000233),(350,11806208971939372072977),(363,846779546229620893),(386,29319845736440270149992480),(389,1282437145588709876344517400990511179273355296),(398,927841582420713503),(399,1715924790516842528),(400,14794739153262386675778),(410,12027736546106405347334),(418,27506309415048039130251290),(428,4464634531228745654297),(431,127007620407462),(436,503637179181652529255754080857739783372866),(440,12175328513094859710474),(445,119860794867915),(446,1053962723422486682),(461,119861063303371),(483,1026937277300465809),(494,1522266157846528083),(495,34458075595187426402336840),(496,1522279352254496851),(497,87421711761561),(514,126456051654710),(527,1697892797673570336),(530,8707921672962785788108),(531,1855551773738893404),(537,1026940026482221263),(559,127008761045161),(567,127008090284239),(585,2028478672963555933725056765018140),(589,14832844956),(590,100616052662425),(591,121510196510876),(597,299616551934913576221182001177),(599,194620672491619),(600,14362107990),(601,10847144907794660253719),(603,15705358563),(604,16242229475),(605,16242262243),(619,37782510927659966457446429),(625,8670987648019868377263),(626,128106460790951),(630,1040455769877454919),(636,1621353597059530792),(639,128108541313192),(641,117659421990998),(644,69293514628534381390676508779802746962),(647,129205167054887),(649,1067482319538487503),(655,8670987641972487217325),(662,1639370194860736556),(665,1044948926762188973),(666,14430150809),(667,130307833176236),(674,129207314800721),(675,34760011924705551143452694),(678,128108541165735),(690,111829918476942290041921591),(692,36573843362462369485094944),(704,4427745561524495106099),(705,13724936101522781667380),(707,16443408564),(720,1751936541212622854),(721,126458200187082),(722,1769950939722104838),(723,1787965338231586822),(724,14315123789751604543522),(725,282280554242613596177798856738),(726,1823994135250550790),(727,1842008533760032774),(728,15089887040847405711394),(729,8634121175972521050284),(730,1932097572630560800),(731,3547451),(732,37782916774058281973399612),(734,837768498281513018),(737,3350805),(740,3449113),(741,3514649),(742,3547417),(744,13873054991864581070873),(745,3416349),(746,3514653),(747,3547421),(748,3383583),(751,3514655),(752,3547423),(753,101167351988383),(754,14647165183078376472610),(755,14794739135668052885538),(756,14499591248083033849922),(757,6490943066150783559806292129751100),(758,1801502529151467603),(759,3186983),(761,2150183021712667094620374800023562),(763,32947139636541134836424714),(764,1765469334891249710),(765,13893156939),(766,3186995),(767,12766079194713517867079),(769,1382641371768242182),(770,8296297874203106841439874941722672),(771,36574286084320138514137113),(773,3449143),(775,3547447),(776,824246703410593945),(778,3383611),(779,3416379),(782,1062978719844098255),(784,15637995687),(789,3547457),(790,3187043),(791,247613398103517356855681695750),(792,1819512530419695662),(793,14647165200672710262850),(794,1837526928929177646),(795,14942313105852063088706),(796,15052993570294320398402),(797,3187015),(799,3187019),(800,2711851),(802,3187027),(804,37783211944482009621430304),(806,4464548965583463874585),(808,10671538203),(809,3514711),(811,2842945),(812,2842911),(814,3514715),(816,1044962122311065775),(817,16443482301),(821,129207784661199),(822,6490943066150709772823948568264736),(824,29319845722916825407619104),(825,3579060201952221806617),(828,3383655),(829,7895643359994905542689),(830,927841588460568623),(831,122408203798455938494070850),(834,3383659),(835,111832427540413526741770338),(836,29319845722928921511723030),(837,1819514179955556396),(839,127008761307337),(840,11585118278274758623261),(841,1418702609883955260),(842,11806208973589243494429),(843,2454431560583041301546289728946210),(844,126457998663854),(845,1053945129088696474),(846,2535588437306101476269899775361063),(847,3416435),(848,3449203),(853,9003105611335123484846),(856,29319845722916825340444701),(857,117657945710681),(860,12987052816778589241376),(861,133605428519069),(863,8486475169637500305608),(864,1896081970556502072),(869,129206576603341),(873,93696068076206599713513494),(890,133603213525146),(924,12618090910408166268950),(940,106393995490237147035402272),(954,127008023109787),(957,36574286156395326617550880),(960,12618090910408166268998),(961,963220717485135060304172531784),(962,309521584070535900715876286496),(963,13892198471),(964,133603280773274),(1070,1094495120471548102),(1071,125359158403281),(1072,1022601344229814078840305811543),(1073,129207314800841),(1074,1035907085977903135),(1075,2629919),(1076,1445673074652561430),(1077,126454038577241),(1078,11437373169657520209951),(1079,10551947470165694996502),(1080,14020088509751536091179),(1081,1950155949793017888),(1082,3449209),(1083,123617129618052973334986786),(1084,837722313356206107),(1085,1094503917638443206),(1086,1026940026482163865),(1087,284755528881373903497283764246),(1088,1040428282691272873),(1089,29319808829438021958082586),(1090,36574286124865180886564896),(1091,12986944725439260139551),(1092,2892063),(1093,3088695),(1094,309517654212968340240143351840),(1095,2892091),(1096,1589803657770385434),(1097,1418702609883824188),(1098,86441553801710807428620317),(1099,36574286084320138245832736),(1100,1058466873409683663),(1101,100616052662426),(1102,100617260548153),(1103,1094495670428688586),(1104,1040456872678252694),(1105,1026940026280861894),(1106,113813212455110),(1107,133603012305049),(1108,8966158066798841749654),(1109,1855536378696826912),(1110,129758144512043),(1111,129205167055014),(1112,96723031650663287184818208),(1113,27808651550416138681237526),(1114,1094478076094898346),(1115,86441553801713007995387935),(1116,13960339527),(1117,29319698112935438443741216),(1118,1310879),(1119,1094498966547349654),(1120,101167351095319),(1121,120960977617055),(1122,1040440377856114857),(1123,10604380193),(1124,34458075451054643992690728),(1125,118209782210714),(1126,11437526296992653131814),(1127,133605831188693),(1128,11806479192865622130736),(1129,16443408569),(1130,1035953272849572039),(1131,11745468586),(1132,15772016813),(1133,2629947),(1134,309514328670813196232205615135),(1135,309521584070576447957808676896),(1136,118208238706841),(1137,87971601817750),(1138,3514721),(1139,2892097),(1140,1445708812874547232),(1141,29319845686869884500394006),(1142,3121473),(1143,309521584070553915114385702944),(1144,3383643),(1145,5829873757557927419934),(1146,2842939),(1147,2580767),(1148,86322065391674),(1149,37783211917454912755327005),(1150,29319845686888028321480733),(1151,1040449725382910154),(1152,3383607),(1153,36574286156372784414244886),(1154,36574286084320138514333728),(1155,2629943),(1156,19647073926779507122053142),(1157,1414228693312036890),(1158,2810167),(1159,1292563883072208918),(1160,3449175),(1161,2810143),(1162,26599578080272879938953242),(1163,3383639),(1164,3088727),(1165,2547999),(1166,117659958689849),(1167,1040432131183337622),(1168,117659958714422),(1169,2892119),(1170,3416445),(1171,12214599737),(1172,11548112178695171801122),(1173,963869287847886934),(1174,14315123807345938333762),(1175,98967590600828),(1176,1621353595046060072),(1177,87971601817753),(1178,102815075917977),(1179,16309330098),(1180,29319845722916825407553568),(1181,120411020517526),(1182,1062978718233223343),(1183,1094504467595583658),(1184,120410952958111),(1185,127005875372207),(1186,3416411),(1187,2842967),(1188,1094503917571162290),(1189,127008023118031),(1190,8412683688093633077452),(1191,127006881996969),(1192,1044962120432017583),(1193,127005875364010),(1194,126457662914590),(1195,128656686170142),(1196,85766269542459),(1197,8929061886975671803965),(1198,34458075464566542386429992),(1199,1053928081825734717),(1200,13824950319),(1201,13825851456),(1202,36269877760486248263516184),(1203,126458200178774),(1204,981870487116439579),(1205,16309330130),(1206,102816686727321),(1207,1562782060006162458),(1208,15704260655),(1209,15704899680),(1210,14631010397),(1211,1040450275071565960),(1212,129206173802669),(1213,11745411121),(1214,3039547),(1215,3383667),(1216,3039553),(1217,716158662750707862),(1218,968361341596418201),(1219,37783211921949166198521888),(1220,37783211921949165929889821),(1221,3039543),(1222,1670866251771428902),(1223,103366643851418),(1224,130307833028780),(1225,102816753819802),(1226,37783396497499936803749944),(1227,13892149319),(1228,19647258443769736931311642),(1229,16616688732438838669006218255830958086),(1230,113260302041135),(1231,1693481561117065272),(1232,13872496542212319518776),(1233,13872496542762679066649),(1234,86869271273502),(1235,1400686012351053880),(1236,35063091961344202671177750),(1237,119308287082633),(1238,128649974456375),(1239,13651153631026661179442),(1240,4464580488031405129753),(1241,128655344148651),(1242,83567246254135),(1243,1445688469694529562),(1244,101167352037427),(1245,125358554357967),(1246,14429708442),(1247,10671570967),(1248,12282224794),(1249,3121467),(1250,11806461178466844147744),(1251,1589837195895308344),(1252,11744403495),(1253,129205167063215),(1254,14161272986),(1255,711635265403674654),(1256,13651108582383788974135),(1257,120410953302203),(1258,86871083057199),(1259,120960977617083),(1260,103915594293418),(1261,12685009069),(1262,11585073225236054728730),(1263,13893181638),(1264,16443408573),(1265,1693488158186602552),(1266,927808051544481870),(1267,87421577265242),(1268,1058466323049865370),(1269,7416487435123968778406),(1270,1396207697464320022),(1271,35188197744665),(1272,37783211944479808718897181),(1273,128655344132262),(1274,134702590918808),(1275,1094495120404332698),(1276,1044962121573064870),(1277,916148776979019541474863177783),(1278,8412710711340798935190),(1279,118211393175753),(1280,14698143894),(1281,113253993013265),(1282,747680009636225049),(1283,819718358395478067),(1284,12416557208),(1285,1040450275608510671),(1286,13872496542762007986201),(1287,1035928531555958934),(1288,133605831123122),(1289,1094477526070509718),(1290,1094477526070542490),(1291,4422095175759833844468281657221162),(1292,1094495120471548054),(1293,123617277192009961460531234),(1294,1094498968963555482),(1295,1058466322915647686),(1296,118211594494102),(1297,1292586425544015904),(1298,120410617782426),(1299,10551929440923711389721),(1300,133605830910135),(1301,133056142303399),(1302,101167352160406),(1303,27808651491856696322809878),(1304,1292566082363932698),(1305,11806479192865420607517),(1306,986391685037965471),(1307,71032767710572707816292511),(1308,109412682498185),(1309,29319698144468883111936022),(1310,134702725243050),(1311,29319698112917294823981078),(1312,10551803340134145040406),(1313,10671595665),(1314,1040449725315334227),(1315,68916704768358342830153928),(1316,1040449725517127830),(1317,12765709902292852490266),(1318,1058473470949195949),(1319,13960339531),(1320,1562802403186245664),(1321,29319845736440270149648410),(1322,35063091961364546388115530),(1323,109963579097225),(1324,32039412254177977467748358),(1325,37783211994024354570240032),(1326,87421443293329),(1327,10671562897),(1328,1099011914909311159),(1329,102815075917981),(1330,120407261962397),(1331,118208171548817),(1332,133605831114962),(1333,12765561280206010277917),(1334,1058470720626352294),(1335,1292563883072307222),(1336,73450951463264434129682638),(1337,133605830852786),(1338,127008761110697),(1339,12987052816778052313120),(1340,1873550777474809888),(1341,11806208971389683367961),(1342,10671570977),(1343,1585381974309830688),(1344,1589839395724034140),(1345,128656686366774),(1346,109962371203209),(1347,87421510402081),(1348,309514329630174497402702397472),(1349,118761685926067),(1350,1589839395187032124),(1351,32040297801471359153422342),(1352,129207784562893),(1353,134156727500883),(1354,134156726722611),(1355,8966176092744169717970),(1356,4612122915974116933661),(1357,10551929453568162258970),(1358,2515308503280075497729613917339700),(1359,1589819052812550166),(1360,116010826260658),(1361,7859258829188887683222),(1362,1044962122311065769),(1363,8560329705974331457736),(1364,819723859510845494),(1365,73450582312183786861117594),(1366,13892198475),(1367,1711502556964552764),(1368,12765561280205473407007),(1369,819690870134980633),(1370,133605160050838),(1371,15772278989),(1372,128655074705455),(1373,7748434238013682426006),(1374,127000640020519),(1375,133603012305055),(1376,100615380738099),(1377,6715330998190666883126),(1378,10738720921),(1379,10671595673),(1380,14765744330),(1381,37783396492986990186684445),(1382,299616249518986732073845473305),(1383,36573843403009611417452576),(1384,309521584070549411513952895005),(1385,12618009843415447429145),(1386,13318999627365622546498),(1387,269902968788159846498022473772),(1388,269902968788159846498022473789),(1389,1765468785135386664),(1390,259998239548003133278107533346),(1391,13651113095330674655303),(1392,14020088512500852293692),(1393,581896503633272400235494875222),(1394,113652309244507546731610189),(1395,32947139645564276338409478),(1396,1878069771875745852),(1397,120410079993883),(1398,10552235715936553009183),(1399,118761685434451),(1400,1058459723698135185),(1401,3039579),(1402,29319845722916825407553565),(1403,1044962121573015718),(1404,113652309244507546731610184),(1405,101167351980187),(1406,972895731106177177),(1407,11806353092076122865689),(1408,14497276102),(1409,777500098112323837167787278395),(1410,1783485382936592428),(1411,127008761372873),(1412,1094503917571203273),(1413,1058448728716075162),(1414,824258249557745814),(1415,1094504467595583690),(1416,2028448958170856153064497570111494),(1417,846853145309220565352855535686),(1418,73450914529234535154409520),(1419,1094477526137757862),(1420,1441253589946695712),(1421,916177787583101432530488442964),(1422,297140974714950986839901093940),(1423,1026942225773822109),(1424,87421711761553),(1425,11745411217),(1426,120960977617053),(1427,1414215499172503594),(1428,126457663111222),(1429,129207784661197),(1430,37782916796570231252451357),(1431,10201276503),(1432,1026942225639629000),(1433,11806479192865622130720),(1434,11806479192865622065184),(1435,12617998506),(1436,3579060207452397232153),(1437,102816619479190),(1438,10671538209),(1439,1558357077607989274),(1440,14020088505352482938909),(1441,133605831172274),(1442,10551785325185745502233),(1443,8412701700842472407194),(1444,1094478076094898330),(1445,1396214294534086694),(1446,16376553698),(1447,103366643851421),(1448,8523422702080295076047),(1449,129207314809039),(1450,1044962122311327951),(1451,1058466323519676623),(1452,120960977592525),(1453,1058470170803519662),(1454,11812593707),(1455,262473514573395310948597170186),(1456,1103511116020621519),(1457,569488992394374353920775962668),(1458,1058472920723677391),(1459,8412701696994047139994),(1460,118761685901513),(1461,11585348008035310067738),(1462,133605160050871),(1463,8966176086144348250290),(1464,129206509478033),(1465,8670996651920655450257),(1466,14564376781),(1467,9003105598140983894171),(1468,1058460275534569670),(1469,125358554341578),(1470,122105197422654854925770786),(1471,940929335145896711482962829362),(1472,114856513089485460734705724),(1473,123615100291544634567647238),(1474,11806479223652350337056),(1475,117269494144196338226946082),(1476,37781330205425513064038426),(1477,102816485294234),(1478,126456052441258),(1479,819754099772031030),(1480,13651153631026661310546),(1481,94908794393544593559216170),(1482,113813011112134),(1483,133605831155925),(1484,114852565094406981989965883),(1485,571996609764109550677930729494),(1486,927841588460568607),(1487,11745443985),(1488,1058449279075868826),(1489,1094503917571219669),(1490,13872514559911175979096),(1491,12214255646),(1492,10671571097),(1493,14698143897),(1494,12987070831177367224400),(1495,3911061066183835140102),(1496,57128423418805974448898184),(1497,124807925784691),(1498,69823878784448976383066262),(1499,941365585442832528),(1500,14698602655),(1501,19647258443765338347929626),(1502,103915862720668),(1503,37783211921949166131413024),(1504,1026941125456904346),(1505,1035946125889749142),(1506,1035948325248549014),(1507,1094498968963571890),(1508,11745443889),(1509,11806704430571753766944),(1510,1040432681274695830),(1511,1040455772025569454),(1512,20106703344301109676547727708534161414),(1513,118208238706845),(1514,1040455773166624934),(1515,8523413693780991590574),(1516,544759813427198308464242081834),(1517,129204025663563),(1518,11437499272096421175334),(1519,125908511481958),(1520,128107534688406),(1521,19647258430258388293517350),(1522,113259362123823),(1523,118210788769881),(1524,7933054830278253674646),(1525,96718677547955175890878481),(1526,14698569887),(1527,127005942538415),(1528,12349530278),(1529,725166961449500688),(1530,16376553623),(1531,11585118260682304167978),(1532,12349530271),(1533,128108541427911),(1534,74051170959814380025741344),(1535,113260301647919),(1536,12617969311018801094687),(1537,702630267789516861),(1538,134156727582907),(1539,7600896314770914394139),(1540,12987070831177165439005),(1541,129207784284330),(1542,113261375897744),(1543,113260301385775),(1544,1346612574749278214),(1545,4685796232025761027240344176271446),(1546,810742502202261534),(1547,8412557569709665771688),(1548,6899893027719043416128),(1549,98967590600768),(1550,133605830893746),(1551,13688047119174080364604),(1552,12416573609),(1553,12550660246),(1554,12550660249),(1555,100616455323807),(1556,7933045809333962793113),(1557,36574286124867380446691360),(1558,102816082665626),(1559,120410080772283),(1560,1040455773099507878),(1561,127007083249801),(1562,1094503917571063974),(1563,1094503917638443174),(1564,102816753819818),(1565,120406858768467),(1566,101716571013289),(1567,119857237205085),(1568,87421577068602),(1569,702645111263797276),(1570,981868288160776281),(1571,837755298839748666),(1572,1094501167718318230),(1573,309521584070576447957808644128),(1574,37782510941183411468107802),(1575,1089984367642452046),(1576,73450914556265487358607560),(1577,1058470170803527855),(1578,7708172377343631389729685710012442),(1579,5829855740962542395422),(1580,129207784300717),(1581,71032878431554702776066216),(1582,959381633421082768),(1583,65289410570967669760229521),(1584,8966144564796388343986),(1585,1026937277300441233),(1586,990912328639144093),(1587,8043492053604476100638),(1588,129206509478086),(1589,1094503917571219657),(1590,14362542169),(1591,1089954680358510679),(1592,1094503367748239538),(1593,96768768655403),(1594,1058472916629209118),(1595,128657491878089),(1596,103366643630231),(1597,115459191160925),(1598,109412682432649),(1599,129758144315435),(1600,1058471271456170138),(1601,927820696397815889),(1602,11812593703),(1603,100616052662429),(1604,133602945056918),(1605,133602945056927),(1606,1053968771273375951),(1607,515045625596097268704669745178),(1608,702614872478982169),(1609,7674638263316085186705),(1610,8707921672960638042284),(1611,114852565094406981989916701),(1612,98967590600824),(1613,1089988765688963158),(1614,12550791341),(1615,1058442681200779430),(1616,103366643826839),(1617,968375087236792473),(1618,1094498966815842487),(1619,1089970077414260853),(1620,124806650757288),(1621,8412557571359201657000),(1622,981870489063325789),(1623,1099011914909573335),(1624,8929282591400865906855),(1625,102816283967639),(1626,102815746203699),(1627,103367622207080622914215958),(1628,100617126535337),(1629,118209849516210),(1630,1040432681274720431),(1631,69823878640316744065187990),(1632,1040418382992457758),(1633,8523364137141049614495),(1634,11437499272096421175318),(1635,8375664084311025746090),(1636,1053941280395296874),(1637,927840490828922958),(1638,15705358383),(1639,981870484633411611),(1640,3039519),(1641,1035927981665935528),(1642,96768767647783),(1643,963870386016215063),(1644,711654509138894875),(1645,6862891406993494630427),(1646,12987052816778924785689),(1647,98967590600800),(1648,1035926881885814886),(1649,8966144560948835467414),(1650,1094495120404390089),(1651,11437373169657520111647),(1652,129205167055017),(1653,1094494020557021362),(1654,1062978719374221482),(1655,1062977069301235857),(1656,11806208974138932191257),(1657,129207784317098),(1658,777516413555760094553181634604),(1659,134156727550135),(1660,15705161775),(1661,1099011913835569335),(1662,14497276083),(1663,27808651491857247890653210),(1664,46528578015425499835378633176240037896),(1665,1666447868389384290),(1666,1058472918575931567),(1667,8670933581732514545725),(1668,1414224295198343194),(1669,11806461196059701379097),(1670,122408351372412926619615298),(1671,470989846495591896272221724942174348124246),(1672,133605428519099),(1673,8966081458869086429270),(1674,129207784300714),(1675,129207784399023),(1676,581900130668931617958685843517),(1677,963823652343128097),(1678,4237620745673510378561482804461799869917085756),(1679,7896048690010092216353),(1680,792346307286115673470891655216),(1681,73450766901223912515485753),(1682,123315045737123898500644930),(1683,64684431233375687139663933),(1684,127008761110703),(1685,129207382008015),(1686,7708231831411107351185989585829920),(1687,7708093149183220531671731089883195),(1688,57491423260008244302139953962296098888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa34149827517e9 0x8bc115892b0492 0x34b458a8d1d042e 0x1894492862911ca) (w 0xba459a862312fe 0x1f2c4038d1b102a 0x201407387449a3b 0x36c5fa83f50256)) (q (w 0x155453683b09a67 0x8bc0ca4a6d842e 0x155c6898a7e9a6b 0x34d440a88070a9a) (w 0x259c2928d1d14da 0x23946968b15096a 0x25fc31289250c52 0x20541748b350c46))) (q (q (w 0x15363e588071a36 0xde4536c3e916f5 0x11e423f88051606 0x15342cd859f0aea) (w 0x34b458a84b512ce 0x18544bf892511ca 0x2cd431186250c52 0x346c40a880b05d2)) (q (w 0x20122a6c7cb100e 0x14841b583791a62 0x29fe40485250716 0x341c687854b1279) (w 0x114c53f859f05c2 0x2b8c25284a7089e 0x346c409881512ce 0x23940e687cb100e)))) (q (q (q (w 0x189431488f1124a 0x346c25a88b10c46 0x15343d987cb100e 0x1ecc0e68d150ab2) (w 0x32d469648b18a9a 0x25fc49288e5119a 0x188c31286291202 0x63c3cc891d1a42)) (q (w 0x201c68d881302fa 0x15343d981cd0f96 0x12e445788151162 0x29fe458854d0f66) (w 0x1494574cae90c49 0x29fc68c851d0622 0x1ecc0e688b11936 0x20544038d1b0a9a))) (q (q (w 0x20322a6c8130f96 0x1df425a88b18a82 0x150c3f84a7f8a9a 0x2c5653f8b1496f7) (w 0x32d62a688b10ef9 0x6e419682571421 0x29cc0b881909a1f 0x343c0be8281046e)) (q (w 0x15344058a911452 0x348431189010f32 0x2c543d98a29123a 0x205440387cb14fe) (w 0x15343be8b7b196a 0x24944728d2c8323 0x188c312862912fe 0x1f2c1748b3514ff))))) (q (q (q (q (w 0x1a745f14b15902a 0x2c5433d829f047a 0x1f2c40384b105d2 0x20444098c9b0a02) (w 0x14b234ec8150322 0x129c2cc868d0716 0x18ac47286bd0c0a 0x205435286a312fe)) (q (w 0x201c3e58d1f0a02 0x158c11b8d268a5b 0x2b8c47782f50a5a 0x1ecc68f85430fe2) (w 0x6444088c9b0d3a 0x201c258854d0efa 0x64640987cb102a 0x14b640785391019))) (q (q (w 0x34cc2b8454d8322 0x2054174859d0aea 0x20544038d130f96 0x6ec16682c9046e) (w 0x181640a87cb05d2 0x141c2b88d330599 0x344c2ce859f0aea 0x20543e582e9100e)) (q (w 0x344c11b8b7e8d1b 0x1f2c40a88070d1a 0x188c3128615124a 0x203c4038d1b166a) (w 0x1ecc40a87cb0322 0x11cc06d8b888d1b 0x166c40283d50a0e 0x249423c847f0ac2)))) (q (q (q (w 0x188c31288ef12fe 0x1a3459a88111936 0x12c43d982e91a36 0x203c40987cb100e) (w 0x2012346c8150322 0xf7c2b8846507ea 0x114c2ba85270a0a 0x24e42ce859f089e)) (q (w 0x204c4048d131a4e 0x201c3e58d1f102a 0x23c449282570ab2 0x348c69086230c4a) (w 0x64440787cb100e 0x140c2a6868d102a 0x203a1efc191101e 0x20122a6c1910a72))) (q (q (w 0x23bc23c847f13ae 0x347c40988151a4e 0xf5411b88070f96 0x1a3425885610ac6) (w 0xf7c4098c9b1022 0xa545f7891c87bf 0xf7c352862b1a42 0x203440387cb102a)) (q (w 0xa544dc43df8a9a 0xf7c281454d831e 0x2b5a0c8c191101e 0x129c2be838b0782) (w 0x1894492859d0b3e 0x22621efc62911ca 0x11fc402837914da 0x2054403880b08f2)))))) (q (q (q (q (q (w 0xa54453891c8a07 0x19341ef8701061e 0x2bc436f82230a06 0x204c40487e1101e) (w 0x346c40a82e90436 0x8521efc7cb100e 0x189430a89250c0a 0x14e4406866d0c46)) (q (w 0x1ecc174821b07be 0x1f2c4038d1b102a 0x18544928d2e87bf 0x181625a86230c4a) (w 0xc3c2f582491239 0x316422f892b0c0a 0x259c29d880f096a 0x1ecc17483df0fe2))) (q (q (w 0x1f2c4038d1b102a 0xba453f43df8322 0x316a2f5c8150f96 0x294148828f0312) (w 0x88c2d88635099a 0xe7457886df044a 0x1f2c3b1880b1012 0x181610d880f03fa)) (q (w 0x1c04302894312cd 0xc3c6858295123a 0x204c40785eb170a 0x205417481910436) (w 0x18163e588071a36 0x11fc2838b931009 0x16742cd83d508f2 0x18544bf89250ac2)))) (q (q (q (w 0x201c25886230c4a 0x204440a87cb05d2 0x203433688131936 0x64410d86050a72) (w 0x201c68d881505d2 0xf7e3d983df0f96 0x140c1b58379142d 0x20343f884b516b6)) (q (w 0x15042a18201101e 0x20543d982e90a7a 0x1f2c3be82210dbe 0x1f2c68d88068a07) (w 0x6441ef85028c0b 0x25fc4fd867a8a07 0x201c25886230bd6 0xb222f5c8130f96))) (q (q (w 0xa3a336c56312fa 0x24743368237014a 0x1c04302830f052a 0x80440785eb1a16) (w 0xba440384b10a7a 0xf7c3be88150f66 0x326c40887cb0322 0x203a1efc8130a06)) (q (w 0xf7c0c8821b1396 0x190c11283c28a07 0x114c31c86330b62 0x15fc2be81e30a4e) (w 0x261c2cf84a7094a 0x18a44728625124a 0x20346918d13061e 0x1f8428185390a76))))) (q (q (q (q (w 0x204c40a87631012 0x1f2c1ef8d1f0322 0xce46304503900e 0x28a45488bcf04ae) (w 0x203c40687f1096a 0x1df429e85410a86 0x95c69345eb9016 0x17ac28187cb102a)) (q (w 0x86c4e5450387be 0x18161e68b528bd7 0xc3c14a896d1239 0x203c53f8d0b0e02) (w 0x201c1ef8d1f0a06 0x1e62336c8130f96 0x8dc1288563131a 0x326c25882051a4e))) (q (q (w 0xc2428188111026 0x341c3be83df102a 0x644407821b0cda 0x25fc1b4466d8f96) (w 0x113c229847f091a 0xc3c3c289870c46 0x20344a1877c86d3 0xda448e85390a7a)) (q (w 0x86c25888090fc2 0x1f2c1ef8d1f0322 0x20444098c9b100e 0xda633688150a06) (w 0x14f44068c130ef9 0xb8417b87230a72 0x19b428084bb06d2 0x64410d83df0a06)))) (q (q (q (w 0x27ca0c8c7cb102a 0x30e415f4369831e 0x146423b43df987a 0x140e07185a08963) (w 0x14822f2c5e51609 0x159a336c52f06ea 0x14bc67643dd87ba 0x194604786508cf7)) (q (w 0x142e2cf850b08d1 0x1a36492894518a9 0x2daa34ec18b042d 0x5f446646df8b6e) (w 0x1d8e04c85a08e03 0x102c003834b0c5d 0x129c2ce838d0046 0x4340858121094a))) (q (q (w 0x17542ef88e50d7a 0x1244165861b0c2a 0x23aa011c2f101ba 0x33a1c6c0e708fe) (w 0x9dc3bec0d31356 0x1204535479984e2 0x17be2f785a89013 0x2772405c15314c9)) (q (w 0xa12477c6230c2a 0x185c4ee491d990a 0xa840bf8280931b 0x16a431684ae82ff) (w 0x12bc2bd85629357 0x16b24dcc67502da 0x1d124fdc04f0096 0x27ec0b64a1799ae))))))) (q (q (q (q (q (q (w 0x11fc073868c94db 0x148253fc0e71216 0x7d42904ae38392 0xf3c63141f583d6) (w 0x25764ae82c895e3 0x185443788c10595 0x39c18886230bb2 0x2a960da8aa49183)) (q (w 0x16342c884030b05 0x2c560458116960b 0x2dae13582710519 0x2fc25a1c2551685) (w 0xd840684b7b8312 0x1cc42bb873496ff 0x214429d87fe9727 0x304e14f871897c7))) (q (q (w 0x208a301c6030485 0x163a61cc85b08fe 0x1656356830f0b2a 0x2d7a4e2c2211389) (w 0x7b41834c55805e 0x3b262dc2db05be 0x167a076c5a70b9e 0xa5c5be86370716)) (q (w 0xc5418c843098c3 0x321610b801a98c7 0x80e10d817d0406 0xc4a301c1650c05) (w 0x29bc54d4c9b844a 0x11fc2ce4a6f813a 0x33b617b8720996b 0x150c42a81cd0f1d)))) (q (q (q (w 0xd44aa478f8a76 0x245c600403592ae 0x11141dd8a3a9a0f 0x150c3fa43318662) (w 0x344e4ba859c9a1f 0x7a68ac0450ddd 0x11c375436786ce 0x150c2a087fa9a33)) (q (w 0x11fc1de87f29a37 0x21fa68ec4a50952 0xc7439d4d1f88fe 0x26d455986f6863b) (w 0x26d44f786fa9567 0x335c04b86f293df 0x14ec3854d218842 0x280e50186d89a47))) (q (q (w 0x1baa693c22d1971 0x11436c4d2d808a 0x12045114d2f8e7e 0x16942e24895912a) (w 0x25ac41f40a18142 0x25ae41f817a8b8b 0x288e376829f0da9 0x34c6188830f0442)) (q (w 0x34ce377847f0dc1 0x18e2633cc670ead 0x2672245c48f0916 0x14c39e448f823a) (w 0x33043a74d358f62 0x1fcc07087209983 0x34e60c68bf09a6f 0x39c103820b1711))))) (q (q (q (q (w 0x130c25f858a9a77 0x201404e879a9a7b 0x16741c58ad89a7f 0x241c6734ad98b32) (w 0x324e1198c929a83 0x4fc6a1cd410625 0x351e50d8d249a8b 0x5ea6a4c4910e61)) (q (w 0xf34649426f84de 0x353607387909a97 0x4526a7c03b0229 0x214a6a8c495011a) (w 0xe0c62a41c18382 0xad41248ca298ab 0x72c29881fa9aa7 0x173c07541fb8072))) (q (q (w 0x54436740eb8b4e 0x111c2c845a78292 0x106c06845cf853e 0xbfc60a46cf8826) (w 0xbfc6654d558602 0x304c3994d578e42 0x1e5c14f88009827 0x2e3c14f8c989ab3)) (q (w 0x23604680d2971f 0x356e11e83db0acd 0x357642a847f103d 0x7de18181f70229) (w 0xaca074c0e90b59 0xf5c31742b39252 0x24a6099871c87af 0x11aa6afc4810e39)))) (q (q (q (w 0x5ea1b7c0e506de 0x11437441eb83d6 0x1176206845c9ac3 0x1d5a6b1c1331481) (w 0x22526b2c6ef008e 0x4e437d48958266 0x53c3794d67827e 0x4cc3784d69827e)) (q (w 0x50c3894d6b8272 0x20020a1cd6b0de6 0x5ea6b5c6ff08aa 0x11543e14d6d9036) (w 0x1bb422a86cc9adf 0x12942538d6b077a 0x1c4422a885a9ae3 0x35be6b786f89ae7))) (q (q (w 0x200a6bac4910e65 0x320a6bbc7210922 0x35e625484a508fe 0x35ee6b8847f1ae5) (w 0x35e26bacd7510b5 0x5343794d799af6 0x4e43664d7b827a 0x1f226bdcd7b0da2)) (q (w 0x244c4374d7d80a6 0x11fc1854d7f8e72 0x213c3b487e71096 0x311468e4d81903a) (w 0x35c46bc8d33104a 0x35c6273843c9a3b 0x35e63e280e71049 0x11826c1c3970931)))))) (q (q (q (q (q (w 0x352442c4d8586ca 0x1ffc1de86ea9a93 0x362619e843a9b0f 0x10e421e835708c1) (w 0x311e62387b49b17 0x1d3a6c6c5430e85 0x37c3da4d8f8a82 0x364e0d282ae9b23)) (q (w 0x237a516c0a51459 0x365e2488d9585e2 0x1c226ccc37916b5 0x11c3764d9b8a82) (w 0x21bc3924d9d9002 0x1cac0bd4d9f9482 0x15042a18d809b43 0x369617f8b4e9b47))) (q (q (w 0x3282690c27d1a41 0x9145554ca180e6 0x2dbe12b8b6e9557 0x7ea3ccc1710f31) (w 0x130456b41fb8466 0x1aae12b86aa95af 0x8a2f2c4c10bc9 0x5944cd40238266)) (q (w 0x266e25a856c8267 0x135a0fdc30103f5 0xc9462e44d78292 0x369e0f8817a98bb) (w 0xb2a441c0e11105 0x14226d4c65f0b6e 0x1f82284c9450d3e 0x38440e4dab98c6)))) (q (q (q (w 0x111c3db4dad8e5a 0x2b2c39347b38f66 0x36be02386ee9597 0x213a11fc001047d) (w 0x212a6d8c8550a72 0x1fd26d9c8510a72 0x200a6dac82b0a7e 0x12445c94db78a7e)) (q (w 0x168a6dcc59f0b36 0x2b2228bc2150a2e 0x20526ddc59f08f2 0x1ef240ac833088e) (w 0x1cba6dec7bf0a72 0x207a6dfc72d0a72 0x1eda6e0c81d0a72 0x1c9a567c7c3159e))) (q (q (w 0x6241084dc3825e 0x371602386e88423 0x1c9a6e3c47f1039 0x2a545354dc99886) (w 0x29ae30a88f10596 0x2bba54ac0dd0595 0x121c64b4aef887e 0x372e29d87fa992f)) (q (w 0x337a6dbcdb7109d 0x37364958c99088e 0xf546e7c4791131 0x374e3d987c29ba3) (w 0x1ec46eac0470dad 0x376624088229baf 0x32ea6edc17d13e5 0x14f400d4ddd84a2))))) (q (q (q (q (w 0x378612a8cba9bbf 0x1b062ee84d30d81 0x1cfa6f1c0b31275 0x1b626f2cd671ad2) (w 0x2aac5394de7829a 0x64c5094aab896e 0x55444d419384a6 0x37a60598a0e9137)) (q (w 0x25643384deb84a2 0x4ac14a80ef187e 0x32d2338c0b517f2 0xa4a6f6c47f063e) (w 0xf2c1d74def80f6 0xf2e12882da875f 0x11ca6f8c0ad0321 0x11e43444df38d32))) (q (q (w 0x1a2623b847507aa 0x24ea6f3cde70df5 0x11540c886fb015a 0x33a6fac43f088e) (w 0x6426fbc08502b2 0x37e621f84470872 0x283a494c9290e7d 0x2d7a6fdc07700e2)) (q (w 0xffe234846707fe 0xb7a5afc89d1209 0x37fe0e68dfd84a2 0x11ac19788f1020d) (w 0x41e2d1836b068a 0x1c4a1a2cd5f0f99 0x24a64948149027e 0x357e3e4813f0e85)))) (q (q (q (w 0x38063ea813f0e9d 0x24a2701c0710251 0x1b7c3374e0581ea 0x1b0433946df8436) (w 0xac5e84673944e 0x21bc2348591000e 0xb8c2f088f110ea 0x19bc332866905ca)) (q (w 0xab407384a50c9a 0x11ac2af84de8d83 0x6ec1b5832f059e 0xedc10a83b10766) (w 0xc4c254821b0406 0x16dc478867911ca 0x1adc35686b50c56 0x173468044df8b22))) (q (q (w 0x12a4442866f0af6 0x16bc02080150786 0x18e432185bb0b82 0x13d431985e90642) (w 0x21bc00384df09ee 0x11ec23e82ad01ce 0x2da419640158d82 0xf2a1e1c53510fa)) (q (w 0x32415f44df85c2 0xa4c03e818904e6 0x9541f98de116da 0x14e43eb455f8166) (w 0x18ce0a986108b77 0x1dfa321cccd0035 0x14e43a846798a82 0x16ee2dd87d48eff)))))))) (q (q (q (q (q (q (q (w 0x5960b281670acd 0xed43fe85390ff5 0x1194197836b074a 0x199448b88f10f02) (w 0x36c20b3c3db094a 0x14b4223816708fe 0x346c00d41679b66 0x2da62a0881c874b)) (q (w 0x36025e8c4471021 0x150c29e880d088e 0x360600d8deb0a82 0x381e6c08dff02cd) (w 0x36c46d9847f1895 0x137e26f830e9897 0x129c41c87e915b1 0x36cc23f85770a12))) (q (q (w 0x18a449288e51b62 0xf542dd84df0c4a 0x10fc22784530872 0x377414a80b31896) (w 0x137e6c08dff1c0e 0x94c16f81cd1555 0x2aae2a0884e8a13 0x6442ba84471bda)) (q (w 0x64c6f5801b17ea 0x94c16d82e10a12 0x19e440e44df89be 0x37026c0c4df0cf3) (w 0x137e26f8d811bfe 0x1ef264dc2ab1935 0x87c4ae4d818a82 0x2cd4187821d0402)))) (q (q (q (w 0x1f5431585b705d2 0x12942a0866f106a 0x14fc3d84e0788fe 0x8bc65c4e098f7a) (w 0x382e29f86fe9973 0x37b26d1c4471b45 0x383e2bb8e0d85d2 0x1ef44258e11909e)) (q (w 0x384e00d85410faa 0x384c05986991bf1 0x137c00d8da30322 0x213a321c6430a02) (w 0x9f42a087bd1c0e 0x6442ac84470036 0x9546f4864309be 0x383c6d846438c86))) (q (q (w 0x368e07381068d33 0x21d43c084d30b15 0x12943328669122e 0x1f043e2857708fe) (w 0x1f226f4c4470f7a 0x381e4018c4f1c1a 0x39c4bf89a50ac1 0x38362528a530cca)) (q (w 0x38346d1cda318cd 0x129226cc3db09b2 0x1e0448b86651b46 0x14fc70389c109b2) (w 0x6441ed8de9088e 0x38443ea44d989be 0x6446f4844709b2 0xe1c5d744d989be))))) (q (q (q (q (w 0x21bc04d8ab10b3e 0x1d4c2f088f1124a 0x270433786650cce 0x14fc23f82e9094a) (w 0x1f64425876d10b2 0x14042238de909b2 0x136626f819102ce 0x163c26782950d0d)) (q (w 0x25fc43a84cf8b16 0x1294343c6650cd2 0x1f145d7c47f0aee 0x16ea6d1c7bd0f82) (w 0xac05046998d32 0x2ac4360886f000e 0x26943ee87710fde 0x9f44e086870aee))) (q (q (w 0x19bc2f080b30842 0x21d469e866511e2 0x213a050c4a50cd2 0x249405087d51732) (w 0x2cc6d184a50cce 0xf0c4dd86ca8143 0x211400a87110a6a 0x563f78771108e)) (q (w 0xab41728b630b21 0xf0c2ae87110596 0x211c1b5837508d6 0x133c1db83b10fde) (w 0x1a7c43a86650952 0x17742ec8617128a 0x319c07380150bb6 0x1f7429f8e071382)))) (q (q (q (w 0x120423e847f109e 0x2cc6d186990142 0x133e54883c28143 0x11fc32687ff0e1a) (w 0x36cc42c82e90a7e 0x2843ec884b107e 0x136405984b91b46 0x155a050c4df0c86)) (q (w 0x1efc2de822b0a62 0x35bc46a8539056a 0x2efa2dec7bb0f7a 0x16ec343c47f0aee) (w 0x147c60d46999b62 0x1bec3e482b50786 0x3164497451f8fa6 0x147c3438d73056a))) (q (q (w 0x213a28fc29508aa 0x147c29f87d50d0e 0x147e14a84b90d32 0x189411589251701) (w 0xba415a830f12d6 0x216438688d508fe 0x115428f87d9107e 0xa54059843f0876)) (q (w 0x32ec0c486210b7a 0x10ec1f3807b1bde 0x2cc050843f1bf2 0x28632184df09b2) (w 0x2945fa85d10df1 0x15d4549842889b3 0xa54567858f09a6 0x245c43a84d9051e)))))) (q (q (q (q (q (w 0x64425286650cd2 0x1f1412a855f08fe 0x168a26cc7ad0f7a 0x23c4558851f86d6) (w 0x12944e086650e7e 0x1f7429f847f0f92 0x2c6467b45bd8faa 0x37b433785750c56)) (q (w 0x174623f82e9094a 0x1f42b8808911a5 0x1c441ea80a5114e 0x211412a86c114a6) (w 0x39c2e887ef0ee2 0x19ce15686728113 0x21403e83d5020d 0x25d43398711014a))) (q (q (w 0x27043ab80e70112 0x64429f85d11006 0x137c26c82550b7a 0x213a044c6430142) (w 0x13642de80890ba2 0x111c26f86430142 0x190c050855f0322 0x28611782108113)) (q (w 0x8461238b7b02f5 0x34c06a8159003d 0x6241fb8325081a 0x214108828b00fa) (w 0x1c0c052864912ea 0xba43c28295055a 0x206c3e688250aee 0x64422388210f6a)))) (q (q (q (w 0x2da400d8dc118b2 0xfde25c84df0112 0x1e1414a8211051d 0xba441080b31036) (w 0x8463e687b5104a 0x1fcc10884cf1889 0x19e46e0853f18b2 0x207440d84b907ee)) (q (w 0x1c0a108c4df0112 0xfde14a82ad114e 0x16441ea84d30851 0x15d448b88750ae2) (w 0xc3c48286230c4e 0x2094174825507ee 0x20743e68191088e 0x157c33c43f78f6a))) (q (q (w 0x137c044821107ee 0x37fc2a087768113 0x1e12108c7d50b76 0x36cc1288075113a) (w 0xf2c170821108e6 0x15dc6d942118112 0xb8410884790c92 0x37ca108cdb10796)) (q (w 0xfde2bb864908f2 0xfdc206c5411095 0xf2c1708aab0036 0x2241088dff0036) (w 0x36cc46f8db08423 0x133e6f1852c87ef 0x844223843f0112 0x37ac22388b089b3))))) (q (q (q (q (w 0x13646ff82110036 0x13662a087d48423 0x64226fc2e911bd 0x16f621f84471bc6) (w 0x11d4292847914b5 0x1f241bc86438a36 0x15dc3ea85bb0a7e 0x12e43ec8df50fba)) (q (w 0x19e603d8aa08ce7 0x1e1423c829508e6 0x36f417483f70d0f 0x1b5a1fbcdb11b66) (w 0x1a1c46f4699877a 0x190c1bc8e0905d2 0xc7c6dd46438aee 0x146c23a852508f2))) (q (q (w 0xba429f87ff06f2 0x12e432187c11096 0x200a18fc67307ee 0x213c423853f1902) (w 0x84433983f7063e 0x84604485bd0112 0xc7e1ab835b01a9 0x22410883f508e5)) (q (w 0xde41fa847687ef 0x15042a18ccd0ff6 0x190e04482110036 0x2afc2b8841911a5) (w 0x86c59a467384aa 0x134c1d487fa8d0f 0x157c2178966913b 0xde4147808f113a)))) (q (q (q (w 0x106425b858b11a6 0x9542b885730aea 0x1994334891710ea 0x22423b8479094a) (w 0x212244ec0890b7a 0xfd444e48b19b96 0x22410883f70c86 0x8464dd83ac8113)) (q (w 0x312c0b382951975 0x59e04480771b82 0xeb603880791bf1 0x1c720b3c08902ce) (w 0x27c21fbc7dd0922 0x16ec6df857712b2 0x3dc6d98db11b7a 0x111c26746438202))) (q (q (w 0x2240b38643087e 0x133e68b8dea82cf 0x2032321c3db1899 0x1f9c40e884b0616) (w 0x22762a085430ed2 0xb842348db91049 0x147459b836b0a4a 0x227400d81cd0a46)) (q (w 0x199433388f1124a 0x36c07a8c3f094a 0x6a44ec4b90a02 0x1c8c2a08ad10bd6) (w 0x3d43e5880d1022 0x227440a8447100a 0x22425c8167099e 0x17ae22388de899f))))))) (q (q (q (q (q (q (w 0x133e0448101099d 0x190e3ec86430fb9 0xb3415581d91191 0x18ac2db830f0596) (w 0x237c261857f0cde 0xba423f8ded094a 0x41c70348059512 0x213c42c853f07b6)) (q (w 0x36c6f48643100a 0xba45af41078322 0x208441287b50aee 0x9f408386438f9a) (w 0x224267807100ee 0x1f645d787dc820f 0x20146d1489d8faa 0xb945b1480584fa))) (q (q (w 0x342c2c7859108fa 0x1c4443a86230d82 0x5415a85dd0bb2 0xa540c4810502f6) (w 0xa3c14981030eae 0x150400d8c590ce2 0x1dc43f788590f8a 0x2014422884f108e)) (q (w 0x59c25c80db113a 0x41c5e1839d00ee 0x224267807900e2 0x22403b80710c86) (w 0x5604483ad099e 0x1f7438e83f71b29 0x27c2081c7ad0fb2 0x373c324410785ee)))) (q (q (q (w 0x1c6c29f89590e42 0xb32083c1070e5a 0x8c2db88c903b2 0x1d4c3e0866f0556) (w 0x2a6426b87eb0eda 0x15fc2bb82f71812 0x41e08384c31726 0x11e40dd88910949)) (q (w 0x200c1bc88990a46 0x213c3e2853f12b2 0x3f407b8103020e 0x16f425c80db00f2) (w 0x9f40b384cf002a 0x14fc3fe40158112 0x1d3a081c8b10a72 0xc7c1a141078efe))) (q (q (w 0x1dc03888be82cf 0xc7e25b80150112 0xeb603b80790ae5 0x32a2267cdfb0111) (w 0x15c413a818911b2 0x1e41d6828f0526 0x224267807700e2 0x155a00ac015063e)) (q (w 0x53c3664089876e 0x1504700431f82a2 0x5400d8a7d099f 0x190e0968e028b7b) (w 0x6a2dec5bd002a 0x133e00a85bd099e 0x155a2dec8cf0931 0xecc1e1851717f6))))) (q (q (q (q (w 0x1f241e1c3cd16e2 0x8c43e985bb0a7e 0x29f47008de5118e 0x255228bc015099e) (w 0x4fc3a681070786 0x231c1188de50a2e 0xf0e00a8a7d099e 0x169c38e81470db1)) (q (w 0x19c600c83428a2f 0x16ec360c1c9173d 0x352c4aa477f9836 0xad43bf813f182a) (w 0x1c4149828f0312 0x3794463892900ee 0x5409683c30c86 0x4fc3e94015899e))) (q (q (w 0x15043c643c38e9a 0x214a267c015109a 0xba453f46438a72 0x14fc400477f8c2e) (w 0x168c1ed8b3e8f1b 0x150442648059026 0x22460598ce2908f 0x201244ecdff0c85)) (q (w 0x2592402c0e70cba 0x294c0f181a10892 0x2cd4132859f061e 0x39c09f82e908fe) (w 0x18a4363885b0eaa 0xf6c44e87c3100a 0x1d54426827d1026 0x215c26787db1382)))) (q (q (q (w 0xb2a402c0151046 0x18a430d830f1582 0x119c57784a49163 0x11fc458865d11ca) (w 0x1f0c073885b05d2 0x213440280b3113a 0x1f6c4e08755027e 0x1e3400a8823099e)) (q (w 0x229a3c6c015109a 0x1894636830f052a 0x216c174877f0ba2 0x1e34284855f0f86) (w 0x27043aa813f1046 0x133e26780150fb6 0x14261bc8b47143d 0x85c10c81af182d))) (q (q (w 0x17460598bc48abf 0x26ba3c6c3f113ad 0x25f44ee480587aa 0x235606d89dc913b) (w 0x29224b2cd21142d 0x2c455a4967811e 0x27c61fa88c292fb 0x285e17b8577130d)) (q (w 0x1e4a52dc31b151d 0x39c2334a8f93de 0x2a86174864c9527 0x1d22560cc5d1b05) (w 0x4d66bd8705026a 0x1f5a567cd5f0fe9 0x1f32577c82d027e 0x5443744b19827e)))))) (q (q (q (q (q (w 0x2c6658c8746967f 0x1cfa5afcaef0ea1 0x4be38e86fb025e 0x33fa5b1c1370de1) (w 0x1c2a5b4c0e105e2 0x2e6a5c0c7d7029e 0x2444344b998546 0xc9424c4baf99e2)) (q (w 0x54c4704bbf8646 0x2cfe59f882c91c3 0xc7c382814b0dc5 0xc7e67c801a8297) (w 0x1f525e2c53b0fad 0x2f143e44bfb8a7e 0x207c29d87f2978b 0x345e3128b329897))) (q (q (w 0x34863fa8d590efe 0x250a6a5c53b1b89 0x16dc4ae4d5f8462 0x2c6658c88169af7) (w 0x214c3bf829f1a2d 0x348429d882d0f4a 0x33e400d81031286 0x12d41cc85bc9a2f)) (q (w 0x242c2b845bd94e2 0x1b2420784190b6e 0x14941cc859f0932 0x2fec3e4490b88f2) (w 0x1fcc29f881c94e3 0x39c4b78a9297f7 0x18943bf87f492df 0x86c1188b351a96)))) (q (q (q (w 0x345e67c801b1a2e 0x345c567853b15dd 0x1482577c035178a 0x126448581bb0726) (w 0xf5420782e912de 0x2bbc2de86bf14e2 0x2efc23c803501ce 0x16f440e490b92fa)) (q (w 0x1fcc29d853f103e 0x14ec42a490b9216 0x14fc427496f9006 0x200c4b78d178b7a) (w 0x604142490b9216 0x185c53f4d218542 0x2d8e0988b6294ff 0x2bba6c1c6bd1969))) (q (q (w 0x11842de849b158e 0x312c4858bbf0826 0x1dfc53c4aef8b7a 0x2b1c3a18acf0eff) (w 0x29e623c87f50f92 0x365620988e108c1 0x36d44aa8e010efd 0x29e46ca8a710a7e)) (q (w 0x104c230843f08f2 0x242c5df849b17f6 0x2944558477f95de 0x23843ab4a51827e) (w 0x200c42a836d14a2 0x345c41288330fba 0x200c21f847908c2 0x242c2098bbf0936))))) (q (q (q (q (w 0x2e04416436d8efe 0x1c9c09887488eff 0x20b2485c9290f9e 0x48253cc7f50a76) (w 0x29c068490f921e 0xa9c2d44aef810a 0x52c6f387ce9703 0x1fe429d883a9a2f)) (q (w 0x368e55983129b2b 0x1c4a535c0e114d5 0x1d5a6dcc6f30282 0x2d8c6dc48f391e6) (w 0x33b4401412f825e 0x1ec429d87be96c7 0x9361268c1699db 0x4441b6878919d9))) (q (q (w 0x33b2087c49b021e 0x93416d411186da 0xc046ab424d85ba 0x41427e80f5049a) (w 0x332c1178556982f 0x1e2417f83010a6e 0x126c5608c1701ea 0x298c01a8d4b1b2a)) (q (w 0x43e24d810f0222 0x355c29bc53b1991 0xc0417f81050d3a 0x43c11880f50f12) (w 0x1a6a087c49b0222 0x43c18f411184ae 0xc7e07a8b48821f 0x40a24dc0f11309)))) (q (q (q (w 0x3d43c4410f821e 0x43c2de8e08930b 0x150c00d436d86da 0xe641c9893c9583) (w 0x103c20986be982f 0xdb460b83a48d7f 0x43c2de86bf0932 0x4fc3aa410f977e)) (q (w 0x4fc39d436d9062 0x86c48443a58f3a 0x16f662788008933 0x1afe400853b10a5) (w 0x2efe64b89c30d21 0x270e16589c315c1 0x199460bc3a3094d 0x313e1d3846911e2))) (q (q (w 0x266264bc0b30525 0x2f341498295046e 0x85400d4999831e 0x335c4b2873a9993) (w 0x2da62438b6892cb 0x33fa66bc0530035 0x29c55a4d4b81c2 0x244e4898430956b)) (q (w 0x355e39682f10f79 0x36562ed894508cd 0x336e090886f19b5 0x2cda6dcc0450035) (w 0xdcc47f4dc5839a 0x373e4e587c09b97 0x34626f3c8e70951 0x94416b4d198462))))))))) (q (q (q (q (q (q (q (q (w 0x2dee0d78b7a85af 0x18ba1fec3fd0c5d 0xaac42b462f8812 0x37ce1f88a489bd3) (w 0x63427e82b70171 0x379e6f382bc8173 0x20426fac29509ad 0x238c3984dfb9b12)) (q (w 0x4b409f87530292 0x53c3a9870d0146 0x217c06c48e3827e 0x238e47187d881b3) (w 0x19e068885f00cd 0x12637580490f15 0x20ba701c0e71041 0xad44b548e391c6))) (q (q (w 0xd961b280209c0f 0xd761ae8357143d 0x1192706c19b1435 0x1ce43e64e0f88fe) (w 0x40403a837c9c23 0x1f6c00a87ce9c27 0x1f6a70bc9431c2b 0xc0416b4e19802a)) (q (w 0x15dc48c8a0c85af 0x7345c64919996e 0x193c4a28464996f 0x38760c784f09c37) (w 0x29ba70fc55109d5 0x11aa710c23d01ba 0x22742b24e2387b6 0x196632c846a913b)))) (q (q (q (w 0x6a46cc8d902f5 0x23dc54d4e259646 0x38a610c801a9c4f 0x38ae37d80970f25) (w 0x38b60f281df0599 0x16c2547cab3151d 0xf6c2334e2f8446 0x367c66d87b49c63)) (q (w 0x1c144b48bae99b7 0x10926cfc7cf0f3a 0x24221c8c51b0722 0x2eba212c091026e) (w 0x7345e54baf826e 0x2a9c1aa84e89797 0x2a9e6ac87c886ab 0x7124e4c9c9059d))) (q (q (w 0xe14320c3710c82 0x2a4c23581db0062 0x16dc32e82cf0596 0x39c2b386a50d46) (w 0xe1623f84a483b7 0x11a2719c25d0b55 0x68c56e4e358902 0x1c0611b870095bb)) (q (w 0x38de2cf850508d1 0x38e618082ff02f5 0x300466285890ac9 0x244432f860f013a) (w 0x38ee1ed865b0d42 0x2d04166852518fd 0x111431c4c7f85e2 0x1cc5854e3d8882))))) (q (q (q (q (w 0x390622484a89c7f 0x2e0271ac0e11c69 0xc441878223044a 0xefc1e0892c9703) (w 0xecc1ab8b309c87 0x4c434a4e458762 0x21a6434830e9c8f 0x386a67fc2e919fd)) (q (w 0x1cba70dc78107b6 0x1eb2724c855090e 0x1cca725c7c3053e 0x1f3a726c7db0262) (w 0x2c2c00d4d679ace 0x393e2a08539105a 0x185c49288710591 0x2206117888090e3))) (q (q (w 0x3946217890d1989 0x241c5994e53812e 0xfec1f04e55998a 0x10ba1fdc42f0862) (w 0x22844084e578752 0x396e171816c9cb3 0x396272ec29f10ad 0x396641f808f013a)) (q (w 0x1ec262fc15918bd 0x3d40894e5f96a6 0xadc15a8d6c9cc3 0x3996650812a9cc7) (w 0x9141474e6781f6 0x127c23b4245856a 0x8ac0bd449f88ea 0x359e09b8d669cd3)))) (q (q (q (w 0x39ae6f287050e92 0x23b618888ed1969 0x1f64708ce110f95 0x1861e680609cdb) (w 0x1f3a737cc670e91 0xf0c4144c039806 0x39c60e6851c8787 0x39ce0d4899302f5)) (q (w 0x112473ac097085d 0x347e68f87c49cef 0x32d2452c8a50769 0xc0418f4e798aba) (w 0xadc26b8ca90e42 0x377a73dc7c9052a 0x1ff473d8b17031e 0x200c1298a73096a))) (q (q (w 0x1fd440087f1088e 0x63c6ef87fc9cfb 0xad45148b17096a 0x20043fa80151cfa) (w 0xcbc1ea84289cfb 0x231448b8cfb1cff 0x241466586230aea 0xb8418082ff1a16)) (q (w 0x53c1298015063e 0x1bfc15684d70e42 0x1fd43f884471cfa 0x342e3e488031002) (w 0x11fc3f983ef18c9 0xc7c170864d08f2 0x115415684d70e42 0x139c5f34e7d8f92)))))) (q (q (q (q (q (w 0x2b453982931cf6 0x39f437f8d531946 0x200c4008d0b002a 0x18925f3c2530fea) (w 0x208c6ba830f0d1a 0xb8406d80fb1c0a 0xa246ff8b6f0602 0xadc0c984b71952)) (q (w 0x29414a8ca5056a 0x216c3ed8253114e 0x35d44c4873296df 0x3ec07a8e050aea) (w 0x247c25a869b0d56 0x229c0528295194a 0x342e42d87db04a6 0x644636844716de))) (q (q (w 0x342a6a9c43f16da 0x15d413a82bf1856 0x24a467d818d052a 0x1e4149828f187e) (w 0x1c408080f501f6 0x35a45fe492984a6 0x2945fa82950df6 0x63c48f89c1162e)) (q (w 0x2ff65a482e104a6 0x1a6c514c4b51451 0x10f25fec25317fa 0x39ee19e83f30166) (w 0x24a45fe8d0b0e1d 0x2dbc3874bfd9aa6 0xa225b7cbfd002a 0x9140d4817b13b6)))) (q (q (q (w 0x24dc149828f0326 0x2dbc38280a504a6 0x242c4ba8988848b 0x310408085750e4e) (w 0xa5434d86ab01ea 0x247c45f828f096a 0x20cc3828245014a 0x94c1608b6f0f9e)) (q (w 0x282413a8cde848b 0xa3c0c98cfb031a 0x94c03880790526 0x28a42a0882a8327) (w 0x64e00d81930222 0x15d417081371209 0x2bc5fa8ca10e92 0x94c73d891f18da))) (q (q (w 0xa2641882ad016e 0xf7a4edc0711c9d 0x22fc14784b7039a 0x64c144882b13b6) (w 0x9143e780b704a6 0x33dc73982928327 0x24142ba828997ea 0x28545a481ed05c2)) (q (w 0x24dc22a82ad1252 0xa221efc14f04a6 0x2d2450a81ed04a6 0x37b468888228513) (w 0xa244edc5750cc6 0x24dc4948b4905c2 0x53c1ef885b04a6 0x2bc6f28dec87bf))))) (q (q (q (q (w 0x1074688807d0f9a 0x9e42c386630822 0x2d2414482e10aea 0x31b41ef87dd1252) (w 0x2dc12989371cf6 0x276a1efc193048a 0x1e4144441185c2 0x37d4147428999f6)) (q (w 0x104418f8ca10e66 0x2db4636431f84a6 0x24dc144831f087e 0x540a7885b04a6) (w 0x2dc0c983df1c32 0x2bc0944193848a 0x94e09688c7048b 0x1a720c9c19317cd))) (q (q (w 0x75c5364289845e 0xf7e22384a4863f 0x12da208c4c91b4d 0x10765e383ef1ae2) (w 0x359a34ec3d51a0d 0x72c6054929816e 0x28a615a8a2c93b7 0x2e244dc0ef1135)) (q (w 0x58c2f940b9846a 0x17ce25f8adc846b 0xf5a1fec31907f9 0x130c1ff43d78632) (w 0x28b61848c6087ff 0x260a076c02701d9 0x111c615498381e6 0x273e4e7873a94db)))) (q (q (q (w 0xf7a56ec21d0be5 0x1d241878b4991ce 0x80c6734b6f8e7e 0x2ff607e8ce297cf) (w 0x1c9a605c2a31855 0x333c6c84c6181c2 0x11d447c871a99ef 0x23e623184790922)) (q (w 0x341e10f82650bcd 0x50e0a18dc30e09 0x4ba4e3c9c70709 0x1e6a097c12d022e) (w 0x1eaa685c7030122 0x20cc42d87111346 0x7de0fb81169aa7 0x359e37c82ad0f85))) (q (q (w 0x1d0c3f980e70f61 0x16d62da861a9ae3 0x95c2b94d91859e 0x96c3014da787e6) (w 0xdb61b687da84b7 0x1e426e1c9cf0ea9 0x10542c34df59c96 0x393e14f8b329c97)) (q (w 0x37da4f5c9eb0681 0x21f45774df7814e 0x39f623f880295df 0x1f12740c0a700f9) (w 0x3a0e4ac871b05ee 0x39a273ece7d0fe5 0x14fc4264e69845e 0xba44464e859002))))))) (q (q (q (q (q (q (w 0x2a3c73d8e18911b 0x146c20885229d0f 0x3a2629e87d68823 0x3a2e3e980fd1781) (w 0x1f6a1bfc46306fd 0xcbc2178e8d888e 0x199448b837f076a 0x23c096847f094e)) (q (w 0x376c142437f8f96 0x57c547849518ca 0xf5405787931756 0x19943078917085a) (w 0x1f3474684a90cde 0xf144de87cb06fe 0x4ac04789bb079a 0x140400d83b70fa6))) (q (q (w 0x1254239437f825a 0x248c6044ddb81e6 0x2ee43e584491cee 0x1f741bf83b3065e) (w 0x1c721bfc1fd025a 0x1f5c07e837f1bb6 0xdfe1f587cf0df6 0x16ec4efc33913bd)) (q (w 0x1e4c1bf8a25065a 0x49c5d589e91382 0xdfe5f687d301fa 0x8f423588f5059d) (w 0x12b45ad4bb987b6 0x1f5c5dc8d5b06d6 0x1864350801b0a7a 0x2ee63d6823d059e)))) (q (q (q (w 0x2284047820d050d 0x1f543058bb90f96 0xb3c2a089630c32 0x1eb411e87cd0fa6) (w 0x26bc3ee4bb98036 0x1eb411e87db07b6 0x2fb416080ea97db 0x119c3c9809f005e)) (q (w 0x25fc1298e6d08ca 0x4f4332891711e2 0xf3436c84a3028e 0xf6c2108559076e) (w 0x1f6c223830b12c6 0x14f43e6875f0f9e 0x1f1c00d85410a86 0xba411e885881d7))) (q (q (w 0x1d3a09ec2cd059e 0x1b8a0a3c7a3013a 0x145c39387cf028a 0x10e40388472828b) (w 0xeec692425387de 0x8d228bc4a50952 0xb2c164802d03b2 0x1bcc156875497db)) (q (w 0x7861a581e09bb7 0x30520e9c1d31169 0x33a114c229045a 0x1cc03682d1187a) (w 0x85c0c5810680db 0x1b407a8b0b0452 0x1b6096890b002e 0x2140d480d9022d))))) (q (q (q (q (w 0x1943a6821701ea 0x242c0368229002e 0x124a036ce6b025a 0x5c403640d9871e) (w 0x242c6aa8b4e80db 0x327460a41a980da 0x3982036c06d0352 0x39ec63841a9810a)) (q (w 0xeca114c25507e6 0x8f45df422d89ca 0x35c13980d08927 0x37c66c871a81af) (w 0x482139cccf0f6a 0xb9c3e444e59b2a 0x33c43874b4f8e42 0x35343cd4bbf8fb6))) (q (q (w 0x31c6156871c987b 0xc3c25381e10949 0x174c31186650622 0x333e17385db0bb2) (w 0x336641881510dd9 0x247a638cc710de1 0xeb2678c25500e2 0x26dc7234d4d896a)) (q (w 0x116421c49b785ce 0x2e5c5454d5587ca 0xe12545c3e51422 0x27bc57f4d9591ce) (w 0x1bea4f7c70f0fb6 0x2bfe37887050292 0x7e613881f919bd 0x337e3ce8a6f0e91)))) (q (q (q (w 0x39865ab835d0659 0xa14287c50f0f59 0x39ee2f0860f10de 0x39ec33783850fb9) (w 0x24a454787db08aa 0x39ee37d87930122 0xa14662800901d9 0x1adc2f0860f0242)) (q (w 0x1f742bb8c090b1e 0x24a422a875f0f8e 0x331428740ed8122 0x143e048860f050a) (w 0x39ec287866f01d9 0x1bec54787930fb6 0x268c2bb87dc81db 0xd3c317450f8d6e))) (q (q (w 0xa14004804b1cf7 0x173430780c1017e 0x12a425283890a1e 0x11543af87c70fa2) (w 0xa12287c0911252 0x143c337860f041a 0x1bec04880ed0036 0x3b654787930fb6)) (q (w 0x143e3e988a11c31 0x21f422c83750421 0xb326c4cd89067a 0x29244b148939126) (w 0x1e4c1ed87cb141e 0x1f345dc834508ce 0x36c07e80ef01f6 0x1e403b807111e2)))))) (q (q (q (q (q (w 0x1c7417887dc941f 0xf6c28787ca9773 0xbf43e6847f08ce 0x1e4c5dc810501ee) (w 0xb340eb825d047a 0x36c16081cf059e 0x1f3c03888f10c2a 0x21f4076425d8376)) (q (w 0xe0421c8a491bd6 0x11a41ed8a590f96 0x3d43e6834508ce 0x187c12e87ad0202) (w 0x27ec607804b00a6 0x6c507873f009e 0x36c3af87c70fa6 0x1e403881bb11e2))) (q (q (w 0x12e3e785010fb2 0x8f43c9891f1c31 0x12c0e687ad059e 0x1c40dd861501b6) (w 0x12e3e787d900ee 0x231a12eca1d14d1 0xbf6096814514ca 0x1f321a2c1b706cd)) (q (w 0x48443780db1902 0x15921b3c09d0fa6 0x31ac196450f8aee 0xe5c23845659746) (w 0x33941f783d3176e 0x27a45bb85208c3f 0x16ec1f4837916c2 0x6ec11b8d90941f)))) (q (q (q (w 0x14842b880db08f2 0x2d844f4889905fa 0x283c3d685bb06f2 0xbf61f487cf076e) (w 0x283e33785b70591 0xeae58783ab10f5 0x1cfc50880730255 0x292c558851901b6)) (q (w 0x199400d88f1042a 0x11fc2238bad0a82 0x39ac1c64a5986d6 0x116404780b10e7e) (w 0xf943e78437087a 0x29663e78a590f96 0x15d43078b4b0ae1 0x33740a684ab0cde))) (q (q (w 0x85c37d8e8702fa 0x1e4c00d853508fe 0x385426c83e50f9a 0xedc19e84b905fa) (w 0x1f6c3e785490aaa 0x1b643e989bb0fba 0x146c1da82fd879a 0xeac26c44ab8a92)) (q (w 0x3aa1d5c5490a9e 0x3ae3e7846308fe 0x22aa532ce8b1a5d 0x6c1bf88c70096) (w 0x12ac3e5844714ca 0xedc1bc8b470a42 0xf241e687db0f9e 0x1eb2025c5490fa6))))) (q (q (q (q (w 0x6542dd8ce906ce 0x178470c8793042e 0x1f6c22384a90cde 0x17e4294851086cf) (w 0x13a41da84ad06d6 0x1f242d085a50b52 0x10c14c82a1065e 0x339c51d80470082)) (q (w 0x63c0dd8793013a 0x1f4410b821502fa 0x7f43ee875f0f8e 0x1994342866f0c1e) (w 0xedc26684470952 0x11c1b387c88957 0xedc39f88c70956 0x1f6c3e7854f0aaa))) (q (q (w 0x296473643678db2 0x4ac04783430b46 0x1f543e784470842 0x272c3d6837f0f9a) (w 0x36c28f8a4a8957 0xdfc3e685bb0956 0x1f743e989bb0792 0x199447889170842)) (q (w 0xedc3ed84470952 0x12ae53885550f9e 0x5140a68ac70df5 0x1eb20a6c6d90f9e) (w 0x1f3451b8943140e 0x158c1ea83db046e 0x12d43ec85770ac2 0x12a4332897f178a)))) (q (q (q (w 0x10841aa84ad088e 0x146413d451f876e 0x4aa1dac4e7076a 0x1e0404787d9075a) (w 0xed4274832f1476 0xdfc10a87cd042e 0x12a433289170a3e 0xed625583b7088e)) (q (w 0x153c2aa8367029a 0xd9e3ee87db0f9e 0x1f3c2a785550769 0x22f21dac7dd0fb6) (w 0xed61da84ab825a 0x1eb42bb823d1351 0x2f1425a89cb0fb2 0x63c2568793013a))) (q (q (w 0x85c0be8a7106aa 0x1f6c1da873f0a9e 0xf3421085550fba 0x2c7c592435586ce) (w 0x3b43ec436787d6 0x1cc059873f1292 0x247c07643b58162 0x159403b873f0fb2)) (q (w 0x27f449d8bb51186 0x1f3c3e98bc5076a 0x139c50288848a3f 0xed43ec843d0aee) (w 0xdec5e2851b161e 0xf9c37d8a710a3e 0x1f3c2a483b70a6a 0xd543e587dd0fb6)))))))) (q (q (q (q (q (q (q (w 0xf3e1e787d315e2 0xf3c22a85350df5 0x1f6c3e787d315e2 0xfda1e7c3550f96) (w 0xed228fc479164a 0x1c7407b8bb5014e 0x16744e587ad05e2 0x147c2538667124a)) (q (w 0x1f642bb8a7107e2 0x1f745e287d30c3e 0xed61db87cf0fb6 0x8f43c980b3123d) (w 0x1f642bb8563046e 0x1994538897f161e 0x24f425684a70f5a 0x1f341bd839108fe))) (q (q (w 0x1f6c3ee8bc5076a 0x15541e783b70f9e 0xdee1aa87cb0a92 0x10f421b841517e9) (w 0x26ec1f28a8b05fa 0x385c3c942fd8fa6 0x12a433488751346 0xe463e787db08aa)) (q (w 0xe442bb82fd0fb1 0x1f6c1db85350df6 0xdec3e989bb0fba 0xbf62aa83550f96) (w 0x4a20a6c14d118d 0x14d4735437b8162 0x534578837b0723 0xd543e582fd025a)))) (q (q (q (w 0xf344b1414d8fa6 0x12c07587cc85fb 0x14f43eb83ab0fb2 0x12e0a6801b0fba) (w 0x1f4c2a088a10fa9 0x3ae058814d0036 0xd5636c814d1b71 0x1f2c1aa80eb0e7d)) (q (w 0x53400d8a030096 0x11aa025c14d05fa 0x5361ed80eb81ce 0x20aa17ec2491cd1) (w 0x1cb21aac82d0a72 0x10a21d5c84f05ee 0x153c1d943b5888e 0x213435c882a879f))) (q (q (w 0x6d4655451f901a 0x6d626382910526 0x153e599886710dd 0x15563a78d3b1039) (w 0x85a2d2c62b17d5 0x1acc303461f90e6 0x20360808dfc8c0f 0x21ce03a807113d1)) (q (w 0x22ae1cb83990aad 0x242c0a7861115fd 0x2ef45d04611825a 0x2d4c39048c39616) (w 0x30fa49ec72f076e 0x1cba4d4c47908ea 0x14ec3904a039bbe 0x281e70f8216940b))))) (q (q (q (q (w 0x9761d683f504b9 0x28de14a86791825 0x296609681251215 0xeb4399872714da) (w 0x15d41f9872300ea 0x1c7451b807b0ade 0x37b2532c25d12ea 0x296438e84471d06)) (q (w 0x161c54587230e4e 0x95c039824f0e6a 0x29942b685730aea 0x1ccc1d6825d0e4a) (w 0x1c8429f872c84bb 0x2fd420a8d848adb 0x299621b843d014e 0xd9621e80a706c9))) (q (q (w 0x6ae0d580150329 0xd0400f853516e5 0x10da1a0c35b1472 0x29921a0c34106ca) (w 0x144c677436587e6 0x155a21bc25d079a 0x14d44dd832d0a5e 0xd6c4f58437003a)) (q (w 0x6cc0d881b706ca 0x12dc39583f30682 0x7639981ab04ba 0x28120dbc53f0e41) (w 0x12d43978365067a 0x76393825d003a 0x13ba1a0c53d0e2d 0x85c1a2822f18fa)))) (q (q (q (w 0x97425a8a031646 0x6de1d981b686cb 0x85c38b405d80ba 0x17400f85410362) (w 0xd941a1872d117a 0x2f9c189401f803a 0x1c9a02ec62b0c1e 0x1ccc2c781b1888e)) (q (w 0x6cc01043658e46 0x17438c828d014a 0x15d448583650d6e 0x74391807317ea) (w 0x8638e801f0e26 0xd940d9c05d0d6d 0x1c4c38e87231216 0x1c74485805c86cb))) (q (q (w 0x6c460044378e26 0x15c41ea84370caa 0x15d439187130e66 0xf7a1b2c01d06ca) (w 0x1c9c21bca5918f6 0x1ec436860d11ca 0x1c641b2823700ee 0x7c38980211912)) (q (w 0x7e00e87230e66 0x1cb41b0835b036d 0x9ea00fc01f1866 0x25c38986f11756) (w 0x1dc21b4021813a 0xf542ba857117ea 0x2394356842d0b1e 0xa1430689010ca6)))))) (q (q (q (q (q (w 0x1c6429d87210042 0x1c8c223817d031e 0x12d439784e7003a 0x1ccc00f87270356) (w 0x12d4397834104ba 0x1ccc00f87270356 0x304c38e401d84ba 0x7414a8c71114e)) (q (w 0x229c609401d8e66 0x7e399829518e2 0x111c6218ab50321 0x10f2010c733087e) (w 0x29b20dbc3f31152 0x31ec30887230aea 0x33c403a80b317ea 0x5400f8255123e))) (q (q (w 0xd0438e87270e66 0x1ccc00a84b50e5e 0x34200fc72704ba 0x1ac03c80cf19d6) (w 0x53c52c86f100ee 0x1c74393801d025a 0x25d46888e82803b 0x15d4615890508f2)) (q (w 0x1ccc01080790ae2 0x1c7400f8c130e4e 0xd06288872e81a3 0xb641b585190376) (w 0x165c170868508e2 0x2414356847912ea 0x12b4399858f1856 0x304c39a872704ba)))) (q (q (q (w 0x15c42ba871d003e 0x17432a8c0086c3 0x1c944ba8a5286cb 0xd9439144378e4e) (w 0x10dc07f83ef0e26 0x1c7400f8c130e32 0x3421b2c3d501b6 0x8439340d1803a)) (q (w 0xdac28c8340886f 0x239425285931352 0x241431186290d0a 0xb6c0dd82e1061e) (w 0x974256873305be 0x7c60987350e4e 0xfd44ba43418e3a 0x2ccc31488e5094a))) (q (q (w 0x1c9c21b83410e36 0x1c7400f8c130e6a 0x30aa1a0c0d1003a 0x15c463d85750042) (w 0x1c9c39980d10682 0x7438e801f1826 0x15ac03b8c7a81a3 0x1c6a1a0c25d01a2)) (q (w 0x19bc31582571666 0x15ac6fc8341094a 0x974399801d01a2 0x7c60987350e4e) (w 0x346039801d8e3a 0x195448b862b0b29 0xb6c1b2836084bb 0x34438e82e11d06))))) (q (q (q (q (w 0xfbc21687228683 0x23c39a897504ba 0x15d42b883d5003a 0x304c3998341120a) (w 0x1294068871d003e 0xd04187862911ca 0x1c7400f8c130e4e 0x53c05186f0803f)) (q (w 0x7438e87271216 0x74010801e803b 0xb6c741401d8e4e 0x1c7451b898705c2) (w 0x1ccc39a8b9312ea 0x33f400e83f100f2 0x310c0c880a71bf2 0x7e21f8733088e))) (q (q (w 0x108c010c97f135d 0x172068ce550c46 0x1c9a1a0c7191826 0x6c4399401f803e) (w 0x10e403c8a588363 0x10fc0d88191014e 0x316a00fcdc9003e 0x3ec128828f1326)) (q (w 0x5439341b1815e 0x1cd4741878486c3 0x74398801f0e66 0x270414a8afa86cb) (w 0x10dc59e8364886f 0x6c6057871d0362 0x25fc23982371009 0x11e44ba8a3501fe)))) (q (q (q (w 0x30ac1708e830d5a 0x1cd45c987850b1e 0x7439887270956 0x6c4609801f0e66) (w 0x1e340c841b18e3a 0x36fc10b818f0682 0x18ac1898bcb0436 0x3a0c35b847912ea)) (q (w 0x2e4c3c2858f1856 0x7439887270e6a 0x1c4c38e801f0e66 0x2f341b043418362) (w 0xa546388c13014a 0xd0638e87330682 0x5469c831f1b41 0x1c7c38a87291452))) (q (q (w 0x31c414a81b10e26 0x304c39982ab054e 0xd0438b871d0e4e 0x150c49e8974863f) (w 0x2e4c61588850a7a 0xd0438b831f0e4e 0x242c00f8733003a 0x239c599401d8362)) (q (w 0x6c606d8a86803f 0xcf45aa85530765 0xd062628b50863f 0x271a1b0c18f1861) (w 0xcf413d436588aa 0xc444838286886f 0x4ac0be812d011e 0x2132238c219024e))))))) (q (q (q (q (w 0x11c429c87a912a6 0x8543aa821b10a6 0x36c0e081bb0fb6 0x7063e182c5058e) (w 0xb1609080430a05 0x361a163c4471811 0x14f4428447196a6 0x144e40587308a23)) (q (w 0x1e2c1e68b530a21 0x154c2a187fe8aa7 0x11fc42c45538f16 0x164e23788108ad7) (w 0x34022cac43f18de 0x28cc2f983530afa 0xab41b2858f0b82 0x216442b82651a0e))) (q (q (w 0x1e2c41e876d043a 0x173431584cd1042 0x21d433389250cde 0x1f640a784a50cd2) (w 0x184615688568b2f 0x19bc31585970626 0x15ac3ec814f094a 0x10363c5840d1042)) (q (w 0x10342b5c45510ad 0x1f62206c5530e1a 0x2b5449845978c22 0x215c2c78591080e) (w 0x18a443a88e5094a 0x16542cb82bd0c4e 0x20f43f583bf0782 0x1bac3ec870d029e)))) (w 0x1e2c2a0884b081a 0xb2f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741068806),(7,846849518089030855946956030024),(10,126456119107681),(13,1425454),(14,1277980),(15,13023964301730452537376),(16,15237573621365682618418),(17,2535548817783202240660741470543901),(25,2028404384167864260245419238465542),(26,133604488495134),(30,66498447071048940483936400),(36,1089966776999886927),(37,1712192),(42,23576488659887274198122502),(46,130869429999517199419834399),(47,65591900392882198163890316),(48,932341889620869256),(51,37887480728195765903539943364824760456),(54,6899870500373311791134),(64,58654213782778251633642296189116481565),(68,129757942775889),(70,65289853400915678606860438),(80,100617059385513),(92,1040432130579177617),(94,12215115830),(102,14905428604010761609222),(104,3579439765654531617179110517549393493321203744),(107,7969808679346279465096),(108,2211030263823540322784191168659484),(116,122407096840672632358789126),(117,12765556771658043711519),(118,71031107201812666079772703),(129,15705358542),(131,128658296782878),(135,1094496220117393614),(136,1094503364862263450),(145,716157013416132753),(151,66497856766229733121884193),(153,2028404386284037923462673126735878),(154,86871620321313),(158,94909605356646480700850202),(161,711654513232322591),(162,10470162465),(163,8486322015906839584791),(165,83572547919905),(166,104576326557677776622018591),(178,203417369329699),(179,69521130730622216419066004),(182,14905419600110310195234),(191,11437526291494759424041),(195,10847144907794660253702),(200,1753174),(201,133603213631566),(203,13893157009),(211,11745444009),(212,6936818032816577257612),(213,1035919732711039073),(216,87421241008155),(217,113944468524912390973947935),(218,8597025012095827361942),(219,1094501717473943702),(220,127008761258150),(224,8633913962000344662043),(226,10994736874783114616842),(233,73450877464594764998754476),(237,19109802617489906538005272892369387551),(240,25942769225122153660669548427196984680334556897306),(244,128452353101016640017219596),(245,1026919682966642856),(250,129206173704365),(251,66497783078335928956305556),(252,1067457027952148576),(253,1058448728380383377),(257,401447),(264,1026937277166207174),(275,247603725700719154157431570448),(276,1094503366741582007),(278,1049453076279640231),(282,262473513392659557448776220682),(287,163425616602537183590800769030),(288,1378164161762459699),(289,1378164162030895155),(290,12282232991),(294,73450656103665879947215002),(297,1094495670428696791),(301,34456821090474779031453702),(302,849264650346164774728439889952),(305,14564114486),(306,114859759342597481028821024),(310,846779546430947477),(311,1103507265045233832),(313,8043618172539943247899),(317,128657491878086),(324,15503581353),(338,11806208973589042167833),(343,2028399433919380983149711151349784),(345,2434136759790973803798492227059736),(349,1044962122311000233),(350,11806208971939372072977),(354,7890565457472423925014783756255249),(355,106390084357094681826557981),(363,842273747243450525),(382,8966144541155210436783),(386,29319845736440270149992480),(389,1282437145588709876344517400990511179273355296),(398,927841589400092719),(399,1040455773166624945),(400,14794739153262386675778),(408,3579060206902842753046),(410,12027736546106405347334),(416,8523418198480667705551),(418,15637545097),(426,15705358432),(428,4464634531228745654297),(430,1058466323519627465),(431,127007620407462),(432,8523413693231168676015),(434,309521583664748077784295014425),(435,1026941125859541149),(436,1053969318881452207),(438,10604183585),(439,12765628834200420605963),(440,12175328513094859710474),(445,14429716639),(446,1053962723422486682),(447,986402129592967232),(450,12987070831177367224352),(454,309514329630138465305336471574),(456,118211795468321),(461,119861063303371),(466,819741997962543137),(469,1035913683047817277),(470,16309305499),(471,932356187030601873),(474,12618117935304398225478),(481,15369224225),(483,1026937277300465809),(485,103366643867802),(487,15638061254),(491,2332724718724998253256490438705158),(494,916177787546131378791089078322),(495,12987052816778924843040),(496,1522279352254496851),(497,87421711761561),(507,85768417288256),(509,103375628089504463476801558),(510,247616118444883924500302872582),(511,57491484122092335728539755907505143818),(514,126456051654710),(518,8929007841583200878689),(520,1058470170803470504),(526,73450877604221746274427030),(527,1697892797673570336),(530,2398324453952576544793),(531,1855551773738893404),(537,1026940026482221263),(539,1053969321029198031),(558,119311374639304),(559,127008761045161),(567,127008090284239),(568,599234011486637144694955188305),(581,123314123386407213708361757),(583,113259361722399),(585,37783396492986988307603485),(588,53497365842395795596451862),(589,968376734893449369),(590,100616052662425),(591,986400482137440410),(597,1302561),(599,194620672491619),(600,8670992152169519866010),(601,10847144907794660253719),(603,15705358563),(604,16242229475),(605,16242262243),(615,1035947773344825441),(619,4612122915974116999197),(620,15435563055),(623,2535600816706162261670369016897568),(625,8670987648019868377263),(626,27808651527870649867649046),(630,1040455769877454919),(636,1621353597059530792),(639,128108541313192),(641,117570471193471488694116358),(644,71032804604059206840533146),(645,7708172341677700124820318760296474),(647,916113412467674390415538610231),(648,133056611369007),(649,8929210507415260119068),(651,8276094665860160089353458796740640),(655,12987543773460409483296),(662,128658297241686),(665,1044948926762188973),(666,14430150809),(667,1053941280395296847),(674,129207314800721),(675,34760011924705551143452694),(678,1040432130981044275),(679,309512515282083774287235506198),(681,1089991518025031794),(682,4665493998454194643506903682244640),(687,8412557572458780418214),(690,8966176092744169758924),(692,36573843362462369485094944),(693,1089933788496732185),(694,126457662898204),(704,4427745561524495106099),(705,13724936101522781667380),(707,16443408564),(713,8929264581950493835350),(714,8929264576999000522841),(715,599225547345440657583924453416),(720,1751936541212622854),(721,126458200187082),(722,130870831952068450076327953),(723,702640713217089569),(724,14315123789751604543522),(725,282280554242613596177798856738),(726,1823994135250550790),(727,1842008533760032774),(728,15089887040847405711394),(729,8634121175972521050284),(730,1418687215110324256),(731,3547451),(732,37782916774058281973399612),(733,15705358400),(734,133054732345422),(737,3350805),(738,15369650290),(740,3449113),(741,3514649),(742,3547417),(743,113643491624268673533354039),(744,1035948325248549047),(745,3416349),(746,3514653),(747,3547421),(748,3383583),(751,3514655),(752,3547423),(753,101167351988383),(754,32947139636544433371283490),(755,14794739135668052885538),(756,14499591248083033849922),(757,309521584070576447957741568032),(758,1801502529151467603),(759,10884029392041627942946),(761,31738066224962816346259490),(763,32947139636541134836424714),(764,1765469334891249710),(765,13893156939),(766,3186995),(767,12766079194713517867079),(769,34456821090472030252384262),(770,129207314800785),(771,529884280459922632698105167897),(773,3449143),(775,3547447),(778,3383611),(779,3416379),(782,1062978719844098255),(783,15975668589031089176608),(784,15637995687),(789,3547457),(790,3187043),(791,2028471240184721324206693374050310),(792,1819512530419695662),(793,824246153520562329),(794,1837526928929177646),(795,14942313105852063088706),(796,15052993570294320398402),(797,3187015),(799,3187019),(800,262466865186225998015146319882),(801,15704457319),(802,3187027),(804,37783211944482009621430304),(806,4464548965583463874585),(808,10670530583),(809,3514711),(811,2842945),(812,1292583126337929242),(814,3514715),(816,1044962122311065775),(817,16443482301),(821,129207784661199),(822,129206509478058),(824,8486466153638326837385),(825,1094496219580260511),(828,14161477815),(829,129207314784426),(830,927841588460568623),(831,122408203798455938494070850),(835,11806713413031996907552),(836,542278793642921171429886263318),(837,1819514179955556396),(838,1032515441575152628765896966170),(839,127008761307337),(840,11585118278274758623261),(841,1418702609883955260),(842,11806208973589243494429),(843,2454431560583041301546289728946210),(844,6862837367098044964922),(845,1053945129088696474),(846,15237960912789815353375),(847,3416435),(848,3449203),(853,1099011915446182062),(856,29319845722916825340444701),(857,117657945710681),(860,12987052816778589241376),(861,133605428519069),(863,15705161848),(864,129204361732241),(869,129206576603341),(871,8154420235271450837128),(873,93696068076206599713513494),(879,13024189478963041935386),(890,133603213525146),(896,11437787561850562945079),(924,12618090910408166268950),(940,106393995490237147035402272),(945,117570471175457090184601610),(954,127008023109787),(957,36574286156395326617550880),(958,55616786528941771532173456),(959,128653061865505),(960,12618090910408166268998),(961,963220717485135060304172531784),(962,309521584070535900715876286496),(963,13892198471),(964,133603280773274),(966,120960977658043),(967,102815813828687),(972,6973684499365963677840),(985,963872582959571002),(1028,12765583798204147130397),(1029,120407194837145),(1030,120409074098346),(1034,117656066662489),(1059,15436021807),(1070,1094495120471548102),(1071,125359158403281),(1072,1022601344229814078840305811543),(1073,129207314800841),(1074,1035907085977903135),(1075,2629919),(1076,19647258430245742634549270),(1077,126454038577241),(1078,11437373169657520209951),(1079,10551947470165694996502),(1080,126035128903319903525101618),(1081,129207314800791),(1082,3449209),(1083,123617129618052973334986786),(1084,837722313356206107),(1085,1094503917638443206),(1086,1026940026482163865),(1087,284755528881373903497283764246),(1088,127005338452137),(1089,29319808829438023770046493),(1090,36574286124865180886564896),(1091,12986944725439260139551),(1092,2892063),(1093,3088695),(1094,37782916774043986778521632),(1095,2892091),(1096,8966144560948835704986),(1097,37783211921946417352228890),(1098,29319808829440772280672285),(1099,36574286084320138245832736),(1100,1058466873409683663),(1101,100615985537169),(1102,287236849089221411937397956634),(1103,1094495670428688586),(1104,1040456872678252694),(1105,1026940026280861894),(1106,13893214406),(1107,133603012305049),(1109,127558181560496),(1110,129758144512043),(1111,129205167055014),(1112,1059731987518848873676346228762),(1113,27808651550416138681237526),(1114,1094478076094898346),(1115,86441553801713007995387935),(1116,13960339527),(1117,29319698112935438443741216),(1118,1310879),(1119,1094498966547349654),(1120,3732416480631746550397719739105311),(1121,8670811983992618975386),(1122,1040440377856114857),(1123,10604380193),(1124,34458075451054643992690728),(1125,118209782210714),(1126,11437526296992653131814),(1127,133605831188693),(1128,11806479192865622130736),(1129,16443408569),(1130,11585253399457786454071),(1131,11745468586),(1132,1058471268838662312),(1133,2629947),(1134,309514328670813196232205615135),(1135,309521584070576447957808676896),(1136,118208171581593),(1137,16241279009),(1138,3514721),(1139,2892097),(1140,1445708812874547232),(1141,29319845686869884500394006),(1142,309520072249192106574746091552),(1143,11843327642267988451354),(1144,3383643),(1145,711654507394080798),(1146,2842939),(1147,2580767),(1148,66196141946244982651985978),(1149,37783211917454912755327005),(1150,29319845686888028321480733),(1151,1040449725382910154),(1152,3383607),(1153,36574286156372784414244886),(1154,36574286084320138514333728),(1155,2629943),(1156,19647073926779507122053142),(1157,10604478497),(1158,2810167),(1159,16926990787607296603275286),(1160,3449175),(1161,1292580927314640918),(1162,26599578080272879938953242),(1163,3383639),(1164,309521584070549423609117614102),(1165,2547999),(1166,11437774055445365186582),(1167,1040432131183337622),(1168,117659958714422),(1169,2892119),(1170,3416445),(1171,12214599737),(1172,2214846489),(1173,963869287847886934),(1174,14315123807345938333762),(1175,98967590600828),(1176,1621353595046060072),(1177,87971601817753),(1178,102815075917977),(1179,16309330098),(1180,29319845722916825407553568),(1181,120411020517526),(1183,1094504467595583658),(1184,120410952958111),(1185,127005875372207),(1186,3416411),(1187,2842967),(1188,1094503917571162290),(1189,127008023118031),(1190,8412683688093633077452),(1191,127006881996969),(1192,1044962120432017583),(1193,127005875364010),(1194,126457662914590),(1195,128656686170142),(1196,85766269542459),(1197,8929061886975671803965),(1198,52174511276858908223245567086349860904),(1199,1053928081825734717),(1200,13824950319),(1201,13825851456),(1202,963870386419859479),(1203,1040449725517127703),(1204,981870487116439579),(1205,1089970077414260850),(1206,102816686727321),(1207,15705161852),(1208,15704260655),(1209,15704899680),(1210,14631010397),(1211,1040450275071565960),(1212,129206173802669),(1213,11745411121),(1214,133605160050847),(1215,3383667),(1216,3039553),(1217,986375740105891990),(1218,133603280773277),(1219,37783211921949166198521888),(1220,37783211921949165929889821),(1221,3039543),(1222,15385102504420222361626),(1223,103366643851418),(1224,130307833028780),(1225,102816753819802),(1226,37783396497499936803749944),(1227,13892149319),(1228,4685689757393953241241532473016346),(1229,1099011915513651410),(1230,113260302041135),(1231,1693481561117065272),(1232,13872496542212319518776),(1233,13872496542762679066649),(1234,86869271273502),(1235,1400686012351053880),(1237,262474119626695491017844785186),(1238,128649974456375),(1239,13651153631026661179442),(1240,4464580488031405129753),(1241,128655344148651),(1242,83567246254135),(1243,19647221536763092773609498),(1244,549957784193497929607120731413282958934050),(1245,125358554357967),(1246,14429708442),(1247,10671570967),(1248,12282224794),(1249,309521584070553912365539541018),(1250,96718529974000387191210001),(1252,11585343440663337033754),(1253,129205167063215),(1254,14161272986),(1255,819742001720664094),(1256,13651108582383788974135),(1257,120410953302203),(1258,86871083057199),(1259,120960977617083),(1260,103915594293418),(1261,129207784399021),(1262,11585073225236054728730),(1263,15503843529),(1264,16443408573),(1265,1693488158186602552),(1266,927808051544481870),(1267,87421577265242),(1268,1058466323049865370),(1270,1396207697464320022),(1271,11806600820294681067575),(1272,133605428519071),(1273,128655344132262),(1274,134702590918808),(1275,1094495120404332698),(1276,1044962121573064870),(1277,1823994136123162655),(1278,8412710711340798935190),(1279,118211393175753),(1280,14698143894),(1282,113260167520284),(1283,127008761045158),(1284,12416557208),(1285,1040450275608510671),(1286,13872496542762007986201),(1287,1589803657770450986),(1288,133605831123122),(1289,1094477526070509718),(1290,1094477526070542490),(1291,309521584070553915114117136413),(1292,1094495120471548054),(1293,123617277192009961460531234),(1294,1094498968963555482),(1295,1058466322915647686),(1296,118211594494102),(1297,819734301381173264),(1298,120410617782426),(1299,10551929440923711389721),(1300,12282405017),(1301,133056142303399),(1302,284361177655804617240852458975203837999482091549876258),(1303,27808651491856696322809878),(1304,1292566082363932698),(1306,986391685037965471),(1309,29319698144468883111936022),(1310,134702725243050),(1311,29319698112917294823981078),(1312,10551803340134145040406),(1313,10671595665),(1314,1040449725315334227),(1315,68916704768358342830153928),(1316,1040449725517127830),(1317,12765709902292852490266),(1318,1058473470949195949),(1319,13960339531),(1320,240188176272918688670088126495),(1321,29319845736440270149648410),(1322,35063091961364546388115530),(1323,109963579097225),(1325,3911169165216524091398),(1326,87421443293329),(1327,10671562897),(1328,1099011914909311159),(1329,102815075917981),(1331,118208171548817),(1332,133605831114962),(1333,1022612225890252600466699935773),(1334,36574286124867380379582496),(1335,26296202859679909463449626),(1336,15436726336),(1337,133605830852786),(1338,127008761110697),(1339,12987052816778052313120),(1340,15705161824),(1341,11806208971389683367961),(1342,10671570977),(1343,1032515439619671655611281924127),(1344,1589839395724034140),(1345,128656686366774),(1346,109962371203209),(1348,309514329630174497402702397472),(1349,133605831139541),(1350,1589839395187032124),(1351,12215058489),(1352,129207784562893),(1353,12765561280206010277919),(1354,11584825526706189361181),(1355,8966176092744169717970),(1356,4612122915974116933661),(1357,10551929453568162258970),(1358,2515308503280075497729613917339700),(1359,1589819052812550166),(1360,37783396411922745173434393),(1361,7859258829188887683222),(1362,1040455771153162409),(1363,113261912113209),(1364,819723859510845494),(1365,15436054575),(1366,13892198475),(1367,1711502556964552764),(1368,12765561280205473407007),(1369,100065759207481),(1371,15772278989),(1372,128655074705455),(1373,7748434238013682426006),(1374,127000640020519),(1375,133603012305055),(1376,1425487),(1377,6715330998190666883126),(1378,10738720921),(1379,10671595673),(1380,14765744330),(1381,386275075653531635507761176635),(1382,299616249518986732073845473305),(1383,113260301500449),(1384,309521584070549411513952895005),(1385,12618009843415447429145),(1387,32947139672586426409041964),(1388,63140865388218089759925032312006836290),(1389,1765468785135386664),(1390,259998238514953939953316651042),(1391,13651113095330674655303),(1392,14020088512500852293692),(1393,1062978718233125037),(1394,113652309244507546731610189),(1395,32947139645564276338409478),(1396,1445724207648178236),(1397,120410079993883),(1398,10552235715936553009183),(1399,68916704736807853516595336),(1400,125358554357905),(1401,3039579),(1402,29319845722916825407553565),(1403,1044962121573015718),(1404,113652309244507546731610184),(1406,972895731106177177),(1407,85772107784216),(1408,14497276102),(1409,777500098112323837167787278395),(1410,931043344219167655751412285492),(1411,127008761372873),(1412,1094503917571203273),(1413,1058448728716075162),(1414,824258249557745814),(1416,2028448958170856153064497570111494),(1417,846853145309220565352855535686),(1418,66497856869815823421882521),(1419,1094477526137757862),(1420,119857371365409),(1421,916177787583101432530488442964),(1422,297140974714950986839901093940),(1423,1026942225773822109),(1424,87421711761553),(1425,11745411217),(1426,120960977617053),(1427,1414215499172503594),(1428,126457663111222),(1429,129207784661197),(1430,37782916796570231252451357),(1431,10201276503),(1432,1026942225639629000),(1433,11806479192865622130720),(1434,11806479192865622065184),(1435,12617998506),(1436,3579060207452397232153),(1437,102816619479190),(1438,10671538209),(1439,1053921484755968033),(1440,14020088505352482938909),(1441,133605831172279),(1442,10551785325185745502233),(1443,8412701700842472407194),(1444,11843354684208932642848),(1446,16376553698),(1447,927827290380279867),(1449,129207314809039),(1450,1044962122311327951),(1451,1058466323519676623),(1452,120960977592525),(1453,1058470170803519662),(1454,11812593707),(1455,128653464518689),(1456,1103511116020621519),(1457,927827290380312637),(1458,1058472920723677391),(1459,8412701696994047139994),(1460,4612095886679368613917),(1461,103916131229862),(1462,133605160050871),(1463,391225625814816265119904038942),(1464,129206509478033),(1466,14564376781),(1468,1058460275534569670),(1469,100617193644201),(1470,122105197422654854925770786),(1471,65289705903524282327285908),(1472,7870367244415686452791706793541649),(1473,123615100291544634567647238),(1474,11806479223652350337056),(1475,117269494144196338226946082),(1476,37781330205425513064038426),(1477,102816485294234),(1478,126456052441258),(1479,6715425585332478287929),(1480,13651153631026661310546),(1482,113813011112134),(1483,133605831155925),(1484,571996609764109550677863374870),(1485,571996609764109550677930729494),(1486,927841588460568607),(1487,11745443985),(1488,1058449279075868826),(1489,1094503917571219669),(1490,13872514559911175979096),(1491,12214255646),(1492,10671571097),(1493,14698143897),(1495,2398346975798534291481),(1496,57128423418805974448898184),(1497,124807925784691),(1498,69823878784448976383066262),(1500,85766202433595),(1501,19647258443765338347929626),(1503,11806600820292197998623),(1504,1026941125456904346),(1505,1035946125889749142),(1506,15705161792),(1507,1094498968963571890),(1508,11745443889),(1509,96722736381154319414001696),(1510,1040432681274695830),(1511,1040455772025569454),(1512,8929187968523784953945),(1513,118208238706845),(1514,1040455773166624934),(1515,8523413693780991590574),(1516,544759813427198308464242081834),(1517,129204025663563),(1518,11437499272096421175334),(1519,125908511481958),(1520,128107534688406),(1521,133056612122738),(1522,113259362123823),(1524,7933054830278253674646),(1525,96718677547955175890878481),(1526,52174349017582079009859655311515041832),(1527,127005942538415),(1528,12349530278),(1529,725166961449500688),(1530,16376553623),(1531,11585118260682304167978),(1532,12349530271),(1533,126458468614234),(1534,8966144560948835508374),(1535,113260301647919),(1536,12617969311018801094687),(1537,85770296361021),(1538,134156727582907),(1539,7600896314770914394139),(1541,299616551934913580619228512281),(1542,113261375897744),(1543,113260301385775),(1544,1346612574749278214),(1545,819740898450939932),(1546,810742502202261534),(1547,1585320401323024416),(1548,6899893027719043416128),(1549,98967590600768),(1550,133605830893746),(1551,13688047119174080364604),(1552,12416573609),(1553,12550660246),(1554,12550660249),(1555,100616455323807),(1556,7933045809333962793113),(1557,36574286124867380446691360),(1558,102816082665626),(1559,120410080772283),(1560,1040455773099507878),(1562,1094503917571063974),(1563,1094503917638443174),(1564,119854821285981),(1565,120406858768467),(1566,8043618185727237677083),(1567,119857237205085),(1568,87421577068602),(1570,981868288160776281),(1571,981886983817895994),(1572,1094501167718318230),(1573,128657491869786),(1574,37782510941183411468107802),(1575,3579082731498452025370),(1576,73450914556265487358607560),(1577,1058470170803527855),(1578,262473514573408822846990909467),(1579,5829855740962542395422),(1580,129207784300717),(1582,117112015798416),(1583,65289410557456870878118033),(1584,702614324535320603),(1585,188022327369750),(1586,990912328639144093),(1587,981871586695684126),(1588,129206509478086),(1589,1094503917571219657),(1590,14362542169),(1591,1089954680358510679),(1593,96768768655403),(1594,1058472916629209118),(1595,128657491878089),(1596,103366643630231),(1597,115459191160925),(1598,109412682432649),(1599,7708093146764150929878369727389722),(1600,1058471271456170138),(1601,927820696397815889),(1602,11812519982),(1603,100616052662429),(1605,133602945056927),(1606,1053968771273375951),(1607,515045625596097268704669745178),(1608,702614872478982169),(1609,936843840987570321),(1610,8707921672960638042284),(1611,118209782366374),(1612,98967590600824),(1613,11806461178465904492561),(1614,12550791341),(1615,1058442681200779430),(1616,12617998487),(1617,968375087236792473),(1618,1094498966815842487),(1619,1089970077414260853),(1620,124806650757288),(1622,981870489063325789),(1623,1099011914909573335),(1624,8929282591400865906855),(1625,102816283967639),(1626,14020088509750865256508),(1627,1058472368820109487),(1628,12282355881),(1629,118209849516210),(1630,1040432681274720431),(1631,69823878640316744065187990),(1632,711631420401696798),(1633,8523364137141049614495),(1634,11437499272096421175318),(1635,8375664084311025746090),(1636,11812552750),(1637,927840490828922958),(1638,15705358383),(1639,390660774542806199975480254115423709274138),(1640,3039519),(1641,1035927981665935528),(1642,96768767647783),(1643,11677589535),(1644,79172890796065),(1645,86446239720617418101612566),(1647,450657930411919904025178538010),(1648,1035926881885814886),(1649,8966144560948835467414),(1651,11437373169657520111647),(1652,129205167055017),(1654,128656686399546),(1655,1062977069301235857),(1656,1094501715326394523),(1657,129207784317098),(1658,777516413555760094553181634604),(1659,8043618171432042995739),(1660,15705161775),(1661,1099011913835569335),(1662,14497276083),(1663,309512818472836928721450778650),(1665,1666447868389384290),(1666,1058472918575931567),(1668,1414224295198343194),(1669,8043600154838469697559),(1670,122408351372412926619615298),(1671,13825212463),(1672,133605428519099),(1673,14020507366508322521148),(1674,79173159084063),(1675,10201727009),(1676,8929021365024386048031),(1677,15436726319),(1678,106393515834328600525152288),(1679,3772812941808055165758188019777558),(1680,11437526317883373985814),(1681,128653061644312),(1682,123315045737123898500644930),(1683,100617059377297),(1684,127008761110703),(1685,129207382008015),(1686,1089950282311655455),(1688,96720780832567248749453344),(1689,981863890114289680),(1690,927843788423381039),(1691,8043708243427744768027),(1692,127005942538409),(1693,37782289463144991374442527),(1694,206716307021912),(1695,8043744286519219970071),(1696,11843201539279130247199),(1697,215421213946507966182341214239),(1698,240186664156269352916145717279),(1699,20771215915288153484462613428554760226),(1700,1089956879381831773),(1701,27808651491857247890653213),(1702,133606435250331),(1703,66498483964537087903039633),(1704,66196547657538609962229900),(1705,1693453525650997364),(1706,1094492921246458006),(1707,8486340029207381065789),(1708,927841584031473721),(1709,111829881506892948957519927),(1710,1053962166686457949),(1711,127005875363985),(1712,1053921484755820575),(1713,10551974491763392094230),(1714,86871083286607),(1715,837753097937174585),(1716,711652310518341665),(1717,927825092632322126),(1718,981883686357368922),(1719,837753100084912186),(1720,8043708259925788049435),(1721,83571206004825),(1722,85769960824925),(1723,927827291655610446),(1724,981886981669904411),(1725,71946777714159531832689697108019986472),(1726,113253993013279),(1727,284753715345052498618726211606),(1728,126456319918127),(1729,15200680130468276559932),(1731,8929151952371149709393),(1732,71032915325060444260081814),(1733,968390482211307670),(1734,113260301246494),(1735,126454440779806),(1737,2129900615736198756450881027457048),(1738,11843372698607375024160),(1739,309521584070576445756839034909),(1740,8670987648569691291822),(1741,126454038126616),(1742,113259362320415),(1743,539796869009287016404792639519),(1745,11806735945873540644896),(1746,12550840477),(1747,133605831139515),(1748,1562782060006227994),(1749,188030850195478),(1750,8486484144393913065499),(1751,79173159346207),(1752,15705358460),(1753,133056612319346),(1754,15436726368),(1755,15436726396),(1756,11677196305),(1757,14020511895396717264956),(1758,128658297012282),(1759,128658296766492),(1760,128658297274458),(1761,100066161795102),(1762,129205234262191),(1763,8486484127351483146333),(1765,8523382168583667310797),(1766,963869287847886937),(1767,8929282574356623278138),(1768,1058466322847604819),(1769,117660227149882),(1770,837748700830187551),(1771,927843787483856927),(1772,981850695974756381),(1773,711652308370792478),(1774,118210050850999),(1775,1425515),(1776,133605092688055),(1777,120411020517559),(1778,86871619936289),(1779,240186966941167111731060932625),(1780,1089933786348986409),(1781,1035946124346056878),(1782,37783211944481459865616416),(1783,116010759012502),(1784,100615582834774),(1785,1040451924875927702),(1786,102266795671609),(1787,7932928700348474990728),(1788,945838393240854617),(1789,73148535455338447915335766),(1791,1058448729051619482),(1792,1035914782559707169),(1793,8929205979070312210459),(1794,842260002139545633),(1795,73146838206245638688153714),(1796,126457663143994),(1797,113259899052056),(1798,1012672734756945604285275889698),(1799,12765709902292852555850),(1800,103371201321300479883870230),(1801,1053962723153895575),(1805,34760011924706101771714630),(1806,1040455772025577647),(1807,127008761061542),(1808,284752505349182113926925770781),(1809,12765664862997775466522),(1810,11141259310),(1811,11621840609843316252698),(1812,11409866798),(1813,819738700904136727),(1814,1414190210337841178),(1815,1012665177679242374300435759121),(1816,12765664863547799822362),(1817,282280554353321082217820389410),(1818,12765583798203610259485),(1819,940939006552453628518105317402),(1820,1026924631440031901),(1821,859166961513258265664530341919),(1822,123314123386405015691821122),(1823,1058448728514576535),(1824,12986944724889504055321),(1825,117269494288329120636485649),(1826,1026942225639669967),(1827,11806208973589243486237),(1828,1053928081825964123),(1829,16443449524),(1830,85769960300575),(1831,96718677800160054364004384),(1832,284752808613717738307371589654),(1833,284752808613717738307371589657),(1834,309519768837001462063827255318),(1835,1540279456911450134),(1836,73148535414754917602287639),(1837,1000285777286429109445917474850),(1838,1089933786348986423),(1839,8670956117323575574586),(1840,8670996655769617293516),(1841,8043613682685285965914),(1842,103366643671194),(1843,12617998495),(1844,125356406612143),(1845,10604445729),(1846,103372086783084842277404694),(1847,119857371389982),(1848,1062978719843836079),(1849,8412557572458243481754),(1850,12617969311017995788313),(1851,12618009843414642122777),(1852,940872213031940002235445379123),(1853,16617236411973846406574649498386112518),(1854,981897974974750798),(1855,1540347084392824919),(1856,7933045805483725889684),(1857,102265050898493),(1858,15436726392),(1860,15703998511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c15684551bcd 0x165c342c8570c23 0x1bac3ec870d0f16 0x160a2cbc7ff081a) (w 0x170c353808309ae 0x10242c786390c6e 0x165425280c310ae 0x20f43f583bf0782)) (q (w 0x172443a801302d6 0xaf431488e50c4e 0x1bac3ff85411096 0x1242cb82a9029e) (w 0x1f643c5870d081a 0x1e2c20686eb0d0a 0x4e417870d0fb2 0x3622024c44710ad))) (q (q (w 0x81c3c540c3814e 0x10265a988208553 0x20bc22388e3070a 0x1e9c0fd8cbe881b) (w 0x2cd414a829f0f82 0x1034337862b0626 0x20bc2238a990e62 0x30c40887d911c6)) (q (w 0x216441f8013079a 0x8346a2458390ae 0x160c05287a7053e 0x30c40882a910ae) (w 0x150c428884b0ffe 0x1e2c41f853d0a82 0x34b400987d9105e 0x55c49940c38f16)))) (q (q (q (w 0x30c3a980130553 0x1cc40a98a628b07 0x1f6417482f70f82 0x165606187530026) (w 0x11fc24885131041 0xc4431488e5094e 0xf3437582210b2a 0x4c3c585430ffe)) (q (w 0x1d4c3ec88e3105e 0x144e42c83b70186 0x1ffc42b840d0b25 0x15042a1843f1096) (w 0x144c4178821070a 0xc44288862911ca 0x1e2c3ec88e30b2a 0x1bac110880b081b))) (q (q (w 0x4c3ec878b0b06 0x129a2c1c0c30ea6 0x18a4472851108e2 0x154c37582210622) (w 0x144c3ec88e30f16 0x160c39884910b2a 0x293c5b44471905e 0x1f042a182010ffe)) (q (w 0x8843758157126a 0x1cc42388821081a 0x4c3ec878b0b06 0x216428980c30ea6) (w 0x30e591815e8027 0x32ca206c3110fb1 0x29c5e8447180e6 0x193414f870d09ae))))) (q (q (q (q (w 0x1cc463d88570f4e 0x264c17f8cbd10b2 0x1d403880730026 0x71c4b587d905c2) (w 0x36cc1448c790026 0x11c6038801308e2 0x11c403980711615 0xa12238c82f0026)) (q (w 0x193438645118546 0xd9c29a82e918f6 0x1f6442b83f1105e 0x20fc4258b07065a) (w 0x25aa289cb2b10b2 0x154e00981c70512 0x4c144822b12d5 0x164e24884a68b07))) (q (q (w 0x9401b85070bed 0x1656086859f03ba 0x1cc442c8491105d 0x170e22384d68b2f) (w 0x2082206c21b0819 0x36c07086859902 0xdc32046a7907e 0xb3423481dd004a)) (q (w 0x174c30b8945021a 0xde2268e74804b 0x38b40eecc110389 0x39743d34641859a) (w 0x212c18789430de3 0xb3430a853f0c46 0x4c5c482e90436 0x48238bc7ff0fb2)))) (q (q (q (w 0x63c37847239cb2 0x3202378c0131b66 0x1ca641f86f101ee 0xe0c0f185050bc9) (w 0x11fc13284a70b3e 0x1e2e18781a11496 0x2d4c39883b70b25 0x1e2c41086f10e52)) (q (w 0x188c35e830f042e 0x186c30a865d11ca 0x2e24174821b059a 0x1db441787170fb2) (w 0x20422c9c8590026 0x85400946f1812e 0x1ca615b8e068e2f 0xb6c6d9824b0aa5))) (q (q (w 0xb7600989cb05ba 0x4c0e685531b65 0x1e9c3948bcc8aa7 0x23c049809d0e1a) (w 0x33a44b5478b8026 0x202e14f8d44900b 0x247a428c5930f81 0x2f4c40848a984d2)) (q (w 0x24d6563815518de 0x4c5e58b330f81 0x250c00a493d91c6 0x24f414f87a71353) (w 0x2cea49ec0130fb2 0x63c00a49c7831e 0x8b6116821693d7 0xe7400982311b0d)))))) (q (q (q (q (q (w 0x1f644ad83109407 0x208471a865f0c56 0x864658836b06f2 0xb0410d88e30026) (w 0x124442c4a33820a 0x1ffc50187d911fa 0x2bd2519c21b1466 0x20444ad80490b2e)) (q (w 0x2f8c6d9831f0fb2 0x86c0828a330976 0x1bc448445978582 0x5f43d3831f0fb2) (w 0x2f8c6d9821912a6 0x86c47180130976 0x2cd432b8a4a8de3 0x20843ec88e310b2))) (q (q (w 0x864658836b06f2 0x1c34378821b0026 0x6ec2cb8731158e 0x12a24adc8e30b26) (w 0x2cd431488e50ad6 0x1ffc50187d910b2 0x1cc4563870d12b6 0x238c2c981bb0b2e)) (q (w 0x11c461145978436 0x28ce544885892b7 0x28c4d986f10e19 0x1f042cb80db0256) (w 0x28cc3ec46f192b6 0x86c47189e91042 0x256c3e0859701b6 0x29ec3ec46f18de2)))) (q (q (q (w 0x280c254866f0c56 0x204463786f10ffe 0x28c05887a70e1a 0x86c47180af00ea) (w 0x1f042cb80db0256 0x16c25440a392b6 0x18342e588e50182 0xa74408828518de)) (q (w 0x2bc3d380b11212 0x5f438688e3011e 0x16e00980a3042e 0x6ec47180db0b25) (w 0x4c10a81cd0f82 0x1bac02d87d88b2f 0x28c2cb812b1642 0x1cc4353859280b7))) (q (q (w 0x238c0e687c100b6 0x28c00982150376 0x188c599885880b7 0x1f6414e82851202) (w 0x1f042c980db137e 0x36cc0c787a712b6 0x6ec10b817d00b6 0x28c4718013042a)) (q (w 0x2ccc3ec405b8e1a 0x361a353c8e30c56 0x238c25284a7126a 0xfc456988108de3) (w 0x11fc410847307aa 0x195433786f108f2 0x1f62378c05b0e1a 0x216437886a7053a))))) (q (q (q (q (w 0x250c00946a78e1a 0x1ffc29f884b0146 0x23c480891c8de3 0xa7434a812b0c46) (w 0x1c3405188e30026 0x1bc43d386a70e62 0x164a353c7d900b6 0x1a9c06d86f196ba)) (q (w 0x373c05188e30026 0x28c009805b17c6 0x238c378801280b7 0x36c4ad87c10146) (w 0x28c5d4805a8147 0x31c062897680b7 0x7bc08c8113163e 0x20840ea808503da))) (q (q (w 0x164c06e80e70e62 0x238c41f84710f82 0x2f8c6d9805b0ea6 0xf242ab40a38376) (w 0x4644108b1f09f6 0x7b40f881ef01ce 0x20fc3e081d50b26 0xb72062c1bb11c6)) (q (w 0x20fc04280c51c72 0x36cc144805b0ea6 0x1392062c01317c6 0x10dc06f8811013a) (w 0x16c3a988e31042 0xb1a063cdb317c6 0x204404e8049153e 0x124442b80c71be6)))) (q (q (q (w 0x1f442c87a707aa 0x154c1258087123e 0x28c02d875311c6 0x1cc40098be31b66) (w 0x3742c9407d818a 0x314398807d0f82 0x6ec02d875311c6 0x21e0248a3a80fb)) (q (w 0x9ec00084630bd9 0x1e9c600800b0082 0xcbc3328e1d122e 0x2ce425483f90dd6) (w 0x1db41db89bb079a 0x238c009883f0fd6 0x1d4c6d98be30976 0x17432a40a380b6))) (q (q (w 0x1f6454787a71cee 0x85c1d9818f065e 0x16c3a988e30026 0x28c6d9870d17c6) (w 0x2e62051c70d18de 0x215c6f987a7011e 0x11bc21b8e1d087e 0x1c340518811067a)) (q (w 0x2f8c6d984bb00fa 0x21a03ec7170026 0x32043ff83a90746 0x272c3e080e71042) (w 0x4c41f809d1536 0x1f402d875311c6 0x144c41040878f4e 0x2c043e08a2b01ce))))))) (q (q (q (q (q (q (w 0x238c09082171396 0x4c266805b0ea6 0x6ec42840a380fa 0x47c062c2151396) (w 0x16c3a988e30026 0x21c408807d0146 0x2164315893c810f 0x238c1d184a90cde)) (q (w 0x320470187228147 0x215a063c8e3107e 0x1f0406387ff0146 0x4c043843f1396) (w 0x1e9c03e805b0ea6 0x20845158512810f 0x10fc40880e71602 0xe8c25480490b26))) (q (q (w 0x133402d875311c6 0x208407385928147 0x28c3ff8c81018f 0x8544e581bb0f82) (w 0x238c009883f042e 0x199403e805b0ea6 0x4c4a180870bb2 0x32040dd80c6810f)) (q (w 0x238c009883f042a 0x1ffc03e805b0ea6 0x1f04043884b0a7e 0x1f603e80131396) (w 0x21e47180c50025 0x28e6d9859700f9 0x208442c80490709 0x6ec2c987c10202)))) (q (q (q (w 0x19943ba88110e2e 0x247c3d387230bb2 0x238c009807100ee 0x1d4c051807d01b6) (w 0xe8448a40a380b6 0x28c0438be2818b 0x2e8203ec07d01b6 0xbdc3e0873101ea)) (q (w 0x10341708859166a 0x4c3ec821b11c6 0x6ac158408780fa 0x1d8c45784cd01aa) (w 0x1f0431a808b0c26 0x286c39885e70b52 0x1db417b82f505d2 0x4c0fe883d0fd6))) (q (q (w 0x964280805b0ea6 0x28e386808f052a 0x34a063c2ff166d 0x56c248810b00fe) (w 0x8c402d88e30e62 0x31a03fc07d0026 0x1602063c013039a 0x166c13f84010b12)) (q (w 0x1f0432082cb0b3e 0x1db4051807f018e 0x1f6428081fd0fd6 0x10c115822f12d6) (w 0x185414a843f0082 0x23c31289250ba6 0x176409080bb0e1a 0x1bac02380870c46))))) (q (q (q (q (w 0x238c03e80130462 0x37a442c805b0ea6 0x7742c9407f8fb2 0x4c0fe87eb0eda) (w 0x1e6413640a391c6 0x734063815b01a6 0x2e3205dc05b0026 0x18d412084cd04fa)) (q (w 0xb2c00085af0c02 0x164c05181bb05ca 0x1fac3b680bb0f82 0x25ac12c850103fa) (w 0x104021822b045e 0x10fc11886eb008e 0x1764090808f0c2a 0x1f6403f83130c46))) (q (q (w 0x238c03e821b0026 0x1c32051c05b0ea6 0x129a051c0a30ad6 0x113c72185af1a4a) (w 0x1e9c42b876308a6 0x21642b5870d0e52 0x176447281210146 0x1fc18986230c52)) (q (w 0x238c41e87eb0eda 0x10c11587d90436 0x4c11886eb0082 0x1fe02d875300fa) (w 0x12a41c283b70811 0x18ac04340a391c6 0x21643ff80a30cde 0x8c4375804700fe)))) (q (q (q (w 0x1f402d87530026 0x20841bc81f480ff 0x7cc5d087c101ce 0x1f402d87530026) (w 0x2012043c07f01b6 0x7345d082df04d6 0x21c03f80db0026 0x28e19c8b94810f)) (q (w 0x21c3e080e70d09 0x36c02d8753107e 0x3464009407f80fe 0x1ffc02d875300fa) (w 0x352449c407f80fe 0x86c47182e105fe 0x1fc3ec8db30b06 0x2044024898f00fa))) (q (q (w 0x160c5f184bb063e 0x21e03f807d1b66 0x2f8c21f80491bf5 0x12a205dc07f1b66) (w 0x2444332842f0f0e 0x21a063c5dd0bb2 0x1e2c063812101b6 0x11c405d88a11022)) (q (w 0x16c3a988e3107e 0x36cc2c1817517c6 0x12a2043c07f00fa 0x24e447284891c86) (w 0x216459a82e90c52 0x1fac3b680c7058a 0x2f8c10d88e3107a 0x4c11886eb0fb2)))))) (q (q (q (q (q (w 0x1e2c02480870f82 0x1d4c03e858302ea 0x4e03f8db300b6 0x36cc009831f1021) (w 0x1f403f84bb17c6 0xe1c2fb4013905e 0x223423481df0062 0x12659a862311e2)) (q (w 0x178423c812f10dd 0x39b40738655159a 0x1bec226873f0f9a 0x30c202dc0130f96) (w 0x266c02d8c810962 0x5ec13a8b6b0fb6 0x2940348217035e 0x325c057807500e2))) (q (q (w 0x63c3e989530392 0x247c0478d050f5a 0x245c72b405b997a 0x91c0f5895280d3) (w 0x1ddc5bd805b0fa6 0xda402dc7771286 0x31e40da407d8eee 0x1f40e382d105aa)) (q (w 0x16c25d8661031e 0x2dac650407d8eee 0x294504407f9832 0x32f4552807f03aa) (w 0x12ec0c7807d123e 0x1ddc4a9877700b6 0x32f417e894280fb 0x157c038899280ff)))) (q (q (q (w 0x1f4c4f98b171426 0x1ddc0c7807d00b6 0x21e4fa857080b7 0x2c0a05dc0e10e39) (w 0x15c2085c01307de 0xb2208cc419081e 0x183c2db8bdd19aa 0x30d4009412f847a)) (q (w 0x77623f8cfe8393 0x7c623d847d1259 0x2bfa123c3c71299 0x52c3828d691486) (w 0x2f740ff82c88297 0x2f1c00941ff847a 0x9fe2b2825284db 0x4a158ce0b0e11))) (q (q (w 0x113441142dd94fe 0x10bc21883db0e06 0x9be265826e85fb 0x4a1e3c0910df1) (w 0x73432144098ae6 0x11c6321884c881b 0x85429c8cf310a5 0xe740c984b9081a)) (q (w 0x11a2206c775109a 0x314c42d836b195a 0x12e418886571046 0x8540c9821b0fb6) (w 0x2cdc170839d171a 0x10341a14513899a 0x144c5c6827b18ee 0x133408080f501b6))))) (q (q (q (q (w 0x3d407d87551c9a 0x139424088308687 0xb84689440d87b6 0x15c459b857510b6) (w 0x176c492840d0026 0x204c3d4809d1536 0xd0c4268775123e 0x1d5439988231c9a)) (q (w 0x1dc07d80f50202 0xd0e06d807900e2 0x3262206cc391061 0xd0c59b8b8b13b2) (w 0x10544f04343834e 0x144e37a801289cb 0x1e222a9cc490025 0xeb42b78a1113c2))) (q (q (w 0x37e4252455f84ae 0x27403486648ad7 0x25144928e3680d3 0x1fcc69d87b08ae7) (w 0x1bea2c0c0531006 0x78c2f245838296 0x39c17482ca8b27 0x179e17f8ca88b2f)) (q (w 0x161654b85851335 0x68411e829717d9 0xea41d18a3a8bdb 0x184e1158c9e8bef) (w 0x30aa31ac93f0025 0x1d52320c5bd1cfa 0xfbc009464398ae 0x926124801287df)))) (q (q (q (w 0x4a127c24f0025 0x15c4009456f8ade 0x12d625a80128ae3 0x12ea12bc2570025) (w 0xf9400944bb8ab2 0xfa61f4801287cb 0x4a1f6c3ed0025 0xfcc00943f587ea)) (q (w 0x95612a801287e7 0x12e232bc9f70025 0x287400944b98ab2 0x1a9e53480128d0b) (w 0x4a375ca130025 0x2c2400946f1952e 0x1c3643d80128deb 0x4a38bcabf0025))) (q (q (w 0x28440094723919e 0x1cc642e80128e53 0x4a3a9cb030025 0x2db4009476d969a) (w 0x1e1e5cb80128eef 0x4a3c5cba30025 0x1e2400946bb8d76 0x1e6660280128f13)) (q (w 0x4a3d3cc6b0025 0x329400947c1983a 0x1f6653980128f97 0x4a3f5cc510025) (w 0x156465347ff995e 0x20465308012900b 0x4a409c8b50025 0x33ec0094821962e)))))))) (q (q (q (q (q (q (q (w 0x20f650c8012905f 0x4a41fcce30025 0x2fd400946ab8d56 0x1a3634680129097) (w 0x4a428c8bf0025 0x229c00948579a22 0xd601a801290b3 0x4a42ec99b0025)) (q (w 0x2d0c00946738ce6 0x229e6f0801290f7 0x4a448c8910025 0x43c00943ad875a) (w 0x22d64c28012821f 0x4a44fc89f0025 0x93400948bf94d6 0x233e4be8012849b))) (q (q (w 0x16f2088c1110025 0x27c400945bd8ab2 0x247650a801291c7 0x4a49ac9490025) (w 0x64c009493d986e 0x107620e80128327 0x4a49bc9370025 0x74c009425384a6)) (q (w 0x4f62ac813c83a7 0x4a114c2290025 0x2ff4009493f9b4e 0x25366a680129293) (w 0x4a0dbc1b70025 0x2a2c00945658aca 0x25ae6aa801292b7 0x4a4bbccf10025)))) (q (q (q (w 0x156403e497d9916 0x1fe03f801280fb 0x4a043c0870025 0x9fc00941198232) (w 0x157e2af801284ff 0x1902009c5850025 0x376441845598ab2 0x19061f7837c8b0b)) (q (w 0x26f24c2c29f142d 0x142c166498f81f6 0x142e070848705e2 0x1f4c05888a11789) (w 0x3f41f88bb49337 0x1c7424987da9367 0x1f3409580ef129a 0x1eb43ee87d31366))) (q (q (w 0x1f4e4cd80b1131e 0xdea0a0c1410039 0x1b7c252437b825a 0x240466246df9272) (w 0x111c411499b8c46 0x1a4c16449bf902e 0xf7c49187808d27 0x1cca4ecc481088e)) (q (w 0x52a404c8311012 0x3642cd49f1829e 0x16c206cc57715c2 0x2e9a4fac59b03c6) (w 0x27de38c87930262 0xe94501c0ef14f9 0x15c21d2c9f70f26 0x7cc18149f780ee))))) (q (q (q (q (w 0xae613882b883e7 0xec411689910aad 0x37d4536422d879a 0x1f6a181c7c30f6e) (w 0x164435f499199b2 0x2ec3e64a118d6e 0x284e63088168177 0x163250ac0e11045)) (q (w 0x20043e4841f883e 0xa7c20f4a17954e 0x285650a8732883f 0x106c0698a570d9d) (w 0xa0c25982808837 0x50464887ce8967 0x1cc41f41418b06 0x1e8a367c26d075a))) (q (q (w 0x1b3a50cc7a50a72 0x27cc3b94a1d8f42 0xdcc1bb841d063a 0x15c41ab8415065a) (w 0x1c403b843d107a 0x227c239885701fa 0x12da1abc3ef0f42 0x28741f78a0b10e6)) (q (w 0x2ca220ec263107a 0x1dce50e841d096a 0x17845208ac30e75 0xe942ce86490d92) (w 0x1e7441e808f08f2 0x1eac58f871905e2 0x1cc450e84b70676 0xbc61ab87a104c6)))) (q (q (q (w 0x15c411b8023174d 0x1e7c3c882f10aea 0x1c641f787950eb6 0xcec3d5879d163e) (w 0x98c3988a1d096e 0x384c3b983570f42 0x1074131883d0ee6 0xd5e04d8b1085e3)) (q (w 0xe241ab84890f55 0x1e7c1ef8a770952 0x6441d287950eb6 0xc943f5435785e2) (w 0x15d42c586a709e6 0x21d421483d510ba 0xd5c3328669122e 0x64425a87a91242))) (q (q (w 0x1e74202839d05e2 0x9bc62c8bce86af 0xcb41f4872910ba 0x1c340d68b2b09f6) (w 0xccc3d184b50392 0x6443d08357065e 0x1a0457c41ad85e2 0x1e543cf8d0d1552)) (q (w 0xcce43a81c98f52 0xa1c142823d1be9 0xd662bb835886af 0x10765ee898b1ab5) (w 0x12ea324cc1f0a1d 0x111c35f4731915e 0xf6c569477394f2 0x8bc29b8cca915f)))))) (q (q (q (q (q (w 0x282e14f830e8a6f 0x1bec3ee83db06b1 0x19543158a0b0f9a 0x287613d832f05fa) (w 0x28d2503c4bb140d 0x188c17e830f05c2 0xa1430689010ca6 0x3094047812d151e)) (q (w 0x326409581270496 0xcbc3d487db01f6 0xbf6503818b02fa 0x12ec17e83cf09d1) (w 0x32a407d8b8a85fb 0x7344e58ce919e6 0x2bc4e342fd85fa 0x188c505837e879f))) (q (q (w 0xa141708901143a 0x281c0be80bd1cca 0x22f40968c25151e 0x3ec0958e3f011e) (w 0xbf61e7819105fa 0x28121e7c577133d 0x267e4b78e49090e 0x1e124e3cc25151d)) (q (w 0xb845e2896f0ee6 0x49c09689c70d7e 0x271e4e5821505a6 0x230e5e280fb1185) (w 0x2b844cf8e131895 0x25bc1888625124a 0x86c4618b0b0d7e 0xb8417f826b138e)))) (q (q (q (w 0x3ec093812d0256 0x1c1a461c2fd0322 0x201464c817b0c0e 0x14dc10b499f9836) (w 0x54c4cf8ce90316 0x49c09688c3060e 0x399c17e82e101f6 0x63c39883608317)) (q (w 0x62e00d82fd0316 0x2ee2183c3bd0951 0x2d2450547319d06 0x267e0478b3c9187) (w 0x20ec4e3ce710035 0x132426285390a82 0x281e4808bdc940b 0x187626484c50c39))) (q (q (w 0x281419784e9106d 0x131430686530852 0x260c3834a1d898e 0x21b404780970e9a) (w 0x135c3958a1d0506 0x20a460d8b8f1b9a 0x17141ea8937046e 0x5e40bb87ff1256)) (q (w 0x132c40887a102e6 0x377c41d4811898a 0x20ec30e87f8943b 0x187600d8ddf0a86) (w 0x28ae3308a0519c1 0x5cc26384c50c3a 0x163a519c17902ee 0x37341e18c150366))))) (q (q (q (q (w 0x1fe45aa82fd1256 0x20ec502853b106e 0x132426384c51ce2 0x204440288430f42) (w 0x5e460d8b8f125e 0x18740bb8a3302e6 0x30540be8ce68367 0xbf448084eb1256)) (q (w 0x14dc311883716aa 0x1b940a88313140a 0x306c263821b0462 0x20a40bb817902e6) (w 0xbf626484c51ce2 0x22145028bdf1b99 0xc9c37283d302a2 0x5e40b98c1b0656))) (q (q (w 0x210c1db882902ee 0xf3429d87f8864f 0xbf42ab8805064e 0x5e40bb8173098e) (w 0x13242628e711076 0x5cc60d827d171e 0x1e8217ec17702f2 0x131c26282fd1456)) (q (w 0xbf60bc817702e6 0xdac4958dcd1c35 0x20ec3fc841117be 0x13a41978ddf0a86) (w 0x5cc2628179106e 0x20a423f84c702ee 0x6cc40d85410036 0x5e40bb8173125e)))) (q (q (q (w 0x13143b682fd0036 0xf8c3a641b38996 0x36c073872b0e0e 0x11fc0ee8d4b0c9a) (w 0x6ec1b583791036 0x20ec3fc851d0822 0x132426285390a7e 0x5cc60d82e91052)) (q (w 0x6cc3dd817702f2 0x5e40bb8173125e 0x325450e41dd9086 0x13140bb81b30992) (w 0x24dc03d85c485fb 0x20ec45682c8864f 0x2f7430488710c2e 0x2e3c1938805047a))) (q (q (w 0x5f417e86610f42 0x13140ee883709d6 0x1eec17484c9098e 0x5cc4978c1b0366) (w 0x19620b9c17902ee 0x35820bbc86f01ce 0x216a0bcc01b1bbe 0x3a0c3d641b3902a)) (q (w 0x34cc25341dd8e62 0x3b439f42fd8dc6 0x12a4491842a81db 0x16442bb81b2864f) (w 0xddc564432b8b1a 0xcb60b9832c8787 0x291a1e9c17310f9 0x5cc45143e382e6))))))) (q (q (q (q (q (q (w 0x10ae0b986f08823 0x217a0bdc17302f5 0x5cc58f44c582e6 0x13260b988a0898f) (w 0x2f02265c173168d 0x5cc5da453782e6 0x10ce0b984328b8b 0x2cc230ec1731375)) (q (w 0x5cc4fe465982e6 0x1b960b98cbe8dc7 0x2d9a378c173107d 0x5cc108470782e6) (w 0x1cae0b988908423 0x932284c1730a11 0x5cc46c424d82e6 0x1d360b98af08e63))) (q (q (w 0x3912033c17300cd 0x5cc0f547a182e6 0x1eee0b98e7283d7 0x32023fcc1731cd1) (w 0x5cc4a4480582e6 0x15960b985649023 0x39821b3c17306cd 0x5cc13f481b82e6)) (q (w 0x4e0b9801284ff 0x26ca03fc17300fd 0x5cc577482982e6 0x91e0b98246906f) (w 0x1f020b9c1730d9d 0x25c28846cf84d2 0x391c4338a408a23 0x302098c131013a)))) (q (q (q (w 0x20ee1c480bf1cf6 0x6c6ef85411981 0xc6418d8b90907f 0x217e05884c89087) (w 0x1f7a433c0530e81 0x11bc3f0487d8a76 0x3ec702856a9123 0x1d02450c07100f2)) (q (w 0x282c096813f024e 0x1f1c450878905c2 0x197c478862b0cca 0xc5c3f1847f08ca) (w 0x198c2b848a18632 0x215c1fa87890cc7 0x1fb43f288a10202 0x2242450c2570fde))) (q (q (w 0x1ab42c7843f088e 0xa7c2bb884312fe 0x1f1c3f687e50fde 0x1c7a448c8a110fa) (w 0x36c0a989dd05ce 0x1d0437e812b0252 0x318c047809d012e 0x1a9435185b70ca6)) (q (w 0xc6418d823d0ace 0x220c22387ec9143 0x3f438f87e50fc6 0x4a437e812d02a6) (w 0xc6404780970256 0x1f8a441c8910f5e 0xc5c06d846b01fa 0x1a5438f48a38632))))) (q (q (q (q (w 0x1f1c3f68153053e 0x22b6093812d0f5e 0x1bf44f9829d13d9 0x183c4a288a3115a) (w 0x318c32a864f0c56 0x377c3e385011106 0xb0c43648839122 0x2a6c161830e9147)) (q (w 0x1f1c43687e5027e 0xb0c14f87ec8587 0x195431585e10c1e 0x1d04161c09d18c6) (w 0x22443d787c71106 0xcf445283d29107 0xf438f48ad88de 0x28fc0ae80db01ba))) (q (q (w 0x104c20b83b7079a 0x1f9420888a50766 0x474237843f067a 0x22b437e81370122) (w 0x22443d788830fc2 0x1d0201ec7c710fa 0x220c3f0803d10be 0x11c36d403d90fa)) (q (w 0x272c3d741378462 0x316422f826e82bb 0xfbc25a885d126a 0x2f2c59987ae84df) (w 0x9bc70787e28823 0x188c478897f1086 0x1fb43f7829f0822 0x1fa418c83170f8e)))) (q (q (q (w 0x1f1a137c7e5007a 0x393c3f64413827e 0x272c3d787ef0f8e 0x11c31586db0462) (w 0x1f8404e8c630caa 0x1fa43f2841304de 0xb0c3f04047807a 0x1592137c7c708de)) (q (w 0x842161c4b51522 0x1f8c19e837916ae 0x8f445081db0fc2 0xc6418d826f0586) (w 0x1f7c0fe803d0fd2 0x574023c7c7008e 0x10420aec03d0fd2 0x18d414f88431302))) (q (q (w 0x7342a587ed0fde 0x1b6c09d803d0fd2 0x4ee0ae87c70462 0x11e09d80470f5d) (w 0x4ee18c831b13a1 0x27423589471b55 0x11bc3f187e101ce 0xc6418b82c31b32)) (q (w 0x1fa425a82c1008e 0x14c3ef415d807a 0x11c3bc815d03b7 0xc6418b80ea82bb) (w 0x8f410582ce81d7 0x11c3bc86a50b6e 0x842137c15d0276 0x1c7c20784c70672)))))) (q (q (q (q (q (w 0x36c06e89e908ea 0x3ac3f1837904de 0x1a8c32e80530fbe 0xf43f4815d0276) (w 0x1fa209dc0470ef2 0x9fa0aec03d100a 0x2cac3ff832d0832 0x572137c4b50dea)) (q (w 0x1de402987df0202 0x4ee09d87af008e 0x22cc3f7847f0fc9 0xc6418b8315013a) (w 0xc120aec13b0fc6 0x1fbc3f28e6b08fe 0x10fc18c831707a6 0x1f8419e846f18d2))) (q (q (w 0x47401e87e902ba 0x1de40ed813b0fc6 0x1c042b74047808e 0x163c2798575127a) (w 0x245c30786ad0b9e 0xa7c22384290caa 0xc543e387ed0fca 0xf43f484b50632)) (q (w 0xb0c237413b8fc2 0x1d044c7813a82bb 0x6c4166427f808e 0x18ac2db81bb1c9e) (w 0x1bf432f86350156 0x16e432684650a4a 0x1f943f782e908fe 0xc6418b87c70fda)))) (q (q (q (w 0x5cc3f180470e82 0x1ebc01e87e9096a 0x104209dc13b04fe 0x1f7c2a1877906f6) (w 0x10fc22387e108de 0x25fc31586ad0b1e 0xa7c42185770d4a 0x1f1c3f687e50fde)) (q (w 0x1fa402387410276 0x126c38f403d807a 0x4fc0a487af0e82 0x1bf420887e117ba) (w 0x1fa43bc844709aa 0x15042c7858d1346 0x18ac30786ad0a72 0x210c2bb86a512fe))) (q (q (w 0x10fc4674047853e 0xc6418b8e0e8277 0x1f8c439883c8363 0x104431188f10362) (w 0x150429f87790fbe 0x4fc3f787e50f8e 0x1f1c21f813b0e82 0x27fc263413b8fca)) (q (w 0x9fe1f783791132 0x27c43a08a670db5 0x11fc182813f02a2 0x14fc3ef827f0fc6) (w 0xc5c09d84d70e3e 0x1fbc3f287c70632 0xb0e29c87e88277 0x1d02207c7e70276))))) (q (q (q (q (w 0x339c1428411133e 0x1fa42a084d50ef2 0x183c35685cf0a72 0x10a432a89170c56) (w 0x11c20787e1088e 0x1fb43f287ef053e 0x1f9c18c83150f8e 0x36c684403d807a)) (q (w 0x11e1bc84cb0a46 0xed618c83150769 0x103e4a683f513d1 0x1fa2209c5751095) (w 0xab409d44179bbe 0x1f9c1e987ed0dfa 0x1f1c137825306ee 0x6dc2e8413b913e))) (q (q (w 0x4ec129c2290166 0x1e5209dc03d0f2a 0x1fba129c03d04a6 0x19ec17381bb1126) (w 0x36c3d7871f0aea 0x3dc12985710dc6 0x954059872b0202 0x1e543e3813b08f2)) (q (w 0x260a09dc3ef007a 0x53c38f86fd0152 0xf43ca87c70292 0x106649183de84a7) (w 0x18d63f6849b876a 0x1f94471847904a6 0x2b8a129c13b0fc2 0x28465446f58a62)))) (q (q (q (w 0x1fba380c6f50a46 0x126c22387c704ba 0x2d4c3ef449b876a 0xb0c3f3853f0e57) (w 0x126c14a807f0fce 0x199444383b7027e 0x1f8422383b5122e 0x1f9412987410276)) (q (w 0xb0e01e87950f8e 0x1de420b80530e55 0x199444383b70586 0x1f8422383b5122e) (w 0x1f1c12987410276 0x1fba09dc7ed0fca 0x9240bd425388fe 0x1fc62c8a750f82))) (q (q (w 0x150c3f48779096a 0x1f7c01e87950a76 0x6c44a383b48587 0x4ec3f187ef0fca) (w 0xb0c23787e10fda 0x126e12488508587 0x1d424d82550fb1 0x1e5425a878b0856)) (q (w 0x1db224dc2c3007a 0x161e16187870b0e 0x1f0448f86e503a1 0x1d42c381750492) (w 0xf43ca87870d4e 0x1b922c3c49b0586 0x247c0e881d304e2 0x742353c24902ea))))))))) (q (q (q (q (q (q (q (q (w 0x234c4f0807f03a6 0x1a9c03a8571082a 0x44a0bac1750492 0x7b406580c912ee) (w 0x32a415f871f03de 0xc5c3d78c2116d2 0x1e540dd813b0fc6 0x1d441740c9807a)) (q (w 0x63c03f80c90dd6 0x161c0ba8e4b1bbe 0x1fbc161803d0f2a 0x1f2a064c49b0fd2) (w 0x6c43f24175998e 0x1ebc468862311e2 0xa5410d822b02ea 0x1f1c0c7807f0426))) (q (q (w 0x4ec3f1803d0f2a 0x1fa40648ddf0fde 0x11e425140c98936 0xf400a87948277) (w 0x3263f280c90fda 0xf43ca80ef1195 0xf4643879482eb 0x32442187ee83a3)) (q (w 0x7b607789c083a7 0x193c34f81d30fd9 0x54c37e84490852 0x1f8418c831503a2) (w 0x13220bac7e502ea 0xf43ca81d1816a 0x150c26487de83a7 0x1e5405a891f0ef2)))) (q (q (q (w 0x124431a41ef807a 0x1f843e381490fde 0x1f940ba871f03de 0xa2c15a80c283df) (w 0x30c4f587ec8187 0x2bc09481750fca 0xf43ca85410ef2 0x30c65c87308187)) (q (w 0x14e42a087e90ef2 0x1f9a061c03d0f2a 0x1fb2061c0c303de 0x10420f7c7e1076a) (w 0x1de45e687ef052a 0x1f7c29d85430fd2 0x1f1c0f780b503a6 0x1eba0e9c03d0f2a))) (q (q (w 0x3fc4318b53008e 0x4ac06d846b0fc6 0x14fc3f487df015e 0x74c3f384b90a72) (w 0x18ac2db86530cba 0x8dc2b386a50d46 0x5d438f81490186 0x1f1c18c831b062e)) (q (w 0x1f94064803d0f2a 0x30e1738a94808f 0x11fc52a85770fd9 0xc6418d83170fde) (w 0x1f8a0bac7e50192 0x32425c81750cd6 0x14fc3ef85390fd2 0x13240f741758fce))))) (q (q (q (q (w 0x3ac047865b1222 0x4fc18c831702ee 0x1f943e380470e82 0xf3436d40eb82ea) (w 0x11c3a0804516a6 0x48406d89e882ef 0x1f8a0e9c08f00ea 0x3ae3d780eb02ee)) (q (w 0x5de1bb83e308e5 0x11c3a080eb03b5 0x84e023886681d7 0xa2e23784c511fd) (w 0x2cec33c89790f75 0xf43ca89e90796 0x84c3ef810106f2 0x94c18240eb81d6))) (q (q (w 0xc6418b846f087e 0x1f1c0238741027e 0x94e3f181750fca 0x1fbc0d8894703dd) (w 0x1f8c10987df04a6 0x76a075c7e501d6 0x151c21f87e108de 0xc5c18a847f060a)) (q (w 0x1d0409f80c90632 0x5d43f287c7008e 0x6c63f780eb011e 0x1f7c0d888730fc5) (w 0x7f420b80eb0426 0x164414a8bcc81d7 0x27e421f84f30166 0x250a0d8c18f08de)))) (q (q (q (w 0x1e540238741026e 0x3ac3bc8175007a 0x1f7c0d887ec826f 0x194c35681ef026e) (w 0x8dc2b386a312fe 0x1f9406483190636 0x1e540ba80eb0ef2 0x2cc0f740c9807a)) (q (w 0x32f414a861f0caa 0x1d0409f80c9123e 0x63c3f287c7008e 0x3ac3bc803d0f2a) (w 0x4046ff403d82ea 0x3261ba832c808f 0x179c12640eb8672 0x163c2bd85f2826f))) (q (q (w 0x11b437141758b22 0x30b45c5817a8363 0x195a0edc1cd19d2 0xf9c55141ef86f2) (w 0x94e51881208427 0xa1c673802704b5 0xf42f0860f1536 0x20cc45a8c0284b7)) (q (w 0x39c12942c385c2 0x11fc5408384862b 0x11f423d8a9c862f 0xd8c5aa4319807a) (w 0x2cc6f9431b88de 0xfcc4ad842a86c7 0x31343e643b5896a 0x23c26443e38f9e)))))) (q (q (q (q (q (w 0x15ba208c19107cf 0x16ca20bc2370aea 0x482236c16f045e 0x2bda24dc2831236) (w 0x16b434544a397c2 0x1c1c3802b03ce 0x484234810d0b3e 0x176447885d3124a)) (q (w 0xf424386230c4a 0x22641cb8b52821b 0x20f42a984b71036 0x1e403b807104da) (w 0xc3c0d0895c83cf 0x9b631585b70622 0xe5e01e82c51c85 0x13e2264c88907bd))) (q (q (w 0x269c43645478d06 0x16ce0dd8b8c8b0f 0x11cc1e183eb0659 0x23dc06143c3898e) (w 0x4ec23945d39ac6 0x10b421783d50742 0x179e4cd86948277 0x18d623f88e91665)) (q (w 0xc62329c5730bb5 0x163c252838504be 0x17641a388750cca 0x245451f8a6f0bba) (w 0xc6232bc09d1536 0x12941c2825f069a 0x21d4332858f0b22 0x28fc24d85dd0bb2)))) (q (q (q (w 0xf433f468b8242 0x601e80008cff 0x16ba2d6c03d0b59 0xf419045af807a) (w 0x18de01e86368643 0x18e2353c03d1259 0xf42f44639807a 0x168601e85a08bd3)) (q (w 0xc2a36dc03d1639 0xf45c1430b807a 0xce01e80328dc7 0x2b5a34bc03d0d2d) (w 0xf468646eb807a 0x1c7e01e8d248dfb 0x27ea011c03d0045 0xf43b1472b807a))) (q (q (w 0x4ce01e81328e83 0x122a281c03d0a05 0xf4516448b807a 0x1de601e8ad88ec7) (w 0x3a2301c03d0c05 0xf431740e9807a 0x1e1e01e8e3c8c5f 0x1523c5c03d1c85)) (q (w 0xf40f04055807a 0x145e01e851683c3 0x8fa3cac03d199d 0xf4162423f807a) (w 0x1ebe01e8d46858b 0x3620f8c03d03e1 0xf441d40d9807a 0x1f06311830e807b))))) (q (q (q (q (w 0x183c3e3c2370505 0x1f2e2ba866f0ae2 0x199405f81090949 0x2d142ee85d90b92) (w 0x4fc14e8091175e 0x17264bd801a8213 0x33da0a1c11d0285 0x47413947d9820a)) (q (w 0x6de05981b684e7 0x38123efc11d1215 0x50c6cf47e181f6 0x13fe27f85328287) (w 0x14ce04e89131535 0x1d523f1c491130d 0x214a3f2cdc316de 0x1e943eb87bf1c9e))) (q (q (w 0x63c30f47e790aa 0x1fa602685ae8c3f 0x11ca3f6c3a30951 0x168435347ef87de) (w 0x4fc3ee47ff9342 0x6a41dc7571066 0x7d427f483d93e6 0x19b447f81cf02de)) (q (w 0x5be1ba8323078a 0xdd614f86d30b1d 0x15c64181511175 0x13fe5918dd482a3) (w 0xb6164802d0595 0x8d2369c8ef0621 0x38b42cf48438052 0x30ec252485185de)))) (q (q (q (w 0x18a448b88e5085a 0x11f431748638c46 0x1294254834f0006 0x172c47280c1017e) (w 0xa0c24d80270c1a 0xf2013c0910272 0x1294254800301ca 0x177c47280c10242)) (q (w 0xe04881390b96 0x39423e855d14a5 0x17f42d083210486 0x102c04185bf0b82) (w 0x30405f8353000a 0x180a002c25f0272 0x2423e834d0ffe 0x48425284a901ca))) (q (q (w 0x171c2e685d90cde 0x1644142825f000a 0xc35a860d1346 0x115409c8091004e) (w 0x200415186fe8007 0x9e0778126800b 0xf605b84ab1cd5 0x160c0a28ac7118d)) (q (w 0x4fc39e403d807a 0x14fc56740838f5a 0x231c00b8065079a 0x3804117812d1bca) (w 0x23d471840b78512 0x78c1364139859a 0x15dc5aa896e845f 0x1ab42c8858f09e6))))))) (q (q (q (q (q (q (w 0x20a2121c4bb1202 0x13442b1425f8162 0xd4e048849a84db 0x39f46db853f1b8d) (w 0xd4e15183528817 0x2332268c8a91799 0x8f41a9455d9392 0x277446d8a0a86a7)) (q (w 0x29dc3a081f08b07 0x1dc442288e5009a 0x335416741f188fe 0x16fe306861b119a) (w 0x1be22e0c9cb0035 0x171e3e18d6f1816 0x16322fec8e5182d 0x18a435a83130be6))) (q (q (w 0x18ec35345fd8bfa 0x1f3407387ac8c5f 0x20a65ff801a8fff 0x27a2433c47f15c1) (w 0x15c243ec3f101ee 0x49a134c27504d2 0x158a13ac2c11882 0x27da0bfc17f1356)) (q (w 0x2bcc4d7488387e6 0x3804415488788ce 0x20e04187b69123 0x85c10c81af03d5) (w 0x86600c883683d7 0x7da24bc497098e 0x3a0424b811704d6 0x39ac096808507e2)))) (q (q (q (w 0x242c07b88c71216 0x6a135c12d1282 0x14ec5af4497973e 0x228629d8ace9133) (w 0x22961bd874d118d 0xe46452837b0721 0x1520cec19d0565 0x14d41964055830a)) (q (w 0x328c493418596e2 0x6145af42b3852a 0xdec44888c70a72 0x6141918218830b) (w 0xdec463812d1216 0x22420c2c37b1cd6 0x6141bd8acf0a7e 0x8660538552830b))) (q (q (w 0x10e419680791a9d 0xc8e05380850a6a 0x44c13881f300c5 0x4b421c80d300f2) (w 0x18e04280a70722 0x2d7a02fc12d00bd 0x158c29d84ad0a36 0x13cc2c586ad12fe)) (q (w 0x8f4118843f0aae 0xa2c5678bcd074a 0x2b041b6883b0aee 0x2b3c087806300be) (w 0xec1cc83930516 0xdec135832d0106 0x61429a80a70722 0x18e22d8c5e80bf))))) (q (q (q (q (w 0x43e567894d1131 0x2b3c29d852f16bd 0x20ec2798ba483e7 0x186443a82310aae) (w 0x6c48f83a513ba 0x2b3c08781f30a86 0x1dd4170808306da 0x46c21f80db00ee)) (q (w 0x17c01d8323022a 0xdec0968063065a 0x61429a80a70722 0x242c1bd88c7010a) (w 0x8c400d405f86f6 0xdec02f8e6a80c7 0x22c17f811280bf 0x44e19b832c821f))) (q (q (w 0x4b401c83010351 0x231c4858e6b00be 0x37dc0d780668237 0x43c08a817b002e) (w 0x4b407a80a7010a 0x231c4858e6b00be 0x92c10940678236 0x317c00b832d02f6)) (q (w 0x20dc07a80a7010a 0x46c033803b07a6 0x4b4735890b118e 0x1f84092401780be) (w 0x4b40a080ab04ea 0x5c5e9805f002e 0x5545e94017825a 0x10ec219843c8077)))) (q (q (q (w 0x524154872e80bf 0x1f5c5af877f167e 0x43e2ca82cc80cf 0xa1c1ef82eb0339) (w 0x182c33289dd10a2 0x17742ec8617124a 0x27454d8a6f0bb6 0xcbc7284115847a)) (q (w 0x46e1db84a10766 0x1e1c21783470951 0xa1a092c48d0e3e 0x52604e89010012) (w 0x10e20aac57714d9 0x39020c2c3f10162 0x1f1c2b8419d91ca 0x12943e58a6c8353))) (q (q (w 0x9ae307828283e7 0x163c13ac57710a9 0x82145c62710ea 0xb6c1ea86ad046e) (w 0x15dc07c8c650b1e 0x21546ae895f0fce 0x9f41458a0b05c2 0x863eb806708f2)) (q (w 0x205a145c23d050d 0x1c943e688251532 0x8ae115801a8553 0x6a0e3c1c70035) (w 0x33442874323985a 0x1ce4411437b916e 0x3b607687ce8723 0x36da1c9c2e90f09)))))) (q (q (q (q (q (w 0x18321ccc40b1542 0x394c66283a1033a 0x7e00f8384833b 0x26c21ccc3991c11) (w 0xc62219c4d309ba 0x34f45068267069e 0x2fc06084a5070a 0x245c2e686650d5a)) (q (w 0x25c73b8a3b0caa 0x76e0ed801a817f 0x4de09b83010499 0x15dc1858adf0f01) (w 0x25fc48b847f07b6 0x1fb2133c3850cca 0xdd421644a180d2 0xdd643a860b1222))) (q (q (w 0x258a26ecd1f0f69 0x1a9a287c01b0b02 0x1eda297cb130c8a 0x13440f544dd89ba) (w 0x205a2a9c18f179a 0xc242f6458190f2 0x374c25087b08613 0x1a41d186b88b2b)) (q (w 0x13766e984dc80d3 0x384448883750721 0xadc64c43919222 0x16444458bdc8b9b) (w 0x27414545ed89e6 0x37b4174875e8517 0x1ce6223857704ce 0x1e923bfc09d1afd)))) (q (q (q (w 0x41c0a3809d0a72 0x1e062bb889c828f 0x1ed46e983170f89 0x1a7433247c78f6e) (w 0x132445b41f383e6 0x195a34ec47f0993 0x441fe4657853e 0x300414284a9068e)) (q (w 0x38c48088e5085e 0x188c314825d091a 0xba472788c310d2 0x56c3be4011853e) (w 0x1fdc3b080108f97 0x2a0c676809d0942 0xd43b98bc50d7e 0x128654683de806b))) (q (q (w 0x95405280f71575 0x6b43cb47e187ea 0x111c00841ad813a 0x17be2f784b28023) (w 0x13fa3f6c08f0aa5 0xed419f44ff831e 0x12d40c78e1d0372 0x216c17489dc8373)) (q (w 0x266241bc7db0f52 0x9cc66d8879811e 0x22666f78df89117 0x2276418840d189d) (w 0x165a44cc0ad1131 0x176c30b854f0a9a 0x357c6d7454d90de 0x6c27f807d0a9a))))) (q (q (q (q (w 0x150c00d87ed0a86 0x29e46ae8c4e89ff 0xbd422985fc8fdb 0x11fc4c38c2b05e6) (w 0x1f0c6fa87c50aee 0x13343db875d0f5a 0x2f740cd85ee8bfb 0x7c4314860d0626)) (q (w 0x160c24d82e505c6 0x21143d5823d053e 0x150c627847f0ee2 0xba42c141f181ce) (w 0x7c4419879d114b 0x11fc62741f181ce 0x22ee3e787dd1153 0x17f4073889d03e2))) (q (q (w 0x11aa0f8c4cd09fe 0x357c1d28e3b074e 0x20c1b683db01ce 0x7c400b8191118e) (w 0x7c62a1801b023a 0x39c17488790a99 0x6e4676896f074f 0x642235c01b00b6)) (q (w 0xed427fc7b70b2a 0x11ac29d87bf0f22 0x15361ce854303e2 0x16563ce88a90f55) (w 0x35cc38880910d15 0xed440a45fd908a 0x1a2e42288330d16 0x27440ac3b50321)))) (q (q (q (w 0x21e42a7868a90f3 0x1fb2345c29f01ce 0x22ea3f6c53b073a 0x22742ca87ed0d16) (w 0x7c4235854d01ce 0x35a235c39d0a86 0x10ac15d817b00ea 0xc943d384fb0032)) (q (w 0x34a06bc4b518b2 0x22c367845d00ea 0x1fac27e817b0026 0x2d7c25a8c5901ae) (w 0x242c00b812d1cd6 0x4740f8846b118e 0x150c00d853b073a 0x311415687848117))) (q (q (w 0x2fc206bc8230e06 0x222a0f8c18f1cc6 0x176449280d9020a 0x188c312845708a2) (w 0x35c1568b33120a 0x15dc17481f10e06 0x20640c78613104a 0x362082c8230f6a)) (q (w 0x24943ec86e30e3e 0x2642c183510802 0x107c48289870c4a 0x15dc7278e5505d2) (w 0x4143cd829f104a 0x208c3da88190eca 0xaee08e8b1883e3 0x1e6c43c80111029)))))))) (q (q (q (q (q (q (w 0x7c440b88250372 0x1f3462588230576 0x22c3b288190f6a 0x22e1ce85430036) (w 0x20043cb8e4f1005 0x35aa0f8c7c90f62 0x5e2192c8011132 0xf4c37c4179832e)) (q (w 0x2e6c4a58091078a 0x1f0c237833d087e 0xa7c66f44518f22 0x11764908447047a) (w 0x396a235cc8f0765 0x16b45c08c9b05ca 0x19bc020862b0b42 0xedc1e686b90daa))) (q (q (w 0x1e7c3ad809b08d6 0x11743bf8d7f0f3a 0x11761ed80e7023a 0xba41d385830f2d) (w 0x35c440088030a1e 0x143e08e87c90f62 0xaac1e983810bc9 0x79461582f31ace)) (q (w 0x1edc18b847f1bda 0x1f0c3ae846f087e 0x11fc18541e58a02 0x6443ae87b71ba6) (w 0x15dc266850103ca 0x141470d41e58f86 0x1f1c197819108fe 0x38745ea87b71ba6)))) (q (q (q (w 0x12ec3df8ddf031e 0x1f0c3e2857703ca 0xc5e045850f0f5a 0xe0669d83a70035) (w 0x34522a6c7db10b6 0x34ec1d98595879a 0x134449745a18036 0x253c1d386130166)) (q (w 0xcf42d0833d031e 0xf540598a488b43 0x39c2d087dd07c6 0x6a059c46f087e) (w 0x23c23585530b2a 0x39c22387391afe 0xe04419459587b6 0x2cc0c885950f9e))) (q (q (w 0xe0442a40b38a02 0x34a46ef45958fae 0x153405984bb0b2a 0x2ce045850f062e) (w 0x11440c8809d09b9 0x37d43e281e50976 0x22c28787ad0f22 0x22dc20841e58166)) (q (w 0x20dc30d85df10de 0x2de218bc0e70f52 0x104622c83d30c3a 0x104437d44518e22) (w 0x98c1a98451114a 0x1f72208c46f067a 0x64422e879306f6 0xa7c12188cc86f7))))) (q (q (q (q (w 0x90c45686fa8487 0x8f41a98bd502fa 0x104421f82630976 0x39c18b837b08de) (w 0x22c28780b303ca 0x20b422389148167 0x200a0f2c8530f4a 0x1fd2121c7c90702)) (q (w 0x21e43fe85731cfa 0x2a9c0f8854f0c4a 0x200c17482430f2e 0x4743e487b11ae2) (w 0x1c32121c0b30116 0x1ca4196833909f6 0xc5e25a8a9104aa 0xd4e0598243086e))) (q (q (w 0xdee3db8dd30709 0x1fc14a861f0cde 0x1efc1a98ddf0f8a 0x2cc12183170f5a) (w 0x17a40b58ada8703 0x11ec23e83c10632 0x163c2c884a50d72 0x211442d81b31066)) (q (w 0x187c377866f0d6e 0x1fc02d8295074e 0x64426681fd1abe 0x5ac6ef859482d7) (w 0x90c18b838106a6 0xe542ab416b8166 0x86c279861d0422 0xc4c2c8845907a6)))) (q (q (q (w 0xc31588750df2 0xe1426b866f0cd2 0x1edc3ae87b9087e 0x1f0c3e287911bea) (w 0x153c41942118f5a 0x2a3c524808f147e 0xf1430e83d307ca 0x11bc21f894b076e)) (q (w 0x259c475431981ce 0x252c23f83d5076e 0x11bc21f87cf07c6 0x84418c87dd01ce) (w 0x90c059846f067a 0x68c2d5421182d6 0xbd4189886d0b9e 0x15fc315860f10ea))) (q (q (w 0x29b433786691186 0x6443db837b08fe 0xc663e1875d0f72 0x1eb43e287911bea) (w 0x1eaa1a9c16b0166 0x5ea1c0c85b0d16 0xe561f6801308be 0x31641d98339065a)) (q (w 0x18721d3c4b51522 0x12d462c83a7072a 0x20cc32b87aa872b 0xe9e42d88450366) (w 0x1ea42068653116d 0x15cc33343e381ce 0x24843ce847f070a 0x2742a743e581ce)))))) (q (q (q (q (q (w 0xf8c1f2829f0823 0xcbc0f283a705d2 0x1f3a0f2c0e70766 0x1e4c3ee87db0d3a) (w 0xda0f2c1e507c7 0x7940c844519172 0x8441ca835302d6 0x1e9222cc0b30486)) (q (w 0xe3449343e587ca 0xba41f2809d0a9e 0x28fa1f2c0e7074e 0x1f6c3e7809d088e) (w 0x11641db83e50f26 0x6441a980e7072a 0x5ac12180b30422 0xf8c69d838088b3))) (q (q (w 0xedc1f28e888703 0x6441a9838103ca 0x2cc22c801b0422 0x34a2059c16b0486) (w 0x35a082c1050976 0x35b20b5c817115a 0x2ecc3108a29149a 0x35c1d98d3917e2)) (q (w 0x26fc3c28295102e 0xba4411816b0322 0x169433741e58f6a 0xedc1e686b90dc2) (w 0x6c411881703ca 0x1ed4174816b0322 0x5ac6ef881e82d7 0x3a082c825020a)))) (q (q (q (w 0x1a9c31d864507c2 0xf7c1df83c10912 0x206440b89bf0d72 0x19bc21b81911046) (w 0x1b8414a861f0caa 0x20942668d5f00fe 0x377c3f98105062e 0x1fcc0828317103e)) (q (w 0x41605987cd0116 0x2d5421f817d0bd9 0x205a0b5c46f17aa 0x796237843f0eb2) (w 0x64469f8011102d 0x393c31488e503ca 0x208c082879b104a 0x20643f987b50f9a))) (q (q (w 0x2ce04580b30eca 0x38c2082c11d159d 0x1ab437588f1090a 0x33bc279832b132a) (w 0x5ec0eb85310466 0x110c0698295056a 0x14042bb843f0896 0x4b4042846b014a)) (q (w 0x5c0c883db079a 0xdb441d8e6b0172 0x357c41d82e912e6 0xaec09f808301ce) (w 0x4143ef811d118e 0x364a0f2c0b30116 0x16dc2c7858b10a2 0x197c35686bd0476))))) (q (q (w 0x111c7188861110e 0xf6c49487cf08fe 0x1f443af80170322 0x1eb43ed87dd0aee) (w 0xf3415d81e50ffe 0x41413e811d118e 0x25ca0f2c0b30116 0x231c6af813f062e)) (q (w 0x2cc08281e5023a 0xc5c74442118116 0x357c00d81e50422 0x2cc082811d118e) (w 0x1e58116 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363152390),(1,164713282907300581937537245383196120678425),(2,927825091356991543),(7,846849518089030855946956030024),(8,1393961288191071237026515345867653634431639574),(9,1058472920119418994),(10,126456119107681),(11,1761313),(13,1425454),(14,1277980),(15,309514329630174497402702463008),(16,4746383463504526401794694638403639),(17,309515236545769524621889232925),(18,4649849668905177246855952763819621033412083729),(19,10738720925),(22,1414163272303001611),(25,247603725368623709387250311174),(26,38884097513655848095231757461201018912),(27,12618117929805699014681),(29,118208171581585),(30,1179681),(35,1058466321506164911),(36,170158797597620390137328398109107162447898),(37,1712192),(42,255039224175619857031794655242),(45,127005874454574),(46,130869429999517199419834399),(47,118211393142934),(48,932341889620869256),(49,11879456814),(51,128649974784033),(52,299610809205206494857937551391),(54,6899870500373311791134),(62,1040432126954569774),(63,1040432681274695794),(64,58654213782778251633642296189116481565),(65,102265185058849),(67,7748465774756885626994),(68,129757942775889),(69,1040451373172908063),(70,65289853400915678606860438),(80,100617059385513),(81,127007486197961),(89,1040451373172523039),(91,788222854126379041),(92,1040432130579177617),(93,981870484969185307),(94,12215115830),(95,164715609056293214608402239853931062886425),(97,11584848044704326213661),(98,217903744039531901117022855194),(99,86748064946293707244830742),(100,1058462474557808840),(102,14905428604010761609222),(104,3579439765654531617179110517549393493321203744),(107,4421941665151181959016831261311008),(108,517249969361716922252418954640481151582236),(116,14942272559708702466054),(117,8671010162719537586375),(118,8670789456647290773568),(129,15705358542),(130,113254932422687),(131,128658296782878),(132,240186966387719739778397323289),(133,777500097263769103972054827067),(134,53337808894540999463727531619241926682),(135,4237569029563800474965969709925440927150850065),(136,1053945128820097138),(137,968390482010407111),(138,93546610447365407402543579115395911905928722279251992),(140,121510330515570),(141,34396107108227596510252867912024383510),(145,716157013416132753),(146,67797768039999964398932169738355474454),(151,1072109273214080734491128037431),(152,26296534919090934823247901),(153,247605841542286926641138581510),(154,86871620321313),(155,68613440133636077340803186),(156,284754017687187867269845041178),(157,7140254997666629847310661516386326),(158,94904919883651758474739738),(160,10470228001),(161,65893172486485231494725663),(162,10470162465),(163,8634112154476527411223),(164,15237402448291596328967),(165,83567246057496),(166,104576326557677776622018591),(168,510068776465049429567603081233),(170,309521584070576447957741535264),(174,1058472920455176306),(178,203417369329699),(179,69521130730622216419066004),(181,4685796232328693161147684136353847),(182,14905419600110310195234),(183,8670938102376586231982),(185,124259512541298),(186,62476170258210127769589112657001414690),(187,581898317464849825275187888282),(188,1053956125547151391),(189,12081004712),(191,276895188119542529707702894009510433681369394770706466),(194,120411020517535),(195,10847144907794660253702),(197,69823362131476081516896302),(200,1753174),(201,102816619053134),(203,13893157009),(206,156546007458148055864755836975851614969878),(211,11745444009),(212,93700753977060328970051606),(213,1035919732711039073),(214,581898014753630906328421752855),(216,8154447287109207810198),(217,14362312793),(218,8597025012095827361942),(219,127008022913138),(220,8671010159419391860850),(224,8633913962000344662043),(226,10994736874783114616842),(227,102815948431406),(228,62477407509958680832727770880264437814),(232,1040449725315604639),(233,86446867058562757462065183),(237,129205166882862),(238,12483526717),(240,3166841946426044148029137236295895989476368410),(242,1040451373173760031),(243,1035948325248131186),(244,128452353101016640017219596),(245,101716906598566),(246,12282224797),(247,8670956121173276180594),(248,11806844050964147191840),(249,3936246243149711280171542755869999340584165398),(250,129206173704365),(251,66497783078335928956305556),(252,1067457027952148576),(253,1058448728380383377),(255,6369444173129812637842476311650351),(257,401447),(265,7933059316282608001174),(268,1035946125620879474),(275,247603725700719154157431570448),(276,1053960524197716082),(277,11879686190),(278,70729798219254223424815249),(279,589388003217035608222901295356299104829472),(282,262473513392659557448776220682),(287,17531416866987304116371462),(288,1378164161762459699),(290,12282232991),(291,968390482010407057),(292,100617462112370),(294,6936818041063652671602),(295,12148170866),(297,18136064199188913963876374),(298,12282388594),(299,12550824050),(301,71946777681972486200700469567958466566),(302,849264650346164774728439889952),(303,127008291610783),(305,14564114486),(306,114859759342597481028821024),(307,170161290366645055612344402610657182367776),(308,115461137539186),(309,1950089428668399638),(310,111829918476949987696984103),(311,1058472920723677298),(313,981886983817388059),(314,1053908841110855786),(317,128657491878086),(319,8670956121173276205170),(324,15503581353),(325,93695994163116321102151711),(338,11806208973589042167833),(340,981870486714253360),(343,2028399433919380983149711151349784),(344,126457662865432),(345,968371786687971385),(348,103916265455784),(349,119852807495711),(350,11806208971939372072977),(353,102811988394045),(354,963203790936997240536834424849),(355,106390084357094681826557981),(363,842273747243450525),(366,1032479775902164654429017956383),(376,986406528108871734),(382,12987489691780497276944),(385,56221765749391227049426976),(386,29319845736440270149992480),(387,12986944725439192760337),(388,52174531574135881825906638357912756270),(389,156547503123621811077211596800599508926496),(394,27505276271257128777539606),(395,1058472919918108786),(396,291312613170808802309570281373792888684575),(397,1040455773166624969),(398,927841589400092719),(399,1040455773166624945),(400,1805998431794724936),(401,102815948292142),(402,64987363687094684259917902),(403,240186967199498103152342990870),(405,13872915380278011953208),(406,14228750536),(408,3579060206902842753046),(409,69954314986248832617811685594341376054),(410,12027736546106405347334),(416,8523418198480667705551),(417,932347938948333688),(418,15637545097),(426,15705358432),(427,93698614028647538784256022),(428,37783396492984790827851801),(430,1058466323519627465),(431,127007620407462),(432,8523413693231168676015),(433,1040451924875927735),(434,309521583664748077784295014425),(435,120410819068061),(436,1053969318881452207),(438,10604183585),(439,12765628834200420605963),(440,12175328513094859710474),(442,1042382087327481035551121268758),(445,106393368170289171337265184),(446,1053962723422486682),(447,986402129592967232),(450,12987070831177367224352),(454,309514329630138465305336471574),(456,1042411407431183614644270325782),(457,309521584070535900715809177632),(458,1058472919918043250),(459,389299645075102643614248539636182877913105),(460,569518312129340218169608380441),(461,119861063303371),(466,12214255649),(467,35560540592837951690526592687690473498),(469,1035913683047817277),(470,15167873138),(471,932356187030601873),(474,129208120172658),(481,1058466322378367130),(483,6862873374452841963543),(485,103366643867802),(487,13873000950870357991480),(489,119311441690777),(491,2332724718724998253256490438705158),(494,916177787546131378791089078322),(495,12987052816778924843040),(499,127008023109655),(500,120410819158130),(502,14295916658),(503,120410953375858),(505,14430134386),(506,14698569842),(507,85768417288256),(509,103375628089504463476801558),(510,247616118444883924500302872582),(511,57491484122092335728539755907505143818),(514,126456051654710),(516,124258908258418),(517,1035947774887862365),(518,14630715485),(519,1058472920723611762),(520,2535526531840143661294372874616863),(521,10134397042),(523,124252666609715),(524,12655011423452152913952),(525,547234787217611054777789235344),(526,284755831075917288663650066470),(527,36574286156377732552253472),(530,2398324453952576544793),(531,1855551773738893404),(533,1058472920253874290),(537,4464575984432851640345),(539,1053969321029198031),(552,103370832354897106768945177),(559,127008761045161),(566,8634121175972521042089),(567,127008090284239),(568,15705358456),(581,15052993577442286829597),(583,113259361722399),(585,37783396492986988307603485),(587,11409694766),(588,53497365842395795596451862),(589,16926990841650492131721238),(590,100616052662425),(591,986400482137440410),(592,309521583812322030925807845408),(593,1040449724912812182),(597,1302561),(599,194620672491619),(600,8670992152169519866010),(601,767611684168065468537604784168),(602,129208120270962),(603,15705358563),(604,15436898419),(605,15705333875),(610,14832836817),(611,121510733349021),(612,2454411750218125035474440857845791),(613,986403230916870298),(615,1035947773344825441),(616,1040432131384664214),(619,4612122915974116999197),(620,15435563055),(623,2535600816706162261670369016897568),(625,8670987648019868377263),(626,16443449533),(630,1040455769877454919),(636,1621353597059530792),(639,64685132245642449401413663),(641,14351832620417824284678),(644,8670956116774760267930),(645,940939013525403961419945697309),(648,11437526309087280939033),(649,102815746965618),(651,1010265462141132823407404638240),(655,12987543773460409483296),(662,128658297241686),(663,56826809262115181792102282274938617926),(665,26297162157928485549760538),(666,14430150809),(667,120410416431258),(674,129207314800721),(675,1837526379173314600),(679,309512515282083774287235506198),(681,127005875363990),(682,4665493998454194643506903682244640),(684,4422075361466498960470792552775712),(686,6369444191265950461862153529212954),(687,15168135282),(690,1058472920589369458),(692,36573843362462369485094944),(693,106393220434204796455190560),(694,126457662898204),(695,134155586650226),(696,134154512908402),(704,981886979790856219),(705,299616248522722925113529073690),(706,119854821253149),(707,299616551602849651702133833759),(713,32947139636544433706827810),(715,94905288935630121780789279),(721,126458200187082),(723,702640713217089569),(724,14315123789751604543522),(726,222653386407942),(727,224852409663494),(728,15089887040847405711394),(729,126456052441131),(730,1418687215110324256),(731,3547451),(732,37782916774058281973399612),(733,15705358400),(734,113257550340174),(735,8681307118151712408278467210526746),(736,129205167063086),(737,37783396411919996394340381),(738,8523382168583801094294),(739,460559638075388343017011601440),(740,11140472878),(741,3514649),(742,6826119564971933376632),(743,113643491624268673533354039),(744,1035948325248549047),(745,29318849468124207614500886),(746,3514653),(747,3547421),(748,3383583),(751,3514655),(752,3547423),(753,101167351988383),(754,32947139636544433371283490),(755,284745856257174233466464870422),(756,1769969634775760968),(757,309521584070576447957741568032),(759,421967084667289578646179748031015021772834),(761,31738066224962816346259490),(763,3579064714900919287830),(764,1765469334891249710),(765,13893156939),(766,206912284576319093672379643636234299105306),(767,12766079194713517867079),(769,4206118886174890213382),(770,129207314800785),(771,529884280459922632698105167897),(773,3449143),(775,3547447),(776,36573585072016539659739153),(777,129204361732262),(778,3383611),(779,3416379),(782,14228791503),(789,3547457),(790,3187043),(791,1472732059369308232),(792,1819512530419695662),(793,824246153520562329),(794,309514329630138468605683499040),(795,1824012830304206920),(796,1837523629186318408),(797,3187015),(799,3187019),(800,8634062633025789968498),(801,711652310518538270),(802,3187027),(804,2535600816705977789725482202652727),(806,4464548965583463874585),(808,10670530583),(812,121510599155912),(814,3514715),(816,1044962122311065775),(817,995410979054829682),(821,129207784661199),(822,129206509478058),(824,8486466153638326837385),(825,995410978652020850),(828,14161477815),(829,129207314784426),(830,927841588460568623),(831,14942407690241203429452),(834,1017933926604423282),(835,11806713413031996907552),(836,542278793642921171429886263318),(838,1032495794575179479632694444058),(839,127008761307337),(840,11585118278274758623261),(841,37783211994004011390222378),(842,11806208973589243494429),(843,299613227610234533879222730786),(844,6862837367098044964922),(845,1053945129088696474),(847,3416435),(848,3449203),(851,1747451636638908488),(853,1099006964489633906),(856,29319845722916825340444701),(857,117657945710681),(860,12987052816778589241376),(861,120960977182834),(863,15705161848),(864,129204361732241),(869,129206576603341),(873,284745856294081232413839851546),(877,36272091640008665385730100),(879,3549661868815204458824508392079386),(881,15089702383366206349318),(882,8523238036351483216022),(885,4021867635813772754988),(888,986406526230118514),(890,129206173687981),(894,14942425704640249831496),(896,8670879542385613070506),(899,986399382491603098),(907,101167351980146),(911,15053106169082507141192),(913,124259646742642),(916,124259109585010),(917,222654259019807),(920,129204697292968),(924,20771641890459601515178759533948788768),(928,14351814606019314769930),(934,14228791441),(937,777500097263769101223275757627),(945,34712057819312087065533747433459632737751801389090),(950,16376414322),(953,128656685604951),(954,127008023109787),(955,118761685704818),(956,7707625169460216035147098670899272),(957,36574286156395326617550880),(958,55616786528941771532173456),(960,2535600816705940878208092799950874),(961,963220717485135060304172531784),(962,309521584070535900715876286496),(963,15052993577442018517068),(964,103366643630194),(965,14315123814493300858897),(966,120960977658043),(967,102815813828687),(970,47688082829932397421023843468236267546),(972,134153036587122),(976,121510599196879),(983,2535548817784198423395765091368994),(985,963872582959571002),(989,842274846687944858),(992,1855518784631537696),(997,455612715171317528545010548880),(1001,1040449722093404215),(1004,981886975428763675),(1008,986388934245425266),(1009,309520072249075010235386822685),(1010,55011954377971918168129566),(1011,11806970151753713795104),(1012,1842015680585785350),(1015,990912328974418034),(1020,12081045679),(1023,981886977643372571),(1026,129207314800794),(1028,12765849526525684760635),(1029,299610809168213914324107051039),(1030,120409074098346),(1032,986406526565662834),(1033,846779546565165170),(1037,1058466323519627468),(1040,842274297670320242),(1044,113261375897696),(1047,1098993770350174322),(1051,11585374999400195514394),(1053,10604216353),(1054,128655344058414),(1055,95668115750942),(1057,32040223802814887383883816),(1059,15436021807),(1061,16375799922),(1064,114859537981668596111482906),(1067,120960977428594),(1068,101167351930994),(1070,1099007517198532722),(1071,127008023109791),(1072,1022601344229814078840305811543),(1073,794823699591872109683300106262),(1074,1035907085977903135),(1075,114852565094406982325723196),(1076,19647258430245742634549270),(1077,126454038577241),(1078,11437373169657520209951),(1079,10551947470165694996502),(1080,126035128903319903525101618),(1081,129207314800791),(1082,3449209),(1083,123617129618052973334986786),(1085,124259512279154),(1086,1058466323385409693),(1087,284755528881373903497283764246),(1088,127005338452137),(1089,134154848264306),(1090,36574286124865180886564896),(1091,309521584070553929409513275418),(1092,2892063),(1094,37782916774043986778521632),(1095,2892091),(1096,126454441230369),(1097,37783211921946417352228890),(1098,29319808829440772280672285),(1099,36574286084320138245832736),(1101,100615985537169),(1103,990912328974811250),(1104,113260301738017),(1105,767549120744280908782603853851),(1106,309521584070432314625576140826),(1107,118209849516146),(1109,127558181560496),(1110,127008023109785),(1111,103367400765086945107173401),(1112,1059731987518848873676346228762),(1113,27808651550416138681237526),(1114,103366643654770),(1115,86441553801713007995387935),(1116,13960339527),(1118,1310879),(1119,1022612221130992629449635618845),(1120,3732416480631746550397719739105311),(1121,299610809352780439751368302624),(1122,1040440377856114857),(1123,10604380193),(1124,34458075451054643992690728),(1125,118209782210714),(1126,11437526296992653131814),(1127,118761685508210),(1128,11806479192865622130736),(1129,16443408569),(1130,11585253399457786454071),(1131,11745468586),(1133,2629947),(1134,309514328670813196232205615135),(1135,309521584070576447957808676896),(1136,118208171581593),(1137,120960977199218),(1138,3514721),(1139,2892097),(1141,29319845686869884500394006),(1142,309520072249192106574746091552),(1144,3383643),(1145,711654507394080798),(1148,66196141946244982651985978),(1149,37783211917454912755327005),(1150,29319845686888028321480733),(1152,3383607),(1153,36574286156372784414244886),(1154,36574286084320138514333728),(1155,2629943),(1156,19647073926779507122053142),(1157,10604478497),(1158,2810167),(1159,16926990787607296603275286),(1160,3449175),(1162,26599578080272879938953242),(1163,3383639),(1164,309521584070549423609117614102),(1166,842273747041992818),(1167,1040432131183337622),(1168,117659958714422),(1170,3416445),(1171,12214599737),(1175,98967590600828),(1176,1621353595046060072),(1177,87971601817753),(1180,29319845722916825407553568),(1181,120411020517526),(1182,1058473471284396146),(1183,124259243876466),(1186,3416411),(1190,129208119681138),(1191,127006881996969),(1192,1044962120432017583),(1193,127005875364010),(1194,126457662914590),(1195,128656686170142),(1196,85766269542459),(1200,13824950319),(1201,13825851456),(1202,963870386419859479),(1204,981870487116439579),(1205,968391028141899890),(1206,102816686727321),(1207,15705161852),(1208,15704260655),(1209,15704899680),(1210,14631010397),(1211,1040432130981847154),(1214,100616455315570),(1215,3383667),(1217,986375740105891990),(1218,309521584070553915114050027549),(1219,37783211921949166198521888),(1220,37783211921949165929889821),(1221,3039543),(1222,15385102504420222361626),(1223,14429937823),(1224,9664659489),(1225,102816753819802),(1227,13892149319),(1230,113260302041135),(1234,86869271273502),(1235,1400686012351053880),(1236,824255500577087585),(1238,128649974456375),(1239,13651153631026661179442),(1240,4464580488031405129753),(1242,83567246254135),(1243,19647221536763092773609498),(1244,549957784193497929607120731413282958934050),(1246,14429708442),(1247,119852807954519),(1248,12282224794),(1249,309521584070553912365539541018),(1250,96718529974000387191210001),(1251,1062978719843835950),(1254,14161272986),(1255,819742001720664094),(1257,120410953302203),(1258,86871083057199),(1259,120960977617083),(1260,299616249703454172813558284317),(1261,129207784399021),(1262,11585073225236054728730),(1263,15503843529),(1265,1693488158186602552),(1266,927808051544481870),(1267,87421577265242),(1268,1058466323049865370),(1269,824254950284402785),(1270,1396207697464320022),(1271,11806600820294681067575),(1274,67964488909673283996701188193312374818),(1279,118211393175753),(1280,14698143894),(1281,10671595553),(1283,15237528551280588808230),(1284,12416557208),(1285,11806461178467179749408),(1287,1589803657770450986),(1288,15939040835254534996024),(1289,981870487116668955),(1290,981870488727281691),(1291,62266394847470969388761120),(1292,128658296979510),(1293,123617277192009961460531234),(1295,1058466322915647686),(1296,118211594494102),(1297,819734301381173264),(1298,120410617782426),(1299,10551929440923711389721),(1300,12282405017),(1303,27808651491856696322809878),(1309,29319698144468883111936022),(1310,134702725243050),(1311,29319698112917294823981078),(1313,10671595665),(1314,1040449725315334227),(1316,1040449725517127830),(1317,12765709902292852490266),(1319,13960339531),(1320,240188176272918688670088126495),(1325,3911169165216524091398),(1326,87421443293329),(1327,10671562897),(1334,36574286124867380379582496),(1335,26296202859679909463449626),(1336,15436726336),(1338,127008761110697),(1339,12987052816778052313120),(1340,15705161824),(1342,10671570977),(1345,128656686366774),(1346,109962371203209),(1348,309514329630174497402702397472),(1351,12215058489),(1352,129207784562893),(1353,12765561280206010277919),(1356,4612122915974116933661),(1357,10551929453568162258970),(1363,113261912113209),(1364,819723859510845494),(1365,15436054575),(1366,13892198475),(1367,1711502556964552764),(1368,12765561280205473407007),(1369,100065759207481),(1371,15772278989),(1372,128655074705455),(1373,7748434238013682426006),(1374,127000640020519),(1378,10738720921),(1379,10671595673),(1380,14765744330),(1381,386275075653531635507761176635),(1383,113260301500449),(1384,309521584070549411513952895005),(1390,259998238514953939953316651042),(1392,14020088512500852293692),(1394,113652309244507546731610189),(1395,32947139645564276338409478),(1396,1445724207648178236),(1397,120410079993883),(1398,10552235715936553009183),(1406,972895731106177177),(1410,931043344219167655751412285492),(1411,127008761372873),(1414,824258249557745814),(1417,846853145309220565352855535686),(1418,66497856869815823421882521),(1421,916177787583101432530488442964),(1424,87421711761553),(1425,11745411217),(1426,120960977617053),(1427,1414215499172503594),(1429,129207784661197),(1430,37782916796570231252451357),(1431,10201276503),(1433,11806479192865622130720),(1434,11806479192865622065184),(1435,12617998506),(1437,102816619479190),(1440,14020088505352482938909),(1447,927827290380279867),(1449,129207314809039),(1452,120960977592525),(1453,1058470170803519662),(1455,128653464518689),(1456,1103511116020621519),(1457,927827290380312637),(1458,1058472920723677391),(1461,103916131229862),(1466,14564376781),(1470,122105197422654854925770786),(1471,65289705903524282327285908),(1474,11806479223652350337056),(1475,117269494144196338226946082),(1477,102816485294234),(1478,126456052441258),(1484,571996609764109550677863374870),(1485,571996609764109550677930729494),(1486,927841588460568607),(1493,14698143897),(1495,2398346975798534291481),(1496,57128423418805974448898184),(1497,124807925784691),(1501,19647258443765338347929626),(1503,11806600820292197998623),(1505,1035946125889749142),(1506,15705161792),(1508,11745443889),(1510,1040432681274695830),(1511,1040455772025569454),(1515,8523413693780991590574),(1516,544759813427198308464242081834),(1517,129204025663563),(1518,11437499272096421175334),(1522,113259362123823),(1524,7933054830278253674646),(1525,96718677547955175890878481),(1526,52174349017582079009859655311515041832),(1527,127005942538415),(1528,12349530278),(1529,725166961449500688),(1531,11585118260682304167978),(1532,12349530271),(1533,126458468614234),(1535,113260301647919),(1536,12617969311018801094687),(1539,7600896314770914394139),(1542,113261375897744),(1543,113260301385775),(1545,819740898450939932),(1552,12416573609),(1554,12550660249),(1555,100616455323807),(1556,7933045809333962793113),(1557,36574286124867380446691360),(1559,120410080772283),(1560,1040455773099507878),(1564,119854821285981),(1566,8043618185727237677083),(1567,119857237205085),(1568,87421577068602),(1571,981886983817895994),(1573,128657491869786),(1575,3579082731498452025370),(1578,262473514573408822846990909467),(1580,129207784300717),(1582,117112015798416),(1587,981871586695684126),(1588,129206509478086),(1590,14362542169),(1593,96768768655403),(1594,1058472916629209118),(1598,109412682432649),(1599,7708093146764150929878369727389722),(1601,927820696397815889),(1602,11812519982),(1603,100616052662429),(1606,1053968771273375951),(1609,936843840987570321),(1613,11806461178465904492561),(1614,12550791341),(1616,12617998487),(1620,124806650757288),(1626,14020088509750865256508),(1627,1058472368820109487),(1629,118209849516210),(1630,1040432681274720431),(1633,8523364137141049614495),(1634,11437499272096421175318),(1636,11812552750),(1638,15705358383),(1641,1035927981665935528),(1643,11677589535),(1648,1035926881885814886),(1651,11437373169657520111647),(1654,128656686399546),(1658,777516413555760094553181634604),(1660,15705161775),(1662,14497276083),(1665,1666447868389384290),(1669,8043600154838469697559),(1671,13825212463),(1675,10201727009),(1677,15436726319),(1678,106393515834328600525152288),(1680,11437526317883373985814),(1681,128653061644312),(1683,100617059377297),(1685,129207382008015),(1688,96720780832567248749453344),(1689,981863890114289680),(1690,927843788423381039),(1691,8043708243427744768027),(1693,37782289463144991374442527),(1695,8043744286519219970071),(1696,11843201539279130247199),(1697,215421213946507966182341214239),(1698,240186664156269352916145717279),(1704,66196547657538609962229900),(1705,1693453525650997364),(1707,8486340029207381065789),(1708,927841584031473721),(1709,111829881506892948957519927),(1710,1053962166686457949),(1711,127005875363985),(1713,10551974491763392094230),(1714,86871083286607),(1717,927825092632322126),(1719,837753100084912186),(1721,83571206004825),(1722,85769960824925),(1723,927827291655610446),(1724,981886981669904411),(1725,71946777714159531832689697108019986472),(1726,113253993013279),(1728,126456319918127),(1729,15200680130468276559932),(1733,968390482211307670),(1734,113260301246494),(1735,126454440779806),(1738,11843372698607375024160),(1739,309521584070576445756839034909),(1740,8670987648569691291822),(1741,126454038126616),(1742,113259362320415),(1745,11806735945873540644896),(1746,12550840477),(1748,1562782060006227994),(1750,8486484144393913065499),(1752,15705358460),(1754,15436726368),(1755,15436726396),(1756,11677196305),(1757,14020511895396717264956),(1758,128658297012282),(1759,128658296766492),(1760,128658297274458),(1761,100066161795102),(1762,129205234262191),(1765,8523382168583667310797),(1768,1058466322847604819),(1769,117660227149882),(1771,927843787483856927),(1773,711652308370792478),(1774,118210050850999),(1775,1425515),(1777,120411020517559),(1781,1035946124346056878),(1782,37783211944481459865616416),(1783,116010759012502),(1784,100615582834774),(1785,1040451924875927702),(1786,102266795671609),(1788,945838393240854617),(1791,1058448729051619482),(1792,1035914782559707169),(1796,126457663143994),(1798,1012672734756945604285275889698),(1807,127008761061542),(1808,284752505349182113926925770781),(1809,12765664862997775466522),(1810,11141259310),(1811,11621840609843316252698),(1812,11409866798),(1813,819738700904136727),(1814,1414190210337841178),(1815,1012665177679242374300435759121),(1816,12765664863547799822362),(1817,282280554353321082217820389410),(1821,859166961513258265664530341919),(1824,12986944724889504055321),(1829,16443449524),(1831,96718677800160054364004384),(1834,309519768837001462063827255318),(1839,8670956117323575574586),(1842,103366643671194),(1845,10604445729),(1847,119857371389982),(1851,12618009843414642122777),(1852,940872213031940002235445379123),(1854,981897974974750798),(1855,1540347084392824919),(1858,15436726392),(1860,15703998511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84671d8a4f1c45 0x20ec2c082e90f01 0x64408e808306da 0xe9415d813f002e) (w 0x1f6a119c0b303ca 0x8cc3ff87ad0422 0x22c08283cd0576 0x7941d2811d118e)) (q (w 0x84605980170322 0x1c8c394824f03ed 0x2d6c4a6808501d6 0x8ce25a8395179e) (w 0x8ee1188c930459 0x4b4735823312e6 0x79409f890b079a 0x231c04581050422))) (q (q (w 0x8ea121c0b3023a 0xd4e6ef823b879a 0x90c3e7823300ce 0x794108890b1cd6) (w 0x2cc09688c7020a 0x374a045c11d0116 0x642059c43f08de 0x79621f844708de)) (q (w 0x6a075c3f901d5 0x34d400d42118aa6 0x90e6dc86ec8467 0x247a1c0c5b10f0d) (w 0x12342534395814a 0x35443a643b98772 0xe60ac80391926 0x375a1f0cd5f19ad)))) (q (q (q (w 0x1ec42a1801b1abe 0x1c403a84b087c7 0x85c2a8866112a6 0x474606818f0aa6) (w 0x2c6a10bcd5f0116 0x192c09283e5895e 0xb3408f86e30cee 0x1674244804f0416)) (q (w 0x245c4bf892511ca 0x188c31286290c2a 0xba428084630622 0x1fd42de8803040e) (w 0x6c2a187f70ec2 0x22c26683e3042e 0x13e437e86808417 0xf8e04c85ac842f))) (q (q (w 0x7160e285ad0be9 0x262c25944438132 0x395222cc5f11372 0x359414f88a5023e) (w 0x375c6ce811d173a 0x38c1f1411f8416 0x200c4528e550c62 0x47c3b08797154e)) (q (w 0x82c28084cd1b3a 0x249406c411f9bae 0x366312840106a2 0xf9208fc48f023d) (w 0x18dc35386750c8a 0x163c1dc8a77089e 0x10844bf887511ca 0x13fc31186270c52))))) (q (q (q (q (w 0x22c23184cd0626 0x15dc3db87b10f72 0x68c10b43e38f86 0x1e144c3841f08a6) (w 0x1c7c25342178aee 0x1341d185af0803 0x240c334809914ee 0x68c0cd858d10ea)) (q (w 0x1d743dc8057044e 0x150c3e282f505e6 0x1f142bb83e3042e 0x1f0c3c88df50f6e) (w 0x140426687b90f62 0x16b21f1c11f0416 0x159c257867500a2 0x140423c847307aa))) (q (q (w 0x77c1dd86ea8843 0x167444684a70806 0xb241dc84211272 0x18544bf892511ca) (w 0x189431480db01c6 0x140459a86d30c46 0x167a0efc2e9047a 0x1a8435e81e30842)) (q (w 0xa5c30c8615044e 0x8f428081a10612 0xeee07180db05d2 0x237472a81d90885) (w 0x8f428080e30776 0x12bc1ee43bb83be 0x129c33b864b0912 0x13402883a30b5e)))) (q (q (q (w 0x177c47286a11536 0xeec41b861b0c32 0x1dbc420850108c6 0x14c3d4823d10b6) (w 0x191c1f243bb9002 0x1bf419084470cea 0xee453b84890392 0x249443a88e515c2)) (q (w 0x1894313862912fe 0x7262bb879f0c46 0x1441d186e30801 0x23941668a770643) (w 0x166c36486c70b6e 0x68411381e303b2 0x7245c28b351666 0x1d6c3d582e90aee))) (q (q (w 0x140423184cd0f3e 0x5de0bb87068393 0x5dc06d8c730279 0x64439a84a3098e) (w 0x21b4061817d011e 0x240430a88cd198a 0xa7c11e83130c46 0x24bc23c8b148187)) (q (w 0x5641d18039094e 0x1ab453b81751ae6 0x2f74306890111ca 0xb8c11381990336) (w 0x15c26682e105ca 0x36c4228771053e 0x116201cc0dd0e6a 0x340cd81d90b5a)))))) (q (q (q (q (q (w 0x18544668cc50592 0xe450586231202 0x8f428084cd01c6 0xe64228771053e) (w 0x185c09e804d0389 0x89c0cd8bdd0c12 0x126c17282e30132 0x211406180390b06)) (q (w 0x8c402b85010ee2 0xe614f823d0036 0x12fc026c5af0e3d 0x38c0b1809908a6) (w 0x39543c2841f130e 0xba42bb88a511ba 0x8f414f80390187 0xf8c1dd80530392))) (q (q (w 0x22c105811f00ae 0x12341fe4039899a 0x38c04c89af08a6 0x39544bf8785130e) (w 0x188c11e82e9114a 0x1e5c55385bd1006 0xe43fb876103e2 0xf8c02b84cd0776)) (q (w 0xe6045820b023e 0x107c4c380dd01b1 0x15dc4528e4f0f0a 0x20cc3ce892705d2) (w 0xf8c01c88271062 0xe604584630416 0x200422383250321 0x4740dc823280af)))) (q (q (q (w 0x36427f879081b3 0x36601c808b04de 0x47e01c81b919ad 0x176447283211535) (w 0xcc459a86230c52 0x1e1c36d89f482c7 0xc3c1dc81a1052e 0x176449286230cca)) (q (w 0xfea0bac4410bb6 0x19940bbc64b122e 0x1441d483210dc6 0x58c2fb81751536) (w 0x1dbc3d4885b05d2 0x17da0b1c3311082 0x47c0d68163088e 0x22c231826f0322))) (q (q (w 0x5da08fc0d90072 0x188c02883a90dc6 0x249c0d68e4f10d2 0x14c00d81b90f3a) (w 0x9bc419819105d2 0x36401c808b08c6 0x14608f88310ece 0x3a06cc4b510f5)) (q (w 0xf541a683890c5e 0x21742c886b907be 0x15f448b887511ca 0x188c31386290aea) (w 0xba42668b33120a 0x364553411f888e 0x9bc4018191023e 0x20043d887f70116))))) (q (q (q (q (w 0xe601c80510fea 0x90a028c0db1009 0x58e5f780d98c0a 0x247c6f7807713d1) (w 0x74c06c8175831e 0xa5459986230bb2 0x3663e1885b02c6 0x11e426381dd11bd)) (q (w 0x131c56441639a56 0x6a0d0c37902ef 0x1e540e98175040e 0x2b2406e84790d62) (w 0x1dc442281a10e6a 0x64422381630f8a 0x6e61bc80a316ca 0x27520e2c87302e9))) (q (q (w 0x71400d8b53079a 0x22c08e80d90372 0x389c41b40d98072 0x174c399870701b6) (w 0x2d9411e8191013a 0x3643e187a91062 0xe404583790146 0x1a242ee8aec8373)) (q (w 0x2d940c8809d06ea 0x7161bc80b30f22 0x8f414f80db14dd 0xba40ee87ab0e0e) (w 0x237c46187aa8393 0x11e40e4820b888e 0x28c5b281911592 0x22c06c81c506f2)))) (q (q (q (w 0x39520dcc1b90072 0x6440e2c833013a 0x1edc3ce892716ca 0x36404580390372) (w 0x6e604e837481b3 0x22c01c80d9081d 0x1a9430783568073 0x13bc2b1808f02fa)) (q (w 0x2c1c19d84ad0876 0x1c7426384fb08b6 0x1d7c3ee85770046 0x1eb43c9823d0fa2) (w 0x8e3ed808b1592 0x1a2406d80c5147d 0x8c0c88447013a 0x35f403e879301da))) (q (q (w 0x1f3c3ed808b023a 0x24ea011c0390f92 0x3661e980c5814e 0x3640c8844700d1) (w 0x35f403e879301da 0x22c08e802306ee 0xe43e487cf0fb6 0x16c03487928047)) (q (w 0x9bc0c884471afa 0x1f3c3ed808b0046 0x58a011c0390f92 0x28c0c887dd088e) (w 0x1f6c034c37916ca 0xe404580230f9e 0xe44a685368073 0x8e045802306f2))))))) (q (q (q (q (q (q (w 0xe625a894d0d09 0x47456783e1118d 0xe3c33f40d98046 0x166c2c781d908b2) (w 0x23440d18ae10592 0x20ec19582e90aee 0x185c49286230d5a 0x21b42a186091202)) (q (w 0x3641d28927047a 0x64428084cd159e 0x1d9c00b836d0106 0x8c08e813f104e) (w 0x58e19c83ae81b3 0x68e1bc817782ee 0x231c485808b01b2 0x10aa06cc11d0046))) (q (q (w 0x242c24a81c987ea 0x474485808b0d76 0x36606c82338046 0x4ea121c54300f9) (w 0x1af4363891711ca 0x8c42ab85250b32 0xe9404e896301ee 0x15dc27d83d10486)) (q (w 0x231c23c84c70fba 0x6443e78447023a 0x2ec209dc7c9002e 0x7dc08b80750032) (w 0x3dc04284730786 0x4ec4638e6b025a 0x3643ed811d1216 0x22c0d1808b0046)))) (q (q (q (w 0x47401188c71216 0x10d46f740198466 0x12240f186ea8047 0x2b842cd83b914ee) (w 0x18ac49288e5166a 0xba435b86af0d6a 0x37c438540d98aee 0xa541568447179a)) (q (w 0x14ec06c858d0b16 0x15dc25d866109e6 0x32f411b887081b3 0xe4c2c582950d5e) (w 0x15dc06c87fd00ae 0x63c279896f05d2 0x33b435f84bb0cc2 0x13202bccf90036))) (q (q (w 0x25ba026c8390ed6 0x2a0c11e829f0186 0x1afc53c8ced00ae 0x22845af40578032) (w 0x6408e80570187 0x18e4227851680af 0x2f1206cc3b914ee 0x5aa02bc01900ae)) (q (w 0x4ee2378263053e 0xf043158c9b0f5d 0x1dec3c28a6d0d6e 0x2fc42bb82950b16) (w 0x63c36b84f30f8a 0x2cc6ef8d5f0cc2 0x1d743e187b70f7e 0x377a0d1c4bb0f72))))) (q (q (q (q (w 0x7de42981e386d2 0xd3437e86811261 0x19bc35b86b90b16 0x81c59a4233888e) (w 0x15dc46f82330c56 0x6c6ef885505d2 0x111c14a82ab17de 0x2152119c3630322)) (q (w 0x8cc1c983691bbe 0xd8c0c884470346 0xa541c9423383ee 0x20e46ef8bef108a) (w 0x6440d184470466 0x25ca0d1c1f706c6 0x216a0d1c1a306d2 0x23c0538a8f1caa))) (q (q (w 0xa2a0fbc7a91be6 0x24040a485ad019a 0xc44369862301c6 0x14a41c040cd847a) (w 0x19bc253859f0716 0x8b437642338d92 0x90e10d81d70446 0x199409282330949)) (q (w 0x17742ec85e11222 0x16c42d48227058a 0x214c3b788410486 0xa6c42d82e9013a) (w 0xa6c06687a9052e 0x216c17487a90ede 0x64404e885b1caa 0x1ea429e8ddf03ee)))) (q (q (q (w 0x13343e1883110a6 0x22c00c80570346 0xf4c1e38b9a819b 0x7de6e5846f067a) (w 0x2746738e0d0249 0x239418981f70322 0xedc12e862b0c1e 0x221461586b70d6a)) (q (w 0x1f142bb87850b1e 0x1edc05987911bea 0x68c25d87b90eba 0x334045801900ae) (w 0x16b40038d6283ef 0x6fc0e185d902da 0x3741888bbb0c46 0xf7c08d86b8800f))) (q (q (w 0x6e604e81b90cd2 0x354196835b0765 0x90e239807507d6 0x1dec33483490665) (w 0x90c1db86b91476 0x3dc23c857704c6 0x111c6cb8719010a 0x11b463e84e88487)) (q (w 0x1872145c3450976 0x56414583c906ce 0x90c04780d501a6 0x82c13184cd010a) (w 0x1eac6cb871905d2 0x82c23c8b59088e 0x1e943d58ddf05d2 0xa545598927053e)))))) (q (q (q (q (q (w 0x68c0fb813b0322 0x12ec02b80cd0116 0x6e43d540d38032 0x1e7206ac4470726) (w 0x64406980d5038a 0x12ec06681f70276 0x22c00c80570346 0xd4c0f18b5e819b)) (q (w 0x231c485812d00ae 0x33400c811d16be 0x1f629e807c819b 0xedc6e540d38fae) (w 0x29c54741a387a6 0x1e4c3ed816b1be6 0xbb443b848a82d7 0x185c33289dd07be))) (q (q (w 0x28fc2ed85d9068e 0x3747108d63122a 0x140a0dcc09d088e 0x129408a86650292) (w 0x31c1624115847a 0x11e408b81590db2 0xb8417785a9022a 0xa8407b809d088e)) (q (w 0x1c7404282a30532 0x4563af87d10372 0x38c005834d07ad 0x2a6c35c8c01085e) (w 0x199c327848d0b16 0x21c446f86af0bb6 0x15dc04e8447047a 0x1f6c08a8a8e8017)))) (q (q (q (w 0x15dc00585870f26 0x5ac0c884470fba 0x12ec0698793047a 0x1f443af808b00ae) (w 0x643eb87db0f5a 0xd4a005c0cd0f9e 0x4b448588c700fa 0x1f5c02b811d0016)) (q (w 0x1afa005c0cd0032 0xe5404340578032 0x1fc61083f504aa 0x22c043cddf00fb) (w 0x336005801910a6 0x42451f81a30e1d 0x34e237843f01ba 0x116c337862b177d))) (q (q (w 0x10fc23c84c7094a 0x1ccc42d82e90d76 0xfbc524808f01a6 0x1ea404587c308de) (w 0x89c021813281a7 0xa6c0df81c3000e 0x4c4129853d0472 0x27406e82e70ba6)) (q (w 0x277c26386ba800f 0x34c0c880070e66 0x214c3e1876f1082 0x15c04587a90032) (w 0x4741b68831019a 0x6467640078016 0x33600581b680af 0x72069cd5f0035))))) (q (q (q (q (w 0x39fc3a940dd89ae 0xf7c279847912a2 0x185448b88e51422 0x188c314862b0aea) (w 0x25bc1748b33120a 0x33e400d807f052a 0x2c00c808b088e 0x1c066819100ae)) (q (w 0x20a203fc01914f2 0x47403f813f06d2 0x2643f4407f8032 0x1dac06c832110d2) (w 0xa7c29d8a771072 0x393c31488e505d2 0x2d0428389b6819b 0x4743908c071aee))) (q (q (w 0x36407b864081b3 0x189449280cd0ffa 0xbc414f896f1c9e 0x64401a896e819b) (w 0x22c08e8057019a 0x1fc003800b0032 0x474061801914f2 0x21c3df40358032)) (q (w 0x111c103893880af 0x1aec397407f85d2 0x215403f84790922 0x15c03e801b1bbe) (w 0x22c1b181910032 0x15c03e897280af 0x1c00580190116 0x1f844854057806a)))) (q (q (q (w 0x2c08e80571cd6 0x141c11740578116 0xf7c25089390cde 0x1aec38c407d85d2) (w 0x64403e84790922 0x1e7c3d289210f56 0x30aa03ec2f10f22 0x1dd43f784790826)) (q (w 0x11bc1f7843f1492 0x111c0f983de80ff 0x31c54d4087813a 0x31e23980db0187) (w 0x11ca061c09d0185 0x111c06180db07ea 0x1fc0c8808708f2 0xd400c807d053e))) (q (q (w 0x22c005800700ae 0x23c2ba81a880fb 0xfbc21f8a490b1e 0x112c2c8407f88de) (w 0xfec0c38335033e 0x16b431e864b0be2 0x339c00480e30dc6 0x1fc0c8809d1536)) (q (w 0x1764480891710ea 0x20cc72786230c4e 0x1d9c3ce89270a7a 0x133403e882d0f6e) (w 0xd41ce801908c6 0x22c005800700ae 0x4b411d8972800f 0x4fc08e88c71216)))))))) (q (q (q (q (q (q (q (w 0x6401a8057000e 0x1f5c29e805a800f 0x2f12004c0070032 0x1e8201ac0070032) (w 0x11bc3ba87ef098a 0x15e045800b006a 0xcbc1d983c9098d 0x245c6b1842f0e3a)) (q (w 0xf7c33786650bc2 0xfd4063844708f2 0x15c0c88447013a 0x1f3c3ed87ad0016) (w 0xd400380090f26 0xd4c463400b8116 0xd4005812d1216 0x47400387d70012))) (q (q (w 0x60442140078032 0x240430a88cd059e 0x240430a855c8013 0x6c11889a88017) (w 0x15e2c9859a806b 0x7c203ecbed0ab6 0xa7c3158015080a 0x15dc57089870d92)) (q (w 0x38246db82e91d0a 0x22e00a8db4810f 0x1e8c0ef829f042d 0xba429f88350ed2) (w 0x135448088cc8187 0x1e5c50b8623047a 0x22c06181f10ff6 0x15dc17480870816)))) (q (q (q (w 0x38246db8e851b6a 0x32ec0c840c3800e 0x133c0dd80770272 0x2cd414a821b042a) (w 0x2a4a063c2e91666 0x23c449285971cf2 0xba431186250c2a 0xd2c1c183fe819b)) (q (w 0xe142538cb50056 0x197447286bd1562 0x31c41b861b0c2a 0x208c61c80e7019a) (w 0x216c174839d000e 0x378c2d1402b8f86 0x2bac2cf40c786f2 0x189430a8925059a))) (q (q (w 0x1af46dd40d98c46 0x31c3d483090c2a 0x6ec06c8b33166a 0x206c28d85230a4a) (w 0x6c0158b2b06f2 0x1f0c42d854105d2 0x1c25c8841109a 0x374c133402b8a02)) (q (w 0x37e208ac75d0322 0xf5426a8285011e 0x23c443a84650b1a 0x19bc33286690c1e) (w 0x1de437584a7070e 0x30ac229844f0b32 0xefc113411788fe 0x129c2c684f70d2e))))) (q (q (q (q (w 0x1b1c36188e510ea 0x30ac2278541022e 0x1de4253411788fe 0x1894314892511ca) (w 0x113c22981170626 0x261c61582f305ea 0x11fc00a87911bea 0x1ef42bb875d0f72)) (q (w 0x9746e8842c822f 0x6446e9809d0606 0x1c6a098cdf50f22 0x4c443e88f9130a) (w 0x1ed41bc80150f22 0x1c3e28577022e 0x4c6061802b0a02 0x186430582031199))) (q (q (w 0x8f429181bb027a 0x4f40cd88428267 0x8f430785b7119a 0x4f62c182e505c6) (w 0x197c558836b0265 0x188a099c501027a 0x2614f83130012 0x18dc0b6819919a5)) (q (w 0x11ec34b859108a6 0x4f409986b708fa 0xb8c17280090436 0x1eac11e829f0b06) (w 0x1dc42a0801b002a 0x20944278d79108a 0xac28080070972 0x8d2004c1310186)))) (q (q (q (w 0xa40ec8b850556 0x224c06689870f3e 0x39c23f88ed114a 0x281a066c2e90aee) (w 0x393c20f862309aa 0x15dc40e879b053e 0x34ec066413385d2 0x1c00480150266)) (q (w 0x4c4061802b0a02 0x77406d85828013 0x6441f8887d13d2 0x642066c29f01aa) (w 0x11e438384a113fe 0xb3406d8475093e 0xba42cd86c90b6e 0x6ec06687ab1552))) (q (q (w 0x146c2918525002a 0x4c40048b2b06f2 0x30c00384b90056 0x6ec5e480488013) (w 0x6c17485771126 0x185435e80568057 0xacc11b88c10b2e 0xa9c14a82e90ece)) (q (w 0x20c415687050556 0x33617488c080af 0x1a8435e807d0ac1 0x197c32d88f10b6e) (w 0x1f42fd814c80fb 0x334052808502ce 0x1c1402b819107b6 0xa5415382ad0556)))))) (q (q (q (q (q (w 0x15dc41387670186 0xac4ba848505d2 0x205c2c088a50f3a 0x20cc003882b0a82) (w 0x140400487b71062 0x38b427a86ea80af 0x249443a859b0b1a 0x188c31286270c2a)) (q (w 0x121424180571666 0x140440b85810056 0x20cc17488310aee 0x2441585410f6e) (w 0x31c493402b800e 0x14940dd80d91666 0xde428d85231036 0x20cc174802b1656))) (q (q (w 0x12e406180090f6e 0x1c6d88009800e 0x1c00484708057 0x264438804c80af) (w 0x261c31280e306a2 0x229420f83931caa 0x286411e829f1c9e 0xba402b8577002a)) (q (w 0x1c0048dbd0056 0x26003800906aa 0x1f72015cae9061d 0x20143ff404d8012) (w 0x1c2dd8a7101b6 0xa457340578012 0xb3c52585990132 0x16dc32e86bd0242)))) (q (q (q (w 0x1a94351897f0bc2 0xa8411a402988fe 0x16cc16740318062 0x11fc2cc86c90b6e) (w 0x12941a5877880fb 0xc45254085894e 0x16dc4788bdd059e 0xbac33786650c1e)) (q (w 0x11fc11e89c305de 0xe2c1a586ea8063 0x1f401884a7094a 0xf64014856309b6) (w 0x8f44e1888705de 0x1d7c23f80150f26 0x14e42bb87ad0fa2 0x1f542a0801b0a7e))) (q (q (w 0x11e430a84268053 0x1e4c11e8bd9059e 0x146c0dd8525002a 0xa43e683790a46) (w 0x15dc3d684b900ae 0x16ec53887db009a 0x243e780070012 0xa60c088cc8013)) (q (w 0xa018c9eb0521 0x1ee437c8d6f0212 0x2c12026c7c30eba 0x7aa02bc5b10d52) (w 0xa4a018c03113d6 0xc64f580310492 0x20ca03ec2491619 0x151435c40318062))))) (q (q (q (q (w 0x176c16e88308187 0x1dda063c2e910de 0xb743338385087e 0x1f0c17488231062) (w 0x29c67e8aba819b 0x38cc14140d587e6 0xa42d440d99a42 0x36404c87410c06)) (q (w 0x2df4188402981ca 0x130c260859a81cb 0x4c600a87b68213 0x23941c2843f01a9) (w 0x2e1417a80288267 0xa6314860d061e 0x1ee400181330df1 0x1edc09887910eba))) (q (q (w 0xa4472837b0f86 0x1ee43da82730fb2 0x1ef409887910eba 0x36c40280db0f86) (w 0x362001cdbd1c12 0x21a42ee82f50c16 0x43418740298242 0x32619b80c881b3)) (q (w 0x25ac30e805f0762 0x134014808f0267 0x1edc3e1875d0f72 0x37d400187910632) (w 0x38246de87bd0262 0x1c00487c50f86 0x261c2ba88828053 0x7bc0ee88f9009b)))) (q (q (q (w 0x4f61bc87c504fe 0x64454d88890185 0xa43da87b7027a 0x4c43c88df50006) (w 0x1f0c7048dbd0f8a 0x2a9a001c009000e 0x20ca014c29f080a 0x25ac0894131802a)) (q (w 0x484047813d80be 0x135402b41499af2 0x182c43a890f1a42 0x15c46fc89e280af) (w 0x8dc02b808f07e6 0x188c189821b0b7e 0x17742ec85df10ea 0x6c14f8771108a))) (q (q (w 0xb94171884f0a82 0x52655b814880af 0x5242ec80570f81 0x4c43d5829f1af2) (w 0x64202bcdb71b62 0x20cc2fe8057074e 0x1eac14f88251af2 0x24001885b0262)) (q (w 0x36c4314057800e 0x5260f381ee8263 0x2a6a018c1d30061 0x1eac14f8a0b1146) (w 0x18ac2f0860f0062 0x64441980c30cde 0x36c42a0801b0292 0x216c02b884f1b6e))))))) (q (q (q (q (q (q (w 0xc60018009000e 0x5416e862503e1 0x313c742800905d2 0x102c0018bfb01ce) (w 0x1c6da8031000e 0x526365832c80af 0x129c19b896b076e 0x1894333805f13de)) (q (w 0x31c16e87a9011e 0xc01882e9019a 0x31e411800900ae 0x289c14a88590e1d) (w 0xb7431285db1666 0x33641180e705d2 0x7641c185e50b3d 0x249414d82970092))) (q (q (w 0x153c18a88eb145e 0x1ea445b809d0bb6 0x39c0638191019a 0x208c418840d0a82) (w 0x24003876f109a 0x1404001803105d2 0x31e2a085548093 0x28446b826902f5)) (q (w 0x185416681bb07e6 0x229c14a8b330c46 0x33617480150b02 0x16444981d9044d) (w 0x2cd41c284a70b12 0x11fc16e86250cce 0x30f43cd879f0eb6 0xba4155829f054e)))) (q (q (q (w 0x1c7c1cb84a680b3 0x1b8c2b48453089e 0x1764142804309aa 0x18a447286231202) (w 0x2ccc31289250212 0x2404142805505d2 0x1560718b330c46 0x37e438f84f50ad1)) (q (w 0x26437183f30ad6 0x23941ce8055011e 0x207449281090c52 0x189416e879b0eca) (w 0x47406380591666 0x19b4089405585d2 0x342c0dd896b00be 0x15443482cd011e))) (q (q (w 0x188c312861505ba 0x31c17480591666 0x18740a44055823a 0x1c1202cc96b066e) (w 0x153c5d7808f0266 0x205c2c0879d124e 0xba402480cd00aa 0xc01880c70036)) (q (w 0x2402b811d000e 0x393c16e862480ab 0x37041aa80151432 0x24003805508e2) (w 0x156001803105d2 0xa5415688590e09 0x6ec050873080af 0x185438282cd00fa))))) (q (q (q (q (w 0x153c311808f0126 0x205c2c080571666 0x164a02bc2e9002a 0x2a242508a51070e) (w 0xa9c3cd875b08fe 0x111c17482ab053e 0x1e6c69f80108133 0x26400f87651032)) (q (w 0x249c2084011888e 0x15c00888170f3a 0x6c00485010092 0x1c0018031018e) (w 0x4602a8191023a 0x11fc00a88c31431 0x442388dc106aa 0xba400380550322))) (q (q (w 0x32ea008c0030062 0x1dc441811911a6 0x1261bc81ef113e 0x4842ef80711161) (w 0x6240bd405581b6 0x15e14782910492 0x1c3c02b807d0b99 0x64402a808f0126)) (q (w 0x20141bc86f50092 0x167c2d881248133 0x148459a852503b2 0x249448886230cca) (w 0x176414d82970376 0x21a412985db0bba 0x79c0c8809d1536 0x201406d80990f52)))) (q (q (q (w 0x20c42a083790036 0x1dbc42684711d0a 0x2aba04cc2e91082 0x8dc3f7857108f2) (w 0xfbc434828301b6 0x31c0478bc2818f 0x240417483ef05e2 0x2ccc31289250c46)) (q (w 0x3360988868818f 0x31c0c881ad088e 0x36d404580291666 0xc4008809905d2) (w 0xa600380090006 0x23c03a805513d1 0x15602a8804818f 0x1c1403e82b702f5))) (q (q (w 0x31c02b80550126 0xba400a80490322 0x132024c3790dea 0xbc444f829f08f2) (w 0x1a22026c37903de 0xb3202ac12101b6 0x18040ec800101c6 0x15404d82411192)) (q (w 0x17842db8b3517da 0x2484061866f0c56 0xa9c493879f0eb6 0x140417482ab053e) (w 0x14454d400186f2 0x176447280c30f3a 0x459986230c52 0xa4024804d0322)))))) (q (q (q (q (q (w 0x4404c82e903fa 0x1c00480030062 0x2d4c1e688648003 0x400d8d1b0a82) (w 0x332000c0070022 0xa7c0c88447028e 0x5450c81731c9e 0x26400084b706aa)) (q (w 0xc41748007023a 0x600480110006 0x2ab451740038fba 0x1bea008c47f071a) (w 0x23c048805f00b2 0x13240c840118022 0x29c400a87930022 0x1f3c3e687ad08fe))) (q (q (w 0x400387db0006 0x1c00085bb0012 0x2d8444185a28007 0x2d4c30e880506f2) (w 0x1c000800914e2 0x1c00085bb0006 0x19433883b28003 0x36d400d8231079a)) (q (w 0x224473588c70a82 0x5c0968007023a 0x167a001c001027e 0x1f3a004c46917b6) (w 0x8c459180650356 0x150446383cd0036 0xc3ed87d514e2 0x4740038001025a)))) (q (q (q (w 0x1b04693817a8003 0x111c44480548007 0x208a003c3790186 0x462b188250aee) (w 0x2dfa014cb750ac9 0x27a450f813500de 0x3dc19c835d02c6 0x21cc1bc812d098e)) (q (w 0x377c03389728063 0x146033882c8093 0x356a02ac17d0a21 0x1c0a02bc09f14b6) (w 0x111c13340598a22 0xb340dd800880cb 0x20743de8d571b5a 0x19e2238d968013))) (q (q (w 0x42037c44f0109 0x1562008c23d1ab6 0x164008d6b000a 0x1f64008e7d07bd) (w 0x21621f846f10d5 0x26639287150615 0x16d2063c2a30339 0x13545ee40cd876e)) (q (w 0x213c42d82a30b22 0x21d4337860f0e22 0x22bc41240e38cd2 0x25c06340e78e22) (w 0x31e388885b1006 0x1632042c08518d9 0x8f42bb8bdd04da 0x44e0c4801a81ef))))) (q (q (q (q (w 0x73a08cc1cd0035 0x63c00d411d83fa 0x4c6107801a824b 0x6a099c1a70035) (w 0x2e3400d4135929e 0x51e0fe8bce827f 0x6a0a4c4e30035 0x254c00d414d98b2)) (q (w 0x58e661801a82b3 0x6a0b3c1fd0d55 0x7f46f5416b88be 0x61e0fe8d988303) (w 0x6a050c0a10035 0x93400d41899bfe 0x66e0fe869a831f 0x6a088c1fd0221))) (q (q (w 0x371400d419d8e62 0x68e144801a833f 0x6a0d3c8810035 0xdfc00d406d80da) (w 0x6ae5f7801a8353 0x2f5a0d6c7f90035 0xd8400d41b783fa 0x6fe4bb801a8373)) (q (w 0x6a0e1c3430035 0x184c00d412f825e 0x73636f801a838b 0x6a0e7cc9d0035) (w 0x7f441f41d3845a 0x77e380801a83b3 0x6a023c0470035 0x32dc00d4137826e)))) (q (q (q (w 0x5be0fe816e83c7 0x6a0f3c1eb0035 0x2dc00d41eb89a2 0x1260fe8048816f) (w 0x6a001c0030035 0x7f40bc417582ea 0x7ce11d801a82f3 0x6a0fbc3690035)) (q (w 0x5c0c8400b8016 0x4bc35b858e802f 0x12b46ad84b48037 0xdc55e8510825f) (w 0x3a6074816c806f 0x146c0dd85250d25 0x5a0fec3790a46 0x1d1c73789870c92))) (q (q (w 0x2552101c75705d2 0x12e44d2820303fa 0x1cf43ab82e9047a 0x1d5413e8dc30e7e) (w 0x30c0c8420f8002 0x2ccc31488e5009a 0x1cf41748dc30eaa 0x231a026c0010e7e)) (q (w 0x43a4804d0c0a 0x38b406d80d4809b 0x22fc1c586eb0e26 0x1d1430a89250b3e) (w 0x10fc22784530aea 0x261c3f286230c4a 0x14045998635003e 0x193437987471b86))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc3a482e90eaa 0x2dc0ca8e2481ab 0x39bc06a88c70a82 0x1d5c3a78749009a) (w 0x83c4aa80010e7a 0x2a026c00104fa 0x169a05bccc50ca2 0x53c0a58a5f1266)) (q (w 0x239406140d5825a 0x65607988048297 0x1bec54784551855 0x15dc249871d02a6) (w 0xeb2107c47f04fa 0x12c09f83b10a32 0x92025c0b10256 0x1b6438e80bb03ba))) (q (q (w 0x1bec0478a5d158e 0x164426a8511050a 0x6a43e6839d0f5a 0x43c36c42158a82) (w 0x55c38e80bb03ba 0x21d410a8a8f158e 0x175c30785b7124a 0xf7c33786670cd2)) (q (w 0x83c0258191088e 0x22f40d487cd08fe 0x134280827d0a82 0x1eb43ee87cf0faa) (w 0xefc34b404b94e2 0x1bbc2bc84a90b22 0x2b1c01d8d531ae6 0xb9417186650d5a)))) (q (q (q (w 0x36c2c1800b03ba 0xa7c13e80b10256 0x2e3e2823d0ee2 0x25642f386510b05) (w 0xf7a05dc29f0e6a 0x38c04b8e410236 0x6cc05d8ac70e22 0x1f1414f800b0322)) (q (w 0x10fc0e6400b909e 0x3f4467895912ea 0x2c409580db01de 0x18a40a5897481c7) (w 0x1cd44ac86951186 0x10cc05f410f853e 0x2b1c3888195104a 0x38c0c881b3021e))) (q (q (w 0xa7c3e2884f0016 0x2012005c04d0096 0x45c3da814b81fa 0x3bc00e41178a02) (w 0x2c421f812b09ae 0x134c05f420f919e 0x65437c87b506ca 0x1ecc26b871b158e)) (q (w 0x1ef408b820f0322 0x2c026804b053e 0x7f465a881c822f 0x12e411e857701ee) (w 0x2b1c26a805883fb 0x30c00f8975103a 0x64422388c30b9e 0x21d447281fd041e))))) (q (q (q (q (w 0x18a4480897f124a 0xba431186250c4e 0x13400581171c9e 0x31fa005c04b053e) (w 0x227c39680db08f2 0x1661bc827f03de 0xe1443580ab0279 0x6440b78059103a)) (q (w 0x30c00f881c80b3 0x15040fe8059088e 0x25fc492887511ca 0x189c31489010c2a) (w 0x393c17486230c4a 0x1340058aab1b02 0x36dc005c04b053e 0x1da400683fc80b3))) (q (q (w 0xb44d7848d08a6 0xe4c72a80f717ba 0x240414f823d010e 0x21d4311897f0c2a) (w 0x189449281090c4e 0x1bc207bc2e91c9e 0x1bfa08bc0fd0162 0x4f608b83990432)) (q (w 0x241de803b0dcd 0x14fc08b840b094e 0xe843fd4009827a 0x1a9c3228b1309a6) (w 0x7c2468489069a 0x111c1ef86b90b9e 0x42407b80090322 0x23c4492887511ca)))) (q (q (q (w 0x189c3148615122e 0x393c17486230c4a 0x2c704829f00b2 0x14ba004c04d0096) (w 0x24143118407122e 0x2e14f8a0b1186 0x4ac02cc1bb164d 0x4fa07bc0b1027e)) (q (w 0x2fca02cc80500b2 0x25d450988bd004a 0x1edc2808ac70e4e 0x13542b44117902e) (w 0x45c38286b30a22 0x14fc07b819100b2 0x240430a8db50a82 0x393c17486230c4a))) (q (q (w 0x243db882b1066 0x13413e804b053e 0x24255804c8013 0x9e01381408013) (w 0x4ac10780db106d 0xba418786230c2a 0x12e05887db10b6 0x129a07bc8cf0321)) (q (w 0x186c2ea88e503c2 0x1ccc6ba88370da6 0x3dc0958ac701b6 0xba4420876f087e) (w 0x12c4da80b110b6 0x1f0c41880d50322 0x243ed827d009a 0x36c6ba81cc822f)))))) (q (q (q (q (q (w 0x26d408b812b158e 0xba40c880b10096 0x20c406a885b0f86 0x9f402680090fb6) (w 0x1bac50a88508097 0x1104597838b158e 0x18d41c2859f0696 0x239402c8823081a)) (q (w 0x18a47428615124a 0x140418786230c4a 0x45e42d82e91062 0x1665a980cd00b1) (w 0xefc59a8e2f0f0d 0x20401284a70c4a 0x1bb402c8823142a 0x1ccc6ba88bd02ae))) (q (q (w 0x9f4742853f158e 0x21043b788310a02 0x9642d82e9109a 0x35d40e680591429) (w 0xa5c0128e85158e 0x12c08b89b50536 0x20c4026827d01aa 0x1f6c42d87c305d2)) (q (w 0x2442685410012 0x130c25e85628013 0x185446a812a804b 0x2ccc72a8623011e) (w 0x17fc218404b85d2 0x136332891711e2 0x14741b585250b71 0x25c13540598a46)))) (q (q (q (w 0x39c3888655053a 0x38ac224887e8103 0x33638e8ac70df6 0x34aa06ac1a90e7d) (w 0x236c18640318062 0x32140dd821b0592 0x269410141179c52 0xe4c3ab413d8eaa)) (q (w 0x1d544e781e5027f 0x6439f873d04fa 0x314321416f8012 0x1d5c09e8393087e) (w 0x1cfc13e8755139e 0x111c09f40c58e92 0x4fc0628190827f 0x1cfc13e8755139e))) (q (q (w 0xba400d40c58e92 0x111c0318757134a 0x1d240628017118e 0x1cfc13e8755139e) (w 0x12cc0b48cf48037 0x3162d685f10bea 0x2400c801b0e79 0xef472f87b48037)) (q (w 0x171c442847f076e 0xec36b88e11ade 0x9f46fa87c30f6e 0x1ec45908698827f) (w 0xedc3da8b5301e6 0x374c536888508fe 0x1f0c3db813f0322 0x1c6a09fc27d1bea))))) (q (q (q (q (w 0x15dc09f81dd0fc6 0x1f0c3d68df50f8a 0x38aa09fc27d0f6e 0x1adc3078cc5158e) (w 0x6442bb84470b1e 0x5a613e87d30fba 0x9f40b48ac7151d 0x19c0c841698fb6)) (q (w 0x5a438e87d30fba 0x4fc00487db0f9e 0x183c2f741698036 0x5443378223044a) (w 0x1bbc42287711a3a 0x15ec44241519ae6 0x35cc42f8c8302a2 0x97c025829f099a))) (q (q (w 0x546470829f047a 0xe3c01683fd135d 0x115c04a861512fe 0x3954311802b130e) (w 0x393c2bb82e90726 0x1c143b388271066 0x8f401d88e102a2 0x654040403b853e)) (q (w 0x111c1c98ac7018e 0xe4a040c29f047a 0x2044198e4f01a2 0xa7c11e803b0322) (w 0x58400680c48077 0x18545ee8cc5005a 0x77450586231202 0x1334280829f0076)))) (q (q (q (w 0x6c09f823d0012 0x5f408b400d82d2 0x2ccc311890117ba 0xee42d82e9047a) (w 0xee01d8ac71369 0x23f4253888f0611 0xecc07585e88103 0xf0440085f90762)) (q (w 0x2041db83bf077a 0x12c4da8a5f0dda 0xec399885b1aea 0x5a400688411062) (w 0x242668501027e 0x3600d84ab0036 0x4bc2e7817d09d9 0x25fc43a88cd0852))) (q (q (w 0x188c3138901122e 0x12bc102841c8037 0xc4c1718b870c5a 0x14041ed801b1416) (w 0x6e14f823d099a 0x183c2db81ff11a1 0x5fa01dc2e90c56 0x19bc332860f12fe)) (q (w 0x37b41c282eb05de 0x2d943ee87cd0aee 0x1f443af84cd0a02 0x28c3834081847a) (w 0x1c7404ac37901e6 0x1f7439c8d970f9a 0x25840f280810322 0x3428087cf0a86))))))) (q (q (q (q (q (q (w 0x6439f87db0f5a 0x2d4c3da40818012 0x30ac442847f076e 0x1ec405987c50aee) (w 0x3163e18df50f6e 0x643a4816f0e85 0x82446640c78012 0xba448086150592)) (q (w 0x9f40f888030c46 0x2c452240d18a86 0x2714311897f0ace 0x2c40cb86ee8163) (w 0x4ec21f84ad0726 0x8f413e846f067a 0x25441240b1853e 0x21140d9810f0036))) (q (q (w 0x6e0c888330ee2 0xec21186a5135d 0x64400d83931caa 0x2414f80d10162) (w 0x342a180c7047a 0xe141008a0e8037 0x2d9421f88231512 0xba42a1880108de)) (q (w 0x2c60798706812b 0x19ec45581f50239 0x279c284849f09c2 0x61c05180b11592) (w 0x15a058c46306f2 0x188c3528615005a 0x8f45998e550076 0x14ac446403b85d2)))) (q (q (q (w 0x18b431b85b1170e 0x129a02bc6750cee 0x1af459a80d18ec6 0x1a8c4bf862b11ca) (w 0x15c25780110d4a 0x111401d829b052e 0x208c206830b0882 0x216c04a81910162)) (q (w 0x1dbc42088311002 0x31411e80c70036 0x24266850104fa 0x4600685430102) (w 0xa1a00dc4ab0105 0x1cfa01dc09f0306 0x181456740578956 0xa7c25588c7027a))) (q (q (w 0x3400d80570a86 0x3600480190022 0x6400684ab0ea9 0x1ab2006c0110012) (w 0x51a008c58f10c2 0x206047842f065e 0x25340bd89cd0025 0x4e25a814d02d6)) (q (w 0x15ba01cc0390391 0x29b42ba885d00f6 0x54c0464083896a 0x1ca411b86910e3a) (w 0xcb419c8146811b 0x2a3c040808d012b 0x16dc48b8083052a 0x11fc1c2866f0cca))))) (q (q (q (q (w 0x1f743e684471522 0x12d43d687cf12c2 0x4c1da80290322 0xa601c801918ea) (w 0x1f143da847f0105 0xe41da81910f6e 0x15d41f6885c8103 0x111c14f858f0107)) (q (w 0x3400483b50322 0xc4c1028280811b 0x23435b862b0c1e 0x4c25a8729046e) (w 0x24006801918ea 0x2a4404a408d853e 0x15d45368e7d012b 0x64425a808d0eda))) (q (q (w 0x4c2a18039076a 0x3400c8c7504fa 0xa02046c29f0012 0x240430a82c90412) (w 0x393c3948623046e 0x1fd4419809505d2 0xa414f8081011a 0x31d400984b50a86)) (q (w 0x9f4004800d0032 0xba404189868053 0x1af406883108103 0x3a2041c6230cca) (w 0xec16482cb037a 0xe1201dc9010c2a 0xec3328083088a 0x8dc040829b052e)))) (q (q (q (w 0x200404a83f90e52 0x20c442d82e90a86 0x1f0c3ed876f1082 0xe40148823081a) (w 0x4c1da8191096a 0x24006801918ea 0x105c2c7401384fa 0x19a430788750502)) (q (w 0x13cc49e40298cde 0x2434142403982fa 0x642558c748077 0x26004800d0026) (w 0x11ba006c0011349 0x27b441e40138682 0x4b40048129011e 0x20619c832c8033))) (q (q (w 0xf6c4ec89970609 0x6445d587b5188e 0x1edc56388ad0e36 0x126466440838036) (w 0x2441e81d502fa 0x25617285f2811b 0xa7c11e8901016d 0xb9c6d48e308163)) (q (w 0x1ccc2c28823142a 0x39da05bcac71756 0x1edc37c80970076 0x41c14f804a8077) (w 0x16ec6d8800108e2 0x1c22025c0091b7a 0x53c01e8e0114be 0x1441aa85bb0a72)))))) (q (q (q (q (q (w 0x264201ec0090096 0x6414f89b514be 0x134c27a800a8033 0x230c2e78447091a) (w 0x12dc23181730322 0x189c43a8355007a 0x393c31289250212 0x408388bd025a)) (q (w 0x16ec6de82e908e2 0x3da025c0091b62 0x35741c283df087e 0xf4424804b1b82) (w 0x393c31488e506aa 0x408388bd025a 0x11c46de85bb1b62 0x22e4005404b8012))) (q (q (w 0xedc246800b869a 0x147c46185cf088e 0x12dc23181730322 0x189c43a8355007a) (w 0x2494084862911ca 0x22f40968e4f0c4a 0x11c40818001020e 0x36c42dd8dbd05d2)) (q (w 0xf602585390012 0x142c04281531b7d 0x14e401e8dc1070a 0x23c449288e50096) (w 0x188c31286290c2a 0x22f409683551c9e 0x36c40008471020e 0x240818dbd0b76)))) (q (q (q (w 0x12e50d8546807b 0x1f340c8847f0199 0x79406a87d31b2e 0x1f6c39f87cf0a7a) (w 0x1eb43eb8bc50fba 0x401e800904fa 0x9741db8450818b 0x30ac44281910df2)) (q (w 0x2cc42f80830aee 0x1f0c6fa87b70e7a 0xf413e8ced0f8a 0x20e06280090002) (w 0xf7c38880970235 0x64456386650d72 0x217c05d829f0162 0x20cc4b7885b0eae))) (q (q (w 0x7041e784ea8163 0x2f744ee82c902fa 0x189c480861510ea 0x401e8b330c46) (w 0xba411e80090976 0xa7c42f86be8177 0xf413e80bb1b86 0xff205dc0090002)) (q (w 0x26bc015838f0896 0x7042bb8ae10726 0xb24016802502c2 0x25fc4928bdd13ba) (w 0x189404f89010c2a 0x245998e550c46 0x96174823d0002 0x370c14f80b71369))))) (q (q (q (q (w 0x2c405d8191004a 0x401e800904fa 0x96041823d018a 0x214c4d681e50725) (w 0x14f467c897110aa 0x240628083004a 0x22f441d4025807a 0x7cc4ab402b825a)) (q (w 0x12409688c71216 0x182406d898c805b 0xba40168019024e 0x12400d80570056) (w 0x2413e8025025a 0x15441e40198002 0x142c38e8ac70df6 0x183c2db88f1124a))) (q (q (w 0xe1433786650cce 0x3543e987cd0322 0x1f6c39f87cf03ca 0x1eb43eb8bc50fba) (w 0x6e000803d0012 0x24676885f0079 0x188c5c285f2804b 0x26c448489010692)) (q (w 0x5f40eb85110076 0x64404b883d011a 0x1c6c56386f9004a 0x1edc39e80b309ae) (w 0x33b43e287c31bea 0x1334004827d0eba 0x9600d8001007a 0x25d2015c0e31065)))) (q (q (q (w 0x2b1c0ee88c31756 0xd3c04a403b9066 0x30435c8a0b054a 0x24042e588e50c46) (w 0x14444d889090c1a 0x20f202ac097053e 0xec388805502fa 0x1d5c0f2802b0322)) (q (w 0x1dc4419896f10b6 0x401e84cd0012 0xae012801b0032 0x6441db83890015) (w 0x164403f84a9094a 0x240443a88e50e8e 0x188c3138629003e 0x1d244ab8b3303ca))) (q (q (w 0x9f46e187550e96 0x64000803d0012 0x6c012802b05d2 0x14141cf83708017) (w 0x18fc2338465005e 0xe2c57e86a707aa 0x167c21f844f08a6 0x312c23f83850c6a)) (q (w 0xba408480ab1022 0x11546918d6a805f 0x11e4085403b8d7e 0x24142528c4b0aea) (w 0x2394017803b003e 0x18a430a88f1124a 0xa7c72786230c4a 0xba442f8a790d7e)))))))) (q (q (q (w 0x1b6c2838bf6805f 0x129c4c3859f077e 0x111442986ed1aea 0x185417484470882) (w 0x239431289250c46 0xee06e8b330c52 0x15629383bf1659 0x18ac2d882231669)) (q (w 0x15e17482330f0e 0x15c0e68bab1429 0x21043b78d7500aa 0xa6c4d68c131446) (w 0x297c01d829f052e 0xee174827d158e 0x39dc0478a010e05 0xedc1d9832f085e))) (q (q (w 0x18a448b88e50952 0x31b4599801f0c46 0xbc0c8803b151e 0x6400d80250056) (w 0x2c13e8009007a 0x142c5d588168077 0x1564168ac70e4e 0x31b438280370b21)) (q (w 0x23c4492887500aa 0x189c4808615122e 0x20c459986230c4a 0xbc0c8803b124e) (w 0x6c012802b0016 0x9f4004803d0032 0x6f 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,1058446529826791470),(2,539804122416464118954915717152),(3,4766908537161725260207902129643542),(4,15772106807),(5,837756395800870944),(6,102265185542259),(7,846849518089030855946956030024),(8,34564126648812321190273109572560019512),(9,1040456322922479823),(10,126456119107681),(11,704545),(12,12483190839),(13,837704718754365472),(14,1277980),(15,309514329630174497402702463008),(16,4746383463504526401794694638403639),(17,968389931717550246),(18,837701420219482144),(19,87971601776673),(20,874053976508912225204654497830),(21,837737704103198752),(22,1053942378966294558),(23,38884604645689509124546952567561052192),(24,71032915284523646278934561),(25,247603725368623709387250311174),(26,824238454522781742),(27,932347381138440224),(28,1058472913676345383),(30,15436562487),(35,1058466321506164782),(36,15703859233),(37,2535561198696006806133832484716578),(38,106695340947418739758481430),(40,15704342561),(44,581900129045392941349270601788),(45,127005874454574),(46,130869429999517199419834399),(47,118211393142934),(48,932341889620869256),(49,11879456814),(50,20771641890459601515178759533948583968),(51,309521584070576445207083221021),(52,39050758155080653283312675879683358752),(54,6899793932026177134622),(55,517287686287241817771462964808039732551712),(62,106393515834298360130027552),(64,1040448076048335047),(66,113809654857817),(67,569514684613691842565683814432),(68,129757942775889),(69,126457663119481),(76,2430993581946599215423835047471378728346714140),(80,100616723832878),(81,127007486197961),(92,1040432130579177617),(94,12215115830),(95,164715609056293214608402239853931062886425),(97,871580820129416288927610495008),(100,8670938105125499658439),(105,127005875118126),(107,4421941665151181959016831261311008),(108,170158797577273606140365869870044261097498),(114,8194885791725961331990504667365408),(115,846816878936737813310948958263),(118,8670789456647290773568),(129,15705358542),(130,113254932422687),(134,53337808894540999463727531619241926682),(136,1053945127477592111),(137,100616656707630),(138,291312613170826140725188003059089172545568),(140,129205167022126),(143,21468381204529357244437259084054586359679738642464),(145,716157013416132753),(146,127005875298350),(152,97318256042030),(153,11409891374),(154,127006881947694),(155,68613440102104832433602606),(156,284754017687187867269845041178),(160,10470228001),(161,65893172486485231494725663),(162,10470162465),(163,1040455772025569327),(164,8670987648019868377134),(165,129207314800799),(170,309521584070576447957741535264),(172,127005875322926),(174,1058472920455176306),(177,8523364137141049483310),(178,203417369329699),(179,1099006964489142319),(181,127008760995886),(182,14905419600110310195234),(186,71032915284523647956598830),(187,8523382164185217736849),(188,1053956125546111007),(189,12081004712),(192,1035946124346056751),(194,120411020517535),(195,8670987648569691291695),(196,1058448729051447342),(197,69823362131476081516896302),(199,6936818037214422122542),(200,1753174),(201,102816619053134),(203,13893157009),(205,1053945129088532527),(206,129204697235502),(207,129205234262062),(208,1058466322848481437),(209,15503532078),(211,127005002899502),(213,127005942538286),(214,12081045550),(216,8154447287109207810198),(217,14362312793),(218,8597025012095827361942),(219,8523413693780991590447),(220,8523413693231168675886),(223,1040432129639333934),(225,932347938612379694),(226,129204227457070),(227,102815948431406),(230,1967621539120206919593305221365786),(231,12550774830),(232,1040449725315604639),(233,70729798219254223223267374),(236,86869069389854),(237,129205166882862),(238,12483526717),(239,8670879542385613029422),(241,1058472368820109358),(242,1040445321497026649),(243,101716906524718),(244,128452353101016640017219596),(245,1040432131384459310),(246,12282224797),(249,70729798219245426123612206),(251,1053969318881452078),(252,1067457027952148576),(253,1058448728380383377),(261,3691698164114307475834812584394784),(264,127005875159086),(265,7933059316282608001174),(276,1053960524197716082),(277,11879686190),(287,17531416866987304116371462),(290,12282232991),(291,968390482010407057),(295,12148170866),(298,12282388594),(299,12550824050),(301,71946777681972486200700469567958466566),(302,849264650346164774728439889952),(303,127008291610783),(305,14564114486),(306,114859759342597481028821024),(307,170161290366645055612344402610657182367776),(308,115461137539186),(311,1058472920723677298),(314,1053908841110855786),(317,128657491878086),(340,981870486714253360),(343,2028399433919380983149711151349784),(344,126457662865432),(348,103916265455784),(349,119852807495711),(350,11806208971939372072977),(353,102811988394045),(355,106390084357094681826557981),(363,842273747243450525),(382,12987489691780497276944),(387,12986944725439192760337),(389,156547503123621811077211596800599508926496),(395,1058472919918108786),(397,1040455773166624969),(398,927841589400092719),(399,1040455773166624945),(401,102815948292142),(403,240186967199498103152342990870),(406,14228750536),(426,15705358432),(428,37783396492984790827851801),(431,127007620407462),(434,309521583664748077784295014425),(438,10604183585),(439,12765628834200420605963),(446,1053962723422486682),(450,12987070831177367224352),(456,1042411407431183614644270325782),(457,309521584070535900715809177632),(461,119861063303371),(466,12214255649),(469,1035913683047817277),(470,15167873138),(474,129208120172658),(485,103366643867802),(489,119311441690777),(495,12987052816778924843040),(499,127008023109655),(500,120410819158130),(505,14430134386),(506,14698569842),(507,85768417288256),(516,124258908258418),(517,1035947774887862365),(518,14630715485),(524,12655011423452152913952),(525,547234787217611054777789235344),(530,2398324453952576544793),(539,1053969321029198031),(567,127008090284239),(568,15705358456),(587,11409694766),(590,100616052662425),(597,1302561),(599,194620672491619),(602,129208120270962),(603,15705358563),(604,15436898419),(605,15705333875),(611,121510733349021),(613,986403230916870298),(615,1035947773344825441),(619,4612122915974116999197),(620,15435563055),(623,2535600816706162261670369016897568),(626,16443449533),(644,8670956116774760267930),(648,11437526309087280939033),(649,102815746965618),(662,128658297241686),(665,26297162157928485549760538),(666,14430150809),(687,15168135282),(694,126457662898204),(696,134154512908402),(726,222653386407942),(733,15705358400),(734,113257550340174),(736,129205167063086),(737,37783396411919996394340381),(738,8523382168583801094294),(740,11140472878),(744,1035948325248549047),(748,3383583),(752,3547423),(753,101167351988383),(754,32947139636544433371283490),(757,309521584070576447957741568032),(770,129207314800785),(771,529884280459922632698105167897),(775,3547447),(776,36573585072016539659739153),(778,3383611),(782,14228791503),(789,3547457),(793,824246153520562329),(797,3187015),(801,711652310518538270),(812,121510599155912),(814,3514715),(817,995410979054829682),(821,129207784661199),(825,995410978652020850),(828,14161477815),(830,927841588460568623),(835,11806713413031996907552),(838,1032495794575179479632694444058),(839,127008761307337),(847,3416435),(851,1747451636638908488),(860,12987052816778589241376),(861,120960977182834),(863,15705161848),(882,8523238036351483216022),(907,101167351980146),(916,124259109585010),(917,222654259019807),(924,20771641890459601515178759533948788768),(937,777500097263769101223275757627),(953,128656685604951),(954,127008023109787),(958,55616786528941771532173456),(961,963220717485135060304172531784),(962,309521584070535900715876286496),(964,103366643630194),(965,14315123814493300858897),(966,120960977658043),(967,102815813828687),(972,134153036587122),(989,842274846687944858),(997,455612715171317528545010548880),(1010,55011954377971918168129566),(1011,11806970151753713795104),(1026,129207314800794),(1028,12765849526525684760635),(1029,299610809168213914324107051039),(1030,120409074098346),(1033,846779546565165170),(1037,1058466323519627468),(1040,842274297670320242),(1047,1098993770350174322),(1053,10604216353),(1054,128655344058414),(1059,15436021807),(1061,16375799922),(1067,120960977428594),(1072,1022601344229814078840305811543),(1073,794823699591872109683300106262),(1075,114852565094406982325723196),(1076,19647258430245742634549270),(1081,129207314800791),(1082,3449209),(1083,123617129618052973334986786),(1096,126454441230369),(1097,37783211921946417352228890),(1098,29319808829440772280672285),(1099,36574286084320138245832736),(1101,100615985537169),(1110,127008023109785),(1112,1059731987518848873676346228762),(1113,27808651550416138681237526),(1114,103366643654770),(1118,1310879),(1121,299610809352780439751368302624),(1122,1040440377856114857),(1123,10604380193),(1125,118209782210714),(1126,11437526296992653131814),(1129,16443408569),(1135,309521584070576447957808676896),(1137,120960977199218),(1138,3514721),(1139,2892097),(1142,309520072249192106574746091552),(1144,3383643),(1145,711654507394080798),(1149,37783211917454912755327005),(1152,3383607),(1154,36574286084320138514333728),(1155,2629943),(1156,19647073926779507122053142),(1157,10604478497),(1163,3383639),(1164,309521584070549423609117614102),(1166,842273747041992818),(1168,117659958714422),(1170,3416445),(1183,124259243876466),(1186,3416411),(1195,128656686170142),(1200,13824950319),(1202,963870386419859479),(1204,981870487116439579),(1205,968391028141899890),(1206,102816686727321),(1207,15705161852),(1208,15704260655),(1210,14631010397),(1214,100616455315570),(1215,3383667),(1217,986375740105891990),(1218,309521584070553915114050027549),(1219,37783211921949166198521888),(1220,37783211921949165929889821),(1223,14429937823),(1225,102816753819802),(1230,113260302041135),(1234,86869271273502),(1235,1400686012351053880),(1238,128649974456375),(1239,13651153631026661179442),(1242,83567246254135),(1246,14429708442),(1247,119852807954519),(1248,12282224794),(1250,96718529974000387191210001),(1251,1062978719843835950),(1254,14161272986),(1257,120410953302203),(1259,120960977617083),(1261,129207784399021),(1266,927808051544481870),(1268,1058466323049865370),(1280,14698143894),(1281,10671595553),(1284,12416557208),(1285,11806461178467179749408),(1288,15939040835254534996024),(1290,981870488727281691),(1292,128658296979510),(1296,118211594494102),(1298,120410617782426),(1300,12282405017),(1310,134702725243050),(1313,10671595665),(1316,1040449725517127830),(1317,12765709902292852490266),(1327,10671562897),(1334,36574286124867380379582496),(1336,15436726336),(1338,127008761110697),(1340,15705161824),(1342,10671570977),(1345,128656686366774),(1346,109962371203209),(1348,309514329630174497402702397472),(1351,12215058489),(1352,129207784562893),(1356,4612122915974116933661),(1357,10551929453568162258970),(1363,113261912113209),(1364,819723859510845494),(1372,128655074705455),(1378,10738720921),(1379,10671595673),(1380,14765744330),(1381,386275075653531635507761176635),(1384,309521584070549411513952895005),(1390,259998238514953939953316651042),(1392,14020088512500852293692),(1394,113652309244507546731610189),(1424,87421711761553),(1426,120960977617053),(1435,12617998506),(1437,102816619479190),(1447,927827290380279867),(1449,129207314809039),(1456,1103511116020621519),(1457,927827290380312637),(1458,1058472920723677391),(1461,103916131229862),(1477,102816485294234),(1484,571996609764109550677863374870),(1485,571996609764109550677930729494),(1497,124807925784691),(1506,15705161792),(1522,113259362123823),(1524,7933054830278253674646),(1525,96718677547955175890878481),(1532,12349530271),(1535,113260301647919),(1543,113260301385775),(1554,12550660249),(1555,100616455323807),(1556,7933045809333962793113),(1557,36574286124867380446691360),(1559,120410080772283),(1560,1040455773099507878),(1564,119854821285981),(1567,119857237205085),(1568,87421577068602),(1573,128657491869786),(1578,262473514573408822846990909467),(1582,117112015798416),(1587,981871586695684126),(1588,129206509478086),(1590,14362542169),(1594,1058472916629209118),(1598,109412682432649),(1602,11812519982),(1603,100616052662429),(1606,1053968771273375951),(1616,12617998487),(1620,124806650757288),(1629,118209849516210),(1636,11812552750),(1638,15705358383),(1648,1035926881885814886),(1651,11437373169657520111647),(1660,15705161775),(1662,14497276083),(1665,1666447868389384290),(1671,13825212463),(1675,10201727009),(1677,15436726319),(1685,129207382008015),(1688,96720780832567248749453344),(1689,981863890114289680),(1691,8043708243427744768027),(1696,11843201539279130247199),(1697,215421213946507966182341214239),(1698,240186664156269352916145717279),(1708,927841584031473721),(1710,1053962166686457949),(1717,927825092632322126),(1722,85769960824925),(1723,927827291655610446),(1725,71946777714159531832689697108019986472),(1729,15200680130468276559932),(1733,968390482211307670),(1734,113260301246494),(1735,126454440779806),(1738,11843372698607375024160),(1739,309521584070576445756839034909),(1741,126454038126616),(1745,11806735945873540644896),(1746,12550840477),(1752,15705358460),(1754,15436726368),(1755,15436726396),(1758,128658297012282),(1759,128658296766492),(1760,128658297274458),(1761,100066161795102),(1773,711652308370792478),(1774,118210050850999),(1782,37783211944481459865616416),(1783,116010759012502),(1796,126457663143994),(1807,127008761061542),(1810,11141259310),(1812,11409866798),(1816,12765664863547799822362),(1829,16443449524),(1831,96718677800160054364004384),(1842,103366643671194),(1845,10604445729),(1847,119857371389982),(1851,12618009843414642122777),(1854,981897974974750798),(1858,15436726392),(1860,15703998511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10a435383a10f05 0x1d4c35c83d5069a 0x15d430a88e51422 0x12242468c4b0986) (w 0x18a4315847904ba 0x230c00f89050c46 0x1afc3b9829f1c9e 0xbc0c8803714f2)) (q (w 0x9401582e90016 0x6426680090036 0x11e435d400b807a 0x135c252881f0e5e) (w 0x18a40f288e5003e 0x21543f38853135a 0x33e44b887d70f7e 0x2413e800b0a7a))) (q (q (w 0xb2005c03d0032 0x9f4005812d117a 0x1d22004c0010012 0x1cec005c755002a) (w 0x2f200cc0010012 0xa540d5401b8012 0xae0578210804b 0x6aa017c0af1401)) (q (w 0x231c7358003056a 0xe0fb812d048a 0xde00480010e75 0xda01dc1bb00b1) (w 0x18201bc009017a 0x28240af803f00c6 0x14d40778293150a 0x4ac1228bf900ee)))) (q (q (q (w 0x2bc02f8337065a 0x1ed408a87c4807b 0x205a01fc7c30f6e 0x15641888331596) (w 0x208c1ed803b0271 0x25d402a801510b6 0x4ac06d80ef03ba 0x19ac01f8191015e)) (q (w 0xdc28084b90032 0x30a45f4403b873a 0x2fe419b80790652 0x4ac01d805f007a) (w 0xee01b8019015e 0x25d421f81cd06a9 0x1e4077843903ba 0x232c2dd80db1b7a))) (q (q (w 0xec0178c8d016a 0x323201dc019006e 0x44c0ce403d8452 0x2fe403c897d04d2) (w 0xf202bc0af0256 0xec00c8057005e 0x21cc0ba403b806e 0x261a01ec0370076)) (q (w 0x943ab82e91cde 0x16c39e800d007a 0xac01b803b0002 0x49441e803b006e) (w 0x31d2012c0370076 0x494000883d00ae 0xdc01d80250057 0x4b4122800a804b))))) (q (q (q (q (w 0x40048025074a 0x2401283a50006 0x6c0008d8f0007 0x213400a882a8017) (w 0x2c0018541004b 0x1d5c63384de8017 0x34aa01dcc7516ca 0x99c46f874708f2)) (q (w 0xec0c8875705d2 0x31d41ce874903ca 0x1cf439b873f0a02 0xee000800b0eaa) (w 0xec01ec53d0ea1 0x360a01dc0010006 0x319c00682e910c2 0x18140f287470eae))) (q (q (w 0x1d544638749079a 0xec00b873f0e7a 0xf4000800b18ea 0x2f4006c0010006) (w 0xa5433c403b8012 0x64461580b51492 0x15dc3e6826708fe 0xe743af87dd00d2)) (q (w 0x2c0f2800d0a02 0x27a42738dee80af 0x2bc05180fd0a12 0x2c001818706f2) (w 0x744005405f801a 0x245c0074061801a 0xf043c586230c76 0x88415686110626)))) (q (q (q (w 0x226c3198d330e22 0xf6c23d897501de 0x1dc442288250616 0x14042668003073a) (w 0x1840c8805f001a 0xec02b800b03ca 0x1c940a985e2801f 0xe4c39c80d7052a)) (q (w 0x64400782e91b2e 0x14040068061007e 0x2c0f2839d00be 0x1272007c03b00ae) (w 0x181c382405782a6 0x20cc174857700ae 0x64400787cf00aa 0x14040068061007e))) (q (q (w 0x3e1ce803b00be 0x202450a865d1161 0xc2c04280a900ae 0x216c61c83db05d2) (w 0x208c3ed876f1062 0x1840c8803f001e 0x1404266839d00be 0x3e005803b001a)) (q (w 0xec00783170015 0x34017803a801f 0xfe7448002805f 0x1efc6ae84df10a9) (w 0x3c017803f03ca 0xbe001853d0016 0xbc01fc53d10a5 0xc4b8800f0006)))))) (q (q (q (q (q (w 0x19cc471402f801e 0xbc01d800d07ea 0x87c1008d7a8077 0x2a2400f866f043a) (w 0x357442a84a505d2 0x2441c87bf103e 0x14f400181e51d12 0xbc005800f0006)) (q (w 0xc4b8803f0076 0x12740a04003801e 0x4b4643812d0017 0x240068003074a) (w 0x1742006c9610007 0x2433e400f8006 0x127468b401f8006 0x4069873a805f))) (q (q (w 0xc3a185430012 0x84201dc0010032 0xfe004873b015a 0x18ac64286870ead) (w 0xfc0c886b90cde 0x1cf43aa8749077a 0x1b4400187430e7e 0x439d81250076)) (q (w 0xc4a01fc0190012 0x1cec092873f0b92 0x190c18340558012 0x15431488e50e92) (w 0x1d0c39f803f1bb6 0x6401d86d10006 0xc01d899d0002 0x231c01a87488033)))) (q (q (q (w 0x24000873b0eaa 0xc6c640198032 0x1e4a000c0010032 0x41200cc00900b6) (w 0x21c6da403580a6 0x15b201dc97514e2 0x3a146da8db700ce 0x3c4c181911c12)) (q (w 0xfe00d80a90006 0xc01f80570075 0x15dc303403b8036 0x20cc382803f85d2) (w 0x1563db87cf1062 0x3a146db803f0561 0x3c0018a711c12 0x21a007c03b0036))) (q (q (w 0x3c5388db50816 0x282007c0010006 0x6e465484770a32 0x97c07e81eb1bde) (w 0x400181c5015e 0x32c15f403b824a 0x7ac6138185007f 0x29d40dc80b502c6)) (q (w 0x6c092803b0976 0xee00780010006 0xb9c24080e10399 0x1e6c37b871908aa) (w 0x4943c8879d0f52 0x2452f8a431c4a 0xcfa00cc0190002 0x155c62e835f1b16))))) (q (q (q (q (w 0x13f415b8a750a2a 0x5ec0d680a1026a 0x6ac05781eb1bde 0x4940008003038a) (w 0x7ac01f8c2680af 0x2d40b180230872 0x12ec53a84f10372 0x6400d812500ae)) (q (w 0x3c00080030076 0xc2a187b08033 0x2a407e81228037 0x200c6cb8d6b0047) (w 0x400d80030a86 0x200200dc019006e 0x97c02a801b0a86 0x226c00c8003003a))) (q (q (w 0x401b800f0046 0x2b840f68d76801f 0xba45f58625124a 0x1ec440088030dba) (w 0x4001800d0a86 0x343c00c800f003e 0x23b2007c0190006 0x39f45a788930402)) (q (w 0x16f440187f31a6e 0xc00685430f62 0xdc44d800f0032 0x640018d0f0002) (w 0xba411088ec8037 0x16f440187f30dba 0xc4b085430f62 0x2f9400d800f0032)))) (q (q (q (w 0x3e00180190036 0xe9444d812d005d 0x3c00cc0010012 0x4b400580008037) (w 0x6c0078009074a 0xdc0458e84801f 0xb1c3ee401b8006 0xda00fc7db0f9e)) (q (w 0x8e007801b0056 0x3c38b400d801a 0x47c0c8402b8002 0x1fd40158295076a) (w 0x1ec440087f71006 0x8c006854319f2 0xdc00d800f0006 0x4b400580190007))) (q (q (w 0x2400183a50002 0x2001c2c10003 0x76c000400983c6 0x3612580008017) (w 0x2007c2ff0001 0x46400040198396 0x8e12b80008037 0x2015c1010001)) (q (w 0x3fc000402f81f2 0xee16a8000806f 0x201fc0f10001 0x3d4000405581f6) (w 0x16e16c800080af 0x202fc2db0001 0x71c000406185be 0x1a6168800080cf))))))) (q (q (q (q (q (q (w 0x203bc3010001 0x25b4000407f85a6 0x21e51e80008107 0x2045c9d70001) (w 0x2cdc000408d8a26 0x25e0018c40812b 0x204fcc250001 0x1e6400040a98292)) (q (w 0x2c61918000815f 0x2059cb3b0001 0x328400040b59326 0x2ee4098000816f) (w 0x2060c8210001 0x20bc00040c5985e 0x32e3728000818f 0x2066c1670001))) (q (q (w 0x215c00040d19b4a 0x3563c7800081a7 0x206ec1fb0001 0x377400040e18302) (w 0x3a60c4800081c7 0x2075c3cb0001 0x63c00040ef916a 0x3ce0cd800081e3)) (q (w 0x207ac1110001 0x67c00040f7923a 0x3ee16b800081f3 0x207ec9c70001) (w 0x1e3400040ff8b82 0x41e0c980008203 0x2084c7bb0001 0x276c000410b9cca)))) (q (q (q (w 0x1b60368000821f 0x2088c93f0001 0x20340004113836a 0x45e001823e822b) (w 0x208cc55f0001 0x70c000411b9716 0x47e0e78000823b 0x2091c7890001)) (q (w 0x62c0004127931e 0x11e02380008253 0x2097c2510001 0x274c0004135826e) (w 0xe001825a826f 0x5ea000c2c30001 0x2c608d80b10266 0x111c23c81010a59))) (q (q (w 0xa7c2bb8785130e 0x28642dd84711b62 0xd5402f82e10036 0xa7c4c4411b8036) (w 0x36fc2dd85770922 0xd5450c84711b62 0x6c08d8133805e 0x46c1fa84088237)) (q (w 0x55208dc01b096e 0x28642388db1053e 0x64403d808b08f2 0x28940d885bb06aa) (w 0x1cc03d80c50116 0x6c08d80690076 0x3322039c11b0046 0x12e403dc0fd0a96))))) (q (q (q (q (w 0x2a6c39f408b80e6 0x18ac2f083110f26 0x46e0158060818b 0x46c12781ad1991) (w 0x22e039808b0237 0x22c03981330161 0x1ce039811b0117 0x6c08dc497118d)) (q (w 0x18e03181d28267 0x4cc02885391121 0x541aa407380e6 0x11e023813388e2) (w 0x33f402f407380e6 0x4ee068817a8273 0xb8421f80570271 0x261c6158dbf0a5a))) (q (q (w 0x16ec14f898514da 0x37046d8857708fe 0x2864039800908e2 0x44429641398012) (w 0x44623884b7088e 0x18ac50582e101dd 0xe1426b866f1b7e 0x16ec088829f1b82)) (q (w 0x2403984711b62 0xd540048a190272 0x47c03188c70012 0x44600481030012) (w 0x6c05480150239 0x1641ed88068273 0x7e441989751976 0x15c02d82e10142)))) (q (q (q (w 0x6c08880e9025e 0x1cc40b84b901fa 0x44403984b90272 0x234c1cd81de80b3) (w 0x1e414780c704e2 0x3dc05d839d00e2 0x6c02c810704aa 0x11c202cc11100e6)) (q (w 0x1640994015802a 0x14342b340598222 0x9941b78465022e 0x23c44bf89250136) (w 0x1994333804d0c56 0x22a02dc3db0cde 0x1ce02c803714fa 0x1ee25c801b00f5))) (q (q (w 0x40c045c1271919 0x1ce02c807300f6 0x4ac03a80230811 0x1cc01b800b096e) (w 0x24045407380b2 0x24081805900e6 0x52023c0470013 0xe7408384b90272)) (q (w 0x25c0058354802b 0x154267400b802a 0x164023800b1b6a 0x23cc39f40098012) (w 0x561fa837c8017 0xc6c09b86590201 0xfdc2f5404788de 0x350202cc7dd0f9e)))))) (q (q (q (q (q (w 0x1ce02c8a0b053e 0x1b1203acd41061d 0x14a4111859f03d2 0x1d414d803302da) (w 0x1bb402180410b5a 0x1f6c42d88531aea 0x1cc420876f1062 0x1d542e187568067)) (q (w 0xcc3a4873f1b86 0x6ec00e8c8502fa 0x5ec068825900c6 0xb84033801b0346) (w 0x1e7424888de8067 0x1ea43d587191242 0x240988e1e8083 0x34401980408087))) (q (q (w 0xb8403381a302f6 0x12ec02380430322 0x10da019c0090036 0x25a443440438036) (w 0x25d402c820b053e 0x37c2994047813a 0x11c411873307b6 0x1043f2827b065e)) (q (w 0x68c0bd80d112ea 0x10c0c882e100ce 0x2402f80330036 0x1664df82a88067) (w 0x68c0bd800d0065 0x1ca019c0670012 0x12ec61886bf02fa 0x3c17089570082)))) (q (q (q (w 0x6c25d816b02f6 0xdf41f8819100ce 0x1ce00d80330012 0x25ba03ac1a302f5) (w 0x1afc5418bc5130a 0x3c03dc01d12ea 0x5ac0bd805f00e6 0x2400d84bb0066)) (q (w 0x219c4b7403380ce 0x18944928a791896 0x1afc5418bc51416 0x5ac006817a80e7) (w 0xcc03380090976 0x68c09d400d8036 0x24033800d1216 0x6440238040801b))) (q (q (w 0x1c4c24389868067 0x370c3a38757134a 0x11fc02d40478e7e 0x644490879d070a) (w 0x34058405b8eb6 0x11bc2728570801b 0x198c069408b87e6 0x1064216409787ea)) (q (w 0x1df44b280850286 0x56c2b8884b07aa 0x4d413c827712ea 0x464033817b0572) (w 0x13340d1819105c2 0x22c033801b00c6 0x21444a409b812e 0x740ad884b019e))))) (q (q (q (q (w 0x4d413c827718fa 0x68c0bd827b0572 0x26c3d488231062 0x19c00d8063099a) (w 0x25c04581910232 0x18c73787e480c7 0xb840458191012e 0x2400681230046)) (q (w 0x3400d801500c7 0x9e41f98570802b 0x17c033800900ea 0x230c53c408b801a) (w 0x25d45e28a830d7e 0x25c0078074812f 0xb8400a808b0322 0x19c00d800900be))) (q (q (w 0x68c078400f80c6 0x41200ac00900d2 0x231c03681f30a76 0x3c096890b00a2) (w 0x2c4006801b002a 0x26fa007c02b001b 0x17741c889451c62 0x5654d809d0bb6)) (q (w 0x1eac3cd805b0f25 0x6444ba80150f4a 0x5400587e4802b 0x10c0c8805712ea) (w 0x6c00680db0012 0xbdc06a400b801e 0x15c5e2801d16c6 0x3c00d800d00e6)))) (q (q (q (w 0x15c485400b8016 0x282a005c00d0016 0x199400f83df0002 0x654d85d90c46) (w 0x24843ce82f71bd9 0x563d5879b0f26 0x216c41182f70d19 0x2a6c00085db0fb6)) (q (w 0x370c4c487568003 0x15d400a80010e7e 0x2bc00e89750322 0x36c077802b0eea) (w 0x2c006803b00fe 0xa7c26b40018012 0x2f144b78a790ee6 0x3ba00aca830d7e))) (q (q (w 0x7e005800d00fe 0x11840b88e250f95 0x105472584e711a6 0x2bc5108439087a) (w 0x1c41d6807900d6 0x2c006807f003e 0x5400e40438012 0x40218191003e)) (q (w 0x3bc48540018036 0x3403f800b0002 0x1c403c843c8003 0x563ba80088017) (w 0x7e1708033008d 0xac00a805701f2 0x56000800d023a 0x2a40058bb31c51)))))))) (q (q (q (q (q (q (q (w 0x1644ba8e308017 0x197c17080c48067 0x3fc10d8033012a 0x36c02b800b0322) (w 0x40068015001e 0x560008cc88017 0xc7c02b801f0129 0x3408e802b002a)) (q (w 0x2c25d80090002 0x3c02b807a803f 0x46c006800b003e 0x1e42b8400b8002) (w 0x8ac0bd824f010e 0x2c00481a7002a 0x79a000c00d0002 0x2e09280c1016a))) (q (q (w 0x5ec0898b6b016d 0x19c25d8a7509d6 0x2400081250036 0x36004800102b2) (w 0x400681bf0015 0x47c09440018012 0x2e0048001024e 0x26004806700e9)) (q (w 0x400480550119 0x27342b840098016 0x5c4078824f04f2 0x154000800b0012) (w 0x2660780018002 0x16342c783510095 0xa7c31186ad1416 0x3610982468017)))) (q (q (q (w 0x2007c5410f45 0xf3417e4015999a 0x1504000401b876e 0x642021c891003f) (w 0x1c2411b808f001a 0x23341428ce70dce 0x1d3c1068045084a 0x188c48080011a36)) (q (w 0x346c548829f0626 0x1f5442684b90002 0x42a08001040e 0x3600a8001001e) (w 0x3200ac5411121 0x1bc1c2400d8086 0x19942ed892508fe 0x43407240438bb2))) (q (q (w 0x15c39683ab0e56 0x1b9c1e68b53103a 0x1da42808259008a 0x1fec3ea884f106a) (w 0x3406d800100a6 0x2e2bb800a808f 0x20741b58a4b1055 0x2c5a983b111e2)) (q (w 0x114373884d079a 0x1fec0238ce10332 0x1da441a884f0faa 0x402984b9021e) (w 0x42a0800d01b6 0x400780011b1e 0x368a005c001199a 0x8341038285120e))))) (q (q (q (q (w 0xc74000400d936a 0x10e42578d02808f 0x1cac047843f0cea 0x25fc43a82850b1e) (w 0xc4c31186271202 0x140426687c9154e 0x12e02988010ec2 0x1463e48aa71a85)) (q (w 0x144422682a3134d 0x12c028819080b3 0x14c2de820d040e 0x46c680010016) (w 0x3b2025c00119f2 0x4456800d801a 0x106a028c00b0096 0x1c4564815b1036))) (q (q (w 0x20141e683c50c3a 0xde405181a116a6 0x2c1f3805080b7 0x16c00640518096) (w 0x36025800b0002 0x1f74419880b10b5 0x1f3c03287da80b7 0x208a02fc75f0f9a)) (q (w 0x22ca031c8171016 0xec41d9836b065e 0x6e022804d0036 0x6c206829f1a85) (w 0x16c02f806307b6 0x274006809d073a 0x83410380510322 0x3602585010002)))) (q (q (q (w 0x351200dc1a50b15 0x81c4b887d7135a 0x1360c8853d041a 0x3400084bb036e) (w 0x2b92006c00b0096 0x69443b85e50d06 0x16642c5826105f6 0x249443a88df1856)) (q (w 0x1c4c33386690922 0x1d540d084470186 0x28c3a28749134a 0x12c266837916ca) (w 0x2c3ab874b0e6e 0x1d5202dc501001a 0x12c1ce874900ca 0x1d1428087570e6e))) (q (q (w 0x3402d874700a2 0x36000800d007a 0x6c1574047808e 0xbec17c887514da) (w 0x24c334849105ee 0x1c06187190082 0x1ea455489210342 0x1e7c3ad83790146)) (q (w 0x98c23781910f56 0x1943d440078f3a 0x1d6c3ce80070f36 0x11bc0c8839d0f56) (w 0x11c55c850104c6 0x4005800d0e76 0x2e0298000800f 0x5ea006c05701d5)))))) (q (q (q (q (q (w 0x18405a818d0032 0x171200dc28f0526 0x6c11b89af07aa 0x163c0568d6a8037) (w 0x189c4bf88750036 0x20043e483130c46 0x6c14a80e28037 0x6e401880113ca)) (q (w 0xc44020c2e101d5 0x6c3f8844710c6 0x23b2023c8010f92 0x36c02387f30082) (w 0x20044f28803040e 0x11a020c0010f92 0x48402187f30056 0x1fdc00082070082))) (q (q (w 0x2c401880113ca 0x2020c0070a02 0xac00d4043840e 0x32c03b80ea8037) (w 0x225c00e8295005e 0x6c3f884471532 0x200c40089e50f92 0x74170800c8037)) (q (w 0x6c3f98ad111da 0x1f24020808f0086 0x2c401880113ca 0x1fd40008cf9000e) (w 0x360008d1b0016 0x360068d8d0001 0x6e000812f01e5 0xafa017c0e10001)))) (q (q (q (w 0x23140718775016a 0x11bc63483d3025e 0xbc0068007067a 0xcf40bc402f800e) (w 0x340178ccd0083 0x424147402f8002 0x6401588730166 0x72021c12f022a)) (q (w 0x3ec17080db01b2 0x5ec00c809500c2 0x20c5148295056e 0x2143ed876f025e) (w 0x20c420688230616 0x15041ce876f10b6 0x10c0c880010a7a 0x66003800d005e))) (q (q (w 0xc9a023c05f0fb9 0xcbc04781af0112 0x2314059828d0a2a 0x5ec0c684fd14ea) (w 0x3ac068806100ee 0xf6c185897500ae 0x1dc441281b31066 0x20a025c12f0322)) (q (w 0x37b43c280d7052a 0x15c00e40518aee 0x14417082f701d6 0x2464382401d888e) (w 0xa3404780a5052a 0x1dc0bd818d0166 0x1c9c02b80d101d6 0x7440b83db11f6))))) (q (q (q (q (w 0x11c097804b0aee 0xe7402180190322 0xbc000853d0a82 0x1504012800d000e) (w 0x6a00cc0070002 0x1944b8401b8056 0x203c42a801b103e 0xbc00c88530ed6)) (q (w 0x341ce80010a7a 0x376c6154019800e 0x31a421f8e6f07a6 0x1d5419e846f16ca) (w 0x10c3a3401b8e92 0x1d2400d874500ca 0xe743aa8757134a 0x1c00c873f0e6e))) (q (q (w 0x46c7800d0a02 0x400c803d0032 0x1c01a8000800f 0x6668d8000801b) (w 0x131c19683eb1649 0xc4003401b9216 0x12ec347801a803b 0x231c0bb801d06e6)) (q (w 0x6e003890b001a 0x1584257872b0ce9 0x10c4327869f02ca 0x20ec2bb8197065e) (w 0x41d2809d0a7a 0x34463836d099a 0x5c00d82bb07b6 0x28a40bd400d800e)))) (q (q (q (w 0x124735890b01ba 0x4006801b8172 0x540038e6b118e 0xb2006c0070002) (w 0x40068d8d003a 0x4200ec0071216 0x743a389a51cde 0x1d5422383cd1b86)) (q (w 0x5c46380011b1a 0x6c0068749000e 0x1c73588c70002 0x1e00680011b1e) (w 0x2704003400d937a 0x27c12f80048023 0x15400388cb0f2e 0x81402c4005800e))) (q (q (w 0x27c2de86ff112e 0x1fc422387971ab2 0x346c0038801000a 0x1fd400880010a86) (w 0x5e000854312c2 0x1fcc39084810615 0x111c00b8037007e 0x1fd440080050fe2)) (q (w 0x15040038d1b0ec2 0x1600085430a7a 0xcc2328c55094d 0x188c31488f111ca) (w 0xf6c17b82211a62 0x55c42087330dda 0x11044df81b3158a 0x11c2228085088e))))))) (q (q (q (q (q (q (w 0x209200bcc3f0322 0x42c43082e101ae 0x129433283cd14be 0x1dc418588248037) (w 0x18ac00d8d3105ee 0x5c25280990cde 0x5e0c88047187e 0x15dc48b80e70f55)) (q (w 0x88415e88970c46 0x1b3200dc40d1a66 0x81436a86ed0a22 0x18ac3078da3057a) (w 0x2a3c00d84a50cde 0x5c5908ac718da 0x14f42a180470a82 0x261439340178322))) (q (q (w 0xd643828ac712ea 0x205c418883307b6 0x1c02380170f3a 0x1400085430a7a) (w 0x3400288050322 0x8413a8a6c800b 0x1e944d68853088e 0x340c8800512e2)) (q (w 0x1600880010a7a 0x12ac0028055000d 0x150c0834005800e 0x360008005000f) (w 0x1642008c12d004d 0x183c35682850072 0xcbc73b8655122e 0x5e22484b51732)))) (q (q (q (w 0x6e00284b50231 0x200ec0011a36 0x7600e802199f2 0x961d880c90765) (w 0x2422013ce890001 0x9a015c207041a 0xb600e800502ba 0x14f43eb80170f9d)) (q (w 0x2a3c000802d0322 0x41c3c980910fb6 0x1bec002801d073a 0x5e00084d90e7e) (w 0x8c0a387290101 0x141ce81070002 0x57402040239522 0x1e92016c001000a))) (q (q (w 0xbe29e870b0056 0x259401784b50045 0xe740838001005a 0x7640028017003a) (w 0xaa016c0050002 0x15043d187090122 0x41c01680170002 0x5e002801d073a)) (q (w 0xae00281d90001 0x33200bce6b002e 0x1ba411088970aea 0x135c397803f1642) (w 0x214c42a808512e2 0x2a3c00d853d0fae 0xe740838001099a 0xb600b8005003a))))) (q (q (q (q (w 0x2017c00109b2 0x49c00b4031908e 0x18ac56e8da28067 0x29b433783490afe) (w 0x11fc1b28385017e 0x43b4884f103a 0x1504415844d000a 0xcc0a581910002)) (q (w 0x2a3c0178031002e 0x741ce8107005a 0xb40008d9b000a 0xe740838017017a) (w 0xb46668005003a 0x4600b80110002 0x9ba005c00b1001 0x19542174017800a))) (q (q (w 0x111c5cd805d065e 0x12d4005809d053e 0x40048bff000a 0x5c0c8800518ea) (w 0x2600c8001063a 0x2d84290803b0ae1 0x18742a484cb07d2 0x241bc83b10792)) (q (w 0x140008007000a 0x2e00f87d48013 0xa200bc0050769 0x2004223807d041a) (w 0x64402987f5154e 0x12d40048001002e 0x8c000831d000a 0x6400bc005096a)))) (q (q (q (w 0xf3429a8024803b 0x150400880450dce 0x7600e80170002 0x19bc027820d0005) (w 0x20744278447070a 0x27400f884d1056 0x64400780050002 0x240008017003a)) (q (w 0x1400080070056 0x400d80148007 0x467c80038006 0x29c1f98a488013) (w 0x13400280110012 0x455c80030002 0xc0008ccd0006 0x2712001c00d0056))) (q (q (w 0x4c0db400991ce 0x3e00d8026801b 0x2ac4b5800d0041 0x3600880050002) (w 0x3d2008ca5f0021 0x4e0028001006e 0x3574374800907bd 0x4c29e897110a6)) (q (w 0x3c00681910022 0xc00080bd0036 0xa004c0030956 0x2400c400d8022) (w 0x2e004800a801f 0x20742238d951389 0x2134415884f0dce 0x6440a585410f46)))))) (q (w 0xc000800b024e 0x3334007800d0012 0x512004c0090002 0xc00680091406) (w 0x28001000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h67 h69 h73 h95 h120 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u71 := (R u7 Z300 7)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z4112 u124 124),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u55 Z1133 55),(R u34 Z2128 34),Z3559⟩,⟨(R (R Z483 u2 2) u9 9),(R (R Z1363 u31 31) u59 59),Z2333,Z3799⟩,⟨(R u73 Z663 73),Z1534,Z2700,Z3929⟩,⟨Z926,Z1905,Z2989,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4130,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1190,Z2170,Z3613⟩,⟨(R Z536 u9 9),Z1403,Z2446,Z3837⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R u18 Z981 18),(R u55 Z1964 55),Z3317,Z4043⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4149 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1259 u9 9),Z2224,Z3670⟩,⟨Z590,Z1447,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z789,(R (R Z1795 u67 67) u97 97),(R u63 (R u55 Z2824 55) 63),Z3967⟩,⟨Z1038,Z2029,Z3417,Z4062⟩⟩,⟨⟨(R Z402 u71 71),(R u18 Z1299 18),(R (R Z2275 u112 112) u124 124),Z3745⟩,⟨Z628,Z1500,Z2623,Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61),Z3993⟩,⟨(R u18 Z1088 18),(R Z2089 u9 9),Z3467,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u55 Z1142 55),(R u34 Z2135 34),Z3574⟩,⟨(R u73 Z489 73),Z1369,Z2341,Z3813⟩,⟨Z690,Z1617,Z2706,Z3934⟩,⟨Z948,(R u34 Z1916 34),Z3087,Z4029⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4134 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1211,(R (R Z2191 u47 47) u59 59),Z3618⟩,⟨Z544,Z1411,(R (R Z2460 u47 47) u64 64),Z3849⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1739 98),Z2762,Z3953⟩,⟨(R u82 Z998 82),(R u55 (R u7 Z1977 7) 55),Z3323,(R Z4048 u124 124)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4153,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1265,Z2230,Z3704⟩,⟨Z607,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨Z793,(R u34 Z1802 34),(R u128 (R u120 Z2899 120) 128),(R Z3972 u112 112)⟩,⟨Z1053,(R u120 Z2043 120),Z3434,(R Z4067 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3760⟩,⟨Z638,Z1504,(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R u18 Z890 18),Z1850,Z2947,Z4005⟩,⟨Z1100,Z2096,Z3493,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4121,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1176 u71 71) u95 95),(R u98 Z2151 98),Z3582⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),Z2345,Z3820⟩,⟨Z713,(R (R Z1630 u31 31) u64 64),(R Z2725 u61 61),(R Z3939 u126 126)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4139 u112 112) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u120 Z1218 120),(R (R Z2196 u47 47) u59 59),Z3633⟩,⟨(R u73 Z551 73),Z1418,Z2512,Z3860⟩,⟨Z780,Z1751,(R u120 Z2783 120),Z3958⟩,⟨(R u82 Z1008 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3328,Z4053⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4159,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u73 Z1273 73),Z2239,Z3719⟩,⟨Z613,Z1478,Z2598,Z3897⟩,⟨Z797,(R u34 Z1813 34),(R u128 (R u120 Z2903 120) 128),Z3976⟩,⟨(R Z1071 u81 81),(R u120 Z2056 120),Z3451,(R Z4071 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3765⟩,⟨Z647,Z1510,(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨(R u82 Z907 82),Z1875,(R (R Z2961 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u82 Z1109 82),(R u73 Z2103 73),Z3505,Z4103⟩⟩⟩,⟨⟨⟨⟨Z185,Z4125,Z185,Z185⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2160 98),Z3593⟩,⟨Z529,Z1398,(R (R Z2376 u112 112) u126 126),Z3825⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),Z2745,Z3944⟩,⟨Z970,(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64),Z4039⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,Z1236,(R (R Z2219 u111 111) u123 123),Z3641⟩,⟨Z571,(R (R Z1442 u96 96) u124 124),(R (R Z2538 u81 81) u97 97),Z3866⟩,⟨Z784,Z1778,(R u63 (R u55 Z2817 55) 63),Z3963⟩,⟨Z1021,Z2013,Z3341,Z4057⟩⟩,⟨⟨⟨(R u7 Z363 7),(R Z4166 u126 126),(R u7 Z363 7),(R u7 Z363 7)⟩,Z1288,Z2253,Z3735⟩,⟨Z617,(R (R Z1495 u95 95) u125 125),(R u55 Z2606 55),(R Z3903 u96 96)⟩,⟨Z814,(R u98 Z1828 98),Z2912,Z3981⟩,⟨(R u18 Z1077 18),Z2070,Z3460,(R Z4076 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u82 Z1332 82),Z2329,Z3784⟩,⟨Z654,Z1519,(R Z2670 u56 56),Z3924⟩,⟨(R u82 Z914 82),Z1892,Z2968,Z4020⟩,⟨(R u82 Z1120 82),Z2117,Z3531,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4113 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1135 7),(R u34 Z2131 34),Z3560⟩,⟨(R (R Z484 u2 2) u9 9),(R (R Z1364 u31 31) u59 59),Z2335,Z3800⟩,⟨(R Z668 u69 69),(R (R Z1548 u96 96) u126 126),(R u55 Z2701 55),Z3930⟩,⟨Z934,(R u34 Z1906 34),Z2990,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4131 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1196,Z2174,Z3614⟩,⟨(R u73 Z539 73),Z1404,(R (R Z2456 u47 47) u64 64),Z3840⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨(R u18 Z983 18),(R u55 (R u7 Z1968 7) 55),Z3318,Z4044⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4150 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1260 u9 9),Z2226,Z3691⟩,⟨Z591,Z1453,(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨Z790,(R (R Z1796 u67 67) u97 97),(R u63 (R u55 Z2826 55) 63),Z3969⟩,⟨Z1043,(R Z2034 u56 56),Z3420,(R Z4063 u124 124)⟩⟩,⟨⟨(R Z403 u71 71),(R u18 Z1302 18),Z2276,Z3756⟩,⟨Z632,Z1501,Z2624,(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨(R u18 Z1089 18),Z2091,Z3488,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u55 (R u7 Z1145 7) 55),(R u34 Z2137 34),Z3575⟩,⟨Z497,(R Z1388 u95 95),Z2342,Z3816⟩,⟨Z694,Z1618,Z2710,Z3935⟩,⟨Z950,(R u34 Z1917 34),(R (R Z3092 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4135 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u120 Z1212 120),(R Z2192 u47 47),Z3619⟩,⟨Z545,Z1412,(R Z2461 u64 64),Z3854⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1740 98),Z2773,Z3954⟩,⟨(R u82 Z999 82),Z1985,Z3324,(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4155,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u73 Z1267 73),Z2231,Z3706⟩,⟨Z610,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z794,(R u34 Z1810 34),(R u128 (R u120 Z2900 120) 128),Z3973⟩,⟨Z1058,Z2044,Z3437,(R Z4068 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3762⟩,⟨(R Z639 u9 9),Z1507,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨(R u18 Z891 18),Z1852,Z2958,Z4007⟩,⟨(R u82 Z1103 82),(R u73 Z2097 73),Z3495,Z4097⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4122 u124 124),Z158,Z158⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3585⟩,⟨Z519,(R (R Z1393 u95 95) u123 123),Z2351,Z3821⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2732,Z3940⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1936 98),Z3194,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z249,(R (R Z4140 u112 112) u126 126),Z249,Z249⟩,(R u120 Z1224 120),Z2198,Z3635⟩,⟨(R u73 Z554 73),Z1420,Z2513,Z3861⟩,⟨Z781,Z1763,Z2789,(R Z3959 u124 124)⟩,⟨(R u82 Z1010 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3333,Z4054⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4160 u124 124),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1274,Z2240,Z3722⟩,⟨Z614,Z1481,(R u55 Z2600 55),Z3900⟩,⟨Z804,(R u34 Z1815 34),(R u120 Z2904 120),Z3978⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2059 u112 112),Z3452,(R Z4072 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3769⟩,⟨Z648,Z1513,Z2647,Z3919⟩,⟨(R u82 Z909 82),Z1880,(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨(R u82 Z1113 82),(R u73 Z2106 73),Z3521,Z4104⟩⟩⟩,⟨⟨⟨⟨Z187,Z4126,Z187,Z187⟩,Z1182,(R u98 Z2161 98),Z3595⟩,⟨Z530,Z1399,(R (R Z2378 u112 112) u126 126),Z3830⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z3199 u61 61) u64 64),Z4040⟩⟩,⟨⟨⟨Z288,Z4144,Z288,Z288⟩,Z1242,(R (R Z2221 u111 111) u123 123),Z3642⟩,⟨Z575,(R (R Z1443 u96 96) u124 124),(R (R Z2539 u81 81) u97 97),Z3868⟩,⟨Z785,Z1780,(R u63 (R u55 Z2820 55) 63),Z3964⟩,⟨Z1023,Z2016,Z3352,Z4058⟩⟩,⟨⟨⟨Z372,(R (R Z4167 u124 124) u126 126),Z372,Z372⟩,(R u18 Z1290 18),Z2258,Z3737⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R u55 Z2607 55),Z3904⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1829 98),Z2921,Z3983⟩,⟨(R u18 Z1081 18),Z2076,Z3462,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1337,Z2330,Z3793⟩,⟨(R u73 Z656 73),Z1520,(R u120 Z2679 120),(R Z3925 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1900 u69 69) u97 97),Z2969,Z4022⟩,⟨Z1126,(R u34 Z2119 34),Z3546,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u55 Z1136 55),(R u34 Z2132 34),Z3561⟩,⟨(R u73 Z486 73),(R (R Z1366 u31 31) u59 59),Z2337,Z3801⟩,⟨Z671,(R (R Z1550 u96 96) u126 126),(R u55 Z2703 55),(R Z3931 u112 112)⟩,⟨Z937,(R u34 Z1910 34),Z3001,Z4027⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4132 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1199,Z2179,Z3615⟩,⟨(R u73 Z541 73),Z1406,(R (R Z2458 u47 47) u64 64),Z3841⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),Z2753,Z3951⟩,⟨(R u18 Z985 18),(R u55 Z1970 55),Z3319,Z4045⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4151 u126 126),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1262,Z2228,Z3697⟩,⟨Z596,Z1455,(R u98 (R u82 Z2577 82) 98),Z3877⟩,⟨Z791,Z1799,(R (R u55 Z2829 55) u56 56),Z3970⟩,⟨Z1046,(R u120 Z2040 120),Z3424,(R Z4064 u126 126)⟩⟩,⟨⟨(R Z404 u71 71),(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3758⟩,⟨Z633,Z1502,Z2630,Z3911⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R u18 Z1094 18),Z2093,Z3489,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u55 (R u7 Z1148 7) 55),(R u98 Z2145 98),Z3578⟩,⟨Z498,(R (R Z1389 u95 95) u123 123),Z2343,Z3817⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),(R u55 Z2712 55),Z3937⟩,⟨Z952,(R u34 Z1918 34),(R (R Z3093 u59 59) u64 64),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4136 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,(R (R Z2193 u47 47) u59 59),Z3620⟩,⟨Z548,Z1413,Z2488,Z3858⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2776 u56 56),Z3955⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3325,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4156 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1268,Z2233,Z3716⟩,⟨Z611,(R (R Z1471 u31 31) u61 61),Z2594,Z3895⟩,⟨Z795,(R u34 Z1811 34),(R u120 Z2901 120),Z3974⟩,⟨Z1064,(R u120 Z2047 120),Z3439,(R Z4069 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u82 Z1322 82),Z2307,Z3763⟩,⟨(R Z643 u9 9),Z1508,(R Z2643 u119 119),(R Z3916 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R u82 Z1107 82),(R u73 Z2100 73),Z3496,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z4123 u126 126),(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3589⟩,⟨Z520,Z1394,Z2362,Z3823⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),Z2733,Z3941⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1937 98),Z3196,Z4036⟩⟩,⟨⟨⟨Z261,Z4141,Z261,Z261⟩,(R u120 Z1227 120),Z2211,Z3637⟩,⟨Z557,Z1423,Z2525,Z3863⟩,⟨Z782,Z1769,(R u120 Z2795 120),(R Z3960 u126 126)⟩,⟨(R u82 Z1011 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3337,Z4055⟩⟩,⟨⟨⟨(R u7 Z323 7),(R Z4161 u126 126),(R u7 Z323 7),(R u7 Z323 7)⟩,(R u73 Z1277 73),Z2242,Z3724⟩,⟨Z615,Z1490,(R u55 Z2601 55),Z3901⟩,⟨Z805,(R u98 Z1826 98),(R u128 (R u120 Z2905 120) 128),(R Z3979 u124 124)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2064,Z3456,(R Z4073 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3773⟩,⟨(R u73 Z650 73),Z1515,Z2655,Z3922⟩,⟨(R u82 Z910 82),Z1881,Z2965,Z4018⟩,⟨(R u82 Z1115 82),(R u73 Z2109 73),Z3524,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4127,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1184,(R u98 Z2163 98),Z3596⟩,⟨Z531,Z1400,(R (R Z2379 u112 112) u126 126),Z3833⟩,⟨Z724,(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),(R Z3946 u96 96)⟩,⟨(R u18 Z972 18),Z1958,(R (R Z3200 u61 61) u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4147,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3651⟩,⟨Z581,(R (R Z1445 u96 96) u124 124),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z786,Z1789,(R u63 (R u55 Z2821 55) 63),Z3965⟩,⟨Z1025,Z2020,Z3385,Z4059⟩⟩,⟨⟨Z397,(R u18 Z1293 18),(R (R Z2270 u112 112) u124 124),Z3739⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R u55 Z2613 55),Z3906⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1836 98),Z2922,Z3985⟩,⟨(R u18 Z1082 18),(R Z2086 u9 9),Z3463,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨(R u73 Z455 73),Z1341,Z2331,Z3794⟩,⟨(R u73 Z657 73),Z1526,(R u120 Z2680 120),Z3926⟩,⟨Z917,(R (R Z1901 u69 69) u97 97),Z2977,Z4023⟩,⟨Z1129,(R u34 Z2122 34),Z3553,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4115 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u55 (R u7 Z1139 7) 55),(R u34 Z2134 34),Z3572⟩,⟨(R u73 Z488 73),(R (R Z1367 u31 31) u59 59),Z2339,Z3810⟩,⟨Z674,(R (R Z1552 u96 96) u126 126),(R u55 Z2704 55),Z3933⟩,⟨Z940,(R u34 Z1911 34),(R (R Z3017 u124 124) u126 126),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4133 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1205 u56 56),Z2185,Z3616⟩,⟨(R u73 Z542 73),Z1407,(R (R Z2459 u47 47) u64 64),Z3848⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1737 98),Z2761,(R Z3952 u112 112)⟩,⟨(R u82 Z997 82),(R u55 (R u7 Z1974 7) 55),Z3321,Z4047⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4152 u126 126),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u73 Z1264 73),Z2229,Z3703⟩,⟨Z598,Z1464,(R u98 (R u82 Z2583 82) 98),Z3878⟩,⟨Z792,(R u34 Z1800 34),(R u128 (R u120 Z2896 120) 128),Z3971⟩,⟨Z1051,Z2041,Z3432,(R Z4065 u96 96)⟩⟩,⟨⟨Z405,(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3759⟩,⟨Z634,Z1503,Z2636,Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨(R u18 Z1095 18),(R u73 Z2094 73),Z3491,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1156,(R u98 Z2148 98),Z3579⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2344,Z3818⟩,⟨Z701,(R (R Z1629 u31 31) u64 64),(R u55 Z2713 55),(R Z3938 u124 124)⟩,⟨Z961,(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4138 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u120 Z1215 120),(R (R Z2195 u47 47) u59 59),Z3632⟩,⟨(R u73 Z550 73),Z1415,Z2511,Z3859⟩,⟨Z778,Z1746,(R u120 Z2782 120),Z3956⟩,⟨(R u82 Z1007 82),(R (R Z2006 u71 71) u111 111),Z3327,Z4051⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4157 u126 126),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u73 Z1271 73),Z2235,Z3718⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),(R u55 Z2595 55),Z3896⟩,⟨Z796,(R u34 Z1812 34),(R u128 (R u120 Z2902 120) 128),Z3975⟩,⟨(R (R Z1070 u69 69) u81 81),(R u120 Z2053 120),Z3445,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u82 Z1323 82),Z2320,Z3764⟩,⟨(R u73 Z645 73),Z1509,(R (R Z2645 u119 119) u123 123),(R Z3917 u126 126)⟩,⟨(R u82 Z906 82),Z1872,(R (R Z2960 u123 123) u125 125),(R Z4013 u124 124)⟩,⟨(R u82 Z1108 82),Z2102,Z3498,(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4124 u112 112),Z184,Z184⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2158 98),Z3591⟩,⟨Z522,Z1395,Z2364,Z3824⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2736,Z3943⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1942 98),Z3197,Z4038⟩⟩,⟨⟨⟨Z262,Z4142,Z262,Z262⟩,Z1235,(R (R Z2217 u111 111) u123 123),Z3639⟩,⟨Z565,Z1428,(R (R Z2537 u81 81) u97 97),Z3864⟩,⟨Z783,Z1777,(R Z2804 u126 126),Z3961⟩,⟨(R u82 Z1012 82),Z2011,Z3339,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z353,(R Z4165 u124 124),Z353,Z353⟩,(R u73 Z1280 73),Z2243,Z3733⟩,⟨Z616,(R Z1494 u95 95),Z2604,Z3902⟩,⟨Z808,(R u98 Z1827 98),(R u120 (R Z2908 u119 119) 120),(R Z3980 u126 126)⟩,⟨Z1076,Z2067,Z3458,(R Z4074 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3774⟩,⟨(R u73 Z651 73),Z1516,Z2656,Z3923⟩,⟨(R u82 Z912 82),Z1886,Z2966,(R Z4019 u96 96)⟩,⟨(R u82 Z1119 82),(R Z2111 u97 97),Z3525,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4128,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1187,Z2166,Z3603⟩,⟨Z532,Z1401,(R (R Z2381 u112 112) u126 126),Z3835⟩,⟨(R u7 Z735 7),(R u34 Z1723 34),(R Z2749 u119 119),Z3947⟩,⟨(R u18 Z974 18),(R u55 Z1961 55),(R (R Z3201 u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4148,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1256 u9 9),Z2223,Z3661⟩,⟨Z588,(R (R Z1446 u96 96) u124 124),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z787,(R (R Z1794 u67 67) u97 97),(R u63 (R u55 Z2823 55) 63),(R Z3966 u96 96)⟩,⟨Z1032,Z2026,Z3412,Z4060⟩⟩,⟨⟨(R Z401 u71 71),(R u18 Z1297 18),(R (R Z2274 u112 112) u124 124),Z3741⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),(R Z2618 u59 59),Z3907⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1837 98),Z2932,(R Z3987 u96 96)⟩,⟨(R u18 Z1083 18),(R Z2088 u9 9),Z3465,Z4079⟩⟩,⟨⟨Z459,Z1344,Z2332,Z3795⟩,⟨Z660,Z1532,(R Z2697 u124 124),Z3928⟩,⟨Z922,(R (R Z1903 u69 69) u97 97),Z2978,Z4024⟩,⟨Z1130,(R u34 Z2125 34),Z3555,Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
