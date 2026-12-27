import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2574500 : Store4 := (node (node (node (node (node (lf 155655) (lf 15772115115) (lf 14698586323) (lf 3326251)) (node (lf 114910844690577) (lf 16241868979) (lf 123709890978005) (lf 3457387)) (node (lf 102815008792731) (lf 68723570810909) (lf 59930565173291) (lf 119857371365406)) (node (lf 88521357598865) (lf 120410416455883) (lf 8121032793) (lf 138553095848026))) (node (node (lf 1171597) (lf 15906218125) (lf 16443482325) (lf 3522875)) (node (lf 29139004497941) (lf 12685058197) (lf 9298167940976811344028) (lf 3391869)) (node (lf 103914654638221) (lf 9298023808193998979228) (lf 68726792478765) (lf 12482723894)) (node (lf 417827) (lf 14832738507) (lf 139104127525053) (lf 131956831289446))) (node (node (lf 13758603405) (lf 35737416622097) (lf 66526963769369) (lf 3342663)) (node (lf 1253401) (lf 66524816023605) (lf 106994141352965631956762658) (lf 128652524994576)) (node (lf 88521357615255) (lf 811075) (lf 16175177905) (lf 113262180548666)) (node (lf 15436464295) (lf 113813011087502) (lf 3326211) (lf 15436464295))) (node (node (lf 113810124972175) (lf 132504104607919) (lf 1558295504352788506) (lf 3375457)) (node (lf 119309428007049) (lf 103916399648923) (lf 127008828350631) (lf 10201530392)) (node (lf 53328528793617) (lf 5973286983) (lf 68727597867061) (lf 131954281152576)) (node (lf 15637749897) (lf 123709085573265) (lf 3391773) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 4094042157) (lf 5973385299) (lf 3506479)) (node (lf 7674638256168252850316) (lf 4094107701) (lf 139103053766869) (lf 3375473)) (node (lf 120409073885339) (lf 106115557187741) (lf 1630362445917274154) (lf 128653464518686)) (node (lf 123705863954577) (lf 15772262603) (lf 66527500640313) (lf 131956428636256))) (node (node (lf 1269903) (lf 1360113478899417102) (lf 14564253847) (lf 3408193)) (node (lf 117108525703317) (lf 3825655847) (lf 1585320401323098192) (lf 3539325)) (node (lf 121506572181645) (lf 1441187618913452064) (lf 132507057873101) (lf 14630469686)) (node (lf 1417385) (lf 15906611405) (lf 2072769) (lf 15704457322))) (node (node (lf 1171471) (lf 62126769446957) (lf 14564368537) (lf 3457359)) (node (lf 84628054252200188107210772) (lf 66524279021593) (lf 133056612303075) (lf 85772107743256)) (node (lf 87971601793166) (lf 1745101) (lf 1990771) (lf 15369453626)) (node (lf 3288670217) (lf 62128917192783) (lf 3547567) (lf 3288670217))) (node (node (lf 13892968591) (lf 106114751733905) (lf 120960977617050) (lf 3490145)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 127008761233574) (lf 102265050841116)) (node (lf 53328528777241) (lf 99135754527527676485877768) (lf 1135041812513980628) (lf 119860592590926)) (node (lf 58827026571307) (lf 132506252353737) (lf 3408159) (lf 58827026571307)))) (node (node (node (lf 13745036271623) (lf 7315234829) (lf 7852433429) (lf 3309875)) (node (lf 5570207763) (lf 7852236853) (lf 139103053766813) (lf 3539313)) (node (lf 981886983952629915) (lf 139100906021037) (lf 129758144512202) (lf 442403)) (node (lf 123705863938201) (lf 15772377291) (lf 1711436585663037500) (lf 15436914790))) (node (node (lf 1663131) (lf 96768768688294) (lf 14497136790) (lf 3522881)) (node (lf 17044108140563) (lf 3691307031) (lf 12986944727638820388896) (lf 86871082516496)) (node (lf 8117414157133615939732) (lf 12953559225) (lf 9298240007368016167084) (lf 15435874358)) (node (lf 125356406571176) (lf 1504246261309063238) (lf 138554573062336) (lf 125356406571176))) (node (node (lf 43432789811215) (lf 91882494582086001678942224) (lf 123709622493337) (lf 3342675)) (node (lf 119307280507029) (lf 105565532881064) (lf 958565) (lf 102264782405656)) (node (lf 18144022470681) (lf 1630279) (lf 133605898215603) (lf 12483231802)) (node (lf 7046766601) (lf 62128917192777) (lf 3522833) (lf 7046766601))) (node (node (lf 79724190736521) (lf 8855301943827363070096) (lf 53332555817045) (lf 3195235)) (node (lf 32437673631771) (lf 35738222026781) (lf 66528037642281) (lf 10469965852)) (node (lf 35736342700049) (lf 13490512009) (lf 991335) (lf 126457662455886)) (node (lf 10994736874783114616866) (lf 8265082710607389065360) (lf 3178789) (lf 10994736874783114616866)))) (node (node (node (lf 110511187435657) (lf 12685025453) (lf 14295916693) (lf 3359035)) (node (lf 3422773267) (lf 12148170901) (lf 139103053717661) (lf 3449251)) (node (lf 85837127663781805736230924) (lf 139101174472861) (lf 1941613) (lf 105564793733166)) (node (lf 123705863905425) (lf 5436448781) (lf 16980484317) (lf 983141))) (node (node (lf 1207006484530167821) (lf 1450033) (lf 53332287332377) (lf 3227973)) (node (lf 30238650327047) (lf 35737953558553) (lf 15101272273) (lf 105562780467216)) (node (lf 1302559) (lf 12953460897) (lf 1657386792527921232) (lf 983094)) (node (lf 88859811120682653817520134) (lf 114363102478534) (lf 3219847) (lf 88859811120682653817520134))) (node (node (lf 10671497359) (lf 106114751783081) (lf 51133398212635) (lf 3473755)) (node (lf 119307817394325) (lf 1414163272303001626) (lf 2007269) (lf 123155503644696)) (node (lf 18144022437905) (lf 15503794375) (lf 133605831098546) (lf 123158187999296)) (node (lf 15637749927) (lf 114912858316945) (lf 3424537) (lf 15637749927))) (node (node (lf 97316510998665) (lf 92487031301390908245950482) (lf 68725718605853) (lf 3309929)) (node (lf 50031738740763) (lf 68723570860061) (lf 128108608430249) (lf 102265185058846)) (node (lf 88521357631641) (lf 15638012041) (lf 843831) (lf 123159932829786)) (node (lf 129205167038635) (lf 8855446076609772716176) (lf 3326245) (lf 129205167038635))))) (node (node (node (node (lf 1161964990027153414) (lf 1053944579064430763) (lf 16309199059) (lf 3359023)) (node (lf 6493974569610265067656) (lf 1482805) (lf 123709890977997) (lf 3506539)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 59930564976683) (lf 123155906297886)) (node (lf 106113677910169) (lf 129206509478091) (lf 8121032761) (lf 15369764960))) (node (node (lf 1269901) (lf 8707709976289488486540) (lf 14832803989) (lf 3277117)) (node (lf 46731190542357) (lf 16443220149) (lf 9298167940976811278492) (lf 3416479)) (node (lf 121506840682637) (lf 1581121) (lf 68727060930637) (lf 12885426230)) (node (lf 811043) (lf 15906480331) (lf 1139544861982818492) (lf 15436021862))) (node (node (lf 95118293082253) (lf 62126769446959) (lf 66526426767385) (lf 3424585)) (node (lf 48932092846101) (lf 35737953443865) (lf 133606435250403) (lf 131951059927056)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 16175145137) (lf 119859250413626)) (node (lf 3288670247) (lf 1712209) (lf 3350935) (lf 3288670247))) (node (node (lf 113811198713999) (lf 132503030849681) (lf 121510733439179) (lf 3408225)) (node (lf 6789122479188201341064) (lf 103366643826858) (lf 127558852821190) (lf 138548666662936)) (node (lf 53330676293663) (lf 7047028807) (lf 112434528969722038816768052) (lf 12885884992)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 3490077) (lf 8560118009301034123400)))) (node (node (node (lf 4764852231) (lf 3288702989) (lf 6241853525) (lf 3522863)) (node (lf 7674638256168252833928) (lf 3825639445) (lf 121510733455517) (lf 3457393)) (node (lf 12550660251) (lf 103916399665309) (lf 1630361895557480490) (lf 131951999451166)) (node (lf 123708011454623) (lf 129207314800843) (lf 13872496542763149099064) (lf 15033368672))) (node (node (lf 1400975) (lf 1360113478899384334) (lf 14161600663) (lf 3440961)) (node (lf 116560313385109) (lf 3825655831) (lf 1585320401323098144) (lf 3383707)) (node (lf 121508719730837) (lf 1441187618913386528) (lf 139104127639757) (lf 15033172022)) (node (lf 1482921) (lf 15906480269) (lf 1974497) (lf 16107110512))) (node (node (lf 17043571204103) (lf 35737416572945) (lf 15101272265) (lf 3490127)) (node (lf 84628054252200188107210760) (lf 94300641405253634983526424) (lf 827491) (lf 86871619387416)) (node (lf 87971601760398) (lf 1876173) (lf 7852679251) (lf 126456320278586)) (node (lf 7046832169) (lf 53331750412305) (lf 3383707) (lf 7046832169))) (node (node (lf 927837191354318991) (lf 132504104607913) (lf 120960977551514) (lf 3514795)) (node (lf 7969822190145161560200) (lf 1548349) (lf 1908841) (lf 105563585773596)) (node (lf 35736342732817) (lf 14027399367) (lf 1103514964915290292) (lf 123159127523406)) (node (lf 58827831877675) (lf 123709085524113) (lf 3473695) (lf 58827831877675)))) (node (node (node (lf 22541666230281) (lf 11879686315) (lf 14564368595) (lf 3391797)) (node (lf 1812127763) (lf 93091568025198314593337364) (lf 123709890928797) (lf 3309941)) (node (lf 1286173) (lf 139100906021021) (lf 129758144512170) (lf 12482723875)) (node (lf 106113677893777) (lf 1053962173398221003) (lf 1711436585662906428) (lf 15705350250))) (node (node (lf 1663147) (lf 96768768688270) (lf 14094483606) (lf 3547567)) (node (lf 17044108140551) (lf 1515577) (lf 15101305049) (lf 95667175669776)) (node (lf 8117414157133615939724) (lf 12953559217) (lf 8855504637150434525356) (lf 15704342582)) (node (lf 1368103) (lf 1504246261309063182) (lf 3162371) (lf 1368103))) (node (node (lf 43433863553039) (lf 106114751783085) (lf 123709622395033) (lf 3211609)) (node (lf 101715094462601) (lf 1531963) (lf 1876195) (lf 105563317338136)) (node (lf 18144022470673) (lf 56629748359175) (lf 134156727894226) (lf 138550948364346)) (node (lf 11879653543) (lf 62128917192721) (lf 3277077) (lf 11879653543))) (node (node (lf 97316511015049) (lf 1466419) (lf 53332555817037) (lf 3309923)) (node (lf 50029859676187) (lf 68723839311931) (lf 108807456308923179341512744) (lf 138548935098396)) (node (lf 53328528744465) (lf 14564335817) (lf 991287) (lf 131955220676686)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 3195173) (lf 102816082665643)))) (node (node (node (lf 110512261243017) (lf 11879686285) (lf 14832836821) (lf 3391803)) (node (lf 5570256915) (lf 16443154611) (lf 139103053652125) (lf 3187075)) (node (lf 121506840682651) (lf 139100905971869) (lf 68727060930667) (lf 123156980039726)) (node (lf 8265006124671490523280) (lf 7315628109) (lf 16980484285) (lf 1876088))) (node (node (lf 10537279629) (lf 35737416622125) (lf 66526426865689) (lf 3293509)) (node (lf 10256632912558071889926) (lf 66524816023607) (lf 15101206689) (lf 113259361976336)) (node (lf 1288047087694594070) (lf 869298094524989600) (lf 1657386792527921200) (lf 16912449590)) (node (lf 127005338443943) (lf 936862535504150670) (lf 3227907) (lf 127005338443943))) (node (node (lf 11745239183) (lf 97318524493969) (lf 1558296054712647754) (lf 3490139)) (node (lf 101715094446217) (lf 1414163272302936090) (lf 1892455) (lf 15369175064)) (node (lf 35736342749209) (lf 15503843527) (lf 2007157) (lf 15369502784)) (node (lf 12416589993) (lf 123709085573321) (lf 3522841) (lf 12416589993))) (node (node (lf 114908697043081) (lf 133603213615283) (lf 68725987057749) (lf 3342697)) (node (lf 50031738707987) (lf 68723839311925) (lf 1080992019110461640) (lf 105563719991326)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 8121131113) (lf 15369715802)) (node (lf 12550791339) (lf 1728595) (lf 3162407) (lf 12550791339))))) (node (node (node (node (lf 1006706695) (lf 3288703019) (lf 16309248211) (lf 3408175)) (node (lf 7674566190327676371080) (lf 3825639475) (lf 139103322218715) (lf 3539307)) (node (lf 12550643867) (lf 106115557187765) (lf 1630362445917470794) (lf 15369224222)) (node (lf 123705863954585) (lf 13893214411) (lf 8120901689) (lf 126458870415456))) (node (node (lf 1400973) (lf 1433647) (lf 14564352199) (lf 3350935)) (node (lf 10182981059645284720658) (lf 9002857885867424759956) (lf 9298154428528259072156) (lf 3473789)) (node (lf 121508719763613) (lf 35738222010417) (lf 68727060930605) (lf 548918)) (node (lf 434221) (lf 14832771277) (lf 2072817) (lf 138553901154406))) (node (node (lf 112710479126669) (lf 62125695688721) (lf 12691900403601361141784) (lf 3359055)) (node (lf 84626873552489231146975240) (lf 66524816023593) (lf 128658297356515) (lf 9664659472)) (node (lf 720663361889681550) (lf 1679561) (lf 132506789224625) (lf 123157785346106)) (node (lf 3825541159) (lf 53331750412365) (lf 3482023) (lf 3825541159))) (node (node (lf 11745353871) (lf 106114751766673) (lf 121510733373595) (lf 3440993)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 127558852821158) (lf 86871887822876)) (node (lf 18143888220177) (lf 5973352521) (lf 139104664576213) (lf 138551351017536)) (node (lf 1400875) (lf 123709085556881) (lf 3522845) (lf 1400875)))) (node (node (node (lf 2617434119) (lf 7315267629) (lf 7852466261) (lf 3211569)) (node (lf 1543675923) (lf 7852204085) (lf 139103053766861) (lf 3482023)) (node (lf 14698143899) (lf 139100906021045) (lf 130307900334251) (lf 10604183582)) (node (lf 88521223381137) (lf 14698537163) (lf 2072701) (lf 138553498501216))) (node (node (lf 1663119) (lf 1360112928808026126) (lf 14497235142) (lf 3473729)) (node (lf 116560313417877) (lf 3691405351) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 139104127639725) (lf 827446)) (node (lf 1876137) (lf 8707854109071898132620) (lf 1974465) (lf 16241328242))) (node (node (lf 43431850270727) (lf 62126769446953) (lf 15101272217) (lf 3539279)) (node (lf 84122774184073) (lf 106115288703129) (lf 860261) (lf 10200834072)) (node (lf 87421510402190) (lf 1876181) (lf 7852679219) (lf 128655343566906)) (node (lf 3825541129) (lf 62127843434513) (lf 3244301) (lf 3825541129))) (node (node (lf 82209907429036952849072136) (lf 132504104607889) (lf 120410617757850) (lf 3539297)) (node (lf 1269787) (lf 35738222026805) (lf 66528037642343) (lf 119857237147676)) (node (lf 53328528777233) (lf 14564270279) (lf 1135041811574325428) (lf 13825253454)) (node (lf 58827831894059) (lf 132505178546321) (lf 3490079) (lf 58827831894059)))) (node (node (node (lf 40133852274697) (lf 12684992683) (lf 14832804051) (lf 3473717)) (node (lf 3422740499) (lf 12416622771) (lf 123709890863261) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 129758144315562) (lf 983075)) (node (lf 123705863938193) (lf 6241755211) (lf 1711436585126035516) (lf 16108003440))) (node (node (lf 909820593553129612) (lf 96768768655502) (lf 1777753) (lf 3178821)) (node (lf 30238650343447) (lf 35737953558581) (lf 15101305041) (lf 9664118800)) (node (lf 8117414155484147122316) (lf 12953559201) (lf 9298226494919463764140) (lf 16107044918)) (node (lf 25841275035655) (lf 1504246261309030414) (lf 3187075) (lf 25841275035655))) (node (node (lf 43432789794823) (lf 97318524526737) (lf 1008925627771322520) (lf 3359067)) (node (lf 119307280507017) (lf 33539064422427) (lf 1908965) (lf 113259898847256)) (node (lf 35736342749213) (lf 12027736542807803314182) (lf 134156727894194) (lf 113262583201856)) (node (lf 12416524455) (lf 123709085573325) (lf 3211543) (lf 12416524455))) (node (node (lf 114908697059465) (lf 32439150206995) (lf 68725987057755) (lf 3342691)) (node (lf 50031738724379) (lf 68723570860085) (lf 108807751456828358694338600) (lf 10603487262)) (node (lf 53330676293657) (lf 15638077641) (lf 942183) (lf 13825409102)) (node (lf 11745468587) (lf 8855446076609906966672) (lf 3260709) (lf 11745468587)))) (node (node (node (lf 109962438246537) (lf 15906250925) (lf 16443449557) (lf 3473723)) (node (lf 5570453523) (lf 12685090997) (lf 9298167940976811344076) (lf 3219847)) (node (lf 103914386186389) (lf 139100905906333) (lf 62129722712109) (lf 131953073193006)) (node (lf 319523) (lf 7315496973) (lf 16980353213) (lf 16913309820))) (node (node (lf 13758505101) (lf 35737416622121) (lf 66526963769417) (lf 3342661)) (node (lf 10671562903) (lf 66524279136281) (lf 1013430876934635680) (lf 119856431841296)) (node (lf 1288047087694594062) (lf 581699) (lf 1657386792527724592) (lf 105565599039546)) (node (lf 11678318759) (lf 114363102478478) (lf 3260675) (lf 11678318759))) (node (node (lf 13892722831) (lf 132503030849705) (lf 1558296054712647706) (lf 3539291)) (node (lf 119307280490633) (lf 1414162721943142426) (lf 6912794663) (lf 126454038577176)) (node (lf 53328528793625) (lf 126457663258823) (lf 68727597867123) (lf 126456722931776)) (node (lf 11879653513) (lf 132505178595529) (lf 3244315) (lf 11879653513))) (node (node (lf 114910844559501) (lf 12483723443) (lf 68725987057741) (lf 3359083)) (node (lf 10404224882845128286226) (lf 68723839311917) (lf 1080992018976014504) (lf 10603749406)) (node (lf 106113677910173) (lf 1663051) (lf 8121131097) (lf 126458467762266)) (node (lf 129205167055019) (lf 63228026200147) (lf 3211559) (lf 129205167055019))))) (node (node (node (node (lf 1543577607) (lf 4094009387) (lf 133055538430163) (lf 3457327)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 123709890977949) (lf 3285391)) (node (lf 14698127515) (lf 106115557187757) (lf 1630362445917470762) (lf 126454441230366)) (node (lf 106113677910161) (lf 14698520779) (lf 66528306077785) (lf 128657893703776))) (node (node (lf 1663117) (lf 1360113478899417126) (lf 14564352151) (lf 3375425)) (node (lf 99516339658901) (lf 3825655859) (lf 1843297) (lf 3506557)) (node (lf 103914386137229) (lf 1441187618913452080) (lf 139104396091627) (lf 13825065014)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 2072801) (lf 131957099724906))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 15101272277) (lf 3408207)) (node (lf 84628054144109948558278664) (lf 66524816023577) (lf 133056343867619) (lf 138548129792016)) (node (lf 87971601793174) (lf 1745097) (lf 1085497268139327664) (lf 12483076154)) (node (lf 3825606697) (lf 53331750412361) (lf 3514795) (lf 3825606697))) (node (node (lf 13892837519) (lf 132504104607917) (lf 120960977617098) (lf 3473761)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 127558852591782) (lf 10469425180)) (node (lf 35736342732825) (lf 7047159881) (lf 139104664576181) (lf 983107)) (node (lf 32438747504683) (lf 132505178579089) (lf 3359007) (lf 32438747504683)))) (node (node (node (lf 4764917767) (lf 7315365933) (lf 5973385237) (lf 3162419)) (node (lf 1812111379) (lf 4094074901) (lf 121510733389981) (lf 3506545)) (node (lf 14698373275) (lf 103916399599773) (lf 130307900137643) (lf 138549069316126)) (node (lf 106113677893785) (lf 15772278987) (lf 1711436585663037532) (lf 15435874405))) (node (node (lf 1400987) (lf 97318524477583) (lf 14497235094) (lf 3506497)) (node (lf 1237015) (lf 3691405335) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 8117288054694580748428) (lf 11806208974138999439392) (lf 130307900154029) (lf 1876022)) (node (lf 1482925) (lf 1695823) (lf 1843393) (lf 16912449656))) (node (node (lf 25840603766799) (lf 62126769446929) (lf 14564270233) (lf 3162451)) (node (lf 101715094462613) (lf 106115288604825) (lf 893029) (lf 10200989720)) (node (lf 1318945) (lf 125358554317000) (lf 134706483585203) (lf 131953878499386)) (node (lf 7046897705) (lf 53331750395921) (lf 3457297) (lf 7046897705))) (node (node (lf 82209907429036952849055752) (lf 8855301943827497320616) (lf 1810525) (lf 3162467)) (node (lf 17044376608787) (lf 35738222026797) (lf 66528037642313) (lf 123155772080156)) (node (lf 53330676293661) (lf 15638012103) (lf 991347) (lf 15369617486)) (node (lf 10994520702001000833058) (lf 132506252353681) (lf 3522847) (lf 10994520702001000833058)))) (node (node (node (lf 92919001391241) (lf 15906218155) (lf 16443416787) (lf 3211577)) (node (lf 5570224147) (lf 12685058227) (lf 139103322218653) (lf 3424633)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 129207784521898) (lf 11677384750)) (node (lf 106113677861009) (lf 7315529805) (lf 16980549821) (lf 16242221170))) (node (node (lf 1207006484530069517) (lf 96218677297294) (lf 66526963769429) (lf 3195205)) (node (lf 30238650327059) (lf 35737953558569) (lf 15101304993) (lf 102264245534736)) (node (lf 8117414157133615890572) (lf 12953526449) (lf 9298240007367613317292) (lf 16241279030)) (node (lf 56628003266567) (lf 1504245711217672206) (lf 3195139) (lf 56628003266567))) (node (node (lf 43433863667727) (lf 132503030849709) (lf 1794139) (lf 3391835)) (node (lf 119309428007063) (lf 1414163272303001642) (lf 1941733) (lf 119856968712216)) (node (lf 53328528793629) (lf 13893181639) (lf 134156727763122) (lf 119859653066816)) (node (lf 11342766217) (lf 132505178595533) (lf 3277079) (lf 11342766217))) (node (node (lf 114910844559503) (lf 63225878470707) (lf 53332555816989) (lf 3211625)) (node (lf 50029859659795) (lf 68723570860077) (lf 132506789404841) (lf 10603642910)) (node (lf 53330676293649) (lf 15638143177) (lf 942135) (lf 138552290541646)) (node (lf 12550774955) (lf 8855446076609906933904) (lf 3309861) (lf 12550774955)))) (node (node (node (lf 109962438312073) (lf 15906349229) (lf 14564368533) (lf 3506491)) (node (lf 15944596496403) (lf 12416622741) (lf 8265136760400524181660) (lf 3375485)) (node (lf 121508719730843) (lf 9298023808194401697964) (lf 68726792478797) (lf 11677925422)) (node (lf 352291) (lf 14027432139) (lf 139104664395965) (lf 128658296356966))) (node (node (lf 11611119757) (lf 62125695688745) (lf 53332287234073) (lf 3211591)) (node (lf 10604445847) (lf 35737953542169) (lf 1859683) (lf 123154966773776)) (node (lf 1288047087694561294) (lf 680003) (lf 1657386792259289136) (lf 12482797626)) (node (lf 15436415143) (lf 114363102445710) (lf 3293443) (lf 15436415143))) (node (node (lf 96217938927759) (lf 106114751783057) (lf 1558296054712582170) (lf 3318163)) (node (lf 119309428007061) (lf 103916399648939) (lf 128108608643271) (lf 131951596797976)) (node (lf 35736342749201) (lf 1646665) (lf 68727597867093) (lf 128655746220096)) (node (lf 15637815465) (lf 114912858284177) (lf 3375389) (lf 15637815465))) (node (node (lf 114910844559497) (lf 16241819827) (lf 68725987057693) (lf 3391851)) (node (lf 10671595675) (lf 68723839311901) (lf 1925227) (lf 113260301500446)) (node (lf 123705863954589) (lf 58829979639883) (lf 8121131065) (lf 14630715482)) (node (lf 15772016811) (lf 12470512450370236071954) (lf 3309867) (lf 15772016811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a3d8c4050859 0x1c6238dc6bf048a 0x1ae238cc245049e 0x1ace38c86b30486) (w 0x1dd438cc3c90761 0xd3a3d9c7ab0f16 0x15e439c47b586e6 0x179e35585e68f6f)) (q (w 0x1eee09d87b98c4e 0x189a3dec4410db9 0x1ee419547bf8d56 0x1e2422086de8f83) (w 0x3e409d46df8f56 0x1e142b8878a8f87 0x18c62e486308f8b 0x1ef43c247c7865a))) (q (q (w 0x171c31747bd8f46 0x1a5a3e4c5ed065a 0x130c27146978d32 0x1f36227834e8f97) (w 0x19823e7c6ab0c05 0x1f4e09f87d18bce 0x1c323dbc5710f6d 0x15cc39847d58ae2)) (q (w 0x18623d1c7b70f46 0xf4c35846198d56 0x197c2fb47b78e16 0xd0c3ebc1a70c76) (w 0x1f6e1ad87a28fb3 0x13f23eec7bf0c05 0x101423347df83b2 0x1f8e1cf87b48fc3)))) (q (q (q (w 0x1aac34447e5877e 0x1fa601683be8fcf 0xf7e1ec83df069d 0x1a222f7c5c90bdd) (w 0x90c19647eb8f9e 0x181c34685ea8fdb 0xf4c0b984ae8fdf 0x1d762b8875c8fe3)) (q (w 0xf023f9c0f90279 0x7b411447e58fca 0x58c0af86be8feb 0x12bc2c4853e8fef) (w 0x189c3308689065a 0x1fe61f083be8b13 0x183a3fdc1890295 0x9e42f8860f8d36))) (q (q (w 0xbcc19347fd834e 0x8fc278853a8fff 0xdac1b984309003 0x20161eb834e9007) (w 0x201e119802d0a29 0x20260ae80b5027d 0x189a405c29504f9 0x181c115480d8c32)) (q (w 0x4fc2f5880f8b8a 0xcac3dc813e9023 0x205616681b09027 0x205e35086a30cc5) (w 0x11162dc86530889 0x52a2dcc0bd028d 0x19438b4653817a 0x206e33586689033))))) (q (q (q (q (w 0x207e256881d8c5e 0x192a324c68d0c91 0x2086304864b8cd6 0x208e38685730ded) (w 0x18a2412c7d10959 0xcaa413c6a10d46 0x20a633485c70c5e 0x1984415c6ab0ca9)) (q (w 0x20be2e3861e905b 0x17a4418c6a30c35 0x20be417865a9067 0x1a7a41ac1790b71) (w 0x1a1c2fa48379056 0x29605281a70ba6 0x20522e9c35b0771 0xe042354815859e))) (q (q (w 0x1f3622487cc9073 0x18b2303c5c50c0d 0x60c2dc480f901e 0x172c301822a9077) (w 0xf561ea834e8c07 0x1c9a41ec27305b1 0x182a41fc7750ae6 0x7d4119460b8b92)) (q (w 0x210e246834e9083 0x17b2350c6a30d41 0xaec3c545c78b8e 0xd0a2f6c72b0eb2) (w 0x1e740d848458c6a 0x69c2e185f88f3b 0xd0c14587d68b87 0x1f5e03482368bf3)))) (q (q (q (w 0xb8a423c0650291 0x532424c2e5005e 0xed2425c10b00ca 0x1452426c5cb0c8a) (w 0x2134330484f83fa 0x1c8c2b98762909b 0x214e2b9878a90a3 0x130c28948558e56)) (q (w 0x2166355864490af 0x1a8c32b485b8cc2 0x217e32485ea90bb 0x111431b4861876a) (w 0x4ac05644458686 0xee2056c2a10846 0x1bca431c3bf005a 0x4fa432c2f305e2))) (q (q (w 0x123c09748678f92 0x134c26c855290d3 0x21b60fd823290d7 0xe7c1fc486f80d2) (w 0x21c61df83c106e6 0x1de2439c5c50d15 0x21d6377878d08f2 0x21de10a821f0a29)) (q (w 0xe9e26b83a70a6d 0x21e61a3834907f1 0xcb2355c6ab0cf9 0x203c196487b8482) (w 0x940158082901f 0x19f63df867c90fb 0x21fe0d481af05a1 0x1a7a440c8270651)))))) (q (q (q (q (q (w 0x10041a748838d56 0x221e26b8534910b 0xca4444c80d05b1 0x223634d85b29117) (w 0x223e0d380030be2 0x1f74195489183d2 0x16cc00147dd8452 0x1a8c30245b38b6a)) (q (w 0x1b82302c61b0b6b 0xb6a30dc2b90576 0x7b438f480d901a 0xf741a748938ea2) (w 0x17262e48620912b 0x1a7a263c4d3098d 0xc428b46218c32 0xe2c1e04897805e))) (q (q (w 0xac01685169133 0x227615d832c9137 0x18b2322c7e70c89 0x210a2e2c68b0b8a) (w 0x1a3434044898912 0x8ca30ec61d0d17 0x8ca10ac2150432 0x9dc16c47e783a6)) (q (w 0x142430e82da9087 0x227e351867e8c3b 0x19fa3f5c7eb0451 0x1a6c32745b58b6a) (w 0x904361464f8c6a 0x19fe11282430e3a 0x1d8a38ec51b0b29 0xd5c21842bd857a)))) (q (q (q (w 0x101423648a18896 0x229628d853c9147 0xef2453c35b0781 0x120c1a748a98052) (w 0x22b620d834e9157 0x22be1d28803085e 0x8ca458c3570771 0xdb421748b3805e)) (q (w 0x22de1d08468916b 0xd3a45cc1af04e1 0xd3a45dc4470896 0x120445548bd882a) (w 0x22fe25b81489157 0x16521eac3db07a9 0x18d21edc5cb0d3e 0x172e1a18003111a))) (q (q (w 0x28c04f80150022 0x28e0b280c90196 0x167e2cf82a30ad9 0x18d601f83170259) (w 0xb9a446c0590291 0x6240a448c1860e 0x134c26248c380b2 0x20a641484aa898b)) (q (w 0x128625083490945 0xf02251c3d3095d 0x19ac34748c58062 0x231e202842e8d1f) (w 0xee2464c4210aa5 0x22d421948cb8716 0xe7410887d8916b 0x165416082c50822))))) (q (q (q (q (w 0xca408a81170b26 0x84631385df0d3e 0xe7609d87d10955 0x17a22efc8b708d9) (w 0x20cc09e48b78d46 0x20ce179815f05b2 0x4e00982c90195 0xb261ba836b09cd)) (q (w 0x2336234803108cd 0x15aa467c2ff0651 0x14d22a7c29b0a9e 0xf6c32a45358752) (w 0x216c25443db88b6 0x14122b5c3c90766 0xdc400f48d18a36 0x195e45b865691a7))) (q (q (w 0x22de07c845f0f86 0x11462298451069d 0x114e1bf80f308bd 0x116c340868d0cb1) (w 0xb8a340c37f0a16 0x12ba46ac29b0546 0x235e09e87d18fa2 0x10ca46cc0f10275)) (q (w 0x11d422f48db86b6 0x1f9e3f3823691bb 0x237e2d785a70641 0x52a454c0311151) (w 0x1a3c33448e18302 0x13c4126853a8cd3 0x1640c081428d1f 0x12bc42d83b08287)))) (q (q (q (w 0x23963e8813a91c7 0x12ba473c3c90a71 0x198c25548e9878e 0x18f631e834291d7) (w 0x12b2413c8270b29 0x18c446748ed8786 0x19a425448ef8cda 0x15cc38b48f18a72)) (q (w 0x23d60de84e491e7 0x10b238fc8f30e3d 0xa6c2b6435d86ba 0x12b2479c5530ab2) (w 0x18e41a148f7905a 0x23e633084a88c73 0x1f7e27187df09d1 0x117a47dc0f905b9))) (q (q (w 0x18ec1a148fd81f2 0xecc42d84ac8c77 0xd0a480c05111ff 0x2134257464f8c9e) (w 0x196e335865a909b 0x1952481c10f08d9 0x111c1ae46558f7e 0x23be47784aa8f7f)) (q (w 0x144c482c0330a21 0x24261ad842c920f 0x241642b84c31209 0xed2485c0510279) (w 0xae4196490d86a2 0x144430813c921f 0x24460eb801e90c3 0x15b22b4c4d90ad1))))))) (q (q (q (q (q (q (w 0x135c299456d89b2 0x13ee26a84fa8a67 0x14da27ec4d509f9 0x135c298453789ae) (w 0x153e26c854e8a63 0x7c22cfc4210b3d 0x133427941f1833e 0xd5619e835489e7)) (q (w 0x158a27ac4cd09e9 0x68413c456389a2 0xffe19f83fe84f3 0x6e20f7c19f03dd) (w 0x68c26041b9833a 0x1ff60d087fc8983 0xa448c19f1121 0x170400145bf8b7e))) (q (q (w 0x16de2db80028b83 0xa2ddc5bb0005 0x17c40d340038b7a 0x17c62f981a68b7b) (w 0x69a2f9c5f5034d 0x184c14941a78bee 0xa4e30a82928beb 0xda21a1c6370685)) (q (w 0x1a8c2f043698c86 0x17d635185f48bc3 0xda22ecc6990bb1 0x1a342e743698d32) (w 0x178e33585e28b9f 0x176a2e8c6330ba1 0x18cc2f245db8c66 0x17de34d866e8bcb)))) (q (q (q (w 0x19c22fdc69b0bf5 0x1a742db46138d3a 0x17c634e85f08b6f 0x16ea1a1c69d0685) (w 0x1a5431c45bb8d2a 0xe34380028c2b 0x16fa2f9c6870be5 0x197c31d45bf8cbe)) (q (w 0x180631286008c67 0x13022e0c6250b81 0x13221a0c4cb0682 0x105c2a744c189a6) (w 0x136626c859e8993 0xca22a7c85d0c8d 0xb54284459f85e2 0x18de20a88c88c4b))) (q (q (w 0x105e2aa84170ab1 0x170a31cc85f0279 0x20dc22f463b85fa 0xbe423c80f50b2a) (w 0x197e16383288c87 0x218a335c47908a5 0xa84055466f86b6 0xfec2ab46718266)) (q (w 0x18e631c83b28d0f 0xca2346c051079a 0xdfc1ed46958c62 0x19241db46998a36) (w 0x1aa4318832e8d37 0x14e432283b08d3b 0x85e10b85368d47 0x2bc21848c98a2e))))) (q (q (q (q (w 0x194e0c286529227 0x245629285230fb1 0x14fa48bc51b0a71 0x117248cc32d0b8a) (w 0x20a248dc0f308f2 0x193c1ff491d82de 0x247e00583548c9f 0xd3a490c0bd085d)) (q (w 0x116a491c4990936 0xb040d3492587f6 0x24a6318864c924f 0x10b2495c1750651) (w 0x116c496c35107f6 0x101c216492f8e32 0x24ce05e84309263 0x247e1d9891f0761))) (q (q (w 0x144249ac0bd0289 0xd6421849378986 0x24ee20185529273 0x159449d493d883a) (w 0x524016846a9277 0x2506083846a927f 0x23324a1c3150361 0xe542824945880a)) (q (w 0x170c33d43958736 0x251e1ac842c8737 0x25262c988170955 0x252e194881d0955) (w 0x253617986950cd9 0x13924a7c1071145 0x24724a8c4e906de 0xa8c2b6491d85e2)))) (q (q (q (w 0xb9c14b827e8547 0x209409d495385d2 0x159c13d8554904b 0x255608282e68acf) (w 0x3b441e49578402 0xd1c1ac893092b3 0x2576245834e92b7 0xea410b495f891e)) (q (w 0x14f210bc5110a2e 0x1652288c3b30c8a 0x11fc17c84ad102e 0x10c4024890c8c8b) (w 0x104c3f1490d829a 0x106c1d287b48fc7 0x258617983288f6b 0x138a4b1c2f30655))) (q (q (w 0xfec490496589d6 0x25a6100851492cf 0x24ba440c8810b25 0x1984497c8591056) (w 0x25b61d2834e92d7 0x20a48bc3c9122d 0xd6c271496f8086 0x1741c783c092e3)) (q (w 0x25d63f485d292e7 0x164a4bbc6690a79 0xfec21949798aba 0x25f61a3849e92f7) (w 0x936124824d0b85 0x158a4bfc2850ff9 0x22b22b1c6330d26 0x10342b146938742)))))) (q (q (q (q (q (w 0xe3c1de42918522 0x1654148858e881b 0xe0e1c183b88523 0x22c21ebc3d71129) (w 0x1f1c33643dd87ba 0x165428c85468f8f 0x19bc20183d6912b 0xd5c43148b19212)) (q (w 0x260e14b827c9303 0x12ba45ec3a11179 0x261e29c89858cd2 0x262627183770fbd) (w 0x14fa4c5c1d30379 0x26361e984a30cd2 0x24ce1ad87cd1265 0x10b2417c82f05b5))) (q (q (w 0xd5c3d8446388c6 0xd5e1ab842c931f 0x128a325c64b0d05 0x2522251c3d312ee) (w 0x24524bbc47f02da 0x1f7a4c8c5610abe 0x3fc0a447df8986 0x1b9c23f873a9327)) (q (w 0x1ad439a817b0b4a 0x1cda4cac3cb0792 0xb9c3904997880a 0x2064119499985d6) (w 0x266e11c82430e2e 0xf024cec9570e65 0x1f1c257499f8fb6 0x19bc36783c3058e)))) (q (q (q (w 0x1cbc39c87a31266 0x24ce1f1866e8f8f 0x9043d189a18d6a 0x266c11987350e2e) (w 0xcc1c287c70472 0x268e0fd82e68f8f 0x1f1e03387c7133d 0xcb429f85830e71)) (q (w 0x269e1638738934b 0x1b9c36782f10652 0x7ec0bd81810e42 0xbc38b86b50292) (w 0x266c121824f0056 0x199c3188873134a 0x1c9c1e484af0cda 0x223435a49a58f8e))) (q (q (w 0x12bc25583cb132a 0x164a4cac7c70e4e 0x26a639c83290afe 0x169431886a10e76) (w 0x12ac39a866d0cc6 0x42c39082f1134a 0x1b9c086872908ee 0x24405249ab81fe)) (q (w 0x82c061840f0516 0x45c08a845d038e 0x179441583290656 0xbc433686610c62) (w 0x1b3c4b3845c8123 0x1ce410884411056 0xf2439a85a50e76 0xf0c1b288a90e4e))))) (q (q (q (q (w 0x26ac21a8091095a 0x1c8439482f108ee 0x3fc085810d0dce 0x1cb4388872501da) (w 0xe6420785f88123 0x45c08a81c70416 0x30e02c8992814b 0x58c35a86e70dee)) (q (w 0x82e0a7817702de 0x146428d85150e65 0xcac4b189988517 0xecc1be828a881f) (w 0x179643986490a7a 0x182c20781e50451 0x16b4391440f8c62 0x17e612282410e6a))) (q (q (w 0x11bc23a846b0e51 0x23be23f88ee92cf 0x60c39c84410d9d 0x15d62ba87309333) (w 0x1c9c14583cd0a79 0x1b3a4d5c067005a 0x53c0b889ad8b72 0xac4d58691081e)) (q (w 0x90c01488c30d6a 0x16ac391873b0e6a 0x26ae02485af0b4e 0x103c33689670959) (w 0x2f436749af8416 0x10d4220890d1363 0x1cd42c489a510b2 0x26bc39d85a50e72)))) (q (q (q (w 0xa401680490416 0x19c39383cb0bf2 0x16435a89ab0e56 0x11044cc89ac921b) (w 0x53c4d649998e72 0x199c4cc84a30fe2 0x1cec39a828b0bca 0x243439185a90b5a)) (q (w 0x1ad439385f90796 0x19c016802b0052 0x26ac395804900b2 0x40c39445e59032) (w 0x5a44d847f18dce 0x2066353881b0956 0x243617c828b0b29 0x1cd440c85a90e76))) (q (q (w 0x206648e87230b5a 0x247639c84411361 0x2666391820b0121 0xc423b891d1031) (w 0x43439480ff0dce 0x2066085802f0e42 0x26c24d5c4c30a2d 0x1aa4318896302ce)) (q (w 0x1cd423c828b0b2a 0x16ac391873b10ca 0x206439585af0b4e 0x43439086e70e52) (w 0x42c07f802f0062 0x21962d3873a9033 0x26b623b84790e56 0x1c8c39a802f1335)))))))) (q (q (q (q (q (q (q (w 0x12a24cdc5af0b56 0x8c04449b1923a 0x11dc4c986e69367 0xbe42ca49b58bca) (w 0x1cec4868734936f 0x1c844cc85a90b5a 0x1b9c085802f0062 0x26c433186a11326)) (q (w 0x179411c89b30786 0x5044cd872b136a 0x24340868728921b 0x1c8a40cc6b51032) (w 0x1fec39581870122 0x20640a5814f0d6a 0x11d43f847fb8bca 0x13c448a47f188fe))) (q (q (w 0x22cc38b481989de 0x1fec2f282390bf2 0x1cdc1fe88189167 0x1cc42c989370602) (w 0x146427784ed1322 0x1c44392853d0a7e 0x13c445287330e5a 0x21cc39c88b30a7e)) (q (w 0xdf433186a10cce 0x434394845d08be 0x12b4330882b01da 0x1fec2d6873507a6) (w 0x1c8c2d4873b0fe2 0x3fc37340918122 0x209c4b140918122 0xbc01887210516)))) (q (q (q (w 0x16ac39a824f0216 0x43439489ad0ff6 0x1cec2d7872305fe 0x1b9c048872b0b4e) (w 0x16bc395409181fe 0x1b9c0b5816d0e46 0x2463fd809101fe 0x1f7c2df83530e61)) (q (w 0xda40638351013e 0x1ccc0d3835f002a 0x14944c887371032 0x157c2ae85610a36) (w 0x1c9439789770b2a 0x1a84332872d0e22 0x19b42ed80130cc6 0x16b439a83d30962))) (q (q (w 0x1cec0be86e708fe 0x2bc0c186cf0b52 0x247439c81870d6a 0x53c0a685af0e56) (w 0x4e2f280910292 0x1ccc38b85f91149 0x56173820103f6 0x5439082f90025)) (q (w 0x12c43338873066a 0x1ad42d6873507a6 0x5f4373847f030e 0x53448e85a90e76) (w 0x17940488149029e 0x14f2009c5af0e56 0x80417440158a46 0x170413a8721013f))))) (q (q (q (q (w 0x3142fa801104e6 0x14fc2c388190142 0x110c21d863d0a7a 0x229439980150146) (w 0x2bc39687110e4a 0x21cc31585d90c52 0x1ce4163832f0c5a 0x1cd412781850d9e)) (q (w 0x53c0c486b50b56 0x1c8c2d3873b05fe 0x5240bf86e70026 0x462f28091029a) (w 0x1c9c00ac7db077d 0x1cd435a8011079a 0x5242d581890976 0x1f1a008c5e50122))) (q (q (w 0x5240a7814d123a 0x4c39185e50122 0x1b3a051c0110e56 0x19b405e86310cbe) (w 0x53439c891d132a 0x1cac2f28149029e 0x4c39180910022 0x24744d28734818b)) (q (w 0x5240a7814d0b4a 0x4c39185e50122 0x26ba063c0110e56 0xf2c38b85f900a6) (w 0xb9c35a803303f6 0xbcc373872102f6 0xbac063873b05fe 0x1cac0518727018a)))) (q (q (q (w 0x52400987230022 0x1c9a008c5e50122 0x1bdc4d78057133e 0x7ec38b802b0022) (w 0x41417582e70066 0xbcc39082ff0dce 0x1ce42c2832c8027 0x1f3c33686270956)) (q (w 0x1c9c02b8229081e 0x82c00983c3077a 0xac0f280110dee 0xcc4b381fb0e2e) (w 0x1b9c08282eb05ce 0x4e179872105fe 0x15c434b84f30b15 0x11042af84ab0cca))) (q (q (w 0xf1c1e286cf0c66 0xef40448727031a 0x1ce439687250786 0x228c1bf87288123) (w 0x1c9c39b80570766 0x198442c899f0ade 0x19ec39c8091095a 0x8f435a81a70b86)) (q (w 0x8e41208243064a 0x7ec38b89670026 0x1ccc0158033004a 0x1c84082895705ce) (w 0xbec17e82f30dce 0x1cb438882eb05fe 0x4e00886f70416 0x3c39c85bf124d)))))) (q (q (q (q (q (w 0xed409e813f0126 0x1c44392823b00ae 0x4437b820b0e5a 0x3c2df4091838e) (w 0x242c1da813f0126 0x17c4306825100a2 0x8342ca40a3834e 0x28c1608738818b)) (q (w 0x82c39687110e4a 0x2440e380110dee 0x7fc38e87328147 0x93c35a805b0466) (w 0x24438b80c50146 0x1a8433088590bde 0xcac11c83290cc6 0x4c256866d0c62))) (q (q (w 0xf8c1de40918416 0x90c35a873500ba 0x2643fe40a38482 0xb5c16d854d051a) (w 0x1c8411981e50b26 0x1c5c43780c500d2 0x71c04887270146 0x1a8419583290472)) (q (w 0x19b433186310b92 0x4c105872d095a 0x31e03483bc818b 0x3c416d86190421) (w 0xde444385468307 0x1b9c0c68911068a 0x22404387210306 0x940fd81f503fe)))) (q (q (q (w 0x8cc11a873903ca 0x1ad439a805b04c6 0x1c9c1e583c9078e 0x1cb43888725018e) (w 0x82c2c680110dee 0x31e06283c30026 0x71e22082c71295 0x18cc21b855f1291)) (q (w 0x7dc0d88283034e 0x5c37381830e42 0x8f40448087031a 0x943ee82390476) (w 0x1c9439781e50056 0x71c367872d0e22 0x4437b820b0026 0x24c006888e8307))) (q (q (w 0x8b409e813f0582 0x18c430585ef0652 0x8363ee823d0476 0x18cc0d385610b25) (w 0x19b435484ab086e 0x1f7411d823d041a 0xb042b08880841b 0x24c0da85c08423)) (q (w 0x179c3e7813d0456 0x8f419588130c4e 0x154413f41b580ae 0xba4173842f052e) (w 0x204c3908517015e 0x7a410281e70e66 0x18f410881b5034e 0x60c21a84370c66))))) (q (q (q (q (w 0x8341e183cb0d6a 0xf1c1e280570e72 0x259c0638717018a 0x4437b820b0026) (w 0x60e39287110e5a 0x69c319855f0b25 0x18c435083290582 0x8ec11e866d0cc6)) (q (w 0x1ce40c188290956 0x1c4439283c7078a 0x314009820b0e5a 0x60e4b380c70e2e) (w 0x1cc42e081b70455 0x1ce421b85d30c7a 0x1f3c1e7813d0126 0xd9440986b50bce))) (q (q (w 0x20a4024805d0c4e 0x1c9c05183bd0656 0xf0c06387170306 0x1c443928967018a) (w 0x4437b820b0e5a 0x152c32740a38026 0x116c2c980f70812 0x18a441586a111ba)) (q (w 0x11d419588290c4e 0x1cd41f180148307 0x60c12082430d6a 0x1cb4392838d0e52) (w 0x4c00886f70416 0x1f620c1c02d06fa 0xca425582c1086e 0x69a0dac6270cc2)))) (q (q (q (w 0x3bc00785bf0422 0x216409e813f076e 0x63437381b50bce 0x71c1e186cf0112) (w 0x1cb438887250122 0xb41be80130416 0x60c3938057004e 0x8ec11c80110dee)) (q (w 0x1ce412086b5047a 0x23342b7899681df 0x3bc23784750e52 0x11ec41440ef8e72) (w 0x170431e8739086e 0xedc09e800f0126 0x204c313864d0bce 0x15c077832b081e))) (q (q (w 0x1c4439281830e4e 0x4437b820b0e5a 0x1652077c37d0026 0x1a8440d84ad072e) (w 0x60e23e86290c5e 0xf8c0dbc7db10c5 0x1c9c1e2809083cf 0x90c35a873503ce)) (q (w 0x11f40c1832b0482 0x2420c1c0130416 0x1a844d44091878e 0x12b433686630c62) (w 0xf0c00a41e78416 0x4c048872703ce 0x22144664015805a 0x11bc23a8729070e))))))) (q (q (q (q (q (q (w 0x60c077835f002a 0x98c35a40158e5e 0x22941d9873500a2 0x3be11c80110dee) (w 0xf2435a82630e69 0x1c9c39980ef0796 0x8cc1be838d0722 0x6c2077c033005a)) (q (w 0xb9c0c1c30f0616 0x3cc07c86e70e42 0x21cc077872911ba 0x189c31688591056) (w 0x8dc11c81d30656 0xcc00a87170466 0x1cbc051837d005a 0x4c10580110dee))) (q (q (w 0x1b9c0838728802b 0x6d2051c47f08ea 0x1ce4195823b047a 0x24409e85e70c4e) (w 0xef439383c500ae 0x31406383c30e2e 0x3b401480310146 0x1c443928013002a)) (q (w 0x4437b820b0e5a 0x5617d83288027 0xbec194828d0b25 0x8ec11e85bc8123) (w 0xbcc40689628147 0x31e07b85be818b 0x3be24a8493069d 0x6d611d823d034d)))) (q (q (q (w 0xb9c0f3c29705d1 0x81639781b083d3 0x2592106c22f1315 0x98c1194211897e) (w 0x946261893c845f 0x8da13ac0690781 0x1392141c7e7037e 0x4437b428b8376)) (q (w 0x12ac416845a851b 0xc0613d82e28583 0xcbe37b815d0e55 0xd4e18b83150409) (w 0xda649b84c31191 0x8c21cbc5870b1d 0xb3c10243cf8376 0x3cc09e43e3859a))) (q (q (w 0x103e0b686e487fb 0x220221dc05d0779 0xf74402444385fe 0x7b43f543b98772) (w 0xa5c19043dd914a 0x25b225dc2190963 0x13be236846b082a 0xa6c13e44f186d6)) (q (w 0x10c2279c5590aa6 0x1562291c3bf0fc6 0xa6e20285530536 0x1562292c207111d) (w 0x152e202829b04fa 0x11b22a6c1fb12a5 0xcc141455f8856 0x161e1df83bd06b6))))) (q (q (q (q (w 0x138c27481d90379 0x165619b80828b17 0xb9c174830504fd 0x176630282d684ff) (w 0x13a22dac5b50a11 0x13c41de44e986b6 0x4340a444f18782 0x17d61ac834e8bcb)) (q (w 0x1ada2fcc35b0b15 0x25c43c84605848a 0x243a306c4d309aa 0x148c46d462b8486) (w 0x139a291c35b114e 0x87c29b465f86b6 0x19ee40189808ccb 0x1a5e28983a30a2d))) (q (q (w 0x1f1e02980570d61 0x1f1c37f804f0d75 0x1f661e6853e8f8f 0x22a3eec3c9130d) (w 0x58435c47e3808a 0x154a3f5c7590df6 0x42c0a347f1880a 0x201623f84aa8ff7)) (q (w 0xb9a406c3c90765 0x199634b85130cca 0x206612c82530361 0xeca413c7490361) (w 0xa4119454f8a9e 0x221608582e69053 0x6c2443c82905cd 0x1a7438e48b38e0a)))) (q (q (q (w 0x1a7617f816b08f2 0x1392464c75b0361 0xa74171490d8986 0x76c0ea8230921f) (w 0x14b6296851283ab 0x24460f9821505cd 0x1dca14ac295121d 0x1bca487c3cb07a6)) (q (w 0xeca379c47508ee 0x19d41a0491590b2 0xdfc1d849278b86 0x259e1bf83b292cb) (w 0x116c1a8869b0cb1 0x1bb423f87808d37 0xac17346f38de6 0x228a4b6c10b0292))) (q (q (w 0x156c3434977805a 0xd141a384a48d0f 0x1bce37988749303 0x8ca43ac0bf085d) (w 0xd3a4c3c1fb00b6 0x25021f5c3e507d6 0xd141fb498b8722 0xd241f843f587ea)) (q (w 0xfde1e484ac87e3 0x117a4c8c01901c9 0xfb41a7499586fe 0x265e084846887db) (w 0x1f2a283c1ed0a0d 0x151a4ccc37706da 0x13f447a44f789ee 0xdd427e499b8356)))))) (q (q (q (q (q (w 0x10b41b7835c934b 0x26b601582309353 0x22ce18b83151165 0x201a2c3c0690b0d) (w 0x26b411a480783fe 0x77c0ec8234935b 0x21b6032886c83b3 0x1fdc35881770e05)) (q (w 0x1cd41e487268fef 0x9941348204935f 0x26ce24188ba9363 0x1c9a4dac0a701d5) (w 0x135c29a49b980ae 0x1fae3fb87ea8a6b 0x193a3fbc86b11e5 0x13442b1433f867e))) (q (q (w 0x71e0ba81c68ac7 0x1552327c24f0d39 0x12f220bc4170ada 0x206c255469d87d6) (w 0x1ddc1e586c691e7 0x26ee26b89068eef 0x20a24dec6a10e39 0x1944c949bf805e)) (q (w 0xe6e1cd84f49383 0x270e35f83cd0ed5 0x271628986970a6d 0x11b24e3c79b0361) (w 0x11824e4c4c10aa2 0xdfc28549cb86fe 0xde61bc801e939b 0x6c24e7c4951175)))) (q (q (q (w 0x11e43bf49d189a6 0x17cc31149d38de2 0x188e01882e68be7 0x17024eac1fd110d) (w 0xe4448149d78166 0xde01b811893b3 0x10bc219836d1159 0x271410e85128233)) (q (w 0x22b612286b086db 0x276e01580330779 0x164a383c7d50e0d 0xf3a343c45d0d0e) (w 0x7544e847d584b2 0xcc45141d5852a 0x1b6c0d84295805e 0x1bb607886ec8db7))) (q (q (w 0x16d60f685b50fe9 0x1bb230ec1ed0c39 0xdfc45b46ed81f2 0x6fe0df89ac916f) (w 0x277607a80f90dc9 0x277e39989670e4d 0x1fbe11487ef0fe5 0xeca3c1c7830361)) (q (w 0x1fba4f0c2291042 0x46423447ef809e 0x1ec24f1c4050bbe 0x1ec21b7c36f06ee) (w 0x26a21b9c36b06e6 0x18dc3d884df071a 0x228c1b7834f0d26 0xdbe20284690bbe))))) (q (q (q (q (w 0xdde1fb80570fa5 0xcaa0fcc1f90a59 0x15041b644df8486 0xeac29b452d8a26) (w 0x150602b88108757 0x12724d4c41d0ad1 0x2796098812d008a 0x279e120804f10cd)) (q (w 0x19fe33f86b30ec1 0x8ba137c1db04dd 0x20bc22f422f80be 0x1d860c581488d67) (w 0x18ea319c47b0c65 0x11ec31e463b85f6 0x10f4474447b88fa 0x18ce23e863291d3))) (q (q (w 0x249a2ecc5d9044d 0x12ba2aec55d0ac2 0xf461e8853906ce 0x4b21cbc3970951) (w 0x7fc11945618076 0x16c42049279136 0x27ae23a84ac93d3 0xd524f6c0690465)) (q (w 0x23d21aac5c10c82 0x150e2a184e503a6 0x2204353858511e5 0x15f44a546418b26) (w 0x1f62320c6410afe 0x217434347d9849e 0xf4c4f546878d42 0x23ce05c85b29103)))) (q (q (q (w 0x23400483650b95 0x12b42c983990822 0x45409e813b0956 0x171c40d869f022e) (w 0xb6430f86190bc6 0x45617c80f108fe 0x45e07c84751049 0xe66485865708a5)) (q (w 0x104619482a705b1 0x186411382ad05ad 0xaa42ec42278f9e 0x89c31387ff054e) (w 0x2dc479422785e6 0x11d407c8686854f 0x226c01784f08b97 0x20f42e544f18a2e))) (q (q (w 0xdfc47e45cb81f2 0x84c10e85148bb3 0xf9e1f383ec8bc7 0xb6c16b809912fd) (w 0xb5e0c681328133 0x1fca1f6c5830a75 0x11d43bf461f80ae 0xc3c10246878f5e)) (q (w 0x90444e47ff8616 0x22760fd8954907b 0x1c7a273c35109cd 0x92c1964235846a) (w 0x17cc18142b7856e 0x17ce03487e68607 0x1452479c4750b25 0xf24361452f8a5e))))))))) (q (q (q (q (q (q (q (q (w 0xe72361c90f0d76 0x954119439d81e6 0x26e437b490f83e6 0x186c4d386ce92ab) (w 0x186c15e86d292ff 0x186e02b813e857b 0x269e188830d0f05 0x149e3d585270f51)) (q (w 0x1e5a1cec4770739 0x11d435e479790d6 0x20743f646c78d8e 0x17bc1fe49b987ee) (w 0x1b9c2b986f087fb 0x16cc0e685bc93d7 0x16ce439853a839b 0x20a4f7c0430265))) (q (q (w 0x3e439049f1802e 0x27d6022812e93e7 0x122c4fbc0a9025d 0x27e644987a88917) (w 0x27ee15482ab0a81 0x180e31382b10c05 0x10422eac5d50175 0x17a42f388310c4e)) (q (w 0x27f601d80848823 0x26c2dd85dd01f9 0x3f61fb87348137 0x16ee0b781770d5d) (w 0x3aa2eec27b05c9 0x3fc0a149ff8152 0x2806355850a8287 0x23ea501c1570dd5)))) (q (q (q (w 0x11dc22948fb83da 0x15d62bb8574940b 0x55c1fec3fd0cb9 0x3cc3464a07940a) (w 0x15cc4e34a0986fe 0x282e16682cf07c6 0x28363bf85730e51 0x283e0ef81d309c9)) (q (w 0x28460ab81610d5d 0x1e9a456c8ad0e15 0x1eba509c74f03da 0x19aa50ac73b0ae6) (w 0x103c35843fd87fa 0x15c37c440f9422 0x18143a74a118e82 0x285e0ab88d88c0b))) (q (q (w 0x1ad450cc5730d89 0x1c842b987509437 0x287e0a986ee943b 0x28860b1815d0da5) (w 0x288e0b181750d95 0x1cd4512c5730f55 0x1b3c2bc86dc944f 0x1b5422087748dbb)) (q (w 0x1dfc07c87509453 0x1dee3bd81b09457 0x1ab2516c4410ea1 0x28a41e586c50882) (w 0x1eba517c4ab095a 0x1b42518c6e30882 0x11fc3784a2d945a 0x12ac23a877688ff))))) (q (q (q (q (w 0x11d45184777895e 0x11fc3d74a31945e 0x1dde518877688ff 0x12b451483c90dbd) (w 0x1dc236fc4a70956 0x2aa3b8c7750ae2 0x28a609681330846 0x28c60c982650675)) (q (w 0x28ce18b83150ef5 0x28c251ac3a70a29 0x15c43a84a31862e 0x3e43c0474b8e96) (w 0x262421847818ea6 0x236c1ad860d0aa2 0xe9424e4a3789b6 0x1f4e02487d29473))) (q (q (w 0x13c35e80f90d6d 0x250a51dc13f0276 0xd444bd4943862e 0x28f626a84e292f7) (w 0x64e18481930675 0x245633083cb1229 0x145a51fc35b0861 0x3e43b44a418402)) (q (w 0x4fc09d80571422 0x29161ad87e49487 0xcea523c3591225 0x271a524c18f1286) (w 0xe444a74a4b8ade 0x1e462b88790929f 0x29360fb81051181 0x293e184818f0675)))) (q (q (q (w 0x1e963d785710f49 0x1792528c0ff028d 0x15c43bf45e580b2 0x21ac4f1477d8efa) (w 0x1dd2529c405021a 0xde252ac6c500a6 0x8841d5437983c2 0xeae112867e8443)) (q (w 0x27a21b7c4d506dd 0x5ec061467f84aa 0xe6e266839a8187 0x279a2aec1a30ab9) (w 0x54c50449e782be 0x4560ab811493d3 0x15720dfc1a9037d 0x55c1ce44d189a2))) (q (q (w 0x15760b788ee873b 0xfc2477c3cb0765 0x91436043f1868e 0x271a360c1ed1426) (w 0x1e0a504c307060a 0x87c4e24a13862a 0x1afc50f8702938b 0xd44489440f881e)) (q (w 0x246e415891a9227 0x1fda4a3c947069d 0x40dc4a1f8c6e 0x6842f887fd0bfa) (w 0x132c26785068003 0x82414381c30002 0x1fd447d82db045a 0x20c444f860703da)))))) (q (q (q (q (q (w 0x607c85e90bd6 0x11dc1fb882d1329 0x187a0e1c0f50343 0x6c2143c0570002) (w 0x28d4206450783e6 0xcc119440d871e 0x8cc41489768bfb 0x288c37d47f5852a)) (q (w 0x5cc35c49779442 0x1cf40ba86d09447 0xb5e01d82d6946b 0x158202fc05f11c1) (w 0x4143724561831a 0x18c43f648e18216 0x26164c2853e94af 0x2614336858314ad))) (q (q (w 0x1fb24c2c243095e 0x16042c2853f0b8a 0x288c36945c58486 0x280e50186fa9447) (w 0x4b252bc47707ed 0x58c3724a59831a 0x1bfa501ca0302de 0x11a252dc75502c6)) (q (w 0x640424a5d8922 0x102404b833e94bf 0x29862d28764812f 0x8ca531c2570361) (w 0x1902532c89b0a5a 0x29a623a8a6785e6 0x1ab2532c1ff14c9 0x1272535c17702ea)))) (q (q (q (w 0x5b435c4a6d8c6e 0x1d6a0b6c5bb0dd6 0x172a2ddc70502c6 0xefa382c83105e6) (w 0x134c4dd4a6f8972 0x29c60fd82e89377 0x206640c88410361 0x2622420ca010c4d)) (q (w 0x100c4844989947a 0x1fdc45e82169403 0x5ac35642178c6e 0x59c0b886ae917b) (w 0x22f645e86c8947b 0x1ec2539c2ff0e39 0x29cc3a94a758bea 0x29de374874d0e9e))) (q (q (w 0x230a53cc1fb0505 0x28f445e4a7b8216 0x27ac17c8a14917b 0x29fe15e872294fb) (w 0x1aba540c3a10725 0x1172357c15f02aa 0x1f0c32b8a8381f2 0xfc61f88a38950b)) (q (w 0x28e639985730f51 0x1e7e39985790f3d 0x1d7a52dca5b0ed5 0x1d5a3c3c78702c6) (w 0x5dc35d4a8782c6 0x1d5a35dc76b0eaa 0x1c0235ec6bd02ee 0x1e1c3844701950e))))) (q (q (q (q (w 0x195632a89948f0f 0x20ac34f871d144d 0x1b4c0a886fa950f 0x56c36441518dd6) (w 0x294605e8a509513 0x265235dc0c30d75 0x1aac415837f0c4a 0x2f40a186b68c4b)) (q (w 0x50e39e8a3502ee 0x130c1d486370949 0xd1c24e4a35920a 0x5e45284a8b868a) (w 0x245648a84ac951b 0x2492547c3cb00a6 0x1b4c323892110ba 0x14e029817311de))) (q (q (w 0x206c2b987770f15 0x444bf89610c5e 0x1282492c17911df 0x128449288ef14a2) (w 0x23be2d584a10186 0x23bc3bc86410efd 0x23be17985ab08de 0x29ac36c81710d7d)) (q (w 0x29ae0a78a51124b 0x1ea44fc837f0d65 0x23bc0618a6a8d67 0x16b442885ab0942) (w 0x19043ba48ef942a 0x195c4ca476b8ed6 0x2a46380877894d7 0x241426183a914d9)))) (q (q (q (w 0x1c0c534870c94db 0x2584155873894d3 0x1c143d48629116e 0x29a43b588550c82) (w 0x58c42a476b85e6 0x11bc3b58a699046 0x20bc541476b90a2 0x20be179870701f2)) (q (w 0x20bc3aec75d0ec5 0xea41d0851503ca 0xd741fd8415093a 0x2a2c237876b14da) (w 0x1dfa3b5c5ab11de 0x1de43ab870114ce 0x23bc2d5846f0ed6 0x20be25f8a1e8ed7))) (q (q (w 0x1dae50a85ad0ed5 0x251a477ca871329 0x12542fa494790d6 0x27ac435842d0926) (w 0x146c34c864307f6 0x289c1798a3906fe 0x1dac41f846f10a2 0x259250fca0d0f46)) (q (w 0x1a7c216885906a2 0xf2434c871d07f6 0x299e42a8a271472 0x208c51c8a870bb1) (w 0x1dac50f85b08bb3 0x1c541cd4a1f8b5e 0x22941b381cb072e 0x1a2434f84a90a72))))))) (q (q (q (q (q (q (w 0x136c28d86250cc2 0x28e417a82f70792 0x299c42a87a3144e 0x1dac2378a1f107e) (w 0xdf41ed41cb941a 0x28d43d142f587f6 0x146417a42f78396 0x11bc482894706d2)) (q (w 0xbdc24984950f46 0x214217ac76b0396 0x1e8a17ac2f505e6 0x72c17a82f794da) (w 0x28340e582f70b5e 0xf141e3833e8397 0xd4410842f58812 0x21cc4b28505122e))) (q (q (w 0x1a7c35288590d56 0xdfc38e851b0792 0x1c7441b89948423 0xd9e41885ca867f) (w 0xdda1edc2af11f5 0x28521bbc15d016a 0x23dc47e41cb8396 0x554544453982c6)) (q (w 0x1dae25981ca8b97 0x20de179864110a9 0x15cc41b820b10a9 0x23aa41bc5730e46) (w 0x1e2c386870502c6 0x10d454688370ec6 0x106c22a84a108de 0x1c160e5876b1516)))) (q (q (q (w 0xbcc54687010c81 0x1c143bf87570ef2 0x2a2c250846f08aa 0x1c163b581cb0836) (w 0x1c1241bc18f14a1 0x189447c48eb8b5a 0x28e42ec851b0792 0x20dc41f88eb144e)) (q (w 0x2154545841b08aa 0x10d43b584a10e0a 0xbdc506846f0396 0xdfc46841cb8ed6) (w 0x72e0e58a1485ef 0x17663b48a850dfd 0x27aa312c5a70395 0x1bfe42a885102de))) (q (q (w 0x134c0d684d511e9 0x13562d281ca835b 0x27ac51c81c310a9 0x17144c24705944e) (w 0x1da6382883e8b8b 0x135431286ff141a 0xdfc4b583f68ed7 0x20de5138a3910aa)) (q (w 0x15cc37048eb88de 0x10c405e891d11ef 0x1924254871906a2 0x116c49786590cc2) (w 0x21541e4837f02ea 0x23ac51388511472 0x12644a383fb08de 0x1894506883f0936))))) (q (q (q (q (w 0x1e8c0e5876b09aa 0x1bbc0aa870291d7 0x1da447cca030eb2 0x23ac31284d5141a) (w 0x176452389228ed3 0xfec41b846f0ede 0x72c24d8499128e 0x1c643d0449988de)) (q (w 0xd443d985710f0a 0x2bc32c84310c92 0x3e41bf88b7132a 0x12643b887070f3e) (w 0x58c428449988de 0x1dbe42a85d99046 0x1c1c3ae81630f89 0x18943b784988e0f))) (q (q (w 0x283426a876911d6 0x18962cc89048933 0x130c1d4893b093d 0xd144be449f920a) (w 0x1da63c8879a8ebb 0x72c24c86250f45 0x249451187588933 0x1e161ac858a8c4b)) (q (w 0x202c4da47918986 0x16a424c47a184fa 0x127c3d144998396 0x12640e584b30ed6) (w 0x1dac24b88548ed7 0x67c28547b38396 0x3ec30985b70682 0x265419e800b0c7e)))) (q (q (q (w 0x20ac3558719123e 0x15ac254866110b2 0x289c26d837f0792 0xd7c3d18a39107e) (w 0x10d42a4846f08aa 0x10944c4400b8836 0x1f34269886b0ed2 0x125c26a84990016)) (q (w 0x1ecc0e5876b0936 0x11544cc87a28017 0x24143b440fb8836 0x2c07d87cd09ae) (w 0x1dac24d84970932 0xcb2005ca0d0396 0x16a400540fb92fe 0x3cc1cc400b8396))) (q (q (w 0xcf62d584a08397 0x1aac3fb84bf05ed 0x29dc34c869f07f6 0x1ba439e874f05fe) (w 0xd7e3a0874d0ea6 0x28e45138a7313d5 0xca431486a1142a 0x1ab21ccc85112fe)) (q (w 0x10960b3816b14f6 0x1b2447088c31479 0x1b92212c139084a 0x21420b3c6cb02ce) (w 0x172c0b34425884a 0xbac4b6415182a2 0xbfc50a41678732 0x21441cc849993d6)))))) (q (q (q (q (q (w 0x5421ccc33d08de 0xd7c2508399084a 0xe66237800b067a 0x6160c280bd0ff5) (w 0x28e224dc4b70941 0x135641f8a1511de 0x208c26a80f313d5 0x11bc24cc8510932)) (q (w 0xd7c1cc84a1030a 0xd7e237833d0016 0x21444f581551045 0xbdc4418a728733) (w 0x1d4c374873d0e9e 0x21d226ac7410e9a 0x61424c416782ce 0x2484212416782ce))) (q (q (w 0x135424d81670732 0x105431b8447097e 0x2c237833d06be 0x10543df41678942) (w 0x28d4005874a830b 0xea41d0896902ce 0x128451a8185094a 0x16bc50681671302)) (q (w 0x19401a41678942 0x1d442b98010830b 0x2a3a0c2c18503f6 0x1c7c35b874506fe) (w 0x1b1219ec7410e9a 0x21542b9835f951e 0x1c7c41f8a3906fe 0x11520c2c1850022)))) (q (q (q (w 0x2832212ca8b0836 0x2c237817b030a 0x48c08d814f1502 0x141a091c1670b56) (w 0xf2c480418584f6 0x2c44e8a1c8933 0x31a24dc167024a 0x290c09e81b50166)) (q (w 0x19b431885ef065a 0x28b416382fb0956 0x1d1436887510c82 0x1cfc39e86f91422) (w 0x208a063c7130e8e 0x10bc2e380af027e 0x150c11485510c12 0x6c20dac71f0472))) (q (q (w 0x6d40fb853509ee 0xb940f2827b035a 0xfc43e3833d05ce 0x4940a7800b08de) (w 0x1c7c0b385ab0236 0x24405141b58246 0x18c434f832d058f 0xd0432e882b0bee)) (q (w 0x1a0422d81a30996 0xfec4bf8a3906fe 0x79443a8851107e 0x6d40c680c705ce) (w 0x136c005854908de 0x16ac08d8125029e 0x126c091871f02ce 0x12ac42a40c7941a))))) (q (q (q (q (w 0x6d6304881b0347 0x79411482411435 0xcf442881b505ce 0x283438f843508de) (w 0x63424d871f0f8e 0x53c00580c7084a 0x59c2d5811b024a 0x26a063ca150246)) (q (w 0xecc22d8995009a 0x12b433088591056 0x2872026c37f0796 0x404423409b8016) (w 0x1bd402686b08237 0x28e2026c7090dfa 0x13450d849906fe 0xb92026c855107e))) (q (q (w 0x132091c2e7030a 0x26c08d811308de 0x2c0b385ab018e 0xfc60dd89ac830b) (w 0x271c46486410f05 0xbac23783f10f3a 0x98c44e830f0616 0x59c04d85ab030a)) (q (w 0x6c42dd8782830b 0x2274185830f07e2 0x46c0c287eb04c6 0x59c2d580c70136) (w 0x16ac19e4185941a 0xdfc1af433d88de 0x28e450a88550c82 0xbac38f8851107e)))) (q (q (q (w 0x16ac089804d12da 0x59c005846f067a 0x4f2026c185018e 0x15cc009433d94d6) (w 0xecc17a84aa8027 0x2174324866108b6 0xbd62f485eb0bce 0x10bc21883fb0d35)) (q (w 0x18c435082c686bf 0x6d433686630456 0xa9c1af84350956 0xbd430d80af0562) (w 0x1c543b387990e72 0xdfc19e80f70026 0x20fc41180571472 0x30c38f88550a92))) (q (q (w 0x59c0c285ab009a 0x283450a885108de 0x58c0a186f88027 0x2492026c73d0e8a) (w 0x3de0618147017a 0x296a0a1c5ab10a9 0x109402941b58d76 0x1d7c35c80bd06fe)) (q (w 0x40406180f7028e 0x4c2d581b508de 0x50c2ec8167018e 0x2c2d5804d0e3e) (w 0x1360b381850026 0x1de438080c30d79 0x59c00985ab009a 0x40441a40138f46)))))))) (q (q (q (q (q (q (q (w 0xc240be896c809b 0x4e2d6801280a7 0xbdc2c7868f09a1 0x20ac439868b0d3e) (w 0x1a6422d82fd0cb2 0x251a063c51b06fe 0x3de2498495139e 0x1a2434f8397122d)) (q (w 0x146c34186ab1036 0x20bc17b41478792 0xfec07b8745028e 0x1cf43a78751018e) (w 0x1d243a0874d0ea6 0xbda0c2c4db08de 0x289c0dac6590d16 0x285451c837f08b6))) (q (q (w 0xfec23784bf107e 0x6ec0c1889c858f 0x1e6a0c1c0ef12a2 0x1e4c3ad8795018e) (w 0x20fc50a8183018f 0x12cc4a383fb058e 0x125424984db08de 0x134c16380f68307)) (q (w 0x60c3c280ee81ef 0x20fc50a80c701ee 0x1fdc1fd84db08de 0x6142d8849301ee) (w 0x31e00581670026 0x7ba07bc3c90f4d 0x3da0c1c6750c02 0x3de1db83b506fe)))) (q (q (q (w 0x3de07b88210451 0x53c361881f0c55 0x1344b6817b0daa 0x31c50641858ee6) (w 0x7be2b9879a818f 0x14241a082070305 0x146c108814711a2 0x1d3c3a8874506fe)) (q (w 0x11bc3a0874d0ea6 0x51e11284db0a92 0x16bc0a383091139 0x9a43e380f6828f) (w 0xb3c1a88a4f0472 0xb9c0f28875085a 0x3da0c1c71f0612 0x9a421987c706a2))) (q (q (w 0x4b452780d10472 0x106c22a818f059e 0x154441f88550306 0xc2417381e505ca) (w 0x53c41b40f78e3e 0xb3c5078a4e8307 0x9ec17380251452 0x81e184810505ca)) (q (w 0x81c0c784550305 0x11bc07b8637107e 0x14c08282e7004a 0x15cc10240538612) (w 0x7dc02980f7938e 0x414172827b05ce 0x2a2c0a38a1d0612 0x31c00580130b5e))))) (q (q (q (q (w 0x1262005ca0d02ce 0x2c3d1401382c2 0x14e1678a4e8017 0x31e20a841b06b9) (w 0xca411c82eb110d 0x21d400d80ea828f 0xba44e881d50aa2 0xc2c095830f0cca)) (q (w 0x12dc08d889d023e 0x16ac4dd88bb069e 0x7f40b38493092a 0xe84427411b8016) (w 0x58c1fb411f8752 0x47c063849c82cf 0x2c08d8a8b14da 0x1e4410b411b8136))) (q (q (w 0x16ac3d184c3035a 0x1bda08dc00b0236 0x1c9c39a872b02ce 0xea41d08968823f) (w 0x29b454580c7093a 0x2e04d811b0016 0x169400540c78b4e 0xb0405e897a8237)) (q (w 0x10d420d845511c6 0x1bfc41b837f0792 0x283442a8a39144e 0x31c3ae846f107e) (w 0x15cc3bf41678236 0xfdc4168a048307 0x28e451389eb1046 0x23e441f818310aa)))) (q (q (q (w 0x31c237811b02ce 0x20ac229828c8237 0x169439a83f70cc2 0x1cac399872302de) (w 0x46c39487270dce 0x31e063800b08de 0x46e00585a7093d 0x59e372816b0d61)) (q (w 0x1e8a0a3c1470659 0x26e2063c0c70236 0x1eac386824313f6 0x1e2c0b1870c8237) (w 0x1cac0b186f68307 0x15cc4dc87aa835b 0x1360268185057a 0x1342b9811b0ee9))) (q (q (w 0x11bc44e871f10a6 0x2c2d284970626 0x1c7c21a8984809b 0xf24330889d125e) (w 0x4439a811f06fe 0x1c9c39c872b0e66 0x11bc482804d0e52 0x31c24b809b0626)) (q (w 0x1e8c00585990b4a 0x53c4b68a68809b 0x125c026809b0626 0x2272026c00b018e) (w 0x134428409b8626 0x59a005c00b0b52 0x15dc3d6404d8d5e 0x15bc39c40c78ae6)))))) (q (q (q (q (q (w 0x256a08dc0c70e6e 0x25e208fc0ef139e 0x1c7a0b3c2d90c42 0xdfc2da41858466) (w 0x7de028813e83ab 0x14fc29e820f0735 0x83e1c085d2840f 0x90c3f6860310cd)) (q (w 0x84602b824313f6 0x85e15782ab1115 0x4ba163c9130769 0x121c08f42f58076) (w 0x10e421f863c823f 0xdfc0f689e08617 0x1fcc3dc896086bb 0xfc627383b4872f))) (q (q (w 0x219a063c0c70e6d 0xb1c09f44258092 0x186c1e487d088a7 0x1e00381cc892f) (w 0x24c00681c50a49 0x4fc09e822b0452 0x71614485ef0c16 0xcaa0e6c1cf0735)) (q (w 0x716318832d038a 0x2c4064808f0275 0x4bc3da80ea811f 0x8a6401834e839f) (w 0xa2607287b50115 0x27a03ec07d026d 0x113425e409f8216 0x88410f81368737)))) (q (q (q (w 0x37404542218a6e 0x126e0228499825e 0x127601d80ff025d 0x2aa24fc1fd0fcd) (w 0x4cc20f829901b2 0xb9c1728025026a 0xf2442640d9820a 0xb9602d890e826b)) (q (w 0x6c20dac1b50cd5 0x107e0fd89110fce 0x8ca250c3cb1229 0x195c23044a58976) (w 0x132e4bf8a7e896f 0x134607c84b70fe5 0x11b226ac46f0959 0x12544fa44d78716))) (q (q (w 0x139e23a84aa892b 0x4f2009c37f0025 0x1c1450644f78f92 0x142618482e68a0f) (w 0xaac158c2b1101d 0x27ec15888668a4b 0x3b409142b180ae 0xcac15582eb0276)) (q (w 0x48e31885ef065a 0x7cc1838253110d 0x77c02483f083e7 0xc1e0dd83cf046e) (w 0x12b21f8c47507ed 0xf24257454387a6 0x166623b845e8ad7 0xefa106c20d077d))))) (q (q (q (q (w 0x12409e406180c2 0x8b436086048b6b 0xcc1e0422b8456 0x166607a85988b77) (w 0x223a2e3c239079d 0x7240028209051e 0x32c196808f0192 0xfa44554005827e)) (q (w 0x160028328811f 0x204a064c7bb0651 0x1f6c3fc40cb82be 0xf8421d41c9805a) (w 0x55437841c98392 0x28843ac42098ec6 0x229c2a285fc851f 0xfa6032858712e2))) (q (q (w 0x10ee10f85a10a69 0x93229ac25d079d 0x7fc28b45a185da 0xe2c2784517871e) (w 0x172e0c6899089e3 0x406189810105cd 0x23b227cc4f906f5 0xf5c03545d99036)) (q (w 0x80444245f787ce 0x1f6040807c8bfb 0x8d2040c057076d 0x22a11ac2390486) (w 0x1f0448543b7832e 0x56c1474601849e 0xa3e4bb86d90e06 0x180e30d885f0101)))) (q (q (q (w 0x181636189c30f11 0x182608781050de5 0x1d64309c4750025 0x409e46218eaa) (w 0xf341da400181f2 0x1aac1be88d0876b 0xf041cf83be8c6f 0x1c6c40887028c7f)) (q (w 0x1fa41dc46578f12 0xa4453467587ae 0x26fc38f46818062 0x9a4167833a8d17) (w 0x1bec0a986b88d1f 0x1a3a026c04d0dd6 0x5ec24e4153832e 0x12560ca8494893b))) (q (q (w 0x107a347c2d30d81 0x63424d441f8216 0x107e032841e8937 0x13c12087c10279) (w 0x1abe0878a708d37 0x1bc43bf866b0f51 0x72c3d4466b8f5e 0x1bc4362877f13a6)) (q (w 0x153c22f41cb8f5e 0x191628d86448a9f 0x1ade014802d09dd 0x4460888023026d) (w 0xa2e14581df079d 0x71a35dc0f91395 0x4cc47c41c788ee 0x60c3b146bd829e))))))) (q (q (q (q (q (q (w 0x28e41bf85048307 0xeca360ca0d107e 0x2142282c5050c96 0xcb63368631065a) (w 0x12b433086ab0d81 0xca433e86c08c97 0x12fc3d188510986 0x44608881308cfb)) (q (w 0x2422361c25d14c5 0x4ca364c4c50aa2 0x27ac491818d008a 0x1b4609d839d01da) (w 0x1b44411818112d9 0x1b463cd85a70f16 0xcac0d885c70e3d 0xbac16f831109be))) (q (q (w 0x8e44c3871e85bf 0x18c42d4832d0fda 0x113c36844df8cda 0x137c155897f0f9a) (w 0x18c43d182df0bde 0x9ec3cd87390cda 0x1dd405e8a3685bf 0xd8c1ce89651046)) (q (w 0xad428e82070606 0x3ec19584a30556 0xadc1e9898d065a 0x15e416f86c5049e) (w 0x18c442c88730f46 0x163433686610cce 0x1e2c16985a90b4a 0x1ce43cc87150b4e)))) (q (q (q (w 0x21c0c688d2840f 0x11d453042b58112 0x1d640b586be856f 0x18ba0b5c16d0dde) (w 0xf1c23d416d8bb2 0x225216fc4ab095e 0x10141b7846908de 0x2961b280a48607)) (q (w 0x27321b2c5a7051d 0xfb4193447b83ca 0x1aa4352863110e6 0x1ad44f48732864f) (w 0x3921f6c7350dce 0x1ba214fc0e9053e 0x1bb43a180f313ba 0x128e0af860081e7))) (q (q (w 0x137e391815f0d69 0x12aa2e3c9f30e51 0xcac19484ad014a 0x179c2f086270cc2) (w 0x2a2ecc2f10bd2 0x5ec36246019146 0x112421746a58de2 0x5d44a546d18806)) (q (w 0x1b842d487630996 0x10d41a4834d0f9a 0x81c13e46d585d6 0x1f3437081750956) (w 0x14cc3b187ab035e 0x1b542d185a90b4a 0x106c21a8349069a 0x1dfc12887a9083a))))) (q (q (q (q (w 0xc4c23b89ea835f 0xb84234877f035e 0x1b020d7c4130836 0x12a41e186ab0cde) (w 0x146c34f86a71036 0x6bc3d786870e3a 0xb8449e8469097e 0x104c20d843504fa)) (q (w 0xa5c17582510f52 0x24ac40e84e6835f 0x16b43b182bd02ea 0x10d417581af0f56) (w 0xd343e686e10e72 0xaf449541758692 0x89a0d7c6e10ec6 0x130c44d41ed83da))) (q (q (w 0xaf618285dc840f 0x1bda170c3050601 0xe3c13a430189be 0xd3a189c35b060b) (w 0x4ca128c2511332 0xec33842a18542 0x90402781c4869b 0x88c1d481328827)) (q (w 0x1a453c4047808e 0xf44ed80348447 0xf602e88a9070a 0x6121d4c88d02d5) (w 0x22e20c2c2390486 0x7a420f441b8356 0x188a20ec1fb0216 0x137e42b89ab0b36)))) (q (q (q (w 0x144a299c88912c1 0x2cc1654513938a 0x1ff42df86170ade 0x25414281a70be2) (w 0x1c9c29187a2834f 0x69c419804900a2 0x1c94388872f0e5a 0x91e123824b015e)) (q (w 0x69c2db82c30ba9 0x4f416c804b012a 0x189c0f585e70c32 0xbcc123832b018a) (w 0x12e39287110e5a 0x79439785230505 0x4f416d87270092 0x189c2f386191216))) (q (q (w 0x2bc179869b0e3e 0x3140258328818b 0x152408d404b85e6 0x11844a28728818b) (w 0x16442c9850308de 0x9e404e87390afe 0x16f430780c5018e 0xca40f582850496)) (q (w 0x189c16d82d912c6 0x179c418885d0d42 0x1c44025813b0bd2 0x4ea025c2f30e5a) (w 0xbcc0258411042e 0x1fc426c82e68097 0x276202846909e6 0x2154194816d0a8d)))))) (q (q (q (q (q (w 0x1d8c26584bb0b62 0x2f419a859d117e 0xbac174846f06de 0x4940a783910876) (w 0xb9c236802d0292 0x294c0868469052a 0x15dc06384050ae6 0x260c26c8556824b)) (q (w 0xce407d876282db 0x142c44987f50472 0x19b433086310d56 0xe443d4837d017a) (w 0x49414a809d097e 0x11b40168149029e 0x31c5298405021a 0x25820d3c5730aee))) (q (q (w 0x1d8c26589f91082 0x16942d6822f142a 0x22fc42a86df145e 0xdf4234846f017a) (w 0x12fc1c887a9071a 0x4943a88295013a 0x11b40168149029e 0x31c5298405021a)) (q (w 0x4960d385730aee 0x13ca0d3c6b30ea1 0x85e2c581eb8856 0x1e8c2bb8207018d) (w 0x130c44b814c840f 0x1e2c1e48918848f 0x13ac3b184cb029e 0x169c11c85270eea)))) (q (q (q (w 0x145c3e585a9108e 0x225c5328927120e 0x91c05e842b042e 0x81c27f857309e6) (w 0x15dc06387a30986 0x91e54786a4842f 0xc8442a81130d0e 0x53c3ba85ab0e3e)) (q (w 0x1994532821f066a 0x52414b837d071e 0x80448384df0bfa 0x15cc085809f1482) (w 0x15dc06384c3024a 0x27e10b82070f46 0x6ba103c10b0299 0x61c0c0876305e2))) (q (q (w 0x198425683cb0d8a 0x166432e882b0c62 0x1ea41bf814f08ee 0x4945068573013e) (w 0x274c32a859e8303 0x194c50a87630996 0x60442a85a70316 0x42c3a880ff13d6)) (q (w 0x534076814b029e 0x1e6c3d185230eea 0x28342b9809f0f52 0x7ac2714217824a) (w 0x31c127891909d6 0x1dda0f5c7a30aee 0x289c2d28a15129a 0x132c42a83cb03d6))))) (q (q (q (q (w 0x5f40bf817b0ec6 0x49450686f10d4a 0x15cc3a8814f017a 0x195446741eb875e) (w 0x28543b184cb13a6 0x60442a85a70ec2 0x28340f5811301ea 0x2f404f87a9024a)) (q (w 0x1d4410b8141029e 0xfa44d240f58ae6 0x25c42fc858703b2 0x107c0fd81e683b3) (w 0x5fc2d841e79346 0x6ac19a85970642 0x21c36241eb8352 0x1d8a043c3c3079a))) (q (q (w 0x285431885a90c56 0x1a8c1d8851b0c9a 0x7ac1738025010e 0x13ac1bc84fd03be) (w 0x1ea41bf80bd0dc2 0x53c0928a0d013e 0x154c1ac83510e3e 0x5040f3858b0856)) (q (w 0x7643ba80f50f36 0x15dc06387a3042e 0x2952125c5730f56 0x18ac1168851030e) (w 0xec432686310c16 0xb9c0f28025010e 0x74c0eb81eb0366 0x1eac12588f509ca)))) (q (w 0x1ea41bf80bd0dc2 0x53c0928a0d013e 0x10ac2a983510e3e 0x1e6c0a081e70b16) (w 0x85c0ec877501ea 0x15dc06385730f46 0x10f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,1805979736741134342),(2,29233222134314316329596799643072931738253860741142),(3,2028404385679464301660220191555593),(5,133605495619790),(8,1302582),(9,32342344757422828875407377),(10,11806479192865420779552),(27,47193029763942231168648881861938020368),(30,114363102503057),(35,507612242114560930430376452250),(37,309517350985362219609727647761),(38,864778000343892001),(41,7121285482350571135129),(47,788217356233130129),(48,936862535235395729),(62,66498631664601462463430801),(64,12322780866295170981919),(67,8855455057417728016439),(71,8892357587952935330001),(72,114859759342597481028821024),(75,34458075608697675058839575),(76,52174511276858908223245567086349860904),(77,139100771704989),(78,1094498968963203226),(79,15771885623),(81,117269494144196338226946082),(82,25942769225122153660669548427196984680334556897306),(86,14832607381),(97,10671595665),(98,115),(99,1982578),(100,19647258430245742634549270),(101,19647258394216395255717902),(108,990911227651121309),(119,1026944424931295389),(121,8043618172539943247899),(122,68311171722188929035264055),(123,12081004712),(125,1441235448004739104),(126,106394327000142494650777632),(128,1139513521471742109),(136,544759510679549847462653173908),(138,2535548817783202240660741470543901),(139,309514329630138465305336471574),(140,1026942225169875094),(141,242),(143,8929264588548772438173),(145,589409439432289817642180869007072496451615),(146,14698143799),(154,34155733468823776454246414),(161,1974368),(163,96720965439677298989531168),(168,864778000343957537),(169,869298093518168209),(179,309521584070553912365539541018),(181,1008911880117420065),(182,1094496219580309690),(186,40379986145915622498746062503875977307),(192,48665130740996862443446301),(193,1008911880251441185),(194,765690009562390577),(201,7121285486749087408273),(208,279806791223248854756226211866),(209,1585390220311461920),(211,4746544413541805826861177466486810),(214,1008893182312103969),(215,96721149803507759012347959),(218,309519165923793816569373777949),(219,1704143),(220,10847144912192706764806),(223,126455649788077),(225,279806791223248854758038175773),(226,71946493676246668789299004826024402958),(227,36573585121556136433262617),(228,15101190289),(229,5111746641950819706535969856684063),(230,297137347494716231541116469282),(231,37887237359087562859652910133361606792),(234,267427390608980068933149515790),(236,1040455772629360782),(243,1026923531123024026),(244,102816485294234),(246,37782879758955350617096239),(247,1876023),(248,1342130966160048171),(249,106115422871725),(251,10551893412126692392977),(252,1139539913509134509),(258,98967590600758),(259,102815008735374),(260,864776898415435807),(261,53330676465697),(262,936862535235543207),(263,1040451924406165709),(264,34155069282441135797829663),(266,103915594293390),(267,87421241901111),(272,623994324093756131316914692244),(273,126457730261167),(275,37781330205429361757511722),(276,1026937277300441238),(277,747788327911460538984306098190),(279,1085463728873529489),(282,747675611052908593),(291,26753938615433341831960180052577222684),(294,123616834470152191827386402),(296,8966176092744169758924),(311,8855301948225745174700),(314,113813011087535),(316,11289920813158069854226),(319,1089977225246490778),(321,126455582638222),(323,18943669410329915909079727572120764447),(324,37887480728195765903539943364824760456),(325,1040455770481967273),(326,442398),(327,1008911880251703329),(328,517249969341432039186687935647780430217282),(329,128150416794022560659816468),(330,16309248171),(333,133605831172277),(335,7969808679346279465096),(336,66497598520821549844570252),(337,138554908508349),(339,14351864157160289329175),(344,23878683261842879380979743),(346,515043206896254627164032450700),(347,8892195387989014831168),(350,1094480824873951386),(352,29319845736440270149992480),(355,12323397862743259406350),(356,127007620407462),(363,8117414155484147163281),(367,8276094665860160089353458796740640),(368,1094480824873951402),(370,102816082665617),(378,8117288054694580748433),(379,109412398870107956041179215),(384,864777999537848353),(385,7707917361092588698444738874810428),(386,129206509420719),(387,100953829121806994521063503),(389,123314123386405014953541657),(393,129208120107183),(403,115154648939325402485588016),(406,1589876225336541216),(407,1008893181573734425),(414,264946977058585738679398121486),(415,309519165923766794971609792538),(416,194621209362531),(417,14499591248083033849922),(422,544757696257672149703024877713),(425,869298643206905910),(426,30830265051111517839310854),(427,118761350357193),(430,264946674421302480245042307086),(431,65287528696793287098974222),(434,1139516269445447713),(435,1032515439619671655611281924127),(436,76171292834334579537576138),(438,9298240006267967250602),(439,133606300934298),(441,133605361328329),(443,279803768724178321057532600345),(449,1058460275534569670),(458,1630361895557636173),(459,309512515282083774287235506190),(460,105563720744993),(461,1013430876397371545),(462,3579078226246335963158),(467,1135039063399211180),(468,67706930168806900275298337),(469,1080969473349263407),(474,12322933991431280402446),(475,62871263855890825760309384),(476,8892357580805170086086),(487,1040428282691272873),(488,111234162421339913628229664),(490,1026944424327389391),(491,1085492868750647503),(493,777458686794466667999950790679),(494,309519165923712734181814820878),(495,1026937277300465809),(497,869296444452053046),(499,1085492868750647441),(501,1026944424327389329),(502,594281946773462707135102500895),(504,106390084321065885076414496),(506,1080987069898670224),(507,12987016787981905813536),(510,309517351944682983435171766286),(511,1522279351851835410),(518,76171182131336742020923534),(519,1008893188419747873),(520,86742825904327642453377050),(521,8782530966338704681682979587874833),(523,1135040711928217778),(525,1080969475833340048),(526,125356876357791),(530,43221496380180544797007894),(545,37783211921949165929889821),(546,297135835857880420980431011864),(552,1026944424662892697),(553,827030392408090240864179445774),(561,995415928669298886),(573,13356212883732445225039),(575,1134992876058189917),(580,1139536064883155144),(581,66196547657538609962229900),(586,8301958157414907936913),(587,279803768576604364068803043350),(588,36558171682005433899783182154179158156),(589,4462667441652123926058495919726737),(590,990879339733221521),(591,1058448728514699406),(592,29319845682389374684241934),(593,34155069282443883503108113),(594,623979815212848661163731550350),(600,9298023808193931870364),(603,1292583126337929242),(608,16242262243),(610,15705358563),(611,16242229475),(612,16443400371),(613,12886147129),(616,27506087995559712257204238),(618,1585388571379499040),(619,1058466323049865370),(623,9335147005214604091562),(627,12987070831177367224352),(628,127008761307302),(631,8412701700842472407194),(632,1058471271926030543),(633,133605831098554),(634,13282196222757367775272),(635,19647110820264355939172366),(636,69823436013043914066174088),(637,131957033582792),(638,131957033337000),(642,32644945174223510810738702),(643,594281949282553203266154881056),(644,869297543829495962),(648,34156139261164601313984526),(649,9298240006267967348906),(651,129207784562863),(657,1040456872140914830),(658,19647073926784454924361742),(662,1135036313881682090),(663,1058458625931321514),(664,1135039063399415980),(665,309504657079788838461712367642),(666,1085494515534741673),(667,1135039063399170220),(668,240188176272882659873069162527),(672,23878056036510077672480790),(673,12987016787981905428497),(677,133605831172282),(678,133053457752218),(679,27808651518889292021841934),(686,4612122915974116999197),(687,986399382424469655),(688,6936682921528952782993),(689,297140974714950986839901093940),(691,1139544311555645621),(692,138554908754132),(693,12987016787981637378080),(694,138554908508340),(698,1884275),(708,1020099166546597742856454406176),(709,127008761233582),(714,58337496812368794716569736),(716,12765583798203610259485),(720,1012669107979486760398422941730),(729,1914091971288039472),(730,1288108110657085466),(731,1769950939722170374),(732,87971601793177),(733,113812742430862),(734,14315123789751604543522),(735,1823994135250616326),(736,1842008533760098310),(737,15089887040847405711394),(738,36574175444396339576037408),(739,981886976972283931),(740,3547451),(741,65289410557456870878118033),(743,3481873),(744,3547409),(745,127007553347786),(746,14462490561363849658374),(748,390660774542806199975480254115423709274138),(749,3547417),(751,120410617782426),(752,3416349),(753,129206173704365),(754,120407261962385),(755,3383583),(758,123158187999289),(759,3547423),(761,113811198918825),(762,1040456872476901575),(763,72846193301957050977468559),(764,127008761307310),(765,3186983),(768,1094496219311980698),(769,23879015370789649801011222),(770,1080987069696835665),(771,3481903),(772,1135030263950303325),(774,15369625702),(777,37782879903088132489469969),(778,14647165200672710262850),(780,3383611),(781,10551893420373096783894),(782,32644945066126123295170586),(783,86441553765684210439553055),(784,4543769840547211261093262703976465),(785,111613048217770),(786,1008911879848984609),(792,3547457),(793,122408351372412926619615298),(794,7121222423158889595028),(795,15237924904335506759778),(796,24181431311140196295327758),(797,123617277192009961460531234),(798,15052993570294320398402),(799,113813212414094),(800,37783396411922745173442592),(801,4612172457219889520669),(802,309519165923789306921090285597),(804,3481935),(805,4746623651375283953282932550533152),(807,309519165923762277076787503121),(809,123705729687694),(811,326708294157513406181957256344753058005006),(813,3514715),(815,127558852665510),(818,76171182131347188388020378),(820,3023201),(821,856730678146176968852998053919),(823,15503851727),(826,1085492868750631110),(829,13893181590),(830,4929187624359249567970150731677728),(831,11745468561),(832,15503843483),(835,1135026960918650973),(837,11812429870),(838,34155069322960886986653713),(839,72544182901655031775617067),(841,1026942225639629000),(842,1950094376806318112),(843,129207784546474),(844,309519165923766794971811274812),(846,68917073743777711762178193),(848,3416445),(850,725166959234351120),(853,3383659),(855,120409074057391),(859,1026941125591105679),(861,104576031409769848825667615),(862,554663635604325655665584472097),(865,1085492866602901679),(867,9298140877039728304144),(868,8966171586944713744563),(872,133604958216342),(877,810742502202212376),(878,15436283928),(879,106394327491067840591265824),(889,1135030266030686301),(899,1035951072483721249),(908,12322934001327489499206),(911,1425454),(951,123158188507169),(952,15436726350),(957,981883686357368922),(958,15436824666),(960,9298140900131283918875),(961,1008905284121591904),(963,8634085138376321482785),(971,15369650290),(974,1135006073687965820),(975,15705358442),(976,65288857254217700154220680),(977,230),(978,16913318012),(984,133605361385670),(986,125359158403281),(987,8855148803293056737310),(990,1035951069798907993),(993,10551947470165694996502),(994,15436873824),(995,927828394320977935),(998,125358889861273),(999,3383599),(1001,1589849285690908694),(1002,1040437628540108969),(1003,113811198918822),(1004,13577312602188029632529),(1005,1695943),(1006,34156139369260888915304480),(1007,73451099037217024275710150),(1008,133605428519114),(1009,62871706577752443885592712),(1010,8412692695292820635790),(1011,96218677321870),(1013,1008911880251637793),(1014,11806425149669892284448),(1015,225322920576877649162462814225),(1017,10551947470165694996494),(1018,133605361057967),(1019,1135040711928479954),(1023,851283145185796150),(1024,13577348635934796931113),(1025,14027399318),(1026,12987070831177165439005),(1027,129758144102575),(1028,10551974489564368805902),(1029,12483764403),(1030,12322934001327489499150),(1031,19647110820272602746191886),(1032,14508844000472858901004302),(1034,1026926830329102489),(1035,3121505),(1036,8412584591307429970062),(1037,3514721),(1041,1294366),(1042,29319845686869884500394006),(1043,837768498281513018),(1044,96768768688283),(1045,3383643),(1048,3416379),(1050,87421711761561),(1052,990912328437964954),(1053,106113543651481),(1054,96718529974000387191210001),(1055,1687630),(1057,11585073225236054728730),(1058,14315123807345938333762),(1059,96218006151322),(1060,12617998514),(1061,102816082550934),(1064,1572928),(1066,1835104),(1067,1094504467595583658),(1068,3383631),(1069,2892111),(1070,3416411),(1072,24181431293125797785845777),(1073,13960339654),(1074,15100510262),(1075,19647110820264355939139598),(1076,66196252509633430609363084),(1078,102816149790879),(1079,113812004274351),(1080,72543814295617704243101838),(1081,3481969),(1082,118761349955736),(1083,129206173802669),(1084,1080987070167130256),(1085,11806208971939372072977),(1086,792727553399988360),(1087,12886417581),(1088,106390084321065885076029457),(1096,2170465435547780508135207559380998),(1097,837765196256469035),(1099,15772434587),(1100,1058466322848465038),(1101,15772434575),(1102,103366643802269),(1103,3416427),(1104,123708951306390),(1105,133605361270938),(1106,13577366650333239574576),(1107,127007486197902),(1108,13960339611),(1109,1026944424931451080),(1110,8855148803289835233310),(1111,1026942225169916054),(1112,8966203114341933973711),(1113,7121294485151041167390),(1114,14094508182),(1117,125359426838732),(1118,702645114417717281),(1120,869297544030929050),(1122,113812742299790),(1123,133605361385622),(1124,864790096045736000),(1125,1058466322915647686),(1126,14765744338),(1127,11806479192865420607517),(1128,13356005721448725102666),(1130,134702725243050),(1131,29319698112917294823981070),(1132,10551803340134145040406),(1133,127007687565462),(1134,12765709902292852490266),(1135,1013413832088191132),(1137,29319698112943136233275424),(1138,29319698112917294823981078),(1139,13577312604388730871887),(1140,12987052816778052313120),(1144,34156139369260889183813712),(1145,14020088509750865256508),(1146,1044962122310992040),(1147,10200997912),(1148,1008911880251736097),(1149,94904624852840169098043423),(1151,29319845686895725909377038),(1153,120410617757883),(1154,133606502392039),(1156,127008090243279),(1157,10551893412126692425745),(1158,1094503917638443174),(1160,842269349196808334),(1163,111225787599529900205940815),(1164,34155991687204313848217632),(1165,15237573604870793191453),(1166,716155360390094902),(1169,1139536064882999453),(1172,2744641),(1174,14496194631),(1176,1089990971088339142),(1177,132506654990481),(1178,720663361889706126),(1179,1094504467595583690),(1180,127008090169494),(1181,139104530219221),(1183,990912325283471514),(1184,120960977551517),(1185,1026926830597505181),(1186,16309256411),(1188,37783211944482009621430304),(1190,13023964301730452537376),(1191,133606435152029),(1193,133053457711258),(1194,927828388281180175),(1195,129205234262173),(1196,1414228699687387195),(1197,1089998118048170185),(1198,8412710713539419504797),(1199,1026942225773822109),(1200,11806479192865622130720),(1201,11806479192865622065184),(1202,12322906976431257542726),(1203,12322906976431257542670),(1207,53199119357155448965939336),(1208,127558852821199),(1209,129206509420689),(1210,127007553347782),(1217,12685099187),(1220,1080990919330308294),(1221,129207382007965),(1223,1094495120471482569),(1225,87971601817742),(1226,12765628834750780792858),(1227,990912328639144093),(1229,8855477611152744554670),(1230,846779544819810358),(1231,13893189774),(1232,1085494517681274896),(1233,103366643802266),(1234,131957033410728),(1235,9335061411529963667552),(1236,138554908754137),(1237,1094503917571096746),(1238,11812593830),(1239,1080977166776803382),(1240,869293696008462390),(1241,1026944424931451097),(1242,65288783476248604570755208),(1243,14020088505352482938909),(1246,15385147569556775731260),(1247,11812593819),(1248,96218006151325),(1251,98967590600824),(1252,8634098664021563957402),(1254,13355924648408021327914),(1255,1026944424931434653),(1256,124806650757288),(1257,981870489063325789),(1258,1058449279075877039),(1259,123615100178952994213257234),(1260,129207314825403),(1263,100953939941839588544659470),(1264,24181431311148993462222862),(1265,1094500068474699926),(1266,41875225666782005104206695762565955729),(1267,2398328957001978265617),(1269,1277980),(1270,113811266068650),(1271,66497856833787026402918545),(1272,53198971783200660266270860),(1275,66498779112442267255906444),(1276,1053944579064004651),(1278,7674566196924947480712),(1279,65289853400915678606860424),(1280,1094501717541298383),(1282,104576031436796394391986205),(1283,32342344752912628957028366),(1284,869298644482064504),(1285,106115288629401),(1286,1785946),(1289,67706967192906584519057504),(1290,2064508),(1291,10551974491763392094230),(1292,9664126992),(1293,1179664),(1294,1523770),(1298,16107044919),(1299,1966192),(1301,981886981401468955),(1303,106393072869272050417238048),(1304,869295894763380881),(1305,8043649714780571410522),(1308,1917034),(1309,708167595791243854139286085654),(1311,127008090218646),(1312,129207784521915),(1314,8523422702080093708430),(1316,68915892990005414580166809),(1317,98967590600819),(1318,106115422855325),(1319,7121285486749087408281),(1323,106389641527147222668673053),(1324,56825306493165181198278796),(1325,8265069192108837552161),(1326,1139531116342124698),(1327,62871558931738411075223692),(1330,138554237534383),(1335,1013429227063132302),(1338,73450766964291902237212876),(1342,138548934582331),(1345,12765561280206010277919),(1346,27808651527885493341773846),(1349,1135030266232520905),(1351,29319845682389375690997777),(1352,8265123235304366096417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574500,get4 s2574500 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574500 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c3438443048d 0x16b442a8a150ec6 0x156c04385ab0b4a 0x1c7c2c5842b0aa6) (w 0xdfc05e879b03ce 0x494506809f0f52 0x1dd407a8141029e 0x15cc3d1821703b2)) (q (w 0x141a043c577018e 0x3d64f5885502d2 0x28540e9c51b0c85 0xdfc3d580f50b4e) (w 0x27ac50687a90eea 0x28ba0f5c5730ea2 0x20ac11782478cc2 0x29f40b48599034e))) (q (q (w 0x16ac2d288550de6 0x42c017875103d6 0x264c0a489eb01da 0x7643ba837f010e) (w 0x1e8c10b80bd0dc2 0x27c3d48125141a 0x5ac12340878ae6 0x8bc415885504c2)) (q (w 0x69c4ca85ab137e 0x274c4538a7d0eea 0x3fc018802f0ea2 0x52c07680bd0216) (w 0x1ea40928a0d0292 0x169450a8573013e 0x253451741698f46 0x5e40bd87630996)))) (q (q (q (w 0x1dd40c086f102fa 0x6ba0b5c14f0ae6 0x142c16a86f102fa 0x20ac355845f0b32) (w 0x12b433686610c62 0xefc05e837d0786 0x5ac1ad8523114e 0x27c3d48a0d0f36)) (q (w 0x53c50a8087097e 0x1e8c2d2868702d2 0xba20b5c573024a 0xf5c45882e702ea) (w 0x229c1df81410066 0x28343cd835b0a46 0x1e8c2d28a15024a 0x15cc0b5875102d2))) (q (q (w 0xda0bac577018e 0x18542f080a10b9a 0x18a428f85210ac6 0x110c33e8439087e) (w 0x1a9417f855d119e 0x132c0f3871f151e 0x1e6c05e81410dc2 0x31c0a787670f32)) (q (w 0x1dd41bf87630aee 0x28342b9809f0f52 0x16b40ba8207024a 0x494343816b0ea2) (w 0x169450a80870ae6 0x285201bc14302d2 0x1b1432780a18b4e 0x6243b184cb13d6))))) (q (q (q (q (w 0x28340c5865302fe 0x1eac04f87a9024a 0x6120a0c573006e 0x198419686ab08f6) (w 0x1d8c3d587750dbe 0x12b20b4c4cb0ae6 0xcc1e18185065a 0x5a41ad88a700c2)) (q (w 0x1e8c08984770336 0x27c3d48125141a 0xdc3d58087097e 0x1d8c0a08855029e) (w 0x1ba030c4cb0ae6 0x173427a803903a2 0xd0c30a851d0cee 0x102c21f83950a7a))) (q (q (w 0x150c35588730b9e 0xcb4313862d095e 0xf4c127891901f6 0x1b8426580610d4a) (w 0x1ea43b387990af2 0x1eac04384bf013e 0x50442a814f006e 0x68201cc5730ec6)) (q (w 0x5344f5877501da 0x1e8c05e81790a46 0x1ea40928a0d0f36 0x15cc01b87ab013e) (w 0x1860a08855029e 0x1be03085a90071 0x192c3308637114d 0x28343d183d31102)))) (q (q (q (w 0x44e2b987a90a36 0x44c36281870071 0x1840378a150d0e 0x4940a7814110aa) (w 0x1eac04384bf013e 0x28201cc573006e 0x282030c37f11a2 0x1a0c32d899513a6)) (q (w 0x229c3ba80f500c2 0x42c37080310ea2 0x52c07680bd01fe 0xdc3d580390292) (w 0x28343d18087097e 0x15cc04f87a9024a 0x27ac0b78a56806f 0x27343b181e50202))) (q (q (w 0x216444f86610b52 0x1dd41bf880d0c8e 0x27c3d48125141a 0x215401b80490ae6) (w 0xe601b80670b4e 0x227c4e680651125 0x215401c880d0c8e 0x1dd41bf80490b4e)) (q (w 0x27c3d4803700ce 0xe60928a0d0ae6 0x914288850113c1 0x194362871f079a) (w 0xe4030c04900b2 0xdc033877506fe 0x28342b9809f0f52 0x16945134039824a)))))) (q (q (q (q (q (w 0x1a1c25040398072 0x1dd41bf80490286 0x27c3d4803700ce 0xe40928a0d0ae6) (w 0x2144076883a80df 0x5cc0bb854f0dc2 0x16ac42a86870796 0x1dd41bf804900de)) (q (w 0x27c3d4803700ce 0xe40928a0d0ae6 0x1bc02c86c480df 0xda037c573006e) (w 0x184282408780b2 0x146c04386c5079a 0xe450a806f0f56 0x124033877506fe))) (q (q (w 0x283404f87a9006e 0xe62b9870d024a 0x11a445d846f0345 0x3e440d8a0d0bbe) (w 0x258c025862f01da 0x57c21a85730f36 0x19e2d28a1480c3 0x984362876300c2)) (q (w 0x1bc2b9870d04c6 0x16b442840618472 0x169450a808783da 0x130c38f87a90472) (w 0x27e2b98577018e 0x283407c804b00cd 0x1b143b1840502be 0x27c131826100c2)))) (q (q (q (w 0x130c3d4806f0e1a 0x1862b98577018e 0x177c234835912b9 0x1bc450684050f62) (w 0x12c07680f101f2 0x984362876302be 0x1e6c037870d04c6 0x15dc06384c30f52)) (q (w 0x169450a80610ae6 0x12c043871e8097 0x130c3d485a5142a 0x8e42b98577018e) (w 0x1860b081428097 0x19e0f2852d13f1 0x1843f7829b1419 0x9ac13386c5138e))) (q (q (w 0x19c113885104da 0x15dc06385a5142a 0x1bc2b9870d05a6 0x18638f804b0472) (w 0x25c427485450419 0xbcc50a406786b6 0x1dd448585a50822 0x57c50680f900ce)) (q (w 0x1b144e387630536 0x98c12e825704c2 0x15dc063804b00c2 0x12e03785730e1a) (w 0x14ca030c2f30821 0x1843e182af0556 0x3e42d6876305e6 0x1bc2b9870d141a))))) (q (q (q (q (w 0x16b40c14087942a 0x18fc1a7409f8b56 0x4064a280c681eb 0x60c04341138aee) (w 0x44c2d685ab0b4a 0x2a043c06f0ae6 0x1ed450041138cde 0x44e005811307ae)) (q (w 0x1a842ab89590605 0x19b4331855b0b92 0x285417984ab1292 0x16ac2d2876310aa) (w 0x11bc02584350b5a 0x1e6c0438113080a 0x12e2bb80c70ae6 0x1d8c07885d9142d))) (q (q (w 0x22ac2d689eb10aa 0x1ec4057835912be 0x1bc386804b118e 0x11bc38a87670f32) (w 0x15cc3cd80870226 0x2092025c577018e 0x215405789eb01e2 0xdcc04788af12be)) (q (w 0x1bc386804b0786 0x21c089840508de 0x15dc06385730f36 0x1e8c2b9806f013e) (w 0x1be05a87c28097 0x3d2043c1390071 0x100c047c35b0c1a 0xdb44ea409f9212)))) (q (q (q (w 0x20d207ac1fd0a26 0xc9404c41038206 0x4960c684988133 0x11a41be846f11fd) (w 0x1354233414188da 0x18e42f3837d0cc2 0x50e0a080ed027a 0x24417e8093000d)) (q (w 0xcac09f813d00da 0x17bc2e886a110f6 0x12b433686630c62 0x1e027824108ea) (w 0xb1a036c2bb0131 0x1b3a048c1f700a2 0x15ec2d940998ae6 0x1b820a4c5910c5a))) (q (q (w 0xc9c0a440998132 0x11cc42241498656 0xd9c063414d88e2 0x1ad4028872682d3) (w 0x1b14028877482d7 0x1b140b0878a82df 0x2d404c41738e1a 0x5de2ac80c682eb)) (q (w 0x31a0bcc2250bf1 0x105c063417b920a 0x5fe2aa80c682fb 0x88c1ad803104e9) (w 0xefc2a289a48303 0x1f34364418789c6 0xe3c3cd863f030e 0x148c45382e9017e))))))) (q (q (q (q (q (q (w 0x88c08d87db006e 0x17cc03489ed0e72 0x206201bc1810f36 0x169c42a418185c2) (w 0x1bc43bf866b140a 0x48c32e41878f52 0x6043b181870412 0x46c11c81bb1356)) (q (w 0x1e6c4df82370e72 0x43c01480370eea 0x42c3868031020a 0x32c3b141238f46) (w 0x16c11c83330d8a 0xbac11b82310092 0x82440381ca8197 0xc4410f82e50fea))) (q (q (w 0x28244e38219061e 0xc1c49481468303 0x1b141e682ab02be 0x96c3d580cb0ec6) (w 0xf3c29a81bb04b2 0xe40f482e70302 0xdc3ba87390236 0xde0fd87a30246)) (q (w 0x27da065c15513d5 0x46e01383eb0062 0x48e358815b0d59 0x48c0b8815f0d95) (w 0x3e417982d88247 0x5c642b80c6828f 0x31a0c0c5af10a9 0x9ec0634187880a)))) (q (q (q (w 0x62e2a980c68313 0x31a0cdc557018d 0x15242b441a18986 0x69e2a484c08347) (w 0x101a0d7c551018d 0x159406341cb8a92 0x76620180c683a3 0x31a0f5c5490501)) (q (w 0x152426341f79146 0x8263fb80c6840f 0x31a106c5491261 0x24dc06342179276) (w 0x8be2a4895a844f 0x31a118c7b1018d 0x263c06342478fbe 0x9762a580c68497))) (q (q (w 0x9fa130c369018d 0x15242a642678a92 0x9b627980c684d7 0x31a13dc295018d) (w 0xdbc063427f918e 0xa164f180c68503 0x31a14ac567018d 0x1fd406342979356)) (q (w 0x2e00580c68537 0x31a157c7e1018d 0x243406342bb94ea 0xb1e2a489a88587) (w 0x31a165c54912a5 0x253c06342d38c02 0x44e08980c685ab 0x31a172c4df018d))))) (q (q (q (q (w 0xb8406342bd857a 0x94612880c685c3 0x31a0b6c16d018d 0x1b44063409f813e) (w 0x27604e80c68607 0x268a063c549023d 0x47e0858847066a 0x9ac0c3879703cd)) (q (w 0xb9453243078216 0x127c141891113a2 0x7ec0f4826b00ca 0x9c4033839285cb) (w 0xa0c3f384d30696 0xc1c08f841d10da 0xd418780c305ca 0x42c42382e70242))) (q (q (w 0x47c25281fb00ca 0x7ec17382e900ca 0x71c36d41218216 0x1e6c4d388c90ef6) (w 0x237c4f587e703ce 0xbac090809b0622 0x47c17381e9060e 0x2f4085806503f6)) (q (w 0xfec35d40659096 0x1c0c3db853c817b 0xf24471410b8e16 0x48606e8084823f) (w 0xa320e3c5a90e45 0x71a0b0c72b02c2 0x71e00885a7035a 0x4439581570ded)))) (q (q (q (w 0xa320f3c6e70b5e 0x1b9c0f3872302aa 0x5540a789fc82ab 0x9c601d815483cf) (w 0xb961f584b913fd 0x6b2183c3151361 0x1f41838723093a 0x53c39780eb0f6a)) (q (w 0x53c49a407d82aa 0x26c439181ad01fe 0x20c172807d014e 0x53c39781e704e2) (w 0xa5c3d1407d82aa 0x3e419f856f0e66 0xb4235872908ea 0x47439087390056))) (q (q (w 0xcec0c982eb0256 0x16437b81ad0e46 0xf7c1f387270e6a 0x1dc0e3873b0152) (w 0x554172872b00fa 0x73a03bc72f029e 0x1cbc13880770052 0x1de03e8155029e)) (q (w 0xa409780c505a5 0x53c01d805d005a 0xb4a0c9c07d02aa 0x12f40f3c7390ade) (w 0x22c4d88723035a 0x34401d802d0052 0x1640538077029e 0x1f40aa819300ba)))))) (q (q (q (q (q (w 0x1c8c22681ac860f 0x9c404543219362 0x3a41908077029e 0x64c0538059060e) (w 0x1de0aa814f00fa 0x26c41a98289026d 0x53c39782cd059e 0x1f606f80d702aa)) (q (w 0x20c04283e704dd 0x6b402f80590327 0x11403e872310fe 0x1cbc22684490f9a) (w 0x1dc06b8155029e 0xa74082831e80bf 0x124c43f812f026e 0x1f60aa81c7029e))) (q (q (w 0x6b2137c219063d 0x554191807d0186 0x1f603b80cf04e2 0xd4c04180290259) (w 0x53c16682cf1362 0x4ba061c0cf02aa 0x174016802903ce 0x9c40678155029e)) (q (w 0x8640c941e780ee 0x6b407f89c114b2 0x79c041808507d6 0x33c061872300fa) (w 0x1dc0aa814f0e5e 0x52c0d6407d84e2 0x9c4397808507d6 0x53c03e80e50152)))) (q (q (q (w 0x22a061c15500be 0x6b41f582d103b6 0x1cbc19180c300b2 0x2a414f827100ee) (w 0x17c0a7807d01ca 0x11c11440c382aa 0x22c041802b0052 0xb3c1f189b106a6)) (q (w 0xa7c05480c30e46 0x17c138807d01ca 0x5540a7872f00ee 0x1c8c02c81ac80bf) (w 0x11a02cc15506a6 0x4b4054834f0056 0x11e0aa814f0e5e 0x11c1a9820b0e45))) (q (q (w 0x2962023c72b02aa 0x11c10280a700b2 0x5c00c802902aa 0x11e02f807100e6) (w 0x3bc25e80290249 0x1d40398071008e 0x640aa814f0e5e 0xf74399404780be)) (q (w 0x1c5c0c2851512aa 0x8844df802f0062 0x2241e183e107ca 0x5540e3873b029e) (w 0x16bc39187350022 0x16403f839a80b3 0x5c08e87ff0e42 0x3bc2d5814f008e))))) (q (q (q (q (w 0x1cbc0aa805f0032 0x2a406e869c80b3 0x12f2038c01901de 0x3bc022807b08a2) (w 0x16409740738032 0x3bc0388073026e 0x640aa814f0e5e 0x3fc49a405980be)) (q (w 0x53c1a98723035a 0x11c02f801702aa 0x3342b0407180b2 0x5540a780ff028a) (w 0x1ce038804700be 0x22a403bc56f0015 0xcec03f8079025a 0x6b439180d3019a))) (q (q (w 0x53c02c80730e72 0x1cbc0aa895f00e2 0xef203dc05f0032 0xc0c1a783df0742) (w 0x257c02380c50016 0x17c00c872f02aa 0x26c419d404780f6 0x5540a780a701b6)) (q (w 0x1e41f1833a80f7 0x1ec02381370086 0x1c403981ad0e46 0x5540a7805f00b2) (w 0x1ad42d78160808f 0x441804059808e 0x1442023c04700b2 0x66a02cc51b06fe)))) (q (q (q (w 0x56c37b405f84e6 0x1b3c2d780110e46 0x1b3c008832f008e 0x132c0024047808e) (w 0x132c4b040058e46 0xf52038c0470e46 0x1ce216897503b2 0x93c4ef892901f5)) (q (w 0x1cbc39a8247079a 0x2a03cc727008e 0x2164048407b818a 0x20e4394407d8bce) (w 0x2a048c0ed01f2 0x1f6c03940c3890e 0x314397844d0f46 0x291404885b481cb))) (q (q (w 0x1cc25988bb088e 0x189c3d187db0bce 0x11c39780e500e2 0x16bc06280110dee) (w 0x2462d3873b0e42 0xbdc13c81a503e1 0x1864355814705b6 0x2ec06080710c4e)) (q (w 0x17fc30885d70682 0x1c442df80030ce6 0x3e439182f30e4a 0x1134181869c8007) (w 0x1ec00180b10d9e 0x6542d587350ae2 0x1f0c0b58055015e 0x1cbc22b861f0fe6)))))))) (q (q (q (q (q (q (q (w 0x31400886f7008e 0x24439387390e42 0x61c08384688007 0xc39480c5090e) (w 0x79403a81848007 0x92435a806d05ca 0x16ac25e8735049e 0xb140c880c3089a)) (q (w 0x25844b180710566 0x17a42f388310c4e 0x1cbc39687230006 0x24439c80c5008e) (w 0xe43285af0e42 0x265a036c0f511e9 0xd4403c4075830e 0x1cc41da844b0e52))) (q (q (w 0x13b442c807d00ea 0x3ec48c86270186 0xc06280470996 0x16bc391824f0e72) (w 0x4437b8051075e 0x1462d58735079a 0xcac45282eb1339 0x113403e86270d12)) (q (w 0xc00886f7008e 0x1c8c12785a70e76 0x16ac39a83cd0b5e 0x68407a405180a2) (w 0x1ccc28d814880eb 0x11c44e82eb00ea 0xc2d387390e76 0x16bc391824f018a)))) (q (q (q (w 0x1cca03cc5ab0e6a 0xe0c25f837d11a2 0x12e445d89890ba6 0x104c34287db00e6) (w 0x15c439880790e2e 0x1c4439680510e4e 0x1bdc023872f0e4a 0x16bc391873b0022)) (q (w 0x169c2d587390e6a 0x340dc4051818a 0x16f4433880f0bf6 0x200417d82fd0b06) (w 0x71434881490a76 0x11c121872d0e4a 0x5ec399400d8e22 0x1ce39a85190a36))) (q (q (w 0x1bdc00681c912a9 0x1cd42d787230022 0x1cc02886b50e72 0x16ac2d3873b0e62) (w 0x6ec11a400d818a 0x11c17587ff0292 0x1cd42d787230e76 0xc2d385ab0e72)) (q (w 0x16ac39d8073113a 0x16c06280030b4e 0x14435a800d0e2e 0xe39c85710e62) (w 0x162a006c04b1439 0x43c12e40518bea 0x1cc13d809c80e7 0xb642ad805e80e7))))) (q (q (q (q (w 0x11c39082f91292 0x3b4087805f8e76 0x122434986e705a6 0x1724237818712be) (w 0x26cc395856b0cda 0x10d4393872f0202 0x4405f4079808e 0x1e41a28119089e)) (q (w 0x1cd439781870202 0x123402f86e680f3 0x4ec0578119091e 0x61c07680110dee) (w 0x12ac33685c90bde 0x11c39789b30e56 0x17e080846f086a 0x12442d680710e75))) (q (q (w 0xa3402388d90dce 0xa142ef80af0f9a 0x18c40c3872100be 0x1cac255866d0bde) (w 0x10d4023872f1366 0x17e03c810108de 0x2bc36785ad0009 0x11941d082850f9a)) (q (w 0x18c439287110e5a 0x12ac33685db0bde 0x11c39789b30e56 0x1bdc080846f086a) (w 0x17c48180790022 0x17e1c68005830e 0x1ed402f88a903ed 0x1600281010e5e)))) (q (q (q (w 0x4341e188250ded 0x1cac26b80ed1152 0x92c48488ab098a 0x1cc0c3872f008e) (w 0x9fc057810108de 0x3f4395405f800a 0x26dc39d84850b4a 0x17a42f386a10cc2)) (q (w 0x1b9c28a88d90a32 0xb5413d87210dee 0x11c23289d9021a 0x9fc057810108de) (w 0x61c002805f0e4e 0x1c41c881f680e3 0x236448e86f680e3 0x164c4a486a90bde))) (q (q (w 0x9fc057846f008e 0x1b9c17c88ab0e56 0xd64244873b12be 0x141188073098a) (w 0xa3203cc1010e5e 0x156c0cd8273022a 0x1c44396872100f2 0x257c37381870e4a)) (q (w 0x122439d88ab0e56 0x8c403984c506b2 0x1c4080872f000a 0x180c11b871680f3) (w 0x240c13d837d005a 0x138403c80110dee 0x61c0238071098a 0x2bc118835100e6)))))) (q (q (q (q (q (w 0x17c393800504fe 0x17e2fc8574800b 0x1cba038c6870f15 0x121c4cb407383de) (w 0x1f602e87ea80f3 0xeea048c0730ce9 0x12da04ec05d07be 0x4ba05dc7c301f2)) (q (w 0x1d12061c0270062 0x30a072c7790176 0x1cc04e40f58322 0x3ee0c682f4813b) (w 0x3f635f86c70959 0x1e8c18981a10b15 0x20f434340ff8856 0x4562f684ad056e))) (q (q (w 0x4663ac82b70959 0x1c9439580070e75 0x219c08a872d0e22 0x189c33081190482) (w 0x218c09f83c30bce 0xc4c1114007809e 0x12b43e983c0809f 0xf0c35f86c7071e)) (q (w 0x13c38f8863000e 0x63c097404f8b5a 0x1bcc079845c822b 0x12b4542874481e7) (w 0x1d1422c88428233 0x1d4a072c72b01ca 0x11d439d87811086 0x444175811901ca)))) (q (q (q (w 0x3f400380f3031e 0xf0c418885d0cc2 0x28ec43185e90bce 0xc1438f400787f6) (w 0x105420c804f000e 0x15dc3944007841a 0x19bc2ba4007800e 0x834003804f90f2)) (q (w 0x8408a40079046 0x103c1c783c10052 0x169402740e58fd6 0x2bc05f80e5000e) (w 0x3fc10684150832 0x11a003c4270856 0x25cc003404f8aee 0x22b408540078856))) (q (q (w 0x199c2f78873027e 0x103c32b84ad0cda 0x6f40d483a70922 0xb2423785190366) (w 0x81c38f846b0a2a 0xc14014802b0d6e 0x2264024838b09e2 0xf7c03988cb0786)) (q (w 0x10041c588cb0772 0x10ac0578007030e 0x13a42ba400780e6 0x10ac13a805e81cb) (w 0xe340038187034e 0x1ca405d872080bf 0x1a42dd89ec81e7 0x19e0d385f900ce))))) (q (q (q (q (w 0x70403485bb0505 0x15dc079406780ce 0x3f62fc81c081e7 0x97c4f640ff84d6) (w 0x3f407f80f311f2 0xdf4019803101f6 0x19c43c805d0782 0xfec05780bf10c6)) (q (w 0x106400381a71046 0x109c215820d082a 0x30c47c406780be 0xa446240c3829e) (w 0x69c03380e481e7 0x6bc1744067800e 0xcc1ba897101cb 0x25d426d83c1013e))) (q (q (w 0xac07285f8813f 0x1e8c079809f00d2 0x27e2158067084e 0x39638f837d04e9) (w 0x1ad202fc05f1419 0x1a3c12282dd055a 0xab447d40f38a7e 0x13ac07987350f4e)) (q (w 0x12411581b30cbe 0x1c7c3d180f9114e 0x20c4439860704ea 0x2ec2f485eb06fa) (w 0xdf404e40f38f86 0x17c50e80bb01e6 0x27c0ec809107f6 0x10ac003882300ce)))) (q (q (q (w 0xf0c0db4007815e 0x297c1a74007800e 0x17404e8385004e 0x5ca02ec07307be) (w 0x11c02e805f8ae6 0x10ac05f8007029e 0x762003c06703b2 0x10ac43183d5018a)) (q (w 0x21c003c073000e 0x1ce2003c0070022 0x19a444040678b8a 0xe4008409d914a) (w 0xf4c04e409f8272 0x1c4848574813b 0x20c0eb8a4881e7 0x940c7825f135a))) (q (q (w 0x3f603981f5102a 0x131407fc0f304d9 0x2424111828303fe 0x1f92085c069000e) (w 0x46603984290892 0x10b2034c0690216 0x1c1ab410b889e 0x4540b6812c827f)) (q (w 0x10840994145831e 0x1314012818b0412 0xc24082895705ce 0x15b43d0819a828f) (w 0x4b421180cd014e 0x8420641498266 0x25ba010c03f004a 0x14bc52483f901a6))))))) (q (q (q (q (q (q (w 0xbc20681a90bc6 0x16a40c780291152 0x78c0d8414b80e6 0x21dc1988333019a) (w 0x52c0a48145062a 0x51c13684c50042 0x7040c785a909f6 0x1c09f80691212)) (q (w 0x512010c0730b5e 0xc6418a856d0152 0x1cea034c9830336 0x1cac3948721022e) (w 0x820a2c6f7008e 0x8605f85ad01e6 0xcc018850901fd 0x2424010838f098a))) (q (q (w 0x15d40b64021800e 0x4540e783090ba6 0x1041c2818f025a 0xa408c40f380e6) (w 0x35c06a87cd01e6 0x2fc003802101a2 0xa8c0cd402180e6 0x2c08883191306)) (q (w 0x63c0828107018a 0x1ec08a40d78892 0x1f34020818f10d2 0x109c06880d700e6) (w 0x512068c021017e 0x3ac00b86050aee 0x2c07788150362 0xc541848319062e)))) (q (q (q (w 0x104434812d022a 0x35e039818f068a 0x45a079c0030289 0x287442a8a0d02e6) (w 0x12f44118573142a 0x63c07985770016 0x8405780d707e6 0x2332079c0bf01a2)) (q (w 0x1814079840112be 0x293c19d83190b5e 0x6c00b81dd069e 0x8406880d7031e) (w 0x1cc05f80d3015e 0x35e03989428037 0x7ac24881a30549 0x72c00540f38462))) (q (q (w 0x3ce13380f281ff 0x3cc2d485af1515 0xd1c1b8802705a6 0x63c098812d003a) (w 0xfc01281b10076 0x34c00d80d7025a 0x34401080bf031e 0x18d440a401b80e6)) (q (w 0x2fc0c7801b01d6 0x15d200dc07301a2 0x15d200ec00b045e 0x9603981a700a2) (w 0x9412e82bb0989 0xd3c00e83910a12 0x1ac09980350742 0x94c01f82131462))))) (q (q (q (q (w 0x76039818f0676 0x142452e80270291 0x63c0c381f704f6 0xe1c1c88024807f) (w 0x3ce094846a80a3 0x257c1fa855f06f5 0x1440798133090e 0x54c05480cd007e)) (q (w 0x29c0d8825903be 0x1cc0c780cf0676 0xdec1ac87a2807f 0x16bc02083f5069e) (w 0xfc062800b0266 0x740d8815303be 0x344010818f0676 0x2a405380cd019e))) (q (q (w 0x7603980bf0036 0x35c3d1835909f1 0xd201fc5af07ea 0x1064c583870406) (w 0x283436286870025 0x15cc51c8855107e 0x15dc0be40139046 0xe2401a83ad0a1a)) (q (w 0x5141fa806b0026 0xfc1a780410c0a 0xc64057806b0b5e 0xfe0398309062e) (w 0x9644d681bb0f45 0x29c0548127007e 0x35c01080d1019a 0x260c00d812b017e)))) (q (q (q (w 0x1a6201fc01d0612 0x28345138a150d0e 0x15cc51c8855107e 0x514175806907f6) (w 0x145406283090632 0x9a41db83a70786 0xb423583170632 0x9a443e80830b5e)) (q (w 0x35c0958127007e 0x2bc00d80cd003a 0x6e01080bf031e 0x4e30280130289) (w 0x4c2bb82c30f45 0x75c2d78605028a 0x2054075801703c2 0xc6418b80d7023a))) (q (q (w 0x1cc0828107031e 0xa5c1ae8a38803b 0x1e8c41f8a0d143a 0x1c7c3e38605018a) (w 0x9642d7833b0472 0x63c16781530676 0xa9421081a2807f 0x6c4088800b03d6)) (q (w 0x2141328337019a 0x8c014818f0112 0x414017801d007e 0x34400d8031020e) (w 0x16a405780bf0042 0x26d40d8404180e6 0x63c19d8a3100fe 0x34c2ca405180e6)))))) (q (q (q (q (q (w 0xa40c7804100a2 0xbc00e803f0046 0x6c0188107020a 0x2bc05f802101a2) (w 0x31414b8012803b 0x16bc2d4801d0f46 0xc40838105005e 0x16b401080af0036)) (q (w 0x6e039834e8027 0x122200ec0730f99 0x1cc45d402180e6 0xfe03987b48047) (w 0x248a020c07312bd 0x1cc291405180e6 0x1ae03984ee80d3 0x1a4a066c07307d5))) (q (q (w 0x1cc14240cf80e6 0x34e03982ba81a3 0x273a06bc0731155 0x1cc07740eb80e6) (w 0x3ce03983e681df 0x17da08ac07307bd 0x1cc361411780e6 0x44e03981128257)) (q (w 0x31a098c07304a1 0x1cc08d40c780e6 0x1ce03989b28237 0x28fa0a3c63b0651) (w 0x342003c909000e 0x6842fc40d1815e 0x7e414580f68293 0x68403a81fd052a)))) (q (q (q (w 0x52e2b9876680eb 0x8c41ac80d71199 0x12cc46640d7830e 0x12aa06bc18701ae) (w 0x11d432041558cc2 0x52e0a5872482b7 0x586003803f0ba5 0x5ae1ad8a6f000d)) (q (w 0x6842c585a714c9 0x1a5c1ac801a82db 0x7640b9c16d0342 0x13f4036826c82f7) (w 0x5c42d585370352 0x6840b983470d2e 0x89a036c5a702f6 0x9820b9c06d0066))) (q (q (w 0x143c2d383490b56 0x23d20bdc06d02e6 0x62e13e81a10356 0x62c27e81ab04f9) (w 0x62c4cd817c8317 0x14a453282010317 0x5cc2d381a10036 0x5b2036c17b00da)) (q (w 0x275a036c06d06b2 0xd52058c14b0162 0x235c049800f06c6 0xf2402b8497026a) (w 0x33425e400f8296 0x1ae40ac86fa826b 0x163a091c1230da6 0x56623a84e7102e))))) (q (q (q (q (w 0x5b600d81311271 0x5b42958389044d 0x62a0b9c1a1042e 0x5b41a2869703fe) (w 0x5ee0d0826d03b2 0x4c40b681d9085d 0xe8c520817a8263 0x89c09881a10a52)) (q (w 0x68409886970066 0x156c0bf403382e6 0x5b61ad89888263 0xa5c0d080310cc9) (w 0x52c44840318402 0x5ee0a585c082e7 0x16da0c5c14b0c79 0x52c148418d8296))) (q (q (w 0x6460a58632831f 0xc2a0c9c14b054d 0x52c22241958296 0x2960a580a48347) (w 0x5320d2c14b05bd 0x5842ba414b8296 0x5361c681f708d6 0xe340a68029133d)) (q (w 0x6a60c38468829b 0x6ae39e81630df1 0x58e38781630ec9 0x26d20d6c3c90285) (w 0x3b409e41af889a 0x1540c685d48363 0x11a02ac7f30f86 0x5760ae818d8072)))) (q (q (q (w 0x21540ae88f7008d 0x28c4509415d8b5e 0xa6442441b38676 0x6de18a803b025a) (w 0x1d4425481690cc5 0x1c3434387af0efe 0x1ac2bb85730f16 0x113c00e83c3073e)) (q (w 0x2b40938125086a 0x4c071811d01d2 0xb3c02982eb0632 0x16bc1348153002e) (w 0x14e0a7804702ba 0x44406d896f1415 0x10c3ce406b8676 0x2b619d8133059a))) (q (q (w 0x38e18a83170f39 0x2b4074c02900d5 0x57402985a901c6 0x3a409940ad829e) (w 0xb343bd80e98086 0x3a208eca330676 0x6cc1668783062e 0x16bc056811d08ea)) (q (w 0x11bc029814f02ba 0x2744027825c815b 0x47608380ac81d3 0x474092c03b0265) (w 0x97208ec46f029e 0xc5418b89d10aee 0x14c02380ad023a 0x2744525825c815b))))))))) (q (q (q (q (q (q (q (q (w 0x4760298315062e 0x53c08e8a0b0675 0x200c045412782ba 0x4cc096804101b6) (w 0x49c0218013020e 0x53c08e833b02ba 0x279401482b48083 0x6c0288115008a)) (q (w 0x10c42e5841501fe 0x1f8a021c111085e 0x10c00e80e1007e 0x45404540438222) (w 0x2742045c12901fe 0x1ac0be802913de 0x10bc0e5808b0b52 0x10c05480df01b6))) (q (q (w 0x4c19d82cd1016 0x14c0a7815d0b5e 0x59c4e340438082 0x27440be80f904ee) (w 0x4c4479406b904e 0x20ac2e4869f1086 0x3e44e88a830cba 0x1ac071408b904e)) (q (w 0xc5c4598a331306 0x10c1758319062a 0x14c02380ad0082 0xb3452680f68083) (w 0x14c0ae8041149e 0x10e13280f68083 0x53c0218105036d 0x2a021c04100a6)))) (q (q (q (w 0xa92035c03f1152 0x14403581eb058e 0x4b409b844f020e 0x29c009803b01ce) (w 0x57402180f7059a 0x1041328053029e 0x22c1fd81768027 0x3a43bd8475009e)) (q (w 0x260c07189d10f06 0xc2418c83151166 0x104132801305d6 0x4e2d7804700a6) (w 0x8c41ac80211199 0x55c4f54021830e 0x4e0c680130302 0x1060348119000d))) (q (q (w 0x16bc009805f008d 0x10e04380468027 0xa8424a40138026 0x15bc0c14051808a) (w 0x17e0d5874480a7 0x1ae009894111f1 0x534083805305a5 0x14e035801311f2)) (q (w 0x6a2035c1630f19 0x1ac2488107009e 0x9ba027c01311f2 0xec07d8133014e) (w 0x214041836b08c6 0x122c00e801b0032 0x53c01d802d070e 0x4c3f588f9051e))))) (q (q (q (q (w 0x14c02781070b1a 0x92027c01311f2 0x9bc18f84e3037e 0xfcc099837506d6) (w 0xe7c01380cd014e 0x2334235840101ea 0x4c22684bd0b4e 0x16ac08381a9034e)) (q (w 0x534243898b029e 0x10644664025809e 0x48c01d812f069a 0x53c2438107004a) (w 0xe62012c04f0026 0x96012804f8026 0x53c2dc85e51179 0x5942f286b880a7))) (q (q (w 0x14c37585b90132 0x24fa029c14f0026 0x53c0868053090e 0x53c2f2862480a7) (w 0x9402980130206 0x14c0a780130752 0x96012810d004a 0x21404481dd003d)) (q (w 0x14e45a801a803f 0x11c43a857703b1 0xf9401180cd0086 0x7b40c28a2480d7) (w 0x20e0238a39143a 0xc7c03f829d035d 0x3ec2d3867f137e 0x1fe06684930152)))) (q (q (q (w 0x1c7c50a808310a1 0xa4017851500fe 0x46c08880fb0442 0x4c0a784930152) (w 0x3341f78043004a 0xe6403585a707ca 0x2862017c0430026 0x10c411802f02be)) (q (w 0xbe023801310a2 0x1ae18e831b01ed 0xbc03fc0130edd 0x4c383402f8086) (w 0x22e09f88a08107 0x113404cc4bd01de 0x53c09187eb009a 0x32c428404d8026))) (q (q (w 0x12f4045882301de 0x10c0178013029e 0x29e00980430e0e 0x4c053844d0e0d) (w 0x8c04c40a78086 0x29c1478151007a 0x10c009814f009a 0x144055403d805e)) (q (w 0x11400f8029025e 0x12f4223844b0046 0xbc01285750016 0xa3c0918151029e) (w 0x1360098043007a 0xa4028c34d025d 0x20a00fc045003e 0x15d4005839b0086)))))) (q (q (q (q (q (w 0x940a7803d009a 0x31c1cc403d805e 0x4c0a784bd0016 0x1c0178043004a) (w 0x98c38f4045807a 0x1fa041c61d009b 0x48204cc043008a 0x53c35e81370052)) (q (w 0x1da053c7eb11f2 0xbc05380cf02c2 0x60c012844f007a 0x11343f588f90076) (w 0x1de00980430132 0x1e1c28c823903a9 0x2c14b83ad0936 0xa452d871f0ade))) (q (q (w 0x1f4016802b00b6 0x17c01e802f0092 0x113c00d80251522 0x23e401d81830892) (w 0x10c04c844d0fd6 0x20c298405b8026 0x3b41d6837f0a32 0xcc07d80c30f0e)) (q (w 0x23e401d8a910016 0x15bc0098a5b0fd6 0x35406e821900d6 0x23c0428089002e) (w 0xec03b82eb00b6 0x1fac02f801b0306 0x1134224844f11f2 0x94009814f0132)))) (q (q (q (w 0xf426d802f0086 0x112c075801e802f 0x48c0228023088e 0xbc00b828f02a2) (w 0x5e009814f0086 0xec22380eb00a1 0x4bc20c80cc803f 0x22c07f4023897a)) (q (w 0x8c07784870926 0xec00f88750047 0x12f405480cc803f 0xac165402581f6) (w 0x6404580850016 0x1e401284b501de 0x53c082803b0046 0x6603f844d002e))) (q (q (w 0x1b12011c01310a1 0x11c2b9882302be 0x6400f40238046 0x5c0a781050046) (w 0x10c009839900fe 0x5e12b871e8027 0x1c7a00cc1f30e3d 0x1d438f401f9222)) (q (w 0x67c0ce822c8047 0xae0578032804b 0x2854179815b10a9 0x169450e88510e72) (w 0x16ac5068013001a 0x7405a86e0805f 0xf621a878b11ca 0x21cc3ec83630399))))) (q (q (q (q (w 0x17ac27b82ef05da 0x93c1e688610946 0x3e40b786c50fe6 0x12446b40438e2a) (w 0x1e2c362887107a6 0x1240204045886a 0x1460178a26808f 0xec0ff889b0069)) (q (w 0xfec05d889706fa 0x259201ac1a104da 0xd43d486bb125a 0x10d442e864913d6) (w 0x23942f485eb08ee 0x3e442a87c3104a 0xd842b54035943a 0x20ac324866112ca))) (q (q (w 0x19441ff86bb0cb2 0x11c40c9817b0296 0x2dc3d4837f0a72 0x1c7c01a802b0172) (w 0x1c5439c80430422 0x21541e484db0f32 0x62a01aca1d107e 0x10f42c480c90b42)) (q (w 0x179c23884730b0a 0x3e43e1882511ca 0x15ac47480968077 0x179c42e86610d76) (w 0x1924149405b8bd2 0x234126871905da 0x1540c58351012a 0x110421e84311232)))) (q (q (q (w 0x10d42c0857d0b0a 0x11c401d80af0ae6 0x1561e4853908e6 0xd4441580bd0865) (w 0x1542b5811f0cc2 0xdfc29c847300b6 0xec05780330e66 0xd42b9872d0e22)) (q (w 0x215441f8a1d0792 0xd602880c5141a 0xee39c80610141 0x11340cc83030269) (w 0x1bc3e186e1015e 0x20fc39c80430076 0x74c39d404381f2 0x15cc00186e70b4e))) (q (q (w 0x1ec50e837f0086 0x1b451c8a0d107e 0x31426d8051006a 0x10e1e18862806b) (w 0x2fa028c16d000d 0x15603180690082 0x12435a83d311ad 0x289c02288710ae6)) (q (w 0x16e42a84350fb6 0xf642e2803d0e71 0x15438f866f0786 0x289c09c885500b6) (w 0xf650680f9000e 0x12426583970141 0x1c01e816b089a 0xd40178a0d143a))))))) (q (q (q (q (q (q (w 0x12b2017c01310a2 0x69201ac3c508fa 0xafc2e1803d832a 0x68412e405b806a) (w 0x239a02fc02f018a 0x692030c4cd099e 0xd4474818b086e 0x5bc1e5814280c7)) (q (w 0x1ce2035c7750d8a 0xaac34a406d801a 0x10d42b588e50cda 0xbc43228a150042) (w 0x1ce43a886f101e2 0xbcc4de40218792 0x12441fb87af0cc6 0x1d44010810108de))) (q (q (w 0x1eac3ba87a90f16 0x60c062802f00da 0xbc0a6805f0272 0x17e2b980048043) (w 0x214401080c5005e 0x120c03980d28043 0x113413f406d8902 0xec09d80af02ea)) (q (w 0x1403681a901da 0x3140108a1d00be 0x860098851005e 0xbe3d581ad0f15) (w 0x114a010c0210f45 0x198442c866d0bde 0x1b614d871e8077 0xf2441285a900e1)))) (q (q (q (w 0x3f4119406f90aa 0x12402b871f04be 0x1a3431c89eb0d8a 0x1ea4370837f0386) (w 0xf24037802b016a 0x28745068a271456 0x21540068573107e 0x16a450a402b8b5e)) (q (w 0x16b44d7406f88ea 0x4e42d4872b028a 0x5ec04a82dc80e3 0x1984119806303ca) (w 0x124004825f0b92 0xcf435a865d1056 0x1cec23a861311ba 0xa1c1bf871f0b52))) (q (q (w 0x2bc39c80330e66 0x16bc39584db00e2 0x1cb42e387270e52 0x31401587110e42) (w 0x1ac12f829a8013 0x2442a805f030e 0x61c017402b8b5e 0x15c02f8a1d0096)) (q (w 0x15dc2d7802b0e3e 0x12015c83f0012 0x26004802b018a 0xfec268800101c9) (w 0x236c39487330092 0xd6c002803300d2 0x31400484db015e 0x1bc25540018e42))))) (q (q (q (q (w 0x604015c007086a 0x1ca43e185e70cc2 0x3140048001000a 0x53400440018e42) (w 0x1c7c1ed87c2805f 0x19b402a85ef0b92 0x4e4253802b008a 0x1eac506835b000e)) (q (w 0x1440d08a390ae6 0x15cc0068a2b0302 0x24062802f0002 0x63d18013143a) (w 0x83c1c083a5055d 0x3600080388013 0xa32015c2450139 0x1ef2000c001001a))) (q (q (w 0x1c7a006c435000e 0x7ec38f402f846e 0x12e0dd871e808b 0x1c7a028c25b0e3d) (w 0x21bc38f405584aa 0x1a610a871e80c7 0x162a035c7e70e3d 0xf3c38f406f844a)) (q (w 0x1ce414871e80e3 0x1c7a03ac5170e3d 0x1abc38f40778a6a 0x1ee112811680f3) (w 0x1c7a03ec7d70e3d 0xa2c38f407f8256 0xde01b871e8107 0x1c7a042c09b0e3d)))) (q (q (q (w 0x8940a4406580ca 0x22e3ea871e8113 0x1d2046c479067d 0x8203ac0890342) (w 0x8401c40898002 0x22414640018002 0x63c25540018002 0xe60c381ac8043)) (q (w 0x19a007c00f0fb9 0xd401e4067935e 0x2260c48000807b 0x2047c30d0001) (w 0x4240004095821e 0x2660828000812f 0x204dc3090001 0xb9c000409d85c6))) (q (q (w 0x29e17480008143 0x2022c0450001 0xc3c00040a98622 0x18e03180008157) (w 0x2056c8d50001 0x230400040b79206 0x7e00f80008173 0x205dc6230001)) (q (w 0x36400040bd9482 0x6600c80008187 0x203cc0790001 0xaf400040c78c12) (w 0x32e17080008193 0x2066c1e90001 0x2140004037806e 0x1960328000810b)))))) (q (q (q (q (q (w 0x2011c0230001 0x1ac07b40018062 0x1843b6401f803e 0x7e066801e8063) (w 0x1ca2030c045014d 0x20fc2b9805f07fa 0x18c4118a151472 0x2a410c80ab13d6)) (q (w 0xdc02480a10046 0x1e8c02280c5003e 0x20fc1f68a0c80d7 0xdc04288230ae6) (w 0x2724025807d00a2 0x8c00f8071005a 0x22403580f70106 0x1143d180c500c2))) (q (q (w 0x12c42b9800280e3 0x3dc04580710b62 0x284030808900d6 0x1e8c02280c5006e) (w 0x18843ab40618026 0x1ae3af87650d72 0x1c9c3948a070e55 0x1b441185730e66)) (q (w 0x2ac0b889eb00c6 0x1fc0248037043e 0x284066801f01ee 0x3142d5804500ee) (w 0x283200fc7a300c2 0x285451c883f036a 0x12623a8154806f 0x3da030c68b003d)))) (q (q (q (w 0x1e8c04580cb0032 0x7c34087a28033 0x12fc01b8a2680c7 0x2b404e817f011e) (w 0x14402a80f70112 0x184411809913d6 0x7c04a8063008a 0xde3d180c50046)) (q (w 0x6c05f83590215 0x168c26481d100a6 0x169c1fa800b075a 0x2ec04e821d0436) (w 0xbc02580f700d2 0xa400c80610836 0x1e8c04a8063006e 0x6e02280c5003e))) (q (q (w 0x283442882ff0119 0x289c50a8a39107e 0x26404a89eb0036 0x11400c801f01da) (w 0x31403187a30046 0x68429680728037 0x117450640238f46 0x1ac19586271056)) (q (w 0xbac1fd8079018e 0x2b4411809d0336 0x13400b80f70112 0x6407680610472) (w 0x169401185ab00ee 0x11406287a30036 0x13a00bc063003e 0x19400f80170132))))) (q (q (q (q (w 0x660b9822c802f 0x51a00dc03b07e1 0xf411d823d00b6 0x8e3138661003f) (w 0x28c2fd81b90031 0xafc00a4019847a 0xf433686310032 0x186c04980b30162)) (q (w 0x15c01185e7027a 0x68a00ac0230f9e 0x10d40244019878e 0xdfc040835f10b2) (w 0x139c3d7402980ae 0xca017c78b0efe 0xde06287a3017e 0x1cac367801f0e75))) (q (q (w 0x1e3c011401f8e5a 0x15e43d287c50dba 0x189c3308025003e 0x186c2f585e70c0e) (w 0x1b9a00fc05710ce 0x9639d8003119e 0xf6373891b0c4d 0x5c108806710a9)) (q (w 0xa3c2d2883f144e 0x179c404404590a2 0x1e6437087150046 0x12602b85730562) (w 0x1ca4220832d09cd 0x1b3c0028739002a 0x285402487110e5a 0x31426588551472)))) (q (q (q (w 0xdc41f84db002e 0x560228851051e 0x7e15c80b5003d 0x179c26e80230a81) (w 0xb02011c61b0c06 0xd4421a843307f6 0x8c057802906be 0x1cc43be847506fe)) (q (w 0x7c388872d000a 0x1e7c3d287c50dba 0x1dc4062801700ae 0x21441478037008a) (w 0x289a00ac823002a 0x169c00a401f8b56 0x5c108801e8047 0x1ca41fe86e6803f))) (q (q (w 0x1cec014c0050006 0x5c02b801f0e66 0x8c428883f018a 0x208c0098015006e) (w 0x7e06280d6802b 0x5400880870029 0x206c02184ae802b 0x21443f688550c5e)) (q (w 0x10d41ad8017144e 0x8e00a84cb000e 0xd942d287a30b4e 0x90c212816a8087) (w 0x21442658a270046 0x1b12011c015002e 0x8c4d085731266 0x5c42884cb13ce)))))))) (q (q (q (q (q (w 0xc01e4023802a 0x76422a8175004a 0x2bc46d867b07f6 0x1c0a68a0d0046) (w 0x21442658043142a 0x1e8c4118015018a 0x16a400ac09f0026 0x962d780148047)) (q (w 0x14f433c823f09e9 0xf2448b83d10322 0x17ac43983770062 0x2d430d85e70cc2) (w 0xe436b40318a36 0x3c21a803b07e2 0x5c02b86cd018a 0x6c39440398792))) (q (q (w 0xf240078005086a 0x3e38880c5002e 0x215450a85730061 0x1b6428d80388037) (w 0x136c513801b0dc6 0x5c00a8a390b5a 0x9441f80370046 0x3c014872a8037)) (q (w 0x1cec39987350a36 0x8c00d89550e4e 0x16b426d8017006e 0x1e8c41180c5002a) (w 0x6e0628074801f 0xfc4f5809b0185 0x1b8405a866f073a 0x5342b98007141a)))) (q (q (q (w 0x16bc26d800d10aa 0x8e4118015001e 0x19bc2bd83c311e1 0x534506847502b2) (w 0x1cec39a872b0a36 0x6c51c80230e72 0x16a42d685af001a 0x1e8c007801509b6)) (q (w 0x32007c087001b 0x36009800f0022 0x3e40882a910cd 0xd4405e837d0c05) (w 0x20fc01980af00de 0x5e406281a1002e 0x1e8c06280170342 0x3a008c0131046))) (q (q (w 0x20fc023800f8a4a 0x214451382110486 0x26ba00ac017001a 0x1cd42e283c30cde) (w 0x54391872b0e72 0x8e2d28015802e 0x82012c1b101a1 0x6a42a3846f0a32)) (q (w 0x19842f486a10502 0x29446740218bce 0x27ac23f82ff100a 0x198401080ed012e) (w 0x17a42f385e10c4e 0x17c38a8799142a 0x186a010c3c30472 0xf141e38021004a))))) (q (q (q (q (w 0x20fc15880570286 0x8c00b885110aa 0x860628187002a 0x8400380090039) (w 0x314002800d018a 0xd42048018800b 0x198422d83b3005e 0x17ac2f3885d0c92)) (q (w 0x263cc84750bd2 0xd7c079849b0039 0x2430d80af0606 0x8e437886c501da) (w 0xdfc5038613067a 0x31400b80570562 0x11d42b9800d0182 0xd6c22480908013))) (q (q (w 0x2854004883f000e 0x214442a8a39141a 0x54062800d0226 0x260088023000a) (w 0xcf435a80ed05ad 0x5c4aa87270c26 0x19ba00cc475001a 0x1c020844900f6)) (q (w 0x3406281130032 0xbfc37380170e52 0x1ca423a864105d6 0x1cac39987390e76) (w 0x8c00280090e46 0x208c3d18011002a 0x262d380058026 0x12007c3ab001d)))) (q (q (q (w 0x15c02c4015803e 0x28e45068a15107e 0x12f451383c30486 0x4400b81990b56) (w 0x1c00588510012 0x54002800d089a 0x16ac0074019818a 0x20fc1fe89eb0006)) (q (w 0x1f1c51c8a0d142a 0x5c22680070032 0x240028011001a 0x208c3d18851002a) (w 0x16a4001c09f0026 0x3dc19989f0800b 0x28405c802d004e 0x25413d80b70192))) (w 0xc0cb80c5030e 0x9801a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135039063265173618),(1,192),(2,253),(3,15503917263),(4,1794193),(5,121510666289266),(6,152),(9,33),(11,46),(13,15772475599),(21,309519165923789312967598931985),(46,7822351841238105399441),(74,1794203),(76,1286299),(77,12953559197),(79,159),(98,115),(146,8117414157133615939729),(160,542281211494560396289652293646),(166,1794255),(195,14698569842),(504,106390084321065885076414496),(510,309517351944682983435171766286),(770,1080987069696835665),(977,230),(995,927828394320977935),(1041,1294366),(1055,1687630),(1066,1835104),(1069,2892111),(1203,12322906976431257542670),(1269,1277980),(1286,1785946),(1290,2064508),(1293,1179664),(1299,1966192),(1308,1917034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574500 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x25442a8141107d 0x5c3e38013030e 0xc2d680090c0a 0x16b40004009818a) (w 0x1e8c0028003018a 0x20fc1fe8a0c8003 0x15c41f400f942a 0x451c8017001e)) (q (w 0x208c4f58009000a 0x340cb8124801f 0x2c04c80030136 0x4c0078009018a) (w 0xfc442d89668017 0x215450a883f141a 0x28e40048005144e 0x181400b87c70002))) (q (q (w 0x4c00185ad0016 0x260a68001813e 0x1c1ad844900b9 0x4001800d032e) (w 0xac50d40078f46 0x5c5138a15141a 0x14000801b1472 0x1e8c004800710aa)) (q (w 0x16bc00185ad0026 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h69 h91 h95 h107 h123 h124 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574500 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u69 Z1069 69),(R u107 Z2091 107),Z3525⟩,⟨Z399,(R (R (R Z1287 u73 73) u81 81) u91 91),Z2356,Z3806⟩,⟨Z647,Z1519,Z2707,Z3971⟩,⟨Z808,Z1880,(R u59 Z3079 59),Z4132⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1121 82),(R u98 Z2160 98),Z3596⟩,⟨Z471,(R u82 Z1331 82),Z2378,Z3874⟩,⟨Z711,Z1552,Z2762,(R Z4034 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z3223,Z4154⟩⟩,⟨⟨(R u69 Z282 69),Z1190,Z2242,Z3651⟩,⟨Z565,Z1407,Z2512,Z3913⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),(R u128 Z2900 128),Z4053⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),(R (R Z2010 u111 111) u119 119),Z3327,(R (R (R Z969 u67 67) u81 81) u91 91)⟩⟩,⟨⟨Z335,Z1217,(R (R Z2302 u47 47) u61 61),Z3758⟩,⟨Z611,Z1479,Z2636,(R Z3938 u124 124)⟩,⟨Z786,(R u34 Z1801 34),Z2978,Z4075⟩,⟨(R u82 Z1012 82),Z2046,Z3452,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1087 18),(R u34 Z2119 34),Z3542⟩,⟨Z403,(R u18 Z1299 18),Z2361,Z3826⟩,⟨Z654,Z1529,(R (R Z2724 u55 55) u61 61),Z3976⟩,⟨Z812,(R u69 Z1888 69),Z3091,Z4137⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1153 u31 31) u55 55),(R u107 Z2205 107),Z3615⟩,⟨Z498,(R u59 Z1350 59),(R (R Z2456 u47 47) u64 64),Z3879⟩,⟨Z715,(R (R Z1629 u31 31) u64 64),Z2782,(R Z4040 u91 91)⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R u128 (R u127 Z3294 127) 128),(R Z4160 u124 124)⟩⟩,⟨⟨Z300,Z1197,(R u107 Z2253 107),Z3684⟩,⟨Z588,Z1414,(R (R Z2539 u81 81) u97 97),Z3918⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),Z2912,Z4058⟩,⟨(R u18 Z982 18),Z2019,Z3339,(R u18 Z982 18)⟩⟩,⟨⟨(R u69 Z342 69),Z1225,(R (R Z2325 u111 111) u125 125),Z3762⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3945⟩,⟨Z790,Z1824,(R Z3012 u124 124),Z4104⟩,⟨Z1027,Z2054,Z3462,Z1027⟩⟩⟩,⟨⟨⟨Z146,(R u18 Z1095 18),(R u34 Z2137 34),Z3560⟩,⟨(R u1 Z415 1),(R u18 Z1306 18),Z2365,Z3832⟩,⟨(R Z667 u73 73),Z1535,(R (R Z2747 u119 119) u125 125),(R Z3983 u91 91)⟩,⟨Z816,(R u69 Z1898 69),(R (R Z3199 u61 61) u64 64),Z4142⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1177 u95 95) u119 119),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3619⟩,⟨Z513,(R u59 Z1361 59),(R Z2461 u64 64),Z3897⟩,⟨Z720,(R u128 Z1645 128),Z2801,(R Z4044 u91 91)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1979 u47 47) u55 55),(R u128 (R Z3316 u124 124) 128),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩⟩,⟨⟨Z309,Z1205,Z2262,Z3706⟩,⟨Z595,(R (R Z1442 u91 91) u124 124),(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z778,Z1746,Z2958,(R Z4063 u124 124)⟩,⟨(R u18 Z986 18),Z2028,Z3399,(R u18 Z986 18)⟩⟩,⟨⟨Z380,Z1234,Z2330,Z3767⟩,⟨Z621,Z1503,Z2665,(R Z3959 u124 124)⟩,⟨Z794,(R u98 Z1829 98),(R u63 (R u59 Z3023 59) 63),Z4108⟩,⟨(R Z1046 u5 5),Z2059,Z3488,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1113 82),(R u98 Z2152 98),Z3589⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),Z2374,Z3861⟩,⟨Z697,Z1542,Z2753,Z4019⟩,⟨Z821,(R u34 Z1918 34),(R u128 Z3217 128),(R Z4149 u124 124)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1182,Z2236,Z3635⟩,⟨Z529,Z1400,(R u128 Z2478 128),Z3903⟩,⟨Z724,(R u128 Z1652 128),(R (R Z2880 u55 55) u64 64),(R (R Z4048 u91 91) u124 124)⟩,⟨Z941,(R (R Z2005 u111 111) u119 119),Z3320,Z941⟩⟩,⟨⟨(R u69 Z328 69),Z1213,Z2285,Z3738⟩,⟨Z604,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3931⟩,⟨Z782,(R u107 Z1780 107),(R (R Z2964 u123 123) u125 125),Z4070⟩,⟨(R u82 Z1000 82),Z2041,Z3434,(R u82 Z1000 82)⟩⟩,⟨⟨Z391,Z1259,Z2339,Z3799⟩,⟨Z634,Z1510,Z2683,Z3965⟩,⟨Z804,(R u98 Z1841 98),(R u63 (R u59 Z3036 59) 63),Z4124⟩,⟨Z1058,Z2063,Z3496,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1071 u81 81),(R u107 Z2093 107),Z3536⟩,⟨Z400,Z1288,Z2357,Z3808⟩,⟨Z648,Z1525,Z2710,Z3972⟩,⟨Z809,Z1881,(R u59 Z3080 59),Z4134⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),Z1126,(R u98 Z2161 98),Z3602⟩,⟨Z472,(R u82 Z1332 82),Z2379,Z3875⟩,⟨Z712,Z1606,Z2767,(R Z4035 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),(R Z3228 u125 125),(R Z4156 u124 124)⟩⟩,⟨⟨Z287,Z1191,Z2243,Z3654⟩,⟨Z581,Z1411,Z2525,Z3914⟩,⟨(R Z771 u95 95),(R u34 (R Z1729 u2 2) 34),(R u128 Z2903 128),Z4055⟩,⟨(R u18 Z971 18),Z2011,Z3328,(R u18 Z971 18)⟩⟩,⟨⟨Z336,Z1218,Z2307,Z3759⟩,⟨Z612,(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3939⟩,⟨Z787,(R u34 Z1802 34),Z2989,(R Z4077 u124 124)⟩,⟨Z1021,Z2047,Z3456,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1088 18),(R u34 Z2128 34),Z3543⟩,⟨Z405,(R u18 Z1302 18),Z2362,Z3829⟩,⟨(R u69 Z658 69),Z1532,(R (R Z2726 u55 55) u61 61),Z3977⟩,⟨Z813,Z1892,(R Z3097 u64 64),(R Z4139 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1154 u31 31) u55 55),(R u107 Z2211 107),Z3616⟩,⟨(R (R Z509 u66 66) u73 73),(R u59 Z1351 59),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z716,(R (R Z1630 u31 31) u64 64),Z2787,(R Z4041 u91 91)⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R u128 (R u127 Z3298 127) 128),(R Z4163 u124 124)⟩⟩,⟨⟨Z305,Z1199,(R u107 Z2254 107),Z3686⟩,⟨Z590,Z1418,(R u34 (R u18 Z2551 18) 34),Z3919⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1740 98),(R u59 Z2915 59),Z4059⟩,⟨(R u18 Z983 18),Z2020,Z3341,(R u18 Z983 18)⟩⟩,⟨⟨(R Z351 u67 67),Z1226,(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨Z617,Z1500,Z2647,Z3946⟩,⟨Z791,(R u98 Z1826 98),(R Z3015 u124 124),Z4105⟩,⟨Z1032,Z2055,Z3464,Z1032⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1103 82),(R u98 Z2145 98),Z3564⟩,⟨(R u1 Z417 1),Z1311,Z2368,Z3848⟩,⟨Z671,Z1536,(R (R Z2748 u119 119) u125 125),Z3985⟩,⟨Z817,(R Z1899 u97 97),(R (R Z3200 u61 61) u64 64),Z4144⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1179 u95 95) u119 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3620⟩,⟨Z517,Z1394,(R u128 Z2473 128),Z3900⟩,⟨Z721,(R u128 Z1647 128),Z2802,(R Z4045 u91 91)⟩,⟨Z917,(R (R Z1982 u47 47) u55 55),Z3317,Z917⟩⟩,⟨⟨Z310,Z1210,Z2267,Z3726⟩,⟨Z599,Z1447,(R u98 (R u82 Z2577 82) 98),Z3925⟩,⟨Z779,Z1756,(R (R Z2959 u123 123) u125 125),Z4064⟩,⟨(R u82 Z997 82),Z2031,Z3417,(R u82 Z997 82)⟩⟩,⟨⟨Z385,Z1235,Z2331,Z3773⟩,⟨Z622,Z1504,Z2670,Z3960⟩,⟨Z795,(R u98 Z1836 98),(R u63 (R u59 Z3025 59) 63),Z4110⟩,⟨Z1051,Z2060,Z3489,Z1051⟩⟩⟩,⟨⟨⟨Z187,(R u82 Z1114 82),(R u98 Z2154 98),Z3591⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),Z2375,Z3866⟩,⟨Z701,Z1545,Z2755,Z4025⟩,⟨Z829,(R u34 Z1922 34),(R u128 Z3218 128),(R Z4150 u124 124)⟩⟩,⟨⟨(R u69 Z275 69),Z1184,Z2239,Z3639⟩,⟨(R Z536 u43 43),Z1401,(R u128 Z2481 128),Z3906⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1653 u95 95),(R (R Z2881 u55 55) u64 64),(R Z4049 u91 91)⟩,⟨Z950,(R Z2006 u111 111),Z3321,Z950⟩⟩,⟨⟨(R u69 Z329 69),Z1214,(R (R Z2297 u47 47) u61 61),Z3739⟩,⟨Z605,(R (R Z1471 u31 31) u61 61),Z2594,Z3933⟩,⟨Z783,(R u107 Z1789 107),Z2965,Z4072⟩,⟨(R u82 Z1007 82),Z2042,Z3439,(R u82 Z1007 82)⟩⟩,⟨⟨Z392,Z1268,Z2341,Z3800⟩,⟨Z637,Z1513,(R Z2694 u124 124),Z3966⟩,⟨Z805,Z1850,(R u59 Z3073 59),Z4126⟩,⟨(R u69 Z1063 69),Z2064,Z3498,(R u69 Z1063 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u18 Z1077 18),(R u107 Z2102 107),Z3538⟩,⟨Z401,(R u18 Z1290 18),Z2358,Z3809⟩,⟨(R u69 Z652 69),Z1527,(R (R Z2721 u55 55) u61 61),Z3974⟩,⟨Z810,(R u69 Z1882 69),(R u59 Z3081 59),Z4135⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1129,(R u107 Z2198 107),Z3613⟩,⟨(R Z483 u2 2),Z1337,Z2380,Z3877⟩,⟨Z713,Z1617,Z2768,(R Z4036 u91 91)⟩,⟨(R u18 Z894 18),(R u98 Z1942 98),(R u128 (R u127 Z3292 127) 128),Z4157⟩⟩,⟨⟨Z288,Z1192,(R Z2247 u43 43),Z3680⟩,⟨Z586,Z1412,(R (R Z2537 u81 81) u97 97),(R Z3916 u124 124)⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),Z2904,Z4056⟩,⟨(R u18 Z972 18),Z2013,Z3335,(R u18 Z972 18)⟩⟩,⟨⟨(R u69 Z340 69),Z1222,Z2311,Z3760⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3940⟩,⟨Z788,(R u34 Z1810 34),Z2997,Z4078⟩,⟨Z1023,Z2052,Z3458,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1089 18),(R u34 Z2131 34),Z3546⟩,⟨(R u1 Z408 1),(R u18 Z1303 18),Z2363,Z3830⟩,⟨(R u69 Z659 69),Z1533,Z2733,(R Z3979 u124 124)⟩,⟨Z814,(R u69 Z1893 69),Z3177,Z4140⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1155 u31 31) u55 55),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3617⟩,⟨(R (R Z510 u66 66) u73 73),(R u59 Z1356 59),(R (R Z2459 u47 47) u64 64),Z3895⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2788,(R Z4042 u91 91)⟩,⟨(R u82 Z909 82),Z1955,(R u128 (R u127 Z3299 127) 128),(R Z4165 u124 124)⟩⟩,⟨⟨Z307,Z1200,(R u107 Z2256 107),Z3688⟩,⟨Z593,Z1432,(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1742 98),(R u59 Z2916 59),Z4060⟩,⟨(R u18 Z984 18),Z2021,Z3375,(R u18 Z984 18)⟩⟩,⟨⟨Z378,Z1228,(R (R Z2328 u111 111) u125 125),Z3764⟩,⟨Z618,Z1501,Z2652,Z3951⟩,⟨Z792,(R u98 Z1827 98),(R Z3017 u124 124),Z4106⟩,⟨Z1038,Z2056,Z3465,Z1038⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1107 82),(R u98 Z2148 98),Z3568⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2370,Z3854⟩,⟨Z694,Z1538,(R (R Z2750 u119 119) u125 125),(R Z4013 u124 124)⟩,⟨Z818,(R u34 Z1910 34),(R (R Z3201 u61 61) u64 64),Z4146⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1180 u95 95) u119 119),Z2223,Z3632⟩,⟨Z518,Z1395,(R u128 Z2475 128),(R Z3901 u91 91)⟩,⟨Z722,(R u128 Z1648 128),Z2804,(R Z4046 u91 91)⟩,⟨Z923,(R (R Z1983 u47 47) u55 55),Z3318,Z923⟩⟩,⟨⟨Z318,Z1211,(R Z2275 u124 124),Z3733⟩,⟨Z600,Z1455,(R u98 (R u82 Z2583 82) 98),Z3928⟩,⟨Z780,(R Z1770 u43 43),(R (R Z2960 u123 123) u125 125),Z4067⟩,⟨(R u82 Z998 82),Z2039,Z3424,(R u82 Z998 82)⟩⟩,⟨⟨Z386,Z1241,Z2332,Z3774⟩,⟨Z628,Z1507,Z2671,Z3961⟩,⟨Z796,(R u98 Z1837 98),(R u63 (R u59 Z3029 59) 63),(R Z4112 u124 124)⟩,⟨(R u69 Z1052 69),Z2061,Z3493,(R u69 Z1052 69)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1115 82),(R u98 Z2157 98),Z3594⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),Z2376,Z3868⟩,⟨Z703,Z1546,Z2757,Z4030⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1924 34),(R u128 Z3219 128),Z4152⟩⟩,⟨⟨(R u69 Z277 69),Z1187,Z2240,Z3641⟩,⟨(R u107 Z545 107),Z1404,(R Z2483 u111 111),Z3908⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z2883 u55 55) u64 64),Z4050⟩,⟨(R (R (R Z964 u67 67) u81 81) u91 91),(R (R Z2008 u111 111) u119 119),Z3323,(R (R (R Z964 u67 67) u81 81) u91 91)⟩⟩,⟨⟨(R u69 Z330 69),Z1215,(R (R Z2299 u47 47) u61 61),Z3741⟩,⟨Z606,(R (R Z1473 u31 31) u61 61),(R u59 Z2614 59),Z3934⟩,⟨Z784,(R (R Z1795 u67 67) u97 97),Z2966,Z4073⟩,⟨(R u82 Z1008 82),Z2043,Z3445,(R u82 Z1008 82)⟩⟩,⟨⟨Z395,(R (R (R Z1282 u73 73) u81 81) u91 91),Z2343,Z3801⟩,⟨(R Z639 u5 5),Z1515,(R Z2699 u124 124),Z3967⟩,⟨Z806,Z1852,(R u59 Z3074 59),Z4127⟩,⟨Z1064,Z2070,Z3500,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R u18 Z1081 18),(R (R Z2115 u73 73) u97 97),Z3540⟩,⟨Z402,(R u18 Z1293 18),Z2359,Z3823⟩,⟨(R u69 Z653 69),Z1528,(R (R Z2722 u55 55) u61 61),Z3975⟩,⟨Z811,(R u69 Z1887 69),Z3085,Z4136⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1151 u31 31) u55 55),(R u107 Z2200 107),Z3614⟩,⟨Z497,(R u59 Z1345 59),Z2435,Z3878⟩,⟨Z714,(R (R Z1628 u31 31) u64 64),Z2781,(R Z4038 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R u128 (R u127 Z3293 127) 128),Z4158⟩⟩,⟨⟨Z293,Z1196,(R u107 Z2250 107),Z3682⟩,⟨Z587,Z1413,(R (R Z2538 u81 81) u97 97),Z3917⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),(R Z2908 u119 119),Z4057⟩,⟨(R u18 Z981 18),Z2016,Z3337,(R u18 Z981 18)⟩⟩,⟨⟨(R u69 Z341 69),Z1223,(R (R Z2323 u111 111) u125 125),Z3761⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R Z3944 u91 91)⟩,⟨Z789,(R u34 Z1813 34),Z2998,(R Z4099 u124 124)⟩,⟨Z1025,Z2053,Z3460,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1094 18),(R u34 Z2132 34),Z3553⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),Z2364,Z3831⟩,⟨(R u69 Z664 69),Z1534,Z2736,Z3980⟩,⟨Z815,(R u69 Z1894 69),(R (R Z3198 u61 61) u64 64),Z4141⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1161,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3618⟩,⟨Z512,(R u59 Z1357 59),(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z719,(R Z1632 u64 64),Z2789,(R Z4043 u91 91)⟩,⟨(R u82 Z910 82),Z1958,(R u128 (R u127 Z3300 127) 128),(R Z4167 u124 124)⟩⟩,⟨⟨Z308,Z1202,(R u107 Z2258 107),Z3697⟩,⟨Z594,Z1437,(R u34 (R u18 Z2560 18) 34),(R Z3923 u91 91)⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2948,Z4061⟩,⟨(R u18 Z985 18),Z2026,Z3395,(R u18 Z985 18)⟩⟩,⟨⟨Z379,Z1230,Z2329,Z3765⟩,⟨Z619,Z1502,Z2664,Z3952⟩,⟨Z793,(R u98 Z1828 98),(R u63 (R u59 Z3019 59) 63),Z4107⟩,⟨(R Z1044 u5 5),Z2057,Z3467,(R Z1044 u5 5)⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1109 82),(R u98 Z2151 98),Z3582⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),Z2371,Z3860⟩,⟨Z695,Z1540,(R (R Z2752 u119 119) u125 125),(R Z4017 u91 91)⟩,⟨Z820,(R u34 Z1917 34),(R u128 Z3216 128),Z4148⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z1181 u95 95) u119 119),Z2235,Z3633⟩,⟨Z524,Z1399,(R u128 Z2477 128),Z3902⟩,⟨Z723,(R u128 Z1650 128),Z2805,(R Z4047 u91 91)⟩,⟨Z936,(R (R Z1984 u47 47) u55 55),Z3319,Z936⟩⟩,⟨⟨Z320,Z1212,Z2276,Z3735⟩,⟨Z601,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3930⟩,⟨Z781,(R u107 Z1777 107),(R (R Z2961 u123 123) u125 125),Z4069⟩,⟨(R u82 Z999 82),Z2040,Z3427,(R u82 Z999 82)⟩⟩,⟨⟨Z389,Z1248,Z2333,Z3794⟩,⟨Z631,Z1509,Z2680,(R Z3964 u91 91)⟩,⟨Z797,(R u98 Z1839 98),(R u63 (R u59 Z3031 59) 63),Z4113⟩,⟨(R u69 Z1057 69),Z2062,Z3495,(R u69 Z1057 69)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1120 82),(R u98 Z2158 98),Z3595⟩,⟨Z460,(R u82 Z1328 82),Z2377,Z3873⟩,⟨Z707,Z1548,Z2761,(R Z4032 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),Z3222,Z4153⟩⟩,⟨⟨(R u69 Z281 69),Z1189,Z2241,Z3644⟩,⟨(R (R (R Z559 u67 67) u73 73) u91 91),Z1406,Z2488,Z3909⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u55 55) u64 64),Z4051⟩,⟨(R (R (R Z967 u67 67) u81 81) u91 91),(R (R Z2009 u111 111) u119 119),Z3325,(R (R (R Z967 u67 67) u81 81) u91 91)⟩⟩,⟨⟨Z334,Z1216,(R (R Z2300 u47 47) u61 61),Z3756⟩,⟨Z607,Z1478,Z2623,Z3936⟩,⟨Z785,Z1799,Z2977,Z4074⟩,⟨(R u82 Z1009 82),Z2044,Z3451,(R u82 Z1009 82)⟩⟩,⟨⟨Z398,(R (R (R Z1285 u73 73) u81 81) u91 91),Z2345,Z3803⟩,⟨(R u69 Z646 69),Z1516,Z2700,Z3969⟩,⟨Z807,Z1866,(R u59 Z3075 59),(R Z4131 u124 124)⟩,⟨(R u69 Z1065 69),(R Z2088 u43 43),Z3524,(R u69 Z1065 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
