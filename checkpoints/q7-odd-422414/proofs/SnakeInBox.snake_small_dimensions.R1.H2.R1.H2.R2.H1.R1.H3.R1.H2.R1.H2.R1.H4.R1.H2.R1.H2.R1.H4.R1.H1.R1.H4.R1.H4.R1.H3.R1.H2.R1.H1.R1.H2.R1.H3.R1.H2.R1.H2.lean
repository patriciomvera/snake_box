import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (lf 155655) (lf 8929061901273753084066) (lf 14564384969) (lf 3227987)) (node (lf 5570224147) (lf 68723570810909) (lf 128108608643239) (lf 868380)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 132507057856689) (lf 12482797626)) (node (lf 7315234859) (lf 1728595) (lf 1990875) (lf 136355548954736))) (node (node (lf 13355835527) (lf 9002857885867424759956) (lf 14832853147) (lf 3342709)) (node (lf 14228553877) (lf 581699) (lf 136905372803303) (lf 16241279006)) (node (lf 56628003266567) (lf 113263389532298) (lf 16443662563) (lf 16643981379)) (node (lf 4058562945784431853606) (lf 133604958691475) (lf 974911) (lf 4058562945784431853606))) (node (node (lf 11476787339) (lf 31339772813337) (lf 6376087639) (lf 15435874320)) (node (lf 48932092846089) (lf 56630687899719) (lf 59930564976683) (lf 16107462768)) (node (lf 1384489) (lf 15906611405) (lf 112434676557187076642734132) (lf 131955757547606)) (node (lf 26941189365777) (lf 14832836821) (lf 3227941) (lf 26941189365777))) (node (node (lf 43433863553039) (lf 279256166205636650) (lf 126459139874978) (lf 15435874328)) (node (lf 119857170497674) (lf 963883583378350214) (lf 7584211047) (lf 11677810734)) (node (lf 58827831877675) (lf 113813011087502) (lf 7986798647) (lf 16241279077)) (node (lf 32439150206995) (lf 119311441748167) (lf 3178821) (lf 32439150206995)))) (node (node (node (lf 1335431) (lf 3825639475) (lf 16711885001) (lf 3293533)) (node (lf 10403111059) (lf 12685107373) (lf 127558852821158) (lf 1015836)) (node (lf 1482921) (lf 58829979639883) (lf 132506990543024) (lf 12483076154)) (node (lf 12684992683) (lf 63228026200147) (lf 70926889361469) (lf 16644014200))) (node (node (lf 13745036271623) (lf 4353710855362368028694) (lf 990912328639266970) (lf 3277185)) (node (lf 30238650343447) (lf 696393) (lf 136904835915945) (lf 11678277678)) (node (lf 100617059377319) (lf 5436448843) (lf 134706483585203) (lf 13825253454)) (node (lf 4058562945234340462606) (lf 981902380739747986) (lf 576525630872207422) (lf 4058562945234340462606))) (node (node (lf 13624500363) (lf 66524279119897) (lf 6376054815) (lf 16643981328)) (node (lf 396347555212083208) (lf 56630151012359) (lf 495455339819909162) (lf 16644333688)) (node (lf 7046766631) (lf 44535523139655) (lf 136905641074869) (lf 15369715802)) (node (lf 62125695639569) (lf 14832803989) (lf 3162407) (lf 62125695639569))) (node (node (lf 95667109314694) (lf 103916399648939) (lf 893029) (lf 16643981336)) (node (lf 270231922305826828) (lf 5436416071) (lf 7449960527) (lf 11677958190)) (node (lf 58827831861259) (lf 62127843434513) (lf 4722911483303528562776) (lf 1015909)) (node (lf 63225878437907) (lf 118761685926086) (lf 3293509) (lf 63225878437907)))) (node (node (node (lf 89070240874630) (lf 7852171285) (lf 423388948615282762) (lf 3211625)) (node (lf 14161240211) (lf 4228341791) (lf 127008761233574) (lf 12482723870)) (node (lf 1876149) (lf 99739700883462732043010058) (lf 65428794531891) (lf 131953878499386)) (node (lf 11879686285) (lf 102157552558725185994768402) (lf 576529479028670524) (lf 11879686285))) (node (node (lf 2885787659) (lf 101717107859607) (lf 51133398229021) (lf 245776)) (node (lf 118209782145171) (lf 1876169) (lf 136904835670185) (lf 13825064995)) (node (lf 127005875314855) (lf 5436448781) (lf 1099011914909499570) (lf 131955220676686)) (node (lf 96218744414351) (lf 5973385299) (lf 1729453183732744304) (lf 96218744414351))) (node (node (lf 24740957921293) (lf 136901614297269) (lf 1810641) (lf 1335320)) (node (lf 32437673631771) (lf 127007486189767) (lf 68726792478797) (lf 102266258800686)) (node (lf 15637749927) (lf 4058707078016750108686) (lf 8121147507) (lf 133055537627226)) (node (lf 132503030849705) (lf 52232775721031) (lf 3244331) (lf 132503030849705))) (node (node (lf 44531361882121) (lf 12550824107) (lf 1941733) (lf 11677319196)) (node (lf 319523) (lf 5436416009) (lf 7449731119) (lf 119858981978166)) (node (lf 102815948431499) (lf 14027448525) (lf 4722911483302723125304) (lf 133056342933606)) (node (lf 100617462112403) (lf 118211594469526) (lf 3244363) (lf 100617462112403)))) (node (node (node (lf 4765048839) (lf 12685090997) (lf 121510733439179) (lf 3309933)) (node (lf 15944596496403) (lf 1548473) (lf 62129454243881) (lf 1875998)) (node (lf 56628003282983) (lf 113813212455051) (lf 531488535422451794) (lf 13825065027)) (node (lf 8707709976289488486540) (lf 133605092925651) (lf 1056863) (lf 8707709976289488486540))) (node (node (lf 9597722763) (lf 101167352135830) (lf 12839492372788973043788) (lf 12482723856)) (node (lf 117659959222418) (lf 125358554317000) (lf 61030211084363) (lf 15436374118)) (node (lf 127005875298439) (lf 14832738507) (lf 68727329415221) (lf 119861129461846)) (node (lf 96768768688270) (lf 4280059004650550607892) (lf 3326211) (lf 96768768688270))) (node (node (lf 1171471) (lf 16711622837) (lf 63229100089443) (lf 13825064984)) (node (lf 50031738740763) (lf 127008023109831) (lf 131957302001868) (lf 119858445107246)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 7986896999) (lf 868453)) (node (lf 1080961229026328744) (lf 4353854988144777773078) (lf 3326259) (lf 1080961229026328744))) (node (node (lf 360314359609671688) (lf 33539064504349) (lf 4353927054535982596134) (lf 14362001436)) (node (lf 1368227) (lf 15638012103) (lf 4722875450107926216752) (lf 131953610063926)) (node (lf 837764100167843978) (lf 16174948559) (lf 136905574121688) (lf 16241279082)) (node (lf 102816619585683) (lf 66526426882073) (lf 3211601) (lf 102816619585683))))) (node (node (node (node (lf 9518817198302440800262) (lf 8929043885775664726162) (lf 16711885015) (lf 3277139)) (node (lf 5570453523) (lf 68723570745373) (lf 128108608413863) (lf 16107044892)) (node (lf 1417379) (lf 1663051) (lf 132506789224625) (lf 113262180548666)) (node (lf 4094042157) (lf 50033618231379) (lf 1990843) (lf 16107143280))) (node (node (lf 11208417415) (lf 1499191) (lf 14698569931) (lf 3252619)) (node (lf 1237015) (lf 614467) (lf 132506789404873) (lf 16643981342)) (node (lf 56628540137479) (lf 119860459298954) (lf 16443662547) (lf 1015875)) (node (lf 4058499894839557275662) (lf 133605361377491) (lf 909407) (lf 4058499894839557275662))) (node (node (lf 13624270987) (lf 31339772715033) (lf 6376087631) (lf 868368)) (node (lf 252215324504653832) (lf 47833655336967) (lf 58830516477995) (lf 16241279011)) (node (lf 3288670247) (lf 14832738445) (lf 136905641320661) (lf 133055269191766)) (node (lf 26941189333009) (lf 16443449557) (lf 3260709) (lf 26941189333009))) (node (node (lf 43433863667727) (lf 279256166205636634) (lf 133056209641634) (lf 868376)) (node (lf 119859250946194) (lf 1035941177416278150) (lf 7584211023) (lf 131953073193006)) (node (lf 32438747488267) (lf 1712209) (lf 7986667575) (lf 16242221170)) (node (lf 32439284424723) (lf 119311441748119) (lf 3195205) (lf 32439284424723)))) (node (node (node (lf 1204363) (lf 4094074931) (lf 1117012018962530504) (lf 3318163)) (node (lf 12013723795) (lf 103916332548268) (lf 1044962122311188646) (lf 1335326)) (node (lf 1876137) (lf 50033081278475) (lf 132506722107568) (lf 15369453626)) (node (lf 11611234445) (lf 63228026216531) (lf 576529479565672540) (lf 11611234445))) (node (node (lf 22541666230281) (lf 4353710854812276670486) (lf 1810525) (lf 3309953)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 136905372803273) (lf 12215148598)) (node (lf 96218610196615) (lf 6241755211) (lf 16309313747) (lf 15369617486)) (node (lf 97318524510375) (lf 1089988771796639890) (lf 8658067577) (lf 97318524510375))) (node (node (lf 7453250302387237781643) (lf 66524279021593) (lf 6375989279) (lf 1015824)) (node (lf 1269787) (lf 56630687883271) (lf 495454789460115498) (lf 1015843)) (node (lf 3825606697) (lf 4058707078566841499718) (lf 1117027414004498644) (lf 126458467762266)) (node (lf 11879702701) (lf 9003002018649834406036) (lf 3211559) (lf 11879702701))) (node (node (lf 113259295359110) (lf 12685107379) (lf 958565) (lf 1015832)) (node (lf 414347110381682700) (lf 7047028807) (lf 7449960495) (lf 102266795671606)) (node (lf 90068884478223274941366282) (lf 62127843418129) (lf 4722911483303528562744) (lf 1876092)) (node (lf 92487031301390908245950482) (lf 972895731106496662) (lf 3342661) (lf 92487031301390908245950482)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 423388948615282714) (lf 3342697)) (node (lf 14161436819) (lf 4228309039) (lf 1908841) (lf 13825064990)) (node (lf 1026919682631073954) (lf 99740291179273090748661770) (lf 64329148555347) (lf 133053390143546)) (node (lf 15906250925) (lf 102158438002440724053245970) (lf 563013732344234044) (lf 15906250925))) (node (node (lf 5033287691) (lf 100617327796375) (lf 68725718605853) (lf 1335312)) (node (lf 118209782145159) (lf 1745101) (lf 8855486620552901755048) (lf 13825761358)) (node (lf 100617059360903) (lf 7315628109) (lf 2007157) (lf 133054732320846)) (node (lf 792729753094504590) (lf 6241820755) (lf 3162371) (lf 792729753094504590))) (node (node (lf 42333143965709) (lf 12416639145) (lf 1777873) (lf 11677319192)) (node (lf 50029859676187) (lf 113812943986823) (lf 110016382146554406048989228) (lf 11677491246)) (node (lf 12416589993) (lf 114912858300615) (lf 8121147495) (lf 136354072559706)) (node (lf 16174686383) (lf 52232641470487) (lf 3326251) (lf 16174686383))) (node (node (lf 44533509398537) (lf 12550758555) (lf 2007269) (lf 12214255644)) (node (lf 352291) (lf 5973286921) (lf 1974385) (lf 15369420854)) (node (lf 102816082649227) (lf 132505178595533) (lf 136905641238745) (lf 136354877866086)) (node (lf 133602945179827) (lf 1777753) (lf 3293515) (lf 133602945179827)))) (node (node (node (lf 2582715319200744800263) (lf 12416622741) (lf 14832853203) (lf 3342701)) (node (lf 29139004497941) (lf 1548465) (lf 66527500755017) (lf 15435874334)) (node (lf 56628540153895) (lf 120410282221707) (lf 531488535422451762) (lf 14362001475)) (node (lf 1433647) (lf 118211795902611) (lf 1056831) (lf 1433647))) (node (node (lf 10403029131) (lf 101167352037526) (lf 14832853205) (lf 13825064976)) (node (lf 117659959222406) (lf 1630279) (lf 61030211084331) (lf 868387)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 68727597867093) (lf 15369683030)) (node (lf 96768768655502) (lf 14564368595) (lf 3350935) (lf 96768768655502))) (node (node (lf 43431850270727) (lf 16711622825) (lf 106993846205060452603936802) (lf 14362001432)) (node (lf 120409073868947) (lf 118211393151111) (lf 131957302001836) (lf 11677769774)) (node (lf 1400875) (lf 936862535504150670) (lf 7986896983) (lf 1876074)) (node (lf 1466419) (lf 4353827965996922093590) (lf 3211577) (lf 1466419))) (node (node (lf 1204243) (lf 33539064438813) (lf 4353927054535982366758) (lf 14630469660)) (node (lf 1400995) (lf 13490512009) (lf 4722875450107926020144) (lf 133053121708086)) (node (lf 837765199679471754) (lf 16174948557) (lf 136905574121656) (lf 16643981418)) (node (lf 133603213631667) (lf 12691900403601495457864) (lf 3244369) (lf 133603213631667))))) (node (node (node (node (lf 1138823) (lf 8929061900174174208146) (lf 136903762043081) (lf 3342675)) (node (lf 3025491222364862709779) (lf 11658900734477227950124) (lf 127008828350631) (lf 16241279004)) (node (lf 1482915) (lf 50033081294923) (lf 132506990739664) (lf 117660227125306)) (node (lf 7315365933) (lf 63227757764691) (lf 1794235) (lf 136355683172466))) (node (node (lf 13355901063) (lf 31339772796967) (lf 14698569883) (lf 3187075)) (node (lf 17044108140563) (lf 680003) (lf 132506789404841) (lf 1015838)) (node (lf 88859811084653856798556166) (lf 119860593516682) (lf 16443662515) (lf 117661569302606)) (node (lf 4058562945784431853582) (lf 120410953375891) (lf 909375) (lf 4058562945784431853582))) (node (node (lf 11476885643) (lf 66524279136297) (lf 6376087583) (lf 16107044880)) (node (lf 396330512580509704) (lf 56630687948871) (lf 495455339820105802) (lf 16241680498)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 136905641320629) (lf 136353804124246)) (node (lf 62125695688721) (lf 14564368533) (lf 3309861) (lf 62125695688721))) (node (node (lf 113811198697611) (lf 279256166205571098) (lf 827491) (lf 16107044888)) (node (lf 119859250946186) (lf 1035945575462789254) (lf 7584210991) (lf 133052584837166)) (node (lf 58827831894059) (lf 44535523155985) (lf 2039929) (lf 16643981413)) (node (lf 63225878470707) (lf 119311441649815) (lf 3227973) (lf 63225878470707)))) (node (node (node (lf 1335435) (lf 3557187605) (lf 1794139) (lf 3162467)) (node (lf 14161207443) (lf 4228341815) (lf 1044962122311188646) (lf 11677319198)) (node (lf 1482925) (lf 58829174300683) (lf 1085497268139327664) (lf 126456320278586)) (node (lf 15906218155) (lf 50033618214931) (lf 576529479565672508) (lf 15906218155))) (node (node (lf 40133852274697) (lf 101717107957927) (lf 68725718605909) (lf 196624)) (node (lf 47832447000599) (lf 1679561) (lf 136905372803241) (lf 12482723875)) (node (lf 127005338443943) (lf 7315497035) (lf 16309313715) (lf 126457662455886)) (node (lf 97318524510351) (lf 1089990970819895442) (lf 8658067569) (lf 97318524510351))) (node (node (lf 1155085) (lf 11511308765289750364200) (lf 14832836817) (lf 229400)) (node (lf 17044376608787) (lf 98531217785703672605851654) (lf 1941613) (lf 1335420)) (node (lf 11879653543) (lf 4058707078566841499662) (lf 1103514964915290292) (lf 14630600794)) (node (lf 132503030849709) (lf 1761367) (lf 3260711) (lf 132503030849709))) (node (node (lf 113261375774858) (lf 12685107371) (lf 1876195) (lf 245788)) (node (lf 414364153013288980) (lf 5973352521) (lf 7449927759) (lf 113261912113206)) (node (lf 102816082665643) (lf 62127843385361) (lf 4722911483303528431672) (lf 15435907174)) (node (lf 92487031319405306755432466) (lf 118761685926038) (lf 3293511) (lf 92487031319405306755432466)))) (node (node (node (lf 2617319431) (lf 12685058227) (lf 423388948615217178) (lf 3244397)) (node (lf 7748434236364146507923) (lf 4228309023) (lf 66528037642343) (lf 14362001438)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 64329148424243) (lf 136351925076026)) (node (lf 12684992653) (lf 102158438020455122562727954) (lf 1056887) (lf 12684992653))) (node (node (lf 5033517067) (lf 828762948696850582) (lf 68725718556701) (lf 11677319184)) (node (lf 100065692762246) (lf 1876173) (lf 9150634525732254580904) (lf 14362632278)) (node (lf 127005875364007) (lf 7315496973) (lf 68727597867123) (lf 136353267253326)) (node (lf 96768768688294) (lf 7852433491) (lf 3187075) (lf 96768768688294))) (node (node (lf 11543879818) (lf 16711622839) (lf 14765719760) (lf 12214255640)) (node (lf 50029725442067) (lf 127008023060679) (lf 110016824881924623227781164) (lf 113261375242286)) (node (lf 15637815465) (lf 114912858267791) (lf 8121147479) (lf 14630748250)) (node (lf 16174686381) (lf 4353854988144777773126) (lf 3162419) (lf 16174686381))) (node (node (lf 216182128902242312) (lf 846779546229620890) (lf 1892455) (lf 12482723868)) (node (lf 417827) (lf 14027399367) (lf 70926084186161) (lf 126456051843126)) (node (lf 837765199746654370) (lf 14027448521) (lf 136905641107641) (lf 15436054630)) (node (lf 102816485367955) (lf 48934106603545) (lf 3342667) (lf 102816485367955)))) (node (node (node (lf 10134610055) (lf 16443187381) (lf 121510733439131) (lf 3285391)) (node (lf 46731190542357) (lf 1515697) (lf 66527500754985) (lf 868382)) (node (lf 30239724199943) (lf 120410416439435) (lf 531488535422320690) (lf 16107044931)) (node (lf 26941189349415) (lf 133605361361107) (lf 974959) (lf 26941189349415))) (node (node (lf 11476770955) (lf 100617260679318) (lf 14832853197) (lf 14362001424)) (node (lf 963870385950048390) (lf 47834058006599) (lf 59930565173323) (lf 1335402)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 68727597867061) (lf 126458199326806)) (node (lf 96218677297294) (lf 14832804051) (lf 3178789) (lf 96218677297294))) (node (node (lf 25840603766799) (lf 1116994424628740264) (lf 106994141352965631956762658) (lf 14630469656)) (node (lf 120409073868939) (lf 127007486173319) (lf 130307430383788) (lf 15369355310)) (node (lf 32438747504683) (lf 114363102478478) (lf 7986896951) (lf 16107044965)) (node (lf 32439284441139) (lf 4353854988144777674774) (lf 3277117) (lf 32439284441139))) (node (node (lf 3422724115) (lf 68723570860077) (lf 4353927053985891008550) (lf 1875996)) (node (lf 1466531) (lf 14564335817) (lf 4722875450107657584688) (lf 136351656640566)) (node (lf 1417261) (lf 16174948553) (lf 136905573990584) (lf 1015914)) (node (lf 133602945163411) (lf 14564384981) (lf 3293521) (lf 133602945163411))))) (node (node (node (node (lf 1204359) (lf 1482805) (lf 16711885013) (lf 3277145)) (node (lf 10134659219) (lf 12685107381) (lf 127558852821190) (lf 16643981340)) (node (lf 1417385) (lf 58829174317131) (lf 132506990739632) (lf 119859250413626)) (node (lf 11879686315) (lf 47834460741651) (lf 16242131130) (lf 16241361010))) (node (node (lf 13356032135) (lf 4353710855362368126998) (lf 14698504347) (lf 3219847)) (node (lf 17044108140551) (lf 811075) (lf 136904835915977) (lf 11677319203)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 134706483716307) (lf 119860592590926)) (node (lf 4058562945784431820814) (lf 133605092909203) (lf 778303) (lf 4058562945784431820814))) (node (node (lf 13624369291) (lf 66524279136281) (lf 6376054863) (lf 16241278992)) (node (lf 396347555212083220) (lf 47834057990151) (lf 495455339820105770) (lf 16643981347)) (node (lf 2751782921) (lf 1695823) (lf 134706483601589) (lf 14362312790)) (node (lf 62125695672337) (lf 16443482325) (lf 3326245) (lf 62125695672337))) (node (node (lf 113811198697607) (lf 279255615845777434) (lf 860261) (lf 16241279000)) (node (lf 33537050976269) (lf 1646665) (lf 7449960551) (lf 136351119769646)) (node (lf 58827026554891) (lf 44535523123217) (lf 66528440393833) (lf 16644874360)) (node (lf 63225610002451) (lf 118211661586583) (lf 3260741) (lf 63225610002451)))) (node (node (node (lf 1335443) (lf 7852171315) (lf 51133398278219) (lf 3228003)) (node (lf 12013756563) (lf 4228341807) (lf 127558852591782) (lf 12214255646)) (node (lf 1876141) (lf 58829979607051) (lf 1990771) (lf 12483117114)) (node (lf 12685025453) (lf 63228026183699) (lf 576529479565541436) (lf 12685025453))) (node (node (lf 1138699) (lf 101717107957911) (lf 51133398294557) (lf 229392)) (node (lf 47832447049751) (lf 1745097) (lf 132506789159081) (lf 12483584058)) (node (lf 100616656707719) (lf 6241787981) (lf 16309182643) (lf 13825294414)) (node (lf 97318524477583) (lf 1744981) (lf 8658034801) (lf 97318524477583))) (node (node (lf 15944059559947) (lf 12416639157) (lf 1810649) (lf 245784)) (node (lf 17044376608779) (lf 118211393167559) (lf 68727060930667) (lf 100067235512366)) (node (lf 12416524455) (lf 4058707078566841466894) (lf 1117027413064843444) (lf 131956025983066)) (node (lf 11879702697) (lf 48934106587207) (lf 3309863) (lf 11879702697))) (node (node (lf 113261375774854) (lf 12685107355) (lf 1908965) (lf 1335324)) (node (lf 414364153013288972) (lf 7047094345) (lf 7449927727) (lf 117659958689846)) (node (lf 96218878664843) (lf 12396716465226540220488) (lf 4464643554372395663416) (lf 131956831289446)) (node (lf 102816619602099) (lf 118761685827734) (lf 3162443) (lf 102816619602099)))) (node (node (node (lf 1543626759) (lf 16443154611) (lf 423388398255423514) (lf 3260781)) (node (lf 1220629) (lf 4228243487) (lf 62129454243913) (lf 14630469662)) (node (lf 30239724216359) (lf 120410416455883) (lf 63228563054643) (lf 12483264570)) (node (lf 15906349229) (lf 120410953392339) (lf 1056879) (lf 15906349229))) (node (node (lf 2730307288387953983499) (lf 101167352135846) (lf 68725718491165) (lf 12214255632)) (node (lf 117657878806662) (lf 1876181) (lf 9150666052578913616040) (lf 14631067738)) (node (lf 127005338427527) (lf 14027432139) (lf 68727329415253) (lf 13825441870)) (node (lf 792729753094504590) (lf 5704933397) (lf 3227907) (lf 792729753094504590))) (node (node (lf 13691363466) (lf 136901614297257) (lf 1859683) (lf 12482723864)) (node (lf 50031738724379) (lf 118210990497927) (lf 132507057627309) (lf 117659421818926)) (node (lf 15637881001) (lf 113813078204559) (lf 8121147447) (lf 15436914790)) (node (lf 16174686377) (lf 3468384250458863616022) (lf 3277107) (lf 16174686377))) (node (node (lf 360314359609671692) (lf 1548349) (lf 4353927054535982596166) (lf 13825064988)) (node (lf 811043) (lf 14564270279) (lf 4722875450107926216784) (lf 12214681654)) (node (lf 783720904639398026) (lf 132505178595529) (lf 136904835801273) (lf 16107044970)) (node (lf 133602810945683) (lf 48934106505241) (lf 3178833) (lf 133602810945683)))) (node (node (node (lf 11208351879) (lf 16443220149) (lf 14832853195) (lf 3309941)) (node (lf 14228299922) (lf 12617973936) (lf 108807751488355205353373736) (lf 16107044894)) (node (lf 56628540203047) (lf 119860593524939) (lf 531487984525656114) (lf 16241279043)) (node (lf 61026049810471) (lf 120410819158163) (lf 974943) (lf 61026049810471))) (node (node (lf 10403045515) (lf 1515577) (lf 121510666338508) (lf 14630469648)) (node (lf 31337759285257) (lf 56630151028807) (lf 59930565173291) (lf 16107044899)) (node (lf 8486322021408760414342) (lf 15906513101) (lf 112434528969722038816768052) (lf 14362165334)) (node (lf 1450033) (lf 16443416787) (lf 3195173) (lf 1450033))) (node (node (lf 43432789811215) (lf 1531963) (lf 106994141370980030466244642) (lf 1875992)) (node (lf 102264984453258) (lf 127008023044231) (lf 7584211051) (lf 126455514972206)) (node (lf 58827026571307) (lf 114363102445710) (lf 7986798679) (lf 16108003440)) (node (lf 63225610018867) (lf 4353854987594686316566) (lf 3350935) (lf 63225610018867))) (node (node (lf 5570207763) (lf 68723570860061) (lf 128108608643271) (lf 15435874332)) (node (lf 1859747) (lf 15638077641) (lf 132507057856721) (lf 12214829110)) (node (lf 3020251149) (lf 1080978823360118984) (lf 136904768684216) (lf 133057014022256)) (node (lf 6863008549520194945170) (lf 136903762043093) (lf 3162451) (lf 6863008549520194945170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb23c5c3a307d1 0xae23c6c4e109c6 0xbd41ae478f85fa 0xaec1f4479186c2) (w 0x1e562a984768f27 0x1e5e3b784e50dbd 0x1e5c27084ef0dc5 0x1e6602e81a48f2f)) (q (w 0x15a23cdc04100d1 0x16a23cec4950aa6 0x45423c479f89c2 0x54425b47a1846e) (w 0x1e9600e835e8f47 0x1e9e1af83370f1d 0x8f23d4c23f0ad9 0x15a23d5c47d022a))) (q (q (w 0x1cf23d6c4870926 0x1dba3d7c5530aaa 0x1d123d8c4df09ce 0x1ebe3d787730abe) (w 0x1ece37385550dad 0x1ed62aa85630df9 0x1ed43a285570ddd 0x1e9e3d383608f6b)) (q (w 0x1ede2a985570de9 0x1edc37e85610ee5 0x1dbc09886f88f6f 0x1eee0b281a48f73) (w 0x1ef639c82d90e95 0x7ac2de86250ba9 0x120c25a45d58202 0xc641ac47bf85f2)))) (q (q (q (w 0x1f0e10e854e8f83 0x1f16285833f0a0d 0x1f1e17a82fd07dd 0x139c3e4c49508f5) (w 0x12542b847cb8aa6 0x1f3e10981fe8f9b 0x12223e8c4a10a0d 0x1ad400847d3826a)) (q (w 0x1f5e22086968fab 0x423ecc28d0d21 0x1b3400846b78d6e 0x1abe35780108fb7) (w 0x171c15585bb0bd5 0x1f7e1ba82b88fbb 0x1f7a3f0c2d906b1 0x4d40da47df887a))) (q (q (w 0x38a3f2c1d30fc7 0xae2071c0e50016 0x11243a340e586e2 0x112439247e78d4a) (w 0x111c34a47e98d26 0x98a3f4c7e90896 0x15543c447eb83b6 0x79411547ed8e8e)) (q (w 0x1cd42ab86ec8fdf 0x1a3c2b186948fe3 0x1aae35580108fe7 0x8f23fac16f0371) (w 0x72c08947f7826a 0x1dac36686e90ff3 0x1fec0e786e88ff7 0x1cec35a81128ff7))))) (q (q (q (q (w 0x1ff62f082aa8d6b 0x1b363b586cd0225 0x1ffe38285550e29 0x200634a85550d45) (w 0x200e34785570d45 0x16ee08085bb0b8d 0xfb22e3c1cf0ff1 0x3f411e47f9874a)) (q (w 0x74c14f480581f2 0x20262d586a4900f 0x104a405c2d906bd 0x74c373480d8716) (w 0x203e2d685ab0f02 0x204637481d30f05 0x204e3a084a10e79 0x2056350838b0d2d))) (q (q (w 0x205e09684a5091d 0x206633585ad0cc9 0x206e34684490dad 0xd7c1ac804300d1) (w 0x1a64224873a903b 0x20861ee86d6903f 0xce421e80e30095 0x1a3414886d09047)) (q (w 0xa5c1478690904b 0x112c3464825904a 0x1f5c34a48278daa 0x112422287388faf) (w 0x137c34e47d78fae 0x4d424748298d3e 0x20b609a81bc9057 0xd7c1ae82e50092)))) (q (q (q (w 0x13a434e482f80ca 0x160c40a48318d26 0x6340da48158b0a 0x20ce1bc81cd0a12) (w 0x20d635184450ea5 0x20de351844b0e69 0x20e635184490e89 0x42354c6a90021)) (q (w 0x1acc0084805900a 0x1a8422c869c8d67 0x20f614b81a69077 0x141241fc1cd0f89) (w 0x3e409e484189ae 0x141c17f84b4827b 0x13843bb48438a12 0x1494102484589ce))) (q (q (w 0x73c0dd4847842e 0x15643a148498252 0x34433f484b8abe 0x15ea426c70d0d36) (w 0x142a427c46f08e6 0x1b8a428c2fd0602 0x1b82429c77709d6 0x214e42984e509be)) (q (w 0x8a242ac5350ad9 0xb741af4857815a 0x9fc0b2826490b3 0x41c086825c90b7) (w 0x217e1fc856c90bb 0x1372430c4cf098d 0x55c2858507067e 0x125427b48638216)))))) (q (q (q (q (q (w 0x1d2a433c4cf10cb 0x162a434c6f1023e 0x11c426e486b899e 0x168c2cc886690db) (w 0x21c613f826490df 0x6a2439c27f0b21 0x169c2d1887582ca 0x21e631285b290ef)) (q (w 0x21ee08080030b7a 0x15aa0b3c15f02ce 0x14d4351487d8926 0x2206054822890ff) (w 0x169c28e83d3044d 0x220e0df81a687a7 0x1a92442c2770b19 0x9fc2c7487f90fe))) (q (q (w 0x16d42d98002910f 0x16d617a82e48b67 0x1642444c5350b1d 0x941af488b899e) (w 0x223e29a851c911b 0x16d61b085b506b9 0xa7a448c18702f1 0x22560eb88938516)) (q (w 0x1b9a44bc1070212 0x15b244cc71502ca 0xddc15c489b848e 0x227e08f81a8913b) (w 0xf4a450c27f0cf5 0x71427e48a38a6a 0x229e0e281a4914b 0x89a454c11f034d)))) (q (q (q (w 0x22b612388ab8152 0x22b2457c1d30d3d 0x47c43b48b183ca 0x6240c781b890ef) (w 0x22d60a681b89167 0xa7a45bc1650991 0xddc1af48b984a6 0x17fe31285fe9177)) (q (w 0x18942f748bd8bc2 0x22fe05682268bdf 0x1f7a460c5350e6d 0xde422a47df8876) (w 0x231624985709187 0x56617d82f902b1 0xbee2cf85990f99 0xae2463c15b0991))) (q (q (w 0xfc41f682cf07fa 0xfb417b82e29193 0xb3c1f748cb87e2 0xd4c1f748cd8802) (w 0xae41dd83bd08aa 0x13ea467c8cd1192 0x53c11c48d1899e 0xb641b048d3827a)) (q (w 0x235e21e82b891ab 0x23661fe843b08a9 0xae246dc4950ad5 0x1f1c1f688dd8782) (w 0xb3c1ac48df867a 0x14240aa84b491c3 0x169c43848e38a0a 0xff420082b890e3))))) (q (q (q (q (w 0x239e16d83f091cb 0xae2474c3790a11 0x23941f548eb8812 0x23b6266858a87d7) (w 0xfae19c841907d5 0x1532477c3bd0571 0x23c62bc857f043a 0x235a438c16510e1)) (q (w 0x14d42b548f38876 0x23de08f847891eb 0x13e247cc49308f5 0x55c25948fb892a) (w 0x13da47ec5790afa 0xdd407248ff899e 0x24061bc835881cb 0x42469c8d30479))) (q (q (w 0x110c3a446518ca2 0x21e42f049038e56 0xa42f0c2ab0006 0x32404e8099005a) (w 0x78c43d4879818e 0x87c2a7490583ba 0x24261be82b8920f 0x8fc2cf85990ae1)) (q (w 0x1f74080490b892a 0x24361b484fa8fbb 0x1b5a487c5330b1d 0x1b62488c6d5088e) (w 0xb92489c6d70882 0x10cc2c8415982b2 0x11862368460922b 0x171a48bc2f705c1)))) (q (q (q (w 0x7c411c4919849e 0x12da2e3c5c71232 0x124417c815704aa 0x246609a8489046e) (w 0x32248dc5510b51 0x178248ec02b0496 0x99248fc3050616 0x100c1f6492181a2)) (q (w 0x13761a084dc9247 0x249626f84cf0989 0x1052493c4a10a15 0xe0c2f0492981b2) (w 0x101c475492b871a 0x24261bd890891d7 0x24b618480d30829 0x142c282819309b9))) (q (q (w 0x24c616c83f0925f 0x207245ac8b50379 0xd72499c35f003e 0x16a249ac047007e) (w 0x154c2d4493789e2 0xd4249cc7970dbe 0x122249dc63500be 0x11da49ec131094a)) (q (w 0xb141ee493f8926 0x17ae2f582aa9283 0x1b8a4a1c2950d9d 0x12543ca49458f3a) (w 0x22ae14a88aa928f 0x15c24a4c4ff0af1 0x10cc338494b848e 0x25164a286de929b))))))) (q (q (q (q (q (q (w 0x19c24a7c2c50695 0x35c131495184fe 0x2556338895384fe 0xfb24abc36309ed) (w 0xd624acc3e9004a 0x15aa4adc35d0042 0xde44ad495d847e 0x25864a6892892bf)) (q (w 0x258e4ac82e307d1 0xb924b2c5330b15 0x16a24b3c35912b6 0x124c27b49698abe) (w 0x25b620188fc92d7 0x16a24b7c40308a9 0x8c09e4971904a 0xf724b9c2370472))) (q (q (w 0x7ec36749758156 0x15fa4bbc825052a 0x364209497992d6 0x25f61df88fc92f7) (w 0x11524bfc2c507a9 0x25f24c0c341067e 0x8e24bec2b911d6 0x53c2bf4983811a)) (q (w 0x12224c2c4a90912 0x179415549878262 0x26264b584868bcb 0x121c244802705c1) (w 0x263616e84909317 0x1e8e24387a30921 0x11524c7c4a10af1 0xc0c4b3495792ae)))) (q (q (q (w 0x264e12a823a9323 0x16a24cac0d904cd 0x54425949978f2e 0xaaa4cdc57f1333) (w 0x11142d445e98bd2 0x154c2d78568933b 0x52424f499f892a 0x1b5a0a4c47708fa)) (q (w 0x100c4b149a192d2 0x269602f834c9347 0xd3a49fc93f0a09 0x22f415549a780be) (w 0x26a61628476917b 0x1a324d5c0d70829 0xff44b1497792ee 0x1a32488c911135b))) (q (q (w 0x9dc14f49439286 0x26c616c83e8935f 0x16a24d9c4a10a09 0xfcc4a249b58b5a) (w 0x26e60698412936f 0x15f24ddc05f0c69 0x3fc23049bd84aa 0x81607e820488c3)) (q (w 0x152a09dc0f90275 0x11cc2a6454b88e6 0x118e07f84628a9b 0x5d2101c0fd0405) (w 0x3ec0bc417581f6 0x5de07d817682f3 0x1efa09fc0f9027d 0x3f410047bf88de))))) (q (q (q (q (w 0x7fe07e81fe8403 0x153a3e1c4730f85 0x3ec0bd454f88e6 0x12ce23784b282f7) (w 0x136225bc46f096d 0x11c426d44d988e2 0x12d623784b489b7 0x211a3e7c0fd0f9d)) (q (w 0x3ec448484781fa 0x241e1e389069123 0xc520b5c0f302d5 0xa8c18943158546) (w 0xc4615183108627 0x150224fc467093d 0x11ac29f454188d6 0x7b607a81ec8a7f))) (q (q (w 0x13520f5c0f503d5 0x11a426944d588d2 0xe56152839489a7 0xe4a1c8c2a50721) (w 0x3c40934393854a 0x4960788124824f 0x1172166c2a10599 0x3dc22d445d81ee)) (q (w 0x117e07b845e88b7 0xf4a2eac0f50ba9 0x155445143d38aba 0x171e00785c69147) (w 0x22b2146c28d0455 0x3cc0b348ad852a 0x26fe14a822682cf 0x248248fc2a3123d)))) (q (q (q (w 0xa9449549218522 0x270627084f69257 0x16a24d3c44b134d 0x206c41049c38ac6) (w 0x16e62dc80029043 0x402001c5b70005 0x16fc08045b78b7a 0x16fe2e081008b7b)) (q (w 0x4022e0c5c30201 0x178c15541018b8a 0xaae2f382aa8b87 0x16c22e2c6290b61) (w 0x189430645b18c56 0x172631285c88bc7 0x170a2dec6270b79 0x188c30745c38c4e))) (q (q (w 0x180631186008bcf 0x16fa001c6230005 0x188c2f245bf8c46 0x173630e85cc8bcb) (w 0x1702306c61d0c2d 0x187415545c18c3a 0x17b630585ec8557 0x17f22f9c60b0be5)) (q (w 0x182c30445fd8c16 0x17a630585e88c13 0x17622e9c5df0ba5 0x177c2dc45d98bbe) (w 0x3e607c80108b73 0x42082c1050021 0x3ec00840ff81fe 0x3f607e801081f7)))))) (q (q (q (q (q (w 0x42081c1030021 0x1ae400845df8d16 0x183e36280108c17 0x4230bc6c10021) (w 0x1b24008461d8cde 0x189635e80108c47 0x44a008c6330021 0x3408940098012)) (q (w 0x3e0078112801b 0x116a089c2a708b9 0xa9c22f445b854e 0x44e2328112854f) (w 0xa9a22dc46508b5 0x11b423142a788ca 0x117e0a887be88bb 0x216a231c473120d))) (q (q (w 0x1114494428f851e 0xd0e1a188228c4f 0x22b2314c005105d 0x1104406462b8aae) (w 0x19be19c84548c67 0x253a345c2bb06b1 0x133c37446b98612 0x1b84273849509ee)) (q (w 0x1ae627386b88d7b 0x1b8c4be86bd0dcd 0xde435c86d48d7b 0x12d428546c186c6) (w 0x1b164368193020e 0x76c4aa46c991c6 0x208e11787ce8f7f 0x14c436c89770f7d)))) (q (q (q (w 0x11842c186d10dd2 0x20be2c188248f7f 0x1b5c48986c11271 0x1ba42d586df0db2) (w 0x219c371485b88aa 0x20bc42d89631186 0x1b9c22a85ab06c6 0xf0c2a183c70dd2)) (q (w 0xae436f84e70f7e 0x1af23dfc6e10dba 0xe6436b86e10d82 0xd8c36f86dd0572) (w 0x216e2d586e88d7b 0x216c37386c112f9 0x1b6436f84550d7a 0x1b5c1dd83bd0dc2))) (q (q (w 0xae43df83991226 0x3f235ec5810dba 0x1a323dfc00d0012 0x11143464867933a) (w 0x1b642738866920f 0x1b7c2a9882f0dc2 0x24a627385a890cf 0x219c373494f8dc2)) (q (w 0x1b54184841090cf 0xd0414e850892fb 0x23f42be837b08aa 0x271635e899d8dba) (w 0x100c36b891312d1 0x1b7c2738867138a 0x1422433c82f0dc2 0x255436849698682))))) (q (q (q (q (w 0x14c42c181db0dd2 0x216c4ce86e692ab 0x1b524cec6bd10ce 0x207421986270612) (w 0x1b8c1bd86710d1a 0x160c37486d10b5a 0x100c1d4800705ca 0x255442d86e7133a)) (q (w 0xacc230882f10ce 0x219e37086d90d7a 0x255621588870ce1 0x110c49c499d8dd2) (w 0x11541bd83710daa 0x160c41786d1133a 0x24e637385330d7a 0x1f724cec37b1289))) (q (q (w 0x10b424ec49b093a 0x16342c5856904fa 0x26dc47184cd0aa6 0x153c3688207133a) (w 0x24e41f985830dd2 0x1b4c36d86dd0dce 0xc9c15986df0d4e 0x219c29986d90d7a)) (q (w 0x110c35c86d6885b 0xd8c1b886d512c6 0x1af436f895508aa 0x1ba429986e10db2) (w 0x1af62c186d110ce 0x1b5c489855f12e1 0x10b42c186bd0806 0x148c37086df09ce)))) (q (q (q (w 0x216c373442d90ce 0x216e496868c8d7b 0x99420a84c10b25 0x364219827f1273) (w 0x160c368868d0ce2 0x166429986e10dd2 0x1b64433842d0b36 0xc5c4b3442d8b02)) (q (w 0x255605789be90cf 0x16a24b8c4e90b51 0x10c191499d90a6 0x27161af8359136f) (w 0xd2a4e3c9b10da9 0x21b24e4c3e90576 0x272e282850b0326 0x273637089250dc5))) (q (q (w 0xe761ce83991225 0x19c24e7c4571249 0xc24368842b1356 0x245613f891493a3) (w 0x19c24e9c9710dc1 0x1b8c26789d5922a 0x160436c86d113af 0x276637085830dd2)) (q (w 0x19c434684330c4d 0x27763d985a893b7 0x27224efc543131d 0x20bc4ef89dd0732) (w 0x16a24e4c45506c6 0xff447587b3105e 0xc244e889d91392 0x10b437086d509d2)))))))) (q (q (q (q (q (q (q (w 0x1b642c186dd0572 0x222c37149c98b02 0x276637089d184fe 0x14c24f0c4b90b21) (w 0x272c417847f0fd6 0xc0c4ec83791202 0x9fc1de83c70856 0x105433880d70dd2)) (q (w 0x1fae215867101ae 0x1b843f588c313ad 0x12e44ea47eb8dd2 0x1ecc41785a913b6) (w 0x27243f583fd11d6 0x1b7415c842d0dc2 0x1b642c186d10dd2 0xff44e347eb8b02))) (q (q (w 0x1fac1ce89130886 0xae421685810db2 0x1ecc4e9439d8dba 0x1fae219892c8f67) (w 0x26ee1b189bb0699 0x216e215885b0ce1 0xdc419c87e113b9 0x275604683a89393)) (q (w 0x1b524d2c3691349 0x276618183090fc2 0x1aa24eec5570b51 0x278e006800f0012) (w 0xc2436a89e11391 0x1054338827f0856 0x10b433880d70856 0x1b4437486e1073a)))) (q (q (q (w 0x275a417c82f0b06 0x1ba4370839d06f6 0x102a4e4c5830da2 0xacc21686e113b2) (w 0x20bc4e48455073a 0xe744b0868c873b 0xe762c186d10dd2 0x9fc49084c10b21)) (q (w 0x2586250892e905f 0x19c24ebc4cf1229 0x1b74215896113a2 0x19c24e8c6e10dd2) (w 0x2ac1eb840f105e 0xfcc32986d70d1a 0xd6415d89d108aa 0xc0c18489d90daa))) (q (q (w 0x27244ed86e90dc2 0x160c37486d1073a 0x8fc4d7439d885a 0x2c405986a887af) (w 0x20be0a68236881f 0xe761ce85810db1 0x1b624e4c3a707e1 0xb7c1f849d1920e)) (q (w 0xe742c089d093b3 0x276e20389de873b 0x16b42d586e30dce 0x10b436e82b90dd2) (w 0x14cc49c49e1873a 0x364219827f0af6 0x1f143468671053a 0x16ac37186e70942))))) (q (q (q (q (w 0x1ba436886d90b5a 0x166c4f085830b02 0x1b84216839d0b32 0x279622c8518873b) (w 0x105448fc38f123d 0x1b024f3c4430826 0x1b061bc86d50886 0x1b824f4c8ed11c5)) (q (w 0x26e434649eb90d6 0x244c22189c69373 0x145420949138db2 0x1b3c2ae85a8938f) (w 0x96412d89e293db 0x27ac37149ef8dba 0x1b9437385350856 0x1b824f8c6e9073a))) (q (q (w 0x14d42a8838b13ca 0x1b7c1ce86e50dce 0x137408384b493e7 0x27a24fac8e31396) (w 0x27cc36b896306f2 0x1b641de83c10856 0x1b9437385350876 0x1b7415c86e9073a)) (q (w 0xde44be49e993e2 0x1b9421586d70716 0xfe4329497d873a 0x25f44e584930ad2) (w 0x10ec36c86d70dc2 0x1b9437385350aa2 0x1b7415c86e9073a 0x1fac346497d93e2)))) (q (q (q (w 0x25f44d886d50dc2 0x19c41de83c113d2 0xae4374843b0db2 0xde44fa497d8dba) (w 0x27c44be89131222 0xae421d83bd0782 0x35c20949118dba 0x267412a89429227)) (q (w 0x139c4d4497d8ab6 0x27a6172835e9353 0x259c1918043000a 0x116436089a90daa) (w 0x25f44c786df0dc2 0x10ec36c86d70ab6 0x124c2be839d0dca 0xf041e389110af2))) (q (q (w 0x254a360c6dd0572 0x35c13f858f138e 0x26a627184f692fb 0x133c4d483690c69) (w 0x23f44d886d50dc2 0x15e424986dd0dc6 0x11642738476938f 0x263c36f85590dc2)) (q (w 0x1b041f482bb138e 0xe7437286e9077a 0xf1c48885790926 0x1b0636e82b90782) (w 0x1b02488c2750b0d 0xae421d86d9120e 0x2ac1ec46c18dba 0x34c406490787f2)))))) (q (q (q (q (q (w 0x27c61c58906938f 0x27c24f9c98b0dbd 0x27c6329868d0aa2 0x3e24fac5351289) (w 0x138c2d449f7803e 0xc2406b841693f3 0x1a3421989c693f7 0x17a430c49c78ce2)) (q (w 0xe2c4bf461989a6 0x27f629a899e92ff 0x1b824ffc4cf0b19 0xc241a54a018612) (w 0x271c3744a0389d2 0x1b843f586e8940b 0x281e36a86710d1a 0x1ba429a843313d5))) (q (q (w 0x281c46186e30ce2 0x1b041ce86e50dce 0x282e2a889709413 0x1b8c26789510b19) (w 0x14d450586d51186 0x1b8436888250dd2 0x1b0450486d90b0a 0x25461ce86e50dce)) (q (w 0x1b62443c433110d 0x20945028a098b0a 0x248425d858c940b 0x19c4346827f0b52) (w 0x1b8436886e90a6a 0x28144f886d90b0a 0xae44a883fd0dae 0x1b9437385510dba)))) (q (q (q (w 0x11743d14951873a 0x28164e8895093e3 0x1b7c26784951381 0x209c46189b10dc6) (w 0x11541b1881b072e 0x282c1fe881a9417 0x254450286e10dd2 0x1b0436e82b90dce)) (q (w 0x28161bf845492a3 0x1b7415c84070d82 0x156436f4a0b92a2 0x283e250898a941b) (w 0xfb2508c38107d9 0x9544bc4a138462 0x1b8437484cf12f3 0x28561b185a51286))) (q (q (w 0x27b24bec43312f9 0x25e642984cf12f2 0x1b8c50a83630dc2 0x9544f64a15880e) (w 0x230c50a86e893db 0x11541ce86e5140e 0x1b7415c84070d82 0x12845064a0792a2)) (q (w 0x282c4f6857f0b52 0x209436a86e109d2 0x254436e82b9080e 0x1b642c2839d0dca) (w 0x25e437149ed940e 0x209437489ed1186 0x281c36c85850dc2 0xe74372845506c6))))) (q (q (q (q (w 0xae44a884070d82 0x9542bf49798dba 0x22424980b513db 0x1b7c1a984291382) (w 0x26c41f483ed12b2 0x1ba440d84cf072e 0x1b8c22a83630dc2 0x209c4e884071186)) (q (w 0xae4360895112f2 0x10cc20946c18dba 0xaec1f8495181a6 0x281e01083f092f3) (w 0x1b94373855113a5 0x278e36e89e29417 0x186a506c8bd0725 0x14d42c54a158b76))) (q (q (w 0xfa404683ac942f 0x18542694a1987de 0xb5425184868c2b 0x142417f85069437) (w 0xcc00b85b8943b 0xe54302834f0696 0x5e1ea83dd0102 0xe42019c33b0641)) (q (w 0xd2e28d85190106 0x13121c8c0b313b1 0xd2a195c3330656 0x14d44354333917a) (w 0x124417c84888697 0x22f616f83ee8c0b 0x8e24ecc2d70571 0xc044e54a1f811e)))) (q (q (q (w 0x44e2f181129443 0x11541be837b0d81 0xabc16a8a189447 0xab425189ca944b) (w 0xfa41c08950944f 0x160422a86d905ea 0x10fa514c39d0802 0x19c43468a290b02)) (q (w 0x282c1ce82ad055e 0x8da3d9c6e90f66 0xc241a64a0b83f6 0x16fc2e8816a9453) (w 0x28b62ac85a89457 0x4ea517c255053d 0x28c62448487004e 0x8f411d82130409))) (q (q (w 0x28d625582b89467 0x28de20283ff0571 0x262a51cc0b31179 0x153251dc48705ee) (w 0xf1c4784a3d842e 0x2906250898f147f 0x1e3e1e0833d0f1d 0x290e15784ab11e1)) (q (w 0x15f2522c4a711e1 0xe5c5094a478a9a 0x262c2bf84891462 0x1284521898511e2) (w 0xabc17f88f09493 0xacc4b588f09497 0x1b842678a4b0d82 0x1154371836309c6))))))) (q (q (q (q (q (q (w 0x1ba43d986dd1446 0x13b451686e49447 0x10f43608a450dbe 0x1ecc36c8a230876) (w 0x156c4e94a238dba 0x288c516c4030dae 0x8f2511c6e50f66 0x9442be4a4d83f2)) (q (w 0x294610f854c949f 0x12a4529c2570afd 0xabc15986c094ab 0xcdc19c896e94af) (w 0x12cc084854c94b3 0x25bc1b189a894b7 0x274c2ad86d710b6 0x124c25086e3099e))) (q (q (w 0x1b8437286dd11e2 0x1ba452b87b31446 0xb1450c86d690b7 0x133449f89d38576) (w 0x11644e68909098a 0x1ba442d86df0ab2 0x13a4372840d0dba 0x295c51186e10612)) (q (w 0x247e1c4891e90b7 0x25fa49fc025122d 0x28b442d49cd8ab2 0x142242dc7b30dca) (w 0x15145274a2386c6 0x26164c28a30945b 0x289a527c3e30471 0x10fc22a4a5d85fa)))) (q (q (q (w 0x295c206839d055a 0x216c1ce840905fe 0x1e2c4d04a5f8f66 0xbe42718a5f0db2) (w 0xe7420484a70dbe 0xa7a4d0c7b310b6 0x7ec4b94a5f8512 0x14cc4f586e894c3)) (q (w 0xe7420489a10af2 0x14324d0c7b310b6 0x12ac4e549eb853a 0x2684371890914c7) (w 0xe741568a570dba 0x1b623d9c7b310b6 0x16043d986e9129a 0xc0c34547b390b6))) (q (q (w 0x214c25086de8d17 0x15ea42dc6e109ce 0xb64243494d8a66 0xf561c583d49343) (w 0x29961ac82f712cd 0x1b7c533c45908ed 0x29a61ac87e10576 0x15f2533c2bb14cd)) (q (w 0x27bc4f18a6b8a92 0x1e941f74a6d83aa 0xefc15c47a585b6 0x12b4250813c94df) (w 0xabc1678a1894e3 0x29d6058893094e7 0x11da53bc5511339 0x7c09d4a798576))))) (q (q (q (q (w 0x29f60df84f894f7 0x187e2f4861f0a7d 0xd6246ec33911b9 0x2c41f64a7f85f2) (w 0xcec2824a81874e 0x2a161f083589507 0x298a44ec3731139 0x2382531c2b906ee)) (q (w 0x22c3e748e186ee 0xfb42be85310b06 0x2a260a9850a950f 0xb643f089b706bd) (w 0x2a2e16789c4936f 0xcec3624a8d855a 0x2a0e54189ca8d8b 0x272a362c6c511c5))) (q (q (w 0xab42c089c505f2 0xce44774a8f86ee 0x2a4625089a091df 0xd5e1f883570851) (w 0xeb24c6c1391319 0x2344d84a938776 0x24c254ac2d907de 0x1e8a54bc0910112)) (q (w 0x4ea54cc4870602 0xe2c1ec4a9b829a 0x2a7e2c186e4953b 0x189c36884110716) (w 0xfa2550c6d70d1a 0xf7a551c2cf074e 0x2ac54e4aa58576 0xaec4104aa78ab6)))) (q (q (q (w 0x1b5c1ac855b0156 0x1b744758403062e 0x2402554c68d07e6 0x27c2555c3030576) (w 0x238c4fa49f1855a 0x39420182d90dce 0x1b743d986d514ae 0x156c1ea49f587e6)) (q (w 0x251416c89f087ab 0x1b9c36e87b30daa 0x27c64998490928b 0x2ab61ac86c508ba) (w 0x251455688ed13e9 0x100447286e70a6a 0x1b5452b80e50806 0x10cc28786dd0f66))) (q (q (w 0xfcc33886e90db2 0x1b5c1c589b891db 0x1b6421988ed128b 0x23c2476c6710dd2) (w 0xd2c53486e70926 0x10cc37187970dc2 0x143c33886e90db2 0xce43f086df0ab2)) (q (w 0x3944768455087e 0x1ecc36a86dd14ae 0x1b8442d8a688f2f 0x1e5c28288e30926) (w 0xab43f086df0ab2 0x115421f83391302 0x1b7452b80e511da 0x26723cbc7b30daa)))))) (q (q (q (q (q (w 0x251242dc6d70ab6 0x19c436c84330f2e 0x253c36f47978dd2 0x1b9c18b85510fc2) (w 0x295c072840311ca 0x23b636e87b30daa 0x216a4a7ca770dcd 0x1b0242dc79711da)) (q (w 0x1b7452b80e51442 0x27d655486529373 0x216c4dc82ad0816 0x1b5452b80e511da) (w 0x216e3cb86dd0f66 0xb3c1ac841907d1 0x1b5452b80e511db 0x10f436086dd0f66))) (q (q (w 0x1b5c2ad89969373 0x295c07284551372 0x216c3d986d50dba 0x29144a749978f2e) (w 0x10f4360850f132e 0x295c072885b08aa 0x1e5c3d986d50dba 0x1b7c3db8928929f)) (q (w 0x103c3708a63144e 0xb3c1ac83eb063a 0x1ecc36a8a5701ca 0xfae21e86c10dba) (w 0x103e28786dd1485 0x1e5428c83cf0ad1 0x1b7c24984e708b2 0x14d43708a27125e)))) (q (q (q (w 0x1b5c2ad840f0dce 0x10f4360894f07d6 0x3943cb885b08aa 0x1b743d986d514ae) (w 0xc0c55043eb8dd2 0x115420082f706b2 0x39436c843f0866 0x1b743d986d514ae)) (q (w 0xe7415686710dd2 0x298a207c3eb0dca 0x103a3cac2ad0dba 0xfae1f586e50b02) (w 0xfcc20189cd0dad 0x128421686e50dbe 0x1b8c2d586e70956 0x24ea207c3eb0b5a))) (q (q (w 0x29b44e9868d1402 0x1b642cb8509081e 0x10b436f84ad0daa 0x16ac37384a10956) (w 0x1e5e1f585ad0dc6 0x19c41de89a31289 0x11544c0842b0572 0x10b43728797081e)) (q (w 0x1b6436e84a10956 0x1b9c2d686e30daa 0x27ca207c3eb0b56 0x1b5c372845d12fe) (w 0xfcc20484030a8a 0x27bc4f1857f0af6 0x103c28581d503ae 0x1b8c36a86d90b2a))))) (q (q (q (q (w 0xfac2d586e70b5a 0xafc4f3440f8dd2 0x10cc06989a70592 0x1a9c36d868d0ce2) (w 0x1b7c3cbc3eb0b2e 0xd8c36a86d90942 0x1b9c36e8909075e 0x278437286350b56)) (q (w 0x1b8c207837d06f6 0x1ece1f586e90b5a 0x1e5c36f845d1309 0x101c1d7857f04aa) (w 0x1b941f585ab0dce 0xdf44f086350f66 0x103c1b1890906f6 0x1b7437485ad0dc6))) (q (q (w 0x103e1f586d50db2 0x14123cbc2c5134d 0x1b5a3d9c2b90682 0xe743728403138e) (w 0xfac2d586e70812 0xd044d98a6490b7 0x216e42d86d89253 0x1e6c03489351221)) (q (w 0xce410b895b06ba 0xa7421f89e30afa 0x142414d8a6d03aa 0x1b8453389c49223) (w 0x10b437289111302 0x128425584ad0dbe 0x1b9c2cb85950926 0xde442d88c30b56)))) (q (q (q (w 0x1ba420785ad0dc6 0xa742bf442d87d6 0x16ac373842d0a16 0x16b4371837910b6) (w 0x103e1f5840f0dd2 0x121a146c1e50519 0xb1436f842d8942 0x1a3405588210576)) (q (w 0xe7436b865308ba 0x1b8c37384090806 0xfcc2ca85ad0b56 0x20861f586d50dd2) (w 0x10241ce89f50dc9 0x23aa42dc821081e 0x1b7442d891186e2 0x20861f586bd1042))) (q (q (w 0x12ac42dc58111e1 0x16b42d586e30dce 0x10ec21e86e90572 0x103c1f586dd08aa) (w 0x7a42d9493b9042 0xc3418382630ffa 0x26ec36f82bf0592 0x9fc0688a49134e)) (q (w 0x161436886e108ba 0x165c35386d30db6 0x18d41d783630daa 0x19c41be839d0dca) (w 0x16b437189090d1a 0x2084207893b0dba 0x15fa15fc3eb0dd2 0xafc35e46a784b6))))))))) (q (q (q (q (q (q (q (q (w 0x1e5437142bf87d6 0x10f437482b90b5a 0x1b4636e84550876 0xde437185ad0dd1) (w 0x208415f86bd0da2 0x15215fc3eb081e 0xf0c2a640398072 0x13ea207c57b07d7)) (q (w 0x3e227dc5a50b36 0x1bb235ec023011a 0x1e9a368c6f709d2 0x239c16d83ef0776) (w 0x1b6e26f88d08da7 0x1aaa3cac06506b9 0x2086379800f001a 0x234600f81af1535))) (q (q (w 0x139c37c8a5d0de9 0x80249dc6f709be 0x2ec4368095021a 0xf141dd8585084e) (w 0xcec15c89c511ca 0x117424888d10a12 0x137c37c893b0de6 0x19c35584e70dea)) (q (w 0xd6402184eb0d9e 0x1bdc27486ed06be 0xacc2c089c48403 0x25160e98508884f) (w 0x80421382b90676 0x1b3c49d86f306b2 0x1bb426f86f909d6 0x2082100c6f709d2)))) (q (q (q (w 0x7340dc44278012 0x13a41bc86ec8d9f 0x80437b84df0df2 0x208603283608403) (w 0x1bda49dc37906b9 0x6f24a7c6f909be 0x19524bfc8b5027e 0x168c2ce83f312ea)) (q (w 0x1bd416c86ef0576 0x1bdc347820109ce 0x235e1e088d68403 0x22460dd88910379) (w 0x6d24c2c2b30815 0x4b4244499782f2 0x80610086d09373 0xc8a4ddc3bb13a9))) (q (q (w 0x1bcc21349c7866e 0x274e0a8813e884f 0x109a4eac12d0369 0x2a724f0c289050e) (w 0x128424749e78ab6 0x27ce06b828e93df 0x1a24fac3090829 0x280600580070396)) (q (w 0xd72522c5a704c5 0x5942634a4980d2 0x299e43086a494bb 0x1b12534c115034d) (w 0x28fc2bc4a219442 0x23c452d88fc947f 0x29b610b820294b7 0x29de1f486bd07dd))))) (q (q (q (q (w 0x210a54dc45d0921 0xfba54ec107039a 0x2a8616d88e71526 0xd7a554c08b01f9) (w 0x116423e49c7938e 0x2abe25089d2955b 0x2242558c3210851 0x4d411d4ab38266)) (q (w 0x2ade08a822a956b 0x2ae607d80f90379 0xd7416c804912fd 0x54409d4abb86be) (w 0xfba09dc4870922 0x2af616d88e70776 0x2afe2cf85a70451 0x4ea560c2d90921))) (q (q (w 0x168c5564ac385b2 0x8e2562c11f0b3e 0x4f4084814f040a 0x46443d4ac79466) (w 0x71431c41198242 0x2b261678a5a8243 0x1d9a565c49309f1 0x26843ab4acd909e)) (q (w 0x1e9a567c46d08de 0xd72568c3bb07c2 0x47c23d4ad38632 0x2b5e0ea8a5e95ab) (w 0xfba56cc45908f1 0x15f256dc30105f2 0xa642be4add847e 0x2b860b2826095bf)))) (q (q (q (w 0x89c28e853315b9 0x223a28ec59f0b4e 0x7c5194add8b3e 0x842484ae3958e) (w 0x1f1c5454ae5803e 0x7944514a8b855a 0x2b9e1fc899e9147 0xd7a45dc2d31175)) (q (w 0xdde1bb89cb05f2 0x69a574c4a10911 0x17e41b74aeb80b2 0x11642634aed8b86) (w 0x2bc6191836095df 0x2792579c3390645 0xbe417249e58b3e 0x2bde17b82e495eb))) (q (q (w 0x6f257cc5310b0d 0x114c2bf4afb84e6 0x13c028887a95fb 0x35404c80ec95ff) (w 0x2c0622c851a81ab 0x2c0e03080630c61 0x2c0c349805d0c75 0x2c1e41382be960b)) (q (w 0xd3a584c4030fd1 0xda427e4b0b858a 0xa5c149868e961b 0x2bc2b183d8961f) (w 0x1a4c06886769623 0x3443414b138e06 0x13da58ac7110d3e 0xb141a84b178b5a)))))) (q (q (q (q (q (w 0x183a58cc7310ede 0x2c6e3b1800d0012 0x2c760e781cb0011 0x2c7e0e781cb0f7d) (w 0x3400480fb0369 0x2c86006800901f2 0x1c2c00680090d5d 0x1f663ec868e9647)) (q (w 0x1bda592c5a70829 0xc245924b278612 0x6d401f89f69653 0xa4437549f78372) (w 0x3c5914b2b852a 0x250e58789429647 0x80e13a85830405 0x2c823eccb2b0fb1))) (q (q (w 0xef41d64b0f801e 0x2400685de9643 0xda436d4b2b8d32 0x1a640078b2a965b) (w 0x2cbe41d84789657 0x2cc62d285a10b06 0x1a84599c87f0ad5 0x16842cd88da966b)) (q (w 0x2ce61b489c0966f 0x162a59dc1cd13ed 0x166c5964b3d8866 0x6d41168274965b) (w 0x2d0619f886c967f 0x6d25a1c5070a16 0x18141704b4584da 0x54c0a781b4968f)))) (q (q (q (w 0x2d2e15d84909693 0xd3a5a6c535166d 0x2d3e16285a70b4a 0x12d25a8c5a70825) (w 0x24242854b5395b6 0x21ee014887a96ab 0x225abc1330479 0x26825acc25904b6)) (q (w 0xae25adca950aee 0xcec4724b5d8736 0x2d86138823c96bf 0xfbc1dd85830759) (w 0x23043994b6387e2 0x16842cd856c9183 0x2d9e0bb827496cb 0x2da637782930dad))) (q (q (w 0x2d46219838b16a1 0x2dae13a808b0405 0xc1618583051255 0x177a185c88b0d39) (w 0x109a5b6c6ab052a 0x10fa5b7cb2b052a 0x1a7a5b8c2ad055e 0x16325b9c6f9052a)) (q (w 0x1a725bac4cf0b36 0x133c59e4b77899e 0xfb44ac80b4967b 0x2b9409b81ba96f3) (w 0x160c22e848896f7 0x7401181ba96fb 0x15f4180899896ff 0xabc4cd4b818af6))))) (q (q (q (q (w 0x266e5c0854d0786 0x5e25c1c1ab046d 0x2d245c2c1bb0082 0x53e0a9814f020e) (w 0x289a5c3c3f10fd1 0xae25c4c2af1212 0x110c48d4b8b866e 0x2e3e4848454971b)) (q (w 0x7bc10988071285 0x2e4e250869a9723 0x2e5634a88010abe 0x133413b85910d49) (w 0x1940338aa8972f 0x2e660dd82370476 0x2e5c44588e90d3d 0x10cc13f83090d26))) (q (q (w 0x105412a829f0b36 0x2e6e21980d70b4e 0x3925cec5430b0d 0x2ddc27b4b9f877e) (w 0x124c2d684e11743 0x1ae434e4ba386c6 0x2e9626789c08d73 0x1a941bc8ba30d3d)) (q (w 0x110c35c4ba38d36 0x2e9e2ac84768d73 0xeb450c800705c5 0x2eae4d183bf1753) (w 0xd8c5d586b90d29 0x1a6c2b982ff081a 0x23fa35ccba30d26 0x10ac2c748ff8b5a)))) (q (q (q (w 0x2eae25484889747 0x274a5d6c1c509f1 0x2ebe003808d0472 0x13e25d8ca7d053d) (w 0xac3ee4bb38392 0x16b44ff4bb5805a 0x1a7413b869f176f 0x2ee448485089773)) (q (w 0x65c29986990a86 0x297a5dcc6a5031e 0xce44e24bbb84aa 0x8da5dec96705ca) (w 0xfe432b4bbf84aa 0xfe432a4bc18e2a 0x9c53b4bc38dfa 0x2f1e12f87d8978b))) (q (q (w 0x8125e4c2ff096d 0x14a610b85290126 0x6e25e5c2c508f5 0x2f3617f84b30a06) (w 0x2f3e15782b306fd 0x2f4651f88f108aa 0x1df25e9c25f01c5 0x85c11b4bd58612)) (q (w 0xfb4294823897af 0x8e4047884697b3 0x2dc00280de97b7 0x9544de8bdb0112) (w 0xfcc34a83f90d46 0xbe415c4bdb8c9e 0x236420e843d07d2 0x73c0d9441d88aa))))))) (q (q (q (q (q (q (w 0x10744168bcd0252 0x2c42ef8045007e 0x26f44f68bd90166 0x270220ec69904aa) (w 0x1a7422a84cf06c6 0x1a7c24a84210d4a 0x12545d048d983a6 0x1a6c46c81b89743)) (q (w 0x1a8c022803f105a 0x2c404883ec91b3 0x2f6c20e88d901be 0x166c12f83f317a6) (w 0x177a20ecbc70522 0x23661f689590162 0x177c09980b31465 0x236646c83a3074a))) (q (q (w 0x2e3c5d384950d3d 0x4d434d841b1076 0x1a641f78a330576 0xe5c46c800b0d46) (w 0x1a7a5e9c3a30d42 0x11545c783631742 0xe5c34c841b0d4a 0x14625d0c1350d36)) (q (w 0xe042d0887f1076 0x1a6a28cc2910d42 0xf9c5d085191536 0x16942cd83a317a6) (w 0x146612f82910d46 0xc6e21e831b0851 0x1a7c24a84cf1671 0xb3c4e5869b0d26)))) (q (q (q (w 0x1a9417a82d505f2 0x10c0de4b398d3a 0xae421d84290092 0x1a8c18d86991672) (w 0xc742144ba18c62 0x2ce415c89630876 0xfa418d8ba1026a 0x1a5431888d90a32)) (q (w 0x97c1f986a307f2 0x1a6420e8bc70b36 0x2da20ec2910c9e 0x20ea28cc08d0266) (w 0x4d434d84790b02 0xa442d285a1022a 0x8dc045884691b3 0x95412f88d90476))) (q (q (w 0x23664f68493137a 0x2ce61f482f912c5 0x2f1c1f988d90839 0x14240cb8b0e883b) (w 0x2f4e02081b49743 0xa44336859b110d 0x22c10248878a66 0x1a925ecc23b046e)) (q (w 0x1a5c1f989bd110e 0x221e1488bc7083a 0x1a8a5edc36308a9 0x14c2444c6a51112) (w 0x4d404f84610732 0x2a040f982370442 0x1a541f988890d42 0x222632786a307f2))))) (q (q (q (q (w 0x1a942cd89d70d39 0x2e5c42149d78522 0x8dc09a89d70d3e 0x1a64444829b042a) (w 0x19b4352843304fe 0x2f1c20e88870d2e 0x243c084859b0522 0x1a5c352827f0866)) (q (w 0xa442cd841d0cda 0xa442cd830a9113 0x210a185c27f0866 0x6240cb81b5026a) (w 0x74c403828b020e 0x221c44489d70d3e 0x97c5e3866d0d32 0x221e20e82910d2e))) (q (q (w 0x6d4419816f00d5 0x222651c81350376 0x222454e84cd1229 0xfcc35289d70d3e) (w 0xa7434b866d0d32 0x1a5412782531656 0x221c12a86a307f2 0xa445e3841d0c9e)) (q (w 0x107612f88250b36 0x6ea443c0651575 0x754595488997a6 0x15845c9490f83ae) (w 0x2c124ebc68f1006 0x9645954abb86f2 0xe044fd4b9384b6 0x27ee2c085310d2e)))) (q (q (q (w 0xb144fd883b08ed 0x15cc19d89670d26 0x1f14284866d0926 0x23ac1bd840903a6) (w 0x100c34a855f0d32 0x1a6c34e84e708c2 0x2f64135823693f7 0x2f4e5a287d8972f)) (q (w 0xd7a5eecb971286 0xdda5efcaf5179a 0xc8c3c84377855a 0x12b45a14be1855a) (w 0x2f9614a869c97c7 0x2f9e1f482f90afd 0x93c587816d167d 0x11f259fc29f04a6))) (q (q (w 0x17d25f4c5a50b42 0x237449445f58ba6 0x2fae068828e9253 0x2fb613f80d104c5) (w 0x25c0ed85330441 0x9fc07682630b1e 0x1eee27587ba97df 0x26ea5f8c40111ad)) (q (w 0xf1c52849bb87c6 0x137623884dc97e7 0x1b6a4ccc46f1331 0x3c3df46db8b5a) (w 0x222e2d6888a8f7f 0x279a588c4491621 0x2cc5ab49e78882 0x24b6221892c96af)))))) (q (q (q (q (q (w 0x1faa4a8c44512a1 0x110c4e64bf58886 0x290e1588a42939b 0x2f9a586c4e31619) (w 0xa945064be7880a 0x187e235861e941b 0x2e02443c005110d 0x41c5f14b81909e)) (q (w 0x2fde2d5891a97c7 0x2692433c2ad10cd 0x112448349a58896 0x2fe62208416920f) (w 0x462553c445154d 0x119c24e411981e2 0x1276224897488cf 0x23fa4bac4e91719))) (q (q (w 0x139c55648ff89be 0x2fee2238940971b 0x1b6036800500dd 0x1be05c80070175) (w 0x29ca05cc44107a9 0x16145b140bb880a 0x10162758a5c87ab 0x2a721a5c5af0695)) (q (w 0x8545c84a5d821e 0x2d8e2218970953b 0x241a4d2c4e31349 0x15645c649078aaa) (w 0x2e462af8bfa971b 0x2c8a5efc8b517bd 0x745034b238e16 0x2ff60998a32940f)))) (q (q (q (w 0x1c06f4bff8fb2 0x157c3864c01800a 0x13844a34c038e0a 0x301622e8486928f) (w 0xe1c2f44c078942 0x302e42e829e9813 0x3036013848313a5 0x11bc0cb8b0f13c5)) (q (w 0x5e2607c50b0a12 0x30460da8889031a 0x8fc12a85710d45 0x93c14f4c13853e) (w 0x305e57a8358982b 0x3066129824f161d 0x21b260dc8eb1379 0x27ec25a4c1d855a))) (q (q (w 0x85443682ad1302 0x304c12f81970516 0x10742d385a10b36 0x4d409482910926) (w 0x2f1c12f88251822 0x304e28489fb8a16 0x16841ee4c1f86c6 0x85411c4c218b4e)) (q (w 0x308e60c8b0f053e 0x6344598a2f1085 0x4d442481b9021e 0x93c4f14c258376) (w 0x1c09e4c2784a6 0x8545cb8c29840a 0x11bc23885069857 0x1cdc1628774985b))))) (q (q (q (q (w 0x16460f8b4e985f 0xa4434c8c19184a 0x2d3e5e3825f104a 0x4d460fc88900d5) (w 0x1a4c5a7869b1863 0xa4434c8c19184a 0x2d3e5e3825f104a 0x142422e83550921)) (q (w 0x6d411e818d03fa 0xde44fd4c33826a 0x1942ef8c331086 0x30941298695169e) (w 0x209414886991832 0x29da4fdcbc704be 0xd5444e83f10776 0x210c5a9850b1822))) (q (q (w 0x1a6403285df1866 0x30d617183ee969f 0x142c61bc8e506fa 0x2d3c42184d716a6) (w 0x1a6460c8c2513f6 0xa445e3882504a6 0x27ec5a78c3104be 0x1a6460c8c2504a6)) (q (w 0x2f1c12f88250522 0x634462850693f7 0x27ec0998b4f836a 0x1a8c20e85a10b36) (w 0xa4434c8c19047e 0x27ee12f8bc7104a 0x30644fd8231169d 0x10742d0859b047e)))) (q (q (q (w 0x97c4128699178e 0x29724fdc2910d46 0x1f8e0cb81890fc6 0x2d3e09a81291085) (w 0x22240dd8b9900d5 0x30e600e823a9863 0x1a645a781bb1862 0x30ee1bc806a9863)) (q (w 0x20944fd8c111861 0x30f612f8291178e 0x142c60ecc1d0969 0x30f40948c31026a) (w 0x97c412829f0fc6 0x2d044fd8291178e 0x27ec14f87e31862 0x97c4128291178e))) (q (q (w 0x1ae446c869693f7 0x114c2bf857d0942 0x95412f88250522 0xa2a35ccbc713f6) (w 0x114c2be8a2d1772 0xa7c60986b904aa 0xa4412f89fb04aa 0x22c2ef46b9978e)) (q (w 0x236611d82371872 0x1a5a4fdc1bb1112 0x1a942c0869d1736 0x2d065e382910cda) (w 0x20925cdc1351701 0x87c4cd4bb984be 0x2ee44fd8b9b026a 0x2d0412a8a2f159a)))))))) (q (q (q (q (q (q (q (w 0x2f1c2b286b90522 0x2d065cd823a93f7 0x12da609c04513ed 0x1a8a25bc4890c0a) (w 0x3ec010882b118a 0x94c25b845d03fa 0x166c11d823d047e 0x1ae420e82910b42)) (q (w 0x22240da8bc713f6 0x299c34e482b8376 0x94c34f84b708ae 0x20ac00e8aa9046e) (w 0x6ec0da888902b6 0x1ae45e382910b4a 0x1f3434d482b93f6 0x16842cd869f0d46))) (q (q (w 0x27ec35c841d0522 0xa4446c882b047e 0x20ae44481bb178e 0x23662d385a11281) (w 0x1e224a0c3690c61 0x1f22533c775092a 0x28123e4c5a50b42 0x281615782b3077a)) (q (w 0x20ec2c0830b0d2d 0x4d434d86a50cda 0x20ac35c869f178e 0x10cc445430b8522) (w 0x168418584789863 0x1a8c24a81150b4a 0x20ac09a869b13f6 0xa445e386b90d3e)))) (q (q (q (w 0x16c03c430b9772 0x16dc08984c680b7 0xb2c160892a8227 0xb2e1c58bf88583) (w 0xd7418e8ab30bbd 0x19c03285de8d73 0x1a8c43f899e9057 0x13e220ec41d0522)) (q (w 0x133c0df85a50b36 0xa44185869d0d4a 0x8c0d789e893f7 0x85c2048239046e) (w 0x27a6127857b13da 0x10744f4849313f5 0x2cac1b18bc708ea 0x160435081cf0396))) (q (q (w 0xc2c31883690d26 0x2aa220ec2911772 0x124411d8629004a 0x1a6c09a89190c0a) (w 0x13cc2c0845d083a 0x2cac127869906c6 0x1a4c5e381cf0396 0x2ee4185863106d2)) (q (w 0x20ac42c441d8522 0x8dc11d81f1016e 0x72c595824f026a 0x19c4464605839e) (w 0xbdc5b884548c53 0x2aa411b42f785ca 0xbdc1af81af00ca 0x72c595824f0c52))))) (q (q (q (q (w 0xc2c5dc8605039e 0x2fa217bc291178e 0x7cc1af82bb1076 0x8ec11c8115035e) (w 0x1074302869b05ee 0x2cac1278363079a 0x1a4c5e381cf0396 0x2ee4185863106d2)) (q (w 0xc6446742f78522 0x6bc09985df06ba 0x93c34c823b0b8e 0x10760e781cb1656) (w 0x11541e3823315f1 0xf9423082b9037a 0x1241f382cf05b2 0xd7c1ae86b90632))) (q (q (w 0x2c4314882b0bbe 0x1a4c17b8695083a 0xd8c34c863106d2 0xc2c5e3829104be) (w 0x7c411b42f79772 0x15ec10b8238883b 0x13ec1488b768b8f 0xc2c17b81bf0d4a)) (q (w 0x12543c242f78522 0x3c55c44fb8ee2 0x72c0e78b1d001a 0x3400786228c0b) (w 0x124235cc7670012 0x1184298482b968e 0x27a629a87469233 0x151c29849fb8e86)))) (q (q (q (w 0x2ee417b88ae9567 0x142a148c2910616 0x1a6c59884931876 0x7c01f8115026a) (w 0x5b46128b3f036a 0x74c6168c190532 0x8d217bc2910d22 0x2c3c09481b504d2)) (q (w 0xbdc4038a5f050e 0xa4434881d3185a 0x22be5a288068617 0x2ae60e982910d22) (w 0x2ae457cc1511685 0x201c52f8287161e 0xa4434881d3185a 0x217455781b49573))) (q (q (w 0x2cec1014aaf82da 0x2cc6003810d02da 0xae44a483bf07d9 0x2e241bc845305c2) (w 0x142c41f845d090e 0x2abc2c1813f0a0e 0x5b442e8b31036a 0x2cd241fcc2d020e)) (q (w 0x1a442d0859b0b06 0x2d0c24986a30522 0x20fc59acb93047e 0xa44348830b0532) (w 0x1322185cab903a6 0x224070483f8612 0x2cd60e98b349573 0x2cc45b580890169)))))) (q (q (q (q (q (w 0xbdc59a810d02da 0xa44348830b0532 0x9b457c81b485ef 0x297c1438b2b0617) (w 0x1a4417b880703a6 0xc2c00742f78522 0x30b459f8289050e 0x9dc4034b3583a6)) (q (w 0x2d1660885089677 0xcec4364b4783a6 0xb143818bb99202 0x2bd44038c21032e) (w 0x2d1c09a82310e1a 0x2dfc051850b0a12 0x2f1e148870503a6 0x3064591821f100d))) (q (q (w 0x1ac1e58c251092 0xde422884531212 0x2fa60e98c2d0522 0x201c2be821f181d) (w 0x4a411883f31782 0x1c145f48b47178e 0x66c14880b1166a 0x22400581d316fe)) (q (w 0x2782043c087011a 0x74c4038a5f0616 0x1bfc47a86fc8617 0x160c5b786fb04b2) (w 0xc2c11f8157155e 0x16842cd850b0926 0x1f6417b829503a6 0x1bc451486f68617)))) (q (q (q (w 0xde4376858500be 0x169431b830b06c6 0xc2e17b82950b4e 0x21c3ec81d316fe) (w 0x22240b686ae810f 0xa4460c8231036a 0x23d60e98b7f185a 0x2dc60d83bf1671)) (q (w 0x4d41bd84531212 0x1abc0da850700ca 0x1f8c0c48197181e 0x4340838289184a) (w 0x2dfc616819b0522 0x21c47a880703a6 0xe5c4a88706955f 0x242417183e90702))) (q (q (w 0xa441be837908a6 0x307420189bc966b 0x2dc59a850b0a12 0x19d410f8135185a) (w 0x22240948b230e2e 0x2abc0e98b7f0d5e 0xbdc04388f5100e 0x9a411b4b358522)) (q (w 0xa1c5878129036a 0x23d44038aaf166a 0x2d404381d3185a 0x21e0e98b7f010e) (w 0x201a47ac1d317a5 0x41c09588f510c6 0xf54377412b83a6 0x124c2b880071786))))) (q (q (q (q (w 0x166c0dd80211686 0x1bf411f80870b42 0x74c6168b3116b2 0x1f6409589e1100e) (w 0x210a1eac2f7052a 0x2d0c0e98c2d183a 0x2d641ea813703a6 0x201c0e98c2d1662)) (q (w 0xa543ec812b13c2 0xc2c3ec412b85ee 0xa1c607412b8256 0x2712185c1d30336) (w 0x12d422f82ad0b0a 0x4a40e9830b145e 0x2eec61143d5826a 0x2cfc01f806a90c7))) (q (q (w 0x30b427f830b07aa 0xc2e099812903a6 0x4cc59f803f1875 0x218c5a7830b0a16) (w 0x6e461680870252 0xc2e0e9812b036a 0xf561448287161d 0x30b40da81290616)) (q (w 0x8d2185c12b03a6 0x201c13483d50252 0x30b4185816d1832 0xc2e095808703a6) (w 0x21c0e98c2d1845 0x211a431c12b0252 0x114c035857d0016 0x1f8c607823906f2)))) (q (q (q (w 0x201c431810d184a 0xc2c04381d30336 0x1f8e09581330252 0xd64431c41f1185) (w 0x117c42889c511eb 0x30b41bc850b0d92 0x2f040558c2093c3 0x2abe1488657058a)) (q (w 0x1c345578b530e09 0x2c2c3824aaf8522 0x2abc2858363186e 0x1c3461685a70b4a) (w 0x2784148870300b2 0x9546128a5d09ae 0x4cc09a87e31832 0xbdc0e98c2d0252))) (q (q (w 0xbde185812b010e 0x3064619818d14b9 0x1abc11d81d3185a 0x6ec0da829100ce) (w 0x8ea3f1c1d31112 0x2786043812b05ee 0x2ffc557c52d15c9 0x8f4421806b000e)) (q (w 0x278460c8253031a 0x4ac0438c2d0fc6 0x22240dd81b50616 0xbdc4c981d305ee) (w 0x2eea043c0870256 0xf0c528412b83aa 0x12b451789ed0af6 0x7ec3df82f783ae))))))) (q (q (q (q (q (q (w 0x4ac12a884f153a 0xc2e04388251286 0x15ec1e185830a99 0x28bc143825513da) (w 0x243c14b89e28fc7 0x1f8c0eb812b13c3 0x8e411b802314e2 0x20944a182550616)) (q (w 0x2245b34b0b810e 0xf946024b318016 0xa1c2a28b31016e 0x1f8c0eb813d1616) (w 0x8c53889ed0af6 0x4ac1858239046e 0x21c4a1882504aa 0x1f8e14b85de8617))) (q (q (w 0x27a2a5ca570a95 0xa5c2a5822114ae 0x68a585c59b0a97 0x2354585868d160a) (w 0x16940ad879b0092 0x43459880b7022a 0x8e4011813d104a 0x68e0848943046e)) (q (w 0x19b418484331649 0x1a4c352869d0d2e 0xfc02388d50a96 0x166c0d182750196) (w 0x2cc405b8109027a 0x8dc0118825021a 0x1aa20d1c9430472 0x16140d1454b8fc6)))) (q (q (q (w 0xa7c0df830b0b06 0x2cc411b80230a96 0xa1c4a1824f0472 0x21c412810d153a) (w 0x152e0eb88b88347 0x21c0ea81d713c1 0xa5c595479b8346 0x21c4a18c270fc7)) (q (w 0x214422a48b98346 0x142426b843f0d82 0x43c2cd8a571212 0x231428549e1852e) (w 0x1e6c04389e0918b 0x124c59948b99172 0x166c2c185070d42 0x1a8c11f88250b42))) (q (q (w 0x1a8443f858a93c3 0x10cc352859b0b06 0x19b44f084cd0d4a 0xc2c043879b104a) (w 0x278a185c8b90d2e 0x20941858a5f0fc6 0xc2e3cd81a3010e 0x160c5a1815117b9)) (q (w 0xc2c129829f020e 0x68c0438943104a 0xa5c37441a38f36 0xfe4327430b8d4a) (w 0x20942c281a28f37 0x2cf436c4087810e 0x1b8c2cd85850dc2 0x19c4412830b010e))))) (q (q (q (q (w 0x1f8e24a8b0c8347 0x2d4245ccacb0af5 0x2e5a4f0c6d901a6 0xfe446c4a9d82a2) (w 0x18ce219863291b3 0xda436d4acb81a6 0x29840a68a0a9617 0x1b5c2c289e094c3)) (q (w 0x14d437389bd0806 0x68c54f86710a66 0x20944a1830b0d1a 0x1d8c29a876a8347) (w 0x14d458d49e18ece 0x3400786230fb6 0x66254fc9e10012 0x136626c8b2580ae))) (q (q (w 0x125c08085e9064e 0x1dcc22c84790932 0x6d43bd8115026a 0x5b40be85a50b42) (w 0x2cd639086c70f02 0x2cf614481cb167d 0x2eca59fc00b13ed 0x13da5a3c5a50b36)) (q (w 0x2d1c08085e906da 0x1de429e853b099e 0x1b0c3c284fb0c8e 0x16942cd877f0e3e) (w 0x14e459a453d88d6 0xc9c29e85350a6e 0x21c0da813509b2 0x2cf459f817d08d6)))) (q (q (q (w 0x72c144816d13c2 0x9541298583153e 0x1df2235c1a3049e 0x14f6533877515b2) (w 0x16840da8115026a 0x27da56cc7870b4a 0x1e0a59ac06b000e 0x72c0b6846b15b2)) (q (w 0x9541278087153e 0x11ae0d1858304a6 0x1dfc3c284fb0ad5 0x2cfc59a81b895b3) (w 0x72c0b6810f167a 0x166c56c4b358346 0xfb45de4ad98b42 0x2ab43bd4b4788aa))) (q (q (w 0xfc415d8b650ee6 0x2b645a383f30816 0xacc1b880e10122 0x8c426c8585055a) (w 0x19c0da8115026a 0x2cf40dc8b3f166a 0x43c0e5828902da 0x8fc04385a50b42)) (q (w 0x11ac0d1858304aa 0x1d7c46d8756955b 0x185a46dc5a10b36 0x3c311860b166e) (w 0x1d9a56cc009001a 0x8fc0438ad911b6 0x11ac1298255049e 0x3c07f446b955a)))))) (q (q (q (q (q (w 0x236e2368009001a 0x11ac56cc135096d 0x236c12a81a3010e 0x68e1278253155a) (w 0x3e2235c1ef0f7d 0x2cd60068aad801e 0x153259bc1cb14bd 0xda43994b3d877e)) (q (w 0x14d43bf4b3f8c8e 0x2fd43bb4b518f06 0x1e0c3a787310d06 0x10cc3a94b658d3e) (w 0x4a41ea4bb38d0e 0x2f1e0d5829e9787 0x2c025e9cbe50ded 0xa543394bdd8b42))) (q (q (w 0xa543784be58cda 0x16944634be98d2e 0x10cc2c28be8918f 0x1bf25fccbe50fb2) (w 0x1a825ffc6fb0a6a 0x2ffe5ff829510fe 0x16942cd890d0d25 0x96c0e7829e921b)) (q (w 0x133c18188c6981f 0x231e0438b7317a6 0x104406988150d29 0x2fa460cc5a7082a) (w 0x162a611c7d90b0a 0x308c52c8bff97fe 0xc0c5fc8be50b36 0x1f645e984cf0b06)))) (q (q (q (w 0x3062612c08716e6 0x2d41018111119e 0xc8c002800b008e 0x2fa44638c25063e) (w 0x2f9413b83030b0a 0x1a4a18fc7d917f2 0x2ffa463c6ed052a 0x133c2c18bf90b36)) (q (w 0x21c5b987d917a6 0x23545728b6c919f 0x21c2be896d16b6 0x166c4b28b5b8806) (w 0x1bcc267845d063e 0xa5459488c70176 0x2f4c5f48be501a6 0x233c0438b7317f2))) (q (q (w 0x2db63ec85830b0a 0x5cc03288d512fd 0xc7c4a18b6d000a 0x2f940698b29118e) (w 0x1f645e9858517d2 0x203437748c797f2 0xa5406986fb118e 0x160c5fc8be50b4e)) (q (w 0x20363ec858517d2 0x169c2d08aa506c1 0x169c2d083de918f 0x5b426c4aa5815a) (w 0x2dba26cc29d1726 0x136459b857d0a92 0xd6422980e506e2 0x231c0328aa50576))))) (q (q (w 0x21c18f8815015a 0x250c13b88cf181e 0x2034347864f0d32 0xf1c52d44d98fb2) (w 0x2fe42cd8964918f 0x21c5b98bd3099e 0x2d6c03288d4954b 0x1a5405d8aa512da)) (w 0xc7c043894309b2 0x1f642c1845d0b0a 0xc7e4068699119e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80273610948624),(11,10779845867531586967069407935416130267112863711266),(25,130305953980554),(28,11543896205),(45,2951834862553510510599),(54,13825851535),(55,14362787991),(67,1974335),(92,517963990832963654),(93,9187568539678377894089),(106,3394610770115943407635),(113,14631256219),(114,125358554357967),(124,91819019944070),(125,94018043199622),(126,98416089710726),(127,124804368777350),(128,14905419600110310195234),(129,95117554827398),(130,99515601338502),(137,155187038391655169126636708700255273943074),(140,2089335797133173826439968242941962),(144,837731656990597167),(146,10847144907794660253702),(147,10847144912192706764806),(149,1121528810917257389),(157,8523413684433464967302),(158,1035923583082487942),(159,1035927981128999046),(164,59817693991661355734168767835734081606),(167,102266997956777),(172,569517102945257209550647640198),(179,2170465435547780508135207559380998),(181,10994736874783114616842),(186,102266259734699),(187,95669055742090),(188,102266125508746),(189,102266259726474),(209,842274847425290286),(245,11289920813158069854226),(246,11289920815357093109778),(255,837769598330101906),(256,119309226336310),(257,56826413423925238221193362),(258,1089973376486105234),(326,4353949547791886106646),(327,4612167936026263920666),(328,516155),(339,194621209395299),(341,14794739153262386675778),(351,95663820357678),(352,2089335804690251633263741172465674),(357,517963990765748250),(358,12027736546106405347334),(379,9187568552320681042089),(381,4464621029226829250616),(386,2028466291749516073564784185065478),(389,11677958207),(392,12175256455500821782538),(393,12175328513094859710474),(394,12175328519691929477130),(397,986403780873633931),(399,932345186812944445),(405,495454789460271181),(409,160632553325346558084672476566517426225218),(417,8154384220769223819403),(421,4612231017211802509404),(427,544759813907237043329574289551),(443,132505044328590),(456,1040449725516931207),(457,12470512451469814947858),(458,12470512453668838203410),(462,133604085973038),(489,35063091947850996377903154),(490,8412566580757278351528),(491,11811659833),(501,134706416525492),(514,486447590205251631),(519,9187568547375093317812),(526,828762948898177171),(531,819754099772031030),(534,1121528813870399686),(557,194620672491619),(558,1982691),(559,136355079839911),(560,1884387),(561,136355885326525),(563,2454431560583041301546289728946210),(565,8412557571359201657000),(590,4353827965996116467737),(591,13282196226605859799080),(601,1080992019110232232),(602,1117020816129196200),(603,9150666051479267508390),(617,13429734148749316948012),(618,13429788193594314162220),(621,16108069036),(622,15906611372),(637,9150675058121249792105),(652,7896156823686122627223),(654,616559425801557590876663201814),(660,134704335896755),(670,614087777295500475793012539430),(671,13724918087124272185396),(672,13724936103172250435636),(677,132503769112745),(678,134706416484532),(679,136355885252788),(728,1819525176280154224),(729,14351864145614343323654),(730,8486466158039661658246),(731,14315123789751604543522),(732,15089733908562725388294),(733,15089887040847405711394),(734,14499591230488700059682),(735,14647165183078376472610),(736,14794739135668052885538),(737,14499591248083033849922),(738,1801510777770672240),(739,9187523484988258820246),(740,3186983),(742,3285287),(745,3350827),(746,282280554095039643588122443794),(748,3350835),(751,80273610948638),(752,2028448957264014187361744988487686),(753,3187043),(754,14647165200672710262850),(755,3252579),(756,14942313105852063088706),(757,15052993570294320398402),(758,3318087),(759,3187019),(761,3318091),(762,2711851),(766,3318097),(767,3187027),(768,3252563),(770,1026919682966675598),(772,3318109),(773,1035908187906162790),(774,3285357),(775,1089951383434608754),(778,14610325769466728251436),(779,1080944184179867760),(780,2271899778577775247328590166507564),(782,80273610948636),(783,297140974714950986839901093940),(785,1116972981198831736),(786,80273610948714),(787,414381198463688735),(788,936862533691826311),(789,544965794837291033),(793,4612203982418153283610),(808,80273610948632),(823,118761216123083),(837,114363101438023),(851,136904768684201),(852,783706608773414958),(853,819735405792378934),(855,837749804301860922),(857,927821796849270862),(858,963869287847886934),(859,981864992377716826),(860,1116991675178483832),(862,116009685147786),(864,918844286824349742),(866,74962293182703809416749256),(868,74962293182703809416757448),(870,98967590600828),(871,1085463729074946190),(872,113261912383542),(873,8412683685340961161351),(877,563012083009585200),(965,1094495120471548102),(966,126457662546031),(967,125359158403281),(968,113813011112078),(969,118761685925959),(970,936862535503962251),(971,33249260460538639820251153),(972,33247747651866065744683025),(973,66526426882078),(974,4722911482203815600216),(975,4722897969754994884670),(976,455617249380839685924370309218),(977,74962256293719262832951494),(978,972895730972352647),(979,8412692695292820635790),(980,6825871834553210798168),(981,453139857111976738960301637702),(982,571996609764141094021425430616),(983,136354878636151),(984,131956831281259),(985,72846340947973834312122568),(986,136353804632183),(987,136354878374007),(988,8855198355534348337206),(989,3947882487389555646478),(990,8043712770668483002454),(991,1026919683100868776),(992,936862535705477259),(993,136355885252793),(994,132506722082992),(995,118211527385238),(996,4464621029225151324198),(997,4464621031426389229606),(998,38690090871220856651710520),(999,837771247731761298),(1000,1121528814205984944),(1001,1044962122311065775),(1002,963850593868234838),(1003,14631485535),(1004,12483739711),(1005,80273610948732),(1006,2028448957264014187371642338213922),(1007,1026942225773895887),(1008,1040449725382910154),(1009,38690090848697359345778705),(1010,1085494516071653546),(1011,14362312799),(1012,14362984543),(1013,37782879889577333607358493),(1014,136353804157047),(1015,35667554709024130031992854),(1016,1117005969500332110),(1017,117659958960158),(1018,792729753295634571),(1019,1040432131183337622),(1020,986407080079573139),(1021,98967925784622),(1022,14315123807345938333762),(1023,1117010367815278650),(1024,136353804115998),(1025,136351656632350),(1026,824241204979908742),(1027,132503769120943),(1028,8658034718),(1029,1040449725382910094),(1030,819723855886524447),(1031,1116990023025008686),(1032,97315101474862),(1033,9187528005075795230806),(1034,102810176348190),(1035,1085494517078286505),(1036,16107184152),(1037,117659421892654),(1038,936862535235518598),(1039,15369683039),(1040,932356186829086859),(1041,837771247530205330),(1042,12483674175),(1043,113261375381550),(1044,16107036702),(1045,8523413693231168536710),(1046,1040432130981970062),(1047,828762948696940713),(1048,13825335326),(1049,1085481321395232934),(1050,136354072559711),(1051,136353267253343),(1052,136353804124255),(1053,133047819984926),(1054,4058499894839288782862),(1055,4058770143805837008938),(1056,1085495067505434797),(1057,74962293209726508034556072),(1058,16107036775),(1059,134702658117778),(1060,100617059377294),(1061,133055269232743),(1062,126456320278555),(1063,16711983288),(1064,132505715417264),(1065,16107552879),(1066,38690238458686994794610744),(1067,35666521691354353029660697),(1068,1040445877024571527),(1069,9187523509179930837204),(1070,136351858475181),(1071,38690090871222504845148185),(1072,4612194985665601749034),(1073,1085487921216741579),(1074,38690090848701209583083600),(1075,8486488679886492393677),(1076,8486484158686758821927),(1077,4722929496602325114972),(1078,15906472108),(1079,37783396483988588099002448),(1080,37782879894063338901184538),(1081,4722929492202868924445),(1082,33249407921889691792883726),(1083,32342566131844918475612174),(1084,136127569817955574348880391086603411529738),(1085,136123913954134861145157962233594213646345),(1086,8596759265629327753272),(1087,136347294523422),(1088,35665599327128518891135001),(1089,6530642832140206915598),(1090,851250706706759788),(1091,7933036814229268979851),(1092,96768768655499),(1093,563012083009683516),(1094,936862532081139847),(1095,4612231018861203963954),(1096,837765749099577482),(1097,837770697841705132),(1098,8892168414225845551273),(1099,132503634903209),(1100,9150422825756194070571),(1101,38690090871222504912248857),(1102,1085492868750647503),(1103,33249260347934903093248014),(1104,981853444283801659),(1105,309521584070567438007828676663),(1106,38689795687281930933755921),(1107,34156212967058508525740046),(1108,33249260347934903160397838),(1109,4353683833214512390169),(1110,4464643520833666670617),(1111,8892172917825204510886),(1112,299617157061771050655619997721),(1113,103915594293390),(1114,96218677321870),(1115,4058770143804695994415),(1116,616567890828094211286629187632),(1117,1085481323139809415),(1118,1040450275608019079),(1119,35666521691354353029759001),(1120,1089984367642452046),(1121,132505916866767),(1122,596749969572003694444901236792),(1123,5050926655077383331691285249196232),(1124,8412683686994054316182),(1125,8486470663288824971398),(1126,118211393167510),(1127,136351656681535),(1128,100067437764751),(1129,8486326530506415587462),(1130,1040449725315760270),(1131,1026942225773961416),(1132,36573806464478319221088278),(1133,124806650757288),(1134,1026942225639629000),(1135,8412710711340798976150),(1136,1085485721589465289),(1137,74962293209726508034818248),(1138,125358889951436),(1139,968389382498336903),(1140,132506990534832),(1141,136904500256972),(1142,66801232180508277658476745),(1143,1026942225236975816),(1144,9187568547375831777492),(1145,125359158419656),(1146,8892317050607614156998),(1147,35667370430758769427669039),(1148,8596714223584733085734),(1149,38690090848701209583083568),(1150,75264635363109006095352008),(1151,563012083009781840),(1152,132505044336838),(1153,125908712800351),(1154,16616688732438838669006218255830958086),(1155,544983389170819097),(1156,132506453704913),(1157,6825840304956765888600),(1158,62263849160737458449793041),(1159,132503232192542),(1160,1121521666105155791),(1161,3468402267056396263453),(1162,4722929492202801815581),(1163,977398780709625990),(1164,1099011915177935026),(1165,4722911481653858385982),(1166,4464508405146586365969),(1167,2332724719933924086383570313297926),(1168,270248416054075421),(1169,136903627784342),(1170,563012083009732682),(1171,1121528813870252208),(1172,41377109994087445669221092327994007752),(1173,2028466291749516060052333485178886),(1174,3948017612972643049501),(1175,1085495068847743184),(1176,1040449725517127830),(1177,936862535235518631),(1178,114363102093451),(1179,4722897959308023545903),(1180,20771540458600915666334257029583429658),(1181,132505044336782),(1182,1085494518957400233),(1183,977398780709626007),(1184,62127843434526),(1186,132506990543023),(1187,544997684231815238),(1188,9187577559523492823249),(1189,38690090871215907842482201),(1190,136904768422005),(1191,131953610055734),(1192,562999986703556637),(1193,4612095880082298912797),(1194,4353823445353052389407),(1195,66498889648767329228390504),(1196,118761685926023),(1197,114363102478471),(1198,6825871834553210798184),(1199,132505044336775),(1200,9187564043226448634064),(1201,8486475169637500305608),(1202,1103452285839442012),(1203,8486466158589753508040),(1204,1085489020191482032),(1205,8596759261230744305744),(1206,75264635363109006095343816),(1207,136903963369680),(1208,4722897966455855898686),(1209,8486331036855090659496),(1210,38690090857706758429335614),(1211,1094473127419174958),(1212,118211594076231),(1213,3468402267056396263455),(1214,316950433232094832885995364381),(1215,8486322025257252274310),(1216,15906570445),(1217,950360688727310483),(1218,1117012018962473160),(1219,1044962122311065769),(1220,571996609764141089622841983056),(1221,8560329705974331457736),(1222,1040455772629557383),(1223,1121530463808970968),(1224,8486466158589753491531),(1225,136901479940246),(1226,3357586677030984171551),(1227,6862981525173181923466),(1228,1080992019110232231),(1229,616567288431679170616388649127),(1230,8855220852092411035710),(1231,544999334170386520),(1232,1044962122311327951),(1233,9187514494833246453960),(1234,508950193568473105),(1235,4058644027621698166801),(1236,4722875449008145956943),(1237,3468402267055859392541),(1238,8486470664938361307336),(1239,12349472829),(1240,1040450275608510671),(1241,1121528814205984976),(1242,4612217505313207337022),(1243,8523377664984039940300),(1244,1044962122311000233),(1245,119861331779735),(1246,136905573990583),(1247,4353683833214512390166),(1248,4722875449008146145360),(1249,4722861930511541452855),(1250,981899081869263046),(1251,8043712772873949134986),(1252,1094492920239800467),(1253,132506722107596),(1254,4243215057748501389391),(1255,1022385842474016842),(1256,119858445148206),(1257,1049465169229701254),(1258,1040428282691272873),(1259,1085495615515713566),(1260,8412683688093364576391),(1261,1121529914053157077),(1262,4722911478904005312567),(1263,9187573055923462799573),(1264,136355684065397),(1265,810743601982406702),(1266,4280162597888548659282),(1267,517963990832963606),(1268,963836848563445846),(1269,1085497268139327673),(1270,136904768684215),(1271,1121528813870170278),(1272,8523413689932701024430),(1273,4612167953619255418909),(1274,3948026620722459303962),(1275,792729753094414482),(1276,4722897969754390782014),(1277,1089988765688963158),(1278,4612231017211802476632),(1279,4722929496602325114940),(1280,97318390096015),(1281,3948026620171965292614),(1282,1080982672120635598),(1283,118211594018951),(1284,102816014876718),(1285,1094477526137757862),(1286,282280555275775397087943393298),(1287,75264524642109967228846280),(1288,118761685434451),(1289,7969961829223548510375),(1290,13466573562360965169186),(1291,4722929499351238410332),(1292,8929206035155875692742),(1293,1085494518957662409),(1294,132506990485680),(1295,828762947153215635),(1296,614091105752709611690147807435),(1297,132506990280785),(1298,8929264583050610270409),(1299,132506654998729),(1300,33249408066022474269712398),(1301,2150183021712667094620374800023562),(1302,1121529912375042229),(1303,136901815623856),(1304,8560329705972183711912),(1305,8929061901822569136274),(1306,9187564044325960188108),(1307,1121521666105204940),(1308,1040450275608289415),(1309,8560329705974532849870),(1310,134706416484531),(1311,9187568547375831818456),(1312,75264561580636860640370904),(1313,1121529364297220297),(1314,427874953908863002),(1315,9187568538578664751284),(1316,7674777890848391643270),(1317,9187568545176003158217),(1318,842273746773524627),(1319,8006855317920656318642),(1320,134706416484541),(1321,1121523865061089449),(1322,1121523315305275561),(1323,117109666349102),(1324,136903627743435),(1325,616567288431679170618536394952),(1326,9150670557827942441133),(1327,102816686669997),(1328,73450729886136926427553966),(1329,9187564041576107335884),(1330,8486479672687237652682),(1331,1117019159747502185),(1332,6161707950666083065870),(1333,1121515068766748853),(1334,1103514961828012178),(1335,1103507267192979656),(1336,9187564044322335940742),(1337,8929206035155875651785),(1338,8523364151436311453843),(1339,972895730300936330),(1340,7342335626572550955106),(1341,819750800968704143),(1342,6530723924975274524776),(1343,1049453076279804105),(1344,1094493471136735379),(1345,132506722107595),(1346,8006855317922267128010),(1347,616567893005251421379734683830),(1348,1085495067505270953),(1349,981902930159935638),(1350,981902930227093705),(1351,133606837706953),(1352,9187564043226314367183),(1353,1089990971155439762),(1354,1040450275608486035),(1355,1040449725315375251),(1356,74962256293719262833090758),(1357,133056410730662),(1358,73148609120704910645952681),(1359,9150675030637351862389),(1360,73148055835488931839885447),(1361,8966090515553747280019),(1363,4243161012903637934105),(1364,98416425255046),(1365,132505043296327),(1366,68915413320611904489603206),(1367,1094501715057696903),(1368,66499000698578074529382538),(1369,8966135550450710519986),(1370,1040432681274695830),(1371,6161743979463571816470),(1372,119857170538634),(1373,132505177284623),(1374,968391031765778567),(1375,427872754617073686),(1376,1040455773166624934),(1377,69823804979453883109982342),(1378,34760565381075355736399919),(1379,599232499111764944048062873734),(1380,41377130306210330752672156457958498503),(1381,4612203982418153299997),(1382,15369437304),(1383,125908511481958),(1384,8412692696942356586638),(1385,936862535705018507),(1386,35667370430758767548620847),(1387,132503702012077),(1388,74962256293718160435437736),(1389,128107534688406),(1390,4612231017210594345010),(1391,136905573990589),(1392,3947882487940049682479),(1393,599232499111764944048062873743),(1394,127008760782983),(1395,4464634545523806363673),(1396,1121528813870399654),(1397,5276264235128024588326),(1398,277328795044833386145847509058),(1399,4243246592293017018410),(1400,8043712773423704948874),(1401,121510666264714),(1402,1049465171377447046),(1403,1035947225669755014),(1404,1085464278763643047),(1405,842269348727054478),(1406,136904768626872),(1407,16616688715103144019930474951534026758),(1408,4353954082181329248306),(1409,5301985295),(1410,13824811023),(1411,113261375111214),(1412,136903761969247),(1413,4612194984014454849553),(1414,4722875446807444717585),(1415,8412526042313250930856),(1416,396364601467789343),(1417,113262180548635),(1418,131953878499355),(1419,4612194985665668907088),(1420,4868347819558284452947349239054350),(1421,8929034874177625145458),(1422,1026919682966675591),(1423,8412526043962652614802),(1424,1089992620489990290),(1425,837768498281513018),(1426,71334150475618693384847498),(1427,819705165262708790),(1429,98967590600734),(1430,37783101309046415134425105),(1431,73144366013739601051828254),(1432,56826413405907541311021203),(1433,614056949576419838306195800094),(1434,8412526040113757872262),(1435,102816686661805),(1436,8597218685024632193230),(1437,132503500611645),(1438,134706416476340),(1439,1089984367172657233),(1440,75264635363083714307678358),(1441,132506721845420),(1442,8892267494516890919078),(1443,4665494015986755451871192629297286),(1444,101716571013289),(1445,127008760971335),(1446,37783396492999085888364600),(1447,614091105974070521880817033383),(1448,1090003059340124272),(1449,9150634525731381903510),(1450,1085495068847669424),(1451,968374537145409671),(1452,1121521663957368967),(1454,8412683687543608770707),(1455,1067478470576758987),(1456,842273747109200022),(1457,4722897966455654572094),(1458,131956026753136),(1459,56826413405907541311045770),(1460,963870387493060671),(1461,56826413423925238221193367),(1464,14832845001),(1465,131953610063935),(1466,4612208498113751015484),(1467,68727060930590),(1468,972895731106365586),(1469,1040455770549117063),(1470,127558852501670),(1471,96768768532615),(1472,9187577558973266985127),(1473,6789226075725338370219),(1474,6862981525173181964454),(1475,945869184734249055),(1476,132506655162569),(1477,1026937277300433096),(1478,517972787932479526),(1479,1085492869287575764),(1480,463919145969901590),(1481,136901614207006),(1482,1085495617663197214),(1483,8929075413172348158118),(1484,7637780809464317075622),(1485,75264635363083714307678375),(1486,1121531012021133498),(1487,1103507267193020623),(1488,596756015381968140324941717672),(1489,995365894782615612),(1490,38690238422652149723619408),(1491,4243246590093725286470),(1492,4908912642396202648349303235002568),(1493,1121523315976249510),(1494,38689795687284131567624209),(1495,70428415445186744212054163),(1496,56826302500229578419437672),(1497,1117012562744901725),(1498,16617053857904990317674203731435069449),(1499,563013732679901244),(1500,1085497816217338028),(1501,1121499123834814637),(1502,569519219266552935536223912070),(1503,136901480038566),(1504,1116994968142667834),(1505,68915745429567472613580967),(1506,972895728220323975),(1507,846777896760860839),(1508,1117024664621293736),(1509,35667370430758768689668134),(1510,70428415436174596618125454),(1511,131955691233486),(1512,75264561576133810768773326),(1513,12214681663),(1514,68175828475979),(1515,1103483076057931942),(1516,8929061902373466046630),(1517,14765719633),(1518,4280162597888548397106),(1519,576949579437753854169768378502),(1520,981898531710288010),(1521,136905372336297),(1522,12214329372),(1523,1121514518809747640),(1524,119858981978175),(1525,4612167936026263937053),(1526,4611965274043233591325),(1527,31240590312485579380233183539824402458),(1528,1026942225773961431),(1529,134706416558269),(1530,4612167953620597465117),(1531,4612231017211601076286),(1532,100063947497535),(1533,4353895520541424082966),(1534,73146875099735434166681735),(1536,12483518599),(1537,1035945574522609722),(1538,133056478109894),(1539,1121529364297343174),(1540,1002761658176755697778466242579),(1541,1116996073896149165),(1542,128106460790951),(1543,136901815558313),(1544,1067455378080784550),(1545,792729752087707787),(1546,103366375415984),(1547,70428415458710739180142726),(1549,1121530462936334519),(1550,9150652541780165492904),(1551,7600851288121161146502),(1552,396364600662548502),(1553,7896026169262370971677),(1556,599232499111751435999570624679),(1557,4908912633630383511871285630451880),(1558,16175112368),(1559,1035941172315086919),(1560,4612194984015260254237),(1562,69521204589668203077222534),(1564,828762947891355783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100c5e884931351 0x1a4c1b486990b36 0x308c0438b730c62 0x203418f86930612) (w 0x2f4c5f484cf119e 0x21c5b985830b0a 0xc7e3ec8bf917ca 0x136625982ff14fd)) (q (w 0x2dca406c45314c9 0x2f4c18f80871862 0x2f943ec858517d2 0x233e013835e863f) (w 0x15fa4a1c3a312b1 0xfd42f549a98806 0x2a965bb869e94ff 0x7ec50580230471))) (q (q (w 0x4bc23582389653 0xf1404f4b5b8046 0x2cac14382211662 0x2da04fc2910d22) (w 0x9d404483c58806 0x27c1448bbb030e 0x26f414886910472 0x2e0409c857b02a2)) (q (w 0x29f45dd409f810e 0x1a640a8809f08d6 0xa4434885a50b36 0x15ec24980870d3e) (w 0x2db61f280b6813f 0x12cc22e8491004a 0x7e45058155010e 0xc0411d82910d22)))) (q (q (q (w 0x95414f82370afa 0x2dbe14886910512 0x133c2d2883b098d 0x2f463528b738d3a) (w 0xa445e9c5830d21 0x24450283ac97cb 0x8b4118827507da 0x1a5434d89a1096e)) (q (w 0xfcc1fc8493092a 0x117443f856d0ad6 0x166c2c186a10b0a 0x1a7c327823f0b42) (w 0xa2412a86a3010e 0xa44348824f1656 0xb640e2890c8123 0x124c24386950c62))) (q (q (w 0x15b42b5869b07f2 0x1a8429a84cf16e6 0x166c2c1845d0d4a 0x8fc14886910b42) (w 0x1a8c043869f0c9e 0x5b4346869d02b6 0x24412a82910d22 0x2c32048c24f1656)) (q (w 0x250436d490d8926 0x24612980909283 0x2445b9c31f0d49 0x2fa600f8c388123) (w 0x8e42e381fb07d5 0x2fe6201857b016e 0x2ffe0fd81ef0a99 0x1a440488bf916e5))))) (q (q (q (q (w 0x2d6c11b4bf98522 0xf0c1f58bff021a 0x1a645fc8b290af6 0x2dcc04882910d22) (w 0x4e40438b8097f3 0x5545cb829e9833 0x7bc5948b6f1656 0x2442b98c19046e)) (q (w 0x2fe4148869116e6 0x2441e2823a9653 0x27a5b7cb2916e6 0x244538869f16ee) (w 0x2ca42b986a516e6 0x142204fcbf916de 0x7ec5974b7789ae 0x1a442d285a10472))) (q (q (w 0xf145b980910522 0x45404f81350d36 0x2fe42498b2916de 0x2e5c517409f96e6) (w 0x5440aa8a0b1653 0x24414886910212 0x282e04f8b7313da 0x16942cd8a7d14bd)) (q (w 0x1a7c04882910d22 0x2dcc4f68493010e 0xa1c13a4a7d813e 0x1a6453e8b2b08d6) (w 0x282c5b982910d22 0x282c1378bb09417 0x16942cd869d099e 0x1a9404882910d22)))) (q (q (q (w 0x27b424980870d3e 0x2caa04fc09f16e6 0xa24143899b0262 0xa443488699010e) (w 0x9d4505cb730122 0x8dc11c80890b06 0xa44348809f03f2 0x8e204fcb730122)) (q (w 0x29f60fc82750112 0x2dd2597c1c51619 0x7143184b6f8a6a 0x2ec6219834a96eb) (w 0x1a8404f86a30cda 0x1a942c286970b06 0x1a7c34e82910d22 0x30745a1409f810e))) (q (q (w 0x3066058823897f3 0x5da60ec135046d 0x308e14f81870356 0x2f9404f80911416) (w 0x27c0488c229417 0x1a543cd899e9847 0x4bc34d85df1832 0xa1c43f8b2b0262)) (q (w 0x282c3518c230312 0x2dcc04882910d22 0x1a84043869f013e 0x2dcc048823717ca) (w 0x27c148869104e2 0x104024835c8f37 0x8ec098846a9417 0x1b6c34e4c238472)))))) (q (q (q (q (q (w 0x4c45e8869a984b 0x21c34f815b16e6 0x1a425e8cbe5013e 0x2f9604f829104e2) (w 0x9b45e881d9053d 0x2dcc0488be5046e 0x1e6c0b88173010e 0x2461488691013e)) (q (w 0x27b204fc9e70d2d 0x27f434f4171881e 0x2f4606d89f68f37 0x5a5f2c2c50d25) (w 0xfac2bf4017858a 0x12a4619c57b184f 0x14d42c64c3784b6 0x215a61cc4cf0b5a))) (q (q (w 0x96c2bd4857848e 0x1e9402186509877 0xfa4046835906be 0x96446d4c3d87de) (w 0x2eb261dc57b1876 0x107c1ac4bad899e 0x10ec21e82b905a2 0x196c224864e987f)) (q (w 0xb3c4728c3c9883 0x197c21d82b91882 0x11143274c3d887a 0x114461e8c418cba) (w 0x1964225864e987b 0x194261ecc3d1887 0x2432f800d001e 0x243124c458cbe)))) (q (q (q (w 0x311e3ad800f001a 0x3126007800901f5 0x3c00680090d65 0x47c3764c4b8e56) (w 0xa441324c4d8e5a 0x11642b088f6989f 0x13ac3b64c5189d6 0x209415f4c5389de)) (q (w 0x315e068867a98ab 0x28c262cc2910f75 0x124c4a64c5b8942 0x2b861488ae0929b) (w 0x132262ec05d1079 0x1d2a62fc16509d6 0x36462b4c6188b2 0x318e184862698af))) (q (q (w 0x1dc20bdc17b1649 0x2a432d4b258ac2 0x158423d4c65815e 0x15741134c67823e) (w 0x59437b4c6983ca 0x145e24c6b8dd6 0x7c0bc81b8978b 0x3643364c6d800a)) (q (w 0x11143494c6f81ae 0x2ac3824c718886 0x1bba639c6570d22 0x31d663286550156) (w 0x31de2758165107d 0x182a63cc2910349 0x1d5c006800f0012 0x2c6e0078b1a98f7))))) (q (q (q (q (w 0x17463ec11f1079 0x31fe31c870d0d22 0x594321805d0d39 0x2a9e1fc8aa69903) (w 0x1eea615cc2b12e5 0x17463c4c8380ba 0x1bf408f877298f3 0x13ac0b28c78990b)) (q (w 0xbe4180878a990f 0x322e22583509913 0x98a646c0af0451 0x12a43534c8f8522) (w 0x13c4031883c9923 0x9940cf82289927 0xa5c048419f8b52 0x14fc2ec862084cb))) (q (q (w 0x1d0a107c20f03d6 0x15e229fc55d0ac6 0x1db22ecc47308de 0xd3c1a682c50612) (w 0x1bdc08f876c992b 0x1cba64bc1a70f76 0xfb264cc4f109d6 0x13b41a74c9b8116)) (q (w 0x17434a4c9d858a 0x32861818626993f 0x1af2651c0650371 0xa442d44ca5863a) (w 0x32a6250857a994f 0x18525d5c12d1755 0x34433c46158b7e 0x1f440c68b429957)))) (q (q (q (w 0x32be26f8860995b 0x32c60e881cd0d69 0x32ce1f9842b1185 0x32d62c884c10829) (w 0x219a65bc9db1211 0x4540da4cb986e2 0x164465985709977 0x124c25084cd0e8a)) (q (w 0x165c1bc850b0a12 0x1cf427487250b3a 0x137c3a081d309ce 0x9fc33c4cb38e7e) (w 0x12841238744997b 0x32cc1bc850b0cb6 0x1d0439e81d3197a 0x13a426f84e70e4a))) (q (q (w 0x22e2659c73f0dde 0x26d43da854504b2 0x1d0435a85ad099e 0x6fc0e981cf0396) (w 0xde449348b98522 0x1c944458741136b 0x1cf433c8bf50866 0x32fe37787b50ac2)) (q (w 0x26d454783791321 0x2fd421987250c4e 0x16b43a287410cf2 0x22e465f85a90b56) (w 0x1ce4659873f0522 0x16043eb8cbd0b02 0x323a45cc6950e0a 0x32ac131499183ca))))))) (q (q (q (q (q (q (w 0x1bbc3a181e50522 0x1c1445c8cbd0e0a 0x9642be42638d2a 0x9fc64748b98a8a) (w 0x32fe13f8c309967 0x1f5a5f6c29117d9 0x160439c4cc18b02 0x84c4034cc381b2)) (q (w 0x98c3a34cc5842a 0x331e00f89d284c7 0x1502664c0e508a9 0x12ac5aa43b5876a) (w 0x196e123865a8a83 0x23e2665c4eb0e7d 0xbac24f48f98576 0x1152175c47908fa))) (q (q (w 0xd0415c449f9482 0x982666c50910a2 0x333e0f282618522 0x2642668c1650e7d) (w 0x313a669c27f01a2 0x32f438286951986 0x1b5c66887470e0a 0x99a65ec70504c6)) (q (w 0x79434a82911956 0x2642661c7430dde 0x33446614cd584fe 0x98c36b8705197a) (w 0x32f666585a884c7 0x18f2661c3630db5 0x18c0d44cd1838a 0x146c1da851e99af)))) (q (q (q (w 0x178c310845b076b 0x1a5222dc5b70b76 0xf04666451f98ea 0x33661f98454999b) (w 0x229a66dc3790a15 0x25342c648a780ba 0x142c26b8a34929b 0x2dfc5544a358a12)) (q (w 0x4d455a82371112 0x2e0410b899a99bb 0x265e444899699bf 0x261a670c5510e85) (w 0x285426a498782ae 0x1e7e148879e89ab 0x285610a8219046d 0x2f62671c4af0571))) (q (q (w 0x74c4b94ce58252 0x1db2673c2550942 0x1cca3d8c7b1108a 0x1e12422c77909d2) (w 0x1dea674c5550ab6 0x6ea675c2c5171a 0xa941ef4ced80ce 0x158c4aa42a58542)) (q (w 0x65c0c787d092ab 0x33c603381bc99df 0x201a679c4df0e9d 0x137c3984cf587aa) (w 0xa5437f4cf789d2 0x11aa18fc31f16e6 0x123a5b9c12b095a 0xf1c5ff4cf98952))))) (q (q (q (q (w 0x2fce5f9857c99f7 0x33f62b1855f0de9 0xf3463a80ad0c9d 0x19642748662815b) (w 0x340605b823a99ff 0x382624c00d1891 0x16a2681c00f001a 0x13bc4544d0598a6)) (q (w 0x2c6e3b18b1a9153 0x341e27884e50e61 0x8da019c0490065 0x33ac3b94d0981f2) (w 0x34c3a74ceb8f0a 0xb1456a4d0b8d06 0x343e0ed8c8e9a1b 0x19da688c55b0d09))) (q (q (w 0x2f62689c72701ae 0x29a411d4d158262 0x19cc2ab86869a2f 0x346e250857e9a33) (w 0x347639c80af0de1 0x38268fc46b12e5 0x2f62690c005000e 0x3f46844d2382a2)) (q (w 0x226644c877a9a13 0x322a692c5510e65 0x15f2151c2a10546 0xc243404d2797fe) (w 0x33843a24d298cee 0x247c2094ce199d2 0x15142be491f882a 0x1cbc267873099d3)))) (q (q (q (w 0x1cf42b086ee9a57 0x3c30e4cfd99fa 0x1dc230ec00d0012 0x212e425873d0ab6) (w 0x185a688cd110cf1 0x34b60068009001e 0x1afc3ae871d0fb9 0x141c0cb8b429a5f)) (q (w 0x34ce2a28ca89a63 0x265269ac5450af5 0x65c283499582ca 0x34e60c38c489a6f) (w 0x1a8469dc55d0d1d 0x15742ac86f49a7b 0x34fc59286fa9a7f 0x33ae6758734964b))) (q (q (w 0x1cda6a0cb05034d 0x2ccc3514d4397ee 0x351618489a49667 0x351e3a985570de1) (w 0x1d4a5bacb750d3d 0x1dec3c4868713e6 0x2fac3514d498e2a 0x352e38a87890d0e)) (q (w 0x1eee38187bb0e5d 0x353638881650eed 0x353e37f85570f11 0x7626a8cce10b51) (w 0x1a7a6a9c109021a 0x1c426aac6a50db6 0x15643b641218242 0x1cc40e2863a9aaf)))))) (q (q (q (q (q (w 0x1bac2ab87149ab3 0x17fe2ff83929ab7 0x71431c80d10c5d 0x32ac3824d5d962a) (w 0x1f41db820e9957 0x254c4a8897d0b1e 0x1e0203ec27f01da 0x19826afc6f90aae)) (q (w 0x1ada6b0c6550ac2 0x358e007800d0012 0x358a696c75f1a59 0x157c3a54d638e92) (w 0x155439c4d658e72 0x155433c4d678ea6 0x27cc39f4d698d0e 0x18431f4d6b8cf2))) (q (q (w 0x15546b54d6d8e4e 0x359c3f687ff1a92 0x35ae50a8bd89a93 0x10543938d6d0699) (w 0x8e409c80b69adb 0x1efa6b7c973046e 0xaec4f84d71959a 0x16a24f8c19b093a)) (q (w 0x16043c34d7384ca 0x35de162849c9aeb 0xa7a6bcc3c307d9 0x293c4de4195832a) (w 0x14c2527c5230a5e 0x121a6bdc57b0902 0x27b26bec3e90ae6 0x14846be83e50906)))) (q (q (q (w 0x293c11c8bbf1af6 0x8cc1f284909af7 0x8ec24183f09afb 0x14944de857b1afa) (w 0x293e5278d7b0a5a 0x34de0ea8d37053d 0x35ee11883e70921 0x26dc3f0833b0a11)) (q (w 0x35fe54c83ee9afb 0x2a2c6c0c52b0f45 0x11d449882d9159e 0x2c405980fe9517) (w 0x15442a987709b07 0x352e6a5877a9b0b 0x19226c3c5590f09 0x5c26c4c6470aa2))) (q (q (w 0x1cca6c5c2550b8e 0x2b3c6bf4d439a86 0x5943be4d7f85b2 0x32943f04d8d8e2e) (w 0x1e8c5e489b1144a 0xb6456789a11532 0x35fa652c4b708ea 0x233c5634d7f88ea)) (q (w 0x3452467ca3315c6 0x4ac68f4ac78212 0x1dca68ac255109e 0x1cd268fcd851b0e) (w 0x11bc2434d439a86 0xabc1808a469b0b 0x25cc0f781710966 0x94c17b4a4784aa))))) (q (q (q (q (w 0x1dfc2a8878085ef 0x349669287349b0f 0x1dfc6c7c5590edd 0x26c41df8a189b23) (w 0xb641f74d9385b2 0x1efc00488d29b2b 0x21340b28c4e9b2f 0x19226ccc70d0eda)) (q (w 0x245564d9b98f2 0x53414f4aad801a 0x1e9a6cec23712e6 0x9545274d9f85b2) (w 0x36862528b42949f 0x27126d1c10703ae 0x1f3434f4da58676 0x1ddc64186449b4f))) (q (q (w 0x245a641c2650e22 0x15ea48bc02507ca 0x76c5f64da98a4a 0x36b648d87869b57) (w 0x27b26d7cce11ae5 0x87c5174db18942 0xa2c5174db39aa6 0x2f626dac10702aa)) (q (w 0x2f626dbc84f1336 0x23ea614c9731852 0x2d445804db9899e 0x27fa580c77f0eee) (w 0x1dd43b8876d0a6a 0x5542444dbb8ede 0x19f430e4dbd8262 0x19f6143829e8c3b)))) (q (q (q (w 0x1cfa6dfc5530ead 0x22526e0c76d0abe 0xc746844895820e 0x222e445874e9b87) (w 0x37163b7855f0e81 0x371e33f855f0cf1 0x37260b88db30af5 0x19ec3408c770ced)) (q (w 0x1924030873498ef 0x25de13289769b97 0x99a056c2230159 0xa444a942678522) (w 0x216e2ec885a92a7 0x32725c4c2b11711 0x110c5014c9d888e 0x171e12885c69407))) (q (q (w 0x3232598c08b1661 0x155442f4c8d8ac6 0x30de0848c3690bf 0x23ea673c4ad19cd) (w 0x11bc5b948fb8b5e 0x210e616884296e7 0x68a525c2b11495 0xeec50241a384ca)) (q (w 0x215e2ab8856940b 0x185230cc4690c31 0xabc2a0461588d2 0x22a614988a88a83) (w 0x2dd2686c4ed1a19 0x11a426a4d5d9aba 0x325e1488c9689ab 0x2412220c4411929)))))))) (q (q (q (q (q (q (q (w 0x43c51a490581ea 0x24de2258936946b 0x5c264ac5530ae1 0xa4449c417184aa) (w 0x25f6148897c9273 0x337a4cdc84f1335 0x112c4fc4cdf909e 0x2c062a98b0093f3)) (q (w 0x67a5f7c29117dd 0x13b400b419f8526 0xa4e14a8c8c802f 0x23ea634c29118d1) (w 0x110c4fa44e189c2 0xbf617e8a4a91f7 0x34324fac093175d 0xa444ca4a4b8abe))) (q (q (w 0x2ebe6298c96932b 0x24da646cc2d1999 0x110c48f4937852e 0x5e22380168887) (w 0x111e3c08b010edd 0x1e043a08b5110bd 0x634624491f8cca 0x325e0e28c589603)) (q (w 0x2d4c08482531a45 0x19ac617849c999b 0x214c6d74d0d8d4a 0xde44f84d238336) (w 0x11746298c990cc6 0x13ac34e89f189d6 0x33846b98d2319c2 0x36be27587789a47)))) (q (q (q (w 0x16a46e6c4eb0cc5 0x33841328d2307f2 0x32f66708265197a 0x32f42d484eb0ef5) (w 0x1a6a65ec26519c2 0x27cc34b4be597ca 0x160c2c086911a47 0x127455586269b9f)) (q (w 0x1d3438783f90866 0x1cbc3bb873f0d3a 0x1dec33186810efa 0x13ac27285810b06) (w 0x2aae65e8d7309e2 0x35226e8c1c51615 0x32f455585830b02 0x32f613f89209557))) (q (q (w 0x352660d8db31b6d 0x36c203ec43300f9 0x1a7439f89f107e6 0x314c275819b10a6) (w 0x1f24f8caab1ae6 0x1a04387874d01a2 0x13ac2c0877d0d3a 0x9942b282231ae6)) (q (w 0x1f655589f10b06 0x191c3bc8bad0efd 0x27c62ce855b0f0e 0x18f439f8bad0e81) (w 0x372424989f10e8e 0x27c62ce82550336 0x2dc19d800b1491 0x9415c89b31316))))) (q (q (q (q (w 0x10b41e18d8b08a6 0x2e2465484a11b62 0x213c0cd845d13e2 0x1f44258aab04aa) (w 0x27c60e2883c885b 0x2dd4267894d09f1 0x1514487494d8d3e 0x2e5465489db16aa)) (q (w 0x9fc34d869d129a 0x1a9433686910abe 0x167412a884f0d2a 0x17464b494d8b06) (w 0x2eb6320870d172b 0x157c31e8b950e09 0x2eb66e08dc5175a 0x2dc3dd8be910b1))) (q (q (w 0x1b6c0fe836306d2 0x20f408a8bbf0476 0x1c3c38b863900ba 0x21662c1826504aa) (w 0x316402e8cbd0c5d 0x343c5df4c9782ca 0x9fc02e883d022a 0x325c340864301a2)) (q (w 0x192c643877c992f 0x160c6418859192e 0x35340e2864290b3 0x9dc6278c8382ca) (w 0x6fc6ae8121145e 0x16745d6858310b2 0x2b8460148598b06 0x35c40ea8a2f04ee)))) (q (q (q (w 0x37044b981db03e6 0x2b8612a85650336 0x149469b800f1add 0x2b8465484a10a8a) (w 0x9544278859112e 0x1f44a6819b0b06 0x138203ecaab085a 0x1b6c387442d899e)) (q (w 0x2536653871090b3 0x1a22555cbc10e09 0x329c38b4ae181ae 0x1c1c2198674975b) (w 0x325e02184289807 0x343e2b88bf714cd 0x35be14482870d71 0x362e14482871635))) (q (q (w 0x3706084815502e1 0xf744f382c50e95 0x374e58587029b93 0x1c6a6eac3691939) (w 0x1f3438642a5854a 0x28a4383471b9782 0x9424686de8f9b 0x7e40ed80b717ba)) (q (w 0x1b8429a82370476 0x1b9415f8c550dce 0x73c3fd814d02aa 0x123622e82530212) (w 0x1ba26ebc129172d 0xafc37386e116de 0x2da6ecc6e50dc6 0x9a404581b317d2)))))) (q (q (q (q (q (w 0x376409482370476 0x9dc08381090516 0x94c03e848d053e 0x1cf42678aee891b) (w 0x1d1c3a187410e7e 0x7e407e4ddb8f62 0x1d8c5ee87569bbb 0x1d6c0ed846b13c2)) (q (w 0x13b43984bdd88d6 0x1dca6efc78d0ede 0x1e7e38a87810f3e 0x1b7c329853515cd) (w 0x1b8c37386e90dae 0x29f405b4ae78dca 0x8dc11c81330356 0x68c14f8b3717ba))) (q (q (w 0x3542573c07d15ce 0x343c27d4d518f62 0xfe43304d0f8ae2 0x14d43354de18e7a) (w 0x15ac4fd83f90cce 0x247c6878de1092a 0x12345738d50923f 0x1c44216870c95cf)) (q (w 0x36ea687c70f0e2e 0x343a6a8c77504fe 0x27f26ddc7b1194e 0x1c4c388870d1782) (w 0xa446f0c7050e2e 0x6fc14f823f123e 0x247e3d88ce11b76 0x247c6ddcca70e29)))) (q (q (q (w 0x247e67087b115ce 0x1ba43388acb1411 0x1b5c62a868d0dca 0x1f448f845d15b2) (w 0x28545cb4671891a 0x27fc696468d826a 0xa246238a9f0d9a 0x378248fc277050e)) (q (w 0x1ec4670891f194e 0x247c6b78dba923f 0x278a48fcce10f62 0x278e62a82870512) (w 0xa6414d891f19ba 0x123603e848d0ce2 0x1df43ba8c2f1719 0x247e67587448ce3))) (q (q (w 0x28263bc84e70ee1 0x2a7e3be84e70ee9 0x142a573cbf91085 0xc8c1bc890108be) (w 0x135c13a803f00d6 0x2d3c099822d0b0a 0x2c3c0b681b50372 0x30b42a58807182a)) (q (w 0xde43624bf983a6 0x2dfc0ac806b1202 0x22242578269046a 0x4a44248b43036a) (w 0xa6414483d50d1a 0x5660e98c2d17f2 0x1ac52e845d15c9 0x6ec4448833031a))))) (q (q (q (q (w 0x107c5c74235836a 0x117c15788511202 0x30b41bc850b0d92 0x1d0c00b8770895f) (w 0x2fdc6a186c30e3e 0x2154504401799c2 0xd8c48483af002e 0x5e6168ce1118a)) (q (w 0x19c63c386710e8d 0x2f041fc827f0c99 0x19e413f870490ab 0xfe4333485590aa) (w 0x21542c689fb0a6a 0x12bc338891f002e 0x133426b8587081a 0x8d408a8b4f026a))) (q (q (w 0x201c60a823f161e 0x5640e98c2d0a96 0x123403e8087057e 0x8d66868746802f) (w 0x65c573467187f2 0x1a3442ac8971086 0x74c0ac80170532 0x1f42468087057e)) (q (w 0x5663d885a8802f 0x2e2a246c45d15b1 0x2f842da835f0a8e 0x1c0c15d84610a62) (w 0x30842c0800b011a 0x6bc09980b711b2 0x2f040f982370472 0x2c8c386865718e6)))) (q (q (q (w 0x151e148870b0e0a 0x1e7c2a387af02b1 0x31540e581cf053a 0x1ebc03e80170b06) (w 0x4d429682368a8f 0xa740e7854715b2 0x1f400b858318aa 0x1c1438d87108a8f)) (q (w 0x1a363d782910e2a 0x160c14f823f0b52 0x5c3d887af0a8e 0xdac29d85ea8e37) (w 0x16ec27b899f06da 0x1ab4380870902fa 0x1e7e24a870f099e 0x285411c85190a61))) (q (q (w 0x1e7c145821f03e6 0x1a3431c82490496 0x1c4438686571556 0x1ec414887150e2e) (w 0x1f42c18c5508c2 0x92e38d8299002e 0x16a21b6c36d0bd1 0x92e3d887af0496)) (q (w 0x1c5c38888610e1d 0x1a0228cc2910b4a 0x137c3be870f197a 0x1c4465e86828d1b) (w 0x1a36414868d0f06 0x364627827f1ad1 0x1fb43ff8d671002 0x115c28c868d0b52))))))) (q (q (q (q (q (q (w 0x33740ad825315b2 0x92c09a8581036a 0x1f42c18c550a8e 0x2154403424b802e) (w 0x21c2d4451983a6 0x265a346c7af0a8f 0x1c6e5a18ae702a2 0x1e7e38784e70e19)) (q (w 0x1ebe33f84e70d01 0x1fb63a584e70e99 0x1fb454f89150f5d 0x2974266868d0f3e) (w 0x31540e985810e36 0x5c125807d0b06 0x2dfc557823c8d1b 0x1e7e0e981350376))) (q (q (w 0x5e43cf883300d5 0x4d40da88890376 0x1a342c18c5503a6 0x5e00b824b00fa) (w 0x1f62c1851918a9 0x1b82125cd1f1ae5 0x1b9c37486df1b72 0x1a360df824b0dc6)) (q (w 0x214c12546df90a6 0x1fb64d78dd88f5f 0x1b7c3d782bf0346 0x2ec433f46df8b06) (w 0xaec3e587710f7a 0x1ebc3e4876c8f5f 0x19023d7c3610576 0x133c270872d165a)))) (q (q (q (w 0x1cbc3f186428f93 0x1ebe3d787c90eda 0x347c3d7853d0f0d 0xd843f587308a7b) (w 0x1d3c22c847d0576 0x1e0c3bb876f0d06 0x384023853d0efe 0x4540d781ab04ea)) (q (w 0xf345ee8c19046e 0x6fc04887b11a3e 0x14f6661835c81c3 0x11c29e8b2d0e69) (w 0x188c0d781ab04ea 0x11ac5ab8c19046e 0x1e243c0877b0c92 0xa6c2c280e10ece))) (q (q (w 0x2cdc00b81bf039e 0x2dbc58d40e18dbe 0x9ac11b8129188e 0x375c36647af84ee) (w 0x76c22347af8f5e 0x1ebc6968129046e 0x111c6eb8d6e888f 0x2cdc070829f050e)) (q (w 0x161450c40e18dbe 0x16a40d180e0888f 0x3862c18d1f0f62 0x1a343d8824b0fd9) (w 0xa44687424b8f62 0x1c346a8867e8d1b 0x1a3468f81588dbf 0xc420acc0e1037e))))) (q (q (q (q (w 0x16fc2c385f1081a 0xdac0b081690932 0x81c65784f9098a 0x116426786db1616) (w 0x1c543bd86b90c92 0x1d943c487810ee6 0x72c0ac87850d8e 0x92c3d881bf039e)) (q (w 0x2dbc387415981c2 0x92e14887130e22 0x8cc049897908f5 0x8545ec8205022a) (w 0x9dc12585a88b7f 0x1e82125cd1f0f62 0x1dd453384590b7e 0x1ec43c387830efa))) (q (q (w 0x125c3ee45bf9a3e 0x35ac08a84790932 0x14e429b832b02c2 0x11642c68591098e) (w 0x1dcc38a877b099e 0x1b1c39087650f02 0x9dc2df824b0f0a 0x38468f87b1053e)) (q (w 0x1c320acc159002e 0x1c5c3898711169a 0x3843d885a90522 0x36ec68f8159047e) (w 0x56607087b11a3e 0x92e2c885811805 0x1382195c29f04ee 0x56419584cf037e)))) (q (q (q (w 0xa4438b870f099e 0xcae3d885a901c2 0x1ec41958ca70e19 0x16043a5432b81c2) (w 0x133c33f88730866 0x125e3ba870d0eda 0x38419584998aa6 0x154c4a6432b82b2)) (q (w 0x1ec419584e18ede 0x10d42c5432b81c2 0xdac1b645378a76 0xa0408084f706d7) (w 0x1ab43808709099e 0x14dc125842d0392 0x133c24a86390cea 0x94c1278b2302fa))) (q (q (w 0x38419581590f62 0x1c3a125c7b1194e 0x3843d8824b194e 0x125c07087b1175a) (w 0x38424c815901c2 0x3843d884e102b2 0x21cc2c08bb28497 0x1dec26787150d0e)) (q (w 0x1a8a195c7890f02 0xcaa1b6cc5900ba 0x38607081590496 0x32920acc10919c9) (w 0x26845608d7f02a2 0x34946e887788497 0x9942d485511b12 0x384195c45d0496)))))) (q (q (q (q (q (w 0xa7a24bc853002e 0x133c59681bf110a 0x1b9436a86350a6a 0x92c24b86e1057e) (w 0x125e00b80e108ba 0x1e1c37485511ae5 0xafa24bc853092e 0xcac6d641a38346)) (q (w 0x125c0d182650657 0x68e429801701c2 0x68c6c38d730dc5 0x36f466e41a390a6) (w 0x11740d18ad904a6 0x139419541a381c2 0x163c2b38b0c8657 0x125e0e2827f0866))) (q (q (w 0x5c62a88250655 0x2b1a195c1a301c2 0x1234195449984a6 0xcae07081a30932) (w 0x123438882911339 0x68c24c832b1b0e 0xda46aa41a381c2 0x1a745ba86310d26)) (q (w 0x1a74691866c8657 0x36044d844e18d22 0x2cc40e845306ea 0x11d416c8acf1516) (w 0x2c5414745398b02 0x14ee38886830eee 0x363435288a70c95 0x14e46e945678f06)))) (q (q (q (w 0x315438781210c72 0x31dc6ae828e8b7f 0x18d658284cf18b2 0x190c39784970e99) (w 0x14e42d486350d02 0x209442985bf0b02 0x3840d1858318aa 0x160c62a853b002e)) (q (w 0x214c41285670346 0x125e0d1858318aa 0x337429681cf096d 0x8f229cc135046e) (w 0x2b64444852d1b06 0x4d429c8253053a 0x38400b81a3092e 0x125e195869e8347))) (q (q (w 0x1d5229dc28f0e5d 0x1a9439b864b1a8a 0x1c0a2b3c7830efa 0x33722dfc70f0f9a) (w 0x123431ac253039e 0xa744448d82891b 0x14e62968539047a 0x1cd4346cdd10c91)) (q (w 0x1e04346877a8d5b 0x92c356468d8dce 0x1b9c3c0845d0ef6 0x68c00b80e10f12) (w 0x19240e2836c8d5b 0x1ab42c1877b0e2a 0x68e0d187810dce 0x12dc29c80e1091a))))) (q (q (q (q (w 0x3840d181350c6a 0x2a7428540e1802e 0x68e08481d70a96 0x347c0438d05057d) (w 0x2fac3bc436d81c2 0x2c12246c6850e26 0x12de02c8abb1016 0x14e633b84330e4d)) (q (w 0x18d618182d91201 0x34c49684150e66 0x1de435087510866 0x16a42a887870d0a) (w 0x3841b680870b0a 0xde449946ad802e 0x3264363c2d91582 0x11741b686ad0dd3))) (q (q (w 0x21c15f80e1002e 0xe5c5aa46ad81c2 0x1e1c24686a08e03 0x151c22e86e8891b) (w 0xdb400b848d0aa2 0x12363568c5501c2 0x2fd420a86350e69 0x1dec3a98bb301a6)) (q (w 0x1a8c6a586870b0a 0x5c24687890dce 0xae21b6c0e106da 0x123621d843d1712) (w 0x151e08482531129 0x1ab607080871a09 0x1c3433f884d051d 0x154c374c7750eda)))) (q (q (q (w 0xdb42c18c550d5a 0xdb42c18c551a96 0x1a946e7869c8d5b 0x18d438147098cda) (w 0x1c3c0698bf5082a 0x1c5c3838c030cea 0x172c00081268c6b 0x607a85bd0baa)) (q (w 0x423284690809 0x6a40c1820b0286 0x59462c8995189e 0x134c30685d68003) (w 0x57419a821103d6 0x3b406a85910b1e 0x2fb42198c4f01de 0x1df4340866304fe))) (q (q (w 0x62758000824f 0xa3c33d4143824e 0x315c0a187550e9a 0x88c25b87090c6a) (w 0x315423a850f09e6 0x3640004143810e 0x160c2c081428003 0x38400b836d0d5a)) (q (w 0x60e274872c8287 0xf541358129046d 0x74c6168bf90532 0x232a0f5c0e10286) (w 0x8c42578ccd0e02 0x146460884d70266 0x210c61685870e36 0x50c105c1d30a8e))))))))) (q (q (q (q (q (q (q (q (w 0x7ae0f5801701c2 0x14c20acc25302b1 0x1f1c15c83991af2 0x8c41168b530a16) (w 0x94c52e84d71822 0x160c03e84610e36 0x30b40cd801703d6 0x1f6070814303a6)) (q (w 0x11745608ae500d5 0x1ac1d38a7483d7 0x22240f5879f01f6 0x1f409a81b50376) (w 0x5c070814303a6 0x1f64178972802f 0x3866378c570d2d 0x251a0a1c06118b1))) (q (q (w 0x8461ac81eb8576 0x2c7a19ac16d1891 0x8dc66e81f903de 0x4a4444436d826a) (w 0x12be0fe8c1888cb 0x28ca2e5c0b10ff1 0x32522eac23d0126 0x2932306c239047e)) (q (w 0x160c68f46ad8162 0xabc1dd8c348e03 0x139c3124709875a 0x1c24465479f8c16) (w 0x11960e884648e13 0xab415a833b11c5 0x6d23d0c9c506b2 0x260a3d7c1d10252)))) (q (q (q (w 0x60c3b647c78126 0x1f2644e83588307 0x60c27384ed0e5d 0x1a6c273869c8307) (w 0x11c01f85b48f97 0x28cc00e88908b6b 0x1c00285810b0a 0x1f762018a388f9b)) (q (w 0xd823e6c1330f99 0x1fb601387e3938e 0x1fe634e84490e7d 0x35223ffc31711d5) (w 0x257a400c81f04aa 0x32e4475880110c6 0x16043f487cd103e 0x1fa42c0845d131a))) (q (q (w 0x2e3c52d48018b0a 0xe5c16b82b9087a 0xfb44a183ef0bb2 0x200405984030fba) (w 0x1c9a3eec7d705af 0x200663886970896 0x2cc20183ef05b6 0x1b1216bc2d70fba)) (q (w 0x1f764af83791176 0x19b43f3827f1871 0x1a7c35086910ff2 0x376a405c2d71072) (w 0x202c224870502ca 0x206c16b881f0fba 0x26342c087e90ff2 0x1f763f4858108ba))))) (q (q (q (q (w 0x7c00e85811465 0x1f763e680070fba 0xf462d183d1174d 0xd6a3eec5850fb9) (w 0x267a405c31715c6 0x1d9c3ab875f13c2 0x202a417c3f311ca 0xb5c003882f06e2)) (q (w 0x2cc16d83ef0b02 0x19c448480b8fba 0x202e002880b0266 0x20be34c844b0e55) (w 0x25641f7839713b1 0x112c396484d91ca 0x356421648558d36 0x112c39787310e6e))) (q (q (w 0x215416b8837092e 0x1c4058bfd104e 0x10b62c087dd0166 0x202e2cf85991b4d) (w 0x218634f844b0e61 0x6ec0de81530669 0x10b62c2842c866b 0x2cc473842312bd)) (q (w 0x169c6a048638fba 0x2d4c3e281bf0b46 0x1c5198115025e 0x2cc42682d70b02) (w 0x218c41387dd105e 0x4be3e68585085a 0xe4416f83a31535 0x4be3ee812f0272)))) (q (q (q (w 0xe644ec43a38fae 0x10b6472895907de 0x19ec3aa8c5710e1 0x202c222874d0e0e) (w 0x1d2c222869a8fbb 0x8ec11f87dc9017 0x4bc40582d7106a 0xe7416d83ef07e6)) (q (w 0xe8c059842d055a 0x1d5422286a48fbb 0x1f7400f8ad0909b 0x2cc16d83ef11ce) (w 0x19c56847dd8746 0xb6c47383ef0fba 0xeb42c183a30166 0x200455e800711ce))) (q (q (w 0x1f761d180b3025e 0x1d2634c84450e91 0x2a823eec12f0fba 0xb6c3d04863800e) (w 0x2cc216837b1002 0x1f741d1812f05ae 0x240c191895e85af 0x200216dc005056a)) (q (w 0x4bc16d82d710c6 0xb5e3ee83a30166 0xff41d6852b0921 0x4e41c88a3905be) (w 0x1c09783a305ae 0x177c22586b2825f 0x1a94225873685af 0x177c22286b685b7)))))) (q (q (q (q (q (w 0x2efc5b889988723 0x111434f43a393da 0x2e5431f442d8e9e 0x11143a686d90e0e) (w 0x1f7607283588db3 0xd7a438c3fd07ca 0xf9c3ee48858086 0x1b6427047dd8732)) (q (w 0x22143ee46d993a2 0x1f761cc80e507ce 0x22561f287c111c9 0x22ee40080650db1) (w 0x14c411981bd0db1 0x22ec1a1843f078e 0x160c505889508aa 0xe443a487dd109a))) (q (q (w 0x2256400812f0162 0x1fd630287f50019 0x1fd245dc1f31565 0x1fd63a486d91092) (w 0x1fd2462c54312d9 0x23941f483551176 0x1f7444a837101ca 0x1d242c1884d08c2)) (q (w 0x2c44008391085a 0x1f762c087d7025e 0x1fd642686d90859 0xdc407283991191) (w 0x100c1fe87c2912b 0xe9c54084af0a62 0xc643ca44af83fa 0xe6429782b911a6)))) (q (q (q (w 0xd7403287f48f2b 0xe443ca88c90632 0x22542c18461095e 0x1f74466812f0e92) (w 0x160440085810fae 0x1a6c3cd86a08f2b 0x1f5422485de8f37 0x1cf4224869a8fab)) (q (w 0x1d04224869e8fbb 0x21fc1e8899e8feb 0x112424a86a11076 0xfcc5ed43d19072) (w 0x23345ae88c8912b 0x1dac4fe87669177 0x11143a848cb8ec6 0x10b440589fd0f36))) (q (q (w 0x1d34222869c8f37 0x1dac1a5876691b3 0x239e3af87630eb6 0x133c2cc89e10b15) (w 0x100c2ec49038ed6 0x250e2258732923f 0x253634e844b0e5d 0x258a4a1c9430d41)) (q (w 0x260e52d8979872e 0x1a824c6c40114e5 0x27f24cac751088a 0x9fc2c6499d87e6) (w 0x133c4fd87050cf2 0x1fe43f3883907a2 0x1e542cc87dd0fea 0xc5c10843d18b0a))))) (q (q (q (q (w 0x1dac3c388e508b2 0x23c30642118efa 0xf84214803f100a 0xc5c1ae887106b2) (w 0xfcc097859911ca 0x267e4fe87628c1b 0x12541f982110c1a 0x16644f0879c8423)) (q (w 0xfcc10880e50c1b 0x23c3d5421187fa 0xf84214803f0c46 0xd7443883590576) (w 0x3944728459062e 0x8443b3877b0f0a 0xff4097859f0b46 0x84446588d68423))) (q (q (w 0x8e2108c40107e6 0xfc402808f0f52 0xd6443883e106ae 0x1664472831706ba) (w 0x3941f9812f0b3e 0x1d7c3c08b5111ae 0x84620083fd0422 0x1b7e2c285990dbd)) (q (w 0x1e5410887730f2a 0x6e452b421187a2 0x1e1c22c89468f3b 0x1ea624a8599174a) (w 0x16640df81c50f39 0x1ea432184fd0f3b 0x1ea62d18599092a 0x1eae2cf85a308ed)))) (q (q (q (w 0xcca465c5990b19 0x1eac24d88cb09a2 0x1dfc388827f08b2 0x1d743bb8b510f06) (w 0x1143d486830e3a 0xd4c1aa842901be 0xebc1cb83e90576 0x161420687950b3e)) (q (w 0xd8c1e885cb079a 0x1daa06fc21108aa 0xcce3af875b10de 0xd8c19980df01c9) (w 0xae206fc21108aa 0x106c1f482cf11ce 0x126e215843d0876 0xd54022879d0a79))) (q (q (w 0xc741cb83e90852 0x1dec311864901ca 0x37c3b387890f02 0x1e54097849b08aa) (w 0x37e1e882110b96 0x1e5406f86df0ee5 0x10ac4ce895681bf 0x20dc24a834b099e)) (q (w 0x21844a6894305b6 0x168c2cc80df10aa 0x9546db40df8f2a 0x39447e82118a92) (w 0x32e4475845506ea 0x37c2c28795103e 0x394108896c87a3 0x100c4b785d906ea))))))) (q (q (q (q (q (q (w 0x37c2c2879507a2 0x23ac60b88f08423 0x2b221e8c81f01ca 0xf4420183e90bb2) (w 0x10f421d841b083e 0x37c3ca812f0422 0xf4620d8b388423 0xabc17e88f108aa)) (q (w 0x1fa44178b091306 0x37e3ca80df0422 0xeb4049890b0471 0x8461fe83f31376) (w 0x1f041f880b10721 0x7ac40087d7025e 0x1d2440088e501ca 0x236422c821107fa))) (q (q (w 0x7ae3eb880b132a 0xd8c4268ba511b1 0x1e542cc81eb08aa 0x37c405842d092a) (w 0x21341a588d883d7 0x265421681eb0856 0x5c20f5c0df0f2a 0x133c4e082118926)) (q (w 0x15244b7836311b2 0x25b44268a5b078e 0x26340f588350806 0x202c400842d0e92) (w 0x1e542cc80df0fae 0x7ae17e837e81bf 0x207c4758a211019 0x23d43eb837910ce)))) (q (q (q (w 0x1f5c43389cb15ea 0xdfe06f8379025e 0x126e362846f1505 0x13464e5846f0d91) (w 0xb3c47183418682 0x6bc38d453d8f42 0x201404788d3047a 0xf8426b8357007e)) (q (w 0x24041ae887111c6 0x134424d82b5087a 0xde409784030802 0xad62c2837f01be) (w 0x272c470846f0571 0xd5e21e843b083e 0x37c1bc82b51186 0x151c6cb42b586fe))) (q (q (w 0x68a362c58303e6 0x161c23581a384a6 0x68a362c8d30d8a 0x74c1c88ae7095e) (w 0x118426b86c500ca 0x238c19d887106ba 0x239420183790802 0x4bc15a874901be)) (q (w 0xf1c60d41a386fe 0x12be3a488c3087e 0x26f45df8b73108d 0x339c2928a3c8d8b) (w 0xacc4c08509137a 0xde429e892f095e 0x230c15a874906fe 0x14120d1c0df0346))))) (q (q (q (q (w 0x1fa215ac46f08e2 0x2c4c147437f8346 0x2792257c6770e06 0x316434845058702) (w 0x2b9c25781bf0896 0xb6c06f8547160a 0x82c41381a3129a 0x68c400858101be)) (q (w 0x238c26b858506fe 0x25bc22a840111ca 0xdfc400882f01be 0x2ce4497420b8346) (w 0x82c21e88e50836 0x68c06f882f1002 0x2454381420b86fe 0x25e2364c7270cee))) (q (q (w 0x20bc400890911ca 0xdec1be837f0346 0x1c1206fc0df0416 0x1a420d1c44918be) (w 0x68e2d181a3116e 0xc0c24c8ad91036 0x2dc1dd80890852 0x133c3eb812f0816)) (q (w 0x2a6416887e70fea 0x82e06f87e9103e 0x10a21bfc3bb0815 0x68a1ddc31d126a) (w 0x206c034835d0606 0x261c56c41a38fd2 0xdfc1dd81a3156a 0x2a6426782d10416)))) (q (q (q (w 0x16043f3845d0ff2 0x16143fa881f025e 0x11543eb87e901be 0xeac12a87c68417) (w 0x8e236fc7d70b02 0x1f54044808f04aa 0x4bc36f83bb0852 0x207c4758317080e)) (q (w 0x82c3f487d708aa 0x1fa440f87d7187e 0x1074007420b81be 0x142424181d5053a) (w 0x68c1ae84cd1506 0x1fe440f881d00d2 0x1f5422e893d0b0a 0x1604513837f0776))) (q (q (w 0x1f5c06f820b1186 0x6d20d1c12f0fd2 0x4d4419817903a6 0x289c1bf83bb0346) (w 0x230c3eb80df0b0a 0xeea0d1c20b0fd2 0x1f4c034800b0756 0xd742c0837f88ba)) (q (w 0x128420388eb0676 0x4bc46181a31366 0x37c3f4881f0fae 0x207c105848d0416) (w 0x2a620d1c0df0fae 0x3fc560420b9b0a 0x107616c8a9514ee 0x117407f8d831391)))))) (q (q (q (q (q (w 0x2b0409a86c68dbf 0x100c20086df0f46 0xb641af8043083a 0x11d40978acf0fc2) (w 0x1c0a363c1a301be 0xcac2258d5918b2 0xcae582894d10c2 0x12641958ad9160d)) (q (w 0x169c2c0845d0b0a 0x1a4224cc6c701be 0xfa236fc7030896 0x1e2c51f47958836) (w 0x10ec15c82d5094e 0x100c2ec896f087a 0x12660d180df0932 0x2002364cd2b0d91))) (q (q (w 0x1eb224cc6c70932 0x167c2cc831b07c2 0x23941f9896f106e 0x37c15a81a308aa) (w 0xc6e36388010932 0x2e1c24188830a15 0x209c582831b084a 0x2c5198115026a)) (q (w 0xb6c29a85a30b4e 0x25bc41b845d1286 0x1b1c0d188010b0a 0x10a218dc49901be) (w 0x142c541829d143e 0x2ddc0074425874a 0x8f411d81f1053a 0xe945c384250906)))) (q (q (q (w 0x1154472831b05ae 0x24f40d182b5025e 0x37c363880108ba 0xf943d6431b8932) (w 0x167c2cc845d0636 0x115416d853507e6 0x68c4b7883701be 0x20042c086c71286)) (q (w 0xad4400848d0d8e 0x68e06f86c70932 0x4d44138abb10e9 0x1b7c2d185a7022a) (w 0x37c400894d0b0a 0xa7a18dc1a306f2 0x112c599823f1ad6 0x140c4448827095e))) (q (q (w 0x36c418d84890926 0x172c16b859f0b32 0x1fa4097837b11ca 0x161416d8943105e) (w 0x200406f845d129a 0x20042c081a306f2 0x15f218dc1a306f2 0x2f2414e8bbf108e)) (q (w 0x4d43e9888902b2 0x37c2d3832b160e 0xb5c22e85850636 0x1fa40d184530b96) (w 0x20042c0812f1002 0xb5e1cb80e482b3 0x117412584031362 0x11d4567831b0346))))) (q (q (q (q (w 0x15f2195c15901be 0x11744d8824b1af6 0xcac4728d9307de 0xc6c23a8acf05b2) (w 0x68c0ac837101be 0x2dd4224863c8657 0x109636d87f5038a 0x126638284490d21)) (q (w 0x1fd40d183630849 0x114214431b8636 0xd541a9882d1122 0xc6c40d81350922) (w 0x1f5c06f81590346 0x1752212c45d0ff2 0xc6c40d8135016e 0x3943fc8425073e))) (q (q (w 0x1f5c40f87e70b0a 0x5640d1812f0656 0x1f7c590412f81be 0x11d45678a951362) (w 0xc6e0d1844d01be 0xc6c3eb881f0fbd 0x4be09781590346 0x239418dc3991361)) (q (w 0x37c23a8acf01ca 0x4bc0d1815906e2 0x2b1a06fc12f1982 0x112c376412f930e) (w 0x310a0acc0df0d1e 0x20dc1f985351136 0x167c2cc896f08aa 0x68e0ac82db0fd2)))) (q (q (q (w 0xcae00580891561 0xe5c4ac83ed016a 0x37c2298b8f073f 0x10961bd882f0fd2) (w 0x22419583370851 0x1fa406f83ed16f2 0x20dc4b5885a8897 0x2f3c225838115ba)) (q (w 0x5640f285a30b32 0x109443084cf06c6 0x114c16d894d0dbe 0x5664a185850346) (w 0x23920d1c23f18d1 0x74c38d4425862e 0x8fc28c80688897 0x15b629a856d0a33))) (q (q (w 0x17562c2859f0b32 0x19a428c80a918d1 0x37c2ea86fd0d46 0x58423345198b0a) (w 0x9fc62785370ae2 0x91c31581dd0d0a 0x1b0c3bc86fb0f0a 0x1dc433386a10e3e)) (q (w 0x37c2cf85990a32 0x15b438a41618196 0x167c2cc81610e26 0x79431541618b0a) (w 0x1a9437f87890cd6 0x10a40b087870e2e 0x257c2c280df0776 0xc9c1f0815906ba)))))))) (q (q (q (q (q (q (q (w 0xd6447184d1099a 0x56415a84250fc2 0x586200840307e6 0x65c42e8193053d) (w 0x6521f0c0df09b6 0xd1402a885d0322 0x100c06f842511ca 0x267c3af40558776)) (q (w 0xfcc1f080550eae 0x11740ac81610496 0x304437341918806 0x41c0c98ac5027e) (w 0x256c1ac84db0576 0x1dcc3bd842500aa 0x37c0c886fd0ece 0x5640b0824b0b0a))) (q (q (w 0x1e1202ac40308ba 0x199c27d86fb1296 0x37c2cf85990efe 0x1540c8c40307e6) (w 0x100c22e81590496 0x22c4335405582c2 0x1c5c35286ff0f12 0x167c2d3819100aa)) (q (w 0x584125858501be 0x156201845d02b2 0x56402a84231509 0x586123864e80ab) (w 0x37c224868f1146 0x32c66a866c8323 0x37c224868f0852 0x6541c083da832b)))) (q (q (q (w 0x1ffc05683590576 0x1a3c35081911072 0x207c3f384990892 0x37c2cf805504c6) (w 0x1561f9858502b2 0x1d5c3af860d0ecd 0x100c1fe824b01ca 0x6561bc83f308ba)) (q (w 0x193c0f2824707a5 0x1a3c350887f0d46 0x207c24c84491222 0x37c02a819504c6) (w 0x2de202ac58502b2 0xd4c21481958112 0xeee1cb83ed07d2 0x1540ac845501be))) (q (q (w 0x394199875687a7 0x92c22a836307a6 0x56402a88c308ba 0xf4e04484288667) (w 0x1d9c1ddc3bb01c9 0x56422a80df0666 0x17641dd433380aa 0x56422a80df0666)) (q (w 0xd4c4c4433380aa 0x166452280cb0852 0x146a1ddc3630b46 0x1f7447e883b0a66) (w 0xf6e350881f0b3e 0xf6c1dd83810a39 0x20e433680ad04fe 0x1a3c35081e50322))))) (q (q (q (q (w 0x1fe43fa8449099e 0xccc13187e70932 0x15422a88c306ea 0x56406f858508ba) (w 0x11240c886a080ab 0x56606f82630932 0x26dc19d88d10a11 0x6463f08ac11b3e)) (q (w 0x37c34784450de1 0xfcc44d8c408667 0x20042cf85991186 0x265441a85350666) (w 0x33643cd43bb80aa 0x20043eb83bb0496 0xeee22e8055106a 0x92c26788651015))) (q (q (w 0xeec1b18379085a 0x168c2cc88d908ba 0x15441a88010fae 0x1c1c22286908777) (w 0x1541dd884c87b7 0xccc1238c408777 0xfbc01180b487c3 0x37c16c8a951582)) (q (w 0x10963eb84031002 0x45408f833513a1 0x2afc2c383330e92 0x2704249857f047e) (w 0x23241f480a306aa 0x202c47e83bf0a92 0x236422e84cf084a 0xbf442683330b32)))) (q (q (q (w 0x394216837106c6 0x20043a487d70806 0xeec201896f1186 0x15602a88010fae) (w 0x152056c0ad0a3d 0x74c40e43bb8b02 0xcec2958a070a12 0x1f8416c81911b3e)) (q (w 0xff402a880101be 0xeec3eb874911ca 0x236443b89d08323 0xf6c22580590666) (w 0x126c26b835d1016 0x1004400819111c6 0x1f5c4b7874911ca 0x6461dd80550b06))) (q (q (w 0xb641058303139d 0xbec405420b8fc2 0x644216820b05f7 0xfcc46c8801109a) (w 0x25bc41a8c41048e 0x6461dd83330fae 0x1f844db83190839 0x6460c884548417)) (q (w 0x231426788651069 0xe644d8884d1016 0xdc4072842d11ca 0x6441b1837906ea) (w 0x20042d1859911b2 0x1541dd87d70e92 0x1f8412382fa80ab 0x2e241a588608323)))))) (q (q (q (q (q (w 0xb6c4a680550856 0x239459c89ca85f7 0x141402a843d105e 0x14d4215834b10c2) (w 0x253442a805505b6 0x20bc21d82b905f6 0xf4216dc055087a 0xb6c41b88f1094e)) (q (w 0x239421d82b91286 0xb6e02a843d105e 0x1d6a17dc2b517e1 0x23b415c43199206) (w 0x10ac47388e48777 0xbec2018055087a 0x176418c42fb80aa 0xd5c1dd83198ebe))) (q (q (w 0xbec21d843d0856 0xb6e2c0805505b6 0xae417a844d0f29 0x20bc02a843b087a) (w 0xc643ef42fb85b6 0xbec1bc844d0856 0xb6e2c082db00aa 0xb6c3f3858502b1)) (q (w 0x12c420f84d882b3 0x23ac47884a71486 0x10f415c81591072 0x1fa402a881f0876) (w 0x10641ad415985b6 0x5662c0815885b7 0xbee3f08339136d 0x1f5c02a83790a7a)))) (q (q (q (w 0xc660ac87491002 0x236418c834b0859 0x21344ca88350856 0x15aa1a5c15900aa) (w 0x30f21abc59f0b32 0x20041f988dd0322 0x10b43eb88350666 0x56402a87490632)) (q (w 0xeee0ac86d88323 0xe9c5a38aa90a61 0x160c1dd88870722 0xd5c299846101be) (w 0x82c405849507c2 0x10b43eb88010696 0x56441a884d0632 0x1f5c40081910f4a))) (q (q (w 0x20043eb8a8d02b2 0x64602a845102b2 0xccc2cf85a311ed 0x13744a2431982b2) (w 0x56440080551066 0x116418c834b93a2 0x124c46c880b132a 0x1543a48a3f13a6)) (q (w 0x64420187a50416 0x37c0ac87d71002 0xd5e46388fc8633 0x82c02a87490632) (w 0x20040c884030f4a 0x2b5218cc1590fae 0xaec1a5859f0b46 0x202c19983391202))))) (q (q (q (q (w 0x1d2449789d30926 0x100c3d2820b00aa 0x5643eb88010322 0xf1c543433381be) (w 0x100c02a80df0732 0xd2e0ac87d70322 0x10b447e84cf12c9 0xc641a582b90666)) (q (w 0x16643d2820b08c2 0x64420188010856 0x1543a4884d0fae 0x2d2105c15911b2) (w 0x29cc55188cd0f4a 0x100c40080df0416 0x37e0ac87d70322 0xef41e389b111f9))) (q (q (w 0xde41ba80e50417 0x1d240c8840301be 0x1540ac87d71002 0x1cd4346878880ab) (w 0x566002832281bf 0x2ed20c8c41908a9 0xc6606380c90136 0x28ea199ca5115bd)) (q (w 0xb6c1f4434b8942 0xe460a68be285b7 0xeee62d84a10912 0x100c4ef83991345) (w 0xef41e3853087a3 0x100c2ec820a87b7 0xf8617a83e88417 0x316220cc5570ded)))) (q (q (q (w 0x329a212c77b1b96 0x18da216c0550aae 0x111637686f70286 0x1df432581430e6d) (w 0x1094222842d0b56 0x1542d441439932 0x1bdc1478672884b 0x16ac3c1442d8dfe)) (q (w 0x23ec3aa44458b5e 0x1d52224c77d0e6e 0x138c3bb444b95c2 0x222c3a6444d99ee) (w 0x1256123866288cf 0x154224841308cd 0x12666068a7688cf 0x1f0c14f81bf0285))) (q (q (w 0x2aa429883db08c6 0x941f382e308fe 0x2604471414396e2 0xef4295843f0922) (w 0x11fe15a8b7107d2 0x160c3ec8143160d 0x50e22882b5125e 0xb8c0a186350d21)) (q (w 0x126423f8b71004a 0x160c22882b5125e 0x16ac5b1414380aa 0x18943ed86230aae) (w 0x22f435986b70d56 0xef421f898111c6 0xad45b883ed074e 0x50c035889089a3))))))) (q (w 0x1f6423f84d1004a 0xad449784990b06 0xa742be414388a2 0x258c4c085230a12) (w 0x50c1e88961087e 0x50e2288b71056a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915281890429065996001294),(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80273610948624),(11,136351723815006),(25,130305953980587),(28,11543896205),(42,95),(45,2951834862553510510599),(54,13825851535),(55,14362787991),(62,8486331036855090684078),(67,1974335),(72,516126),(79,8043298378478862450710),(86,117659958435863),(92,517963990832963654),(93,9187568539678377894089),(106,3394610770115943407635),(111,1117024662809067640),(112,14630215707),(113,14631256219),(114,125358554357967),(124,91819019944070),(125,94018043199622),(126,98416089710726),(127,124804368777350),(128,14905419600110310195234),(129,95117554827398),(130,99515601338502),(137,155187038391655169126636708700255273943074),(140,2089335797133173826439968242941962),(144,1080966169043017775),(146,10847144907794660253702),(147,21269960404584078948607375684787232794),(149,1121528810917257389),(151,8929264587446643253417),(157,8523413684433464967302),(158,1035923583082487942),(159,1035927981128999046),(161,4929222287587486753331813545328778),(164,59817693991661355734168767835734081606),(167,102266997956777),(172,119860459298951),(176,66524279136286),(179,2170465435547780508135207559380998),(181,10994736874783114616842),(184,1121529363692970164),(186,102266259734699),(187,95669055742090),(188,102266125508746),(189,584369360696313373854480572554),(193,15436726383),(200,986407079811612875),(202,7969961829223346954391),(207,21270041489642748313484682375377141782),(209,833229156942012438),(245,9187568551772603138252),(246,11289920815357093109778),(255,837769598330101906),(256,119309226336310),(257,56826413423925238221193362),(258,1089973376486105234),(261,75264487703579776154984648),(263,36272091640008663909163026),(264,1121529360404611177),(282,8486466157484671156312),(293,74962330121229603585056975),(304,32989308665898),(305,117660227911766),(306,516143),(307,32438948806682),(326,4353949547791886106646),(327,4612167936026263920666),(328,516155),(329,391843957598109727),(337,495439394216599566),(338,963835197752107030),(339,194621209395299),(341,14794739153262386675778),(346,16175112400),(351,95663820357678),(352,2089335804690251633263741172465674),(357,517963990765748250),(358,12027736546106405347334),(363,8412701704141611344079),(365,547235694022723810578241470606),(373,7301964598591474088643648282755110),(379,1121529364296949929),(381,8523391177432659263695),(382,136905439715529),(386,2028466291749516073564784185065478),(389,11677958207),(392,12175256455500821782538),(393,12175328513094859710474),(394,12175328519691929477130),(396,1115157053278122909712430984547846095248736273),(397,8966158070098450620623),(399,1491007),(405,66499000698578074529357971),(409,1121529362619465917),(410,68915671633582329186009230),(416,74962293214230107192426696),(417,8154384220769223819403),(421,75264524642109967430238414),(427,616567288431679170618871972040),(437,122407908650548009959440401),(438,8523422685585540047023),(443,132505044328590),(447,2698705989444629081704587680919138537743442054),(456,136905372278951),(457,12470512451469814947858),(458,12470512453668838203410),(462,133604085973038),(463,544759813944153052777155231926),(465,616566683599793943935553298610),(474,921064870356481043704182112306),(477,9187564043226314096814),(482,1121515614361501830),(488,75264598474116210959696072),(489,8117553796212874993811),(490,8412566580757278351528),(491,11811659833),(493,1094498969097773234),(496,972895731106586825),(501,134706416525492),(514,486447590205251631),(519,9187568547375093317812),(524,100063679275114),(526,8523368657784717525126),(530,70376663924798),(531,819754099772031030),(534,819687571398713370),(544,69517293321412793862840334),(545,2332724720236450689190755142156294),(546,16107184249),(547,8929197027406663696571),(548,981897976786681882),(549,119855089410075),(550,131955220668495),(557,1382809557453466362643725646629494470992003106),(558,1982691),(559,136355079839911),(560,1884387),(561,136355885326525),(562,1085468127255666827),(563,72543592885085994123493402),(565,8412557571359201657000),(582,1085494519091929307),(586,66527567487031),(587,131955220144158),(588,8597155634077878247562),(589,9150670554527931392200),(590,4353827965996116467737),(591,75264561580636860640329936),(599,7600896296625684201519),(601,1080992019110232232),(602,1117020816129196200),(603,1085494518218088463),(617,13429734148749316948012),(618,307042983687456028022492430370),(620,8855486620551492485288),(621,16108069036),(622,15906611372),(624,981886981737144350),(660,134704335896755),(668,981897976853798990),(669,62264291747485039567544346),(671,133055269232695),(672,1121528813668868272),(675,132503634895017),(677,132503769112745),(678,134706416484532),(679,136355885252788),(691,131956026753148),(728,1819525176280154224),(729,14351864145614343323654),(730,8486466158036507517062),(731,14315123789751604543522),(732,15089733908562725388294),(733,15089887040847405711394),(734,14499591230488700059682),(735,539804123670820196319895175182),(736,14794739135668052885538),(737,14499591248083033849922),(738,1801510777770672240),(739,1121523862846480534),(740,3186983),(741,986407080079843475),(742,3285287),(745,3350827),(748,16711983320),(751,80273610948638),(752,2028448957264014187361744988487686),(753,3187043),(754,14647165200672710262850),(755,3252579),(756,14942313105852063088706),(757,15052993570294320398402),(758,3318087),(759,3187019),(761,3318091),(762,2711851),(766,3318097),(767,14352080346988189212690),(768,3252563),(770,1026919682966675598),(772,3318109),(773,1035908187906162790),(775,1089951383434608754),(778,277331515939561726010775109666),(779,1080944184179867760),(780,277331515939597768003812868140),(782,98967590600732),(783,297140974714950986839901093940),(785,1116972981198831736),(786,80273610948714),(787,414381198463688735),(788,936862533691826311),(793,4612203982418153283610),(808,80273610948632),(813,963836846482595895),(823,118761216123083),(824,569517103203241380364946169881),(830,102816686710960),(837,114363101438023),(851,136904768684201),(852,783706608773414958),(853,819735405792378934),(854,968376736504135827),(855,837749804301860922),(857,927821796849270862),(858,963869287847886934),(859,981864992377716826),(860,1116991675178483832),(862,116009685147786),(864,918844286824349742),(866,75264524651111666844745874),(868,72543592885137674257539150),(870,98967590600828),(871,1085463729074946190),(872,113261912383542),(873,8412683685340961161351),(877,563012083009585200),(884,126456320278575),(896,136354878414967),(900,599232500292500697545736077446),(965,1094495120471548102),(966,126457662546031),(967,125359158403281),(968,113813011112078),(969,118761685925959),(971,33249260460538639820251153),(972,33247747651866065744683025),(975,1035908187906162799),(976,74962293182698311858643142),(978,972895730972352647),(979,8412692695292820635790),(983,1085468127255675049),(984,16108011631),(985,72846340947973834312122568),(986,136353804632183),(987,136354878374007),(988,8855198355534348337206),(989,62266542250263681467539470),(990,8043712770668483002454),(991,1026919683100868776),(993,136355885252793),(994,132506722082992),(995,116010826260627),(996,8892357580805170086086),(997,15435948062),(998,120408805597319),(999,837771247731761298),(1000,1121528814205984944),(1001,1044962122311065775),(1004,12483739711),(1005,80273610948732),(1008,1040449725382910154),(1009,981898531508961418),(1010,1085494516071653546),(1013,37782879889577333607358493),(1014,8043712753078981705863),(1015,35667554709024130031992854),(1016,1117005969500332110),(1017,117659958960158),(1019,1040432131183337622),(1021,98967925784622),(1022,14315123807345938333762),(1023,9187505489833484738763),(1025,136351656632350),(1026,824241204979908742),(1027,132503769120943),(1028,8658034718),(1031,1116990023025008686),(1032,97315101474862),(1033,9187528005075795230806),(1034,102810176348190),(1035,1085494517078286505),(1036,16107184152),(1038,936862535235518598),(1040,932356186829086859),(1041,837771247530205330),(1042,12483674175),(1044,16107036702),(1045,8523413693231168536710),(1046,1040432130981970062),(1048,13825335326),(1049,1085481321395232934),(1053,133047819984926),(1054,4058499894839288782862),(1055,4058770143805837008938),(1056,1085495067505434797),(1057,9150670557827942449320),(1058,133054732320879),(1059,134702658117778),(1060,100617059377294),(1061,133056343752823),(1063,16711983288),(1064,132505715417264),(1065,16107552879),(1067,4464503913093844484121),(1068,6862751807501150666800),(1069,1121523865262686420),(1070,136351858475181),(1071,4722911482202070384665),(1073,8929206034605582499975),(1075,8486488679886492393677),(1076,8486484158686758821927),(1077,4722929496602325114972),(1078,15906472108),(1081,4722929492202868924445),(1084,136127569817955574348880391086603411529738),(1085,136123913954134861145157962233594213646345),(1086,8596759265629327753272),(1087,136347294523422),(1088,35665599327128518891135001),(1090,936862535571259531),(1092,96768768655499),(1094,936862532081139847),(1095,4612231018861203963954),(1096,837765749099577482),(1097,837770697841705132),(1098,14764679249),(1099,132503634903209),(1100,1116994973847191595),(1102,1085492868750647503),(1103,33249260347934903093248014),(1104,981853444283801659),(1106,38689795687281930933755921),(1107,34156212967058508525854737),(1108,463901001410535438),(1109,4353683833214512390169),(1110,4464643520833666670617),(1111,8892172917825204510886),(1113,103915594293390),(1114,96218677321870),(1116,136905506881717),(1117,8412683685344585105555),(1119,35666521691354353029759001),(1120,1089984367642452046),(1121,132505916866767),(1122,616567590663134074275762970824),(1124,8412683686994054316182),(1126,118211393167510),(1127,4908912639373555927299068930474130),(1128,100067437764751),(1130,1040449725315760270),(1133,124806650757288),(1135,8412710711340798976150),(1136,1085485721589465289),(1137,74962293209726508034818248),(1138,125358889951436),(1140,132506990534832),(1141,136904500256972),(1143,1026942225236975816),(1144,9187568547375831777492),(1145,125359158419656),(1148,8597079019553066639398),(1149,481935743771074586),(1150,75264635363109006095352008),(1151,563012083009781840),(1152,132505044336838),(1154,2028404386284037923462673126735878),(1155,544983389170819097),(1156,132506453704913),(1158,8596759261228663439377),(1159,132503232192542),(1160,1121521666105155791),(1161,3468402267056396263453),(1163,119310837670039),(1164,1099011915177935026),(1165,4722911481653858385982),(1166,4464508405146586365969),(1167,16711983319),(1168,270248416054075421),(1169,136903627784342),(1170,563012083009732682),(1171,1121528813870252208),(1172,41377109994087445669221092327994007752),(1173,2028466291749516060052333485178886),(1174,3948017612972643049501),(1175,1085495068847743184),(1176,1040449725517127830),(1177,936862535235518631),(1179,576525628791447583),(1180,2535588434887807088175568350830618),(1181,132505044336782),(1183,977398780709626007),(1184,4612194984014454849566),(1188,9187577559523492823249),(1191,131953610055734),(1192,562999986703556637),(1193,562999985160208413),(1194,391843957598208031),(1197,114363102478471),(1198,6825871834553210798184),(1200,9187564043226448634064),(1201,8486475169637500305608),(1203,8486466158589753508040),(1204,1085489020191482032),(1206,75264635363109006095343816),(1207,136903963369680),(1208,4722897966455855898686),(1209,8486331036855090659496),(1210,38690090857706758429335614),(1211,133602676686911),(1212,69521315274641193637101768),(1213,3468402267056396263455),(1214,38690238431652201280004125),(1215,8486322025257252274310),(1216,15906570445),(1218,1117012018962473160),(1221,8560329705974331457736),(1223,1121530463808970968),(1224,517946946456313882),(1225,136901479940246),(1227,837766299459616934),(1228,1080992019110232231),(1229,75264561576132708304060583),(1232,1044962122311327951),(1233,9187514494833246453960),(1234,508950193568473105),(1235,4058644027621698166801),(1236,136904768676024),(1237,3468402267055859392541),(1238,8486470664938361307336),(1240,1040450275608510671),(1241,1121528814205984976),(1242,1121528813870244016),(1244,1044962122311000233),(1245,119861331779735),(1246,136905573990583),(1247,4353683833214512390166),(1249,4722861930511541452855),(1250,981899081869263046),(1251,8043712772873949134986),(1253,132506722107596),(1254,4243215057748501389391),(1257,1049465169229701254),(1258,1040428282691272873),(1259,1085495615515713566),(1261,1121529914053157077),(1262,4722911478904005312567),(1263,9187573055923462799573),(1265,851275998359699502),(1267,517963990832963606),(1268,963836848563445846),(1269,1085497268139327673),(1270,136904768684215),(1271,1121528813870170278),(1272,34156212899499565574660110),(1273,4612167953619255418909),(1274,8597218682273772396691),(1275,792729753094414482),(1276,4722897969753384009759),(1277,1089988765688963158),(1279,4722929496602325114940),(1280,97318390096015),(1281,481935193277063238),(1282,131955691249870),(1284,133056342933615),(1285,114363102224523),(1286,282280555275775397087943393298),(1287,75264524642109967228846280),(1288,118761685434451),(1289,7969961829223548510375),(1290,103916131229862),(1291,4722929499351238410332),(1292,8929206035155875692742),(1293,1085494518957662409),(1294,132506990485680),(1297,132506990280785),(1298,8929264583050610270409),(1300,33249408066022474269712398),(1301,2150183021712667094620374800023562),(1302,1121529912375042229),(1303,136901815623856),(1304,8560329705972183711912),(1305,8929061901822569136274),(1306,9187564032779745624237),(1307,1121521666105204940),(1309,8560329705974532849870),(1311,9187568547375831818456),(1312,75264561580636860640370904),(1313,1121529364297220297),(1315,616567288431679148076333121704),(1316,7674777890848391643270),(1317,3837386685927263756335),(1319,1121529913381937335),(1320,134706416484541),(1321,1121523865061089449),(1322,1121523315305275561),(1323,117109666349102),(1324,136903627743435),(1325,616567288431679170618536394952),(1327,102816686669997),(1328,73450729886136926427553966),(1329,9187564041576107335884),(1330,8486479672687237652682),(1332,6161707950666083065870),(1333,1121515068766748853),(1334,1103514961828012178),(1335,1103507267192979656),(1336,9187564044322335940742),(1339,972895730300936330),(1340,7342335626572550955106),(1341,819750800968704143),(1342,6936818046012461760659),(1343,1010189298486272970121208676377),(1344,1094493471136735379),(1345,132506722107595),(1348,1085495067505270953),(1351,133606837706953),(1352,9187564043226314367183),(1353,1089990971155439762),(1354,1040450275608486035),(1355,1040449725315375251),(1357,133056410730662),(1361,8966090515553747280019),(1362,131949784834078),(1363,4464630029828476887065),(1364,98416425255046),(1366,1026919682631073959),(1370,1040432681274695830),(1371,6161743979463571816470),(1372,119857170538634),(1373,132505177284623),(1376,1040455773166624934),(1377,69823804979453883109982342),(1381,4612203982418153299997),(1382,15369437304),(1383,125908511481958),(1385,936862535705018507),(1387,132503702012077),(1388,74962256293718160435437736),(1389,128107534688406),(1391,136905573990589),(1394,127008760782983),(1395,9150670554525783654568),(1396,1121528813870399654),(1397,5276264235128024588326),(1398,277328795044833386145847509058),(1399,4243246592293017018410),(1400,8043712773423704948874),(1401,121510666264714),(1403,1035947225669755014),(1404,1085464278763643047),(1405,842269348727054478),(1406,136904768626872),(1407,16616688715103144019930474951534026758),(1408,1067478468093370536),(1409,5301985295),(1410,13824811023),(1411,113261375111214),(1414,4722875446807444717585),(1415,8412526042313250930856),(1416,396364601467789343),(1417,113262180548635),(1418,131953878499355),(1419,4612194985665668907088),(1420,4868347819558284452947349239054350),(1421,1089970077414260850),(1422,1026919682966675591),(1423,8412526043962652614802),(1425,837768498281513018),(1426,133056343490679),(1427,819705165262708790),(1428,75264561323905290379591846),(1429,98967590600734),(1430,37783101309046415134425105),(1431,4722875446807444709393),(1432,6936818040514165268627),(1434,8412526040113757872262),(1435,102816686661805),(1436,8597218685024632193230),(1437,132503500611645),(1438,134706416476340),(1439,1089984367172657233),(1440,75264635363083714307678358),(1441,132506721845420),(1442,8892267494516890919078),(1444,101716571013289),(1445,127008760971335),(1447,614091105974070521880817033383),(1448,1090003059340124272),(1449,9150634525731381903510),(1450,1085495068847669424),(1451,968374537145409671),(1452,1121521663957368967),(1453,68915671629080378624761991),(1455,1067478470576758987),(1456,842273747109200022),(1458,131956026753136),(1459,56826413405907541311045770),(1460,963870387493060671),(1461,56826413423925238221193367),(1462,977390530680995974),(1464,14832845001),(1465,9187564044323208487091),(1468,972895731106365586),(1469,1040455770549117063),(1470,127558852501670),(1471,96768768532615),(1472,9187577558973266985127),(1473,6789226075725338370219),(1474,6862981525173181964454),(1476,16175128777),(1478,517972787932479526),(1479,1085492869287575764),(1480,463919145969901590),(1481,136901614207006),(1483,8929075413172348158118),(1484,7637780809464317075622),(1485,75264635363083714307678375),(1486,1121531012021133498),(1487,1103507267193020623),(1488,596756015381968140324941717672),(1489,995365894782615612),(1491,4243246590093725286470),(1492,4908912642396202648349303235002568),(1493,1121523315976298665),(1495,8486321961477389803534),(1499,563013732679901244),(1500,1085497816217338028),(1501,1121499123834814637),(1502,569519219266552935536223912070),(1503,136901480038566),(1505,68915745429567472613580967),(1506,118761685573767),(1507,846777896760860839),(1508,1117024664621293736),(1509,35667370430758768689668134),(1510,70428415436174596618125454),(1511,131955691233486),(1512,8080516174183870578843),(1513,16307929118),(1514,68175828475979),(1515,1103483076057931942),(1516,8929061902373466046630),(1519,576949579437753854169768378502),(1521,136905372336297),(1522,1035941169831927838),(1523,1121514518809747640),(1524,101167351849095),(1526,562982392370028573),(1527,3813548622129587326688620836003866),(1529,9187568541327712297144),(1530,4612167953620597465117),(1531,4612231017211601076286),(1533,4353895520541424082966),(1535,1103498469489172659),(1536,12483518599),(1537,981886981737521210),(1538,133056478109894),(1539,1121529364297343174),(1540,1002761658176755697778466242579),(1541,1116996073896149165),(1542,128106460790951),(1543,136901815558313),(1545,792729752087707787),(1546,103366375415984),(1548,968375087236792467),(1549,1121530462936334519),(1550,1040432681274720431),(1551,7600851288121161146502),(1553,69823878640316744065187990),(1554,563012081197383710),(1555,9187582063672540201140),(1556,599232499111769452597506064552),(1557,599232499222458924788975255720),(1558,16175112368),(1559,1035941172315086919),(1560,4612194984015260254237),(1561,1121529363692978356),(1563,136905439895721),(1565,1121530463204958380),(1570,98967590600728),(1571,98967590600810),(1572,1026919682631098536),(1573,927840490828922958),(1574,8486430115490425069607),(1575,32989308600346),(1576,4243233079294842822703),(1577,15435948079),(1578,102266259095598),(1579,119850727104539),(1580,481917598943272974),(1581,75264524642109965081100456),(1582,4058499894839288782865),(1584,8486484121854260568154),(1585,3948017612972643278879),(1586,117651435413527),(1587,4058752127206894788655),(1588,517946396499173398),(1589,837769589873303595),(1590,6862981525173181931655),(1591,6107389979),(1594,117659958239255),(1596,33247636971401623487373329),(1597,1035926881885814886),(1598,33249260316405857410867214),(1599,69520097312064446038147119),(1600,32438747488271),(1601,8855274857350157426731),(1602,9150620988537844391975),(1603,3947868970543292342289),(1604,1094502817254269129),(1605,4058639521273291726862),(1606,1085489020795486384),(1607,32989308665882),(1608,136904701575337),(1609,355810761995763743),(1611,8117553796209653702795),(1612,13825335343),(1613,972895731106341011),(1614,463918595744325646),(1615,963817602411536399),(1616,914281307998478367),(1617,932341891634380939),(1619,576525630872207419),(1620,1121530463808970936),(1621,963872580610285595),(1622,9187564043776405405867),(1624,8892294512816187367510),(1625,562982392370012186),(1626,2596457946619469236292358288793626),(1627,9187573055923462897873),(1629,96768768688167),(1630,562982391833157661),(1631,4612194984015260246045),(1634,132503299317935),(1635,1049465169229701263),(1636,1026941675816779983),(1637,117655193960495),(1639,517946946456313898),(1640,963832448436019247),(1641,4612203964823819771933),(1643,33248374904214966652682271),(1644,14765654105),(1645,132506722099376),(1646,1040432681274704047),(1647,75264561576132708304052391),(1648,136355683942519),(1649,8892380107599735521449),(1651,9187564044322940010673),(1652,1121529912375050421),(1654,932341891634348167),(1655,1121528813870096557),(1656,932341341542989959),(1657,1080983764786307162),(1658,72846193189353316532215976),(1659,131955220668523),(1660,1121523314097201318),(1661,1103503417291497651),(1662,126458199982199),(1663,13825335320),(1664,7896035226495579472006),(1665,8412697181297912905883),(1667,131955220668463),(1668,828762946549137542),(1669,1080983764852793371),(1672,133055269232668),(1673,981897973699403803),(1674,75264524637584925044097192),(1675,455617248347785962607578832910),(1676,136351656632348),(1677,1121528813870317752),(1678,8043744286519219970071),(1679,136355684073591),(1680,14631002247),(1683,75263602219316446341030067),(1684,113255805181980),(1685,1080977168656080974),(1686,1080962878159519856),(1687,594245071879327059109264850984),(1688,132506721951920),(1689,9187573055923462537397),(1690,1121529913448792245),(1691,132506721910957),(1692,1026919682966642856),(1693,100063545024542),(1694,133053121749022),(1695,126456051982451),(1698,4169446095851568226321),(1699,1117012566570098778),(1701,136351925076015),(1702,1080966172666880043),(1703,136351656673399),(1705,131953543487662),(1707,126451824091242),(1708,1080977165501472815),(1709,1116994974384054330),(1711,1117024661198004336),(1712,126456051982360),(1713,981883686357368922),(1714,1035947775424913498),(1717,8929075414271926919334),(1718,4422075358141178170757070069293082),(1719,1116996623987441784),(1720,6789212565475876470904),(1722,14697857138),(1723,35667112104275346087731225),(1726,72846304009446391815987376),(1733,1089975026223218802),(1734,102262903267371),(1735,1080990362393010288),(1736,1090003066655006832),(1737,74055635715979087561023695),(1738,1040450275608486038),(1740,1035930175722192943),(1741,614054531318686490210756542495),(1742,8486349051803691532462),(1743,69823878775441777262977166),(1744,1085494515601866921),(1745,16175128745),(1746,8744738590020196720838),(1748,1121529913448792243),(1749,806213056735731741),(1751,133048558280751),(1752,1121528813870317751),(1753,9187582062569740214446),(1754,9187527989687397810345),(1755,616567288431679147526644490420),(1759,126459206115447),(1760,1121529360404586665),(1761,66196326490279354777616518),(1762,1080990368768385136),(1763,126458199466012),(1764,4665493986364567476462986988216342),(1766,7449468952),(1770,4169428079254035374094),(1774,842273747645841542),(1775,131956832059503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4c34e89410d3d 0x1a0c68c89f888ff 0x11fc62b8bef0d92 0x159c0df87d9101e) (w 0x153c08681790372 0x14c41ed84630f86 0xe9c24283ed1552 0x29dc5e280f905c6)) (q (w 0x2dc4215819b1122 0x10b2231c1430b06 0x37c62b844513ba 0x118c5838853092e) (w 0x1540a185830fb2 0x1c5c5fa867481bf 0x118e38387030e1e 0x741f7447f8d22))) (q (q (w 0x125e03584858042 0x37e2c1847f01be 0x1122268cd4d189d 0x23ec34044fb8896) (w 0x313c13f86770cf6 0x32fc34f450598ae 0x1a5c28cc69d0cda 0x6e40ad85048a37)) (q (w 0x224424c857f053a 0x24144a944998b06 0xa8c3ac874d0d02 0x47408b815d02c6) (w 0x69c0d287bb18b2 0x574641850482bb 0x2c1c4298b05085a 0x1f6428d8c570932)))) (q (q (q (w 0x57624b85670b06 0x1c0c387892d0ce9 0x5740b1c6910e0e 0x160c215814301be) (w 0x61c0e9817481bf 0x10fc4c083430a12 0x2c2288b79077a 0x303444441438b06)) (q (w 0x2d403683ef03a6 0x24bc0a1800b000a 0x1b606f8451056a 0x15423384131141) (w 0x2de20a1cb790702 0x2c0a1415d8702 0x13ec215851b18ae 0x37c036847f0856))) (q (q (w 0x318c35b406d8b06 0x2cc2ef86250d66 0x14bc5e2823c81bf 0x2a0406f83ed100a) (w 0x1a7463788fa81bf 0x1d320a1c6970d26 0x22640b285ab024e 0x49e62b8291160e)) (q (w 0x49c23287e50969 0x143c0a1850502b6 0x13cc06f82230b06 0x258c29189bc81bf) (w 0x49e22882b512c2 0x24bc09380df09f5 0x1b42288b71056a 0x16b43c040df8856))))) (q (q (q (q (w 0x15400b81278b56 0x26f429283a28287 0x37c27d8143149e 0x10ac0b1806d0856) (w 0x1544bd406d8b06 0x58e02f864a81bf 0x1b21a1c0550821 0x1544d5406d889e)) (q (w 0x106620c877a8747 0x2542216c055194d 0x315c14744678702 0x125e2a2898e88ff) (w 0x12663a684e90e4d 0x33a219ec33d12d1 0x13ee0ea890f1726 0x294a282c5610de1))) (q (q (w 0x1134397451b895a 0x158437b444d99ee 0x22c411451d8eda 0x14be2ec88fc8a3f) (w 0x14de3b785610df1 0x1d2a222c4450f11 0x158437f45058a0a 0x104e02a84128a7b)) (q (w 0x11b4085846f1461 0x159e6df87668a9f 0x1a243be892d0d49 0xef44d6456d8e6e) (w 0x49e09384448b33 0x11164f684ad1a29 0x167e33b89510d25 0xc2434089510d39)))) (q (q (q (w 0x104602a84110b3e 0x1543bb87eb0d3d 0x169e2d6858a8b47 0x169a2d4cd2b0e62) (w 0x326c5bc45a7899e 0x177e0838da08bab 0x1242306c12d19f1 0x3ea16fc2df026e)) (q (w 0x47c37c462582e6 0x17c31c462b8ede 0x198c08f88808c6b 0x8e233dc69d0eda) (w 0x16645d4468d9376 0x1e12359c06d12c6 0x1bf235bc5570aba 0x1b1e35b86fb0aa2))) (q (q (w 0x1b2639a84e90ef5 0x1b6639b84e90ef9 0x8f45ab80b101f5 0x8f602a841481f7) (w 0xf7a1eec05507b9 0x1541ec43df80aa 0x105602a841687b3 0xd3a1a6c0550699)) (q (w 0x1541a8434f80aa 0x105e02a8bf686a3 0x24e236fc0551385 0x1544be471b80aa) (w 0x1d6602a891a8e93 0x2c6215fc055057d 0x154489479580aa 0x1e7602a8c548f37)))))) (q (q (q (q (q (w 0x32d20cfc055033d 0x1544b847a380aa 0x1eae02a8d6c8f53 0x28a22dfc0550b7d) (w 0x1546e447ad80aa 0x1f0602a89e28f77 0x5a152c0550549 0x1284613401780aa)) (q (w 0x139c21240559952 0x1f5e181823c8fab 0xafa3eec0d312ce 0x47c58d87df9066) (w 0x306c2be86fb04b2 0x45425682b9078e 0x28fc249859b08f6 0x1f5c1ac82bb0b2e))) (q (q (w 0x1d44350868501a6 0x16541bc842b11e6 0x1f963b18a410ee2 0x47c00586c50df5) (w 0xcf40e986e500d2 0xaec23d81150fca 0x1e943eb835906ba 0x124c35080d30fba)) (q (w 0x16545208a3f0ee2 0x1a1421583790b2e 0x1b163b188f30ea2 0x1b14201892911d5) (w 0x1a82362c3790ec6 0xcec1ac82bb093a 0x1f723ebc3790b2a 0x1e1c35086850866)))) (q (q (q (w 0x1f5c4d988670ea2 0x23ac1f987430cce 0x1b144b787631186 0x102452146c586f2) (w 0x165424e46c58d8a 0xaec60387708faf 0x1ccc2ca849d1722 0x1a8433380ab0d8a)) (q (w 0xb1424f87708fbb 0x164a24fc3f30ec6 0x8340bf861f0c32 0x10cc5fa80ed01de) (w 0x20c1558603072a 0x127c4d383df06ca 0x24843ee83f707ea 0x16545f6827f01a2))) (q (q (w 0x1d842b284f30b2e 0x191c33380ab0e3e 0x1e1c35086c50e66 0x290c170848e841b) (w 0x6c3b881150942 0xa9c00980290292 0x13cc2cb8bf5060a 0x1e1c36187610aca)) (q (w 0xf7c1e6873300be 0x1d42009c0ab0b2a 0x18442f180130b0a 0xd3c1b285c30ffa) (w 0xfdc1fa849f06a2 0x1c7c3b0859707e6 0x1b14399864700be 0x1c4c3ee86a10cce))))) (q (q (q (q (w 0x23cc3594013841a 0x25bc5218a410293 0x8363b187430806 0x4e34286c50026) (w 0x2ce435087970e85 0x12b43534351877e 0xfde12c8a6a872b 0x1ccc2cb83510af9)) (q (w 0x141c14c8771080e 0x65c32383630d8a 0xe541fb8b1b19de 0x1d8c0098909080e) (w 0xe541fb8b1b03aa 0x1d8c0098909080e 0xe6c5bf80b486a3 0x1d0c15f89a307de))) (q (q (w 0x1ccc3b882c5023e 0x27bc15d86fb080e 0x8a41a781150576 0x8fc37d86a10152) (w 0x2c6c0ea829f145e 0x165c2ca839507ee 0x101c333837d0b36 0x1ccc1b187631212)) (q (w 0x4e00983510d8a 0x191c009805f0d41 0xe52009c6c50e66 0x424256825b081e) (w 0x31d4056868e86a3 0x299415a87fe815b 0xf62207c40306f2 0x22fc379449f815a)))) (q (q (q (w 0x1654484873b0cbe 0x11c44f545078b36 0x35c414481fe8bc7 0x1a520ffc29f042a) (w 0x1d1c39c867912a2 0x114c0cb85088c23 0x35c230cc1d5145e 0x1a34298461f83e6)) (q (w 0x12b430c861f0d1b 0x16042b282550af6 0x114c14e850a8d4f 0xfcc2ca849e8d8b) (w 0x160430884610d4e 0x15dc362449f8806 0x33145d088068c23 0x65c145479783a6))) (q (q (w 0x7fc14f850903ee 0x31fc37541f78b06 0x1641af8b0483ff 0x1f761ee82bb175e) (w 0xe740fb81bf03fe 0x12b422980ad0f2e 0x14c4308884f0af6 0x1a9c24f82630702)) (q (w 0x15942cb859508c2 0x160c204840307e6 0x12843628ca883ef 0x10cc1d141f783ee) (w 0x165415d83dc8747 0x18461c083d8893f 0x440b28c791655 0x2c8c007800d073a))))))) (q (q (q (q (q (q (w 0x75c0e98009188e 0x462cb8b43037e 0x44484884111d5 0x151423984090b06) (w 0xe8a008c1f70ae6 0x75451a41f78612 0x442ec8b8e873b 0x2b41c083de8023)) (q (w 0x1bdc5fa86ec8747 0x11ce33986f10dfe 0x319c34746a792aa 0x165c353869b17ca) (w 0x4420384548d8b 0x2f9450186968f2f 0x318a3f2c69d0d26 0x1db433f874b0866))) (q (q (w 0xe041ef8c2f058a 0x165435381db0a62 0x18d42df47e788c2 0x2bfa2dfc5970fce) (w 0x3540ee81230236 0x9fc353822901de 0x1bb43938d130866 0x196438186770c76)) (q (w 0x1cdc39487190d62 0x98c3f285bf0e5a 0x26f405685810b06 0x8fc4ed859b0b2a) (w 0xabc46183d10afa 0x101c2a1879706c6 0xafa008c0130022 0x16455d81150376)))) (q (q (q (w 0x165c2ca8c9d08f6 0xf4616283630b36 0x2ef44b3800515e5 0x18d6255892e8b7f) (w 0x18ee2ca8be507bd 0x1a9e33f827f0e19 0x18d2257c4af0e5d 0x18d62ec801106fa)) (q (w 0x1ac0db86c5057d 0x1f3c003800b027e 0x98c11f85bf03b6 0x10fc517829f07b6) (w 0x142419e8b01032e 0x160c2cd810d03aa 0x24bc249896108c2 0x311c23f8b22836f))) (q (q (w 0xafc2a286cd0c3a 0xa740e984fb0afa 0x166c0db84dd0a12 0x18d400883950bb2) (w 0x24245bc80130b06 0x24007800d1a12 0x150c45c83950bb2 0x26009857d0a46)) (q (w 0x75423fc33d087d 0x442be85430012 0x175429840098026 0x25842a183bd08c2) (w 0x176422881b7087e 0x2412a8635072a 0x4400981d5067a 0xae414e833c836f))))) (q (q (q (q (w 0x6dc46d87bf07b6 0x18d41ca85d90012 0x160400980111172 0x26008844f0026) (w 0x3132008cd151855 0x166c2cb81a9069a 0x313441e86928027 0xe562578736836f)) (q (w 0x141a21fc01f027d 0x109c201823f03ca 0xad4427870b02e2 0x43c15b846f0bb2) (w 0x143c1a885850222 0xa7457e44278012 0x2b43ee44af8a06 0xfcc201826303fe))) (q (q (w 0x11520ffc5970b2a 0x7fc52184fb91e6 0x109c25781bf0b0a 0x1ba20ffc0090a1e) (w 0x25e41318395193a 0x230c22a8363160a 0x1a3a257c8f3171e 0x16545fd45079496)) (q (w 0x2b413b83951b32 0x98c5aa8577053e 0xfcc2038403081e 0xeec0ff8541095e) (w 0x24287845d0b0a 0x7fe2cd82bf084e 0x12be3868c590ed9 0x1c143488d770cad)))) (q (q (q (w 0x35dc34e45bf8b2a 0x16fc62c873f0cc6 0x2c1425783950b2a 0xd2c0088a2f037e) (w 0x11741a8858507e6 0x166c15f80090a1e 0x30a21cac1ff04aa 0x36c44de8973042e)) (q (w 0xdfc1ae44af84aa 0x1284244848d0272 0xe541bc840f0ffe 0x7fc25784070806) (w 0x143c22e83510b0a 0x230a0ffc4270012 0x15044da840f11e6 0x1ac01f8c9686ff))) (q (q (w 0x2f6445983bf0266 0xe5612a8a2f137a 0x22242dfc06b0375 0x32f438145d5827e) (w 0x18d639b86770d26 0x1c3434d89210cfd 0x18d41e887750d4e 0x6640ad839704c6)) (q (w 0x15e44a48adf0926 0xc8402b8429077e 0xe542ea80051802 0x115415983f7161e) (w 0xd442c288f3171e 0xdfc2a080090a1e 0xc8621381ff03a6 0x2dc19d89f507a5)))))) (q (q (q (q (q (w 0x854284823910da 0x2d0c6368453089e 0x28bc30c8d6b161e 0x74c1a8858504aa) (w 0x114c5a243958806 0x24241ce43d183a6 0xe541e8813f18da 0xd442c28321080e)) (q (w 0x74c21380090a1e 0x23ac1cf432183fe 0x1f144c588f316aa 0xc842508489026a) (w 0x7fc0e9854106fe 0x24287845d084e 0xc860058b7883ff 0x117409b806b1316))) (q (q (w 0x2c041df81b50372 0x2d5447583f7131e 0x1f444da850b067e 0x30b42a084a1186e) (w 0xe760b68586872b 0xe746368b5919e9 0x30b409f801f0372 0x33d21cacbe3072a)) (q (w 0xe74587817904b2 0x2f8c1ca8889036a 0x9645874395985a 0x331c0dc439d84b6) (w 0x143c1ca439f836a 0x80a1e8c1ff0012 0x66402b800b0076 0xdec2c3810d0512)))) (q (q (q (w 0x2428781ff0a12 0xd3429c87368077 0x167a02bc5970f56 0x1c9439b87270716) (w 0xc24220873e8333 0x1d2c64e873887a7 0x165c02b819907a6 0x1a5440a863a80af)) (q (w 0x197445586f0884f 0x9d41a683d303b6 0x109c02b80cb0332 0x23c41df89a3015a) (w 0x114c55d85871292 0x16541b1837909fe 0x7fc004850f0b2e 0x1ce452586f080af))) (q (q (w 0x2fd439f43d38e96 0x15b4208838b0cf2 0x104421584548823 0x1a54283869a884f) (w 0x109e0cc83d3084e 0x109c4b785991431 0xc8a171c50f05c6 0xd7c1ae82e50642)) (q (w 0x1a401f8b6a8643 0xef41908bbd1192 0xb8c4618a630b0e 0xafc0ff80090a1e) (w 0x80c2c342e38b36 0x15dc17180071a42 0x8fc02b850b0926 0xec26b8197053e))))) (q (q (q (q (w 0x434083845d18b6 0x15040ff80090a1e 0x166c1e882bf185a 0x15e5f984548077) (w 0x1e6a190c1ff0b0d 0x143c19044278866 0x254433f43218012 0xf340cc8c2f058a)) (q (w 0x201c52441998716 0x1c00586b311de 0xeb44848b8f0666 0x15fc2be84a1077e) (w 0xcce2018a430bb2 0x3132220c47f171d 0x166c2cb81a9069e 0x13fe22e8c5a88ff))) (q (q (w 0xf4422083c71379 0x230c1bc82b503a6 0xf4415f450783fe 0x8fc14e8229023e) (w 0x16543a589a30666 0x242878a430b36 0x1a5c37880a90806 0xeea29cc1ff0cba)) (q (w 0x15fc14e845d072a 0x14e41cac4030942 0x14e60ff80090a1e 0x207451f811f11f1) (w 0x1e9428388c3057e 0x1bc43a5853906f2 0x17642cd85970b2a 0x2428783950806)))) (q (q (q (w 0x2cc45bc453983fe 0xccc56b805707da 0x2c0417140578806 0xa7414c88e9067a) (w 0x28fc249805704b2 0xde43d285071186 0x100c52185d906a2 0x242878321072a)) (q (w 0x2d4384405783fe 0xc2433d86f685c7 0x16540d48013189a 0x56c009c59b0b2e) (w 0x2c141718b590076 0xd8c1cd83d1057e 0x25bc5c7823f053a 0x15c4d186b30666))) (q (q (w 0x7fc2cd83950a72 0x242878a430bb2 0x339c67a40578806 0x36c44f68b73088a) (w 0xd442ec805704aa 0xc84004850f0806 0xa1c4038b3080af 0x2efc5ad80b7001e)) (q (w 0xbdc427846b0472 0xf4a171c2550256 0x20ec5d343338822 0xccc34a869b17ca) (w 0x19e421984108667 0xe562ca87bb0e72 0x1a5434b89cd0d35 0x2c140db8235072a)))))))) (q (q (q (q (q (q (q (w 0x2b42cb8595103a 0xfcc004859b057e 0x6fc0ff845315ee 0xb8c1a884ff053e) (w 0x24287832100ae 0x2c1419981b6872b 0x165c22a881d0856 0x140c2cd82bf0a1e)) (q (w 0x290c2bf82e50926 0xb8c0ff84ff072a 0x24287835100ae 0x6de190829f037e) (w 0x6dc0028d2116cd 0x6de1908ad703fe 0x1a543778c7d0e79 0x20f44f388688667))) (q (q (w 0xcce2cb8333013e 0xd7a1cacc9f0c79 0x1641ca8b05093e 0x15f41f984530666) (w 0x6dc6b882171952 0x7fc2b2829f037e 0xafc02b82e3015a 0xd441908ad70b36)) (q (w 0x18720dbc0090a1e 0x358c3668b2b1596 0xd440db82870d6a 0x24287805703fe) (w 0x1d2a0dbc32115ae 0x313423f8c9d0332 0x6662cd85970352 0x664347889f0d35)))) (q (q (q (w 0x178a0ccc59b0b2e 0xcce23785d908a6 0x288c0cc80130e71 0x2c043e888e9160a) (w 0x4e11f800902b6 0xec3df8d0304e9 0xa7414c83330026 0xafc0db825b04b2)) (q (w 0x15c17181ff0b36 0x4e004850f0642 0xb8c00981d307a1 0x24287832100ae) (w 0x34b42d686cc8027 0x15e12d82590077 0x66614f884f07a9 0x1a0c34f8acb0e81))) (q (q (w 0x266a0dbc5ad0e9e 0xa7c1438199186e 0x66600981b500ae 0x16140db82290dfd) (w 0x4540cc8a5f047e 0x4c2cd8595036a 0x9b414f4199815a 0x4c0cc816d00ae)) (q (w 0x1dfc2d687868333 0x1d3a0ccc0130332 0x16b434187310b46 0x6662c1819883ff) (w 0x3400785ad0fb5 0x73c0e58b1d1a5a 0x11541fb80e4801b 0x104c4f3842b07e6))))) (q (q (q (q (w 0x1df41c58d450e6e 0x192c35287470eaa 0xa7442787871022 0x16b40db877e8667) (w 0x1d540698332836f 0x16140db86890d4a 0x342c180ad0336 0x4c0cc829d109e)) (q (w 0x90c01580c2801b 0x124c08a848e8333 0x218c00e89c6836f 0x88c592853f05b2) (w 0x29dc5604333800a 0x1d8c18b8a3708ba 0x14199835185b2 0x88c592853f0d6e))) (q (q (w 0x14fc20186b68667 0x13f40df81b88737 0x10c024859d0b2a 0x11744d084930276) (w 0x1adc6c9898f0efe 0xccc20e89c506c6 0xb641cd8a190566 0xc741118b250a7e)) (q (w 0x88c592839b083a 0xd4209dc3330a7e 0x11745614333863a 0x1409d82d91042) (w 0xd461118b250a7e 0xd441e8c4850839 0x14fc09d88d50736 0x191a09dc223164a)))) (q (q (q (w 0x2cfc4524351965e 0x4ec2ce85950c8e 0x346c10e8b3c8737 0x1e4c1a743d3931e) (w 0x100c10683d306c6 0x14fc35b859d00be 0x1ccc1118b250ac6 0xb7a208c6470276)) (q (w 0xfbc04680b508ba 0x14fc35b840307d2 0x17c1a782bb164a 0x10443bf864706d2) (w 0x1ccc2ce82231a7a 0x6dc649447f8276 0x11fc37281c50736 0x17c1b4834f0576))) (q (q (w 0x1674208877f0c8e 0x34f409d8733164a 0xe445be413b8446 0x284c4c541b78942) (w 0x2904461845d0912 0x1d8c2bf83d31486 0xe46250813b0df6 0x1b941ae811515d5)) (q (w 0x1f4c1a58489037e 0xdec22e8b551506 0xe4420188eb080e 0x1bec2ce85a10ec6) (w 0x1eb21c8c4a10276 0x1a843bc805f0b3a 0x1ccc32383970ea2 0xd8c1bc89091346)))))) (q (q (q (q (q (w 0x212c2018a430ec6 0x1114257439b8722 0xc0c1ae80650a36 0xfb4058860f047a) (w 0x1d4435080d308ce 0x1e9421588f30d0a 0x290c1cd820d12de 0x212c2af84030f0e)) (q (w 0x1bec3b183910ee2 0x554594420d8276 0x95425989990723 0xabc2a6439b93da) (w 0x100c4de8db30736 0x2ec1598a5a8737 0x183c2e580b11176 0x1bec3b1839b00ca))) (q (q (w 0x100c242820d0276 0x3941df89bc8737 0x26c41e880430fc2 0x4ec37d87630736) (w 0x364c4de439b8806 0x4ec37d88d50666 0x1362199c39b0806 0x9544f6899b0722)) (q (w 0x15241df83e906a6 0x1d8c1ba80e512da 0x100c106813b0df6 0x1d8c1ab43538666) (w 0xb3c16d80ba8723 0xd4c201896f0722 0xb6e106839b0666 0x6fc0e28cdd057d)))) (q (q (q (w 0x35ac53486e48667 0x16845178cdd1b16 0x4ec37d82550b3a 0x280408a8d0086a7) (w 0x167437281d9034e 0x1dfc42586470666 0x1bec5f480590b42 0x2aa45df43918276)) (q (w 0xe440328ab5026a 0xccc02c8be906a6 0x1dfc42582550c8e 0xe462d0813b0df6) (w 0x20b4389815b1979 0x4ec37d876306da 0x133c3bc439b9096 0x354c0b8849309f2))) (q (q (w 0x1e1c3bf859d0b2a 0x1741a9813b0df6 0x30dc1c8839b0dca 0x191c19986a10f0e) (w 0x1bec3bf884b04aa 0xb6c10685a10276 0x2f5c2be42db8d0a 0x94170439184a2)) (q (w 0x95c3068409156a 0x24342bd439b94aa 0x2efc0df8647042e 0xdb409a8cdd17b2) (w 0x1bec12a85950ec6 0x354c1a944118276 0x9543bf85a10666 0x191c084813b0df6))))) (q (q (q (q (w 0x1dfc20886e500c6 0x1a8416d8733041a 0xccc1088b0c86a7 0x1ccc12a83530c8e) (w 0x1684106877f05b6 0x84609d86fb0b2a 0x25ba1a9ca511379 0x303c25982ff0836)) (q (w 0xeb44f6820d06a6 0x26f41df82550f8e 0x4ec37d884b0806 0xd4c1a886e486a7) (w 0x16544f684931672 0x8343bf813b0df6 0x212c20182db0e66 0xe0c107420d8422))) (q (q (w 0x16541068016841f 0x29ba106c13b0df6 0x8462bf857d0956 0x32a2031c063069d) (w 0x2da16dc25117ae 0x24c21a8c0050016 0x64c4934353874a 0x83421241939366)) (q (w 0xe962d784248707 0x5a208c4f10849 0x2c609444593da 0x99427288a688ff) (w 0x3f603280fc890b 0x6c43f1449f99e2 0x13f615d83de895f 0x255227fc1350921)))) (q (q (q (w 0xfe43eb450783ca 0x14e605583de8a37 0x313c20a81691255 0x23ec16382bd0862) (w 0x34c2cb805f1916 0x165c4d3456d8612 0x16661bc82b48aef 0xc8a2cfc4ad1511)) (q (w 0x34c20a45cb8cde 0x167e2cf857e8bab 0x28dc57b815914c9 0x6046274159938a) (w 0x1241a24185830a 0xc141a6403d807a 0x15dc16382bd07b2 0x12602f85970b2a))) (q (q (w 0x15da182c05f0699 0xd8c1a645e3858a 0xc2447d842b08aa 0x18660028af08c1b) (w 0x121a013ca71004e 0x5aa31ac98b05ea 0x1cda2fac3130bea 0x1024259463b8b5a)) (q (w 0x19ee42584248cdf 0x1ac64248129183d 0x3de07980f70995 0x1ace11d893f0afd) (w 0x1d1a35bc42b10d5 0x96469a46c58b5a 0xa1c14486b48dd3 0x1bbc2c1853e8e13))))))) (q (q (q (q (q (q (w 0x96414f453f84c6 0x1ca626f84248e33 0x1092399c533176d 0x10fc0da47398a7e) (w 0x2da439c443f8372 0x1dc609b8cf08ea3 0x1ce639f84df0e71 0x1ce437782950d29)) (q (w 0xd5424546c58d8a 0x4b439cc1bb0a16 0x1ad635a8cb1094a 0x249c0b683550371) (w 0x12842438cb10d6a 0x28ec12c86b58e8a 0x1d14250857b131e 0x290c35a8a0e8f27))) (q (q (w 0x15d63a28575043a 0x2d0c54188d106b9 0xfac1e1810d113a 0x1e4c2ba8d1b1476) (w 0x1284244873b04c6 0x15d636287410e8a 0x1ad636281d30e81 0x1e4e384895d100d)) (q (w 0x98c3a385ab0a7e 0x18d23cbc6c50e82 0x124c285848706aa 0x1d040dc89d50f2e) (w 0x1b143a081d30d8a 0x2d0c24987928c6b 0x18d40b686b50bbe 0x14fc2ba85ab13f6)))) (q (q (q (w 0x1d1c362874104c6 0x5b443e8b428aeb 0x177e0e987470b56 0x10fc1cf81071685) (w 0x196c2ef463583a6 0x98c29f86ef0c6a 0x14fe2ba86c50e82 0x2f8c1ce8709053d)) (q (w 0x18d40e9873b02da 0x98c29f87450bbf 0x14fe2ba86c50e82 0x1b143a085df04c5) (w 0x15d429f85350e8a 0x14fe22e87430e8e 0x14fc36b8ccb0ea2 0x15d6468835e8a7f))) (q (q (w 0x1d122efc4eb0849 0x1d1c31ac5ab0026 0x160c36287410a7e 0x13a441f426384c6) (w 0x196e40486a28a7f 0x69c0d48c830241 0xc4619483108d6b 0x31a362c5ab0849)) (q (w 0x2061c9808100fe 0xd321c9c4ed0849 0x1d3a36bc30909d2 0x1e02377c8f3047a) (w 0x9fc3c1451b8a36 0x1c440ad87099242 0x146c4f6800d12fe 0xbe416982cf0e82))))) (q (q (q (q (w 0xaec332868305a2 0x189c38842d3889e 0x1d3c4de820b001a 0xae447983c7024e) (w 0x10ac227833905a6 0x82e181869f0ebe 0x1f5c3a08403024d 0xaec105845507e6)) (q (w 0x1b8c398835d06be 0x1914332805d00be 0x82e02c83630d3e 0xb4e04e83b301d5) (w 0xc64015814b00e9 0xa04141809d1a5e 0x1afc38e80ef01d6 0x354c14f43b38eba))) (q (q (w 0x1d462c287108a37 0x3bc3c9c74f04fe 0x1eae3418797847a 0x1d3c3bb81690ea1) (w 0x1a7c06787ab0866 0x1e0c3228683009e 0x82c067804f006e 0x33e34186450d3e)) (q (w 0x1d4617682e90939 0x1d041f980ab0189 0x3123d5c96f08aa 0x3b23ddc0ab07ea) (w 0x10d404e823d0f26 0x1dba3c9c6650d06 0x26425385b90592 0x8fc47980c50afe)))) (q (q (q (w 0xecc43c874f00e2 0xfbc21580a3047a 0x1d041fd896f0806 0x19141b1875f0d7e) (w 0x33c2b286650d06 0xaec15586070bd6 0x170c2fc836f1916 0x1c7409387830f26)) (q (w 0x165c105869f0eba 0x129c47987aa8bd7 0x8fc4a8857f0e9e 0x31406183f3079e) (w 0x3a2061c0ab0ebe 0x30c03880eb0b12 0xb1c3ca85b30132 0xdbc1a38c8b0bd6))) (q (q (w 0x1c742e187fd0bf2 0x165c1b1875d0d7e 0x33c33286830c8a 0x1e0c3c9869f0416) (w 0x10ac37740c3824e 0xb9c3a8874112de 0x1e5a067c3630ebe 0x33c061832f0662)) (q (w 0x1a0c34f85950f06 0x1eea061c1270cca 0x16cc2f28029013a 0x16da067c5f70bf6) (w 0x2c52140c2810506 0x30c141cd0b0b0a 0xa0c34f40c38d3e 0xc5422c877e8507)))))) (q (q (q (q (q (w 0x11dc5b8840d0b02 0x12c426c87310692 0x1dbc19483030926 0xabc42d8b70862b) (w 0xcbc2538314865f 0x115406185970b2a 0xc56093840906c6 0xaac2e284fb03fd)) (q (w 0x1c743eb83f307ea 0xcbe34f875f0eba 0xcc64b784030291 0x15943af832f0e82) (w 0xd8c1a383670692 0xca409386650c8a 0x2542197c3150186 0x17f406785b1071a))) (q (q (w 0x33e2ca875106de 0xb4c1d880710189 0x17fc14043b1813a 0x12f40a280990b26) (w 0x11ec23b8879018a 0x2bb417782ed05e2 0xfb415d80a30762 0xd5c1c0850f07d2)) (q (w 0x10ac29984130f06 0x1d044b7840312da 0xcbc1888313019e 0x1d7435f871d0ede) (w 0x165c2ca83630ebe 0x159433286830c8a 0xa0c0618329024e 0x1d02178c3150d3e)))) (q (q (q (w 0xd9c3a887310fc2 0x33c3a0431386c6 0x1c7439883110fc2 0x19141b1875d0d7e) (w 0x49c2b286650d06 0x1a7c06183290606 0x168c34140cf85e2 0xc4427d874e8623)) (q (w 0xfcc1fa82ab0b8a 0x1d7438e87410fae 0x34ba188c69f0ebe 0x31402881450136) (w 0x181c1fd83b310f2 0x29c014801b0556 0x104c3bf84430712 0x23cc3a7806d0f06))) (q (q (w 0xc441e6896f0856 0xc4c06783470692 0x1afc38e831505e2 0x16541b1875f0eba) (w 0x159433286830c8a 0x30c1948303024e 0x6e34f820b0506 0x9fc388858503fd)) (q (w 0x27421a834701da 0x1c7418985e506de 0x1a0c32285950eba 0x30c19483030cca) (w 0x17dc2f8869f0506 0x15942f985b10bde 0x16145b840a7824e 0x1c443a0896f0662))))) (q (q (q (q (w 0x3b4038827f0f76 0x179404e843501d6 0x1d7438e834706ce 0x33e34183630ebe) (w 0x2042c981450501 0x1d3c1538413097a 0xd5c47985330a1e 0x25bc201896d0856)) (q (w 0x1d4423d84770e82 0xaa417782ed05d2 0x1dbc067836f05ce 0x18042d885f7014e) (w 0x17c42f985ef0bce 0xd8c3af875d0d7e 0x1a0c32285970b2a 0xca409385650cca))) (q (q (w 0x29e34f82830186 0x23cc3a7830f0eed 0x3ac04e8aed05ce 0x1d7438e896f0856) (w 0xca409386650ebe 0x1914341804f0506 0x30c1b180a70036 0xb4c1fa83d8813b)) (q (w 0x1d04055875115da 0x16543ae871d013a 0xa0c06183290cca 0x29c00d804f0d3e) (w 0x1dda04ec6450d06 0x6c061809d061a 0x1e8c627401b814e 0x160c3bb871104fe)))) (q (q (q (w 0x29e5088412813b 0x1092061c3090609 0x86411c40cf8f62 0x4a43af846b1a5a) (w 0x8b459b40eb8512 0x7fe075816d04ea 0x11ac696824f0471 0x7fe094875f03fe)) (q (w 0x82e0678255024d 0x160c09a8d9114fa 0x6e2075c0eb02da 0x185c01f816d0396) (w 0x3ae09981ff01d6 0x160c6c8820b0471 0x4d43af80eb08d6 0x2f1c53e40eb8252))) (q (q (w 0x82e12a814283ff 0x82c00b8cdf0471 0x1e0c075859b0b06 0x63c69640eb826a) (w 0x82e10c81b51692 0x2c3af8b1f0369 0xa060938016845b 0x1352075c0eb1326)) (q (w 0x94c69642a7865a 0xfc55c42a9849e 0x161419a820b04ea 0x3ac11782310ebe) (w 0x82e154816d021a 0xaa605880b30c2d 0x2e6c0ff821f1a59 0x2aa430b82370252))))))))) (q (q (q (q (q (q (q (q (w 0x82c1408b3701d6 0x303c13481b283ff 0x8dc0f7846b163e 0x7fc0038023003a) (w 0x82c075875f166e 0x5cc11641b38502 0x82c11b81ef0366 0x1cc415d882083ff)) (q (w 0x1d3c22c8bf508fa 0x1a0c3bb87b1008e 0x9d43bf8d910b0a 0x1e0c69682870a8a) (w 0x4a43b78b371736 0x7fc08a8233026a 0xa040d981730d3e 0x50a075c0eb0416))) (q (q (w 0x27b20d9c24f1702 0x11e424983510806 0x1dbc1278cdf0472 0x1e0c0a181151b22) (w 0x1cc43d3885a83ff 0x11f416284930576 0x7fc154874108f2 0x8e410f829f035e)) (q (w 0x36dc5cd854919be 0x1d7c3c1814304aa 0x1dfc22c8d9101d6 0x3ac2c381150ede) (w 0x1a020a1c7b10eee 0x1a5a0ffc77d0866 0x82e05c83dd1a3a 0x1372116c4e10d49)))) (q (q (q (w 0x7444ea4269832e 0xb4e2ac820c8553 0x15ec08483010965 0x2bc1ef42e79b6e) (w 0xbb6422842485d3 0x16ac3bf80090f09 0xa5404842ef8b5a 0xc463c78c8c85e3)) (q (w 0x1092189c26b053d 0xc04693431585a6 0x7ec61984b3055e 0x7343df432983de) (w 0x7bc3d781b5065f 0xd5e17b8d14866b 0x83204fc09f0d29 0x2a9458b436f8ab6))) (q (q (w 0xc4a1c4c69f0d4a 0x269439b4313845e 0xca21d8c7830c96 0xb8c1898dc11536) (w 0x94059823303f6 0x1092171c22f1bba 0x5cc19a431386de 0xcd402a8356866b)) (q (w 0x8bc0fd82e3109e 0x15f202ac1ef0466 0x114c1af4335878a 0xeb61df83ac86af) (w 0x15405b81eb12dd 0x15f45ff82b319f6 0x7e41718005078a 0x15f20f5c22f03f6))))) (q (q (q (q (w 0x2b021d9ca93075a 0x55419480b708ba 0x7ec619826b053e 0xb8c0f58055000a) (w 0x7e40f7822f0466 0x95c2568c3283d7 0x8ec6118cde845f 0x7ec3df8257045e)) (q (w 0x10920fdc1eb03de 0x2c1441e422f8306 0xb8e59389a484af 0xf3e0878cb70325) (w 0x28b21fdc2511a65 0x9440f985450d1a 0x10262b9868c84a3 0x20ac0028ae51121))) (q (q (w 0x83c2c7440d826a 0x10cc06a8bed12a2 0x97c2ca8dc70d4e 0x157c2ad8563079a) (w 0x157c33080d58aaa 0x1092107c55f0d36 0x8c357444385e2 0x11de148831d1122)) (q (w 0x2b4a23dc5831181 0x1b7452b86c101ca 0x11441685b48963 0x19dc21985a8897b) (w 0x6cc2c285330e4e 0x4d40948b371896 0x21c14b86d50e6e 0x2db41ab41b38122)))) (q (q (q (w 0x296c05d8bde89ab 0x4d40d784d5088a 0x152405dc0170046 0xa7c00b8d531736) (w 0x44414385830b0a 0x138611880870b36 0x4d4354803f0961 0x5c0b8899b094e)) (q (w 0x166c04484e10b06 0x6cc0488087052e 0x1f020d9c0230462 0x5c44cd8151026a) (w 0x160c13a8287002e 0x21c14b859b0366 0x6ce11882330122 0x61c0ec44b184da))) (q (q (w 0x12c414f814d0356 0x61e04382310366 0x6ce2cd8bbf002d 0x7662cd81eb002d) (w 0x61e0ec81870365 0xe441e289110c51 0x2e640458b1f03b3 0xa44381870b0366)) (q (w 0x5c12a8187104a 0x11dc05d41b38b36 0x15242a282910e16 0x87c51781af0356) (w 0x5c04382551736 0x111223bc8250b36 0x11dc0588bdf15ee 0x4d4011835d06be)))))) (q (q (q (q (q (w 0x87c51781af0356 0x5c04382551736 0x152407288250b36 0x9545cd82910e16) (w 0x21c412859b002e 0x1c3c601886a88ef 0x11dc38b8db70b02 0x6cc09a8b9b0a66)) (q (w 0x21c388801704aa 0x61c41282910e06 0x19435541878b36 0x61c18f41b3803a) (w 0x8e410b899a830f 0x9545a08ab50476 0x11aa23bc583002e 0x8ec11c8b370252))) (q (q (w 0x61c043847688d7 0x5a23bc59b063e 0x5c2258c31f0b36 0x41c4998a470906) (w 0x7bc52b80e503f6 0x95411d823912ee 0x11dc36a86dd0962 0xc7c0c38087052e)) (q (w 0x36da23bc59b0122 0x2ad411c82170a4a 0x209400b82551682 0x21c0c3831f08ee) (w 0x149466f41878b36 0x8ec11c8b41156a 0x1a4a23bc01704aa 0x2e6a258c1db17da)))) (q (q (q (w 0x1cbc2588bbf0e66 0xa7c39b867704ee 0x1c0c00b82550396 0x61c21244b18e62) (w 0x312c2a282d309c3 0x4a45cd878d0e5a 0x1cc400b8255026a 0x2a6c25945558962)) (q (w 0x85c48b857b0602 0x73c58f861f0722 0x22c12a884f0aca 0xa2a2c4c017177e) (w 0x15542c4829f142a 0x11dc00b82550962 0x2c3c09489968963 0x1d1c4ff873e8aab))) (q (q (w 0x162460c80f88b13 0x168e119801704aa 0x157c6b2820f0ee9 0x83e21285a3079a) (w 0x1a0c3c184330139 0x160434f874f1a16 0x157c0588704813b 0x1094107870d0d5e)) (q (w 0x1945cd8533013a 0x15540c488b3036a 0x16043d8846104a2 0x9dc5bf8cdd109e) (w 0x83e00b8255053e 0x35ac5cd821f1b6d 0x95466e829f041e 0x2bdc3d3420f802e))))) (q (q (q (q (w 0x9544278bdf088a 0x370c26c45a3802e 0x306426a84450176 0x6bc6db85490b46) (w 0x8cc09a8b9b0356 0x5c12a884f0046 0x9426a40bb839e 0x7407e44d586ae)) (q (w 0x2f64045839109aa 0x5c12a80bb177e 0x6bc2a286048177 0x2ec30f8bbf1736) (w 0x12c410781cf0396 0x213c2b2818708ee 0xd7a05dc01704aa 0x18ba07ec361066e))) (q (q (w 0x192c321863f13e6 0x8b441e805d0c72 0xafc4298581022a 0xcde2418356841f) (w 0x5c12a89bd0af6 0xe5441e869486af 0x11de42983958626 0xf0e15f83c31b3e)) (q (w 0xefc4d88477057d 0x129c24180fd0572 0x83c1ab83c3088a 0x95442781bf00fa) (w 0xf0e1198115002e 0xdbc4098cd10729 0x150c4d88853084a 0x120c07e82b9077e)))) (q (q (q (w 0x213c22289bd094e 0x95423a8115057e 0x320c4904395802e 0x8b40e281210c5e) (w 0xd5c2a68581041e 0xa7c13b82bf080e 0x5c12a83c3072a 0xd5c04e854c841f)) (q (w 0x5c1ca820f080e 0x25cc083828a813b 0xf0c14f809d041f 0x276119801704aa) (w 0x4f400b8db306ad 0x276011809d0212 0x8cc12a820f1b39 0x1f845cf89b0827b))) (q (q (w 0x10c1e2833506a2 0x95442780690016 0x87c09e420f8046 0x9541078d9d1702) (w 0x27600b809d0466 0x101c5f480250f4d 0x213c42389bd066a 0x2efc045813d84aa)) (q (w 0x5a04ec09d002e 0x36a209ec08b027a 0x320c130420f82aa 0x320435a422d8242) (w 0x317434841a18342 0x8b40d0c1a10c72 0x8b60ed811504ee 0x8b451781bf0341))))))) (q (q (q (q (q (q (w 0x8e411d8115057e 0x214c04e801704aa 0x6940b2872e813b 0x35643818d07160a) (w 0x61c05d82bf013a 0x356412b8692813b 0x4240a688928177 0x28ba0a6c253020e)) (q (w 0x2f64083828b041e 0x94c0a68bbf0212 0x68631d8730829b 0x53604e814d024d) (w 0x1dda107c1270139 0x8b63c182bf051e 0x1ddc3a784330e35 0x2e046db85330b02))) (q (q (w 0x8b40e58cdd1732 0x4343418b1504fe 0x8b63c1871104aa 0x2e6c09a85450285) (w 0x36ac5df414384aa 0x2444241893284af 0x36cc4de857b1702 0x213c34f82570286)) (q (w 0x34b4341878304aa 0x61c3988711045a 0xc8a0a1c20f029a 0x8b64cc84d9055a) (w 0x12741ec83270581 0x8b44f683f302b2 0x28c3a38c4f02d2 0x342407282390162)))) (q (q (q (w 0x1a9403285430a4a 0x9dc4598b810266 0x2e643be844b0eaa 0x36dc3fd8581053e) (w 0x95442785950d9a 0x19ac38b87690d96 0x26620acc7750336 0x22e43748bbf0602)) (q (w 0x11643be422d83e6 0xd7c15d847d051f 0x152451780e5035e 0x213c08a8b81043e) (w 0x8b43c3877504aa 0xe4410b82e68583 0x56411682c1177e 0x56612a85970b2a))) (q (q (w 0x2efc3fd808b03b1 0x56409a8ab519ba 0x56612a884f0336 0x1a9402e8d8d0349) (w 0x192c0ac82bf038a 0x83c0a185ad0342 0x61c04e8597029a 0x336a0a1c321013b)) (q (w 0x40df8475096a 0x1df43aa805d190e 0x352a000c7170c96 0x1604000814d8b56) (w 0x632d850f151e 0x1dd448387e10e8d 0x132422c85170606 0x6fc28484cd080a))))) (q (q (q (q (w 0x1df46c68c5904ce 0x19ac344805d01a2 0x1e2438b864b0f0e 0x88c32d8001029a) (w 0x1b32000c3790b2e 0x56635c814d8b56 0x2740c381430001 0x2efc09e823a8003)) (q (w 0x6000801704aa 0x171c6548503119d 0x8cc0f881f3042e 0x2a0c1ae413d84aa) (w 0xf1400580690287 0x36c46548549113a 0x8e403e8ce70046 0x4f612a884f027a))) (q (q (w 0x85410f8ca912e5 0x4f612a813d145e 0x25cc0118cef1669 0xdcc01341a58472) (w 0x442848be90b02 0x34dc677819714e2 0x159451781a51ae2 0x2ab2008c255109e)) (q (w 0x954427801103aa 0x1640a14011827a 0x6fc499845f034e 0xde42cb8115057e) (w 0x24ca013c011002e 0xde40138cdb08be 0x61c15f80010022 0xbbc3c34001813a)))) (q (q (q (w 0x2742a380008023 0x9e2d587348003 0x2c4c29d413d802e 0x61c15f87370cee) (w 0x8ba000c0010e06 0x26f420187250abe 0x1cb45178187043e 0x40e9825519ba)) (q (w 0x2e720a1c09d002e 0x10c4de82110852 0x114c1bd845108fe 0x22cc284806b1212) (w 0x4cc0a18b0f032e 0x19dc2a3869304ae 0x5c12a8a2f0e6e 0x27400081d3185a))) (q (q (w 0x4f439b41438e06 0x50c04e8321027b 0x107c42888c28287 0x4d448084b50f42) (w 0xde466d883308be 0x93c1298b0f04aa 0x15520d2c1d3185a 0x7660e98c2d0212)) (q (w 0xdfc4de84090b0d 0x331410f846115ce 0x14240cb81d9161e 0x201c66e837919b6) (w 0x74c6168143034a 0xca2000c09d0002 0x28bc6ce8a611b82 0x2f9c52d409d84aa)))))) (q (q (q (q (q (w 0x29f41e283b3016e 0x8b42a481ab0b0a 0x4d459a8287182a 0x8dc0948b9b0266) (w 0x213c59b846b03d6 0x4140812984aa 0x50e1c585388267 0x191432588ff0c85)) (q (w 0x6fc1c4883d00ba 0x115459a836314be 0xf1c24981510272 0x15340b8899b07d6) (w 0x95442782bf1b66 0x2ea09cc11510a6 0x15ec24184531266 0x45409c8b81137a))) (q (q (w 0x214c12a8187057e 0x2ee00082810266 0x4ce5df81eb0475 0xa0405d813984aa) (w 0x2ee00085830002 0x36c20b8c5830001 0x201c03e8b31078a 0xbdc59a8287182a)) (q (w 0x7ec5ad823902e2 0x95442781390256 0x35ba09cc0bb0002 0x2da0a6c287029a) (w 0x2d6c598883d096e 0x8dc11c8d9d022a 0xa7c08881ef037e 0x2b5c2cb814d02b2)))) (q (q (q (w 0x2e5a0b8c0170cb6 0x4242a581d715f2 0x4e40c382bf02e2 0x69605d800115ae) (w 0x201c0a6826d0f5d 0x2ec0008ad7034a 0x1d1a0d2c139002e 0x19ac3aa81d9954e)) (q (w 0x50c3a941eb8f12 0x7ac2d586350cd2 0xaec17c84b51afa 0x23a426b8585138a) (w 0xa742ca837919b6 0x94c12781590cb6 0x694008813d002e 0x4e400b80bb0002))) (q (q (w 0x2d52000c0010b06 0x21445c740bb99c6 0x12b428541398572 0x50e11f8806827b) (w 0x4ea0d2c4711601 0xac42a0413b8aba 0x18e278806283d7 0x223a0f7c4ef18cd)) (q (w 0x158c17441f18aa2 0x85e6168310841f 0x238a11dc2b5125d 0x176451f4253856a) (w 0xac659681868503 0x231215ac2970351 0x23419542c1855e 0xa5614a822885cf))))) (q (q (q (q (w 0x1e62174c55b0849 0x3cc5154297852e 0xbde2af839285df 0x82a180c03f0979) (w 0x176452d420b879a 0xc86274860c8623 0xb0202bc057024d 0x16ac50b42b7856e)) (q (w 0xc0600283008583 0x1ac2105c55b0415 0x12845a14329839e 0x146cf8a768657) (w 0x2b0c5608ae505b2 0xdfe29383e886af 0x196a1c4c5271361 0x5c13b83939242))) (q (q (w 0x16040f48010872b 0x35d208cc02f0232 0x5ec266840508b2 0x166c15f843d0232) (w 0x1c5c3b487230efa 0x5ee33887468233 0x99c0d4811902b1 0x1e6406881bf182a)) (q (w 0x2c0c325827b04f2 0x36341ca83930cb6 0x165c00085470e2e 0x1dd4344859b057e) (w 0x10ec3b582b91712 0x5c09385ab087a 0x19ac2ca817a8233 0x161408c417b8b56)))) (q (q (q (w 0x226413f83928233 0x1e2434385850e2a 0x1d1208cc0170232 0x4541188adb1796) (w 0x63413481b5100e 0x2874249877315ce 0x23cc5aa80bb1712 0x10ec2cb85950002)) (q (w 0x4640e98c2d087a 0x2d4a0f4c017024e 0x5ec0da88070462 0x2874573818d04d2) (w 0x23cc5aa80bb1712 0x4640e98c2d03d2 0x10f421d8001068e 0x127205dc017024e))) (q (q (w 0x165416285e3112a 0x1d141cb81388233 0x10c08c84d70852 0x1ac3b98ae708fe) (w 0x6d40dc8135169e 0x1b9c407815b0f9a 0x9fc0688d4b189e 0x19242c287150a8e)) (q (w 0xd1c334865b0d0e 0x5c09380bb0002 0x101208cc7890ece 0x15bc48382bf0a26) (w 0x239411f8747081a 0x65c26b8493053e 0x754284850b099a 0x1dac2cd8595068e)))))))) (q (q (q (q (q (w 0x41f985ab0e2e 0x6fc62c88108273 0xafc6c68c4e83d3 0x7a460a8cdd04ee) (w 0x34409c86cd049e 0x196c344864b00be 0x166c00084530cd6 0x1df42c2871709e6)) (q (w 0x11746d181190b56 0x5c09385810022 0xafc6c681a88273 0xaec2488115026a) (w 0x192c32d805f134e 0x117409c845506c6 0x165c00085850b02 0x4642d580bb0b36))) (q (q (w 0x25e40bd4139802e 0x41a38b8f055e 0x2d52127c5ab0ed6 0xff43b584f303d2) (w 0xd1c0bd8401096a 0x192c02f87170a8e 0x2ec0938139049e 0x5c00081190b56)) (q (w 0x5c08c85ab0efa 0x5c08c85ab0d4a 0x196c00b40bb8b0a 0x1dec5fa87528233) (w 0x19aa09cc7890d0e 0x1d520bdc78903b2 0x17a20ecc7530b56 0x161a0f4c431085e)))) (q (q (q (w 0xafa127c50f0176 0x1dd46d1836d02e2 0x21e42d9823f0592 0x2cc05887db005e) (w 0xe041c783f10146 0xd9c15d84150ffa 0x322c218842f07e6 0xc2447d8321060a)) (q (w 0x1a24325877d01a6 0x1b2c3b4876b0cd6 0x93c09c85ab0e46 0x166c2cb81190002) (w 0x2ec00b81d9024e 0x160c13d8716805f 0x924038810101d2 0x1fc040891d018a))) (q (q (w 0x7a45068603014a 0xfcc1b384150556 0xc841828431085e 0x1df4069830911f6) (w 0x1da433586890c96 0x4e42d587230d96 0x464000802f0022 0x2ec00b81d90b2e)) (q (w 0x16ac324402f879a 0x16ac09c40718c96 0x46400080170176 0x13c0b4803680ff) (w 0xb1c3be87171256 0x160c1b283670692 0x241c0088049093a 0x5ec06983f90156))))) (q (q (q (q (w 0x1e2433586890e8e 0xbc03f86cb0ed2 0x16540ec807100be 0x46405d8001002e) (w 0xbe4f882be802f 0x1c5a01bcdd50e09 0x1dea03fc7150b56 0xda42f140818b56)) (q (w 0x16b400086a50c96 0x2ee53482be814b 0x17a412683f5018d 0x16f408080990bb6) (w 0x146028805315fe 0x2b346b88aad046d 0x46600b82550aca 0x8242dc8a7f018d))) (q (q (w 0x34413c8c8f03c2 0x2ea04dc09b0156 0x26c38b813306da 0xac029804f00a2) (w 0xb1c15e807900ee 0x2ac1b483330aee 0x1dd433586a50c96 0x29439186cb0ed2)) (q (w 0x159456680010446 0x166c2cb801704aa 0x4a4017404f8b5a 0x4cc08a859b0b2e) (w 0x16b4352801704aa 0x2942017c5ad0c96 0x108450c40518a46 0x2f34516804b12de)))) (q (q (w 0x13409a81ab035e 0x69c03b82bf0ff6 0x544028829f037e 0x14a46848237022a) (w 0xfa405880b3140a 0x269c18182bb07de 0xda44de857f0762 0x1d1c352864b0806)) (q (w 0x9540008347005e 0x16b42cd8597002e 0x58c352402f809e 0xbc2d680010097) (w 0x1d042018a52805f 0x26cc9d02a2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1499214),(1,14647012050793696149510),(4,136905371951218),(6,9187442421844166434945),(7,1026919682631073939),(8,16241401970),(9,16712081537),(11,2031799),(13,131950053294161),(19,1117005965943611470),(23,1080964524540829725),(25,130305953980587),(27,529894556034182912768028581902),(28,11543896205),(29,1080962878159519873),(30,8707854109071897878667),(36,175602318527068736271817242003670432923665),(37,8322146319),(38,41377089600247520601077621194719092750),(42,9187564019034172579991),(43,131953811882113),(45,2951834862553510510599),(49,360331405596942367),(54,1094496220117393614),(55,14362787991),(56,16644055056),(62,8486331036855090684078),(63,136351925149754),(64,136348099911786),(67,1974335),(72,516126),(78,75264487744097327649317038),(79,8043744249685446213654),(83,7969961796231957798938),(86,14362787863),(92,517963990832963654),(97,33249408052505628006146065),(103,1080990362997014590),(106,569490201393872848556986195993),(111,414381199000559647),(112,14630215707),(113,14631256219),(114,125358554357967),(117,1080966727188471920),(123,60480320782371),(124,91819019944070),(125,64986515114354248252702858),(126,113813212414094),(127,124804368777350),(128,14905419600110310195234),(129,95117554827398),(130,99515601338502),(137,155187038391655169126636708700255273943074),(140,100617394946216),(144,1080966169043017775),(146,10847144907794660253702),(147,16644964481),(148,1121528261161443503),(149,1121528810917257389),(151,8929264587446643253417),(153,1121499123901980838),(156,1117012562409021471),(157,16241319991),(158,1121528812326486185),(159,1035927981128999046),(161,132503769047097),(164,69521647338553068435914952),(166,9150436343705391923329),(167,102266997956777),(172,1116991675178483841),(174,972895729227022419),(176,66524279136286),(179,2170465435547780508135207559380998),(181,10994736874783114616842),(186,102266259734699),(187,95669055742090),(188,102266125508746),(193,15436726383),(194,59927343505434),(195,639039),(200,986407079811612875),(201,1121528813870252205),(202,7969961829223346954391),(204,2029326509438144774161),(207,2596440601252749426262078562451478),(208,131955220815950),(209,833229156942012438),(210,130304208887976),(217,62568626568112847784632374),(219,1121528813870080169),(236,136354072633434),(245,136905372541104),(246,11289920815357093109778),(247,468430990793433135),(248,563016481592983602),(251,4612167953620597694493),(253,9187505472239016763564),(255,7114301531),(256,119309226336310),(257,56826413423925238221193362),(258,1089973376486105234),(261,8043600134497370824774),(262,16241320050),(263,391858252256043039),(264,75264524628593670587252920),(267,132505983983792),(278,9187573055373639606453),(279,1035941172583776318),(282,8486466157484671156312),(285,132506722214096),(286,50583642390554),(293,74962330121229603585056975),(296,9187573047676252905653),(297,9150670557827942711496),(299,75262384527007905401266205),(304,32989308665898),(305,14362787926),(306,516143),(307,32438948806682),(320,1121529363693281496),(321,16107044891),(326,4353949547791886106646),(327,68177439285347),(328,516155),(329,391843957598109727),(330,4353683833213707083798),(331,4058499894839557218321),(337,495439394216599566),(338,117655663566870),(339,307042983687451524422865059874),(340,1085494515534741673),(344,4612194984013381107729),(346,4058495388490882342926),(347,9187573055373639868629),(351,11677450286),(352,563016481593196636),(357,517963990765748250),(358,12027736546106405347334),(361,16241320039),(363,8412701704141611344079),(365,9187564043223428407462),(367,1040455773166362759),(369,55010294166497286231941137),(371,8117553794013985955987),(372,576523981604708414),(373,7301964598591474088643648282755110),(374,8929151943575325261886),(375,262473513392659557448776220682),(376,516151),(379,576517382991372350),(381,8523391177432659263695),(382,136905439715529),(384,7896138809287613046923),(389,11677958207),(392,75264561576132710451806408),(393,1089941485950525502),(394,1089941485950656574),(396,1115157053278122909712430984547846095248736273),(397,8966158070098450620623),(399,1491007),(400,7969475375035735818254),(404,927842140297699462),(405,1121528813869990060),(407,72846193157825370428661928),(408,75264118800223499019993288),(409,69822255308784818331197457),(410,9187577528181639495814),(411,8597223189173478154382),(414,132505983885488),(416,74962293214230107192426696),(417,50583642456138),(421,75264524642109967430238414),(422,495439944778072078),(423,495439944778039310),(424,14362534027),(425,8523382168583599734931),(427,571997215260460432665081200814),(437,122407908650548009959440401),(439,16241320023),(443,132505044328590),(447,9039999095636198351046),(449,1089941486219149374),(452,74055672609472182782451919),(456,1121515066753458342),(457,9150166057901176995869),(461,75264155630656302175609001),(462,9187505471139035340972),(463,8597218666330316988586),(465,7896156823132540952646),(466,545000433682071614),(470,1103514964244193426),(472,1080977168588685343),(473,9187568539678109270162),(474,921064870356481043704182112306),(477,9187564043226314096814),(482,1121515614361501830),(487,1121529914053157037),(488,8523368657784717566090),(489,9187568552323835429075),(490,8412566580757278351528),(491,11811659833),(492,531473140380483606),(493,1094498969097773234),(494,531473140380385302),(495,531472590289027094),(496,972895731106586825),(507,136903694917813),(509,9187573055923462529205),(519,9187564042676088807631),(520,576525628791570479),(521,50583642456090),(522,50033282596890),(523,563016481593212990),(524,136351656632426),(526,8523368657784717525126),(530,70376663924798),(531,562999986703786013),(534,70376663924795),(543,8486322025807343861928),(544,8892357584104309031088),(545,70376663924791),(546,127557845835904),(547,8929197027406663696571),(548,981897976786681882),(550,16107815023),(557,1382809557453466362643725646629494470992003106),(558,1982691),(560,1884387),(561,981897980947152927),(562,1085468127255666827),(563,950328246959071261),(569,981897980678684703),(573,927844335696650318),(578,508932599234945041),(582,1085494519091929307),(586,66527567487031),(587,9187573055923462799541),(588,119860592762970),(589,9150670554527931392200),(590,4353827965996116467737),(591,62568515887658852229988495),(599,65894095012852750739628170),(601,1080992019110232232),(602,1117020816129196200),(616,72542411870109318009708570),(617,13429734148749316948012),(621,16108069036),(622,15906611372),(624,70376663924814),(637,1026941126060933320),(638,896281202871910422),(639,1040455772025577647),(642,1035947773277429850),(643,4243142982560129671199),(652,1080932636153045022),(653,1080967277011443886),(654,126456051982442),(655,102266997989527),(663,9187577558973267247304),(667,1080990366620901488),(670,100063880601703),(671,486447589735653418),(679,127008962429102),(691,136354878759031),(694,1438543722775463216302242200692544242888974353),(698,7674777888649905578151),(699,4759620302422661128209),(708,7895782988079249932348),(716,16175112399),(719,9187564043775399035049),(723,563013732679901276),(729,14351864145614343323654),(731,14315123789751604543522),(733,15089887040847405711394),(735,7600851288121161105542),(736,14794739135668052885538),(740,3186983),(741,981903479982874762),(742,3285287),(745,3350827),(746,409872651033763869),(748,16711983320),(751,576525630670618671),(752,2028448957264014187361744988487686),(758,3318087),(762,262466865186225998015146319882),(772,3318109),(773,1035908187906162790),(775,1089951383434608754),(776,950324398467506198),(778,277331515939561726010775109666),(779,1080944184179867760),(780,8043712773423704948871),(782,98967590600732),(783,73449032767664997121982584),(785,1116972981198831736),(786,842269349062525062),(787,414381198463688735),(789,8855473083357954695207),(793,4612203982418153283610),(808,80273610948632),(813,16644055070),(823,9187559540726467076264),(829,8929260077246053204030),(830,102816686710960),(837,114363101438023),(851,1035930177266040893),(853,819735405792378934),(854,968376736504135827),(857,616564265157791339876579729574),(858,72542411861103217461215246),(859,8154037410059187527787),(860,1116991675178483832),(862,116009685147786),(866,563016481794539582),(867,136355683680375),(868,136353267253359),(870,98967590600828),(871,1085463729074946190),(872,113261912383542),(873,8412683685340961161351),(875,481935193277063182),(876,13825441903),(877,563012083009585200),(879,576521231281930295),(884,136905507012789),(896,136354878414967),(900,8854941590977262116893),(908,136901815607472),(916,576525631073640510),(924,596757225156504630374375481510),(932,4722929496051092512797),(940,576527280475324478),(952,1040445325121503367),(965,1094495120471548102),(967,125359158403281),(968,113813011112078),(972,33247747651866065744683025),(973,414381199000559645),(974,12483674158),(975,1035908187906162799),(976,74962293182698311858643142),(977,316950432936937920507253448730),(978,972895730972352647),(980,576525630670757950),(982,4058765631409378418702),(984,16108011631),(985,72846340947973834312122568),(986,136353804632183),(987,136354878374007),(988,8855198355534348337206),(989,3210116291837896589320),(990,8043712770668483002454),(993,136355885252793),(994,132506722082992),(995,116010826260627),(996,8892357580805170086086),(997,15435948062),(1000,1121528814205984944),(1001,1044962122311065775),(1002,576525630670954558),(1004,12483739711),(1005,80273610948732),(1007,8892262983769765953582),(1008,1040449725382910154),(1009,981898531508961418),(1014,8043712753078981705863),(1015,35667554709024130031992854),(1016,1117005969500332110),(1017,117659958960158),(1019,1040432131183337622),(1022,14315123807345938333762),(1025,136351656632350),(1027,132503769120943),(1032,97315101474862),(1035,1085494517078286505),(1036,16107184152),(1040,932356186829086859),(1042,12483674175),(1044,16107036702),(1045,8523413693231168536710),(1046,1040432130981970062),(1048,13825335326),(1053,133047819984926),(1054,4058499894839288782862),(1055,4058770143805837008938),(1057,9150670557827942449320),(1058,133054732320879),(1059,134702658117778),(1061,133056343752823),(1064,132505715417264),(1065,16107552879),(1067,4464503913093844484121),(1068,6862751807501150666800),(1070,136351858475181),(1071,4722911482202070384665),(1075,8486488679886492393677),(1078,15906472108),(1081,4722929492202868924445),(1084,136127569817955574348880391086603411529738),(1085,136123913954134861145157962233594213646345),(1086,8596759265629327753272),(1087,136347294523422),(1090,936862535571259531),(1092,96768768655499),(1094,936862532081139847),(1096,837765749099577482),(1099,132503634903209),(1100,1116994973847191595),(1102,1085492868750647503),(1108,463901001410535438),(1109,4353683833214512390169),(1110,4464643520833666670617),(1111,8892172917825204510886),(1113,103915594293390),(1114,96218677321870),(1116,136905506881717),(1121,132505916866767),(1126,118211393167510),(1130,1040449725315760270),(1133,124806650757288),(1135,8412710711340798976150),(1136,1085485721589465289),(1138,125358889951436),(1140,132506990534832),(1141,136904500256972),(1145,125359158419656),(1152,132505044336838),(1154,2028404386284037923462673126735878),(1155,544983389170819097),(1156,132506453704913),(1158,8596759261228663439377),(1159,132503232192542),(1163,119310837670039),(1164,1099011915177935026),(1167,16711983319),(1168,270248416054075421),(1169,136903627784342),(1170,563012083009732682),(1171,1121528813870252208),(1176,1040449725517127830),(1179,576525628791447583),(1181,132505044336782),(1191,131953610055734),(1192,562999986703556637),(1194,391843957598208031),(1197,114363102478471),(1201,8486475169637500305608),(1206,75264635363109006095343816),(1207,136903963369680),(1209,8486331036855090659496),(1210,38690090857706758429335614),(1215,8486322025257252274310),(1216,15906570445),(1218,1117012018962473160),(1223,1121530463808970968),(1224,517946946456313882),(1228,1080992019110232231),(1229,75264561576132708304060583),(1232,1044962122311327951),(1233,9187514494833246453960),(1234,508950193568473105),(1235,4058644027621698166801),(1236,136904768676024),(1240,1040450275608510671),(1241,1121528814205984976),(1242,1121528813870244016),(1244,1044962122311000233),(1246,136905573990583),(1247,4353683833214512390166),(1250,981899081869263046),(1253,132506722107596),(1254,4243215057748501389391),(1257,1049465169229701254),(1258,1040428282691272873),(1259,1085495615515713566),(1263,9187573055923462799573),(1268,963836848563445846),(1270,136904768684215),(1275,792729753094414482),(1276,4722897969753384009759),(1281,481935193277063238),(1284,133056342933615),(1285,114363102224523),(1287,75264524642109967228846280),(1292,8929206035155875692742),(1293,1085494518957662409),(1298,8929264583050610270409),(1303,136901815623856),(1305,8929061901822569136274),(1307,1121521666105204940),(1312,75264561580636860640370904),(1313,1121529364297220297),(1324,136903627743435),(1329,9187564041576107335884),(1332,6161707950666083065870),(1334,1103514961828012178),(1336,9187564044322335940742),(1339,972895730300936330),(1340,7342335626572550955106),(1341,819750800968704143),(1342,6936818046012461760659),(1345,132506722107595),(1352,9187564043226314367183),(1353,1089990971155439762),(1354,1040450275608486035),(1355,1040449725315375251),(1357,133056410730662),(1361,8966090515553747280019),(1362,131949784834078),(1364,98416425255046),(1366,1026919682631073959),(1370,1040432681274695830),(1371,6161743979463571816470),(1376,1040455773166624934),(1377,69823804979453883109982342),(1381,4612203982418153299997),(1382,15369437304),(1383,125908511481958),(1387,132503702012077),(1388,74962256293718160435437736),(1391,136905573990589),(1394,127008760782983),(1395,9150670554525783654568),(1396,1121528813870399654),(1399,4243246592293017018410),(1405,842269348727054478),(1410,13824811023),(1414,4722875446807444717585),(1415,8412526042313250930856),(1416,396364601467789343),(1418,131953878499355),(1421,1089970077414260850),(1431,4722875446807444709393),(1436,8597218685024632193230),(1437,132503500611645),(1438,134706416476340),(1439,1089984367172657233),(1441,132506721845420),(1442,8892267494516890919078),(1445,127008760971335),(1448,1090003059340124272),(1455,1067478470576758987),(1456,842273747109200022),(1458,131956026753136),(1461,56826413423925238221193367),(1464,14832845001),(1468,972895731106365586),(1469,1040455770549117063),(1470,127558852501670),(1471,96768768532615),(1472,9187577558973266985127),(1473,6789226075725338370219),(1474,6862981525173181964454),(1476,16175128777),(1478,517972787932479526),(1479,1085492869287575764),(1489,995365894782615612),(1493,1121523315976298665),(1500,1085497816217338028),(1501,1121499123834814637),(1505,68915745429567472613580967),(1506,118761685573767),(1508,1117024664621293736),(1511,131955691233486),(1512,8080516174183870578843),(1513,16307929118),(1514,68175828475979),(1521,136905372336297),(1523,1121514518809747640),(1524,101167351849095),(1526,562982392370028573),(1530,4612167953620597465117),(1538,133056478109894),(1540,1002761658176755697778466242579),(1541,1116996073896149165),(1542,128106460790951),(1543,136901815558313),(1550,1040432681274720431),(1554,563012081197383710),(1556,599232499111769452597506064552),(1558,16175112368),(1560,4612194984015260254237),(1563,136905439895721),(1565,1121530463204958380),(1570,98967590600728),(1571,98967590600810),(1572,1026919682631098536),(1575,32989308600346),(1576,4243233079294842822703),(1577,15435948079),(1579,119850727104539),(1584,8486484121854260568154),(1586,117651435413527),(1588,517946396499173398),(1589,837769589873303595),(1591,6107389979),(1594,117659958239255),(1597,1035926881885814886),(1598,33249260316405857410867214),(1602,9150620988537844391975),(1604,1094502817254269129),(1607,32989308665882),(1608,136904701575337),(1612,13825335343),(1616,914281307998478367),(1617,932341891634380939),(1621,963872580610285595),(1622,9187564043776405405867),(1625,562982392370012186),(1629,96768768688167),(1634,132503299317935),(1636,1026941675816779983),(1639,517946946456313898),(1641,4612203964823819771933),(1643,33248374904214966652682271),(1644,14765654105),(1645,132506722099376),(1646,1040432681274704047),(1648,136355683942519),(1651,9187564044322940010673),(1654,932341891634348167),(1655,1121528813870096557),(1656,932341341542989959),(1657,1080983764786307162),(1662,126458199982199),(1663,13825335320),(1669,1080983764852793371),(1672,133055269232668),(1675,455617248347785962607578832910),(1676,136351656632348),(1677,1121528813870317752),(1678,8043744286519219970071),(1679,136355684073591),(1684,113255805181980),(1686,1080962878159519856),(1687,594245071879327059109264850984),(1688,132506721951920),(1692,1026919682966642856),(1693,100063545024542),(1694,133053121749022),(1695,126456051982451),(1698,4169446095851568226321),(1699,1117012566570098778),(1701,136351925076015),(1702,1080966172666880043),(1703,136351656673399),(1707,126451824091242),(1709,1116994974384054330),(1711,1117024661198004336),(1712,126456051982360),(1713,981883686357368922),(1719,1116996623987441784),(1726,72846304009446391815987376),(1733,1089975026223218802),(1734,102262903267371),(1735,1080990362393010288),(1737,74055635715979087561023695),(1738,1040450275608486038),(1741,614054531318686490210756542495),(1745,16175128745),(1746,8744738590020196720838),(1751,133048558280751),(1752,1121528813870317751),(1754,9187527989687397810345),(1762,1080990368768385136),(1766,7449468952),(1770,4169428079254035374094),(1775,131956832059503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee2027c02f0505 0x28bc1438d2d009a 0xafc0d381bf1776 0x88c09980eb022a) (w 0x165c00b82550002 0x10a43a7404d8b36 0x1d0404487c70092 0xfcc201844f078a)) (q (w 0x1d7400b82550002 0x28c322869f0d7e 0x11e426187768093 0xd342ca81350ede) (w 0x45400d85970002 0x1446a682be80a3 0x8c024857f0926 0x2fb462781db0472))) (q (q (w 0x134388827f04ae 0x17c1a68303009e 0x1e0c00d869f0c8a 0x165c00b82550002) (w 0x1a0a017c02f0b36 0xbc024c6890b5a 0x1dd45f6869a805f 0x2fb434a404d8cfe)) (q (w 0x13417b86790e8e 0x1d1c13f8588809f 0x10a43a540518cf2 0x27e44d280d50606) (w 0x1dd432086610d36 0x14cc028409b85ee 0x1af4044809b1702 0x8dc0118351078a)))) (q (q (q (w 0x95402781db0472 0x5c2018001005e 0x8b46da4051889e 0x2f3c17f83110966) (w 0x9542bf8001068e 0x36d400b409b802e 0x12cc2c08b70814b 0x9542bf822d014a)) (q (w 0x14404d8455002e 0x377c017867a814b 0x2941e68001068e 0x25bc3538ba2814b) (w 0xa058c73d0eea 0x5ac17785d103c2 0x313c64780f3006a 0x11a42678a2f04ee))) (q (q (w 0x13dc0df81c9038e 0xa8c4d382c9161a 0x17c1b48017134a 0xc52001c001165e) (w 0x25ba01acc570b02 0xaec3a3878b00da 0x27e44d3800305a6 0x41a38369006a)) (q (w 0x5c12a857f0926 0x2dc464482d28007 0x95c4b784251332 0xc317864b0c7a) (w 0x9542bf83471bbe 0x14cc04d80a50162 0x5c0178051137a 0x106c5b840038002))))) (q (q (q (q (w 0xd64b783311672 0x159456680030d2a 0x29412a857f068e 0x400b80510136) (w 0x2dc464483148007 0x111404d896f0662 0x9542b28acd0806 0xd1c6ef802f002e)) (q (w 0x17c01b80518002 0xc31c870d0d22 0x375438640038002 0x4148863900be) (w 0xd201bc0030122 0x1c14201857f0136 0x2b340018291006e 0xd1c00b82550aca))) (q (q (w 0x1446e240038002 0x1c443b78291084a 0x41a38ddf0006 0x13443ce4003805e) (w 0x2c5413f8257026a 0x1a0c38887830d3e 0x243201ac003002e 0x4201857f0666)) (q (w 0xc017801704aa 0xccc6124037806a 0xc00b82550d4a 0x146000803506d2) (w 0xdbc68882570e8d 0x33740e584250c3e 0xd1c09a8c1d0736 0x5c12a85650002)))) (q (q (q (w 0x454359848e8137 0x714586883d0926 0x14402f809b0f3a 0xbc12a8347006e) (w 0xd42718003002e 0xda442c402f8002 0x95401a83330e2e 0xbc0008003002e)) (q (w 0x145f48890805f 0x2ad40458847066a 0x9544128135183a 0x2c1435a4035802e) (w 0x95c08a81350f3a 0x18e4325863109c6 0xd401786450c5e 0x5c00083470006))) (q (q (w 0x2fd42c2863e8007 0x18c432580010c86 0x29a2017c0030c5e 0x4d415f8b0509e2) (w 0x5c12a80030266 0x46201ac001068e 0x5c5dd8a2f050e 0x1b8c15886e0806f)) (q (w 0x6fc01a82650616 0x4c409a802f006e 0x5c12a80030266 0x5c094809c805f) (w 0x266a01ac02f0006 0xbc01a82870b06 0x5c12a80030266 0x74c5e188068007)))))) (q (q (q (q (q (w 0x4cc0018565159a 0xcaa017c01704aa 0x245c602403599de 0x1f46738db107f6) (w 0x95400083470472 0x7540eb8119002e 0x75c30f40518006 0x5c12a856503aa)) (q (w 0x150c4de407d8006 0x65c28484531212 0x2b3466282050232 0x74c01788070aca) (w 0xbe00b82550006 0xcc44d1837b0421 0xbc11c83c5016e 0x3374194806b0016))) (q (q (w 0x41a381d303d6 0x2fa40018565159a 0x142017c01704aa 0x1a42028c00303a6) (w 0x100c027884b126e 0x15411982db0722 0x46400b80130002 0x74c15f81d703aa)) (q (w 0x1f40ed8003010e 0x13c45828d1700a2 0xd1c0df81d3057e 0x21c00b82550002) (w 0xbc367404f8006 0x13c51781890006 0x21c2124051802e 0x157c34a405589e2)))) (q (q (q (w 0x32ac647407d8d36 0x134386408b8e0a 0x15403e808b0abe 0x41458051057e) (w 0x9dc00180870026 0x13c517821503b6 0x4ac0fd404d802e 0xc12a8565159a)) (q (w 0xcc40264055802e 0x2b341a3850d0956 0x65c12a80010aca 0x28bc10a80550516) (w 0x600b8003009e 0x422988471379 0x95444b8c2903fa 0x85402a828b00a2))) (q (q (w 0xc0278017145e 0x85402a828b19de 0x5c0278a2f0006 0x27b4229850a8003) (w 0x13600b804f0006 0x6e419a800b02f1 0xdc08c802f043e 0xc02684ad14e2)) (q (w 0x8dc011804f145e 0x5c12a80010472 0x41c0288972805f 0x28bc0008035005e) (w 0x5c12a8003009e 0x1092001c31f0003 0x5544ea40178aae 0x10c192402f9372))))) (q (q (q (q (w 0x1c005806a806f 0x13e5ea8754809b 0x1992028c53d0ee9 0x158438640559156) (w 0x74419740878dd6 0x26e24f81bc8117 0x2e204ec4fd1201 0x2961c584150d16)) (q (w 0x2c61e0878f0f65 0x4f2059c00104c5 0x221447040b783a2 0x14c205dc2cf113a) (w 0x2421240d58ae6 0x1a6c34785610122 0x103c056809e81d7 0xafa04fc3f30806))) (q (q (w 0x6fc02c88a903a6 0x115419c833d06ba 0x1a3c04f869b0122 0x3ae3e580ea813f) (w 0x29e44e2409f813e 0x124c34d87cb1076 0x143c521828111e6 0x27c475845501d6)) (q (w 0x1a6c34c868f0ac2 0x3ae20784fa813f 0xc4a04fc001013d 0x243c15f86e909d6) (w 0x25bc34a801303a6 0x12844d9819309ba 0x1a74048809f124e 0x11742908c3a813f)))) (q (q (q (w 0x137422a896f0696 0x27c25089b30326 0x1f400984248233 0x4a6048896f00fb) (w 0x20c4048811900f9 0x8ec2558331013e 0x27c41881190252 0x2432d407d8d32)) (q (w 0x12840588a40813f 0x1b41c48a908233 0x1fcc40180b10af2 0x2712058c69913ae) (w 0x74c19e8b45181a 0x24441884eb057e 0x10b441883790476 0x27c05885830d22))) (q (q (w 0x143c000869911e6 0x21cc5e9409f8d3a 0x27c34f8aa50b5a 0x27e33686a50856) (w 0x34f404888290849 0x1a7c2d68001013e 0x58434740918d4a 0x21f428540b18d46)) (q (w 0x114443e823a8253 0x1a8c32d887f0162 0x1a8469e80910232 0x24634c8001013e) (w 0x94a03ec45100f9 0x1144048807d0682 0xbfc28184b280fb 0x1be417186368123))))))) (q (q (q (q (q (q (w 0x1341d68b78813f 0x12440de802105c2 0x1c4426f870e8043 0x34c63786748163) (w 0x264208ccc570e0e 0x1b5a095cc6907ae 0x4c024413180be 0xd7c021841c8267)) (q (w 0x1b2021c7a50fc2 0x143c521413d8b02 0x29606c80a482c3 0x58e3e8833f124d) (w 0x1a7a0b8c2ff1389 0x11720bdc64500ba 0x7444641c78b06 0x75e44e87a08393))) (q (q (w 0x1a1a0f0c4e90ced 0x137c34041e9882e 0x1a1a0f4c1e903d7 0x8320fdc5ab0012) (w 0x98a0fec55d0b02 0x286a102c5630806 0x272c15c82f506fe 0x58c51b89df131e)) (q (w 0x2ba2104c4a1185a 0xeea108caad11b6 0x54c10881cd0a42 0x346c4c784970bb2) (w 0x158c13182090806 0x54e2ae820d0446 0x97c2ce88991b35 0x6fc2ab81530d46)))) (q (q (q (w 0x15d2104c5a1057e 0xb644d08ac10a06 0x8260e98208842b 0x54c2ab81390d45) (w 0x29ec01186d2845b 0xae2119cac11586 0x7f4116423781fa 0x1cd41bc8d7c845b)) (q (w 0x158c1318557045a 0x54c111820903fa 0x82617d806c82a7 0x82444e878f0635) (w 0x147c48c422d80da 0x237c44e85430afa 0x147c29842398f1e 0x75419e42498afa))) (q (q (w 0x150c2a282b918f6 0x118411d84ad0492 0x8e41f483ed059e 0x15843ab81fd00da) (w 0x83412f81530f6e 0x88c2b182630aba 0x88c0a987b7040a 0xe0406f869a83ab)) (q (w 0x10ac0fe850503aa 0x37e11181530ac2 0xe642a1824907d9 0x1d5c51b846114c6) (w 0x8e6256859e83ab 0x15840ea837312dd 0x1574106856304c6 0x88c0a987b704be))))) (q (q (q (q (w 0x25bc13141d581be 0x37c11187b70ac6 0xe644b140df82a6 0x8ee201890906fa) (w 0x37a124c3e112c5 0x7542b087570476 0x157410681530f6e 0x37e111856304c6)) (q (w 0x9241c084270cfd 0x1b43ba850512de 0x8342b1826303fa 0x158411187b70aba) (w 0x158c13187b70806 0x8143db41538446 0xb3c0b841d58446 0x7542978579055a))) (q (q (w 0x1edc06f856304c6 0x5c60a981fd0446 0x165428e86b71991 0x54c3ab80df0a6e) (w 0x150c29985610eea 0x83411187b702e2 0x98c3db84030aba 0x121a0a9c2230ac6)) (q (w 0xe41a240d581aa 0x2b3c1ab4037806e 0xb6456782368073 0x945b08a3282e3) (w 0x117454d882b000e 0x7f614d83d483ab 0x12ba02dc02900b5 0x188a102cac105b2)))) (q (q (q (w 0x17415a423780ca 0xedc063423b823e 0x834176424d8632 0x94e0018424849f) (w 0x109212ac0030705 0x95e001820d1b5e 0x1b92132c01104a9 0x93a12bc01104ae)) (q (w 0x85405e424f8006 0x282426f882d0efe 0x8563bc845d04ae 0x129409681d10e71) (w 0x9e60d58b4284d3 0x72424585030efd 0x11744228a0909be 0x2dfc01180250ef2))) (q (q (w 0x19410a402384ae 0x5cc00588451946 0x362a0e4c26504ae 0x9d41328a09005e) (w 0x224554845d04ae 0x230a10ac1c90c1e 0x142426e886d130a 0xde40d881ad15d2)) (q (w 0x102c66442839712 0x2a0c15983390942 0x2e24141835d0646 0x137c102877f06f2) (w 0x11743b188451412 0x8540b681c90ef2 0x44212858504ae 0x954011820d0006)))))) (q (q (q (q (q (w 0x337437d40238022 0x137c134877e8393 0x11743bc88451636 0x1de210ac25702da) (w 0x9a63bf825589be 0x186a141c25703a6 0x12ec0b584d30ba6 0x16440bf803100a6)) (q (w 0x2a443c416b81de 0x1e1433383f3048e 0x28244da88c302d2 0x5ac21584370ef2) (w 0x1b0c32382550efe 0xa0c0cd87610e3e 0x109413f80d1189e 0x95c001820d0022))) (q (q (w 0x1e1c34280010df6 0x443508425108a 0x9563898003041a 0x5fc01880530be9) (w 0xc60778c4f047a 0x952077c011049d 0x5fe12b876303fa 0x32b210ac2151411)) (q (w 0x30341af424f8942 0x121a141c50b0376 0xa8e49384a106aa 0x2cfa155c1d304ad) (w 0x133c27c84931342 0x11743bc84df0db6 0xaac3bf81bf0e86 0x722155c0110f0e)))) (q (q (q (w 0x124c2b8823f048e 0x100c33387c50f0a 0x8343b183f311ca 0x95c3a180110556) (w 0x4446180ee8023 0xfb401185868023 0x85c51282b9077a 0x1d8c008848d067a)) (q (w 0x99413482ab0e86 0x8e13f80308023 0xa4a018c17f053d 0x4540968031047e) (w 0x1bec00886a104ae 0x173409240ef8002 0x7b400c802b0bae 0x20c1ee80c90c8e))) (q (q (w 0x199c103890707f2 0xe7458d825f0f0a 0x11d40cd876302f2 0x89c1498889036a) (w 0x1bec35080af041a 0xc008800101de 0x952015c2570062 0x3bc0da802b02da)) (q (w 0x205c3bf402b84ae 0x10941ee85af0576 0x1e14333821507f2 0x4240838bab02f2) (w 0x2bc22e8003041a 0x22240da86fb0d42 0x44000825701de 0xc411f802a8023))))) (q (q (q (q (w 0x137c13240118022 0x1de412b81d30efe 0x282413240118022 0x7cc04540118022) (w 0x19aa015cc1d19ba 0x198c27381870d8a 0x100c33486610aa6 0x22e2d5866a8063)) (q (w 0x74c6be40ef8cd2 0x13ac26f82bf0cca 0x19542ab80ef09c2 0xc43f083170002) (w 0x100c33488e50cc6 0x197c32c80e5030e 0x16ac2b4403187fa 0x432a412d8a6a))) (q (q (w 0x7263ac801082ff 0xc433184e904a5 0x8562c08010841b 0x100c334820d0aa2) (w 0x22e20186690116 0x19743268bf50c9d 0x19ac33180310116 0x34c46058b428063)) (q (w 0x198a045c00103a6 0x16ac33085530faa 0x836001866b0cd2 0x11545c783990491) (w 0x2ec32842179186 0xb4c12940bb9546 0xc432f82170026 0x198432c84ed041a)))) (q (q (q (w 0x52409e8a42842f 0x834018865f042e 0xabc05d8a428293 0x22a40bf40bb8cbe) (w 0x85e02c80650ca6 0xd7410b81d300d1 0xae42208a59037e 0x2ec075866100d3)) (q (w 0x5241bc80310f4a 0xf6a10bc20d0cbe 0x160c28f424988c2 0xf1c491857d0492) (w 0x5244618217077a 0x1f7a10bc20d0062 0x195409f8c4503de 0xfa415d800107ee))) (q (q (w 0x61c3d28661077a 0xde411c88c3068e 0xa0424980690062 0x1e9405d80eb042e) (w 0x8340a488c306f2 0x1a6018865f0cc2 0xde4021c2d90085 0x3ae3c5822c8177)) (q (w 0xef4075848d1431 0xb02075c45507d2 0x1044329413f899a 0x15442d5800303a6) (w 0x52409f85088293 0x8240088a410cd2 0x10ac07582d511e6 0x1964335865f08aa)))))))) (q (q (q (q (q (q (q (w 0x3ae01880690176 0x2ec32c89750cc5 0x16ac001803100d2 0x4fe00886690cd6) (w 0xfa415d8a030cc5 0x2ec32c813f07a6 0x3ac1b1803100d2 0x2ba41188b78827f)) (q (w 0x7220a4c3ed1a36 0x19a432c866309d2 0x2ec1bd82e70292 0x11741be88f307da) (w 0x242409f865d072e 0x197c018806901d6 0xb9c0a486690b56 0xdec05d866b08ba))) (q (q (w 0xe5c1f6837d11e6 0x3ac484813f0cba 0xc03480310cbe 0x1604501865c827f) (w 0xfa415d86590cc6 0xd8c484813f0732 0x197c03480bb01d6 0xbc40bf40698062)) (q (w 0x3ae6b084248177 0x197209fc4df0cc5 0x4fc1d2414988ce 0x155c05d80690cca) (w 0x4ec212417f8cd2 0x2ec09f80010caa 0x1a4332866b0b5a 0x1e2c0a441c98b06)))) (q (q (q (w 0x193c4d382bb07d2 0xc4326866b0c5a 0x1a4332865909c6 0x2fb4335414986c6) (w 0x440f2864d0c9e 0x195c00086550292 0x16b422141498392 0x115409e813b0cd6)) (q (w 0xc432c84e30292 0x432a80690cca 0x794659866a8277 0x10c075413d8022) (w 0xc409f866b0b5a 0x405d80690cca 0xadc09e40438276 0x34407280010caa))) (q (q (w 0x4ec021864d0c9e 0x72432b865f00d2 0xecc0d1801080d3 0x26c405183970732) (w 0x3940348a951b2a 0xc432f813b0086 0x72432b80010caa 0xc6000865502fe)) (q (w 0x13a4148856d0849 0x18dc02f86ec8087 0x2ee12c822080d3 0xe2c32e83f90ea5) (w 0x69a075c3dd07be 0x4ee08b82930296 0x1df42d580130ef5 0x16b43be413d8eee))))) (q (q (q (q (w 0xe2c131413d827a 0x4440858158827f 0x10d41c383b88293 0x59c05f802d1a5e) (w 0x1d740af805b00f2 0x1cda02dc0610e3a 0x16b43224027804e 0x77c0b340618c96)) (q (w 0x89c08b811d03ce 0x2fe2cd85950452 0xbcc01480530bc1 0x1be20a5c07900ee) (w 0x5fe00086ff0b5a 0x2daa0d1c50f0b0d 0x25440538381032a 0x16143a78d0b0866))) (q (q (w 0x96428d40a78d3e 0x69e2c18010832b 0x16c16640bf817e 0xb4060805307ba) (w 0x1e403b811d023e 0x6fc29985ed107a 0x90414f857d0202 0x98c09d80bf047e)) (q (w 0x1a7c0bd80a9014e 0x1d7438e86650036 0x166c2cb85950b5a 0x6540af80f30002) (w 0x10e202dc15b0336 0xe341c380ed00a6 0x334042828501d2 0x59c30485dd0132)))) (q (q (q (w 0x90411281010b82 0x57c0b280f3017e 0x14e054811d022e 0x264066815d0109) (w 0x904112816700f6 0x2fc08e81170152 0x17441e805304c6 0x1a9433581c50152)) (q (w 0x16c3b487230f06 0x1840bf80010b2e 0x1d742d6876880b7 0x59c0168c0880ef) (w 0x6c12080790202 0x1ee0af80f30cca 0x1ec2d680530cd5 0x23ac41e8327023a))) (q (q (w 0x8fc14f8acd037e 0x4ec15283d9017e 0x166c2cb859500ba 0xfcc03b817f0aca) (w 0x14e000840304c6 0x29e35285ad0d3d 0x16c20180ad00a5 0x14e05380610002)) (q (w 0x16e05680a90391 0x16042c984330e9d 0x314423c8011097e 0x16542d6862b0ede) (w 0x31f2056c0010b2e 0x3063c18775038a 0x32442498533015a 0x165c201857f0afa)))))) (q (q (q (q (q (w 0x174099817f027a 0x302056c061014e 0x11640d340c180ba 0x9042dd861305d6) (w 0x1994315876f0452 0x165464880c10b5a 0x15940af80f30b2e 0x1842cd814100ee)) (q (w 0xec0bf80a700b6 0x4cc02982870512 0x34ba074c001027a 0x59c0f682c3070a) (w 0x17042eb81650106 0x1ea041c0f302be 0x20c115811d033a 0x1654332824d0482))) (q (q (w 0x1ee0af80f30b36 0x20f4254811516f9 0x1ec2d681c50182 0x23ac1ee8b11064e) (w 0x98c15280e907e6 0x42c0a0805b015a 0xa2414c82870076 0x29c02e805304ee)) (q (w 0x5fc099806100ee 0x4f400085970b2a 0x16b46c64053824e 0x1fa029c0531a9a) (w 0x14c09e81650026 0x1ec05f813c80f7 0x2b62c1807a8107 0x32143b9845905d5)))) (q (q (q (w 0x2fe00085970b2a 0x2141c7858503b1 0x8940b38099019a 0xa7c0df883d023a) (w 0x4405f8da3029a 0x13cc2cb8687015a 0x8fc56b824700ba 0x16ec309805300f6)) (q (w 0x90c09e815f0482 0x14c00980f30106 0x1c842d5872280f7 0x1da2041c0530026) (w 0x4c3b240858b56 0x20c029807b010a 0x3bc009805280f7 0x4c038407b80f6))) (q (q (w 0x1bfa03dc05300f6 0x4c041c6fd0b56 0x16c03d40858002 0x195c0008053010a) (w 0x14c042807b0152 0x196a02dc13d02ca 0x14e02d80530026 0x4c32d829700e1)) (q (w 0x2a4018405b8b2e 0x166c2cb879880f7 0x2140e28054810b 0x216068826680ab) (w 0x196c07788ab0105 0x18204cc0010b2a 0x4c0bf80a700aa 0x6a202ac5950132))))) (q (q (q (q (w 0x1dba04cc59b0b2e 0x20a056c7750b5a 0x7ec34440838002 0x1c411d865a817f) (w 0x3062cb80130106 0x16ac3b940cd80a6 0x5346d180e98eea 0x3ce00980ed8512)) (q (w 0xeec3868ccf0de9 0x4004850f08ba 0x334079827700a6 0xe4c34341178336) (w 0x1fc13b80530b56 0x47606680f3022e 0x47403f83930d11 0x14c06680f3022e))) (q (q (w 0x30407440cd84ee 0x3ce0298da30026 0x16ac3b481130ef9 0x165c03f8d4b03ca) (w 0x44e07a808300a6 0xaec0398063004d 0x102c24880c90466 0x160c4c0845d07e6)) (q (w 0x133443682b30226 0x7040a4819b0002 0xad408a80e90386 0x20c054859700a6) (w 0x2a6a031c65b00ba 0x16ac15340738b06 0xaec0398d4b0226 0x9c1b18577069a)))) (q (q (q (w 0x45403188e90a12 0x17407a8b89056a 0x70c02a80e9040e 0x30412e865b0382) (w 0x16c11f885d00e2 0x165c14f801301de 0x33427980530002 0x14c04c405581e6)) (q (w 0x1ce040877c80c7 0x14c02a81bf00b5 0xabc17c81d680ab 0x97414f405b896a) (w 0x1dda04cc0010103 0x1d3a060c77d0b5a 0x17405340cd8b5a 0x1c24090405d80c2))) (q (q (w 0x14c2cb8297090a 0x154053804900c2 0x10cc09f841281d3 0x1d3c3c18d0b0466) (w 0x4422e8c3716ca 0xa5c2c18585038a 0x47c056854f01d2 0x124053805d00c6)) (q (w 0x66c000859700c2 0x1540bf812700a6 0x42c087803a80a7 0x16b438b40558222) (w 0x3343aa405d8e22 0x6e1b4801a80c7 0x3363b485ab0ec9 0x4aa074c10f0291))))))) (q (q (q (q (q (q (w 0x1ec63240f381a2 0x49c0a7889680f7 0x44e2cd8053057e 0x14c15f808b024d) (w 0x54445741178b36 0x74c089811702ae 0x166c02982bf024e 0x9c1bc82828227)) (q (w 0x74c000805900be 0x166c02982bf024e 0x98c5af87e080bf 0x173c2f682cd093a) (w 0xb40148475024a 0x214406484b5028e 0x44c074800107e6 0x23a466d837901de))) (q (q (w 0xafc09381d3004e 0x1ec038822900a6 0xa62cd85950106 0x23a401484dd08a9) (w 0xafc09381d306f2 0xa6013859b00a6 0x56c0da8c0d1771 0x1c5413b80d1189e)) (q (w 0x91c403867d0d0e 0x40868029047e 0x23a466d808301de 0x14c15f812703a6) (w 0x262014c0270b36 0xa4016c159032e 0x49c0e9802711d2 0x44c2cd8053057e)))) (q (q (q (w 0x49c0e9802c804f 0x44c2cd8053057e 0x442c081388053 0x8ac11481e5048e) (w 0x1654016c1b5022a 0x14c15f812703a6 0x166c041807b01de 0x79405f40c9804e)) (q (w 0x49c627826101a2 0x56c01640bf8106 0x9dc143807f017e 0xafc09381d30b2a) (w 0x20c03d80ef00a6 0x2b92016c0270b36 0x2b9c03984c708ae 0x6ec444815b00d6))) (q (q (w 0x8fc1148115036a 0xa4086802d100e 0x74c2cb8595099a 0x44c02982bf024e) (w 0xd1c2cd808300f6 0xaf43fe4029804e 0x641cb85b304c6 0xf2c0ec80f503ce)) (q (w 0xc3418388ab0452 0x8fc10e821b0f5a 0x2c3c40380730022 0x16540b683d50b06) (w 0x44c07780cd0002 0x17c1a6845108a6 0x3a448483af0b2e 0x14241b185770542))))) (q (q (q (q (w 0xafc09381d30052 0x1ec038859b00a6 0x2e1200cc0270106 0x43411f8229022a) (w 0x2fc13b8099100e 0x16540ad801900fe 0xafc09381d30226 0x20c03d859b00a6)) (q (w 0x8a407681428033 0x6d4064811500fe 0xa442184750032 0x74c041859500f6) (w 0x166c02982bf024e 0x18200cc65b0226 0x14c15f81d30036 0x4c053401b8b36))) (q (q (w 0x4c00c40278032 0x412d843e8053 0x642cd8053057e 0xa2c4d4800c805b) (w 0x7c4e98109020e 0xa7c0da81b9087e 0x14c15f8001005a 0xfa200fc0190b36)) (q (w 0x2b7c2bf8523181a 0xb600c80010806 0xdc41ac83391991 0xae406080430342) (w 0x4cc03b8adf0a86 0x18c13b80f500c2 0x4401682630b02 0x1540fe805d03ca)))) (q (q (q (w 0x8fc14f822b13aa 0x9c03d81150452 0x129c014859502fe 0x6d40008c0d0032) (w 0x166c02982bf003e 0xfcc30880d48087 0x76c60684810086 0x794008802d04c6)) (q (w 0x275402a81fd00ba 0x8a411f829f0456 0x5fc013807b022a 0x7c00c81b50b2a) (w 0xa42cd8053057e 0x148424340438002 0x15ec1f983dd0576 0xb413180430afe))) (q (q (w 0x7f402e81e50022 0x8a4115823f053e 0x7c4ea81b5022a 0xafc000859500f6) (w 0x9c00c859b00a6 0x7e014805502fe 0xb600687ef00b9 0x1ba4201801100f6)) (q (w 0x6400085950afe 0xec02b817f004e 0x7c0e780290396 0x10e2cd8053057e) (w 0x14c15f85950059 0x100c63a817f0b36 0xa400c8001004e 0x68400d80c2805b)))))) (q (q (q (q (q (w 0x160403180c101fa 0x165c475802d0022 0xa40308055004e 0x166c02982bf035e) (w 0x10c0008c0d003e 0x1fba016c019022a 0xa40bf859b0b2a 0x174223800c80bf)) (q (w 0xfdc008807b00be 0x10c606802d1172 0x5fc0138001022a 0x73c01481cb0076) (w 0x166c02982bf003e 0x364c010402d8032 0x15fc2c2845d094e 0x400684030afa))) (q (q (w 0x7c01481cb00ae 0x642cd8053057e 0x1eec1314021805a 0xec41b580e71582) (w 0x54261807900ea 0x188409283b508ba 0x4042dd845b0b92 0x2044391827b0b6e)) (q (w 0x344669899104ce 0x642b280010b2a 0xec10381bf00ee 0x16423a81cf0396) (w 0x1740f2802d037a 0x20640bf80110042 0x14c15f801f00c2 0x3c401380290b36)))) (q (q (q (w 0x16544df822b028a 0x174024817f03ca 0xa400880270042 0xa40bf807b0b36) (w 0x5a443d4015804e 0x132c0cc80c50302 0xc0c04b80f7098a 0xdc29683590176)) (q (w 0x1dc2cb844f08a6 0xa8402a88eb040e 0x3042488457071a 0x206424e82bb09b6) (w 0x18c1ec858300ba 0xb40de80610b02 0x5fc013854500f6 0x22e4201826307e6))) (q (q (w 0xec00c85950002 0xafc00f81cf0396 0xa400a859b00a6 0x22e200ac01f0536) (w 0xec00c86e90cde 0x7c0e780290396 0x542cd8053057e 0x29443380628043)) (q (w 0x114c02e8cd3046a 0x100c4758263001a 0x64000859507e6 0xafc024805502fe) (w 0x9c014859b00a6 0xb60108011002a 0x72c02b857f0031 0x166c02982bf003e))))) (q (q (q (q (w 0xed201bc02d0052 0x9ec2dd8621051e 0x334c078811b1322 0x16540f280d100be) (w 0x81c03b80190aca 0x4405680490076 0x72c00a81cf0042 0x166c02982bf003e)) (q (w 0xa40bf802700f6 0x2f9c20d8a18804f 0x9c02e800d12de 0x72c02b80190002) (w 0xabc048802d0042 0x7c0e784b305f2 0x542cd8053057e 0x4200ac0370052))) (q (q (w 0x19f445c805d01e6 0x7e0bf80a90032 0x29c00f826d0515 0x6414d81331032) (w 0x7e00a818900ae 0x540ad81e50109 0x68400d81308043 0x2dc450c84b305b2)) (q (w 0xfdc2bf858500c6 0x304000800d00c2 0x22e4008802100ba 0x29c607829f1a72) (w 0x15400f817f0266 0x14c15f80150032 0x4c40d0401b8b36 0x1614072836300c6)))) (q (q (q (w 0x3041fb801b08aa 0x22e4008802100ba 0x4cc607829f1a72 0x5402a80a700c2) (w 0x14c15f8019003e 0x52a00dc17f0b36 0x131c063830f09ea 0xf2c22b80970996)) (q (w 0x1f6c29783a10922 0xd5467683af0a86 0x35140d080e506ea 0x16040dd806300b2) (w 0xa7403080770b2e 0x2140f180f502de 0x165411f8295022a 0x1e0c39180210022))) (q (q (w 0x1ec40c8c4f04fe 0x30405380d102fe 0x6402a813302b6 0x6c02b816d00ba) (w 0x166c02982bf002a 0x112200fc45506c6 0x10ac01080110b02 0x5fc627827f003e)) (q (w 0x5b402e80d102b6 0x29c00d80570266 0x14c15f8019002a 0x48c48240278b36) (w 0xf24050402d8236 0x1dd417d806f012a 0x104c1878381005a 0x160403180e30c4e))))))))) (q (q (q (q (q (q (q (q (w 0x11440138ced0fb6 0x9fc391801f0856 0x440ed8115189e 0x3440108085052a) (w 0x5b40b7805d0182 0x15c12c829d02fa 0x29c03d801b047e 0x16540bf80770266)) (q (w 0x166c02982bf0002 0x4c00a815b0032 0x248402e40138032 0xa7c13b800d0092) (w 0x56c2cd8053057e 0x6e00c8001002a 0x18c2ea87230499 0x1604181827f01ea))) (q (q (w 0x1841a28921010a 0x17422784530092 0x5f40b6818b031a 0x206400d823f00ae) (w 0x29c475807b064e 0xafc0bf807700aa 0x56c00c859b00a6 0x2400983f3002a)) (q (w 0xf2004c50f0032 0x114c006817909b6 0x72c02a88eb089e 0x14c15f800103a6) (w 0x4c00a80190b36 0x6e00d80a6803f 0x64201801f0011 0x141c05340098026)))) (q (q (q (w 0x8fc02b816d00ba 0x5fc20182630036 0x14c15f80010052 0x4c00a80190b36) (w 0x29a00ac0090022 0x2400880490042 0xafc00a81d302fe 0x74c02e859b00a6)) (q (w 0x166c02982bf002a 0x640098403001a 0x166c0008053057e 0x1e04394877a8013) (w 0x4540da81d3001b 0x437e85630452 0x2adc04d40138012 0xaa46b78806802b))) (q (q (w 0x6e39487808033 0x4c11f877b0032 0x2400086fd0ac6 0x188c02388208027) (w 0x4a00cca9705b2 0x400c826304e6 0x19c09b8afa8027 0x437e82f10026)) (q (w 0x7e273877a8027 0x241a38187084a 0x9e23a87010043 0xe2c16583030139) (w 0x1dec26f8781034e 0x1bf43da80af084a 0x1dcc54b87f70e8a 0x36c3518753004e))))) (q (q (q (q (w 0x61c0658089011e 0x4a013c009068e 0xc043a286fd015e 0x1dc431180190d46) (w 0x20b400f87728027 0x241a38187084a 0x9c0fc82748033 0x6403280670c46)) (q (w 0x73465d40199ade 0x109426f87810456 0x1ae40048347030e 0x1dec00c86fd03ea) (w 0x546b7827503b6 0x6437e8347030e 0x566b7827503b6 0x7e03387ed19e1))) (q (q (w 0x25fc3b880210ee5 0x27dc00c81af0026 0x6f2009c015004e 0x9c0098cf1046e) (w 0x2df40674013802a 0x5540e88347030e 0x3200ac009036a 0x540d781511686)) (q (w 0xd1c0c38107116a 0x2bc009400d8012 0x2a433440158e8a 0x9ac60e86fd0026) (w 0x4e0108773001a 0x2aa404989310029 0x4c53e82750dfa 0x1c00680210ee6)))) (q (q (q (w 0x1d12009c0270016 0x72c21f893112aa 0x24c0fa86fd0d72 0x1c0ed81f91552) (w 0x9d200ac23f0016 0x3400980151ade 0x188a009c6a3004e 0x24943c04015803e)) (q (w 0x20841af83790606 0x1dcc22c8b8d0576 0x140c5e4401980ca 0x1e0200fc48706be) (w 0x6fc1b186db06f2 0x1dec00980151946 0x6a010c5850f12 0x3034010835d1506))) (q (q (w 0x45400c8135003e 0x540328ca3037a 0x1e24008877b08ba 0x3400985850b06) (w 0x360048347030e 0x4e2c1882d1a3d 0x4c00ac5830d8d 0x3200cc00d00ca)) (q (w 0x1ab4311401b802a 0x338468f8067026a 0x6400d85830026 0x400a400d801a) (w 0x5600484248027 0x437e40138026 0x243d4401985e2 0x1b2400c80128037)))))) (q (q (q (q (q (w 0x338435686c68027 0x188c00681b10b06 0x7e009806500ce 0x19a2010c7d50ee5) (w 0x2b0401040278156 0x643bd80270e8a 0x4c00681b10d46 0x242c1845d003e)) (q (w 0xe2c5a583de8043 0x161456087450ea6 0x7c27387730022 0x6c42c1845d0ef6) (w 0x10940098021001a 0x4e0048019003e 0x1b7a00cc0090859 0x24221401f8012))) (q (q (w 0x9e00489368043 0x5a014cc310c39 0x7cc00840178012 0xde2a28010805b) (w 0x117201dc5310021 0x14ac008403d8a1e 0x11e00485708087 0x42024c0090ad5)) (q (w 0x143c1d540538732 0x15e1d3801080ab 0x164202cc0090b15 0x242c6405d8012) (w 0x186004858e80bf 0xbf2031c0090e91 0x143c51940678a1e 0x1be2878b5080d7)))) (q (q (q (w 0x67a038c00910bd 0x243d140738012 0x1de2878ce080eb 0x21ca03cc50f0495) (w 0x143c097407b8012 0x20e28786c680ff 0xba2036c06d0021 0x143c53640858012)) (q (w 0x2462878b3c811f 0x42049c6e90021 0xf3c008409587f6 0x2662878a92812f) (w 0x4204dc009045d 0x24094409d84a2 0x296004816a8143 0x42053c50f03a9))) (q (q (w 0x242ef40118056 0xae2878a9a8013 0xd60e98035100d 0x52054c55d0029) (w 0x158400a40ab9a7e 0x1d462740ad8c16 0x1d606b843304fe 0x2ee38184e90e1d)) (q (w 0x29a05fc2010109 0x2bbc39740a7826a 0x131a060c1830e5a 0x56c266853f18c2) (w 0x22244e98b428187 0x316002800103a6 0x16140bc817509b6 0x3040c1818d0186))))) (q (q (q (q (w 0x5a061c4cd02b6 0xcc43bd40178006 0x11c400086f7002e 0xcfc15680c30306) (w 0x260200bc18d10da 0x5c39f89cd07e6 0x6342c2886d0e9a 0x1db4266815b0182)) (q (w 0xacc02a40178186 0x63426e886d0852 0x1c3a02ac0450016 0x30c6ab80170032) (w 0xe4456c40178306 0x1ac1f281a50a02 0x1f4c27f807f0376 0x104005803d026a))) (q (q (w 0x9a020c18d02ea 0x2ba43bd869d0aa2 0x1a72013c72f007a 0x3264013811519ae) (w 0x136c0018173057e 0x5c0c6815b0346 0x3ec05340278e5e 0x2dec2df406b826a)) (q (w 0x136c01e84890a02 0x5c013818d02ee 0x14d40ff805880ff 0x1fc0d5824f0ef6) (w 0x9c0bb84db0efa 0x5c0c684cd0e9a 0x1fe11f8b3a804f 0x74c12781f10ef5)))) (q (q (q (w 0xe0437b81e50efa 0x11402a84290082 0x5d438784dd09b6 0x634013858502f2) (w 0x93a013c0170066 0x1222053cae90356 0x1b6400c40c184f2 0x1fc02f40c38e2e)) (q (w 0x20c00a407f8092 0x1bb40f281f0818f 0x32606384e90d92 0x32438a853500fd) (w 0x124c06187d90106 0xe0405380830182 0x136c02a84290082 0xcc26681a309ba))) (q (q (w 0x1140138017007a 0x1c1a019c18d02ea 0x52020c7030a7e 0x20c00182bf1932) (w 0x5cc00b803d0776 0xce0c6803309b6 0x1562d284eb057d 0x282019c0010065)) (q (w 0x1fe36c86c90a6a 0x12423d8535009d 0x14fc3a9404f8b0a 0x132402787350143) (w 0x133414f823f00fe 0xcfc2c2802702b6 0x9c403580a70106 0x5dc06085010926))))))) (q (q (q (q (q (q (w 0x21b426d8017007a 0x634019817904da 0x9e020870e802f 0x10cc0ff853f0ced) (w 0xd0a020c05d0067 0xec1c0879b1a52 0x22c01988890902 0x133401380c503a6)) (q (w 0x1f0c10a84db02b6 0x5e4109886d0566 0x6340ba814f034a 0x1cda013c017034e) (w 0x1334013877d0a7e 0x351c00c402782b6 0x9c24c87070002 0x9e00b81a7042a))) (q (q (w 0x694573802d1705 0x5e423884650022 0x63426d81a702ea 0x12646a380148023) (w 0x4410a802d8006 0x52019c017004e 0x20fc3f8403b8006 0x1ae01d804f8832)) (q (w 0x1ac2ce8cd9008d 0x13740ad84cd0926 0x440c6886d067e 0x9e0198017004e) (w 0x5d401381d31685 0x5c0c684db034e 0xce2ce804e804f 0x9dc01d80410db1)))) (q (q (q (w 0x5d40ad84cd100e 0x8fc0d3818d09b6 0x13340198017004e 0x9c11f801102b6) (w 0x8fc008802d002e 0x4600b8215004e 0x4439a80a10ef5 0x5c10a815b099a)) (q (w 0x254230809c8023 0x1bb40fb8672804f 0x9c06f86ff0dee 0x69c0ba80b7034a) (w 0x136c008886d067e 0xb600b8215031a 0x1bac2b1896f0165 0x69401384dd005a))) (q (q (w 0xcfc0d38175016e 0x63426d801110da 0x30ea016c017042a 0x69401b80a70942) (w 0x21b419f8175016e 0x69c0c684db0022 0xc016809b002e 0x1bc406f8014805b)) (q (w 0x9c01684990e0e 0xc00880b7034a 0x5d443684db067e 0x63400b81a7042a) (w 0xb9426e896e8023 0x1f241b982ad12b6 0x21b423882b30676 0xa7a00bc011031a))))) (q (q (q (q (w 0x11c400b805b02ae 0x2d0c0bc826d0b0a 0x5dc19d835d035a 0x4443683731416) (w 0x336405c4017831a 0x27a42198058804f 0x69c01386790e8e 0x28c3fb8d1c804f)) (q (w 0x9c3de869701d6 0x81405380770026 0x9c401e801708ea 0x5dc15d8585034e) (w 0x282c3e4835d02f2 0x21b415983730676 0x634266847109ba 0x460c684db0022))) (q (q (w 0x52009ccf30e99 0x80400a40178f62 0x9e20180830006 0x9c1318003017d) (w 0xb602680b4804f 0xce3db840319f9 0x10fa01bc0df1ab5 0x34fa020c10702da)) (q (w 0x12201cc5590072 0x10cc0f040478926 0x582024c6d903fe 0x1bca027ca0f0696) (w 0x247c39d405b85e2 0x44463d85670abe 0x52035c10f0216 0x1d7c26f800100b6)))) (q (q (q (w 0x268439d40778b32 0x11bc236806b0ac6 0x1d6c03b80010de6 0x1cec48f876680d7) (w 0x437985630aae 0x402d801a80ef 0x1d6c03b806b0e56 0xd8202dc0e50037)) (q (w 0x2f400e80250846 0x1862035c001011a 0x405e801d004a 0x23403583a90566) (w 0x1ae0a98086804b 0x8203bc79f0159 0x1dc0d940218ac2 0xd1c0c3801d07a2))) (q (q (w 0x941f18001011a 0x1f8c16b835e80ef 0x6c01283e700ee 0x3940c8835a80ef) (w 0xd6a03fc01b072e 0x214c05540878b96 0xdc4029832311aa 0x1fc04380e506f2)) (q (w 0x14e00d8347030e 0x1aac3cf80210c15 0x1dc029801d07a2 0xf9c1f18001011a) (w 0x1405a401d804a 0x760468001003a 0x6c15c402187d2 0x14e00d88e4804b)))))) (q (q (q (q (q (w 0x3a03bc01b12d9 0x6c51b400f8036 0x21e00d878e80ff 0x3122045c01b07a9) (w 0x6c479408d8036 0x27600d839c812b 0x8ca050c01b1559 0x6c10840ad8036)) (q (w 0x6e00d81fc816f 0x8a05cc0df0031 0x8e219807501c2 0x764d8801d1b29) (w 0x100c00e40bd80fe 0x7404387e0817f 0x30604a88c2810f 0x11d400e83ff02e1))) (q (q (w 0x5e6c780168187 0x2aa00fc003003d 0x334c3c140ab8006 0x2160018084818b) (w 0x1c42064c7b10075 0x85434f8683018a 0x31400086f8818b 0x113401d40c58b0a)) (q (w 0x1d3c3198782819b 0x1a7c0628d0b0d06 0x100c20e844c819f 0x1dda003c00b000e) (w 0x1c00b400b8972 0x2c02c806f0f02 0x1d3c3c18433047a 0x342c2ae80150d06)))) (q (q (q (w 0x33c3a0869f018a 0xc11540078006 0x5600182be8017 0x26a00bc00310ad) (w 0xc0f440598006 0x26001800880df 0x31a04dc0030151 0x88c03540038006)) (q (w 0xde111803680d7 0x24c2054c5630015 0xea04cc01d0132 0x21405940c598a6) (w 0x14022897e818f 0x4032831d11aa 0x16c1cb8428819f 0x1941ae8791012a))) (q (q (w 0xea02dc0cf063a 0x2bc14640cf9052 0x156c058894f01ab 0xc7401d893b1052) (w 0x98c10a855b01ba 0x6f408a800100b6 0x253a022c04500ca 0x10a206bc829015e)) (q (w 0xaec3c880950746 0x11410a855b1042 0x16c1318065063a 0x2ac10a40458002) (w 0x2ae62980aa80b7 0x1a7406dccd30d01 0x1543be86f70e1e 0x52070c03b01bf))))) (q (q (q (q (w 0x39602280e3818a 0xf456180390189 0x540008005072e 0x2aa002c215008a) (w 0x8540028429010e 0x11400a8001063a 0x85406f8084800b 0x1413180450b0a)) (q (w 0x34fc10a40058002 0x21e00080e50073 0x156c06e804501c1 0x21c46a8263042a) (w 0x4002803f063a 0xfe64c803a800b 0x11613e818500b9 0x1760b1807f131d))) (q (q (w 0x852043c1e51159 0x1bc34140ab8136 0xb54012406f8d12 0x376035803a804b) (w 0xea003c0070c2d 0xb3c01040df8f6e 0xa8c0dc4021919a 0x52070c1d3014e)) (q (w 0x5b400a40e5839a 0x3a6367801481cf 0x1a0a020c1cd0081 0x137c3be40eb83d6) (w 0x7c05940ed8f06 0x3be0dc8014803f 0x2b02078cc990029 0x113400140f381f2)))) (q (q (q (w 0x3de096871681eb 0x336a07ccd5b0075 0x126c49d4047808e 0x142207dc37906ee) (w 0x2441f640fd8022 0x1760b1805d00fe 0x1922048c0010005 0x357c6a38309134a)) (q (w 0xdc20c85570fe2 0x423980010076 0xdc0488214806f 0x19cc03186fe806f) (w 0x404d86f10dd6 0xfa402b80b480c7 0x7dc025405787de 0x269c317863f0c86))) (q (q (w 0x2f14248404b869e 0xaec02b83e90086 0x25bc1b180010096 0x158c059840300da) (w 0x10e01d803700c6 0x12e39780750ced 0x118c02187270e6e 0x10e10a800108e6)) (q (w 0x130437b40578136 0x10ac4b78363069a 0x1444627806100be 0x19cc0688bed04fe) (w 0xec2ad80b30dfe 0x15c37686eb00d2 0xde00080370086 0xfb41f783970049)))))))) (q (q (q (q (q (w 0x10e07f80f2804b 0x26c013801d018d 0x353a02bc0370002 0x15c10a405f80ea) (w 0x1bdc03a86fe80af 0x1bac02b86f10ce6 0x17c68c40618002 0x401d8d470832)) (q (w 0x15e00080f900ae 0x15c05f801f00c1 0x2e24060401f806e 0xde0008201129e) (w 0x1a02bc4950ef5 0xfcc461805709be 0xb7416883dd012a 0x35408a802b0576))) (q (q (w 0x2bc002859d12aa 0x7c059803703ca 0x5c32b4007842a 0x74c1bc8b45022a) (w 0x7c38780b100aa 0x1c5405980010dd6 0xd4c0214007800e 0x3dc38a4005800a)) (q (w 0x14051800b03ca 0x124c0a880ad05be 0xf456089a1022a 0x7410083f30b3a) (w 0x85400f8001000e 0x2554123864c800b 0x540e9812b01a2 0x1b4464c81e5015e)))) (q (q (q (w 0x4364844d0176 0x1e0598005003e 0xf644df851500e1 0x7a005c247015e) (w 0x21c018402b81e2 0x167400086ed0e6a 0x7c0028215000e 0x1b4406d86d8800f)) (q (w 0x854000800709d2 0x1405d801f000a 0x214c00f4005803e 0xcb41228614800f) (w 0x189c02281dd00e6 0x7fc5f6827f00f6 0x1a0406c86bb0efa 0x1dec38780b3015e))) (q (q (w 0x7fc65040318e9a 0x1d341bc80310fc2 0x54272859d0e1e 0x7c02a86f710a6) (w 0x190a018c001000a 0xd1c075802300ea 0x3b4011c0130336 0x2c400f80050062)) (q (w 0x36944804037803e 0x336c5a285090906 0xc401b81d306f2 0x2943214031800a) (w 0x13a4340827f189e 0x36436c80490096 0x13cc24c80bb1932 0x7c0028031089a))))) (q (q (q (q (w 0x7945f680ea800b 0x4058894f01da 0x3841dd4031803e 0xc401bc001007a) (w 0xae0158043800a 0xb7c03f802d0049 0x58c12786cf009e 0xd40e9809d007a)) (q (w 0x1401880010056 0x8a012c1a30086 0x1c07680b1042a 0x7c226801f004a) (w 0x368c04b8c46800f 0x8e250809300aa 0x7c01181d31369 0x8e0028007004a))) (q (q (w 0xd40e980970139 0x94003802301e2 0x16a002c01f000a 0x1406e40078002) (w 0x8e4038014803f 0x1400080390191 0xa0c0d8839e804b 0x40e98b4519b6)) (q (w 0x38c015c379000a 0x40028039004a 0x940c18006804b 0x10cc2d34007800a) (w 0x1dc33980510a66 0x147401985050042 0x1edc035853719fa 0x143d880010076)))) (q (q (w 0x27c3764021800e 0x1ec4000801f0de2 0x860038021000a 0x1a400c80330641) (w 0x1bac37b86f10dda 0x248413f80508033 0xec375867318d6 0xac00a8c53003e)) (q (w 0x860108001000a 0x840c1801f0031 0x1400080070232 0x1ac3e5803a800b) (w 0x4dc00a4007800a 0x7e0da80148033 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,136351656599662),(2,1523743),(3,15436562487),(4,7919722543),(5,299617157061888159639094419481),(6,9150517408498885935224),(7,98967590600851),(8,1941675),(9,131956025974874),(10,1425454),(11,544983387358937113),(12,127004801294382),(13,103916399616168),(14,127008090284239),(15,96768433111086),(17,132503769120814),(19,119309226369078),(20,445710404151649348867616104508),(23,1040455770481967273),(27,1121528813870243955),(29,966766),(30,1859699),(31,13825392687),(32,8892366574258851537069),(35,72845418376527986320900152),(38,13825630351),(41,14564384972),(44,15436726390),(46,616566985868115293249096302707),(51,136903225057395),(55,136355548913692),(60,74962256293718162583183475),(62,132505983844382),(64,9150431837357522419880),(65,136351656632435),(66,7718420567),(69,851283145722814632),(70,98967590625448),(71,1103481976277581939),(73,136904768397426),(74,14832853192),(75,1121528813869965426),(76,69823509831548701609443443),(77,7718420535),(78,1121498023853416620),(80,98967590600871),(83,9187564043226314039467),(84,391843407506751510),(85,14697742391),(86,69823804979453883109982376),(91,9187564043223227007144),(92,132498533605431),(94,1121523315238363340),(95,136904701567183),(97,9187518998432672448654),(98,15436005423),(100,16108011638),(102,16107815030),(103,16107094046),(107,1080963973576843287),(111,136354878373998),(114,132503030833198),(115,102815948431406),(116,1085462629361762350),(117,16107036700),(118,16107143279),(119,96768432914478),(122,1117024662809133171),(125,1117025214175764622),(126,132505111232683),(129,95117554827398),(130,99515601338502),(201,1121528813870252205),(211,1532018),(219,1121528813870080169),(227,1859771),(257,56826413423925238221193362),(261,8043600134497370824774),(263,391858252256043039),(305,14362787926),(329,391843957598109727),(337,75264524642109966758838415),(340,1085494515534741673),(411,8597223189173478154382),(463,8597218666330316988586),(477,9187564043226314096814),(569,981897980678684703),(652,1080932636153045022),(786,842269349062525062),(793,4612203982418153283610),(868,136353267253359),(870,98967590600828),(872,113261912383542),(908,136901815607472),(984,16108011631),(987,136354878374007),(997,15435948062),(1044,16107036702),(1048,13825335326),(1065,16107552879),(1087,136347294523422),(1113,103915594293390),(1121,132505916866767),(1140,132506990534832),(1152,132505044336838),(1191,131953610055734),(1192,562999986703556637),(1232,1044962122311327951),(1275,792729753094414482),(1287,75264524642109967228846280),(1339,972895730300936330),(1355,1040449725315375251),(1376,1040455773166624934),(1381,4612203982418153299997),(1394,127008760782983),(1441,132506721845420),(1442,8892267494516890919078),(1461,56826413423925238221193367),(1469,1040455770549117063),(1476,16175128777),(1493,1121523315976298665),(1512,8080516174183870578843),(1521,136905372336297),(1530,4612167953620597465117),(1542,128106460790951),(1571,98967590600810),(1634,132503299317935),(1655,1121528813870096557),(1663,13825335320),(1686,1080962878159519856),(1693,100063545024542),(1695,126456051982451),(1713,981883686357368922),(1745,16175128745),(1766,7449468952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574522 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x52010c1bb0029 0x6f400a402583a6 0xb60b980148057 0x52018c1af0029) (w 0x6b400a403380ca 0xe60cd8852806b 0x52021c8b30029 0x22c00a404593ee)) (q (w 0x12e5e880148093 0xeea027ccc50029 0x2d1400a40518336 0x15e5d5801480ab) (w 0x5202dc39f0029 0xaa400a405f813a 0xbe017801480c3 0x52031c19b0159))) (q (q (w 0x2dec00a401b8036 0x36006801480cb 0x52034c6250029 0x29c00a40418082) (w 0x1a5c28c86a4802b 0x2e400286910156 0x2da035c0050d22 0x1b625080970126)) (q (w 0x1c603580051051 0x5c19d80530d29 0x1f432789011186 0x1542518115181a) (w 0xde401285090a16 0x1f2c34e883109d6 0x1c403580050002 0x20c2029c0050d46)))) (q (q (q (w 0x1c6d1806d006e 0x1ac002807100a6 0x1600080050d1e 0x82a003c38b041d) (w 0xe401d403787e6 0x2f415680c28073 0x15669f80c880a7 0x12035c5850009)) (q (w 0xa1c002406d83ea 0x1ce137800480e3 0x1203ac2730009 0x69c002407784ea) (w 0x1f6136800480f7 0x1203fc0e70009 0xa24002402d805a 0x22e5b58004810f))) (q (q (w 0x12048c2030009 0x71c00240498092 0x12e02580048127 0x1204bc1b70009) (w 0x34002401b8036 0x1a60348004801b 0x37a002c0410009 0x16c5a140418f62)) (q (w 0x1240114005800a 0x1260128be300be 0xde407d803501f9 0x1663db80590082) (w 0x104002c0250009 0x124064404180b2 0x10669f804100fe 0x1ec020800500a9))))) (q (q (q (q (w 0x254403740058002 0x20a4009838b01da 0x1e4131806b0006 0x3d403d803d000a) (w 0x282020c07b0007 0x253a02ac071010e 0x2a2003c013000e 0x16601d894f01ae)) (q (w 0x33fa02dc01111d1 0xec36886c9002e 0x120c2298a7704c6 0x16c0268021022a) (w 0x44284806500d2 0x10400280251686 0xf4016807f0106 0x18400d80768023))) (q (q (w 0x5e00880050082 0x9400d804f0101 0x44002804100c2 0x4a008c07b002e) (w 0x5e01d80ed0c66 0x12a00dc0750021 0x18cc3394021804a 0xb614986ff0de2)) (q (w 0x8fc016887f008d 0x98c03980830046 0x7c0228115152e 0x3401080050196) (w 0x94008801b0006 0x134022400d8006 0x3400d801101de 0x403d8003004a)))) (q (q (q (w 0x23403e87188007 0x14001807f00ae 0x1c01d400d807a 0xaec2ad80cf0ab6) (w 0x11cc69d40078922 0x98a008c0cd0aba 0x34c00b401b806e 0x4c07588290ab6)) (q (w 0x14c131806b010a 0x1400680350006 0x340358010801b 0x4e05a8098801b) (w 0x8602180330205 0x311c36680291ac5 0x24413b80211a5a 0x1ac0068093005e))) (q (q (w 0xcdc2be4021800a 0x96403b808f0af6 0x414019802b00e2 0x3400280030042) (w 0x8e08a80588043 0x2fc0014025803e 0x76c0124029800a 0x156c00f805500ee)) (q (w 0x156c011802a803f 0x8c01880068047 0x7c0c7807703b6 0xbc007802904c6) (w 0x1ac002800d007a 0x15424840078042 0x15f4014801b0576 0x24c03b8219043e)))))) (q (q (q (q (w 0x84003810900da 0x1ac00680050006 0x4a003c06b0022 0x5c075400f952e) (w 0x98c2ad803b0ab6 0x32c002806b001e 0x1e0358011000e 0x64015809315c9)) (q (w 0x1ec002800d000e 0x22c0448044800f 0x19c1518a0f00ba 0x64c67780e501d2) (w 0xf400a8097016e 0x122002c00500f6 0xc0038005021a 0x34fc06280038002))) (q (q (w 0x157401f8002800b 0x157401c8002800f 0x26840a88062801b 0x2c3bd400f9582) (w 0xfcc01d84eb1b9a 0x15745c480951186 0xf4007826300a2 0x340018005000e)) (q (w 0x1d3456586808017 0x157401d84eb0efa 0xf400782630016 0x1e00280070006) (w 0x1c34e84eb0135 0x2fd433940078006 0x1bb437f806b0de2 0x2e003868f0dee)))) (w 0x98c2ad80090ded 0x1c013800b003a 0x1ec0008003000a 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h80 h95 h96 h97 h112 h117 h125 h126 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u96 (R u80 Z813 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1283,(R u112 Z2254 112),Z3701⟩,⟨(R u1 Z421 1),Z1519,Z2624,(R (R Z3956 u78 78) u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2898,Z4051⟩,⟨(R u18 Z1083 18),Z2064,(R u127 (R u125 Z3162 125) 127),Z4163⟩⟩,⟨⟨(R u65 Z127 65),Z1337,(R u125 Z2312 125),Z3849⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u34 (R u1 Z1663 1) 34),Z2678,(R Z3978 u79 79)⟩,⟨Z936,(R (R Z1901 u97 97) u117 117),(R u125 Z2943 125),Z4099⟩,⟨(R Z1151 u151 151),Z2100,(R u63 Z3243 63),(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1397,(R u63 Z2394 63),(R Z3912 u72 72)⟩,⟨Z585,Z1754,Z2710,Z4010⟩,⟨Z970,(R u98 Z1948 98),Z2991,Z4120⟩,⟨Z1185,(R u98 Z2154 98),Z3491,Z1185⟩⟩,⟨⟨Z310,(R (R Z1469 u61 61) u157 157),(R (R Z2537 u97 97) u117 117),(R Z3934 u76 76)⟩,⟨(R (R Z666 u78 78) u79 79),(R Z1794 u97 97),(R u63 Z2811 63),(R Z4029 u117 117)⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),(R u63 Z3036 63),Z4147⟩,⟨Z1241,Z2198,Z3632,Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1290 18),(R u112 Z2266 112),Z3747⟩,⟨(R u65 Z443 65),(R u96 Z1528 96),(R (R Z2642 u119 119) u123 123),(R (R Z3960 u78 78) u126 126)⟩,⟨(R u82 Z907 82),Z1866,(R (R Z2909 u119 119) u128 128),Z4057⟩,⟨(R u82 Z1107 82),Z2070,Z3193,(R Z4167 u126 126)⟩⟩,⟨⟨Z146,(R Z1366 u155 155),(R Z2324 u111 111),Z3890⟩,⟨Z518,(R u34 Z1720 34),Z2682,Z3982⟩,⟨Z948,(R u34 Z1906 34),Z2948,Z4106⟩,⟨(R Z1155 u151 151),(R Z2112 u97 97),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1410,(R u63 Z2401 63),(R Z3916 u72 72)⟩,⟨(R (R Z590 u16 16) u140 140),Z1765,(R (R Z2724 u61 61) u181 181),Z4014⟩,⟨(R u18 Z974 18),Z1959,Z3007,Z4126⟩,⟨Z1201,(R u98 Z2161 98),Z3498,Z1201⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1478,(R u34 (R u18 Z2560 18) 34),(R Z3938 u76 76)⟩,⟨(R (R Z692 u16 16) u142 142),(R u34 Z1800 34),(R u63 Z2820 63),(R Z4033 u126 126)⟩,⟨Z1043,Z2021,(R Z3092 u188 188),(R Z4151 u126 126)⟩,⟨Z1254,(R (R Z2217 u111 111) u123 123),Z3639,Z1254⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1308 18),(R (R Z2297 u61 61) u173 173),Z3794⟩,⟨(R u65 Z450 65),(R u63 Z1569 63),(R (R Z2646 u119 119) u123 123),(R Z3965 u79 79)⟩,⟨(R u82 Z914 82),Z1874,Z2916,Z4061⟩,⟨(R u82 Z1114 82),Z2086,(R (R Z3201 u61 61) u190 190),(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1375,Z2338,(R (R Z3897 u72 72) u79 79)⟩,⟨Z554,(R u98 Z1737 98),Z2693,Z3993⟩,⟨Z952,(R u34 Z1918 34),(R Z2962 u123 123),Z4110⟩,⟨Z1167,(R u34 Z2119 34),(R (R Z3290 u32 32) u48 48),Z1167⟩⟩,⟨⟨Z261,Z1424,(R u112 (R u80 Z2476 80) 112),(R Z3921 u76 76)⟩,⟨Z621,Z1778,Z2761,Z4018⟩,⟨(R u82 Z1000 82),(R Z1984 u167 167),(R u63 Z3019 63),Z4130⟩,⟨Z1215,Z2175,Z3521,Z1215⟩⟩,⟨⟨Z366,(R u125 Z1491 125),(R u98 (R u82 Z2586 82) 98),(R Z3943 u78 78)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1812 34),(R u63 Z2826 63),Z4040⟩,⟨Z1057,(R u112 Z2039 112),(R Z3096 u188 188),Z4155⟩,⟨Z1264,(R (R Z2222 u111 111) u123 123),Z3665,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1325 82),Z2307,Z3816⟩,⟨Z460,(R u96 (R u80 Z1644 80) 96),Z2654,(R Z3974 u79 79)⟩,⟨Z924,Z1882,(R (R Z2933 u61 61) u185 185),Z4079⟩,⟨Z1126,Z2093,(R u63 Z3235 63),Z1126⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),(R Z2350 u48 48),(R Z3902 u72 72)⟩,⟨(R (R Z561 u76 76) u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2703,Z4006⟩,⟨Z963,(R u98 Z1936 98),Z2972,Z4114⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2140 u170 170),Z3327,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u96 Z1433 96),Z2499,(R Z3928 u76 76)⟩,⟨Z634,Z1789,(R (R Z2800 u117 117) u126 126),Z4024⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),(R u63 Z3029 63),(R Z4143 u117 117)⟩,⟨(R Z1231 u72 72),(R Z2193 u171 171),Z3561,(R Z1231 u72 72)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z1506,(R Z2616 u179 179),(R Z3950 u78 78)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R Z2881 u184 184),Z4046⟩,⟨(R Z1074 u117 117),(R u112 Z2045 112),(R (R Z3118 u123 123) u128 128),(R Z4159 u117 117)⟩,⟨Z1273,Z2233,Z3690,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1285,(R u112 Z2255 112),Z3703⟩,⟨(R u1 Z426 1),Z1520,Z2630,(R Z3957 u78 78)⟩,⟨(R u82 Z902 82),Z1852,Z2904,Z4053⟩,⟨(R u18 Z1087 18),Z2065,(R u127 (R u125 Z3163 125) 127),(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R u125 Z2319 125),Z3854⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2679,(R Z3979 u79 79)⟩,⟨Z937,(R (R Z1903 u97 97) u117 117),(R u125 Z2944 125),(R Z4101 u126 126)⟩,⟨(R Z1152 u151 151),Z2102,(R u63 Z3244 63),(R Z1152 u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1402,(R u63 Z2396 63),(R (R Z3913 u72 72) u117 117)⟩,⟨(R (R Z586 u16 16) u140 140),Z1755,Z2719,Z4011⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z2994,Z4121⟩,⟨Z1188,(R u98 Z2157 98),Z3493,Z1188⟩⟩,⟨⟨Z320,(R (R Z1470 u61 61) u157 157),(R (R Z2539 u97 97) u117 117),(R (R Z3935 u76 76) u117 117)⟩,⟨(R (R Z667 u78 78) u79 79),(R Z1795 u97 97),(R u63 Z2814 63),Z4030⟩,⟨Z1037,Z2011,(R u63 Z3037 63),Z4148⟩,⟨Z1247,Z2200,Z3633,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1293 18),(R Z2273 u76 76),Z3756⟩,⟨(R u65 Z446 65),(R (R Z1551 u78 78) u126 126),(R Z2643 u119 119),(R Z3962 u79 79)⟩,⟨(R u82 Z909 82),Z1867,(R (R Z2910 u119 119) u128 128),Z4058⟩,⟨(R u82 Z1108 82),Z2076,(R (R Z3198 u61 61) u190 190),(R u82 Z1108 82)⟩⟩,⟨⟨Z158,(R Z1367 u155 155),Z2329,Z3891⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),Z2690,Z3984⟩,⟨Z949,(R u34 Z1910 34),(R u125 Z2955 125),Z4107⟩,⟨Z1156,(R Z2114 u97 97),(R u63 Z3265 63),Z1156⟩⟩,⟨⟨Z244,Z1414,(R u63 Z2402 63),(R (R Z3917 u72 72) u126 126)⟩,⟨Z618,Z1766,(R (R Z2726 u61 61) u181 181),(R Z4015 u126 126)⟩,⟨(R u18 Z981 18),(R Z1979 u167 167),(R Z3012 u126 126),Z4127⟩,⟨(R u96 Z1210 96),Z2166,Z3500,(R u96 Z1210 96)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u125 Z1480 125),(R u34 (R u18 Z2561 18) 34),(R (R Z3939 u76 76) u126 126)⟩,⟨(R (R Z693 u16 16) u142 142),(R u34 Z1802 34),(R u63 Z2821 63),Z4034⟩,⟨Z1046,Z2027,(R Z3093 u188 188),(R Z4152 u126 126)⟩,⟨Z1259,(R Z2218 u111 111),Z3641,Z1259⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R (R Z2299 u61 61) u173 173),Z3800⟩,⟨(R u65 Z452 65),(R u63 Z1571 63),Z2647,(R Z3969 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1875,Z2920,Z4062⟩,⟨(R u82 Z1115 82),Z2088,(R (R Z3202 u61 61) u190 190),(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1381,Z2339,(R Z3899 u72 72)⟩,⟨Z558,(R u98 Z1739 98),Z2696,Z3994⟩,⟨Z960,(R u34 Z1922 34),Z2965,Z4111⟩,⟨(R Z1176 u95 95),(R u34 Z2122 34),Z3317,(R Z1176 u95 95)⟩⟩,⟨⟨Z262,(R u96 Z1425 96),(R u112 (R u80 Z2479 80) 112),(R Z3922 u76 76)⟩,⟨Z622,Z1779,Z2776,Z4020⟩,⟨(R u82 Z1007 82),Z1985,(R u63 Z3023 63),Z4131⟩,⟨(R u96 Z1217 96),Z2183,Z3525,(R u96 Z1217 96)⟩⟩,⟨⟨Z372,(R u125 Z1493 125),(R u98 (R u82 Z2587 82) 98),(R Z3944 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1814 34),Z2859,Z4043⟩,⟨Z1063,Z2040,Z3111,Z4156⟩,⟨Z1265,Z2223,Z3668,Z1265⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R u82 Z1328 82),(R u125 Z2308 125),Z3817⟩,⟨Z471,(R u96 (R u80 Z1646 80) 96),Z2655,(R Z3975 u79 79)⟩,⟨Z926,Z1887,(R (R Z2934 u61 61) u185 185),Z4081⟩,⟨Z1129,Z2094,(R u63 Z3236 63),Z1129⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1392 u95 95) u123 123),(R u112 Z2356 112),(R Z3906 u72 72)⟩,⟨(R (R Z563 u76 76) u79 79),Z1746,Z2704,(R Z4007 u117 117)⟩,⟨Z964,(R u98 Z1937 98),Z2977,Z4117⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3328,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z307,(R u96 Z1438 96),Z2511,(R Z3929 u76 76)⟩,⟨Z663,Z1790,(R (R Z2801 u117 117) u126 126),Z4026⟩,⟨Z1023,(R Z2006 u111 111),(R u63 Z3030 63),(R Z4144 u117 117)⟩,⟨Z1235,(R Z2194 u171 171),Z3582,Z1235⟩⟩,⟨⟨Z406,Z1508,(R Z2619 u179 179),(R Z3951 u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R Z2883 u184 184),Z4047⟩,⟨(R Z1075 u117 117),(R u112 Z2051 112),(R (R Z3119 u123 123) u128 128),(R Z4160 u117 117)⟩,⟨Z1274,(R Z2244 u48 48),Z3691,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1286,Z2257,Z3706⟩,⟨(R Z429 u137 137),(R Z1522 u32 32),Z2636,(R Z3958 u78 78)⟩,⟨(R u82 Z903 82),Z1854,(R (R Z2906 u119 119) u128 128),Z4054⟩,⟨(R u18 Z1094 18),Z2067,(R u127 (R u125 Z3166 125) 127),Z4165⟩⟩,⟨⟨(R u65 Z129 65),Z1343,(R u125 Z2321 125),Z3866⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),Z2680,(R (R Z3980 u79 79) u126 126)⟩,⟨Z940,(R (R Z1904 u97 97) u117 117),(R u125 Z2945 125),Z4103⟩,⟨(R Z1153 u151 151),Z2103,(R u63 Z3245 63),(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1403,(R u63 Z2398 63),(R Z3914 u72 72)⟩,⟨(R (R Z587 u16 16) u140 140),Z1763,(R (R Z2721 u61 61) u181 181),Z4012⟩,⟨(R u18 Z972 18),Z1955,Z2995,Z4122⟩,⟨Z1192,(R u98 Z2158 98),Z3495,Z1192⟩⟩,⟨⟨Z342,(R (R Z1471 u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),(R Z3936 u76 76)⟩,⟨(R (R Z668 u78 78) u79 79),(R Z1796 u97 97),(R u63 Z2815 63),Z4031⟩,⟨Z1038,Z2015,Z3071,Z4149⟩,⟨Z1248,Z2205,Z3635,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1296 18),Z2276,Z3765⟩,⟨(R u65 Z447 65),(R u63 Z1566 63),(R Z2644 u123 123),(R Z3963 u79 79)⟩,⟨(R u82 Z910 82),Z1868,(R Z2911 u128 128),Z4059⟩,⟨(R u82 Z1109 82),Z2077,(R (R Z3199 u61 61) u190 190),(R u82 Z1109 82)⟩⟩,⟨⟨Z159,Z1369,Z2335,(R (R Z3895 u72 72) u76 76)⟩,⟨Z522,(R u98 Z1735 98),Z2691,Z3985⟩,⟨Z950,(R u34 Z1911 34),(R u125 Z2956 125),Z4108⟩,⟨Z1158,(R Z2115 u97 97),(R u63 Z3266 63),Z1158⟩⟩,⟨⟨Z247,(R Z1416 u32 32),(R u112 Z2472 112),(R (R Z3918 u76 76) u78 78)⟩,⟨Z619,Z1769,Z2753,(R Z4016 u126 126)⟩,⟨(R u82 Z997 82),(R Z1982 u167 167),(R Z3016 u126 126),(R Z4128 u117 117)⟩,⟨Z1212,Z2170,Z3503,Z1212⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R u125 Z1482 125),(R u98 (R u82 Z2577 82) 98),(R (R Z3940 u78 78) u79 79)⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 Z1810 34),(R u63 Z2823 63),Z4038⟩,⟨Z1051,Z2030,(R Z3094 u188 188),(R Z4153 u117 117)⟩,⟨Z1260,(R (R Z2219 u111 111) u123 123),Z3649,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1319 82),(R (R Z2300 u61 61) u173 173),Z3813⟩,⟨Z455,(R u63 Z1572 63),Z2652,(R Z3970 u79 79)⟩,⟨Z917,Z1877,Z2922,Z4063⟩,⟨(R u82 Z1119 82),Z2089,(R u63 Z3233 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1388 u95 95),Z2348,(R Z3900 u72 72)⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 Z1740 98),Z2697,Z3996⟩,⟨Z961,(R u34 Z1924 34),Z2966,Z4112⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3318,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u96 Z1427 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3923 u76 76)⟩,⟨Z625,Z1780,Z2779,Z4022⟩,⟨(R u82 Z1009 82),Z1991,(R u63 Z3024 63),(R Z4132 u126 126)⟩,⟨(R u96 Z1223 96),(R Z2191 u171 171),Z3553,(R u96 Z1223 96)⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R Z1494 u95 95),Z2594,(R Z3945 u78 78)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2874,Z4044⟩,⟨(R Z1071 u117 117),(R u112 Z2042 112),Z3113,(R Z4157 u126 126)⟩,⟨Z1267,Z2227,Z3670,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1329 82),Z2309,Z3823⟩,⟨Z472,(R u96 (R u80 Z1649 80) 96),Z2656,(R (R Z3976 u79 79) u117 117)⟩,⟨Z934,Z1893,(R (R Z2935 u61 61) u185 185),Z4095⟩,⟨Z1130,Z2096,(R u63 Z3241 63),Z1130⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),(R u112 Z2357 112),(R Z3907 u72 72)⟩,⟨(R Z564 u79 79),Z1751,Z2706,(R Z4008 u117 117)⟩,⟨Z966,(R u98 Z1942 98),Z2978,Z4118⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3488,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R Z1444 u76 76),Z2512,(R Z3930 u76 76)⟩,⟨Z664,Z1791,(R (R Z2804 u117 117) u126 126),Z4027⟩,⟨Z1025,(R (R Z2008 u111 111) u119 119),(R u63 Z3031 63),Z4145⟩,⟨Z1236,(R Z2195 u171 171),Z3602,Z1236⟩⟩,⟨⟨(R u1 Z414 1),Z1509,(R Z2620 u179 179),(R Z3954 u78 78)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R Z2884 u184 184),Z4048⟩,⟨Z1076,(R u112 Z2054 112),(R (R Z3120 u123 123) u128 128),(R (R Z4161 u117 117) u126 126)⟩,⟨Z1277,(R u112 Z2250 112),Z3694,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1288,(R u112 Z2261 112),Z3729⟩,⟨(R u65 Z434 65),(R u96 Z1527 96),(R (R Z2641 u119 119) u123 123),(R Z3959 u78 78)⟩,⟨(R u82 Z906 82),Z1855,(R (R Z2907 u119 119) u128 128),Z4055⟩,⟨(R u82 Z1103 82),Z2068,(R (R u125 (R Z3175 u117 117) 125) u126 126),(R Z4166 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1364 u155 155),(R u125 Z2322 125),Z3868⟩,⟨Z517,(R u34 (R u1 Z1669 1) 34),Z2681,Z3981⟩,⟨Z941,Z1905,Z2946,Z4104⟩,⟨(R Z1154 u151 151),Z2106,(R u63 Z3246 63),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1404,(R u63 Z2399 63),(R Z3915 u72 72)⟩,⟨(R (R Z588 u16 16) u140 140),Z1764,(R (R Z2722 u61 61) u181 181),Z4013⟩,⟨(R u18 Z973 18),Z1958,Z3001,(R Z4123 u126 126)⟩,⟨Z1198,(R u98 Z2160 98),Z3496,Z1198⟩⟩,⟨⟨Z345,(R (R Z1473 u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),(R Z3937 u76 76)⟩,⟨Z688,Z1799,(R u63 Z2817 63),Z4032⟩,⟨Z1039,Z2018,Z3073,Z4150⟩,⟨Z1251,Z2211,Z3637,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1297 18),Z2281,Z3769⟩,⟨(R u65 Z449 65),(R u63 Z1568 63),(R (R Z2645 u119 119) u123 123),(R Z3964 u79 79)⟩,⟨(R u82 Z912 82),Z1872,Z2912,(R Z4060 u117 117)⟩,⟨(R u82 Z1113 82),Z2083,(R (R Z3200 u61 61) u190 190),(R u82 Z1113 82)⟩⟩,⟨⟨Z194,Z1370,Z2336,(R (R Z3896 u72 72) u78 78)⟩,⟨Z531,(R u98 Z1736 98),Z2692,Z3986⟩,⟨Z951,(R u34 Z1916 34),(R u125 Z2957 125),(R Z4109 u117 117)⟩,⟨Z1161,Z2117,(R u63 Z3269 63),Z1161⟩⟩,⟨⟨Z249,(R u96 Z1421 96),(R u112 (R u80 Z2474 80) 112),(R (R Z3919 u76 76) u79 79)⟩,⟨Z620,Z1777,Z2755,Z4017⟩,⟨(R u82 Z998 82),(R Z1983 u167 167),(R Z3017 u126 126),Z4129⟩,⟨(R u96 Z1213 96),Z2172,Z3505,(R u96 Z1213 96)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u125 Z1483 125),(R u98 (R u82 Z2583 82) 98),(R Z3942 u78 78)⟩,⟨(R (R Z695 u16 16) u142 142),(R u34 Z1811 34),(R u63 Z2824 63),Z4039⟩,⟨Z1052,(R Z2032 u48 48),(R Z3095 u188 188),Z4154⟩,⟨Z1262,(R (R Z2221 u111 111) u123 123),Z3661,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),(R (R Z2302 u61 61) u173 173),Z3814⟩,⟨Z459,(R u63 Z1573 63),Z2653,(R Z3971 u79 79)⟩,⟨Z922,Z1880,Z2932,(R Z4064 u126 126)⟩,⟨(R u82 Z1120 82),Z2091,(R u63 Z3234 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z218 u133 133),(R (R Z1389 u95 95) u123 123),Z2349,(R Z3901 u72 72)⟩,⟨(R (R Z560 u76 76) u79 79),(R u98 Z1742 98),Z2699,Z3998⟩,⟨Z962,(R u98 Z1932 98),Z2971,(R Z4113 u126 126)⟩,⟨(R Z1178 u119 119),(R u34 Z2126 34),Z3321,(R Z1178 u119 119)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1429,Z2488,(R Z3924 u76 76)⟩,⟨Z628,Z1781,Z2795,Z4023⟩,⟨(R u82 Z1011 82),Z1997,(R u63 Z3025 63),Z4142⟩,⟨(R u96 Z1226 96),(R Z2192 u171 171),Z3559,(R u96 Z1226 96)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1500,(R Z2615 u179 179),(R Z3949 u78 78)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R Z2880 u184 184),(R Z4045 u117 117)⟩,⟨(R Z1072 u117 117),Z2043,Z3117,(R Z4158 u117 117)⟩,⟨Z1271,Z2232,Z3689,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1332 82),(R u125 Z2310 125),Z3848⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2673,(R Z3977 u79 79)⟩,⟨Z935,(R (R Z1899 u97 97) u117 117),(R (R Z2938 u61 61) u185 185),Z4097⟩,⟨Z1142,Z2097,(R u63 Z3242 63),Z1142⟩⟩,⟨⟨(R u65 Z231 65),Z1394,(R (R Z2380 u78 78) u126 126),(R Z3908 u72 72)⟩,⟨Z579,Z1752,Z2707,Z4009⟩,⟨Z967,(R u98 Z1943 98),Z2989,(R Z4119 u117 117)⟩,⟨Z1182,(R u98 Z2151 98),Z3489,Z1182⟩⟩,⟨⟨Z309,Z1447,Z2513,(R Z3933 u76 76)⟩,⟨(R (R Z665 u78 78) u79 79),Z1792,(R u63 Z2808 63),Z4028⟩,⟨Z1027,(R (R Z2009 u111 111) u119 119),(R u63 Z3035 63),Z4146⟩,⟨Z1239,(R Z2196 u171 171),Z3613,Z1239⟩⟩,⟨⟨(R u1 Z415 1),Z1510,Z2623,(R Z3955 u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2897,(R Z4049 u126 126)⟩,⟨(R u18 Z1082 18),(R Z2060 u72 72),(R (R Z3122 u123 123) u128 128),Z4162⟩,⟨Z1282,Z2252,Z3697,Z1282⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
