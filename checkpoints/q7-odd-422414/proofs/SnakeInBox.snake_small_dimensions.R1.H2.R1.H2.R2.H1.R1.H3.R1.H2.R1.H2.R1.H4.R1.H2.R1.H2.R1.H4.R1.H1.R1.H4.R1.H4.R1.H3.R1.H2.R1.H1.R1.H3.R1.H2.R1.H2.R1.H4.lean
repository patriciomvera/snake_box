import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 286727) (lf 7583703087) (lf 50033282596890) (lf 13825064995)) (node (lf 46730922074131) (lf 1531963) (lf 127008761233574) (lf 119861129461846)) (node (lf 720663361889681550) (lf 14027399367) (lf 134155989614776) (lf 720663361889681550)) (node (lf 12416524455) (lf 114912858284177) (lf 86871082516496) (lf 12416524455))) (node (node (lf 1400973) (lf 133603213615283) (lf 53332555767837) (lf 126455514972206)) (node (lf 1253401) (lf 4094124077) (lf 129758144512170) (lf 14630748250)) (node (lf 53328528777241) (lf 129206509478091) (lf 3260709) (lf 53328528777241)) (node (lf 10994736881380184383522) (lf 133055538430163) (lf 86871619387416) (lf 10994736881380184383522))) (node (node (lf 25840603766799) (lf 12685090997) (lf 53332220182560) (lf 133053121708086)) (node (lf 1269787) (lf 3758489632) (lf 62129655382064) (lf 1876092)) (node (lf 352291) (lf 7315496973) (lf 3293509) (lf 352291)) (node (lf 7315267629) (lf 16443416725) (lf 100066027552796) (lf 7315267629))) (node (node (lf 927837191354318991) (lf 100617260679318) (lf 1941733) (lf 14630469699)) (node (lf 981886983952629915) (lf 56630151012359) (lf 16443662517) (lf 981886983952629915)) (node (lf 88859811120682653817520134) (lf 43435675926542) (lf 3309929) (lf 88859811120682653817520134)) (node (lf 26391433527310) (lf 53332287348809) (lf 100066161770526) (lf 26391433527310)))) (node (node (node (lf 4764803079) (lf 7583703057) (lf 120960977617098) (lf 917539)) (node (lf 116560313385109) (lf 32438948806682) (lf 13282128667113555558440) (lf 126458199326806)) (node (lf 87971601760398) (lf 14564335817) (lf 68727262117948) (lf 87971601760398)) (node (lf 11879653513) (lf 114912656949392) (lf 9664225296) (lf 11879653513))) (node (node (lf 1663119) (lf 133053390684339) (lf 105181121517887267174711324) (lf 11677958190)) (node (lf 88520954929301) (lf 8389107765) (lf 68727060930667) (lf 15704342624)) (node (lf 53328528744465) (lf 15772262603) (lf 3162411) (lf 53328528744465)) (node (lf 12550774955) (lf 6241853525) (lf 113259898847256) (lf 12550774955))) (node (node (lf 43432789794823) (lf 9002857885867424759956) (lf 106994141352965631956762658) (lf 117660227125306)) (node (lf 32437673615379) (lf 811075) (lf 64329148424243) (lf 15436054630)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 3293511) (lf 10773348927599370633250)) (node (lf 11879686315) (lf 5973401671) (lf 117658213859356) (lf 11879686315))) (node (node (lf 114910844559497) (lf 3825655833) (lf 7047274567) (lf 917571)) (node (lf 121506840682651) (lf 127007486189767) (lf 942135) (lf 121506840682651)) (node (lf 127005875364007) (lf 114363102445710) (lf 3285391) (lf 127005875364007)) (node (lf 97318524477583) (lf 12691760790363645214744) (lf 117658348077086) (lf 97318524477583)))) (node (node (node (lf 9740205152083657170950) (lf 97318457409680) (lf 120410617757850) (lf 102266258800686)) (node (lf 100615985504407) (lf 102816351084699) (lf 1049465172316979368) (lf 14362312790)) (node (lf 53328528793629) (lf 14564270217) (lf 3293443) (lf 53328528793629)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 9664462864) (lf 8560118009301034123400))) (node (node (lf 909820593553129612) (lf 3825639445) (lf 995415378645057692) (lf 117659958689846)) (node (lf 88520954929289) (lf 103916399665309) (lf 110016382146554406048989228) (lf 15435874405)) (node (lf 88521357631633) (lf 15772377291) (lf 3211577) (lf 88521357631633)) (node (lf 15772016811) (lf 14564368595) (lf 15369175064) (lf 15772016811))) (node (node (lf 13892722831) (lf 3691405351) (lf 133056343867619) (lf 15369453626)) (node (lf 120407194837147) (lf 1876169) (lf 133605898215603) (lf 16241279088)) (node (lf 1482925) (lf 14832738445) (lf 3277145) (lf 1482925)) (node (lf 12685025453) (lf 119311441649815) (lf 15369207836) (lf 12685025453))) (node (node (lf 7674638247921714299016) (lf 101717107974297) (lf 128108608643271) (lf 13825212494)) (node (lf 121508719730829) (lf 126457663258823) (lf 1684408939645157430) (lf 121508719730829)) (node (lf 126456052433063) (lf 53331750412361) (lf 3211639) (lf 126456052433063)) (node (lf 96768768688270) (lf 119311441666201) (lf 15369224222) (lf 96768768688270)))) (node (node (node (lf 109962438246537) (lf 63225878437907) (lf 68725987057755) (lf 119858445107246)) (node (lf 100066162573463) (lf 103366643761306) (lf 59380809154602) (lf 126458467762266)) (node (lf 2214846481) (lf 58829979639883) (lf 3293449) (lf 2214846481)) (node (lf 58827831877675) (lf 133605361361107) (lf 9664593936) (lf 58827831877675))) (node (node (lf 11611119757) (lf 12416622771) (lf 53332555735073) (lf 15369420854)) (node (lf 7969714099905612644488) (lf 32989107322912) (lf 130307833233580) (lf 1876080)) (node (lf 88521290514576) (lf 6241787981) (lf 3178821) (lf 88521290514576)) (node (lf 4094009387) (lf 14832836821) (lf 133051108442136) (lf 4094009387))) (node (node (lf 11745353871) (lf 100617327796375) (lf 893029) (lf 133053390143546)) (node (lf 12550660251) (lf 125358554317000) (lf 133605831098546) (lf 12550660251)) (node (lf 1368103) (lf 43435743043599) (lf 3309923) (lf 1368103)) (node (lf 15906218125) (lf 118761685827734) (lf 133051376877596) (lf 15906218125))) (node (node (lf 3422773267) (lf 12416639129) (lf 127558852821190) (lf 128656685744206)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 16443449529) (lf 8117414157133615939724)) (node (lf 3825606697) (lf 62128917192781) (lf 3187075) (lf 3825606697)) (node (lf 3288719405) (lf 1794139) (lf 133051511095326) (lf 3288719405))))) (node (node (node (node (lf 548871) (lf 62125695688721) (lf 121510733439179) (lf 14362001443)) (node (lf 99516339658901) (lf 32989308665898) (lf 1908841) (lf 14362083414)) (node (lf 720663361889681550) (lf 14564270279) (lf 68726792364093) (lf 720663361889681550)) (node (lf 11342766217) (lf 114912791199944) (lf 95667175669776) (lf 11342766217))) (node (node (lf 1663117) (lf 133603213631667) (lf 68725987057741) (lf 128654538260526)) (node (lf 48932092846089) (lf 4094124061) (lf 129758144315562) (lf 827488)) (node (lf 2214830097) (lf 13893214411) (lf 3309861) (lf 2214830097)) (node (lf 102816082665643) (lf 133055538446547) (lf 95667712540696) (lf 102816082665643))) (node (node (lf 43432789811215) (lf 12416622741) (lf 1859683) (lf 12214829110)) (node (lf 32437673631771) (lf 581699) (lf 62129386946608) (lf 128658296356966)) (node (lf 417827) (lf 14027432139) (lf 3342661) (lf 417827)) (node (lf 4094009357) (lf 9003002018649834406036) (lf 102265050841116) (lf 4094009357))) (node (node (lf 1187857) (lf 1515577) (lf 2007269) (lf 786499)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 1103514964915290292) (lf 1286173)) (node (lf 100617059377319) (lf 114363102478534) (lf 3342697) (lf 100617059377319)) (node (lf 26391433494542) (lf 53332287348761) (lf 102265185058846) (lf 26391433494542)))) (node (node (node (lf 2617368583) (lf 97318524526737) (lf 990912328639266970) (lf 16241279011)) (node (lf 116560313417877) (lf 103916399648939) (lf 15638257865) (lf 128657222615126)) (node (lf 87421510402190) (lf 15638077641) (lf 68726725247036) (lf 87421510402190)) (node (lf 15637815465) (lf 1728595) (lf 113259361976336) (lf 15637815465))) (node (node (lf 1400987) (lf 1482805) (lf 121510733455517) (lf 102266795671606)) (node (lf 84122774184073) (lf 8389107757) (lf 62129722712141) (lf 917600)) (node (lf 6509830169) (lf 129207314800843) (lf 3244331) (lf 6509830169)) (node (lf 15772000427) (lf 7852466261) (lf 117657945423896) (lf 15772000427))) (node (node (lf 43433863667727) (lf 1499191) (lf 106994141370980030466244642) (lf 119859250413626)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 134706483716307) (lf 15704391786)) (node (lf 1417385) (lf 15906513101) (lf 3162443) (lf 1417385)) (node (lf 12684992683) (lf 396364601467912214) (lf 119857237147676) (lf 12684992683))) (node (node (lf 114910844690577) (lf 3825639449) (lf 7047274535) (lf 16241279043)) (node (lf 121508719730843) (lf 127008023060679) (lf 843863) (lf 121508719730843)) (node (lf 100067236446375) (lf 113813011087502) (lf 3277173) (lf 100067236446375)) (node (lf 96218744414351) (lf 14564384981) (lf 119857371365406) (lf 96218744414351)))) (node (node (node (lf 92919001391241) (lf 97318457376912) (lf 1810525) (lf 11677491246)) (node (lf 118208171548823) (lf 846779546229620890) (lf 1925227) (lf 14630518874)) (node (lf 18144022437905) (lf 15638012041) (lf 3326211) (lf 18144022437905)) (node (lf 1400875) (lf 63228026183699) (lf 15369109520) (lf 1400875))) (node (node (lf 10537279629) (lf 7852204085) (lf 121510666338460) (lf 119858981978166)) (node (lf 101715631349911) (lf 103916399599773) (lf 110016824868412175078228012) (lf 15436914790)) (node (lf 88521357598865) (lf 1053962173398221003) (lf 3277117) (lf 88521357598865)) (node (lf 15772115115) (lf 14832804051) (lf 126454038577176) (lf 15772115115))) (node (node (lf 96217938927759) (lf 101717107957927) (lf 133056612303075) (lf 126456320278586)) (node (lf 12550643867) (lf 1745101) (lf 134156727894226) (lf 1015920)) (node (lf 1876141) (lf 15906480269) (lf 3244381) (lf 1876141)) (node (lf 15906250925) (lf 118211661586583) (lf 126454307012636) (lf 15906250925))) (node (node (lf 7674638256168252850316) (lf 12416639157) (lf 128108608643239) (lf 13825253454)) (node (lf 6936696433977169445004) (lf 126458200129735) (lf 2007273) (lf 6936696433977169445004)) (node (lf 1384489) (lf 62128917192783) (lf 3252619) (lf 1384489)) (node (lf 96768768655502) (lf 14564384921) (lf 126454441230366) (lf 96768768655502)))) (node (node (node (lf 109962438312073) (lf 92487031301390908245950482) (lf 53332555816989) (lf 11677728814)) (node (lf 117658348617879) (lf 102816283967642) (lf 58830449360938) (lf 128657491050586)) (node (lf 53328528793617) (lf 12175328513094859710530) (lf 3178789) (lf 53328528793617)) (node (lf 58827831894059) (lf 133605361377491) (lf 133050571571216) (lf 58827831894059))) (node (node (lf 13758603405) (lf 12685058227) (lf 53332488683600) (lf 126456051843126)) (node (lf 7969822190145161576596) (lf 4026990640) (lf 130307430383788) (lf 16241279077)) (node (lf 88521290481808) (lf 7315529805) (lf 3195205) (lf 88521290481808)) (node (lf 3020251149) (lf 16443449557) (lf 10201563160) (lf 3020251149))) (node (node (lf 13892837519) (lf 101167352135846) (lf 958565) (lf 12483264570)) (node (lf 14698143899) (lf 1630279) (lf 2007157) (lf 14698143899)) (node (lf 56628003282983) (lf 43985767317574) (lf 3342691) (lf 56628003282983)) (node (lf 8707709976289488486540) (lf 118211594469526) (lf 10469998620) (lf 8707709976289488486540))) (node (node (lf 5570453523) (lf 12416622745) (lf 127558852821158) (lf 13825343566)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 1908953) (lf 8117414155484147122316)) (node (lf 7046897705) (lf 62128917192777) (lf 3219847) (lf 7046897705)) (node (lf 3288719401) (lf 50583642456138) (lf 10604216350) (lf 3288719401))))) (node (node (node (node (lf 1161964990027153414) (lf 7583703085) (lf 121510733439131) (lf 14630469667)) (node (lf 117108525703317) (lf 32989308665882) (lf 62129454243913) (lf 14362124374)) (node (lf 87971601793174) (lf 15638012103) (lf 68727262249052) (lf 87971601793174)) (node (lf 15637749927) (lf 114912791199888) (lf 100065222246416) (lf 15637749927))) (node (node (lf 1269903) (lf 102266796671155) (lf 53332555702301) (lf 11677859886)) (node (lf 3246771085906328846344) (lf 8389107771) (lf 129207784521898) (lf 1876064)) (node (lf 6509830173) (lf 129207314784459) (lf 3326245) (lf 6509830173)) (node (lf 11745468587) (lf 1744981) (lf 100065759117336) (lf 11745468587))) (node (node (lf 43433863553039) (lf 12685058197) (lf 63229100089443) (lf 12482797626)) (node (lf 50029859676187) (lf 614467) (lf 1990771) (lf 15435956326)) (node (lf 811043) (lf 14832738507) (lf 3162439) (lf 811043)) (node (lf 7315365933) (lf 1761367) (lf 10469531676) (lf 7315365933))) (node (node (lf 2951695242168969052172) (lf 3825655861) (lf 1892455) (lf 15435874371)) (node (lf 3394471143134332141588) (lf 98531217821732469624815622) (lf 942183) (lf 3394471143134332141588)) (node (lf 127005338443943) (lf 936862535504150670) (lf 3244397) (lf 127005338443943)) (node (lf 25841342136334) (lf 53332287332377) (lf 10603749406) (lf 25841342136334)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 120960977617050) (lf 1015843)) (node (lf 1237015) (lf 103916399648923) (lf 15638257833) (lf 14362214486)) (node (lf 1318945) (lf 14027399305) (lf 3162371) (lf 1318945)) (node (lf 12416524425) (lf 47834460741651) (lf 117657408552976) (lf 12416524425))) (node (node (lf 1663131) (lf 3825639475) (lf 121510733389981) (lf 12214362166)) (node (lf 101715094462613) (lf 8389107741) (lf 62129722712109) (lf 16241279072)) (node (lf 6509830161) (lf 14698537163) (lf 3326251) (lf 6509830161)) (node (lf 12550791339) (lf 5973385237) (lf 119856968712216) (lf 12550791339))) (node (node (lf 10671497359) (lf 3825655859) (lf 133606435250403) (lf 12483035194)) (node (lf 10671595675) (lf 1679561) (lf 134706483716275) (lf 133056611369066)) (node (lf 1482921) (lf 14027432077) (lf 3244363) (lf 1482921)) (node (lf 11611234445) (lf 119311441748167) (lf 10469769244) (lf 11611234445))) (node (node (lf 6493974569610265067656) (lf 3825541145) (lf 6913024071) (lf 1015875)) (node (lf 121508719763613) (lf 127008023109831) (lf 843831) (lf 121508719763613)) (node (lf 126455515512999) (lf 1712209) (lf 3309941) (lf 126455515512999)) (node (lf 792729753094504590) (lf 119311441764505) (lf 10603986974) (lf 792729753094504590)))) (node (node (node (lf 110511187435657) (lf 97318323159184) (lf 53332555817045) (lf 113261375242286)) (node (lf 118209782161559) (lf 103366643826858) (lf 59380809351242) (lf 14630559834)) (node (lf 2214846489) (lf 8560262142083443769480) (lf 3350935) (lf 2214846489)) (node (lf 32438747504683) (lf 120410953392339) (lf 126453501706256) (lf 32438747504683))) (node (node (lf 11611021453) (lf 4094074901) (lf 121510666272924) (lf 12214599734)) (node (lf 119307817394327) (lf 103916332548268) (lf 130307900154029) (lf 15705350250)) (node (lf 88521223381137) (lf 1679437) (lf 3309885) (lf 88521223381137)) (node (lf 1053944579064430763) (lf 16443416787) (lf 128653061865496) (lf 1053944579064430763))) (node (node (lf 113810124972175) (lf 101717107957911) (lf 827491) (lf 128655343566906)) (node (lf 14698127515) (lf 1876173) (lf 134156727894194) (lf 16241361010)) (node (lf 1876149) (lf 8707854109071898132620) (lf 3318163) (lf 1876149)) (node (lf 12684992653) (lf 118761685926086) (lf 128653330300956) (lf 12684992653))) (node (node (lf 7674638256168252850312) (lf 101717107875993) (lf 128108608413863) (lf 15369617486)) (node (lf 8117288054694580748428) (lf 1646665) (lf 2007257) (lf 8117288054694580748428)) (node (lf 3825541159) (lf 53331750412305) (lf 3277175) (lf 3825541159)) (node (lf 96218677297294) (lf 14564368537) (lf 128653464518686) (lf 96218677297294)))) (node (node (node (lf 1171597) (lf 102816619602099) (lf 68725718605853) (lf 11677769774)) (node (lf 117659959230615) (lf 1548349) (lf 130307900334251) (lf 14630649946)) (node (lf 6509830175) (lf 12175328519691929477186) (lf 3195173) (lf 6509830175)) (node (lf 10994520702001000833058) (lf 119861130461395) (lf 9664692240) (lf 10994520702001000833058))) (node (node (lf 112710479126669) (lf 12148170901) (lf 53332488683552) (lf 128655075131446)) (node (lf 7969822190145161576584) (lf 4026990624) (lf 62129655578704) (lf 16242221170)) (node (lf 88521156264080) (lf 5436448781) (lf 3227973) (lf 88521156264080)) (node (lf 4094042157) (lf 16443482325) (lf 86871887822876) (lf 4094042157))) (node (node (lf 13892968591) (lf 101167352135830) (lf 1876195) (lf 13825065027)) (node (lf 120409073901723) (lf 56630151028807) (lf 13724904574675183108148) (lf 120409073901723)) (node (lf 56628540203047) (lf 43985767317518) (lf 3178857) (lf 56628540203047)) (node (lf 1433647) (lf 1777753) (lf 10603487262) (lf 1433647))) (node (node (lf 3025491222364862709779) (lf 12416524441) (lf 1044962122311188646) (lf 133054732320846)) (node (lf 8117414157133615890572) (lf 7047159881) (lf 1908921) (lf 8117414157133615890572)) (node (lf 7046766601) (lf 62128917192721) (lf 83572547584016) (lf 7046766601)) (node (lf 62125695688745) (lf 50583642456090) (lf 12214255651) (lf 62125695688745))))) (node (node (node (node (lf 2617319431) (lf 7583703081) (lf 121510733373595) (lf 15435874339)) (node (lf 117110136316053) (lf 32989308600346) (lf 62129454243881) (lf 15369683030)) (node (lf 87971601793166) (lf 13490512009) (lf 68727262249020) (lf 87971601793166)) (node (lf 12416589993) (lf 114912791167120) (lf 102264245534736) (lf 12416589993))) (node (node (lf 1400975) (lf 133053122248883) (lf 68725987057693) (lf 133052584837166)) (node (lf 3246879176145877778452) (lf 68723570860061) (lf 1941613) (lf 15435874400)) (node (lf 2214797329) (lf 14698520779) (lf 3162407) (lf 2214797329)) (node (lf 129204361732267) (lf 5973385299) (lf 102264782405656) (lf 129204361732267))) (node (node (lf 25840603750407) (lf 16443220149) (lf 106993846205060452603936802) (lf 113262180548666)) (node (lf 50031738724379) (lf 680003) (lf 7852679267) (lf 133056342933606)) (node (lf 368681) (lf 15906480331) (lf 3211591) (lf 368681)) (node (lf 7315234829) (lf 5973401683) (lf 113260167282716) (lf 7315234829))) (node (node (lf 2951695242168969052168) (lf 3825655849) (lf 7047274595) (lf 15704342595)) (node (lf 3394471143134332141580) (lf 118211393167559) (lf 942167) (lf 3394471143134332141580)) (node (lf 127005875314855) (lf 114363102478478) (lf 3309933) (lf 127005875314855)) (node (lf 97318524510375) (lf 53332287234073) (lf 113260301500446) (lf 97318524510375)))) (node (node (node (lf 9740205152083120300038) (lf 97318457409704) (lf 120960977551514) (lf 100067235512366)) (node (lf 17044108140563) (lf 103916399583387) (lf 15638012073) (lf 133055269191766)) (node (lf 2214846493) (lf 15638143177) (lf 3187075) (lf 2214846493)) (node (lf 15637749897) (lf 50033483997203) (lf 119856431841296) (lf 15637749897))) (node (node (lf 1663147) (lf 4094107701) (lf 121510666338508) (lf 113261912113206)) (node (lf 119307280507029) (lf 95509714816837451367415836) (lf 68726792478765) (lf 1015904)) (node (lf 88521357631641) (lf 15772278987) (lf 3162419) (lf 88521357631641)) (node (lf 129205167055019) (lf 7852433429) (lf 10201333784) (lf 129205167055019))) (node (node (lf 11745239183) (lf 3825655847) (lf 128658297356515) (lf 12483076154)) (node (lf 102815008792731) (lf 1745097) (lf 134706483585203) (lf 15704490090)) (node (lf 1876137) (lf 15906611405) (lf 3211609) (lf 1876137)) (node (lf 15906218155) (lf 119311441748119) (lf 10469810204) (lf 15906218155))) (node (node (lf 7674566190327676371080) (lf 11511025036863824265240) (lf 6913024039) (lf 119860592590926)) (node (lf 121508719730837) (lf 117661570236615) (lf 712759) (lf 121508719730837)) (node (lf 126456052383911) (lf 53331750412365) (lf 3342709) (lf 126456052383911)) (node (lf 96768768688294) (lf 14564384969) (lf 10604027934) (lf 96768768688294)))) (node (node (node (lf 109961364504713) (lf 1466419) (lf 53332555817037) (lf 117659421818926)) (node (lf 118209782210711) (lf 103366643826842) (lf 59380809351210) (lf 15369715802)) (node (lf 53328528793625) (lf 1663051) (lf 3211529) (lf 53328528793625)) (node (lf 58827026571307) (lf 133605092925651) (lf 128652524994576) (lf 58827026571307))) (node (node (lf 13758505101) (lf 7852236853) (lf 121510263619740) (lf 12214640694)) (node (lf 101715094462601) (lf 103915929829532) (lf 130307833233612) (lf 917605)) (node (lf 88521290514584) (lf 6241755211) (lf 3350935) (lf 88521290514584)) (node (lf 1417261) (lf 14295916693) (lf 10201464856) (lf 1417261))) (node (node (lf 113811198713999) (lf 101717107859607) (lf 860261) (lf 12483166266)) (node (lf 120409073885339) (lf 1876181) (lf 134156727763122) (lf 120409073885339)) (node (lf 125356406571176) (lf 1695823) (lf 3195235) (lf 125356406571176)) (node (lf 15906349229) (lf 118761685926038) (lf 10469900316) (lf 15906349229))) (node (node (lf 7674638256168252833928) (lf 12416639145) (lf 127008828350631) (lf 126457662455886)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 2007225) (lf 8117414157133615939732)) (node (lf 7046766631) (lf 62127843434513) (lf 3342711) (lf 7046766631)) (node (lf 1450033) (lf 14564270233) (lf 10604118046) (lf 1450033)))) (node (node (node (lf 1269901) (lf 133602945179827) (lf 68725987057749) (lf 15369355310)) (node (lf 117659959279767) (lf 4094124085) (lf 129758144512202) (lf 133055537627226)) (node (lf 2214830105) (lf 120410416455883) (lf 3227941) (lf 2214830105)) (node (lf 10994736874783114616866) (lf 133055269994707) (lf 85772107743256) (lf 10994736874783114616866))) (node (node (lf 1171471) (lf 16443154611) (lf 53332488618016) (lf 12214730806)) (node (lf 7969822190145161560200) (lf 4026925088) (lf 62129655578672) (lf 1015909)) (node (lf 319523) (lf 7315628109) (lf 3260741) (lf 319523)) (node (lf 3288702989) (lf 14832803989) (lf 95667980976156) (lf 3288702989))) (node (node (lf 113811198828687) (lf 101167352037526) (lf 1908965) (lf 14362001475)) (node (lf 14698373275) (lf 56630687948871) (lf 16443662549) (lf 14698373275)) (node (lf 56628003266567) (lf 43985767284750) (lf 3211625) (lf 56628003266567)) (node (lf 26391433527334) (lf 53332287348821) (lf 95668115193886) (lf 26391433527334))) (node (node (lf 29138736029715) (lf 833265998702641304) (lf 127558852591782) (lf 13825441870)) (node (lf 1302559) (lf 5973286921) (lf 15638143161) (lf 1302559)) (node (lf 11879653543) (lf 114912858316945) (lf 85771570872336) (lf 11879653543)) (node (lf 3288719377) (lf 50583642390554) (lf 12482723875) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x186a36bc39b07a9 0x12ca36cc5910406 0x8042c146db88b2 0xdcc1ad46dd8412) (w 0x1b8618482d88dbf 0x1b8e1b5830106cd 0xb02372c04103c1 0xdfc1b346e783fe)) (q (w 0xb02375c0570dd3 0x32c32646ed8412 0x1bc622684788ddf 0x11021f8c3f105b1) (w 0xdf42ca46f3823a 0xdf42c046f58d8a 0xcac20446f78bee 0x1bee131825c8df3))) (q (q (w 0xda437ec3430dc1 0xdfc1c082d88dff 0x1c0e1aa82d88e03 0x1c161b586e305e5) (w 0x12cc29e85730ac9 0x6bc0fa44b38596 0x1c2610082c08e0f 0x1c2e34e841b0bad)) (q (w 0x1102386c2a30bad 0xdaa387c37d0252 0x9420746ff8dfe 0x782388c32d06d6) (w 0x4642c847138336 0xbb434c4715823a 0x15e429747178d02 0x86e0a4821b0a36)))) (q (q (q (w 0xaea297c0970215 0x8040ef4719854a 0xc0418483d88e37 0x7c401484a28e3b) (w 0x1c8611c82248e3f 0x11ea391c2a50579 0x24c084472582d2 0x1ca604981048e4f)) (q (w 0x18c2395c5df0c2e 0x1cb608280910126 0x183a397c05f020d 0x354325473180b2) (w 0x14542a1473381a6 0xd8a39ac5250596 0xfb41f8473785da 0x1ce610b828487e3))) (q (q (w 0x1cee2f084ef0bd1 0x190a39ec1a503e1 0x5a4130473f89de 0x14c42bd851c8e83) (w 0x16c08347438292 0x7c23a3c0d90e8b 0x1d1c317474980be 0x14e629c82ca8e97)) (q (w 0x14923a6c6c102ad 0x150c28ac1490a2a 0x7d2118c2cb0462 0x940fa452580ba) (w 0x1d46196840e8e9f 0x13523a9c059020d 0x1d5e22e875588c6 0xa523acc3d306d5))))) (q (q (q (q (w 0x1d7614b875b8056 0x41c3afc0270535 0x164085476181b2 0x42a3b2c0d90ec7) (w 0x1134250476780be 0x1dae17683688ed3 0x22a3b6c2e706d1 0x1dbe12283bf01de)) (q (w 0x1dc61b4802906c5 0x7d23b9c16908fd 0x1dde017877582d2 0x1741b4836705e6) (w 0xa9415185da8ef3 0x194c15185d28ef7 0x1d0e3a1826e8efb 0x134a3bfc23d0115))) (q (q (w 0x7c23c0c45d08c6 0x1e1602e8783835a 0x1e1e27584e50d1d 0x194c2f980c30ba5) (w 0xb425184528f13 0x1abc20e86928f17 0x75c251478d8b9a 0xd2c25d478f8396)) (q (w 0xb4c1c4479188c2 0xaf23cac2cf0f27 0x66c1434797855a 0x9c0364799854e) (w 0x12a424b479b8042 0x24c09781048f3b 0xdf410184c08f3f 0x8e412082968f43)))) (q (q (q (w 0x1e96153850a8f47 0x14323d3c19b03c9 0x524002851b0af2 0x143c28680048f53) (w 0x143e254850a8a1b 0xb023d5c3b3086d 0x104c28247ad83ee 0x114622e84508f5f)) (q (w 0x1ec6015802d0949 0x12923d9c32b06d5 0xaf23dac0270052 0x6bc0f847b78546) (w 0x1eee25384c08f73 0x78a3dec027020d 0x7440f847bf82ba 0x5fc0f847c18396))) (q (q (w 0x1f1601581f48f87 0x10422a5c5790a95 0x7fc2cc47c78656 0x77410087c98c4a) (w 0x1b7636e87c88f97 0xf623e4c0db081d 0xe6c20847cd85ce 0x1f4625484c08f9f)) (q (w 0x1f4e0b6818104b9 0xd9a3eac2ed06d5 0xb9c16c47d7804a 0x1f6e1dc82d88fb3) (w 0x7c23eec05f06cd 0xbc0f847df8056 0x1f8e0a882148fc3 0xb623f2c3450819)))))) (q (q (q (q (q (w 0x52c10847e78766 0x16c3ac42118426 0x1024016840c8427 0x10223f4c39b0eb3) (w 0x6c40fa47eb805a 0x1fbe25484bc8fdb 0x5b23f8c05f06d5 0x1f4c13047f38302)) (q (w 0x1fd602681068fa7 0x78a3fbc22304c1 0x88c14d47f98406 0x1cd639a81488ff7) (w 0x142a3fec4db0a11 0x117422747ff883a 0x200618182ee889f 0x10ce21982d30869))) (q (q (w 0xdaa21ac37d0881 0xe6c1eb4803805a 0x201e1de84d2900b 0xafa404c399081a) (w 0xcac1b1480b8546 0x203e0208584901b 0x20461a4835100e1 0x13623f2c7e50821)) (q (w 0xa9414248138446 0xc2c180847e902b 0x206606e8296902f 0xf0e1e983d10785) (w 0x125240dc37306b9 0xc1c00d481d8952 0x208606583fe903f 0x208e18c80c507fd)))) (q (q (q (w 0x209611f82470529 0xf6a413c01b00ed 0x1f0c0fa482985da 0x1f5e01687d68f87) (w 0x154415c1330211 0x20be11184d4905b 0x20c6242837b0979 0x1412419c3730979)) (q (w 0x4cc08048358832 0xdd41ae4101809a 0xa7414c48378086 0x20ee08b84409073) (w 0x16fa41ec41b0879 0x48441fc5df019a 0xcc0184841822e 0x21160d987fa9087))) (q (q (w 0x5b2423c4190879 0x3ec2df484982fe 0x1414283841d053a 0x2136213843c9097) (w 0x12422a1c5430595 0x95428084bb0296 0x137c1f584d707ae 0x133412d484f85a6)) (q (w 0x213e30f884e90a3 0x1c840a684910a01 0x2dc0364853844a 0x9413f83890166) (w 0x124414c85010fae 0x52c0e981d703b2 0x127442982210976 0xfac26984d707ae))))) (q (q (q (q (w 0x42a059c2d309be 0x215e06c885580b6 0x2166152812b0579 0xdaa42dc4ed0c41) (w 0x216c307485d80b6 0x217e1b6843e90b7 0x2ce30f884f0165 0x213e30b84eb0c41)) (q (w 0x18a4430c4190875 0x2cc427486386da 0x21961f583d48167 0x2194433c4eb0c2d) (w 0x2ce31080b305e2 0x21961ea832f05e1 0x212e011802d1095 0x10f2434c10d020d))) (q (q (w 0x32c40a486b8256 0x21b626d8834902b 0x1842437c1250879 0x73c25d4871852a) (w 0x21cc42584a490e7 0x136c30f82d3094e 0x134c31483bd0782 0x212e30c80b3089a)) (q (w 0xef442587eb1011 0x2ce059844d09a6 0x14123f5c2f107a9 0x13b4307484b89b6) (w 0xdf408d843e90e7 0x16c02885df0b06 0x20ec2ef487586ce 0xf741f980970b46)))) (q (q (q (w 0xdcc17883d507b6 0x216c43a88670c2a 0xd1c20c86210c4a 0x2cc16c86290696) (w 0xdcc260483b8c3e 0x21de1ee843a90eb 0x186a43cc4830979 0x5b412d483b9076)) (q (w 0x20ec204861890f7 0x2cc16c834f068e 0x6cc112483b8c3e 0x55c246847b02ce) (w 0x134c26c84a5047e 0xd1c25a883b089a 0x2ce30f80b305b2 0x64c25ac2a50505))) (q (q (w 0x88c25286111077 0x21f6059821709a2 0x21c243fc0cb07f9 0x1274285829d054a) (w 0x216c43e886d09aa 0x186c25386290832 0x216e20c83fa893b 0xe2c24e83170c52)) (q (w 0x219a24ec61b0166 0x2cc24e86190736 0xbc41ec449d8c42 0xfea438c09710db) (w 0x94c390487d862e 0xdcc21d42538a02 0x73c18b84a49103 0x220e16984bb07f6))))))) (q (q (q (q (q (q (w 0x2216246816708f5 0x221e270821f09a9 0x1864444c02b081d 0xd1c1a784a5106a) (w 0x136c1da82d90c52 0x113405984a70c3e 0x6cc1294835893a 0x120c23c847b079a)) (q (w 0x129430a8373097a 0xe741a3834b0e6e 0x1354253861f05b2 0x2cc24e844d106a) (w 0x187c1fc84191106 0x127422680b30716 0x222425242538c4a 0xe6416c8347069e))) (q (q (w 0x12741298619089a 0x186c30f80b30c52 0x94e29e82ca8167 0xd9a24ec2ef08f1) (w 0xcbc252853d804e 0x220e06083fc906b 0x21de1b988770fd5 0x2182444c12b0881)) (q (w 0x218c1b3486186e6 0x218e19084a3004e 0x18a4445c419087d 0x168c1b3811706da) (w 0x25c04a80270bbe 0xf5c43983210946 0x1884059886307ba 0x1894430861490c7)))) (q (q (q (w 0x218c31487eb07ba 0x1852430c61f05b2 0x104c1a487d710ee 0x18643f283250812) (w 0x189430f82d910c2 0x13e412e48618c36 0x218e065828889f3 0x213a43bc12d0b05)) (q (w 0x614248486190c2 0x138410f84d6911b 0x15062a082ca911f 0x1caa29ec53d0945) (w 0x43408e8125107e 0x10c1ae483f878a 0x25c43185de9123 0x6cc0c9861110a6))) (q (q (w 0xfac1eb88650946 0x10fa429c2170c3e 0x214c4274893825a 0x218426f84d70166) (w 0x214e06f8410909f 0x2194251802b0821 0x213c30c886707d6 0x213e43086210166)) (q (w 0x127a430c0c707fd 0x22562508865805e 0xf5244bc413087d 0xb6c36f489985da) (w 0x1da422688649137 0x213e059884f10cb 0x227608280250211 0xb0244fc2db06bd))))) (q (q (q (q (w 0x118c27148a184d2 0x124622f849089c7 0x12da25dc4610975 0x118425c44b788c2) (w 0x67e0a0819e8973 0xc72172c2c305c9 0xb1418d431d858a 0x6860a081a08637)) (q (w 0x1372244c4570911 0x116425844dd88b6 0x6760a0819c8963 0xb8a0b0c13f02c1) (w 0x51422442e38586 0x111e0a284468893 0x1fb20a2c1450895 0x50c10d444b80b2))) (q (q (w 0x86e28880048287 0x522002c5130009 0x14740a445118a36 0x146e28f81488a27) (w 0x52228ec5210291 0x14ec16541498a46 0xb2e29f82ca8a3f 0x13c2290c57509e1)) (q (w 0x15dc27845238ae2 0x14ee2bc854489e3 0x14a2293c5790a4d 0x15ec2ab45298af2) (w 0x144e2bd85128a7f 0x146a28fc57b0a3d 0x15cc129451b8ae6 0x14762b4851c84a7)))) (q (q (q (w 0x1462165c5690595 0x15542a445198aaa 0x86e2aa821a8a8b 0x14b22a0c5550a81) (w 0x14dc002452d8a6e 0x11261648448800b 0x512223c2c9088d 0x115422441458592)) (q (w 0x111e22a84468893 0x114a0a2c4550289 0xac3c5445388ba 0x14de12a872088ab) (w 0xafa2a4c31907f5 0xecc4034555854a 0x13541da84d88aaf 0x15c618c881c8ad3))) (q (q (w 0x14522b9c4431039 0xa9c3ff45758556 0x15e620e88228aef 0x135a2bdc2230eb9) (w 0x85c37d478b8716 0x1fb618b835c8df7 0x14223ffc0c707f9 0x73c25d4807855a)) (q (w 0x127c452c4a51147 0x22a62a08560914f 0x71425885410acd 0x22b6114825a9157) (w 0xd9a457c3950eb1 0xc641ad48b1865a 0x22d613187969167 0x229a45bc4e70c2d)))))) (q (q (q (q (q (w 0x22407e48a78656 0x22ee43e849e9173 0xb9245ec38b0a91 0x24c1eb400d801a) (w 0x23061c583fa917f 0x213c226838b1175 0x20fe41f85a29177 0x230e16d838b07a9)) (q (w 0x12c2462c3a107a9 0x43421f44b18aca 0x20fe095883e918f 0xd6a464c2eb08f1) (w 0x127a006c35d001a 0x2541ec48cb889a 0xce419b835a919b 0x94c2a98428919f))) (q (q (w 0x154e06a840e8853 0xcdc24a48d18662 0x14542b14495867e 0x1f3c06a84368ac7) (w 0x213c19882cd059e 0x3543e7484f8736 0x2356198840e91a7 0xfc3f648d781be)) (q (w 0x12923f6c10b081e 0xb3425d48d98366 0x232c25280b3039e 0xc1423d48db889a) (w 0xdcc22048dd8902 0x238613182bc91bf 0xa6c14c823b044d 0x239618b86de91c7)))) (q (q (q (w 0x6cc473c0d30531 0x23ae16d847891d3 0x103426b80c10e71 0x23be18b840e91db) (w 0x2fa478c22304b5 0xc641ae48f38116 0x15be28a856e91eb 0xb6247bc427087d)) (q (w 0x228a47cc42d0856 0x228e24f84a5069e 0x23ee28d852b033d 0x235247ec4e50c41) (w 0xdcc21f48d581b6 0x134094858291ff 0x177c39581070b46 0x22a42444129821a))) (q (q (w 0x1fb606887ec8e57 0x1fb4454c8f70b7d 0x13a430b860f012e 0x18a4312837309ce) (w 0x186c31385df0c32 0x25c06d81048fdb 0x139c27486170c1e 0x41a480c10d0bbe)) (q (w 0x24043f64903807e 0x11ea3f6c6190c4e 0x8e4114490182d6 0x1102482c26104be) (w 0xdcc312490787ba 0x225c06d81289213 0x242e2ef890909ce 0x243617583ef07b1))))) (q (q (q (q (w 0x186c313890b0fd9 0xfc44f47ed8c32 0x1bf244fc10b07b2 0xfac16c46fd8762) (w 0x122c23c490b87de 0x232624588c8921f 0x186419885531151 0x189408e861b06e6)) (q (w 0x244631487ed0c36 0x244e23c83030939 0xfde1fb83f505b1 0x1b861dc83490dc1) (w 0xdcc209811d087d 0x244430d89158c4a 0xc9c2a949118fda 0xb6408e88a9122f))) (q (q (w 0x139c30b88af1192 0x189c30f862506e6 0x189c47e84530c52 0x24443f6861b0c32) (w 0x22be484843a9153 0x1fb430d89151151 0x89e11382948fdb 0x67628885290339)) (q (w 0xf52454c4e70c4d 0x20fc21f489b9136 0x189448ac3731223 0x106445486171233) (w 0x1fb630d87ed0c52 0x2f2454c24709c5 0xdcc3f7491b8026 0x13e426a491d8c4a)))) (q (q (q (w 0x122c05988ba89f3 0x2462059c6290832 0x219c45dc6290832 0x2ce3f680b30c42) (w 0x1bc446d82db11c9 0x244430b84eb0c42 0x1064059862506e6 0x1fa2059c6290fda)) (q (w 0xcc446d484f909e 0x213c30b84eb0c42 0x1fb430d80b30c32 0x22041e486de8167) (w 0x106445d86170c4a 0x186c31183190c52 0xf74457484f8166 0x242448348678c36))) (q (q (w 0x168c06885df022e 0x22be1cd83f3081a 0x12a430d837310f1 0x207243cc0b30c46) (w 0x110c06a840f062e 0x188c1ab88791226 0x22bc30b84eb0c42 0x219c20984270b7e)) (q (w 0x186c059884f0c32 0x219e31486250fda 0x21e63f484131229 0x1892457c34905b1) (w 0xf8c444487990f2 0x2472444c2790b46 0x88c14b48bb8906 0x12a43d787589213)))))))) (q (q (q (q (q (q (q (w 0x18423d7c4db0c46 0x141c14e82a50eba 0x140426d87af099e 0x22ec1b984a91112) (w 0x21e430b84ef0c1e 0x189431186290fda 0x2cc427861910ce 0x88426b40b38c36)) (q (w 0xe74269461189c2 0x1fb6111887a8f5f 0x41a427c44d1191 0x62c24848678262) (w 0x2226176847890f3 0x45e08b88410251 0x45a094c055020d 0x1441b54117878a))) (q (q (w 0xef41da86f89083 0x244e02883669177 0x245639b802906d1 0x186c42f891985da) (w 0x2cc30a883f11fa 0x41a41fc6270c36 0x20fc45b48fd819a 0x91c14b483f8c4e)) (q (w 0x247647c840e916f 0x247e16782e71189 0x248610282070a29 0x1402491c22d0285) (w 0x5b412f4925879e 0x9e404a80bd0026 0x15042b684dc924f 0xfcc08689268adb)))) (q (q (q (w 0x188443981170b46 0x45e05986151232 0x177c2d180911059 0x183a2d1c11d0256) (w 0x2cc30a85a309de 0xdf42c181170c2e 0x186c21e843b06da 0xd143ed41178c4a)) (q (w 0x24641b6891090e7 0x236e19788da9223 0x10fc2d1c5a310ed 0x207418b891290ef) (w 0x160c2a085590892 0x21dc1b6837d06f2 0x183c26286130c3a 0xf7c1f0846509de))) (q (q (w 0x2cc30a89110c2e 0x189446d86230c52 0x13722acc0b30c2a 0xeac2b6456f8ade) (w 0xc141b14237846e 0x188e19783668c3b 0xdf42c1887780a2 0x236e2d1843f06da)) (q (w 0xe5c488c4df09a5 0xda419187d89227 0xdf42c1805106ce 0x187c2d1843f06da) (w 0x142c11b85048b07 0x113c4898582846f 0x13ac307861711b6 0x1564310862509da))))) (q (q (q (q (w 0x20fc30d80b30c2a 0xc843744117822e 0x160e19083628ab3 0xdac2d1c02d020d) (w 0x188617387708c3f 0x1f9a312c23b0449 0x245c16c46e9868a 0x104c06a87508fb3)) (q (w 0x106430c84270b7e 0x185430d81170c52 0xec41d040b38166 0x16fe012836a822f) (w 0xb6230ac2e9121d 0xdb4220461b8696 0x1f9e19686e28c53 0xfea41fc2e70dad))) (q (q (w 0x24408443918722 0x243e02a810891b7 0x18aa48bc4830985 0x190a493c29d0532) (w 0x1cc40f849298832 0x1cc60fb82010c1e 0x24ae31988470c85 0xa62496c1b10945)) (q (w 0xdcc31f492f835a 0x1f5c499c62f1263 0x18cc20d843f06da 0x24d606680db0b82) (w 0x6fc19e83ad0461 0x6fe07380e502f2 0x1784118c04d11f9 0x49408e85850b82)))) (q (q (q (w 0x249a19ec10d025a 0x18ca1d6c2bf0aaa 0x249e2098419081e 0x24de1af83c90881) (w 0x249e19e8927087d 0xdd401280290c86 0x161431a805b0c5e 0x241c1eb4939809a)) (q (w 0x24f60d7829a9277 0x129219ec33d1269 0xcf431a4935889a 0x24fe10482be867b) (w 0xa6a4a0c3e30881 0x1cc41d649438366 0x434017863f0c86 0xd9c49c833d020e))) (q (q (w 0x24fc2c243ad9272 0x41c46386348e63 0x18ca4a2c939067a 0xcf420984190ea2) (w 0x41c086843f0c6a 0xdb431a8939067a 0x1cc21d6c643075a 0x251421385c10262)) (q (w 0x24e419e8107021a 0xeb4317863f06e6 0x249a398c6430c6a 0xa642c2802f06ea) (w 0xa942e0862b0262 0x1cc414e8643055a 0x41c31a83ad0c5e 0x55a1d6c939067a)))))) (q (q (q (q (q (w 0xafa398c2b30562 0x32400249278402 0xaf411985089273 0x106c43749458552) (w 0x251e13582bc90df 0x25260fc81fb0291 0xa6a4a5c10f057d 0x134a4a6c2990476)) (q (w 0xd8a1ddc3bb0762 0x6c4018494f865e 0x4b40ff855492a3 0xeee22683ba92a7) (w 0xe724aac05d06d5 0x5bc0fa49578762 0x1ec0a149598f86 0x50e1d685e080f7))) (q (q (w 0x1bc0398189103d 0x232c22688a4903f 0x88427084d4914b 0x25760b281ee92b7) (w 0xb621ffc31907fd 0xfcc2d7495f85d2 0x66c24b496184d2 0x25960ac81e292c7)) (q (w 0x259e1be82090fa1 0x126a4b4c34b1069 0xd243eb496b8326 0x126e0cd849a92db) (w 0xada4b7c91708fd 0x25ce0e889718476 0x104420783b3115d 0x8924bbc30112eb)))) (q (q (q (w 0x25e626c84d3047e 0x1bf61b486fd07b1 0xf6c1eb830305e1 0x25f61cd84d892f7) (w 0xe6c269823f09b1 0x26060dc87a892ff 0xe6c4bf822509b1 0x26160d688e29307)) (q (w 0x14ba4c3c2090aa9 0x5a412f498980b2 0x26361a4840a9317 0xbc0b782ed0fe1) (w 0x17c0f981f10302 0x187e02d861e8fe3 0x11e4240818502d5 0x264609588a0931f))) (q (q (w 0x202a4c9c12b0b59 0x258431a49958246 0x265e10086aa92c3 0x12024ccc34f0975) (w 0x25dc1b3499b85da 0xbac16c497786d6 0x267e176898e933b 0x6044d0c22904b9)) (q (w 0x268e482816d029a 0x57e0af815b0f51 0x12fa3d4c2030b0d 0x14a428849a58906) (w 0x26a610088a0934f 0x1aca4d5c3490711 0x26b622e845f1112 0xbb43ea86fd1051))))) (q (q (q (q (w 0x26be19183668dfb 0xf624d8c2ed08fd 0x15524d9c30f060a 0x124428049b583ee) (w 0x26e60eb84ba936f 0x11f24ddc2eb07b1 0x1c74310447d92ca 0x1c7619689768c43)) (q (w 0x214c1cf83b3081d 0x26fe0ac81de937b 0x1aba4e0c3b3073d 0x57435349c38a1e) (w 0x271e0ff82be938b 0x12924e4c30505e5 0x16021a3c4a1068e 0x162a4e5c0450096))) (q (q (w 0x27364e585e70082 0x19c433f88470cdd 0x27164e28634939f 0x175a4e8c2ad0b99) (w 0x274e32b85f70186 0x275631984ef0d01 0xd1c25089b90531 0xc2418585009373)) (q (w 0x239647284a493af 0x55a4ecc6bd02ad 0x37414d49db8ca2 0x277e01281f093bb) (w 0xa624f0c0d90531 0x17c40ab49e393be 0x279e20e850e93cb 0x10fa4f4c4190a1d)))) (q (q (q (w 0x237417749eb86ea 0x27be226847a93db 0x7ba4f8c2410529 0xe724f9c1870302) (w 0x1f0414c49f58766 0x8e44f849f78346 0xdd41be867a93e3 0x106420d85da93f3)) (q (w 0x27f606c864c93f7 0x11224ffc7c50215 0x14ba500c5150ab6 0x37414c4a0381b2) (w 0x172c21386a0940b 0x9c14c4a0793f6 0x1f3a504c0d9020e 0x33c3a94a0b8052))) (q (q (w 0x283e3e885f4941b 0x1e2a508c37d1115 0x281c3c6478b89b6 0x1aa44e186aa8f1b) (w 0x284e287867e9387 0x17d250ac50f0d39 0x2641eb4a178952 0x286e02781f09433)) (q (w 0x287e1068a1d835a 0xa5414d81d113bd 0xbfc00380109443 0x1c28c8148800f) (w 0x1e03280670376 0x6ee1c282cd070d 0x6044f9802703e5 0x240084385830e))))))) (q (q (q (q (q (q (w 0x19c220835f05fe 0xbc4462400986ea 0xbfe20c85ea8023 0xe1e18783030de1) (w 0xcbc465844d12d1 0x11ea452c32f114a 0x3ec2de4969891a 0x12ec2bb81d903ae)) (q (w 0xe72511c5fb094e 0x23942f64a258662 0xd7c1bb85f691cb 0x272e03885811396) (w 0x17dc2f382db11c9 0x2396452844d0356 0x64c0d984b50bc5 0x239444a84bb068e))) (q (q (w 0x12d62fd844d042e 0x177c0bf81831395 0x6c401089e50f22 0x28922efc5e7039e) (w 0x12941a382d905d6 0x12d42b484d90be2 0xb6c2ef48e5889a 0xbc46587b5114a)) (q (w 0x6ac4f2848d08f6 0x12d426a84e111ca 0x221c4f244b5889a 0x6140d881ab131e) (w 0x12d4378844d0902 0xb64489873a8bbf 0xd1c25a86f10916 0x22962f8844d0bbe)))) (q (q (q (w 0x88c2f1802d1445 0xe641db85eb114a 0x137c2ab856909a6 0x1bc42f8848b05b2) (w 0x12941a384a1096a 0x8a225ac44d0bbe 0x12422efc23f099e 0x106c3ff46f18616)) (q (w 0x229618c86ce8fff 0x23961ea83050fd5 0x272e2dc83e30d59 0x422511c02703dd) (w 0x6c438f4a2580b2 0x288e51181f28e3f 0x17cc513c4b50bf1 0x62c0c281f29453))) (q (q (w 0x28ae10484c0830b 0x1e32516c0590f05 0x582517c413081a 0x157c293851f0006) (w 0x115c0bb84890aba 0x157618380188007 0x1c542c0812d0bd9 0x20960d788248e2b)) (q (w 0x128a41ec1111079 0x30c1424a318696 0x2fa51ac2a71467 0x12c3174a378106) (w 0xa8c09282be9473 0x28f61e789569477 0x2232454c3bd1151 0x117422a488d88be))))) (q (q (q (q (w 0x15b622d856c88ab 0x57a51fc1251099 0xfbc48f415f827e 0x29060e28734923f) (w 0x1672521c32b12ed 0x7c2522c67f06ea 0x118444a4a478362 0xbc3824a4988ba)) (q (w 0x293601589de9497 0x23f2527c02f06cd 0x13442284a5180b2 0x2956048810494a7) (w 0x19c22b1c5630911 0x114a52bc59106ee 0x87c12d4a59843e 0x12841a384ba94b7))) (q (q (w 0x27b64f6848094bb 0x104252fc32f0e09 0x6a530c45309a2 0x25412e4a638626) (w 0x299e25484be94cb 0x55a534c45d02ad 0xed42714a6b843a 0x29be0dc819c94db)) (q (w 0x1876248830b0c39 0x134a538c10d11fd 0x109c47f4a738736 0x29de156850e94eb) (w 0x29aa53cc33110a5 0x29ee14d82990566 0x29f6158821d0525 0xa5253fc3170945)))) (q (q (q (w 0xc0c3ed4a818446 0x138a3edc3d707b6 0x29f2271c223043a 0x129c25f4a7d81a6) (w 0x29740e984a09507 0x2a1e1018580950b 0x293a544c16904b5 0x59c5354a4f804e)) (q (w 0x1422545c25d04be 0x17d23c5c3fd0f16 0x29a225ac5f9096a 0x20ba546c27304ee) (w 0xbc3e748b7916e 0x19d40ab4a8f8056 0x2a4e06185ca9523 0x1a4a54ac04103c5))) (q (q (w 0x2a4a54bc6710632 0xc644104a938196 0x2a6e022867c9533 0x16f254ec4ed0d8d) (w 0x55a54fc0c70196 0x1acc0ab4aa18d4a 0x2a960cd86e49547 0xe6c3f287db0819)) (q (w 0xc1418786d6954f 0xc0418486d6861f 0x11c419688e49553 0xb6443985570dae) (w 0x10343f287cf061e 0x26040ef430f8736 0x1294529829a91cb 0x260642980df0366)))))) (q (q (q (q (q (w 0xaf2529c4f7105d 0xa0a555c269022a 0xd4c25d419f833e 0x11ac0bb848886a7) (w 0x9ec1398098955b 0x2ac602581e2955f 0x3dc079803d085d 0x13a4277868e807b)) (q (w 0x1bc0c4820e9567 0x88c26b418980e6 0xb7e16f835e956b 0x2ade0ec81d300e5) (w 0x42255cc41301f1 0x2af60488abb809a 0x15d255fc41f0a81 0x2a144f145758552))) (q (q (w 0xa741528649035e 0x172402988fc9583 0x4b409285e90b1a 0x163247ec10d023a) (w 0x47409685e9157a 0x2b0e47485c8957b 0x278a55ec10d1579 0x128452e8a8503ae)) (q (w 0x129c44a4ac5835e 0x2b260288368958f 0x43408e8a090bd1 0x192415d82c1053a) (w 0x33c3fa4acb8e32 0x13b43184acd8b92 0x4ac2d58abd159f 0x260255ec6910aaa)))) (q (q (q (w 0x1fb40a58a5d005e 0x2b4426f839c95a3 0x1e1c318882f1026 0x2af43248ac509da) (w 0x11942218acb04c6 0x2af634586910d06 0x14b4490822d033d 0xaf427281450ab6)) (q (w 0x2b0456288fd0c92 0x2af410082050c2e 0x110c30186850d16 0x51634686910d06) (w 0xa942aa84390a1d 0x119c25f419f8fa2 0x1a3434884a90873 0x8cc2b6452d828a))) (q (q (w 0x141c15e8423083e 0x150a2b6c4a90a1e 0x15b255ec423083e 0x12a432f84bd06f6) (w 0x15b6100861711fa 0xa9432481ad13c5 0x185c233856d053a 0x111429681f70402)) (q (w 0x1a343488683028a 0x6dc0c98a5c828b 0x14b60d081de88cf 0x141a2b6c423157d) (w 0x3343964abf958e 0x14540ca81de8e5b 0x1cb41328267049e 0x16ac30b85e90b92))))) (q (q (q (q (w 0x4ac47e811d024a 0x19245658555021a 0x111c2ad86030d0a 0x16320cac683028a) (w 0x4b409285e9159a 0x2b0a566c10d023a 0xafc561c29d055a 0x1a2c3418195159a)) (q (w 0x2b141008616832b 0x5a45114ad18d1a 0x2b5626288ac95a7 0x994318852302d2) (w 0x8ac47e82bd04c6 0x1a3410089210c2e 0x1a2430186850d06 0x17a439685c88a47))) (q (q (w 0xa9429145ab8b56 0x14fc0ca8ad10c92 0x110c34584470ab6 0x67c3414195828a) (w 0x1102223c195033f 0xdec3f7852385fa 0xaf41198921157a 0x1a0c47e850f0a0e)) (q (w 0x12a430186850cbe 0x111c29fc2010c2e 0x192415281950d1a 0x2b3429f82be888f) (w 0x158a396c6830d1a 0x1f4425f837b02f6 0x12a430186851596 0x784005816095a3)))) (q (q (q (w 0x23f415f400b83be 0x131c1198a0082c3 0xdec29184bc8467 0x99c4178630897b) (w 0x136c26382330d1e 0x51422186030d0a 0xaa41558ad08467 0x5143418161098f)) (q (w 0x141a0b0c1950d1a 0x65425482bd0466 0x5843418acd040a 0x96a119c68d088e) (w 0x1c940b48a6b09fa 0x11242748631110a 0x278c49081a30ab6 0x7dc119829d0552))) (q (q (w 0x180c343868502c2 0x1a340a286890886 0x131c15f4161888e 0x6540a28683159a) (w 0x58430b8201088e 0x4ac2d541458d1a 0x586086811d024a 0x14b20a2c1450d21)) (q (w 0xafa0cac1df08ce 0x1a0c47e86911582 0x111e4d287248467 0xaa415584870339) (w 0x12a415f84bf092e 0x119e0d68a20833b 0x111c34485550339 0x23f4119868b0952))))))))) (q (q (q (q (q (q (q (q (w 0x180c34286830d22 0x1a420cec1dd028a 0x9945374447833e 0x2b2c15f849704ce) (w 0x12a40a286030d0a 0x23f4119868b088e 0x18c40ee86830d22 0x111e18b88208467)) (q (w 0x10f20cec19d0465 0x15b42a0826f07ca 0xaac28981490a62 0xbec1bc817b0552) (w 0x12fc2608acb057e 0x58430186850cbe 0xeac21e42338d06 0x5242b685410a0a))) (q (q (w 0x13040bd8379098f 0xaa415584bd097e 0x5845638acb057e 0x180c342865f0d06) (w 0xcc07945238496 0x89411d823d019a 0x172455f84db09aa 0x474092858d0bd2)) (q (w 0xafc0868acd025a 0x16ae34186311566 0x93c28885290329 0xa941558acb04ce) (w 0x1a1434185ab0552 0x18c434586170c06 0x6560ce868b0a46 0x92c0ca84a90465)))) (q (q (q (w 0xde41bd84c6833b 0x1f4413382650556 0x19245668acb0e5a 0x1a1432f819f0d06) (w 0x6540cfc4a90c06 0x2a0cac19d0c62 0x1a42005c5110a4e 0x6c42924195832a)) (q (w 0x2acc2268688833b 0x5a40ce44c789da 0xafc5618648833b 0x1a0c34881610aaa) (w 0x5860ca868b098e 0x1a44254819f0465 0x6bc50d416182c2 0x14c08341958c92))) (q (q (w 0x8ce19f84b2833f 0x2542259c7b5148d 0x354198804f0066 0x106421386810b92) (w 0x142c253871e898f 0x16340fb82a5098e 0x1a0c348868b0412 0x6540b082010c2e)) (q (w 0x1634100861703ee 0x65634581610412 0x125c15482a514dd 0x1a1434884a90a7e) (w 0x81c10081450c06 0x1cf20a2c19502c2 0x1740f84161809e 0x131e25d8894832b))))) (q (q (q (q (w 0x2602291c3171035 0x35c3a845278662 0x5160a2868c8a7f 0x12c22c6c16512d1) (w 0x93414244b18a36 0x13642b4839c8b57 0x185e20987fc8ad3 0xd9a2d5c5ab0579)) (q (w 0x1552318c6e31356 0xa9447046838402 0x1cb622189628d0b 0x1cf638c824f03bd) (w 0x86a064c0c90a19 0xbec244421b808e 0x6f40e284c1097e 0x1064065878a837b))) (q (q (w 0x23f622689ec8ffb 0x12943da802b12ed 0x32c39c87fc92a3 0x147c2a783e88ffb) (w 0x7240e984a28a9f 0xa0c03c892292c7 0x11143ce4079850e 0x111609a80f88507)) (q (w 0x96a3cec41311fd 0x1ea491c23b0482 0x58c456407b845a 0x260602281e092d3) (w 0x29ea4d2c1ad11cd 0x98c3d649ab81a6 0xa6c0e582b68f5b 0xf1c1fe4a01852e)))) (q (q (q (w 0x1743e14a1b887a 0x29be20c85089443 0x1b2a55fc2ad0b8d 0xc4c00c4ac191fe) (w 0x162c1b985988627 0x123423f49f993f2 0x2b1e1de84e29587 0x2b2e27784eb0c75)) (q (w 0x68c566c20b03e1 0x28e651c85e095a3 0x7ca56bc8470b59 0x78256cc20d02c6) (w 0x80443a4adb8372 0x2b760ff898090eb 0x163a56fc3310945 0x17ea570c59d0832))) (q (q (w 0xab436942ff85fe 0x31434e4ae38bae 0x106c4114ae58bae 0x109421085429047) (w 0x10960658a1a8843 0x19fa456c1671159 0x15543504a1b8aaa 0x2628b800895cf)) (q (w 0x1414284833b1155 0x1a7c20d85d88677 0x22ae0d482988a2f 0x2ba615e870915c5) (w 0x2fa575c19303c1 0xb41aa4aed87ee 0x10ac04280f495df 0x2bce1278ab095e3)))))) (q (q (q (q (q (w 0x9d448d4af58582 0x9c410f8a649237 0x2be6019806e95ef 0x3e257dc18108f5) (w 0x4b42bf4aef95de 0x13a45144afd824a 0x10643644a2989da 0xacc15889e495ff)) (q (w 0x19e4254867a9603 0x171c1588a909607 0x1cfe39f8690960b 0x2b2e5658acf0d11) (w 0x1b1a567c41b11fd 0x1a263c3868909ce 0x2ea080c0cd0201 0x171a583c3f5010a))) (q (q (w 0x5457c4b09824a 0x2c360c1816c9617 0x2c3e36784190d35 0x2c4615a81d501e9) (w 0x218a4dfc9bf04bd 0x7240ab48638336 0x2c5627485e09627 0x139431d4b178bf2)) (q (w 0x2a743204b1989d2 0x2a1c2fb4a9d9632 0x195c0cd86ca950f 0x2c761b987d09637) (w 0x2c7e323804b0bc5 0x1b0a3d4c7a90cad 0x28a42f04b2189ca 0x2c8e09585b69453)))) (q (q (q (w 0x2c9608e812b0b41 0x2c9e2d284ed0b65 0x55a594c6b902ad 0x73c46545938b26) (w 0x109c33f4b2b926a 0x109c2eb4b2d8b8e 0xf8c3484b2f8da6 0x13ac34c4b318b76)) (q (w 0x13ac36446818d02 0x255c4474b338d22 0x2cde581867e966b 0x2ce633f8b030a15) (w 0x3cc07c83bf0111 0x2cf61be87d09677 0x2cfe1be82030fa1 0x23fa5a0c7910945))) (q (q (w 0xd140184b438832 0x196c06586a0968b 0x2d261a4842e968f 0x26be16c837f135d) (w 0x102a5a5c0510fa9 0xdd42cd4b4d81aa 0x1ac1aa43758cfa 0x196c0cd86ce969f)) (q (w 0x2d4e197884096a3 0x1b42456c14d1159 0x13943624b5591fe 0x19f25acc6d116af) (w 0xf625adc67709ca 0x2c843664b5d85da 0x2d8617686fe96bf 0x28d25b1c3d11001))))) (q (q (q (q (w 0x2cf42c04b65842e 0x2da627385e896cf 0x2dae36184eb0d15 0x2db62db83e30d19) (w 0x2dbe2bf837d0bad 0x1a323a2c0cd0e89 0x17225b8c6c509d6 0x19222e4c5d309d6)) (q (w 0x412324c5a707c6 0x16c3114b73819a 0x12dc1a58ab696eb 0x1342d14ab78972) (w 0x13404b81088b47 0x2de602d86fc96ef 0xe6c06d8781154d 0x2dee04b889c8f03))) (q (q (w 0x1b4039830d0035 0x2a6e54d859a861b 0xd4a531c18f14c5 0x117c18741d983b2) (w 0x5861058160861f 0x22da118c1310461 0x115c2b14353843a 0x12c622c84b08ac7)) (q (w 0x271a119c4590465 0x46437348b78232 0x6f60a381bc8dcf 0x134a003c141000d) (w 0x73c0ab4b7d889a 0x2dfe4fc843a839f 0x165a5c0c4a90d51 0x2e0e0cd8b1b0406)))) (q (q (q (w 0x17ac2c781130b59 0x196c28786548227 0x29760eb8a5c970b 0x297a5c3c4e50d91) (w 0x10c33e4b8980ba 0x121c24287349717 0x1cd61be8ae0890f 0x25a25c6ca110b0d)) (q (w 0x211c34e4969829a 0x2e461cd8408971f 0x1642149c0d30525 0x68c0ab49819302) (w 0x2e560b18a229727 0x2e5e1b6862313f1 0x188e1978b410c45 0x2a3c0f889df1415))) (q (q (w 0x291e0278a469417 0x1d40388033026d 0x2d0634185ba80eb 0x1e425ccc12b0b4d) (w 0x7c4251836703a6 0x2e6e0d8832f00ba 0x20aa222c0330889 0x14452f405380a6)) (q (w 0x2e7606a891c9057 0x42a5cfc25903e9 0x2bac14d4ba1809a 0x2e8e10b828895d7) (w 0x2e9606680910b3d 0x3ca5d3c1f713bd 0x4742de4ba9826a 0x4742f34bab824a))))))) (q (q (q (q (q (q (w 0x2ebe08e85f2975b 0x3ea5d8c01500dd 0xa7c2434bb3847a 0x121e15f84c30542) (w 0x29525dac3c101f5 0xec44364bb7825e 0xec64bd83a1059e 0x12ca5dcc05b0a5d)) (q (w 0x26f2259c1b1150a 0xbc2542c299005e 0x26d40f84bbb860e 0x2efe1518286977b) (w 0x2f0601680250e09 0x2f0e096812b0af9 0x2eaa5d2c12b1749 0x155c2174bc581a6))) (q (q (w 0x17c608e85f0978f 0xa125e4c2a50ff9 0x203237dc2bd0df6 0x21525e5c32b12ea) (w 0x6b414d4bcd81b6 0x286e50d8646979f 0x26f25e8c08901f5 0x36c3a849bd81be)) (q (w 0x2f4e14e82be8ea3 0x192a5eac201097d 0x3643af4bd7930e 0x102a5ecca030446) (w 0xcb44de440b8056 0x2f7618b857297b7 0x190c2c289870c55 0x24c0294bdf8c7e)))) (q (q (q (w 0x2f8e1cc875897c3 0x2f9608f81270afd 0x2f9e2cc81270b6d 0x196a4cec99d0dad) (w 0x170c32a865714ee 0x25660d6895897d3 0x2fae2cd89870cb1 0x143a5f6c2090b0d)) (q (w 0xcc45c84bef854a 0x2f4121808a97e3 0x1dec15d40b98172 0x169c08f85c28577) (w 0x18f43cc85c097e7 0xffc3504bf58c86 0xcca5fbc6cf0cfe 0x1dec15c4bf9868a))) (q (q (w 0x285650a869a8573 0x15fa5fbcbf707fa 0x16725fdc119021e 0x224c3574bfd8086) (w 0x2a5c41085ec9127 0x2eb43384bff8d52 0x300608e86a8975b 0x1642601c2a51671)) (q (w 0x4b42c54c05930e 0x2fbc3544c078ce2 0x4b42cb4c098d56 0x30365ff86929817) (w 0x17aa54cca990bed 0x30042fa45eb823a 0x2dce0498b729803 0x4ac5934c0f821a))))) (q (q (q (q (w 0x304e1528a149823 0x1a7260acc030cfd 0x4042c34a999532 0x2e665cc812d0126) (w 0x10ba60bc11d11fd 0x2dca60cc2cd059e 0x302c3544c1b825e 0x164260ec2311817)) (q (w 0x2f0e5e185af024e 0x2dcc5e14c1f8462 0x29525b9c231021a 0x1b22610c12f019a) (w 0x224c2ce4c2389da 0x1782449c6af148a 0x1a4a522c5f309da 0xd3c5e34c258bd6))) (q (q (w 0xf5a432c865089a 0x13b431948c19182 0x1aa460e88fe978f 0x15ba1ffc3ff0d96) (w 0x1c8c2aa894502f2 0x1424257843d0756 0x1ca459143ab8a16 0x182435b83ab021a)) (q (w 0xeae262850f0d56 0x165c257c05910cd 0x1ca610082090166 0x15540958c0f0b69) (w 0xeac36586a90e52 0xeae60183ff0182 0x143c54c43ff854a 0x1b2c60b85f48e53)))) (q (q (q (w 0x303460a87298e52 0x10cc43282a507fe 0x13b431743ff8826 0x13b431e48678cee) (w 0x1b742aa4c0f8d86 0x15541048594982b 0x1ef260ec10d0262 0x13b43628c1d1106)) (q (w 0x104c1d583ad0946 0x10bc1a2834f0716 0x306443887eb0766 0xeae15283ff0866) (w 0x1ef63388bc90bcd 0x2992394c7291819 0x2c9447f4a6584f2 0x28a42fb85ed14ca))) (q (q (w 0xd1424f84d110fe 0xe2c1d9842f069e 0xffc20987290fd6 0xa941d587bd1832) (w 0xffe50b85f68757 0x1ca636284ed0c7d 0x304a3dec4ed0b09 0x285e1d5841310ca)) (q (w 0x17ac4c9809310d9 0x306450b8413087e 0x1a74337869306e6 0x21fc2fd43ab8756) (w 0x1abc538867e8bd7 0x40c04985ba90db 0x224c47f804d0256 0x20842fd80cd10da)))))) (q (q (q (q (q (w 0x1abc43286cf0632 0x1a8433f84130866 0x190a436c3ab0da6 0x17ac364887109da) (w 0x104c60c87eb0716 0xeae43683ab0d42 0x1aa22f5cb810d55 0x2c8a436c6ab0a1e)) (q (w 0x1b2a438c43d0a1e 0xa9460488711102 0x104c43283f31806 0x40a438c3ab07ba) (w 0x21ac2d44103809a 0x2ddc60848818ce2 0x104c21e810d1786 0x3024449c3f307ba))) (q (q (w 0x264e20983ab10e2 0x285e2d6886b0d25 0x2ffc514cb250879 0x264c50b841307ba) (w 0xeac1f983dd0826 0x285e34180b29327 0xfcc3558c1f125a 0x14bc0748108925b)) (q (w 0x224c49640e9812e 0xd1443889930866 0xeac1dc842f069e 0x80438f80b290e3) (w 0x4542aa81f70d56 0x10bc1a785ed0b5e 0x21c451483f30772 0xf7420983f31326)))) (q (q (q (w 0xdcc34e471f8756 0x64c37248718cde 0x24b654c86ca9127 0x16ea4c9cbc70d31) (w 0xf7420983f310d6 0xeae1d5871f0d5e 0x1c7e2f381190b15 0x11740a7845f1201)) (q (w 0x173408785ec90d7 0x13b431a49019756 0x2a661b98b2294e3 0x303c43388bd09a5) (w 0x2afc33f48bd889e 0x196c2b88656957f 0x7825c0c6470caa 0x190a5ffc9cd0f96))) (q (q (w 0x9a431f4c039846 0x1640184c098b6e 0x2e4e1108b92981b 0xa5a609c9eb0b01) (w 0x178a5c9c2991726 0x2e66326811d1732 0x283650680ed1349 0x13e2538ca710d4d)) (q (w 0x33c3cf44f9947a 0x28f61b986ca8f3f 0x11242ad89210fa1 0x143c1b982a9103a) (w 0x196c32b864d0632 0x17fc32386550c9e 0xa7459c4c1d88ca 0x131460e89a51847))))) (q (q (q (q (w 0x15c43554c278826 0x1662614c6af0d52 0x23fc2fb8837143e 0x287c18c8ac0943f) (w 0x9f400980be943f 0x287c38a8b251583 0xacc0768a691852 0x104c30889a501de)) (q (w 0x2f3a506ca0d0886 0x13444d28a1f81d6 0x30ac5068c269857 0x283620984c5183a) (w 0x24ea606c0cf1819 0x264592820d13f2 0x30340ab8c2912ba 0x22044d282b30516))) (q (q (w 0x242c27a835109ae 0x110c50683dd07e6 0x3074615861108ba 0x23c2440c413098a) (w 0x220455a816909ee 0x104c2628c1d1856 0x19e458184969103 0x594561493b8cfe)) (q (w 0xacc2c6815682cb 0x256c21782d5134a 0x104c60e88810aae 0x10cc5fc83ab098a) (w 0xa640c9893a9103 0x257613187089277 0x8c408687cb0581 0x98c13e8a191676)))) (q (q (q (w 0x1d7401084cd0a02 0x2cc3088a6901a6 0x11c42bd88e70352 0x22042218b8107aa) (w 0x26a2473c3ab0866 0x19ec31785a90256 0x10f46144a0d8ce2 0x110c0698b3b021a)) (q (w 0xc6451e4ab587ba 0x21d251ec36106be 0x2ad45064ac387fe 0x1844209857b0166) (w 0x1174485835107e6 0x22042218b8111ce 0x220a473c3ab0866 0x1aba14bc2970826))) (q (q (w 0x134414b45eb8bd6 0x110c5c088e70716 0xb6c51e42978756 0x9c14d84d107aa) (w 0x110c6148107007e 0x9c0c48bfe9107 0x10bc14d83490326 0x2e0450c83b309a2)) (q (w 0x239e22180b30756 0x4c3e589cd15d5 0x9f428080bf099a 0x1234059888311ce) (w 0x110c1d58b811672 0x59c12d48838826 0x220c473c223151a 0x220e1d584431702)))))))) (q (q (q (q (q (q (q (w 0x30a4514823116fd 0x220c1ee83f3141a 0x3bc07880eb053a 0x29a447380b301da) (w 0x2e0414b82b30562 0x104c1d584330886 0x80458e42979102 0x195c32680b31107)) (q (w 0x239e32386550cb6 0x156c0ab81730ae9 0xa6449d84490352 0x19cc23284c501a6) (w 0x256c287867f0c02 0x308c33d86790cfe 0x27e446344498826 0xa643e581931302))) (q (q (w 0x2cc0678a090262 0x260409a81888ab7 0x2640c980270352 0x1aac10080d30532) (w 0x1aa418c88c10166 0x133c57d85008ce7 0x304a460c48d1432 0x20443e587151562)) (q (w 0x11ec0ac817f0306 0x9c0d48157091a 0xb5420980d30532 0xd242ad867312b6) (w 0x104c473844906a2 0x239c2bd80b305aa 0x27e45e1843e8ab7 0x19ce3cf82311386)))) (q (q (q (w 0x16642cb850f0b39 0x64c0138add0312 0x230456080609023 0x55c408829b0062) (w 0xa7433980b312b6 0x22140ab46738566 0x3b4159895b0ce6 0x11242ad80eb01de)) (q (w 0x239c1a8834905aa 0x258438440ef8826 0x43421e84498d56 0x2cc4ad80d31676) (w 0x156e1f9857b07ba 0x17b42d781150891 0x104c2ad44499452 0x123423e455b86a2))) (q (q (w 0xf4411881570f96 0x256c0838105007e 0xf7405984490166 0x13e4409444987e6) (w 0xacc07684490446 0x239c077855b01d6 0xa5c2ab842f05aa 0x10cc1d584131102)) (q (w 0xa7450a40eb97f2 0x21d430c40ef934a 0x1a74254869301de 0x19bc350864b0d36) (w 0x10cc1d5841301d6 0x3be276862a81d7 0x178a074c05901d1 0x239c07780e9182e))))) (q (q (q (q (w 0x193432b86470826 0x212c45e40e98ca6 0x303c60187290952 0x15ea077c41301d6) (w 0x2ce214bc223143e 0xa74076829b1022 0x1fb42bd814b01a6 0x2cc111841314a6)) (q (w 0x3a4077844f052e 0xd441a483ab0866 0x3ac2278557085e 0x10cc14b8bc681d3) (w 0xeac074864b0d32 0x21d434940eb81d6 0x186435084a90cde 0x3a434d869d01d6))) (q (q (w 0x7dc14e89e281d3 0xee43f540eb857a 0xb5c21740ef8766 0x57431f429785aa) (w 0x23fc32b42d58d8a 0x104c323864d1732 0x128c0d984330756 0x3bc217834f068a)) (q (w 0x3a607488651832 0xb5e2de81230b01 0x19c2075c0eb0581 0x49435543519612) (w 0x4742f043ab8bae 0x34c07943b98c6a 0x11f609288fe8893 0x4216bcbfb05ad)))) (q (q (q (w 0x2ca008c0e901de 0x107443040ef83e2 0x15e431744f98632 0x170431986430c7a) (w 0x15e60f980b28ab7 0x158a30cca93050d 0x19ce26184c1038a 0x7c2408c31f0e6d)) (q (w 0xa401784c303ee 0x114c4448483131e 0xcbc3b8836d0da2 0x92c54e8ab305da) (w 0xe8404c88289097 0x2312432c3eb07e6 0x16c02888650f26 0x212c3ea873705da))) (q (q (w 0x2acc48f824b153a 0x205c10189648f27 0x267c2298bcb0da2 0x943c9859b0c4e) (w 0x1f5401f8b4b12aa 0x1af4176884b0e6e 0x1e4e1258a9d1566 0x212e1008af30e11)) (q (w 0x8242ec81350b35 0x1b4408682c10f2e 0x144c00448658daa 0x10c10482bf0556) (w 0x220647b85d88013 0x99c004859b026a 0x182c35d886504ca 0xdcc36a810d0142)))))) (q (q (q (q (q (w 0x1e4c33e86d10d5a 0x17e4097888090cb 0x1b4436a837310ca 0x1e4c33e810d0d5a) (w 0xab43cf85d890cb 0x22062aa82bf0cb2 0x2aca45ecab30412 0x14c05948819102)) (q (w 0x22f42cd88810402 0x14e3688ab30126 0x176434f83950fb1 0x10fc20984270832) (w 0x1b441b982eb0d7a 0x19f41258a9d1566 0xfcc1eb83d90f26 0xa4c32c47d99566))) (q (q (w 0xa7415682a50bb2 0x196401c84488527 0xa7415682a50bb2 0x9f40568157057a) (w 0x219435e826304f6 0x269432c40ad8fb2 0xa7415682a50bb2 0x166c13380088893)) (q (w 0x1aec0798033057a 0x112443280a10c16 0x2c5c368884b0166 0x92c3c9867d00a6) (w 0x220601980f48013 0x1404245801911f2 0x222c34f8009048e 0x2a7436883730d7a)))) (q (q (q (w 0x5343c9867d0496 0x219451b80830456 0x2655983f3015a 0x6621f84190d3d) (w 0x1b441b9800901aa 0x19f2004c7930cfa 0x19f2056c79314ea 0x55a45ec79316aa)) (q (w 0x1b4460c20b041a 0xcc02780f50156 0x231c49f859a918f 0x104c20c869f01aa) (w 0x2b42ec8009117a 0x1b4442580b30892 0x1e4c33e86bd0fb2 0x92c0298b1710ca))) (q (q (w 0x249a004c6d50d5a 0x24c44e4053853a 0x11264328ab3015b 0x2c5c3ecc11d0d59) (w 0x2612580090892 0x11261f283e70a85 0x1122432c7230cb1 0x110447f8575066e)) (q (w 0xb04103835d1556 0x112245ec26906e6 0x110447f8575119e 0x2c9410383731556) (w 0x16e435686d10daa 0x1aec335860b0012 0x92c58b87930cfa 0x22f413483590582))))) (q (q (q (q (w 0x1ab436886d5164a 0x19ac30580090b72 0x2c5c3c9867d0d76 0x151c00648bd8496) (w 0xf941f384230a3e 0xdcc45e844111fe 0x1ab436886d5164a 0x13bc276866b0d76)) (q (w 0x242dc87930cfa 0x344477800c917b 0x147c2ec869f0a8e 0x104c21384230832) (w 0x110447f83e507ce 0x13bc276866b0d76 0xdcc45e80090b72 0x1ab436a87930cfa))) (q (q (w 0x151e21a86ac801b 0x16e4006812b0d59 0x2ca004c6d10012 0x1e4e0fb800d95a6) (w 0x22f60fb82030019 0x1e4e15f89270f25 0x7140ba822f0e85 0x12fc0f182bf0582)) (q (w 0x155436a48c78402 0xb0409385b891cf 0x24320826304f2 0x2a6c0f148ef8412) (w 0x97c4c581590c4e 0x24320820911de 0xab436a48ef8b36 0x288c059493b8bb2)))) (q (q (q (w 0x12c3b5867c92c3 0x106436a476b807e 0x46c356843f1303 0x278e35686d106fa) (w 0x10fc19f817d0e55 0x46c26084c300ce 0xcb44c6411b86fa 0x1e541cf88170712)) (q (w 0xac5c586891162 0x10405981690eea 0x278c34f811b007e 0x19ac35d859b117a) (w 0x2432086d10d5a 0x6c4229411b8d12 0x2cc0b4877513da 0x24320867d0096))) (q (q (w 0x240447b417d8d12 0x25dc06a86d50bb2 0x22c41b686ad0d7a 0x2604356472b865a) (w 0x260642f86ac917b 0x4744c0887d06cd 0xf1c395869f117a 0x1962395c5f90d5a)) (q (w 0x834535887d91ce 0x2b4c12d81f70416 0x24320827902d2 0xde433948bd8d7a) (w 0x1c240bb8003045e 0x189c10081e3118e 0x182c35d8793117a 0x190435687d90da2))))))) (q (q (q (q (q (q (w 0x1cac0be40038012 0x17e408d8003007e 0xf7c1f183e109d6 0x272c1e286890d5a) (w 0x10fc19f84c08007 0x1544165811b86f2 0x19ac35d80a107d2 0x1ab42fc811d0006)) (q (w 0x2234536850082ef 0x15d436a417d84be 0x1c24493854304da 0x182c33586bb0236) (w 0x5dc2dc82cb8d5a 0x5de35685f9023a 0x10fa1f4c04b06bd 0x1b422a8c36f082e))) (q (q (w 0x8fc536417782ee 0x1302339c25d07ae 0x9ac136811b1482 0x1cae08e82c1057e) (w 0x1bb403380a30881 0x1742cd83750412 0x19e356803f009e 0x28e467846d0929)) (q (w 0x28c2248921090d 0x28e1b983e5087e 0x62234c4691065 0x1b8c1b686d512ea) (w 0x1af4051867d149e 0x1ab4305866b0d76 0xbc01586d10d8e 0x18a452740198456)))) (q (q (q (w 0x1b340d289d90032 0x7c40d686590362 0x1b440338a2302c6 0x2542dc86ad164a) (w 0x19045698689012e 0xdcc37940a38012 0x64051867d0457 0x69432c86cd13b2)) (q (w 0x58c0f881ad0362 0x1ab459280671446 0x25c2fc80950b72 0x243208ad30d12) (w 0xd0c1c140198da2 0x7c441d86d480cf 0x6412e82170cb2 0x28e3c180090c82))) (q (q (w 0x29ec2098a770bb1 0x1b544dc840f0d9a 0x2432086bd0762 0x11b6368868908a2) (w 0xa42368beb0da9 0x9c027805d004a 0x58c56986d10146 0x24320801904be)) (q (w 0x1d9a051c6ad023a 0x2622236c05f0fbe 0x17e423683b101b6 0x2b4c34480190146) (w 0x176200cc0090c82 0x14bc32c80cd1476 0x262c0f486891406 0x2432086ad04be))))) (q (q (q (q (w 0x1ac08340a383ee 0x16344f687dd042a 0x114c0e4802b005e 0x5a402c844b03ea) (w 0x190405180970d12 0x2bb2051c0190012 0x1de4375806900d6 0x8f446e809b042a)) (q (w 0x22b411484530faa 0x7240d681b1005e 0x1af40b4877504b6 0x28c00c80090c82) (w 0x187428041e980ba 0xdac11f83d1047b 0x6b401789690452 0x8fe02e825b03ea))) (q (q (w 0x7dc36a8293057d 0x1ab405185f9023a 0x8fc12c801903ce 0x2432081e90d12) (w 0x13c1ba86f283d3 0x27b422981b10eea 0x1a3c344800302d2 0x1ab42fc80090c82)) (q (w 0xf941f3872a847f 0x19ac35d83730456 0x17e400c81f70c16 0x2542dc867d0d5a) (w 0x190405181e9047e 0x21f20f4c6d10012 0x47400c81f7043a 0x97435680a30bf2)))) (q (q (q (w 0x8ae004864103d2 0x97411489a51275 0x8ac4ec82bf03a2 0x19040f4825f02c6) (w 0x47400c81f70012 0x6635680a30bf2 0x1242051c37306bd 0x23c00241e99366)) (q (w 0x68c42c8658800b 0x9cc4ec82630d5a 0x190413c85b904ee 0x8ae36a80190012) (w 0x16e4095826310c9 0x1ab4004864104f2 0x29ea11fc6d50032 0x3ac11f429381ae))) (q (q (w 0x9e42dc812b0456 0x1904356801904c6 0x61c4b440198012 0x25459282c081d7) (w 0x1ab40048641012e 0x11041f381768457 0x1b4416c8201074a 0x804368423f86fe)) (q (w 0x17e404885b886eb 0x24320811d0256 0x8c428b43a58d5a 0xdcc026867d1162) (w 0x110421e859b06da 0x272c1d286ad086a 0x17e404880970d1e 0x11b636880090c82)))))) (q (q (q (q (q (w 0x86c171838d0795 0xb8e02385450a82 0xaba1c6c17503bd 0x22c40cd869f107a) (w 0x12fc0ef85030db6 0x6f40a4817b02ea 0xb8c29a85610ace 0x182c33586bb007e)) (q (w 0x10f404688df0cfa 0xc220837906f6 0x8bc356846d01fe 0x189c10082bf0582) (w 0xaba0dec3a50032 0x15b421086db0336 0x14542998565097e 0x147428d85630292))) (q (q (w 0x78c0f081750372 0xb0415f822f037a 0x110421e837b06f2 0x1ab4305866b0d76) (w 0x11b407f8003074a 0x18a400c86270402 0x1a3c3c380030da2 0x11b407f83a50d5a)) (q (w 0xdb41c0823e837b 0x3fc1d286ad0d7a 0x19040de80950b72 0x189c025867d0012) (w 0x5da11fc46d0032 0x189c35683e707ca 0x10e424b41778032 0x292157c197095a)))) (q (q (q (w 0x1504007c00f0102 0x9b40a485190436 0xde415782c104d6 0x8040bb844106f6) (w 0x1ab4305866b0d76 0x18c07f83a5011a 0x1b3402380950b72 0x19040de823f10ee)) (q (w 0x189c025867d0012 0x1b1c368846d0032 0x64313823f0ed6 0x2522040c1bd08da) (w 0x1b52052c0a7046a 0xe94356843d083e 0x52456d82be814f 0x8d6135826d1292))) (q (q (w 0x8d411580a50579 0x64313860b0d76 0x19040de80950b72 0xe9404680810012) (w 0x15041bd86d08103 0x10f419c80a70102 0x1ab433586bb0882 0xdd40bb4081874a)) (q (w 0x6f404a85b90102 0x11b407f80090c82 0x1a040c0190c4e 0x1aec21a837d02ee) (w 0x8bc37280ff0d5a 0x7fc0f18175116e 0x2042cd80410dce 0x11b41d280190c4e))))) (q (q (q (q (w 0x23c13740078da2 0x1444289850d0a62 0x24305866b0d76 0x19040dc89be8103) (w 0x1c00c86270012 0x29622086ac811f 0x1c1ec82db07d1 0x189c001868f07ba)) (q (w 0x280a053c5f90032 0x1a24004864100b6 0x8ae2a386d0837b 0x2a2c32c89530da9) (w 0x190435e89cb04f2 0x6431386ad0012 0x2d743474235800e 0x8ac1ee8235047f))) (q (q (w 0x1c4d0422b800e 0x9e442b80090c82 0x2432080031396 0x10d41ee823f000e) (w 0x1c356822b02a2 0x23ba115c59b0da2 0x8ae368822b000e 0x21dc36684a90da9)) (q (w 0x5ec2b142358da2 0x23c11a84bf02f7 0x8043058263045e 0xdb411580190c4e) (w 0x2941b9867d06f6 0x29636886ad08ca 0x1c2211ac5030da9 0x1b4400c8627014a)))) (q (q (q (w 0x2e1c6800a814b 0x189c36880a5124d 0xf9416540a58032 0x227409985b907ce) (w 0x804053822b000e 0xdcc05280190c4e 0x272a053c6d10d5a 0x2d743478003105a)) (q (w 0x2941ee80a70cfa 0x268a001c0070456 0xf5c0be87d3043a 0x5dc0de89a2814b) (w 0xb9c05282790b72 0x2432083dd07b2 0x189c3688201000e 0x29e00186890032))) (q (q (w 0xf64173895d0149 0x6431380090c82 0xc34486d1000e 0xdec007854282ef) (w 0x52404085190882 0x56404788e50a2a 0x98c135826d04be 0x19ac35d82c1057e)) (q (w 0x1c00486410c16 0x16e43878047066a 0x189c3688201014e 0x5dc48586ad0032) (w 0x3e00186890d7a 0x176420d80db0d3d 0x10f421a859b0262 0x42405386d10d5a)))))))))) (q (q (w 0xfc00785f90a5e 0x1a2400380090c82 0x11ac25f400f8006 0x78c15f8235008f) (w 0x6431386d10402 0x29c21e80030d8e 0x292007c00f0d5a 0xfcc13c83d905ce)) (w 0x640048641001e 0x3e0018689000e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,133056410042400),(2,123615100178952994213257222),(3,16241582194),(4,16241279031),(5,16949685328359529442341665865445228578),(6,127005875372078),(7,133054799429664),(8,69521389070625237620080840),(12,16241778802),(30,539805937133561809179447034001),(35,508966138433372199),(41,103911432511520),(51,114912791191752),(58,62870636585526976587088008),(60,2312442300960211771139970346336296),(61,282280555164973319511150526504),(81,508960089508986894),(86,118208238706841),(89,1425454),(92,65289816399338940839149704),(100,117570471193471488694116358),(116,1094496220117393614),(117,8929061901823307538601),(119,96768432914478),(128,716158662683574417),(129,720663361889681553),(137,8043492068451037167649),(139,133055538471123),(141,508960089374588960),(148,932333094467485841),(161,12214255646),(162,1753174),(164,14905419600110310195234),(175,255045873673483133110347685906),(176,11745468561),(178,127006881996969),(189,31738066224965565326655522),(194,128104850071694),(196,62870562861605474578579596),(202,113811266068650),(206,1058472919918108847),(207,788217906391629969),(208,1342130966965354539),(221,14027440272),(223,9135411188751258165245873797788206449078548275226),(231,1067478468093370536),(236,1941645),(244,1049465171444301974),(264,11879694480),(265,7933050325029493137559),(269,122406174417886809864421391),(275,8929070911221921120426),(280,10671595665),(281,307042076882487431396084695084),(283,2535583483430102762485912124850242),(286,73752961471657618573820072),(297,14647165200672710262850),(321,4612203994514123972650),(329,68916852234211894783967389),(331,15369740506),(348,702593981221306400),(349,85765866848304),(362,1035927977369919527),(363,86871888756769),(367,463918595744325646),(370,12027736550504451858438),(383,981871586695684126),(390,53198934889711963091353740),(391,1094502817254269082),(393,128104380104841),(397,1486246156383649867),(398,1486246157188956235),(413,20771540470983943131799324541116284994),(414,100066229706806),(419,129207784546474),(424,113260167282721),(425,8966135536155247419546),(450,12416573609),(451,1094503917571219657),(456,517964540790104138),(469,10469900321),(470,12215115830),(472,8929260079450915717270),(476,100066161770529),(477,1094503917571219669),(481,73752592532275843088703636),(500,360331405596942367),(504,1026940026482163865),(507,125358889861273),(511,1053929182612791326),(517,990912328639266987),(530,29319845736439718850330655),(532,2515266406971510306941989988876316),(537,14832844956),(538,508960090112655377),(546,8117414155484147163281),(547,914281307998478367),(548,123314123386405014953541657),(549,129204361674911),(551,15705358563),(552,16242229475),(553,16242262243),(554,133056746512539),(563,102816284008621),(564,4169450606049473716295),(574,508960090381475869),(580,1621353597059530792),(584,128108541313192),(589,481939041164943407),(590,8560329705974331457736),(599,788217356501598353),(600,277331515939561726010775109666),(601,15772434607),(602,1040418382992457758),(603,15906717900),(604,15906717868),(605,15906472108),(606,508966138030923808),(611,129207784538284),(622,1675403390463148084),(625,1103498469489172659),(632,1837531326975754294),(636,4612167953620597694493),(646,1751936541212688390),(647,563012083009683516),(648,14315123789751604543522),(650,15089887040847405711394),(653,14647165183078376472610),(654,14794739135668052885538),(655,14499591248083033849922),(656,1801502529956790326),(657,914292853273387022),(658,113811198918822),(659,129208053096635),(660,3186987),(662,90068884532268669761585190),(663,968374535870169230),(667,102266997989527),(668,14315123807345938333762),(669,3187015),(670,1062978718636040394),(671,990912328437817501),(673,15052993570294320398402),(676,481935743771099215),(677,3187019),(679,247614909629780805311978291224),(680,436899196936232992),(681,120960977551517),(682,68723436552224),(683,133605831188693),(684,1058459725644046478),(685,70730204155713533350690847),(686,109412682432649),(692,1094498968896454834),(694,122408351372412926619615298),(695,289712427268365146958739079202),(696,4612194984015730270287),(697,1022385842474016842),(698,15089999657227509891106),(699,563009333156601885),(700,96768164479022),(701,133603280773303),(705,1058460275534569670),(710,127008761045161),(713,810742502202146832),(721,111611168940177),(725,270248416926498842),(735,113813011087515),(740,126458199769116),(751,134704335896755),(757,15704367200),(760,125904685375521),(776,133604757168309),(778,127008761307337),(779,134705006485564),(780,8043483010668542902303),(781,1067478470241165512),(782,1049465170907709608),(783,113812742340767),(784,118211393167510),(785,1058459723429658766),(786,103916332564659),(788,114905475383328),(792,995409330659524750),(804,7896044216647773003834),(825,74055635648423441735278742),(832,126458468679770),(833,563012079788089376),(834,101713214660640),(836,16242229462),(875,1094495120471548102),(876,783705507583754289),(878,11678122033),(879,508960089509019718),(880,125359158403281),(881,113813011112078),(882,216198623455862801),(883,30789479948305),(884,1026942225236975816),(885,932357836364963985),(886,62126165327889),(887,837722313356206107),(888,128108541386920),(889,53332220182559),(890,1035907085978312785),(891,711647912471961630),(892,1058466873409683663),(893,6752183903911109984282),(894,8523422700980246069390),(895,8412692695292820635790),(896,1026937277300465809),(897,584376615431939793531317059724),(898,1035945575932575886),(899,1058448728514674830),(900,62126165450784),(901,981870488190722141),(902,85769423659067),(904,120960977592518),(905,481917598943272974),(906,10604380193),(907,8043712770668483002454),(908,68723436617776),(909,62125561430054),(910,1026941125456511118),(911,927828394321231905),(912,102266998014131),(913,68723436617760),(914,1044962122311065775),(915,968361891486441614),(916,15436529776),(918,1022376496222134319),(919,932341340871843994),(920,1026924631440031901),(921,86322065391674),(922,8043428996612623147089),(923,1040449725382910154),(924,98410317701146),(925,117659959279646),(926,4611951761045194137642),(927,14362787964),(928,1040432131183337622),(929,247605237042488134778759692312),(930,113810192195741),(931,113812004143263),(932,932341891634380959),(933,6899902026671154905142),(934,98967590600828),(935,96218677297307),(936,120960977592479),(937,96218006151322),(938,133606032556210),(939,16309330098),(940,14765744338),(941,103366643826843),(942,12617998514),(943,102816283836559),(944,102816283885727),(945,96217939001494),(946,102816082550934),(947,932341340804694166),(948,1094504467595583658),(950,968388282987126926),(951,14832607381),(952,13960339654),(953,1044962120432017583),(954,1040432130981970062),(955,1040443126635159694),(956,7896143326083057901743),(957,10469482555),(958,1035930179346415677),(959,116560246309013),(960,1094495120403980438),(962,113812004274351),(964,8486340030308973068315),(965,73448811145479500027363354),(966,14631010397),(967,129206173802669),(968,15906513068),(969,1040432126820319264),(970,14295900304),(971,68723235094557),(972,4612167936026263920666),(973,792727553399988360),(974,995357646566055968),(975,968376734893449369),(976,508966138030710801),(977,102816753819802),(978,563009333223710749),(979,481917598876090382),(980,837748699420827695),(981,121510196510876),(982,12416589856),(983,9003105606939157643476),(984,15772434587),(985,1058466322848465038),(986,15772434575),(987,32439351377949),(988,1058448728581857422),(989,130299711848496),(990,100065222647824),(991,463901001410535438),(992,103915594293390),(993,96218677321870),(994,96218408771726),(995,1058466323049865370),(996,120960977551519),(997,9664077871),(998,972895730905194646),(999,1094495120404332698),(1000,563012083009585200),(1001,1035928531555958934),(1002,1040449725315760270),(1003,13960339611),(1005,8412710711340798935190),(1008,111612242813070),(1009,99517681959056),(1010,120410617782426),(1011,120410416423054),(1012,133605428519127),(1013,8486475169637500305608),(1014,73450729886136926427529384),(1015,563012083009781840),(1016,64987400589598832329089183),(1017,126456253759655),(1018,87971601793169),(1019,1094477526070509718),(1020,508932598966394894),(1021,1094477526070542490),(1022,73446855664506345412321311),(1023,436899197137412125),(1024,119311374598343),(1025,113812742299790),(1026,1094495120471548054),(1027,68727262117917),(1028,1094498968963555482),(1029,32438814507037),(1030,1058466322915647686),(1031,6715263390866586460175),(1032,8523382168583667310797),(1033,1094498968359362743),(1034,562999985160208415),(1035,127007620407462),(1036,986391685037965471),(1037,508960089509019662),(1038,563012083009732682),(1039,62871485144761566481203340),(1040,414381198463688735),(1041,3948040130970779901981),(1042,1103511113872875695),(1043,515043509127709532471063355532),(1044,1040449725517127830),(1045,1058472370632253585),(1047,1099011914909311159),(1048,508966138433773641),(1049,508966138500882511),(1050,129207784571087),(1051,436892599530545169),(1052,102815746965565),(1054,436899197539835933),(1055,8966104026902922125513),(1056,113813011087505),(1057,7453250304037310570638),(1058,1094503914618151066),(1059,563003285842886688),(1060,126455716888743),(1061,4169319975268645077023),(1062,563003285641101341),(1063,1094503917571203273),(1064,9039999095634050605222),(1065,120410617757883),(1066,113810125045910),(1069,563003285842837578),(1070,113813011087519),(1071,114905475416096),(1072,414381198463688733),(1073,3948013091778883608607),(1075,126457663111246),(1076,87421510336545),(1077,127008962429102),(1078,1053911038724636732),(1079,53332421574685),(1080,981897974974726225),(1081,1026942225639629000),(1082,508966138030972975),(1083,129206576603281),(1084,128108541313201),(1085,8486331036855090659496),(1087,414381199000559647),(1088,8117288054694580748433),(1089,4612194984015663063087),(1090,127008761110697),(1091,133605830877365),(1092,1044962122311327951),(1093,563003285842821152),(1094,128108541313191),(1095,133604757135541),(1096,360331405865246737),(1097,770141927713792017),(1098,15839617250),(1099,121502545084448),(1100,1040450275608510671),(1101,65289927304959721206308938),(1103,65289927075298683755561039),(1104,30239791251481),(1105,129207784677578),(1106,1053910488633172043),(1107,1058470171944542412),(1108,134706416558269),(1109,103366643785882),(1111,1026942225304133832),(1113,481935193277063238),(1114,101713214439453),(1115,32988503203857),(1116,544757697290793403921059741836),(1117,1103511116020621519),(1119,972895731106177177),(1120,1026919682966675601),(1121,118761684885575),(1122,8929206035155875692742),(1124,127008761372873),(1125,1094504467595583690),(1126,972895730301067417),(1128,129207382007965),(1129,1094495120404332701),(1130,129207382007967),(1131,129207382007995),(1132,129207784521915),(1133,824246703410585742),(1135,508960090113040416),(1136,12415631392),(1137,1089973926376063130),(1140,129205234262173),(1141,127558852821063),(1142,73753441105024531137265723),(1144,1094477526137757862),(1145,534854176828936409132123234440),(1146,481935193277063182),(1147,563003285104230429),(1148,1026942225773822109),(1149,262473513392659557448776220706),(1150,8966176092743230144678),(1151,508960090381475872),(1152,10604478497),(1153,87971601793039),(1154,1089973376687325334),(1155,119303521828896),(1156,1094478076094898330),(1157,125358889951436),(1158,127008023060630),(1159,932333094467453073),(1160,133605831123154),(1161,133605831139541),(1162,1040449725382910150),(1163,128100688592944),(1164,127008023118031),(1165,65288746528717261354746001),(1166,8412701696994047139994),(1167,1089990971021189321),(1168,15089945614031377539106),(1169,103916131229862),(1170,9003056061295472607383),(1171,62126433886240),(1172,819708464737247286),(1173,8043600124601765904416),(1174,70730203939502264035172411),(1175,103366643802266),(1176,819708463931842614),(1177,927841585306673206),(1178,1094503917571096746),(1179,3579060207453001220110),(1180,123615100291544634567647238),(1182,1058448728716075162),(1183,62126433763345),(1184,436896997979717657),(1185,129205167079578),(1186,68725651185696),(1187,32988905865241),(1189,32988570312733),(1190,102816485294234),(1191,129206576603334),(1192,8670996659618042208458),(1193,563003283695067153),(1194,113813011087535),(1195,119861331804371),(1196,1035930730847658126),(1197,133605830910133),(1198,101712409255968),(1199,8523422699330979070151),(1200,11812519982),(1201,129206173704365),(1202,91812442529806),(1203,563012083009724433),(1204,8929061902373466005673),(1205,94015425626186),(1206,121509928083611),(1207,8523287566047081267248),(1208,103915862720668),(1209,103915862761628),(1210,8412701700842472407194),(1211,8412701699742960402574),(1212,1094498968359354550),(1213,1035946125889749142),(1214,1094498968963571890),(1215,1094498968963571893),(1217,8966135553749580988598),(1218,1089973926376104090),(1219,563012079787966481),(1220,968374536943952026),(1221,1040432681274695830),(1223,1040455772025569454),(1224,53330005327897),(1225,126458468417626),(1226,32438814482449),(1227,6442852399),(1228,15906611372),(1229,1040455773166624934),(1230,601708682971479263127449272524),(1231,8523413693780991590574),(1233,8929260061856581927062),(1234,103366643802269),(1235,11031603344631304355874),(1236,508936997617008665),(1237,8412557571358597644445),(1238,125908511481958),(1239,8412670174545434517646),(1240,1044962121573064870),(1241,128107534688406),(1242,97315168149536),(1243,9003047054645235482792),(1244,1058470169796755610),(1245,1040450275608436886),(1246,1089991520709853371),(1248,133055739773139),(1249,128649303654460),(1250,1035927976296177703),(1251,32988503212049),(1252,128108541427911),(1254,927828394320977935),(1255,981897974370648096),(1256,85770296361021),(1257,837756402579406875),(1258,119861130215514),(1259,134154445988024),(1261,837768498281513018),(1262,986391134678106271),(1263,96768768688283),(1264,103366643761311),(1266,810742502202261534),(1267,4612194984015260254237),(1268,4612194984015663161404),(1269,436899746691678225),(1270,1040455773099507878),(1271,1094503917638443174),(1272,102816753819818),(1273,101716571013289),(1274,121510666354899),(1275,842269349196808334),(1276,113259362132049),(1277,85768417288283),(1278,87421577068602),(1279,788221204926480526),(1280,842272098311438490),(1282,986391685037899935),(1283,119857237205085),(1285,1094495120404119727),(1287,70727990181595180136005662),(1288,4612194978517701885969),(1289,7600567523956274872380),(1290,8634058079940488413244),(1291,783695062222987296),(1293,927843783054589984),(1294,102816149790865),(1296,113811198918825),(1297,11812593830),(1298,96218006151318),(1299,1058472916629209118),(1301,62129655382033),(1302,102816149790879),(1303,115459191160925),(1304,1058460825156141226),(1305,270248416590946333),(1306,562982392370028573),(1307,65288783476248604570755208),(1308,7600878300365559554063),(1309,53330273763357),(1310,8633513125693006331918),(1311,68725987016733),(1313,8670996655768945770638),(1314,126456052301854),(1315,129204428857489),(1316,1925349),(1317,1035945575932321934),(1318,11812593819),(1319,13960339627),(1320,96218006151325),(1321,1094498966815842487),(1322,824246703410593945),(1323,927820695659610193),(1324,1053967119656853683),(1325,1094475876803190950),(1326,1067482319471222954),(1327,1058472370632253582),(1328,8634098664021563957402),(1329,15637610633),(1330,118209782366361),(1331,563012083009781808),(1332,124806650757288),(1333,8412557571359201657000),(1334,134706416476340),(1335,563013731606028348),(1336,15436529760),(1337,1099011914909573335),(1338,4612194978516896579613),(1339,563012083009683485),(1340,129207314825403),(1341,68915671624569631903293594),(1342,842273747780321437),(1343,129758144053323),(1344,1094478076094898346),(1345,130299712045104),(1346,8929210537654179291290),(1347,711647909250457630),(1348,1040432681274720431),(1349,69823878640316744065187990),(1350,124806986391724),(1351,133605361377451),(1352,927840490828922958),(1353,981870484633411611),(1354,216198623187427345),(1355,981897975645864011),(1356,684600475110727713),(1359,711654509138894875),(1360,98967590600800),(1361,1035926881885814886),(1362,3947868970543292342289),(1363,8966144560948835467414),(1364,1094495120404390089),(1365,32989040074777),(1366,197919140020263),(1367,101716973568151),(1368,355810761995763743),(1371,1067481765285863566),(1372,6936696433977169379421),(1373,87971601760401),(1374,123315045737123898500644930),(1375,113260167282749),(1377,579403695567627725022087733278),(1378,129207784399023),(1379,1103503417291497651),(1380,114363102445713),(1381,15436791990),(1382,788225053955334286),(1383,4169401059855294529565),(1384,842269349196734606),(1385,127005875372207),(1386,6863017558368784269427),(1387,65892065542198983366279192),(1388,824254950418817166),(1391,129758144454826),(1392,981863890114289680),(1393,10469900349),(1394,981870488190181403),(1395,981834200749834272),(1396,85765665447968),(1399,584374197137547170308611612812),(1400,66196547657538609962229900),(1401,2914842299064660647967),(1402,2914833288017047978015),(1403,1094492919233421465),(1404,7674566196924947480712),(1406,85771571437601),(1407,1035883995898552411),(1408,6973711525362110013470),(1409,1053955570891857998),(1410,62266653421680964301078556),(1411,7859141725703172726934),(1413,62871558931740610635374734),(1414,126455515504777),(1415,1053962166686457949),(1416,544750745893543643508466991252),(1417,1026919682966642856),(1418,100066162270238),(1420,15436529779),(1421,1053944574902657067),(1423,7600896314764337471503),(1424,128658296430698),(1425,83570400698401),(1426,86871619936289),(1427,126456052252696),(1428,98967590600816),(1429,1094503917571096749),(1430,927827291655610446),(1431,85769423954013),(1432,963853891463290969),(1433,15436791932),(1434,8966099523852983263413),(1435,128656685768782),(1436,1053955568677011516),(1437,56826155070416369027842188),(1438,4612194984015662809105),(1439,4612194984015662800913),(1440,5608319137604343955480),(1441,4612194978517702271008),(1442,8154384211972057055372),(1443,981886981669904411),(1444,121510666338513),(1445,1040449725315760273),(1446,990912328639266973),(1447,584374197026853189020225249420),(1448,1053944575707963435),(1449,129206509420689),(1451,15435980912),(1452,16242229360),(1453,133056343687246),(1454,1040450275608486038),(1455,133056612319338),(1456,69823878775441777262977166),(1457,119310837670039),(1458,806213056735731741),(1459,391232578355881277534075486238),(1460,117658348314654),(1461,128658297241706),(1462,963853890657984601),(1463,702640713217220636),(1464,15436791920),(1465,118208171581473),(1466,129206576603295),(1467,968374535937319057),(1468,8523422700980246143126),(1469,118209782218911),(1470,1099011915513651410),(1473,70729023284802011896602667),(1474,8633913958155342544954),(1475,15436054643),(1476,1058472370632253615),(1478,460557220555862567430465732640),(1479,8043343427669947252768),(1480,1094495670428688586),(1481,73450656103665879947215002),(1482,100617126535337),(1483,1058425086799519825),(1485,15772278959),(1486,1026941125121343645),(1487,6752314571529672384654),(1488,87421510402193),(1489,98410250453018),(1490,55314223010125686260375580),(1491,96218677207089),(1492,56825306493165181198278796),(1493,86871888371745),(1494,113260301500449),(1495,1035914782559707169),(1496,62871558931738411075223692),(1497,66497856869826268782346380),(1498,74054823978158554413744268),(1499,824246153520562329),(1500,968387731620356250),(1501,126457663250569),(1502,6457126115808710713376),(1503,32438411829274),(1504,126458200187035),(1505,10201727009),(1506,842260002139545633),(1508,8965680623108684734495),(1510,120410416078998),(1511,102816284008602),(1512,544757697290793402271590973580),(1513,12683968544),(1514,62129655578671),(1515,65893319920804791843029009),(1516,1094492919501873311),(1517,1089991520709894331),(1518,1022428724232855659),(1519,837769595913158688),(1520,968370137823649937),(1521,133605428519125),(1522,85771570913305),(1523,83572548304929),(1524,1053944577855815738),(1526,837748703111888945),(1527,563012083009683515),(1528,1094503916833038551),(1529,837755302798901281),(1530,70728875764892618084179994),(1531,70730204155664050361434138),(1534,648586521364127759),(1535,927828394320977962),(1536,128653464518689),(1537,15436529788),(1538,5313225305310622081056),(1539,113259361976353),(1540,100065759592505),(1541,128652524994593),(1543,128658296979562),(1544,1035927980054683681),(1546,783705508388757536),(1548,14832845001),(1549,118208171581593),(1551,87421711745057),(1552,100615985537177),(1554,119857371365409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97a040c6730a01 0xf640408305111a 0x1a24368862712ba 0x190400c80070006) (w 0x19f41b989070012 0xe35686d1001e 0x16e42ec81010b35 0x4ac092812d0bf2)) (q (w 0x1ab40038003023a 0x3d437080be8007 0x2606c8942800f 0x1ca007c05115f1) (w 0x293200cc3550052 0xd82047c0b303ee 0xab449340a58096 0xc24181880c814f))) (q (q (w 0xba442f83628203 0x5f620e878a82ef 0x12020dec3e311bd 0x1ac1c4422b82d2) (w 0x8fe4b981f0846b 0x9be0e881d500ed 0x17b2157c36d1165 0xb2e2c886a9154a)) (q (w 0xb8e0da805d1495 0xc2181c3170c39 0xcb43eb8a4f00ba 0xce60608766866b) (w 0xdd60da802f1379 0x16ba1c6c0cb0801 0x22821d2c6351556 0x69c5664421822a)))) (q (q (q (w 0x10e618c8836834f 0x11b634584ef0c79 0x83e0a68151041d 0x257a243c37d087d) (w 0x1c041b38369063e 0x15602a8368892b 0x78c0f28b830f51 0xf7c1f08542895b)) (q (w 0x144e017836a87c3 0x218228bc2a5050d 0xa94285441b8836 0x2ca4120825c8a33) (w 0x14c60b186b914d6 0x17dc08788b504b9 0x175c369828d01b2 0x2d62299c5310566))) (q (q (w 0x14c40e585330ff6 0x14ce497853182d2 0x14c4540816916b1 0x29ac3ad41a38346) (w 0x14c40b186b90346 0x14c612f81a38a66 0x7dc2cc81190581 0x98c0fa81ef009e)) (q (w 0x6b429887650bee 0x3645e741a38346 0x14ce0c38a228a63 0x288c0fa804f0429) (w 0x252a2a0c1ad0a6b 0x17dc14e89df03ee 0x14c414d80d30bae 0x17dc08c82be8a63))))) (q (q (q (q (w 0x13c0fb80590b32 0x14c412c81f503de 0x1d3a298c1a3053a 0x14c414a829904b2) (w 0xb020d1c1ad0346 0x32c32b453184c6 0xc241c445458d3a 0x151e27280028613)) (q (w 0x12922b1c38b0801 0x127a2b2c32f0362 0xcac4a845678f76 0x16e610084c08b37) (w 0x6bc0f8817f0e0d 0x182e0d989e08bf3 0x237a313c0530531 0x8042bc464187ba))) (q (q (w 0x206c33f465983ee 0x1eac208466b8d5e 0x46449f4673881e 0x151c49f85948cfb) (w 0x1a7e2a386a68d1f 0x88c497829d0d1d 0x1640278715004a 0xb4c25d468f8346)) (q (w 0x2d8c28084a309c6 0x16340b2848d08a6 0x954111814b0d1e 0x1a3e02e8029035a) (w 0x24bc51181d10a81 0x1506012868f04b2 0x2c942d781150bd9 0x1ab610087d08d1f)))) (q (q (q (w 0x28c235dc4e70005 0xfdc04d46bd8686 0x2ed427146c79216 0x17ac5ea46cd958e) (w 0x2db435546d58d56 0x1c1e35d81448db7 0x2ca387c0970446 0xed41d0472b83ea)) (q (w 0x17cc41185d28e9f 0x1d6e2a38b5f0d32 0x37c54283cf10a5 0x1e0e55f82be8ed7) (w 0x19fa3c3cae3057d 0x1e2e33d85c7014e 0xa623d4c2010da5 0x20f434e47ab8042))) (q (q (w 0x1eee49386ab0bae 0x17da3ecc92716b1 0x1fac34447dd924e 0x27341b087828fbf) (w 0x4dc18b826f0f96 0x114c04a878f0036 0x11fc23d82db05de 0x88c4b8814b0fbe)) (q (w 0xbfc2f6426f84b2 0x208e493867a85ff 0xb6c2298a7f0149 0x5143f583d5110a) (w 0x12ec3ee88230d76 0xa3413782b314f6 0x13d4231870f053a 0xb4c167838309e6)))))) (q (q (q (q (q (w 0x88c10e8a6d09c6 0x2e5c52b878684df 0x207c22983e90f96 0xf5409b847b05b6) (w 0x1aec0a280950fd6 0x17ec15687dc903f 0x207c3c5482d8b7a 0x9400f80d3105a)) (q (w 0x207c1378298903f 0x138c16782d30706 0x13d4279821d14da 0x9be11182590e1e) (w 0x114c0ab88850fbd 0x118c13781b30352 0x29b427182cf09ea 0x2202137c223043a))) (q (q (w 0x434480871501a6 0x6b42a081f48fbf 0x123453d454184b2 0xa6414e845f0fb2) (w 0x20b621e85ec903f 0x14045b1847f0fb1 0x2cc14c829d103e 0x4dc413483b804a)) (q (w 0x26f41668349012a 0x1a72413c4330ce6 0x2ce436a88ff147a 0x114c3ec848105b6) (w 0xf743dd882c8903 0x1e3424084830a02 0x52c3c78827081e 0x9bc41d897312e2)))) (q (q (q (w 0x2cc12c82550446 0x18400e8029007e 0xa6414e870f0a82 0x138c2804481804a) (w 0x1e3e12a8085015e 0x2241e083eb0a01 0x95410e878f0136 0x2314344478f8e1e)) (q (w 0x1dc3ddc38305a6 0x12340c7818b05e2 0x117c27d8a7b091e 0x88c20787df0f1e) (w 0x18400e80250052 0x1204480810d0a82 0x4404d40618e1e 0x12340c7891d017e))) (q (q (w 0x117c27d8a7b091e 0x1a3a413c2990ede 0x2d8c23f8689012a 0x18445488270a02) (w 0xa64240810d1202 0x9541118029004a 0xc2030c70f04b2 0x1f7c07886a510e6)) (q (w 0xa743ec8901164a 0x1d6c5ad40f18532 0x12044e886ae8903 0x34c3d889010fb2) (w 0xfac04480f101be 0x3c6228809507de 0x1a22240c5f10d49 0x2cc5b1847f01e2))))) (q (q (q (q (w 0x9bc1e087de81e3 0x15040598ac709c6 0x62c036426f8e1e 0x34c53d8033031e) (w 0x117c08689010e2a 0xf0440f80b28783 0x27e452b86aa89c7 0x27343c1835d0be3)) (q (w 0xc2c033475b8f96 0x1c4058813680cf 0xc5c3ad806700e6 0x25cc4b881d50062) (w 0x2cc111829909c6 0x1c3c03083c10a82 0xdb4261878680cf 0x2c6036806f03ee))) (q (q (w 0x1e1c47f8a570985 0x298c09b80b10f96 0x1aec0a2878b012a 0x37c00f80d30f1a) (w 0x88c24183c100ce 0x18438785410166 0x19c078850080cf 0x95410e822300c2)) (q (w 0x9bc2a0870f04b2 0x19e5ff80b280c3 0x179c2f68ac30bf5 0x273c46f869e8163) (w 0xf448040f196b2 0x22403380f1021a 0x1dac344809507d6 0x114c280847b07ba)))) (q (q (q (w 0x4340368714807b 0x1c44ba87ba80cf 0xbc40178021004e 0x12340c7818b17fe) (w 0x117c27d8157091e 0x6a40d9802f007a 0x1840c9828b0522 0x88c2a080b304de)) (q (w 0x1c3c12c8255043a 0x151c21f86a6807b 0x1c5c57f86a680c3 0x27241e280610a8e) (w 0x55c1b5836d091a 0x6a40178a4f12ee 0x87411180270522 0x512078c45f007a))) (q (q (w 0x1aec030826f9336 0x21e403a429188a6 0x51404a899b14c6 0xc5c196869d0722) (w 0x1445648367060a 0x1b442fb88b70b32 0xe46176814480eb 0x165c56486bb16be)) (q (w 0x1aec1c886c889c7 0x143c2ce8ac90a8e 0x270c03a837d09c6 0xdb43eb8299053a) (w 0x1b2203ac4530522 0x9be2a386bb04de 0xe4606f80d30f19 0x249c34e853f0bad))))))) (q (q (q (q (q (q (w 0x138e2098419084e 0xa7427189270d55 0x1d413783910532 0xa6203ac0b308a6) (w 0xdac0ab802503ae 0x23642288471091a 0x3c403a832f0946 0x96410e822308be)) (q (w 0x1d62a0803d0e1e 0x114423f82ed0e0d 0x964111832f11b2 0xe22078c075007a) (w 0xd9c018803b0066 0x247c00b44e38dc6 0x8443448191012a 0x5e53d84e300a2))) (q (q (w 0x1442a386f50521 0x1e340ea89c30062 0xf412a801712e2 0x3c4229847b0a82) (w 0xa7412c80750446 0x29b44924017851a 0x1ad20c8c853137a 0x1a5c35c86a513d2)) (q (w 0x8740c8801703ab 0x114c137807504aa 0x88c12c803d01e2 0x12a434e4017853a) (w 0x141c2f58b0f0832 0x1b1c28084db0a12 0x5c196832303aa 0x9bc03a8255053a)))) (q (q (q (w 0x1c3c01e80f108a6 0xa4200bc22304b2 0x7563eb839106da 0x1404366878d00c1) (w 0x1c140c8836d07a2 0x840178a4f06d6 0x95410e8299004e 0x75403a845308f6)) (q (w 0x88c12c803d01e2 0x184145801680c3 0xa5c3708500802f 0x1e3c19687df1152) (w 0xacc1e084e30312 0x150412a82230516 0xf402880d3021a 0x5c48087150066))) (q (q (w 0xdd421740618e1e 0x293c1a48095077e 0x3e459d80f30352 0xcc030829911d2) (w 0x434480871501a6 0x8741118541002e 0x114a00bc03d0e1e 0xf64cd87d5065e)) (q (w 0x1862f988b70b29 0x26e203ac20114cd 0xd418640f18f62 0x6460d784a08313) (w 0x192a0d7c4350b39 0x75632b865b171a 0x170a10ec2010985 0x249c2aa829d0af6))))) (q (q (q (q (w 0x17da137c5d70402 0xa2e1e2873b0f26 0x147430487930bf9 0xebc22d84dd0ad6) (w 0x201c4a2850b038e 0xa2c06280e701ca 0x5e420e84e709de 0xa2e3cb82ad057e)) (q (w 0x142c0e383af0add 0x39c0728807128a 0x181c2f986b1018a 0x1e5c15f81790516) (w 0x107427584e7055a 0xecc01680fa81cb 0x11345be87af076e 0xa2e20c8424838f))) (q (q (w 0xa3635d82b30af5 0x119c137c26f0165 0x1aec11180e5051a 0x12a42a6831a851b) (w 0xf1c11b825307f6 0x23fc1bc837b07be 0x18b4273843f087a 0x18fc20c84ef0c6e)) (q (w 0x13bc14682918c6a 0x12fc17d817a851b 0x68425486ad052f 0xaa40ba851b0a56) (w 0x1c2449381e103c6 0x13bc14842fb8402 0x23c43d681f28523 0x15a2186c44f02d2)))) (q (q (q (w 0x34c2e4431b8446 0xf14186844d127a 0x2112186c6bb0446 0xf1422685c901a6) (w 0xac42eb43758d76 0x59c15f81570402 0x9d40ab43af853a 0x23c43fb89230136)) (q (w 0x1d7405983c5075e 0x23c213ac6bb0446 0x9d422743bf91c2 0x117401f830d06ea) (w 0x17240b4826e84eb 0x9be35d83c501a6 0xc6c1378a8d11e1 0x55a137c3c50d76))) (q (q (w 0x2ca186c1810f46 0xefc0ac81ad03ca 0x24243fd829d0326 0xa4418d827504de) (w 0xfe435d83c5051a 0x2cd4280426f81ca 0x59c2398a6909c2 0x1b843eb4275951a)) (q (w 0x2d405780fd01e6 0x1b1c328809b0076 0x1234328847f16c6 0xa344288500851b) (w 0xad40ab848d04be 0x9d4546865114b6 0x13bc12d862a84eb 0x1dd402e8646851b)))))) (q (q (q (q (q (w 0x2cc56981c911fe 0x120c326841900ea 0x1954277862b0a02 0x1aec2668657089a) (w 0x1932148c4eb0ca6 0xa441bac3dd108e 0x192421e428d851a 0xa3413c864d0832)) (q (w 0x194c07285c304ea 0x9bc277862b09d6 0xa361e286bb07f2 0xfc1b4836d0d59) (w 0x193c2ff84eb05f6 0x15c432342918166 0x113432a84430522 0x195c27586530d76))) (q (q (w 0x6dc146816908ee 0xfe435d83c504ea 0x13ac32984ef0c56 0x9d613780e50b86) (w 0x14042c384df135d 0xbec13c803f0082 0xdd432688470c92 0x17fc2f187250166)) (q (w 0x18ac32b86510c9e 0x18541e286bb09de 0x1dd2146c4eb0ca6 0x18ac56981c900ba) (w 0xa46275865309de 0x1aec148888713b5 0x194c277862b110a 0x2d0c326429189d6)))) (q (q (q (w 0x6dc4ed43758c8e 0x195c1ba828d110a 0x18ac44384eb0ca6 0x195a146c6bb09de) (w 0x137c0e3437597aa 0xc840e681cb05b2 0x12a432a8b2b0942 0x2ca0e3c651094e)) (q (w 0x195c0e383750522 0x276c2458483078a 0x13ac329828d091a 0xfe4277862b110e) (w 0x5a44f641c78d76 0x2cc58f82fa839b 0x276c0db81c7039a 0x195c443828d091a))) (q (q (w 0x170c2ff864f04ea 0xf14137862b0ca6 0x39427586bb09de 0x13ac14586a681cb) (w 0x10fa0dbc4eb0be6 0x17ac24c41c78f1a 0x9d60d8877484df 0xa3602f80971712)) (q (w 0xa4601587751781 0xbee526806b0fad 0x55a1bac78d0879 0x6dc36443bf972a) (w 0xda20dbc4eb0d02 0xb2a1e0c36b0686 0x17ea165c6ab0db2 0xf7e5a8859d0dca))))) (q (q (q (q (w 0x29ba20ec78d0a1d 0x32c142887f0992 0x11d4446445b8832 0x126600b825e88f7) (w 0xa6a264c02f12ed 0x19ea26eca4f0fae 0x279c33744e38e36 0x64c14d851b81be)) (q (w 0x19ec582867f09c6 0x171a271c29d0cf2 0xacc14d867f0a36 0x15ec14e84e30352) (w 0x88c417844d0cf2 0x2cc0b381590cf6 0xd4441144e382d2 0x55c2bd829d0566))) (q (q (w 0x59c05984e309c2 0x2ca1a8c67502d2 0x43c49382bf174e 0x34c06c85c70bce) (w 0x1c7a271c2230536 0x434013879b020e 0x212410082bf0a37 0xa3c0d680b3161a)) (q (w 0xd4433d829d09c6 0x2ca1a8c2230eba 0x14cc28d852b924e 0x72c5488187031a) (w 0xa7412084e3051e 0x19ec1a888f10eba 0x2a34417418d8446 0x15ec47881cb09ee)))) (q (q (q (w 0x36448082bc851f 0x98c147829b01a6 0x88c2bd829d11e2 0x249c385843e851f) (w 0x7dc52680b3132e 0xa74480836d057e 0x37c06c80d30af6 0x204a1a8c22309ba)) (q (w 0xdac382844f07a6 0xd4c231815689bb 0x13740b3847709aa 0x72c013802f06d6) (w 0xa3c1a887fb108a 0x1d52147c57b0446 0x1fec0e5830d14d2 0xc3612081810446))) (q (q (w 0x11dc53484670fe5 0xb4012836b14a6 0x9740c08241061a 0x88c2bd828f04c2) (w 0xc34484418d831a 0x986111825d04c2 0x73a147c49904b5 0xe6c04d41cf88c2)) (q (w 0xd461008b1a861b 0x6221a9c2811705 0x50447d41898296 0xa46012829088cf) (w 0x2ca24cc1ff0dc9 0xb0438481f70e92 0x138e06f8bce89bb 0x146e371861b06cd)))))))) (q (q (q (q (q (q (q (w 0x14ce0cd829d050d 0x2ae212dc96504b5 0x14fe20083fb0182 0x11ea2a0c9650165) (w 0x2ff42fd4305860a 0x15ae022859888f7 0x109c20787330b85 0x17a22b7c3f90826)) (q (w 0xcca2b8c5f309d6 0x940c443338686 0x13ac0db86528313 0x9401489748687) (w 0x17a629b84d68b2f 0x17fe04b839707ad 0x386070801f01f9 0x167207ecb1101ed))) (q (q (w 0x17ea30dc5870aaa 0x171a366c5e30aaa 0x1ef42ca46d191fe 0xc5618a87028db3) (w 0x19ac372c8a50d41 0x264a335c67f0da6 0x3e448046f59686 0x295c4484703821a)) (q (w 0x17b433886ab0b22 0x1a4c33886a90632 0x18ac27686528e17 0x1c5e1528aaa8e1f) (w 0x1aba38fcb430c95 0x82c52347338aaa 0x17dc10485808eab 0x16a2366c6cd0eb7)))) (q (q (q (w 0x106433f476b9352 0x1dae3b5862e8f07 0x1e2e2fb804b0cf5 0x1dec2e182ad0cb5) (w 0x38607080f68ef7 0x2cda07bc7830cdd 0x1e0e26184bf06e6 0x1e3e20789c10821)) (q (w 0x73e24f81cf0949 0x10ea252c32d1739 0x16423d1c43d1532 0x48e57e85cd0246) (w 0x128a3d6c33111a5 0x12440a584bb0056 0xb6433983bd0a02 0x228c22e88f9089a))) (q (q (w 0xd2429e44918656 0xd3e1958491069e 0x1102248c3730cad 0x6c429a47bb8be2) (w 0x11041b88abc8a6b 0xbe40df47bd887a 0x82c10689e4837f 0x1f660a68a1d05f3)) (q (w 0x24043ec8b011349 0xf6423a825e8fb3 0x170a3f9c09504f2 0x2a4c32580c5153e) (w 0x201e08c8584818b 0x10f21bbc3771455 0xafc15e843f037e 0x1f3c07441bf8546))))) (q (q (q (q (w 0x158455687f8903f 0x121c26182fd0ada 0x17142e782030082 0x15b617e84c28ac3) (w 0x16f42ed85610869 0x18e03185d716de 0xf5a2b0c46b02f5 0x1cf22e7c39707da)) (q (w 0x4942d747f98336 0x47c2e6459f8b3e 0x208e2098486823f 0x17820c7c18f0625) (w 0xcbc4aa4313900e 0x11e2413c2ed100f 0xe1c16c44fb89f6 0xab42e943878776))) (q (q (w 0x109c53b43bb8d92 0x20ee131828e905b 0x1b2241ec7330c99 0x214632988498d06) (w 0x215e0a28b7109d6 0x193435586830d5d 0xd0e1a1814490b3 0x256229ec32f0a79)) (q (w 0x293c018486180ba 0x1443eb8323006e 0x1f2c5e9829890cb 0x1d9402680270166) (w 0x3640858105021a 0xe4447f4765802e 0x24042eb85cd0b8e 0xbb42e948738eca)))) (q (q (q (w 0x139c1b581450a8e 0x17644398025005a 0x6a431348738446 0x17444c58a8b0166) (w 0x24042eb8873002e 0x151c2e946278eca 0x48a313c2230c4e 0xebc08689010fea)) (q (w 0x5440d680b310f6 0x1744500829b029a 0xebe313875d051e 0xdb41b987d70b8d) (w 0x3645e28391087e 0xebe2eb85cd075e 0x170c3bd873904b9 0x23a313c0c1075e))) (q (q (w 0x1dec2eb82bf124e 0x2e94480408f875e 0x23e2e68627011e 0x24040958a550b3d) (w 0x26d45114627821a 0x1d964c3857e8e73 0x285a439c5db0bae 0x176c2eb8873009e)) (q (w 0x19cc20e85d490e7 0xc40ec80370946 0x21cc3bd85db0bae 0x170c04785cd0c4e) (w 0xa0c2ec4037875e 0x17542e9844f110e 0x5840d881570f26 0x176c2eb85d115b2)))))) (q (q (q (q (q (w 0x173431388730ef6 0x64c1d785c3011e 0x1dec2eb80370a56 0xebc04785cd0c4e) (w 0x1dec49385d6806f 0x17340478627075e 0x7645de80b283b3 0x21cc2ed8037005e)) (q (w 0x170c04785cd0c4e 0x176c2eb8765075e 0x23c31383af0b86 0x1f442ea40378b9a) (w 0x170c41c850e811f 0x176c2eb84a90a32 0x17541b3832d0f1a 0x21dc3eb8a4f00a2))) (q (q (w 0x7662e6836d16de 0x43448081290245 0x16c03180b28253 0x1f544aa81230afe) (w 0x174c17685cd1696 0x1704277814509da 0x4a40e34063806e 0x764031802d065a)) (q (w 0xe6c51740638b9a 0x168c09141c7940e 0x23fc0ecc10d1202 0x175c2e6802d038e) (w 0x13bc0a280630b8e 0xdc2e084e90bb2 0x167c0268726838f 0x434480812b0246)))) (q (q (q (w 0x175c03186d08507 0x170427781450506 0x281a031c5cd006e 0x71c03184131722) (w 0x13bc27481450bb2 0xde01b85c10b9a 0x18e0fb820101dd 0xdb40fb8963011d)) (q (w 0x7c05b806f00da 0x9f4083810902ae 0x48c2cf804d04f6 0x174408689010256) (w 0xdc2ed85d70b9a 0x170c50e857e811f 0x1c8c0fb82090166 0x176c2eb82c115d2))) (q (q (w 0x23c01bc03704c6 0x23c0ec8036811f 0x23e0a687e2806f 0x3be14e82990ef5) (w 0x17da0e3ca5d0941 0x40a0ecc5fb0fde 0xf4c4bc427b819a 0x1ec40854283931e)) (q (w 0x107627a8b7c875f 0xb62250c2a50b55 0xfcc45f45198782 0x44409085f3164e) (w 0x92c277814509da 0x16ae20c85488b47 0xb3c1f583970fd5 0x2e44209843a8bb3))))) (q (q (q (q (w 0x1acc1ee890b064a 0x1ca4276867706e6 0xa041cd8979089e 0x13bc0a284e90006) (w 0x1eb421b443b8496 0x10ec5f887eb059a 0xe6c1408979089e 0xc12584ef028a)) (q (w 0x10ee27686a709d2 0xb6437c896d0f8d 0x1acc4bc883f089e 0x168c42646278736) (w 0x1b245c888f90ba6 0xf741f7890b063e 0x1acc140843b0c4e 0x92c27781450736))) (q (q (w 0x13b435384e90006 0x14dc1a786f88877 0x244c40284d7089e 0xb3c1f584df0bb2) (w 0x5141cd82810876 0xd3e274800309de 0x1ca4276847d0ba5 0x92c1a789930832)) (q (w 0x24c13d85948877 0x4345d78c11025a 0x51436486a70876 0x13b433b824b09de) (w 0x1b24353841911fe 0x13b433b89930e52 0x1a9a13dc24b069e 0x5141f984ed1822)))) (q (q (q (w 0x17ca21dc24b09de 0x264c27480030ffa 0x1b24152824b069e 0x33442a447d89da) (w 0x53418185008a6f 0xe2c112872107f6 0x1064227897909aa 0x264c140827b0d4e)) (q (w 0x92c2748003069e 0x8f2181c4ed0d92 0x8f61128721029a 0x264c2d1c4190a15) (w 0x92c152834f0d4e 0xf02313c4ed0d92 0x2152339c3d300b6 0x129c25186730056))) (q (q (w 0x187424782d90c4e 0x13b435986a708fa 0x8f426b83970606 0x13bc0a2828104f6) (w 0x123e27480030496 0x14da339c1250f6d 0x98c33985d30426 0x8f426b848f0a02)) (q (w 0xa0413d86a708fa 0x13bc0a284e90006 0xc0c19784ed0496 0x10ec21e421384f6) (w 0x1a9c20c821307ba 0x1b24125834f1326 0x1064353421389da 0x12a429e8c0e847b))))))) (q (q (q (q (q (q (w 0x9ec3948627094e 0xc0e12584ed0d92 0xc0c353841910bd 0x1b24125834f1326) (w 0x1a9c36c812d09da 0x13b435983030e02 0x92c10984df04f6 0xdd2109c4e90006)) (q (w 0x16c5b0427b87ba 0x36c3f2430388ba 0x18945d9434f8736 0x8c43dd443b844a) (w 0xd3c13d83dd08fb 0xfac181845d1216 0xc27781450426 0x17c5b0427b89d2))) (q (q (w 0xf3427d448f935a 0x11f41ba43cd883a 0xc2768983091e 0xf74109828109d2) (w 0x92c277814507d6 0x8c41ba441d84f6 0xa0413d898307ba 0x13bc0a284e90006)) (q (w 0x10744cf87bb0496 0x5141ee821304f6 0x301213dc24b09de 0x15dc2e683758462) (w 0x260c34986af0bd6 0x1aac14084e90006 0x9ec12584ef028a 0x2a5c2b986aa883b)))) (q (q (q (w 0xd3c35483eb0606 0x1abc352890b083a 0x51427480030426 0xf3213dc27b09de) (w 0x13bc0a2827b089a 0x9ee10984e90006 0x1e321e6c44d0965 0x1aac338854906ea)) (q (w 0xbb41e043758d26 0x1abc35482d906ea 0x26b428c43758d4a 0x8c42c7441d85da) (w 0x27a44c388f70b96 0x2ce223ec2a506e6 0x84c1e6847d01ee 0x11f615284e90006))) (q (q (w 0x11f434e85ab0cf5 0xf4c279847888fb 0x33421d810b09aa 0xb6456780370076) (w 0x19fc36986c10d42 0x25e41c5837508fa 0x16420e80e9079a 0x260c27688c91226)) (q (w 0x13bc0a282810426 0x11f627480030496 0x19e43658b0f11fd 0x1641ba841d08fa) (w 0x260c46483cd09da 0x25e41c589130426 0x13bc0a284e90006 0x10721bac2810496))))) (q (q (q (q (w 0x140223ec899072e 0x8340dd448f8bd2 0x138416c815706aa 0x3a425c848f09be) (w 0x2a3c0d2802f0042 0x11dc2388a2303ea 0xf5c1ea889905d6 0xf4c4ff44f388ba)) (q (w 0xda27dc05908ee 0x1fc440f80fb0f6e 0x79c015802f0042 0x90c120847f04c6) (w 0x13ec1ec809304fe 0x13cc2658501070a 0xdd414083cd00b2 0x92c27781450426))) (q (q (w 0x79e13d84e90006 0x7dc10a82310571 0x9fc0a881e703e2 0x132c2808263070a) (w 0x13cc27d83d90126 0xdd414083cd00b2 0x13a4001827b0426 0x79e12584ef028a)) (q (w 0x12e410a8b4f020d 0x694015802f0042 0xb6451181f501d2 0x594245847308fa) (w 0xe6c1cb84fb03ce 0xdd422e805909e6 0x84c14084ed079a 0x514274800304f6)))) (q (q (q (w 0x87c2b441e789de 0xc5c44b840883e3 0x8e43a0424386ba 0xae6048898a8473) (w 0x23d2002c0050891 0x85c544437586da 0xf3604b889e870b 0x102620a84170a71)) (q (w 0x16bc2cf82311649 0xb9c02a44f39786 0x267202ac70105b2 0x13ee216842b1216) (w 0x161228cc97d0005 0x2a942ea4435886a 0xa29bc5c30afe 0x6342a344d989b2))) (q (q (w 0x2b4c10f82f88a7b 0x2f5c34e42f99512 0x44e35081130b1e 0x151e2c081150af9) (w 0x151c09381190b41 0x49e1588a688233 0x210a22dc2a508b5 0x44447b4547809e)) (q (w 0xcb447c8b4c8223 0x13cc5f085f28ae7 0x174c47b81210222 0x1c041ca86c90ae6) (w 0x1c141b386e306da 0xcb402886b30d4e 0x135c5b285f28243 0x229c45d80db08a2)))))) (q (q (q (q (q (w 0xb4c3cc86c31486 0xe5436488530ca6 0x1c14028832d0d66 0x484059832d00a2) (w 0x48438083668243 0x14419686b30ba6 0x15ac33d45778cee 0x15f63b480028ad7)) (q (w 0x8a21cdc39b0005 0x87c0014229898a 0x8861108002843f 0xa270c4e10005) (w 0x134c00144d589aa 0x135e26b800289a7 0x114a226c44d0005 0x13340014453898a))) (q (q (w 0x13462688002899b 0xe82265c4cb0005 0xe5c00143a1898a 0xe661cc8002872f) (w 0xe8a1cfc4c5073d 0x133c00143a3898a 0x88e1118002899f 0x115226fc4df0005)) (q (w 0x1f3c0014455898a 0x114626284508b57 0xa2f4c8130005 0x211400146259012) (w 0x1b063fb80028c4f 0x2312361c88f0005 0x155c00146d1898a 0x1be648980028aaf)))) (q (q (q (w 0xa390c84f0005 0x1b5c00147279196 0x1d9647680028daf 0xa3b4c7af0005) (w 0x20fc00147998fda 0x1ede262891e8f5f 0x268a3ddc9830005 0x25fc00147cf898a)) (q (w 0x1fae26289048fc7 0x26123f6c95b0005 0x29cc00147ef898a 0x1fde41780028fe3) (w 0xa3feca810005 0x1844001480991e2 0x204e4bc80028c23 0xa417ca8f0005))) (q (q (w 0xc3c0014805900a 0x20e65548002861f 0xa41fcaa70005 0x15a40014843910e) (w 0x211649a80028ad3 0x1a22427caf70005 0x2cac0014689898a 0x21e62628b5a90e7)) (q (w 0x25a23c0c7810005 0x13141d8487d898a 0x221e50580028763 0x2f6a447cbd90005) (w 0x3a40014891898a 0x22765f1800281d3 0xa44fcb910005 0x2e4c001457b8af6))))) (q (q (q (q (w 0x228e4ce80029143 0x3aa3fdc7fb0005 0x131404040eb898a 0x89e26282268103) (w 0x1a7a452c9ef0005 0x131435d469f898a 0x6360c680028d77 0xa0bec17d0005)) (q (w 0x1314471426184c2 0x45e2628116914f 0xa2ffc5ff0005 0x131401e430d861a) (w 0x1d5e3ab8002807b 0xa3a7c4c50e9d 0x13143c748a99222 0x131626287068f1f))) (q (q (w 0xa383c81f0005 0x2f2400147ad8f5a 0x1fa63f48002903f 0xa0f8c1f10005) (w 0xa0c0014387870e 0x123e24780028507 0xa23ec47d0005 0x176400145cf8b9e)) (q (w 0xd3e1a780028bb3 0xa18dc31b0005 0x13ec00148ad91fa 0xe17c800289f7) (w 0x1b4a17cc70d0cad 0x158c26c48b1971e 0x28b43e1821489b3 0x36414c82b30462)))) (q (q (q (w 0x16411f81ad00b2 0x3640d682990536 0x158e0668762847f 0x67c52681f70575) (w 0x2fcc2cf8be504d2 0x2944049810d047e 0xaee0868a25021a 0x17c3ea802f0e91)) (q (w 0x22d627285d28b3f 0x130245dc4e50ca5 0x237c3174297852e 0x22fe21e8634917b) (w 0x43e2e0810f0285 0x43c1dc80cd10d1 0x43c02683b8821f 0xad60e882b4821f))) (q (q (w 0x43e08783ad0625 0x652189c44d1589 0x4ac08f4195834a 0x18e4485411f89e6) (w 0x10fa1dcc39b0fca 0x18bc31a810f1262 0xb6420983b90f5e 0xe6c312840d0fca)) (q (w 0x10321dcc639089e 0x13ce1cd87bb01be 0x242c4518a790771 0x18e43dd839b0fca) (w 0x189606f87ba8773 0x13cc31285570771 0xf7408788be8773 0x1f5a279c7e90826))))))))) (q (q (q (q (q (q (q (q (w 0x113c31a87c710be 0xee41cd810f1132 0x189627987e90826 0x128c25387a50c85) (w 0x1eb4417862b0b82 0x1fa4209840714f2 0xf9419d44078736 0xcee21f843d11fe)) (q (w 0x101e20383310b55 0x170415384130a11 0x113c175864311f2 0x18e427986d70772) (w 0x136c24742a78fd2 0x20141cd862b054e 0x1b5c1dc844f08e2 0x183a153c40709e6))) (q (q (w 0xc5c01480a503ea 0xeb42f08853105e 0x101c2278477054e 0x1b5c16d83b90736) (w 0xa9e312862f09e6 0x18e4273890b0289 0x101e4cf8b188773 0x101c176858308a5)) (q (w 0x10d458c82d30e02 0x18d431c810f07ba 0x18fc27381450772 0x43c1ee863f117a) (w 0x15c5b044358c6a 0xdcc1be862f0b0a 0xf7458c84410c7e 0xb4c31a8639021e)))) (q (q (q (w 0xee626284350772 0x12720c2c18502ad 0x1b4a168c2d108be 0x1ffc2eb4435908e) (w 0x26542e6449d8cae 0xb42279c64d0b22 0x9cc0ab42d188ba 0x164a168c2d104ee)) (q (w 0x139455145098462 0x117427486390e4a 0x5540a9814f08be 0x55411287568b27) (w 0x1fc44f486968b9b 0x117455184eb0d0e 0xa9435c86a508c6 0x54c0aa814f0e9a))) (q (q (w 0x164c52486b50ca2 0x183c39285cc8c1f 0x173622f845d0b26 0x4b424085090ba1) (w 0x17340598683024a 0x5540a786510e9a 0x142635c86a502a6 0x12042d8879f0ba1)) (q (w 0x1424352812b024a 0x9e41f980808257 0x25742804481812a 0x190435c845f08c6) (w 0x1acc44486750256 0x1fdc27384e50d0e 0x1a9422f846308ba 0x1aca095c6b90a12))))) (q (q (q (q (w 0x4ac31c84ed10d6 0x26942e8412b8166 0x1d344f4829d055a 0x13bc34387f10d2e) (w 0x164c35a87f70c72 0x118c22e812b0322 0x54c0aa814f08c2 0x4ae28486b90d4a)) (q (w 0x1b320a7c0510e29 0xd5c2728153831a 0x5562f98581025a 0x63425a87130bc5) (w 0xfc2c081ff16d2 0x208c20741918166 0x942fb87950da2 0x1cdc2c082ed025a))) (q (q (w 0xd5c0c883cf0052 0x4b40a9805d02aa 0xe8a0a9c3570b02 0x5561ab818d1122) (w 0x1de413c80030f29 0x15c41d1839d059e 0x17dc24180748007 0x2cc13c85010bf6)) (q (w 0xe8c1da8003096a 0xe2b88957073a 0x1dd400182910991 0x26c095857100ba) (w 0xdac380815280eb 0xe6419685ed0ee2 0x4ac5b4809b0006 0x2cc4e385808323)))) (q (q (q (w 0xa8c2f68bab00ea 0x64417484a50b7a 0x5542f180030ae2 0x125203ac12b0136) (w 0xc1cc807500a2 0x4ac5b4809b0ae2 0x17ec1978a0e8007 0xdb4564407586d6)) (q (w 0x64602885f700ea 0x6440a986f700e9 0xc2f683d30bee 0x2cc3f0895480eb) (w 0x7dc3ad820100a2 0xc1e985f700ea 0x1d63808ac88007 0x1c041b241538256))) (q (q (w 0x12a40d0419180a2 0x14442358529097e 0x4fc2aa864f0ca6 0x128c2358a828343) (w 0x6e40d083df0d92 0x78c0f0822f02ea 0x1f2c3848927004e 0x63404a868f007e)) (q (w 0x1b4a0bac0b306ae 0x195c0d0c2bf054a 0x1f2c04a817517ce 0x5d61ab818d0166) (w 0x56458d89171361 0x21141b681e303c2 0xfc0c681751232 0x17405987cb004e)))))) (q (q (q (q (q (w 0x25d20bac84106ae 0xab60958919102e 0x194c2cd819b1641 0x20ec095845109ca) (w 0x7840ac82ad0582 0x94368871503c6 0x17405987cb02ea 0x5d601f8841079e)) (q (w 0x4ec07a80ef057d 0x94013801d012a 0x21040ba83b70766 0x43407a82d681df) (w 0xab43e580ee855b 0x2554012801d0166 0x5d41d983b71082 0xe342c340ef86d6))) (q (q (w 0xcb429e81758b1e 0xab618b83570b2a 0x2c8427287130ca5 0x2c6c2b084c285af) (w 0xb5c1cb82d905ea 0xcbc095814106da 0x126454a8159051e 0x70c373822f04c6)) (q (w 0x7fc1b6804100ca 0x1961c582ad116e 0x119401e881708f9 0x70e0ff8a94807b) (w 0x9640e1829b02e9 0xbc016803d02b2 0xc5c1c58065065a 0x3bc1e083690232)))) (q (q (q (w 0x19600183cf012a 0x1004062813b0a7d 0x63408941198716 0x2541ab869909ca) (w 0x1f0442181568227 0xe3408c865309ca 0x140208cc12b0716 0x44c08c818d0e9e)) (q (w 0xda451086f10046 0x1dd40fa8257089e 0xf3c196832f005e 0xc5c04a80650166) (w 0xa41ab800301de 0x1c2432b406581de 0x46627286988227 0x98c14d8113071a))) (q (q (w 0x2cc1cb868f04aa 0xda40fa8701007a 0x2541e780030716 0x1940288257062e) (w 0x4ac077802d065a 0x194a089c0ef005e 0x13941478699071a 0xe5c1e7838b007a)) (q (w 0x7fe44685008387 0x87434e838d0cad 0x222405984830536 0x70c12c81ff0eea) (w 0xed41b683cf0716 0x1c041c0839708a6 0x44c18b800306d2 0xcbc196806500a2))))) (q (q (q (q (w 0x4ac077802d005e 0xcb40a7836a80cb 0xcc40180f481df 0x2404086814f0e2a) (w 0x8c01680f48227 0xe741db81128387 0x15a2077c0ef13ea 0x95c280411384b2)) (q (w 0x1dd40fa8a210de2 0xed416789570ef2 0xa40178065073a 0x172c0cd8bbe83ff) (w 0x314200869b0c96 0xa7445b817484ab 0x9540e180fb026a 0x8c01681ff0166))) (q (q (w 0x26c1c58317065e 0xe741db89f50006 0x1820bac06502aa 0x1e543b840618efa) (w 0x5d44208065073a 0xdb421f84f282eb 0x255405987cb0ee2 0x646095819083ff)) (q (w 0x16fc207841303fd 0xd8a0ffc32d0322 0x96a12ac27913ae 0x954267836b007e) (w 0x129413c89550166 0xe640c887cb03fe 0x1940aa809b01de 0x5d419689550166)))) (q (q (q (w 0xecc38840ef8256 0x1940ba80ef073e 0xf7c053878680cb 0x1f2c47c80ef8a6e) (w 0x194a0bac12b05d2 0x5d20ffc6c9182a 0x2cc27581ff108a 0xcb4028805d004e)) (q (w 0x10141968977028a 0x3c38a41758256 0x24042528301060e 0x5d60958175021a) (w 0x3ba030c57700c1 0x18424a88450f96 0x354059890109d6 0x30414880250056))) (q (q (w 0xd5c1cc8175081e 0x139c0958145065a 0xf4c0018155028a 0x4d4440406180ca) (w 0x5d61ab818c81df 0x1a7432b828b0da5 0x1404241821d0daa 0x2cc422836d04f2)) (q (w 0xa44016802b0fae 0x1dec14241ff82ea 0xff42b4864b042e 0x9e4280878d08e2) (w 0x5d40ff80ef018a 0xa1408e864c83ff 0x3042388569042e 0x3bc13c8501053a))))))) (q (q (q (q (q (q (w 0x7fc086890101c2 0x5141da83b70716 0xe7416782f302ea 0x5d64ab89f50746) (w 0xa740ffc6dd057d 0x55c25b803903b6 0x7c441a82110272 0x12343bc8a4f017e)) (q (w 0x14043ca818f08e2 0xbcc0ba871504f2 0xb3c16983b7076a 0x1844ab839d0746) (w 0x1941e9809b0006 0xe604f80038256 0xe41cb83d300e9 0x130416a40618256))) (q (q (w 0x1f2c01f806583c6 0x128c059836d094e 0xcbc02e802706c6 0x209c226898e80eb) (w 0x27c0308074813f 0x186001803907a6 0xf4c030832f06d5 0x222c32140618072)) (q (w 0x10fc43f864c80eb 0x5d62748632813f 0x1843688795129d 0x2d4c01c83cf07a6) (w 0x1e42030c03907a6 0x128c40b816b0296 0x201c013859708a2 0x20343d9832b0b36)))) (q (q (q (w 0xc030839b0256 0x101a030c03907a6 0x114c1e9800312aa 0xcb403080390736) (w 0x76e0018a44831f 0x134438a829b0d99 0xbc016830b1112 0x1c0423287d5083a)) (q (w 0x25ba108c12b072e 0x1740598a870a82 0x1c042fb8211007e 0xf4c48a836d072e) (w 0x846095803903b6 0x120c1b681d90be9 0x2454108845308f2 0x18401c83d303b6))) (q (q (w 0x1a841c6865a83b3 0x18cc1c6862a83b7 0x267c0b8421189d2 0xc5c01682110fde) (w 0x1dc43ca805106d6 0x114c0ec80030716 0xf3c1e986d100c2 0x24020b8c18f0072)) (q (w 0x2c620e1c10d0386 0x114c01c81711336 0x55a0b8c00300c2 0x27dc01e817f011e) (w 0x2454069805d0f0a 0x60428042118256 0xf212ac47302d6 0x134426582550ebe))))) (q (q (q (q (w 0x84648a8211133e 0x5c404c80d301de 0xc01c83cf07a6 0x27141be806484ab) (w 0x1046018a950952 0x1ca460780b30406 0x3bc12a86d910c2 0x2640ec806101a6)) (q (w 0x121c4e240658006 0x80c0f1878d04ab 0x2cc36c87290082 0x134414d425b90c2) (w 0xbc1858889055b 0x2454232836b08fa 0x9c156899e85ab 0x200a156c2d500ba))) (q (q (w 0x54c12d82ad004a 0x7640c783cf00ca 0xe41e98171072e 0x9143ae40658006) (w 0x22e1cb877f0116 0x1b620a9c0d30421 0x846059829d116e 0x218410887ab01f1)) (q (w 0x3a0a9c0d302a6 0x2ac04581530e02 0xf4c1e780650152 0xe40b8839703b2) (w 0x19609580030132 0xcc09a8bb10dd1 0x4ac38080510322 0xbc10882988117)))) (q (q (q (w 0x34c48c836510c2 0x22ba054c3971692 0x54e0958915102e 0x54c36c82550e51) (w 0x2cc3e581e302b2 0x22c054803f00ba 0xd8a045c413072e 0x22c21883230692)) (q (w 0xe5c0ec818f00ca 0x26401c83d302e2 0x21fc4c940658006 0x10fc349408b8e1e) (w 0x22c48a836d013e 0x261c570408b8716 0x1a7448a87010d42 0xe5c349864b1326))) (q (q (w 0x7640b880650116 0xc01c83d3031e 0x9442c2409f8256 0x130c1a982030512) (w 0x1b2c12888628153 0x26c424180a90c7e 0x1f5401f84ad02b2 0xb2c20c8c030196)) (q (w 0xe3418b89550166 0x193420c865a8153 0x2a418b819082a7 0xe2c04f8153071a) (w 0x5c4032808b072e 0xf4c030818f03b2 0x300a030c0030072 0x264c10986350832)))))) (q (q (q (q (q (w 0x1841b689190e1e 0x63c0ec80650116 0x186001803907a6 0xc8c0118bb105b1) (w 0x4ac38080510322 0x22e109870e80cb 0x18408680650e29 0xe5c1e980030132)) (q (w 0xe8a001c03902e2 0x13bc1d640398ea2 0x2741e9861e80c3 0xc04b8144813f) (w 0x6540b482e28153 0x54e02f874903e6 0x5c6095871d0739 0xb3c16982350ef1))) (q (q (w 0xa44083815302e2 0x25c02f828d02aa 0x127434e41538006 0x1dec15f8927132e) (w 0x554059838b023e 0xc0488231012e 0x4ac380839902a6 0x1c041d980970072)) (q (w 0x5c201cc12b0006 0xe43ca839d01b6 0xc02d8003012e 0xf8c5a086488073) (w 0x41c08683cb0db6 0x2341b487d705b6 0x2cc05480910716 0xe404b815500b6)))) (q (q (q (w 0x9ba046c1530006 0x66c02d8367062e 0x2cc04b81550c9a 0x2dd404686a902a6) (w 0x18d201cc0030072 0x1374355408d89d2 0x18d42d78269005e 0x1d4a054c0390006)) (q (w 0x267c185859f046a 0x6044eb41539112 0x9fc4eb415582d6 0x5542cf87c3011e) (w 0x132c1cb847d00aa 0x246401e815308a6 0xf6095805b08ca 0x15636c8a111805))) (q (q (w 0x264c11889fb07f5 0xf44c9872900aa 0xcbc0168323005e 0xc1c583cf065a) (w 0x27405483170072 0x1840a2403d8072 0xf4049803900ab 0x98c339403d8006)) (q (w 0x4ac01e897680c3 0xc06d800300b6 0x54e42f83668153 0x18d4321841900b6) (w 0xf4c0a289d509de 0x2a401e80390006 0xf6001803d10ba 0xf40868039013d))))) (q (q (q (q (w 0x13bc0a2409f8006 0xc04f80930153 0xe01c803d021e 0x303c36c8b3d1805) (w 0x1bfa01cca710e52 0xf609583d107da 0x18ca04fc00307a9 0x1d6087863500ea)) (q (w 0x3e20aac3a101d1 0x18d201dc03b168a 0x4ac16c416b9256 0x60609583f082e3) (w 0x55a0c7c12b0dfd 0x4ac48541578256 0x80e09586e083b3 0xfda108c12b11f1))) (q (q (w 0x4ac37e42358256 0x9460958974848b 0x29aa12ac12b12ed 0x4ac53d425b8256) (w 0xa2609587da84df 0x2de2146c12b107d 0x4ac48e42ad8256 0xb5609588a08597)) (q (w 0x1a16bc12b1145 0x4ac14940078256 0xb6609587308527 0x1c02171c12b1625) (w 0x4ac2cd42f38256 0xd4e09589aa8617 0x165a1b2c12b077d 0x4ac36343818256)))) (q (q (q (w 0xe8e095851a873f 0x129218ac12b0629 0x4ac24a43b58256 0xe1e0958386877f) (w 0x15ca1e5c12b09f5 0x4ac46043cf8256 0x4ae095818487a3 0x1c520c2c08301e5)) (q (w 0xc5ae43df8fb2 0x2942f243e39132 0xf8a1f6c2c50586 0xb141c643f183b2) (w 0xb0c05243f7858e 0x197a202c65d058a 0xb1442d440789de 0x13b43324431858e))) (q (q (w 0x117e1fb85e488bb 0xfdc20083390bc9 0x207219cc2c7058a 0x19b433482c9058a) (w 0x5c40d9834687ef 0x13bc32f87210df2 0x13a422e8667089a 0x2074333445d87ee)) (q (w 0x118e36f866288c3 0x19b223cc49b0ccd 0x80422e86450ff2 0xd1a23ec6690c26) (w 0x1be439e81710326 0x199c390844d0cda 0x22c274820108fa 0x191430986690496)))))))) (q (q (q (q (q (q (w 0xc2a203c40708ba 0x11344cf445d889a 0x1256226856488fb 0x1eea218c4310cd9) (w 0x19b4230844d0626 0xb2416284310cc2 0x197c27486690496 0x101c276866509de)) (q (w 0x202c2e244078cc6 0x37c06a89010c8a 0xfdc333446181b6 0x199432e845d0933) (w 0x118a22ec65f09d6 0x117424ec2c3058a 0x1274334445d8cd2 0x12b6209885e894b))) (q (q (w 0xcd4309820108c1 0x7c06a8901095a 0xcb43ac85ab01b6 0x11741cd84a50cba) (w 0x1e0200fc6630cd2 0x104c3ac445d812e 0xb0c231818c88c3 0x101c3168669058a)) (q (w 0x12961c685e488c7 0xb1402e896b0ee9 0x18b427586650592 0x199424a8667080e) (w 0x126a24ac65f09d6 0x118c32282c9058a 0x221419781ce8937 0x199c256c44d1086)))) (q (q (q (w 0x199424a86130936 0x101c316865f09d6 0x254c33644958cba 0xd9c17986630b12) (w 0x126e32e84630c8a 0xb1c162805b0949 0x118c322801f0cc2 0x17fc25244b78cba)) (q (w 0x18b416382c507d6 0x19842318645080e 0xcbc24d42c7803e 0x1254163865d096e) (w 0x191416482c508f2 0x25c19c42c788c6 0x7c33084630c8a 0x101c31684950cba))) (q (q (w 0x1984231864508be 0x12741638613003e 0xf741e6401f8cd2 0x1b7c33442c78882) (w 0xb2632e82c50586 0x198a19cc4e7003d 0x139433282ad0592 0xce432f8097003e)) (q (w 0x1992156c4070c5a 0xa8c51942c989ca 0xb26164801e8547 0xe0219cc2ad08bd) (w 0xf8c3ea87370202 0xb2400f84e70cbe 0x191419c86610656 0x40615685e5080a))))) (q (q (q (q (w 0x1cda156c2ad07d9 0x2244101c3e30406 0x37c195801f081e 0x40416482ad0cba) (w 0x7c2188660803f 0x197200fc4990cc6 0x1dd401f805d06c2 0x18b416282c30362)) (q (w 0xb2400f8613080e 0x1d6200fc3f70cce 0x49c16a4101886e 0xab61ca8170824f) (w 0xa22098c13116ed 0x2292161c42f0766 0x26944e842c5891a 0x23fa164c29d0d5e))) (q (q (w 0xe1c4dd432b8f1a 0xe5c1eb433982e2 0xce61c3833906c3 0x55a1c0c07117fd) (w 0xe1e22688851086 0x5fc0c1810b0701 0x1ed43d88157058a 0xff4325417f889a)) (q (w 0x1e343bd80c50c32 0x1354085843b144e 0x204c1c5817f09c2 0x127c059834b070e) (w 0x6ac0d982450e0e 0x1ed401083290362 0xce41a381930f62 0xce41a3882f089a)))) (q (q (q (w 0x23dc2e0417f889a 0xb1617988768307 0xd8c1ea80510611 0x1a3c21a430986d6) (w 0xf74355899f0606 0x175a19cc3f307d6 0xfcc1f143638462 0x113401689b88703)) (q (w 0x3c21c3c1b3108a 0x2b8c28540f18366 0xd0425843958da6 0x18241ca80e7128a) (w 0x1b4c3cb817915c6 0xe540e087870bae 0x7743e940e78f0e 0x1aac36d87a28383))) (q (q (w 0xe564e980e68683 0x195a1d9c5f11281 0x13bc31f43cd8e2e 0xfde57280e687db) (w 0x10a2202c11d0515 0x7c1294407803e 0x10a600f853884a7 0x147a218c01f0a85)) (q (w 0x7c286443b803e 0x8de00f823688bf 0x57a231c01f1271 0x7c55e415f803e) (w 0x86e00f821a88f3 0x8ca064c01f0191 0x7c2244233803e 0x125600f854e8893)))))) (q (q (q (q (q (w 0x1ef21f0c01f07c1 0x7c0df4499803e 0x102600f8408837f 0xcea002c01f0009) (w 0x1c9c365401f803e 0x67a19dc3170632 0xeac2fb8599019e 0x10d4086811d025a)) (q (w 0x126e06987fa833f 0x15ec0f282b70326 0x1e640ac814d0296 0x68c05982631012) (w 0x15ec14e82bc893b 0x4543c5849d093f 0x17dc39481a30166 0x12c606f828c894b))) (q (q (w 0xef40a5827f0a01 0x1ca40ec82d712e2 0x2774502894d01da 0xc3c3f28093020e) (w 0x103420880290962 0x37c41787fb0736 0x25341e8888684ff 0xf5416d80a50166)) (q (w 0x26441b81810b32 0x1fec33d827f0bee 0x1f944178317065a 0x1aac06f84b10822) (w 0x223c252427f8736 0x634394430f8e52 0x1292258c357094b 0x17da252c35707c6)))) (q (q (q (w 0xeac591811d0f3e 0x216c36943ab8d56 0x5fc36583190d56 0xe2c252867b05e2) (w 0x9fc34e83d907ae 0x1ca41118a64896f 0x12dc175830f0b6e 0x22c2187c3d9094a)) (q (w 0xf741d586ab04fe 0xce434e430f861e 0xf8c1ab818d04fe 0x17401e43398962) (w 0xf8c19c823f0132 0xc3c1ab818d0962 0x138423985008673 0x7d41e887ed13e2))) (q (q (w 0x16640d6804f143a 0xc4c36586ab0872 0x9fc33d869d0e52 0xc4e19c823f0bee) (w 0xc4c1ee819f0d55 0xfea0cfc27f0d3a 0x8dc1d384a70676 0x154421f8371092a)) (q (w 0x10641e286b70142 0x19ec36980990627 0x1ca435583ab086a 0x9fc34e830f0672) (w 0x16641188ae88677 0x16dc134833b13d6 0xeac20c84350626 0x2cc36987290d56))))) (q (q (q (q (w 0x19ec34e863f033e 0x14820cfc27f0672 0x9ac24e851d08ca 0xafc15e817903f2) (w 0x17dc3c5829d022a 0x25c2bd80b30b6e 0x67c12581a3012a 0x182435b830f0672)) (q (w 0x222c3694115878a 0x22e125808a82f3 0x2402062c0ff0189 0x3645e2419f81fe) (w 0x5560aa89f484ff 0x20a20dbc1b70289 0x1a32187c3e3022e 0xc20843138d76))) (q (q (w 0xce619680db179a 0x271c2cc82f30fad 0xbe614880b305f2 0x240417c877b0a55) (w 0x63419c839901aa 0xbe61cd829106ae 0x1a3c0a782f31615 0x43448083b50e2a)) (q (w 0x1c40e481b48677 0xcc1838031066a 0x14417982c50322 0xcb412a4191865a) (w 0x6340bb8856836b 0xd5c0c6883d06ae 0x6d402e86dd0166 0x16ac1ab818d0322)))) (q (q (q (w 0x10441cc833b0826 0x10dc19c832d081e 0x103c2088399059a 0x1440ff4177865a) (w 0xed43bc877b04aa 0xd5c0c6817704a2 0x10441cc833b0b56 0x1f9a0bbc339065a)) (q (w 0x195a0c8c177004a 0x94614281c9970a 0x5dc17c896d0eb1 0x18c44b18188858b) (w 0xa2404a81370c46 0x5c42ab844f14be 0xcb4012802b058a 0xbe406a87590322))) (w 0x9bc33902ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14161666199),(2,2028481147634191950832189986496518),(3,4239479217460481894408915371786376),(4,129205167079583),(5,16949685328359529442341665865445228578),(6,127005875372078),(7,7674777867757506666632),(8,69521389070625237620080840),(11,102816619585687),(12,584374197137547163711541747852),(15,20771540456126849160964872106924048409),(27,1277980),(28,1053968768856883248),(29,61964384996721368115658894),(30,8006855315719552426126),(35,508966138433372199),(41,103911432511520),(42,14362787999),(48,101711335612445),(49,93468018745393),(50,7822351841238105399441),(51,6493965560761608634401),(58,119858981896246),(60,2312442300960211771139970346336296),(61,282280555164973319511150526504),(64,70125667499463421895819379),(69,15436562487),(70,12214755424),(71,12148154512),(79,972895730905170071),(81,508960089508986894),(82,355825057190502431),(83,563012078982660125),(84,1753143),(86,118208238706841),(88,8634004054888310759454),(89,1425454),(92,65289816399338940839149704),(98,981886983817388059),(100,14351832620417824284678),(112,544759510679549847462653173908),(114,5829734127279257632800),(115,5755888612435936149530),(116,995415378846400626),(117,6863013051470286495859),(119,8117274542246364086417),(120,15772434619),(123,981897974974750798),(126,66497783078335928956305556),(128,986404880721215644),(129,720663361889681553),(135,12214255649),(136,563003285104222237),(137,68312352552513622515048562),(138,118210050277488),(139,119861331779699),(140,126458467868762),(141,508960089374588960),(143,10470228001),(144,569518614619144127645485342746),(145,10470162465),(147,562081301574764766021884788850),(148,113809923719201),(149,1049437680969285774),(152,968374535870193809),(155,1035948324711489650),(161,12214255646),(162,1753174),(164,14905419600110310195234),(167,113810057846817),(169,7637861851712319094816),(170,995415378645115086),(171,12081004712),(175,31133529438104465258635282),(176,11745468561),(178,127006881996969),(181,981884780230918176),(184,14228750536),(186,119858982183002),(187,986402130129797234),(188,504456490687004704),(189,31738066224965565326655522),(190,53801811172329814988398618),(191,1058472920454709362),(192,119311441690777),(193,55011880739619909933645856),(194,56826191963904516446953612),(198,102816619053134),(199,977397681265098894),(200,986402131337994354),(202,113811266068653),(206,1058472919918108847),(207,10469253151),(208,61576610971680),(209,102816619552880),(211,1058442131310518414),(215,5313220801711062056992),(218,120410416038030),(219,8486484176283508367392),(221,14027440272),(222,4169401057656271274009),(223,247617327702668350371729219610),(224,1035928531555762223),(225,990903529056141345),(227,129207784415402),(228,1053944573560586298),(230,8523413693231168676015),(231,1058470170803470504),(234,8043618164839402651680),(236,14564384972),(237,8043618153843279872031),(243,788217349924118560),(244,1049465171444301974),(248,8338910223695510675570),(255,95667175784480),(257,1040453024387555530),(263,12148154542),(264,121510733349021),(265,15435522103),(269,14942074387581001416719),(270,62129386946607),(271,100617462112370),(272,102816485367922),(273,102816619585650),(275,6936818044912748806259),(276,102266662445171),(277,1040455772025577647),(280,10671595665),(281,37480722275694266527842348),(282,14564294809),(283,309519468192151216123768569928),(284,8523229028602338467990),(286,1035896640617816155),(287,12550791327),(289,66196436693305054948753422),(290,1040449725315334286),(296,8633913946608322887706),(297,1787984033285242952),(298,986402131404865678),(301,842273747646120104),(304,842273745968218226),(311,6899906535768945041562),(314,1058472918307430542),(317,977368534273679392),(319,102814739865633),(321,571996610391591634844800704626),(325,37782510941182860168790047),(326,986406526230118514),(327,102816686727334),(328,963884131993116827),(329,8080516178031825715357),(331,279807093639018061920951697442),(337,32438948716573),(339,986406528108871734),(342,986406530055766216),(343,941311152100073542),(346,103916332548273),(348,8523224525002308313241),(349,968370137822847009),(353,995415378846384278),(355,532369531115719110605301997600),(356,102816082034749),(357,986399382491603098),(360,8523359645636184432812),(362,6936818041063652671602),(363,69823546729544850863652978),(364,103916399558813),(367,463918595744325646),(369,98967926169768),(370,12027736550504451858438),(377,116562259992721),(380,8080624277617894449266),(381,932341340938920081),(383,119857371389982),(385,69823841881953629843873951),(386,15637995687),(388,7933045821430000337094),(389,129207784661199),(390,8080624250677779161202),(391,8523377664983972364403),(393,14362239088),(394,39216931939441972540383522010923368584),(397,8338910223695779127410),(398,1486246157188956235),(405,8043483039808151478304),(409,1053962173599563979),(412,14698537119),(414,100066229706806),(416,963853890657943631),(417,8486484176285388226592),(419,129207784546474),(423,986406529652744306),(424,1053944570674798635),(425,842273747042107549),(432,972895731307430002),(433,87420906111004),(434,824257699667894444),(442,941311152100073486),(443,62129655373841),(448,127008023109785),(450,1040432681274695731),(451,129208119943282),(454,409872651033993247),(456,12550627421),(458,56220880485830670477393952),(459,118211795902578),(460,120410819158130),(461,120410953375858),(463,119310703116439),(464,119860996235379),(465,1067469673812541582),(466,819738701508083743),(469,118210050261025),(470,12215115830),(471,1058470167917543566),(472,8486484176836486152307),(473,7600707130046829297689),(474,120410416414877),(476,119309226369078),(477,126454307012669),(479,8523382166934332252302),(480,113813212414094),(481,73752592532275843088703636),(485,8523391177982414659698),(486,6862751806949716910105),(487,986403781008228509),(488,98967926202513),(495,842269348189184030),(496,15052993577442018517068),(497,127008090284239),(500,360331405596942367),(502,12214730839),(504,127008023109836),(507,65892213057609725957636127),(511,1053929182612791326),(514,4612122917624860860447),(515,307039356319764441765379637276),(516,14315123814493904920648),(517,990912328639266987),(525,436899196600541213),(526,69823399137573463825432678),(528,30239791243289),(530,29319845736439718850330655),(532,1747451636638908488),(536,1837523629186318408),(537,14832844956),(541,1769969634775760968),(546,8117414155484147163281),(547,914281307998478367),(548,15052993577442018426905),(549,129204361674911),(550,129208120270962),(551,15705358563),(552,15436898419),(553,15705333875),(554,129757607059571),(557,4612203985716956848159),(558,986406528176349298),(559,213857293451270),(560,14698561629),(561,15089702383366206349318),(563,32040223802814887383883816),(564,4169450606049473716295),(566,128657223237738),(572,15053106169082507141192),(573,711647914283884559),(574,71032915266509249380204658),(576,1044953323332116595),(579,508960090381090833),(580,1621353597059530792),(583,73753035258635561605455986),(584,837722862441324602),(586,30226429398166602210934808),(588,123315045737123898165157920),(589,842273747042017394),(591,842273743283093536),(592,562982392705581082),(598,1058472919918108786),(599,788217356501598353),(601,15772434607),(602,1040418382992457758),(604,15906717868),(605,15906472108),(606,508966138030923808),(610,1753203),(611,129207784538284),(614,134705409581170),(616,124808731189362),(617,134155586912370),(619,134154512908402),(620,8338730024728659574810),(623,16443416690),(624,16443154546),(625,120409074057391),(632,1837531326975754294),(636,4612167953620597694493),(647,563012083009683516),(649,113812742430862),(650,15089887040847405711394),(651,68723436503066),(652,1017933926738837618),(657,914292853273387022),(658,113811198918822),(659,129208053096635),(661,95665095409696),(662,90068884532268669761585190),(663,968374535870169230),(664,12415533088),(665,851239157404917786),(666,1058442131243597990),(669,3187015),(674,981886980864598043),(675,7453272829182474403985),(676,481935743771099215),(677,3187019),(680,436899196936232992),(681,120960977551517),(682,68723436552224),(684,1058459725644046478),(685,70730204155713533350690847),(686,109412682432649),(689,96217939026070),(691,8670987639217533354032),(692,1017933376915914866),(693,927820695592099855),(694,508955691529609264),(695,66196141946244982651985978),(696,126458199785502),(698,15089999657227509891106),(700,96768164479022),(701,103366643867762),(702,1062978720179241074),(705,1058460275534569670),(710,127008761045161),(721,563009333559517244),(725,986406529451376754),(732,62129655382063),(740,126458199769116),(743,968391028141899890),(748,1035946126091075698),(751,134704335896755),(756,1017928977057505394),(757,15704367200),(760,13825605713),(764,1058448728514699406),(773,129205234262175),(776,115461271756914),(778,127008761307337),(779,134705006485564),(781,837748698749599760),(782,1049465170907709608),(784,118211393167510),(787,1058448729051447410),(788,114905475383328),(792,995409330659524750),(800,977343248056573984),(812,91268995489841),(821,1053962173397565454),(830,62126433755153),(832,126458468679770),(833,563012079788089376),(834,101713214660640),(836,15436791923),(839,10604445729),(847,15435980896),(854,563012083009585199),(862,129206643695786),(864,842273746773524594),(865,115461003321458),(870,837756401773445150),(872,8043753311868605218931),(875,986407080079966322),(876,126456052187152),(877,117657945636953),(881,113813011112078),(882,1053962167894270027),(885,932357836364963985),(886,62126165327889),(887,837722313356206107),(889,53332220182559),(890,569518311243621778656233906208),(892,124259244089458),(893,6752183903911109984282),(897,8117414156033902870561),(898,1035945575932575886),(899,8154429267762761384050),(900,62126165450784),(901,8634058124475138965600),(902,85769423659067),(903,126456320933946),(905,481917598943272974),(906,10604380193),(907,562982392705572889),(908,68723436617776),(909,62125561430054),(911,539798076791232858629538791456),(912,1058472920455127154),(913,68723436617760),(914,1044962122311065775),(916,15436529776),(917,93469629595694),(918,1022376496222134319),(919,932341340871843994),(921,52780517949472),(922,8043428996612623147089),(923,1040449725382910154),(924,788221202644033568),(925,117659959279646),(927,14362787964),(928,1040432131183337622),(929,247605237042488134778759692312),(930,113810192195741),(931,113812004143263),(933,6899902026671154905142),(937,96218006151322),(938,129204361732241),(940,14765744338),(941,86871082672158),(942,12617998514),(944,102816283885727),(945,96217939001494),(946,73752592550288586625744955),(947,932341340804694166),(948,9003029041347177382002),(949,62266395009605503776317472),(950,968388282987126926),(951,14832607381),(952,13960339654),(953,1044962120432017583),(954,1040432130981970062),(955,1040443126635159694),(957,12483526717),(960,986406526565662834),(961,8634004030148695564336),(962,113812004274351),(964,8486340030308973068315),(966,14631010397),(967,986405979695562867),(969,1040432126820319264),(970,14295900304),(972,69520134538887693346340978),(973,792727553399988360),(974,995357646566055968),(975,968376734893449369),(976,508966138030710801),(979,481917598876090382),(980,8321900591),(982,1058466323385000050),(984,15772434587),(986,15772434575),(987,981902930159935603),(988,1058448728581857422),(989,8338914727845095194738),(991,463901001410535438),(993,96218677321870),(994,96218408771726),(996,120960977551519),(997,9664077871),(998,972895730905194646),(999,8486340044054076768371),(1000,563012083009585200),(1001,1035928531555958934),(1002,1040449725315760270),(1003,13960339611),(1006,711601729627750430),(1007,990894732963119137),(1009,1017933926738862194),(1010,120410617782426),(1012,120960977657970),(1013,837770147146154099),(1014,124257364779122),(1015,842273197621723251),(1016,1099002568590942322),(1017,8597223188624259342489),(1018,87971601793169),(1020,4612167936026800947247),(1021,842273747041992818),(1022,846779546565165170),(1023,436899197137412125),(1024,119311374598343),(1026,986407080079573106),(1028,842274297670320242),(1031,6715263390866586460175),(1032,8523382168583667310797),(1033,1017928976990388338),(1034,562999985160208415),(1036,986391685037965471),(1037,508960089509019662),(1039,4612199482117329477663),(1040,414381198463688735),(1042,1103511113872875695),(1045,1058472370632253585),(1046,563012083009724445),(1047,120410953048178),(1048,508966138433773641),(1049,508966138500882511),(1052,986406529921523826),(1054,102261024227360),(1057,124257096343666),(1058,1058472919582457970),(1059,563003285842886688),(1060,8486011236743339434016),(1061,4169319975268645077023),(1062,563003285641101341),(1063,968374537346556018),(1064,8486340005566337114144),(1065,120410617757883),(1066,113810125045910),(1068,102261024219168),(1071,114905475416096),(1072,1035941726299537583),(1074,114363102503057),(1075,126457663111246),(1078,1053911038724636732),(1079,53332421574685),(1080,981897974974726225),(1081,1058472919582482546),(1082,508966138030972975),(1083,129206576603281),(1084,126457662562382),(1085,8486331036855090659496),(1086,6863017558368448749683),(1087,414381199000559647),(1089,4612194984015663063087),(1090,127008761110697),(1091,986406527706718322),(1092,1044962122311327951),(1093,563003285842821152),(1094,128108541313191),(1096,986405980031377523),(1097,770141927713792017),(1098,15839617250),(1099,121502545084448),(1101,65289927304959721206308938),(1102,120960977641586),(1103,990912328974811250),(1107,842273197286178931),(1108,124259109847154),(1109,103366643785882),(1110,8671010163818981802098),(1113,481935193277063238),(1114,126454307119132),(1116,544757697290793403921059741836),(1117,126456320385082),(1121,118761684885575),(1124,127008761372873),(1126,972895730301067417),(1128,129207382007965),(1130,129207382007967),(1131,129207382007995),(1133,824246703410585742),(1135,508960090113040416),(1140,129205234262173),(1141,127558852821063),(1145,534854176828936409132123234440),(1146,481935193277063182),(1147,563003285104230429),(1151,508960090381475872),(1152,10604478497),(1153,87971601793039),(1158,127008023060630),(1159,932333094467453073),(1165,65288746528717261354746001),(1168,15089945614031377539106),(1169,103916131229862),(1171,62126433886240),(1172,819708464737247286),(1174,70730203939502264035172411),(1177,927841585306673206),(1179,3579060207453001220110),(1182,1058448728716075162),(1187,32988905865241),(1190,102816485294234),(1194,113813011087535),(1195,119861331804371),(1198,101712409255968),(1200,11812519982),(1201,129206173704365),(1202,91812442529806),(1203,563012083009724433),(1208,103915862720668),(1209,103915862761628),(1213,1035946125889749142),(1219,563012079787966481),(1220,968374536943952026),(1221,1040432681274695830),(1224,53330005327897),(1225,126458468417626),(1228,15906611372),(1229,1040455773166624934),(1231,8523413693780991590574),(1234,103366643802269),(1235,11031603344631304355874),(1236,508936997617008665),(1241,128107534688406),(1243,9003047054645235482792),(1251,32988503212049),(1256,85770296361021),(1257,837756402579406875),(1258,119861130215514),(1262,986391134678106271),(1263,96768768688283),(1268,4612194984015663161404),(1270,1040455773099507878),(1272,102816753819818),(1273,101716571013289),(1275,842269349196808334),(1278,87421577068602),(1288,4612194978517701885969),(1289,7600567523956274872380),(1290,8634058079940488413244),(1291,783695062222987296),(1293,927843783054589984),(1299,1058472916629209118),(1306,562982392370028573),(1307,65288783476248604570755208),(1308,7600878300365559554063),(1309,53330273763357),(1310,8633513125693006331918),(1311,68725987016733),(1314,126456052301854),(1318,11812593819),(1319,13960339627),(1324,1053967119656853683),(1327,1058472370632253582),(1328,8634098664021563957402),(1330,118209782366361),(1332,124806650757288),(1336,15436529760),(1338,4612194978516896579613),(1340,129207314825403),(1342,842273747780321437),(1348,1040432681274720431),(1350,124806986391724),(1355,981897975645864011),(1360,98967590600800),(1361,1035926881885814886),(1365,32989040074777),(1367,101716973568151),(1368,355810761995763743),(1371,1067481765285863566),(1373,87971601760401),(1375,113260167282749),(1379,1103503417291497651),(1381,15436791990),(1384,842269349196734606),(1385,127005875372207),(1386,6863017558368784269427),(1387,65892065542198983366279192),(1388,824254950418817166),(1391,129758144454826),(1395,981834200749834272),(1399,584374197137547170308611612812),(1400,66196547657538609962229900),(1401,2914842299064660647967),(1402,2914833288017047978015),(1404,7674566196924947480712),(1408,6973711525362110013470),(1409,1053955570891857998),(1411,7859141725703172726934),(1418,100066162270238),(1420,15436529779),(1421,1053944574902657067),(1423,7600896314764337471503),(1424,128658296430698),(1427,126456052252696),(1430,927827291655610446),(1431,85769423954013),(1432,963853891463290969),(1433,15436791932),(1435,128656685768782),(1438,4612194984015662809105),(1439,4612194984015662800913),(1441,4612194978517702271008),(1443,981886981669904411),(1445,1040449725315760273),(1451,15435980912),(1459,391232578355881277534075486238),(1461,128658297241706),(1464,15436791920),(1465,118208171581473),(1466,129206576603295),(1467,968374535937319057),(1469,118209782218911),(1475,15436054643),(1476,1058472370632253615),(1485,15772278959),(1487,6752314571529672384654),(1488,87421510402193),(1489,98410250453018),(1492,56825306493165181198278796),(1494,113260301500449),(1495,1035914782559707169),(1499,824246153520562329),(1500,968387731620356250),(1501,126457663250569),(1504,126458200187035),(1505,10201727009),(1512,544757697290793402271590973580),(1518,1022428724232855659),(1519,837769595913158688),(1524,1053944577855815738),(1526,837748703111888945),(1527,563012083009683515),(1530,70728875764892618084179994),(1531,70730204155664050361434138),(1536,128653464518689),(1537,15436529788),(1539,113259361976353),(1540,100065759592505),(1541,128652524994593),(1543,128658296979562),(1548,14832845001),(1549,118208171581593),(1551,87421711745057),(1552,100615985537177),(1554,119857371365409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dec20980c104a1 0x135c10b802b108a 0xd9c1a48171077a 0x6441968025026e) (w 0xd5c0c680d50eb2 0x164209bc17705f2 0x23dc2bf4177938e 0x1dec3e582be8313)) (q (w 0x16544c386c88323 0x1dd445d8b5709ca 0xac09b81910166 0x13940904191804a) (w 0x1dd43718171116a 0x30409b832d0dd6 0x2d5a090c0250056 0x13940a287d510a2))) (q (q (w 0x4dc012832d09ce 0x24040c881210166 0x1740ff412181b6 0x1dec090812900a2) (w 0x3ae07582148253 0x48609081290369 0xcb4094c05d04a9 0xc220c8c12101aa)) (q (w 0xcb41e782cd05ce 0x7fc00187ce83ff 0x85609b8689026e 0x35409b832d0f1d) (w 0x8ec11442518242 0x13fc09d825d01f2 0xc22988890702 0x14400e805b11a2)))) (q (q (q (w 0x1f541f1820303fe 0x3540c8821504a2 0x48609b832d0242 0x9dc4d983ef0a01) (w 0x4dc4488353076a 0x64619688530006 0x52c0b68531051d 0x1f2c14c819112e2)) (q (w 0x9540288027029e 0x1f4c56380b30672 0x224410188530006 0x37c196840f026e) (w 0x48406f81290242 0x1dec15f4121865a 0x35406d80df1202 0x18d2094ca4d03ee))) (q (q (w 0x4462e086430222 0xcb402e812904a9 0x17ec05385bc8253 0x18d42438584814f) (w 0x16c0a741378c7e 0x80c58c416d836a 0x48419685ab081e 0x14427781368323)) (q (w 0x4840a2816d036a 0xcb420784130322 0x114404582a6826f 0x94090830b14be) (w 0x2b2a0b6c13701be 0x113c0c8cb190f76 0x48409b80df02da 0x13bc5fa862a82db))))) (q (q (q (q (w 0x35406081290166 0x943ea814501be 0xac19688450242 0x514273816d026e) (w 0x4dc012816d0faa 0xe6c2064121865a 0x130c23581e28253 0x5b606a82ca826f)) (q (w 0x6d632d8263093d 0x20240ac87a903c5 0x196c0c6804b036a 0x85608e86ae83ff) (w 0x7fe14081ff0165 0x1ee422786e509b1 0x9435082bf03ee 0xa743fd80c109c6))) (q (q (w 0x88c2bd8a89035a 0x63414081b503fe 0x2cc3d482be836b 0xa7406c829b035a) (w 0x88c0da85fb0af6 0x4341118760836b 0x6d60da82150bf6 0x7fe06c80cd0ef5)) (q (w 0xafa10ac4eb0d21 0x29340fb81ff021a 0x42404b82148453 0xac02c87750d92) (w 0xaec0f342158452 0x36432d86430e7e 0x11244234215842a 0x8ee22688128453)))) (q (q (q (w 0x178a128c11d0bed 0x4742fd4255823a 0x9f411a80be8513 0x9f653481ce846b) (w 0x92604182710491 0x12c138c3730485 0xb160d88ade8577 0x237c11782fd02f5)) (q (w 0x262a0bdc2bf0582 0x8cc41942398472 0xbe610382050912 0x130c26081c502f5) (w 0xb9400082f9057e 0x10ec20c853b0abe 0x23d42a8843f0852 0xdcc1f383e506be))) (q (q (w 0x22cc11984c08003 0x51c24484c2838b 0x14ec2af82e5038a 0x106420b84090876) (w 0x1241b983e707ca 0x1fc03e41478002 0x28f4438835e80fb 0x8ce105871480ff)) (q (w 0x1fd2172c4db0a0d 0xf8a17cc28113fa 0xb2a01ec245007a 0xca44b142cb864e) (w 0xf6408b83da85fb 0x165409686a6822f 0xc265d786a6825b 0xb8a12ac2550c99)))))) (q (q (q (q (q (w 0xc2e0f981f5030e 0x2432196c5531201 0x13a4184810f012a 0x48406a870709ca) (w 0xcb4480868f0422 0xa2614486ae865b 0x3bc07c80830569 0x100c1ea43358066)) (q (w 0x1bc0368301066a 0x2bc40c08171002a 0x4340198029064e 0x35438a89010d1e) (w 0x43a193c901065a 0x24c5db828d09d2 0xb5c188806e865b 0x10b4108844f1072))) (q (q (w 0x4a43dd87ad0856 0x134019810f09d2 0x4341968bc316ee 0x24c0814311864e) (w 0x434188811f0246 0x40e19380db064e 0x47c0498abb0245 0xe0a188cb73021a)) (q (w 0xc9e0bf83a105a6 0x30941b688b31802 0xbc416d8bad0206 0xc4434780950602) (w 0xce64598c00865b 0x2eb408182af1849 0x1faa157c31105b6 0x30040bf889508ee)))) (q (q (q (w 0xf5c0c0834b055e 0xc443478095065a 0x1a3a157c30105e2 0xd2c1c1432d87e6) (w 0x9c05580668677 0xd2435e80ef066a 0x43444a84550706 0x1c5448080330d1e)) (q (w 0xabc19d83d30476 0x19e188830105e2 0xbc4033832707ad 0xc44081832d0602) (w 0x40c612836d0672 0x19e16d8311175a 0xf52157c3110659 0xc9e2748301872e))) (q (q (w 0xf440348aaf146d 0x5bc2be8c008673 0xac20081ed0632 0xe0c07a834b0182) (w 0x1b400980150156 0x1a3c086804f0672 0x1c544808033175a 0xbfc2a484b483db)) (q (w 0x1c6412688148673 0x7b4059424d8402 0xce408e86ab049a 0x1b440aa808b0512) (w 0x43c5d68103184a 0xf6412a868f119a 0xc4415783d50716 0x2334087832700ce))))) (q (q (q (q (w 0xc443478067055e 0x43c04a85ce80cf 0x135a0aac4ed09ca 0x55418441ed89be) (w 0xdfc179818107c6 0x19c188868f0e2a 0x55602b80b280cf 0xf4401f87bf0165)) (q (w 0x2ac03b806f03ee 0x1ca126c0330106 0x38407782b5004a 0x93408740ef8066) (w 0xcd2126c10d012a 0xcc03b806f004a 0x3d412683d8855f 0xc240a7802505e2))) (q (q (w 0xabc00a803307e6 0x19c38a868f1202 0x3ba126c311021a 0x5bc05581f5041e) (w 0xac17888cd07b2 0x93403983350fae 0x40c1578013002a 0x2404019868f07e6)) (q (w 0xc4408680670e2a 0xef405b89b681df 0x3c0b882c30026 0x3bc60c801110ca) (w 0xfcc38a89010206 0xc4408680670d1e 0x20418287ea801f 0x4604a88cd04f2)))) (q (q (q (w 0x3a4077c4e9021e 0x5be007810307c6 0x7d613c87f30101 0xf0c180424d812a) (w 0x5c455b8354855f 0x91c12080bb055e 0x4c00a81d102ae 0xac0378073108a)) (q (w 0x3d40e180e1004a 0x3c0818067021a 0xc4438a89010066 0x300205dc0ef02de) (w 0x9c05988450e26 0x7dc1e8803f0052 0x434055807700de 0xcc007825500ce))) (q (q (w 0x2ec04180ef0e2a 0x2f2055c3111202 0x2f60098077030e 0x55c15a81d70031) (w 0xf641758171017a 0x3c033810d0156 0x20c0b787150066 0xc4448080bb010a)) (q (w 0x5c40e98aee801f 0x1cc009801502ae 0x3c381802500de 0x5bc05d8083010a) (w 0x43448087150066 0x3e1f980670622 0x1a3a00cc1d70971 0x2be2007c311001e))))))) (q (q (q (q (q (q (w 0x84400a88390052 0x43406b81290b56 0x3c38a89010d1e 0xe1c2768308802b) (w 0x24040698627021e 0xbac1844067801e 0x6040b887bf062a 0x1dc1aa81f70316)) (q (w 0x2cc24d810f021a 0x1f7c042803f0a8e 0xacc15881570026 0xc40a780e90e06) (w 0x240401980d3002a 0xdd438a868f001e 0x19c6008c250972 0x1c0c1598bad007e))) (q (q (w 0x54018814f01d2 0x3c38a803301a6 0xac407940319202 0x143c14440738106) (w 0x1c0c025829d05fe 0xbcc5d680e903c2 0x61c1d58007010a 0x4c3cd806f03ee)) (q (w 0x6b401380b302ae 0x300400a81930352 0x1c54019807300ce 0x3c347890101a6) (w 0x2140034077821a 0x1b4199818705e6 0x5c2003c01300de 0x3a4042806505ce)))) (q (q (q (w 0xacc07c80f30076 0xc4014800702ae 0xcc033807300ee 0x3c086801501a6) (w 0x1e38a89010d1e 0x3c15980d31155 0x229c00340159202 0x1e007890101a6)) (q (w 0x55c00380951235 0x4343478715002a 0x24040698073065a 0x1e086800f0d1e) (w 0xdb41d587d10511 0x1e6c600806f03ee 0x4c00381b3004e 0x434069807302ae))) (q (q (w 0x1c54480868f001e 0x240438a8033002a 0xbe413f8104800f 0x43408f81230126) (w 0x307a009c00f000e 0x3c00380130f3e 0x49411885d4800f 0xb5a007cc011816)) (q (w 0x4e274827b069e 0x2ca00ac9f70165 0x59405940318bf2 0x19615082be8077) (w 0x19e09382b305a9 0x1a74036c2a50f25 0x1ce1cc88a880df 0x1de07f828b01c9))))) (q (q (q (q (w 0x1aaa041c1cd0165 0x1bbc34940ab80da 0x2f649483fc8177 0x3be0a0813f03c9) (w 0x262a079cb3d0b09 0x13bc31a40f58616 0xa2417f8bee8207 0x49e13c82b8824b)) (q (w 0x18bc2e08a750c7d 0x53e27583088283 0x5960f2835103c5 0x3d60b4823901e9) (w 0x1c8c40a82630709 0xbb4314877082df 0x9f20c3c3e307ba 0x113419781f110e6))) (q (q (w 0x17428987748317 0x1c05441a985da 0x2ca0e9c10f0387 0x5ec261419d833a) (w 0xf84278417b86e6 0xa8414f817b1242 0x10fc22084170f26 0x7c61b9824b08ca)) (q (w 0x2b4a11cc0f50165 0xa9433f424183ee 0x9f632382478f26 0x12fa005c00b0e11) (w 0x26213fc45708b2 0xf602b8245007a 0xcc04d89230309 0x1dd407a83d10056)))) (q (q (q (w 0x61602b816903e6 0x7ce1b78423087d 0x1454122c4490931 0x14d2135c1f304d6) (w 0x148c2b342af82a2 0xdcc07f8b1f0402 0x196032817a8563 0xab20bdc1590e35)) (q (w 0xab606a840d0596 0x1c8a15cc3d30fd5 0x109c0df42c384d6 0x1e743f440c38186) (w 0x2cc417877485ab 0xe6c121803f163e 0x6fa16bc64701fe 0x175c4e987590826))) (q (q (w 0x90c1b986090d6e 0x19fa178c0ff0096 0x15c1df42f98d06 0xbcc3b6817080af) (w 0xc261cd897a860b 0x8b4102820708cd 0xa1c40a8555124e 0xc4606582a50e46)) (q (w 0x5c218ac81f0c65 0x2ca193c1810f9a 0x13ac0a2432d9712 0x5e60bc869c8667) (w 0x1f219ac4e91265 0x117c49083930432 0x105c2048431000a 0xf94024843f028e)))))) (q (q (q (q (q (w 0x195a000c3e70002 0x161b986d308b6 0x1403ec27d0cf5 0x2ac357400590e2) (w 0x81c16040ab8c9a 0x120c12084c2828f 0x906445865a8433 0x9342dd427d8c96)) (q (w 0x183422083dd0002 0xf14232816f0d7e 0x183403240018196 0x405982010aaa) (w 0x1b4350400188ca 0x131413e81790002 0x6055800500fa 0x5d2002c4e90c85))) (q (q (w 0x23419a80051116 0x124432340018002 0x1b655585a8800b 0x91a03ec81f0da5) (w 0x21c4002807d06e6 0x5be0b78a16811b 0x19fc35f860d03e1 0x5be120807d02de)) (q (w 0x5bc325806f0d41 0x1be00080ab011a 0x32c1b984a10da5 0x19fc06584a0811b) (w 0x24cc4388005011a 0x51e1338146811b 0x1be40b881b1068d 0xd6a0b7c44d0e42)))) (q (q (q (w 0x5bc37281db1186 0x11041ee884b0166 0x19fc445873f1116 0x23403a888b0da6) (w 0x2aac25e849480eb 0x108c20f86f3054a 0x5bc34d84a9087e 0x1a7434a884b0166)) (q (w 0x275431983c50c96 0x23403a866f0d42 0x18d2000c06f0002 0x193405d86af0942) (w 0x312000c06f0002 0x2d5a037c0c101fa 0x21e45c3841911fe 0x1d600081190002))) (q (q (w 0x191c32b8b430cb5 0x1f61b9807c811b 0x128c1af84a708d1 0x712062c35d062e) (w 0x76c1f383e506b2 0xe2c2dd8441087e 0xafc361884f0542 0x69c56c806314d2)) (q (w 0x12cc062803f08f6 0x1b2436980ff0362 0x19fa03ec07d103e 0x19203ec07d103e) (w 0x1b4c1b98201026e 0x316025881f01de 0x2cc06282f90cf5 0xa2c599407d80fa))))) (q (q (q (q (w 0x23403e80c5828a 0xd9203ec0750002 0x226a07ec3d102c2 0x237c1ee81db0716) (w 0x24b208cc6e50da6 0x46420c88ff01fe 0x3dc5f74119811a 0x46433c867b0cfe)) (q (w 0x1f404680c5011a 0x18c261407d8002 0x140424181b1009e 0x94a046c4e104e6) (w 0xc742a6835f05ba 0x2b640ab40c59036 0x31401f8119834e 0x1a5433e858f011a))) (q (q (w 0x108c34c82a50926 0x1a8433788ff083e 0x19bc34e88710c82 0x3161008136811b) (w 0x23432541618096 0x19bc34e81610166 0x10a2046c69910e2 0x1fa064c0c91062)) (q (w 0x16b203fc04905c2 0xaf437d809504d6 0x32415286950c0a 0xafc103820500fe) (w 0x10fc2548423083e 0x1a7432586a1054a 0x181434a88710cde 0x1a04046869b0d32)))) (q (q (q (w 0x1d6000807500fa 0x124c35583110d5d 0x1d434986a30c9a 0x2054103807a80fb) (w 0xa1c1c68199057e 0x1abc152824b0e46 0x1aac54b86930d46 0x2ec03e86a90d3e)) (q (w 0x1d600080750c9a 0x1ee03a80011631 0x264c387881f1805 0x29c403a800100f6) (w 0x15ba000c00100ea 0x1d61ae843f062e 0xfc58f82750165 0x191c07f865b00ea))) (q (q (w 0x1c9203ac001000a 0x1ab4059407b8432 0x114c32d807b00fb 0x1432b80750caa) (w 0x1134158808280eb 0x9e4186407f8c8e 0x9c42688a890e82 0x92203dc0ff00f6)) (q (w 0x1dec4f68a6109c2 0x26c01580fd053a 0x1ddc32c8587057e 0xfc02180f50eea) (w 0x191c07f816900f6 0x195c00282d700fe 0x1fc32a865b00fa 0x195c002807505ae)))))))) (q (q (q (q (q (q (q (w 0x6fc2eb40758002 0xe5203ec9d300f7 0x39a03fc4130422 0xab4046c9d3165e) (w 0x122c24980ff00fe 0x13f41578ad480ff 0x8740598169091a 0x1fe241807f06e6)) (q (w 0x95c28084db003d 0xfbc175890d08fe 0x7e24984130422 0x12042db808d11a2) (w 0xdcc1b886b70da6 0x7a05dc49301fe 0x234468816d05ea 0x1b4c19884810b6e))) (q (q (w 0x7e24980ff0d6e 0xae4046c03f0485 0x3260b4877304ea 0xc741d4854b0851) (w 0x1bcc21f82f7066e 0x87422b83e906ba 0x7c06480b30096 0x124c1fc807f0176)) (q (w 0x1ce4369401f8002 0x102a05dc16900ff 0x28c01f87750eee 0xb6c15c80bb0f3a) (w 0x28e22981690456 0x3fc209821100f9 0x1ea03ec6b70c12 0x182407f89d3165e)))) (q (q (q (w 0x1f4156807b8d6e 0x2ee00080750916 0x2cc05d83730439 0x1d400084830146) (w 0x7e416140a3803e 0x1b4c2db81e103f6 0x12c30486b71636 0xdcc47583e88177)) (q (w 0x1c9405984810176 0x1d400f80a308a6 0x91c33d401f898a 0x7e03a801f0147) (w 0x182435b80c30da5 0x1d641e5879d0bae 0xcc40e740bb8736 0x30e22688851086))) (q (q (w 0x1dd426885f10119 0x55c17181cd0416 0x13f45698a89043e 0xbbc3b9408d891a) (w 0x1e7403e408d811a 0x1ec06a82ca80fb 0x3261b9893680f7 0x1f444e817100f6)) (q (w 0x51404680b30096 0x403a801f0176 0x104c47f807e80f7 0x9e404d407d82d2) (w 0x1d642688a890e82 0x122c07f872500fa 0x7e403c82bc80fb 0x2c6c15281e103f6))))) (q (q (q (q (w 0x32402586b70da6 0x1ec03e80b30096 0x2ec0a2824b0186 0x28c0008075003e) (w 0x1e240df401f80ea 0x3fc35886070ba6 0x1d421385d280eb 0x24844a385b280eb)) (q (w 0xbd41f784790022 0xafc3ce88ff055a 0x1ac436482a500ea 0x462728b570c0e) (w 0x22ea03ac27710f9 0x1a2400f80010022 0x4600f8879003e 0x1e61cd8461087d))) (q (q (w 0x194c00284eb028a 0xe6c36180fc80f7 0x41cd82430be2 0x20bc5cf407d8022) (w 0x10dc3d6844f0a32 0x1764206828d0fca 0x167203fc03f0736 0x4643d685f10312)) (q (w 0xdcc2eb408d807e 0x85c06a82a300f2 0x1fc046844f0a32 0xe6c361807d0086) (w 0x400f801100f6 0x118c1f084408087 0x8b414240498092 0x110415e83e11242)))) (q (q (q (w 0x23fc15f84230092 0x24dc59982a50093 0x13ac1b986b10c0e 0x1ec021814516e2) (w 0x10e0008011003e 0xccc1cd82710cad 0x1b5a03dc04b0ca6 0xc5c1cf80a505b6)) (q (w 0x3fc208828d0fca 0x354178407d8736 0x1ee03d839b00fa 0x12c49b837316e1) (w 0x10c059807b028a 0x10e0008011003e 0x249c0fb88870165 0x19fc152867b057e))) (q (q (w 0x10c33b83330c8e 0x46000801f0022 0x7e008869f0156 0x1d6421b82fd1331) (w 0xe6c3d68887058a 0x17ac17287f08087 0xa942ec8043089e 0xa94295864d0d5e)) (q (w 0x1aac055864d0d5e 0x7c05586a70666 0x642008c0010022 0x824032401f88a2) (w 0xb143aa84ba8087 0x1f63ce862e80f7 0x1f420780d50305 0x1614321807b064a)))))) (q (q (q (q (q (w 0x17f431f89330086 0x114c232862b0c5e 0x44410882ac8087 0x1a0c05980431192) (w 0x18ac321863f1266 0x131427480110002 0x7e0088001003e 0x123a002c00500f1)) (q (w 0x1b5c23887590c2e 0x1b4c152839b100a 0xfcc55585b68087 0xb5436982a50086) (w 0x11c4172848e8087 0xa941cd88050dae 0x1e41f9806c80f3 0x10c33f82a51606))) (q (q (w 0xa9c3dd844d000a 0x1600f80110002 0xa942fe86370091 0x24dc315863f0c86) (w 0x13bc3178933028a 0x160088005028a 0x21c2021c2a71595 0x2f2024c441108e)) (q (w 0xfac20e406d8716 0x131203dc46507c6 0x1fe1dc807d87c6 0x211a007c00f0d51) (w 0x2361bd8379046e 0xb9c0c0809f064d 0x2844364409f82e2 0xc7c1a4889e8147)))) (q (q (q (w 0x2cfc2c340ab9022 0x2f63db807a8177 0x2ca064c4b30165 0x6c405940d582c6) (w 0x3d60f780b281cf 0x2ca07ec1ad0165 0x16405940ff82d2 0x4460f580b280b3)) (q (w 0x2ca02ec05d0165 0x13c059405f80be 0x46610680b2809f 0x2ca0b0c20b0165) (w 0x1e140594163834a 0x5b622580b282d3 0x1e620b7c7c30165 0x7743e7417583ba))) (q (q (w 0x6063f780b282f3 0x2ca0c1c1dd133d 0x27cc059418993be 0x6663b380b28323) (w 0x21ea0d2c7750165 0x2b6405941a783ba 0x6c656880b2835b 0x2ca0dfc9550165)) (q (w 0x1d4c05941c59736 0x76e4c480b2839b 0x2ca0f5c7630165 0x163405941ef934a) (w 0x81649e80b283e3 0x2ca103c72f0165 0x77410741a38346 0x82e27180b28413))))) (q (q (q (q (w 0x2ca106c2fb0165 0xd94059420f8522 0x87654480b28433 0x2ca115c5250165) (w 0x2094059422d8a6a 0x90e0ee82828483 0x2ca0f3c1e70165 0x8fc059424790c2)) (q (w 0x4ae09580b2847f 0x2ca124c3d10165 0x158c0594195832a 0x94e3e280b2849b) (w 0x11f212bc3df0165 0x19c05941dd83ba 0x99e16480b280cf 0x2ca138c4af0165))) (q (q (w 0x85405940eb81d6 0x49e09380b2842b 0x2ca13ac30b0165 0x1d405942338466) (w 0x9f63bb80b280eb 0x2ca01ec03d0165 0x15c05941a98352 0x2ce0c280b280af)) (q (w 0x297a0c2c0070289 0x29a44f6428380b6 0x17dc34185fa850b 0xa4627381848517) (w 0x5fa04ec1330139 0x322121c44d0486 0x7c2f142a3889a 0x11c41ea42ad8c9a)))) (q (q (q (w 0xac643a8646855f 0xa5a143c77b050d 0x1432642b9894e 0x90e12180a88587) (w 0x90c27482a30115 0x90e125808b09d2 0xe740a882d3098d 0x48411d8569044a)) (q (w 0xaac14b4151889a 0xddc2c342258952 0x5545f684208477 0xfcc1f5818f0b4e) (w 0x195c16183e305da 0x92c38784ef028a 0xbb41e083f0831f 0x4a2162c05f052f))) (q (q (w 0x109c32585c301a2 0xb2647f89e90826 0xb243bd82310475 0x63c2f182c50c8e) (w 0x196c25484e90c9a 0x51412186550cae 0x63e125870f09de 0x2ac1ee88470c95)) (q (w 0x13bc0a283f107c6 0x1934274808b0586 0x8dc21e423b8cb6 0xb4c1818182846f) (w 0xac40c1c3f107c6 0x178c277870f028a 0x193432d84a90476 0x195c12186550496))))))) (q (q (q (q (q (q (w 0x9c20c7c1c3031e 0xf342db40d181a2 0x9a4376859c8477 0x141c085bb007a) (w 0x163a138c24b0bf6 0xdf439a8737088e 0xf41ee844106da 0x141f883e30156)) (q (w 0x13bc0a2808b09d2 0xac60c781e70496 0x514045803d0d99 0x63c0f3824b09de) (w 0x1eec5ee889e807b 0x179c47f841305fe 0x9c415884b5007a 0x63c0f3808b09d2))) (q (q (w 0xf612584ef028a 0x17dc00283810475 0x13bc0a2803d0da6 0xf60c7808b03ce) (w 0xe0411dc7170b5d 0x8ea138c6af031e 0x43dd807907e6 0x79c10985ed04e2)) (q (w 0x17ac3578103028a 0x63c274824b007a 0x10842fd403d8486 0x92c1c081830b76) (w 0x1e4032867e80f3 0x22c232818f0c1a 0x13bc0a2803d0402 0xf40c782010aaa)))) (q (q (q (w 0x16dc1e685f683cf 0x1b4c12583810306 0x11c426f848e8427 0xe6c3c086d70026) (w 0x175c27c869d0f76 0x142fb827b0462 0x13bc0a282130cf6 0x1b4c36587f90f96)) (q (w 0x13a4125808b03ce 0x2164121803d031e 0x5c2009c1c3007a 0x4c1d6403d85d2) (w 0x4842d186988117 0x194c36482a50952 0x2c845ab84e50d4e 0xa9c18a418f838a))) (q (q (w 0x178431a818f1596 0x70e009862b0c86 0x7dc1248b3d0b0d 0x84e0ca821883cf) (w 0x195c32d81e70c99 0x28ec2ed41e78caa 0x4ec042809e8433 0x208420980f901f6)) (q (w 0xc5c01680230646 0x22342ef85008477 0x2541f9825f07ae 0x22e2121ca6504f2) (w 0xe241a682430276 0x1b8c1b386310f2a 0x155435082190476 0x9240f387330d9a))))) (q (q (q (q (w 0x210c10981f7056a 0x63c0e2844f0242 0x17409083430386 0x4f2045c08b0387) (w 0x934310820d0486 0x17c04b852f0212 0x137c2178bd083cf 0x24412c84d7027a)) (q (w 0xad4124872b0006 0xbc01183230332 0x1c145e081cd0426 0x714227884303ce) (w 0x70c02f808b0242 0x4c03f4023831e 0x674045c02300ff 0xfd405f418f8046))) (q (q (w 0x9e4043806900d6 0x26c17180eb05e6 0x6942bc8163149e 0x114c4cd80750472) (w 0x22c0c7805d01fe 0x1ac07540698046 0x15e40b18207149e 0x22c07f81a504a6)) (q (w 0x1a6011806900be 0x28d42e082110ec9 0x137c1cc84d7042e 0x4c5ef4087859e) (w 0x18cc04380568117 0x55414b814500ee 0x18ac32182a50116 0x4c01180690c6a)))) (q (q (q (w 0x192a02bc0130286 0xa1a03bc65b01ca 0x2bc05a806f01f6 0x1b3431884cd091e) (w 0x92415a812b03e2 0x9e410e821f02ae 0x58c10780210136 0x15e413e80030326)) (q (w 0x51403b8239034a 0x15c07f81210352 0x1a602e80690046 0x4f404482b501f5) (w 0x1ac3ca808f0c62 0x9f41038a4f0042 0x49c129872b0af2 0x15c07f806900be))) (q (q (w 0x1c19640238046 0x2f040e640578046 0x65202fc007021a 0xa4442181570466) (w 0x113c38a8155035a 0x8c087805700be 0x2cc48040578026 0x43c003810d0e2a)) (q (w 0x94c103405f8026 0x15c07f805f00b2 0x4c011810d021e 0x15e04b81788047) (w 0x17e04b8121061d 0x1a611888db023d 0x48c08f8091121d 0x1ae0868745021a)))))) (q (q (q (q (q (w 0x18ac037c6830c85 0x4c31f810f010f 0x7740a840898046 0x2d5c2728848811f) (w 0x225204dc8bb0046 0xcbc37c87b50746 0x2ce241848e815f 0x54c05ac05103a9)) (q (w 0x196c3258419065e 0xc1205fc64d0242 0x2cc075c1d906c2 0xe2426f83970986) (w 0x1b8c1b3817106da 0x2ce011820103b2 0x50e011820115cd 0xa7c15081730a29))) (q (q (w 0x110415f861d0892 0x3ac121848f0b76 0xe2420b84df072e 0xd9c0a9817106da) (w 0x8c10081d90dc6 0x1e82075c6bf0c1a 0x144251859d094e 0xcbc01180eb004e)) (q (w 0x8042aa81210286 0x1440bb40eb8046 0x3ac35782a50166 0x48401181b7065e) (w 0x3ae04d8089017e 0x1aac369881f0d39 0x26c09080eb0287 0x14405940eb817e)))) (q (q (q (w 0xcbc07585f70d9a 0x2fc04d8121036e 0x167444984a28167 0xc8416985590746) (w 0x129c02381e281d7 0xfc0f081930946 0xc842fd86c901d6 0x8c10085550402)) (q (w 0x17da023c0b3017e 0x2fc09080470286 0x2d405e40478136 0x11c32684e7028a) (w 0x3e43bd409b8242 0x4ec01282bf053a 0x160c5a58203069a 0x2f417683f10642))) (q (q (w 0x80427381450702 0x2ce09080470046 0x1aac369845b0d39 0xa2c04d81210166) (w 0x11c25680230136 0x1c41540478112 0xa44023409b8e2a 0x1134442818a8167)) (q (w 0x22404d81210166 0x2a023c047000e 0x1ac415f829f0542 0x1394100819b0c0e) (w 0x11c0098b571642 0x522005c8bb0046 0x1e9c0ef821b03fa 0x11bc24b409b82be))))) (q (q (q (q (w 0x46c11b40b38e36 0x12a420c84bf090a 0x192c100865b016b 0x195432b86530c9a) (w 0x1b3a05ec0230c9e 0xe3c43f40bf8aaa 0x130c1bd8431082a 0x12ac235815b0a2a)) (q (w 0x1834059871b0136 0xa84100819b0d7e 0x80435082bf053e 0x212401186830046) (w 0x8c10080bf0e66 0x11c0058121017a 0x151428b86d28137 0x48405e809b1636))) (q (q (w 0x2e00580470046 0x2c04dc28b0bc5 0x8bc112400b8046 0x56401f81648167) (w 0x18540a2899b00f6 0x2c011845309ce 0x14414b407b808e 0x1dc32d81450176)) (q (w 0x11c32a864d0242 0x2d1a03bc0230016 0x2cc431440bd8d06 0x38407d81350fae) (w 0x386019839d076e 0xbcc1b488650079 0x3845d181ed007b 0x1dec212859d0826)))) (q (q (q (w 0x51401f8041053a 0x61c0f082bf0d42 0x66c39980bd0aaa 0x4840118201017e) (w 0x11c005807b00ee 0x61c202814480ef 0x1b4c32b81210d3a 0x26c00580770d56)) (q (w 0x1dec493400b8046 0x1ee148800a80ef 0xdaa05ec14f0309 0x2ea4269802d08e2) (w 0x2c1c04285010006 0xcc01e84df07ea 0x9e438a810d00a2 0x14cc044800b0d1e))) (q (q (w 0x2f40908c250196 0x8c12a8c0100f6 0xe005819f008e 0x4842fa81250bed) (w 0xc2f180470016 0x8c02b86888007 0x18fa005cb190006 0xe8a019c62b00de)) (q (w 0xac25183d707d6 0xcbc02d80af09a2 0xa0c04b81c110aa 0x2c00180230112) (w 0xce00980328017 0x10640e4403d8046 0x514297864b03fe 0x196c275805b0242))))))))) (q (q (q (q (q (q (q (q (w 0xf400186530c9a 0x7fc37d40478016 0x25c29780578182 0xf4023800300b6) (w 0xa9411e850e80df 0x2dac599868109d6 0x484037814516e2 0x23a005c00b008e)) (q (w 0x11e005802300fe 0x2c273805f0289 0x11c25680470006 0x8c45f440478016) (w 0x195432580bb0832 0x48400180230cb6 0x1be0ff82be80bf 0x21bc2ed8231035d))) (q (q (w 0x1bc42a80911662 0x8c10081210d42 0x80402f85550006 0xf1c426405f8046) (w 0x1f2c11885d70ffe 0x195c34e86d30aaa 0x484001802300be 0x16c14b8859028a)) (q (w 0x8c023800b0006 0x1ac087400b807a 0xe001800b0026 0x4c2f0801f0c69) (w 0x1e4c2f9400b8006 0x17dc2fd82a509ca 0x2c00182ad0022 0x400280428017)))) (q (q (q (w 0xc00985e10c6a 0x400180108003 0x3fc2bc40058016 0x7dc02787e90ae2) (w 0xafc2c0841305fe 0x17ec152898711fe 0x178c2f385f70bda 0x2c0008003000a)) (q (w 0x4002809a8003 0x22c11881408003 0x400180130c86 0x4c1d68000800b) (w 0x25c34280808017 0x139432986410d92 0x1d400181e910f2 0x460058001012e))) (q (q (w 0x25c00880ff0fd5 0x46262800b0002 0xec404b80db03d5 0xc04b87eb01fe) (w 0x2c0088b71003f 0x5b422940118002 0x7c00880ff0106 0x4600080030016)) (q (w 0x1314009801f0c69 0x192008c0010022 0x225a00fc6530c0e 0x14bc02688d50be2) (w 0x140c203402381b6 0x15b407183a9067e 0xafc220843f0982 0xfe402685f1027a))))) (q (q (q (q (w 0x120c240827f020a 0x36c29780230f06 0xc1008001012e 0x972011c0110016) (w 0xd7c07b403d92ba 0xb6c297803f090e 0x45c2f8861b019a 0x80401180770262)) (q (w 0x2c0018011012e 0x682011c4c50002 0x36c297804d0f96 0x30437d40478cae) (w 0x134098852f0e1a 0xd7a02dc0970f96 0x17e33d85f10ad6 0x17c098870d057d))) (q (q (w 0x11c08b82db00b6 0x432b8011012e 0x131400580230006 0x11e100883c8047) (w 0x46008802310b1 0xc323871f0cb5 0x85403185548047 0xae02c81db0056)) (q (w 0x8c04b805703b5 0x2c04b80030612 0x8e2011c0010022 0x25c011805780b2) (w 0x1652011c0010016 0x23dc4c385c901a2 0x2ccc329867706e6 0x8c0a2800309d6)))) (q (q (q (w 0x2d0c33b405b8002 0x16c2758b330d02 0x16e01181450006 0x17e07f80031159) (w 0x4ac24788010075 0x87c26884cd05c6 0x6940b18a8d043a 0x15c4f6805912c2)) (q (w 0x8c005805b01fe 0x2e00880010006 0xc22011c013010d 0x286a02dc003012e) (w 0x28c34c40638006 0x186c0318045026e 0x16c03b81310be2 0x4400080230402))) (q (q (w 0x2a011c0030016 0x13ac33b40338066 0x13ac00f40638006 0x8c0a2820100c6) (w 0xbe4323401f8016 0x15540ea40238006 0x4c430d80450cd6 0x11740bf802300ee)) (q (w 0x41008005012e 0x4400f80030016 0x8e011800a800b 0x18e32d80c30e3d) (w 0x196c03186ad0ca9 0x1a0c598406386e6 0x18c04888df00cb 0x1401980230002)))))) (q (q (q (q (q (w 0x1ae008800b003e 0x11408481330c35 0xf24032835f007e 0x403183730402) (w 0x140a280330046 0x1ac008800b003e 0x972002c02311be 0x93426885d700c2)) (q (w 0x2dc404b897b0192 0x17c04b80568017 0x195c00880030016 0x400980050c7e) (w 0x4c420d85d68017 0xc64369888b0be2 0x19ec04b83090d3a 0x18fc000865716e2))) (q (q (w 0x1b2c00180110026 0x87200fc0050016 0x211c168869d14c2 0x69413e825302c6) (w 0x1b6c36989ed00b2 0x3fc02b8127012e 0x4001800b003e 0x2e00980050c7e)) (q (w 0x4c43e5856b0e25 0x1b2c18c841b0bae 0x25c22e817f0d3a 0x19ec32b80130c7e) (w 0x16c000401f8006 0x4400980050c7e 0x195c3e585548047 0x1bea019c00b000a)))) (q (q (q (w 0xcc09885d7018e 0x1b4c15280970d3a 0x195c009863f0002 0x2e82011c023000a) (w 0x8c5b8403381b6 0x15ac49b4023800a 0x514001867b0be2 0x140058023003e)) (q (w 0x2022c0010022 0xeba019c0450066 0xd8a02bc44d009a 0x15c36583190836) (w 0x4402280330d3a 0x14001867b0cae 0x22b2019c0230002 0x11622680c30226))) (q (q (w 0x1b6c2eb8a3f0da5 0x8c00f80330122 0x44009863f0002 0xecc118800b000a) (w 0x51401980910b6e 0x18fc0058023003e 0x40018013000a 0xccc35340058022)) (q (w 0xac355400b800a 0x18d4000864d0016 0x1aac0238013000a 0x7dc3994001800a) (w 0x18d432680ff12c2 0x11c0008013000a 0x1a2000c0050d56 0x2f0a002c10d009a))))) (q (q (q (q (w 0x2005c1231842 0x2f400040118522 0x8e38a8000803f 0x2962015c2510d55) (w 0x8cc08c8285045a 0x3fc006821d13da 0x8c00f80070006 0x4087868f04f2)) (q (w 0x10bc381400d8026 0x6ac1948b07038e 0x73c02287b1006a 0x11340b3884302ae) (w 0x43400188ad0186 0x24040088279000e 0x43c011801f0d1e 0x3002008c0130002))) (q (q (w 0x1c4f682550e5a 0x3004254800d0006 0xac00f82890022 0x30040cd817b0002) (w 0xac00682550022 0x1400540038002 0x40018013021e 0xe0f982448003)) (q (w 0x2005c2810001 0x149c000400d848e 0x4e0c080008023 0x200fc2210001) (w 0x37c00040238366 0xd606b80008067 0x2022c0dd0001 0x34c000404781b2)))) (q (q (q (w 0x166067800080af 0x202dc2950001 0xa6c000405f8532 0x18e111800080c3) (w 0x2032c0fd0001 0x1d2c00040698566 0x1be0b4800080d7 0x203ac5e90001)) (q (w 0x1b0400040778eba 0x1fe46b800080f7 0x2040c8e90001 0x214c000408382ea) (w 0x21e3f68000810b 0x200ac0150001 0x96c000408993e2 0x23e13780008117))) (q (q (w 0x204dca790001 0x202400040a38ffa 0x2ee005852c815f 0x205fc6110001) (w 0x6c400040c394fa 0x32e5808000818f 0x2066c1ef0001 0x1fec00040cf8af6)) (q (w 0x34e113800081a3 0x2004c0090001 0xa4c00040d7840a 0x36e16c800081b3) (w 0x206ec1a30001 0x2c07240318062 0x37e1a980008017 0x2070c60b0001))))))) (q (q (q (q (q (q (w 0x82c00040e3831a 0x3ae147800081cb 0x200bc0170001 0xe4400040f984c2) (w 0x3f640c800081f7 0x2082c2410001 0xc6c0004109847e 0x44e4a68000821f)) (q (w 0x208bc9dd0001 0x95c00041198e8e 0x19e0338000824b 0x2093c49b0001) (w 0xe1c000412b84ce 0x3c607880008263 0x209ac1b50001 0x5bc0ab4001822a))) (q (q (w 0x8d200ac015022b 0x3b436b8157060e 0x4040ec817100d2 0x4a43f280990ede) (w 0xcc1cd805f051a 0x4422787e300e6 0x4656580651632 0x35613b80d501d5)) (q (w 0x21e42e98a750d91 0x35406c80dd09ca 0x1a7c00880650242 0x40403180e48203) (w 0x19406c40e58022 0x44072890101aa 0x219c37a8c028023 0x36008800d0e52)))) (q (q (q (w 0x29c40068125023a 0x1941078060801b 0x3540aa80c70116 0x7dc1dd82be8117) (w 0x1be032806f0186 0x1652061c155018d 0x1bc55180c312ce 0x3542728b210d92)) (q (w 0x1be06e84510192 0x1bc003808b0e29 0x9cc075406f801a 0x3540b1811102ae) (w 0x1be037869e8117 0x21e434c8b430d91 0x1bc00880dd09ca 0x1c344406f801a))) (q (q (w 0x31c037869e818f 0x39c093832a80df 0x2fda063c0dd01c6 0x49c060829d0f1a) (w 0xe2c03280d10146 0x44063844f00ea 0x3403780e306ae 0x30414e817c818f)) (q (w 0x28c0938135006e 0xde03180e701ae 0x58c06880fb0a91 0x21c03a8aa10716) (w 0x1a4c01b844f0d52 0x38c06a8011018e 0x19a01bc00d00de 0x1c480810f00ae))))) (q (q (q (q (w 0x3406a806f006e 0x52006c1090022 0x9401840118226 0x18d447f862e802b) (w 0x156c58a40318c7e 0xe0404c403789d2 0x2d9c2fa4067861e 0x17dc2fd875b0bda)) (q (w 0xcc03384c480df 0x622033c013001a 0x34c00a8a6903a2 0x5603280130192) (w 0x19c00a8057006d 0xaba00ac0130066 0x18d40a2850100da 0x13a427383b90c66))) (q (q (w 0x30406481050112 0xcc00a8057006e 0x194006801300ce 0x30c0aa81148027) (w 0x1cfc00589d4802b 0x7643838354806f 0x64426685011002 0x12e40f8803b091a)) (q (w 0xa402f806901b6 0x17402781bb003a 0xee006801100c2 0xf540b884d11191) (w 0x19e0ec800d0602 0x11dc17586f902e1 0x34383835500ce 0xc6277803080cf)))) (q (q (q (w 0x1b60a2840f0826 0x514036878d0061 0x25cc0eb80f500ce 0x740dd803b056e) (w 0xa8c02e804f0052 0x194008805f00c2 0x452008c013001a 0x1a40664031804a)) (q (w 0x1760128296809f 0x23cc21f812b0749 0x15743b484f509ee 0x6fc1b6879508ee) (w 0xb43eb80fb00de 0x4e402e822b0066 0x54018814b009e 0x4400680130546))) (q (q (w 0x10fc385401580ca 0x5842f8803301f6 0x3415180310312 0x4c00a80650022) (w 0x125c22181f08023 0xec027819302ae 0xac2548057001a 0x44480800f0512)) (q (w 0x3e00680130546 0x44a008c0370289 0x2fda00ac00f00ca 0x1cac14e847706d6) (w 0xb4012807701f6 0x21c00680650066 0x2fc060838b003e 0x4c151800f002a)))))) (q (q (q (q (q (w 0x1a3c160400f801a 0x3d40fb827904c6 0x3ac13982750116 0x424006800f01fe) (w 0x6e44d380ba801b 0x8040a3871b124e 0x8c251400f84ca 0x154c2e040138662)) (q (w 0x23fc21383170826 0x190c31a80159036 0x18cc5a18634803f 0x18bc31f8643003e) (w 0x1f4274800d1472 0x7e27483b91632 0x4c02f81d71331 0x4e03f80330046))) (q (q (w 0x1c24131896501d5 0x34012c04b0402 0xa740408abe8057 0xae006802b124e) (w 0xb613b816701d5 0x1e341fb802b003d 0x4c249802301be 0x29a015c01f005a)) (q (w 0x34016802301be 0xae01585f7003e 0xac018c45101e1 0xafc05987088057) (w 0x15d415e40378402 0x19fc01b86788077 0x9400684650c02 0x96015800d003e)))) (q (q (q (w 0x139430380370d91 0xac00680251642 0xf740fa85b6804b 0x1aac35b84990892) (w 0x13c04a85b6809f 0x7cc35b84990892 0x1adc01d804f8d56 0x340fd86d30c12)) (q (w 0x11d41ec405d8cf6 0x1961f98481012a 0x3ac032826b0b6d 0x7e40fd805d04c6) (w 0x19ec30486b7001a 0x16da02ec6ab0da6 0x98c13680eb00ca 0x13c15f82c10aea))) (q (q (w 0x19ec30486b700ba 0x941898b570da6 0x180c01b401f803e 0x2c2012c68b0d22) (w 0x3400f85f70056 0xa740c9805a803f 0x5e00b82bf03c2 0x7e40fd826b0075)) (q (w 0xbc03040038006 0x9c35e402b8822 0xbb414b83f10ee2 0x139c0a28031003e) (w 0x344b2899a8063 0x341008025006f 0x9622984e509ce 0xa5c01b80510f95))))) (q (q (q (q (w 0x139c00680250d1a 0xa5c0a2402588a6 0xc42738025007e 0xdb42dc4025803e) (w 0xeec02b805f149e 0x1a9c20c850f053a 0x2c8436286c90952 0x3409086990062)) (q (w 0xa44012801f09ca 0x9613c80ea803f 0xc600f84e90759 0x134085809d020d) (w 0xee0328024806f 0x9c01d808f0279 0xb42978b7b009a 0xc400f84e7028a))) (q (q (w 0x1a9c1b982c68077 0xec43c868916ae 0x11c018801f09ca 0xee41f14031803e) (w 0xc427384e9028a 0x2ee4262403b9632 0x11c01d8031003e 0x2f0a00fc291003e)) (q (w 0x43408c4005800a 0xee384800c8063 0x182436980030581 0x1aac33d85b70d6e) (w 0xae42be404d8e12 0x4fc0c981b9045e 0x12c55881e1057e 0x341008465003e)))) (q (q (q (w 0x16a4134862e809f 0x1440278c0880a3 0x7c513800d009a 0x1a3c01d404d8d1e) (w 0x4da01dc01f0002 0x2bcc538863b1266 0x7c00082010096 0x1782027c051001a)) (q (w 0xec02785a104d2 0xee0268acb009a 0x11340678023038d 0x64c093404d803e) (w 0x52c0ac82b703ca 0x20c05780cf029a 0x33a027c00d003e 0x13c13182bd053a))) (q (q (w 0x3400f80e30096 0xa743ee4051809a 0x7c3478051019e 0x1f4201dc03b001a) (w 0x18f432186351266 0x7c00082011096 0x26a40004051801a 0x16a4347801f001a)) (q (w 0x1a3c01d80510c5e 0x9b40cb826a80a3 0x18d400182c103c2 0x18dc51c862f0b4a) (w 0x1cfc23684ef0bfa 0x3401d8051028a 0xc4c840518d1e 0x17842f785dd0bf6)))))))) (q (q (q (q (q (q (w 0x1442d085e70bda 0x2ba028c00d0d1e 0x1c240f1826302b2 0x16e00f800d0402) (w 0x38c006804b0002 0x176028868f003e 0x2cbc00b803501f1 0x1adc1a080490006)) (q (w 0x4d42db86db0d56 0x12c02d805d01de 0x144347801f01c6 0x21d42fb4003801a) (w 0x4d400185ed07fe 0x144071803b001a 0xe6c04d4003803e 0x2f0c02c8036802f))) (q (q (w 0x14c070403b823e 0xc000800d000e 0x7c0984049803e 0x16bc4d4863480a3) (w 0x1240288aca80a7 0x16e00387088093 0x190c2788575124d 0x9a413685fd0c6e)) (q (w 0x400383c5001a 0x220c2da405d803e 0x3402d805d0b76 0x14c232801f0002) (w 0x7c0008007001a 0x4003876b0092 0x2c9a003c00d003e 0x1c1d6805b04d2)))) (q (q (q (w 0x7c00680030002 0x6f427785a4800f 0x124277862e8093 0xc01d83ed0206) (w 0x1c2003c007028a 0xd240a682090036 0x4f421b82b7059a 0x1f24083839901da)) (q (w 0xbc01380210056 0x11408b80fd0396 0x1c0318003001a 0xf4000401b803e) (w 0x7c031800d012e 0x1b0c4ab85008043 0x2bc0ab847309c2 0x72c0878a8d005a))) (q (q (w 0x11c00480d1089e 0xc010810f019e 0x6c00f800700c6 0xe0038003000a) (w 0x1e42108ad70b5d 0x7c1f880ab001a 0x38c0b583e307ba 0x7c1f880ab06ae)) (q (w 0x1782002c3e307ba 0x80400285a11352 0xd5c071800d0002 0xa002c01f0006) (w 0x1400880078242 0x7c001835701c6 0x15d408d8228800b 0x32004c201057e))))) (q (q (q (q (w 0x2431a401b9352 0x3410082c104da 0x264c00d86370bfa 0xd5c0718c03164e) (w 0x2b2c000801f0006 0x7c001835701c6 0x163478007000a 0xeb400681830151)) (q (w 0xc1ab80e3000a 0x26a43944007803e 0x38c00683ad164e 0x1c002800306ae) (w 0xc0028031003e 0x1064046843e8007 0x1e1b68b74800b 0x4006884b10cd))) (q (q (w 0x24cc0624009803e 0x29c40048a390c76 0x2914006801f0002 0x1c240ae800e8013) (w 0x17bc2f085f30bee 0x93c160400f8bba 0x217c43b401b83c6 0x6c02086d90043)) (q (w 0x6e00687290402 0x56c15482ab0e85 0x340f182bf0582 0x203a015c0030142) (w 0x17f4006802b0042 0x80400d863b0c6e 0x29c44c980090832 0x345658c030e52)))) (q (q (q (w 0x14400780510026 0xada004c493001a 0x8c0a6814b024e 0x3413c80cf034e) (w 0x13400f80630006 0x3e0e980098012 0x3c00f8023024d 0x17ca004c0091202)) (q (w 0xf2c094400f89da 0x32009c035003e 0x2cb4509401b8576 0x400d8679157e) (w 0xc00f83810736 0xe04338401b8152 0x8040818af5028a 0x3400d80218d56))) (q (q (w 0x4c054401b8006 0xd1421b40138036 0x1cc1cd8759010a 0x4c2278acb003e) (w 0x2cdc282867e8037 0x104c18b809f014a 0x16ac3f282db09b6 0xe6c36b87f10252)) (q (w 0x1cc006800307e6 0xd4565801f089e 0x4e00480130036 0x17f415f80b30581) (w 0x190c006820108ca 0x10a00dc63d0c7e 0x24009801b003e 0x80457a867e8027)))))) (q (q (q (q (w 0x171c41686788037 0x4100801b15ea 0x3400f80030702 0x21b2011c0090022) (w 0x1e3401186af13a2 0x1112011c0090026 0x2cfc287858b053a 0x2bd407b80570cf2)) (q (w 0x407482010036 0x3400f80030702 0x8c01080090022 0x6e0098003001a) (w 0x1ac400f80050001 0x264c60184ed0952 0x7c0008c0f14e2 0x24009801b0022))) (q (q (w 0x441c0862e800b 0x18fc32184a910ea 0x34004863d0006 0x80405a86428023) (w 0x18cc31b801f0c7e 0x18f4008863b001a 0x2400980050c6a 0xe0443a85e6800b)) (q (w 0x17dc2fd83ff0e76 0x142f6800d0006 0x142f0800f0012 0x64c01980d0800b) (w 0xc012815903ca 0x7c071800d0096 0x28540058144801f 0x59c14e80db0f1a)))) (q (q (w 0x9453280cf009e 0x12c031800304f2 0x4d4007800d01c6 0x260048005003e) (w 0x33c14e87dd0019 0x160028009003e 0x2dc3cd400983a6 0x5640fb807b015e)) (q (w 0x7c00681e503c2 0x33a005c1930006 0xb405e400f803e 0x3a008c0050012) (w 0x44005804b0196 0x1c5400480e3024e 0x34002810d1202 0x5803e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429339760),(1,152),(2,158),(3,129206509101137),(6,46),(10,4442298351157116965274929569464334),(11,129207314866290),(12,15906717885),(15,115),(24,13892837409),(27,963870386486984849),(28,1053968768856883248),(34,14698143899),(35,1302683),(40,1925351),(42,14362787999),(44,10671595675),(47,12617859226),(53,819743103782600758),(84,1753143),(86,118208238706841),(92,65289816399338940839149704),(121,450653700241579530729233498160),(124,100615649935474),(129,12214599767),(140,13892845727),(145,10470162465),(150,126453501706273),(162,1753174),(184,14228750536),(193,8523364149785366093871),(194,704545),(221,14027440272),(233,1490977),(321,1058472370632253599),(367,463918595744325646),(414,100066229706806),(502,12214730839),(537,14832844956),(566,128657223237738),(743,968391028141899890),(748,1035946126091075698),(760,13825605713),(927,14362787964),(960,986406526565662834),(966,14631010397),(997,9664077871),(1018,87971601793169),(1046,563012083009724445),(1153,87971601793039),(1158,127008023060630),(1336,15436529760),(1381,15436791990),(1501,126457663250569),(1539,113259361976353),(1549,118208171581593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0xc00f80930f01 0x1cfc00a806a8013 0x114083803f09de 0x20b42e0400b828a) (w 0x3e277846d0e7e 0xc081800b025e 0x240a283ed028a 0xa004c00500a2)) (q (w 0x1fd2005c005015a 0x1cfa008c4ef067a 0x44277846d01e6 0x80400581450206) (w 0x2e0068051000a 0x9c1aa801900bd 0x5c40858029003a 0x24c48685cf008e))) (q (q (w 0x460028003003e 0x440a2800f0205 0x4bc21981330376 0x1402880030016) (w 0x60c02a40098012 0x26002800d0012 0x2a2005c047006d 0x7c004863f0002)) (q (w 0x2eec05c400183a6 0x306c1f985d907b2 0xc099801f0126 0xc09981190016) (w 0x10fc5384009800a 0xc60d80170f1a 0x2e000801f000a 0x400485f11596)))) (q (q (w 0x14003800a801f 0x3c0008283001e 0x40044007800a 0x1c00080388013) (w 0x1e00680090f96 0x17c416f80591205 0x240968123180e 0x1c08681850062)) (q (w 0x3e2000c001000a 0x140008091008e 0x3003e 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h59 h67 h69 h95 h96 h124 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u32 Z1191 32),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3993⟩,⟨Z463,Z1447,(R (R Z2646 u119 119) u123 123),Z4114⟩,⟨(R Z771 u95 95),(R u98 Z1826 98),(R u124 (R Z3121 u123 123) 124),(R Z771 u95 95)⟩,⟨(R u82 Z998 82),Z2044,Z3897,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1268,Z2342,Z4028⟩,⟨Z565,(R u32 Z1502 32),(R (R Z2748 u119 119) u125 125),(R Z4132 u126 126)⟩,⟨Z790,Z1881,Z3493,Z790⟩,⟨(R Z1048 u5 5),(R (R Z2115 u73 73) u97 97),Z3919,(R Z1048 u5 5)⟩⟩,⟨⟨Z308,(R u82 Z1325 82),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4047⟩,⟨Z618,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4152 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z3639,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1089 18),(R u98 Z2163 98),Z3944,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z351 u67 67),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z4083⟩,⟨(R Z667 u73 73),Z1765,(R u124 Z2995 124),(R Z667 u73 73)⟩,⟨Z941,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3799,Z941⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2228,Z3964,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u32 Z1202 32),(R (R Z2323 u111 111) u125 125),(R Z4009 u120 120)⟩,⟨(R (R Z509 u66 66) u73 73),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2671 u60 60),Z4118⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1836 98),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1008 82),(R (R Z2063 u112 112) u120 120),Z3904,(R u82 Z1008 82)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1286 u73 73) u81 81),Z2354,(R Z4033 u126 126)⟩,⟨Z592,(R u32 Z1513 32),Z2755,(R Z4136 u112 112)⟩,⟨Z795,(R u69 Z1888 69),Z3517,Z795⟩,⟨(R u69 Z1057 69),(R u34 Z2128 34),Z3928,(R u69 Z1057 69)⟩⟩,⟨⟨Z318,Z1337,Z2512,Z4054⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),Z2922,(R Z4157 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z3649,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1103 82),(R u59 Z2178 59),Z3950,(R u82 Z1103 82)⟩⟩,⟨⟨Z398,(R u32 Z1400 32),(R u59 Z2602 59),(R Z4095 u120 120)⟩,⟨Z701,Z1778,(R u63 (R u59 Z3031 59) 63),Z701⟩,⟨Z961,(R (R Z2009 u111 111) u119 119),Z3823,Z961⟩,⟨Z1161,(R Z2247 u60 60),Z3970,Z1161⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z1232 u96 96) u120 120),(R (R Z2328 u111 111) u125 125),Z4018⟩,⟨Z544,Z1490,(R Z2696 u120 120),(R Z4123 u126 126)⟩,⟨Z781,(R u98 Z1840 98),Z3325,Z781⟩,⟨Z1021,Z2076,(R Z3909 u112 112),Z1021⟩⟩,⟨⟨(R u69 Z244 69),(R u18 Z1302 18),(R Z2377 u112 112),Z4039⟩,⟨Z596,Z1532,Z2776,Z4141⟩,⟨Z805,(R u69 Z1898 69),Z3582,Z805⟩,⟨(R u69 Z1065 69),(R u98 Z2145 98),Z3933,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z330 69),(R u59 Z1356 59),(R (R Z2538 u81 81) u97 97),Z4058⟩,⟨Z648,(R u98 Z1737 98),Z2958,(R Z4162 u120 120)⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z3729,(R u82 Z910 82)⟩,⟨(R u82 Z1113 82),Z2205,Z3954,(R u82 Z1113 82)⟩⟩,⟨⟨Z402,Z1423,Z2623,(R Z4105 u112 112)⟩,⟨Z717,(R (R Z1795 u67 67) u97 97),(R (R u59 Z3042 59) u60 60),Z717⟩,⟨(R (R Z969 u67 67) u81 81),Z2016,Z3852,(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2258,Z3974,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1254,Z2332,Z4024⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1497 u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4127⟩,⟨(R u32 Z785 32),Z1866,Z3357,(R u32 Z785 32)⟩,⟨Z1032,Z2096,(R Z3914 u120 120),Z1032⟩⟩,⟨⟨(R u69 Z281 69),(R u82 Z1316 82),Z2450,Z4043⟩,⟨Z613,(R (R u32 (R Z1627 u31 31) 32) u160 160),(R (R Z2801 u120 120) u126 126),(R Z4146 u120 120)⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1916 34),Z3632,(R (R Z827 u96 96) u112 112)⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),Z3937,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z340 69),Z1381,(R u34 (R u18 Z2560 18) 34),Z4062⟩,⟨(R u69 Z658 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2964 u123 123) u125 125),(R u69 Z658 69)⟩,⟨Z917,Z1971,Z3773,Z917⟩,⟨(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3958,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u124 Z1430 124),(R (R Z2641 u119 119) u123 123),Z4109⟩,⟨Z721,(R u34 Z1810 34),(R u124 Z3113 124),Z721⟩,⟨(R u18 Z981 18),Z2025,Z3866,(R u18 Z981 18)⟩,⟨(R u32 Z1184 32),Z2276,Z3978,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1192,Z2307,Z3995⟩,⟨Z497,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2647,(R Z4115 u112 112)⟩,⟨(R Z772 u111 111),(R u98 Z1827 98),Z3197,(R Z772 u111 111)⟩,⟨(R u82 Z999 82),(R (R Z2058 u112 112) u120 120),Z3900,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1274,Z2343,Z4029⟩,⟨Z585,(R u32 Z1503 32),(R (R Z2750 u119 119) u125 125),(R Z4133 u112 112)⟩,⟨(R u32 Z791 32),(R u69 Z1882 69),Z3495,(R u32 Z791 32)⟩,⟨Z1051,(R (R Z2116 u73 73) u97 97),Z3922,Z1051⟩⟩,⟨⟨Z309,(R u82 Z1328 82),Z2488,(R Z4049 u126 126)⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4153⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3641,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1093 18),Z2166,Z3945,(R u18 Z1093 18)⟩⟩,⟨⟨Z353,Z1394,(R u98 (R u82 Z2587 82) 98),(R Z4085 u112 112)⟩,⟨Z671,Z1769,(R Z3016 u126 126),Z671⟩,⟨Z948,(R (R Z2005 u111 111) u119 119),Z3800,Z948⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2230,Z3965,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1211,(R Z2324 u111 111),Z4011⟩,⟨(R (R Z510 u66 66) u73 73),Z1478,(R u124 Z2681 124),Z4119⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1837 98),(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),Z2064,Z3906,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1288,Z2362,Z4034⟩,⟨Z593,(R u32 Z1515 32),Z2756,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u32 Z796 32),Z1892,Z3521,(R u32 Z796 32)⟩,⟨(R u69 Z1059 69),(R u34 Z2131 34),Z3929,(R u69 Z1059 69)⟩⟩,⟨⟨Z320,Z1341,Z2513,Z4055⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),Z2946,(R Z4158 u120 120)⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3661,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),(R (R Z2192 u47 47) u171 171),Z3951,(R u82 Z1107 82)⟩⟩,⟨⟨Z399,(R u32 Z1406 32),(R u59 Z2603 59),Z4097⟩,⟨Z707,Z1780,(R u63 (R u59 Z3035 59) 63),Z707⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3847,(R (R Z964 u67 67) u81 81)⟩,⟨Z1167,(R u124 Z2252 124),Z3971,Z1167⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1233 u96 96) u120 120),Z2329,Z4020⟩,⟨Z545,(R Z1494 u95 95),Z2700,(R Z4124 u112 112)⟩,⟨Z782,(R u98 Z1841 98),Z3327,Z782⟩,⟨Z1023,Z2083,Z3911,Z1023⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1303 18),(R (R Z2378 u112 112) u126 126),Z4040⟩,⟨Z597,Z1534,Z2778,Z4142⟩,⟨Z808,(R Z1899 u97 97),Z3602,Z808⟩,⟨(R u69 Z1069 69),(R u98 Z2148 98),Z3934,(R u69 Z1069 69)⟩⟩,⟨⟨Z334,Z1369,(R (R Z2539 u81 81) u97 97),Z4059⟩,⟨(R u69 Z652 69),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),(R (R Z4164 u120 120) u126 126)⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z3745,(R u82 Z912 82)⟩,⟨(R u82 Z1115 82),Z2211,Z3955,(R u82 Z1115 82)⟩⟩,⟨⟨Z403,(R u124 Z1424 124),Z2624,Z4106⟩,⟨Z718,(R (R Z1796 u67 67) u97 97),(R u128 (R u124 Z3108 124) 128),Z718⟩,⟨Z970,Z2019,Z3854,Z970⟩,⟨(R (R Z1180 u95 95) u119 119),(R u124 Z2259 124),Z3975,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1259,Z2333,(R Z4025 u112 112)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1499 u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4128⟩,⟨Z786,(R Z1875 u5 5),Z3488,Z786⟩,⟨Z1038,Z2102,Z3915,Z1038⟩⟩,⟨⟨(R u69 Z282 69),(R u82 Z1319 82),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4044⟩,⟨Z614,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R Z2805 u120 120) u126 126),Z4147⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1917 34),Z3633,(R (R Z828 u96 96) u112 112)⟩,⟨(R u18 Z1082 18),(R u98 Z2157 98),(R Z3939 u126 126),(R u18 Z1082 18)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z4064 u126 126)⟩,⟨(R u69 Z659 69),Z1746,Z2965,(R u69 Z659 69)⟩,⟨Z924,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3774,Z924⟩,⟨Z1126,(R (R Z2222 u111 111) u123 123),(R Z3960 u126 126),Z1126⟩⟩,⟨⟨(R u1 Z426 1),(R u124 Z1436 124),(R (R Z2642 u119 119) u123 123),(R Z4110 u120 120)⟩,⟨Z722,(R u34 Z1811 34),(R u128 (R u124 Z3114 124) 128),Z722⟩,⟨(R u18 Z985 18),Z2028,Z3868,(R u18 Z985 18)⟩,⟨(R u32 Z1187 32),(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z3980 u126 126),(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u32 Z1197 32),Z2309,Z3997⟩,⟨Z498,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2653,Z4116⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),(R (R Z2061 u112 112) u120 120),Z3901,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1282 u73 73) u81 81),Z2344,(R Z4030 u120 120)⟩,⟨(R Z587 u140 140),(R u32 Z1504 32),(R (R Z2752 u119 119) u125 125),(R Z4134 u112 112)⟩,⟨(R u32 Z793 32),Z1886,Z3496,(R u32 Z793 32)⟩,⟨(R u69 Z1052 69),Z2117,Z3923,(R u69 Z1052 69)⟩⟩,⟨⟨Z310,(R u82 Z1331 82),Z2499,Z4051⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2912,(R Z4154 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3642,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1094 18),Z2170,Z3947,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z377 u136 136),(R u32 Z1395 32),Z2594,Z4091⟩,⟨(R Z694 u142 142),Z1770,(R u63 (R u59 Z3029 59) 63),(R Z694 u142 142)⟩,⟨Z950,(R Z2006 u111 111),Z3813,Z950⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2236,Z3967,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,(R (R Z2325 u111 111) u125 125),(R Z4015 u126 126)⟩,⟨Z512,Z1479,(R u124 Z2682 124),(R Z4120 u120 120)⟩,⟨Z777,(R u98 Z1838 98),Z3317,Z777⟩,⟨(R u82 Z1010 82),Z2068,Z3907,(R u82 Z1010 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1290 18),Z2364,Z4036⟩,⟨Z594,(R u32 Z1516 32),Z2757,(R Z4138 u112 112)⟩,⟨(R u32 Z797 32),(R u69 Z1893 69),Z3525,(R u32 Z797 32)⟩,⟨(R u69 Z1063 69),(R u34 Z2132 34),Z3930,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 Z328 69),(R u59 Z1345 59),Z2525,(R Z4056 u112 112)⟩,⟨(R u69 Z646 69),(R u98 Z1735 98),Z2947,Z4159⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3665,(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),Z2198,(R Z3952 u112 112),(R u82 Z1108 82)⟩⟩,⟨⟨Z400,(R u32 Z1411 32),(R u59 Z2608 59),(R Z4101 u126 126)⟩,⟨Z713,Z1789,(R u63 (R u59 Z3036 59) 63),Z713⟩,⟨(R (R Z966 u67 67) u81 81),Z2011,Z3848,(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1176 u95 95),Z2253,(R Z3972 u112 112),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1234 u96 96) u120 120),Z2330,Z4022⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4125⟩,⟨(R u32 Z783 32),Z1850,Z3328,(R u32 Z783 32)⟩,⟨Z1025,Z2091,Z3912,Z1025⟩⟩,⟨⟨(R u69 Z276 69),(R u18 Z1305 18),(R (R Z2379 u112 112) u126 126),(R Z4041 u112 112)⟩,⟨Z598,(R (R Z1548 u96 96) u126 126),Z2789,Z4144⟩,⟨Z814,Z1905,Z3603,Z814⟩,⟨(R Z1071 u81 81),(R u98 Z2151 98),Z3935,(R Z1071 u81 81)⟩⟩,⟨⟨Z335,Z1370,(R u34 (R u18 Z2551 18) 34),Z4060⟩,⟨(R u69 Z653 69),(R u98 Z1740 98),(R (R Z2960 u123 123) u125 125),(R Z4166 u126 126)⟩,⟨(R u82 Z914 82),Z1955,Z3756,(R u82 Z914 82)⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),Z3956,(R u82 Z1119 82)⟩⟩,⟨⟨Z404,Z1428,Z2630,Z4107⟩,⟨Z719,Z1799,(R u128 (R u124 Z3109 124) 128),Z719⟩,⟨(R u18 Z972 18),Z2020,Z3855,(R u18 Z972 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u124 Z2265 124),Z3976,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1262,Z2339,Z4026⟩,⟨(R (R Z562 u67 67) u73 73),Z1500,Z2733,(R Z4129 u120 120)⟩,⟨(R u32 Z787 32),(R Z1877 u5 5),Z3489,(R u32 Z787 32)⟩,⟨(R Z1044 u5 5),(R (R Z2112 u73 73) u97 97),(R Z3917 u126 126),(R Z1044 u5 5)⟩⟩,⟨⟨Z288,(R u82 Z1322 82),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4045⟩,⟨Z616,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4148⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1918 34),Z3635,(R (R Z829 u96 96) u112 112)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3940,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z4079⟩,⟨Z660,Z1752,(R Z2989 u60 60),Z660⟩,⟨Z935,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3793,Z935⟩,⟨Z1129,Z2223,Z3961,Z1129⟩⟩,⟨⟨(R Z429 u137 137),(R u124 Z1440 124),(R Z2644 u123 123),Z4111⟩,⟨Z723,(R u34 Z1813 34),(R u128 (R u124 Z3115 124) 128),Z723⟩,⟨(R u18 Z986 18),Z2031,Z3895,(R u18 Z986 18)⟩,⟨Z1189,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3983,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u32 Z1200 32),Z2311,Z4005⟩,⟨Z501,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2654,Z4117⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1829 98),(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),(R (R Z2062 u112 112) u120 120),Z3902,(R u82 Z1007 82)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1285 u73 73) u81 81),Z2345,Z4031⟩,⟨(R Z588 u140 140),Z1510,Z2753,(R Z4135 u112 112)⟩,⟨(R u32 Z794 32),(R u69 Z1887 69),Z3498,(R u32 Z794 32)⟩,⟨Z1053,(R u34 Z2119 34),Z3924,Z1053⟩⟩,⟨⟨Z317,(R u82 Z1332 82),Z2511,Z4053⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),(R u59 Z2914 59),Z4155⟩,⟨(R u18 Z890 18),(R u98 Z1937 98),Z3644,(R u18 Z890 18)⟩,⟨(R u18 Z1095 18),(R u59 Z2173 59),Z3949,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z378 u136 136),(R u32 Z1399 32),(R u59 Z2596 59),Z4093⟩,⟨(R Z695 u142 142),Z1777,(R u63 (R u59 Z3030 59) 63),(R Z695 u142 142)⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),Z3816,Z952⟩,⟨Z1156,Z2241,Z3969,Z1156⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z1230 u96 96) u120 120),(R (R Z2326 u111 111) u125 125),Z4017⟩,⟨Z513,Z1481,(R u124 Z2693 124),Z4121⟩,⟨(R u32 Z780 32),(R u98 Z1839 98),Z3318,(R u32 Z780 32)⟩,⟨(R u82 Z1012 82),Z2071,Z3908,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1299 18),(R (R Z2376 u112 112) u126 126),Z4038⟩,⟨Z595,Z1525,Z2762,(R (R Z4140 u112 112) u126 126)⟩,⟨Z804,(R u69 Z1894 69),Z3553,Z804⟩,⟨Z1064,(R u34 Z2137 34),(R Z3931 u112 112),Z1064⟩⟩,⟨⟨(R u69 Z329 69),(R u59 Z1350 59),(R (R Z2537 u81 81) u97 97),Z4057⟩,⟨Z647,(R u98 Z1736 98),Z2948,(R Z4161 u126 126)⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3726,(R u82 Z909 82)⟩,⟨(R u82 Z1109 82),Z2200,Z3953,(R u82 Z1109 82)⟩⟩,⟨⟨Z401,(R Z1418 u60 60),(R u59 Z2609 59),Z4104⟩,⟨Z716,(R (R Z1794 u67 67) u97 97),(R u63 (R u59 Z3037 59) 63),Z716⟩,⟨(R (R Z967 u67 67) u81 81),Z2013,Z3849,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u124 Z2257 124),Z3973,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1235,Z2331,Z4023⟩,⟨Z557,(R (R Z1496 u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4126⟩,⟨Z784,Z1852,Z3352,Z784⟩,⟨Z1027,Z2093,Z3913,Z1027⟩⟩,⟨⟨(R u69 Z277 69),(R u18 Z1306 18),(R (R Z2381 u112 112) u126 126),Z4042⟩,⟨Z599,(R (R Z1552 u96 96) u126 126),(R (R Z2800 u120 120) u126 126),(R Z4145 u120 120)⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1910 34),Z3613,(R (R Z826 u96 96) u112 112)⟩,⟨Z1076,(R u98 Z2152 98),(R Z3936 u120 120),Z1076⟩⟩,⟨⟨Z336,Z1375,(R u34 (R u18 Z2557 18) 34),(R Z4061 u120 120)⟩,⟨Z654,(R u98 Z1742 98),(R (R Z2961 u123 123) u125 125),Z654⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1958,Z3767,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),(R Z3957 u120 120),(R u82 Z1120 82)⟩⟩,⟨⟨Z405,(R u124 Z1429 124),Z2636,Z4108⟩,⟨Z720,(R u34 Z1801 34),(R u128 (R u124 Z3110 124) 128),Z720⟩,⟨(R u18 Z974 18),Z2021,Z3857,(R u18 Z974 18)⟩,⟨Z1182,(R u124 Z2269 124),(R Z3977 u120 120),Z1182⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1265,Z2341,Z4027⟩,⟨(R (R Z564 u67 67) u73 73),(R u32 Z1501 32),(R (R Z2747 u119 119) u125 125),Z4130⟩,⟨(R u32 Z789 32),Z1880,Z3491,(R u32 Z789 32)⟩,⟨(R Z1046 u5 5),(R (R Z2114 u73 73) u97 97),Z3918,(R Z1046 u5 5)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4046 u120 120)⟩,⟨Z617,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4151 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z3637,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1088 18),(R u98 Z2161 98),Z3943,(R u18 Z1088 18)⟩⟩,⟨⟨Z346,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z4081⟩,⟨(R u69 Z664 69),Z1763,(R u124 Z2994 124),(R u69 Z664 69)⟩,⟨Z936,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3794,Z936⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2224,Z3963,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z462,(R Z1441 u96 96),(R (R Z2645 u119 119) u123 123),(R Z4113 u126 126)⟩,⟨Z724,(R u34 Z1814 34),(R u124 Z3117 124),Z724⟩,⟨(R u82 Z997 82),Z2041,Z3896,(R u82 Z997 82)⟩,⟨(R u32 Z1190 32),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3985,(R u32 Z1190 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
