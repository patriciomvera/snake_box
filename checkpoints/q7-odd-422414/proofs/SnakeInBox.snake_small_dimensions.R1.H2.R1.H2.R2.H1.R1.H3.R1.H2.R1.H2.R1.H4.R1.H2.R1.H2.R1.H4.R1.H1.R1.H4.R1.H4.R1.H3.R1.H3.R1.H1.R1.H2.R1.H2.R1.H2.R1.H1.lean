import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132504104607919) (lf 53332555702301) (lf 9664315408)) (node (lf 1187857) (lf 136901614297241) (lf 129207784521898) (lf 11677319203)) (node (lf 32437673615379) (lf 1728707) (lf 1135043461982863572) (lf 133053792796736)) (node (lf 88858040197222780681601030) (lf 62127843434513) (lf 3227907) (lf 138555109113976))) (node (node (lf 9597689991) (lf 12550824083) (lf 576514084523606048) (lf 105563317338136)) (node (lf 5570256915) (lf 549471593488007194) (lf 7584211023) (lf 11677491246)) (node (lf 121508719763613) (lf 109964519030918) (lf 4722911483302723125304) (lf 16241942642)) (node (lf 32438747504683) (lf 1744981) (lf 3260711) (lf 32438747504683))) (node (node (lf 5033287691) (lf 2007189) (lf 4353927054535982596134) (lf 100066027552796)) (node (lf 954848893111279762) (lf 11658900734477227884572) (lf 132506990739664) (lf 12214452278)) (node (lf 53328528793629) (lf 15772262603) (lf 2072701) (lf 15435874390)) (node (lf 4094009387) (lf 531473140380483654) (lf 3342661) (lf 4094009387))) (node (node (lf 1171471) (lf 100617260679318) (lf 136904835915977) (lf 11677319198)) (node (lf 100065692762246) (lf 576496490458251296) (lf 134156727763122) (lf 12483076154)) (node (lf 106113677893785) (lf 15906480269) (lf 1007735) (lf 16643981413)) (node (lf 96768768688294) (lf 119311240331416) (lf 3342709) (lf 96768768688294)))) (node (node (node (lf 1204363) (lf 131954281685166) (lf 14832803997) (lf 126453501706256)) (node (lf 114909770817679) (lf 136902151184537) (lf 68726792233005) (lf 1597475)) (node (lf 10537361555) (lf 1679555) (lf 8121147447) (lf 1597518)) (node (lf 127005875364007) (lf 62128917192721) (lf 3244303) (lf 127005875364007))) (node (node (lf 11208351879) (lf 133603213631667) (lf 106994141370980030466244642) (lf 10201251864)) (node (lf 10403111059) (lf 103366643826858) (lf 7449960495) (lf 11677728814)) (node (lf 8117414157133615939724) (lf 3837319128084159971336) (lf 136905574121688) (lf 16913031292)) (node (lf 90068884478223274941366282) (lf 6241853525) (lf 3309867) (lf 90068884478223274941366282))) (node (node (lf 10403029131) (lf 31339772796951) (lf 128108608413863) (lf 13087506460)) (node (lf 30238650343447) (lf 12685107357) (lf 1990771) (lf 126456051843126)) (node (lf 35736342749201) (lf 1679437) (lf 4722929499901061201980) (lf 16643981398)) (node (lf 26941189349391) (lf 1777753) (lf 3277139) (lf 26941189349391))) (node (node (lf 43432789811215) (lf 66524816023607) (lf 136355549880520) (lf 548894)) (node (lf 119307280507017) (lf 106115557105825) (lf 13724936101522781798484) (lf 133053390143546)) (node (lf 105563922071696) (lf 44535523106831) (lf 8658067577) (lf 133056342933606)) (node (lf 1450033) (lf 14832787659) (lf 3309947) (lf 1450033)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 139103053717661) (lf 136349106503696)) (node (lf 114910844559497) (lf 67624059232299) (lf 139104127639757) (lf 15704342563)) (node (lf 12550627475) (lf 1745101) (lf 7986798679) (lf 1597536)) (node (lf 126456052433063) (lf 1728595) (lf 3178789) (lf 126456052433063))) (node (node (lf 13356032135) (lf 1548467) (lf 133056612294850) (lf 128653061865496)) (node (lf 14161240211) (lf 1548349) (lf 1974385) (lf 131953073193006)) (node (lf 17594266632214) (lf 13490512009) (lf 1121530463204868280) (lf 15435874382)) (node (lf 129204361715851) (lf 14832836821) (lf 3277113) (lf 129204361715851))) (node (node (lf 11476787339) (lf 531455546046693414) (lf 127008761233574) (lf 10469810204)) (node (lf 47830836371475) (lf 16980123837) (lf 4501537042520553046066) (lf 136351656640566)) (node (lf 35736342732825) (lf 14027432139) (lf 139104597410012) (lf 15704342624)) (node (lf 216198623455920142) (lf 53332287348761) (lf 3162467) (lf 216198623455920142))) (node (node (lf 25840603750407) (lf 66524816023577) (lf 4501501008774590709802) (lf 786462)) (node (lf 7969822186296669536392) (lf 106115489988768) (lf 16712114419) (lf 13087801408)) (node (lf 417827) (lf 495439944778072078) (lf 8658034801) (lf 133056611369066)) (node (lf 35737416622121) (lf 1728667) (lf 9663922192) (lf 35737416622121)))) (node (node (node (lf 4764852231) (lf 11289920815357025861650) (lf 576514084792107088) (lf 10200834072)) (node (lf 7674638256168252850316) (lf 67623924883483) (lf 138554371817676) (lf 16912449571)) (node (lf 51131384569883) (lf 56630687948871) (lf 66528440393785) (lf 15705071722)) (node (lf 2751782921) (lf 16309199059) (lf 3309861) (lf 2751782921))) (node (node (lf 110511187435657) (lf 1515669) (lf 958565) (lf 138548666662936)) (node (lf 86321931657363) (lf 68723570860077) (lf 132507057856721) (lf 102266795671606)) (node (lf 1318945) (lf 15638143177) (lf 8255332459) (lf 16643981390)) (node (lf 128654538793098) (lf 14832803989) (lf 3195205) (lf 128654538793098))) (node (node (lf 7453250302387237781643) (lf 100617327796375) (lf 108807456308923179341512744) (lf 133051376877596)) (node (lf 84023517438318590189256710) (lf 35738222010417) (lf 134706483585203) (lf 13087752250)) (node (lf 53328528744465) (lf 15906513101) (lf 1139544861982818492) (lf 16912449632)) (node (lf 495421800352890894) (lf 66526963769369) (lf 3211625) (lf 495421800352890894))) (node (node (lf 81605370723237347941498886) (lf 12416639129) (lf 129207851638955) (lf 16107044894)) (node (lf 17044376608787) (lf 680003) (lf 139104933028053) (lf 12885729344)) (node (lf 1368103) (lf 53331750412365) (lf 8657969217) (lf 136355548954736)) (node (lf 62126769446957) (lf 1810525) (lf 102264245534736) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 132503030849681) (lf 68725987057693) (lf 9664380944)) (node (lf 88520417992845) (lf 12953526425) (lf 1941613) (lf 12214255651)) (node (lf 32437673615371) (lf 1859779) (lf 8121147507) (lf 136352327729216)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 3293443) (lf 88859811084653856798556166))) (node (node (lf 11208302727) (lf 16308986035) (lf 1859683) (lf 10201096216)) (node (lf 10134659219) (lf 103916399648939) (lf 7584210991) (lf 13087653934)) (node (lf 6936696433977169445004) (lf 1646665) (lf 136905641238745) (lf 16643981379)) (node (lf 58827026571307) (lf 5973385299) (lf 3309863) (lf 58827026571307))) (node (node (lf 2885902347) (lf 1098981675520901268) (lf 4353927054535982366758) (lf 102265050841116)) (node (lf 1237015) (lf 12953559227) (lf 132506990739632) (lf 12214517814)) (node (lf 18144022437905) (lf 13758980235) (lf 68727732084797) (lf 15704342614)) (node (lf 4094042157) (lf 531473140380483606) (lf 3162443) (lf 4094042157))) (node (node (lf 17043571204107) (lf 1515577) (lf 136905372803273) (lf 12214255646)) (node (lf 1253401) (lf 576496490189815840) (lf 133605831098546) (lf 126456320278586)) (node (lf 106113677893777) (lf 8707854109071898132620) (lf 1007727) (lf 16912449637)) (node (lf 96768768688270) (lf 1810643) (lf 3252619) (lf 96768768688270)))) (node (node (node (lf 1597579) (lf 131953275027600) (lf 16980353229) (lf 128652524994576)) (node (lf 97316510998665) (lf 1531963) (lf 110016824881924623227781164) (lf 639011)) (node (lf 102814874558603) (lf 1745091) (lf 7986896999) (lf 704579)) (node (lf 127005338427527) (lf 132505178579089) (lf 3293455) (lf 127005338427527))) (node (node (lf 13355835527) (lf 133602945163411) (lf 133606435250403) (lf 10201333784)) (node (lf 12013723795) (lf 103366643826842) (lf 7449927759) (lf 11677769774)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 136905574121656) (lf 704590)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 3162419) (lf 90068884532266470469812234))) (node (node (lf 11476770955) (lf 31339772698647) (lf 127558852821190) (lf 10469621788)) (node (lf 47830836387863) (lf 16980091067) (lf 67627817787475) (lf 128655075131446)) (node (lf 53328528793617) (lf 6241755211) (lf 4722929499900524331068) (lf 16912449622)) (node (lf 26941189316623) (lf 53332287348821) (lf 3342675) (lf 26941189316623))) (node (node (lf 43433863553039) (lf 66524279136297) (lf 1925227) (lf 1597470)) (node (lf 119307817394313) (lf 106115288670369) (lf 13724936103172250566740) (lf 136351925076026)) (node (lf 105563922038928) (lf 61028331806735) (lf 8658067569) (lf 136354877866086)) (node (lf 35737416622125) (lf 14832787611) (lf 3342715) (lf 35737416622125)))) (node (node (node (lf 1006706695) (lf 63225878470707) (lf 139103053652125) (lf 138548129792016)) (node (lf 114910844690577) (lf 67624059232283) (lf 139104396091597) (lf 16107044899)) (node (lf 12550627467) (lf 116561924391106) (lf 7986798647) (lf 15435874371)) (node (lf 126455515504774) (lf 63227757764691) (lf 3195173) (lf 126455515504774))) (node (node (lf 7305658333200028598407) (lf 1466517) (lf 827491) (lf 131951596797976)) (node (lf 14161436819) (lf 35738222026797) (lf 62129856913457) (lf 133052584837166)) (node (lf 17594266632206) (lf 14564335817) (lf 8389615731) (lf 15704342606)) (node (lf 129205167022219) (lf 16443449557) (lf 3277117) (lf 129205167022219))) (node (node (lf 13624270987) (lf 531455546046693398) (lf 1908841) (lf 126454307012636)) (node (lf 30238650327047) (lf 139101174472861) (lf 4501537041969656250418) (lf 138550679928886)) (node (lf 53328528777241) (lf 15906480331) (lf 139104597409980) (lf 16107044960)) (node (lf 495422350444281894) (lf 66526426882073) (lf 3260771) (lf 495422350444281894))) (node (node (lf 43432789794823) (lf 11511308765289750265880) (lf 130307900334283) (lf 827422)) (node (lf 7969822190145161576584) (lf 106115221553312) (lf 139104664576213) (lf 12885540928)) (node (lf 811043) (lf 495439944778039310) (lf 8658034785) (lf 136355146301546)) (node (lf 35737416622097) (lf 1663131) (lf 9663963152) (lf 35737416622097)))) (node (node (node (lf 2617434119) (lf 12550856883) (lf 436899747296051232) (lf 95667712540696)) (node (lf 1812127763) (lf 549472143847866410) (lf 138554573168844) (lf 100067235512366)) (node (lf 3394471143134332141588) (lf 56630687883271) (lf 4722911483303528562776) (lf 16107044931)) (node (lf 3825606697) (lf 14295916691) (lf 3326245) (lf 3825606697))) (node (node (lf 109960827576454) (lf 2007225) (lf 1892455) (lf 10469228572)) (node (lf 10537345173) (lf 68723570860061) (lf 132507057856689) (lf 105565330604086)) (node (lf 18144022470681) (lf 15638012041) (lf 8255332411) (lf 16912449614)) (node (lf 128655344099466) (lf 9003002018649834406036) (lf 3227973) (lf 128655344099466))) (node (node (lf 86321394720907) (lf 101167352135846) (lf 108807751488355205353373736) (lf 136349911810076)) (node (lf 100615582834835) (lf 35738221944865) (lf 133605898215603) (lf 12482887738)) (node (lf 53330676293657) (lf 14027432077) (lf 1056891) (lf 15704342629)) (node (lf 97318524510375) (lf 136903762026649) (lf 3342701) (lf 97318524510375))) (node (node (lf 96216999387275) (lf 16711622839) (lf 129758144512202) (lf 16241279006)) (node (lf 17044376608779) (lf 811075) (lf 16980582645) (lf 126456722931776)) (node (lf 30239724216359) (lf 53331750412361) (lf 8657838145) (lf 138554572243056)) (node (lf 62126769446953) (lf 68725987057749) (lf 105562780467216) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 132504104607889) (lf 12839492372788570325020) (lf 9664462864)) (node (lf 97316511015053) (lf 16711688377) (lf 68727060930667) (lf 12482723875)) (node (lf 10404224881745549475850) (lf 11953940565911115726914) (lf 8121147495) (lf 138551351017536)) (node (lf 88859811120682653817520134) (lf 53331750395921) (lf 3326211) (lf 88859811120682653817520134))) (node (node (lf 13355786375) (lf 16308920467) (lf 63229100089443) (lf 13087473688)) (node (lf 10403094675) (lf 103916399648923) (lf 7449960551) (lf 11677581358)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 136905641107641) (lf 16644595832)) (node (lf 58827831894059) (lf 6241820755) (lf 3326247) (lf 58827831894059))) (node (node (lf 5033385995) (lf 1499191) (lf 4353927053985891008550) (lf 105563585773596)) (node (lf 17044108140563) (lf 106115557187741) (lf 132506990543024) (lf 12214599734)) (node (lf 35736342749209) (lf 15772246155) (lf 4722929499901061333084) (lf 16107044950)) (node (lf 1433647) (lf 531473140380385302) (lf 3342667) (lf 1433647))) (node (node (lf 17043571204103) (lf 35737953558569) (lf 131957033582792) (lf 12482723870)) (node (lf 88520954929301) (lf 106115557171377) (lf 2007157) (lf 128655343566906)) (node (lf 106113677861009) (lf 44535523139599) (lf 974959) (lf 128658296356966)) (node (lf 96768768655502) (lf 1810635) (lf 3187075) (lf 96768768655502)))) (node (node (node (lf 1597587) (lf 131954281685136) (lf 14832738461) (lf 131951059927056)) (node (lf 97317584773261) (lf 67624059232307) (lf 139104396091627) (lf 704547)) (node (lf 10537361547) (lf 1679561) (lf 7986896983) (lf 1597526)) (node (lf 127005875298439) (lf 132505178546321) (lf 3162391) (lf 127005875298439))) (node (node (lf 11208417415) (lf 133603213598867) (lf 128658297348290) (lf 10201374744)) (node (lf 14161207443) (lf 103366643761306) (lf 7449927727) (lf 126455514972206)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 136905573990584) (lf 786510)) (node (lf 102816082649227) (lf 14832804051) (lf 3309875) (lf 102816082649227))) (node (node (lf 13624254603) (lf 65424767508503) (lf 127558852821158) (lf 10469687324)) (node (lf 47832447000599) (lf 139100906021021) (lf 67627817787443) (lf 131953610063926)) (node (lf 53330676293663) (lf 7315497035) (lf 4722929496601989447740) (lf 827488)) (node (lf 61026184060943) (lf 53332287348809) (lf 3244381) (lf 61026184060943))) (node (node (lf 25840603750411) (lf 66524279136281) (lf 4501501009324950700106) (lf 639006)) (node (lf 6789122479188201341064) (lf 106115490054320) (lf 139104933028083) (lf 138550948364346)) (node (lf 319523) (lf 61028197523471) (lf 8658067553) (lf 138553901154406)) (node (lf 26941189365777) (lf 14832722075) (lf 83572547584016) (lf 26941189365777)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 1135028616360984732) (lf 85772107743256)) (node (lf 6493974569610265067656) (lf 67623924949035) (lf 138554573168874) (lf 16241279011)) (node (lf 837755303000948874) (lf 1630279) (lf 7986667575) (lf 15436636262)) (node (lf 126456052375686) (lf 63227757748243) (lf 3227941) (lf 126456052375686))) (node (node (lf 84122371432583) (lf 2007219) (lf 860261) (lf 133051108442136)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 62129856716849) (lf 136351119769646)) (node (lf 17594266599438) (lf 15638077641) (lf 8389615723) (lf 16107044942)) (node (lf 102266259726474) (lf 14564368533) (lf 3350935) (lf 102266259726474))) (node (node (lf 11476885643) (lf 531455546046595094) (lf 66528037642343) (lf 128653330300956)) (node (lf 47830836371463) (lf 16980091037) (lf 134706483716307) (lf 105565599039546)) (node (lf 53328528777233) (lf 13758980237) (lf 139104597278908) (lf 16241279072)) (node (lf 495422350444281870) (lf 66526963769429) (lf 3309923) (lf 495422350444281870))) (node (node (lf 43433863667727) (lf 11511308769138242289688) (lf 130307900334251) (lf 15435874334)) (node (lf 7969822190145161560200) (lf 581699) (lf 16980549875) (lf 12885606464)) (node (lf 368681) (lf 495439394686681102) (lf 8658034753) (lf 138554169589866)) (node (lf 62126769446959) (lf 14161633435) (lf 95667175669776) (lf 62126769446959)))) (node (node (node (lf 4764917767) (lf 12282388627) (lf 576514084792107040) (lf 100065759117336)) (node (lf 5570224147) (lf 549472143847866394) (lf 7584211051) (lf 102266258800686)) (node (lf 121506840682651) (lf 127007083520135) (lf 4722911483303528562744) (lf 16107724912)) (node (lf 7046897705) (lf 16309182611) (lf 3162407) (lf 7046897705))) (node (node (lf 1138699) (lf 1548437) (lf 57731273252903) (lf 10469269532)) (node (lf 117108525703317) (lf 35738221912093) (lf 132507057660081) (lf 12214362166)) (node (lf 18144022470673) (lf 1663051) (lf 8255266875) (lf 786518)) (node (lf 1053944579064422538) (lf 48934106488855) (lf 3260741) (lf 1053944579064422538))) (node (node (lf 112710479126669) (lf 101167352135830) (lf 136905372803303) (lf 138548935098396)) (node (lf 100615582834823) (lf 576496490458316848) (lf 134156727894226) (lf 12482953274)) (node (lf 53330676293649) (lf 15906611405) (lf 1056887) (lf 16107044965)) (node (lf 97318524510351) (lf 136903761928345) (lf 3285391) (lf 97318524510351))) (node (node (lf 96216999387271) (lf 106115288719513) (lf 129758144512170) (lf 16643981342)) (node (lf 32437673631771) (lf 1630403) (lf 16712114389) (lf 128655746220096)) (node (lf 30239724199943) (lf 62128917192783) (lf 3162371) (lf 136355683172466)) (node (lf 62126769446929) (lf 53332555767837) (lf 9664225296) (lf 62126769446929))))) (node (node (node (node (lf 1597575) (lf 105564995960976) (lf 16980353237) (lf 9664503824)) (node (lf 97317584773263) (lf 16711622809) (lf 68727060930637) (lf 12885426211)) (node (lf 102814874558611) (lf 1646787) (lf 8121147479) (lf 639043)) (node (lf 100617059360903) (lf 53331750363153) (lf 3350935) (lf 100617059360903))) (node (node (lf 10134610055) (lf 102816619585683) (lf 106993846205060452603936802) (lf 10201186328)) (node (lf 12013707411) (lf 102816351084699) (lf 7449960527) (lf 11677646894)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 136904835801273) (lf 16912449603)) (node (lf 58827026554891) (lf 7852433491) (lf 3244331) (lf 58827026554891))) (node (node (lf 5033517067) (lf 31339772796967) (lf 128108608643239) (lf 10469531676)) (node (lf 17044108140551) (lf 139101174472891) (lf 132506722107568) (lf 12214640694)) (node (lf 53328528793625) (lf 1053954476615417994) (lf 4722929499901061333052) (lf 16241279062)) (node (lf 26941189349415) (lf 531472590289027094) (lf 3162451) (lf 26941189349415))) (node (node (lf 25840603766799) (lf 35737953558553) (lf 136355080093896) (lf 12885426206)) (node (lf 119307817394327) (lf 106115557171361) (lf 68727597867123) (lf 131953878499386)) (node (lf 88521156264080) (lf 61028331806791) (lf 70376932425838) (lf 131956831289446)) (node (lf 96218677297294) (lf 1810587) (lf 3219847) (lf 96218677297294)))) (node (node (node (lf 106662426919046) (lf 1466419) (lf 16980353181) (lf 133050571571216)) (node (lf 114909770817673) (lf 33539064422427) (lf 132507057873101) (lf 786467)) (node (lf 12550643867) (lf 1745097) (lf 7986896951) (lf 786499)) (node (lf 100067236438150) (lf 114912656949392) (lf 3244315) (lf 100067236438150))) (node (node (lf 13355901063) (lf 1515699) (lf 133056343859394) (lf 126454038577176)) (node (lf 12013756563) (lf 102816283967642) (lf 7449731119) (lf 128654538260526)) (node (lf 17044242358287) (lf 15638012103) (lf 136904768684216) (lf 827470)) (node (lf 129205167055019) (lf 16443416787) (lf 3211577) (lf 129205167055019))) (node (node (lf 10403045515) (lf 65424633258023) (lf 127558852591782) (lf 10469769244)) (node (lf 30238650327059) (lf 12953559197) (lf 64329148424243) (lf 133053121708086)) (node (lf 18143888220177) (lf 6241787981) (lf 139104664527069) (lf 15435874400)) (node (lf 61026049777679) (lf 66526963769431) (lf 3318163) (lf 61026049777679))) (node (node (lf 43432789794827) (lf 66524816023593) (lf 4501501009324950700074) (lf 704542)) (node (lf 7969822190145161576596) (lf 106115490054304) (lf 136905641320661) (lf 12885450816)) (node (lf 352291) (lf 495439944778072134) (lf 8658067521) (lf 131957099724906)) (node (lf 62125695688749) (lf 1728715) (lf 85771570872336) (lf 62125695688749)))) (node (node (node (lf 2617368583) (lf 11289920813158002606098) (lf 70925010280529) (lf 10200793112)) (node (lf 7674638247921714299016) (lf 67623924949019) (lf 131957302051020) (lf 16643981347)) (node (lf 1286173) (lf 47834058006599) (lf 2039929) (lf 15704342595)) (node (lf 3825541159) (lf 12470512450370236071954) (lf 3260709) (lf 3825541159))) (node (node (lf 110511187370119) (lf 1548473) (lf 893029) (lf 136349643374616)) (node (lf 1220629) (lf 68723839311931) (lf 70926084186161) (lf 138550143057966)) (node (lf 17044175241230) (lf 14027399305) (lf 8389615675) (lf 16241279054)) (node (lf 128655344124075) (lf 16443482325) (lf 3178821) (lf 128655344124075))) (node (node (lf 13624500363) (lf 531454995955236886) (lf 66527500755017) (lf 131951865233436)) (node (lf 47832447049751) (lf 1581121) (lf 134706483716275) (lf 12482797626)) (node (lf 53330676293661) (lf 14832771277) (lf 139104060407996) (lf 16643981408)) (node (lf 495422350444249102) (lf 66526963769417) (lf 3342691) (lf 495422350444249102))) (node (node (lf 81604190059559036492267526) (lf 12953526455) (lf 130307900137643) (lf 15704342558)) (node (lf 1269787) (lf 614467) (lf 16443662549) (lf 12885688384)) (node (lf 1315106069726691362) (lf 1712209) (lf 8657969249) (lf 133057014022256)) (node (lf 62125695688721) (lf 120960373571738) (lf 100065222246416) (lf 62125695688721)))) (node (node (node (lf 4765048839) (lf 16308953267) (lf 576514084792041504) (lf 102264782405656)) (node (lf 3422773267) (lf 549472143847800858) (lf 7584211047) (lf 105564793733166)) (node (lf 121506840682645) (lf 126457260597442) (lf 4722911483303528431672) (lf 16241279043)) (node (lf 1400875) (lf 1089987672217763986) (lf 3211559) (lf 1400875))) (node (node (lf 1812062219) (lf 2007229) (lf 4353927054535982596166) (lf 95667980976156)) (node (lf 14295441557) (lf 68723839311901) (lf 132506789224625) (lf 13087719478)) (node (lf 35736342749213) (lf 12175328511995280900106) (lf 13946297033705831350330) (lf 827478)) (node (lf 3288703019) (lf 65426915254295) (lf 3293509) (lf 3288703019))) (node (node (lf 112159850864778) (lf 101167352037526) (lf 132506789404873) (lf 286750)) (node (lf 83573018345606) (lf 576496490458316832) (lf 134156727894194) (lf 12483035194)) (node (lf 88521223381137) (lf 14832738445) (lf 1056879) (lf 16241279077)) (node (lf 97318524477583) (lf 136354006204616) (lf 3277173) (lf 97318524477583))) (node (node (lf 79174434898054) (lf 136902151184567) (lf 129758144315562) (lf 16912449566)) (node (lf 32437539397651) (lf 1663171) (lf 16980549845) (lf 131954281152576)) (node (lf 56628540203047) (lf 53331750412305) (lf 3187075) (lf 138554706460786)) (node (lf 106114751783057) (lf 68725987057741) (lf 13087408144) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e0e30281f70d51 0x1e160fb81fd0d3d 0x1e142fa81f50bf5 0xdf4250836e8f0b) (w 0x127c25087308f0f 0x1e2e19983128f13 0x1ab23c6c505087d 0x1ac23c7c7670946)) (q (w 0x1e3e3c7849f095a 0x11123c8c1f305c5 0x3dc155479382fe 0x1e5e215844a8f2b) (w 0x9423ccc14d0841 0xc0c23d479b84d2 0x574210479d85fe 0x1e8618a83c08f3f))) (q (q (w 0x74a3d1c1af03cd 0x61c12f47a582fe 0xddc21047a781ba 0x1eae0cf81d28f53) (w 0x19923d6c1f505c5 0x147a3d7c661035e 0x30c12e47b184c6 0x1ed6229851a8f67)) (q (w 0x1ede28285070e81 0x1ee624e84a50ecd 0x1edc3b585110e91 0x1ad428386a68f77) (w 0x141c28a86d08f7b 0x1d2428486c28f7f 0x6940ea47c18f7e 0x5340a486048f87)))) (q (q (q (w 0x1f1e1e784208f8b 0x16aa3e4c22d001d 0x85c2c885ab8bca 0x14c23f421782ee) (w 0xac43ca47cb83c6 0x1f3606481348f2b 0x123426047cf828e 0x4a616981288fa3)) (q (w 0x13823e9c1890899 0x123423d47d589da 0x1f6623185288faf 0x3a3edc70d001d) (w 0x1d623eec109021a 0x1b7a3efc6df059a 0x1d623f0c6d50af6 0x1ca400747e38ade))) (q (q (w 0x1f9e378800e8fcb 0x3a3f4c711001d 0x161c2e047eb8db2 0x1e023f6c59b060a) (w 0x1aea3f7c74b0a0e 0x19ba3f8c6f50a2a 0x3a3f9c6630a2a 0x9a43a447f58d7e)) (q (w 0x1b4a3fbc6f50d86 0x62413047f98a2a 0x1ff620583128ff7 0x1b1436183cf0da1) (w 0x1bdc13487568fff 0x179c2c948018d8a 0x1d5a401c1770b5e 0x1522402c73d0a0e))))) (q (q (q (q (w 0x16dc18248078a66 0x1b7428386ea9013 0x19bc283867c9017 0x198c284867c901b) (w 0x19e4250866c901f 0x5dc2c3859a9023 0x166e276852c8b0f 0x14b2409c1130559)) (q (w 0x154154481589e2 0x6b43f448178556 0x6bc23f48198d52 0x1c0c28187009037) (w 0x1aec2848702903b 0x1b142848756903f 0x1bd428687009043 0x209610082ec9047))) (q (q (w 0x11f2413c4ed09bd 0x11743bd48298856 0x13b4294482b8eda 0x1d1422e8740905b) (w 0x15b42b48756905f 0x19c42b9867c9063 0x15c42bb87569067 0x1bdc2b98702906b)) (q (w 0x15ec2ba8756906f 0x15cc3684837906e 0x117435848398d8a 0x4d433c483b8d5a) (w 0x20fe118825a907b 0x20fa420c3730cd9 0x127433b483f8312 0x62422748438cf2)))) (q (q (q (w 0x211e0c481e6908b 0x212633a84ab0cd9 0x212e33684a70ced 0x14dc33d82290cc9) (w 0x1972426c67f0a66 0x159a427c2b7056a 0xad437448518a66 0xafc35b48538cb2)) (q (w 0x12bc37948558c7e 0xc0c22848578d3e 0x4d4420485985fa 0x1d8440182729083) (w 0x2176351800e90b7 0x1d0242fc3c50de9 0x3a430c72b0956 0x103409248638e12))) (q (q (w 0x1d3c2b9876a90cb 0x21a60d681e290cf 0x1314261833508cd 0x129424f876e90d7) (w 0x1444285874690db 0x19d407e865290df 0x15cc3bc48718dc6 0xaa2439c8350ea6)) (q (w 0x97243ac2c30436 0x131a43bc0db044e 0x1ad243cc3330672 0x147a43dc6a7079e) (w 0xafc16f487d89ce 0xaec0d2829e90ff 0x220e1e9851e9103 0x252442c2130539)))))) (q (q (q (q (q (w 0x11ba443c04b00a2 0xf6428f4889890a 0x223610984d09117 0xaaa447c1e903a9) (w 0x1b72448c22f046e 0x6940ec48938556 0x225e0dc82ae912b 0x164444cc5e50af9)) (q (w 0x69c44dc1770002 0x114c28e41a78346 0x227e273867c913b 0x19fa450c1790889) (w 0xafc170489f913e 0x15fc2be80009147 0x15fe10782568afb 0x152a445c26d1115))) (q (q (w 0x13942a348a5890a 0x22a6109829a914f 0xa7a455c26d04a9 0x22be0f188ad833e) (w 0xb82458c7f705bd 0x83c12948b383d2 0x22de15882de916b 0xb8a45cc17904a9)) (q (w 0x9a431b48bb83d2 0x109423848bd84ce 0x1bac0d286b4917f 0x1a6c134869e9183) (w 0x2316136851e9187 0x151a463c17f03b1 0xcd41c745478906 0x1202464c4c3098a)))) (q (q (q (w 0x75a465c05100a6 0x9a417148cd82fe 0x2346246847c919f 0x942469c2b505bd) (w 0xac42aa48d58426 0x2366246855091af 0x1c9246dc2690ccd 0x1ff246ec6f104d2)) (q (w 0x32412947fd880e 0x2386109825291bf 0x1542471c4e50aa9 0xe7a472c557047e) (w 0x12f424b48e7875e 0x23ae22f84c091d3 0x171a476c2b105c1 0x170a2e3c5b70bca))) (q (q (w 0x139c39d45c38bca 0x23c645b82aa91df 0x1552479c2c70aa9 0x7cc30648f589f2) (w 0xf4c29048f78d62 0x7140fa88f691f3 0x23de3c288f691f7 0x1c0a47ec1a503a5)) (q (w 0xec418948ff84da 0x240e23384c09203 0x982482c32d0625 0xeb41894907841e) (w 0x14a411d852e9213 0x24360bf84409217 0x114c221490f88a6 0x244e23285289223))))) (q (q (q (q (w 0x3a48ac1b103cd 0x8dc17849178c4a 0x22642db491985e6 0x226a2dbc3050002) (w 0x8a413048998422 0x247611482ae9237 0x15423f6c7ed02ed 0x13b42a8491f8766)) (q (w 0x15b42bd87049243 0x249619683209247 0xb82493c3890841 0x156c16f4929856a) (w 0x156c1e8841c9257 0x1ad44618252925b 0x11cc24b492f8d36 0x24c62a884dd06a6))) (q (q (w 0x222a499c0f70261 0x32c098488b8a12 0x24de11484e2926b 0x159a49cc21d04b9) (w 0xcac227493b8a06 0x3f449a493d866a 0x250611b852c927f 0xb7a43fc56f10fd)) (q (w 0xdf41b849438aea 0x121423649458942 0x131a236c535093a 0x584177494788ba) (w 0x8d411f82a89293 0x253603481329297 0x14824a7c0fd0261 0x18524a8c45507b2)))) (q (q (q (w 0x159a4a9c5ed027a 0x14142b34955895e 0x2566248847a92af 0x12024adc22909bd) (w 0x13dc26e495d868a 0x126a4b0c42b12bf 0xbbc179820505a2 0x259606683c492c7)) (q (w 0x1ada4b3c0690269 0x8bc2964969891a 0x1a6c28983c492d7 0xf6c066861a92db) (w 0xf24353831912da 0x1a6c27784e112d6 0x25a4358496d8d5a 0x25be2b8856912d3))) (q (q (w 0x25a24b8c0d70789 0x24d24b4c5770ada 0x25d630d8973828e 0x1624bbc0d70261) (w 0x6cc48e497980b6 0x25ee1bd8420923b 0x10824bec453087d 0xfe420e497f86fe)) (q (w 0x260e0a0863e9303 0x186a4b4c9690d51 0x4ac31f4985828e 0x262618c83c4930f) (w 0x159a4c5c4030839 0x263e356898d8956 0x17d434f827f12c5 0x258e09c815902b6))))))) (q (q (q (q (q (q (w 0x19844c8c0f71269 0x1a9c354896307ee 0xec430d86a512da 0x13bc270896b07b6) (w 0xb144a449638622 0x8a427b84e092db 0x17062e083049327 0x14dc2b3499586f2)) (q (w 0x141427986b7132f 0x266e10f84e09333 0x1a6c4c9869d1332 0x4c24c9c6a50956) (w 0x267607b810f1306 0x25224c1c9830839 0x25c4330499f85a6 0x1ad4282887b1326))) (q (q (w 0x1aa435286a70632 0x1a724b1c6ad12c6 0x13bc35a89371332 0x25c434d499389ba) (w 0x21ec25589931333 0x1aa435286610632 0x13bc35a85050d4e 0x1ab44b1847309ba)) (q (w 0x264e018844c92c7 0x25864b0896912c5 0x107a4b1c0610269 0x115421f496986ee) (w 0xbca4d1c4ab1343 0x4e420e49a58506 0x17d40348372934f 0x26ae0ad841c9353)))) (q (q (q (w 0x268a4d6c3770831 0x265c34e49af8632 0x26ce1e988c49363 0x1aa24dac2a70369) (w 0x15b435449b78aee 0x10624ddc6b71373 0xb40c949bd8792 0xf124dfc25b04ba)) (q (w 0x270e30d89c18196 0x138c24080551369 0x1a6c11489b0936b 0x135c48983c912e2) (w 0x19843c786b10ad6 0x135e35686a70a22 0x135c4e2c4f109c1 0x26d421189a30d6a))) (q (q (w 0x1a9c35285110632 0x1ac41ae835307ee 0x123c35684910d6e 0x135e35189610626) (w 0x138a4b0c37d0831 0x10ac4d1c4dd046a 0xa6a26bc4d7136b 0xc641e049c7856e)) (q (w 0x272e27889129393 0xf024e6c141083d 0xe6418949cf8792 0x1ab428886a693a3) (w 0xf244e5887a93a7 0xe4435283190782 0x1a9c4e986ad09ae 0x8144d249d58d52))))) (q (q (q (q (w 0x51c34f85f50c36 0x275e09c814d0296 0x27544ecc48f13a1 0x9824eac4d70d46) (w 0x137a4edc451005e 0x277e27889dd843e 0xeb44a0c9410aa9 0x124427683130756)) (q (w 0x16ee2dd8304875b 0x137c1198231130d 0x10ac20c84f10806 0x135c1d686b713aa) (w 0x186a4c3c37d0d46 0xf4440a89e1850e 0x1a941b089870792 0xf8c35383130d52))) (q (q (w 0x135c35183f10732 0xc419049878d62 0x10824f1c44b089a 0x11a422549e58272) (w 0x1ef443d83c093cf 0xc5426b83910d4e 0x2754215898713ce 0x117429449878d52)) (q (w 0x1a8c4ec898693ab 0xeb44dd498789ae 0x1a8c4c3896f0d6a 0x56c21043ad89ae) (w 0x32409844d78d3e 0x261e0a0841c92df 0x27124ddc7fd1241 0x13c44cd49c58452)))) (q (q (q (w 0x14ac14083e09337 0xf141e489ca93b3 0xc6406b86ad0a22 0x27144d849cb8d5a) (w 0x1a9433089cb0d36 0x26dc35385110f1e 0x1a924d8c6ad0d62 0xfe41e486a912c2)) (q (w 0x1adc27689211226 0x1ac41d689b71362 0x16fe2df83049227 0x146a3c6c3190f19) (w 0x26c622a85050ae2 0x11ec35284230f19 0x1ad422a86a70682 0xeb4358878f1226))) (q (q (w 0x1e3635183130d5a 0x13023c7c38b0989 0xe2c4d4491392fa 0xc64255891306ee) (w 0x1a9c35286610a22 0x244e1a0847b0846 0xc124d4c3c90839 0x244c3c645c78b8e)) (q (w 0x1ab41d686a30626 0x1a7c10285f48f1b 0x14a2489c14d0296 0xc643c3497d92fa) (w 0xf241ed89c2938b 0x12ac18c897d0a22 0x1a9c35286610a22 0x1ab427784dd0846)))))) (q (q (q (q (q (w 0x101c2a8478d8f1a 0x26be28289ae880f 0x1aa24e1c1570841 0xcf423d49cb8ae6) (w 0xc644d787870846 0x27a64eb8420935f 0x240c1bb89eb8cc2 0x1ab435289af0d62)) (q (w 0x272c35386a910f6 0x1e363c683ad0d6a 0x107a481c9cd0c7d 0x50409849af87f2) (w 0x27b616282aa939b 0x1ed24f7c3410625 0x1a8c3de89e310f6 0x139435484ef0d6a))) (q (q (w 0x27bc3c6842b09ba 0xeb4215847b0d46 0x117426049f18f1a 0x1ad427686b693e7) (w 0x27c435485730ada 0x1e363c6842b09ba 0x27224f8c56b0acd 0x3dc15749f58a22)) (q (w 0x27e6138894293ef 0x96a4fdc26705c5 0x14b24fec25d005a 0xc0c21749ff84fe) (w 0xc7e17e831e885f 0xe7a190c2fd0641 0xbfc1a3439f8602 0x23de16b88f6868f)))) (q (q (q (w 0x2492473c30111cd 0x5bc0d4492585fa 0x116621a84588353 0x1e62274c43909d1) (w 0xbdc19f47998af6 0x6ae0b781aa867f 0x13aa21ac43508b5 0x5c410c44398872)) (q (w 0x6060b681808433 0xe5a21bc4370915 0x5b40c2439785f2 0x5b60b68182830b) (w 0x10a20c1c173084d 0x15cc445417382e6 0x10a62bb8926884f 0x20fa10bc171042d))) (q (q (w 0x1a5c42d42e585ca 0x122e29b888088b7 0x10720d3c16f034d 0x15dc20c44eb8af6) (w 0x216e24f843e907f 0x2142440c51512e1 0x15cc4a8488b8ade 0x25461e88964924f)) (q (w 0x24b8c5150acd 0x161400045838b06 0x62c080008b0b 0x5da2c0c59102ed) (w 0x16540bb45918b26 0x16562cb81768b27 0xc120bbc59902ed 0x16f418245978b72))))) (q (q (q (q (w 0x16662f4853e860b 0x174229fc5eb0a7d 0x17942c645b98bca 0x16762f2859c8b1b) (w 0x165a2c8c5e70b21 0x178c00045978bce 0x164e2f185928003 0x174a2ddc5e30b75)) (q (w 0x17742d045bd8bba 0x16562ee85948b43 0x162a182c5dd0609 0x173c2c1458b8b9e) (w 0x16fe2e785be8b07 0x16122d2c5b50b49 0xbec0c145858b6a 0x5ce17d81728307))) (q (q (w 0x5ca0c1c4330305 0xc0c21641738866 0x16d6181800e8867 0x23a22e7c689001d) (w 0x19ac00745d186b2 0x177638a800e8ba7 0x3a2f1c721001d 0x192400745e58e3a)) (q (w 0x17a6392800e8bcf 0x1e6a2f5c719001d 0x4ec49f46498a12 0x23a60a5894c8f37) (w 0x2542493c505124d 0x1a8c4e849518a2a 0xd0423d49d18f1a 0x280e25285669403)))) (q (q (q (w 0xb82502c0550371 0x160c2d64a07856e 0x282606b83c28b5b 0x159a505c0cd0785) (w 0xebc2714a0d8a6a 0x35c12943af89be 0x28462538566941f 0x159a509c7bd0acd)) (q (w 0x12642604a158a0e 0x286613882de942f 0x4d406a80d10b09 0x287627789d49437) (w 0x1e8250fc18d04bd 0x22ec26247a18722 0x288e2c285ca9443 0x24d2512c5090acd))) (q (q (w 0x111c12d4a27828a 0x131a515c52b1453 0x2172516c45d1166 0x8a4089825b031a) (w 0x28c61638556945f 0x1a4519c0d70269 0x28de29e8566946b 0x159a51cc2b11285)) (q (w 0x32c1e14a3b8a1e 0x30c0984a3d87a6 0x29062508566947f 0x1eca521c029001d) (w 0x140c43e47b3841e 0x29164e486ac90fb 0xf0a523c3910781 0x14e42b34a498722)))))))) (q (q (q (q (q (q (q (w 0x293613182e29497 0xbca527c53b0acd 0xac41774a518416 0x295652086b094a7) (w 0x159a52bc0cb0269 0x296e3538a598a1a 0x25da52ec4f90aa1 0x11744f14a5f81ee)) (q (w 0x298e10782aa94c3 0x186c169827d05dd 0x29960a681470d3e 0x106a533c15709d5) (w 0x67422c441b86fe 0x1044209831288b3 0x247a534c5570823 0x139c2a2491f8762))) (q (q (w 0x29ae16982f08a8b 0xaaa536c45f0895 0x275c3304a6f846a 0x29ce10282f094e3) (w 0x1a7c2fa863f05a6 0x4e40ad815902a6 0x504532863e94eb 0xcac2604a658272)) (q (w 0xcd42614a77865e 0x8142634a79898a 0x29f6215847a94f7 0x60253fc4f509bd) (w 0x14840cc80130496 0x115c19483730886 0x1aac2d0830506f6 0xe5a009c4ab0d42)))) (q (q (q (w 0x4e00985c91276 0x6661a7834b06dd 0xdbc02080150b09 0x664009432986e6) (w 0xf041e283a5013a 0x1a9c35a84ab0632 0xe5a009c87b0f7a 0x115e1e083c5013a)) (q (w 0x2741cb83290b95 0x1e5a04ec3c1078a 0xd1a2d0c3ad08be 0x123447245c986a6) (w 0xc5452389a29503 0x21ec3de86a70b42 0x2a0e25386af0856 0x21722e3c5c708ad))) (q (q (w 0x1e5c1ce8a85863a 0xd044e8845f1346 0x2a0c4148a7d00ae 0x2a0e25386af0856) (w 0xfe4543ca810d6d 0x146c22c851e9513 0x1aac22cc5970bb2 0x139c1ff84b10d42)) (q (w 0x2a2e23983f68b2f 0x165c1bd887b13d5 0x1ad4359887b0f7a 0x129c3578a831512) (w 0x4e00986ad1426 0x1abc00983fb150d 0x4e1fc8a13094e 0x1a7c2cbc2d105dd))))) (q (q (q (q (w 0x10124f5c13902ae 0x2952202c5bb0b9a 0x1162009c7bd0026 0x123c50045bb89ce) (w 0xdbc020833e8b9b 0xe4c1e04a0186e6 0xd9c1bd83790b76 0x2a1c2ddc4190956)) (q (w 0x1a8435584a70d5e 0x1ad449d86b10d6a 0x4c3de8a410d4e 0x117c4d687d09427) (w 0x1ab435786b70ffa 0x1a8c25584a70b76 0x1a9c35a86a10d56 0x4c3de8a410d62))) (q (q (w 0x16ee35a893b1426 0x1a9c1b38a471369 0x1acc3de84a70d5e 0xd9e25586ad0b76) (w 0x29f42ddc34113a1 0x26b63cb85a108be 0x159c00983670831 0x53416f40138f7a)) (q (w 0x4e43d801286cf 0x23923dec06f0b09 0x1f4422f8a138ffa 0x2a0e24686a306ee) (w 0x14e435785331511 0x2a0c20c80130d66 0x1abc29986b710f6 0x2a0e00986b30a72)))) (q (q (q (w 0xb1c543c2831291 0x1e640a0869f0c7e 0x14cc35b8a898842 0x2a361be853b0d3a) (w 0x2a32547c4750895 0x198400986b310f6 0x1082546ca830d62 0x186a548c37d028e)) (q (w 0x2a0c3588a91151a 0x2392541c66110f6 0x1ac4246847b07ca 0x186a546c42f06fa) (w 0x27a43588a911512 0x21ec3308a83151a 0x14ec34e85330d6e 0x4c35985390d5e))) (q (q (w 0x2a0e1f682aa93d3 0x12041d681b31509 0x2742546c42b14fa 0x2a341a08345150a) (w 0x26d429b839d0d3a 0x2a164d68a810d6e 0x29f41d6830d0935 0x2a144da83ef151b)) (q (w 0x18fa548c01313d2 0x4e40a0869f0252 0x6d402584210f32 0x26d41f783f10902) (w 0x4a61be842b0cc2 0x19842108a891309 0x1ac4548837d0252 0x27a443d8013150a)))))) (q (q (q (q (q (w 0x29f42d08a8c8253 0x1a9c4da83e90f42 0xcbc22643e990f6 0xf9453e432f88a2) (w 0x168621584dd0a9e 0x1ac441fc37d107d 0x16843d089ad130b 0x158409483f907d2)) (q (w 0x27a443d86a70026 0xfa61be84208253 0x28ba2d0c3f3112d 0x16841fb81110f62) (w 0x1e8611484e109ca 0x155c10782c7125d 0x16861a383530b42 0x35c2d0899d07ed))) (q (q (w 0x1adc2b087a10d36 0x1abc29e869d0a6a 0x21ec4f481290cc2 0x168635a80130d4e) (w 0x29c434f88c31255 0xab411482b1058e 0x44c1fb8057055e 0x1a7429a86b70b42)) (q (w 0x27a409486af0a7a 0x24c23d0c6b50026 0x168408983f709ea 0x14d435b89e90f42) (w 0x4a4357853d0d3a 0xb1c15645a18026 0x1ec616582aa8f43 0x136415548c38452)))) (q (q (q (w 0x282434d44d98aaa 0xe441f886611186 0x21ec35385610b42 0x1a7429a86b713d2) (w 0x4c09486af0a7a 0x21ec4c386608b43 0x1684207863f07f2 0x4a435785350d6e)) (q (w 0x13d446c41298026 0x26622d0c37d0d62 0x19842d0842114ca 0x14dc29e86b70d5e) (w 0x1ab418c85610d3a 0x138411d89be8b43 0x27a409485a10452 0x266400986a710f6))) (q (q (w 0x21ec00985610cc2 0x1a9c09486ad0632 0x230e08782aa8b43 0xc3c2708415047e) (w 0x1a743c68229061a 0x1adc29a85370d5e 0x21ec35385611332 0x10542078982882b)) (q (w 0x4c2d083f90cc2 0x1ab418c89e910f6 0xc6452386a70252 0x4c2b081290d5a) (w 0xab2009c87b0d4e 0x105615781298462 0x168619983390fa1 0xaaa497c10b0559))))) (q (q (q (q (w 0x281415549319266 0x266624d847a9307 0x2676186845f142d 0x96a4d6c0c30269) (w 0x117c3e849e98452 0x4e00986a8942f 0xb7a517c403083d 0x10241894a6584c6)) (q (w 0x8141794a71881a 0x25a64b48a2c950b 0x2902516c37d083d 0x2022544c6ad0a16) (w 0xd2c2e1ca010b86 0x12ac4e283cd0632 0x26321d4c3a906fa 0x1f424c6c6ad0a16))) (q (q (w 0xddc1be86b108c6 0x112c018818e9403 0x8bc12f4a91889a 0xf242104a9384c2) (w 0x2a5e1e4852c952b 0x2a6616f841d04c6 0x3dc0994a9b89ca 0xe5406883c6953b)) (q (w 0x2a7e1e48798872b 0x242a4bac0f712e9 0xf2c20c4aa188ba 0x2a8452a4aa387f6) (w 0x1acc353850d0026 0x112c19689e2954b 0x130448987a8954f 0xf2435484730986)))) (q (q (q (w 0xf741ed83128f53 0xf6c4ba83f69553 0x8d412e49758756 0x1a6c1408aab8a56) (w 0x30c06580d70c36 0x3dc4eb8130955b 0x14345568a4907ee 0x11741e486b30d4e)) (q (w 0x1a8c22e8aa70f52 0x2a9452a80130d52 0x198435986a70a1a 0x275e14482f28f53) (w 0x1ea635987a91319 0x131c48989a91215 0x4c22e83f906ee 0xec41ab878a9227))) (q (q (w 0x244c4de8aa08f17 0x242a489c01307f2 0x244c4c7498d88c6 0x244c28686a69227) (w 0x118448549138d66 0x50431f8a71131f 0xdf41fc841f0d46 0x26f400989130d62)) (q (w 0x244c358837d07f2 0x244c3588a890d52 0x19843d486a90d66 0x244e144852e8f53) (w 0x1ff42078a011205 0x296c359490387f2 0x117455349bd894e 0x1ea44de86ae9493))))))) (q (q (q (q (q (q (w 0x13ec13d852a8f53 0x25661a08958937b 0x13ec52ac2cb0aa9 0x1adc34e801314b7) (w 0x240c35985330a76 0x1abc33086a90d46 0x1ea429986b70a72 0x242a3d4c0130d66)) (q (w 0x9ec2964335866a 0xaaa544c4fd1207 0x2ab61648aa58436 0x20ee25584a11075) (w 0x2abe293844704bd 0x1ab2558c02f1249 0xd04353851114fa 0x1e341d683ab0626))) (q (q (w 0x2a9a559c6a30672 0x274c55ac6a30856 0x240a4e9c7a91566 0x16ec546490389e2) (w 0xe7427145bb88c2 0x1454481869a951b 0x4c4e98ab38d4e 0xeb44dd49d38f52)) (q (w 0x56c2754ab78d46 0x2aee15b89689573 0xa0434f89ab0c35 0x26724d5c52b04fe) (w 0x11744c2499d8666 0x20fe1e4883e930b 0x215434e82291185 0x56c4b482b1056e)))) (q (q (q (w 0xa0413f861b0d3e 0x215635b87a90026 0x215455ec4f10a55 0x1a6c3d4883f0d62) (w 0x144435689850a2a 0x4c35483c90d4e 0x21561e48984907f 0x1ab441f84ed1356)) (q (w 0x1a9c28a85110d36 0xf243d486a90026 0x25d406e83e0907f 0x434557866110ba) (w 0x108c236833d07ee 0x1aa427084dd0456 0x11b629183390d4e 0x25224bac0dd143d))) (q (q (w 0x19843cc869f059e 0xce423683ab07c2 0x145434d83c90a4e 0x18fc35385110d5a) (w 0x1ea441f83f90806 0x1abc354837d0026 0x266c34d446d93a6 0x4c3d486a70a2a)) (q (w 0x9fc26b861a930b 0x145434d83c90502 0x1aa41be80130d4e 0x14ac26a8aa689af) (w 0x1ab4351898509ae 0x4c3d486a70a22 0x13544ec446d88da 0x2a9c4ce89850756))))) (q (q (q (q (w 0x1ab423686b108ba 0x1a9c28a85110d36 0x4c3d486a30d6e 0x27ac210446d93a6) (w 0x1ac416a837d0c7e 0x135e1e4852708ba 0x144434d86ad137a 0x13b42aa86a70a2a)) (q (w 0x4c41f83f908da 0xaaa236c7a90d52 0x2acc3d4483f8452 0x2842236c46d0026) (w 0x26ae35789858a6a 0xe441a08a7d1489 0xeb63c683ad13a2 0x10b418c8a4709b9))) (q (q (w 0x283435749d38d5a 0x4c19c883b075a 0x1a9c3d483c908da 0x186c4e0866093b3) (w 0x291c1e4878d07ba 0x1ab418c83c908da 0x1ea400989d9156a 0x88c27049d98d4e)) (q (w 0x2a8c04e49eb89e2 0x1adc4ec89aa943f 0x8dc2aa49ab88da 0x1064522c3f913b3) (w 0x2adc19c8a010a56 0x4c27683c90d52 0x2782500c7a91356 0x10741be86b114ea)))) (q (q (q (w 0x1aa442a852b0832 0x1ea44d584ed0792 0x8dc29548558026 0xfe42aa84d713c3) (w 0x26ac27686a910aa 0x1a9c4e980130f52 0xf244d584ed1402 0x11b400987a90d46)) (q (w 0x2156236856689af 0x1abc21589031521 0x12ac253883b0d5a 0x1ea400988551077) (w 0x53403b485589ae 0x107c2c5801702ba 0x216c0b985d50886 0xdf44e283730082))) (q (q (w 0x294c2a640778632 0x14b420f84e50272 0x1dc243869f0512 0xf2c1e8861b0b86) (w 0x1ab418c8961079a 0x1aac258837d0b76 0x20ec35b84c90d42 0x1de35786a708a6)) (q (w 0x186c243c2870a59 0x1e342e683d109aa 0x1a9c23189d1075a 0xc641d48a1e875b) (w 0x16ec1be80770d5a 0x1aac35383ad0d62 0x20ec26486810d42 0x1de35b85350d5e)))))) (q (q (q (q (q (w 0x215403b84f10a51 0x1ea4354846d09ae 0x55c20f40778026 0x8dc2aa840f0c7e) (w 0xf4430d82890d3e 0x1aa41be86a70832 0x1ea426b84ed0a5a 0x154a1d4c01300ee)) (q (w 0x11b624683ad846e 0x1ff418984931241 0x10b426e854d8732 0x1ac422e846308da) (w 0x14b429486a30752 0x1ea426b807709da 0x13b42968a450026 0x4c3d484d700ee))) (q (q (w 0x5cc2dc85808027 0xea6247831280ef 0x64a216c4fd0a59 0xf44505419388ba) (w 0x14bc1408a9088db 0x1ff452e831289af 0x16ee29c8a028b17 0x170e09980fb1435)) (q (w 0x175611a823f0555 0x12342d0891f07bd 0x151629985448d03 0x201a355c4e70f69) (w 0x7ec2c346ad89ce 0xb1c15446af83f2 0x133e26782528f1b 0x24723d4c27f05dd)))) (q (q (q (w 0x13bc26e48078226 0x21561cc84dc9077 0x12342d0891f0625 0xc3418883de90b7) (w 0x26ae18a83c4923f 0x134a26bc45d09ad 0xce44f349c5841e 0x124c47249d18896)) (q (w 0x28063dd856693a7 0x1a92501c20f04b5 0x13ec29640138026 0x287e27d85549417) (w 0xd742a94a4585a2 0xce4291831305a2 0x14c2523c3b10d46 0x154a529c28509f6))) (q (q (w 0x2a8e1688a5d89f6 0x12ec557c28505d9 0x294e52982d11546 0x149c551c2d105d9) (w 0x13ec2954ab3897e 0x1e2c2944ab5850a 0x154a55fc551156f 0x84c12b4ac189ea)) (q (w 0x29ec20d85f49587 0x29d42bd869f0792 0x15cc35a83dd0c36 0x15dc358856d0d6e) (w 0x29141fc87fd148e 0x1ad42bd869f0d46 0x106e2b686b70ae6 0x124c2a885230981))))) (q (q (q (q (w 0x1adc5598ab48beb 0x106c34f86b50d62 0x15ec2b985770ada 0x106e00986a50d52) (w 0x4a30dc9b70025 0x1aa2351c6b71372 0x1a8c529869f0af6 0x4c20d861b0d62)) (q (w 0x106c4e586b48837 0xe2451740138026 0x186e0f482ec8837 0x14aa351c9e505e5) (w 0x108c22046b1847e 0xd561aa805e8d6b 0xbb24dbc389083d 0x10ac4f349b98416))) (q (q (w 0xb4056800e9397 0x1b2c25386c093cb 0x294e0d682ac948f 0x159a53ac19f03a9) (w 0x100c2754ab38f7e 0x2ad613886d089d7 0x3a562c1af055d 0xf642104ac780aa)) (q (w 0x2b2e21584809593 0x1082566c19f03c5 0x14d44524acf87a2 0x2b4629a86ca914b) (w 0x78a569c2030bed 0x1d40994ad59166 0x2b660fa82e095af 0x2b6e08081030b09)))) (q (q (q (w 0x2b760f581f10b01 0x2b7e0f581f102ed 0x1b02570c50b149d 0xdfc2fb4ae392fe) (w 0xf2443c82030832 0x1b14257869b0abe 0xab2572c4a10d9a 0x56c4bf4ae7821e)) (q (w 0x80410186bb0bee 0x2aa430e86c510f2 0xc342af83c90d7e 0x12bc34d84a10d9a) (w 0xffc1fd845895d3 0x128425585650abe 0xf2436386bd0d8a 0x1b442738ae50646))) (q (q (w 0x1b343e886d315d2 0x1e5c36783330942 0x12ac36484a70d96 0xc8e3608339065a) (w 0xfda22cc14b0851 0xc4c07b83b10756 0x17dc247847311d2 0x117410184c10896)) (q (w 0x291c19186bf128e 0x12ac36486630d8a 0x2b9636084af0d36 0x17dc1fb80f711d1) (w 0x1304225820308e6 0x1b2433186c5098e 0x1b04257869b0956 0x139c1d883ab0f6a))))))))) (q (q (q (q (q (q (q (q (w 0xf2457286d107be 0x291c19185650abe 0x2b9434047b58d9e 0x1ed63da86d3148e) (w 0x1372572c4ab0d81 0xc4c574c3b30756 0x1b22575c42b0b9a 0xc8c35f8aeb15ca)) (q (w 0x1b023dac7b5148e 0x1ed63da86cd0942 0x162572c07d03c9 0x76c2614aeb8362) (w 0x11741ef4aed889e 0xd641a8847f15da 0x1b243da83230622 0x1a6c25086cd0956))) (q (q (w 0x1aac3674aed895e 0x15942af8a7d0986 0x1a6c10184ab0d92 0x1aae25086cd095e) (w 0x1b2435584b9151d 0x1aae25086cd0956 0x100c320810907ed 0x1f43fa8419151f)) (q (w 0x157c35581e300f6 0x12bc34d820306ee 0x2aea20cc4a10d9a 0x198c0a686b9151e) (w 0x1ec35d82a90fea 0x78c1428237045e 0x113c261818b08ea 0x1b4422e852b0896)))) (q (q (q (w 0xe3c36982030832 0x157c1e488d90d8a 0x12ac36487b50f16 0x12bc34d84a10d9a) (w 0x2bb418983ab0766 0x108220cc6bf0646 0x1ed41bb86c50abe 0xb3c09346ab8792)) (q (w 0x5040a686410d76 0xfcc33186ab0272 0xc4c20c83b50d8a 0x1ed43c5832315da) (w 0x80c0f144198d7e 0x1ed60d782ac8d57 0x281a547c79f0d75 0x10ac5744aed83e6))) (q (q (w 0x291c20c86c095df 0x2bc611885548833 0x17da579c1bb03cd 0xddc1c58201151e) (w 0xf2424789f30986 0x1b14257869b0abe 0x1b3425586c908ba 0x1b0425386cb0942)) (q (w 0x2bd610181e4951f 0x11d40f34af7871e 0xac0188af713e6 0x1174547832113c6) (w 0x1b2c20c83230d7e 0x1b3425586c9094e 0x1b04257869b0942 0x17dc1bf879e8063))))) (q (q (q (q (w 0x1e7e10082030d76 0x1b342af83c9098e 0x1b04257869b0942 0x2a7e1bb8a9e951f) (w 0x157c28f82630d45 0x139c54f86bb0aca 0x1b241e48aef0d9e 0x1b4c01886d10956)) (q (w 0xc4c1d883b311b2 0xddc25386cb0d7e 0xc8c547838f0406 0x128436684af0d36) (w 0x2492191c6630d82 0x1e7c22481e50056 0x10642af83c90646 0x128436684ab0d92))) (q (q (w 0x247c36084af0d36 0xaa2018c6c50062 0xa0c17743238446 0xaaa224c2cf0833) (w 0xb3c17746a3845a 0x247e20186408f3f 0xc4a547c49b14f9 0x2bbc5538a9f8672)) (q (w 0x1f245464af78856 0x137a57cc6bf0fea 0x2bf61118afb89e2 0x2bfe15680af0551) (w 0x1d52580c56d0839 0x14dc29986df0452 0x5560aa863a9607 0x75a582c1a508dd)))) (q (q (q (w 0xac42a94b0782f2 0x114c2204b0985c2 0x2c3645c84509617 0x226a587c0ab001d) (w 0x62412f41c18382 0xac415b88929623 0x2c4e0c784509127 0x2c5636f81a50ea1)) (q (w 0x192a58bc1b50901 0x1fdc1714b19881e 0x2c760fb85f89637 0x110a58fc2350aa5) (w 0x10942204b2182fe 0x2c9603581d69647 0x1142593c1a50535 0x762594c0290056))) (q (q (w 0x7d40ea4b2b82f2 0x2cbe2918550965b 0x942598c8790625 0x5e45014b3384da) (w 0x2cd60e9829b1407 0x22aa59bc2bf1285 0x21e41d448ab819a 0x241e0bc89068753)) (q (w 0x130259cc4ed12b5 0x2a7c2954b3b88c6 0x8c42a94b3d845e 0xf8c2aa4b3f8922) (w 0x2d0e117852a9683 0x137459f83011679 0x25ac57484ed09be 0x120259fc4ed09be)))))) (q (q (q (q (q (w 0x265a1a9c47d06a6 0x1d42f84b458ad6 0x19c3004b4780d6 0x11925a3cb470cda) (w 0x15dc1f44b498672 0x2d3603a81349697 0x2d3e06b85150785 0x17ea5a8c2bf0c9d)) (q (w 0x2d4e37b86670296 0x2d0a236c51508d9 0x2c4a5aac4df1692 0x24960da8003124a) (w 0x1b6c33680fd0c95 0x19e407e865696af 0x3f43274b598dce 0x2d2c36f867116b7))) (q (q (w 0x19c25aecb5716b2 0x192a5afc73d1102 0x2d2c2bb873b1316 0x20bc5a7867896c3) (w 0x1b125afcb5f16c2 0x2d8e3668b619696 0x4e45af8b658d82 0xc54017802501da)) (q (w 0x6c4007818b08a2 0x88c119812b124a 0xc3429383e10462 0x2a3c2408aa706c2) (w 0xfbc1f883e314fa 0xe441808b3f0876 0xf2426f84dd0166 0x2cf2012cb5515d2)))) (q (q (q (w 0xc0457480250b9a 0x137c4b584df09ba 0x149e43f863a804b 0x11f2492c1570c75) (w 0x271a4b5c3530936 0x1d433349c78a6e 0x160c2d44ae98de6 0x183c0ff8700967b)) (q (w 0x7840278a4296ab 0xab457f8a4383c6 0x61c06e826096bf 0x2da611d84de96cf) (w 0x12625b5c1111485 0x130c2638b6d86b2 0x2dc61bf841e96df 0x11425b9c32f0641))) (q (q (w 0xc6437a4b758856 0x10ac2264b778df6 0x2dee11b82a896f3 0x2dea5bec37f0f8d) (w 0xe2439a4b7b845e 0xdfc5174b7f86fe 0x2e0e24684c29703 0x154a477c8ef0e6d)) (q (w 0xb0c1774b8589da 0x2e261ae8496970f 0x2e2e2aa8553035e 0xaa25c6c23b16f6) (w 0x6bc2404b8f8596 0x2e4e1ce84e09723 0x2c635180b109c1 0x2e562a98b890aa9))))) (q (q (q (q (w 0x2e361618b8d05dd 0x2ca6594818b03c9 0x2e5e013802d03c9 0x2e6612f825b161e) (w 0x155a5cdc57b0ce1 0x2d242964b9d8ffa 0xe3a5cfc52b1693 0x1541554ba18622)) (q (w 0x2e8e11a823f1296 0x203428a82810cc5 0x1440dd4ba58cde 0xb345734ba783ca) (w 0x2ea616382ec95cf 0x1f1a5d5c55b0841 0x15ec1714bad8ae6 0x2ec622e84c2975f))) (q (q (w 0x154a5d9c40f02cd 0x159a5dac4fb0596 0x118c3fe4bb78af6 0x296c33584c71773) (w 0x19ac25c8ab69777 0x185c55c86668973 0x14ac1e48aa9050a 0xfe427d866b0a52)) (q (w 0x12e45dd84bb0ce2 0x13ec52d8bb506ba 0x2ade27d85288973 0x155420888d30c75) (w 0x185c338857b02b6 0x8dc14282870cce 0x118c27d866b04c6 0x2ef624685529777)))) (q (q (q (w 0x13ec55b8bbb0a59 0x199a5ddc4b90cca 0x14442aa82d1176e 0x129429e86710cde) (w 0x19d429188d90cee 0x19ac23187fd08ba 0x12e65dd84b90cca 0xfe41e48ab90ce1)) (q (w 0xa1c30b82850cce 0x12e45dd84fb0a56 0x27ee2bd89fa9573 0x2ae427d89e10aa9) (w 0xe3418944b98972 0x2ae616a855493c3 0x1e5a5ddc33908d1 0x257a5dfc339065a))) (q (q (w 0x2f06189895f8732 0x8942e9831d0682 0x2f0e02b842b0cd6 0x27bc18e839d0ba5) (w 0x15c5e184e3075e 0x174a4f7c42b0cd6 0x268c5e1c39d068a 0xd4c5e0842b063a)) (q (w 0x27be215866b13de 0x257c18985cd08d1 0x2f06215866b13c6 0x74c5a381e9012d) (w 0x12c33084af03b2 0x67c33688cb0362 0xcc419589ef0902 0x10ac5e0832f02f2))))))) (q (q (q (q (q (q (w 0x174c1ce89a2812f 0x10ac5e0831d012e 0x9218ec4f1012f 0x10ac198c4df043e) (w 0x2cfa04bc097063a 0x117c189431d8856 0xc3454749ef891e 0x2a3e27a89ef08d2)) (q (w 0x87c26f83af09e2 0x15c0d88a7d1626 0x1e5c215866b0006 0x62c2e94bc1812e) (w 0x137426f81b50166 0x6d25e2c4f115fa 0x2cc11185d30316 0x2a3a059c4dd09be))) (q (q (w 0x11dc5e280b309ee 0x1e5c21584510cd6 0xaaa27bcbc1012e 0x13dc53e81b507ea) (w 0x2cc11a89a3047e 0x10ac04b84511782 0xfd60c58bc28167 0x10ac22889a30166)) (q (w 0x2ce27b8a7d012e 0xb40788b330c2d 0x11440bc81c51626 0xfd433044f78cc6) (w 0x8bc119880f09ee 0x137426f820f043e 0x11a44e8833b09ea 0x114418e848d0cfa)))) (q (q (q (w 0x11f424080970f2e 0x126a1fac42b0166 0x2cc23e83f506a6 0x257c4f743f58856) (w 0x25c3cb866b07ea 0x25e21580b308fa 0x2ce33285370cfd 0x1e021fac2c305a2)) (q (w 0x13de41887590ae6 0x1f8e49187e30ded 0x27ea418c27f04b5 0x21ec354492382b6) (w 0x1bac1e9861e90f7 0x1b441e9861c92bf 0xf3c1e9862a93a3 0x18dc1e8875693f7))) (q (q (w 0xf643144a8f93f6 0xc642214b338e7a 0x2a3c59987488887 0x189c1e8872a951f) (w 0x2f0e11a825a9783 0x2f1631a83d10ea9 0x1f2a5e3c05103c1 0x2f1c0f247cb8362)) (q (w 0x2f261b0805e978f 0x49c09685570092 0x2f3604b867a9797 0xecc1d44bcf8cea) (w 0xea62978b6f0a56 0xbb25e8c13b12dd 0x6b45874bd384ee 0xbba5eac2ab055a))))) (q (q (q (q (w 0x19c25ebc289058a 0x5763e285f102ba 0x19023e2c1af1295 0x3f40994bd981fa) (w 0xc4a5eec64117b7 0x3f42454bdf89fa 0x2f8607e829c8917 0x2ec07a4be38576)) (q (w 0x83c272824297cb 0x46c14e8549016e 0x1f0a05bc5370576 0x55c170411b8952) (w 0x2f925f3c2b50f87 0xf825f4caa9050e 0x10c25f5c30d0622 0xc044f244318606))) (q (q (w 0x136026835493cb 0x11221aac15d16a5 0x27ec599444982c2 0x2cce0b08bd693f7) (w 0x281a203c4f3080d 0x15a43564b538ade 0x22962b588a48d5b 0x2c125ebc5771459)) (q (w 0x15a443e4b058a7a 0x27061e889c090fb 0x13aa2a6c3010a99 0x14544d944eb82ae) (w 0x2fb62b4893a9367 0x15225f7c5771481 0x15ac5034bf18ade 0x28662b98a18940f)))) (q (q (q (w 0x10824f8c49d13e1 0x15d45104bf38ae6 0x2c362848b0c97eb 0x2c21cac50d0729) (w 0x12a458240b1845a 0x2bb62b78aec845b 0x28f2582c53317d9 0x15b45174a3d8a0e)) (q (w 0x28660ad8a1897db 0x16ea4f8c53513e1 0x15e43d645bb8a16 0x2aee2bd8aba97ef) (w 0x159a4b4c57b12d1 0x14345254bf98aee 0x42c4807897f7 0x1d640a0865c80f3))) (q (q (w 0x2ff60c38a928b13 0x45600180050229 0x21fa5ffc2bf17e1 0x264c1904c0184c6) (w 0xe3a4c9c7970856 0x7c0c04c0386b2 0x60613b8aa2803f 0x301639d837f0c25)) (q (w 0x301e2f7837f0c95 0x12625d3cba703c1 0xaec3564499861a 0x1840bc81e49813) (w 0x3036118825c9817 0x303e39d83190ed9 0x97a608c18910d5 0x12642334c13804e)))))) (q (q (q (q (q (w 0x12660c48b9e88cf 0x1545214c1584be 0x110e22a844280ab 0x305e226832f08d1) (w 0x19c260ccb4b0ce1 0x15c0da4c1b86fa 0x11f460fc47b183b 0x20a460e8a7c9843)) (q (w 0x307613b82ee94fb 0xe0630283810e59 0x1d2a5b9cb7308a1 0x1552611c74709ce) (w 0xb0c4124c25881e 0x30a61618bd2984f 0xfda615c7fd0aa9 0x21e41f04c2d8736))) (q (q (w 0x30c605482aa985f 0x30ce161898310e9 0x30d612d802d01bd 0x19c261bc22916d1) (w 0x76c1764c398806 0x21d616188751877 0x2d7a2cac5950b65 0x3e42c245b3835e)) (q (w 0x100c5eb4c3d81f6 0x31060638584987f 0xaba619c21b1865 0x1e9c2e94c438226) (w 0x86c1574c4590ee 0x31260d6810b188f 0xaa2625c07d03cd 0xb412e4c4d8452)))) (q (q (q (w 0x972627c22913d2 0x314e0168c518436 0x19c262aca8f0839 0x12ec2a94c578852) (w 0x316e5d6866e98b3 0x304a62ec481092d 0x86c12d4c138052 0x31864a5852a98bf)) (q (w 0x96a631c18703cd 0x18ea629c21b18a6 0x2a41574c659316 0x31a6113825d18cf) (w 0x17c2635c2270551 0x119c5b741f783ee 0x21f61e9887c88cf 0x19b2636c18904b5))) (q (q (w 0x31c63308c6f895e 0x272639c3190cd9 0xf3c20e409d8632 0x19ec04b867698eb) (w 0x134263bc5330a6a 0xa142954c798a66 0x31f611b825c98f7 0x130c2638493071d)) (q (w 0x1cc40bf86c098ff 0x1094289890c9903 0x12ec295490d8952 0x87412d4c838aa6) (w 0x14e420e8754990b 0x320c1764c878ab6 0x3226212822c9907 0x320a645c45d1521))))) (q (q (q (q (w 0x75a641c2d109f6 0x13b42954c8d80ce 0x221629d8884991f 0x154a648c38b0625) (w 0xa146414c93858e 0x14ec29c86e49907 0x325e2898768992b 0x326606b80c90c51)) (q (w 0x326e109850f04a5 0x17a64ec573083d 0x12609681270092 0xc01481bb03c5) (w 0x199406586dc993f 0x32c3614ca18c3e 0x181264ccc990c3a 0x159a651c143028e))) (q (q (w 0x5fc3b54ca58ae6 0x255434e4ca78da2 0x32a603a83748d3b 0x952655c4ad0632) (w 0x3f45e84cad81ae 0x32be107864897a3 0x1102658c22314fd 0x32d62eb8cb382e6)) (q (w 0xa6c14e80430351 0x32de1b0849a8353 0x32e63f184fb106d 0x14ec3ac84f50ea9) (w 0x30c40074cbb8a6e 0x974016823f1746 0x32f611a823b04b6 0x201428684f10ea9)))) (q (q (q (w 0x1d43964cbf8e7a 0x330e03a81d69983 0x13dc4cb4cc5895e 0x201425784f50eb2) (w 0x103c2048500998f 0x3f409c864f024e 0x1d409b813501ee 0x8fc663872d0ce2)) (q (w 0x8d412e80c30482 0x159a280c72d0476 0x4e41778cc79972 0x8ec11f8075026a) (w 0x14cc3388cbf095e 0x13ec27887590eaa 0x32f436f872d0a02 0x8d4388825d0186))) (q (q (w 0x1d5a280c6a90476 0x143c284875509e2 0x332606b873c997f 0x3243154ccb8262) (w 0x3f409a864f1292 0xaac39686df00ea 0x332c177813901ee 0x140436286a9046a)) (q (w 0x8fc11d82ef0272 0x35c5a64ccb8ce2 0x32fc65d8cc6999b 0x32ee66585010d8a) (w 0x193c03a813f0269 0x1aa408786710e5a 0x8fc1558ccb0dee 0x32ee65d86df046a)))))))) (q (q (q (q (q (q (q (w 0x1aa465fc4af0e59 0x33243384cbb9976 0x14043628cbb198f 0x1d2c612864c8a03) (w 0x143c28a87469977 0x23ec3c286fe9993 0x12bc25487328f0b 0x332e242822c91f7)) (q (w 0x268a667c1ff05e1 0x1382668c3030602 0x12ac1b94cd38452 0x32640984cd58632) (w 0x3366033866e99af 0x2b9a66dc87f0c99 0xacc03b4cdd835e 0x21bc42840778a76))) (q (q (w 0xfec2e04cdf8e8e 0xf5c4bd4ce187fe 0x338e0d081d292f7 0x159a672c49d0acd) (w 0x62460b4ce78952 0x75400b818499d3 0x8841554ceb83a6 0x6a40ba816c99db)) (q (w 0x238410988d50036 0x33be135858682eb 0x1f6a678c53519c9 0x16746754cf3820e) (w 0xdf43954ceb8b02 0x1d1c611888c99eb 0x204a67bc74b0a6e 0x10ac3a048138366)))) (q (q (q (w 0x33ee2898cc919f3 0x1eec281842b0e8d 0x3740774cfd8e92 0x268400f844099ff) (w 0x6a62d381a8803f 0x167400fc455003d 0x6c40f1459d8b02 0x7d40fc859c8b4f)) (q (w 0x164c0d441f983f6 0x1ec02d8aea8353 0x2d120fdc10d068a 0x1ec4344593893a) (w 0x21a6201864c8b3b 0x152228cc51905bd 0x134228cc5190ac2 0x21842b349a19846))) (q (q (w 0x137c67d842b15d7 0x1d0c361856f0a6e 0x40c2be4d018dea 0x34160f48b529a07) (w 0x1d1a683c45d0a55 0x1fdc4a14d099152 0x1bd40a682b70e92 0xadc2b782de9a17)) (q (w 0x15bc29b8aea9a1b 0x343e2788d0a95d7 0x14dc3618d091a02 0x1cf40cf86f5056e) (w 0x3f43264d018cde 0xeac14383e09a23 0x1d1468389d5133a 0x15046858593133b))))) (q (q (q (q (w 0x10cc337873d08d6 0x15944444d0b88d6 0x11ac0cf8541133a 0x108c2198d0b0f82) (w 0x11ac29b84df09c2 0x1cf2444c6dd1a02 0x222436e866f1a1e 0x14dc361819f1a12)) (q (w 0x222636e86f5056e 0x1fdc4cec3670e79 0x19bc37a82b70ade 0xadc2b7899c9a03) (w 0x11fa684c66f133b 0x2aa4685c48f0682 0x344e2b789969a1f 0x10ac24188a70049))) (q (q (w 0x14dc6808aeb1052 0x1d0c37a82b70ade 0x11f4272854695d7 0x2bac3e08cfb004a) (w 0xadc2b785370d86 0x175a2a3c7430dea 0x33dc00d818315b6 0x1c2c32488e1053a)) (q (w 0xadc29b85410d1a 0x1fdc3a382131992 0x2bae36186f50e92 0x160c2d185a902e9) (w 0xa7400d80cf0086 0x84c12888e10536 0xadc29b868d0e16 0x10ec664874702eb)))) (q (q (q (w 0x343c29745a990c2 0x1caa67bc70d08ba 0x33dc3a28d018942 0x16a413182670c52) (w 0x1bd4430843b15d6 0x337a2d4c6c30e86 0x2bae37a87410ade 0x332433781750de9)) (q (w 0x6a20bac6c30e8e 0x271c0a68b53037e 0x14dc346873f0e7a 0x10ec0ba8265056e) (w 0x19bc37a85a915d6 0x151c36187470426 0x129c3954175838a 0x1d042898d128353))) (q (q (w 0x151e0d486f50d86 0x341a2d4c0f707ed 0x2d2c3954aeb89e2 0x229c0a6852d0792) (w 0x1cf45758745090a 0x98c15b856f0a6e 0x1bd42a38d090fee 0x1bd22a3c1750cde)) (q (w 0x6a43618cc91a26 0x1b7444481750a8e 0x151e5c0864c82eb 0x2d4c0cf81e903c5) (w 0x9a46864889938e 0xa7c0308acc914f 0x1840f24acd8266 0x11243e7862899ef)))))) (q (q (q (q (q (w 0x1b0c0ff860300d2 0x34360b189189a13 0x1f3c687c0690c06 0x193468484490c52) (w 0x5d436e86c301fa 0x7fc4a686029a27 0x1cf43958d13159a 0x1b740ba866f0a6e)) (q (w 0x34246878132959b 0x5d439e872b1a26 0x2b3436e82bb0c9a 0x2f843264acd8cde) (w 0x343e54788c49a13 0x344e32684490c51 0x344a68ac141028e 0x7fc3018143027a))) (q (q (w 0x19bc68a873c9a27 0x1cf20bacacd02ea 0xa14296441b8836 0x2a3c28f4acd89e2) (w 0x106e2b5841a9a2f 0x192268cc14d0e79 0x34c2be4d1b82f2 0x1842c081350afb)) (q (w 0x66c0df81010206 0x271c1b3829d1112 0xadc2b7853716a6 0x2aa450e83128337) (w 0x6fe4a3838b071a 0x1a3439f870b0335 0x5d4337820f0d86 0x346439e86f50dba)))) (q (q (q (w 0x2f8a0cdc66f0dea 0x1a43e748898a6e 0x1f042b34a1d8e56 0x34360ff8d0c97c7) (w 0x1b0c6868a1d0c05 0x222432684490c52 0x66c36e8175041e 0x20920bac73d0cde)) (q (w 0x2e020cdc231045e 0x1cf439586030ada 0x34360d48742943b 0x29e42084d1d891a) (w 0x34862bd88ec9a3f 0x348e0ba82d50e95 0x22c2692c94d0e55 0x1552693c6f50af2))) (q (q (w 0x5d43a58d2989ea 0x5d43a58d23081e 0x34ae2bd82e09a47 0x1b7415a8d2d8e7a) (w 0x1bd4691864d03d2 0x10ac2238ba69a5f 0x323c296833908ca 0x1d2c6938827050e)) (q (w 0x1b7432682b502ea 0xd9a693c7450dea 0x5d43a584ed0fee 0x15e436e864d056a) (w 0x349e693873d0dea 0x652698c3e309c1 0xd5c2624d338052 0x10cc554848d11b2))))) (q (q (q (q (w 0x13b4413845d0a5a 0x1c3413187f7191e 0xad40ba874b05be 0x1cf42bd86dd0c9a) (w 0x349c3a243578dea 0x34bc3378d2306ae 0x1cf42bd88b686af 0x109c3a44d238dea)) (q (w 0x18a436184e509da 0x1d2c6918c250e7a 0x1bd4314826702ea 0xa4c2b344278d86) (w 0x109e1ab8426984b 0x18a42138bd10c99 0x19bc36186dd06ae 0x127c67c874286af))) (q (q (w 0x15ec5f34427893a 0x7a469686f497cf 0x10e61d3843899f3 0x1fda691c3c90851) (w 0x7a43a582e3143e 0x1bd439e857b0562 0x349e6648566943f 0x33e2697c7470a76)) (q (w 0x13ec65d4a1f943e 0x5e446a82d50fee 0x1d2c14d819f03c2 0x1d1c109853b1992) (w 0x1d0267cc1170d86 0x33e436e4d35894a 0x2ec1214cf982ea 0xb8c259851c9a6f)))) (q (q (q (w 0x157c37a87490fee 0x1d2c68e874509f6 0x13943618cc902ea 0x5d43a585550aae) (w 0x1cf2259ccf90562 0x1bd46978d1d8af6 0x14ba697c6dd0d86 0x12cc6974d399552)) (q (w 0x12ce1ab8175143e 0x19ba50fc53b0539 0x1d1c109853b17c2 0x34ee37a82b50d86) (w 0x19345f0c2b517c1 0x14ec33786f50966 0x1b0c1ab87470426 0x22cc37a44b38dba))) (q (q (w 0x22c437a4d3d8abe 0x2ae269fc55f1163 0x33e469f8d4189da 0x34f468481750e96) (w 0x83c33786dd0ac6 0x35044584cf98966 0x5d467c874b1a5e 0x22c42768af099f3)) (q (w 0x1d2c67c864d1a76 0x347436e81750966 0x8d42aa48b18dea 0x12cc45882b119f3) (w 0x1d1a259c1750e96 0x1b74107821306ae 0x107439e43578d86 0xfe4276852d0792))))))) (q (q (q (q (q (q (w 0x22c450f87469163 0x1bd416f82630fee 0x103c3268d1d01fa 0x1932458c66f0dea) (w 0x1bd445882b5081e 0x1d2c36e83570966 0x1bd43378d1902ea 0x12ce05c812686af)) (q (w 0x1552458c53d0e85 0x2a3c2144a1f89da 0x8043a28d098892 0x1cf468981ff0c06) (w 0x347611d85549a33 0xbb413188e31a2d 0x5d43a582d30892 0x1cf43a485730f82))) (q (q (w 0xa0c66b4d1786ae 0x193407e82d105da 0x1d2c39e8d151a2e 0x335e1ab86dd02ea) (w 0x315268bcd1d05d9 0x1cf42b98c5587f2 0x14ec3a34d2f8e92 0x193407e8d249a77)) (q (w 0x7fc301866f1a32 0x155411d82ef0272 0xb443a54d1985a2 0xd5c68c8cd69a7b) (w 0x19bc36e81750e96 0xfe4689841e99af 0x1cf41c487490ae2 0x7fc30182010e8a)))) (q (q (q (w 0x26dc30143898cde 0xb4414182ec9a27 0x335c1c48d151a5e 0x1cf40ba874b06ae) (w 0x5d469e43898cde 0x29141c44cd786ae 0x29161ab81750e96 0x15dc1fc81ff1a25)) (q (w 0x1cf468a8c830e8a 0x253c3264d138cde 0xbb41448c99081e 0x1cf468a8d1319ae) (w 0x19bc1ab83890dba 0x5d60ba874b148a 0x144c1abc4ad0acd 0x2916257872a8713))) (q (q (w 0x1d2a66bc24f0535 0x15bc5324d139a0a 0xea45d8456f856e 0x1d043868745105e) (w 0x11140d281729a2b 0x36400a801d03b2 0x84456e85b90b1a 0x5fc128825511aa)) (q (w 0x7652286a6802b 0x110422283270869 0x846241822c81b3 0x29f4193c4bb1521) (w 0x92c09a44358856 0x16360ba801c8497 0x1cf42b6853717c5 0x23562c686dd0e96))))) (q (q (q (q (w 0x1d2c2b689970db9 0x14dc66b81d89a33 0x1d43954cd78e96 0x5d43538cd71a5f) (w 0x335e3618d190dba 0xa84681c1011a05 0x5f4127817b0b02 0x1a3439f870b03b2)) (q (w 0xae436185370d4e 0x1a9c68c8cd71a5e 0x93e36e874b02ea 0x1d2c39e856d132d) (w 0x11845484cd78dba 0x9427783530626 0x335c2898cfb0e82 0x93c0cf81a50e86))) (q (q (w 0x1a9c36186dd0e1a 0x265a127c73d02ea 0x163446a824f1992 0x1d2c361873d0ada) (w 0xa7a127c66f0dba 0x33c2be48d58a6e 0x15f62118c78819f 0xd9a66bc28505dd)) (q (w 0x5416e4d198af6 0x12b4289857b1432 0x1cfc3a487f71a32 0x1b0c37a873d0d1a) (w 0x34f61078b26802b 0x2cfc4138d3f8e86 0x114c22084231a83 0x12b40bf84ed0a56)))) (q (q (q (w 0xe226a1c6c30a26 0x3516361873d0af6 0x12345c184631375 0x1c340f481f50e8a) (w 0x2aa424889ba9a8f 0x166c3148d4987ba 0x351c16e826304ce 0x14f429d87430e8e)) (q (w 0x1b7438680151a8a 0x93c0ba86a70d86 0x5639e86f50af6 0x1cf42bd83670cdd) (w 0x71e0e382dc9a8b 0x351216ec14d0cdd 0x21526a3c6f50fee 0x5e4197831309e6))) (q (q (w 0x7d45d8874490ab 0x11bc0e9848303d2 0x108c2158743034a 0x124c1894d419a82) (w 0x35066a087409a97 0x2aa43a184911051 0x166c3148b27033e 0x98c13382470536)) (q (w 0x3504361870d1a8a 0x1a9c12787410b1a 0x134a123c6dd02ea 0x17840c184d10872) (w 0x9942c085870b72 0x10e40e382508873 0x84c593829b0342 0x1cfc12387471992)))))) (q (q (q (q (q (w 0x1a9c36186dd0d1a 0x15ec127854102ea 0x1d1a0e3c5170e7a 0x14f429d8743063a) (w 0x543a08d47038e 0x5637a824f0dba 0x15ec0e3c58d0acd 0x91e39e86f50f82)) (q (w 0x192221cca450acd 0x346c197458d82fe 0xc4c2c687410856 0x15542ab84f30922) (w 0xa343a18747081e 0x1d24123853d0a76 0x5d435386c30e1a 0xad432682b1049e))) (q (q (w 0x91e37a86dd002a 0x2aa42c6c9230c51 0x19262078a1e8bc3 0x15ec3248cc90871) (w 0xad432682b10e7a 0x32ec27687468c93 0xad412386490a76 0x1b7437a80150562)) (q (w 0x15040ba86a70d86 0x4bc3374015849e 0x192649e88ea848f 0x1d242b987c1038d) (w 0x101c64841c78e7a 0x12342628a791977 0x7b43a286031a37 0x7b60f4870d03de)))) (q (q (q (w 0x2b020f7c06d0cdd 0x11543a282d1091a 0x16f42ef84e89a83 0x1474290817307aa) (w 0x1d242a085730882 0x1c4337444182fe 0x74c0f781ed1132 0x1a3439f870b03b2)) (q (w 0x11040bf874904d6 0x1d0c3a38d41052a 0x1f042b1853d0a76 0x1a9c127873d002a) (w 0x1b0c3a486dd02ea 0x5fc3e0825083df 0x7bc0ba86a70d86 0x33bc65a41ef838e))) (q (q (w 0x1cfc0e981ed04d7 0x5fc3a387430d1a 0x7b40d0826a83db 0x1cfc0bf8d4103de) (w 0x5d435386c30d1a 0x1f043a48015049e 0x1d1c29e87430ac6 0x68636e81c70a76)) (q (w 0x1caa0f6cd2f0d4d 0xcf43a281ef928a 0x7640cf8acb11a2 0x1d0c21585630e7a) (w 0x9ae29d87470a7a 0x19bc0f6824f0d4e 0x71c36e81a10e82 0x10ac4ac885502ea))))) (q (q (q (q (w 0x1d0c3a381a10e82 0x1c340e3853d0a76 0x350a0d0c24f0dba 0xcf40f74295850a) (w 0x91c3a1819f0902 0x2214593829b04ae 0xa543a3842f0426 0x1b0c21d851302fe)) (q (w 0x2e120f7cc830e8a 0x209c21182d10422 0xc7469f42478e86 0x5d435386dd049e) (w 0x7bc3a0831d048e 0x1a9c127873d002a 0x349c0d086dd02ea 0x5d435384a30d86))) (q (q (w 0x68464187450aee 0x7be39e8015049e 0x91e038806d0b05 0x5fc1428b0b191d) (w 0x2cfc18e84230e82 0x14f429d87430e8e 0x1d1425181ef0ac2 0x1b0c36e81a11906)) (q (w 0x5412781750d4e 0x70e0e18ce28343 0x13242358d411965 0xa56652874883df) (w 0xa546418bf90e89 0x1a9c3618513095a 0x5439e824f02ea 0xc4c2798554852b)))) (q (q (q (w 0x2e2450f44418ffa 0x684158831d170a 0x71c00a824f1906 0x2fe214ac2950e82) (w 0x1d140ba86a7148a 0x5412781c71906 0xa5466441c78e7a 0x7ba0e3c6c3038e)) (q (w 0x70c1288cef0bae 0x1b0c346873f02fe 0x11020e1c7470e86 0x7b41358179065e) (w 0x1d0421589590cde 0x5d4353870d0386 0x158c1588015049e 0x1d0c0d0828d0ac2))) (q (q (w 0x71c29d87470a7a 0xce43fe41758dba 0xa1450f859b191e 0x14ec3a381750e92) (w 0x540d082b1038e 0x5612786dd0e1a 0x19ba0bac48d0989 0x267436e41a19932)) (q (w 0x2edc39e41c38e96 0x7be29b8bb6838f 0x2dca135c1c30cdd 0x2c443a180dd0856) (w 0x1cac43084a70312 0x14642b3428d802a 0x15c0298846852b 0x2dcc08684db07ee)))))))))) (q (q (q (w 0x2c4463680dd161e 0x19340f787bb0312 0xa3414a83f90806 0xadc29b857b0e1a) (w 0x9c431482630dba 0x19bc0a680150e92 0x87c12e428d8e7a 0x1d409a80c3052b)) (q (w 0x53414686a70e56 0x98c3a5873d0cde 0x7ba146c01504d6 0x15f45b944418a06) (w 0x2c4463680dd041e 0x140c00a88610312 0x110400e87490e8e 0x1d1c3a486dd0e7a))) (w 0x9c4314828d1846 0x1d2c3a4826b04c6 0x3b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(9,1425454),(10,12483739734),(14,1135043458022162497),(15,48851583308845705665837686090501570600),(18,9187577560622870315190),(24,119309226336310),(36,66498447197151379519078544),(38,13624279181),(42,7158129430351393734795),(59,2494998854764282201223629224869922),(60,1582191371073917348503010435743750),(75,133606435250206),(78,160632220916942988455256372266252223660066),(88,1099011912359174291),(89,138550948356126),(91,3813548606111209387693410556813338),(103,117570471175457090184601610),(108,7301964598591474088643648282755110),(138,102265051635847),(141,481917598943272974),(148,102816351076506),(170,702614870398582801),(174,9664208929),(182,10847144907794660253702),(185,194621209395299),(186,1139543212648169648),(187,1819509227992186914),(192,139101174423728),(193,194620672491619),(194,10847144912192706764806),(201,9187564044322335940742),(204,495447091603677254),(205,132504104624303),(208,100065759379479),(211,264949393987743655112111964166),(212,7449960534),(213,10994736881380184383498),(223,616567590700032047328494035089),(224,2028404386888058061867123749240838),(225,9297996729963667456031),(227,549504033107918913),(246,95663283232783),(247,4612217503663067242555),(251,648580472037040158),(252,164716273994856706980209827997576545574946),(253,1058442130236776587),(264,1067411942136045615),(267,34458075451054093767082002),(268,1378164162030886930),(278,486447590205251631),(291,122406174417886809864421391),(293,2103176543825018740750),(295,138550948839510),(330,133603012305046),(366,53332085841953),(370,8523265060698026549423),(386,14794739153262386675778),(398,1139547611231772903),(399,15436677319),(400,13423403142),(401,133603280773290),(403,72846525428928117055299758),(404,8295777898883607280199393268129810),(407,127008761258150),(408,1121530463943221474),(410,136903694885065),(415,1486246156249423882),(419,128656552321162),(425,129207784546474),(426,12886081569),(427,576527830432407599),(435,4722803367771655045151),(448,79172421288017),(452,576527829425381423),(458,517961790601289747),(459,1522279351851835410),(463,133055135768722),(468,623997044324500793411344203952),(470,139104597409977),(471,133605831123122),(500,4722875442959758254112),(506,106115556663326),(514,307039356319737415769300418588),(515,139104530301141),(520,1139532215182966941),(522,12550750362),(524,106115489857689),(525,4612194972466428485649),(531,1094499511604994134),(532,508960090112655377),(534,136903694917816),(535,16242229475),(536,16242262243),(537,15705358563),(538,601711705544336743432958910638),(539,13429788193594314162220),(540,576527830432268335),(545,299617156988200271334299263014),(548,12953297049),(555,102158585702496302587871302),(556,508960090112647185),(557,74957828291419567651356696),(563,76171477306280015973630128),(566,436896998114123801),(579,136905573990553),(581,4612167936026263937053),(588,75264635363083714307678375),(601,66497856775238581778325651),(604,139104932995102),(615,35667628734704399327617046),(619,75264524642109967362801817),(620,76473524199153047258488986),(629,563003285641371677),(635,16913465473),(640,16443097184),(652,316950433453568352311151394848),(659,5755947136688687677470),(671,15053101678128404447290),(674,4722929499351238410332),(675,386275982495389228777662054417),(678,9335174031211086110920),(695,833234654902837280),(703,806209208176656406),(704,1747451633954258978),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226129039394),(708,1134992876326101023),(709,9335174027360312295618),(710,5608247094854921150512),(712,1769969632091111458),(713,563014832191529019),(714,1427696060410953762),(715,139101174431904),(716,14905527725538728034362),(717,1139547611231617208),(718,842269899086766219),(720,1139543212648243401),(722,3350823),(723,1058442681200525451),(724,120960373571611),(725,3186995),(726,11326598117525976858630),(729,8670843516337842946223),(730,124804368777350),(731,2028448957264014187361744988487686),(732,3187043),(733,70376462573671),(735,14942313105852063088706),(736,15052993570294320398402),(737,1012661248707141040763291541518),(739,19608425380136932850978873927885439042),(740,130307833028746),(742,132506923581645),(743,80273610948643),(744,130307833077937),(745,80273610948638),(746,16443203738),(750,1035908187906162790),(752,5050857318948690364545306223632432),(753,1089951383434608754),(754,1080944184179867760),(755,702641815480746012),(756,1116972981198831736),(757,1053922586415644778),(762,76473745654662473696542925),(781,106115490054193),(804,1085497268072161446),(832,1139547061341741273),(846,56221470655545737980010554),(849,1094478076094660755),(853,1085463728873414798),(854,563016481593065532),(855,15089945614032249954338),(856,136904768463032),(858,8375353294700285845542),(961,783705507583754289),(962,8855301942176215605295),(963,508960089509019718),(964,15435964527),(965,121510599205058),(966,1139516821147631786),(967,1085497266327126161),(968,4722659247634904252433),(969,35667370426252419142180911),(970,102816283074587),(971,1094503917638443206),(972,436897547735801887),(973,391845605254864921),(974,15839617219),(975,106115221422237),(976,1139516821147566234),(977,1058448728514674830),(978,4058747597217511890986),(979,828762948495417479),(980,1121502422705299616),(981,770176012641493030),(982,4722875425365424463904),(983,1058439924568932382),(984,139100771729562),(985,101167351095319),(986,1058449279075868826),(987,15436030071),(988,131956831281259),(989,16644882551),(990,1012658830855501810954313785350),(991,136351656632407),(992,16644489335),(993,4722803367771654979613),(994,134705946517679),(995,4722911471756710117408),(996,8965991420966902775942),(997,1062978716488294539),(998,247715573772001294),(999,436879402505281550),(1000,1139543212648366288),(1001,1044962122311065775),(1002,1139547611231568050),(1003,1139543212648317130),(1004,1121530463808848073),(1005,80273610948694),(1006,106663165255814),(1007,851266649558089786),(1008,105565599572026),(1009,16913006721),(1010,1134987379708313724),(1011,864771402066083904),(1012,80273610948704),(1013,837749804301860922),(1014,247613398103517356856353030178),(1015,138555109113975),(1016,105565331054656),(1017,12214788126),(1018,819735405792378934),(1019,1116998272918667321),(1020,1135007169977966679),(1021,1040432131183337622),(1022,139103053611202),(1023,136351656386614),(1024,1116998272918749241),(1025,1409681661901471778),(1026,16643973216),(1027,1094503914618151051),(1028,14315123807345938333762),(1029,136351925067834),(1030,16643973150),(1031,136351656632350),(1032,16107036702),(1033,129205234262155),(1034,136905506881720),(1035,103366643826827),(1036,6899852479376994861102),(1037,1062978718233223343),(1038,1117025761380720704),(1039,1116998272918937664),(1040,136351656632416),(1041,133053792837696),(1042,1085473625686343855),(1043,1139547611231699122),(1044,1094504467595583658),(1045,9298280537558256320614),(1046,1139547611231748312),(1047,1121524407836917846),(1048,1121502422369714342),(1049,16644055070),(1050,16644055153),(1051,16644571265),(1052,136351656714294),(1053,1121529913046376658),(1054,1080925485367738382),(1055,1094478076094898330),(1056,4058644022671345631246),(1057,131957099716638),(1058,1044962120432017583),(1059,1040432130981970062),(1060,15435948062),(1061,15704383518),(1062,1135007723424800798),(1063,1134992872366907451),(1064,576529479699947630),(1065,8929061886975671803965),(1067,105564794118208),(1068,15503745190),(1069,9335137998014409965762),(1070,783706608773414958),(1071,7084081197443707306006),(1072,15435948118),(1073,80273610948686),(1074,7563885732483294199948),(1075,136354877939814),(1076,702630267856855126),(1077,1117025214578606256),(1078,131957099716711),(1079,16241320039),(1080,1035930179346415643),(1081,16644964481),(1082,7121285486749557317799),(1083,842274297670213779),(1084,132505715417264),(1085,136351119515694),(1086,4612231017210057261081),(1087,562985691307573277),(1088,396364600662482975),(1089,38690090871222504845148185),(1091,6494024117452704669832),(1092,562982392370028573),(1093,563014832325771329),(1094,36876591452328370553446455),(1095,797197610338566158),(1096,12550873242),(1097,6567734513308464062525),(1098,4058765613814977445902),(1099,8633918497494601515146),(1100,16616688732438838669006218255830958086),(1101,247607956756593337525648572422),(1102,8596759265629327753272),(1103,1135043453391888414),(1104,6161744005855072501830),(1105,4722929468560415916061),(1106,563012083009683516),(1107,4612230989720387510304),(1108,4501523500931586908202),(1109,4464643538426188316697),(1110,770182610516664346),(1111,53199193063047703353057306),(1112,128651115544635),(1113,797207507151323168),(1114,806209208243904534),(1115,851250702679736352),(1116,752166012715458582),(1117,797207507151290400),(1118,1116976274834137143),(1119,36876480744837932821069866),(1120,9150422825756194070571),(1121,103366643826845),(1122,38690090871222504912248857),(1123,4058747597217444741134),(1124,1085497266260017296),(1125,129207784038539),(1126,4058747597217511890958),(1127,4722911454162376327200),(1128,1139543212648317098),(1129,4722659249284775673885),(1130,562982942729912346),(1131,139104597278781),(1132,1139544862318485724),(1133,864757652734271518),(1134,1116999922856960055),(1135,4353683833214512390169),(1136,4353949547791953354774),(1137,139102986403957),(1138,16980476124),(1139,134706416476306),(1140,436892596644823057),(1141,1085497268072218825),(1142,851250702679670816),(1143,1135040155125456974),(1144,56523849801498870239658016),(1145,1139544860908855483),(1146,1139547609688088764),(1147,1080959577744744497),(1148,38690090871215907775381529),(1149,15704383535),(1150,4058765613815044628518),(1151,9150449786876590481433),(1152,995414828352340162),(1153,136905506881719),(1154,977397681063780546),(1155,100615380688935),(1156,995411529817456834),(1157,16712007896),(1158,4243233079294842822703),(1159,70424282919606135317520431),(1160,8596714223584733085734),(1161,1121523865061171353),(1162,1058442130840731787),(1163,684627416971264024),(1164,12953452704),(1165,1094477526070509718),(1166,8966176068551893532811),(1167,6715317473098133643318),(1168,1139547611231781084),(1169,436884901674221593),(1170,702614872546091038),(1171,4464621029226963206169),(1172,4722659249284238802973),(1173,553978492321464352),(1174,4538335941879778246681),(1175,846779545692643467),(1176,6936818042703792300054),(1177,85214298890262),(1178,391830761847865369),(1179,1094498968359362743),(1180,101167351906451),(1181,576527830633832558),(1182,127007620407462),(1183,3209999198797743497241),(1184,1139547611298758872),(1185,544971293066723360),(1186,508960089509019662),(1187,1121528813870252208),(1188,869298094524833945),(1189,16443203754),(1190,355801964828901393),(1191,265729972281516054),(1192,436896997308817433),(1193,5756068777307792465944),(1194,576527830432210991),(1195,576527830633791591),(1196,139103993348301),(1197,1099011914909311159),(1198,129207784259723),(1199,9150422813659485626426),(1200,4722875442960026763343),(1201,78617229123606),(1202,4353827965996116664345),(1203,355801964828868625),(1204,616566985867583820107105140768),(1205,1135039063265132714),(1206,869297544769020057),(1207,247715573772009497),(1208,576527829895405623),(1209,436896994691334169),(1210,1040432681274515591),(1211,391843406298734618),(1212,61057026490673648194666635),(1213,4722911471756173189152),(1214,616567892008640794358029500486),(1215,4722803380417313636369),(1216,995365892903338016),(1217,8633923006042299809963),(1218,576529479699882063),(1219,4722803382616940863517),(1220,4353895520541424082966),(1221,4722929486155286315037),(1222,136905372664009),(1223,136904701575369),(1224,698105773145972761),(1225,1094503917638443208),(1226,1010189298781407367250928271426),(1227,576529479699906619),(1228,9298240006267967471818),(1229,136905506832567),(1231,1139516820946133145),(1232,5111766419975937212687770565918770),(1233,16309305554),(1234,106114684551321),(1235,725149915261141080),(1236,977351494393888800),(1237,896281202939060246),(1238,83015275634702),(1239,995365892903272480),(1240,544999334170386520),(1241,4722911482202070376473),(1242,133606435250386),(1243,4722875442960026304529),(1244,8855306453475109748880),(1245,9335174031210750476482),(1246,139104932921527),(1247,1035929081647349934),(1248,4353868498392762802201),(1249,4722803380417381015581),(1250,6604483882421463040082),(1251,562985691509047338),(1252,4353895520541424107599),(1253,74962367014719950362837190),(1254,436866208231538710),(1255,977345996164579398),(1256,9150404799260976144438),(1257,139104395952333),(1258,1121530463808970968),(1259,1121502421899804825),(1260,139104597278905),(1261,8523413676186859257991),(1262,134156727894199),(1263,136905506963639),(1264,8892285521561663324305),(1265,1044962122311205058),(1266,116009685147786),(1267,9150666051479267770566),(1268,1094477526137757862),(1269,136905506832571),(1270,869297544366366874),(1271,72846525446946367144100034),(1272,68727396507755),(1273,1121528814205984976),(1274,463919145969926223),(1275,102816283967515),(1276,544971293066526745),(1277,10201538649),(1278,101167352135815),(1279,1121530462130938039),(1280,1117019160016011374),(1281,101167351095335),(1282,128654538793115),(1283,4612194960923368488992),(1284,4353827965996921970719),(1285,139104932790456),(1286,576529479699906667),(1287,4353823445353052389407),(1288,576527830432440399),(1289,139104060244162),(1290,576527830633791575),(1291,9335137998015349522633),(1292,544988885588344857),(1293,1012661248707141040763291418634),(1294,648587071589711901),(1295,1139547611231649980),(1296,72846488431803294284185632),(1297,12507189738243388162054),(1298,576527830633791543),(1299,391848903789723673),(1300,8597223194669492920498),(1301,75264635322574957228515506),(1302,4722875442960026689568),(1303,4722929486154749444125),(1304,1139540462862344379),(1305,391843406298734606),(1306,3210089283434741751825),(1307,576525630872313915),(1308,851246854389039136),(1309,576527830231138359),(1310,544983389170819097),(1311,83015275634714),(1312,576527830432489551),(1313,7158129430352400441490),(1315,128655075172406),(1316,9187564043226314383554),(1317,576525631207882859),(1318,833236304170188832),(1319,576525631207882811),(1320,8855306451275415290000),(1321,846779546028163211),(1322,139104597278907),(1323,391830761847857166),(1324,576527830231138391),(1325,139104932823227),(1326,139104932954300),(1327,698105774689484831),(1328,9187564043226314244290),(1329,103366643630131),(1330,833236304170287136),(1331,436899747295928349),(1332,9335115460773275992221),(1333,1139516820409286813),(1334,1085494518957547718),(1335,134702792401050),(1336,121509458231453),(1337,1085473625686147217),(1338,770176012641493006),(1339,132506990485703),(1340,132506990485680),(1341,1085495067505336465),(1342,8966180598543021457582),(1343,139104530219186),(1344,139104396075228),(1345,995407130697097394),(1346,1085473625417711761),(1347,106115489833113),(1348,136903694917815),(1349,8744815161660094955674),(1350,133605830836371),(1351,16644243545),(1352,1044962122311057582),(1353,12282282134),(1354,977351494393790496),(1355,136905573728345),(1356,616567888761919251894818537504),(1357,616532829507322058027141922848),(1358,85214298890254),(1359,1049458024417689794),(1360,136905372786904),(1361,139101174431920),(1362,103366643867802),(1363,1044962122311344322),(1364,1121515617918664857),(1365,1121523862913605782),(1366,102816619405466),(1367,136902151209136),(1368,14564253847),(1369,9150404786069051392087),(1370,9150404751430072582169),(1371,139104932921560),(1372,139104597278877),(1373,5050916748228279694518374927654944),(1374,136905507012792),(1375,76473745668182069678317762),(1376,139104530301116),(1377,4353949547791886106646),(1378,1058448728716075162),(1379,873792346357121158),(1380,4722911471756239962137),(1381,1094503917571096746),(1382,136905506881729),(1383,4722803379867624931353),(1384,1053942376752439350),(1385,8892150395978708860944),(1386,52896777140706607834300448),(1387,355810211233259546),(1388,4722875425365692899360),(1389,123615100291544634567647238),(1390,14315123796898765725730),(1391,14905419607257471377442),(1392,576523981604839483),(1393,55010847595846043085045777),(1394,792729752825897095),(1395,139100771664029),(1396,105557411618831),(1397,1121529914053157048),(1398,4611978784841914384401),(1399,1094503917571219669),(1400,139104597278899),(1401,8633913992245169733770),(1402,1085463728604979342),(1403,8966176092743431454914),(1404,73450582312183234219262006),(1405,136905506963634),(1406,136905506963643),(1407,103366643761299),(1408,563003285909995552),(1409,824257146489102432),(1410,68727597850734),(1411,752161614132011022),(1412,76473561164653150727438368),(1413,8596714223584733315110),(1414,69823804902845401987997718),(1415,873796744135131270),(1416,1040432681274695830),(1417,8523413684433464967302),(1418,1053944573828915243),(1419,8670987639222433071242),(1420,139103052611612),(1421,614076294640081469416294187040),(1422,6862837375892594237487),(1423,139104060145843),(1424,35667370430758767548620847),(1425,35667554925223303713710118),(1426,4058639506978097119249),(1427,4501487472134567903279),(1428,1040455770549117063),(1429,752161614064861198),(1430,4169459592354651783182),(1431,9335174027362258616537),(1432,8892308041209067618480),(1433,1121502422637977753),(1434,3732416490002581859377729702846506),(1435,4612230989720185995293),(1436,9335174031210079281335),(1437,1121528814205796553),(1438,11031450212346624032774),(1439,1139547611231772898),(1440,139104597205180),(1441,136905574121651),(1442,563014832191553595),(1443,9664061455),(1444,9187577558973468688568),(1445,508960090113040416),(1446,355810211233259542),(1447,396364601467789343),(1448,702630267789516861),(1449,562985691509030944),(1450,8929021365024385925136),(1451,102265051004955),(1452,1080966175620202523),(1453,702614322387607579),(1454,8855274910679088496667),(1455,7158183480145401471146),(1456,6715123797971983319072),(1457,8855256858896579870752),(1458,1080963972033069088),(1459,824256600088977543),(1460,133605830893746),(1461,7158178970498392998043),(1462,138554371817681),(1463,1135039612953886896),(1464,4722803382616336891921),(1465,127008760971398),(1466,1094503917571063974),(1467,1035933472713662528),(1468,1094503917638443174),(1469,12550873258),(1470,38690090776630969214697489),(1471,131947905556497),(1472,38690238350579157690458129),(1473,1139543212648366256),(1474,1139547611231781052),(1475,106115422945440),(1477,76473561182700542774075563),(1478,9335133471323024908448),(1479,139100771729578),(1480,1058470170803527855),(1481,134156727500947),(1482,1139544862251368636),(1483,96768768532615),(1484,58639691477384140665700490),(1485,8657575966),(1486,1139540461520175292),(1487,1121530463741853880),(1488,117112015749264),(1489,16443203723),(1490,101715094200350),(1491,1053944579198673062),(1492,1139516821147680944),(1493,553996086386753568),(1494,544988887064903712),(1495,436884901741330464),(1496,1121528814205984944),(1497,1139532212565377168),(1498,139104932954299),(1499,549504033108009025),(1500,9335174030111037694146),(1501,136355549880537),(1502,1139544862318485692),(1503,1094503917571219657),(1504,83569393999950),(1505,134702523932838),(1506,1089954680358510679),(1507,96768768655499),(1508,130301792723082),(1509,76472675504782428916056208),(1510,129208119345182),(1511,129200267509790),(1512,265742616665235481),(1513,106115490046128),(1514,58639839069350577686372486),(1515,508960090381475872),(1516,6715317436811363737627),(1517,265729972281516046),(1518,55011880442358691805782030),(1519,1121531011081502914),(1520,4501298320399858393117),(1521,1116992771736944750),(1522,7969822190145430036616),(1523,436884901942657053),(1524,75263159416379038799962248),(1525,14564303000),(1526,563003285104230429),(1527,549504033309335631),(1528,4612235521359776063548),(1529,544988887132012576),(1530,72846488431799445993488416),(1531,508942495779250208),(1532,549504033309442145),(1533,576523981604872279),(1534,100617059221639),(1535,4612235521359776063517),(1536,833234654902616093),(1537,130306155282576),(1538,1134986279256858705),(1539,702640713217220636),(1540,4612231017210392829981),(1541,96768767614991),(1542,103916198355094),(1543,1135033558256771143),(1544,74962293209700666021634215),(1545,101167351849095),(1546,75264635363083714307678358),(1547,1117024664487215270),(1548,508955141706350622),(1549,62127843434526),(1550,106115490046112),(1551,8707921672960638042283),(1552,1062978719843827886),(1553,1135040155125456982),(1554,4722897968102908583963),(1555,1085473625619234991),(1556,106115422937264),(1557,1139544859566686396),(1558,990909029567119507),(1559,1085486821436424344),(1560,846779546229465235),(1561,1053948428227633326),(1562,6789226075723660451986),(1563,1094498966815842487),(1564,68725718106141),(1565,7121289990348647784615),(1566,123615100178952994481725446),(1567,4612194978516896579613),(1568,1012654900665982928595003260938),(1569,102816283967627),(1570,56524071293057988377526302),(1571,102816619511962),(1572,842273747377561739),(1573,788223404419457159),(1574,1094478076094898346),(1575,1094477526137757831),(1576,102816686727318),(1577,102816686727303),(1578,9150580439649060921376),(1579,508955138552217617),(1580,9335151512112900571313),(1581,544988886594748446),(1582,8855504632750777385130),(1583,102816686727334),(1584,1121523863114940586),(1585,824254950485901447),(1586,47152829894456693099855902),(1587,842270998262898835),(1588,842274297670353043),(1589,846779546565165203),(1590,1040432681274720431),(1591,7449468958),(1592,11677851678),(1593,56630687883294),(1594,4722911471757045719072),(1595,127001982623774),(1596,4612217506962810355762),(1597,136905574121665),(1598,103916131205270),(1599,9335137996364001443984),(1600,1035927975088218151),(1601,139104932995265),(1602,101167352037523),(1603,8928778133259636375584),(1604,4243237584543737667631),(1605,9187564043226314096814),(1606,4058499894839288782865),(1607,1139547611231748280),(1608,8892285521561394888849),(1609,1139544861982597307),(1610,128655343706227),(1611,1089997561647743031),(1612,100065758928919),(1613,517946396499173398),(1614,544988887400448032),(1615,8633913992795529732231),(1616,102264782405655),(1617,79167052046361),(1619,9150620988537844391975),(1620,4058639521273291857951),(1621,3800421135787424604191),(1622,4353823445353052291103),(1623,806210858115325990),(1624,139104530219195),(1627,138554573168781),(1628,16443244673),(1629,626471111014337615773772038289),(1630,134703195054263),(1631,7449870383),(1632,52779712503823),(1633,4058639506978097119263),(1634,355810761995763743),(1635,6442901527),(1636,16241319991),(1637,4612194984015730008111),(1638,3210089283435748392991),(1639,869298093920878737),(1640,1990851),(1641,1099011913835569335),(1642,463918595744325646),(1643,136902151209120),(1644,47282154250255),(1645,5755947148234163945504),(1646,1139539910891790493),(1647,8928800661154585960534),(1648,123315045737123898500644930),(1650,576527830432489579),(1651,576527830432440367),(1652,9150666051479267631279),(1653,18278953995426495849550566622847369250),(1654,103366643630227),(1656,576529479699931243),(1657,6899789433930282745942),(1658,62128917233745),(1659,96768768655375),(1660,139102986404019),(1661,1058470714988478519),(1662,1117021915438833750),(1663,65288783485255803557019783),(1664,7584211030),(1665,117570471193471488694116358),(1666,797205857883873312),(1667,1121530463808970936),(1668,74960521966446731132665873),(1669,132506923409578),(1670,15704383574),(1671,614064203389605455562132611097),(1672,702608824829468699),(1673,9297956197567021146144),(1674,76171513943029441339637846),(1675,1139531664957341872),(1676,436884902009831455),(1677,76473524293741833975365777),(1678,139102986404025),(1679,76473450484239844418912413),(1680,851233660249440288),(1681,977343248056188945),(1682,387327162220494865),(1684,139104530170044),(1685,436884902009765920),(1686,387345306108690464),(1687,47282154364943),(1688,134156727853234),(1689,126456052375695),(1690,126451287154774),(1691,9002857885867223261337),(1692,9187523495984113320089),(1693,133049162055739),(1694,6604483876370457780271),(1700,76473745663677919288377497),(1701,9335137999113586016450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c18983991335 0x1c3426284c7091e 0xa3654a890284d7 0x54135844186ee) (w 0x1d2c2bd8b5303d2 0x7436e873d029a 0x205429189dc84d7 0x10cc2208015098e)) (q (w 0x9ac2588d150876 0x1d2c2bd8b5303d2 0x5436e873d029a 0x70e00e81c304c6) (w 0x15ec00e828d0029 0x70c3a2837d029a 0x70e337872b0e7a 0x9ae2bd82b715b1))) (q (q (w 0x2782146c14d16a5 0x10cc4ef44418716 0x1cf42bd8a6489d3 0x15f636e874b056e) (w 0x2b822decd130db9 0x98c68a843b10c2 0x1cf42bd85bd05be 0x7436e874b056e)) (q (w 0x177e25881c30e8e 0x1b743a582b71a59 0x22165e38b9890ab 0x2b843a0899d8312) (w 0x5436e870d1a02 0x15ec2be885503d2 0x1a9c0e187470e7a 0x1bd22efc5df0e8a)))) (q (q (q (w 0x12b457045bd8b7a 0x15ec2de857d1a2a 0x1d1c00e86dd0e7a 0x2b6437a85df0386) (w 0x1d2c15b873d0af6 0x7637a85df0dba 0x720e1c235173d 0x7639e86f505ba)) (q (w 0x7a42ab8d1f0c99 0xb7c17182b1056a 0x15ec36e870d091a 0x15f668682630e7a) (w 0x16f624682b11581 0x177e60887cb1731 0x23422dec5bd05c1 0x31b412d842f03b6))) (q (q (w 0x34b41588553046a 0x12342ef81e90b7a 0x5439e857b0e1a 0x10c462c87d28b7b) (w 0x96c10f82350462 0x12943a08189133a 0x1c342be85bd0e86 0x8ec1d6457d802a)) (q (w 0x13822dec48d075b 0x8ec11782371682 0x1f2e49d87468bbf 0x16f43a1853d0bbe) (w 0x1d2439e857b0dba 0x13d469845bd8afa 0x140c52745df843e 0x2a042ef87d38e8e))))) (q (q (q (q (w 0x5439e857b0dba 0x31b421948558e92 0x71a49dc21f14fe 0x24ec4eec7470a06) (w 0x16f442a87430a7a 0x15f43a480150dba 0x29e45ce457d8e8a 0x742be86f48b7b)) (q (w 0x215613d80148afb 0x10441e48a670c99 0x2a04231852d07f2 0x5438689bd09f6) (w 0x29162e6858a93c3 0x27825a0ca3f04b9 0x21bc2b349e190aa 0x129421989df1713))) (q (q (w 0x15ec4de882f08ba 0x1d0c29e80150e8a 0x21e42a64b998dba 0x3046276859b09ba) (w 0x15f43a289e11731 0x15f600e86f50e7a 0x8dc13c8c550aa9 0x1cf42bd80150476)) (q (w 0x2e66281874693c3 0x280262ac0db0fb5 0x1b7429e8a018af6 0x278437a4c59893a) (w 0x167c00f49e1803a 0x9bc159859100ee 0x1cfc5db82e305c2 0x5412286dd0d1a)))) (q (q (q (w 0x175a00fc46b0af6 0x14ec0fc81730d5e 0x1d043dd801f1402 0x91436e868d0e7e) (w 0x7e2358749002a 0x33f43a3853b038d 0x340400f8ce90856 0x54353873d0dba)) (q (w 0x316439e401f8962 0x33a449d843080ef 0x1d0c03b80150962 0x7437a89e1003e) (w 0x104200fc6a70afa 0x166c6478a1f0672 0x12c427d8b9e80ef 0x1184615417390aa))) (q (q (w 0x26f427d8231038f 0x1c3442a817318da 0x2b843a34173802a 0x26f427d8b4883f3) (w 0x15f40b9801e8b3f 0x2c2200fc01d0d4e 0x23420b9c57b09ea 0x7a40b9842f183e)) (q (w 0x1bd40e2873d10d6 0x5ce00f801d091a 0x29fa2becd210e79 0x1abe21585d7843e) (w 0x29f242ac38d11d5 0x30c078493b891a 0x1cf42bd843893c3 0x24ec3a385030a76)))))) (q (q (q (q (q (w 0x1d240e286dd02e6 0x5ce37a801d003e 0x107c15883f90aa9 0x15ec27a8cf505c2) (w 0x7d42be443983ea 0x14ec21c87468afb 0x7c36e84a3176e 0x1eec37a873d003a)) (q (w 0x5221cc1730e8a 0x128c21c87d30d5e 0x15ec36e81730e8a 0x7c00e86f50e7a) (w 0x280439e41738e92 0x1d0c25486dd0a7a 0x348410885528873 0x1b7427a85d70846))) (q (q (w 0xd3421b4211802a 0x1cf23e9c22d08e2 0x1cf42bd87cb0422 0x1b74254853d0e92) (w 0xa7c07f82168423 0x1cfc16a864d0536 0x69429e8015048a 0x131a07fc4c90dba)) (q (w 0x242210bc45f071a 0x13842a985550926 0x1c3410f84f501fe 0xc4a07fc217002a) (w 0x155c2aa849309e6 0xac415a864d0822 0x85c36e80ff0e1a 0x7c40f5860313ba)))) (q (q (q (w 0x1d2410881e903e6 0x1b743a184a90a7a 0x12a467540ff8872 0x9bc1714211834a) (w 0x2b6415981f50422 0x1d243a2857b0876 0x1a3436e8015048a 0x1d0c21c80ff0e7e)) (q (w 0x7439e86f502e6 0x23b45c240ff803e 0x1b740fc848d0af6 0x162a0b9c7410af6) (w 0x5d453c86030716 0x12340b981e903e6 0x5ce3a084ad0e1a 0x846386827b00ed))) (q (q (w 0xac415a864d1712 0x14f4256801505c2 0x2994608429b8dba 0xd342ed84368873) (w 0x109411684710b0e 0x1a3439f84390e8e 0x14f425684b10a82 0x7c40f486dd034a)) (q (w 0x1f4a116c29b03d6 0x8442ed8747084a 0xac415a864d0b0e 0xa6c0f881eb045a) (w 0x1d0c219853d034a 0x1cfc3a084ad02e6 0x15ec00a86dd0d1a 0x26f20b9c4b10a82))))) (q (q (q (q (w 0x5439e817308ba 0x5cc2be874482e7 0x7400f86f501fe 0x193403b81f88423) (w 0x1c3413d8d2b056a 0x5439e857b0dba 0x1d140fa84a30e82 0xcb4227407782e6)) (q (w 0xc4c20888f483f3 0x297424889bd08c2 0x1c3417082b50c9a 0x1cf42bd80150dba) (w 0x1d140fa821100ee 0x1bd400e80ff02e6 0x7d46904077803e 0x8b627d8b948423))) (q (q (w 0x1cf40b987450422 0x1bd400f80ff00ee 0x2154534401d803a 0x11841ee852e803f) (w 0xb7400e40778502 0x96a00ec6f50e7a 0x235207fc231046e 0x8ac5464173856e)) (q (w 0xa6e1d484c28423 0x1e7c00a82770039 0x8044df434d803a 0x1ce21d4c27f08ba) (w 0x10de3b98781130a 0x10e63dc886d0ec9 0x1b4c238c26905bd 0x129c39b457d8e0a)))) (q (q (q (w 0x2dc439c458b8ee2 0x1df22edc41d079e 0x8623dcc5070a1a 0x32bc47845ad8b5a) (w 0x1f2e0f2817904d2 0x1f2c3e9c97f0de5 0x6bc3df843715c6 0x4e421bc10f03c6)) (q (w 0x24c40bc857e8f97 0x1ffc33e80d70592 0x4e40f287cb079e 0x1f2e0b487bf0fc6) (w 0xdfc3608a330cd9 0x215603087e30842 0x1b44436ca330cf9 0x24265e4812a91eb))) (q (q (w 0x21541e7886d0ffd 0x21b609c87cb00c2 0x199a4c2c1f3119d 0x2b8a4eec9851466) (w 0x26143334a018fc6 0x28044eec9dd00ce 0x19c47a4a018fc6 0x28ca500ca010cfa)) (q (w 0x1ffc33e8a6580ce 0x21b40098a01079e 0x233c3e9486d8272 0x1ce2534c1e915c6) (w 0x19f447a8a7d80d2 0x29f45194a6994d2 0x29a41e787ff0cfa 0x21b63f1813910da))))))) (q (q (q (q (q (q (w 0x29fe09a80c318a1 0x7460cf817903a1 0x3dc06182ad04be 0xb8409981350562) (w 0x19b2570c1f3151b 0x311253fca7f12fe 0x61c0d6886300d2 0x2d1c00981e503c6)) (q (w 0x29fe43b8a7f00c2 0x221600381871109 0x2b86009806715c1 0x24ba53fc7e314fd) (w 0x3124431492f835a 0x1e9c43b842106fe 0x2c26476892e95c7 0x7a45a4c0671519))) (q (q (w 0xdfc5f94b898026 0x2e2433e866d1793 0x1f4c3f18a7f15c6 0x31242f447d38fc6) (w 0xf3c33e8ae1110a 0x1e9c58485e894ff 0x4a570c1e910ee 0x29fc0f48ae11692)) (q (w 0x1f4c1e787030cfa 0x4e40b4886d10ee 0x302c65647d38fc6 0x28e4155486d9466) (w 0x25dc12980f7041e 0x17dc13485f101ae 0x29fe28385fb0272 0x2ab2570c2c90555)))) (q (q (q (w 0x29fc0b48ae3821e 0x1b3a3e9c7d30c22 0x215421b4b0992ee 0x29a45008013086f) (w 0x5e465648558fc6 0x22ea500c26303ca 0x280443d48bb84c6 0x28cc03088bb00ce)) (q (w 0x21541e787ff0cfa 0x1a7a42ac7bf0fc6 0xf3c4ee8a69086e 0x5a442a87030d76) (w 0x10de3e987e30272 0x10dc42aca7f0c21 0x21ee0878c46886f 0x10de3e98279086d))) (q (q (w 0x9a43e9c4eb0c81 0x2cdc32049dd879e 0x195467886569403 0x80c0bc84eb0f46) (w 0x28cc4368cad00c2 0x262c31d83cf1402 0xf3c3df87e313ba 0xaac158857c93bb)) (q (w 0x94c107813101ee 0x1b4c33f826901ae 0x15f63df87e313ba 0x107a4eec4eb0f01) (w 0x1ce40398c3d132a 0x1d843918a3312ee 0x1e0436884030d2e 0x19f44ee83cb079a))))) (q (q (q (q (w 0x10dc0af857d0cb6 0x262a4cac1390fc6 0x1c143818645079e 0x1f4e1e787d293bb) (w 0x6000858f0209 0x18f40be806d013e 0x94c09a81310c8e 0x9a406b898b195a)) (q (w 0x3194082c3cf0fa6 0x2d3439d458f879e 0x163c369867f01ae 0x1d439c47d38516) (w 0x1b4433e8a331403 0x265400987d314ff 0x1f8c09c87bf13ba 0x310a4cac43702be))) (q (q (w 0x179c59bc1ad0436 0x2d263d3887709d6 0xf3c5a48b370fc9 0x2b525a4c7a710ee) (w 0x17a415f81ad00f6 0x1e9c5a487810cb6 0x97256ac8770fc6 0x214432c4b49935a)) (q (w 0x1d42578b490452 0x18ec00987e30c96 0xf3c275850715aa 0x302e2548bfa9713) (w 0x1702608c7e30839 0x1d44bd8c1f8b86 0x30441fe84010e76 0xf3c56a80130fc6)))) (q (q (q (w 0x197434c87630e4e 0x2d225c4cb890cfe 0x4c500c2291402 0x1dcc254888a9823) (w 0xabc06e800f0366 0x86c392887704ba 0x2b540098c110efa 0x57c5c487810cfa)) (q (w 0x28043dc488b8272 0x19f456a80131116 0x222e09c815f1712 0x280607b82291681) (w 0x28fe33e8139147d 0x16ec3b94ad581ee 0x1dac21784811823 0x1df42f4818d07e6))) (q (q (w 0x97412f82a70226 0x19f44458a0115aa 0x57c3f181391712 0x2654445c9dd10ee) (w 0x10dc0af87e30272 0x18fc45d886c932b 0x141c145858f0c82 0x98c1e7898b0c76)) (q (w 0x1f8c4ee87e304f2 0x4c407b88908c7f 0x4ca45dc0d710db 0x1b4a500c58500de) (w 0x18fc33f88bb04f2 0x1e0443f865a8c7f 0x2654131863f0e06 0x10de09c843702be)))))) (q (q (q (q (q (w 0x19c406b88b511e1 0x1b144008a5f100a 0x18fe37b86710fc6 0x1d3c3d3818916e5) (w 0x1cb425784ab0026 0x18fa45dc4d10846 0x23c621b813915c6 0x5a24cac80110fd)) (q (w 0x265432748f191e2 0x2d224cac7590dee 0x97406e88191982 0x159a40cc877055e) (w 0x2c0c3aa84e71176 0x206445dc20f0452 0x193c60087590fc6 0x2d0256ac7590dee))) (q (q (w 0x22ee3ac88bb01ee 0x19c44ca8ad51802 0x1d64478815f0c9e 0x10dc40286f70eae) (w 0x152221bc7e30272 0xdfc36045499536 0xbe41e348f18bee 0x7940094a9b85ea)) (q (w 0x7a403081790396 0x5c404f85ac8397 0x95c0e582e082e3 0x7cc17045ad82e2) (w 0x30061cf83f69683 0x4ac296804d07b6 0x2ec11182350442 0x1a4399404d8592)))) (q (q (q (w 0x4c0d7860b188b 0x23c420f4c49968e 0x2b82632ca3318b3 0x13621b815f009a) (w 0x2b861e488f10841 0x2b8657082350a59 0x10dc143810f0099 0x32961df8134809b)) (q (w 0x1b040348caf8842 0x32ce28a85f711e2 0xb0265ac5150cc6 0x299400942c18b2a) (w 0x330651a873a8b2b 0x4c420180d70c81 0x1dda671c3c9083a 0x14343674ceb9696))) (q (q (w 0x14cc3b84cef8a2a 0xc643c94cf18a6a 0x4c412089e08f27 0x1fd401a8ce30a5a) (w 0x4e4089811112ee 0x5a407b84370fc6 0x6bc35b49e1809a 0x1ade25384af0eea)) (q (w 0x2784671c9770da5 0x19024f0c0f70272 0x338c07b897710fe 0x3dc09c89e104c6) (w 0x25c42449e1809a 0x14cc2a44ce39096 0x1f8c1f889eb0cf6 0x19fc31d82bf1872))))) (q (q (q (q (w 0x13421b813913c2 0x33d64d4852c93c3 0x8d467a4cfd89e2 0x34065a6801299eb) (w 0x344e03780730001 0xac468fc23f1531 0xaaa690ccf50556 0x105268fccf51a3e)) (q (w 0xf241e14d27835e 0x27ac2968d2d8722 0x34fe06b851509e2 0x108c0bc84510ca5) (w 0x134c12b83150632 0x344c0508215072a 0x34fc32c8131026a 0x191c06b85150516))) (q (q (w 0x312a1cac64b0c7a 0x20c1b14c4b835e 0x11942f3838b0066 0x3ac5548191063e) (w 0x11d40d980e707ba 0xc041f7842b035e 0xabc5c9852d0a56 0x88c27889eb15fa)) (q (w 0x14d429986550cb2 0x4e46908403072a 0x1340b489e10fc6 0x100c2a44033886e) (w 0x1b3a041c641057e 0x100c041853319fa 0x1f8c09c80330c82 0x283a019c04d086e)))) (q (q (q (w 0x64610780eb8a2a 0xce21b82870065 0x128c39889690e69 0x25a4424431f895a) (w 0x18ec15f85671022 0xe5609c87e30a2a 0x273a18fc4af063d 0x13c44f5852d0722)) (q (w 0x19ec33a866d0632 0x10dc1ca853318ee 0x152628a8033009a 0x4e42a482630a4d) (w 0x18ea293c033009a 0x149c33145498806 0xce02680330a92 0xac415686b70acd))) (q (q (w 0x4e468f85150e76 0xf3444045278fc6 0x1cc2c285c1062e 0x4c409a80fb01f2) (w 0x100433f873b01ae 0x1c9c09c852707fa 0xa1c32e86990ec6 0x6bc66680128a4f)) (q (w 0x14e43ba8cf5055e 0x1f8c39d8cfd0efe 0xc5c1e683c48bcf 0x4c56f82e0862f) (w 0x273e08c89768d6f 0xfdc17f83411551 0x14e41ed8775073e 0x8d4110877f0a5a)))))))) (q (q (q (q (q (q (q (w 0x4461e439f8446 0x2bf41ce85b50262 0x1dd429c877f13d6 0x1a6439381af035a) (w 0x273c1cf82af0d6e 0x1cec18b85bf0b82 0x1f8c2f383fd0802 0x197434c87630e4e)) (q (w 0x4e414380d70a2a 0x278401986d30a4e 0xcc33f8437009a 0x62435581c28067) (w 0x97407389028387 0x14b21cfc2810452 0xaac12e823f01ce 0x70c0f346b78502))) (q (q (w 0x7620e1c07b035a 0x1ada4e7c1790086 0x4c42e949e18436 0x86c12e80c301ba) (w 0x4e4689c0f70226 0xcc4f0828110ee 0x19c09a4033886e 0x35c4b386f280cf)) (q (w 0x57c33385fb0d76 0x2ba409a49e18272 0x16da68fc6670026 0x3e403983790796) (w 0x4d420f841d01f6 0x4e437983170262 0x100c37786870df2 0x199c06b87050c8a)))) (q (q (q (w 0x1aec3f889e101f3 0x1f9a4f0c0330fc6 0x3742968d3f9746 0xa0443b825d01ce) (w 0xcc4f084370436 0x1adc06189328067 0x299435449e184ba 0x350651a872c8d53)) (q (w 0x1b1433886050272 0x2d343964d438066 0x1aaa6a3c0d71a8b 0x80c0d784c70112) (w 0x1d3c3a9875108ba 0x159c25584a1094e 0x351c00985150e5a 0x88c3aa40898272))) (q (q (w 0x27aa6a3c7590a66 0x351c1578d4d87e2 0x1cb46668013035e 0x14d429987510eaa) (w 0x1b146a186710112 0x1d6421b87e30272 0x1340b44d438066 0x25564aa872c809b)) (q (w 0x353e11487550a1a 0x4c3d381c30fd1 0x70e14088771a9e 0xa043f1813913c2) (w 0x313c3f449e18ce2 0x2c0c40c87550226 0x13433889e10a66 0x21dc01987590272))))) (q (q (q (q (w 0xce6a184370502 0x12bc026ca330d81 0x4c6598b470ace 0x27860308a32886f) (w 0x14b422883c91355 0x10e411182350862 0xab441281db035e 0x27840f149ab85da)) (q (w 0x297c4d582e90546 0x4e457080d70272 0x32cc2b3828902ca 0x10de0b28139086e) (w 0x26ae3698cc10c25 0x59409c84370ada 0x27865b8866c886f 0x19fc2a485f10ada))) (q (q (w 0x58409c843715c3 0x1ffc20e443782ca 0x10741e786109967 0x127439a45db8bb6) (w 0x301c3e34cc1894e 0x30143e34d438cb6 0x176c6a184030f02 0x5846a1c1390bb7)) (q (w 0x10de21b84f702ca 0x3dc6a7c2c30555 0x1b326a8c13912ee 0x31626a9c6c908ba) (w 0x31660b281391aa2 0x19042f78a350c95 0x354420189aa9aa3 0x5940b0813918b2)))) (q (q (q (w 0x29943094437886e 0x2994613801294cb 0x15b42bb86d30ef6 0xa240b28139086e) (w 0x299619d803a886f 0x2b824f0c9e10be1 0x5940b08139086e 0x10dc27b8d42886f)) (q (w 0x183221bc16502c2 0x2dfe5bf860106fa 0x1174398837f0c11 0x10741e4891316fe) (w 0x23c45174c59883e 0x28be5a38a330c82 0x354620f819b16fd 0x354420182230cb1))) (q (q (w 0x156c2998a2f0026 0x2d1c6324a2f9356 0x107c6138b7e98cb 0x31244fb4c278512) (w 0x4a4fbca3312ee 0x309e2ad8c65184e 0x14d420189f70c81 0x4e45178c271356)) (q (w 0x26ae21b816502c2 0x26ac33f854913c1 0x156c0b281610272 0x156c6a149ab886e) (w 0x5940b084371356 0x4d41de8372886f 0x21d400949ab8842 0x27fc5d18863169a)))))) (q (q (q (q (q (w 0x96c06180e701ba 0x21dc09c821b04ba 0x2786019843704fa 0x27de25784ad0e61) (w 0x2784517c4f70bb5 0xcc0b281610272 0xaa406e8ac693c3 0x19ac10d825d0556)) (q (w 0x9f443b89e10586 0x96a4f0c033086e 0x181243ac21b10ea 0x2b1e33886c51a82) (w 0x2bf2613c5350ea1 0x27845634c498856 0x319609c803302ca 0x3743f482c3102d))) (q (q (w 0x9f443b821b04ba 0xce01989e118ca 0x4e44f0c3f919e9 0x28ca632c0330fc6) (w 0xf3c39c4cf58396 0x2dc403087cb14d2 0x4e43f1803307f2 0x283c13488f48f97)) (q (w 0x16543df81390f96 0xfe409c8b710de6 0x4e465987e30066 0xcc10787e307f2) (w 0x9a4129459598ca 0x1b4c3c080d70f97 0x215247ac7bf0e0a 0x3e22cacc650b2a)))) (q (q (q (w 0x57c09c85151a42 0x3e404186ba81f3 0x4a207cc15f0272 0x14d41118771035e) (w 0x2d3439b41298a66 0x4a4009822310ab 0x4a606b853307ce 0x14cc09482230d9d)) (q (w 0x1f8c1fc813901f2 0x3e6019859507ce 0x1c1436985e70a4d 0xf9c1fc813901f2) (w 0x3e6019859502be 0x4a60d78a110ee5 0x15f439c8231055a 0x16540af89dd07ce))) (q (q (w 0xcc3f180f90f7e 0x2d3439c45278272 0x35c29380130b1e 0x16540af89dd0516) (w 0x83c07c88f50f7e 0x4a293c1390fc6 0x277414581050afa 0x1df2082c7bf0fc6)) (q (w 0x1b4429385330446 0x57c07c88f5020a 0x3e610781390b2a 0x19d4293c2351a0d) (w 0x1ebc33b8843094a 0x19ea2c7c28b18de 0x159c2cac5330446 0x48408e82ad0b1e))))) (q (q (q (q (w 0x145433f87e302d2 0x179e1e484ea8b1f 0x163c0af85950729 0x199c33f803307f2) (w 0x19f22c7c0f90cc6 0x4e407c858f18ea 0x3e63f1803307f2 0x163e090811d0555)) (q (w 0x1b3a2cac3f9134d 0x1652421c0830a66 0x8fc3f1852d0792 0xcc07c83e70556) (w 0x2d3409480128b2b 0x1ce43be80d70a66 0x1efc3f181050da2 0x15f43e98012820b))) (q (q (w 0x27743df81050f02 0x5a43f181390b2a 0xaac11f84e1055e 0x3e42c783e307ce) (w 0x227c5f841058066 0x199c3318533072a 0x1384082867b0cfe 0xf9c15582b1047e)) (q (w 0xfe407c858f07c6 0x14d436940f98066 0x4a61f38890820b 0x86c07cc03301f2) (w 0xf9c35b888a872b 0xe542c7812902d2 0x3e43f180330272 0x3e410d843681f3)))) (q (q (q (w 0x28bc11f852c872b 0xe5412e82ab01ce 0x59421b827d07ce 0xcc09c80f902c2) (w 0x1d4c293874e81f3 0x14d44b8849d094a 0x181435481af0ea2 0x4840af811d055a)) (q (w 0x19c43f187590272 0x222090c03301f2 0x19c43f181691a8e 0x2244090439581f2) (w 0x4860198395023a 0x3e4090821b0d89 0x3e409c863e8243 0x2652090c1210436))) (q (q (w 0x14cc40c86c50112 0xaac11f84e10eaa 0x4a40b483e307ce 0x4e43f181210b1e) (w 0xcc07c86710eb2 0x48610d8ac68113 0x1b121cac56b0ea5 0x149e03484379466)) (q (w 0x5941f381211a9d 0x4e401980f90112 0x145428886c88067 0x3e62578bb68113) (w 0xf82090c2671255 0x14ac1d8857d8672 0x2d2c366458f8a5a 0x12bc25187348b2b))))))) (q (q (q (q (q (q (w 0x22f455a861c8c7f 0x22f447f86208d53 0x326406686168d6f 0x7640f881848fa7) (w 0x1140218cab03aa 0x4cc2e080010b4a 0x10841fd83ff06f6 0x1d406a80d1083a)) (q (w 0x2d32000cb4d095e 0x61633f80458196 0x1012243c4fb090d 0x26042ab4405874a) (w 0xc4c24985568b4b 0x12b446644118822 0x222e13187909033 0x17c245eca750559))) (q (q (w 0x2a32466c67d130a 0x1dca445c1f31116 0x4d247ac779091a 0xb8a47fc8cf0396) (w 0x24ae1348cad19ea 0x26561658cbd0aa5 0x296a4d3c27904b9 0x2e0a4eec169081e)) (q (w 0x117424684c10126 0x23ec256863f0e62 0xac450f4093895e 0x2d2c38487fd05c2) (w 0x7d42cd83c907ba 0x29d6165822c94d3 0x2c4c2f185bb0bb9 0xbf4005800d0e32)))) (q (q (q (w 0x124c2438aa9000e 0xcc111843114ea 0x35c18c8840956b 0x179403a837d0bba) (w 0x343848b130fea 0xc0c00382fd0016 0x123424884871552 0x4c0498139156a)) (q (w 0x14e439b40938066 0x24c5da48418e66 0xaa2049c03313ba 0x2ad616589839306) (w 0xaac563c3e714b5 0x1cd466686cc9707 0x12345c182b115b2 0xcc0098139156a))) (q (q (w 0xf9c15540938126 0x24c5da4ab58aae 0x28cc35d40938066 0x4e40498b8395d2) (w 0x333436240938026 0x24c632c72d17e3 0x19e2049c0130272 0x10043f643e987d2)) (q (w 0x99415e83cd0796 0x1eb4170842117ae 0x12e433c81f506fa 0xaf633986690cbe) (w 0x19ce25c8ad90cf1 0xaf431d47ed8562 0x19c433386630cda 0x4e44ee815f0126))))) (q (q (q (q (w 0x1cd2049c0130066 0x12bc47d84a3091a 0x27765bf8420857b 0x26a2655cb7f083d) (w 0xddc0ba4cb387f2 0x121c1ee87fc99eb 0x15ec3788d2194b6 0x350e3888d209a83)) (q (w 0x24e01980931a82 0xb340878a6f0aa9 0x23fc12a4d41881e 0x1b04495873891ff) (w 0x1b32495c7bf0cda 0xdf45d54d4786fa 0x19e44bb86cc9aa3 0x2ace1e78ab31aa2))) (q (q (w 0x11c43668d510acd 0x3dc5594d558562 0x1eb450786789567 0x1d459647ad84d2) (w 0x83c3d686630d9a 0x355415682ab033e 0x1efc53f83cf1566 0x283e53f80128f5b)) (q (w 0x260c1e7898119f1 0xde41fe8c1e9303 0x1e62559c421083a 0x25ec5594b2d86ee) (w 0x1af4331864100ea 0xac423886c70d06 0x123450783cf1302 0x4c15e892b0f5a)))) (q (q (q (w 0xb2c2d247ad9a82 0x4e43d68a7f079e 0x2e0c33345a58026 0x169600981390b4a) (w 0x16943d6cc650ce1 0xcc09c8093106e 0x11dc2e440938026 0x239c1fb805780ae)) (q (w 0x43c2aa8a1f0aae 0x1696573840f059a 0x121a2e4c21b1305 0x2ace2488a0f9552) (w 0x1c040d985390df9 0x205c0898229055a 0x2a9443b8d129707 0x33e603a8b48983f))) (q (q (w 0x178c2ee85bb0bd5 0x1df4608876a9a27 0x35561e789889823 0x4e460fc2cb183d) (w 0x2d326abc0930066 0x1dba6accc510186 0x355a6adc7771496 0x29ba049c09304f2)) (q (w 0xac45a04a6f8592 0x1e4412581d69aaf 0x1e46257824b83e6 0x1cac361866f0c06) (w 0x1f8c04981390dea 0x1d1a6aec013168e 0x159c2788d5f8a66 0x14b45eb882f0a26)))))) (q (q (q (q (q (w 0x358620184af0a5e 0x1d2c6b083c91315 0x1cac361864d050e 0x57c39e8d618fc6) (w 0x4c04981391aba 0x180c5a387909abb 0x1bd439586c30cde 0x336a3c8c7e30272)) (q (w 0x336e37a874b0fee 0x336a6b1c26910fd 0x4e46ae879102be 0x5a23c8c0130126) (w 0x1bd26aec7911a82 0x1c346904d658af6 0x28b408c81329acf 0x28b60fa807505c2))) (q (q (w 0xf9c01e81b90559 0x8d41298555019e 0x16042468983041e 0x7ac0f481f10b7a) (w 0x1c2c516874505c6 0x1b0c386868d0e7e 0xff42e0403d8026 0x22dc01e40cf8802)) (q (w 0x1f043fb866f0c9a 0x20dc39e86f50e56 0x198c238867c807b 0x57c6b3803c945b) (w 0x24c09c87911aba 0x3576049872a8f23 0x1ac09c888b0cdd 0x1e4404986f50c06)))) (q (q (q (w 0x1cf26aecd5d0026 0x24c6ae8d659aca 0x34541cf8cde9abb 0xafc56c88a303d2) (w 0x1bd414081390e96 0x4c257815f0c9a 0x24c3958d651ace 0x97a1cfcd5d0f22)) (q (w 0x98c67c4b07960e 0x1ab43a3822910fe 0x1d243a582bf0806 0x98c5464cdf8026) (w 0x16fa546c07505c6 0x32741ea83d706f2 0x1cfc3858adf083a 0x4e454680130d1a))) (q (q (w 0x15521eac0130cde 0xfe4165870d197a 0x19343378cdf07aa 0x1cac3a48d5d02be) (w 0x1e4409c873d0dea 0x24e1cf88370126 0x269a1cfc19f1655 0x28cc35c43d58436)) (q (w 0x1e4625c867887af 0xafc4b444a38946 0x1bb432186e70dc6 0x2a365a38a3292d3) (w 0x2a342fb8aed0da5 0xf5e00e8b4707ae 0x198c33f8515132d 0x12bc4b84b2b98de))))) (q (q (q (q (w 0xf5c595866499bf 0x2cae00e81390fc6 0xaf43008d570aad 0xa440ea4d15895e) (w 0x355e47889aa8523 0x34545a38a8d0d82 0x2a343624d15881e 0x15ec21b4a8d9a2a)) (q (w 0x4e40b48b47151a 0x287a21bcb2b003a 0x159c29d867b0fda 0x5a4331840f0a2a) (w 0x10dc33281390946 0x24c009801d1656 0x1fb618c8b208947 0x4c21b8b9b0945))) (q (q (w 0x333433244378126 0xc7a251c6b90db6 0x12bc39d864b0806 0x2c864cb873a863f) (w 0x2c8466689970cfd 0x2cae427831f0a2a 0x2cac36985370105 0x253c3254b2b8946)) (q (w 0x345606b8b4d1737 0x19ca6aec1f50f21 0x3454339c63b056a 0x359603a8bda9a2b) (w 0x1b043318d698c82 0x4e459584a31a2a 0x4e43d6815f0026 0x331c4a747ad8026)))) (q (q (q (w 0x15ec36286710c9e 0x10dc0af87ad0fc2 0x10de049801d0272 0x4e41eb8a8d02d1) (w 0x23323d6c01d106e 0x4c3d686630272 0x1eb621b88370126 0x11c2466c1cd0265)) (q (w 0x19f43318665056a 0x2d3436d4d6b8c76 0x2d344954d6d81ae 0x1ae26b7c83701ae) (w 0x746b786c11ad2 0x1eb40af8d6b1ad3 0x4c09c8437106e 0x1ac51944378126))) (q (q (w 0x4e42fd86f30cce 0x10dc35d801d0026 0x3f44bb47ad8126 0x57c32286671ad7) (w 0x10dc35d86d50f5a 0x10de049801d0272 0x1eb609a80c3160d 0x2c1e29989030dd1)) (q (w 0x12bc00e81391355 0x17e436d806b06fe 0x24c33280930026 0x6ae59e81aa9adf) (w 0x12bc2b385e7160d 0xf2424345e78026 0x10741bd80ce960f 0x2c1c59ec5c30f32))))))))) (q (q (q (q (q (q (q (q (w 0x4e42f386ed1ae3 0x190c37086d70d0a 0x4c332807502be 0xafc56c89688bcf) (w 0x35c432186ed0806 0x1b6c03a85e70a22 0x35bc0af86430cca 0x4e434286d70dc2)) (q (w 0x10dc049801d0026 0x233646682e08bcf 0x117429780e71555 0x12bc256863f0e62) (w 0x30144d549698502 0x4e417082b70e76 0x300c5d84d6f968e 0x14443048077128e))) (q (q (w 0x23dc0f98613132e 0xb82601cd6f03d2 0x2aec3984d6f909e 0x192c39a84030a22) (w 0x1972590c73b1642 0x35ce09980fd132e 0x251a6bacb590265 0x4d443883bf165a)) (q (w 0x35cc2888d750266 0x7d4590807503d2 0x300c0af8b219ade 0x2cb600989690272) (w 0x2ae2601cb470f59 0x121c1ee8c7f0a46 0x103c60181e911ee 0x25a4140813902d2)))) (q (q (q (w 0x10dc2f38b2d0026 0x192a47bc093003a 0x1d43d64d6f9252 0x35be1408d6f1ae7) (w 0x166c24683dd1375 0x14ec29e87370e66 0x2d5c39a82b5053e 0x1d40e487090c96)) (q (w 0x2d5c0994d7783ea 0x5e444a86549af3 0x4cc12f817501fa 0x4d44d580c306ee) (w 0xa040098d791aea 0x35bc0f481f51aee 0x2cb447b815f1adf 0x74009813912d2))) (q (q (w 0x179c21b82810126 0x25a6691859a91ef 0x29664b48a590cf5 0x2cb609c8b530cfd) (w 0x2cb659681f30be1 0x19e42888abb0ce9 0x100c56c85370ace 0x57c427863b0cfe)) (q (w 0x213e6378139165a 0x4e42f88a590f21 0x23dc140884f18de 0x4c00e84370bce) (w 0x236433c47918126 0x19dc20784ed12d2 0x4e40b485f10cf6 0x296654a859a92d3))))) (q (q (q (q (w 0x1e4429d853d12d1 0x179c47b8281109e 0x24c009801d086e 0x1e440af86728f23) (w 0x4e42f388f7109e 0x179e049801d0026 0x57c339cbdb0c9d 0x213e0f986050f23)) (q (w 0x4e430281f30f59 0x1cb425780750f22 0x10dc14080130272 0x19c404985e70dbe) (w 0x98c3d645e78bce 0x17e41bf87988f23 0xf3c03a8b3c91ef 0x57c59e864292d3))) (q (q (w 0x1b6c1e7807511ee 0x1bac34286d70dc2 0x2a0247bc01d0272 0x1804576873b081e) (w 0x23ec47b813902d2 0x179c00984af0c7e 0xad44664b2d8126 0x2cb40af864b16ae)) (q (w 0x179c47b8139095e 0x26aa466c0930026 0x184439c89ab86fe 0x30966128132965b) (w 0x2d1c5968d238a0e 0x2b72596c13905c2 0x2d3406a81331a06 0x5d41bb8bf29aeb)))) (q (q (q (w 0x181c6ba86009aef 0x2cb40f985fd0be6 0x23dc00e8139168e 0x233404980130bce) (w 0x4cc14781d48c0f 0xad43258075165b 0x35f65a9873a9af7 0x4ca6bdcd7b05c1)) (q (w 0x1d46124d7f8526 0xad432d864b0a0e 0x1cdc68d8732984b 0x14dc29d853d0e76) (w 0x1c245ab8735053e 0x36060f480750392 0x35d26c1cbdb0cb5 0x2d5c32386510c7a))) (q (q (w 0x1cca323c13301fa 0x191a6c2c73502ea 0x35ec0fa8c251b02 0x23dc466860702be) (w 0x24c00e80130272 0xa442b346078bce 0x4e41708075095e 0x1b7c3968075109e)) (q (w 0x4c09c8607100a 0x17c2148c5e70126 0x19b409c867d16fa 0x24c00e85e70522) (w 0x57c494863a8c0f 0xa4433281390c0e 0xe3465d46078126 0x346c33b4647891a)))))) (q (q (q (q (q (w 0x159c29d853d0cf6 0x203433c81ef0cfe 0x7d40f985f10cd6 0x12bc332860703d2) (w 0x179c04980130cda 0xa4614886710522 0xb543f18cb90aa9 0x14ba2f3c7e3081e)) (q (w 0x96c4fe80e70326 0x193a0c9c28104ba 0x1f842ad85e717c2 0x1d4c0c9820f0126) (w 0xa4441b857b0af2 0xa442bd8671086e 0x4e44d585fa8523 0x35242cd44378dee))) (q (q (w 0x57c5ed86448bcf 0x215c57484370c0f 0x7400981390de6 0x199c04982910daa) (w 0x124c59744378522 0x121c1ee8aa918fe 0x2a0437e811b03d2 0x1b543788169081e)) (q (w 0x1bdc2bb86ff0fc6 0xa445748437106e 0x2ba430380930026 0x24c36a80130272) (w 0x24e14886670522 0x14ba0b4c14d0265 0x534519429188ba 0x92e12586c2886f)))) (q (q (q (w 0xab2303c14d1a55 0x30c07b825f073e 0x534026439f8266 0x2d1c300888b168e) (w 0x5342bd80130e56 0xc0c17e844a809b 0x222e537852c909f 0x2aa2466c2231305)) (q (w 0x49c091852d06be 0x2ec14382c914de 0x15ec0e682e286bf 0x15ec47f48f7829a) (w 0x43c1af48ff829a 0x1cea494c70906bf 0xc7e325831f057e 0x29be38489291a42))) (q (q (w 0x1ce413488f7086d 0x23de395814d14de 0x12ce20784b30b49 0x5342bd826319f9) (w 0x14cc39b82df0806 0x15ec39d82bf0ace 0x192c3608515029a 0x16943848d208b4b)) (q (w 0x1b0404988f71252 0x1cac49580130e56 0x4c22d2c14d0af6 0x42c67948f781a2) (w 0x24ae11980ec9253 0x218a537c0dd07a9 0x252597c1130222 0x26fc68380e90412))))) (q (q (q (q (w 0x12c028852d07aa 0x1c2410d8cbd055e 0x29bc43b8863165e 0x146049804d0b4a) (w 0x14439c8c1f1711 0x1342d2872b15c6 0x1362d28279029a 0x12bc03a8ccd1aad)) (q (w 0x1462bd814d0026 0x5342bd824b0c05 0x4c0288075095e 0x27840934051809a) (w 0x15ec16480bb0556 0x43c448810f029a 0x3a64d48be4812b 0xd41ef80e101dd))) (q (q (w 0xfe420480e90072 0x2ec15581270442 0x10da070c10f0592 0x15ec07040e980ea) (w 0x24c0288095029a 0x43c556810f1122 0x1d40a68a9c812b 0x826026801301c3)) (q (w 0x5342bd8ad10105 0x88c07488428497 0x1696155814d0af6 0x3b40d98035001d) (w 0x8f41578b930606 0x30c1188afd047e 0x92c29986cf026a 0x15ec2d280e90106)))) (q (q (q (w 0x1fd2041c075029a 0x348411080070016 0x92e15580e90da6 0xb2c0a68a330da5) (w 0x24c10480830496 0x254026801300ea 0x3582028c28700a2 0x4c0a680511ace)) (q (w 0x3a40094051812a 0x19043ff8b3c8107 0x20c36386830d7a 0x4c03a814d0af6) (w 0x20e0288095009a 0x144041803d19b5 0x24aa01ec095029a 0x3744fe825f0046))) (q (q (w 0x4c0a68d5880a3 0xf413c804d007a 0x1364bb86c0807b 0x20e3bd85370dcd) (w 0x2aa401c8bdf0a59 0x40444d409597d2 0x7ac0f8807100da 0x35c5a981350262)) (q (w 0x1a2c39786c10e76 0x53400986db0e0e 0x1552074c03d003a 0x13ec16a80950826) (w 0x14ec39b4209850e 0x1c241048a8c8497 0x15ec009809301d2 0x3a601e801d029a))))))) (q (q (q (q (q (q (w 0x104e28a8d47195d 0x2aa418984630a5d 0x4c07080e88b4b 0x1dec4cb86e681c3) (w 0x104e0a6857b0826 0x2c5c4d18b131a25 0xbf4005800d05fe 0x210e18180070602)) (q (w 0x25244dc0bb0249 0x104a495c89b00ba 0x103420485a517ae 0x12bc0a6892b07f2) (w 0xf5c070828700ea 0x210c009814d0126 0x15ec01e801d01d2 0x5342bd8a8c81c3))) (q (q (w 0x24c42180e10412 0xf400e857b0026 0x2f401d80f481c3 0xee55485a5061e) (w 0x169401d80bd19fd 0x131201dc2811552 0xa0404a40e9840e 0x4c5768600812b)) (q (w 0x3d639d86db029a 0x2f620480bd0249 0x3b2092c7090129 0x37401a83d78176) (w 0x226c086810910c6 0x3d4092840d00ba 0x384140803d0126 0x26fc12c80f281eb)))) (q (q (q (w 0x13e418980770676 0xa04554852f0a5a 0x2ec16a8bca824b 0x2ec16a81268677) (w 0x18fc54088fa8813 0x18040f98c028827 0x103c2098209029a 0x4c04980f50e12)) (q (w 0x1eb207ac0e10502 0xee0a6803b0f0a 0xddc2f281e9128d 0x32bc13586070bba) (w 0x1f944cb82b70a22 0x1c005800d0fd6 0x1d4257814d0af6 0x8c1eb426b8026))) (q (q (w 0xea011c0dd04be 0x9ac0098075095e 0x2ec093403b8502 0x3a43c286070562) (w 0x103444d836106b6 0x8c3ee80130076 0x226a01dc28104d6 0xec04a805d081a)) (q (w 0xa0413580230fba 0x103c104833a8047 0xbfc54e83f68077 0x8c207803b0602) (w 0x24c07080f500ea 0xf400e814d0026 0x15ec59580128047 0x132070c01d029a))))) (q (q (q (q (w 0x2f72026c14d16ae 0x13403a84a31a2a 0x5342bd801301c2 0x136011803d003a) (w 0x15ec36d831f1641 0x8d454c40e1829a 0x7a414d845d137e 0x100c56c86070dce)) (q (w 0x15ec3768643057e 0xa041358013029a 0x4c07084af1642 0x35e2070c14d0af6) (w 0x341a074c14d095e 0x12b431f873109f6 0x1d46b840f5895e 0x1b5c37086db0c86))) (q (q (w 0x4c0a6857b0d0a 0xa0407080f51ade 0x15ec0098023009a 0x8e01e801d029a) (w 0x1360a68d6d0d71 0x9a421b81cf1959 0x38625786c10e72 0x2d4c6be8ccd0da5)) (q (w 0x22644e340f5829a 0x1c1c345872f0e76 0x1c403a806d0392 0x53451981f103d6) (w 0x7bc369406d81ea 0x4c02680e100da 0x23fa036c7c1003a 0x5345a6873904d2)))) (q (q (q (w 0x1f045db40e181ae 0x1234476855681eb 0x14f46a886cb0d9a 0x1ffc0a6857b01ea) (w 0x1b3c68d86ca81eb 0x17dc5db853b0a7a 0x7a40fa81f30d9a 0x384360884301ea)) (q (w 0x4c026840f0826 0x1b43e0801d0af6 0x1360a680131ad2 0x90a036c8c10ee5) (w 0x35409a40e1843e 0x7340a68adf0b06 0x7340b481030202 0x2c642ab40f5851a))) (q (q (w 0x3a20b4c2b1056a 0x7a40e685bd05aa 0x1cec15e81690c0e 0x1a2c397870901ea) (w 0x12bc31f86db0e0e 0x2074c01d0026 0x9140a6857b09d6 0x1e445d74001879e)) (q (w 0xb0207ac075029a 0x1a140a6857b12d2 0x7c40f586e10dae 0x97c4e7858282d3) (w 0x30c06a80d10393 0x2b7c0e6c133026a 0xb7c0a6807504c6 0x407a8169039f)))))) (q (q (q (q (q (w 0x1b5c37086db0dd6 0x60a6857b0d0a 0x159c303814d1afd 0x3d600980750af6) (w 0xadc3c0840f1a51 0x3d43dc86070562 0x1ce40a6857b1af6 0x28dc47a40f58026)) (q (w 0xac415b87810b7a 0x1de40f487250af6 0xd9a0b4c01303ea 0x15ec071816908b6) (w 0x4c0f881eb048a 0x9ae670841c82d3 0x329409981031436 0x382146c14d0af6))) (q (q (w 0x9e405d82d509ea 0xdec6c1828d0f02 0x3d40b487b9195e 0x1d8434b873900ea) (w 0x40a6857b0e46 0x123439940e18026 0x91c68188f681eb 0x1a2c383814d00e2)) (q (w 0x9bc2c081770f5a 0x5341598baf04c6 0x15ec170872f0d16 0x2cb20b4c14d0026) (w 0x5a403a82e1029a 0x5a60a6857b0026 0x159c2de853d01e9 0x15ec15882b70e76)))) (q (q (q (w 0x7ba07ac70903d2 0x27c12341778a0e 0x69459381cd053e 0xddc1318d8515be) (w 0x5342bd842106ce 0x1c1c0fa81e9079e 0x36120e6c72f0d16 0x14f439b87330c8e)) (q (w 0x5dc39d81cd0a76 0x1c2439a860101ea 0x7cc0fa81e90a0e 0x5342bd8d2281eb) (w 0x141c5db417780ea 0x1d8c39381ce839b 0x91e0a6857b0d32 0x73e0a6857b039d))) (q (q (w 0x1a443498d1b0d29 0x1082137c6890be6 0xa3638d871719ea 0x73c3ae8d770eb5) (w 0x14dc123826f051a 0x5dc0e6853b0a7a 0x7a40fa81f301ea 0x407083cf02d2)) (q (w 0x74011804d01d2 0x5342bd8013007a 0x12bc52687ac8003 0xa64099402380ea) (w 0x2d3201ec56303aa 0x4d2026c72d198e 0xa0403a84af073e 0xac4009804d0d8a))))) (q (q (q (q (w 0x22f2026c0010e5a 0x4fc16d864f021e 0x1cb42578075009a 0x1d5c15880010026) (w 0x3194009404d8002 0x33e2070c0010e7a 0x1cf45a086050386 0x3a6009872d0502)) (q (w 0x3840748d210fc5 0x13400087570e22 0x3864aa8012809b 0x13409f835f0c9d) (w 0x438880930eae 0x3a652f82aa809b 0x3d640b89fd001d 0x134283857501c1))) (q (q (w 0x26fa026c0010e7a 0x1d62070c21b04f2 0x1b140b4cb031a82 0x1cf400982ab199a) (w 0x134164810f0e5a 0x2fc400941778002 0x3744d341c38002 0xaac40b81110fd2)) (q (w 0x70e00081c30436 0x1d441a1849108fd 0x1d643aa8539141e 0x33e41518b030452) (w 0xa0443b80510fd2 0x22ea0e6c7110026 0x15842ad8ad504f2 0x2fc40e687570596)))) (q (q (q (w 0x24c39681770386 0x134000873d0026 0x1d54624875082ef 0x1d620e1c5330a6a) (w 0x70e08781c30966 0x1d3c0e1880104a5 0xaac107825702fe 0x43c2b080130126)) (q (w 0x1b1406b82c90d8a 0x5dc09f864f0e7a 0x1fa20e1c001009a 0x1d4406e80db123a) (w 0x14cc29a89a70eaa 0x70c0b482ab0fbe 0x5dc09f864f021e 0x136000828b009a))) (q (q (w 0xa720b4c1a51669 0x20dc2b341778f66 0x7363f185668387 0x14540e141cf8a2a) (w 0x193c0e782090d8a 0x1b14666813f02ba 0x7320e7c4af0e22 0x35d401141cd895e)) (q (w 0x1c3c347874d106e 0xec339402380ea 0x1d438881cd0046 0x13436f872d039e) (w 0x24c00980010e7a 0x1d4c0df86048047 0x1c440f481f503e6 0x193c01d8758837f)))))))) (q (q (q (q (q (q (w 0x6fc17082b5056e 0x1444286874f0eaa 0x1c44011855d100a 0x439e804d0dbe) (w 0xa6a011c0930026 0x91e14081bf88ba 0x6945938a0303b1 0x4c0e6872c84df)) (q (w 0xec0e141cd8002 0x1cb42578711039a 0x4fc32780930026 0x2520e6c0010046) (w 0x29c43ee889b00ba 0xa043a7807712ea 0x193c0e688050a22 0x73c011813f02ba))) (q (q (w 0x1c4400980930e5a 0x1812011c0010e7a 0x7d40f987531a36 0xf204ac71103d2) (w 0x1d6404a872d00ea 0x1d4429d87550a6e 0x14042aa403d8a7a 0x4fc32782d5081e)) (q (w 0x8c29b8759007a 0x4009804d0dbe 0x15ec0ab88a28003 0xf655384d68047) (w 0x198c336857b19bd 0x1eac156404d8cde 0x12bc011863b021e 0x19d40bf867f0cda)))) (q (q (q (w 0x198c33f804d18ee 0x13600086610cca 0x1db204ac515176d 0x55c5d7415d99aa) (w 0x19f46a082690c76 0x73e29c867a839b 0x43358d210399 0xa365598bb4839b)) (q (w 0x199400081cd0cc5 0x19ea026c001009a 0x19ac28680f50452 0x73614088770cde) (w 0x213407cc0f90cd9 0xa0443b866b01ea 0x2c1433d41cd839a 0x12a408782ab0452))) (q (q (w 0xf3c275863b0cee 0x19fc33781cd0cfa 0x18ec0878aa48533 0x19fc33e83cf09d6) (w 0x1d220e6c1cd0cde 0x260a14ec7b91732 0x302c33d42b38452 0x19bc2bd86770566)) (q (w 0x14440985d28567 0x174a16dc28110ee 0x6cc4d380dd01b6 0x18ea0d9cc4d0452) (w 0x19b41be8d411386 0xf3c4ca848d0cf2 0x19ac15982db0cfa 0x19840e6857b0cde))))) (q (q (q (q (w 0x13433280930002 0x283433f404d8002 0x198c33785150af6 0x24920e6c6770952) (w 0x357433e89811a82 0xace337857b039a 0x2bf216dc00118e1 0x5fc18c84450846)) (q (w 0x19b428a80970cea 0x25604a8662863f 0x1e3a19dc2871029 0xcec33d435b891e) (w 0xb6c55480950a66 0x19fc1ad866b0cde 0xe8404e40958002 0x131c1bb838d0626))) (q (q (w 0x19b433a852108a6 0x3e42b1853318ee 0xd7e33e8269079e 0x19ac2bd867f012a) (w 0x19bc28a86690cbe 0x17c4159835b0cc6 0x19840fa867903e6 0x2e7204ac1e90002)) (q (w 0x2540ba848d071a 0x19ac33c85f10566 0x7cc0fa81e90cca 0x2560008661009a) (w 0x1482159c8fb0acd 0xd862bd8269079e 0x3e21b3c5150f25 0x6cc33d850d0a66)))) (q (q (q (w 0x19bc332867f0532 0x3e604a80010cc2 0x17240d9c48d1329 0x7d4332866b0cf2) (w 0x4330809501f2 0xb2431d404d809a 0x8e33f8023012b 0x17c45a3837f19a9)) (q (w 0x14cc18f867a81f3 0x13ac04a4299976e 0x8e0008022812b 0x145433f82db0531) (w 0x19840e6866f0cc6 0x17c41ad835f0002 0x7d40f981cd0cf2 0x19fc28a802303d2))) (q (q (w 0x19ac32f86690cc6 0x19842bd866f0cca 0x1ce2011c04d0002 0x1b2a0e6c6c104d2) (w 0x2243668829114a 0x1d2a14cccef0a2a 0x144c36142db8ff2 0x18ea044c0890e82)) (q (w 0xb34158857b0f86 0x19f40ab8470863f 0xd7e2bd86630c76 0xd7a18fc001063d) (w 0xc7c6ae82b1059a 0x433280010cc2 0x132011c023009a 0x32f454b431f8592)))))) (q (q (q (q (w 0x19ac18f863b09d6 0x401182810cfe 0x227c1078c788047 0x25433f431f8846) (w 0x8c337867d079e 0x134165804d0002 0x1da2011c0010cca 0x13643787410a1a)) (q (w 0x198463781ef0cfd 0xea04ac0230002 0x123433c41ef8cd6 0x19dc33d8ad9170a) (w 0xad45db8a370a76 0x15ec0f7863b02ae 0x2741d283c083df 0xc641e7837d12c2))) (q (q (w 0x103c533863a813b 0x19e4246855707f2 0x19a432f857b013a 0x25c33a866d079e) (w 0x14f429d86770cf6 0x31bc0f7867d176e 0x7404980010cc2 0x7be04a80230516)) (q (w 0x19d41afc42306cd 0x19b433d8097167e 0x2edc29e853b0cee 0xa2c00e8c6f0cc6) (w 0x433080950046 0x19dc2f3867a86cf 0xa045db853d0a76 0x254637866b06ce)))) (q (q (q (w 0xd9e00086610046 0x18ec53383f91501 0x15ec04e867905aa 0x19b41e786690cbe) (w 0x19dc33d80970cea 0x19f45db853d0a76 0x43308c6f06ce 0x7bc011828b003a)) (q (w 0x8bc26f4095812a 0x7be6ae880c813b 0xc0c00582ff162d 0x19d4123867886cf) (w 0x7bc33587f3101a 0x433081e903ea 0x8c145801d0a22 0x249453441ef812a))) (w 0x13b468386790076 0x20345d2866b0af6 0x48f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,864786796234940447),(9,1425454),(10,12483739734),(14,12886425686),(15,626470506366937841476809498769),(17,7084333434758779904058),(18,9187577560622870315190),(24,119309226336310),(25,1135009921240342615),(29,9335174004267614970009),(30,616566985905080864280528928921),(34,3210089279036695240729),(36,66498447197151379519078544),(38,16242229367),(40,828762947488784519),(42,7158129430351393734795),(43,15906463915),(51,211686776753012753),(54,9150639005139001606187),(59,1121523314298642585),(60,1582191371073917348503010435743750),(65,1135039059975954544),(68,15436529783),(73,105564794527897),(74,7084333434760189452353),(75,133606435250206),(78,134156727894201),(88,1099011912359174291),(89,138550948356126),(91,3813548606111209387693410556813338),(94,7859033637662647066764),(103,123314123386407213708361757),(108,7301964598591474088643648282755110),(112,1035930730914758809),(116,56826413405859704702500895),(117,391843957598208031),(122,58639839069355527435075730),(124,43525129972302832369786910),(127,12685074598),(130,1135007169910759478),(138,102265051635847),(141,481917598943272974),(144,4538191809097368862745),(146,5132066185525811697936642084176025),(148,14832591033),(170,702614870398582801),(174,76170812696489732319338510),(180,3732416490002582071047462683279407),(182,10847144907794660253702),(184,34456821090471478885957638),(185,562985691508981786),(186,1139543212648169648),(187,55617339760076063580045335),(192,139101174423728),(193,194620672491619),(194,76166901820108519420198937),(200,806192165813674015),(201,75264524425910794151272601),(204,495447091603677254),(205,132504104624303),(208,100065759379479),(211,264949393987743655112111964166),(212,7449960534),(213,2150098843603310626698781677142022),(217,9335137998012866322615),(223,76171514199764862173118640),(224,2028404386888058061867123749240838),(225,1116998268892397678),(227,76473745668180420343644348),(228,4516151380933638034257347990114923597803929606),(229,3288653839),(230,1116992768381034553),(231,133049162227742),(232,770207348722884622),(246,95663283232783),(247,7084333434758779904049),(251,648580472037040158),(252,1044962121707233446),(253,1058442130236776587),(260,76473745442960301834313873),(264,133605830877331),(267,1085494517279621265),(268,1378164162030886930),(278,1139547611030438076),(291,42041764564208312664365857875268329502),(293,133049161990203),(295,138550948839510),(309,8275540068722560238990303519326240),(311,3732416490002582071047462683271182),(326,9335174026809885286553),(328,1121528813870317752),(330,133603012305046),(332,4868362667587340849703161929850940),(333,76171514199765411928932528),(334,16644980855),(345,1053912689737121839),(350,139104126623791),(352,307039355139028683867243692060),(365,138550679928951),(366,53332085841953),(370,8523265060698026549423),(386,14794739153262386675778),(395,4353868498393367126038),(398,1139547611231772903),(399,623996741576275788082822668318),(400,13423403142),(401,133603280773290),(403,72846525428928117055299758),(404,8295777898883607280199393268129810),(407,127008761258150),(408,1121530463943221474),(410,136903694885065),(413,136905506881689),(415,1486246156249423882),(419,128656552321162),(422,102265320087638),(425,129207784546474),(426,12886081569),(427,576527830432407599),(429,1085496716571312273),(431,68610599010745017442951215),(432,36574359943371621388525623),(435,129205704016046),(448,79172421288017),(452,576527829425381423),(458,131950053400672),(459,1522279351851835410),(468,75264524651099022461124785),(470,16980476089),(471,133605831123122),(490,102816619372694),(500,72540271980258167796006942),(506,106115556663326),(514,307039356319732912169673048092),(515,139104530301141),(516,9335043381186522202265),(520,76473450376141908490027165),(522,12550750362),(524,106115489857689),(525,4612194972466428485649),(531,1094499511604994134),(532,508960090112655377),(534,136903694917816),(535,16242229475),(536,16242262243),(537,15705358563),(538,601711705544336743432958910638),(540,131957100691567),(544,1085484072456175761),(545,299617156988200271334299263014),(548,12953297049),(555,102158585702496302587871302),(556,508960090112647185),(563,76171477306280015973630128),(566,436896998114123801),(568,4722911454162711928864),(579,139104932790425),(581,4612167936026263937053),(588,75264635363083714307678375),(604,139104932995102),(615,35667628734704399327617046),(620,76473524199153047258488986),(628,1121529913583386807),(629,563003285641371677),(635,16913465473),(640,16443097184),(652,316950433453568352311151394848),(659,55009666959184380121309201),(671,15053101678128404447290),(674,4722929499351238410332),(675,386275982495389228777662054417),(676,702630267856855070),(678,9335174031211086110920),(695,833234654902837280),(702,128107668996248),(703,806209208176656406),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226129039394),(708,1134992876326101023),(709,133056611369071),(710,5608247094854921150512),(711,1121530462466408600),(712,1769969632091111458),(713,563014832191529019),(714,72542264228618128427761696),(715,139101174431904),(716,14905527725538728034362),(717,1139547611231617208),(718,842269899086766219),(719,9335174029561080250551),(720,1139543212648243401),(723,1058442681200525451),(724,120960373571611),(725,3186995),(726,95791751149925690718725642140754914406671992578195462),(729,8670843516337842946223),(730,124804368777350),(731,2028448957264014187361744988487686),(732,3187043),(733,70376462573671),(734,9335137998562622144688),(735,14942313105852063088706),(736,15052993570294320398402),(737,1012661248707141040763291541518),(739,19608425380136932850978873927885439042),(742,132506923581645),(743,80273610948643),(744,130307833077937),(745,80273610948638),(746,16443203738),(747,139104530219191),(749,623996738956680505276966297632),(750,1035908187906162790),(751,139104530178231),(752,5050857318948690364545306223632432),(753,1089951383434608754),(754,1080944184179867760),(755,76473745663677917744791705),(756,1116972981198831736),(757,1053922586415644778),(762,76473745654662473696542925),(781,106115490054193),(799,16107036719),(804,1085497268072161446),(832,1139547061341741273),(846,56221470655545737980010554),(849,1094478076094660755),(852,1116992773347090489),(853,1085463728873414798),(854,563016481593065532),(855,1139544312159985847),(856,136904768463032),(858,8375353294700285845542),(859,1116998270905163831),(961,783705507583754289),(963,508960089509019718),(964,15435964527),(965,121510599205058),(966,1139516821147631786),(970,102816283074587),(971,1094503917638443206),(972,436897547735801887),(973,391845605254864921),(974,15839617219),(975,106115221422237),(976,1139516821147566234),(977,1058448728514674830),(978,4058747597217511890986),(979,828762948495417479),(980,1121502422705299616),(982,455617246871767205286506651662),(983,1058439924568932382),(984,139100771729562),(986,1058449279075868826),(987,15436030071),(988,136355683164247),(989,16644882551),(990,1012658830855501810954313785350),(991,136351656632407),(992,16644489335),(994,134705946517679),(995,4722911471756710117408),(996,8965991420966902775942),(997,4464643526331560509462),(998,247715573772001294),(999,436879402505281550),(1000,1139543212648366288),(1001,819738700904062999),(1002,1139547611231568050),(1003,1139543212648317130),(1004,1121530463808848073),(1005,80273610948694),(1006,106663165255814),(1008,105565599572026),(1009,16913006721),(1010,1134987379708313724),(1011,864771402066083904),(1012,80273610948704),(1013,837749804301860922),(1014,292187098568775833105761493039),(1015,138555109113975),(1016,105565331054656),(1017,12214788126),(1018,819735405792378934),(1019,1116998272918667321),(1021,1040432131183337622),(1022,139103053611202),(1023,136351656386614),(1024,1116998272918749241),(1025,1409681661901471778),(1026,16643973216),(1027,1094503914618151051),(1028,14315123807345938333762),(1029,136351925067834),(1031,136351656632350),(1032,16107036702),(1035,103366643826827),(1036,463901001410535438),(1037,1062978718233223343),(1038,1117025761380720704),(1039,1116998272918937664),(1040,136351656632416),(1041,133053792837696),(1042,1085473625686343855),(1043,1139547611231699122),(1045,9298280537558256320614),(1046,1139547611231748312),(1047,1121524407836917846),(1048,1121502422369714342),(1049,16644055070),(1050,16644055153),(1051,16644571265),(1052,136351656714294),(1053,1121529913046376658),(1054,1080925485367738382),(1055,1094478076094898330),(1056,133056611442766),(1058,1044962120432017583),(1059,1040432130981970062),(1060,15435948062),(1061,15704383518),(1063,15571148995),(1064,576529479699947630),(1065,8929061886975671803965),(1066,8928737567873614209046),(1067,105564794118208),(1068,15503745190),(1069,9335137998014409965762),(1070,783706608773414958),(1071,7084081197443707306006),(1072,15435948118),(1073,80273610948686),(1074,7563885732483294199948),(1075,136354877939814),(1076,702630267856855126),(1077,1117025214578606256),(1078,842274837291589654),(1079,16241320039),(1080,1035930179346415643),(1081,16644964481),(1082,869297544769233071),(1083,842274297670213779),(1084,132505715417264),(1085,102816619511965),(1086,4612231017210057261081),(1087,562985691307573277),(1088,396364600662482975),(1089,38690090871222504845148185),(1090,828762948562706567),(1091,6494024117452704669832),(1092,562982392370028573),(1093,9187451429043555246234),(1094,36876591452328370553446455),(1095,797197610338566158),(1096,12550873242),(1097,6567734513308464062525),(1098,4058765613814977445902),(1099,8633918497494601515146),(1102,8596759265629327753272),(1103,1135043453391888414),(1104,6161744005855072501830),(1107,4612230989720387510304),(1108,4501523500931586908202),(1109,4464643538426188316697),(1110,770182610516664346),(1111,53199193063047703353057306),(1112,128651115544635),(1113,797207507151323168),(1114,806209208243904534),(1115,851250702679736352),(1116,752166012715458582),(1119,36876480744837932821069866),(1120,9150422825756194070571),(1121,103366643826845),(1122,38690090871222504912248857),(1123,4058747597217444741134),(1124,1085497266260017296),(1125,129207784038539),(1126,1094503364929478830),(1127,4722911454162376327200),(1128,1139543212648317098),(1129,4722659249284775673885),(1130,562982942729912346),(1131,139104597278781),(1132,1139544862318485724),(1133,864757652734271518),(1134,1116999922856960055),(1135,4353683833214512390169),(1136,4353949547791953354774),(1137,139102986403957),(1138,16980476124),(1139,134706416476306),(1140,436892596644823057),(1141,1085497268072218825),(1142,851250702679670816),(1143,1135040155125456974),(1144,819734303528853558),(1145,1139544860908855483),(1148,38690090871215907775381529),(1149,15704383535),(1150,4058765613815044628518),(1152,995414828352340162),(1153,136905506881719),(1154,977397681063780546),(1155,100615380688935),(1156,586850076478031976435410927754),(1157,16712007896),(1158,4243233079294842822703),(1159,70424282919606135317520431),(1160,8596714223584733085734),(1161,1121523865061171353),(1162,1058442130840731787),(1163,684627416971264024),(1164,12953452704),(1165,1094477526070509718),(1167,6715317473098133643318),(1168,1139547611231781084),(1169,436884901674221593),(1171,4464621029226963206169),(1172,842259452384034902),(1174,4538335941879778246681),(1175,846779546028187787),(1176,6936818042703792300054),(1177,85214298890262),(1178,391830761847865369),(1179,1094498968359362743),(1180,101167351906451),(1181,76473524293741836458475694),(1182,127007620407462),(1183,3209999198797743497241),(1184,1139547611298758872),(1185,544971293066723360),(1186,508960089509019662),(1187,1121528813870252208),(1188,869298094524833945),(1189,16443203754),(1190,355801964828901393),(1191,265729972281516054),(1192,436896997308817433),(1193,5756068777307792465944),(1195,576527830633791591),(1196,139103993348301),(1197,1099011914909311159),(1198,129207784259723),(1199,9150422813659485626426),(1201,78617229123606),(1202,4353827965996116664345),(1203,355801964828868625),(1205,1135039063265132714),(1206,869297544769020057),(1207,247715573772009497),(1208,576527829895405623),(1209,436896994691334169),(1210,1040432681274515591),(1211,391843406298734618),(1212,61057026490673648194666635),(1213,4722911471756173189152),(1214,616567892008640794358029500486),(1215,4722803380417313636369),(1216,42041581916067197444875534144346185760),(1217,1053945679448522926),(1218,38690090632498186805313553),(1219,4722803382616940863517),(1220,4353895520541424082966),(1221,4722929486155286315037),(1222,136905372664009),(1223,136904701575369),(1224,698105773145972761),(1225,1094503917638443208),(1228,9298240006267967471818),(1229,136905506832567),(1230,8523269561548874842287),(1231,1139516820946133145),(1232,5111766419975937212687770565918770),(1234,106114684551321),(1235,100617260572822),(1237,2596420805395717812851273749372942),(1238,83015275634702),(1239,995365892903272480),(1240,544999334170386520),(1241,4722911482202070376473),(1242,133606435250386),(1243,4722875442960026304529),(1244,8855306453475109748880),(1245,9335174031210750476482),(1246,139104932921527),(1247,1035929081647349934),(1248,4353868498392762802201),(1250,6604483882421463040082),(1251,562985691509047338),(1252,4353895520541424107599),(1253,74962367014719950362837190),(1254,436866208231538710),(1256,9150404799260976144438),(1257,139104395952333),(1258,1121530463808970968),(1259,1121502421899804825),(1260,139104597278905),(1261,8523413676186859257991),(1262,8855085744102180585504),(1263,136905506963639),(1265,1044962122311205058),(1266,116009685147786),(1267,9150666051479267770566),(1268,1094477526137757862),(1269,136905506832571),(1270,869297544366366874),(1271,72846525446946367144100034),(1272,68727396507755),(1273,1121528814205984976),(1274,463919145969926223),(1275,15435948079),(1276,544971293066526745),(1277,10201538649),(1278,101167352135815),(1279,1121530462130938039),(1280,8295701142368270839848485720834054),(1282,128654538793115),(1283,4612194960923368488992),(1284,4353827965996921970719),(1285,139104932790456),(1286,576529479699906667),(1287,1139547608614191257),(1288,576527830432440399),(1289,139104060244162),(1290,576527830633791575),(1291,9335137998015349522633),(1292,544988885588344857),(1293,1012661248707141040763291418634),(1294,648587071589711901),(1295,1139547611231649980),(1296,72846488431803294284185632),(1297,12507189738243388162054),(1298,576527830633791543),(1299,391848903789723673),(1300,8597223194669492920498),(1301,75264635322574957228515506),(1302,74960116007446329566691358),(1303,76171476923422911161360416),(1304,1139540462862344379),(1305,391843406298734606),(1306,3210089283434741751825),(1308,851246854389039136),(1309,576527830231138359),(1310,544983389170819097),(1311,1116981228408340506),(1312,576527830432489551),(1313,7158129430352400441490),(1314,626472924403067052012930138306),(1315,128655075172406),(1316,9187564043226314383554),(1317,576525631207882859),(1319,576525631207882811),(1320,8855306451275415290000),(1321,846779546028163211),(1322,139104597278907),(1323,391830761847857166),(1324,626472924476619782294614966304),(1325,139104932823227),(1326,139104932954300),(1328,9187564043226314244290),(1329,103366643630131),(1330,128102769434758),(1331,436899747295928349),(1333,1139516820409286813),(1334,1085494518957547718),(1336,121509458231453),(1337,1085473625686147217),(1338,1139547611030438075),(1339,132506990485703),(1340,132506990485680),(1341,1085495067505336465),(1342,1116958680366063631),(1343,9150404781668655554592),(1344,139104396075228),(1345,995407130697097394),(1346,1085473625417711761),(1347,106115489833113),(1348,136903694917815),(1349,8744815161660094955674),(1351,16644243545),(1352,1044962122311057582),(1353,12282282134),(1354,977351494393790496),(1357,64877025058838),(1358,85214298890254),(1359,1049458024417689794),(1360,136905372786904),(1361,139101174431920),(1363,1044962122311344322),(1364,1121515617918664857),(1365,1121523862913605782),(1367,136902151209136),(1368,14564253847),(1370,1139540460714811570),(1371,139104932921560),(1372,139104597278877),(1373,5050916748228279694518374927654944),(1374,136905507012792),(1375,76473745668182069678317762),(1376,139104530301116),(1377,4353949547791886106646),(1378,1058448728716075162),(1379,139104932552859),(1380,4722911471756239962137),(1381,1094503917571096746),(1382,136905506881729),(1383,4722803379867624931353),(1385,8892150395978708860944),(1387,355810211233259546),(1388,4722875425365692899360),(1389,123615100291544634567647238),(1390,14315123796898765725730),(1391,14905419607257471377442),(1392,9297861653862830833694),(1394,792729752825897095),(1395,139100771664029),(1396,105557411618831),(1397,1121529914053157048),(1399,1094503917571219669),(1400,139104597278899),(1401,8633913992245169733770),(1402,1085463728604979342),(1403,8966176092743431454914),(1404,73450582312183234219262006),(1405,136905506963634),(1406,136905506963643),(1407,103366643761299),(1408,563003285909995552),(1410,68727597850734),(1411,139104932274265),(1412,73146727214986083770294298),(1413,8596714223584733315110),(1414,69823804902845401987997718),(1415,873796744135131270),(1416,1040432681274695830),(1417,8523413684433464967302),(1418,1053944573828915243),(1419,8670987639222433071242),(1421,614076294640081469416294187040),(1422,6862837375892594237487),(1423,139104060145843),(1425,35667554925223303713710118),(1426,4058639506978097119249),(1428,1040455770549117063),(1431,102814740168782),(1432,8892308041209067618480),(1433,1121502422637977753),(1434,3732416490002581859377729702846506),(1435,102816619552907),(1436,9335174031210079281335),(1437,1121528814205796553),(1439,1139547611231772898),(1441,136905574121651),(1442,563014832191553595),(1443,9664061455),(1444,6789226075715606405134),(1445,508960090113040416),(1446,355810211233259542),(1447,396364601467789343),(1448,702630267789516861),(1449,562985691509030944),(1450,8929021365024385925136),(1451,102265051004955),(1452,1080966175620202523),(1453,702614322387607579),(1454,8855274910679088496667),(1455,7158183480145401471146),(1456,6715123797971983319072),(1457,8855256858896579870752),(1458,1080963972033069088),(1459,824256600088977543),(1460,133605830893746),(1461,7158178970498392998043),(1462,138554371817681),(1463,1135039612953886896),(1464,4722803382616336891921),(1465,127008760971398),(1466,1094503917571063974),(1467,1035933472713662528),(1468,1094503917638443174),(1469,12550873258),(1471,131951059804241),(1472,38690238350579157690458129),(1473,58035376159547660138668096),(1475,106115422945440),(1477,76473561182700542774075563),(1478,9335133471323024908448),(1479,139100771729578),(1480,1058470170803527855),(1482,1139544862251368636),(1483,96768768532615),(1485,5755735464206055759894),(1486,1139540461520175292),(1487,1121530463741853880),(1488,117112015749264),(1489,16443203723),(1490,101715094200350),(1491,1053944579198673062),(1492,1139516821147680944),(1493,553996086386753568),(1494,544988887064903712),(1495,436884901741330464),(1496,1121528814205984944),(1497,1139532212565377168),(1498,139104932954299),(1500,9335174030111037694146),(1501,136355549880537),(1502,1139544862318485692),(1503,1094503917571219657),(1504,83569393999950),(1505,134702523932838),(1506,1089954680358510679),(1507,96768768655499),(1508,4464548963385379913745),(1510,129208119345182),(1511,129200267509790),(1512,265742616665235481),(1513,106115490046128),(1514,58639839069350577686372486),(1515,508960090381475872),(1516,6715317436811363737627),(1517,265729972281516046),(1519,1121531011081502914),(1520,4501298320399858393117),(1521,1116992771736944750),(1522,7969822190145430036616),(1523,436884901942657053),(1525,14564303000),(1526,563003285104230429),(1527,549504033309335631),(1529,544988887132012576),(1530,72846488431799445993488416),(1531,508942495779250208),(1532,549504033309442145),(1533,576523981604872279),(1534,100617059221639),(1535,4612235521359776063517),(1536,8929215040155234287762),(1537,455617248126425026026415587359),(1538,1134986279256858705),(1539,702640713217220636),(1540,4612231017210392829981),(1542,103916198355094),(1543,1135033558256771143),(1544,9150675060328057798776),(1545,101167351849095),(1546,75264635363083714307678358),(1547,1117024664487215270),(1548,508955141706350622),(1549,62127843434526),(1550,106115490046112),(1552,1062978719843827886),(1553,1135040155125456982),(1555,128651250065504),(1556,106115422937264),(1557,1139544859566686396),(1558,990909029567119507),(1559,1085486821436424344),(1560,846779546229465235),(1561,1053948428227633326),(1562,6789226075723660451986),(1563,1094498966815842487),(1564,68725718106141),(1565,7121289990348647784615),(1566,123615100178952994481725446),(1567,4612194978516896579613),(1568,1012654900665982928595003260938),(1569,102816283967627),(1570,1053900589001482255),(1571,102816619511962),(1573,8670811983992216232071),(1574,1094478076094898346),(1575,1094477526137757831),(1576,102816686727318),(1577,102816686727303),(1578,6752197464743073595478),(1579,508955138552217617),(1580,5050797882411155931418604822298656),(1581,544988886594748446),(1582,8855504632750777385130),(1583,102816686727334),(1584,1121523863114940586),(1585,824254950485901447),(1587,842270998262898835),(1588,842274297670353043),(1589,846779546565165203),(1590,1040432681274720431),(1591,7449468958),(1593,56630687883294),(1594,4722911471757045719072),(1595,127001982623774),(1596,4612217506962810355762),(1597,136905574121665),(1598,103916131205270),(1600,1035927975088218151),(1601,139104932995265),(1602,101167352037523),(1603,8928778133259636375584),(1604,4243237584543737667631),(1605,9187564043226314096814),(1606,4058499894839288782865),(1607,1139547611231748280),(1608,8892285521561394888849),(1609,1139544861982597307),(1610,128655343706227),(1611,1089997561647743031),(1612,100065758928919),(1613,517946396499173398),(1614,544988887400448032),(1615,8633913992795529732231),(1616,102264782405655),(1617,79167052046361),(1619,9150620988537844391975),(1620,4058639521273291857951),(1621,8855085744102180618272),(1623,316948619179251093041970405390),(1624,139104530219195),(1625,995414823251222560),(1626,55011438031285035555545120),(1627,138554573168781),(1628,16443244673),(1630,134703195054263),(1631,7449870383),(1632,16107036779),(1633,4058639506978097119263),(1634,355810761995763743),(1635,6442901527),(1636,16241319991),(1637,4612194984015730008111),(1639,869298093920878737),(1640,1990851),(1641,1099011913835569335),(1642,463918595744325646),(1643,136902151209120),(1644,47282154250255),(1646,1139539910891790493),(1648,123315045737123898500644930),(1649,16308363294),(1650,576527830432489579),(1651,576527830432440367),(1652,9150666051479267631279),(1653,73148867037304135394910240),(1654,103366643630227),(1655,133053121749079),(1656,133056611459195),(1659,96768768655375),(1661,1058470714988478519),(1664,783669768019501078),(1665,117570471193471488694116358),(1666,797205857883873312),(1667,1121530463808970936),(1668,74960521966446731132665873),(1669,132506923409578),(1670,15704383574),(1671,614064203389605455562132611097),(1672,702608824829468699),(1675,1139531664957341872),(1676,436884902009831455),(1678,139102986404025),(1679,864786790261981206),(1682,387327162220494865),(1683,129205167055002),(1686,977397125535686678),(1687,47282154364943),(1688,134156727853234),(1689,126456052375695),(1690,126451287154774),(1691,9002857885867223261337),(1692,9187523495984113320089),(1693,133049162055739),(1694,6604483876370457780271),(1695,9039769390060271616064),(1696,16980074653),(1697,1139547607473004640),(1698,432371404898557974),(1701,9335137999113586016450),(1702,136905506644123),(1703,106115422896282),(1705,9187527987483609186358),(1706,36574359938868021761269782),(1709,73148867577753135123136622),(1711,133049296576598),(1713,4612230989720118886429),(1714,2914851301864795004957),(1717,3209999211442194341917),(1721,455617246871906817425717592095),(1724,6862891399844924219406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c33f82b71669 0x19ec04b8677034a 0x7bc3f98ba50cea 0x198400e85110a1a) (w 0x8c14580930002 0x8e04a85610aca 0x25639684af11f9 0x154a01ec45d0079)) (q (w 0x8c33841ef8a02 0xa1c64740018002 0x91e3f885668047 0x1f421cfc8570acd) (w 0xf5e22e848d157e 0x209a209c3890d3d 0xf3c1e244378afe 0x35c5bb84370e06))) (q (q (w 0x1c1438086f50de6 0x10cc20985350a72 0x5fc28986670dfa 0x1bea209c69f0df6) (w 0x283a1c4c6bb0712 0x1c0c1af89590de2 0x1bcc5bb83c5079e 0x1bec28984ad0dee)) (q (w 0x1bd435d866701ae 0x5fc2898256886f 0xd7c271445b81ae 0xf1c1c8845b041e) (w 0x1bd437980d716ee 0x10dc38285330e02 0x199c37b84130712 0x1bec289869f095a)))) (q (q (q (w 0x9d21afc0010d76 0x105c66a43899006 0x1bd45bb80d7078a 0x144c33386f315d2) (w 0xd7c37b86bb0df6 0x19121afc0010d3e 0x8260a083550412 0x1bd406b80931a3e)) (q (w 0x1bdc37886bb0cce 0x339c34f44138002 0x19140a08a32882f 0x14f436a8d41086f) (w 0x104c40f86f5082e 0x1bf433386bb0dee 0x104e000869f15d2 0x104c3828535048d))) (q (q (w 0x434f86fd0952 0x1b541468704848f 0x1bc4209c53b0a66 0x1c04278802488b7) (w 0x91c3f8839f08b6 0x28ec380445b8002 0x91c1af845b0856 0x128e00088570d76)) (q (w 0x128a259c39107ed 0x116c21587010826 0x4123835f0de2 0xe7e40f839e8827) (w 0x1b546a084370de9 0x5e460b44378a76 0x2ba409b829704ae 0x199c37a80d70d3e))))) (q (q (q (q (w 0x1c04215828b1276 0x1a7c574881f086e 0x1bdc1cf86bb0cce 0x19140a085c2852f) (w 0xa5c36a853f1a82 0x1a1c2a084370dea 0x199c35d86f70dde 0xe7c34f8ae908d6)) (q (w 0x10de22f8a90852f 0x10dc1898223075d 0x10ac2e6842b0de2 0x266418689ca886f) (w 0x25141b9833d062a 0x10dc37f837d0856 0x14cc29b87010daa 0x104c1cf82970e0a))) (q (q (w 0x1bdc379885715d2 0x91c1af80010d3e 0x8e22e8022848f 0x139464584231119) (w 0xa3436a429787ae 0x1c046458431052e 0x20dc2bb86ff0046 0x91c2ad855d0fc6)) (q (w 0x1bc437b86bb06be 0x142c52542478002 0xa36000869f095a 0xa5e34f83570df5) (w 0x14d436a8b390e09 0x1bd428882970a7a 0x1bec123828d0e02 0xa3600084330dfa)))) (q (q (q (w 0x1b521afc4ad12ad 0xd7c29e80e181c2 0x1bf41468703048e 0xa3600086fb0d3e) (w 0xd5e28583570d3d 0x1bec1ab853b01c1 0x38600082470e02 0x313c43b88070fcd)) (q (w 0xd5e38285370daa 0x1bc428885670bce 0x1a7c37a8281095a 0x217a1afc2470002) (w 0xcdc079439f8186 0x1bfc22985a10fa2 0x13cc4d8851b0626 0xf041c884dd09ca))) (q (q (w 0x14143788959073e 0xf3c37986fb0632 0x1bcc4c486fa81e7 0x30c450825e866f) (w 0x12b40798423066e 0x1bcc37d83190a0a 0xa5c13c8357079e 0x1c0c28286f70126)) (q (w 0x1bec14680e106be 0x1bd4000869f048e 0x50432240e18002 0xa360a08bda81e7) (w 0xee378803b0c8a 0x102c1a181131801 0x14450787e70622 0x2ba401d86d510ee)))))) (q (q (q (q (q (w 0x1a7c37880930cce 0x91c41b82810fc6 0xee00086f701c2 0x13b41ee854d09b9) (w 0xa043f1803b0b36 0x15dc37f8247106e 0x10cc00086f701c2 0x10bc4ac8a0e8077)) (q (w 0x1bc401d82810bce 0x38441b80010fc6 0x2fec380403b848e 0x14637a86fd10ae) (w 0xf2437f82091695 0x1bc437b859b0046 0x2bac01d40e18cce 0x1b52104c2470502))) (q (q (w 0x67c0d287dd188e 0x32bc0a081d90c8a 0x1bc45b9817913e2 0x1bd442b828112ea) (w 0xdf434f8ae90cce 0x2e8c29542978de6 0x21dc4f487e7088e 0xa5c2118ccb0daa)) (q (w 0x38438282090dfe 0x1a7c37b809300a2 0x91c01d828112ea 0x14600086fd0de6) (w 0x1bfc01184310079 0x1bdc02887e30aee 0x8e01d80010de2 0x25d44ac812516e5)))) (q (q (q (w 0x8c42ab40518502 0xa0412d8a0f0922 0x1de37880770ffa 0x14403b84471379) (w 0x208c42840518de2 0x1de38288570e02 0x14403b842b13bd 0xec04980010046)) (q (w 0x1443f14077848e 0x91c01d802300ee 0xab2011c0930002 0x21dc3f381130596) (w 0x7640cf81a50daa 0x10c45b9817915d2 0x434f86fd0952 0x146123803b12ea))) (q (q (w 0x14f436a82cb1705 0x25d406d84170fce 0xec1238051052a 0x1bd428386fd106e) (w 0x9e400080230e06 0x285437a4051848e 0x8c381883700ef 0x1c1429a869f0952)) (q (w 0x14600086fd00a2 0x2074049c8570385 0x4d2070c0010046 0x314432280c30282) (w 0x14cc36a87051a82 0x1c0412380e10a76 0x1a7c57486670dee 0x14ec36a40e18002))))) (q (q (q (q (w 0x91c13c80e0824b 0x1bd4283809281c3 0x24e00080230e06 0x1b5443b8d3f12b5) (w 0x24c35787050a6e 0x10ac123800112ea 0x24e028803b01c2 0x1c1461b85370da9)) (q (w 0x141c04985670d5e 0x1c0c41b82470dea 0x10ac00088570046 0x6028803b01c2) (w 0x8e287850b0d91 0x8e0118c970d9d 0x1d443aa85bb0e9d 0x14615980128077))) (q (q (w 0xfe452d40938046 0x4e40b28b7f083e 0x38664182c705de 0x3254374853d0ee1) (w 0x320c0498a750387 0x8c15942098002 0x1d1c29c8742848f 0xa5e11a8982852b)) (q (w 0x4e414a89811821 0x91c0e182c705de 0xec00980010412 0x82606b82568077) (w 0x1b9c10980150cf2 0x91e2bb86cd02fe 0x2d1c5bf8cd50e89 0x91c16382ef02ca)))) (q (q (q (w 0x320c39a87770ece 0x19f2123c5770046 0x1bac10980150412 0x75a1a1c5731072) (w 0x7a41028357968e 0x1df41a1835f9752 0x15cc1238873194e 0x8c00988fb0002)) (q (w 0x12dc64442478076 0x1d4c362817f012a 0x331c12b40959906 0x7a40b283568687) (w 0x1b7c1638ba905de 0x256362817f012a 0xd0e0bf82130685 0xd7c36f439f8d8a))) (q (q (w 0x5fc04a8873073e 0x1d4436287550e9e 0x23ec000803b048e 0x159a01dc0230026) (w 0x8c47d80958386 0x4141803a848f 0x35c0a08b4c8077 0x19543a1867706bf)) (q (w 0x8fc14b439f8e66 0x2c8c1cf42978a56 0x1b0a1cfc8fb02fe 0x1b2c212843f0632) (w 0xe7e47d839f0d82 0x194c3a0835f0ce9 0x8c1cf86c90e62 0xf5e29c8774873f))))))) (q (q (q (q (q (q (w 0x1fb43a344138a66 0xe7c36787690e6e 0x23ec599829708a6 0x24a1cfc0230026) (w 0x2202049c03b0826 0x19ec1e784138632 0x1df43b487370e8e 0x91c1cf80930d9e)) (q (w 0x19ea123c0130002 0x5fc12a874701ae 0x98c04986cf0ed2 0x24e0118013048e) (w 0x24c3a88a4b0ea9 0x24e011801311f6 0x84c12782090cfd 0x91e369817f0dda))) (q (q (w 0x91c14bcb0b052d 0x1dfc3ba817f084a 0x23ec2b686d30eda 0x91e27b82890046) (w 0x10941a182970dbd 0x1b143aa874f02fe 0x13dc14482470ea2 0x4011803b0126)) (q (w 0x142011c01311f6 0x33bc00a403b8386 0xb1c20c40938076 0x38614480e0848f) (w 0x17c433e837f18b5 0x754141861a852f 0xd0e16387a1033e 0x4cc14bc2970cd9)))) (q (q (q (w 0x2d1c070834301ee 0x33bc28786c281c3 0x4e40b280e08687 0x4c47d8001048e) (w 0xb1432a40e18126 0x35c5a684190282 0x1ccc3a186770066 0xb14543439f8d96)) (q (w 0x180c2a3874a882f 0xe7c1a18a4a886f 0x23ec000809301c2 0x332401d40938026) (w 0x19ea01dc0930d9e 0x1b3c009874706be 0x1cdc01d84170cb2 0x1d4201dc0010126))) (q (q (w 0x143c00988fb1496 0xee01d87550d8a 0x1dd43b78c830ee5 0x267c5ac82a08127) (w 0x1b3437381a50426 0xa7a070c2891906 0xfdc07e88e711ae 0xd1c22481150cb6)) (q (w 0x1ff4001800513a6 0x95c0bc832f16e6 0x2304109801501ae 0x1b44375872510e6) (w 0x156c00980e11066 0x15cc2b680930aba 0x10c4011803b0aee 0xf43bd40e18002))))) (q (q (q (q (w 0x15b42bb872909ee 0x1ddc641877c822b 0x15dc2b9811501c2 0xec01184310002) (w 0x193c07e82a081c3 0x6942ad86710892 0x1d4a150c7550426 0x1d6427b856b007a)) (q (w 0x1b1415086de807b 0x4c00080e10ea2 0x35c41e40e18076 0x320c36686790e8a) (w 0x29fc3a442a1968e 0x91c09c81650542 0x4c2bb8573022a 0x10c401180e10076))) (q (q (w 0xc9c5d441158002 0x350c43981ef0506 0x1c4401e8431058e 0x8c01d80e1022a) (w 0xa32011c0010862 0x1ccc33b865500ea 0xa0c2cb403b8dca 0x23c45198296807b)) (q (w 0x5453f83cf17e6 0x28cc33240e1968e 0x45601d853d0d72 0x7be36d853d0e65) (w 0x3552123c0d71399 0x1f04159428d81ae 0x464180130543 0xd0e1688000864f)))) (q (q (q (w 0x29621afc0010832 0x5945bf82a10512 0x4193835f0272 0x1dca150c0230026) (w 0x1992193c6eb0a7a 0x17ba1afc6770a7a 0x4541cfc1410296 0xf40b2835f168e)) (q (w 0x41508449002a 0x2f6c41942a18026 0x2d1c2b986eb0cb6 0xb445ca44178026) (w 0x128e64184ed08b7 0x4e40b08165082e 0x8c00082a1007a 0xa8416388cc8543))) (q (q (w 0x19e2150c0010046 0x8c426f41f783ee 0x2bac219441789e2 0x105e14482ef082e) (w 0x12a6118823f09bd 0x1441af839f0bb5 0x81422480150f82 0x8c20b82a105e6)) (q (w 0x122c33e40518002 0x122e37587810cb6 0x146000828300a1 0x1b9225bc45d0865) (w 0x262c60344d78a6e 0xf24279c421180a 0x58409c84f10a5a 0xa84011828902ca)))))) (q (q (q (q (q (w 0x5228dc00100a2 0x5840b2851b0bb6 0xa8400080510272 0x146e07e894c80a3) (w 0x59432e86130cfe 0x1cec20b813902c2 0x1442b684f70dda 0x14615080230002)) (q (w 0xd8a20bc4490001 0x1bb2045c0910116 0xa62048c53d0a6a 0xf0c16d8515123e) (w 0xf8c04580ed0186 0xf241c88aa907de 0x14b42708303002a 0x8c411e84a914a2))) (q (q (w 0xac4011841709e2 0xbbc4eb8495036e 0xa8402880010512 0x15dc2b6877a8117) (w 0xa6634e86da836f 0x2fcc1b1c5890cfd 0x2d5c5ac837d1996 0xf3c14c81a5053e)) (q (w 0x6dc009803b0916 0x1ae429e86ca8917 0x12541e78a08892b 0xe44245832706be) (w 0x8fc25484e10846 0x105c20c82b10462 0x8c00080150f82 0x22e15080510116)))) (q (q (q (w 0x105e37381a50edd 0x6dc1598b470229 0x5940db8015196a 0x144045813902c2) (w 0x14615080130002 0x8c00082c31199 0xb0c20c402380a2 0x22e0db856680a3)) (q (w 0x45633b85350cfd 0x193c14f80fd0ce1 0x1b7c17884490562 0x1814035811a8543) (w 0xa840f482050567 0xa8636f81a50a7a 0x193c3388b4717b5 0x106609c816102ca))) (q (q (w 0x1cf2245c6df007a 0x122c3ac85930a2a 0x1b7c20c82a10ea6 0x1d4439680130002) (w 0x2150c0230d8a 0x4d2150c2a100a2 0x19c409c86c5198e 0xa840b28b470046)) (q (w 0x1cf2011c0130002 0x3f447442a18066 0x1ccc33b860b0caa 0x46c40544198dca) (w 0x9be13782988917 0x9ba14cc013053a 0x2a8a137c0130f76 0x151e000802304fa))))) (q (q (q (q (w 0x153627a85df0aa9 0x46c375457f853a 0x15340e145818ae6 0xba42c0857f0ace) (w 0x320c20c854703d2 0x2d1c13e899f11f6 0x4c011803d02ca 0xd0c4dc44198002)) (q (w 0x9f401e81650832 0x2a121a1c0230002 0x8c40c9441982ca 0x8c13e82f305da) (w 0x111c25445478002 0x9bc14c8b6f01fe 0x244158801311f6 0x5841a1803b0a8e))) (q (q (w 0x10641798b4705da 0x4c000802304fa 0x1bb469e819284df 0x15cc2b684f70126) (w 0xbb4158826f0ab6 0x12c41a1801305e6 0x9be000802304fa 0x5561cf81550be1)) (q (w 0x23ec07f817906ad 0x9bc20c81e90026 0xa66000802304fa 0x8d410f8d070099) (w 0x2442b3848b0326 0x4c5a388fb0076 0x24c08d86ec86af 0x2d1c1ab85730ada)))) (q (q (q (w 0x7a4224829905de 0x4c258841904de 0xd0c000802304fa 0x1ccc662867684df) (w 0x1b6c03a86648533 0x75c048816906af 0x7a407f81790532 0x59417782f30562)) (q (w 0x8c13e801311f6 0x19920b4c3430002 0x58452842998236 0x2c74373434384fa) (w 0x26b412f8179112a 0xa62245cb4703ee 0x23ec5a3848b0f5a 0x9f41a181550076))) (q (q (w 0x9bc0b480010046 0xb0c176403b8026 0x4619802282d3 0x594105403b8076) (w 0xa660b2805084df 0x146c33843438416 0x122e09c81610c9e 0x122c17981e90235)) (q (w 0x9f420c860500d6 0x46e15082f280d7 0x4c0358c330dbd 0x1812035c7510002) (w 0xbcc0b282a18916 0x2cd2245c72d04fa 0x9f40b282ef0562 0x122c0f481a50a7a)))))))) (q (q (q (q (q (q (q (w 0xacc47d87510dbe 0x436f848b03d2 0x4c011872d0ea2 0x2ea408d42b38076) (w 0x1ac15983430002 0x8c13e803b0e5a 0x341c0ae40238002 0x2dc201dc56d09ee)) (q (w 0x55433f85f10a92 0x26ac51985f680d7 0x190c5c086ec8237 0x46c035415d8bf2) (w 0x2d1c224824f02aa 0x401e80130832 0x301401d801480d7 0x2d1c11f806b0ada))) (q (q (w 0xbbc01e80130832 0x10d4398403b8002 0x222410988190e6e 0x1b0439d866d0c96) (w 0x1ae0f480130db6 0x112403584af0075 0x4c20c8b4705e6 0xee0008023007a)) (q (w 0x193c01ec13d0a35 0x1b7c30286710892 0x420c803b0e5a 0xace29d867a8077) (w 0x21a1cd790cd9 0x10ac25444358b2e 0x1db2245ccef0112 0x1dfc66a84a90856)))) (q (q (q (w 0xfd429b853b00ea 0x2d6412345478116 0xdf436686570cf2 0x5045eb42478a8e) (w 0x1bb433286e70806 0x112424582470c86 0x18fc1778023002a 0x10d401d80010026)) (q (w 0x151e0a0894e848f 0x35c2a384490c95 0x1b6c360824f0cda 0x91e21a8001048e) (w 0x15ac31f89710029 0x1b7c29b86c50ea6 0xec21a82470eb2 0x274c1c7403b8026))) (q (q (w 0xd9c0ba8a790ffa 0x63c49e4247891a 0x10bc0da88eb0006 0xf943fe84f508fe) (w 0x91c17485570aa6 0x63e2468c2106ce 0x1cec309851b0cb9 0x57436d41b58a6e)) (q (w 0x122c2b383f5036a 0x5940b08139002a 0x152407c8c5882bb 0x1ac070811b0cfe) (w 0x5945a3813902c2 0x400a80230026 0x5940c7815d05da 0x1ae00080230076))))) (q (q (q (q (w 0x1bb432e8bdb0cfd 0x63c035856d01c3 0x2d1c0b081390046 0x4009803b02ca) (w 0x3e429d8bce80d7 0x159a07cc66d0cca 0x59409c8015196a 0x2f6435c411b8002)) (q (w 0x4e407c8a330266 0x4c0b28b4702c2 0x4011811b002a 0x19e45ac894c81f3) (w 0x3e42bb87350c1a 0x59403581610272 0xd0a035c0010076 0x58409c806b095e))) (q (q (w 0x4c01d8165168e 0xa8436f406b8002 0xec0b2806b0e5a 0x14dc3bf403b8002) (w 0x14cc374406b8a76 0x1812035c06b0dda 0x1b7c338864f007a 0xa0c01d403d8e5a)) (q (w 0x584178403b8002 0x34c0d540f9858a 0x5a2023c0470136 0x28743a540d38506) (w 0xbbc09c80330c9a 0x25b414c8c830586 0x7540998c6e8237 0x4e40cf82ab01ee)))) (q (q (q (w 0x154c177894b046a 0x2d1c0f482c7091a 0x4c01d829901a6 0x1cf2069c0010046) (w 0xcc27b872b086e 0x34c16182ef0272 0xec14c896d0236 0xce00082830002)) (q (w 0xb0c177826f05d9 0xa0c019803b0002 0x4d414b40338002 0x4d4336403b968e) (w 0x4d433840d3895e 0xbcc09c81930076 0x9740618013168e 0xcc13e84190462))) (q (q (w 0x11240aa411b8002 0x8fc683803a82bb 0xee13e841902ba 0x19c209ec13d0c9d) (w 0x7a401d872d198a 0x26fc06181790236 0x9f4118825d04b6 0xee00080330026)) (q (w 0x31dc33d850d0115 0x192a045c66f012e 0xd8c04581411986 0x25e0f480130c7e) (w 0x2e6a045c08b0cfd 0x75c1ab808b198a 0x4c31f8023012e 0x19c2045c0c303d2)))))) (q (q (q (q (q (w 0x22c39680979986 0x8c40bc825d137e 0x9f4168844901fe 0xec31f80010066) (w 0x7da045c1e90026 0x97406181d7026a 0x9f407f823102f2 0x5945a381390c7e)) (q (w 0x22c179803b0026 0xee000803304fa 0x8d423f81d104b5 0x12342ab855307ca) (w 0x22e17681e90026 0x30c0bc80d303ad 0x7a409c825d04b6 0xbbc0b28b4705da))) (q (q (w 0xcc13e803b0026 0x10bc2e640d38002 0x341c4ff8aa90237 0x344436e416984fa) (w 0x8d410f8168831f 0x4cc2ed818e82d3 0x193a0c9cb4715c2 0x1b7c33887591112)) (q (w 0x83c0b484f70326 0x25241b3808b01a6 0xbbc0b28b470272 0x8c019827d0076) (w 0x59410580130002 0x9f401d82ef05da 0x174a011c0010066 0x5e4597885d198a)))) (q (q (q (w 0x96c4fe82ab102e 0xbb40f4821b0077 0x9f401188770586 0x2e52000c0010066) (w 0x163c2aa402389ea 0x1882045c4fb0067 0x185a069c14d028e 0x18520b4c14d02b6)) (q (w 0x18ea0c9c1470282 0x64e0c9861702a6 0xbbc176820502cd 0x6d65ab81308357) (w 0x11436d85470c95 0x359430f41d18196 0x7440fbc6150c4e 0x91e0e2800103a3))) (q (q (w 0x1cac127c18f15ad 0xea123c2c7048e 0x7a410d825d1862 0x14ec5fc403b85da) (w 0x7443a286dd0e8e 0x6ac2bf854d0076 0x7460e28001048e 0x22a123c3190ecd)) (q (w 0x40e8826f85a2 0x1ce20e8c277038a 0x6aa14bc62707b2 0xa8631f827705a2) (w 0x185a0e7c1cf0ced 0x19f21a1c0011592 0x19e460d83430116 0x19b2045c0010356))))) (q (q (q (q (w 0xb44045434387d2 0xa840e8866d04ee 0x40c981c50002 0xf642f6408b838a) (w 0x107c14b837f0c22 0x7a460141d1883a 0x9dc17782ed02c6 0x74214bc08b05a6)) (q (w 0x2a04641801f07f2 0x18fc15e87310e12 0xa5c25684af11f6 0x22c16981c50002) (w 0x74609c8c1c803f 0x7e04582d3003e 0x82c6418ac90cf9 0xbb40b185f106fe))) (q (q (w 0x22c169827705de 0x19b40e280010c2e 0x22c16981d1003e 0x1bcc02286f4803f) (w 0x22e33380d30c42 0x7e0e28001003e 0x18e20e8c27b1415 0x93c3374185830a)) (q (w 0x21a43a5424f8e56 0x2d5c49a4297883a 0x11430a42a18c4e 0x40c284030a92) (w 0x100c39d4185838a 0x10740c283578c96 0x1eb43374185852e 0x189a14bc72b095e)))) (q (q (q (w 0x4d43d680cb095e 0x2d1c0f4829686cf 0x7140008366852f 0xf444bf436783d2) (w 0xd9c30b85f10cda 0x7140008b47052e 0xbb4177813902c6 0x1141ab429784ee)) (q (w 0x2f020fbc41d03ee 0x71400081f71ae6 0x19e42a48bd683ef 0x93a1b3c67f0cda) (w 0x7a431f836703ee 0xbb409c82970356 0x714000827705de 0x6ac0e2803a8357))) (q (q (w 0x18e41e8874a8357 0x6ae13b81aa83ef 0xd1a127cc3504b9 0x2a424d83f71842) (w 0x163c18883ab0012 0x341c23083e101be 0x27f44ff852b088e 0x8fc07f825d137e)) (q (w 0x6ac0e280010462 0x45478184852f 0xa5c0d582cf038a 0x61613b81ab0586) (w 0x40c282cf0325 0x185a0c2c1ab038a 0x17b20acc14b02b2 0x5660ac85f1028e))))))) (q (q (q (q (q (q (w 0x1de20d5c3d10c5d 0x1cc214bc7450a0e 0x189c39c8735124e 0x714000808a868f) (w 0xf8200fc01f030a 0x24426b408b89fa 0xd9e0b18a72830b 0x1b9a1c7c2d1143d)) (q (w 0x1121ecc76f0a7a 0x123461043e9828e 0x10d6013891a87eb 0xf5e67883d70efd) (w 0x24604881850ee9 0x1e7a0c2c1630699 0x14143b4434d82c6 0x142c3be44378a06))) (q (q (w 0x1cdc1bf860e8917 0x1bb40d2877489af 0x15360a38b4a8a37 0x122e21b848b0ed5) (w 0x140e3bb85030ef1 0xe7a2b5c8b10db9 0x1064305439f8892 0x160606d89388aff)) (q (w 0x7a2d2cd3b0db9 0xf443a245c385ae 0xf4436e45c98c66 0x100c35645db8c3e) (w 0x179e28a8cfa8bbf 0x722f9c2450fa5 0x9ec5554185830a 0x186e28388828c0f)))) (q (q (q (w 0x30321b0c50906c1 0x14244554647846e 0x19862b9851e8cbf 0x1472339c4af03a9) (w 0x141429046858ad2 0x1a4e1f682ac8d13 0x22fa28cc55d0a31 0x10ac26e469d894a)) (q (w 0x1b862b9897a8d5b 0x2612199c3330669 0x15d446743358aea 0x1a7629c869c8ebb) (w 0x165a3b0c30f1741 0x31cc33a478584ee 0x1b8c18c86da8f1f 0x1e4e29d85f88f23))) (q (q (w 0x1eae31a853b0c3d 0x1eb639e8a570c55 0x1ece318853d0c3d 0x1b723e1c30109b9) (w 0x50c2f747d192be 0x1f7e4a986168fa7 0x1fb633c813b0cad 0x1f4e3ef813b0fa5)) (q (w 0x8c411f83a90a55 0x2a6c38543a984fe 0x1d0c1e986308fe7 0x200e113800e8ff3) (w 0x1b7636e83cf0dbd 0x1e243b384ab0e69 0x2ae05580de8f13 0x18cc33c893f0cad))))) (q (q (q (q (w 0x62442c899c9017 0x204e69a8742901b 0x1cb2233c46710d5 0x1cea40ac74f0956) (w 0x12ac304481d8956 0x1a452b481f80d2 0x181409e86709053 0x80448c413d82aa)) (q (w 0x1b9a421c013107b 0x1d2a405c7451016 0x18ca426c759079e 0x4ec32747ed8fda) (w 0x21765a5873a90af 0x134242fcb4b0db5 0x9dc3cf486989ce 0x21ae13e82f28f3f))) (q (q (w 0x1db2441c4a70e61 0x53c2f8481d903a 0x53e3e987df0c76 0x16123e9c1ff05d9) (w 0x19b2031c0cf00c6 0xacc33242a18542 0x1f7e29d86e28567 0x223636f853b0ea9)) (q (w 0x1de43a283cf0ea5 0x226629d86ea912b 0x34ec36e489b8efa 0x2286446889b079e) (w 0x28f2451c6dd0dd5 0x14f43fc48a58722 0x1b7a3e8c7d1064e 0x14f43a847f990be)))) (q (q (q (w 0x1112455c6df10bf 0x253c3294445920e 0x76c15448b18cea 0x169e03d85a69177) (w 0x22f606981690ccd 0x56e36a815b0c3d 0x310a45fc271124d 0x200c15548c1835a)) (q (w 0x233608885e49007 0x1cc2125c24b0db5 0x3cc33348cf9696 0x235e0d8895c81e7) (w 0xaba478c15f0245 0xb8a47ac1af044e 0x1c0225ac421096a 0x1b6a47bc6fd0a72))) (q (q (w 0x12d42b348fd8a76 0x55c0a6863a896b 0x53433640f381e6 0x53433a48ff8de6) (w 0xb3440149078df6 0x1f9c0a685d2923b 0x249608885e8923f 0x3a495c07b0d55)) (q (w 0x23d40d7848105fe 0x1aae355860e91eb 0x1b6a401ca531005 0x2bc249cc6e30956) (w 0x2ddc379493b846a 0x220e4418764927b 0x18d24a2cd5f0e95 0x1e424a9c6310a72)))))) (q (q (q (q (q (w 0x1cca3c8cc0f0a6e 0x220e44184a50956 0x1012024c16b0091 0x14f43f5440585f2) (w 0x14dc39d49558bd6 0x26401c8c9092af 0x16c03d8887017a 0xe6101800b1256)) (q (w 0x326a04ccb530db5 0x17cc0d040bd8192 0xfd63d883f48343 0x14b22f9c6a905c5) (w 0x320432f409d813a 0x256665b847e910f 0x1aea4aecc9b0db5 0x12843b746b78d6e))) (q (q (w 0x1a42f7495f9982 0x25a6034861292c3 0x5643158ca30ce1 0x23fe47f872c82b3) (w 0x25ee3a8814d0df9 0xb3c66b49818cee 0x188409d8666930b 0x51430a49958c8a)) (q (w 0x267e1368b0c932f 0x1bf24d1c4f113a9 0x1bea4d4c6f3094e 0x24624d5c6f30956) (w 0x83c46f49b1840a 0x33044af8732937f 0x1cc428986c09387 0x265e09f89969397)))) (q (q (q (w 0x19c24e7c5051689 0x3cc37b864f027e 0x1cb4253875093c3 0x280e101821693fb) (w 0x19e2504c48d14f1 0x1bfa50ac66d06fa 0x1ce250ec5770af6 0x195251bc72d0ae6)) (q (w 0x15cc3a84a3b8a8e 0xa2c00981a500da 0x4e466781589497 0x29460b18cce949b) (w 0x265c30b81510c75 0x88c1554151932a 0x265e0c58ae4932b 0x294e396856d0e75))) (q (q (w 0x3a339c19f0ce5 0x1d43e74a59835a 0x7a41588b5e94bf 0xe543ac4a6985be) (w 0x29a417141b7836e 0x1d5c0a6867c872b 0x1b140a6866294d3 0xd1e1a3872c94df)) (q (w 0x209253ac94d0bed 0x29fe1638a798506 0x1dca477c8ef0e71 0x972542c739094e) (w 0x79a543c21b16f6 0x89c12c800f004e 0x2a5e0138c62951b 0x15b43bb8c830efd))))) (q (q (q (q (w 0x25343074a998aee 0x2a8e0f180129537 0x1f0a216c2850859 0x68433147c38606) (w 0xc641ba41a19932 0x1b04075866c954b 0x15744c44aab8e56 0x78469981e2955b)) (q (w 0x2afe66c86029567 0x1082120c2410a59 0x50c09a4ac98aba 0x26740094ad180d2) (w 0x2b6416f826303d2 0x2f0c2964ad585c2 0x6c42184ad784f6 0x96c06e8b0f16e6))) (q (q (w 0x4c0c488471622 0x1b3c390873700ea 0x196256cc04d1992 0x5340a087010892) (w 0x2b62570c1350eaa 0xefc33d8ae100c2 0x33243678bc50502 0x53409a43bf8f72)) (q (w 0x1340c48ad68f73 0x1ea409c842895b3 0x1c844ce8b5505ca 0x1d542ae85c30026) (w 0x3324367870104fe 0x4a570c3c9009a 0x1d542ae85c315b2 0x2b8466486cf0e02)))) (q (q (q (w 0x26740264ad9853a 0x80414e827f15c3 0x170c0098ad90eee 0x1b3c2ae87210e02) (w 0x19ea56cc7551992 0xdf43cc4ae3935a 0x332457086ce95cb 0x2f9c32c4ae18e42)) (q (w 0x281c2ac877e95db 0x8d43748bd707f2 0x86c3bb847501fe 0x2114228845d0862) (w 0x96c587802f152e 0x1b3c390804d0312 0x53457081e91992 0x1cdc3aa8ad90cf6))) (q (q (w 0x16c120812a8ab3 0xac408c80f70cb2 0x183c1fc82e10262 0xf243dc806917ae) (w 0x2b840f4855d15ca 0x1d5456c867b029a 0x16e06185590e6e 0x80c307806915c5)) (q (w 0x2b8439b805b0eee 0x1d5456c867b029a 0x16c588804c80b7 0x1b3c13d8cc90d9e) (w 0x341a02dc29d1992 0x37a08cc27b1786 0x19ea120c0030012 0x2b643aa8559829a))))))))) (q (q (q (q (q (q (q (q (w 0xe9405085b68f73 0x1acc06188548b6f 0x1ee63dc867b00b6 0x702422c2ad0dd1) (w 0x26c021801b032e 0x4d409981d703aa 0x70656487548087 0x160c07d826b0581)) (q (w 0x2d3404d855d1a06 0xa3c42241d58b0e 0x75400d81d9033e 0xb7c1588adf15ba) (w 0x157434a871f0ebe 0x7041bd80750aca 0x2b640f581f10eaa 0x16c3598b4d01ee))) (q (q (w 0x338428c401b8e6e 0x131410b8d4a83ab 0x1c8421b81d50efe 0x2b643aa871f0ebe) (w 0x9cc06381c883ab 0x16fc2d783a103aa 0x1d7c56f85870b22 0x1b3c2b286950e3e)) (q (w 0x7c40f487b91992 0x26c02d86b303d6 0x26e56c82d904c6 0x6a063c0010c69) (w 0x135c1bb8b4d0136 0xdec02d86b300ea 0x1d540e0873706f2 0x16c35980750266)))) (q (q (q (w 0x10c170401b8e6e 0x1a5438f875f05c6 0x1d456c85650aba 0x6c39b805b0d66) (w 0xefc3a3401b8cf6 0x2ffa00dc01b0087 0xdf439b405b8806 0x6c3bb87550382)) (q (w 0x1d5456c85590086 0x11fa021c5670037 0x9a4367409b86b2 0x15600480548383) (w 0x1cda0e4ca190ef9 0x13fc2a841d592ce 0xf3c243877c83e3 0x85e3aa83c9178a))) (q (q (w 0x9ae2b98a990ef9 0x9ce4c5887b0cb1 0xa3e0d78755178a 0x1ac0d7855b04e5) (w 0x14b2139ccf10a82 0xf3c3be82811296 0x9cc3a381af0792 0x33c40358747051e)) (q (w 0x2dea139c55b0a82 0x22cc380428f835e 0xab43d0899d0562 0x178c46b8113085e) (w 0x1c8414787a710ee 0x16fa160c1af0ab6 0xc5c496840107fa 0x196416086350196))))) (q (q (q (q (w 0x2b9c2cc87470cf6 0x1dfc00d871f0ebe 0x6bc235828b04e6 0xb0610d8b8e84e7) (w 0x96c15583e71a39 0xb040ed821b01fe 0x18d40c98a5685b3 0x178c08880db123a)) (q (w 0x7941308061004e 0x1d5433d87470e42 0x178c08887b0877f 0xb6410d83bf030e) (w 0x3e2160c2c1035a 0x18d432c870116aa 0x51c0a0814d0296 0x1cdc33d875504e6))) (q (q (w 0x1c0207cc2c107ae 0x5040a6865914d6 0x2a0467542738272 0x70c2078755042e) (w 0x1d5413987470e6e 0x9ce07c806b0cf6 0x9e413d81c90c69 0x16044b986348393)) (q (w 0x169c0e488850bc6 0x1c0442988e90c1e 0x1d1c39b81c30302 0x196407e806b0eaa) (w 0x3e433d86e904e6 0x299c4748b548393 0xfe4207865901fa 0x1e6422c8b5484e7)))) (q (q (q (w 0x9cc540877706fa 0x19ec3aa81c9042e 0x70c03587370e8e 0x98207cc0f90dd2) (w 0x89c63341c98436 0x50e0a1862084c3 0x3a139ca9701bd 0xf445a542c18222)) (q (w 0xefe0c4845085b3 0x276a22cc01f0ded 0x29743f14519831a 0x1e2c2964559906e) (w 0x161e11f823711ca 0xf822ccc7fd0aa1 0x161c41b45af8002 0x15662ac86f10fc6))) (q (q (w 0x28742ac8b3b1425 0x1f8c41b86f10dee 0x1f8c38885988ab3 0x15ec2bc87531676) (w 0x20dc27d88370ab2 0x161c2a945998fc6 0x1c443f188371972 0x15662cc85590af6)) (q (w 0x1f822c3c711141d 0xf9c32782ab1ad6 0x9ec2aa86c5081e 0x18ac0a28237045e) (w 0x15e43a984930b0e 0x1bdc41b87e30ab2 0x2d6c49a45999972 0x155452d82d50fc2)))))) (q (q (q (q (q (w 0x32e439e85990b1e 0x161c3158671028a 0x15642bc87530926 0x161e37b88370fc6) (w 0x19141558d6b0da9 0x161c2bd840f07ce 0x34c37a87e30aaa 0x9ec35d8287045e)) (q (w 0x8dc2c3857b106e 0x161c2bd86671972 0x16fe07e89728b33 0xb5436a86450cce) (w 0x18842c7855514b6 0x16642968aa90dea 0x1bc424988371972 0x15ec3f18559143a))) (q (q (w 0x13ec4a045598b0e 0x13ec1d6852c8b0f 0x1a5652d801c8b33 0x213a3afc3390a55) (w 0x1aa435b478b88ba 0x1ee60a280448d6f 0x326a3f0c0a90fcd 0x1e7438c47e384ce)) (q (w 0x117442789e2906f 0x21562468a44908b 0x159a43dc4fb13a9 0xe6c1dd491d8ab2) (w 0x2e7211ec23d001e 0x15423cec48d0f3a 0x21022a8c5291772 0x159a496c70910aa)))) (q (q (q (w 0x156443d81d11396 0x10bc27685509283 0x220c24687090aa3 0x14c24e5c87b1282) (w 0x1c2442a83ad08c6 0x220c4e584fb091a 0x74a42ac87b1282 0x1b6c0d786a51902)) (q (w 0x67c504853b03d2 0x2cfc468892d0e6e 0x1c2424685510ac6 0x74e42a887b03a2) (w 0x13ec2a8cb7b0a59 0xe560d783948d4b 0xcae4f1832b0895 0x1e220e6c1cd0de5))) (q (q (w 0x289a42ac9c30856 0x1e560a282df0f2a 0x21ee11f823109c1 0x2942414c8290c29) (w 0x524099492d858a 0x97c558852e9283 0x276e520872a9397 0x12fe25f844703c1)) (q (w 0x278e3378abf0265 0x281e3ed892919d9 0xb7637a82dd0e79 0x19bc32681410e79) (w 0x43c4484185830a 0x1cf40a3866e941f 0xb0c17782830c52 0x61616e81850272))))) (q (q (q (q (w 0x180c39e814b0cdd 0x1840994185830a 0x49c6598be485bb 0x5416481851122) (w 0x61401a89330176 0x333c2ac866f0e7a 0x30c00a82c902be 0x284c4948bd49427)) (q (w 0x24a600a82c90e1a 0x281c01a8a0f01d9 0x57c49780bb1252 0xd600080150592) (w 0x3b63a185150d95 0x18a2358c2370d61 0xac44ca4929806a 0x934499492f85c2))) (q (q (w 0x6142ae82e3125e 0x1b0c66480150cde 0x12145da874a849b 0xa1455e44858906) (w 0x281e0d08b4c925f 0x283e1618d4d1329 0x543618cc90f82 0x3a126c24d0dea)) (q (w 0x88c35880b1102e 0x7f4301899709e2 0x1bd412681e90e1a 0x1f043618cc9141e) (w 0x2cc2058c0150112 0xd644f589a30756 0x205e3868bb1128e 0x111c5e3839d001d)))) (q (q (q (w 0x2c438689eb15fa 0x1d140fe8603132e 0x332450786f5102e 0x7a400a87c10d86) (w 0x1caa058c089049a 0x7f60d08185169a 0x88c41786b11305 0x283e1618aae902f)) (q (w 0x179c40b81f50dea 0x7a4058801315fa 0x1f046648513049a 0x11ba058c6c3002a) (w 0x2e540cf874b0a6a 0x88c27884b10552 0x1d0c24284270846 0x93600a8afd0856))) (q (q (w 0xb2c2ac8a0d0e95 0x10ac3a1824d0586 0x2c400a8afd084e 0x109e0d7896a849b) (w 0x159a237c577136d 0x1d242b884858162 0x1d0c29a849d049a 0xb1c01145e78e96)) (q (w 0x13943304817802a 0x12c440b85e6941b 0x278e07b89e2902f 0x61445b84b10045) (w 0x1bd42f387490ae2 0x93612688170fee 0x12a415583f109c5 0x205e21585e78446))))))) (q (q (q (q (q (q (w 0x2c6a126c015049a 0x22de37a8559030a 0x1382509c5e70029 0x88c4a58ac507e2) (w 0x284c2198015035e 0x2dac562424d849a 0x2876697866e9427 0x2fda513caa90b35)) (q (w 0x106c3264a45830a 0x61409a81a112da 0x2afc30180150cde 0x82c5d4441b8d4e) (w 0x54258841b0e96 0x2e1c0b281fc8837 0x19bc35380150836 0x193413389288837))) (q (q (w 0x1cf4000858c9253 0x106c37a81f50d86 0x291435341f58d4e 0x4d220dc1f504c6) (w 0xa0c0d0818503da 0x19bc20d86f503ea 0x614503866e83db 0x7b4126874683eb)) (q (w 0x12441a0881a849b 0x106c55486a48837 0x159c14a841b835e 0x7b4058870d0942) (w 0x18a43fb84c90ab2 0x5437a86c304ce 0x1d0c14a8ce48b1b 0x16362c6872a8d4b)))) (q (q (q (w 0x2c42c6894513b5 0x163612684c90ab2 0x276e09980610f45 0x1a940c2870d0729) (w 0x1bd412684c90b1a 0x540f680b10ab2 0x14e424e84848b1b 0x15dc39e46a58e86)) (q (w 0x19ba126c24d0d4a 0x349433746a58266 0x180c3da80f7030a 0x1c340d78b5f03fe) (w 0x540f6824d0586 0x8d45ca41ed8b1a 0x16360c2875c849b 0x159a468c1af11a1))) (q (q (w 0x6a44688a07852a 0x29162b9873c8353 0x23443a180b10351 0x291400a81ed0e8a) (w 0x2c4508872a8353 0x204c2b34a118e86 0x156452ec0b11027 0x299e0f687451906)) (q (w 0xa1c19683b107c1 0x1a5427d852b13aa 0x320c533845d0896 0x234414a81a90e92) (w 0x6a60f68745002a 0x11743868aa713a9 0x2634530432d8e92 0x112e3a4870d0a4a))))) (q (q (q (q (w 0x8fc11a88bb0535 0x1c3400a832d0896 0x1d2422e844d0352 0x1bd2196c1ed0e8a) (w 0x7a4225c2011636 0x7b43a28185098e 0xb0c3fb8684889b 0x5422984bb16be)) (q (w 0x7b43a280b10e1a 0xcac22646858a2e 0x6bc23e86850e1a 0x11362b48517002a) (w 0x7a4100875d0de9 0x7b43a286c3030a 0x1bd43fb887e8d0b 0x284234ac517030a))) (q (q (w 0xcb42b48c23089a 0xcb60d489450e96 0x15a40d7889d16dd 0x2aca226c2010e96) (w 0x177c39e475d8402 0xbb415882c50c9a 0x8043ae844d04c6 0x7b43a280150162)) (q (w 0x6bc52e444d8e96 0x2acc3a58569002a 0x177c0f4858c8bbf 0x1d1c361844d0dea) (w 0x113619681a9128a 0x12ec29885e10e79 0xd4c23e8b7b1296 0x204c0d781e90e1a)))) (q (q (q (w 0x14c63a4874506a7 0x163655981af1025 0x1b0c2ac86f50a62 0x25140f680150162) (w 0x14c6226832d0352 0x14c42efc201141d 0x1d1400a844d0e92 0x177c00a444d83da)) (q (w 0x52298c1ed0e8a 0x14c42ac80b10b1a 0xd4c3a584e70e92 0x1d2429885590dea) (w 0x2514196844d09ce 0x5436181a90e96 0x1d1c0f687450162 0xcb634287488353))) (q (q (w 0xd4e5af82311425 0x252c683870d065a 0x7b43a2842f16f6 0x540d48431035e) (w 0x11041038a088353 0x13ec3fb8a21173a 0x1bd42ac81850e1a 0x12342a98557076e)) (q (w 0x5416581ed0e8a 0xede21881a9065b 0x1ec408e800102cd 0xbbc5d48235040a) (w 0xb1c5188c93075a 0x6a400a848d076e 0xede0f687450862 0x1d240008d0f0c51)))))) (q (q (q (q (q (w 0x27cc3a48c230ad2 0x1d140d480b10d86 0xedc3a5842f03da 0x83c4d08748889b) (w 0x2dec154894b1a0e 0x7b43a280b108ea 0x10c421784230e8e 0x14c600a83b7128a)) (q (w 0x18a4547826d0cc1 0x1cf4201864d0892 0x15a439e841f0a2e 0xddc3a581851846) (w 0xa4427e85ae8aaf 0x1174199828518f6 0x14c422685570e92 0x1d140d480b10d86))) (q (q (w 0xb0c1db842f03da 0x9a44a1444d802a 0xd419a86028a63 0x1cf433089fb0aaf) (w 0x6a435380b1030a 0x113437a86c304d2 0x16c32683b71846 0x1bd44a2874b0e7a)) (q (w 0x16e1db8c23089a 0x2ec414d847516f5 0x7b43a2870d08ba 0xedc00a8431085e) (w 0x163622681a9040e 0x180c2c683350e91 0x6a435386c3030a 0x1d2219ac44d0dea)))) (q (q (q (w 0xafc494405b80b6 0x1b0c0c282e105c6 0x15641db874b057f 0xcd619a844d0dea) (w 0x8ec39e8a9513a9 0x7a4263829b06ee 0x156402d845d066a 0x1c3421783b7089a)) (q (w 0x16e0f68745030a 0xfd219ac18513c5 0x239464983ed046a 0x2514246847b065a) (w 0x16c0d481ed0e8a 0x12bc0588567002a 0x281c0d486a70e56 0x1a9c39584af0162))) (q (q (w 0x15b439e405b8352 0x22442468a048353 0x1d22196c3ad16f6 0x6a43a58c83148a) (w 0x16c2ac81ed0e8a 0x7f60fe866e80b7 0x13821dbca8f17e5 0x1ec447983eb87d6)) (q (w 0xfd611183ed89ea 0x155411183eb1329 0x113626c83f687d7 0x5402d84f507d5) (w 0x339a1f5c0150596 0x61443f447b8a6a 0xb2432686f50e96 0xf244c5873c89b3))))) (q (q (q (q (w 0x136413187f70a5a 0x6a40c282c90c9a 0xb0c00a83eb0e96 0x11ec35344d9802a) (w 0x11ee23d87428b1b 0x21b226cc23f09b1 0xbb433782830342 0x177e26c8015030a)) (q (w 0x17861f586950e95 0x6142f085570c99 0x8622abc6f50d86 0x16ac09888df013e) (w 0x1cfc64c85f315ba 0xa2c36181850d1a 0x6a402d84c90162 0x1bd400a83eb0e96))) (q (q (w 0x27e33786290fee 0xfac3a581a90909 0x1d242ab809e8433 0x79403086a4813f) (w 0x3dc23385e7088e 0x4c5af8995035e 0x61438685df013e 0x7b43a283eb00b6)) (q (w 0x9204fc4d9002a 0x16c05884f10d6a 0x1b0c0bf84ad08a6 0x11ec0f6809f105e) (w 0xfac3a581a90162 0x16cc2198afc88f7 0x27c22e847b0026 0x16c0f687450e1a)))) (q (q (q (w 0x10ca04fc4d9002a 0x88c57e82a9035e 0x12b435a8afc88f7 0x20bc23d86a702fe) (w 0x16c05886c308ba 0x1d1426c8453002a 0x12b43d2447b83da 0x121440b8740890b)) (q (w 0x88c1548983033e 0x5402d86c3038a 0x136604f81e909b2 0x11ec26c844b0025) (w 0x6a40c2809f03d2 0x7b43a283eb0e96 0x26546a688b6813f 0x7b43a2820103d2))) (q (q (w 0x614476801500b6 0x7a41f5874b0352 0x7b43a282010dea 0x1d2c0d4858d0897) (w 0x11ee3a180b107d6 0x13663a0842b1521 0x88c154819f090a 0x5402d86c30586)) (q (w 0x112c35381e9013e 0x136402d455788f6 0x11ee23d844b013e 0x7a4154819f0909) (w 0x1d2c0d4818511da 0x541f586f503d2 0x1a9c361847b0aae 0x5402d82230896)))))))) (q (q (q (q (q (q (w 0x206415f8abe8897 0x1b0c1f5874b0352 0x7640238370857f 0x86429a8133026a) (w 0x287426383770cde 0x1a3415f81eb0e56 0x5414581850e16 0xfac3a581ed0e8a)) (q (w 0x5fc256844b013e 0x10640d040478d86 0x94412b826303d7 0x7b43a280b10d86) (w 0x98c16282ec8433 0x107c20182510c9a 0x6a40bf8377030a 0x11c37a873d098e))) (q (q (w 0xfac3a580b1041e 0x27c00a81ed0e8a 0x7f2023c6c30896 0x2afc0eb4035806a) (w 0x12b401a860303e6 0x2c0201ac6c302fe 0x98c3fb852f0792 0xd4326840310fe)) (q (w 0xfac3a581850dea 0x2d343374035813e 0x1d120ebc1850492 0x7d20f5c1ed03d6) (w 0x75c12a81eb0506 0x5fc05882190e56 0xcd44f640b18d86 0xddc20f84030c9a)))) (q (q (q (w 0x61401a80b1098e 0x1d141f5874b0352 0x112c04f801503da 0xcaa01ac0470e7a) (w 0x131c3868b6f0856 0x27c22580350e82 0x7b43a2805b07d6 0xe344c98ab2806b)) (q (w 0x27c5b781af098e 0x1d14225805b07d6 0x5401a86a703da 0x78c02a807e808f) (w 0x1cf44d783f680ab 0x1f24465805309b6 0x6a40c28055158a 0x11c26383770e96))) (q (q (w 0x6bc0f081e30052 0x16c1f5809f16de 0x112c0f687450e1a 0x5600a80350d4e) (w 0xd61e583cd0b81 0x1b4a023c56d1315 0xb5c48e40559906 0x27e0bc891080b7)) (q (w 0x18cc37f892d0001 0x51c0a6860d0cae 0x2c63a9814b0282 0x17920d4c13f11a5) (w 0x1c744018aff0226 0x6b446641d7830e 0x86c63e41d783ae 0x61c38e880283d7))))) (q (q (q (q (w 0x42c2f241ed83d6 0x7ac0eb4107820e 0x31aa085c18703da 0x42c0e441d79876) (w 0x79c03d820c8217 0x264444841c9978e 0x1bfc3a28679028a 0x7ae13c863304ee)) (q (w 0x4fc09841ed84b6 0x195c16186790dfe 0x3dc0f68187020e 0x86c08580c3055e) (w 0x79c0278a8c820f 0x41c15482ad04b2 0x159a083c10b0e3a 0x7ac636813f8872))) (q (q (w 0x41c2ac82a3035e 0x2794219893683db 0x6b40d789e90312 0x140c16181ec83e7) (w 0x7ac0f987770a72 0x41c0d7876f0216 0x7d60f58c5e83db 0x10e42f281d71239)) (q (w 0x7b40fa8189030e 0x1ddc29c8503035a 0x1dbc08581eb03e6 0x1792083c107035e) (w 0x42c62781f304c2 0x270c6ad81ed83d6 0x98454b85e483fb 0x7f210cc10b035e)))) (q (q (q (w 0x1d1428682190ab2 0x75a0f6c1ed0eee 0x179412d8499047e 0x41c085871d161e) (w 0xb462f41d783d6 0x7b40f5810b03ae 0x7d44a584988217 0x7ac083810b035a)) (q (w 0x42e06986f6820f 0x25920ebc27710e9 0x2e3410541eb87a6 0x216c0e941ed9232) (w 0x103c576875483a7 0x1df4554829083eb 0x98c13382690c6a 0x1df20fec2e30e42))) (q (q (w 0x3f432c420b88e2 0x92625083708433 0x3c2128c23b05dd 0x2d2c3734037806e) (w 0xafe229836084c3 0x315219ac94b0aa9 0x99c46f436181ba 0x112e26583c287d7)) (q (w 0x11ee2ad84cd1365 0x1cb2242c00101bd 0x1eb4338449992ce 0x19e42bb8670899b) (w 0x19c40a2810a89b3 0x18e2085c8bd0c56 0x51633f874b008a 0x18d226dcd450ce1)))))) (q (q (q (q (q (w 0x6a281c6390a66 0xd4404d45578a1a 0xd4618885ae8137 0x19e22c6c5c90ea5) (w 0x2d4437b45ab9832 0x2dfc1c087528b93 0x177e6a081668703 0x19c426d80cb0e79)) (q (w 0x75c161803a8bc3 0x70c09f403b84ee 0x76c21b842f08fa 0x8d412d8c6d104a) (w 0x15cc27a83ad0302 0x137209fc03b0aa6 0xb4409f41d787c6 0x4e42b98caa827f))) (q (q (w 0x20943c2818103fe 0x96c49d83f905a2 0xc2462e45f384ee 0x2422301c30305fe) (w 0x2a405182430a9e 0x8742c0825d02ce 0x10dc04a4685801e 0x15cc24884390046)) (q (w 0x9dc41285f30312 0x25609f803b05a2 0x155427a842f11ad 0x47c0728166886f) (w 0x97421b854f0486 0x24ec1fc8caa81cb 0x15cc04a849701ca 0x180c34281890272)))) (q (q (q (w 0x17cc0c3882503b6 0x1e1413b818103fe 0xeda04ac13f05a2 0x26dc30840e596fe) (w 0x20940ff88730ef2 0x1e1413b81810272 0x28fc12e411f812a 0x1e1408f83f91276)) (q (w 0x3f404a82d104ee 0x184433e8d090cb6 0x4e441281ff0ef2 0xb443c282770302) (w 0x25601d80950dd6 0x5043a4893f0c6d 0x594435411f8cfa 0x253430881ff023e))) (q (q (w 0x1ce433e80fd0282 0x1844547897e823f 0x1e7c09c816302c2 0x1bac39c811f0cb6) (w 0x47e04a84f70076 0x9f417981ff02a9 0x269a09fc1930272 0x131450a4155843e)) (q (w 0x10c4674427d86ee 0x31b456b8915043e 0x18121dbc2770312 0x19c409c80c30932) (w 0x58c4a7864e886f 0x1b7c09c8671086e 0x273a21bc0c30076 0x2e7c3a78757093e))))) (q (q (q (q (w 0x1d643a9823f05ca 0x1e1442182f305de 0x9dc01d86df038a 0x127c41a8a4e8933) (w 0x1d4c60a875510de 0x66c11a821f0e9e 0x126421b825d1622 0x10de01d86df04ee)) (q (w 0x25ac21c848b0acd 0x25443981db00d6 0x87c60a8bd3085e 0x2c440cd82350462) (w 0x10dc01d825f04ba 0x1e242b3443984ee 0x1cc224cc7b70917 0x14dc3b645f392ce))) (q (q (w 0x10a430946038dc6 0x10a2342c84d0ef6 0x14dc37385f91146 0x47c43984990d0a) (w 0x80421b803b012a 0x39c2be449983fe 0x266c481892f0732 0x1a1601d806b0afb)) (q (w 0x6dc2be886f0915 0x10e424c86850402 0x39c019448b8272 0x19d2019c1d109f6) (w 0xcc24586090be6 0x9dc17481ff0932 0xce09c84390186 0x74601d88b10dc5)))) (q (q (w 0xf3c4c481b50cd9 0x19bc0c78130836b 0x1eec09c81b5031f 0x74421b803b023e) (w 0x30c01982ed059e 0x6d613b81390872 0x21bc0c789890541 0x39c1f083ab10f6)) (q (w 0x2e7c4ff84630792 0xec0e881b50d62 0xb3c09c84390186 0x9dc01982ed047e) (w 0x67 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(9,1425454),(10,1491030),(13,16241320050),(14,12886425686),(15,824229107063062575),(17,1139544312495554748),(18,9187577560622870315190),(24,119309226336310),(25,1035934029449650337),(26,123314123386405015691821122),(27,65289410679054060817121415),(28,596739995343826685928989139083),(29,12953542839),(30,102265051545696),(33,1089941486756053102),(34,3210089279036695240729),(35,563003285641101341),(36,544755279586764154399802687632),(38,16242229367),(40,106115422748825),(42,9187564022332639903798),(43,15906463915),(45,67078129041473),(49,1115169304938632429110081844723050369817632774),(51,211686776753012753),(53,138554706968699),(54,9150639005139001606187),(59,7084126252135101612096),(60,1582191371073917348503010435743750),(65,1135039059975954544),(68,15436529783),(69,1121531011953918104),(72,138554170097787),(73,8633945489401927565418),(74,9335169500119775436897),(75,4058716085214259830822),(76,6862751788258690465824),(77,129206643695786),(78,1121530463943147736),(79,8596934904364990783558),(85,98416492470406),(88,1080966722422579231),(89,138550948356126),(91,3813548606111209387693410556813338),(94,4243016880121228550169),(99,133052584837144),(103,123314123386407213708361757),(105,864774697848676383),(108,7301964598591474088643648282755110),(112,9297996768450533654542),(114,74962255937888705735041056),(116,56826413405859704702500895),(117,391843957598208031),(118,128655075237994),(121,105563586043937),(122,58639839069355527435075730),(124,1089971726882660466),(127,12685074598),(130,1135007169910759478),(131,1080966727188471920),(133,12886147105),(138,138554169581598),(140,1121528813870047398),(141,1090003616747274445),(143,9150454355905079083105),(144,4538191809097368862745),(146,864793391291850816),(148,14832591033),(158,10470162465),(159,7121267467401432932385),(161,7084234306634415071249),(162,9297843628467997237280),(167,85772108693537),(168,105563586494497),(170,133602944950422),(172,10201727009),(173,7084387477404552478753),(174,869278850386501665),(180,83569393803297),(182,10847144907794660253702),(184,34456821090471478885957638),(185,562985691508981786),(186,1139543212648169648),(187,55617339760076063580045335),(192,139101174423728),(193,194620672491619),(194,704545),(200,806192165813674015),(201,85772108308513),(204,495447091603677254),(205,132504104624303),(208,12215058455),(211,264949393987743655112111964166),(212,4722659249284775665693),(213,8486186877131357364311),(217,9335137998012866322615),(219,16913399937),(223,76171514199764862173118640),(224,8929043853335708835897),(225,133056611958907),(227,76473745668180420343644348),(228,8855301942727717208203),(229,3288653839),(230,1116998272918601785),(231,133056611442718),(233,626472924403062531368724987982),(234,8928737559627209818129),(235,134156727894237),(245,4464643538427195088921),(246,9335133471323024785552),(247,128655343706190),(248,139104060408021),(249,73449143452635238231269527),(250,76473487310115164897370160),(251,1134990677303369817),(252,1044962121707233446),(253,1058442130236776587),(254,40214035505198143297438296917330493472),(260,4353823444802960932895),(261,614091404220515230380355674144),(264,133605830877331),(267,1139543754282836055),(268,8928926755893415239707),(278,1139547611030438076),(286,604181238061297191983850274950),(288,10201784459),(291,8855473044873370263623),(292,508950743660183566),(293,133053390217294),(294,1139542662825083059),(295,828762948696735890),(296,134703127953568),(304,72542411802570718104207392),(309,1089977221353717857),(311,1139547607875911832),(313,6752296554381175873682),(318,1062946275592904734),(326,299617156619206834268322324511),(327,129205167136943),(328,1121528813870317752),(330,133056611442774),(331,136355548946544),(332,106115422691473),(333,76171514199765411928932528),(334,16644980855),(336,6862891440530545819680),(345,133053390217246),(350,139104126623791),(351,8596727727235715833911),(352,873801142450077830),(364,4169401057656271274009),(365,138550679928951),(366,78617229123610),(370,8523265060698026549423),(386,14794739153262386675778),(395,4353868498393367126038),(398,1139547611231772903),(399,623996741576275788082822668318),(400,13423403142),(401,133603280773290),(403,1117021362931589240),(404,8295777898883607280199393268129810),(405,1044962122311278786),(406,1139543209426755758),(407,127008761258150),(408,1121530463943221474),(409,16711819465),(410,1139531664621789354),(411,69520318709038622393761814),(413,136905506881689),(415,1486246156249423882),(417,8855013669465107988510),(419,9150666050924544901176),(422,106115221397649),(424,119310770569390),(425,8670843515787348926634),(426,12886081569),(427,1134992874514653262),(429,1085496716571312273),(431,128655343706142),(432,824242854582894678),(433,138548935098401),(435,1085473625686122641),(448,16107307089),(452,297135834935421602510680637464),(455,1139547611231649985),(458,581890458266250522592830488608),(459,1522279351851835410),(463,7121132342366221639711),(468,9187564022333110149297),(470,16980476089),(471,133605831123122),(475,594281042292928011974086869131),(479,1040455772025577647),(490,102816619372694),(491,138554707361915),(492,1080992565912625264),(500,3579060206901097914393),(501,4353724365611158724633),(502,1139544309341053106),(506,139104529948859),(514,37480390175748646505087004),(515,139104530301141),(516,9335043381186522202265),(520,76473450376141908490027165),(521,3800425643785434095647),(522,12550750362),(523,8855491099955487432747),(524,1085473625417654417),(525,76473745627626580267622553),(531,9298240006267967332527),(532,508960090112655377),(534,136903694917825),(535,16242229475),(536,16242262243),(537,15705358563),(538,8965959893569615552647),(539,106115154436192),(540,106115154436246),(544,1085484072456175761),(545,299617156988200271334299263014),(546,453131393450611783193021956147),(548,12953297049),(549,37178822911735626803634198),(550,76473524199148099456163994),(555,102158585702496302587871302),(556,864791742359535663),(557,1139544862251368641),(563,9298276038364058402992),(566,436896998114123801),(567,508960090381090833),(568,4722911454162711928864),(573,37178933583177474428526617),(578,95667646251142),(579,139104932790425),(586,1053944579600900150),(588,74961887187676260501676064),(593,1139547611231764673),(596,16309305533),(601,120959836307539),(602,2596450522304480526742089292513312),(603,1121528814071783651),(604,139104932995102),(607,72846377854976078946623658),(614,83569326424078),(615,35667628734704399327617046),(619,1089950282312065105),(620,16107184158),(621,52779712512022),(628,1121529913583386807),(629,563003285641371677),(633,76168082668461356982403104),(635,16913465473),(640,16443097184),(641,1135040157205880856),(652,1040455771018903687),(653,9298212957725321977899),(659,55009666959184380121309201),(664,544971293066715168),(671,15053101678128404447290),(674,4722929499351238410332),(675,436881601528569878),(676,702630267856855070),(678,4169401058206027079705),(680,1121530462130888874),(683,16241320023),(684,1572993),(693,128655343706198),(695,833234654902837280),(703,72846414577303797266989072),(704,101167351931027),(705,14942159955973048975366),(706,15089733908562725388294),(707,139104932823256),(708,1134992876326101023),(709,133056611369071),(710,131951596798041),(711,1121530462466408600),(712,1769969632091111458),(713,563014832191529019),(714,72542264228618128427761696),(715,139101174431904),(716,139104932954328),(717,1139547611231617208),(718,842269899086766219),(719,9335174029561080250551),(720,1139543212648243401),(722,133053390217302),(723,1058442681200550027),(724,120960373571611),(725,1080912294382403614),(726,95791751149925690718725642140754914406671992578195462),(727,119311240331438),(729,8670843516337842946223),(730,124804368777350),(731,16617236416925606785221221818539524102),(732,3187043),(733,70376462573671),(734,9335137998562622144688),(735,3579060195904907878425),(736,15052993570294320398402),(737,869295341987176495),(739,19608425380136932850978873927885439042),(740,864776898751496253),(742,132506923581645),(743,80273610948643),(744,130307833077937),(745,80273610948638),(746,16443203738),(747,139104530219191),(749,837753100084912186),(750,1035908187906162790),(751,1139513520867704976),(752,52779712512025),(753,1089951383434608754),(754,1080944184179867760),(755,16309305531),(756,1116972981198831736),(757,1053922586415644778),(762,76473745654662473696542925),(769,1135033562417815654),(771,136904768413846),(781,4722911482202070384665),(799,16107036719),(803,12685074582),(804,1085497268072161446),(815,544983387358937113),(816,4464643554371925901368),(825,770158970211262478),(832,1139547061341741273),(836,4722911475606074622008),(841,995407130697097386),(846,517972787932512298),(849,1094478076094660755),(852,1116992773347090489),(853,73148904205551995882192912),(854,1099011915513651410),(855,1139544312159985847),(856,16712007869),(859,1116998272919207993),(878,102262702284858),(880,544988886527975456),(943,1121530462198112440),(944,14295900304),(961,783705507583754289),(962,139101174423712),(963,508960089509019718),(964,16108011631),(965,136905372786883),(966,1139516821147631786),(967,126449676247070),(968,9298194943326745714759),(969,837748703783444496),(970,463043376614463405585659584537),(971,1094503917638443206),(972,436897547735801887),(973,391845605254864921),(974,1139543212648104124),(975,106115154313373),(976,1139516821147566234),(977,1058448728514674830),(979,828762948495417479),(980,1121502422705299616),(981,1089973374606598168),(983,1058439924568932382),(984,139100771729562),(985,1053944577587634200),(986,1058449279075868826),(988,3210089288933306523673),(989,16644882551),(990,1012658830855501810954313785350),(991,136351656632407),(992,16644489335),(993,16376553667),(994,134705946517679),(995,4722911471756710117408),(996,8965991420966902775942),(997,4464643526331560509462),(998,247715573772001294),(999,436879402505281550),(1000,9150639005137525235801),(1001,869298094524981393),(1002,1139547611231568050),(1003,1139543212648317130),(1004,1121530463808848073),(1005,80273610948694),(1006,106663165255814),(1007,1035930177131929702),(1008,7084247865269100265536),(1009,4243043903368260165654),(1010,1134987379708313724),(1011,864771402066083904),(1012,80273610948704),(1013,837749804301860922),(1014,1080949682677350433),(1015,138555109113975),(1016,105565331054656),(1017,7919394838),(1018,819735405792378934),(1020,837731659003936800),(1021,1040432131183337622),(1022,139103053611202),(1023,136351656386614),(1024,1116998272918749241),(1026,16643973216),(1027,1094503914618151051),(1028,14315123807345938333762),(1029,8855274910683384119328),(1030,1040432681274704047),(1031,136351656632350),(1032,16107036702),(1034,15435948128),(1037,1062978718233223343),(1038,138553901154415),(1039,8486150853280932290575),(1040,136351656632416),(1041,133053792837696),(1042,1085473625686343855),(1043,1139547611231699122),(1044,386283234648273272467456491537),(1045,9298280537558256320614),(1046,1139547611231748312),(1048,1121502422369714342),(1049,16644055070),(1051,15839289450),(1052,136351656714294),(1053,1121529913046376658),(1054,132504104591520),(1055,1094478076094898330),(1056,133056611442766),(1057,132504104468526),(1058,1121528813870399688),(1059,1040432130981970062),(1060,15435948062),(1061,15704383518),(1062,138546787590233),(1063,15571148995),(1064,576529479699947630),(1065,8929061886975671803965),(1066,133606770761839),(1067,702614320642777113),(1068,15503745190),(1069,9335137998014409965762),(1070,9297717521632325206048),(1071,128651115626555),(1072,15435948118),(1073,80273610948686),(1074,7563885732483294199948),(1075,136354877939814),(1076,37783433413511580656353330),(1080,1035930179346415643),(1081,16644964481),(1083,842274297670213779),(1084,132505715417264),(1085,16309174461),(1086,4612231017210057261081),(1088,396364600662482975),(1089,15705358447),(1090,828762948562706567),(1091,569507428660571313970983854105),(1092,562982392370028573),(1093,9187451429043555246234),(1094,133053390217312),(1095,797197610338566158),(1096,12550873242),(1097,6567734513308464062525),(1098,136355548889177),(1099,8633918497494601515146),(1100,1116994970424639603),(1101,1117025760978100344),(1103,1135043453391888414),(1104,1117025760978100313),(1105,136351924822074),(1106,950326047667380249),(1107,4612230989720387510304),(1108,4501523500931586908202),(1109,128655343706208),(1110,770182610516664346),(1111,53199193063047703353057306),(1113,797207507151323168),(1114,806209208243904534),(1116,752166012715458582),(1119,4464621029226963279897),(1120,102816284008587),(1121,103366643826845),(1122,38690090871222504912248857),(1123,4058747597217444741134),(1124,1085497266260017296),(1127,8486011236745889906720),(1130,562982942729912346),(1131,129207784300683),(1132,1139544862318485724),(1133,864757652734271518),(1134,1116999922856960055),(1136,4353949547791953354774),(1137,139102986403957),(1138,16980476124),(1139,134706416476306),(1140,436892596644823057),(1141,1085497268072218825),(1143,1135043461780512846),(1144,56825306493165181198278796),(1145,1139544860908855483),(1146,581900129672843494267743715462),(1147,1089999765570019392),(1148,38690090871215907775381529),(1149,15704383535),(1150,102262836715598),(1151,12885540897),(1152,995414828352340162),(1153,136905506881719),(1154,977397681063780546),(1155,1035933474257379361),(1157,16712007896),(1158,4243233079294842822703),(1159,70424282919606135317520431),(1161,1121523865061171353),(1163,684627416971264024),(1164,12953452704),(1165,1094477526070509718),(1167,7084207325725359611937),(1168,1139547611231781084),(1169,436884901674221593),(1170,9150427318911669158008),(1171,4464621029226963206169),(1173,1085463728873414795),(1174,869297544165040273),(1175,136905507012801),(1176,6936818042703792300054),(1177,85214298890262),(1178,391830761847865369),(1179,1094498968359362743),(1180,126456320352314),(1181,16980345011),(1182,126456722677824),(1184,292751019954282510),(1185,544971293066723360),(1187,1121528813870252208),(1188,869298094524833945),(1189,16443203754),(1190,355801964828901393),(1191,265729972281516054),(1192,436896997308817433),(1193,1089999762885664792),(1194,8633913976300372017275),(1195,138546720129083),(1196,9298240006266356580493),(1197,1099011914909311159),(1198,6862706752261812838422),(1199,131957099716687),(1200,5756032712776511356943),(1201,78617229123606),(1203,355801964828868625),(1204,9297807599670978142223),(1206,869297544769020057),(1207,247715573772009497),(1208,576527829895405623),(1209,436896994691334169),(1210,1040432681274515591),(1211,391843406298734618),(1212,61057026490673648194666635),(1213,1053947873034772511),(1214,616567892008640794358029500486),(1216,128655746220065),(1217,1053945679448522926),(1218,136902150979741),(1219,4722803382616940863517),(1220,4353895520541424082966),(1222,136905372664009),(1223,136904701575369),(1226,133603280773274),(1227,1040428282691068039),(1228,9298240006267967471818),(1229,136905506832567),(1230,8523269561548874842287),(1231,69823804902845401920643094),(1233,1121529914053157080),(1234,106114684551321),(1235,100617260572822),(1236,128655746261056),(1237,126456723005504),(1238,83015275634702),(1240,132504104468625),(1242,133606435250386),(1244,8855306453475109748880),(1245,9335174031210750476482),(1246,139104932921527),(1247,6604465833934066016281),(1248,4353868498392762802201),(1249,16108044399),(1250,6604483882421463040082),(1251,562985691509047338),(1252,4353895520541424107599),(1253,9187523493234663153830),(1254,436866208231538710),(1256,9150404799260976144438),(1257,139104395952333),(1258,1121530463808970968),(1259,1121502421899804825),(1260,139104597278905),(1261,71031291772864227788972058),(1262,8855085744102180585504),(1263,136905506963639),(1264,12886179873),(1266,116009685147786),(1267,9150666051479267770566),(1269,136905506832571),(1270,869297544366366874),(1271,72846525446946367144100034),(1272,68727396507755),(1273,1121528814205984976),(1274,463919145969926223),(1275,15435948079),(1276,544971293066526745),(1278,15704383584),(1279,1121530462130938039),(1280,8295701142368270839848485720834054),(1281,1085494517279613073),(1284,1139543212648112304),(1285,139104932790456),(1286,9039449596550288441400),(1287,136902151200944),(1290,131947905556510),(1291,9335137998015349522633),(1292,544988885588344857),(1293,1012661248707141040763291418634),(1295,1139547611231649980),(1297,12507189738243388162054),(1298,576527830633791543),(1299,76473745663660875314561177),(1300,8597223194669492920498),(1301,75264635322574957228515506),(1302,74960116007446329566691358),(1303,76171476923422911161360416),(1304,1139540462862344379),(1305,391843406298734606),(1306,3210089283434741751825),(1307,16644055118),(1308,851246854389039136),(1309,70727916309041694875312150),(1310,544983389170819097),(1312,576527830432489551),(1313,7158129430352400441490),(1315,128655075172406),(1316,9187564043226314383554),(1317,9150638998538911440939),(1318,869298093920813089),(1319,576525631207882811),(1320,869298093920854161),(1321,16912490574),(1322,139104597278907),(1323,391830761847857166),(1324,7158178969948368552070),(1325,139104932823227),(1327,3579024164909939417113),(1329,103366643630131),(1330,128102769434758),(1332,136347495440417),(1334,1085494518957547718),(1335,100059920646177),(1336,121509458231453),(1337,1085473625686147217),(1338,55011437810572915323953178),(1339,132506990485703),(1340,1085473625686270105),(1341,1085495067505336465),(1342,1116958680366063631),(1343,9335137974922652278937),(1344,139104396075228),(1345,995407130697097394),(1346,136355146301551),(1347,102816619511958),(1348,136903694917815),(1349,8744815161660094955674),(1351,16644243545),(1352,1044962122311057582),(1353,12282282134),(1355,824254950485975175),(1357,73145325262432083797860378),(1358,85214298890254),(1359,1049458024417689794),(1360,136905372786904),(1361,96768432914478),(1362,4058747614811778531342),(1364,1121515617918664857),(1365,100060793077810),(1366,4759723890163034218518),(1367,136902151209136),(1368,14564253847),(1369,1035927981665935530),(1370,1139540460714811570),(1371,139104932921560),(1372,139104597278877),(1373,5050916748228279694518374927654944),(1376,139104530301116),(1377,4353949547791886106646),(1378,1058448728716075162),(1379,139104932552859),(1381,1094503917571096746),(1382,136905506881729),(1383,4722803379867624931353),(1384,355801414670401553),(1385,8892150395978708860944),(1386,571986937804181850375137493024),(1387,136903694672038),(1389,123615100291544634567647238),(1394,4169401058206027358239),(1396,105557411618831),(1397,1121529914053157048),(1399,1094503917571219669),(1401,8633913992245169733770),(1402,1085463728604979342),(1403,8966176092743431454914),(1404,73450582312183234219262006),(1405,136905506963634),(1406,136905506963643),(1407,103366643761299),(1410,68727597850734),(1411,139104932274265),(1412,73146727214986083770294298),(1414,69823804902845401987997718),(1415,873796744135131270),(1416,1040432681274695830),(1417,8523413684433464967302),(1418,1053944573828915243),(1419,8670987639222433071242),(1423,139104060145843),(1426,4058639506978097119249),(1428,1040455770549117063),(1431,102814740168782),(1433,1121502422637977753),(1435,102816619552907),(1439,1139547611231772898),(1441,136905574121651),(1444,6789226075715606405134),(1445,508960090113040416),(1446,355810211233259542),(1447,396364601467789343),(1449,562985691509030944),(1450,8929021365024385925136),(1451,102265051004955),(1454,8855274910679088496667),(1455,7158183480145401471146),(1456,6715123797971983319072),(1457,8855256858896579870752),(1458,1080963972033069088),(1459,824256600088977543),(1460,133605830893746),(1461,7158178970498392998043),(1462,138554371817681),(1463,1135039612953886896),(1465,127008760971398),(1466,1094503917571063974),(1468,1094503917638443174),(1469,12550873258),(1471,131951059804241),(1475,106115422945440),(1477,76473561182700542774075563),(1478,9335133471323024908448),(1480,1058470170803527855),(1482,1139544862251368636),(1483,96768768532615),(1486,1139540461520175292),(1487,1121530463741853880),(1491,1053944579198673062),(1493,553996086386753568),(1494,544988887064903712),(1495,436884901741330464),(1496,1121528814205984944),(1497,1139532212565377168),(1498,139104932954299),(1501,136355549880537),(1502,1139544862318485692),(1503,1094503917571219657),(1504,83569393999950),(1505,134702523932838),(1506,1089954680358510679),(1507,96768768655499),(1508,4464548963385379913745),(1510,129208119345182),(1512,265742616665235481),(1513,106115490046128),(1514,58639839069350577686372486),(1515,508960090381475872),(1517,265729972281516046),(1519,1121531011081502914),(1520,4501298320399858393117),(1521,1116992771736944750),(1525,14564303000),(1526,563003285104230429),(1527,549504033309335631),(1530,72846488431799445993488416),(1531,508942495779250208),(1533,576523981604872279),(1534,100617059221639),(1536,8929215040155234287762),(1538,1134986279256858705),(1539,702640713217220636),(1540,4612231017210392829981),(1545,101167351849095),(1547,1117024664487215270),(1555,128651250065504),(1556,106115422937264),(1557,1139544859566686396),(1558,990909029567119507),(1559,1085486821436424344),(1564,68725718106141),(1566,123615100178952994481725446),(1567,4612194978516896579613),(1568,1012654900665982928595003260938),(1570,1053900589001482255),(1573,8670811983992216232071),(1574,1094478076094898346),(1575,1094477526137757831),(1576,102816686727318),(1577,102816686727303),(1579,508955138552217617),(1583,102816686727334),(1584,1121523863114940586),(1588,842274297670353043),(1590,1040432681274720431),(1594,4722911471757045719072),(1595,127001982623774),(1596,4612217506962810355762),(1601,139104932995265),(1602,101167352037523),(1603,8928778133259636375584),(1605,9187564043226314096814),(1606,4058499894839288782865),(1607,1139547611231748280),(1613,517946396499173398),(1614,544988887400448032),(1615,8633913992795529732231),(1616,102264782405655),(1617,79167052046361),(1620,4058639521273291857951),(1624,139104530219195),(1630,134703195054263),(1631,7449870383),(1634,355810761995763743),(1635,6442901527),(1639,869298093920878737),(1640,1990851),(1641,1099011913835569335),(1642,463918595744325646),(1643,136902151209120),(1646,1139539910891790493),(1648,123315045737123898500644930),(1649,16308363294),(1650,576527830432489579),(1652,9150666051479267631279),(1656,133056611459195),(1659,96768768655375),(1664,783669768019501078),(1665,117570471193471488694116358),(1666,797205857883873312),(1667,1121530463808970936),(1669,132506923409578),(1670,15704383574),(1675,1139531664957341872),(1676,436884902009831455),(1678,139102986404025),(1679,864786790261981206),(1683,129205167055002),(1686,977397125535686678),(1688,134156727853234),(1691,9002857885867223261337),(1692,9187523495984113320089),(1696,16980074653),(1703,106115422896282),(1705,9187527987483609186358),(1706,36574359938868021761269782),(1713,4612230989720118886429),(1714,2914851301864795004957),(1717,3209999211442194341917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c188835d1801 0x774029843108fe 0xedc027809519d2 0x1e9c073800f15ae) (w 0x8046428439086e 0x87c0c48859133a 0x14e13b803318da 0x25621b80e5023d)) (q (w 0x2544ff83c913b9 0x114423a8553036e 0x9cc609802f15e6 0x10dc01d80df0482) (w 0x8d41008c8505ca 0x4e421c805318da 0x62442c899d03fe 0x1262019c2770066))) (q (q (w 0x4fc11f82e5173e 0x1e7c42182f305de 0x10dc0e282770066 0x19c441985c28067) (w 0x7a4662867e80a7 0x2f4c2b68a5302f2 0x8d411f85c304b6 0x9dc01980130a02)) (q (w 0x4e44d88158812b 0x170c662872c81cb 0xea40bc84f700a6 0x246417781e901fe) (w 0xcc13b80130f0a 0x170c2f0862a81cf 0xcc00080e50026 0x5142b684cc823f)))) (q (q (q (w 0xcc00080e50026 0x15cc36f413f823e 0x2d22036c06d1496 0x8140b3840f1276) (w 0x4c03a813f0302 0xcc00080e504ee 0x320c52940e781ce 0x15b433f413f946e)) (q (w 0x6063388c83028b 0x47c09f80e700a6 0x6da073c0330026 0xcc000887304de) (w 0x2baa08fc0e704ee 0x1e2c38e418f84f6 0xa441d98c2e836b 0x1a4c49d41d19a0e))) (q (q (w 0x17ba0eec2c70f1a 0x13ec22d42738f36 0x5de0bb813085cb 0xb3c3cf81631371) (w 0x170c396435d84ee 0xea6019811f0026 0x10d21dbc21b1061 0xc0449b40298052)) (q (w 0x20fa21ac00f0b6a 0x10de114825d046e 0x40e783e912a5 0x10e600987551082) (w 0x8145ca81b91295 0x118c55b447f858e 0x122e39083d70ffa 0x1dc424583c9190d))))) (q (q (q (q (w 0x103c32c815707f2 0xf5c64188f70eaa 0x55e1eb81c314b6 0x209414a89e11611) (w 0x43c11d81cf01f2 0xb2c3d8855501ee 0x122e0e183d71276 0xa540e783cf130d)) (q (w 0xfe40ab877d0ab6 0x122c20786590eaa 0x10e414a415787ae 0xaaa0abc1570873) (w 0x4e449982c7049a 0xb1c0ab8b9504a2 0xec36780d707ae 0xee14a81cf0386))) (q (q (w 0x72c0b8c17104ad 0x1584519806f00e6 0x70c145897701ae 0x53414a88410e3e) (w 0x73c3aa803b11ee 0x72e21c80f90d9e 0x9a4158822d0ef9 0xf5c2ad82e305c2)) (q (w 0xec47b814d02ae 0x10e407c86cf0eaa 0x30aa01dc1cb039e 0x31d20abc30f09f2) (w 0x156c2aa875107f2 0x72e01d853907ae 0xf5a187c203098d 0x11c221cc1c30596)))) (q (q (q (w 0x2c7c55a44718ab6 0x10e40e183d70917 0x43c4e686548933 0x102c49d82ab01ee) (w 0x10e40e183d7092e 0x14e436580d70ea2 0x125e14a81cf0076 0x29fc07b8a4d12ed)) (q (w 0x10e40e189830556 0x13361eb81cf052a 0x153c32a81410395 0x24c266893b081e) (w 0xf5c24c84970962 0x1b2c3a8843919e2 0xa540e7803b0a72 0x35c2b087ca8397))) (q (q (w 0x72c47b82950d96 0x12660e7803b0a72 0x12643b984631685 0x83c49d87fd0a9e) (w 0x125c01d85390e32 0x10e40e180e907ae 0x72c4bd86cb052a 0x122c0e7803b0a72)) (q (w 0x3a621c81c307ae 0x4441f38d1d01e9 0x10e4074821b0556 0x70c01d85390e32) (w 0xfc4669403b87ae 0x3a601d883f0476 0x260c07481f304b9 0x1212074c03b189a)))))) (q (q (q (q (q (w 0x974219839d0312 0x3fc4ad8cd3189e 0xec074823f046e 0x3d61e7866081d3) (w 0x70e36a853d0df9 0x741e7885f1145 0x15841e141cb8a2e 0xc9a14ac0cb039f)) (q (w 0x138427284ed0a3e 0x15842ad82950722 0x3a41af80910076 0x3a43d9801d07af) (w 0x9ec3e8443984c6 0x9de07482770872 0x323c4138a290865 0x9dc07480910076))) (q (q (w 0xf5e13883d68873 0x125e01d82d10045 0x1ecc2b587d107ad 0x10e424b81c3064e) (w 0x7221cc0e90122 0x3a43d982d707ae 0x125e07487d087af 0x125c1eb80e70385)) (q (w 0xf5e21c80e9064e 0xf5c64784b7104d 0x24401d82770872 0x31b4000427781d2) (w 0x10e6219827707af 0x25ec0a6853d0dbd 0x14f430544978386 0x258c0f344998bf2)))) (q (q (q (w 0x9dc13c8438896f 0x9dc2eb809084ef 0x1952074c0e90076 0x333a13bc6430a7a) (w 0x9dc24c800105a6 0x51c0a0814b0f66 0x4e4455835f092e 0xb3446142778122)) (q (w 0x333c23f82f0859b 0xaac089813d13c2 0xb344f082c70272 0x333c0a7443984ee) (w 0xaac08782831306 0x9da0a7c13905de 0x53e13b814f0586 0x1c1408a814d0eb1))) (q (q (w 0x45223fc14f0872 0x11fc29a843912f6 0x14d43f2414f829e 0x9ac2ac44398bd6) (w 0x47e08f855884d7 0x156223fc4ed09b9 0x9e42c0413f827e 0x133620589d2892f)) (q (w 0x116227cc4af1951 0x1fb44054459823e 0x12b625688c68a7b 0xf12195c84f0655) (w 0x14444c4454f8a1a 0x74e64181d28ad7 0x2b522bec5710a41 0x8fc11e45798af2))))) (q (q (q (q (w 0x160617c85b6847b 0xe225ac57b0969 0x15d42b3403982be 0xb5c2ac82e08aeb) (w 0x15ee0d781e285c3 0x15120abc30b02ad 0x9ec2cf45458ad2 0x167e3c58a488ad3)) (q (w 0xe211ec30b0479 0x25dc00a4039821a 0x1b2c086c14f01d2 0x1b4a2dbc0f701d2) (w 0x3a42db8535021a 0x414365410d81ee 0xaac51c8780820b 0x53c6a7870504d2))) (q (q (w 0x1e0407481050122 0x35c0e745b7821a 0x353c2d687048bc3 0x1c9c06b828b0992) (w 0xac44bb8a33007e 0x53c2b0855b0556 0x414086803b0a6a 0x10e22d6c09101d2)) (q (w 0x17be0488897132e 0x463ba80110b59 0xe7421c81ad1a01 0x1cec06b80910076) (w 0x53c157801113d6 0x3a4082810d0122 0x1cca008c03b0b6e 0x41406b814f169a)))) (q (q (q (w 0x16b6008853501d2 0x16de5d88b6d128d 0xb243b98d630ca9 0x17ce29a803b15fa) (w 0x35c0a78c450269 0x4429a80e9020a 0xe7445985ee8c13 0x53c2ad823f09c2)) (q (w 0xabc0d682ab0562 0x16b40098091021a 0x14d4304860b0dfa 0x17ca0d6c03b0022) (w 0x53c37e81ad0866 0x43415580110a6a 0xb0c04880e9020a 0x54048810d0556))) (q (q (w 0x156c462401181d2 0x309c3ac41058ac2 0x1dcc29a8780821b 0x460088114835b) (w 0xea08ac3cf039d 0x28320e7c011071e 0x158419384e104da 0xf4407484950076)) (q (w 0x102c51342af8722 0xec14481cf19a2 0x5fc32f438f8022 0x12541578b4e8b5b) (w 0xabe28b835f01d2 0x22ac15782830f65 0x128e251803a8507 0x128c19383cf0505))))))) (q (q (q (q (q (q (w 0x163a141c8ab0022 0xec27681cf071e 0xa0c2cb438f8022 0x80422d42838022) (w 0xb1c178898309ea 0xa0e008803b0506 0x116e00883ed0075 0xc9c07a84e51a61)) (q (w 0x116c455803b0ac2 0x13b469844a384c6 0x128e008803b0946 0x128c1c78c75064d) (w 0x53c2ad83f91156 0x259c0f7438f88b6 0x7be0b2849901ae 0x73c19383cf055d))) (q (q (w 0x1eca0e7c45b071e 0xa0c0a781cf03de 0x116c1af80e9092a 0xa520a7c45b1156) (w 0x45445541cf87a6 0x12541af80d70722 0x53c0e5411581d2 0x45427084e50a3e)) (q (w 0xec2b0855b04d2 0x3a424a814f0386 0x118411b8c2a822b 0x17841e4859b105a) (w 0x334427084330722 0x454193882709da 0x3a401d849506be 0xb2c22641158022)))) (q (q (q (w 0xec1f183ef07e2 0x138208ac1150022 0xec08a801109ea 0x45646d86628023) (w 0x520a7c1e919ed 0x2d32008c0e90022 0x1cf402980cb0276 0x42e1864f0c56)) (q (w 0x21cc019801306ba 0x19fa029c0e70752 0x15a402940e992d2 0x18143c18b248277) (w 0x26f416881c68397 0x1c4409d805309f6 0x47c01980130b86 0x9fc04a8b9e8277))) (q (q (w 0x193a04ac13b00a6 0x1b7c338888906ba 0x14c41883b7041e 0x47c00985c30eb2) (w 0x14dc36f413b8276 0xcc09d41c78eb2 0x12bc0bc81ca8067 0x4c2e187530752)) (q (w 0x47c04a80330312 0x4e46b286708277 0x1d407e81368397 0x1ea432380c30ce2) (w 0x9fc1a6864f0396 0x47c2e186df0276 0xcc04a81890026 0x25a029c0530752))))) (q (q (q (q (w 0x12bc0298c2903d2 0x5e40c480130b86 0xea408f80950066 0x1444337403381ce) (w 0x1e2c0df40538cea 0x10fc3c88566812b 0x56c36f40978a22 0x64c42b862a81cf)) (q (w 0x14004807e823f 0x4ee0a28670826f 0x19e20a2ca5f0c71 0x29a438140b18162) (w 0x45608a867c82b7 0x1b3437f82690ef1 0x72e5a58778837f 0x9f204cc0990de5))) (q (q (w 0x16ac33641ef8906 0x328c4b3860484fb 0xa0e27a8ab884ff 0xa5639c84ab0ed5) (w 0xabe0ac84490279 0x9e424b87a7001d 0x91e1238734869b 0xd7636480d70ce9)) (q (w 0xe3e35c853b0d9d 0x12441d4c40b11c9 0xf4e01d806b076f 0x2aa4226c54d0f55) (w 0xf24159888d07a6 0x12341d443d38e42 0xec035872110b6 0xea41e987768753)))) (q (q (q (w 0x2aa422686e68753 0xf24035803b10b6 0xea429d86650db2 0x1ac01d83b7111a) (w 0x161c035424b8496 0x2d744b943a98496 0x12343d5811f07a2 0xea42078599090e)) (q (w 0xec15985a5111a 0x1c02125c24b00d6 0x244a1d4c6d50a76 0x13c412543b79552) (w 0x15843c883c087a7 0x740198014889b 0x1ac418e8464803b 0x120e211890e88b7))) (q (q (w 0x187a24cc22f0fa9 0x180a251c6390a6e 0x158c211842b087e 0x1b6a2a6c0910ac2) (w 0x14dc36c456992ae 0x12642cd45998e52 0x2aa424c858e8b37 0x102c27687c30b36)) (q (w 0x128a205c24b07c6 0x2cc24cc5611382 0x1ab42cdc791038e 0x92c00e83e30122) (w 0x114c04b45a58816 0x156c2d282870a56 0x75c211801d0ac6 0x24412586ad0c06)))))) (q (q (q (q (q (w 0x92c278840b07c6 0xf4c143852a812f 0x2cc0e389c10946 0xf4e2b0801d0f22) (w 0x9421587910a99 0x1132012c0910496 0x266c4ef83910856 0x2442958453004a)) (q (w 0x74143824b09e2 0x13c419840258792 0xf84577859a8663 0x961258091004a) (w 0x102e2fc85370c25 0x24419c8bbf07a5 0x9600e80250496 0x71c05984990039))) (q (q (w 0xcc6215833087a7 0x24400e83d30f22 0x92c012833b0496 0xce4246845a804b) (w 0x161c49d86b10022 0x92c0128a1f1242 0x6c40e44025812e 0x7264f88678812f)) (q (w 0x1b6c2fc8a350d71 0x5de13181768497 0xf4e03080751545 0x4c406b8a750d81) (w 0x7360e68aaa889b 0x116e2ab8c5f0039 0x276224cc28112e9 0x12fc23e454d8476)))) (q (q (q (w 0x346225fc4c3098a 0x130e019870302ee 0x18dc26181551135 0xad43a487570f36) (w 0x4c406180330e06 0x130e32d86eb01fa 0x130c36889770039 0x130e32d86eb01fa)) (q (w 0x6bc18182ff0901 0x2e1a2d2c3950b37 0x133c1e145ab850a 0xec11180108b87) (w 0x2ec41ac89468bc3 0x8ac05487fa86b3 0x11be1fc846e8bdf 0x159a2f9ca1b0069))) (q (q (w 0x30c21b4603804a 0x182651981350d76 0x1782191c2c30645 0x50c09a457b8af6) (w 0x50e01980c301ba 0x24a1e0c3cf0781 0x24e2ac85730ada 0x6ec0018195178d)) (q (w 0x191e10080039566 0x305a342c31512a1 0x3745fe46938316 0x1a962b6864e8d2b) (w 0x1d3a353c5150029 0xb0c53c41ab8356 0x18ac32f87568d6b 0x19468146c38d8a))))) (q (q (q (q (w 0x26fa032c1350262 0x29043bb471984da 0x1cfe06b87468e67 0x27b23aec26b0ea9) (w 0x9442aa4771821e 0xcc3e786ce84a3 0x1acc33d80c700ea 0x58c12840c78eaa)) (q (w 0x1cda128c40f05a6 0x1ee433d40c7818e 0x1c0435987370e8e 0x31e0008635018e) (w 0x10a169c3a5072d 0x1ba2359c75504d6 0x7745c847838f6a 0x2c3c5624785835e))) (q (q (w 0xb401387a28f1b 0x27cc0ed809a8f3f 0x34e204dc48f06b2 0x2dec63047a5850e) (w 0x22bc06347a9835e 0x196433d80fd0576 0xaee374877f00d6 0xba405b84030ea9)) (q (w 0x7a45a9870105d6 0x1dfc15d813901fa 0x1ba432c867b0eba 0xaee0308bda816f) (w 0x196409c867b016e 0x2a6c33d40b78dd2 0xa2c17880b702c6 0x1cca05bc7370a82)))) (q (q (q (w 0x235415880b70402 0x6c39b81730e02 0x2de3ae8537018e 0x162c0b1ca090f39) (w 0x7f436741738562 0xeb411a830d18da 0x12ac5de879d0ed2 0x7a425e87370b16)) (q (w 0x7f606382010e02 0x1da447584ff0821 0x162c255848d177a 0x214c0fe87210e6e) (w 0xac40b982010e02 0x1dfc14580c7053e 0x10e3ae8043016e 0x1c8450487fd1501))) (q (q (w 0x7d454041738076 0x5cc0f482010e02 0x1dfc06380430076 0x7045d74043816e) (w 0x943be80c701f2 0x5ce3aa828b0e02 0x6c3aa8bef0e6d 0x7a4021877702e6)) (q (w 0x70607c86ce82e7 0x1d1a0fac4a10e6d 0x10c3bb8429079e 0x13ec3be82d716aa) (w 0x31c0b982d10aaa 0x1d5423780b70efe 0xb5c5aa80430eee 0x97205bc0c702e6)))))))) (q (q (q (q (q (q (q (w 0x1d742b341738502 0x127c00d828b004a 0x7f602187770ed2 0x70433d89770e8d) (w 0x127c063801b0ace 0x7f43be85710ed2 0x1b3a021c0430eee 0x70606380f90e7e)) (q (w 0x10a0fec4fd0775 0x18436781e50312 0x2dc063813312ee 0x1b3a021c7470dd2) (w 0x32c06b863507aa 0x2de09880c30e8e 0x1df2021c19f0086 0x6c5a583cf0c06))) (q (q (w 0x184355429f84d6 0xba60638133129a 0x1cdc174829f0eed 0x1d5402180b70e8e) (w 0x1c045aa89a48087 0x51c0a6814b0c6a 0x258c05bc0c70272 0x11c43be429f8eaa)) (q (w 0x1b3c37480250526 0x1acc06380f90af6 0x57c4d28701053e 0xa7e3aa80b70086) (w 0x6c14f81c10acd 0xa7e307875504d6 0x1cc0f2817902e1 0x1b3c06b813500c2)))) (q (q (q (w 0x167439b8747069a 0x196407e80fb0dd2 0x1c8438f860f053e 0x2dc02180c70036) (w 0x7040ea41718eaa 0x1d5405b81710d66 0x1e8c223842e82e3 0x1df403584270f52)) (q (w 0x1d5406383cf042e 0x1845d587470076 0x80c3bb837d026a 0x70439b89670c1e) (w 0x159c3aa80b7018e 0x1d5413581710383 0x6c0e041718036 0x1e0a0e0c75504d6))) (q (q (w 0x3dc063803b0526 0x9ac00d85670562 0x7563aa80b70086 0x1ac56282310b65) (w 0x31c39086b30076 0x1d5405b804301ee 0x86437441c18382 0x1c0210bc2cb05aa)) (q (w 0x196409084d704a2 0x1ed437480fd1756 0x3e43678747178a 0x10c07b80c70076) (w 0x159c31a8755016e 0x6c0ea81c1042e 0x1d5405b804304d6 0x7d43bb401b82e2))))) (q (q (q (q (w 0x31c1188ac48087 0x62451986ce81f3 0x1b3a090c1e107a6 0x203404a87010416) (w 0x31c11b82d5059e 0x1da425087770abe 0x3f432c82b10956 0x162c07b80f90dd2)) (q (w 0x6c39b8755016e 0xddc3e3877c81f3 0x30b20b8c4c51762 0x70622f89ef14e2) (w 0x178c0e0832b098d 0x6c402b84751652 0x5c409080c70e42 0x16cc37480fd0cb2))) (q (q (w 0x2dc3bb876901f2 0x1d543a384a10956 0x31c39087370b16 0x15e07b801b0abe) (w 0x18d436782791621 0x31c06180cb01ae 0x1cdc3a3896701f3 0x80430787010292)) (q (w 0x10c02b80c70406 0x12ac39b40438036 0x6c02180578ed2 0x6e02b801a8087) (w 0x6c02180f90261 0x19ec3aa8747016e 0x10e161820c8037 0x31b202bc10f0f69)))) (q (q (q (w 0x2de0d7821b16f6 0x902063c04f0fc1 0x31b43fd80f984f2 0x4d2090c0330fce) (w 0x214043812302a2 0x28c33380ff00fe 0x31c090800901b6 0x62442381e100c2)) (q (w 0x2163fd80c30066 0xfe437b810b18e9 0x9ec23c870307ee 0x1bd4636855916e6) (w 0x36c05480ad0312 0x1fec04281b10fce 0x23e438140858066 0x1bd4411845304f6))) (q (q (w 0x3745ba844f0c42 0x31b41318085005e 0x62401985590ff6 0x17ec0348142805f) (w 0x293a042c0330406 0x1bcc04286ff0942 0x156454987e7172e 0x2dc00d86d50312)) (q (w 0xba042c0331046 0x9040424087843a 0x38c0c480871526 0x1a7a042c0330cce) (w 0x21a2043c033010e 0x2dcc38187050846 0x8c404b8119177a 0x1bc40438235001e)))))) (q (q (q (q (q (w 0x6c017820f0312 0x188434a88230752 0xcc34f80b7010a 0x21410f802e810b) (w 0x159a017c0330d3e 0xbc01d85591352 0x21601988230066 0x9e01380f900fd)) (q (w 0x9c48d81c300ed 0x21401789a90ab2 0xcc381869f0312 0x1fe10f8c6c804f) (w 0x1a7c03f818f004d 0xcc1068033010a 0x1f9c01481ba804f 0xbc01381e1178e))) (q (q (w 0x1a7c0c48085026e 0x8340f240278066 0xcc34f8189004e 0x1fec07c807e8053) (w 0xcc34f8085043e 0x199c45286f4810f 0x18840438af319a6 0x63c11d82790e06)) (q (w 0x624013802900fe 0xcc042802f0d3e 0x9ec03b8702804f 0x127410f8c6d0022) (w 0x1a7c2ac82030dfe 0x214019802f0dfa 0x22440dd4029804e 0x1f9c01785ef101a)))) (q (q (q (w 0x6240f08bc7010a 0x1a7c0138029132e 0x15c434440278066 0x173457b402988aa) (w 0x5a4315402f8856 0x18dc641863280ef 0x15b431c85730aee 0x224415383ec810b)) (q (w 0xb1c1768b5f010f 0x17dc03486c08147 0x3e653e8610818f 0xc8c163808705d9) (w 0xc8c27a8b8a810f 0x21e16380870402 0x48616381130f69 0x4cc2f88c570cf1))) (q (q (w 0x840b380f10792 0x1e7c0c587a300c2 0x1e142178121001e 0xaa457f82330b36) (w 0x1ed40d780f7023a 0x21c16388f3172a 0x2e34175813903fe 0x21cc2b341218402)) (q (w 0xcc00a80870aae 0x270c11a801109f6 0x21e09087c50402 0x48644883e70a99) (w 0x21e163808705da 0x48e36685770d89 0x1d5a042c0850c55 0x50e33e86110296))))) (q (q (q (q (w 0x52627d822f0b1d 0x2961dc80a50181 0x47405282850485 0x13ec0a482ab19ae) (w 0x19d2052ca5b058e 0x185c331867d0b5a 0x22441f388f28183 0x47616382ef0476)) (q (w 0x1b0439c88870c4d 0x68408e8139169a 0x29404380130182 0x1ce2060c033002a) (w 0x9344c1411d8cbe 0xbbc19681ec8293 0x5a601986c082a3 0x4e40d089670cc5))) (q (q (w 0x17dc0a881690066 0x54604382c70066 0x11d42be84531521 0x2dec1d686cd0292) (w 0xb1c1778a7304c6 0x544e880c10f82 0x21c01980a50da2 0x2d34331415182a2)) (q (w 0x5a40a881390342 0x54604380330d36 0x189a0b4c47703b9 0xcbc03a8179023a) (w 0xcd208ec475026a 0x52408e82ad07ce 0x6842348013058e 0x29406081510272)))) (q (q (q (w 0x122c0198015010e 0x8d4498411d858e 0x2a420b8c2c70aa6 0x21c01987a108ea) (w 0x21c0a481711266 0x2a0a060c0c1058e 0x5a45188553046a 0x4740604149858e)) (q (w 0x30601981390342 0x21cc06083430ce1 0x3060528139151e 0x304102832d05d9) (w 0x3062ef8087058e 0x25da08ec5c30cc1 0x4743384169823e 0x35040d081690cfa))) (q (q (w 0x98c0a887c1002a 0x224407b83f50036 0xbbc0528033151e 0x21c00082c70182) (w 0x105c2bb8b14814b 0x1b6009806d1906 0x24e3a885770125 0x1b436f856d0a35)) (q (w 0x24c0d281c50ab2 0x30645a82a880db 0x5ec0be8215034d 0x4762ae825504a6) (w 0xbba0a8c5ab0ab1 0x54427b82c716f6 0x5460cf806d0ab2 0x1b42ac80a5036d))))))) (q (q (q (q (q (q (w 0x1d3c2b6876c82d3 0x1c9c2b6870e82e3 0x1d320bdc5591906 0x17620bec7630ada) (w 0x10940ce80d90b22 0x322c3b6817f121a 0x157400d8431023a 0x5bc0e280330abe)) (q (w 0x145c25880930346 0x15640b48c8302fa 0x54409c80668127 0x156449987a080cf) (w 0x13544f540d98272 0xcc6838c8b0862 0x181208ec55909ee 0x24c102816f8ada))) (q (q (w 0x15641618afd05da 0x474219816902f6 0x19c06c84f7038a 0x67c0a8816900da) (w 0x98c17380c080cf 0x1b42ac855d00ce 0x184a033c151033e 0x15b402a406d82de)) (q (w 0x156401986c51072 0x19c06b801480ab 0x1564019816900aa 0x1562033c83300ab) (w 0x60403340938586 0x1562ac805502d2 0x1b4a033c0850ab1 0x156401986c50ada)))) (q (q (q (w 0x4ec03a8a52810b 0x1b7c2b986ea8183 0x1b7c2b686ec81b3 0x5462ad88a8823b) (w 0x1174645892f0861 0x1a9432e41698066 0x5a60b4855882df 0x5c40bf80c103b1)) (q (w 0x157c27b808502d2 0x6a060c055038a 0x13fc2aa416989c6 0x1564249831305a2) (w 0x157c463886682f7 0x5f6019883900aa 0x60638885730e49 0x15620c7c2d10ab1))) (q (q (w 0x1d4419419d814a 0x2e743fe817a8347 0x5ee641818f0302 0x345c2ac41a58ab2) (w 0x20cc09e8a32834f 0x156401980151072 0x63c2e881a7081e 0x156464181a5071a)) (q (w 0x223c2de41a58182 0x63c0c0855f034a 0x3042ac8c8300aa 0x1564641817c834b) (w 0x223c263417d8182 0x69402a855f08be 0x5ec060405582fa 0x320c0d180550ab2))))) (q (q (q (q (w 0x15609f85590182 0x30637385770dbd 0x5ee3a785770ecd 0x1c520bec0550459) (w 0x15dc38841a5909e 0xb440be41a78e3a 0x6dc02a88730ab2 0x19cc23e405580aa)) (q (w 0x10b44c6831282fb 0xce424889008383 0x13ec29585530aaa 0x7562ac828505a2) (w 0x294a0ecc7d50035 0x241422741dd955a 0x5fc0b8878b0522 0x1564641808502f2))) (q (q (w 0x157c646813a83c3 0x1ca20f6c5591906 0x7040fac7110ada 0x15620e0c5591906) (w 0x7840f6420b850a 0xa6c0f4820500da 0x70429283b30a46 0x1b62ac8c8303ea)) (q (w 0xc4418681c50b5d 0xa4408d41c180da 0x13c402a806d0382 0x82c295406d8416) (w 0x7740b8411b80da 0x320c036820b1a0e 0xcc00a83c90ab2 0x7141a841718ab2)))) (q (q (q (w 0x19a08dc11b08c6 0x46c5548015019a 0x7d4042803302e2 0x82c29685591906) (w 0x282c0db406d80da 0x120c0bd411b8416 0x157418e8b3f191e 0xcc09180550abe)) (q (w 0x1b41058559036e 0x157410484d882e3 0x5c400d8213002a 0x48c0db80a50182) (w 0x3062ac803300da 0x1b4091817b02fe 0x7e2091c5590066 0x46c2d7817188c2))) (q (q (w 0x3040bc81c502ae 0xb4403681b70246 0x1b62ac806d036e 0x362060c1810ff9) (w 0x156c2688213014a 0x139401988390aba 0x63c560801b177a 0x15427b848d0ab2)) (q (w 0x5f206cc06d10e6 0x4fc0d180d90846 0x12340c7816303d2 0x1b4439805509ee) (w 0x3045018bb280ab 0x156453c820105e2 0x155443980550026 0x4c2ac88250476)))))) (q (q (q (q (q (w 0xa036c87300aa 0x156402a80130066 0x8040b1806d033a 0x21cc02a80130ab2) (w 0x1b615d81e28007 0x15640018c8305c9 0x36610580028183 0x30400181d51415)) (q (w 0xc64180d9034e 0xe2ac82d10ab2 0xc09d40c189ee 0x46e10081b681b3) (w 0xc2ac80550026 0x4fe00181b68247 0x4c10080331565 0x19a0abc55900aa))) (q (q (w 0x11741ac83b70f9a 0x364060813902ae 0x4c10081e300c2 0x7d4042855900aa) (w 0x82c17940678006 0x156410080c100ce 0xc0db80550026 0x30414282f280cf)) (q (w 0x15400985590402 0x304566855881b3 0x19c0cf815082af 0x4720a8c003010a) (w 0x55c00d81510126 0xc10582ed0562 0x15400985590402 0xbb20a8c0c1027e)))) (q (q (q (w 0xf841d5820b10f6 0x3040a8855910f2 0x24c4a7811c82a3 0x58406b82ed02de) (w 0x4e4042813b0416 0xc09f80d902a2 0x156401980150182 0x22a408e40d98246)) (q (w 0x21417682b10126 0xc2ac855b0416 0x6c033819f0182 0x4c001811b01b2) (w 0x2f8c001c55900aa 0x19e001856680ab 0x3c431b80c915a1 0x250438140859776))) (q (q (w 0x113a060c19b0127 0x1e7c39c80c1010a 0x8cc3688b7b0c22 0x21633e821b035e) (w 0x30669380f70181 0x2e4421381490419 0x16cc0608223085e 0x19f43928d27054a)) (q (w 0xac01080850c22 0x16cc2f481df00fa 0x1c9403082a5015e 0x86693804f01ee) (w 0x1c9409b80431485 0x6bc01082a91a4e 0x8403e89248043 0x2daa010cd27009e))))) (q (q (q (q (w 0x349c0d787250406 0x804049402b8042 0xac30881371486 0x3dc39280610042) (w 0x86693867d035e 0x196c09a81410ead 0x1b44496874901ae 0x1f2401d402b8066)) (q (w 0x10e00480050022 0x1b4431b8227134d 0x4d406180d70196 0x4dc015874902b6) (w 0x6a015c0610cfa 0x1ec2f4404f97f6 0x13c3b9408580fa 0xc3a48021150a))) (q (q (w 0x35c21b86d08043 0x8454e89670186 0x21430881430e92 0x1ce433e80610056) (w 0x3540688a008043 0x10740988379006a 0x1a1c3338003083e 0xae37986f90dde)) (q (w 0xd430480731879 0x1b5420f841d06f2 0x199c01580f701fa 0x1bcc37c86ef0d0e) (w 0xc5c067402b8006 0x13e039812f187a 0x172c01a893d08ad 0x34435d8585004e)))) (q (q (q (w 0x1cc027813112ee 0x1a1c3338ae900de 0x1bcc37a86f90dde 0x1aea027c40107fa) (w 0x30c07b86d5086e 0x4d40998bdb1466 0x1bd433384c9009e 0x1bd432289e10056)) (q (w 0x116401386fa8057 0x13e37a87f10a22 0xae027802b0ded 0x18e2042cac50025) (w 0x92049c6310a6a 0x1dc31040c18bc2 0x3cc1648d368193 0x366111828709e2))) (q (q (w 0x275c59981ff0279 0x56206cc13901b2 0x3640858193125a 0x3ce000810a81b3) (w 0x3cc0c982c51305 0x36611180d90002 0x3ce09c89850325 0x46e000810b0002)) (q (w 0x198a08ec0f30215 0xcc4eb81ff073e 0x48e0c285150272 0x5340c285150cc5) (w 0x46c08e8123009e 0xa0403f8052826f 0x48c027814d026e 0x13a2027c11d0236))))))))) (q (q (q (q (q (q (q (q (w 0x474140811b00fe 0x4de15783548247 0x1bfa09dc1ff13ad 0x5344bd813f99ca) (w 0x164c33c41438006 0x50c33b867f0cca 0x13c06c80c10406 0x46c08e81370276)) (q (w 0x13c0e441438272 0x2bea0a4c67f0cee 0x2acc0cf89c7041e 0x19940a485b70866) (w 0x36409186670cfe 0x46c08e81370276 0x27206cc1430272 0x10cc27884dd1a5a))) (q (q (w 0x1aec06b813f0b6e 0x50c06c814d12f6 0x48c02781850182 0x46c08e81370276) (w 0x192a027c0030272 0x189c36086db17a2 0xc520409d8cda 0x4d41b683c481b3)) (q (w 0x159406583d10237 0x18bc38a834c8247 0x12ac43088150246 0x55209fc4af0026) (w 0x207c46b842f135a 0x24ac43081230c5e 0x1e2425387650362 0x12ac09f84af0026)))) (q (q (q (w 0x1ec4bc413f902a 0x5260018a4e8287 0x54633580750e11 0x55e0528c3f0cfd) (w 0x19820b7c00310a1 0xc512417b91de 0x5fe10f801a82fb 0x6a0c0c2230035)) (q (w 0x13c400d418f844a 0x67627a801a8337 0x6a0d1c4df0035 0x138400d41a789ba) (w 0x706215801a836f 0x10c20e4c7c90035 0xc17141d58992 0x77e001842083bb))) (q (q (w 0x6a0f0c0030839 0xc28f41ed89da 0x7e6001852083eb 0x6a104c0030a39) (w 0xe7400d420b8732 0x85e001854a842b 0x6a10cc003083d 0x13bc00d421f8452)) (q (w 0x896115801a8447 0x239a113c00305bd 0x132421742298992 0x8b600189708457) (w 0x6a126c99b0035 0xebc00d426b8f2e 0xa7e203801a8527 0x6a152c9030035))))) (q (q (q (q (w 0xc2dd42a795f2 0xabe351801a855b 0x6a15dcb690035 0xc30d42c799a2) (w 0xb7e4f5801a8597 0x6a171c9bb0035 0x1abc00d42e59962 0xbae2eb801a85d3)) (q (w 0x6a179c9df0035 0x338c00d43179596 0xcae0018a2c863b 0x13214ec4c90539) (w 0xc00f404d8992 0xcbe254801a803f 0x6a011c0230035 0x132403543358d5a))) (q (q (w 0xd0e264888c80d7 0xaca108c2110035 0x132445042b38992 0xdb64ca801a86a3) (w 0x6a1c6c9a30035 0xc0d4439988fe 0xe762f3801a8353 0x6a0f9c1f30035)) (q (w 0xc567439f96f2 0xebe00187948753 0x6a1d9c92f0035 0xc1ca43b990f6) (w 0xf4e0018c74872b 0x6a0ebc1d70035 0x10dc00d43ed886a 0xee264803a87eb)))) (q (q (q (w 0x13ca1fec4c90a05 0x20ec00d44018006 0x1046264845a880f 0x6a001c0030b49) (w 0x13241c742838506 0xc8e191801a871f 0x6a20bc8070035 0xbc00d407f80fe)) (q (w 0x28e051801a805f 0x6a20ecac10035 0x55400d433b8676 0xae015801a82ab) (w 0x6a027c04f0035 0x26d400d441f90aa 0x6e198801a8843 0x2f0a0bdc4c902f5))) (q (q (w 0x57c43243318476 0x10a62858066884b 0x25664182010129 0x220a215c03b00cd) (w 0x89a216c9c308ba 0x129c372442f84ce 0x2d846a944318db6 0x1fe437344358d82)) (q (w 0x115e5a586c0886f 0x116e32a81410ced 0x59a237c3c903c1 0x11c62d582850fa6) (w 0x10aa23fc4031811 0x5428680310d02 0x120e2fa885a8857 0x2aa436481a10ad5)))))) (q (q (q (q (q (w 0x7542fa859f0d82 0x1afc366842b0906 0x77c1bb83f9002a 0x10ae1e484570792) (w 0x10ac22bc1410cc5 0x115c0f0442b8c82 0x10ae21586410792 0x1b1222bc03100cd)) (q (w 0x5bc369442b8856 0xc400a850d0856 0x5428684568857 0x198c0a086c488af) (w 0x51c36244838c82 0x120a245c61d0cc6 0x29bc35d44838892 0x7040eb44838906))) (q (q (w 0x120e241848a8923 0xdb2245c1c1084d 0x3dc2594493858a 0x8262728208893f) (w 0x77a254ca7714d9 0x114c0fc44b18792 0x12f610081628967 0x2ef210bc489042d)) (q (w 0xddc1d4448985a2 0x2c48f87108993 0x103c08f44d5800e 0x64e0c9867089af) (w 0x2f5a26bc4d7081e 0x1042e2833f0696 0x1a0c3c383730652 0x128423584830d7a)))) (q (q (q (w 0x285c369404186fa 0x171c1d083fb0626 0x1b840ef834f06ee 0x120c35e86c707a6) (w 0x7042e680150d7e 0xa7c2548312867f 0xfee0e085cd091a 0x1b443e087ff067d)) (q (w 0xcfe35f802f071a 0x2eb437083790b8d 0x1af436386d10ffe 0x25f2254c0150906) (w 0xf6c20382230846 0x6841d0820b0952 0x31c1b942238956 0x114c26083770716))) (q (q (w 0x17342478423087e 0xe944e443738956 0x1b443ff84a907a6 0x1aea1c5c0150906) (w 0x120c1db852f0ade 0xe2c23186bf1552 0x1b4c11183730626 0x1b2404481a10d7e)) (q (w 0x34402086cd067e 0x1f62111c6b9002a 0x123417181ed0b42 0x1b2404482230716) (w 0x1afc02086cd067e 0x106362801501a2 0x541de848316c5 0x8d419a41ed8082))))) (q (q (q (q (w 0x117c189820b0526 0x70413581ed0b9a 0x10418a83190d92 0x77a020c0150d7e) (w 0x216c2ca41ed86ee 0xec29986d30d82 0x1afc24183c908ae 0x33742d742238d8a)) (q (w 0xe3c01d85330da6 0x88c188830d0856 0x80c1ac422388ae 0x251a149c59504d7) (w 0x8cc09342e38406 0x5ec39c430d8556 0xcfe2418b6482f7 0x69618384690349))) (q (q (w 0x1dea1b9cb4b0c65 0xddc602882b061e 0x2dcc0d881d4861f 0x2a121c5c859001e) (w 0xc4a1d0c9fd079e 0xd661ef878b06b2 0xe9636f85db086d 0x9a1dbcbc10e59)) (q (w 0xe040ef402788b2 0x251c3b0835887b7 0xdfc1d4435990f2 0x39e07383a487bf) (w 0xf241e885010a59 0x21142cf898c880f 0x10de25280668857 0x1bfa21fc2031a01)))) (q (q (q (w 0x21343c04457829a 0x11a6008806688bf 0x123e33281470c3d 0x19a025c04b12b1) (w 0x1a9c03344a9821a 0x43426cc0330d8a 0x13763a88753093a 0x137626e82850b2d)) (q (w 0x1d4c24e822f08d1 0x137401988210ea2 0x11a42cb84a888d3 0x1d4c24e84dd1042) (w 0x11a641e80330ea2 0x2dbc161845d0c8d 0xcc6418285104a 0x22b403644a98402))) (q (q (w 0x1b7c167864f01fa 0x4e4338810d0586 0x2094158820108d2 0x2962036c82505a2) (w 0x1dc40888167132e 0x2d7c35a822f1122 0x80423482e70e22 0x1b0c00a44dd80da)) (q (w 0xcc5d38a7902f2 0x80423482e70952 0xb9e26e806d80da 0x119c051803b0851) (w 0xb9c3a784a500da 0x1d4438882010952 0x1d4c24e806680db 0x28e036810d0ea2))))))) (q (q (q (q (q (q (w 0x28a086c0330d4d 0xcc362810d010e 0x1d4c24e84d8810f 0x21c455875100da) (w 0x284511839680db 0xc642b583c70746 0x4d4098803f00e6 0x8541dc8126810f)) (q (w 0x59c2d540a18212 0xb0c52884708147 0x27c402b867682cf 0x19fc33186750a26) (w 0x31dc06c866c80af 0x19e433f8057021a 0x28c1428825014a 0x59c16180330cc6))) (q (q (w 0x4e40ab867880af 0x19b416182ef104a 0x15c14484490c76 0xaa202bc6710cca) (w 0x1ebc2138323063e 0x71433f89f10cee 0xb0c33c8033101e 0x199410080a50cca)) (q (w 0x9ec62940a380ae 0x55e06b87f2821b 0x59e35b81a104a5 0xb9e5388109024d) (w 0x55a177c4f90d41 0xac40b141578a2a 0x9a40ee853103d2 0x55e0ab870a82c7)))) (q (q (q (w 0x1c1c17b82f509f1 0x55e0ab8668863f 0xc8e17c82f50781 0x122a104c4530411) (w 0x134a172c1c105ca 0xb821d1c2f905f6 0x11431143c1856a 0xf1e38386a10002)) (q (w 0x6c1e489f50e25 0x55c35e82f9054a 0x1fa214c7070e16 0x10dc229c71304f6) (w 0xcc377814d078e 0x19a438781570d7a 0x10a406087170e16 0x10a428884528853))) (q (q (w 0x19a40a6870b078e 0x55c35e80330dde 0x141c19144298e1e 0x1c8a191c70f0e16) (w 0xe8c191c3230852 0x1c4c25587068747 0x1c4c28587f28853 0x6bc54344378646)) (q (w 0x1af429d803b0dae 0xe8a229c32302ae 0x10dc0618453088a 0x55c35e82fb05ea) (w 0x10a419187130a16 0x5341e3870a8747 0x1af401986ef0cd2 0xe8e1d1870f02ae))))) (q (q (q (q (w 0x271218fc31f0cd1 0x159419182f905f6 0x7740a7813485f3 0x30c0eec263029f) (w 0x53417c87fb18da 0x1c3c01986ef0cd2 0x1a840ab86bd0312 0x17f217cc3a3063e)) (q (w 0xdfc030871b15ea 0xbd41b783750f0e 0xbee0c4870f05ee 0xc7c35081570d7a) (w 0xbe638382f90746 0xe8c383856305f5 0xbbc0ab86bd05f2 0xbdc17a86690e0e))) (q (q (w 0x166c16088f482af 0x720c3c18711ae 0x9447e88990886 0x15842b18179030e) (w 0xaca160c43b0456 0x1b541a1835115ca 0x23f4012853b0066 0x235c59788f485df)) (q (w 0xbd43cf8a8685eb 0x2a9439e42f5835e 0x18417a824906fa 0xbbc5c887a3067a) (w 0x10ec11585630582 0x55c0628c408493 0xb06164836c818b 0x19c2164c4410989)))) (q (q (q (w 0x1b9a177c62b12de 0x6244ed4107820e 0xec124810685eb 0x7c2124c7df0a76) (w 0x133432483130ffa 0xec0c48859091a 0xbde0a3875883e3 0x3c5c8818b0455)) (q (w 0x135217cc59b0f46 0x97c0d042fb801a 0xbdc33f425f8186 0xe7c10481a285ef) (w 0x83c0bc80110382 0x68e284825304aa 0x1b343bc88a70dcd 0x19a104c77b0dfe))) (q (q (w 0x107c03342559106 0xc8e1e4833a863f 0x1d0219ec23502d1 0xcf40d341ab8356) (w 0x69446b800f042a 0x69621d81c10d26 0xcf609e84c30cf9 0xf41e7813d03bd)) (q (w 0x55219ec01d067a 0x5dc113436d8f26 0xcc2fd82b506da 0x25dc09885f70186) (w 0xdfc2fc85f101fa 0x4f400e833d180e 0x18c1e94177807a 0x7406a80d117b6)))))) (q (q (q (q (q (w 0x1b6c336868b0e5e 0xe1c09881570c96 0x18045ab866d027a 0x77c01e81770e72) (w 0x740bb8739079e 0x1bca031c03d027a 0x5cc019820f17c2 0x151c4bb80c30d82)) (q (w 0x19b436d864b16ae 0x9401e813d003a 0x25842a4417780c6 0xa42113c0e90806) (w 0x31a15ac81d050e 0x83c4bb80c302e6 0x222407e854717b6 0xdfc60285f90be2))) (q (q (w 0x17cc0ef4173980e 0x190c31e81330206 0x100c2a483ff0ca2 0x5cc10c822701c2) (w 0x18c01e813d003a 0x77a070c15702ee 0x18c01e813d160e 0x1ff42fa417381c2)) (q (w 0x121c2ff83dd1552 0x5cc1bb8b7f06fe 0x5dc031803d01c2 0x18e414863a807b) (w 0x1a44b38bdb1941 0x5ce1ef861681c3 0xa8403180e10ce2 0x18e01e813d003a)))) (q (q (q (w 0x38633881730cd9 0x17b42fc82730be1 0x18e00e803d00c6 0x4f650a84b90cfd) (w 0x15ac43882e30025 0x19946508935008a 0x11c09e4173803a 0x7429e81730f36)) (q (w 0x5ce1be837700c6 0x15ac329843f128d 0x5cc31d86570196 0xdf41bb8063003a) (w 0x8141e0862082e7 0x1ef45ed417783d2 0x78406a80d1019e 0x5dc4a3862f0ad6))) (q (q (w 0x187c30a86170c66 0xdec0b9862d0c32 0x18c00e837706fa 0x4ea067c1df02ae) (w 0x8443ed40d582ca 0x3dc693413b854e 0x1bfa0bbc97702e7 0x5043a9421183fe)) (q (w 0x4a0a0c6570cf2 0x25dc3a242278ff6 0xa86286874484e7 0x1bfc12e82630351) (w 0x19e405780a90066 0x42432b81110dce 0x19e407b8272815f 0x4240a080af0d9a))))) (q (q (q (q (w 0x9ce28a8744815f 0x8940db819b052d 0x9cc36642a7842a 0x6da139c2a1054e) (w 0x140e482af047e 0x8540578009001a 0x9cc18f81688013 0x20a0b4c18f042a)) (q (w 0x20e0048169033a 0x1d9c366828d0ef1 0x20c0db8335044a 0x240b4802507b2) (w 0x1cd43a287530cf2 0x18a004c273042a 0x1dea041c2310fa6 0x25b40528657008e))) (q (q (w 0x20a058c7530162 0x405882311292 0x98c0df826d0c66 0x3ac44a8779048a) (w 0x20e3a28679041e 0x2c63a280eb0cf1 0x18340ff823105d9 0x5a613180d712ce)) (q (w 0x4e40a0823105cd 0x34020dfc0a7001a 0x5a63a280d702d2 0x222432b805d11e1) (w 0x77c61583810ef6 0x2aa411086e70462 0x5a437f82670c66 0x14ac1e48339037e)))) (q (q (q (w 0x20c05882630a5a 0x29c10780af001a 0x20e33c87530e6a 0x29e2a7836903bd) (w 0x18cc06581350b1a 0x5a63a9814d0e8a 0x20e041821d0d99 0x2164af84af0109)) (q (w 0x5040a687710dfd 0x8d404141418cf2 0x2f613380bc8107 0x6fe05780830555) (w 0x2bc39a808500cd 0x114319408584e6 0x50400087450cf2 0x10c56280130ea6))) (q (q (w 0x2bc39a800d010a 0x10c15184148087 0x89a021c0af037e 0x1f3a042c7890c7e) (w 0x1bfc01986cd014e 0x5a42c680cb028e 0x1d1433c87350c66 0x66410c41418ea6)) (q (w 0xd40b683790632 0x29c2c185850b46 0x4c409a810300e6 0x77a0b4c157169a) (w 0x5340b6c13506d6 0x112437f419981ae 0x1d1433c87350332 0x66600481410ea6)))))))) (q (q (q (q (q (q (q (w 0xfdc1a081fd0625 0x29920dfc98f14e2 0x2b407880ef02be 0x2c4131852f037e) (w 0x2e40cc83c9112a 0x504057800d000a 0x1b9c10989c30f12 0x195a002c0090086)) (q (w 0x1b9c06b80050a8e 0x10c3a987450cf2 0x1b3406d8084800b 0x240a08083000a) (w 0x1b9c00482730292 0x55c2c240058086 0x10e0ab83048013 0x1702041c1571011))) (q (q (w 0x55c194408582ae 0x2be0ab8ada815b 0x3382058c1571879 0x55c01a419982ae) (w 0x1e60ab8078806b 0x21a032c15700c9 0xa2c00e408782ae 0x726019845882af)) (q (w 0x64a013c033004d 0x141c0f5411f823e 0x3d628380f48327 0x48a0f5c5051aa9) (w 0x327c5d341fd828e 0x89625380668443 0xb82113c50d00cd 0x35c561423f83d2)))) (q (q (q (w 0x1b94453877284e7 0xa363ba86cb0dfa 0x552150c35f00cd 0x14ec09882a38186) (w 0x19fc32e806701fa 0xa9e145801d0a22 0xdec1bc840513e9 0xa9c08b81e1175a)) (q (w 0x1d8c138884d0c72 0x1d6439d80330e0a 0x15aa08bc28b003a 0x9403342a78196) (w 0xa2c00e8511055f 0x4d41b483c485c7 0xc1606587ef05db 0xc142b5830f1a01))) (q (q (w 0x1c140a6873b06fa 0x18e406581f70066 0xa2c0fb8799003a 0x5fa18fc0330e0a) (w 0x2c441eb80db0716 0xa0442381890932 0x1844d643298002 0x41948b110673)) (q (w 0x207417143298502 0x77c3ac42e38eda 0x21dc59b800e867b 0xda600082810f4e) (w 0xda4376832905c5 0x1ca40198705029a 0x1c12171c7590cfe 0xb6c01280d500b6))))) (q (q (q (q (w 0x78405382d28653 0xca431c81f708da 0x3a408080af0b96 0x1a6409a813100e6) (w 0x19fc36980d70eb2 0xcf2074c6ed0e96 0x7f431c82b50792 0x3a4250877b061e)) (q (w 0x1d6439d867f0e96 0x35438240e98876 0x51c0a686130c72 0x9940b4414b8296) (w 0x35407582570e0a 0x7dc30982130202 0x15ac4b380870262 0x52c074876d103a))) (q (q (w 0x1d6439d86990ec6 0x19fc36980d705b6 0x2d32074c6ed0e96 0x3a40098001023a) (w 0x1b4c06b87590e76 0x18e2074c74b0cfe 0x476009800107d2 0x5a63a5867f0eb2)) (q (w 0x10ec0a5830f0751 0x9960a5873b1696 0x99415ac56b0ed9 0x35c39d863903ee) (w 0x2aca132c67f0e96 0xb4e21381af0406 0x8ac16982ad0ee9 0x259c30984130646)))) (q (q (q (w 0x35c39d814b0eda 0x175429642ad8da6 0x4c407b828705a7 0x5a40a582650cfe) (w 0x1d2c33f86d301ae 0x77a16dc73b0eb2 0xb6c1e48b4b061e 0x52c13282ad0876)) (q (w 0x1d2c36980e902d2 0x3a63ac873b0cfe 0x1c140c481dd18bd 0x32c39d82b50066) (w 0xfa4009414b8e96 0x7dc18f86ed0296 0xcc17180d30c72 0x1cec33f874b01d2))) (q (q (w 0x4743a540d38eb2 0x5341d440e98eb2 0x18e418280330e0a 0x1c140a6873b0e96) (w 0x117c42e411d8066 0xcc382814d01a6 0x6da0a5c7590cfe 0xe4427284cb02fe)) (q (w 0x97410d86ec82d3 0x5343c08263022e 0x1c143ac881d0eda 0x3d433f80d30066) (w 0x7ac4fa80c302d2 0x34c22f873b0f02 0x19c3a5876d0eb2 0x45e06987ef103a)))))) (q (q (q (q (q (w 0x1f943098203178d 0x30c06d80dd12ce 0x1fec1178b1081bb 0x53406e873a82d3) (w 0x6240b480330e0a 0x4740a5877b022e 0x1d6439d867f01d2 0x131a06ec0d308be)) (q (w 0xddc6028203057e 0x37436987590e96 0x5340ef80d30f02 0x19fc069845f0eb2) (w 0x59411b8a7281d3 0x77c60281178832 0x4763ac84490b12 0x77c1bb84b3098d))) (q (q (w 0x47431c814704da 0x19fc07487050402 0x117c3f787810eb2 0x3a606e86d301a6) (w 0x1d6400980010289 0x18e42248704823b 0x19fc0a3814d06c6 0x2d2c3bd41458eb2)) (q (w 0x1cec33f811d01d2 0x1b4c069845f0eb2 0x19a069c14501ba 0x62408c40dd895e) (w 0x1fec061814e81d3 0xd3c2c0411d8312 0x133c0fa4145864a 0x29c09a414b84d2)))) (q (q (q (w 0x14b44c78bde814f 0x19a0eecaa9050e 0x12ac03341eb8f76 0xab6026806684cb) (w 0x50e0d881430419 0xaea106c0dd0025 0x80c10842b58382 0x204416783668423)) (q (w 0x38c0858159023e 0x115c33c42bb828e 0x1b540a68664857f 0x2aa427e89d485b7) (w 0x2c4a171c3110616 0xb1c0074305835e 0x95c06b866a8617 0x3c109850f02f2))) (q (q (w 0xc3c17e8450861f 0x1fd4185800f0b6a 0x6f2185c2450fd6 0xc2c00e41bd962e) (w 0x1afc1df81bc8617 0xbfc17e85b50616 0x2b1c3d841bd801e 0x218a185c99913ce)) (q (w 0x1f5c3f2853301ba 0xc1c3ed850d0616 0xbfc00983ed0612 0xefc0dc81bd0436) (w 0x37600785b505fa 0x8920dcc9770fb5 0x218c2f585e10a2a 0xbf42da83050fb6))))) (q (q (q (q (w 0x3743fa81bd001e 0x12b40a8801281bb 0x3742ee819f0fea 0x1f6a112c00f0026) (w 0x426a891714ae 0x3c11280330ba6 0x546009800f02a2 0xcc0ff819503c9)) (q (w 0x1f6a0f2c06109aa 0x6e43fa42258a22 0x166c2f5853907da 0x9920dcc151001e) (w 0x37443185dd044a 0x17fc0f281b905fb 0x218c2e9815100d2 0x1a720dcc00f01ba))) (q (q (w 0xc1610c808706ca 0xc1e27288dd01e9 0xfdc1fc83050fb5 0x1fa40dc80f7025e) (w 0x79417f83010b9e 0x218c2e980690bfe 0x8942cd85eb033e 0x3c06e85dd02a2)) (q (w 0x6e61bc8218833f 0x17945a583cf0fb5 0x943eb87250fd2 0x67c17e89550b32) (w 0x174c03485ff03ca 0x54400782ff0b6a 0x6ea0cfc0dd10c6 0x33541be871d0fae)))) (q (q (q (w 0x177417f85b50fb6 0x1fa40cf886301ba 0x3c17e8599001e 0x1f6c052830681bb) (w 0x1fd439287e9034e 0x14e421c83ed0732 0x3742cd85eb05fa 0x54400783010b6a)) (q (w 0x5460b1884a81bb 0x67e2a281ef1939 0x69e1bb89471429 0x2a1a0ddc2b71285) (w 0xd2c10c41e58672 0x18420f7c37906e2 0x7fc0ae42258406 0x19f20aec13905e2))) (q (q (w 0xa0a178c637028e 0x43c24942fd881e 0x19a182c0b30603 0x8bc0db43078166) (w 0x116c3a843098476 0xc3e0bc82568617 0x1b7a188c9070e9d 0xaec65f42db85b6)) (q (w 0x65e0cb8256863f 0xc2c0a384490c61 0x3b2185c9810cee 0xc2c4bb40ed8066) (w 0xcc36586770e86 0x19540b084088653 0x19dc19480f701fa 0x103c51d40fd8dca))))))) (q (q (w 0x19dc3a180d701fa 0x3f601986cb0dca 0x16c415c82170085 0xf0a021c2750712) (w 0x78210bc3930796 0x9d63a1830b079a 0x38c13a81970085 0x3f43ba821705ae)) (q (w 0x35c01d86e50426 0x1b2c33b80ed0e86 0xf4c348875b0066 0x84c075830b0e86) (w 0x19dc01986cb0dca 0x438e86 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,8670811983985437507616),(2,16107331696),(4,1841990940500246534),(8,15704932475),(9,1425454),(10,1491030),(13,136904970133618),(14,1523798),(15,100611824025647),(16,1116995523670302840),(17,1139542662825082994),(18,16711630971),(19,15503646784),(20,544997684231733304),(21,105563586183232),(23,8892389116448593166450),(24,119309226336310),(25,1581239),(26,15052993577442018517068),(27,65289410679054060817121415),(28,8892118859784725340299),(29,15704481907),(30,102265051619472),(32,581888040229869106081342677015),(33,579414275919232283902443528284),(34,3210089279036695240729),(35,563003285641101341),(36,544755279586764154399802687632),(37,9298240006266356342923),(38,15436013683),(39,9298280538107340922913),(40,106115422748825),(41,15436013598),(42,136351656657006),(43,1121502421831860254),(45,67078129041473),(49,12483526800),(50,117570212826463366564462609),(51,8188248174),(53,138550948356211),(54,128655813894240),(59,83567246057496),(60,193132550029904561722414415878),(63,1040432681274695794),(65,1747451636638908488),(66,1837523629186318408),(67,2393606614692904121077043770417174),(68,15436529783),(69,1121531011953918104),(72,138554170097787),(73,1135035759159369752),(74,9187564043224099520687),(75,8855495606857878519947),(76,7084387462559870353440),(77,75264524660127113913163943),(78,837769596719267918),(79,8596934904364990783558),(80,8117288054694178087026),(81,869292046606090270),(82,16980123835),(83,284755528733781931557604548630),(85,98416492470406),(86,1012668200547315341819067424786),(87,15089702383366206349318),(88,15089589791726120427526),(89,138550948356126),(91,1058472918575931567),(94,4243043903368260214809),(96,16712024187),(98,15089589791725851959306),(99,819734300642762767),(100,105563317084184),(103,616550360370800208629348294688),(105,2064508),(106,1121502421832638609),(108,67078129066063),(110,94018043199622),(112,684594974263853073),(114,132504104402977),(115,1080969476168679482),(116,1121528813870047407),(117,391843957598208031),(118,128655813435498),(121,1121502420288675873),(122,544999333096513592),(124,1116971880478400527),(126,76473192036148784302735457),(127,12685074598),(130,4538444041465041969177),(131,1080964527627829306),(133,12886147105),(134,136901748514951),(138,1116998272918429726),(139,132504104411281),(140,1121528813870047398),(141,292187400209862864409110765590),(142,571983613073922112201414672415),(143,10470228001),(144,16980074681),(145,33551270554512859689377817),(146,864793391291850816),(148,14832591033),(155,1179681),(157,68311208512080539250507830),(158,1121464483446399006),(159,8486326493666399748127),(160,131951596822640),(161,4868360197752703267972972536873099),(162,2028471242300673572443619741220870),(164,64878904459323),(165,299617157061888157440742449174),(167,52896629219937262216929302),(168,626470502123646201640901672990),(170,100615582826610),(171,704571),(172,10201727009),(173,136352327729185),(174,7121289985399368458273),(177,76473450479681260552118304),(179,74960485185570016284041266),(180,127005875363990),(182,33551270559016459316748310),(183,68727396524142),(184,1121523315372531878),(185,129205167054875),(186,1139543212648169648),(187,71031291772820798623186975),(189,623996737554597334242812346424),(190,67078330368055),(191,12282388594),(192,12550824050),(193,194620672491619),(194,704545),(195,8670987630975894544551),(199,12013690994),(200,806192165813674015),(201,544983388365709337),(204,15053106169082507141192),(205,16712114290),(206,16980549746),(207,435792677224946847053548617758),(208,12215058455),(209,69820004526785198222139414),(210,9150666053678626365554),(211,9187518976984812757022),(212,292766415130451997),(213,126454038577241),(214,1135043461243691128),(217,9335137998012866322615),(218,136904701403248),(219,134154512908402),(220,436899746692046880),(221,4612230989720387518496),(222,8523233525602546958470),(223,5050901892951166086339330437234836),(224,129208120270962),(225,1053947878404218944),(227,138550948356192),(228,12281446447),(229,74962255793747676921192480),(230,1116998272918601778),(231,4538444025521720516633),(232,9187564043223495475352),(233,76473745654670719161221198),(234,15705333875),(235,134155587002482),(236,1139547609016713330),(238,1121523314500059289),(239,53332220182560),(240,53332488683552),(242,6899906535767266295839),(245,136354877882478),(246,114905475383328),(247,4058720588815833235470),(248,76473450461700954285629555),(249,56524071293057989585592434),(250,545000433883217976),(251,1134990677303369817),(252,545000433077911608),(253,1058442130236776587),(254,4095614081361433059353),(260,623996742055949714333826416672),(261,14295916658),(262,95665699864655),(264,797233351043711040),(266,14161174642),(267,4353949568684754903062),(268,53332488618016),(271,102816619585650),(272,1053944579198673031),(273,119309226369078),(274,9150670525388657983504),(275,67077927714903),(276,134704335569011),(277,15436898419),(278,67077591982135),(286,8117540287062387802246),(287,97311141625888),(288,10201784459),(291,1080990361923018823),(292,72544035516921804626026611),(293,56221765875489265890361375),(294,136903292018802),(295,828762948696735890),(296,139101174210705),(298,128658296488054),(303,101166211072023),(304,72542411802570718104207392),(306,67078128984143),(309,9187564043224904753297),(311,1139547607875911832),(313,35667554821614120716255263),(315,128655343706145),(318,131947301175326),(319,5313094682225368309782),(321,139102986150002),(326,623996741834588785449311748128),(327,129205167136943),(328,1121528813870317752),(329,338959623069977630874098122579106360377376),(330,136354877866095),(331,136355548946544),(332,106115422691473),(333,76171514199765411928932528),(334,16643973235),(335,139104060350578),(336,1053944575305826334),(337,100615582531607),(338,136903694671986),(339,3800425643785433899033),(342,126452025417838),(343,136901680873582),(345,102262836715550),(346,1058472918441672818),(349,61029405171737),(350,139104126623791),(351,1080969471202172961),(352,102814874550386),(355,1597554),(356,8892393609601316421777),(357,544999332425170969),(358,139100771729565),(361,1121515067021918362),(364,4169401057656271274009),(365,105565598990369),(366,78617229123610),(367,136903292051570),(368,35738154827808),(369,1121528813870293145),(370,8855495628299160641650),(371,60453449164196759454515347),(372,1139539913844646002),(373,139103389016178),(374,292180448849479570546172878870),(375,684599923609698330),(376,1116976278525452321),(377,136904365760626),(378,581901640830118012546023940122),(379,138546786869273),(380,581892876117889761751952605299),(381,13087801377),(382,16979828850),(384,106115422724210),(386,9298028294197614624798),(387,1135009368598495262),(388,14094377074),(389,128649974784033),(390,8117414171977224265882),(391,752166012648308758),(392,126456722931745),(395,1058472919582457970),(398,7651319838),(399,61026049728537),(400,13423403142),(401,136899466248281),(403,1117021362931589240),(404,1053948422791110682),(405,9150404751430273728542),(406,1139543209426755758),(407,15168151666),(408,16443170982),(409,16711819465),(410,1099007517198532722),(411,69520318709038622393761814),(413,136903694426226),(415,131953609867318),(417,102262836715616),(419,9150666050924544901176),(422,873798944769122442),(424,1116994970424598617),(425,8670843515787348926634),(426,12886081569),(427,1134992874514653262),(428,9187564043225710067856),(429,1085496716571312273),(430,1035927976699158551),(431,128655343706142),(432,824242854582894678),(435,1085473625686122641),(441,72541157423973705854484504),(448,16107307089),(454,1121528813870317682),(455,837769594504372278),(458,71031550081329405268262944),(459,1522279351851835410),(462,15168135282),(464,1117021357898145879),(466,1080966175351324704),(468,436896997979717657),(470,16980476089),(471,56523849499723059985375257),(473,136904768495730),(475,10201276494),(476,14094409842),(479,1040455772025577647),(489,544988887400505376),(490,102816619372694),(491,1040432681274720409),(493,1080943081916399648),(501,4353724365611158724633),(502,6899906522572792053874),(506,842273745968218226),(509,9335137998015349407858),(510,1134990677236408344),(512,9297861653862831292448),(515,9187307306702277894169),(517,1135009370343432208),(520,828762947891159155),(522,12550750362),(523,1058448729051324530),(525,76473745627626580267622553),(526,139104060145778),(528,129208120131698),(530,61963241226527355190780044),(531,9298240006267967332527),(533,136905372786914),(534,136904903041135),(535,292766964819165209),(536,128655343607866),(537,15705358563),(538,75264229273460227956981792),(544,1085484072456175761),(548,12953297049),(549,37178822911735626803634198),(550,6715263409007521685530),(559,138555109113945),(566,436896998114123801),(567,119303521927200),(573,37178933583177474428526617),(575,4612231017210728374301),(577,12214255649),(578,95667646251142),(579,139104932790425),(580,1139544862318485697),(583,837753100084658209),(584,1099007517198622834),(586,1053944579600900150),(587,12282175635),(588,1121523313090437255),(591,120959835725851),(593,1135009370880303128),(600,119303521828896),(602,302093037066712476841127903264),(603,6457126128996608892950),(606,9335137998012799221935),(607,72846488553457116522078378),(612,941305654273114137),(619,139103053217825),(621,52779712512022),(629,563003285641371677),(652,1040455771018903687),(659,55009666959184380121309201),(671,15053101678128404447290),(675,436881601528569878),(676,702630267856855070),(679,517962341498273814),(680,1121530462130888874),(692,138550948356174),(693,463919145969901590),(695,833234654902837280),(698,549505682912428097),(700,69822624243666292723646496),(703,72846414577303797266989072),(704,2028471242300489109506482273075206),(707,139104932823256),(710,131951596798041),(711,1121530462466408600),(714,72542264228618128427761696),(717,129205704024239),(719,1121528813870399705),(720,1139543212648243401),(723,1058442681200550027),(724,120960373571611),(726,4464575984431777832985),(729,8670843516337842946223),(730,124804368777350),(732,3187043),(735,3579060195904907878425),(740,864776898751496253),(742,132506923581645),(745,80273610948638),(752,15705006203),(771,136904768413846),(799,16107036719),(815,544983387358937113),(816,4464643554371925901368),(834,896269657999597593),(841,9150666051479267565703),(842,100617059246215),(852,1116992773347090489),(856,16712007869),(858,1085473625619161241),(859,1116998272919207993),(878,102262702284858),(908,6604479378817808588825),(943,1121530462198112440),(964,16108011631),(966,581890458266250536892253683846),(967,126449676247070),(968,9298194943326745714759),(973,391845605254864921),(974,1139543212648104124),(977,1058448728514674830),(978,1121523864255873177),(979,828762948495417479),(980,1121525515402305711),(985,1053944577587634200),(989,16644882551),(991,136351656632407),(994,134705946517679),(1006,106663165255814),(1009,4243043903368260165654),(1011,864771402066083904),(1012,80273610948704),(1018,819735405792378934),(1022,139103053611202),(1023,136351656386614),(1024,1116998272918749241),(1026,16643973216),(1032,16107036702),(1034,15435948128),(1037,1062978718233223343),(1042,1085473625686343855),(1051,15839289450),(1058,1121528813870399688),(1059,1040432130981970062),(1060,15435948062),(1061,15704383518),(1068,15503745190),(1072,15435948118),(1086,4612231017210057261081),(1088,396364600662482975),(1089,15705358447),(1090,828762948562706567),(1093,9187451429043555246234),(1096,12550873242),(1097,6567734513308464062525),(1098,136355548889177),(1100,1116994970424639603),(1103,1135043453391888414),(1105,136351924822074),(1107,4612230989720387510304),(1109,128655343706208),(1114,806209208243904534),(1116,752166012715458582),(1119,4464621029226963279897),(1120,102816284008587),(1124,1085497266260017296),(1127,8486011236745889906720),(1131,129207784300683),(1132,1139544862318485724),(1136,4353949547791953354774),(1137,139102986403957),(1138,16980476124),(1140,436892596644823057),(1141,1085497268072218825),(1149,15704383535),(1150,102262836715598),(1151,12885540897),(1155,1035933474257379361),(1157,16712007896),(1164,12953452704),(1169,436884901674221593),(1171,4464621029226963206169),(1177,85214298890262),(1178,391830761847865369),(1180,126456320352314),(1181,16980345011),(1182,126456722677824),(1185,544971293066723360),(1187,1121528813870252208),(1192,436896997308817433),(1198,6862706752261812838422),(1199,131957099716687),(1203,355801964828868625),(1210,1040432681274515591),(1211,391843406298734618),(1216,128655746220065),(1218,136902150979741),(1227,1040428282691068039),(1231,69823804902845401920643094),(1236,128655746261056),(1237,126456723005504),(1246,139104932921527),(1248,4353868498392762802201),(1249,16108044399),(1253,9187523493234663153830),(1264,12886179873),(1266,116009685147786),(1272,68727396507755),(1273,1121528814205984976),(1275,15435948079),(1276,544971293066526745),(1278,15704383584),(1281,1085494517279613073),(1285,139104932790456),(1287,136902151200944),(1290,131947905556510),(1292,544988885588344857),(1301,75264635322574957228515506),(1303,76171476923422911161360416),(1305,391843406298734606),(1310,544983389170819097),(1315,128655075172406),(1320,869298093920854161),(1322,139104597278907),(1323,391830761847857166),(1325,139104932823227),(1329,103366643630131),(1336,121509458231453),(1341,1085495067505336465),(1346,136355146301551),(1347,102816619511958),(1348,136903694917815),(1349,8744815161660094955674),(1351,16644243545),(1355,824254950485975175),(1359,1049458024417689794),(1360,136905372786904),(1364,1121515617918664857),(1367,136902151209136),(1368,14564253847),(1369,1035927981665935530),(1373,5050916748228279694518374927654944),(1377,4353949547791886106646),(1385,8892150395978708860944),(1387,136903694672038),(1402,1085463728604979342),(1407,103366643761299),(1410,68727597850734),(1414,69823804902845401987997718),(1415,873796744135131270),(1416,1040432681274695830),(1428,1040455770549117063),(1433,1121502422637977753),(1445,508960090113040416),(1446,355810211233259542),(1447,396364601467789343),(1454,8855274910679088496667),(1459,824256600088977543),(1461,7158178970498392998043),(1463,1135039612953886896),(1465,127008760971398),(1471,131951059804241),(1480,1058470170803527855),(1491,1053944579198673062),(1498,139104932954299),(1502,1139544862318485692),(1508,4464548963385379913745),(1510,129208119345182),(1514,58639839069350577686372486),(1515,508960090381475872),(1519,1121531011081502914),(1525,14564303000),(1526,563003285104230429),(1530,72846488431799445993488416),(1531,508942495779250208),(1564,68725718106141),(1573,8670811983992216232071),(1576,102816686727318),(1583,102816686727334),(1588,842274297670353043),(1590,1040432681274720431),(1596,4612217506962810355762),(1601,139104932995265),(1613,517946396499173398),(1616,102264782405655),(1630,134703195054263),(1635,6442901527),(1646,1139539910891790493),(1664,783669768019501078),(1666,797205857883873312),(1667,1121530463808970936),(1669,132506923409578),(1670,15704383574),(1679,864786790261981206),(1683,129205167055002),(1703,106115422896282),(1717,3209999211442194341917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082668 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c430580d50025 0xd404180af00ca 0xc2c3ad8691079a 0xcc365874301ae) (w 0x642c040658cee 0x25da038c1df064a 0xcc365830b00ca 0x1d0c1e787730cee)) (q (w 0x1b2c06b86e5042e 0x3b43a186770066 0x3f43ba804307fe 0x2d3c03883c480cb) (w 0xc2c03289770206 0x19dc3a180d701da 0x1b2c372875b0d22 0x1dd402183ff0066))) (q (q (w 0x1d0c1858a3301fa 0x10e33b80330d96 0xe0c1c2857f0edd 0x1c61078d4e80cb) (w 0x35c519801704ad 0x2ccc32a80b100e2 0xc2c34883cf0ee6 0x3b433b80330d96)) (q (w 0xca407b80430e86 0x3d200bc30b03c2 0x98c144877309ce 0x10c05287750e86) (w 0x2c618581e080e3 0x2c401a80650431 0xc2c3ad801700e2 0xb1418640178e86)))) (q (q (q (w 0xfe4201865502c2 0x1dd419480f7002e 0x4200bc043014a 0xfe45454043916a) (w 0xc4c2208abb11d6 0x32f427e80a90db6 0x90424289e517d6 0x181c148852b031a)) (q (w 0x1c2400f827b0232 0x447d863f13ee 0x298a00fc72d038a 0x1b6c32580eb021e) (w 0x1cb41338c9b09d6 0x2aba032c72b0196 0x1b040328d1f040a 0x6c358842b003e))) (q (q (w 0x1cec31f88fb13ee 0x32c3968147076e 0x1cac0e280010c4e 0x1b0456186da803f) (w 0x11d40bc80330552 0x7c2158171040e 0x1ac42b2801313ee 0x1c619984c11216)) (q (w 0x1c410087a90131 0x189c15d866d0196 0x7a4395872d0e76 0x9ec65e852c8133) (w 0x5400e870d0153 0x1b1428a805a8163 0xef405640e38dee 0x2f5c2c640ad81a2))))) (q (q (q (q (w 0x7dc27d8a8e81a3 0x118c06840ed8c56 0x189426b87fd0c4e 0x3b42c383f90a52) (w 0xf24547862b03ee 0x3b607980c881a3 0x19a07ec8911115 0x18a4286854107fa)) (q (w 0x2a840d5416181a2 0x63625084ab0b1a 0x65e3138a8f0792 0x582076c0ed0c55) (w 0x15bc1484161832e 0x15e42c641978792 0x189428881ab032e 0xadc54780ed0c52))) (q (q (w 0x19c06880330c42 0x65e30f8a8f004a 0x2bc0cc81b90109 0x684098813500e6) (w 0x1864316861f032e 0x18a431583cd0796 0x3b430b862701a2 0x22442964073951e)) (q (w 0x21616f819b07e2 0x58454783c900e6 0x16341c681aa80e7 0x58403984a10956) (w 0x1ce54783c90c4e 0x2a3c03983d10161 0xabc54740af8792 0x1c4454783c90152)))) (q (q (q (w 0x2a6057873d0a1a 0x2c639e850d055d 0x1d642c381291415 0x172421740d18792) (w 0x5dc03686f701fa 0x136c177801301ee 0x33433880b101a2 0x2a3c1e480a90d8a)) (q (w 0x2a6057873d00e6 0x24640ff8285080d 0x4e40c2810b02b2 0x2a60398a8f0152) (w 0xf241e882a50029 0x1ce0548073151e 0x2be012822d0e79 0xf2405782a50d89))) (q (q (w 0x21403980a9151e 0x1ce0548a8f0792 0x2a3c1e4818d076d 0xa74033407380e6) (w 0x2be44882d28153 0x3360d787c50aa1 0x4c31f845d13ed 0x346485842d019a)) (q (w 0x19a076c1770025 0x3f631486370a0e 0x4a094c7bf00cd 0x2d34098816182e6) (w 0x5ce337872b003a 0x30c00e812118a1 0x15d401d874b02e6 0xa743a486f5160a)))))) (q (q (q (q (q (w 0x29c33e41218066 0x24d20c6c7390eae 0x1bac0b0c04502c2 0xec0cbc7390cfa) (w 0x112c16541998a76 0x6640dcc2710357 0x66614e8073004e 0xa7429d81b9032d)) (q (w 0x27020dcc03b00e6 0x6e437b8667127a 0x666019829d0332 0x19b45a581b30cf1) (w 0x32c650866b0ce2 0x14cc29d80d30332 0x1cc09080a90076 0x198c05386c48243))) (q (q (w 0x29e0c6817d0d82 0x14ec01d81970029 0x11ec13680ea831b 0x6aa075c38f0566) (w 0x63407580a50d6e 0x684053853301a6 0xa740398121002a 0x3ae1788756814f)) (q (w 0xbdc052848f0685 0x3ac0be85330a76 0x29c08580330906 0x12bc05b8012814f) (w 0x743958d0d10c2 0x12341bb8bf481d7 0x6240a741218752 0x1ce40fe867c82fb)))) (q (q (q (w 0x220c18a83be831b 0x12341e2801303aa 0x13241388bf5057a 0x34a0ccc29d031a) (w 0x634138819910fa 0x12bc0b480128333 0x30c065866d1092 0x9c425a81410332)) (q (w 0x3ac0c68563053a 0x26aa0ccc0a700e6 0x4a0d5c033004e 0x32c13884af02fa) (w 0x19c43ab872d102a 0x29c07581ab0332 0x19f4091873881d7 0x19042df86b882fb))) (q (q (w 0x4c41282cf0586 0x1b04331833f095e 0x5f4131826d0d6e 0x1cc05380eb002a) (w 0x7f44ae86c08333 0x1b6a0d9c1a1002a 0x3ac0d941b98246 0x220a0d9c199014e)) (q (w 0x58c0ea8685133e 0x250c1588064838b 0x50436081c501a6 0x6842b184b503fa) (w 0x29c075801502fa 0x5f60cc8073053a 0x48c37980a502f5 0xa7403981b302fa))))) (q (q (q (q (w 0x6640758015014e 0xb0c10085b282f7 0x326c33283950cce 0x204442584af0026) (w 0x5ec331866b0cda 0x3ac0d080a70332 0x23840bb86de82f7 0x1cb413684af0026)) (q (w 0x19c43ab86c513fa 0x3ac00a81a102f6 0x2462075c0a7053a 0xc7c009817b83fe) (w 0x3ac09c810b02b2 0x87c1d740a7814e 0xc644e040eb84e2 0x666043876a82fb))) (q (q (w 0xea45d3837f0449 0x32c2b5876b0312 0xad20d9c74900e6 0x72a03fc07f02fe) (w 0x114009807f0366 0x29c039856b0ed6 0x1d2433e80cb0e72 0x71602280128367)) (q (w 0xc220b0c1610e71 0x87c636889107e2 0x6cc2b5876b038a 0x1d2439c867d0196) (w 0x4ea0d9c0a700e6 0x87c12281c10a32 0x4ca09dc01d082e 0x5cc062806f01f6)))) (q (q (q (w 0xb3432685750a7e 0x1a340ab801d0a82 0x1be235872b0cde 0x1934087889313f1) (w 0x1eec03780d309d6 0x7410f80730276 0x6cc01986f5014e 0x30c196825c80df)) (q (w 0x1d45fb8297026a 0x1bd42ba811d0026 0x87c395866f0066 0x224c50c4075803a) (w 0x34c275864d021e 0x1bd4138807300ea 0x1bc00881b30066 0x1d6053801d043e))) (q (q (w 0x4403a87bb0ae9 0x7437a821f00de 0x1be0d98033014e 0xe4419a84e503e9) (w 0x1d61388507039e 0x1cc0138bcd00ce 0x103c46c40c58a0e 0x1104330806309ca)) (q (w 0x123441b829f17ea 0x91c1e240fb88d6 0xd1a08ec0cb0a0e 0x3ec062811d05b2) (w 0x6cc037850704e2 0x19d2099c073014e 0x3ec0998679117e 0x314283807304e2))))))) (q (q (q (q (q (q (w 0x3ee05381b300de 0x3ec33380cb066d 0x314283803300e6 0x3ee05381b300de) (w 0x9c450c854301e9 0x1bea099c50700ce 0x5ce33386f3054e 0x31407d80d30266)) (q (w 0x6cc01980a700e6 0x48433c40c580de 0x34c5e68675124e 0x3ee138813301d6) (w 0xac009810f1a4d 0x29c06280fb0392 0x31603781b30066 0x141c2ba817f0021))) (q (q (w 0x3ec013817281f7 0x1cc0d9806f018a 0x1d22013c033014e 0x4ec430406f831a) (w 0xe9c07a40c59a1a 0x6400485cb072e 0x40c0808a3d078a 0x1a2c36d8935026a)) (q (w 0x31406581fd01d6 0x6ac18e806f04e2 0x29c03980270aca 0x9e1e2873c8013) (w 0x22ac18c82e90e9d 0x3ac03381c7004e 0x1cc39686710196 0x1d5c402873d014e)))) (q (q (q (w 0x9e01980090dee 0x2054257807f0025 0x2401389fd0e5a 0x26019810b014e) (w 0x9e34281c11619 0x1b04037c2ed03bd 0x543df80730cc6 0x34a062c0090342)) (q (w 0x6a429b865b05fa 0x16e375867d00b6 0x47416c80290e61 0x34c0b1806700ea) (w 0xf12014c0730266 0x16c0148bcd0f1e 0x1efc05380730d52 0x31400481a1002a))) (q (q (w 0x1ce41fd81ca8053 0x16e033853701a6 0x19f402d817d0ed5 0x9a02dc6eb0e72) (w 0x24f44a8402784da 0x3ae123895080eb 0x12240758455119d 0x1d408281f909ca)) (q (w 0x1d61368067004e 0x2542075c26d0345 0x19c03a80eb0f22 0x1efc039802900b6) (w 0x29c16381a1002a 0x19a014c0c50012 0x10c033405b864e 0xd7c0c880108087))))) (q (q (q (q (w 0xa402d826d00ce 0x2400a87bf018a 0x29c01381608053 0xa400481a1002a) (w 0x11400a4027818a 0x1cc2022c01501da 0x65c02280ed0b5a 0xa2c0048015004e)) (q (w 0x2542013c0c50052 0x29c0138bcd0f1e 0x9e0628009002a 0x29410786b704a5) (w 0x1efc03381ad0022 0x1c640084045802a 0x543df804500ce 0x31401480090342))) (q (q (w 0x9b40214029804e 0x31401380290cfa 0x240d080150f7e 0x540fe86c0804f) (w 0x16042364029863a 0x25dc51981030032 0x6e41d48325069e 0x1cbc345895103c2)) (q (w 0x9c014831d0246 0x1cc0538009002a 0x10e0ce8a548053 0x10c1ab810f0581) (w 0x48c0f083f90052 0x29c0398027063a 0x1d3a013c009002a 0x7e432f8193087a)))) (q (q (q (w 0x1d5c033826d0346 0x82c50183128053 0x295c03484210c0a 0x7043a980130b9a) (w 0x27f440a84a1095e 0x1b1439686710052 0x1cc0d080270e22 0x2400a87bf014e)) (q (w 0x19c1288304804f 0x29c31d810b02b2 0xaec00480150f7e 0xa60138153028e) (w 0x19c25080e50ea5 0x47c17e8301038e 0x1efc053872d0216 0x240138029002a))) (q (q (w 0x9e2b586c88013 0x1ba014c31d00cd 0x18dc283804380e6 0x2403b862b0c52) (w 0xf0a022c6270c2e 0x141c037405b8296 0x24022862080d3 0x7841fc893a808b)) (q (w 0x684061825d00e6 0xeb4004862b00ee 0x1cc5a58633091a 0x188403b862b0c4e) (w 0x83203ac0450012 0x19a053c2631622 0x7d405380c5827e 0x141c03983fd09ce)))))) (q (q (q (q (q (w 0x2403b86290c6e 0x141c03f820c814f 0xfd203fc507018a 0x185403f84a3021e) (w 0x1d406980a709d6 0x1dc02280c30342 0x1cc30b86270c56 0x2431086370c52)) (q (w 0x4c16884bc808b 0x6845a58b4d0c66 0x18ac01980730c2e 0x243138009008a) (w 0x47c128815880eb 0x18da03ac04500ea 0x394034c61700d2 0x18a431580330342))) (q (q (w 0x1de02280730012 0x1dc31984a11609 0x2403a86390c6e 0x39406c863280ef) (w 0x1a408f83010946 0x1cc31581a100ee 0xcc31486370a0e 0x189c0048075008a)) (q (w 0x129c2ba40458012 0x18c431486370a0e 0x189c00480450076 0x15d2034c0090c42) (w 0x188431486370a0e 0x240228631094e 0x87c0b3861c80eb 0x1d43d98011041e)))) (q (q (q (w 0x11431486370a0e 0x24313800900d2 0x24c05287b280d3 0x1a4004804501fa) (w 0x1a4253862680d3 0x2600480450c62 0x13462f81891a01 0x9ec286801d002a)) (q (w 0x143400a80090e56 0x5413d8c50808b 0x13ac3264069803a 0x114061806880eb) (w 0x512022c0090a1a 0x7840ef872f0d16 0x4d401f801900de 0x2200cc3c30262))) (q (q (w 0x153a01fc045055e 0x22442c740698032 0x2452d84fb07ce 0x34a01fc03f00ef) (w 0xfe022803f02de 0x8541fa810d01bd 0x87c00481d907e2 0x3402022c015003a)) (q (w 0x97406f8c6903e6 0x87c004827b021a 0x1fe3958015003a 0x114087807501a5) (w 0x1fc06183f50e7a 0x1cc00a801d0dea 0x5fc5154045807e 0x1d613d819b05e6))))) (q (q (q (q (w 0x2fac295820b153d 0xa940cd824d04f6 0x1fe00480750e2a 0x24e01f80450a22) (w 0x240398d070b29 0x2344a386cc814f 0x49c1bb837d02d6 0xea41f883e30256)) (q (w 0x29c18482370472 0x1b043628073019e 0xfc0cd80450a2a 0x23604980890012) (w 0xc4c15584610d61 0x6045f583f10416 0x24046808505be 0x24c28a86bf0112))) (q (q (w 0xf12046c03f008a 0x24e2b5872d0032 0x29e065807300fe 0x24c398806f0e9d) (w 0x11404680a68127 0x6407140a7807e 0x3160658025078a 0x3661e1839105bd)) (q (w 0xfc41f088910ebd 0x66c04282df0756 0x1cc06c40858012 0x1cc06280df8012) (w 0x114065808d014e 0x31b201fc03f0012 0x1e72022c1690156 0x22e40a7408d8b42)))) (q (q (q (w 0xc41338252814f 0xc240db852d041e 0x159403983c30722 0xa42055c0090336) (w 0x4c2045cd070116 0x2a5c1d584790b52 0x163c0b883e1077e 0x2b5c55889c3008a)) (q (w 0x5a4074827b0662 0x1bca022c0090312 0x1f8c36f406580ca 0x34c03281230dee) (w 0x1ac4485808d0446 0xfc004807308ba 0x1bca032c01d0196 0x39c250821307d6))) (q (q (w 0x2362b28141067e 0x19448581d50b3d 0x1cc022808d08ba 0x74065803f0012) (w 0xa6c12c8070808b 0x9ec4de86070116 0x7406580650232 0x1174257870911f6)) (q (w 0xfc02280130c7e 0x1ea40ea40458012 0x1052032c45d0856 0x126c0d7881b07e6) (w 0xd62032c0651386 0x18fc22e801f040e 0x2fac0328013095e 0x114004807701a2)))))))) (q (q (q (q (q (q (q (w 0x80c442401f807e 0x90c024821d001e 0xed41d884fd04f6 0x1e2022c0091512) (w 0x232404089c10636 0x11dc02280ff03b6 0x40c08083f7026a 0x1e6c098864b01ee)) (q (w 0x1cc434580cb0aca 0x17344fb801311ae 0x7f438488830456 0x7c3c48861102a) (w 0x2a241d583b1007e 0x18452b40458012 0x11423e84bb03c6 0x27dc00984630626))) (q (q (w 0x1c24441822b0b9a 0x1e24430881503fa 0x116004803f003e 0x8d427e809907c1) (w 0x114485829b0a56 0x8ac2e681d304f6 0x7f438488830012 0x7c3c48861102a)) (q (w 0x24e405e86c1007e 0x26ac430881503fa 0x2e42022c03f003e 0x114024cd2707e6) (w 0x8ac44189f70026 0x26a200fc03f003e 0x2400d807f0156 0x32c21d801f007e)))) (q (q (q (w 0x11600f8085003a 0x5fc13d8215049d 0x32c0558009049a 0x7c02289ab10c2) (w 0x341409e401f807e 0x77c1bb8a15128e 0x19c400480730cca 0x105423a81d4807f)) (q (w 0x2854087842b13e6 0x11c0ef863b06ee 0x19c401f80770cfe 0x7c333800900e6) (w 0x97c04f8606807f 0x9ec039856b0186 0x1162b581a10012 0x19b433786750f1e))) (q (q (w 0xfc026801f00e6 0xfe01f801f1092 0x69a023c43b00fd 0x198c49181df03d2) (w 0x1cc3388667008e 0x11e01f801f0012 0x2403380850049 0x11c01f801f00a6)) (q (w 0x42c00f80471092 0xb443fe88e2803f 0x113c211846109a2 0x95c0bc885908a2) (w 0xe9419f83150426 0x320c05280250a9e 0x54286800900e6 0xd9c2f8403f8066))))) (q (q (q (q (w 0x152450a82cf01c2 0x1cc0f081df00d2 0xcc00a850d0342 0x9fc0ff8a0e808f) (w 0x19c439680130162 0xfc069804709b6 0x7c01981a10012 0xcc21a83b2807f)) (q (w 0x2403985150876 0x11e00f8033002a 0x38422e8a7b0be1 0xddc1e28019142a) (w 0x24039804703be 0x7c01981a1002a 0x6c0364047807e 0x19c43968b4d0026))) (q (q (w 0xcc0d08009008e 0x153a01fc03f003e 0x5403980930f1e 0x11e01980890342) (w 0x19c00480df0049 0x540d08089008e 0xfe00f803f0066 0x11e004828504dd)) (q (w 0x14e1d9801b0859 0x8d400984af0131 0x25404581d103aa 0xa1422e842b1a0e) (w 0xea2038c0470012 0x2741678a5116fe 0x1de39680130066 0x1dc0328beb01a1)))) (q (q (q (w 0x18fc0a080130942 0x54004804700e2 0x14c00f8033007e 0x11e01f801f0012) (w 0x209416780cf0139 0x8045598285035e 0x1e244fb88150026 0xcc00480731106)) (q (w 0x4e023803f003e 0x47a01fc20b036d 0x4e400f8009130a 0x181c0d040138026) (w 0x117403480090186 0x240398b4b0c66 0x189c30b86290a1a 0x4c064862b0026))) (q (q (w 0x11e2558226803f 0x94060848d1769 0xdcc00983fd0012 0x7c3178627008e) (w 0x324315862900e6 0x1454037401f8026 0x1cc03a861d0342 0x185c31386290012)) (q (w 0xc6402240538026 0x14c31785110956 0x4c313862900e6 0x4c00f80c90c56) (w 0x187428a8042803f 0x68430b86270c52 0x7c00480f30066 0x15e2004c0130c56)))))) (q (q (q (q (q (w 0x3dc4ba8bd50562 0xbd41478a87112a 0x5433786f503e2 0x14cc22f81af0b36) (w 0x405483510076 0x79442340138012 0xec0048001035e 0x44c0c5800e803f)) (q (w 0x8469387a30222 0x5dc3ff40218b36 0xec0048001003e 0x841e7867106a2) (w 0x2a401d83510026 0x19ba009c0090002 0x10e00a801d003e 0x41c1a18b4b11f9))) (q (q (w 0x2400081f1003e 0x7e29980d30a76 0xe3c44c805b0249 0x4c407b8414808b) (w 0xa740228053835e 0xf9c52a40458076 0xe3c0d787c5082a 0x34c01d804501ae)) (q (w 0x24000801f0a66 0x4e05480430026 0x7e01d80b70565 0x7c001c1150005) (w 0xec00986670566 0x4e00480010152 0xa040c4841100cd 0x7e00980090002)))) (q (q (q (w 0x7e00f82270029 0xdfc4a382030be1 0x10e3368377142a 0x14cc2cd841b01a5) (w 0x4c00f80c1004a 0x752009c0090002 0x1a545b9834d03f6 0x24000801f8312)) (q (w 0x7e00f8008808b 0x19600982270309 0x14ec0698cdd05b5 0x2784032803b0a66) (w 0x4e00480010026 0x861d083cf0041 0x2410d827907ad 0x30c0d884b680cb))) (q (q (w 0x21640048169069a 0x1a545b981d50312 0x2400081890012 0x2dac4748ad280d3) (w 0x6bc69386bf01ee 0x2f242fb40718d82 0x159408d40738d82 0xeec1f380b480eb)) (q (w 0x2405f823b045e 0x11fc06940778736 0x57c047864102ea 0x2fc03b80ef01e2) (w 0x169c1ad83130fea 0x1cc1018a03132e 0x30c35f82230012 0xcfc03886b900ea))))) (q (q (q (q (w 0x1b143ff8a470d82 0x4c00480010da2 0x1b6a038c069002a 0x1de06b88a302da) (w 0x15940b6805b0e71 0x26a203cc01501ae 0x4010807900a6 0x1c406b80130012)) (q (w 0x28ca010c069002a 0xb9a03cc3cf01f2 0x29c405d800f047a 0xd6c01c815f0626) (w 0x1e41018a03132e 0x151c250865b0ef2 0xe841e787250e72 0x35c00480010792))) (q (q (w 0x1a400a802100ee 0x73203cc0710026 0x84c00a80d702da 0x4c010807700f2) (w 0x86034801500e2 0x27f40298c9b0dbd 0x1c406b80211002 0x240008069002a)) (q (w 0x3a404b40218026 0x317c42c8b0f0862 0x62424c8b1118da 0x2a82029c0090502) (w 0x128403a86e70792 0x5435c86db01ae 0x1d655086cc80e3 0x270a03bcaa112bd)))) (q (q (q (w 0x1fe06680799542 0x2060ea88451385 0x1fc1ee803102ee 0x14c03880150012) (w 0x2ec49981be8063 0x326c131852d0452 0x55c06b8009036a 0x2a842a38657000a)) (q (w 0xc40ab80d70942 0x12841e4807500ee 0x14e1118074800b 0x1402980d702d9) (w 0x1601881570942 0x20c2dc818318f1 0x14b4069834909ca 0x24143848703ba))) (q (q (w 0x159423582130876 0xf3403c87090e5e 0x14e0ab83c90796 0x1c6098849f0785) (w 0x240ee8341081a 0x151c32587090aca 0x14e029815701ae 0x14c040407580f2)) (q (w 0x14360807507ba 0x24000803100d2 0x149a002c0210026 0x113c30282871396) (w 0x2a84554809b04d6 0x27f4250875308ba 0x1439e87110e5a 0x4c00480010042))))))) (q (q (q (q (q (q (w 0x199c0328002800b 0x227c63c80d28007 0x3fc6368bbd041e 0x2dcc21182790662) (w 0x8600481890d2a 0x34a018c1511021 0x45433180310376 0x19f400186650042)) (q (w 0x204442586670aca 0x10c2588aa08007 0x1440886710006 0xe00980090002) (w 0x2400e836107a9 0x1b7c0bb86c4800b 0x278408784148043 0x2400081af0006))) (q (q (w 0x11cc23c84be8063 0x14c1878b7280a7 0xc4c084839b07ee 0x265c1ad8a710fce) (w 0xafc1088a030072 0x15940048001029a 0x35c00988ff0942 0x1142418213030a)) (q (w 0xb6c17d835513c2 0x2c32018c0030062 0x4241cd83f700a6 0xc8453887e90626) (w 0x280c01c899706b6 0xc440087530406 0x114250848301ae 0x4c004800111fe)))) (q (q (q (w 0xbec1aa89e1030a 0x23fa018c00302b6 0x4c0188981094e 0x9ac3d240318006) (w 0x2415f804588ba 0x194022875280cb 0x2400088ff0942 0xc00982fb06aa)) (q (w 0x30c58640318062 0xb8c05a815b022a 0xb9c1fb823100a6 0xc4c05c81090736) (w 0xd6c1908a710ba6 0x280c01c8483132e 0x4c408801f0406 0xbec1aa89e10272))) (q (q (w 0x2400080310006 0xe00980311096 0x22002c0050029 0x7e46b8013869a) (w 0xc611580490495 0xc400f859b0db1 0x7e11588d7000a 0x3417f80dd0901)) (q (w 0x2434a8013001b 0x11c1ae403191ae 0xf3c0494045826a 0x1b02029c12f01f2) (w 0x11340298a33008a 0x7c29d8031009a 0xc11588d7000a 0x1b7a00fc0090002))))) (q (q (q (q (w 0x52400480010092 0x7c40a804d0456 0x7b40ba401f8006 0x1b6c36e804700d6) (w 0x235c00286e30dd6 0x14e00480010456 0x80c0d7859b06a5 0x14e02986de80cb)) (q (w 0x5e413980470d91 0x4022806115ea 0xc29d804d0012 0xf3c06b805a808b) (w 0x11437987390d82 0x14c46b8005009a 0x7c10180650062 0x2400080030456))) (q (q (w 0xc640a8066800b 0x194029853b000a 0x4001804d0406 0x11a002c01f0012) (w 0x7437186db0492 0xfcc625878c808b 0x166c5c8818707aa 0x402288d70012)) (q (w 0x982022c22b0012 0x12437586db0dba 0x1411580090002 0x11400a80210006) (w 0x7c00180090002 0x143c48149000a 0x2f7a002c003009a 0xa1c3d2852d08c6)))) (q (q (q (w 0x3200fc0091552 0x173400f4007800e 0x446b8007000a 0x36001822b0012) (w 0x343c4804d055d 0x296a00fc003000a 0x7c5c8842707ca 0x240008005001a)) (q (w 0x19a002c0030456 0xc02688490566 0x240008049000a 0x952002c0030456) (w 0xc002803b009a 0x4c407b80ae800b 0x22041e4800d81ae 0xb6c66e89e0803f))) (q (q (w 0xec299853b01a6 0xab400280090002 0x12ac47f40218006 0x140018021120e) (w 0x1440a8020800b 0x59448c40038006 0x24002c03d03fe 0x112400440218006)) (q (w 0x44c16e82f88077 0x105457f80f707e6 0xec01081af0586 0x5ec09b40458006) (w 0xc02280478272 0x2408b803c808b 0x2435a80030076 0x2fb432b40498006)))))) (q (q (q (q (q (w 0x1440b2838113e2 0xcc00a850d0012 0x8405280d30006 0x1b400b803b0092) (w 0x11c02280030012 0x5e00480010006 0x400184490041 0x11c00040218012)) (q (w 0x67c33e40458012 0x15c0518c3902ba 0x19c4224863b0586 0x8414580a501a6) (w 0x5c00180090002 0x9e40bf825a8007 0x5e00180090312 0x24143819b1a0d))) (q (q (w 0x124401140218006 0xc14182d5033a 0x12606b80a6808f 0x72026c269014d) (w 0x75c2aa40518252 0x14e001832f033a 0xb0202dc2030591 0x80c59440618006)) (q (w 0x85418b81bd0d26 0x70421088d707de 0x19600480010006 0x674220893b007d) (w 0xc5b784c70ffa 0x35c1348b0c807f 0x14418e8a85148e 0xfc22380530122)))) (q (q (q (w 0x80c5d382210642 0xb1c015801d1406 0x1940018001002e 0x14201fc009007a) (w 0x142008c2310022 0x270c00880230122 0xf40018065007e 0x460048001002e)) (q (w 0x9f421a8b5d12ed 0x8414383c90a56 0x5c008833b0336 0x2421d801d0002) (w 0x16a008c00313c2 0x27f40334023853e 0x4ac2e6805e807f 0x235c1f883e3034a))) (q (q (w 0x7042108065065e 0x2405d80010006 0x16e00182fc80a3 0x17e3ff80730da1) (w 0x3e41e780191101 0x1efc02f80d71466 0x240008017003a 0xadc195405f86aa)) (q (w 0xd5402f86650cce 0x34c0048001002e 0x3a02dc01100b6 0x80c53882210142) (w 0x16c0af80391406 0x416380110176 0xa32007c0030012 0x1efc069820913e2))))) (q (q (q (q (w 0x27c415f4039803a 0x11c06980391302 0x743df8051001e 0x440048001002e) (w 0x4b41f883b8801f 0xf6c0af805d084a 0x2aa40238a71009e 0xcec01083c907ba)) (q (w 0x4405d800f0036 0x3e0018009058e 0x14445589fd01c5 0x400b800f0022) (w 0xfa008c01d0012 0x145400880250036 0xc00b800f0d8a 0x3e00e80090002))) (q (q (w 0x7a42aa82b105c1 0x16d40db85a707c6 0x5fc175819d0f4e 0x40018279092e) (w 0xf44f0802b0012 0xc17e80090006 0x1d3c043872c8023 0x4a00bc68f0ce2)) (q (w 0x2ca009c2030b4e 0x16403380f70262 0xd1403d804b0362 0x1eec0aa834d0186) (w 0xc16380130f12 0xf44f080090002 0x6e008800f0012 0xf3c1e983f900e1)))) (q (q (q (w 0x1eec00e81eb052a 0x1eec00180288043 0x861aa800f0042 0x2cc2b489670815) (w 0xd1400b83550042 0x40aa834d0186 0x3c3dd801d0012 0xd540018011058e)) (q (w 0xd140a185a68023 0x9e41a687a70fba 0x4400980090002 0xb1c00480010036) (w 0xbf403140118006 0x10436040138006 0x1234011401781ae 0x6e00480010006))) (q (q (w 0x16d410a818f036d 0xc0ce8053012e 0x860ca80090002 0x79c016846f006d) (w 0x6dc20e823308ea 0xf8c3fe83b90612 0x1f4029819d07f2 0x278400480010042)) (q (w 0x4416380130036 0x2aca009c00f0006 0x155423a82b1047e 0x674004800111ca) (w 0x1b1200dc0530006 0x1b7c338864f1ad6 0x2784015801b0026 0x3c0088003003a))))))))) (q (q (q (q (q (w 0x1ce2009c00305fa 0x9a00dc6db114e 0x8600e86c10ffe 0xc02686970331) (w 0x1eec00e80090002 0x220200dc0d30036 0x6c49e8703079e 0x7400180170042)) (q (w 0x460098011001e 0xc008831d060d 0x46009800f0f76 0x23fc188853704c9) (w 0x3c3dd801105b6 0xc2008c01301a6 0x1eec0098011038e 0x342c2324011801e))) (q (q (w 0xf7455481b10a56 0xc152834d0336 0x4e00482810002 0x1e181800b000d) (w 0x1c008800f0025 0x2241e48092800f 0x740038017001e 0xc19d400b8006)) (q (w 0x4400580138012 0xc44191856a8017 0x2400b800b11fe 0x44007801d0006) (w 0x940018029000e 0x3c00880070112 0x3c3dd8255000f 0x1dac04387388017)))) (q (q (q (w 0xc04983cf0d2e 0xc15187bb003a 0x7aa008c00f0012 0x1c44180111156) (w 0x9dc0334011801e 0x1eec00388830022 0x1c44182a1001e 0x122008c00f0f76)) (q (w 0xc9c24a801784d2 0x24000800b0386 0x3c3dd8007003a 0xd7c2ba400b8022) (w 0x220c00586670cfa 0x2e00787bb000e 0x220c005827703d5 0xbca005c00f000e))) (q (q (w 0x3c00384330006 0x22403340118016 0x3c00388830022 0xfb2003c00b004a) (w 0x4441fa400b8006 0x23045b3800b01b6 0x240008003043e 0x3e00380550017)) (q (w 0xac008c10f00c1 0xe7200dc0070006 0x2a1200ec0030382 0x3c00d8a47002e) (w 0x543df80090002 0x3e003801d0016 0x3a00bc9670bed 0x3e003801d0bc2))))) (q (q (q (q (w 0x54001831d0251 0x74005800f0bc2 0xbc550400f800e 0x4001859b05ca) (w 0x145400b401b8012 0x860638134802f 0x36005800d0029 0x8400683c900dd)) (q (w 0x1c0058015002e 0xa4c5544017801e 0x145435f80130792 0x2c00a80090002) (w 0x1bc1e480128043 0x5c010800b002a 0xd200bc00f000e 0xdfc0f781df015a))) (q (q (w 0x1a0c36385f7018e 0x9ac19f402181ae 0x8400983c91552 0x5c06b86bf148e) (w 0x2c00a80090002 0x4e00780070036 0x35c28a8019003d 0x341e4800b002a)) (q (w 0x3c00580130d82 0xc8c0ef4013800e 0x2400080130086 0x362009c00f0006) (w 0x331c28a800d0792 0x3c00986710d8a 0x1c00580150006 0x10541f881b68017)))) (q (q (q (w 0x6bc00181810f8a 0xe72007c0090002 0x3e001800f0866 0x2782005c00b000e) (w 0x1e003800b0022 0x1c00480050001 0x1c14c8008800b 0xec00280a5145e)) (q (w 0x2e0038033002a 0x1b400e80650079 0x24000803b0016 0x34320400b800e) (w 0x1b42008bed0792 0x294172805701a6 0x25403183810516 0xec005828901aa))) (q (w 0xcc00480010006 0xec0034001800e 0x40074003800a 0x380450006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h86 h90 h95 h109 h111 h125 h128 h184
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1217,Z2344,(R Z3906 u103 103)⟩,⟨Z353,Z1430,(R (R Z2752 u119 119) u125 125),Z3981⟩,⟨Z630,(R u98 (R u65 Z1694 65) 98),(R Z3012 u114 114),Z4076⟩,⟨Z938,Z2021,Z3321,Z4167⟩⟩,⟨⟨(R u65 Z115 65),(R u90 Z1267 90),(R (R Z2460 u47 47) u176 176),Z3925⟩,⟨(R u1 Z424 1),(R (R Z1473 u31 31) u157 157),(R u63 Z2814 63),Z4020⟩,⟨Z713,(R (R Z1794 u103 103) u107 107),(R Z3096 u188 188),Z4098⟩,⟨Z1025,Z2117,Z3503,Z1025⟩⟩,⟨⟨(R u1 Z207 1),(R u90 (R u82 Z1334 82) 90),(R Z2616 u179 179),Z3944⟩,⟨(R Z507 u66 66),(R Z1525 u26 26),(R (R Z2906 u119 119) u128 128),(R Z4038 u103 103)⟩,⟨Z781,(R u109 Z1886 109),Z3177,(R Z4118 u107 107)⟩,⟨(R u18 Z1081 18),(R (R Z2191 u47 47) u171 171),Z3641,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),Z2681,(R Z3963 u79 79)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1630 u31 31) u160 160),(R (R Z2961 u123 123) u125 125),Z4057⟩,⟨Z815,(R u98 Z1950 98),(R u63 Z3237 63),Z4149⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2271 u107 107) u112 112),Z3849,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1230 u84 84) u86 86),(R u109 Z2362 109),Z3912⟩,⟨Z388,Z1439,Z2773,Z3990⟩,⟨(R u109 Z651 109),(R u98 Z1731 98),(R u63 Z3025 63),(R Z4080 u103 103)⟩,⟨Z961,Z2031,Z3385,Z961⟩⟩,⟨⟨(R u65 Z126 65),Z1274,Z2513,(R Z3929 u107 107)⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),(R u63 Z2821 63),(R Z4025 u112 112)⟩,⟨Z721,(R Z1824 u164 164),(R (R Z3118 u123 123) u128 128),Z4102⟩,⟨Z1046,(R u34 Z2128 34),Z3524,Z1046⟩⟩,⟨⟨(R u65 Z225 65),Z1344,Z2630,Z3948⟩,⟨Z518,(R u90 Z1532 90),Z2912,Z4044⟩,⟨Z785,Z1905,(R Z3200 u190 190),(R Z4122 u107 107)⟩,⟨Z1132,Z2223,Z3703,Z1132⟩⟩,⟨⟨Z309,Z1401,(R (R Z2699 u84 84) u114 114),(R Z3967 u79 79)⟩,⟨Z600,Z1646,(R Z2990 u26 26),Z4062⟩,⟨(R (R Z827 u79 79) u112 112),Z1965,(R u63 Z3265 63),Z4155⟩,⟨Z1182,(R u109 Z2307 109),Z3871,Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2374,Z3916⟩,⟨Z398,Z1456,Z2787,Z4007⟩,⟨(R u109 Z663 109),(R u98 Z1739 98),(R u63 Z3035 63),(R Z4086 u112 112)⟩,⟨(R (R Z965 u81 81) u84 84),Z2064,Z3488,(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u90 (R u82 Z1319 82) 90),(R (R Z2539 u81 81) u114 114),Z3935⟩,⟨(R u65 Z450 65),Z1500,Z2859,Z4030⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1829 98),(R Z3123 u128 128),(R Z4108 u103 103)⟩,⟨Z1065,(R u98 Z2154 98),Z3585,Z1065⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u31 31) u155 155),(R (R Z2646 u119 119) u123 123),Z3953⟩,⟨Z525,(R u90 Z1539 90),(R Z2934 u185 185),Z4048⟩,⟨Z789,(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),(R Z4136 u112 112)⟩,⟨(R (R Z1150 u31 31) u151 151),Z2230,Z3765,(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z317,Z1413,(R Z2726 u181 181),(R (R Z3972 u79 79) u112 112)⟩,⟨Z615,(R (R Z1656 u95 95) u128 128),(R u90 Z2995 90),Z4066⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1982 u47 47) u167 167),(R u63 Z3269 63),Z4159⟩,⟨Z1187,(R u111 (R u109 Z2315 109) 111),(R Z3897 u79 79),Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1260 u26 26),(R (R Z2456 u47 47) u176 176),Z3920⟩,⟨Z403,Z1467,(R (R Z2804 u86 86) u114 114),Z4015⟩,⟨Z681,Z1763,Z3075,Z4094⟩,⟨(R u18 Z973 18),(R u109 Z2096 109),Z3495,(R u18 Z973 18)⟩⟩,⟨⟨Z185,(R u90 (R u82 Z1328 82) 90),(R u34 (R u18 Z2561 18) 34),Z3939⟩,⟨Z486,Z1509,Z2897,Z4034⟩,⟨Z777,(R u98 Z1839 98),(R u63 Z3135 63),(R Z4112 u103 103)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2161 98),Z3633,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z244,Z1381,Z2670,Z3958⟩,⟨Z534,Z1617,Z2948,Z4052⟩,⟨Z795,(R u98 Z1943 98),(R Z3228 u125 125),(R Z4140 u112 112)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2242,Z3794,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z323,(R u90 Z1423 90),Z2745,(R Z3977 u79 79)⟩,⟨Z619,(R u34 (R u1 Z1668 1) 34),Z3003,Z4071⟩,⟨Z917,Z2013,(R u63 Z3273 63),Z4163⟩,⟨Z1197,Z2329,Z3902,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1218,Z2345,(R Z3907 u107 107)⟩,⟨Z381,(R u90 Z1432 90),Z2753,Z3983⟩,⟨Z632,(R u98 (R u65 Z1695 65) 98),(R u63 Z3019 63),Z4077⟩,⟨Z940,Z2025,Z3325,Z940⟩⟩,⟨⟨(R u65 Z117 65),(R u90 Z1268 90),Z2488,Z3926⟩,⟨(R u65 Z434 65),Z1478,(R u63 Z2815 63),Z4021⟩,⟨Z718,Z1799,Z3111,Z4099⟩,⟨Z1027,(R u34 Z2119 34),Z3505,Z1027⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1337 90),(R Z2619 u179 179),Z3945⟩,⟨Z512,(R u90 Z1527 90),(R (R Z2907 u119 119) u128 128),(R Z4039 u107 107)⟩,⟨Z782,(R u109 Z1887 109),Z3184,(R Z4119 u107 107)⟩,⟨(R u18 Z1087 18),(R (R Z2193 u47 47) u171 171),Z3661,(R u18 Z1087 18)⟩⟩,⟨⟨Z302,Z1394,Z2690,(R Z3964 u79 79)⟩,⟨Z565,(R (R Z1631 u31 31) u160 160),(R (R Z2964 u123 123) u125 125),Z4059⟩,⟨Z817,Z1955,(R u63 Z3238 63),Z4151⟩,⟨(R (R Z1179 u95 95) u119 119),(R u111 (R u109 Z2303 109) 111),Z3854,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1231 u84 84) u86 86),(R u109 Z2363 109),Z3913⟩,⟨Z391,Z1447,Z2779,(R Z3993 u103 103)⟩,⟨Z652,(R u98 Z1732 98),(R u63 Z3029 63),(R Z4081 u107 107)⟩,⟨Z962,Z2053,Z3388,Z962⟩⟩,⟨⟨(R u65 Z127 65),Z1277,Z2525,(R Z3931 u112 112)⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),(R u63 Z2823 63),Z4026⟩,⟨Z722,(R u98 Z1826 98),(R (R Z3119 u123 123) u128 128),(R (R Z4103 u103 103) u107 107)⟩,⟨Z1048,(R u98 Z2145 98),Z3553,Z1048⟩⟩,⟨⟨(R u65 Z226 65),Z1349,(R (R Z2641 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨Z519,(R u90 Z1533 90),Z2918,Z4045⟩,⟨Z786,(R u34 Z1910 34),(R Z3201 u190 190),(R Z4123 u107 107)⟩,⟨Z1135,Z2224,Z3706,Z1135⟩⟩,⟨⟨Z310,Z1403,Z2700,(R Z3968 u79 79)⟩,⟨Z609,Z1649,(R Z2991 u26 26),Z4063⟩,⟨(R (R Z828 u79 79) u112 112),Z1968,(R u63 Z3266 63),Z4156⟩,⟨Z1184,(R u109 Z2309 109),Z3872,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1248,Z2375,Z3917⟩,⟨Z399,Z1457,Z2793,Z4009⟩,⟨(R u109 Z664 109),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3036 63),Z4091⟩,⟨(R (R Z966 u81 81) u84 84),Z2067,Z3489,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨Z139,(R u90 (R u82 Z1322 82) 90),(R u34 (R u18 Z2551 18) 34),Z3936⟩,⟨(R u65 Z452 65),Z1502,Z2866,Z4031⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u98 Z1836 98),(R u63 Z3125 63),(R Z4109 u103 103)⟩,⟨Z1069,(R u98 Z2157 98),Z3602,Z1069⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u31 31) u155 155),Z2647,Z3955⟩,⟨Z529,Z1542,(R Z2938 u185 185),Z4049⟩,⟨Z790,(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),(R Z4137 u112 112)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2233,Z3771,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z318,(R Z1418 u26 26),Z2732,(R Z3973 u79 79)⟩,⟨Z616,(R (R Z1657 u95 95) u128 128),Z2997,(R Z4067 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1983 u47 47) u167 167),(R u63 Z3270 63),Z4160⟩,⟨Z1190,(R u111 (R u109 Z2317 109) 111),Z3898,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1262 90),(R (R Z2457 u47 47) u176 176),Z3922⟩,⟨(R u1 Z417 1),(R (R Z1469 u31 31) u157 157),(R (R Z2805 u86 86) u114 114),Z4017⟩,⟨(R Z694 u142 142),Z1766,(R Z3092 u188 188),Z4095⟩,⟨(R u18 Z981 18),(R u109 Z2097 109),Z3496,(R u18 Z981 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 (R u82 Z1329 82) 90),Z2594,(R Z3940 u79 79)⟩,⟨(R u90 Z497 90),Z1510,Z2898,Z4035⟩,⟨Z778,(R u98 Z1841 98),(R u63 Z3137 63),(R Z4113 u103 103)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2166,Z3635,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z275,(R (R Z1389 u95 95) u123 123),Z2673,Z3959⟩,⟨Z541,Z1620,Z2958,(R Z4053 u103 103)⟩,⟨Z796,(R u98 Z1944 98),(R u63 Z3232 63),Z4143⟩,⟨Z1156,Z2265,Z3817,Z1156⟩⟩,⟨⟨Z329,(R u90 Z1424 90),(R (R Z2747 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨Z620,(R u34 (R u1 Z1669 1) 34),(R u90 Z3004 90),Z4073⟩,⟨Z922,Z2016,(R u63 Z3274 63),Z4164⟩,⟨Z1200,Z2341,Z3903,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1228,(R Z2354 u45 45),(R Z3909 u112 112)⟩,⟨Z382,(R u90 Z1433 90),Z2755,Z3985⟩,⟨(R Z643 u45 45),(R u34 (R Z1729 u2 2) 34),(R u63 Z3023 63),Z4078⟩,⟨Z941,Z2026,Z3327,Z941⟩⟩,⟨⟨(R u65 Z118 65),(R u90 Z1271 90),Z2499,Z3927⟩,⟨(R u65 Z437 65),Z1479,(R u63 Z2817 63),(R Z4022 u103 103)⟩,⟨Z719,(R u34 Z1800 34),Z3113,Z4100⟩,⟨Z1038,(R u34 Z2122 34),Z3506,Z1038⟩⟩,⟨⟨(R u1 Z212 1),Z1341,(R Z2620 u179 179),Z3946⟩,⟨Z513,Z1529,(R (R Z2909 u119 119) u128 128),(R Z4041 u112 112)⟩,⟨Z783,(R u109 Z1898 109),(R Z3198 u190 190),(R Z4120 u107 107)⟩,⟨Z1129,(R (R Z2195 u47 47) u171 171),Z3670,Z1129⟩⟩,⟨⟨Z305,Z1399,(R (R Z2696 u84 84) u114 114),(R Z3965 u79 79)⟩,⟨Z592,Z1643,Z2965,Z4060⟩,⟨Z820,Z1962,(R u63 Z3241 63),Z4153⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 (R u109 Z2304 109) 111),Z3866,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1234 u84 84) u86 86),(R u109 Z2364 109),Z3914⟩,⟨Z393,Z1454,Z2781,(R Z3995 u107 107)⟩,⟨(R u109 Z653 109),(R u98 Z1735 98),(R u63 Z3030 63),(R Z4082 u107 107)⟩,⟨Z963,Z2056,Z3422,Z963⟩⟩,⟨⟨(R u65 Z128 65),Z1280,(R (R Z2537 u81 81) u114 114),Z3932⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),(R u63 Z2824 63),Z4028⟩,⟨Z723,(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),(R (R Z4105 u103 103) u112 112)⟩,⟨Z1063,(R u98 Z2148 98),Z3560,Z1063⟩⟩,⟨⟨(R u65 Z227 65),Z1351,(R (R Z2642 u119 119) u123 123),(R Z3950 u107 107)⟩,⟨Z522,Z1536,Z2919,Z4046⟩,⟨Z787,(R u34 Z1911 34),(R Z3203 u190 190),(R Z4133 u112 112)⟩,⟨Z1139,Z2228,Z3745,Z1139⟩⟩,⟨⟨Z314,Z1404,(R Z2721 u181 181),(R (R Z3969 u79 79) u103 103)⟩,⟨Z612,(R (R Z1654 u95 95) u128 128),Z2992,Z4064⟩,⟨(R u18 (R u1 Z833 1) 18),Z1977,(R u63 Z3267 63),Z4157⟩,⟨Z1185,(R u109 Z2311 109),Z3895,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R Z2381 u112 112),Z3918⟩,⟨Z400,Z1465,(R (R Z2801 u86 86) u114 114),Z4011⟩,⟨(R Z665 u79 79),Z1746,(R u63 Z3037 63),Z4092⟩,⟨(R (R Z967 u81 81) u84 84),Z2080,Z3491,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨Z172,(R u90 (R u82 Z1323 82) 90),(R u34 (R u18 Z2557 18) 34),Z3937⟩,⟨Z455,Z1503,Z2869,Z4032⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 Z1837 98),(R u63 Z3126 63),(R Z4110 u103 103)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2158 98),Z3613,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u31 31) u155 155),Z2652,Z3956⟩,⟨Z530,(R u90 Z1545 90),Z2946,Z4050⟩,⟨Z792,(R u98 Z1938 98),(R (R Z3226 u125 125) u128 128),(R Z4138 u112 112)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2235,Z3773,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z320,(R Z1420 u26 26),Z2733,(R Z3975 u79 79)⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),(R u90 Z2998 90),(R Z4068 u107 107)⟩,⟨(R u18 Z890 18),(R (R Z1984 u47 47) u167 167),(R u63 Z3271 63),Z4161⟩,⟨Z1191,(R u109 Z2320 109),Z3900,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u90 Z1264 90),(R (R Z2458 u47 47) u176 176),Z3923⟩,⟨(R u1 Z421 1),(R (R Z1470 u31 31) u157 157),(R u63 Z2808 63),Z4018⟩,⟨Z701,Z1782,(R Z3093 u188 188),Z4096⟩,⟨(R u18 Z985 18),(R u109 Z2109 109),Z3498,(R u18 Z985 18)⟩⟩,⟨⟨Z194,(R u90 (R u82 Z1331 82) 90),Z2604,Z3941⟩,⟨Z498,Z1514,Z2901,Z4036⟩,⟨Z779,Z1852,(R u63 Z3139 63),(R (R Z4115 u107 107) u112 112)⟩,⟨(R Z1075 u81 81),Z2179,Z3637,(R Z1075 u81 81)⟩⟩,⟨⟨Z288,(R (R Z1390 u95 95) u123 123),Z2678,Z3960⟩,⟨Z546,(R (R Z1628 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),(R Z4054 u107 107)⟩,⟨Z797,(R u98 Z1948 98),(R u63 Z3233 63),Z4145⟩,⟨Z1158,Z2269,Z3823,Z1158⟩⟩,⟨⟨Z332,Z1426,(R (R Z2748 u119 119) u125 125),(R Z3979 u79 79)⟩,⟨Z621,(R u98 (R u65 Z1689 65) 98),(R u90 Z3007 90),Z4074⟩,⟨Z934,Z2019,Z3317,Z4165⟩,⟨Z1202,Z2342,Z3904,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1229 u84 84) u86 86),(R u109 Z2361 109),Z3910⟩,⟨Z387,(R u90 Z1436 90),Z2767,Z3987⟩,⟨Z650,(R u98 Z1730 98),(R u63 Z3024 63),(R Z4079 u103 103)⟩,⟨Z960,Z2029,Z3328,Z960⟩⟩,⟨⟨(R u65 Z125 65),Z1273,Z2511,(R Z3928 u103 103)⟩,⟨(R u65 Z440 65),Z1490,(R u63 Z2820 63),(R Z4023 u107 107)⟩,⟨Z720,(R u34 Z1802 34),Z3117,Z4101⟩,⟨Z1039,(R u34 Z2125 34),Z3521,Z1039⟩⟩,⟨⟨(R u1 Z213 1),Z1343,Z2624,Z3947⟩,⟨Z517,Z1530,(R (R Z2910 u119 119) u128 128),Z4042⟩,⟨Z784,(R Z1901 u103 103),(R Z3199 u190 190),(R Z4121 u107 107)⟩,⟨Z1130,(R (R Z2196 u47 47) u171 171),Z3697,Z1130⟩⟩,⟨⟨Z308,Z1400,(R (R Z2697 u84 84) u114 114),(R Z3966 u79 79)⟩,⟨Z598,Z1644,Z2966,Z4061⟩,⟨(R (R Z825 u79 79) u112 112),Z1964,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z4154⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 (R u109 Z2306 109) 111),Z3868,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1235,(R u109 Z2365 109),Z3915⟩,⟨Z397,Z1455,Z2782,(R Z3999 u112 112)⟩,⟨(R u109 Z654 109),(R u98 Z1736 98),(R u63 Z3031 63),(R Z4085 u112 112)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2059 u103 103) u112 112),Z3445,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u90 (R u82 Z1316 82) 90),(R (R Z2538 u81 81) u114 114),Z3934⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),(R u63 Z2826 63),Z4029⟩,⟨Z735,(R u98 Z1828 98),(R (R Z3122 u123 123) u128 128),(R Z4106 u103 103)⟩,⟨Z1064,(R u98 Z2151 98),Z3582,Z1064⟩⟩,⟨⟨(R u65 Z231 65),Z1356,(R (R Z2645 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨Z524,(R u90 Z1538 90),Z2922,Z4047⟩,⟨Z788,(R u34 Z1916 34),Z3220,(R Z4135 u112 112)⟩,⟨Z1148,Z2229,Z3756,Z1148⟩⟩,⟨⟨Z315,Z1412,(R Z2722 u181 181),(R (R Z3970 u79 79) u107 107)⟩,⟨Z614,(R (R Z1655 u95 95) u128 128),Z2994,Z4065⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1979 u47 47) u167 167),(R u63 Z3268 63),Z4158⟩,⟨Z1186,(R u111 (R u109 Z2313 109) 111),Z3896,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1259 u26 26),Z2452,(R Z3919 u79 79)⟩,⟨Z402,Z1466,(R (R Z2802 u86 86) u114 114),Z4013⟩,⟨Z671,Z1751,Z3071,Z4093⟩,⟨(R u18 Z972 18),(R Z2089 u45 45),Z3493,(R u18 Z972 18)⟩⟩,⟨⟨Z176,(R u90 (R u82 Z1325 82) 90),(R u34 (R u18 Z2560 18) 34),Z3938⟩,⟨Z459,Z1504,Z2874,Z4033⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z1838 98),(R u63 Z3128 63),(R Z4111 u103 103)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u98 Z2160 98),Z3632,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1367 u31 31) u155 155),Z2655,Z3957⟩,⟨Z531,Z1606,Z2947,Z4051⟩,⟨Z793,(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128),(R Z4139 u112 112)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2240,Z3774,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z321,(R u90 Z1421 90),Z2736,(R Z3976 u79 79)⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R u90 Z3001 90),(R Z4070 u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2011,(R u63 Z3272 63),Z4162⟩,⟨Z1192,(R (R u109 Z2327 109) u125 125),Z3901,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u90 Z1265 90),(R (R Z2459 u47 47) u176 176),Z3924⟩,⟨(R u1 Z423 1),(R (R Z1471 u31 31) u157 157),(R u63 Z2811 63),Z4019⟩,⟨Z710,(R (R Z1793 u103 103) u107 107),(R Z3094 u188 188),Z4097⟩,⟨Z1023,(R Z2114 u107 107),Z3500,Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R u90 (R u82 Z1332 82) 90),(R Z2615 u179 179),Z3943⟩,⟨(R u90 Z501 90),Z1516,Z2904,Z4037⟩,⟨Z780,(R Z1877 u45 45),(R Z3149 u45 45),(R Z4116 u107 107)⟩,⟨(R u18 Z1077 18),Z2180,Z3639,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1392 u95 95) u123 123),Z2679,(R Z3961 u79 79)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1629 u31 31) u160 160),(R (R Z2960 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨Z814,(R u98 Z1949 98),(R u63 Z3234 63),Z4147⟩,⟨Z1161,(R (R Z2270 u107 107) u112 112),Z3847,Z1161⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1427,(R (R Z2750 u119 119) u125 125),(R Z3980 u79 79)⟩,⟨Z624,(R u98 (R u65 Z1692 65) 98),(R u90 Z3010 90),Z4075⟩,⟨Z935,Z2020,Z3318,Z4166⟩,⟨Z1216,Z2343,Z3905,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
