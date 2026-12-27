import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2380494 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436914790) (lf 90119) (lf 90119)) (lf 15637815465) (lf 16309215443) (lf 3473719)) (node (lf 43432789811215) (lf 92487031301390908245950482) (lf 14765605018) (lf 3482023)) (node (lf 819738705199775878) (lf 136901614280857) (lf 7181262891) (lf 128653330300956)) (node (lf 53328528793629) (lf 126457260597382) (lf 876603) (lf 117659958689846))) (node (node (node (lf 4765048839) (lf 136355683172466) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 14832836821) (lf 3547567)) (node (lf 6493974569610265067656) (lf 7852236853) (lf 1135028616360984732) (lf 3277179)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 1135037413527748780) (lf 15435874334)) (node (lf 88521156264080) (lf 8560262142083443769480) (lf 139104664395965) (lf 15435874362))) (node (node (lf 110511187370119) (lf 1360112928808026126) (lf 118761685926086) (lf 3342675)) (node (lf 14161191059) (lf 1396146124410372118) (lf 958565) (lf 85772107743256)) (node (lf 51129237069837) (lf 1441187618913452080) (lf 133605831098546) (lf 14362001443)) (node (lf 1876141) (lf 14832738507) (lf 3514795) (lf 639043))) (node (node (lf 10403045515) (lf 4362477613) (lf 53332287234073) (lf 3260771)) (node (lf 17044108140563) (lf 66524279136281) (lf 127558852591782) (lf 136349643374616)) (node (lf 8117288054694580748428) (lf 1745097) (lf 9298276040562678857908) (lf 105564793733166)) (node (lf 127005338427527) (lf 53331750412361) (lf 3227941) (lf 16912449614)))) (node (node (node (node (lf 1335431) (lf 16242221170) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 1089988771796639890) (lf 3359035)) (node (lf 25840603750407) (lf 133602945163411) (lf 68725987057749) (lf 3309941)) (node (lf 84628054252200188107210772) (lf 9150449853405433594024) (lf 129758144512202) (lf 286750)) (node (lf 53328528793617) (lf 7047028807) (lf 8389566557) (lf 126456051843126))) (node (node (lf 13355786375) (lf 11611234445) (lf 14832803989) (lf 3342661)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 1269787) (lf 35738221912093) (lf 202317387923504) (lf 16912449566)) (node (lf 1368227) (lf 15772262603) (lf 2040001) (lf 16912449594))) (node (node (lf 110512261177481) (lf 792729753094504590) (lf 1777753) (lf 3490135)) (node (lf 12013756563) (lf 828762948696850582) (lf 2007269) (lf 95667712540696)) (node (lf 88521223397525) (lf 12953559225) (lf 68727597867093) (lf 1876131)) (node (lf 56628540203047) (lf 15906513101) (lf 3522841) (lf 15704342595))) (node (node (lf 13624369291) (lf 106114751783085) (lf 136903762043081) (lf 3424615)) (node (lf 30238650327059) (lf 94298575369917379513745432) (lf 7047274569) (lf 10940022812)) (node (lf 8117414157133615890572) (lf 125358554317000) (lf 1693419988130267192) (lf 11677728814)) (node (lf 8486322021408760414342) (lf 5436465169) (lf 3162407) (lf 126458199326806)))) (node (node (node (node (lf 89070240874630) (lf 16913309820) (lf 89070240874630) (lf 89070240874630)) (lf 129204361715851) (lf 7852433491) (lf 3277117)) (node (lf 96216999387271) (lf 1089971177395601554) (lf 12839492372788570325020) (lf 3424633)) (node (lf 119307280507029) (lf 4094124059) (lf 1941613) (lf 475166)) (node (lf 53330676293661) (lf 14564270279) (lf 8389369917) (lf 138550679928886))) (node (node (lf 11208417415) (lf 15906349229) (lf 48934106488855) (lf 3244363)) (node (lf 1812111379) (lf 16443220149) (lf 106994141370980030466244642) (lf 9664151568)) (node (lf 32437673615379) (lf 106115557073053) (lf 7852679219) (lf 12215148598)) (node (lf 10773348927599370633250) (lf 1679437) (lf 3195139) (lf 12885688384))) (node (node (lf 1812062219) (lf 96768768655502) (lf 66526963769431) (lf 3375457)) (node (lf 10182981059645284720658) (lf 101167352037526) (lf 1612345848116297766) (lf 10201096216)) (node (lf 121506572230805) (lf 869298094524989600) (lf 136905641320661) (lf 16241279011)) (node (lf 100617059377319) (lf 8707854109071898132620) (lf 3522845) (lf 14362001486))) (node (node (lf 95118293049483) (lf 106114751783057) (lf 136903761928345) (lf 3211625)) (node (lf 47832447049751) (lf 136901614297269) (lf 136904835915977) (lf 105563585773596)) (node (lf 1288047087694594070) (lf 56630687948871) (lf 16712114361) (lf 128654538260526)) (node (lf 3825606697) (lf 14027423944) (lf 3440943) (lf 138552827412566)))) (node (node (node (node (lf 2617368583) (lf 138553901154406) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 14564368595) (lf 3440961)) (node (lf 88520417992845) (lf 4094107701) (lf 14832738461) (lf 3539321)) (node (lf 119307280490633) (lf 11584825526706189451290) (lf 139104127639757) (lf 14362001438)) (node (lf 88521223381137) (lf 15638077641) (lf 16980549853) (lf 14362001466))) (node (node (lf 84122371432583) (lf 26941189316623) (lf 1540279456911376406) (lf 3440975)) (node (lf 3422773267) (lf 31339772698647) (lf 1089999767986790562) (lf 15369109520)) (node (lf 10537361547) (lf 864795044384964764) (lf 133605898215603) (lf 12886237248)) (node (lf 1417385) (lf 6241787981) (lf 3326211) (lf 128655746220096))) (node (node (lf 9597722763) (lf 35737416622121) (lf 66526963769429) (lf 3514795)) (node (lf 117110136348821) (lf 66524279136309) (lf 128108608643239) (lf 10201374744)) (node (lf 103914386137229) (lf 811075) (lf 134706483601589) (lf 16912449571)) (node (lf 127005875314855) (lf 1504245711217672206) (lf 3490079) (lf 15435874382))) (node (node (lf 918828891648401546) (lf 864788446778294416) (lf 14832722075) (lf 3285391)) (node (lf 118207768879239) (lf 101717107875993) (lf 1925227) (lf 10469769244)) (node (lf 1318945) (lf 118210990497927) (lf 1024107) (lf 12214288438)) (node (lf 12416524455) (lf 14430150867) (lf 3277107) (lf 15704342624))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342629) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 14430134419) (lf 3506487)) (node (lf 43433863553039) (lf 92487031319405306755432466) (lf 120960373571738) (lf 3506545)) (node (lf 963853893275631750) (lf 106115288604825) (lf 130307900334283) (lf 133051376877596)) (node (lf 35736342749209) (lf 126458200121478) (lf 1702428836518248506) (lf 12214599734))) (node (node (node (lf 9597689991) (lf 138554706460786) (lf 9597689991) (lf 9597689991)) (lf 7315234829) (lf 16443449557) (lf 3178821)) (node (lf 7674566190327676371080) (lf 12416622771) (lf 53332287299617) (lf 3342715)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 7047094321) (lf 15704342558)) (node (lf 319523) (lf 1663051) (lf 1139544861982818492) (lf 15704342586))) (node (node (lf 110512261111943) (lf 97318524510375) (lf 118761685926038) (lf 3359063)) (node (lf 10403111059) (lf 101717107957927) (lf 1876195) (lf 10200793112)) (node (lf 51131384569883) (lf 1441187618913452064) (lf 2007157) (lf 14362632278)) (node (lf 1876149) (lf 15906480331) (lf 3547567) (lf 14362001475))) (node (node (lf 11476787339) (lf 35737416572945) (lf 66526963769369) (lf 3309923)) (node (lf 30238650343447) (lf 66524816023605) (lf 127008761233574) (lf 138548666662936)) (node (lf 8117414157133615939732) (lf 1876169) (lf 2039929) (lf 11677491246)) (node (lf 127005875298439) (lf 5436465225) (lf 3260709) (lf 14362083414)))) (node (node (node (node (lf 1204363) (lf 16643981413) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 1744981) (lf 3440955)) (node (lf 43432789794823) (lf 819754100241744018) (lf 53332555767837) (lf 3342709)) (node (lf 84628054252200188107210760) (lf 9150449853405299277976) (lf 129758144512170) (lf 1335326)) (node (lf 53330676293663) (lf 7047094345) (lf 8389566525) (lf 128655075131446))) (node (node (lf 10134610055) (lf 15906218155) (lf 9003002018649834406036) (lf 3162439)) (node (lf 7674638256168252833928) (lf 12416622741) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 17044376608787) (lf 68723839311901) (lf 202317119488048) (lf 11677319203)) (node (lf 1400995) (lf 13758980235) (lf 16913465536) (lf 12885450816))) (node (node (lf 110512261243017) (lf 96768768688294) (lf 53332287348821) (lf 3539287)) (node (lf 14161240211) (lf 101167352135846) (lf 1892455) (lf 100065759117336)) (node (lf 103914654638235) (lf 12953559217) (lf 68727597867061) (lf 15436374118)) (node (lf 88858040197222780681601030) (lf 14027432077) (lf 3244315) (lf 16241279043))) (node (node (lf 13624500363) (lf 97318524526737) (lf 119311441666201) (lf 3457383)) (node (lf 47830836371475) (lf 94300641405253634983526424) (lf 8121032777) (lf 95667980976156)) (node (lf 18144022454295) (lf 1630279) (lf 1693419988130136120) (lf 11677769774)) (node (lf 1384489) (lf 6510223437) (lf 3211559) (lf 128657222615126)))) (node (node (node (node (lf 1105927) (lf 128658296356966) (lf 1105927) (lf 1105927)) (lf 783720904639398026) (lf 6241853525) (lf 3350935)) (node (lf 79174434898054) (lf 1482805) (lf 16980353237) (lf 3449251)) (node (lf 101715094462601) (lf 3959840811) (lf 8389501005) (lf 12885426206)) (node (lf 53328528744465) (lf 15638012103) (lf 68727329366109) (lf 12885426234))) (node (node (lf 13355901063) (lf 15906218125) (lf 47834326425623) (lf 3293515)) (node (lf 3422724115) (lf 16443154581) (lf 133606435250403) (lf 105562780467216)) (node (lf 32437673615371) (lf 139101174472861) (lf 134706483716307) (lf 475171)) (node (lf 1384611) (lf 5436448843) (lf 3227907) (lf 12885729344))) (node (node (lf 5033287691) (lf 96218677297294) (lf 53332287348761) (lf 3440993)) (node (lf 86321931657363) (lf 100617260679318) (lf 1612345848116068390) (lf 10201186328)) (node (lf 103914386186381) (lf 581699) (lf 136905641320629) (lf 16241680498)) (node (lf 96218610196615) (lf 1504246261309063238) (lf 3359007) (lf 786510))) (node (node (lf 112710479093899) (lf 106114751766673) (lf 1117012018962530504) (lf 3342697)) (node (lf 100615582834835) (lf 106115288719529) (lf 136904835915945) (lf 10469531676)) (node (lf 1288047087694594062) (lf 98530627489893313900199942) (lf 16712016089) (lf 133052584837166)) (node (lf 3288670217) (lf 1728595) (lf 3457327) (lf 827488)))) (node (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 14832804051) (lf 3473729)) (node (lf 97316511015053) (lf 3825639445) (lf 16980353181) (lf 3187075)) (node (lf 119309428007061) (lf 1548349) (lf 139104127639725) (lf 786462)) (node (lf 106113677893785) (lf 15638143177) (lf 16980484317) (lf 786490))) (node (node (lf 92918464454791) (lf 1360113478899417126) (lf 1540278906820018198) (lf 3457359)) (node (lf 5570256915) (lf 1396146674501828646) (lf 827491) (lf 133050571571216)) (node (lf 85772310036618) (lf 1135011022027194524) (lf 134156727894226) (lf 1335363)) (node (lf 1482921) (lf 7315529805) (lf 3350935) (lf 133053792796736))) (node (node (lf 10403029131) (lf 3288719401) (lf 53332287332377) (lf 3539297)) (node (lf 954862087250813074) (lf 35737953558553) (lf 127008828350631) (lf 126454038577176)) (node (lf 121508719730837) (lf 696397) (lf 139104664330421) (lf 16912769148)) (node (lf 127004935774343) (lf 1712209) (lf 3522847) (lf 15704342606))) (node (node (lf 918828892453707914) (lf 1466419) (lf 14161633435) (lf 3375473)) (node (lf 118209782161559) (lf 136901614297257) (lf 7315742819) (lf 10469810204)) (node (lf 18144022470681) (lf 127007083520135) (lf 1024059) (lf 105565330604086)) (node (lf 11342766217) (lf 133605092925651) (lf 3309875) (lf 16241279072))))) (node (node (node (node (node (lf 1138823) (lf 15705350250) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 133605092909203) (lf 3522871)) (node (lf 25840603750411) (lf 133602945179827) (lf 14094516378) (lf 3539313)) (node (lf 963870385950048390) (lf 136902151184537) (lf 130307900137643) (lf 136349911810076)) (node (lf 53328528793625) (lf 1646665) (lf 2072701) (lf 12214640694))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 11879686315) (lf 14564368533) (lf 3227973)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 1585320401323098192) (lf 3416479)) (node (lf 7969822190145161576584) (lf 35738221977629) (lf 202317388120144) (lf 16241279006)) (node (lf 417827) (lf 43435877294091) (lf 2072825) (lf 16241279034))) (node (node (lf 92919001391241) (lf 97318524477583) (lf 118761685827734) (lf 3424599)) (node (lf 12013723795) (lf 101717107957911) (lf 1908965) (lf 10200834072)) (node (lf 85835946946058649289785356) (lf 1441187618913386528) (lf 66528306159701) (lf 786467)) (node (lf 1026919682631073954) (lf 13758980237) (lf 3490065) (lf 786499))) (node (node (lf 13624270987) (lf 4362477609) (lf 136903762043093) (lf 3342691)) (node (lf 47830836387863) (lf 66524816023593) (lf 1908841) (lf 10469228572)) (node (lf 8117414157133615939724) (lf 1745101) (lf 66527500640313) (lf 11677581358)) (node (lf 6715398561535624495238) (lf 6510223439) (lf 3309861) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 16644874360) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 5973385299) (lf 3473723)) (node (lf 43433863667727) (lf 8929043885775664726162) (lf 53332555702301) (lf 3252619)) (node (lf 84122774184073) (lf 4094124083) (lf 129758144315562) (lf 11677319198)) (node (lf 53328528777241) (lf 7047159881) (lf 8389501021) (lf 133053121708086))) (node (node (lf 11208351879) (lf 15906250925) (lf 1761367) (lf 3342663)) (node (lf 1204243) (lf 16443187381) (lf 1859683) (lf 9663922192)) (node (lf 17044376608779) (lf 95509714816837451367415836) (lf 1990771) (lf 11678277678)) (node (lf 1466531) (lf 15772246155) (lf 3162371) (lf 12885540928))) (node (node (lf 900812294115631238) (lf 792729753094504590) (lf 66526426882133) (lf 3244381)) (node (lf 14161436819) (lf 101167352135830) (lf 57731273252903) (lf 10201022488)) (node (lf 86322065875085) (lf 12953526449) (lf 112434676543674628493180980) (lf 15704342563)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 3326235) (lf 16643981379))) (node (node (lf 7453250302387237781643) (lf 106114751783081) (lf 136903762043033) (lf 3506535)) (node (lf 30238650327047) (lf 106115288719541) (lf 8121032745) (lf 100066027552796)) (node (lf 18144022421519) (lf 47834058006599) (lf 1693419987324829752) (lf 15369355310)) (node (lf 3288670247) (lf 6510223433) (lf 3326247) (lf 133055269191766)))) (node (node (node (node (lf 1006706695) (lf 133056342933606) (lf 1006706695) (lf 1006706695)) (lf 1053936882281627786) (lf 7852466261) (lf 3375425)) (node (lf 95667109314694) (lf 4094074931) (lf 14832803997) (lf 3473785)) (node (lf 119307817394325) (lf 3959840795) (lf 8389500973) (lf 548894)) (node (lf 53330676293657) (lf 13490512009) (lf 68726792364093) (lf 548922))) (node (node (lf 13356032135) (lf 8707709976289488486540) (lf 1540279456911474758) (lf 3342667)) (node (lf 1812127763) (lf 9002857885867424759956) (lf 1053968771944571042) (lf 9664315408)) (node (lf 10404224881745549475850) (lf 139100905971869) (lf 134706483716275) (lf 1335354)) (node (lf 1417379) (lf 6241755211) (lf 3285391) (lf 15369502784))) (node (node (lf 2885902347) (lf 1450033) (lf 66526426882121) (lf 3473761)) (node (lf 99516339658901) (lf 1515577) (lf 1612345298024710182) (lf 117657945423896)) (node (lf 121506840682645) (lf 614467) (lf 139104664576213) (lf 16643981347)) (node (lf 127005338443943) (lf 1504246261309063182) (lf 3440927) (lf 827470))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 1117012018828214424) (lf 3244397)) (node (lf 118207768879251) (lf 106115288719513) (lf 1049465172316979368) (lf 10469621788)) (node (lf 1288047087694561294) (lf 98531217821732469624815622) (lf 1121530463204868280) (lf 136351119769646)) (node (lf 7046897705) (lf 47834460741651) (lf 3506479) (lf 1876064)))) (node (node (node (node (lf 2617434119) (lf 136355146301546) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 16443416787) (lf 3506497)) (node (lf 97316510998665) (lf 7852204085) (lf 139103053717661) (lf 3219847)) (node (lf 119309428072601) (lf 35738222026805) (lf 130307900154029) (lf 827422)) (node (lf 106113677893777) (lf 14564270217) (lf 16980484285) (lf 827450))) (node (node (lf 110510650499207) (lf 1360113478899417102) (lf 119311441748167) (lf 3490127)) (node (lf 10134659219) (lf 1396146674501828630) (lf 860261) (lf 136349106503696)) (node (lf 1286173) (lf 1581121) (lf 134156727894194) (lf 639011)) (node (lf 1876137) (lf 7315628109) (lf 3449251) (lf 136352327729216))) (node (node (lf 11476770955) (lf 4362477615) (lf 66526426865689) (lf 3162467)) (node (lf 954862087519248530) (lf 66524816023607) (lf 127558852821190) (lf 128653061865496)) (node (lf 121508719730829) (lf 11953940565911115726914) (lf 9298276040563618513108) (lf 100067235512366)) (node (lf 100617059360903) (lf 53331750412365) (lf 3178789) (lf 16241279054))) (node (node (lf 1171471) (lf 32439284441139) (lf 14765670602) (lf 3441009)) (node (lf 118209782145171) (lf 136901614297241) (lf 7315742795) (lf 15369207836)) (node (lf 18144022470673) (lf 127008023044231) (lf 942187) (lf 12214362166)) (node (lf 15637749927) (lf 16309199059) (lf 3359031) (lf 16643981408))))) (node (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 16309182611) (lf 3211577)) (node (lf 43432789794827) (lf 133602810945683) (lf 1810525) (lf 3277173)) (node (lf 1253401) (lf 136901614182553) (lf 129207851638955) (lf 138548935098396)) (node (lf 35736342749201) (lf 5436416071) (lf 8389566573) (lf 15369420854))) (node (node (lf 11208302727) (lf 12684992683) (lf 16443482325) (lf 3293509)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 1585320401323098144) (lf 3383707)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 202317388120112) (lf 16643981342)) (node (lf 811043) (lf 12175328511995280900106) (lf 2072769) (lf 16643981370))) (node (node (lf 110511187435657) (lf 96218744414351) (lf 118211594469526) (lf 3473751)) (node (lf 14161207443) (lf 100617327796375) (lf 1941733) (lf 10939990040)) (node (lf 85837127663781805736280084) (lf 1441187618644951072) (lf 66528306159669) (lf 1335392)) (node (lf 1368103) (lf 14832771277) (lf 3326229) (lf 15435874371))) (node (node (lf 11476885643) (lf 4362477585) (lf 119311441764505) (lf 3359079)) (node (lf 47832447000599) (lf 66524816023577) (lf 8121032807) (lf 10469269532)) (node (lf 8117414155484147122316) (lf 1876173) (lf 1693419988130267224) (lf 117659421818926)) (node (lf 8486285992611741450374) (lf 53331750412305) (lf 3326245) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 16912449637) (lf 1335443) (lf 1335443)) (lf 129204227498123) (lf 6241820755) (lf 3522875)) (node (lf 96216999387275) (lf 1089970077883973778) (lf 68725987057693) (lf 3375481)) (node (lf 101715094462613) (lf 4094124075) (lf 129207784521898) (lf 12214255646)) (node (lf 53328528777233) (lf 14027399367) (lf 8389500989) (lf 136351656640566))) (node (node (lf 13355835527) (lf 12684992653) (lf 48934106587159) (lf 3162443)) (node (lf 1543675923) (lf 12685058197) (lf 106993846205060452603936802) (lf 95667175669776)) (node (lf 32437673631771) (lf 106115557138589) (lf 7852679267) (lf 12214255651)) (node (lf 1859747) (lf 128656552321162) (lf 3187075) (lf 117660629778496))) (node (node (lf 1138699) (lf 96768768688270) (lf 53332287348809) (lf 3318163)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 1612345848116297798) (lf 105563317338136)) (node (lf 103914386186389) (lf 12953526433) (lf 139104933028083) (lf 15704809578)) (node (lf 88859811120682653817520134) (lf 15906480269) (lf 3391773) (lf 16912449603))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 136903762026649) (lf 3539303)) (node (lf 47830836371463) (lf 101717107974297) (lf 108807751456828358694338600) (lf 10469457948)) (node (lf 17044242358287) (lf 56630151028807) (lf 16712114409) (lf 126455514972206)) (node (lf 3825541159) (lf 6510223377) (lf 3359023) (lf 136353804124246)))) (node (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 1053937981793255562) (lf 7852499029) (lf 3408193)) (node (lf 82209907429036952849072140) (lf 7852171315) (lf 16980353229) (lf 3506553)) (node (lf 101715094446217) (lf 3959775259) (lf 110016824868412175078228012) (lf 639006)) (node (lf 53330676293649) (lf 14564335817) (lf 16980549869) (lf 639034))) (node (node (lf 7305658333200028598407) (lf 1433647) (lf 1540279456911474710) (lf 3359055)) (node (lf 5570224147) (lf 1499191) (lf 1089997568963535010) (lf 9664462864)) (node (lf 10537361555) (lf 139100905906333) (lf 134706483585203) (lf 12885426211)) (node (lf 1482915) (lf 7315497035) (lf 3293443) (lf 126456722931776))) (node (node (lf 5033517067) (lf 3288719405) (lf 66526426882073) (lf 3490145)) (node (lf 117108525703317) (lf 35737953558581) (lf 128108608643271) (lf 10201333784)) (node (lf 103914654638221) (lf 680003) (lf 139104664576181) (lf 16644333688)) (node (lf 100616656707719) (lf 1504246261309030414) (lf 3473695) (lf 1876046))) (node (node (lf 112710479126669) (lf 797232803100295312) (lf 14832787659) (lf 3342701)) (node (lf 100615582834823) (lf 136902151184567) (lf 1117020815994978472) (lf 117658213859356)) (node (lf 1288046537603203086) (lf 127008023060679) (lf 1024115) (lf 138550143057966)) (node (lf 11879653543) (lf 12470512450370236071954) (lf 3522863) (lf 15435874400)))) (node (node (node (node (lf 4764917767) (lf 138554169589866) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 14295916693) (lf 3522881)) (node (lf 97317584773261) (lf 4094074901) (lf 139103053652125) (lf 3244411)) (node (lf 6789122479188201341064) (lf 35738222026797) (lf 139104127393965) (lf 1875998)) (node (lf 106113677861009) (lf 15638012041) (lf 139104664527069) (lf 1876026))) (node (node (lf 92919001325703) (lf 1360113478899384334) (lf 119311441748119) (lf 3539279)) (node (lf 12013707411) (lf 1396146674501730326) (lf 893029) (lf 138548129792016)) (node (lf 33537051025429) (lf 35738222010417) (lf 134156727763122) (lf 1335374)) (node (lf 1482925) (lf 14027432139) (lf 3482023) (lf 138551351017536))) (node (node (lf 13624254603) (lf 3288719377) (lf 66526963769417) (lf 3228003)) (node (lf 1237015) (lf 66524279136297) (lf 127558852821158) (lf 133051108442136)) (node (lf 6936696433977169445004) (lf 1679561) (lf 9150688575524852891828) (lf 11677417518)) (node (lf 127005875364007) (lf 5436465229) (lf 3195173) (lf 16643981390))) (node (node (lf 25840603766799) (lf 63225878470707) (lf 14765670554) (lf 3457393)) (node (lf 118209782145159) (lf 106115288703129) (lf 7181459531) (lf 126454307012636)) (node (lf 35736342749213) (lf 117661167575174) (lf 942139) (lf 12214452278)) (node (lf 12416589993) (lf 14295916691) (lf 3424567) (lf 16912449632))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec413c4bf0a2d 0x97c13387609053 0x1abc12e86b29057 0xf941e9482b9056) (w 0xd4c1ac84ce905b 0x68c0d384d0905f 0x20ce1cb83689063 0x185441ac6a70ccd)) (q (w 0x174a41cc4d5106f 0x20ee30a85d38d4e 0x139c3fe483d82e2 0x1a9c30a483f8fee) (w 0x15a42df86949083 0x170c30f48438cd6 0x211634986908c3f 0x1a4c33e48478c32))) (q (q (w 0xe5c23a48498d22 0x213625984dc9097 0x17ba427c46b06d1 0x1a4c32948518d4e) (w 0x214e25586918d22 0x62c25548558ad6 0x2166273856690af 0x5d442dc5d30ca1)) (q (w 0x217e353868e90bb 0x133c430c8350d1d 0x1822431c4e710b2 0x16fc33546098d4e) (w 0x17be42085ee8cd7 0x1342420c85f0bf9 0x7f427b48439086 0x219e1df883290cb)))) (q (q (q (w 0xb32434c6a70cf5 0xb4a435c0f30512 0x21b6144854109b6 0x19d22edc5c30bb5) (w 0x145c2f0886f8d1a 0x145c437862490e3 0x19642e2451786ba 0x11f429985088b8b)) (q (w 0x21ce428867a90df 0x175a43ac25d068d 0x111243bc5f30d02 0x80c165487981f2) (w 0x1ada43dc1d909c2 0x14aa0c3c18b030e 0x19ec1a384ab0aca 0x13822b2c6150ca2))) (q (q (w 0xb7415d487d83c2 0x110c211853a90ff 0xab42b0488187f6 0x96c27685269107) (w 0xe3c1cb8444910b 0x199e4348666910f 0x22262b688490a4d 0x93c445c0650a19)) (q (w 0x21de43b8172911b 0x1852447c2a30515 0x77c26f48918c12 0x22562a7853e9127) (w 0x225e3d483330f25 0x195a44cc7430021 0x227630e889b8cb2 0x1a0431d489f8952))))) (q (q (q (q (w 0x18f632c863c8c77 0x12a22dec5bd0bfd 0x4e400845ff90b6 0xd12340c735026e) (w 0x1d6c008489f913e 0x1ce639c80109143 0x423a3c7470021 0x119c42747358e6a)) (q (w 0x228e2008440909f 0x422f9c5bf0be5 0x1a9c2fe47498e92 0x229e423856a914b) (w 0x180a454c8a50c29 0x1a4c32246038b82 0x10e4455c5d50c8b 0x190e3538642915b))) (q (q (w 0x16f42ea48af8d1e 0x1cc639880109163 0x18e22fbc5c30bed 0xf5c21c88b38c8a) (w 0x22de105824e916b 0x1ebc3c082dd0fdd 0x22ee0ef82d29173 0x1e3a45ec49706d1)) (q (w 0x22fe3c1878108a2 0x1762460c6430ca1 0xb743fe45c18b82 0x177a2ecc7830f62) (w 0x230e0d886070d3a 0x1d6c3bb82690389 0x16d42fc48c59022 0x1dda2dac5e30506)))) (q (q (q (w 0x7122fcc8c504da 0xd723a1c7e70e86 0x1d6c0e247e78c46 0x16ec2f3475b9022) (w 0x31c23f45bb8362 0x130c264853c8bcf 0x231e44e8344918b 0xb4a464c4030885)) (q (w 0x42465c1a9035a 0x21c40d848cd8192 0x233e259850a90e3 0x1944468c6a70c6d) (w 0x175a46ac3d711a7 0x19ac32348d78c76 0x10a40ad80dc91b3 0x22b40ba42af855e))) (q (q (w 0x2376349863891b7 0x94a46fc1df09c1 0x15ec38848e183be 0xc8438348e38e52) (w 0xc8437f48e58646 0xc843d248e78f42 0x139c26948e98e06 0xbae46182ea91d7)) (q (w 0x42461c72d0021 0x22d43d648cb9196 0x1cfc00848b58f5e 0x23b615380dc8e7f) (w 0x14ea477c49902c1 0x79a478c4c30992 0x4bc37f41e78352 0x19fa479c7a10e42)))))) (q (q (q (q (q (w 0x11443ba48f58b7e 0x8c428648f78ece 0xf242904231844e 0x21cc29348f9898e) (w 0x17403180a091f7 0x23fe1fc836891fb 0x1774480c69b0b59 0x15aa481c1b10006)) (q (w 0x118c2b545458a8a 0x241e30a8344920b 0x17be11e85ef0689 0x16b62d785ad0005) (w 0x16be15f88410ad9 0x1b82484c2250429 0x183a485c2db05ba 0xb8448245c38b86))) (q (q (w 0x24160e484d48c1f 0x12de0d784c3096d 0x243603380690a1d 0x243e03180650a1d) (w 0x186a434c8690c6d 0x1c4a2dfc67f0b7e 0x124c45e467f85ba 0xaf2488c47d117b)) (q (w 0x282454c3431152 0x93c3b4491384ea 0x245e13780a4922b 0x18ba439c8730479) (w 0x190c33d462f8d36 0x246e17087bc9233 0x19a248ec4010909 0x23ec11f46938d26)))) (q (q (q (w 0x247e210836891f7 0x11fa42fc85f0c6d 0xe741b449218186 0x1a41d7439d8846) (w 0x248e2a18568875f 0x79a439c8730a51 0x249616982cd03f2 0x188a363c6c70021)) (q (w 0x24061ae80031202 0xac62d082b10ac1 0x1686038833102bd 0x14f20d9c1b30021) (w 0x130c25a4927895a 0x6f40248368896b 0x231e46384a68093 0x1a0a494c3ef0955))) (q (q (w 0x1004221492b8cb2 0x125c1d48480925b 0x24c64278878925f 0x11fc499c4270a75) (w 0x114c253493587fa 0x111c1c88442926f 0x16d62da81b09273 0x24ee0b888ab086d)) (q (w 0x24f624283c108fd 0x11f249fc0e502e1 0xd0a1d7c47f075e 0x229c1a149418656) (w 0xf5446984a4914f 0x2304255494387ca 0x12aa4a3c439128b 0x252e0b9894990b6))))) (q (q (q (q (w 0x5c24a6c08107ce 0x214c2b6494f825e 0x2546273846310a7 0x254e3ff85a50ff9) (w 0x24fc07284531159 0x255e28c850892ab 0x1d92495c92b0cad 0x256632884a907ca)) (q (w 0x143a4adc55109ed 0x234c1e9495d875a 0x180c324495f8956 0x258645882bc8c07) (w 0x14924b1c94902e1 0x22b40b8496587ca 0x1c324b3c0f1115b 0xf84255496981e2))) (q (q (w 0x25b60fb81e692d7 0x229a4b7c1850d91 0xbe4168497185aa 0x18a41ae41d783ae) (w 0x25ce01c811e8c53 0x25d626e803509bd 0x155429081b912b6 0x256e1b284b30a76)) (q (w 0x139c26788610ad9 0x149433384ce92ef 0x25ee27383e512f3 0x1102324c6590c91) (w 0x15ec3af497d8702 0x124c4c0c77712ff 0x233423f498388fa 0x14ec2a08427075a)))) (q (q (q (w 0x260e4c185030e5a 0x2164424c8490a49 0x25024c2c76f09ce 0x18124c3c65b0c3e) (w 0xcc22146058c42 0x261c25349898882 0x15d40c882d5130f 0x6e42d484f50ec2)) (q (w 0x1ddc375876d0a42 0x1d941b8897a9317 0x262c3ba85110ed2 0xaf24c5c7690ede) (w 0xbf42fe875d12d2 0x25642ba86a705aa 0x1d840dc819109ea 0x1bac3b685a90a42))) (q (q (w 0x23dc22986c904f6 0x14fc3b384ad1316 0x109c3b489890a76 0x121c24a84930842) (w 0x17f64c1836508fa 0x1dd447b83e51309 0x1da428885430aa2 0x14ec3b284231312)) (q (w 0x17f64c185fd0a06 0x2566292892b0949 0x24d423e80691199 0x256c29d8541084e) (w 0x1db439685fd0966 0x23364c4897c8bfb 0x79a4adc3e50a51 0x25a616582cd0062))))))) (q (q (q (q (q (q (w 0x25f61e683c308f9 0x17f63b685fd06d2 0xdc429289190869 0x3c40b8491987ca) (w 0xda428c89809307 0x17f63b685fd07fa 0xd7432e869b0c45 0x189c32786888c47)) (q (w 0x133a4c2c35d0a9a 0x191421b498b89ce 0xbcc165498d8ca6 0x26460ec84de931f) (w 0x18941ae499389e6 0x137c01a837e8c4b 0x138a4cbc4dd132b 0x1c32432c4dd10ca))) (q (q (w 0x4407a896f92de 0x16943bb49998e5a 0xa1429f497f92fe 0x2304252499b8aa6) (w 0x189c1ae499d8872 0x133c327836f06bb 0x14ec0d884ad0bca 0x150c2a4854b03e2)) (q (w 0x1a0c42c856d0a56 0x195c32c86970cda 0x139c4ac84a50a2a 0xea423e451587ca) (w 0x112428a84870a93 0x1d8c3b48765119a 0xec43b7876b0e56 0x25fc3ba876d06d2)))) (q (q (q (w 0x150c256853a8a97 0x150415485608c4f 0x23dc28a46578a76 0x11f424387690eca) (w 0x1cac3b1854b0752 0xda41d8876f0ed6 0x152e4bf87750eda 0x152c3bb83a91221)) (q (w 0x145a2a5c76d06d2 0x1a442b34659843e 0x268646984a8933f 0x235425549a387aa) (w 0x2696210847c91ab 0x217e416885f10b1 0xb2a289c51312b1 0x262c3b749a7838e))) (q (q (w 0x14541f285129353 0x211c1a1451389ce 0x164c43145158ada 0x1d941b8851312f6) (w 0x1dbc3b5872b0ec6 0x1da447b853b095a 0x144e4bf87750ece 0xf94375819112bd)) (q (w 0xe8c3b2814f06e2 0x11f423f85a30ec2 0x1ddc24985a70856 0x23dc3b785fd0a26) (w 0x25fc2a587670ed2 0x1da447b885e8a27 0x11f41d1876506e2 0x152c2898543084e))))) (q (q (q (q (w 0x1d9c3b7897f0eea 0x164e46e86688a27 0xdc4334c9a9105a 0x12b43b483a30eca) (w 0x108c210853b08fa 0x152c3b787670a26 0x258a289c97f0eea 0x111c06f870d030a)) (q (w 0xe8c094866906d6 0x213c23e847f0d92 0x23341f284490842 0x1dd41b2876d0eca) (w 0x152c289876912fe 0x2332364c53b095a 0x144c36488dd8846 0xdc441645138a96))) (q (q (w 0x23dc27285668a97 0x42364c775132e 0x1b242218989018a 0x20b431b86a70d1e) (w 0xdac1d1872d0eca 0x1544035876d10ca 0x14ec2a187690846 0x12cc28488cf0a82)) (q (w 0xda231bc5130bfa 0x1db431b86a78752 0x17f428984b30a12 0x18de45784348a27) (w 0x23b2364c2e7114d 0x6bc25a472d817e 0xa3e0d6828e896b 0x15720f2c1a903c9)))) (q (q (q (w 0x13242af455d8992 0x12e60d784b88abf 0x84a146c1ad0519 0x6ac10a42138356) (w 0x7a60d481e8842b 0xa2a148c1ad0521 0x1324441428b835a 0x158626485609107)) (q (w 0x13d210bc1ab042d 0x131427b44f5898a 0x1486263852089ef 0x20aa447c1ad111d) (w 0x13241ce48af867a 0x23b60d58908873b 0x1532158c4270561 0xd4c1ba454d8982))) (q (q (w 0xe9e1aa83a686eb 0xa0a277c4bd09dd 0x6941404283834a 0x72e0d181ca834b) (w 0x73a140c35707ed 0x68c0e641cf8346 0xdce1a98372839b 0x12c21fbc1a7095d)) (q (w 0x3dc0eb41a7834e 0x12be2db800283af 0xa258c5b90005 0x16cc00145b18b62) (w 0x16ce2ee81b08007 0x6c22dbc5df0361 0x178c0d845b98bc2 0x6c62f281b08bbb)))))) (q (q (q (q (q (w 0x160a2efc69f0b05 0x1a8c2c145e18d42 0x173e35285ce8b07 0x17422e4c6210b91) (w 0x1a6c32e45d18c42 0x179634d862a8bc7 0x16c22f4c69b0bd1 0x1a742db45b18d3a)) (q (w 0x1886346865e8b6f 0x16e2001c68d0005 0x1a3431245b98d1a 0x18ae33c86608c4b) (w 0x18ca2eec6790bb9 0x193c25746338c9e 0xd76327835c895f 0x17322e3c6130b8d))) (q (q (w 0x184c2f645cd8c26 0x12c630984b08bdb 0x420d4c1a90021 0x6bc00841b7836e) (w 0x6ae0d58010835f 0x420d6c1ad0021 0x1cec00841b5836a 0x193e38580108c27)) (q (w 0x4232ec74b0021 0x1ba4008465f8ea6 0x19e63ab80108cc3 0x712008c74f0021) (w 0x340e240098012 0x3e00781c4801b 0x69a0e2c35907ed 0x12ec0e241a786b2)))) (q (q (q (w 0x69e25d81a6838b 0xac21fbc4c30971 0x6244a642b18992 0x1a360c289548973) (w 0xd7234dc8d9099d 0x216234ec455089a 0x78c14546378c6e 0x3400481ac8d3f)) (q (w 0x1a8e19083428d43 0x1a9600380c71249 0x1ba61a285bf0a51 0x1502385c41b1265) (w 0x5ca39dc53d083a 0x1d3e1ec874b91ae 0x15b23a9c0eb0961 0xf523abc347108e))) (q (q (w 0x2041f4874b8e96 0x242613d892691b3 0x111a492c0e51275 0x21a41e9492786fa) (w 0x144428449338a4a 0x25561158520929b 0xb40d4497b8a1e 0x30c03488c29357)) (q (w 0x110c4c4847d08fe 0x26be34e8662935b 0x12024d8c12908fd 0x26d61d189b38252) (w 0x26de1f983a308f9 0x16fe1a385bf0a55 0x111a352c0cd0d49 0xbc22349b986d6))))) (q (q (q (q (w 0x26f60c888c69377 0xda24dfc01b06e9 0xd0a24fc49d093e 0x78c27149c1832a) (w 0xf544df83d29387 0x21e61be8878937f 0x14224e2c4b30cad 0xa742a649c78966)) (q (w 0xfec29d49c98ada 0x27242b349cb8aaa 0x27362ab853c9393 0x273e1dc83b507a5) (w 0xf4c02980170961 0xa0432089d187ae 0x2de21a8439016e 0x1246312864d0921))) (q (q (w 0xe9a326c32f0019 0x274e1eb83d300a6 0x25ba4eac3c50145 0x249a4b7c99901f2) (w 0xef432c492781fe 0x196627385250a56 0x19ca4ccc4011359 0x28c35746738b76)) (q (w 0xf9c0bc805d00c6 0xdec25284a71186 0x17f43298395071e 0x10d44e3850f0c8a) (w 0x12cc1f9840708ee 0x227425346af86d6 0xd8428949ad8686 0x24723b6c76d138a)))) (q (q (q (w 0x3ec49649d78272 0x270e4e188c293b3 0x1d7a4edc59b0a19 0x18d24eec7730afe) (w 0xaa42af49df93a2 0x278e396812293c3 0x17f4115835f0a41 0x17f625989c70a1e)) (q (w 0x21324f2c37b09c5 0x78c4f249e789ca 0x12cc14488c313cb 0x14941b589e69187) (w 0x195432188f5086a 0x230c14549e78ca2 0x14ec15480c9075a 0x144c2a0847f08fa))) (q (q (w 0xeb44e148c38966 0x144421a89c706d6 0x215c32889e70c86 0x12cc47b87670e1a) (w 0x26324e1c40707e6 0x1d74386885701e2 0x1d9c46183f31386 0x26042d3876111ee)) (q (w 0x17f2461c9dd07ca 0x137a2fec76d08ee 0x14ea3b6c4e30726 0x25624c0c4b30b32) (w 0x213428884e507ca 0x260423b86af138e 0x1d9c46184870bfa 0x129a2fec9dd11ee)))))))) (q (q (q (q (q (q (q (w 0x16043af46af931a 0x17f62fe87711187 0xe8c334862710bd 0x1dbc1b8876f08fa) (w 0x1d9c47b89dd0bfa 0x104442c46698eea 0x190c42280b7086a 0x1294328865311a2)) (q (w 0x26f242fc37107ca 0x121c42f498d8642 0x14b42fe876f0cd2 0x1dd43b388f713ba) (w 0x274a334c7630e56 0x69c4e786630c66 0x1d8c4d483e510be 0x19ac31d852d0e56))) (q (q (w 0xdc41f984350c8e 0x27743ba88c30ede 0x1d9c2fe88f70cd2 0x18ce1be84448bfb) (w 0x1c32334c3790889 0x37c4b783e512c6 0x1dc42898391088e 0x144e09484490b02)) (q (w 0x1d7a3b1c3e512bd 0x11fc23e80690a26 0x17f44ee84011332 0x209c1ad89c88a27) (w 0xa742dd86770d16 0x21642b6821f03e2 0x194c47a88450a56 0x139c25289590caa)))) (q (q (q (w 0x17fe2ff817083e3 0x37c386812f0302 0xf940f884490886 0x260424d876f0dd6) (w 0x1dcc3bb87710802 0x1dac2bf857b0b02 0x14fa0f8c4870e56 0x7c43af46778b32)) (q (w 0x7c62fe87750a26 0x144e24080cb0811 0x17f6272836b09b9 0x49409380bd01b9) (w 0x7c60f887688e57 0x1d7e24c849506d1 0x142428783cd12a9 0x274c31787e6879b))) (q (q (w 0x1dbe43485288ed7 0x137c26e803503c9 0xb44151828e8ee3 0xb541a3477785a6) (w 0x11a4232836890bf 0x1474033821288cb 0x18ca28ec5090a1e 0xe444cb48c381fe)) (q (w 0x11bc1b448f789ba 0x26c44c1446f88e2 0xf1c419496f87e6 0x144c23e48338842) (w 0x260628c83688a27 0x255a4ccc13708fd 0x3944a349578752 0x12c431a49a9830a))))) (q (q (q (q (w 0x26f627284dc9363 0x4924a6c3a31299 0x101c2a049c3808a 0x3dc0f182d093bb) (w 0x27a61e3836893cf 0x69a4f5c4871365 0x26c41d346238c46 0x14c00b835b07ea)) (q (w 0x20b41eb80b7086a 0x267432888d10c86 0x28200bc3e5094a 0x25fc0f849b180ea) (w 0x69c2f185b283e3 0x27b6115821292ff 0x12024f7c92b0a51 0x1a4425349f18ebe))) (q (q (w 0x98413285ba8d23 0x27d6078817493e7 0x110a1e0c3c1123d 0x14ea4fbc40501fa) (w 0x101422149f98aa2 0x27f61fe853a93f7 0x1a224ffc2a50515 0x24ac2554a0186ba)) (q (w 0x12aa502c5251407 0x101c4cc4a0788a2 0x13741cd88649333 0x267e4cf84aa9413) (w 0x24a4495c92b0a55 0x139c2954a0b87de 0x283e197815e941b 0x24a20f8c1f10ec9)))) (q (q (q (w 0x12aa3b2c3ef13de 0x12cc43249ef9256 0x15840df85209423 0x31c0d44a138b2e) (w 0x13ec0d34a158062 0x62c38744fb8a5e 0x261e2478986942f 0x235250cc2e70f1d)) (q (w 0x110c223844906d6 0x2876259850e9437 0x1dfa50fc57b0ef1 0xb9c4d64a21811a) (w 0x4cc25849ad88c6 0x141c1294a238262 0x289e0f084e3144b 0x14ea514c2e50b75))) (q (q (w 0x942515c4230832 0x5bc4a34a2d8122 0x28c62598a2a945f 0x94a519c8c110ad) (w 0x11f2476c25111da 0x236a51ac4810196 0x106423f48db81ca 0x28e624384a6946f)) (q (w 0x272251dc8d307a9 0x139c3ab49c99402 0x2184269475784ba 0x211442c48618ada) (w 0x256432985871403 0x1dfa4acc4e7094a 0x12cc4bd4a3d87ca 0xe6c1b4497b938e)))))) (q (q (q (q (q (w 0x23de2598a3111ee 0x153251fc1d50495 0x17ec34482830af6 0xedc2924283852e) (w 0x19b431e83df07a6 0x1b9214bc8350cf6 0x22f423f4a41831e 0x291633384d09487)) (q (w 0x291e2208a150889 0x29261b4842108fd 0x27a2525c0c50359 0x27a624284810836) (w 0x150429d82a90515 0x293e1c88380949b 0x100c528c4470886 0x2956200854094a7))) (q (q (w 0x100429d82a90a81 0x296610d890294af 0x100452b828b0a81 0x292649e8a4894af) (w 0x94a52dc1df05a1 0x79252ec1ab0352 0x79626e84e303fa 0x27b628789ed0a11)) (q (w 0xaf252fc39b09c1 0xddc1b448419082 0x7e414782cc94c3 0x298e3bb81e70376) (w 0x111213fc27f0575 0x293a532c39b0726 0x293e2238443005e 0x299e016802f09c5)))) (q (q (q (w 0x111c22183771491 0x29a61bb84449493 0x1022535c03309c5 0x31c29f4a6d8836) (w 0xda41fe8a4294df 0x142c1e1850e94e3 0x20c04686ac94e7 0x1c5c03f86b48107)) (q (w 0xdc41eb407f8106 0x29de1f286b494eb 0x281253cc3e90a55 0x28ec2554a0587ca) (w 0x3c421b4a3b87ca 0x1c4c0c486b294f7 0x23438c46b38f62 0x1c5c09786f494fb))) (q (q (w 0x61c3594a7f8f2e 0x14ea540c1790156 0xf941ea4a838802 0x1eb40468712950b) (w 0x14443b7882c950f 0xf94287850b0746 0x34004865e8edf 0x9a43504a899012)) (q (w 0x2439a4a8b84da 0x92a546c79f001a 0x3400481ab0352 0x2a4638f800c951f) (w 0x193a549c71f0011 0x26aa548ca931522 0x26ae127824b00c2 0x2a3a546c00f1519))))) (q (q (q (q (w 0x3c5484a8f801e 0x3c39c4a918e3e 0x2a4e3da8009001a 0x2a560ee80f705a5) (w 0x2a5e29e873b1105 0xc22348c6910ad5 0x2a660fc82a30586 0x138a54dc76d06fd)) (q (w 0xdc43d74a9d8966 0x12cc26f4a9f8f6e 0x7fc0fc824a9543 0x94c10688ec83f3) (w 0x2a964938a4e9547 0x2a9e4948a770955 0x2aa638284630d81 0x2542555c66b09a5))) (q (q (w 0xde423a4aad87de 0x2ab60c98aac955f 0xb4a558c40514a1 0xdc43bf4ab383ba) (w 0x2a41e5807a956b 0x19448e407b8142 0xd8c2628996956f 0x2aee229899c9573)) (q (w 0x2af653381e104a1 0x2afe048808f0c9d 0x2b06015803104a1 0x2b0e1d681390901) (w 0x2b16285806b0a11 0x149a563c3e50951 0x2b2e12e8ac989ce 0x2b360cf80470241)))) (q (q (q (w 0x2b3e21a88b307a5 0x2132568c0690275 0x137a569c39b0722 0x29241bf4ad589e6) (w 0x84c0ea876d1493 0x1ac259871f1522 0x1dc41c98a4895af 0x31456b81b9041a)) (q (w 0x33414382890192 0x2b5e259871f000e 0xff429d855511c5 0x193c1bd83a906d2) (w 0x1ac259871f15ae 0xdf4202864e95af 0xdec203864e95b3 0x2b5c2a0873b0d4e))) (q (q (w 0x2b5e259871f00d6 0x2b6e20383ad0c9d 0x2b6c29d85970cad 0x142c38f836106f6) (w 0x292256ec4b315ae 0x292600380c9018a 0x14844cb81b909ed 0x1554524864f06fa)) (q (w 0x142c1d683fd0a76 0x29cc56e83690e76 0x2926259871f15ae 0x12cc1b289cb12f5) (w 0x272c4c086569397 0x271c259871f15b2 0x155429049819492 0x272e1b283fd0a76))))))) (q (q (q (q (q (q (w 0x18c422684550c49 0x234432189d3086a 0x1ab41f485250cf6 0x195c10083f3014a) (w 0xf3c1e4851909ee 0xa44e583690762 0x265c1bf84e514ce 0x1c7438a871f0e32)) (q (w 0x1c9c38b836b09f2 0x143c4e3822b0a22 0x2602312c4b31492 0x143c312891d00ce) (w 0x292312c4b31492 0x90411d807f04aa 0xf5c1f3871a9303 0x20e05286ad0106))) (q (q (w 0x155c4e5c57b0e51 0x2a443b882850a7a 0x17d431e808303ee 0x17438687111302) (w 0x1c5c1b5890f0422 0x143c10389c70456 0xe541c9838f1492 0x12cc312876d038e)) (q (w 0x3242cf848280bb 0x101c29d85410cae 0xd841bd805d0c9e 0x1c7c52489c70c4a) (w 0x1694471405d8966 0xd7c4bd405d80ba 0x154c041c55709ee 0x79454882850a7a)))) (q (q (q (w 0x140358211041e 0x213425984e303fa 0x784327420f80ba 0x14ec29e8213019a) (w 0x167a312c5530b3f 0x141454886250106 0x12cc27181fd0456 0x20e107805d109a)) (q (w 0x1dc610781bf0425 0x1dc44c0c1e115b5 0x167c2ac85570cae 0x138c38f81bf0c4a) (w 0x271c107805d0966 0x1a7c32745598106 0x1a9a312c0cd0b3f 0x14f439d856109e2))) (q (q (w 0x271c107871f0c4a 0x138c2ac85850106 0x20e02e884d0966 0x167c003828903c9) (w 0x8344ee859f89c6 0x7f42ac8a91041e 0x17442684b309c6 0x19ec53c87168c4b)) (q (w 0x1ab412f823b10a2 0xe7c3278a67014a 0x153c27b86250732 0x14f42a080830e52) (w 0x8a4106870d0b3e 0x83c2ac8a91044a 0x7f40e384e5040e 0x17442684b309c6))))) (q (q (q (q (w 0x1174345854c8107 0x15b42b482570b76 0x23d43478527110a 0xb8415d8601114a) (w 0x79401881230d86 0x71c38e8709046e 0x1c320f2c70f09c6 0xa8c15381e51302)) (q (w 0x14ec29e827b050a 0x2a441cf82930aae 0x146c39384f71412 0x14b438f85850b4a) (w 0x213427181fd09ca 0x142c288850f00ba 0xa2a0f2c4b30106 0x23ea107c1bf03be))) (q (q (w 0x294356807f04be 0x2134272859f121e 0x144402e84e3038e 0x1c3425980830a16) (w 0xe7c2b0853d041e 0x7f427b83610732 0x6fc02e884d09c6 0x29cc2908233045a)) (q (w 0x12cc041850b03ca 0xda42a889fc83cb 0x213438f81e509e2 0x12cc0418a7300ba) (w 0xd842a88a1083cb 0x195c2788368841f 0x14ec548851b041e 0x7f438f80cd050e)))) (q (q (q (w 0x142c02e884d09c6 0x794259808314e6 0x2a4428d856083cb 0x6fc2ab8520841f) (w 0x1cec1b484f1041e 0x142c53981e50a7a 0x213427181fd0106 0x17638f84b300ba)) (q (w 0xb4416580911495 0x115c366408384a2 0xe6427b41e58f4e 0x114422b86d6841f) (w 0x1b8422987fc850f 0x118c36a4399850e 0xe643f7845d8fc6 0x11041c988cc8ab3))) (q (q (w 0x167e031824a8883 0xb4416580c5051d 0x189622887bc8c03 0x1a7e198832f1521) (w 0x942353c2111119 0x174392459f8b3e 0x8040fe82508e1b 0x22161b889468ee3)) (q (w 0x1c6a446c48708fd 0x61e0c386ad032e 0x49a0cbc75f02d1 0x35423a48fb81aa) (w 0x64444f4981884a 0xc0447d489f8642 0x61c35949fd88de 0xa1e143845c830f)))))) (q (q (q (q (q (w 0xa0a22ec00f0d41 0x3fc55942838a62 0x195e47886568a63 0x2a92350c4531351) (w 0x70c4fe46b38056 0x26b60ca89ac9353 0x27f63ff81810e0d 0x14f2508c79f1519)) (q (w 0x26ea39dc73b0ac2 0x7743bb49bb8056 0x14003813a9493 0x21342598994951b) (w 0x2a9601081ca932b 0x2ace3f083e70d7d 0x2b5e35583e70de9 0x2b6617982ed151d))) (q (q (w 0x206256dc371159d 0x1c5a56ec7e106e2 0x82c0da4adf86e2 0x2b8614282891526) (w 0x13da571c0671355 0x2212572c4df0eda 0xf9438b4ae787ca 0x2064273882495d3)) (q (w 0x1424035821295d7 0x17ac0e54aed8a16 0x19ce33984ee95df 0x2bc635b83e90fa5) (w 0x2bce2858a730a41 0x2bd640a84e71041 0x2bde40984e71039 0x19e252ec00f14b9)))) (q (q (q (w 0x2034004800d001e 0x2a6e54d84e295f3 0xb3257dc3710f2d 0x130c56c4afd81f6) (w 0x3400781ae95b3 0x6a257fc4c30012 0x17743084b01801e 0x184627385688bbb)) (q (w 0x247a581c4011311 0x247e22184470722 0x1b92582c39108e9 0xac1684b078936) (w 0x1942404b09805a 0x2bcc116850a9617 0x2bbe2db8aee961b 0xb32587c3a30909))) (q (q (w 0x77c1654b1181fa 0x2c561f9888c9627 0x2da58bc1d91535 0x39c2d740b786e2) (w 0x2bfa2d7c2e108ae 0x2472178c2f105f6 0x4217dc06700d6 0x2014007800d0012)) (q (w 0x3c00481aa9633 0xbcc57f873a9637 0x15f43d14b1d85ee 0x38c36a4b1f8afe) (w 0x243a34b2181e2 0x1e62591c00d001e 0x2c96366871101ca 0x2c8436580e50f01))))) (q (q (q (q (w 0x2c8e3fa8b229643 0x3400780090cb9 0x3c54448019002 0x24f448f847e9513) (w 0xee44804b278802 0x841c380bb081e 0x10e421b84a70956 0x1e74399879908a2)) (q (w 0xe6c45149018f2a 0x135c2204b298726 0xda41e0870b1146 0x11fc49e891d1652) (w 0x2341ec43c18802 0x32452b444186e2 0x2abc22344d794aa 0x2c0c07f884f1456))) (q (q (w 0x1fd4033874709ae 0x1ffa26bca550192 0x14ec23e85990af6 0xf7c4d781a68e17) (w 0x21141e9898b10b2 0x182c1b8863b0cd6 0x135c18c87e30c1a 0x142c3e983a3040e)) (q (w 0x16043fc870b12ae 0x9ec29687f30f8a 0x169409485430a82 0x16144a9853b0b2e) (w 0xb2c07b8a4a8c17 0xb542ec81c705a2 0x21642b484d3050e 0x169c4a988450d26)))) (q (q (q (w 0x1ffc2d284cb107e 0x49c069872a8c1b 0xd140eb81790e8e 0x6c410c831f1646) (w 0x176417182e513e6 0x20d4347856905aa 0x18a433181a71316 0xa1c226869d008e)) (q (w 0x1d143f987c50892 0x20fc2d387b112a6 0xe142ab85a50996 0x1fd42aa83a906d2) (w 0xf4c57883df0c32 0x1fe41d6860d0c72 0x1f4c3f183710a86 0x15fc3fd85810746))) (q (q (w 0x149a385c57b0ffe 0xc7418f89f3104e 0x1994310860b0cea 0xfcc25681a708fe) (w 0xf7c385863710c6 0x183431c867d07a6 0x1d143f983a3075a 0x169c3d887f912a6)) (q (w 0x150c2d284cb107e 0x1f4c3f183710b32 0x1ffc2bf87fb0b02 0x7240f8460b8af6) (w 0x26ec07f82530f06 0x134406181c70e8e 0x1a3c1b58835088e 0x20fc4a9856710c6))))))))) (q (q (q (q (q (q (q (q (w 0xeb42a185a50996 0x12b4305840108fe 0x165c2cc886f0a0e 0x16043fc857b0ffe) (w 0x1d1a31bc57f0ff6 0x1c2e4c484430186 0x112431b84d70a15 0x182c200847f0e16)) (q (w 0x166443783ad0752 0x1fe42bf87fb0b2e 0x15ec3ff85a50b02 0x3fc4dc897689af) (w 0xa9436b828b05ce 0x140c1d485a3109e 0x169c3d887f508f2 0x2a3223cc0c9095a))) (q (q (w 0x11e423e860b8936 0x11e638580c90e8e 0x1e0c2ec88410ad9 0x2c9c06f8a4b01fe) (w 0x1fe44a987f508f2 0x132c41f85a70b02 0x2a0c2bd87ff0b4a 0x1fec200853f04f6)) (q (w 0x11f223cc4d70afe 0xbec1d6850d0b36 0x292c22146378802 0x18dc23c84491312) (w 0x15ec3ff84010a7e 0x16043fc857f0ff6 0x92c3b4447989ae 0x21fc12a825d038e)))) (q (q (q (w 0x19bc30f86050682 0x1be41b883211316 0x1764283849b0fa6 0xa24242847f0f06) (w 0x16043fc89530192 0x1ffc2d387b10b4a 0x12b423c87e30af6 0x1fec29f827b0a76)) (q (w 0x1e0a385c4d70afe 0x3ac0e381dd0582 0x21c3b484b104a6 0xf6403e871b0882) (w 0xa5c302863d0c52 0xdc44c5866f0cda 0x1f141d185070fa6 0x16043fc87450fe6))) (q (q (w 0x1ffc2d284cb107e 0x14fc13d853b095a 0x113426b857f0ff6 0x254c23c87e308aa) (w 0x1212220c0130af6 0x1104305c47d0c16 0x1432220c57b0ffe 0x11f4242859b00ce)) (q (w 0x182c3a3472b875a 0x1ffc2c087f90e56 0x2722305c70b0af6 0xf4c21a83e30822) (w 0xa5c31e86490d1e 0x262c431866d106a 0x182c1d187d306e2 0x1c2c39587470882))))) (q (q (q (q (w 0x1fcc3e2853b095a 0x1fe42bf87fb12a6 0x1694265883f0b02 0x1f8c26b857b0ffe) (w 0x3dc36b43e388f2 0xb542ec82e705a2 0x1a3c269856d038e 0x10d432386430cd6)) (q (w 0x20fc2d387b112a6 0x15ec3ff85a50996 0xf8c1f984790fc6 0xa2c0eb8b228883) (w 0x168c28582a5044e 0x1a741ef89330a22 0x12b40d3853d0cc6 0x1fe43fd87f30f8a))) (q (q (w 0x1c6c0438752844f 0x192431483d90876 0x262c33682970c7a 0x1104143844d044e) (w 0xda43e9838506e2 0x1fd41d183a908ee 0x254c3a287f30f8a 0x132c41f85810ff2)) (q (w 0x135c2bd87ff0b4a 0xff41f984790fc6 0x15fc3fd83e3080e 0xc7418c42278026) (w 0x15a414182a58a9a 0x5e402b812505aa 0x12c4043817307b2 0xe438d8a2301d6)))) (q (q (q (w 0x18a43b5868915e2 0x1fcc3e282970d3a 0x1ec42c0857f0e8a 0x112400987ff0b4e) (w 0x15ec4a98455089a 0x18f433785c30bb6 0x37c41a868f0cda 0x19243e983710876)) (q (w 0x1694265883f0cda 0xf8c1f987e30ffe 0x11e42bd8953050e 0x170c152860c80af) (w 0x4a429286850cfa 0x1a74343848107be 0x9ec288859b040e 0x142428786630c56))) (q (q (w 0x133c25681a70a7a 0x1fe43f987c506e2 0x20fc2d387b10b02 0x135c3ff85a50996) (w 0x11e43f1844d044e 0x1d1c02b857b12a6 0x15fc3fd83e3080e 0xdc43e940578fa6)) (q (w 0x1f8c3a380570882 0x1fec1f1840708f2 0x166c24040578afe 0xeb403180610a1a) (w 0x89e0bf871a80c7 0x974337861f068a 0x12b419081f1099e 0x143428486f90422)))))) (q (q (q (q (q (w 0x169c3d8859b0936 0xdc41d685a5107e 0x1fe42bd87ff0fa6 0x1f8c02b84cb0b02) (w 0x95448a428388f2 0x187c33d83451596 0xc84267866f106a 0x1be4256851102fe)) (q (w 0x4e4287850d0e36 0xdc4141848100ce 0x15c1d680630fa6 0x1ec441f84790fc6) (w 0x254c3fc85a70b4a 0x132c2bd85810ffe 0x13442a1890880af 0x16f4349856910fe))) (q (q (w 0x2343e9417f908a 0x9741a242838e36 0xf7e2e98615054b 0xd0a02bc0570f35) (w 0xb3216dc2db0306 0x29ba1f1c28914de 0xf3c29044419496 0x3d407c81aa889b)) (q (w 0x169c56587ae88ab 0x135e2bd879888f3 0x14a42cdc3e50fa1 0x183641687d08c17) (w 0x1c62335c4d70fe1 0xb9c4e0466f8316 0x1a7633783448d13 0x1c2e2b688470681)))) (q (q (q (w 0x14aa3a2c5850b55 0x188a3a9c8f50b36 0x15a4295852f07d6 0x186430d884511ea) (w 0x188e22f84590682 0x186a3b4c57f0f31 0x1f8c3f784e70ea6 0x1fce3f1869d0ea7)) (q (w 0x1e642bf831f12fd 0x19bc1a382e505c6 0x1f943f187f30ea6 0x1c2a3a9c7ef0e82) (w 0x19bc1a346238c46 0xfac32c84a88e17 0x116422f86290fe7 0x198c3f9835c904f))) (q (q (w 0x116422f852f034e 0x23d444d856d0ad2 0x186430d861d108a 0xb8c18e84e70686) (w 0x15fc0d386650b76 0x16143f1866f0f32 0x1d4c13082650cd6 0x1fbc3a087e50f86)) (q (w 0x1d4e2d3866a8cc7 0x15b2331c6630f5e 0x1a2a251c3470946 0xa842a6868b93e6) (w 0xd0c2b6856908b2 0x20fe2c087988fe7 0x15ec3f846638cc6 0x198c423c5a51083))))) (q (q (q (q (w 0x1dbc3e846638f32 0x25aa3b7c23b040e 0x1444562486f88be 0x2b042cf88989213) (w 0x1f4248aca5b03be 0x640e74933958e 0x226200cc23b047a 0x31416541cf957a)) (q (w 0x804101891514b6 0x12b444981df15ca 0x24562d286630fd2 0x27342dd82190e85) (w 0x75443f827b04fa 0x139427684df038e 0x1f0c2bf86230fda 0x1fa425687410fca))) (q (q (w 0x71433287810fde 0xd1c30a88a50cc6 0x169419e89151172 0x135c3f887e30cde) (w 0x116413f854c92a7 0x2b942b68569038e 0xc742dd81eb09da 0x22944228953063e)) (q (w 0x1f941a386150c32 0x1fbc3f484ad0e82 0x22e43c087e30cde 0x1fc42d2833d122a) (w 0x18ac343866509ae 0x73213fc663038a 0x229443f82bd003a 0xc7413e83430c2a)))) (q (q (q (w 0x17b413f826513e6 0x1d043f281c50cca 0x19bc11b87ef0cc6 0x245445c87810fc6) (w 0x135c3f885a5067a 0x1dba13fc7990b02 0x137c26e81c706d6 0x1f8c33187e9095a)) (q (w 0x6410485ba8d0f 0x188c17182dd05ca 0x1f0c428868709ca 0x1fbc3f187410fca) (w 0x1d9c12e87990b4a 0x1fac26b87f104fe 0x198c0e286650bda 0x188c30a869c8c47))) (q (q (w 0x9fc3b3825d0fc6 0x19ec251852a8c47 0x17c442888450c2a 0x2b940e3830f0476) (w 0x16ec0f582e509da 0x1994311831f063a 0x12b43a087e5038a 0x1fbc3f186630fd2)) (q (w 0x1d9c12e87990b4a 0x160426b87f104fe 0x166c2b241c58f32 0xc7c18e8a2883d7) (w 0x9fe12e834510ea 0x128e26f877115c9 0x7143d785a71081 0xb7c16c85ba838b))))))) (q (q (q (q (q (q (w 0x292c484852685b3 0xb44165803309ca 0x1e6216fc4e309be 0x80c16f41c5838a) (w 0x1e6216fc4df15ca 0xbc52545bb908e 0x1dc42cf8a5b0596 0x138c57282010406)) (q (w 0x1d12311c89303be 0x116424846638b76 0x12ac1908687877a 0x226c1b78345158e) (w 0x1a14341882d0c3e 0xf942b2852b11a2 0x14241d187990fa2 0x139c3f287c30a22))) (q (q (w 0x240234ec7e30cde 0x16dc0b8804f063e 0x3dc2f587191132 0x1b540e580c501be) (w 0x840e382cb05a2 0xa6416a82e705ca 0xd141a3898b09a2 0x176c32188351136)) (q (w 0x1a1433d86830c3e 0x1d043f2869d0a4e 0x139c15b8237038a 0x1fa43f1866f0fde) (w 0x1faa36ac5bb0c46 0x198c36a8745907e 0x17f429546638f5e 0x1fa43e883e5105a)))) (q (q (q (w 0x144428483a30d3a 0x186c47a861511a2 0x1fac3f1866f068e 0xd1c30d88f50c16) (w 0x135c41f87e30cde 0x198c2dd87ef1172 0x163449944d78f5e 0x187447a889b0c16)) (q (w 0x1f8c33783450c36 0x17f419187988bfb 0x13343f443238f5e 0xf9441682df0a56) (w 0xe8c11d87d1038e 0x21442858509040e 0x7643a144cd91a2 0x14f43f4828505be))) (q (q (w 0x144428d859708f2 0x1f8c2bf87ed099a 0x133216fc5a50fde 0x11e63b387e30b4a) (w 0x11e4266c5110c15 0x19bc1a2861b11ea 0xdac30644798fc6 0x71c0e487e909c6)) (q (w 0x142410383a30476 0x234442887e30a16 0x133630d88f5099a 0x11e43c088b90682) (w 0x1d9c2d287e30f5e 0xd0619187f109ae 0xb4406f81710e31 0x71c30f887505aa))))) (q (q (q (q (w 0xc3c16f823b0d0a 0x19bc42885d30622 0xb7e3b387990fc6 0x1e0445c84cd0e15) (w 0x1d9c3d7834105be 0x1fc42d287e309ae 0x19bc0f542df8646 0x7ae2d287ef0fc6)) (q (w 0xc8c3f887af05be 0x17a400c42df8fd6 0x20fc16f40198b66 0xb9418f8aee85bf) (w 0x187c1a3834505c6 0x842cd852b0d0a 0x1fa4273898b09a2 0x1f942bf87ed0966))) (q (q (w 0x1e6433781c50e82 0x19ac2d287e30fde 0xc8e3f58835056e 0x1fa21a0c44910ad) (w 0x166c259852b09ce 0x1fbc3cc857f0fda 0x186c47a87e30b4a 0x1f8c45c866f068e)) (q (w 0x1ebc191866b0b4a 0x1fb2191c7eb05be 0x29f41b944798ed2 0xc3c316845f047a) (w 0x226c1a2827f0956 0x14ac34286830c3e 0x1fbc3a087e50b36 0x843cc87e30cde)))) (q (q (q (w 0x1fa4273898b09a2 0x21440e284790966 0x16943f787eb106a 0xb7c3d783230cd6) (w 0x1654254427f907e 0x19bc1a2859b0a52 0x18543d787f10fc6 0x7ac13f867b0ca2)) (q (w 0x13420f5c27f0f5e 0x9fe273898b154a 0x1f4216fc5bb0b55 0xc8e0e2898b06de) (w 0x233a1b7c3bd0a2d 0x14f43a18597041a 0x75443f827b139a 0x149427284df038e))) (q (q (w 0x12ac22c845f06de 0x229447a889b0952 0x1f0c30a861b0c3a 0x19bc2c287eb0fca) (w 0x84412744cd8fc6 0x73a28bc90f09af 0xc8437b849b1332 0x1fb42cd84cd0686)) (q (w 0x188c3c088b90afe 0x19bc2dd87ef04c2 0x1fac28b82df0fc6 0x9543d7825d0ece) (w 0x11641b741cf83d6 0x15b42f68826899b 0x211447a889b04fe 0x186430d861d106a)))))) (q (q (q (q (q (w 0x9fa28bc4e70c2a 0x1a3c2d988350bd2 0x145c1a187f3063a 0x139c132825d04c2) (w 0x165641384aa8a2f 0x19b441a889b0cf6 0x27cc2d985e904fe 0x974130851705c6)) (q (w 0x1334254427f84ca 0x226c191856d0a4a 0x187441a884511ea 0x1f0c30a86190c36) (w 0x1652266c4e70fca 0x1a5c4f988f51136 0xd0c3f9831d0d2a 0x166c13f82dd099a))) (q (q (w 0x73c3f484e70afe 0x7143a087e50f86 0x16142dd87ef04c2 0x7ac16f87e30cde) (w 0x15fc3f641cf8f5e 0x13322cac4b30a2f 0x16143f782610b36 0x1fa43d781eb0cde)) (q (w 0xb7c3f181cf0b2a 0xdca266c7eb0b76 0xc8c255802107ca 0x18b4413898b09a2) (w 0x27cc41a88f51136 0xc7434786950d2e 0x1f0c26683430fe6 0x16140e287410fca)))) (q (q (q (w 0x139c3d781eb0cde 0x16543f4857f0fde 0x16ec16f87e3039e 0x166c13f40218fd6) (w 0x1fa42bf802105ba 0x1f943e181cf0b2a 0x1fbc3f581c50e82 0x1f8c33785850b76)) (q (w 0x1e643d781eb05be 0x138c533837e8043 0x160401041c58eda 0x167c04140218f32) (w 0x73e04788b68107 0x265a010c7530041 0x77412841eb89ee 0x75456a427f9612))) (q (q (w 0xc8e243847c85bf 0x7a21b9c26714f1 0x71c16044cd83ee 0x165e03e82508b2b) (w 0x1d7a2cdc0ed0b59 0xc540b845bb808e 0x150c30845e98ba6 0x166e074859a8bdb)) (q (w 0x2160448085095d 0x2a6a044cb210e31 0x8b428645fd8966 0x2b04525460b844a) (w 0x77c52d82cb0b3e 0x18b607988988c1b 0x2732331c2031321 0x1a76259866f850a))))) (q (q (q (q (w 0x15a42b684150a99 0x153614489dc882b 0x1bb2300c1d10c01 0xf9c3ef46d585ba) (w 0x1c2e42e84aa87cf 0x129c254845107cd 0xc2e5813487cf 0x4d42e686408b97)) (q (w 0x10ea09ac0bb0502 0x7c22e6c35306ae 0x71c11c874184a2 0xd1a3a9c25500fa) (w 0x25844c1426384c6 0x1774196476781e2 0x17761b88904865b 0x1da6043808b0b95))) (q (q (w 0xdb422783e1128d 0x129c22886bc86db 0x2b5c50343e187ce 0x2acc50343e78e0a) (w 0xf841f3848f104a 0xf9e1f78a7687c3 0x1e42279c4f309c1 0x9ac127476f8af2)) (q (w 0x1f46510870e8f03 0x1f8e4858a190d95 0x1f96485891b0d9d 0x10b459080e70d85) (w 0x209e04681748fe7 0x744128483f81ca 0x3458d484184de 0xb8c19481b0908f)))) (q (q (q (w 0x97443a834505ca 0x22de478880890ff 0x256a45cc8091511 0xeb4286490184ba) (w 0x24260d482ca920b 0x2b1a485c25d150d 0x21d248ac3e51256 0xcb248dcac7113a)) (q (w 0x86e14c821b03de 0x24ae246848b0c51 0xc9419481ef05d5 0x18741a28347047e) (w 0x12f42b342eb8bea 0xb5416844c18982 0x24ce11f8347038e 0x16462c88589114d))) (q (q (w 0x2824a9c07502c9 0x15fc3ee495b808a 0x254e19b895292c3 0x5824b5cb090369) (w 0x47a4bbc49501ae 0x6b4484497f81aa 0x26460fd82d09213 0x2bf24cbc2f91385)) (q (w 0x28e24d7c2ef050a 0x112421549b99136 0x27062598b168857 0x270e4688643016d) (w 0x277616e84510ad9 0x1f7a36ac6d50e09 0x198250cc77f05ba 0x28860068009001e)))))))) (q (q (q (q (q (q (q (w 0x28a619b83351421 0x190c4e1840f0869 0x139c00b852b0cf6 0x5e1b8845107ca) (w 0x492537c3090249 0x60437849919322 0x29e62bf879294ef 0x211a53ec57b0f25)) (q (w 0x6043774a89844a 0x1c5c53a8720954b 0x28442c08b18955f 0x1e942c0881a9567) (w 0x16043ed4ad5963e 0x18443d34aef8f2e 0x160440e46118f42 0x1604388481d8f4e))) (q (q (w 0x6243554b178e46 0x2abc38c4b198302 0x19442ed88d102e6 0x15ec3d14b1b8cb6) (w 0x16042bc87a89657 0x27f64fe8728965b 0x2cbe3bc85810f15 0x278e07d89e315f9)) (q (w 0x290658c8a410d59 0x2c663cb808d0e21 0x211a598c57f0e49 0x253a599caf3098e) (w 0x131c5764b358302 0x28442bd875a966f 0x15fc2bd88229673 0x1ea42bb87a49677)))) (q (q (q (w 0x11c1f84b3b9676 0x29e05380a1077e 0x21ca35cc1890d71 0x1be2439c2070a22) (w 0x4bc355417d82fa 0x1f8259ec25f0d62 0xeb40d94b3f8af6 0x1c8400b87269683)) (q (w 0x1c5c38487150e32 0x2d1608281229687 0x2d1e0c581850d9d 0x2d260c581950d85) (w 0x1b025a5c3351525 0x1b925a6c1850302 0x6365a686c3031a 0x252251cc6511471))) (q (q (w 0x1f7a41fc83f07ca 0x134a4a4c6d308c6 0x2d0c1b884e70472 0x1c9402e8721155e) (w 0x16042bf88d1106a 0xf942558651162e 0x1c6439387110e2e 0x2abe23187a680bb)) (q (w 0x271a5a1c4e70f6d 0x20925a6ca1d0456 0x1b325a7c6e308c6 0x123c3f04aaf955e) (w 0xf944a44b518dea 0x1b0a5a9c4a70952 0x1aa25aac1890326 0x1aa65aa86ad030a))))) (q (q (q (q (w 0x1f7c35a8aad0fb1 0x10a406d46ad8da6 0xd4206dc15f02ca 0x22e25aac19d04e6) (w 0x2cb45954b57865e 0x61441f87e09657 0x1fc1f3870a96b3 0x15ec41f879696b7)) (q (w 0x20fe229818516b2 0x120424285390799 0x2cb4595881e96b3 0x1e842c08812903f) (w 0x20fe2d3883e9027 0x271444082c714a9 0x100447884b315ca 0x111c01a8a509103))) (q (q (w 0x216c5a94b5d85a2 0x11f4094848702e2 0x292a5afcb5910b7 0x37c07f8b5f075a) (w 0x2d7e440896916ba 0x128242dc85b0909 0x11245ad819d0842 0xe745ad884b0146)) (q (w 0x17c2248423075e 0x216c45183ab00ca 0x14fc06f84db0352 0xb3458882cb0a82) (w 0x29fa1cec401124e 0x176c0ba8171011a 0x2d4c1bb865b0ebe 0xf0424382c709c2)))) (q (q (q (w 0xeac03483af164e 0x249c0d688f110b6 0x195a5a9c2890802 0x111c26d8a2b9456) (w 0x2d4c06f82d1125a 0xe762d48401073a 0x2376441836111b9 0x1fc1f38a1b0d59)) (q (w 0x1d7c212816900ea 0x2944546837908ea 0xb144968b27088e 0x237429d853f15fe) (w 0x109620088f105aa 0x220c1b28427075d 0x23762008b5e8d5b 0x292c49a806910b5))) (q (q (w 0x2d4e32b80df01fe 0xe7425a896916ba 0x842d4840111ba 0x20fc0c28107046e) (w 0xd24440842491bb 0x109617b82ed069e 0xddc03489a508e9 0x2c9c22384431196)) (q (w 0x12d414482c5124e 0x1094356853b0a7e 0xbdc335840111e2 0x20fc0c2810711ba) (w 0x109641f8020858b 0xb4452582fb15e5 0x76449384b3131e 0x19ae20082f30372)))))) (q (q (q (q (q (w 0x3fc07e8b4110b5 0x16a43358b5d01be 0x1502335c40105e6 0xe7425a8b5d16a6) (w 0x1094200866b0b52 0x61408382c505e6 0xbb422e8b1c858b 0x10961988b54873b)) (q (w 0x222a26dc4db088d 0xbb458e466b91f2 0x3f407f81ae8d5b 0x1cd42bd88a0907f) (w 0x1936198864c9103 0x1e9c445c57b1049 0x12ac1f28b5091bb 0x2cfc58c48f1894e))) (q (q (w 0x263e11f88f9811a 0x298a4d2c08d1475 0x1a963528777006a 0x1c2a162c2c51675) (w 0x298e046870b87ca 0x137258ec5770eb5 0x245804b41898a 0x169c1624b01801a)) (q (w 0x110c5828446858b 0x1e8455686b0960b 0x6740b14b518f4e 0x169c16288e296a7) (w 0x1b342bd86e2858b 0x7aa5afc2c516ab 0x1484006835f135e 0x2d320f5c4c70966)))) (q (q (q (w 0x6a456281eb075a 0x279c43584b315ca 0x7ae2d48b5f103e 0x26be037813902bd) (w 0x207a19dc33b06a1 0x76416880fb1382 0x7ae5af89e703d6 0xcc457f8b3315d9)) (q (w 0x7ac59d49c1865e 0x71c59e898e83d7 0x17dc2ed82d102e6 0x12ac5ad865b01be) (w 0x2b1607d8b5c931f 0x20943f080171031 0x2cce2bd87590f9e 0x1e9c3cb80170f41))) (q (q (w 0x8459987330f2a 0x8945868539158a 0x27041a8825504ee 0x14b411b84f912d2) (w 0x10dc01040178336 0x37c3288643123a 0x121c1f982cd094e 0x4e4240848516b2)) (q (w 0x5c0eb81b3075a 0x15ec358401790d6 0x5c0c48b338d7e 0x5e0f585a916be) (w 0x2cf6010845111b9 0x8945868539158a 0x25a44e0835104ee 0x2cf213bc19b046e))))) (q (q (q (q (w 0x112413b899101f6 0x7ac5af819b002e 0xf9c4c740178b52 0x9de00b8a4100fe) (w 0x1114168803503cd 0x2374228802101f6 0x7ec4f1498f8892 0x3ec22182d107f6)) (q (w 0x9dc224898f167a 0x16a45af8237002e 0x117200bcb3b03d6 0x25a41428aff166e) (w 0x2ac33580a084ef 0x9d448488fd00de 0x21ac13b81d7008a 0x19ae11b8425033e))) (q (q (w 0x6ec0dc82750675 0xeb44b580a68677 0x9cc1a8822f0462 0x19ac435833b04ee) (w 0x2d7c0cf81eb046e 0x238c40f8b3b002e 0x5c17a8b54802f 0x282a00bc5a7058a)) (q (w 0x80426f40a784be 0x21dc11e41eb83b2 0x8c637e8a20845f 0x97e36684530f31) (w 0x1e841f7848f12b1 0x15ec35886ef0f4e 0xb165a886cc84ef 0x1d2417981b50739)))) (q (q (q (w 0xe76119844c8677 0x20aa226c5851655 0x13141e0466b846e 0x73e13581ce8783) (w 0x11023f9c2b70fe5 0x12f43394441800e 0xdbe25f836e897b 0x14ea25fc4c11391)) (q (w 0x6444c346738966 0x21de11588469057 0x1b3247ec4e71415 0x1fda0c9c6b10326) (w 0x15ec3cd47f780ae 0x25ae00b89698ffe 0x1e824c3cadf0e41 0x15fc358498f95f6))) (q (q (w 0x15fc36649918d76 0x169c4b549c18dbe 0x1b742c086cc92d7 0x278e072894e9393) (w 0x253a0f2c1e50f31 0xcbc1a8417b82f6 0x7de0fb8b009443 0x1b722e6c5cd0f85)) (q (w 0xb2236ec7eb08ae 0x77c57242c981ee 0x1e64228879a8fd7 0x2b7404088da8f33) (w 0x1ca435f86e30fc2 0x114450048db8fe2 0x1adc0be871a9403 0x278c390417d9482))))))) (q (q (q (q (q (q (w 0x1fa43d086db0dfe 0x1c144f187268d6f 0x1b6e3f786e10f4e 0x1fa63ff84510fe1) (w 0x17e6508857b0bf1 0x18023f8caa90df1 0x100423e46018376 0x29062c087f893c7)) (q (w 0x23f43d04ac58f36 0x25843cb48fd8f4e 0x2be42288b2292c3 0x2cc43884adf8e86) (w 0x28442bf88b895f7 0x2c362bf87a09423 0x2c8e3cd857f0ff5 0x2084595c57f0f4d))) (q (q (w 0x114428b87989663 0x1e5a28bcb231662 0x1fe259bc79b15ce 0x2cdc2c087db15ce) (w 0x1e663cc87a695cf 0x79440e85810db9 0x1b761f2879683cb 0x25e259ec845097d)) (q (w 0x25ac0f849798a22 0x2d4613a835092d7 0x1e6a5adc5a712d1 0x169c59d4b5d8b02) (w 0x2d862d3881e96bf 0x1ac4557819311f9 0x8dc14285f88327 0x218a136c26d04d2)))) (q (q (q (w 0x15ec2a1881915ba 0x1144081819307c6 0x23041f045f98042 0x4e41f9817d086e) (w 0xe74290806d12fa 0x21ac0d483ad0a1a 0x37c13882550bf2 0x12b412281dd059a)) (q (w 0x9b4165824315e6 0x9a42d38b6116be 0x2374010845112d6 0x2bac505406d8b4e) (w 0x64c2bd86bf169e 0x10041d6885a8327 0x2bf435481928487 0x9c45af806d04da))) (q (q (w 0x1b64b585a704aa 0x8441d689ab16b1 0x9fc14481ad103e 0x169c5af806d12d6) (w 0x37c59b87a08327 0x2b744a342458042 0x9142bd86bf07de 0x37c010817908a2)) (q (w 0x1b41a88193059a 0x9162d388dd0b4e 0x12d4134c3ad1239 0x6844848a550272) (w 0x64c1228afd1622 0x1b41a8896b04fe 0x73c59c419396be 0x6861448285035a))))) (q (q (q (q (w 0x211435b88590db5 0x129c32d86530bb6 0x31c0618543111a 0x67c2ac810307c6) (w 0x20c0e881a1059a 0x5e45af8193033a 0x25ac036827f06a2 0xbec12741038b4e)) (q (w 0x40c5888909011e 0x64c04181d10342 0x169c036827f16be 0x16244cf406d92d6) (w 0x1ac427383ef12b2 0x1a9a041c7a90f42 0xf8c29289090a22 0x267c32a854311ea))) (q (q (w 0x1afc57583ef1252 0x207c13f80830af6 0xd2c4b585a708a2 0x23745af802100da) (w 0x1ae454740838b4e 0x24242cf81d10d3e 0x1aa4198832f10d6 0x9fc5af808302fa)) (q (w 0x20e4b5806d0696 0x2ada081c2891621 0x5f617d824f1356 0x9fc5af81031212) (w 0x1b4041896b0696 0x64e04784d68107 0x101c15889210599 0x64c48483e30512)))) (q (q (q (w 0x169c5af827f103e 0x20c4b5806d0696 0xfc41b389e880db 0x169c03689688107) (w 0x2a2c1428b3a80db 0x188c30680c50986 0x1b40ef8a5b0596 0x236a036c96b0b4e)) (q (w 0x26ac1ce80db04ee 0x73c10586a70d52 0xb0c54b86ad096a 0xd34176833b0b3e) (w 0xbd42ac8349069e 0x63447840db8b4e 0x109c34b89991136 0x14fc2a188830ad6))) (q (q (w 0x2d7c06d8289080e 0xb544b585a70ab2 0x2bca06dc06d05ea 0x5f419d419d8356) (w 0x1b41a6896b0b4e 0x2c120becb5f01b6 0xa2407e853f0846 0x5f40d0c40513ee)) (q (w 0x1b417a80db16be 0x5f607e88c881b7 0x23720e7c0fd14a5 0x236a06dc5a701b6) (w 0x82e35485590af6 0x169c10584010d65 0xb140038ac10eee 0xd340ee82510122)))))) (q (q (q (w 0xbd416a80db12d6 0x223434840db80da 0x11040af8543031a 0x156406380c3017a) (w 0xb5414481a105a6 0x167c1a482f5069e 0x2b6410683f70452 0x1fac1a681df0496)) (q (w 0x1b4179896b01b6 0x249c2ac8852831b 0xf9c46f853909ca 0x24401782d30d52) (w 0x169c0c6833b1582 0x9442cf82f505aa 0x92c56c820d07ee 0x36c3f5834d03be))) (q (q (w 0x237403682f312d6 0x1d5a036cb5b0b4e 0x2d2438940db85ce 0x7ec0f3418d968e) (w 0x2a40ab80a48343 0x8ec485824082af 0x21d45a1856c83f7 0x196c329861f108a)) (q (w 0x654366420b8956 0x1b42d542298f26 0x9b654f87ac848b 0x1dda13bc0fb1195) (w 0x158c2d3019a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(11,106115153797167),(12,411078048925814595148352666896638757109794),(16,1753174),(36,954875282531164297),(43,843872),(46,74961296459468102040813598),(49,139103992668299),(54,16644579511),(61,435806883542358030672054009992),(63,9664061455),(65,114912522731674),(66,122406174417886809864421391),(68,963870386016665623),(83,3837359664877107675153),(91,465561775529117575319551556915063255744546),(109,36573806468974221193379865),(129,1094492919300546707),(154,34457485285851971472023562),(171,62871116281940435107168392),(189,10551803339584254976022),(190,118761685704851),(191,8539496118570289373311757392994342),(195,12886081569),(198,105563317608481),(201,1058442681200550027),(203,68916151262428048192077964),(206,76170997623344365080494214),(208,1035923583015133318),(210,11289920813158069854226),(211,194621209395299),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,1040455773099180175),(229,10846928735012546469894),(230,10847144907794660253702),(231,1035946124077326470),(235,100616656593031),(242,1117021364810874969),(243,1035923583082487942),(244,1035927981128999046),(245,1040455771018895529),(248,1425454),(251,1026919682966651047),(252,101716571013289),(253,1360192643736616998),(261,4665429614388554891587012679557152),(263,136355079921832),(265,95669055742090),(266,128654404575370),(267,128654538793098),(269,2515266397298923036788905084207132),(275,52780920479773),(276,864774697848881185),(279,14508844018487257410519054),(280,810742502202245148),(289,41210997076762883251300305655851900950),(290,16913465527),(303,963853889651286074),(305,11806208971938969419793),(308,1094503916496961675),(310,1035945574924869696),(315,7932924194549354545286),(319,828762948562706567),(320,1522279351851835410),(321,6442835983),(323,117657945710681),(325,100067639189650),(326,1089971177462849682),(327,133052988022930),(328,133053122240658),(331,1616849446132883526),(338,1441187618913378336),(343,121508719665298),(344,1089987120582672534),(356,6789226075724599992455),(364,123617129618052973334986786),(365,11806208974138932191257),(367,1121523315976298665),(373,4772522824638343840398824986836989585221943310),(376,1121521114201645228),(381,133605092581515),(401,14094516317),(406,2515266397298923014271456770277404),(416,12987485162342346924063),(430,14942313105852063088706),(438,3579060206902842753046),(439,307042076882487431396084695084),(441,1657381842779119633),(442,12027736550504451858438),(460,136349643120727),(467,1486246156249423882),(471,128657626120396),(480,133606300901530),(486,1135036313882042570),(495,1292568831210151968),(497,1099011912090706067),(499,9664471121),(522,931043344219167655751412285492),(530,869295894763380881),(533,9003002017000365129817),(550,1917053),(554,968367938397724810),(558,1026919683100868776),(562,1121521666105204940),(567,1121521666105114777),(572,16242098262),(584,307039356319737415769300418588),(591,1139536064882999453),(593,9150625516330419536014),(599,14942159955973048975366),(600,15089733908562725388294),(602,15705358563),(603,16242229475),(604,3579064710499651502097),(606,297137347494716228791800496162),(607,62476231120297846563851675032787419202),(608,206716307021912),(614,1035927981732978822),(621,8523418197380820164758),(631,13282196222757367775272),(633,1121523314097201318),(634,128108541313192),(635,136355079848104),(637,194621410746467),(649,1089992070465749194),(650,36573843362462369485094944),(651,136355683942489),(654,8670987640872774254747),(656,138554371571884),(664,968374537145409671),(674,13872496542212319518776),(676,129207381934285),(677,12322888965331752706122),(678,133605830877331),(686,1135043461982863572),(687,1117027414004367540),(688,1135043461982617780),(690,124523823969265791388745760),(705,1837536825339363386),(712,37783396393906147640672288),(713,2941263),(714,1396207697397170198),(715,96768768655375),(717,117570471175457090184601610),(719,96768768655499),(720,58337054090517623562469515),(726,14351864145614343323654),(727,4464580488031405129753),(728,14499438098204019736582),(729,14315123789751604543522),(730,2312442300355490579888528234397714),(731,14499591230488700059682),(732,14647165183078376472610),(733,8412710679451136041097),(734,3449143),(735,3837283091039662768160),(736,3514655),(737,3547451),(738,3514641),(739,3350805),(740,3547417),(741,163425615864559321056148537350),(742,188030850195478),(743,3416349),(744,3547421),(745,3383583),(748,1116998272918749241),(749,3547423),(750,108202661326189092844003375),(751,1783493629810917434),(752,1801508028320399418),(753,3187043),(754,3187015),(755,120956615057555),(756,15237276345301798739990),(758,1693488158186725432),(759,19647258394225192691040270),(761,3481903),(763,3547439),(766,8966176092743229816966),(767,29319845686869884500394006),(768,1089972277175771305),(769,2810167),(770,3547447),(772,3383611),(773,129206173704365),(774,1040432681274704047),(775,13872496542762679066649),(776,13873068562588792995896),(777,80273610948675),(783,3547457),(784,3252579),(785,1117019716348993711),(786,9150449805020680085568),(787,133604756594787),(788,15052993570294320398402),(789,3285347),(790,64684283546847403920375894),(791,3187019),(793,1040450275608019079),(795,1139544312159854731),(797,3481935),(798,3514703),(801,3383639),(802,3449175),(804,3514711),(806,8412584596254762442891),(807,80273610948638),(811,9298276039463033012434),(812,500916249595990120877827675837286534676546),(814,1035908187906162790),(815,1089951383434608754),(816,702641815480746012),(817,1040455771153162409),(819,3023207),(820,972895730502123655),(821,105562780344367),(823,1139544311555612853),(825,1099011915513651410),(827,1139544311220289714),(828,1116972981198831736),(831,864757652734271518),(832,86322065752122),(835,20605488376129393170920806707225968668),(836,11806461196059701379097),(837,13761721474687680520226),(838,3579060201952221806617),(840,36574286124867380446691360),(841,3449191),(845,1544791853705740358),(846,9335147005214604058805),(848,3579060207452397232153),(849,11806208973589243494429),(850,73148498539327906527953046),(855,29319845722928921511723030),(867,684627416971264024),(868,36574286084320138514137113),(874,9150404801458388541468),(878,6510223418),(884,3984857043629607616544),(901,29319698108413695196577806),(902,129208119345182),(917,139103993217163),(918,116560246309013),(920,819735405792378934),(922,80273610948666),(924,864771402066083904),(925,9298276039463032750258),(927,80273610948686),(928,96768164479022),(929,963869287847886934),(930,15705227350),(931,80273610948704),(932,125903880405126),(933,24181431311140196295327758),(935,23879015370781403396653070),(937,3288653839),(939,36573806468974221797482528),(941,1135006073687965820),(943,125359158263965),(945,3579064710502537543712),(946,3984933617466851196945),(947,26296202859679909463449626),(948,1602473784304346536324238242103311),(949,55497419007051623021921723318199173186),(950,127008761258150),(951,138550679789622),(952,128104850071694),(955,1089971726278901906),(960,788225053955334286),(972,136353803870266),(1000,100059182391311),(1009,1116992773347090489),(1010,1116998270905163831),(1011,14315123807345938333762),(1012,1135024762164027481),(1016,1116978479696125980),(1017,83568722632727),(1019,1884256),(1024,1035926881885814886),(1033,15705358438),(1038,16644915320),(1039,2064618),(1043,10551893420373096783894),(1044,13429788191944845434924),(1045,4612122915974116999197),(1046,1504255607157899334),(1047,196819561537603),(1048,196819561537571),(1049,125359158403281),(1050,3383655),(1051,2941249),(1052,1445712111812001830),(1053,2629919),(1054,1445673074652561430),(1055,1022435325195247754),(1056,824254950418817166),(1057,36574286156398625823326246),(1058,3449209),(1059,1026919682631098536),(1060,207265190445136),(1061,1117012018828288152),(1062,1094503917638443206),(1063,1026940026482163865),(1064,3383599),(1066,36574286124865180886564896),(1067,12986944725439260139551),(1068,1693419988130259032),(1070,1589788262728384526),(1071,1441253589946597408),(1072,36573843430029008950460454),(1074,9150625517433353994438),(1075,1026940026280878283),(1076,3023183),(1077,1094475876802961555),(1078,73450766883216111613165715),(1079,12987052816778052313120),(1080,2515288693821595256373964144181282),(1081,8744526850458294542350),(1082,1441187618644942880),(1083,1067478468093370536),(1084,1040450275608043655),(1085,1040440377856114857),(1086,1044962120431952007),(1087,8194885798074113179567715988537373),(1088,138548264124550),(1090,255044967790932805512935505942),(1091,118211527385238),(1092,4464598511777978187824),(1093,138555109081147),(1095,101717040849042),(1096,2629947),(1097,1044962122311065775),(1098,1139547611231568050),(1099,851266649557827642),(1100,963850593868234838),(1101,3514721),(1102,2892097),(1103,29319845686888028321480733),(1104,1134987379708313724),(1105,133605160050886),(1106,3383607),(1107,36574286084320138514333728),(1108,19647258430258388293386262),(1109,2810143),(1110,26599578080260235488083990),(1111,95667175825457),(1112,2547999),(1113,2810191),(1114,529896368500471543287483908110),(1115,15369650290),(1116,1089970077414260850),(1117,1040432131183337622),(1118,139103523545288),(1119,1117010367546597430),(1120,2892119),(1121,1040450275608289415),(1122,16309330098),(1123,29319845722916825407553568),(1124,118761685434515),(1126,1035946675981140168),(1127,1094504467595583658),(1128,3383631),(1129,2892111),(1130,29319698112943135964528654),(1131,2744607),(1132,2914918847612801204241),(1134,16913465464),(1135,1044962120432017583),(1136,1040432130981970062),(1137,2064414),(1138,1134992872366907451),(1139,1035913683047817277),(1140,1089956879381569597),(1141,1612355193964904486),(1142,1053938531213361290),(1143,7563885732483294199948),(1145,126454307012635),(1146,3481969),(1147,73450914551760238665187532),(1148,138541619470351),(1149,65288783476248604570755208),(1151,1026938926702100680),(1152,13577290080341602082863),(1153,2028404384168011861222355525255174),(1154,129758144053387),(1155,1855518784631472160),(1156,828762946549137542),(1158,129207784136843),(1159,129207784038539),(1160,1139536064144818376),(1161,58336906516558436010918024),(1162,3837359667078278545440),(1163,62870599741574576577020040),(1164,267426484357418296469126529103),(1165,29319845682384428492775456),(1166,133605092835482),(1167,8412710711340798935190),(1169,1693488158186733624),(1170,26599578134303431016529945),(1171,1040449725516931207),(1173,123314123386407213708361757),(1174,133605160050838),(1175,139103993176218),(1176,8412683683694915035271),(1177,6491118844266153468700924303376398),(1178,133605831123098),(1179,12986944727638752886809),(1180,118211594494102),(1181,26599578134303431016529942),(1182,14094540954),(1183,10551929440923711389721),(1184,11806479192865420607517),(1185,3579082729849184927758),(1186,1544788004408262688),(1187,29319698144468883111936022),(1188,1116976276981882958),(1189,29319698112917294823981070),(1190,129207783759947),(1191,10551803340134145040406),(1192,36573806509514864780902425),(1193,76472675437228434505547921),(1194,138554371571883),(1195,139103993348301),(1196,37783396438947093528903760),(1197,53198971783200660266270860),(1198,129207784259723),(1199,29319698112943136233275424),(1200,1982542),(1201,29319698112917294823981078),(1202,1657384043480358991),(1203,26599578080272879938953242),(1204,2064480),(1206,1035925232752582790),(1207,86446313061697219199238175),(1208,55917283791708376690819104),(1209,55616491349509745386070151),(1210,127558852821127),(1211,7859033637662647066764),(1212,8744225121931000152134),(1213,9298253517067185127626),(1215,55617266144289887205113992),(1216,9150562451642387767445),(1217,10551929453568162258970),(1218,2515308503280075497729613917339700),(1219,126449676247070),(1220,118761685926023),(1221,1612355193965133894),(1222,29319845722916825340444701),(1223,126449676247098),(1224,16241524752),(1225,1121523315976364201),(1226,8966176093294126874824),(1227,65288746528717261354746001),(1228,133605428011155),(1229,1121529911972389045),(1230,29319845722928921377816598),(1231,36574286156395326617550880),(1232,1508759207657734176),(1233,29319845686895725909377038),(1234,29319698108436786014584863),(1235,101167352135719),(1236,75263159357832243644145800),(1237,792729753094414482),(1238,4464548965583463874585),(1239,6936696433976766767243),(1240,53199119357155448965939336),(1241,14765604891),(1242,14764564507),(1243,14764630091),(1244,1932165742687092768),(1245,118211594018951),(1246,127008761233513),(1247,827042477460455760500823244872),(1248,16241590296),(1249,68623707732133345900019043124610875426),(1250,623996742166823858302160109778),(1251,1094504467595583690),(1252,15704719384),(1253,16911917086),(1254,1139544311555596466),(1255,1504253408134668358),(1256,8296332496021207130562548075782162),(1257,100957481266335730660638790),(1258,62871706699349633019265160),(1259,1094492920508293259),(1260,1094493471136735385),(1261,1139539913173713066),(1262,113643491624268673533354039),(1263,6775144348107096136484854834585618),(1264,1117027414004367539),(1265,133605428486346),(1266,1040455772226904199),(1267,1040432681274515591),(1268,1026935627563204762),(1269,13556752411),(1270,1058470170803421322),(1271,3837359664879322398752),(1272,1026931779137937562),(1273,15089887047994768236578),(1274,10551929453568162258958),(1275,1094493471136735379),(1276,1121529913046376658),(1277,1094493471136465043),(1278,138548935098401),(1279,103916064104594),(1280,15532703509396941709399),(1281,1661881594719895584),(1282,3984965147614729855008),(1283,12987052816778589241376),(1284,9150625517433354133702),(1286,1657391190238691376),(1287,58337349238422802915295372),(1288,133052987965608),(1289,1117027413668823244),(1290,116009685147786),(1291,819708462857895969),(1292,1116992768381034553),(1293,532377691032703401500782886926),(1294,1094503917571096746),(1295,12214837302),(1296,7121271974300937879709),(1297,123615100291544634567647238),(1298,8670992143371077992590),(1299,71032915212461105579409543),(1300,1139514620849135674),(1301,9298276039463033053394),(1302,792729752825897095),(1303,1967611635298214628990811881299983),(1304,1094503917571219669),(1305,12654903332112488210463),(1306,14765605011),(1307,120960843423898),(1308,1855604549021794336),(1309,3579064710502537232398),(1310,100062068351030),(1311,1040428282691272873),(1312,15704260667),(1313,1139536064144801946),(1314,1661885444017373222),(1315,972895730300936330),(1316,8929048386624566739079),(1317,98416425255046),(1318,1094498968359321746),(1319,1035946125889290383),(1320,1035946125889290374),(1322,133605831139506),(1323,1094498968694866066),(1324,16616688737389691836617105506075492358),(1325,1040432681274695830),(1326,564555066033151200969620537478),(1327,1040450824424702118),(1328,8523422700980582056135),(1329,29319698108421941600968726),(1330,128107534688406),(1331,127008760782983),(1332,1040450275608436886),(1333,1040455769877831815),(1334,1089992620221554834),(1335,41210449345230768672792641907717226632),(1336,9335147001364501561498),(1337,129207784546474),(1338,12322888959833724805134),(1339,7084252339176946802719),(1340,12885844032),(1341,12617969311018801094687),(1342,12885925952),(1343,10469621787),(1344,62871226962395530910769183),(1345,134156727894231),(1346,1504255607157899278),(1347,105557411618831),(1348,1026919682966642856),(1350,10470252679),(1352,98967590600734),(1353,864790096045736000),(1354,824256600088977543),(1355,9298276039463032791218),(1356,1116998273120755879),(1357,1040455773099180166),(1358,1094503917571063974),(1360,1094503917638443174),(1361,788225053686874250),(1362,702614872076328991),(1363,1585346240181895200),(1364,9150287705671201398812),(1365,1914087023149891622),(1366,4464575989929402900497),(1367,1116976276981882938),(1368,8966153565944704819334),(1369,128654941454504),(1370,819711762869313590),(1372,127008962789590),(1373,29319845718421472788291606),(1374,1040455770549117063),(1375,788210208870621214),(1376,96768768532615),(1377,129207381500043),(1378,1917024),(1379,1585320401323024416),(1380,1657391190574424112),(1381,13577348633185682464815),(1382,65289410719586457463455889),(1383,26599578134329822517215302),(1384,111610900471954),(1385,1094503917571219657),(1386,1982698),(1387,702640713217220636),(1389,31133086873891927057096778),(1390,1135033558256771143),(1391,9150548929847785488473),(1392,4929100957977402469016370397888576),(1393,792729752087707787),(1394,1117019716348870822),(1395,8633540145642039672854),(1396,6510223390),(1397,1135043460975263849),(1398,1062978719843729580),(1399,1917006),(1400,9664462929),(1402,1117025763930816617),(1403,1117021365884239977),(1404,1116991675178483832),(1405,1982494),(1406,968375087236792473),(1407,124806650757288),(1408,1026919682631073959),(1409,133605160050823),(1410,9150553451042148909206),(1411,139103052218396),(1412,101167351849095),(1413,120956614992011),(1414,15435980902),(1415,14094123083),(1417,1040432681274720431),(1418,10335526995),(1419,1916958),(1420,3892699151),(1421,106696190047079233931657230),(1422,1135006073687965811),(1423,1917043),(1424,963870386016215063),(1425,1982560),(1426,117657945194519),(1427,1094500068206264470),(1428,133606300901577),(1429,16643981427),(1430,2064491),(1431,15704965174),(1432,16644980856),(1433,16912613392),(1434,10551974491763392094230),(1436,138550546104488),(1437,2064626),(1438,69953138596587998348935589746864357442),(1439,16912072763),(1440,127008962789574),(1442,4381530368342877960578152063369350),(1444,83569393803297),(1445,76471642491624498616574016),(1446,1094503917571096749),(1448,7121289990348245041297),(1449,66498041368780108440174737),(1450,16912678936),(1451,73147133381172415805235314),(1452,9298253517065238765722),(1454,876640),(1455,1982657),(1456,1917121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2380494,get4 s2380494 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2380494 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb2161c18b11c5 0x174c0ba42c587ca 0x9741f2808d0aca 0xb9c36186d305db) (w 0x1f62179c0df0eae 0xbce179872105da 0x252219dc3e50fb1 0x37c23186c305da)) (q (w 0xd2618d890685db 0x21fc253841706b9 0x211430a865110b2 0x17542e983eb07da) (w 0x18b21a5c17112c6 0x2a1c385434d81f6 0x1b3c38984630f5a 0xbb4179434f81be))) (q (q (w 0x37c0f8806d069e 0xfcc24386ae85db 0x2b9a179c4850902 0xbcc1d6881308a2) (w 0xbb407d802108a2 0x4bc58d42ed81be 0x1eb425386f107ca 0x1204243849b150e)) (q (w 0x1ee43dd83ad164e 0x1c4c3da85810afe 0xd9e2bf87ba869f 0xd3c2288021164e) (w 0x1bd21a7c7b50f26 0x1204243849b131a 0x1e5c2c087db075a 0x139c12e89ef07ca)))) (q (q (q (w 0x121c48a8960873b 0x100456a83ad0902 0x112422880210886 0x7c412e84e7073a) (w 0x126c47388c6873b 0x26943ec43e1890e 0xf8424083f78746 0x15fc40a442784ba)) (q (w 0x114401084430802 0x1e8439084270892 0x1b4176834f073a 0x1ee2176c1f1048a) (w 0x12041d6834f8b02 0x1c4c0c086f10936 0xeb458b439d8f26 0x62c372849b0902))) (q (q (w 0x1b4176839d0322 0x3ec46442ed848a 0x114423180210d9e 0x101c3dd439d8892) (w 0x28ec1d1857f090a 0x7c41ce8a870f5a 0xe7603687390f26 0x127c4a98b4b02c5)) (q (w 0x109e3da8045008e 0x3c03a833702bd 0x109c08f82ef05f2 0x3cc0c086f101a6) (w 0x5e40c681870e26 0x1b43da8739073a 0x47a007c2ed048a 0x1cfa1cec0d30332))))) (q (q (q (q (w 0x6a4167442781e6 0x45405441a9835a 0x79c0fe896d0742 0xb3c1c180cf008e) (w 0x2c9c144840714e2 0x15fc3ed87dd125e 0x1e5c3eb86b50b02 0x1b4c21381a9012a)) (q (w 0xb5417383db07ca 0x9743ab80a713de 0x2842067c1f109ce 0x6d40db834d164e) (w 0x5f436387490366 0x112422884630042 0x27dc01040cf819e 0x11fc1f0844908a2))) (q (q (w 0x19742bf8815080e 0xbb412280cf0f42 0x33e0f8800f04ba 0x45657d849b1331) (w 0x6440c5864f0dca 0x914176800f019e 0x181c07082e8801f 0x6c42db8173010a)) (q (w 0xa7412d82570bb6 0x82c4f789630cb6 0x1eac16284ab133e 0x1edc27387370f66) (w 0x844ec86ce819f 0x33c224845108c6 0xadc2bf87bb0e26 0x33e3c9812903e2)))) (q (q (q (w 0x112422884430041 0x60409c86f083cf 0x1c4a105c0cf0e26 0x1ce409b825794ee) (w 0x1b02067c0cf0416 0x1b1436886c30696 0x82e3ab82e70db2 0xfcc2e98a3908f9)) (q (w 0x8402e893b02e2 0x17606f820b01f6 0x2964b681a10149 0x143c23e8539059d) (w 0x26343ed87dd090e 0x1e5c37a85810afe 0xf9402e86b5014a 0x29c4f782d507b6))) (q (q (w 0x97409484e70eae 0x4e4033805b00d2 0x1b40f880cf00c2 0x2343ec405b801e) (w 0xd1430a85d302e6 0x4a402d872111ce 0x7c4067813904ba 0x272202dc00f00da)) (q (w 0x3ec36189c10486 0x1004352405d81be 0x8402e8443088a 0x16c224845108c6) (w 0x176061873e80b7 0xd142458b3d0c31 0x1bd42bf8321131a 0x29627387970f82)))))) (q (q (q (q (q (w 0x17405281370351 0xb541f283eb07da 0x1614273875713de 0xfdc390405d84ba) (w 0x17432e83e1146a 0x1b1a02ec1f104ba 0x197a052c0c3069a 0x32c20087350afe)) (q (w 0x118c01080a503ce 0x33c02d805d08a2 0x16e0368245001e 0x62c0c881390dc9) (w 0x1b400780cf00b6 0x193c09b86e480bb 0x16c0c5819100ba 0x3e036800f019e))) (q (q (w 0xd1c150868b0829 0x14b416a85690686 0x71c25d877705a2 0x139c41888eb1316) (w 0x120410889da80b7 0x16043dc805d875a 0xeb457340a58f26 0x17458b40a785e6)) (q (w 0x134427d8ac8819f 0x17ac33281cb04c2 0x12c417282e30b66 0x21642b685ad0b62) (w 0x211441788310982 0x1954329883511ea 0x2bba0d0c4e70ca2 0xf942438481075a)))) (q (q (q (w 0x6820d4c4ab094e 0x13c05380ef01d6 0x18dc4e440a78352 0x24bc42741cb9382) (w 0x10042978ad51012 0x71c222844709a2 0x3ec02d82d106d6 0xb9c05380210396)) (q (w 0x139c42c856d05aa 0x2c11b8585056e 0x194441a865b0c3e 0x16e0d48653108a) (w 0x33c02d805d1025 0x8444ae405b814a 0x100425b8ad500bb 0x840e580fb03ce))) (q (q (w 0x1b402d845108c6 0x14fa02dc00f048a 0x24643d640a787f6 0x1cac3d783f308a2) (w 0x1eec28685110c6e 0x1e4c2c0857f0f72 0x6a6273806700d2 0x2acc0d0826b154d)) (q (w 0x2b9c33780ef01d6 0xadc25a8b1715aa 0x291429341a1846e 0x14342878511095a) (w 0x9540e381d10342 0x139c01089ab04a6 0x29541638a508343 0x72e25a8ad50802))))) (q (q (q (q (w 0x72c2878637096d 0x19c030806904a6 0x72e02d8245001e 0x72c01084510341) (w 0x13c005806d0352 0x16c033806100d2 0x1ba20d0c245001e 0x26ac28888e704aa)) (q (w 0x204c19d850d0272 0x1a403381a10f6e 0x3c036800b00b6 0x68613b86c680b7) (w 0x24d429e8a130a15 0x197c0d681ab12ae 0x1cd42c0857f0022 0x41c18541a9835e))) (q (q (w 0x68448481b3036e 0x101c33b847e820f 0x1eec0e5c2890343 0x2b520e8c7930afe) (w 0x2582105c4b50a9a 0x129c32888d10a96 0x121423f83a3090e 0x257a066c0cd0512)) (q (w 0xf941b88a05129a 0x9de2bf879684b7 0xa2625b825b12c1 0x114410580cd0342) (w 0x2052066c4e70042 0x3343d0857f0396 0x16c12281a9039e 0x4412d873e819b)))) (q (q (q (w 0x226422887350b02 0x6bc32e84e7020e 0xb5425688428023 0xb342a08543038e) (w 0x82083c53f05a6 0x41c5288ad50512 0x25c2083c1e709ce 0x239c29f82cd0a86)) (q (w 0x1e842bf8137102a 0x32c0f381070f6e 0x33400880c90186 0x1b92008c06d00b6) (w 0x16e12b81910316 0x11fa066c18b0c9d 0x33439c41078936 0x2940c580ce819b))) (q (q (w 0x4540c581d0814b 0x29602d80a50352 0x29409c81370199 0x914036801100b6) (w 0xdc441c400f801e 0x29607e8b268023 0x1dd2067c49b0e09 0x99c12e86bd0326)) (q (w 0x1f7c1f2889f04aa 0x1204243849b0e0a 0x20742bd83ad104a 0x152a08ac7bd0f4e) (w 0xe8c3ef8ac711a6 0x101c23f8485090e 0x1fbc08a86791662 0x456036800f102e))))))) (q (q (q (q (q (q (w 0x68640e82691661 0x19e407e8b271661 0x3c40681150342 0x29d431e82ea822b) (w 0xd120d0c25d011a 0x71c12a84d5106e 0x143c129824f095a 0xdc435081a10eea)) (q (w 0xadc3f787df07ca 0x68640b880b0eaa 0x247c06f80fb0485 0x1004488847d06be) (w 0x1c9c38283210342 0x1a403080670272 0x68603687bd101a 0x71c3ef80110685))) (q (q (w 0x1fbc16682d305aa 0x294440b806d0f7a 0x150438284ad0642 0x32406180cb026e) (w 0x15ec41281a10cf2 0x4543d3881d1662 0x46036800f0f7a 0x1ef4008818b0e4d)) (q (w 0x98a007c06d001e 0x1f4051401185ca 0xe441ca8122822b 0x2b742bd898e8343) (w 0x72e1f983228353 0x32e06480cb0a81 0x23320e8c8f911c5 0x62c3da420b8842)))) (q (q (q (w 0x155405342438e3e 0x9161d5847c814f 0xeba12bcb411411 0xeb423e4245848a) (w 0x1fcc044425b875e 0x6bc0da819c8113 0x228a131c3ad033b 0xaac06e426994c2)) (q (w 0x1dea144c121024a 0xac222429d8fca 0x62c3dc42a1805e 0xb3e39182ab8ff2) (w 0xb6e16d80e31079 0x1be2174c3791261 0x89e02d87b1044e 0x23ea175c0ff0cd1))) (q (q (w 0x18ca176c28b111e 0x784516430b9582 0xcee1be887c8647 0x5fa1a5c1d509e5) (w 0x106c105417f85ba 0xd36108883e8417 0x1e0a1c1c10f02bd 0x3f40d543e1942e)) (q (w 0x7c21fbc2d30a62 0x2243874415849e 0x1a6c21a40899642 0x109e07a89fa8837) (w 0x5d2220c8ab0875 0xf943fd44bb8102 0x116c230862889af 0x11861b583d688b7))))) (q (q (q (q (w 0x7c2279c89d0955 0xd0c16a82550c1a 0x5ca27dc345054a 0xf943ee450b9076) (w 0x149e04683d68a4b 0x59a297c8d71509 0x4bc0b945598182 0x16c60c587248ad3)) (q (w 0x15400e81ef14b1 0x5cc11f823d016a 0xa642ed85f702ea 0x7402a84b083df) (w 0x5cc11f823d016a 0x2342e98851104e 0x1560fa84bc803b 0x187c1a381ef0689))) (q (q (w 0x4240588170816b 0x17dc49940b181c2 0x25dc20441ef8c3e 0x22e20fac49b08fe) (w 0xcc419781531226 0x109413a88b8897b 0x43408780d50142 0x17e617f88b8821f)) (q (w 0x20cc1398275024e 0x43c05180a102d2 0x169c2ae40a39012 0x49c14882b50846) (w 0x9d445c82ff1352 0x53403b8075097a 0xc0c2fc46078e06 0x1d430383510bf3)))) (q (q (q (w 0x3dc01284bd0146 0x30c09c865f0056 0x1c0c35d86df0f76 0xe5c51b84728147) (w 0x3e4054812708de 0x197a239c809004a 0x57423984bd8bce 0x1dc037835102b2)) (q (w 0xa42239c0750bf2 0x126c2ae82b5018a 0x23ec00b8b530842 0x22e406a832f1352) (w 0x9c413a809d0ee6 0x1d403b85f908e6 0x9d44ad40178e06 0x57c198832f1172))) (q (q (w 0x5e3818017021e 0x1de0b08833024d 0x2f41578b0b0cbd 0xac40480ab00ee) (w 0x1640ae84bc80ef 0xcbc45c804500ee 0x1de2fc802b06a2 0x9d445c80d5141d)) (q (w 0x109203bc0770136 0x1dc03a83310706 0x1aec38180a3002e 0x6140c481810dbe) (w 0x16c43dd81790e4a 0x221c0fa8b3a802f 0x34c05583c706d2 0x5940af8429022e)))))) (q (q (q (q (q (w 0x9cc03a8331084a 0x219c4f440779012 0x11409280ab072e 0x35c06a88b904ea) (w 0x26e03b85f91012 0x47c0af804516ad 0x26e03b85f90136 0x564051cb511171)) (q (w 0x22e205ec5f901aa 0x47c022809d1442 0x1dc2fc809b017a 0x6240c086bb0e06) (w 0x16c43dd81790e4a 0x27408f4077802e 0x26e0a9814d06a2 0x11c45c832f032d))) (q (q (w 0x17e4404811f008a 0x53c06a80a2813b 0x26e2fc809b013a 0x2bd41b881c910c1) (w 0x1f742708451102a 0xbc01687730fda 0x83c32f80910542 0x46c05080ab00c2)) (q (w 0x208416a811701a6 0x48441980aa813b 0x1e3404e81690b76 0xcc421285a905ea) (w 0x26c0dc827300ea 0x60435d87031012 0x16c43dd81790312 0x5e3928077002e)))) (q (q (q (w 0x5c36f81850e49 0xb743c640178ff6 0x26e0058ae280ef 0x2760b081190155) (w 0x5c49f84470fd9 0x78440a40a381be 0xe43f680370a96 0x234405186df109e)) (q (w 0x194406f836b0bb6 0x12ac4b1895f0cb6 0x26941f2807d03e2 0x236435d87fb1476) (w 0x4a432f87250fba 0x244408381370746 0xd8422480171012 0x28e20c8b3b06ca))) (q (q (w 0x2f62d185a513c1 0x146c2d185a50abd 0xf94279410f837e 0x1b7c3fd88210d12) (w 0x1124404884f08ca 0x1e344b78a7a8233 0x176c321881511be 0x257c32d865106e2)) (q (w 0x26941f281f10956 0x1f741b483910736 0x5c4048ad50752 0x1c9405183a30892) (w 0x5d20aec7fb0fda 0x4643ee41618bb6 0x46618d8ad50752 0x20542d1850304ad))))) (q (q (q (q (w 0xf9442a89510a86 0x20842248ad50fba 0x213c1c886df05ce 0x1fec051880906d2) (w 0x1eec08c85a51042 0x65e00b815d0b4e 0x1aec16e83ef10a9 0x5a457e81990f1a)) (q (w 0x150c2af8981055a 0xf1423a85a3017a 0x4640cb835f0786 0x169c2d287bb1042) (w 0x28c22480170ff6 0x12aa05ecb3b02ba 0x187444d81198a4a 0x213c36f82e710ea))) (q (q (w 0xd120aec4491012 0x185411f83470436 0x8bc2eb85d30be6 0x65e12e808d02e6) (w 0x11943fd815d1041 0xcdc087415d9012 0x57428c850c821f 0x57656a87730426)) (q (w 0xf944a8833b1029 0x1fec41082e70fba 0x213c232839b0dbe 0x13da0fac80906d2) (w 0x168c2d2855f0376 0x212a107c51906be 0xd2c1018205023e 0x53c0a988b907a2)))) (q (q (q (w 0x138410783350296 0x14644ab84b703c2 0x1eec087815d03ea 0x10fc21e865f16be) (w 0x11f451a85130902 0x28c05e8b3b15aa 0x2b0c56a40a3802e 0x255c1b440a38146)) (q (w 0x202445e847d07f2 0x168c00e8348817b 0xe2428883b70c52 0x149c1ea852b0a52) (w 0x18fc205841d09ae 0x5c04680b50d0a 0x201c3e5875104ba 0x81c4d9822e82bb))) (q (q (w 0x5c27e881b0a1a 0x160a0fac5110746 0x8f40b98501062e 0x19ec2fb85db003a) (w 0x1f2c0fa85290d0a 0x761ea80170ea2 0x1eea0fac3e511a9 0x11dc1e6420f8b4e)) (q (w 0x8f645983d88437 0xf521a4c5a50f79 0x11040bb434b90d2 0x340048a5c8707) (w 0xc1c18088468013 0x4dc2ac847e8713 0xa763f1829c876f 0x7c21e1c26d1169)))))))) (q (q (q (q (q (q (q (w 0x60c3d843c79126 0x121c25443d1831a 0xb6e0c182da87ab 0x1eb2205c25d0b7d) (w 0x8343c044219432 0x5dc21983d8884b 0xac09044338c7a 0xe405580a9029a)) (q (w 0xd1c29184aa829b 0x211430a86510ada 0x265221ec5d50ba6 0x280c294443f95a6) (w 0x1184270447387ca 0x28fc129820100fa 0xfbc254446183aa 0x12f61f284aa88eb))) (q (q (w 0x18a2279c98b0f6d 0xa32227c44b089e 0x274a146c4030802 0x10d41ad83f513be) (w 0x160446886431386 0xfd61b884ab0ca2 0x5410e829f1205 0xd1c058810903e6)) (q (w 0x11fa0f9c1750216 0x1b214fc47d15a2 0x16a403642f785ee 0x7ce0f983428a03) (w 0x167c129808f04f1 0x156641e83428a47 0x160e3d382dd0f25 0x17ba11dc25d0475)))) (q (q (q (w 0xd122cfc22f0622 0x167c18783170a16 0x21c2cd450b811a 0x142e12e850a8b63) (w 0x167c0b9830f07bd 0xd2c29443df84ba 0x167e1df89d48697 0x20241b4892f15a9)) (q (w 0x179e4a284368b77 0x20522ddc5bb1675 0xdc403e85f9944e 0x2b3c51d860786d6) (w 0x20840ae84510ee6 0xf942d385a50f76 0xe8c1f980170fba 0x27c41ff865f15aa))) (q (q (w 0x576404849f0ff6 0x27c40ae83ad15a9 0x202459d87ed0b76 0x202424f847e82bb) (w 0x16ee3038772893f 0x57624f815d0e49 0x145c3bb80df1275 0x5c46181e30fda)) (q (w 0x145c078893a893f 0x142c3b946078fda 0xdf452387dd04a6 0x127c3c686070542) (w 0x169c28787bb096e 0x4a43d280170b4a 0xfcc51a865f0902 0x1e32316cad508fa))))) (q (q (q (q (w 0x28c316464f8c0e 0x193a316c49b0e4a 0x28c2d28017093e 0x292224fc1290936) (w 0x181c49d878d01be 0x12dc2d289ed0a2e 0x5c56a87ed093e 0x197c24081290e4a)) (q (w 0x126c23e83f3146a 0x9542318888893f 0x2bd412886df053a 0xbac1748a471042) (w 0x169c2d280570542 0x181e1bc88151012 0x181a327c0410245 0x255c05e85090a22))) (q (q (w 0x28d432f80a3096e 0x127c1fc810f0426 0x2b54316849b08fa 0x1f7426b85be817b) (w 0x1eec14e84e504aa 0x169c19d830b01f2 0x2f42d286331186 0x127c1fc810f0426)) (q (w 0x28d423e865f0c5a 0x126c051801715aa 0x28c23d8988817b 0x17e43b9430b8936) (w 0x1fec410850b12a2 0x169c2d287bb053a 0x24c436f84d70e4a 0x23fc1bc82a105d6)))) (q (q (q (w 0x5c404830b020e 0xea424d80a30f4a 0x28e56a80bd0fba 0x197c09b8403020d) (w 0x77c15840a38146 0x3c4285878d0ee6 0x190c40a84370e4a 0x12ac567865106e2)) (q (w 0x16943dd87fb0a2e 0xfcc3f687a50b4e 0xe8c00b84d7018e 0xd8420480bd0fba) (w 0x57608380a302ba 0x1d2c28585bb12bd 0x135c3dd87fb0a2e 0x1e9400b85a70b4a))) (q (q (w 0x1fb456a87dd0746 0x4a409b87250cbe 0x28e05e80a302ba 0x215205ec26f0141) (w 0x5764e08aaf05ce 0x10aa175c19703e1 0x284442b855b01b2 0x7c42d3826f0f26)) (q (w 0x204046889b1322 0xf94294834b0d06 0x126c48883a30f2e 0x146c28882550f3e) (w 0xe409040d995aa 0x264406f8b250332 0x1e4c0c587651276 0x11e42d285a70a2e)))))) (q (q (q (q (q (w 0xfcc20c83f9083e 0x4a43408afb01b2 0x1e206cc51104aa 0x107c0b38163013e) (w 0x2b5428d80d9020e 0xd94051857f0936 0xdac43e87a0813f 0x257c27284e703e2)) (q (w 0x62c4cf89a501b3 0xf944c48afb0a2e 0x24443cb86810746 0x1074211879308fe) (w 0x168c59885a70a86 0x1e7c24d809f0b4a 0x27e59180a30afe 0x6ec25b84f70675))) (q (q (w 0x16942af821312ae 0x168c34085130a1a 0xda428c892f0752 0xc2e3cf849b021e) (w 0x62c4cf819701b1 0xf944c48afb0a2e 0x1e5c09486810746 0x108c3c9847f1222)) (q (w 0x169c5918543083a 0x4f42d285a31662 0x1e743cf849b0b0a 0x26ac17540d98e66) (w 0x1ccc3ce85050f2e 0x12dc4f642eb8252 0x1de43bb81dd03c6 0x145c49d80df01e2)))) (q (q (q (w 0x11f41f983f908f2 0x4dc57d818b05d6 0x2b5409e81290d02 0x269420a433b9646) (w 0x1e40bc809915f6 0x145c0b381630f2e 0xfe420f83a30a0a 0x1e4c19d81070902)) (q (w 0x146c2d285a71646 0xc2c1b2809f01b2 0x15fc24d8ad50b0a 0xfc09040998146) (w 0x249449d89c101be 0x11e428b8b230316 0x27e1f9841907f2 0xec1f881151475))) (q (q (w 0x1e5c1b284b91322 0x262428b403b8316 0x24441d1803b0892 0x2bec04f8b230f3e) (w 0x1a040a7814b02a6 0x28a42c288970252 0x974295403b8b4a 0x92c34a81f111ea)) (q (w 0x1de4272820113ba 0x219443d84e10a0e 0xdac1b887a103b6 0x2c8c3cb83e5159e) (w 0x11e428b8735051e 0xfcc1fc83ff0746 0x2cc401d81070902 0x1e7c24d8ad50b4a))))) (q (q (q (q (w 0x28a42c28897066a 0xee051857f0132 0x81410180f9023d 0xb6c1be84e11382) (w 0x74c4ab8779096e 0x2bec14782130a62 0x53c0a585130a1a 0xea40948681026e)) (q (w 0xec1b48519125e 0xcd419b88971452 0x2b542c280990636 0x28c2bf879f0936) (w 0x84c23d850c8077 0x1de407f8531088e 0xba41bc89c105b6 0x4a41af879f15aa))) (q (q (w 0x264403e80bc8133 0x65c46c8a3b03e2 0x1e742c285a50a2e 0x27e591818b0e66) (w 0x1e5a05ec1211381 0x26428983a3013e 0x2bec021812906c2 0x4dc0a58153051e)) (q (w 0xd84087813d0d02 0xc6c24d8ad50076 0x28a42c28897066a 0x1de2021c0a30afe) (w 0xb6c05e409985b6 0x1de40ac8397142a 0x2104050815704a2 0x1d2c024826f00fa)))) (q (q (q (w 0x23641f281f11322 0x4f4591818b032e 0xd841af87330f3a 0x161444b831b0076) (w 0x1e5c1d181071452 0x15fc24d80430902 0x210404c40498146 0x1d2c0cc807d1382)) (q (w 0x23641f281f11322 0x161409e8b23032e 0x1240bc87330f3a 0x28a42c288970636) (w 0x10c24087970746 0x126051857f0936 0x2abc344889d10ad 0x102204ccb311382))) (q (q (w 0xd7c3cf873505d2 0x145c51d409f86c2 0x27c05684030ed2 0x2c8c1f2818b0132) (w 0x1e5409e80490b4a 0x225c18d803b0e66 0x1e5c1d181070b0a 0x15fc24d80430902)) (q (w 0x572021cafb0146 0x1e43cb819907ca 0x62c598816702c6 0x1b7442a404995f6) (w 0x27c4e08aaf05ce 0x2cc205ec1371662 0x37c4b140d982ba 0x664174811f0a2e))))))) (q (q (q (q (q (q (w 0x23644c8803d01b2 0x11f43cb83a307ca 0x1240948681017a 0xab41598afb0316) (w 0x2c8c2a187930abe 0x10c2d185a70b4a 0xd7c051857f0f3e 0x2b5401d8361021e)) (q (w 0x66403c403d8936 0x27c06083b702c6 0x10e1af849b020e 0xbac3cb825508e5) (w 0x4dc17485130a2e 0x1e4c0c580430d02 0x4f42d285a71646 0x43c1af879f0b0a))) (q (q (w 0x144424d803b06c2 0x28c2bf8ad5007a 0x1242021c03d0b3a 0x26b404c85450772) (w 0x15fc3ca879d155e 0xb9c1a18619108a 0x1264e081831662 0xcb430f8261068d)) (q (w 0x12ac27685470cb6 0x1e741f28a0501b2 0x270459882e70e66 0x1243cb857f155e) (w 0x169c59187930316 0x161409e80430b4a 0xf4288803b070a 0xee57d80a30afe)))) (q (q (q (w 0x97456380b50cb5 0x18fc00e403d811a 0x1f2c3a8808d016a 0x254200ec017100e) (w 0xe8c4f5404387ca 0x2a1456381730093 0x159431f865b0ba6 0x97404683e503de)) (q (w 0x95412e874080f3 0x3c422089f48133 0x1b5c1e8871a813f 0x90c3fa40a3831a) (w 0x3061f38af0817b 0x1ea438385690e51 0x43e563879681b3 0x4563d0857b1031))) (q (q (w 0x10e20a5c3e907ad 0x6aa0a9c45301ce 0x11bc32741578192 0x114442c415d85fa) (w 0x65e0f0876c82cf 0x209a0e9c451094d 0x159203cc07901be 0x9741f280790ba6)) (q (w 0x7be21e817080f3 0x1e4a121c4c710ed 0x29043cc428f869e 0xb6e2b1802108a2) (w 0x295420084db0969 0x1ccc3ca85ca85d7 0x144185c015027e 0x2c408581090622))))) (q (q (q (q (w 0x176c2e4834302ea 0x24ec21b864b0c3e 0x172a19ac0e50306 0x14400a813f0e66) (w 0x2c408581090622 0x176c2e4817102ea 0x20742b588a70d32 0xd5c29f85430a9e)) (q (w 0x2b54072833507e6 0x5658b8183103e 0x42402783110615 0x20fc0b881750216) (w 0x17240588b0501be 0x15ac45386990bb6 0x14fc2a1854f103a 0x8452a8401014e))) (q (q (w 0x2b541478183002a 0xb544e48b17103e 0xddc45e82448163 0x228c26184b5035e) (w 0x295420089f71606 0x792085c81f15aa 0x2c4224810b0b4a 0x207a058c81f05ee)) (q (w 0xb9c00a42f78b4a 0x20744e4874503ca 0x5617b806d051e 0x954306887503e1) (w 0x15ac34c861f068e 0x12d429f84490a86 0x5452a84010216 0x1b4147818305ce)))) (q (q (q (w 0x2c5c56a82f7103a 0x14fa00ac0b11392 0x8fa058c55507fa 0x234577418384ba) (w 0xc2e083822683cb 0x5dc0ba83f30252 0x17d432285c1086e 0xb6c0f281830be2)) (q (w 0x2bf40e380df0e8a 0x2c5c40f82cb059a 0x54036828f103a 0x12d458981f105ee) (w 0xaac0c58b5c8307 0x42c16d41e5851e 0x42e17b881d0892 0x11c055811d0741))) (q (q (w 0x22ec16988af09b2 0x10d411980df06d6 0x14cc3a285a3086e 0xda41d783f30802) (w 0x1a4424384b50986 0x21541ed88a70636 0x9543478643158a 0x15ac34c861f068e)) (q (w 0xbbc55981e50216 0x2c416a828f05f2 0x207c17b881d15aa 0x2c5c00a818305ea) (w 0x37c45d82168163 0xeac1e28171046a 0x14cc52189110252 0x2c41af851f0b46)))))) (q (q (q (q (q (w 0x187c2ed834704aa 0x229c24386990636 0x12d426186910ad6 0xbbc5598ac503ca) (w 0xb5417a828f05f2 0xbdc40e8ad50306 0x42c40f8b17002a 0x7c403c8aee8163)) (q (w 0xa3c56281e51176 0x2c5c17b881d05ea 0x1e625a8183002a 0x190c32884bd15dd) (w 0x79403c80df086e 0x42c58b82f5158a 0x14fc200874507e6 0x60c00a80b10a86))) (q (q (w 0x3c562407995aa 0xbdc00a8a951176 0xf6402484a68163 0x176c31d865102e6) (w 0x10d432586470c86 0x204c1b88ac505b6 0x1d142a083f3103a 0xbdc56a807914aa)) (q (w 0x2c40f88b17011a 0x42e4da83d88093 0x191c2ed863b02e6 0x159a08ec4350c96) (w 0x26920c1c68f137a 0x5cc09484810746 0x4741b581830ba6 0x2b1416d8599011a)))) (q (q (q (w 0x14f42a1881f103a 0x29543a2854107e6 0x2c5c17b8ad500f2 0x12602480b103e2) (w 0x2bba058caef01be 0xe4c1e340498092 0x176c0c1882706fe 0x3c21b864b0c86)) (q (w 0x20745778ac505b6 0x179a08ec0f70e8a 0x60e3a28ac505b6 0x2c5c058811d0091) (w 0x150c52a82f7002a 0x1e42a083f30a7a 0x1b40f2401595aa 0x5658b82f7002a))) (q (q (w 0x169c024c1e5162d 0x1604380406d903e 0xc0c1a840798dde 0x153c29d40b184ea) (w 0x2c60cf80b0823b 0xba20cfc007039d 0xd8410541cf86be 0x5360cc814c83cb)) (q (w 0x3a01ec18b0079 0xd8c0e7420b8ac6 0x57607b815c839f 0x2954223837d0969) (w 0x5c401080df0802 0x85e0368ad51306 0x1e2a119c46d1605 0x16a43df42358ede))))) (q (q (q (q (w 0x6c43ca835c8557 0xa541dc84170716 0x15b40d181ed061a 0xaf425384c10ad6) (w 0x1814328868f057e 0x60c21b864b0c86 0x60e10e8451085a 0xba640185810f39)) (q (w 0x187c1a18183068d 0x114416e84370c96 0x1f242c087948307 0xee420b898485eb) (w 0x15ac25384ab070e 0x190c422889b086a 0x114430a86190c3a 0xbe622b833485ef))) (q (q (w 0x1b41f981831589 0x545978b1701e2 0xb6a0c1cb61051e 0xa544814335885a) (w 0x2ec028801b0346 0x29ec21c821d03da 0x260c4fa82bf057a 0x176c3028643068e)) (q (w 0x15ac34c868f0c3e 0x14fc2a18335114e 0x1b456a82dd0306 0x2d8414782f505d2) (w 0x545978b1701e2 0x6c2d2881c8037 0x52406e401b903e 0x60e29781748177)))) (q (q (q (w 0x1c3a0d1ca6303e1 0x22740e941ed8cfe 0x150c200853e843b 0x1a3c174c56b052b) (w 0xcd656a801b0042 0x73426584b514a9 0x16d42f582bb0472 0x6c010852d0b6e)) (q (w 0xbac12841cd95aa 0x1f40e6825903e2 0x5cc06f80e901da 0xcd42e988a502e2) (w 0xd1c192832904aa 0x6c010806d0686 0x211417440e995aa 0x6c01080e90c32))) (q (q (w 0x229a074c79d15aa 0x840368321052a 0x1de2076cad50036 0x3a600a80ed01d2) (w 0x24441d580c3035d 0x12d41bb82691486 0x295458188a30886 0x231440f80a70802)) (q (w 0x29e56a801b0042 0x29a076c2550b2d 0x1cca074c0e90892 0x3a6074874d0b02) (w 0x73600a82dd165d 0x3a60e680e9162d 0x6ba11cc10700f1 0x85c24d8999048a))))))))) (q (q (q (q (q (q (q (q (w 0x207c5978b1700f2 0x6c0108a550802 0x1a642ed8ad5002a 0x14fc22485430ad6) (w 0x6c0108401014e 0x3a607481cd15aa 0x1a420a4c1490245 0x169c14741cd85c2)) (q (w 0x2072074c81f01d2 0x6c0108401112a 0x3a410bcad5103e 0x1ec409f834281d3) (w 0x187c2e48b610212 0x1a4434c86f90dae 0x41c10b806d0ad6 0x121c59380df0892))) (q (q (w 0x2314427881f08fe 0x29c0748129127a 0x84200853f0a86 0x2722036cad50036) (w 0x213c0368b2f05c2 0x10040538217127a 0x8446280e90252 0x5656a80150036)) (q (w 0x6e41a81a9099d 0x1e6a036c45312bd 0xb9c3d340a78452 0x7b439340e98d9a) (w 0x4fe2c187788213 0x1fe03f866b045d 0x1bd20f6c0f50739 0x226c23a421787ca)))) (q (q (q (w 0xd14374861d0b1a 0x252406d422984ce 0x36e3ec86d30fbe 0x1ea2021c2e10085) (w 0x8be47286ef0656 0x121212cc3710869 0x143a14ac48114da 0x23aa121c5090486)) (q (w 0x1c8215dc3d70b26 0x1e32174c78901e2 0x2842195c7790afe 0xcd60e181bd0382) (w 0x2b5424d8ac30075 0x39c55d403b9676 0xcde1b3879281cf 0x1e4219dc5a51675))) (q (q (w 0xd3e2ee834b943e 0x106a1aec57b0f7d 0x12921b3c1150352 0x100448f437987ca) (w 0x86e10d853a86ff 0xe1e06f81250111 0xe1c0aa81230111 0x14e421d80df059a)) (q (w 0x15ec12f408987e6 0x129c06081990dc6 0x840bc84a9126e 0x24dc0ca877a82ab) (w 0x2fc176438782a6 0xe1e1c38b55024e 0x54407b826316b1 0x1eb20a8c127024a))))) (q (q (q (q (w 0x24dc0ca845306f2 0xe1c1f1815116aa 0x1924044853f02aa 0x133c00d866d0ca2) (w 0x15c250821b095a 0xd841af84870b52 0x4541cf839b09ca 0x2ca4010881f0352)) (q (w 0x6e27885a50676 0x190c21c80e511c5 0x15ec3ce40578ca2 0x15bc00d4089901e) (w 0x12cc26781148037 0xd720a8c81f095a 0x29e5aa80a7032a 0x6a401084691145))) (q (q (w 0x207c19d836b109a 0x86e1d689d682ab 0x7c412984cd049d 0x1e5a131c07d03a2) (w 0xb0c2544387967e 0xf941eb88d10ca2 0xe4e4b487bf0717 0xe4c2bd838b0f25)) (q (w 0x163c294438b92d2 0x12b426a8753068a 0x23d441683a3079a 0x195430f88d1106a) (w 0xb0c563865b0ca2 0x121c3d4879307ca 0xae40b84393903e 0x1d4c094834711c6)))) (q (q (q (w 0x12b429984d5090a 0x20d441683a3079a 0x194430f85db11a2 0x1efc1618ac70cb6) (w 0x207c24383930af6 0x54c46089368573 0x2fc0d08b55014e 0x11dc0ce85411496)) (q (w 0x25ec1bd8021075a 0x45442682690966 0x16a44b4838b0572 0x207c243833b0aea) (w 0x5541b1836106be 0x2fe2d283870036 0x25a401083e501cd 0x2fc238846916aa))) (q (q (w 0xe1c00d8155090e 0x15c01040bf8b4a 0x11c4234837916aa 0x269c26a40578892) (w 0xe8c1e684ad0a6a 0x19444688835105a 0x1efc1f282c30952 0x121c19d83930af6)) (q (w 0x39e28085a5103e 0x27942a683ad1211 0x39c08a84b312f6 0x25a402b85750716) (w 0xd7c40f84870676 0x14041c3801b02aa 0x6e2d280bf0696 0x15e25288c10869)))))) (q (q (q (q (q (w 0x2bc2d6829b0b65 0x5c4043808b028e 0x22447180d9025e 0x15ec38387590f9e) (w 0x187c2ed85d10686 0x2b1c13282610cb6 0x1efc0c8822f113e 0x20443af87070b52)) (q (w 0xf9400d84870af6 0x2be2d2838712d2 0x166c257808b02e9 0x5ca05fc12d0256) (w 0x16cc05f85ff0b62 0x251a05fc2d70362 0x8412f8b250352 0x18340ce810310d6))) (q (q (w 0x64c05f834b04fe 0x99413081f10d62 0xf41a1822904aa 0x16a43c9822f068a) (w 0x196c30f85db11c6 0x22440f833b158e 0x1ccc1c3896907ca 0x2fe37787a90f2a)) (q (w 0x2fc06cc18111c5 0x2bc3cf875f0dde 0x6c2d2848712d2 0x226c56387e0815f) (w 0x64411783430c3a 0x1c1c24385a90f7e 0x2bc16a89690ebe 0x2d5205fc5a51022)))) (q (q (q (w 0x15ec05f40e7860a 0x2d540c288e2817f 0xb0c3df4103860a 0x40e4b48103028f) (w 0xd2c07082fd16a9 0x21c045859b095e 0x16cc47181730bfe 0xc7418f82650362)) (q (w 0x2241a183470622 0xb542bd87590f9e 0x196c2ed861f07ca 0x15ec08182ab158e) (w 0x2fc00d848712d2 0x8200dc5a5070e 0x2fe1b581a91146 0x16a430f89410f25))) (q (q (w 0x39c3c940e18cb6 0x24da073c18b030a 0x40e0108b2510ba 0xe1c3408b0f0305) (w 0x11a419d84011312 0x40c200891f01be 0x238c07384870676 0x1d7c24c8969015e)) (q (w 0x16945aa801b0f3e 0x2b42e585fe8207 0x37c1f280870116 0x247c4c483870e6a) (w 0xcec23484010436 0x1e54399881f090e 0x25a405788e301ce 0x1e7c3af8499027a))))) (q (q (q (q (w 0x7ca09ec5a50036 0x176c2e4893f00a2 0x97c49b865b0c3e 0x40c09e8021164a) (w 0x1e54399808916aa 0x25a447180e705aa 0x169405785a90f26 0x16d2081c01b090e)) (q (w 0xaf419382650172 0x187c3028343068e 0x43c32d85db02e2 0x14b409e802101e2) (w 0x1ea439980890676 0x25a447180e705aa 0x6c24385a90f26 0x2ce410c82fd0696))) (q (q (w 0x40c18085a5060e 0x37c1bf40b9815e 0x4f64fa81750042 0x4f42e98651021d) (w 0x40c17e834b0172 0x1e7c243833b0932 0x25a405788e301ce 0x43a05cc5a50036)) (q (w 0x39c05c86ef01c2 0x25a405782d511c6 0x169400d87a9090e 0x6f40e08b388037) (w 0xf941c340af8386 0x1dac24481468173 0x18840d3836709d2 0x15c4e983550c62)))) (q (q (q (w 0x16a41f2854b097a 0x191c321863b0ca2 0x14b408a81a904b2 0xcec1d88089165a) (w 0x207c1d4847d07e6 0x265202bc3870036 0x25a423880570ae6 0x112423680210676)) (q (w 0x15e40f80af08de 0x3862a589b704b1 0x190c070843f0229 0xe1c25e865111a2) (w 0x112440f801b0676 0x25a40538573085a 0x238a02bc0570b52 0xea423240e18d42))) (q (q (w 0xcec02b802113c6 0x15e057881f0036 0x292c06181af0a81 0x26241d6844308fe) (w 0x7c2073c9e30802 0x15c412982cb069e 0xf6c1e986390d26 0xe8c07380210742)) (q (w 0x15c05f8507095a 0xc401280330056 0xea41b483ad035e 0x45429f8551015e) (w 0xe1c00d833b0966 0x18f42a54025903e 0x13940a8866d12d2 0xe8c0738021004a))))))) (q (q (q (q (q (q (w 0x2fc08a801b070e 0x207c19d80570966 0x10405d8124804b 0x54c5aa864f0083) (w 0xd2c2a586390c8a 0x842b882cd12d2 0x11fc1c383a301ce 0x4541d681af0036)) (q (w 0x154c02b84b3017e 0xcec29f855106d2 0x94057881f0752 0x2d54053806c804b) (w 0x25a417e83e500db 0x842ba85a9111e 0xcec00d805701ce 0x29e40f83870746))) (q (q (w 0xe1c1d1882d12d1 0x544336863d0177 0x9429a80a709ca 0x15c19d84b3017e) (w 0xe8c0364025903e 0x102036c969070e 0x1060ae80f705fa 0x840d484f102a9)) (q (w 0x6c40f805701ce 0xf9403641038676 0x104081806d92d2 0xda42a981ad0a02) (w 0x27e429d8541149a 0x39c01080af004a 0xeb41d4833b00ae 0x6c23f881f070e)))) (q (q (q (w 0x2d543468968804b 0x238c09480e70042 0x9406584b3017e 0x15c40f801b08fe) (w 0xbf443540418676 0x10619d80250082 0x98c4b482270305 0x3c41c383a30b52)) (q (w 0x39c01088e30696 0xcec00d881f00ae 0x32c25985070082 0x11fc01280071332) (w 0x9640f833b0036 0x39c01085a900d9 0x40c1c3801b00ae 0xcec01283fd06d2))) (q (q (w 0x10640f80af0752 0x14dc26984e5014d 0xb441668115038e 0x3c41a582fd13ce) (w 0x1a4c21d80df11c6 0x2ec0ce86390c8a 0x6c02b80e70042 0x40c20383f3075a)) (q (w 0xcec01283fd06d2 0x10440f80af0752 0x10607888e2804b 0x1b6377857b0e0d) (w 0x844b480b901c1 0x6c40f805701ce 0x6aa053cb550676 0x243428e84e303c2))))) (q (q (q (q (w 0x2e62598a1d12f6 0x2ee2408a35017e 0x15c053836b004a 0x29e19d801b103e) (w 0x207c02b836b0175 0x2ee012833b0036 0x2ce42a982a70a79 0xb7c01480330246)) (q (w 0x24344f681ab0712 0x12cc5a68a1d0172 0x15c057881f0676 0x9451a8481014e) (w 0x3c41c140b98036 0x15d205fc8e303a2 0xcec59c84f50aa6 0x245c59940e180ae))) (q (q (w 0x492081c07d0102 0x40c1c180df0292 0x38401f88e30276 0xe241af83c9079e) (w 0x14244f6822b12aa 0x15c0738021015e 0x2ec053833b103e 0xfcc2408129146a)) (q (w 0xe1c00d802508fa 0x164c1eb403f8172 0x1dc41f2815100fa 0x84c2ba896909ca) (w 0x15c19d81b9060e 0x20b2070c0bb014e 0x112c31e876b06aa 0xd9c1c2866d052e)))) (q (q (q (w 0x139427a83e502a2 0x224596857512d2 0x207c02b80e70042 0x2e41c383f30176) (w 0x9423e8533095a 0x7c2081c33b0036 0xe241a5820d017e 0x14cc070810305fa)) (q (w 0x39c01080af007e 0x29c19d881f00ae 0xfcc24081290176 0xe1c00d802508fa) (w 0xed41aa876a807f 0x10421d40e187a6 0x15c07380210c92 0x11f41f980bb103e))) (q (q (w 0xd2c19d801b004a 0x26aa020c0a705fa 0x19b42ee81f10c16 0xbf459c834b0082) (w 0x39c01081030602 0x1204053881f00ae 0x2e408a8387146a 0xcec00d8025095a)) (q (w 0x14341f289788083 0xc1c2ba896909ca 0xcec25685330082 0x2ec0538057103e) (w 0xe1c00d802508fa 0xfc28780b9022a 0x28d44408025103e 0x143a01fc01b004a)))))) (q (q (q (q (q (w 0x29c40f83010206 0x6c240803f00ce 0x143c40f4041804a 0x6c240803f00ce) (w 0x182c126410f804a 0xd2c0f480bf03e2 0x34087810305fa 0x39c01080af0082)) (q (w 0x29c19d881f00ae 0x11f41f981290176 0x18403380050172 0x9400d8481007e) (w 0x8141658b448083 0x14cc29c857503fa 0x6ec06e850f060e 0x1456180670082))) (q (q (w 0x11f451a83fd007e 0x207c02b80e70902 0x29c012833b0036 0xbdc1a1401b8b4a) (w 0x29ec55a82e8804b 0x10d44c38437086a 0x12f44608258807f 0x15e10885228083)) (q (w 0x155c29d850308f9 0x117457f854080cf 0x19e28d84c700ce 0x29e56486671315) (w 0x11242288b030041 0x9ac1378a90815f 0x24401c89b08173 0x1edc50687bc8177)))) (q (q (q (w 0x1bd419087ac817f 0x43e2e084328207 0xb9c37685010de1 0x1c558413d85c2) (w 0x4f609e86c08293 0x226c23a8141012d 0x32a04bc3ef0b8a 0x198c57241418966)) (q (w 0xfec233844282a3 0x3d407c873882a7 0x194416284a882ab 0x2a020aeca8511a2) (w 0x228c3d7418184aa 0x18ec4a58a750892 0x26ea0d0c1730bae 0xb140d041ab8802))) (q (q (w 0x1eb43db871300fa 0x686016802f153a 0x113c1d3823d04b1 0x6c31241f38c6a) (w 0x29d431c864504b2 0x288c09981f307ba 0x1cdc3d587b30f26 0x5d421784a683e7)) (q (w 0x18fc46885db0ca2 0x11fc1d1848707b2 0x4a40f983f3090a 0x4c27c807d0342) (w 0x1eb43db87af0e26 0xbc54e81ab04da 0x5da0d0c7b1005a 0x191c2ed863b0216))))) (q (q (q (q (w 0x29d2085c4390c96 0x5de323863b058a 0x7ce3d687b10f5e 0x1ef40b386271315) (w 0x43c23786970cda 0xfcc23e83a30752 0x42c0b581f304b2 0x1edc3d787b50892)) (q (w 0x7ce13687ad0f62 0x43c2d186970bd9 0x265c0a783a300ce 0xfcc3bd847f08fa) (w 0x42c12c80f102d6 0x19e1a4817908a2 0x19c085ca7d0f7d 0x89c3d887b70f5e))) (q (q (w 0xb54090826d0f5a 0x1c4c0c381f3024a 0x2a740d580a302f2 0xac0168023005e) (w 0x1ebc0bb81a100fa 0x6ac3d687b10f6e 0x1f4016802f153a 0x8c24d810a8047)) (q (w 0x1ce2011c1a1044e 0x42a015c061026e 0xb6011802b020e 0x7241ed8181047d) (w 0x17dc31d81f114ea 0x192c323808f008e 0x27c21d81870146 0xbe02c807d01e2)))) (q (q (q (w 0xbc3bd801b001d 0x1c4c01187ad04da 0x27c43d884cb085a 0xfcc203873900ca) (w 0x8c3da802b005a 0x18ec1d98a748057 0x15a43a785d7074e 0x12c431a8227025e)) (q (w 0x4bc1c180eb01de 0x1bc438987370f56 0xfcc3d6826d0f26 0x1f40278065090a) (w 0xac265842d09f2 0x1ec402d815c805b 0x12143d684870746 0xb439c840708fe))) (q (q (w 0xb6015802300fa 0x121c3d881d30f79 0xe8c3288a350036 0x1e4c2b4874f0ba6) (w 0x1f43d6826d044e 0x1bc4265842d0e26 0xb409480610e72 0xd72015c0230056)) (q (w 0x1e4c4678a930a36 0x254154824703aa 0x101c33985411536 0x1edc259890f0e72) (w 0xae011842d0056 0x1ce40628141164d 0x1ed4259890f14aa 0xb601587af0046)))))))) (q (q (q (q (w 0x18439c80c3149d 0xac3d784010046 0x634348402d805a 0x1ef414e87b108c6) (w 0x1b3c29f801b0a86 0x1ce40aa8a4b014a 0x247423f8065090e 0x1ebc200802d164e)) (q (w 0x8e01187b50056 0xae28488730a1d 0xb65188ad306d1 0x25fa017c0071491) (w 0x704559404f85de 0x9744f74059837a 0x19e14386c880b7 0x1b204ac6430869))) (q (q (w 0x12f437a409f8b4a 0xcf404f85aa814b 0x93c28d81f68217 0xeb4031850d04a6) (w 0x18e08586fd00f2 0x18c087c21100f1 0x287400781e880c7 0x1e43818057075a)) (q (w 0x6ec0df810f0afe 0x1404f86ef00c6 0x29a02bc6f9067a 0x144425686ff06e2) (w 0x1bdc286850f143a 0x15fc3818637075a 0x27c38286ef00f2 0x15c0f8825d00c7)))) (q (q (q (w 0x23437240a78216 0x81c12e82270bde 0xcf402b81f1014e 0x240434384aa80af) (w 0x186c30e88f51136 0x246c205834709d6 0x16ac2c2822704ba 0xcf438286f30df6)) (q (w 0x29e37c809f0daa 0x1b92085c33d044d 0x3ec222836b0a4e 0x11242288aa90042) (w 0x62087c09f0e0a 0xb8c110832d061e 0x187c47a83471202 0x12f4276865b0caa))) (q (q (w 0x2144468810f00b6 0x82c265810b0aca 0xadc11785850df2 0x1c1437386fb014e) (w 0x97402b8005013e 0x641f286f88033 0x1e410880628033 0x15c00c86eb045e)) (q (w 0x1aac0c9807880af 0x1bac02b825504ce 0x169c03640198032 0x6637a80190de2) (w 0x14ec23f85990cad 0x15e0658407126a 0x63813e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,8412526041763293757582),(6,1026919682631073931),(7,1117019163707097185),(8,11806461178465904492561),(10,1917106),(11,16241279009),(12,10470121500),(13,249),(14,40213609309650095603301628976665321503),(16,1753174),(17,1094503914953367616),(18,11327987039584385352283029058679059580652848840736),(21,71032730740451889146880014),(22,8966176092744169758924),(23,1089971726882881671),(29,1982621),(30,2028481148540997140141485374849055),(31,12618608874393092939858),(32,31133418919791602369683488),(33,36573806509514314957979673),(36,15705047073),(39,55315034689386229911437448),(42,297137347494716231541116469282),(43,136355751149715),(44,15705350324),(45,31435650374691410231549984),(46,129207784300683),(49,1094498964735156252),(51,529884280459922632698105167897),(54,16912711708),(59,8929043853335708835897),(60,15704752156),(61,435806883542358030672054009992),(63,58033752215487703115096090),(65,114912522731674),(66,122406174417886809864421391),(68,2064485),(74,1860035030454779974),(75,1062181871929013492829858701326),(76,91268995096625),(77,96768768565387),(78,36558171682005433899783182154179158156),(79,16711385116),(81,12886147105),(82,12987210442765613924380),(87,1094448934606872665),(88,869298093518168209),(90,71946493676246668789299004826024402958),(91,465561775529117575319551556915063255744546),(92,810745251450986526),(93,435807790716356108556700885127),(94,15369502753),(95,111230326025539916791283760),(96,1179729),(101,133605830647955),(102,7084207325725359611937),(103,1139547059998621724),(108,138544974929949),(109,614087778328423547984385794080),(112,6774587281134563385326454354542662),(115,1094503916833013975),(116,1116976274834145337),(118,96218407903247),(129,864776895597092923),(131,139102315061402),(132,1116998272918429726),(138,16913317990),(140,12987597761680021061664),(142,1139547611231699154),(154,34457485285851971472023562),(158,702645112874147868),(159,1116998272918437945),(160,1094503917570711699),(163,1135012667535925281),(164,1094501167717859475),(165,1504245710948802574),(166,534852967607865303783185719431),(168,9150625516331090763942),(169,1094492921246458006),(170,7932964726946336424000),(171,806238351946498182),(176,1950076232918024206),(179,13872496542763082063959),(189,10551803339584254976022),(190,118761685704851),(191,1042418959786412277015595376678),(193,29319366044502370287796238),(195,12886081569),(201,1058442681200550027),(203,1040455772226838663),(206,1135036308512653446),(207,126458267099283),(209,52591852217946868818370582),(210,11289920813158069854226),(211,194621209395299),(212,138553900851271),(213,133605092352135),(214,98416089710726),(215,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,1040455773099180175),(229,13556752467),(230,299616551934913580619228512281),(231,118210990121095),(232,16911818767),(233,12987052816778924843040),(235,100616656593031),(242,126458670014677),(243,945838393240854617),(245,1040455771018895529),(246,64986551913254707258335368),(247,2454411749008239845541545320333334),(248,1425454),(250,3579064710502268796942),(252,101716571013289),(253,1360192643736616998),(261,1035928528602734689),(263,139104462192704),(266,128654404575370),(267,85768417189916),(269,1094503916496986251),(270,11843354684208932642848),(275,12886179873),(279,138548934615101),(280,810742502202245148),(281,1121529912307687559),(282,138554170064950),(284,1139539362679308316),(285,1360122824748253222),(289,1058470170803470504),(290,128657626120331),(299,1117019716349272262),(300,12618036865563303231567),(301,120960373588107),(308,73450766964290252902662348),(310,1035945574924869696),(315,942158),(320,1522279351851835410),(321,6442835983),(324,534854175943384603354314457224),(325,100067639189650),(326,968389930576674995),(327,15705047104),(328,133053122240658),(330,1089988771125084306),(335,120960373194898),(336,118761685377159),(338,1441187618913378336),(343,121508719665298),(344,1089987120582672534),(349,36573806432953122299363342),(354,105559626489920),(356,6789226075724599992455),(359,128655746220065),(364,123617129618052973334986786),(365,128657222738009),(373,8966171580345093513366),(374,534845109700731785034201186440),(376,1121521114201645228),(377,61056435924611024069853206),(378,1916995),(380,36573216146142265327476761),(381,133605092581515),(389,1139526167331815457),(401,1040428282691068039),(405,16241836086),(410,1982693),(411,16241918016),(416,12987485162342346924063),(421,16912924726),(422,71032767692543465094471831),(430,138551350526011),(438,3579060206902842753046),(439,307042076882487431396084695084),(441,1657381842779119633),(442,12027736550504451858438),(451,2064462),(460,136349643120727),(467,1486246156249423882),(480,133606300901530),(481,569517102686570394170880606222),(486,1135036313882042570),(490,1585388571379499040),(495,19647221496225198569111566),(496,100059920646177),(506,1271282688770091462077457424766480533688680471),(507,64986515114354248252702858),(528,1116998272918601785),(530,1058442131310518414),(531,1094493471136489619),(542,86744892106313027725754400),(544,1292580927314640918),(550,1917053),(554,968367938397724810),(557,123314123386405014953541657),(560,100953829121806994521063503),(593,9150625516330419536014),(599,14942159955973048975366),(600,15089733908562725388294),(602,15705358563),(603,16242229475),(605,10551893412126692392977),(606,1585320401054588960),(607,62476231120297846563851675032787419202),(619,133048558035023),(631,13282196222757367775272),(633,108207347222540873015803968),(635,136355079848104),(637,11806956639297712128032),(640,1581239),(645,2914878330060635635743),(650,36573843362462369485094944),(651,136355683942489),(656,138554371571884),(658,133048558166097),(664,968374537145409671),(676,129207381934285),(677,12322888965331752706122),(678,133605830877331),(684,19647258430245742634549270),(686,1135043461982863572),(687,1117027414004367540),(688,1135043461982617780),(690,124523823969265791388745760),(712,37783396393906147640672288),(714,1396207697397170198),(717,117570471175457090184601610),(719,7564079388915934544008),(720,58337054090517623562469515),(726,14351864145614343323654),(727,4464580488031405129753),(729,14315123789751604543522),(731,14499591230488700059682),(732,14647165183078376472610),(734,3449143),(735,3837283091039662768160),(737,3547451),(739,3350805),(742,188030850195478),(743,3416349),(745,3383583),(748,1116998272918749241),(749,3547423),(751,1783493629810917434),(752,1801508028320399418),(753,3187043),(754,3187015),(756,15237276345301798739990),(759,19647258394225192691040270),(761,3481903),(763,3547439),(766,8966176092743229816966),(767,29319845686869884500394006),(768,1089972277175771305),(769,2810167),(770,3547447),(772,3383611),(773,129206173704365),(774,1040432681274704047),(775,13872496542762679066649),(776,13873068562588792995896),(777,80273610948675),(783,3547457),(785,1117019716348993711),(788,15052993570294320398402),(789,3285347),(791,3187019),(793,1040450275608019079),(797,3481935),(798,3514703),(801,3383639),(802,3449175),(806,8412584596254762442891),(811,9298276039463033012434),(812,500916249595990120877827675837286534676546),(815,1089951383434608754),(816,702641815480746012),(823,1139544311555612853),(825,1099011915513651410),(828,1116972981198831736),(836,11806461196059701379097),(838,3579060201952221806617),(840,36574286124867380446691360),(841,3449191),(846,9335147005214604058805),(849,11806208973589243494429),(874,9150404801458388541468),(878,6510223418),(884,3984857043629607616544),(902,129208119345182),(918,116560246309013),(920,819735405792378934),(922,80273610948666),(924,864771402066083904),(925,9298276039463032750258),(927,80273610948686),(929,963869287847886934),(931,80273610948704),(933,24181431311140196295327758),(935,23879015370781403396653070),(937,3288653839),(939,36573806468974221797482528),(941,1135006073687965820),(943,125359158263965),(945,3579064710502537543712),(947,26296202859679909463449626),(949,55497419007051623021921723318199173186),(950,127008761258150),(955,1089971726278901906),(972,136353803870266),(1000,100059182391311),(1011,14315123807345938333762),(1012,1135024762164027481),(1016,1116978479696125980),(1019,1884256),(1024,1035926881885814886),(1033,15705358438),(1038,16644915320),(1039,2064618),(1043,10551893420373096783894),(1044,13429788191944845434924),(1045,4612122915974116999197),(1046,1504255607157899334),(1050,3383655),(1055,1022435325195247754),(1056,824254950418817166),(1058,3449209),(1059,1026919682631098536),(1060,207265190445136),(1062,1094503917638443206),(1063,1026940026482163865),(1064,3383599),(1070,1589788262728384526),(1071,1441253589946597408),(1074,9150625517433353994438),(1077,1094475876802961555),(1078,73450766883216111613165715),(1079,12987052816778052313120),(1080,2515288693821595256373964144181282),(1082,1441187618644942880),(1084,1040450275608043655),(1090,255044967790932805512935505942),(1091,118211527385238),(1093,138555109081147),(1096,2629947),(1101,3514721),(1103,29319845686888028321480733),(1104,1134987379708313724),(1105,133605160050886),(1107,36574286084320138514333728),(1108,19647258430258388293386262),(1110,26599578080260235488083990),(1112,2547999),(1115,15369650290),(1116,1089970077414260850),(1117,1040432131183337622),(1118,139103523545288),(1119,1117010367546597430),(1122,16309330098),(1127,1094504467595583658),(1128,3383631),(1132,2914918847612801204241),(1134,16913465464),(1136,1040432130981970062),(1137,2064414),(1140,1089956879381569597),(1142,1053938531213361290),(1143,7563885732483294199948),(1145,126454307012635),(1146,3481969),(1147,73450914551760238665187532),(1154,129758144053387),(1158,129207784136843),(1160,1139536064144818376),(1166,133605092835482),(1167,8412710711340798935190),(1169,1693488158186733624),(1171,1040449725516931207),(1173,123314123386407213708361757),(1174,133605160050838),(1178,133605831123098),(1180,118211594494102),(1181,26599578134303431016529942),(1182,14094540954),(1183,10551929440923711389721),(1185,3579082729849184927758),(1187,29319698144468883111936022),(1189,29319698112917294823981070),(1191,10551803340134145040406),(1195,139103993348301),(1196,37783396438947093528903760),(1199,29319698112943136233275424),(1201,29319698112917294823981078),(1202,1657384043480358991),(1203,26599578080272879938953242),(1204,2064480),(1209,55616491349509745386070151),(1210,127558852821127),(1213,9298253517067185127626),(1217,10551929453568162258970),(1220,118761685926023),(1221,1612355193965133894),(1225,1121523315976364201),(1226,8966176093294126874824),(1228,133605428011155),(1229,1121529911972389045),(1230,29319845722928921377816598),(1231,36574286156395326617550880),(1232,1508759207657734176),(1233,29319845686895725909377038),(1237,792729753094414482),(1238,4464548965583463874585),(1239,6936696433976766767243),(1240,53199119357155448965939336),(1244,1932165742687092768),(1245,118211594018951),(1247,827042477460455760500823244872),(1249,68623707732133345900019043124610875426),(1250,623996742166823858302160109778),(1251,1094504467595583690),(1253,16911917086),(1254,1139544311555596466),(1255,1504253408134668358),(1256,8296332496021207130562548075782162),(1257,100957481266335730660638790),(1262,113643491624268673533354039),(1265,133605428486346),(1267,1040432681274515591),(1270,1058470170803421322),(1271,3837359664879322398752),(1273,15089887047994768236578),(1275,1094493471136735379),(1278,138548935098401),(1279,103916064104594),(1280,15532703509396941709399),(1282,3984965147614729855008),(1283,12987052816778589241376),(1290,116009685147786),(1293,532377691032703401500782886926),(1294,1094503917571096746),(1298,8670992143371077992590),(1301,9298276039463033053394),(1303,1967611635298214628990811881299983),(1305,12654903332112488210463),(1309,3579064710502537232398),(1310,100062068351030),(1317,98416425255046),(1318,1094498968359321746),(1320,1035946125889290374),(1322,133605831139506),(1323,1094498968694866066),(1325,1040432681274695830),(1327,1040450824424702118),(1329,29319698108421941600968726),(1330,128107534688406),(1331,127008760782983),(1332,1040450275608436886),(1333,1040455769877831815),(1335,41210449345230768672792641907717226632),(1336,9335147001364501561498),(1337,129207784546474),(1338,12322888959833724805134),(1340,12885844032),(1341,12617969311018801094687),(1343,10469621787),(1345,134156727894231),(1346,1504255607157899278),(1347,105557411618831),(1348,1026919682966642856),(1350,10470252679),(1353,864790096045736000),(1354,824256600088977543),(1355,9298276039463032791218),(1356,1116998273120755879),(1357,1040455773099180166),(1358,1094503917571063974),(1360,1094503917638443174),(1361,788225053686874250),(1362,702614872076328991),(1364,9150287705671201398812),(1365,1914087023149891622),(1366,4464575989929402900497),(1367,1116976276981882938),(1372,127008962789590),(1374,1040455770549117063),(1375,788210208870621214),(1377,129207381500043),(1378,1917024),(1379,1585320401323024416),(1380,1657391190574424112),(1381,13577348633185682464815),(1382,65289410719586457463455889),(1383,26599578134329822517215302),(1386,1982698),(1387,702640713217220636),(1389,31133086873891927057096778),(1390,1135033558256771143),(1391,9150548929847785488473),(1392,4929100957977402469016370397888576),(1394,1117019716348870822),(1396,6510223390),(1397,1135043460975263849),(1398,1062978719843729580),(1399,1917006),(1402,1117025763930816617),(1403,1117021365884239977),(1404,1116991675178483832),(1405,1982494),(1407,124806650757288),(1408,1026919682631073959),(1409,133605160050823),(1411,139103052218396),(1412,101167351849095),(1414,15435980902),(1417,1040432681274720431),(1418,10335526995),(1419,1916958),(1420,3892699151),(1422,1135006073687965811),(1423,1917043),(1425,1982560),(1427,1094500068206264470),(1429,16643981427),(1431,15704965174),(1433,16912613392),(1434,10551974491763392094230),(1437,2064626),(1444,83569393803297),(1450,16912678936),(1455,1982657),(1456,1917121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2380494 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x842008a2b1311 0x2b2c414852a814f 0x134441a867b0af6 0x16e42f18675034e) (w 0x9742c082190b66 0x139c14281f10462 0x1bfc16681c703ba 0x3dc0eb82d10dde)) (q (w 0xb8c17286d513ce 0x1b9c37d82d5027a 0x1984296809f0e0a 0x15b2085c01900c6) (w 0x27c38284e7015e 0x89c1a18619108a 0x6403186610df2 0x82087c10b067a))) (q (q (w 0x11243f8845110f2 0x43c37f82170956 0x89c1a1861d1136 0x198404f87050df2) (w 0x42c19e801900c6 0x43e0188a6a8217 0x1aac09e8aad0d81 0x94c544826f03ae)) (q (w 0x27c38286fd04a2 0x99c2df412183ba 0xb543558ad702bb 0x89c0908b090122) (w 0x139c117866f0df2 0x27c38286230dfe 0x42c00c80630cc2 0x139c0ae410b867a)))) (q (q (q (w 0x24437f86ab15ae 0x89c04f870514ce 0x16fa048c33d0df2 0x1be411386d5042e) (w 0x27c38284e7067a 0x194c05780a48243 0x48404c81c702fe 0x89c376870509ce)) (q (w 0x42c36a80910df2 0x18c330833d013e 0x78425141218032 0x24409086ff02bb) (w 0x1b5400c80630cc2 0x572048c09f0216 0x2bc02d410b94ce 0x89c02dc6f507ca))) (q (q (w 0x27c38284e70df2 0x7c400c80630cc2 0xb42090c33d0122 0x2b920a8c1e302a2) (w 0x2a5a0aec4df0406 0x76c54c8309139a 0xacc29e415d82ba 0x1b0409180dd0e5a)) (q (w 0x18cc27286f70b5e 0x219412b84dd06c2 0x1bf40e38027006a 0x5440ae86ed0e0a) (w 0xcf409086ff021e 0x27c00c80630cc2 0x5e403d86aa81bb 0x187c47a887506e6))))) (q (q (q (q (w 0x1be203dc6990d2a 0x1bd437b807b13ba 0xdf427281b90402 0x138c26f8ae50052) (w 0x54437686d501ba 0x48437f8a67021e 0x27c382809103e2 0x1ee00c80630cc2)) (q (w 0x2b940dd828b0e75 0x1bc428085a7006a 0x64031866100f6 0x3c45314091813e) (w 0x1b0414486e502f2 0x1bdc2d786f508a2 0x138c1b08a65038e 0x1394048886504ae))) (q (q (w 0x1be408787050dfa 0x18c330810b0dd6 0x1404376809f0032 0x19844ba807b0de2) (w 0x59a048c01900c6 0x25642c4858d1092 0x1c1422886ff09ce 0x169c38380dd813e)) (q (w 0x24410b80a70df2 0x640318661013e 0x1ec37886f90b4e 0x138c06e80a68123) (w 0x2440148027042e 0x1bc42d387070df2 0x27c031866100f6 0x81427b40278032)))) (q (q (q (w 0x10c3604029873e 0x1bd40a480f5044e 0x1bb437f809f0e0a 0x18e04f8007001e) (w 0x27c16a82d10da9 0x2462c2806c80f7 0x1b544f3886b0cc1 0x27c38282d5027a)) (q (w 0xa8433040a78032 0x1124228802100c6 0x169c00c809f0e0a 0x89c05240638df2) (w 0x18c2b686971136 0x27c38284cb09ce 0x24438385a70df2 0x1e6259807880c7))) (q (q (w 0x18e01380630dfe 0x114455484270041 0x29604f87050892 0x16fc22280350131) (w 0x198410b822701f2 0x114455480a50042 0x6404f87050892 0x14aa00cc6f10df2)) (q (w 0x13440e382170132 0x1a3c34a883511ea 0x1c1427380190ada 0x1be401384ad013e) (w 0x24438385a70de2 0x1e4013401980c6 0x9c00c86fe804f 0x77402d86ea8033)))))) (q (q (q (q (q (w 0x1bfc113807b09ce 0x1b54053820b01ee 0x1be43788019027a 0x1c1404887070b4e) (w 0x21b42234019813e 0x15fc3774027880a 0x7200cc0190e06 0xf9401e8487091e)) (q (w 0x1fec40387cb0ea2 0x1dcc5af87bb04ba 0xec381401d8fba 0x66404e401d803a) (w 0xdc4228843880b7 0xe8c24389a280c7 0x11f203cc48508fe 0x174c1d1865107aa))) (q (q (w 0x1e409481730e96 0x1ee01d88e880f3 0x1eea00ec01d0e49 0x21c2048c5a700f6) (w 0x149444f409d8776 0x121c24d87fb0e06 0x27e3dd857b1046 0x171c0a280b301a1)) (q (w 0xdbc49584630446 0x173c44d886f097a 0xc6424586170c3a 0x23a444f83450dd2) (w 0x1594304803b0e06 0xa4c3dd88070f96 0x6c410857b09f2 0x2b543ee84d70ff6)))) (q (q (q (w 0x1c92052c2551172 0x14341d187dd11b2 0x9ac11686bb15aa 0x29600e80a5044a) (w 0x1f7412d845508c1 0x2bd428b81e70dbe 0x229c3078365083a 0x21142a1855f0b7e)) (q (w 0x186428885a305ba 0xd1437483390f1a 0x74048803b0c02 0x159446881b90376) (w 0x6c41087bb0ff6 0x7fc12a87fb07de 0x27c00e826f0d76 0x29412a857b1046))) (q (q (w 0x2462bd88230b4e 0x22ea028c0510269 0x314589409f8546 0x74105865f14b6) (w 0xb440ee820a814b 0x77c10540a78c1a 0x41d340b383ba 0x17943178375137e)) (q (w 0x123432c87e70ed6 0x12ac254886f08b2 0x187446888f51136 0x61f286150c36) (w 0x1b7c3c680fb014d 0x1a8c34482d505ba 0x1f72053c017003a 0x1c0c41080a70002))))) (q (q (q (q (w 0x1ec01d801b0af6 0x5c40387cb0f4a 0x2d7c3dd8ad509f2 0x10440a40a7885a) (w 0xb743c6860d0fba 0x7440387cb004a 0x77c03b4025802e 0x187c40a82510d46)) (q (w 0x250c32d837100fa 0xe8c1f284bd12be 0x11fc24287dd090e 0x292012c02507e6) (w 0x1b7c3c680b30592 0x74351868905ba 0x5c08c4077802e 0xc6410389aa814b))) (q (q (w 0x170c03b827b0192 0x26c052865b0c3e 0x1e9403d801d0252 0x6c410803b0e06) (w 0x7400b802480ef 0x1ec3d280770af6 0x6c410803b0e06 0x187444d80a4803b)) (q (w 0x7416a80258686 0x9200ec07b002e 0x208428b801d05c6 0x1eec00b807b0036) (w 0x7605387ed16be 0x2012c20f1675 0x187444d84ab08a2 0x13e400b88070f96)))) (q (q (q (w 0x1c0c3d2857b15aa 0xf9400d88210076 0xc3c1a2802480ef 0x1dc392812f0122) (w 0x1e9400e8255002e 0x1fec3ee803b0e06 0x14043058278802f 0x2c4c0fc81df0496)) (q (w 0x1ce44708065011e 0x9ac049401d8a02 0x14fc19b40258016 0x31c0128a93055a) (w 0x238412581f9003a 0x22ec589850103be 0x28c42e81d2803b 0x1ef424184870f62))) (q (q (w 0x2c4c54d82f10a0e 0xfdc3d7820d01be 0x3cc06180c703be 0x7410887130e72) (w 0x9603e85011176 0x211c1568673066d 0x31c012825103fe 0x7410682110e72)) (q (w 0x22ec28081df0f6a 0x2a7419b401d9626 0x140445d801d0066 0x140419b401d83be) (w 0x2af41018ae0804b 0x77c280860d0496 0x2a4c11688ce8067 0xa1401982011512))))))) (q (q (q (q (q (q (w 0x14043da8aa10966 0x1d84012801d03be 0x76280828f0a02 0x1b5a012ca9d002d) (w 0x295400b40339692 0x1b3c2d38b5480cb 0x150400b40338066 0x1ee0a4801680ef)) (q (w 0xa427b8203024d 0x2464c587a08053 0x5a049c8cf002d 0xa1400b409b8802) (w 0x29e29e8016814b 0x5a063c53f002d 0x14b42ae40d18966 0x3ce29c801681bb))) (q (q (w 0x5a087c3fb002d 0x101c00b411987fa 0x48e29682908243 0x12da09ac91d002d) (w 0x24d400b413d8a5a 0x52632b8016828b 0x5a0a8c99b002d 0x213400b415d938a)) (q (w 0x5de4e3801682d7 0x5a0bfc8a3002d 0x266400b418193ee 0x68652b8016831b) (w 0x5a0ddc52d0eed 0x29c400b41bf92f6 0x75647b80168393 0x5a0f0c995002d)))) (q (q (q (w 0x2a0c00b41e99606 0x7de4e6801683e7 0x5a0fcca4d002d 0x24b400b41fd85f6) (w 0x80e1e080168403 0x5a102cb27002d 0x287400b420d8d3a 0x84e3398016841f)) (q (w 0x2c8a10bc52d1675 0x153400b42198a5a 0x89629682b08447 0x145a114c52d15f5) (w 0x32c00b422b8a5a 0x8b64f180168197 0x5a117c269002d 0x2a8400b411d823a))) (q (q (w 0x8f617580168463 0x5a119c233002d 0x14b414a423f918a 0x39e0738016848f) (w 0xea125c52d0655 0x2bc00b403b8a5a 0x86e10d8016815f 0x5a126c52d0669)) (q (w 0x9c00b41418282 0xb60168016804f 0xba011c023002d 0x54c00b402f8a5a) (w 0x15e02b801682a7 0x5a0d5c1ab002d 0x12f43bf40178bfa 0x13ac1b7424f8892))))) (q (q (q (q (w 0xd1429585290652 0xf842d3877a84af 0x6443cd425f8696 0x9a63c982638dde) (w 0x9ae17f83030019 0x962137c39114bd 0x190c1f289c30822 0x32c062820484f3)) (q (w 0x1e0a062c1a100ca 0x312065c77f0ec6 0xdac06541a18f0e 0xe8c04d825f088e) (w 0x32e0f48449045a 0x19443c1824f03d1 0x97c38781710ba6 0x11fc09480cb01be))) (q (q (w 0x23b43ae40cb8136 0x8f43a7807d0fa2 0x108c1b483a90efe 0x804063836b0722) (w 0x30c064870f088e 0x4a403480cb0e62 0x97c116847f0746 0xd2a065c09b0f0e)) (q (w 0x8f63c380cb117a 0x126c376817b0e1d 0x12f432d85db0696 0x97c224877f0f06) (w 0x247c06f846b0d96 0x26c065823d06be 0x1e0a0bdc7790f0e 0x253c2e98651158e)))) (q (q (q (w 0x86c3bc870f0dda 0x121c12f80c30e62 0x80406f81e90196 0x116a11ec17b0efe) (w 0xf7404580870962 0x19441e983d9094e 0x93e2eb85d30c76 0x253c376849b0695)) (q (w 0x1cbc3c2824f0ef2 0x32c243825f0efa 0x5fc3bf80df06d6 0x3d436580ad0746) (w 0xeb40d081af0e1e 0x7a4100823d026a 0x8d2056c78302f6 0x68425a8377117a))) (q (q (w 0x32c3c3817b02fe 0x6c45f40ad815a 0x1df439783f50197 0x1de4056802104be) (w 0x22fc04a417b87ca 0xa0456385a50ca2 0xec41ad83b5037e 0x14c31a8641074e)) (q (w 0x20b41eb89d10746 0x8412f877d0e5e 0x14e1f284f9015a 0x234432880cb0979) (w 0x97c0bd878900a6 0x103c12c4053815a 0x840758052812b 0x168a029c783015a)))))) (q (q (q (q (q (w 0x29c23b812113fe 0x14442a181770426 0x1e0c1f28a05133e 0x97c1a585a50f1e) (w 0x5ac27280d10862 0x2b401083710f12 0x2ae2029c05306d6 0x217c52d40cb8986)) (q (w 0x5ae16e83428243 0x2f40204177843a 0xfcc3eb81e11002 0x7cc45b874315be) (w 0xd8c261801b049a 0x70c0de84c50992 0x70c02c87f50382 0x200205ec5a700b3))) (q (q (w 0x32c1d183e515b6 0x14243a18adf0fae 0x22dc40283f3051a 0x16a458e8579047e) (w 0x16428084c70986 0x7040de80bd0eb6 0x1d1a02cc7f50386 0x1fa441240bd819a)) (q (w 0x5ee51984368197 0x68638881850d99 0x3542b082ed018d 0x5940af8429021a) (w 0x1cc0cd88ee818f 0x4e402c884f00e7 0x1408081050222 0x1d7c12d410d8a02)))) (q (q (q (w 0x1cc025836907f2 0x14040028101020a 0x164326404b80b2 0x126c06e82b480e7) (w 0x16a4280817f0246 0x58c0268361072a 0x1c4006806f0336 0x44c025807302be)) (q (w 0x14080819b020a 0x3602c810d0a02 0x3409385a104d5 0x140400281010336) (w 0x31a006c059021a 0x4d4083805f0b52 0xec0cd85010136 0x14080810d020a))) (q (q (w 0x2b0c00a404b8a02 0x12c0ad850113fe 0xda2006c139001a 0x164427404b80b2) (w 0x17e02c88bc809b 0x1d7a037c05902b9 0x1640e4407180b2 0x31e02c891080e7)) (q (w 0x81206ec05903a9 0x164117410180b2 0x2602c8008820b 0x2c02086c0591511) (w 0x164016411180b2 0x16602c80c4805b 0x3163e180f10b99 0x44e038813702c5))))) (q (q (q (q (w 0x248a091c01b0f99 0x20b43e0412789ca 0x56e3e2835506a6 0x1f120aec5a50f9d) (w 0x1c520b1c63d105a 0x58c33640c5818a 0xd4c00d87cd1316 0x1f043e3835906aa)) (q (w 0xf940c889a082c7 0x126c3e286f3105a 0x6461aa8353090e 0x56a0cdc57f0f29) (w 0x16406286470c76 0x66c17a82b701a2 0x34402c40c582c6 0x58e1d489ec82b7))) (q (q (w 0xf9456784510245 0x1f041ab835506a6 0x90a091c7c30f8a 0x88c4c98613075a) (w 0x26c0a8892701a2 0x1bca0a8c0c50efa 0x86c38a8795166a 0x1f14528861301be)) (q (w 0x3143be819f0136 0x1b440ca8762837b 0xd4c0f482330892 0x1df428087ab06aa) (w 0x65609187c5018a 0x12d42bc811d0f9d 0x48c04d81bd0f92 0x1f14416863f0bb6)))) (q (q (q (w 0x4760ca835306aa 0x5443e4857902b9 0x60208ec123023a 0x91430987150682) (w 0x1f242bc87cf0322 0x19441f285010f56 0x262c3e3892711a2 0x18e4349811d0f9a)) (q (w 0xd4c1aa87c5105a 0x26c062877d06b2 0xeb410741518246 0x344111861303fa) (w 0x262c3e3892702a2 0x18e4349811d0f9a 0xd641aa8353105a 0x26c3e280c50efa))) (q (q (w 0x5d2062c7c10246 0x187c2ed834701da 0x3160cd80c481db 0x91c13483a30ec5) (w 0x8ac10c857f0076 0x140401083710036 0x13dc0f0411d800e 0x168a091c5210372)) (q (w 0x4720a8c423093a 0x3c01780ff151a 0x9dc00d803b0432 0x264090402f961a) (w 0x196c03e80df0c3e 0x7425e894b12c6 0x2661f281df046e 0x2abc0be80fb0375)))))))) (q (q (q (q (q (q (q (w 0x86404c84490456 0xbc0ef801b04ee 0x122c12b40fb8afe 0x1bbc01e83e504ba) (w 0x15f42bb803b0432 0x1e74399801b1656 0x23d430a80c50afe 0x2c640b985d70ba6)) (q (w 0x14042bf8a7904ee 0x1ffa07dc0fb03e2 0x79423f411d830a 0x474394412187f2) (w 0x8c409380a6823b 0x9ec0e3801501a2 0x16f442282bd057e 0x1a4063881e814f))) (q (q (w 0x111c064837d035a 0x5404d81011272 0x12c0168a6880d3 0xdf404d84468193) (w 0x3240878442824f 0x55c03240c9805a 0x32453981fd0202 0x5c2064c0d1024e)) (q (w 0x92087c2bd1162 0xc6093803106fa 0xa061c0c300f5 0x3142574003818a) (w 0x55e0628658824f 0x16b20aec0c50c51 0x3143b5417d818a 0x64606284be8303)))) (q (q (q (w 0x21205bc0c5016d 0x3142cd4085818a 0x66e062836e832b 0x2d20ddc0c51255) (w 0x31401e40b5818a 0x6f606283f4807b 0x9e2000c0c50001 0x2c00640c5818a)) (q (w 0x9e07e8026801b 0x260a04bc18f012d 0x25a207ec0f10882 0x63e59988e30312) (w 0x27f20e0c09b08fd 0x1844dd88a1026e 0x167a030c09b0202 0x8b445081c38072))) (q (q (w 0x62403881370d7e 0x24e402687ff13fa 0x26c03081010402 0x474371872902f2) (w 0x2c542534061842e 0x1874321889b086e 0x5f42d9411d8c2a 0x75606881f88393)) (q (w 0x7863c9818b0e21 0x24120f2c3e500f1 0xe3402a41f98422 0xd141a384bd0532) (w 0x296a02ac6150ca2 0x734366409f813e 0x25920e6c7a7155e 0x99413084ef0336))))) (q (q (q (q (w 0x35e06b804a8337 0x238a102caa50e21 0xcc0c2820f8b4e 0x6ca019c5a712d2) (w 0x20a0c2c0f9001a 0x16c235804d077e 0x53c09282af02b2 0xc0c0f68185023e)) (q (w 0xcc13a80b1008a 0xcc43ad404582f2 0x46c150405b865e 0x20e03a81b502d2) (w 0x2bfc058c03b00b1 0x15dc02c411b8a02 0xcbc198805b15fe 0x16e02285010666))) (q (q (w 0xd4417f80450235 0x47e019817900b6 0x73c4d880710105 0x2aa041c1b50072) (w 0x57c0388117110e 0x20c006813902ca 0xd44019811f00ea 0x2b3203ac17900b6)) (q (w 0x3d4069811308d6 0x5e4019805b00ea 0x1d607c897280b7 0x3540f680470225) (w 0x20c4d781b68107 0x46c17f80d500ea 0x9cc02281790066 0xcbc08d403380b6)))) (q (q (q (w 0x11402d82730066 0x3d402f829e8067 0x26c0bf820106ee 0x1b406c8968808b) (w 0x1ca2019c0330b4e 0x16e3ff86bf0312 0x1d60198585031d 0xcc03a85a700b5)) (q (w 0x2a41e580a08067 0x1a6064806880b7 0x28c0c381c30099 0x7a40198179045a) (w 0x11ac05140758356 0x89c0f4807500e2 0xcc113803b0066 0x20e0f0879a80eb))) (q (q (w 0x94412981ff0219 0x4dc18580608143 0x28c00580f50806 0x1ffa005c033044e) (w 0x24e40254061828e 0x34e12481f08157 0x29e203dc0f500f5 0x35601d857f04c6)) (q (w 0x2c167821b0179 0x89c041857b0b02 0x2e03a803301aa 0x2b1a019c1af0161) (w 0xc7c1a2407582ae 0x2f60de89468163 0x5d4188814300a1 0x1a6420785db127e)))))) (q (q (q (q (q (w 0x150c2b580670d22 0xb9c17c83f30426 0x29c329405181ca 0x18142f482bc80cf) (w 0x5f206cc65b0ca2 0x28452d40e581de 0x3c4029877e81df 0x2b1c0e987de81eb)) (q (w 0x77c04f80ee821b 0x3be22c815c813f 0x37c07880c90041 0x27c1a688e08227) (w 0x20fc1128a1a822f 0x188c08b807d011e 0xfbc2b2408f83be 0x154295411784ce))) (q (q (w 0x344311405587ca 0x1864188816a8237 0x47e21e80a702e2 0x8c43b680d70051) (w 0x24a014c02d01a2 0x8ec08882070a36 0x24e10681c703b2 0x7c19483250391)) (q (w 0x12ec0a584fb0022 0x25c2e988d10c3a 0x4b40408267022e 0x7e452540118256) (w 0x144452d8b1313ce 0xd1c29482d501d2 0x16cc07280ec803f 0x8400f8265067e)))) (q (q (q (w 0x187c47a81df011e 0xf432d865503e2 0xca41928143158e 0x1ac4095812d07ca) (w 0x3ec01d86ef0022 0x463ce87330f4e 0x1874000889b140d 0x1bbc00884fb0003)) (q (w 0x1e9c3ce84f90076 0x16143cb879b07ca 0x61f280008023 0x5f432d808b02c1) (w 0x4b40958ac7032a 0x117c0dd401f8286 0x3ba01ec5ff12c6 0x1d2c4a583a508be))) (q (q (w 0x7c01e8195010e 0xc9413289f30b66 0x7e0b583470652 0x4fc01d86ef0002) (w 0x13e42c280110ef2 0xf943d387330f3a 0x4610b87970f36 0x4201ec67b00a9)) (q (w 0x18fc54240118afe 0x97401580b50746 0x1ccc3ce8b190057 0x19c503405587ca) (w 0x4fc010811300cf 0x7c408d815b0ef2 0x1e9c3cd83e500aa 0x260a040c01101a2))))) (q (q (q (q (w 0x18642ea816b0622 0xaa04bc0a7011f 0x234405875507ca 0x46c28581f08057) (w 0x396040801101af 0x65c24d818d0cf1 0x4a409780730e0a 0x1854058803c81d3)) (q (w 0x9f416b88a8807b 0x99433885b7063a 0x23d401e819b04c2 0x17fc2eb85d30896) (w 0x174074898312c6 0x16144ab802b03e2 0x1d543c7888b07ca 0x34427c84cb1016))) (q (q (w 0x5ac376402b86da 0x4bc188861f020e 0x258c32d83f30252 0x11441f284bd02f6) (w 0x34402c80210056 0xb7406c84bc807b 0xac228803d0696 0x39402c802101ea)) (q (w 0xae040801101a2 0x44c053808f0041 0x35c3c185d900b2 0x344040802b0ffa) (w 0x2434101402b8022 0x1941638a4b0462 0xc606880c90062 0x2b0c01481e30e7d)))) (q (q (q (w 0x40c03f849b0332 0x7c41118311061e 0xf606889570236 0x1cc0f5814d0275) (w 0x2b941ed80c1000a 0x24c50380170eda 0x185430e88511136 0x88c3ef803d09f6)) (q (w 0x255c016811b03e2 0x1f4c0188021070e 0x4401580d10f2e 0x5c02886d2802f) (w 0x1f7c018802108a2 0x5e008802b0fa6 0x44c0108451023d 0x5c3bf842100b2))) (q (q (w 0xac3cb87df0fa6 0x29e4008c01101a2 0x940e381fa802f 0x196c1b583170bee) (w 0x114450381f51296 0x740188a870042 0x1ec416287bd0f26 0x7600b80110f5a)) (q (w 0xc5430285950049 0x251c4b1865b06d6 0x44c0108451140e 0x34400e877b00b2) (w 0x1ef43c982c5002e 0x2bb2008c0110f62 0x1db457281230372 0x27b40ce83a903c6))))))) (q (q (q (q (q (q (w 0x46c06882230062 0x4640a081d4802f 0x186200ec0d1028a 0x25a012c16b014e) (w 0x15ec030402b85ba 0x42018c2270936 0x255c014403d81aa 0x5e068801703c6)) (q (w 0x28540ed81f714dd 0x255c016802905da 0x5e00b81d501a2 0x6343a380390b56) (w 0x28c0bc80311586 0x62c0c382270106 0x6fa014c03d0022 0x126c24c806f08ee))) (q (q (w 0x5c1ae402d892a 0x2b0c0c680cd0072 0x89c3c98179005a 0x443d881870146) (w 0x23b2008c03d0052 0x2c7a00bc8e100d6 0x4440e40298022 0x23840fe88ec805b)) (q (w 0x1f458c81f103be 0xc63cb809b00f2 0xfcc0ef80170909 0x5ec0f8807d0252) (w 0xf94531817512c6 0x7140798078802f 0xf60ef809f00fa 0x7c4046825d0169)))) (q (q (q (w 0x176c00b80df007a 0x1e6450380150cb6 0x1e6c1f280310042 0x443ce87330f2e) (w 0x41200bc02d0052 0x125c02f849304de 0x9c49381af048a 0x4bc11c40278136)) (q (w 0x5407980990252 0x9c010845115de 0x192013c1df0c46 0x63412281ad035e) (w 0x2bba018c09b0936 0x4401381f10a16 0x5c01680290b56 0x2b1200bc011158a))) (q (q (w 0x5e00880170316 0x82013c0f10055 0xc4022402b8202 0xc622480af155e) (w 0x1a432980df014d 0x4fc3bc8031097a 0x8407880668063 0x1de409f83e50062)) (q (w 0xb401480110f2e 0xc440124031802e 0x1a413d80df021e 0x9605682dd002a) (w 0x940108027165d 0x5c01680290062 0x2b14008881f0022 0xa3c00880490022))))) (q (q (q (q (w 0x33c24040178022 0x7c2012c129025e 0x1e5c09e802f00aa 0x1de409f801e804f) (w 0xec3778001004e 0x13e42c2879707ca 0x5c399879d1656 0x85c58f82190afe)) (q (w 0x14ac110809c8003 0xb8c172833f1592 0x453c401f89ce 0x9e05982d08003) (w 0x60a014c0ff0415 0x177c3cb80030116 0xa402c84b509f2 0x1e6c377812d0256))) (q (q (w 0x4d408380df0746 0x1ccc094809b0202 0x28bc0fa402d8f52 0x1e6c017c45107ca) (w 0x843d0879706e2 0x5c00087a7005a 0xc60148100805b 0xd142f7816f0239)) (q (w 0xb541a1403d8252 0x18fc07b861f05a2 0x1ff4020854b0732 0x7c4010867903ba) (w 0x142c0e0818d07e6 0xe8c1d6849b020e 0x207401287050fbe 0xc440978129102e)))) (q (q (q (w 0x29fc1b8802e804b 0x5bc0bd404191e6 0x1b4a022ca3b07ca 0xb54173802701ee) (w 0x7c4130803c8093 0xb8c17280490362 0x1cf427381270a2a 0xe8c02287d90faa)) (q (w 0x126c083848107e6 0x2bc00980210082 0x4cc094820b0062 0xc4401287f70262) (w 0x400b85ab062e 0x3c40154013805a 0x1bb4012c8a901be 0xb74012402b8daa))) (q (q (w 0x152a012c8250696 0x10ec32387fd0c76 0x1e3c07887df06e2 0x281a01ec3a3102e) (w 0x187c328816b147a 0x114401f864b0c86 0xfcc010803d0fee 0x126c08384810382)) (q (w 0xc44009802b004a 0x4a4016812f062a 0x1d2009c001002e 0x116422f88f51136) (w 0x5ac28a861b0c3a 0x282012c3e509ce 0x77429882d1014a 0xb60f8802b81fe)))))) (q (q (q (q (q (w 0x75c55180a515f1 0xf600281dd152a 0x9e01380b30141 0x2cc01380a505a5) (w 0x1564186810e804f 0x140c0a880aa807f 0x31c18d829f0752 0x30c0b584b500be)) (q (w 0x16408082011272 0x1e6a020c09b015a 0x1d8c3cd40458052 0x1124063836b0746) (w 0x1141008939088e 0x1163cb87a70136 0x13fc0d3862b0bc1 0x1d3c2ea86930122))) (q (q (w 0x3ac456405182e6 0x13e42ef80030f32 0x1d8a001c0210e66 0x82c0578a0509fa) (w 0x22c00187a30f36 0xdc42738051010e 0x1e843cb80450042 0x6ac01540038f4e)) (q (w 0x31a015c7f7001e 0x73c05580458752 0x36c007802902a6 0x142c1ef82830fbe) (w 0x14604d802b03e2 0x205c53a83e50fed 0x1560b985d70c76 0x1fdc00780af0979)))) (q (q (q (w 0x15402fc5d30ca2 0x1560b980510042 0x3c05780490879 0x1f7c1ef81f10fee) (w 0x1b8202ac17300aa 0x205c01e83710d1a 0x9c06f8170807b 0x1fdc007803d00be)) (q (w 0xf603e808d03e2 0x2bc06f804903dd 0x1f7c3fb8027001e 0x185400f83448093) (w 0x7e2eb85d311ea 0x82415288910631 0x17ec0d881a5063e 0x7c0b880eb010a))) (q (q (w 0x2bc3ab82e305ca 0x7c412e8283001e 0x1f643ea873d0092 0x15403e803d0fbe) (w 0x160415b80510042 0xf944cf401f8006 0x150c562800f015e 0x2bbc40e84b503e6)) (q (w 0x2b141f281bc807b 0x8416d8371115a 0x2bbc57b874d007a 0x160400f881d1026) (w 0x400980170006 0x8b41d1874e8007 0x24e4223807106d6 0x82c0188029151a))))) (q (q (q (q (w 0x72c12c401f8136 0xf610580af03a6 0x1ff2001c0030b55 0x7943cd404983ca) (w 0xb7402080df007e 0x5cc2e986150092 0x39a024c0ad0136 0x12f45638449090e)) (q (w 0x116022804c80a3 0x38c10089390dc2 0x196c2ed817101be 0x15604d87fd00a2) (w 0x37c01f80510f35 0xb7430a86510082 0xd45124041815a 0x24e42238a51018e))) (q (q (w 0x1042e9817101be 0x1f404681f100aa 0x26c05680590092 0xdb41f280e0806b) (w 0x259c20687fd021a 0x205c3c7837101fa 0x18ec00180171016 0x5c42e986510bae)) (q (w 0x114425e40418026 0x1e0c2ec803e8093 0x194402080490f36 0x8407a81710ba6) (w 0xc0098017006a 0x1b4a01ac4f90002 0x38c1008939008a 0xb743cb803f01be)))) (q (q (q (w 0xfa020c09b015a 0x1dfc3cb842101ea 0x1f7c02080210002 0x40018013006a) (w 0xb743b38020806b 0x54597805904f6 0x1a8a00ac4b5103a 0x129c036865b0c3e)) (q (w 0xea411684870932 0x804224804d0ffe 0x3c407180210dc6 0x1e4416e803f01be) (w 0x5401a87a9104a 0x400b80130006 0xe0458c802c8007 0x1f404d8939088e))) (q (q (w 0x3fc1d687348027 0x560808135033e 0x19441ec83a30079 0x175c2e986450c76) (w 0xbc4b4402d8baa 0x840d487970f4e 0x16142268129002a 0xa4009801e802b)) (q (w 0x1e5c2c289690f4e 0x5c0008003002a 0x7e01681728027 0x1f40e8802703e1) (w 0x1e6445680df003e 0x1e5c3d087a712d2 0x5400980210352 0x40018585002e))))))))) (q (q (q (q (q (q (w 0xca009c0030af6 0x26b200ac0f900f6 0x545aa81cd0b16 0x1e9c2c2879b0942) (w 0xeb409084870ef2 0x4d40e0893d096a 0x5c04d80590202 0x4a400980010006)) (q (w 0x1a442c58176803f 0x1e9c3cd87990b22 0xc00f80278042 0x7e009813f0ef2) (w 0x17542c588450c21 0x4fc00181710ab2 0x7e00b8013003e 0x20ac11684990ddd))) (q (q (w 0x1124026879b0752 0x37c07182010d9a 0x5c02c84b5003e 0x4fc3bc80030002) (w 0x1de409f80270026 0xc2bd80130006 0x84136802e8007 0x10c5aa40138f5a)) (q (w 0x86c083877b02aa 0x4c04d80310202 0x1e4c094812f0de2 0x13ca009c7ad0f6e) (w 0x16422384ad06d6 0x7c40b8802b01be 0x194454385db106a 0x26c02881e50cb6)))) (q (q (q (w 0x5c3d680010026 0x258a00fc0030f7a 0x82013c451037a 0xb140098027003e) (w 0x1e4c39b80010f5a 0x1ec400b87b70f7a 0x6001828f0006 0x5c000818b0fed)) (q (w 0x19f40628a008007 0x2aaa009c4510cf6 0x18c1e186470ea6 0x9b43d684510f6e) (w 0xdc0e382ba803f 0xe3c00f80df02da 0x954054805b07e2 0xb142738013017e))) (q (q (w 0x63456187390072 0x15ec01180610936 0x1eb413680d5051e 0x89c3c9873702f2) (w 0x61c05180170f6e 0x8400187bd0f62 0x22000c0010016 0x1202001c4251082)) (q (w 0x26c0f24009879a 0x7e00d8000802f 0x82011c5a7042d 0x8c06f80f100d2) (w 0x42c02b819c8053 0x207c068802d80ba 0xc4c160402f8b4e 0x140b140318482))))) (q (q (q (q (w 0x71c3b68a9b0096 0x34400e80590062 0xc60f8850116c2 0x5c01086dd140d) (w 0x194401887a70f36 0x175c2e985bd0be6 0x7c4413808d0baa 0x5e0148023005e)) (q (w 0x16a400b85a7070d 0xa6280824b002f 0xa43bf8053165d 0x68a019c501002e) (w 0x1e0c45f8033005e 0x5c01480ad0efe 0x81200bc5a90a02 0x5c2bf879b0076))) (q (q (w 0x1dc50a81248053 0xb0415f827b05aa 0x12c3b68047038e 0x3441d683a901ba) (w 0x17dc3028030805f 0x5241f98a7b0c96 0x97c07881d10196 0x5c00580210a02)) (q (w 0x15ec00d81f10052 0x2d84068801d0b4e 0xb2018c5010052 0x169c5b080d10b52) (w 0x29ea016c0290062 0x241f9802f0c06 0x169c06880f100de 0x27b423d81d48013)))) (q (q (q (w 0x1e64004890d0282 0x840bc801d0036 0x1ac4280825f0016 0x5c3cd81a10312) (w 0xb40148b6101a2 0x64c02b87348013 0x9c41918b6101a2 0x62435880090b52)) (q (w 0xa400b802d0f36 0x10c00a8b548013 0x1f84006811511ba 0x140408085a70032) (w 0x1f82006c01b0012 0xbcc1d18add0ec6 0x169c010801b0196 0x8407881290012))) (q (q (w 0x15ec2bf8129001a 0x243fb400d825e 0x342d3834a802b 0x19b2006c501002a) (w 0x13426785491372 0x111c0f38b5506d6 0x26c06f80e30402 0xe1a00ac01b11ba)) (q (w 0x5c42e9865100a2 0x12b408a8aeb002a 0x2428080590b4e 0x104c0c040178036) (w 0xdc41b684bd139e 0x202c3ef810d07ca 0x8427c8009102e 0x103c27381908033)))))) (q (q (q (q (q (w 0x24ec1f583ed0fb2 0x1144503804903a6 0x24010801b0032 0x174c422863b0ca2) (w 0x3c44c185d50bae 0x243fb80170042 0x1dfc51e8026802f 0x1e0c056878f0042)) (q (w 0x3400b87890e5e 0x14042bf801b0af6 0x2372006cb610012 0x18d200bc01b0b4e) (w 0x87c4e9856d05b2 0x26741de863b0d1e 0x259432386430a56 0xe1c21c801307ca))) (q (q (w 0x22408a84510352 0x5c2d3875915d6 0x2c01080f109f2 0x2400d850104be) (w 0x15ec00bc0090fee 0x360068b610afe 0x169c02c84ad0029 0x1de407880210046)) (q (w 0x1e84273879b0a02 0x3400d87a70012 0x13443a9852a802b 0x12b40f2883511ea) (w 0x16404d86510caa 0x1e5c3cd850100a2 0x1e9c00487a109ce 0x221200cc00d0036)))) (q (q (q (w 0x8c00c80210f32 0x1e6c3cb86dd002a 0x3400d80090f42 0x161c00b401596c2) (w 0x23d4347896502ce 0x1e5c03186470c86 0x1e9c00487a109ce 0x2c01080f10036)) (q (w 0x81401d85010ef2 0x2d84006879b002a 0xdc405e4009841e 0x5655f81f0801b) (w 0x7c200bc0bb03e1 0x2cc0f840198172 0x8e01581f0803b 0x82001c00303e1))) (q (q (w 0x25405b400b8016 0x226c25e84a50016 0x1a3c34b88d10c86 0x2c1a013c4e70ada) (w 0x1c6401280e70642 0x9c22484510016 0x13e4114871715d2 0x1c6c38e87090e22)) (q (w 0x42438987210e4e 0x161415b80090002 0x96004800111c6 0x9e004801f0e21) (w 0x8a2012c01b0049 0x1c3400480250022 0x6c01280090022 0x240008b168023))))) (q (q (q (q (w 0x4440f85a50022 0x2400082288023 0x3401040258b4a 0x3c3908023015e) (w 0x1c5c38d870d07ca 0x1c9c38787110e12 0x9400880090002 0x7c387400d8b4a)) (q (w 0x16aa010c0110012 0x36004800d0036 0x1c4a011c57f004d 0x27ba012c009003e) (w 0x1c9c00784e7015e 0x9e390871707ca 0x97401385a51395 0x7c388871b0e1a))) (q (q (w 0x340118021004a 0x2400f400d8012 0x34a006c00d162e 0x7400b8003042a) (w 0x1c00280150032 0x97c07b8039009e 0x4a001c1790022 0xc12e852b01aa)) (q (w 0x89c0c38ae9001e 0x97c005871b0146 0x1c4c384800d0022 0x1c9c39084e70e2e) (w 0x1c32001c0090002 0x2c5c006800901aa 0x6c00180090002 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h56 h59 h61 h79 h93 h95 h97 h103 h109 h112 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2380494 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1009 82),(R u109 Z2102 109),Z3577⟩,⟨Z309,Z1259,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3830⟩,⟨(R Z559 u79 79),Z1436,(R u61 Z2720 61),Z3956⟩,⟨Z781,(R (R Z1795 u97 97) u103 103),(R u63 (R u61 Z3139 61) 63),Z4039⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),(R u98 Z2154 98),Z3620⟩,⟨Z400,(R u18 Z1306 18),(R Z2381 u112 112),Z3870⟩,⟨Z613,Z1503,(R Z2805 u120 120),(R Z3975 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),Z1850,Z3222,(R Z4059 u93 93)⟩⟩,⟨⟨Z176,(R (R Z1155 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3706⟩,⟨(R u65 Z441 65),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3918⟩,⟨Z680,(R (R Z1628 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z3995⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3337,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),(R u56 Z1197 56),Z2241,Z3771⟩,⟨Z513,Z1404,(R (R Z2645 u119 119) u123 123),Z3938⟩,⟨Z719,(R u98 Z1736 98),Z3017,Z4019⟩,⟨Z962,Z2016,Z3491,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,(R Z2114 u97 97),Z3589⟩,⟨Z317,Z1277,Z2341,Z3848⟩,⟨Z588,Z1442,(R (R Z2747 u119 119) u125 125),(R Z3961 u79 79)⟩,⟨Z786,(R u34 Z1802 34),(R u61 Z3183 61),Z4044⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1108 82),(R u98 Z2161 98),Z3641⟩,⟨Z404,(R u82 Z1323 82),(R (R Z2459 u47 47) u64 64),Z3895⟩,⟨Z618,Z1514,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z1886 109),(R u128 (R u127 Z3297 127) 128),(R Z4064 u93 93)⟩⟩,⟨⟨Z186,(R Z1176 u95 95),Z2223,Z3722⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),(R u98 (R u82 Z2587 82) 98),Z3922⟩,⟨Z698,(R u128 Z1645 128),Z2977,Z4004⟩,⟨Z935,(R u98 Z1943 98),Z3439,Z4093⟩⟩,⟨⟨(R u65 Z238 65),Z1210,Z2257,Z3787⟩,⟨Z524,Z1415,(R u56 Z2653 56),Z3942⟩,⟨Z723,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3093 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨Z967,(R u56 Z2021 56),Z3498,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4152,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1065,(R u34 Z2125 34),Z3602⟩,⟨Z332,(R Z1287 u93 93),(R Z2354 u45 45),Z3860⟩,⟨Z595,(R u61 Z1457 61),Z2753,(R (R Z3965 u79 79) u93 93)⟩,⟨Z793,(R u98 Z1827 98),(R u61 Z3187 61),Z4049⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1120 82),Z2179,Z3665⟩,⟨(R u1 Z411 1),(R u82 Z1332 82),Z2513,(R Z3902 u93 93)⟩,⟨Z630,Z1540,(R u61 Z2919 61),Z3984⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3319,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1180 u95 95) u119 119),Z2229,Z3758⟩,⟨(R Z483 u2 2),(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3926⟩,⟨Z704,(R Z1653 u95 95),Z2994,Z4011⟩,⟨Z948,Z1955,Z3458,(R Z4103 u103 103)⟩⟩,⟨⟨Z281,Z1216,Z2269,Z3794⟩,⟨Z531,Z1424,Z2681,Z3946⟩,⟨(R (R Z747 u31 31) u47 47),Z1763,(R u128 Z3110 128),Z4029⟩,⟨(R u18 Z981 18),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3539,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4157,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R u98 Z2145 98),Z3616⟩,⟨Z381,(R u18 Z1299 18),(R u109 Z2364 109),Z3864⟩,⟨Z606,(R Z1468 u31 31),Z2787,(R Z3970 u79 79)⟩,⟨Z814,(R u98 Z1837 98),(R u128 Z3215 128),(R Z4054 u93 93)⟩⟩,⟨⟨Z172,Z1135,(R (R Z2195 u47 47) u59 59),Z3683⟩,⟨(R u1 Z423 1),Z1349,(R Z2539 u97 97),Z3911⟩,⟨(R u109 Z653 109),(R Z1547 u93 93),Z2958,Z3988⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3327,Z4074⟩⟩,⟨⟨(R u65 Z221 65),Z1187,Z2235,Z3763⟩,⟨Z504,Z1398,Z2624,Z3932⟩,⟨Z714,(R u34 (R u1 Z1669 1) 34),Z3001,Z4015⟩,⟨Z952,(R (R Z1984 u47 47) u55 55),Z3465,(R Z4108 u103 103)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1234 u120 120),(R u109 Z2311 109),Z3823⟩,⟨Z547,Z1428,Z2700,(R Z3952 u112 112)⟩,⟨Z777,Z1781,(R u63 (R u61 Z3126 61) 63),(R Z4034 u93 93)⟩,⟨(R u82 Z998 82),(R u109 Z2091 109),Z3559,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4143,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),(R u109 Z2103 109),Z3578⟩,⟨Z310,Z1260,(R (R u109 Z2327 109) u125 125),Z3831⟩,⟨(R Z560 u79 79),Z1437,Z2732,Z3958⟩,⟨Z783,(R (R Z1798 u97 97) u103 103),(R u61 (R Z3149 u45 45) 61),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1095 18),(R u98 Z2157 98),Z3632⟩,⟨Z401,(R u82 Z1316 82),Z2453,Z3872⟩,⟨Z615,Z1504,(R u56 Z2878 56),(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R Z3228 u125 125),(R Z4060 u93 93)⟩⟩,⟨⟨Z177,Z1156,(R (R Z2219 u111 111) u123 123),Z3716⟩,⟨(R u65 Z443 65),Z1369,(R u98 (R u82 Z2577 82) 98),(R Z3919 u79 79)⟩,⟨Z681,(R (R Z1629 u31 31) u64 64),Z2965,Z3996⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3339,Z4081⟩⟩,⟨⟨(R u65 Z232 65),Z1199,Z2242,Z3773⟩,⟨Z518,Z1407,(R (R Z2646 u119 119) u123 123),Z3939⟩,⟨Z720,(R u98 Z1737 98),Z3071,Z4020⟩,⟨Z963,(R u56 Z2017 56),Z3493,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4149,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,Z2117,Z3593⟩,⟨Z318,(R Z1282 u93 93),Z2342,Z3849⟩,⟨Z590,Z1446,(R (R Z2748 u119 119) u125 125),(R Z3962 u79 79)⟩,⟨Z787,(R u34 Z1811 34),(R u61 Z3184 61),Z4045⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1109 82),Z2166,Z3642⟩,⟨Z405,(R u82 Z1328 82),(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z619,Z1516,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1887 109),(R u128 (R (R Z3316 u112 112) u120 120) 128),Z4065⟩⟩,⟨⟨Z187,(R (R Z1177 u95 95) u119 119),Z2224,Z3724⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),Z2594,Z3923⟩,⟨Z700,(R u128 Z1647 128),Z2978,Z4006⟩,⟨Z938,(R u98 Z1944 98),Z3445,Z4097⟩⟩,⟨⟨(R u65 Z239 65),Z1211,Z2258,Z3789⟩,⟨Z525,Z1418,(R u56 Z2664 56),Z3943⟩,⟨Z725,Z1746,(R (R Z3094 u59 59) u64 64),Z4026⟩,⟨Z970,(R u56 Z2025 56),Z3500,Z4119⟩⟩⟩,⟨⟨⟨⟨Z88,Z4153,Z88,Z88⟩,(R Z1070 u93 93),(R u34 Z2128 34),Z3613⟩,⟨(R (R Z348 u79 79) u103 103),Z1288,(R u109 Z2361 109),Z3861⟩,⟨Z599,(R u61 Z1465 61),(R u56 Z2767 56),(R Z3966 u79 79)⟩,⟨Z795,(R u98 Z1828 98),Z3194,(R Z4050 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1121 82),Z2185,Z3668⟩,⟨(R u1 Z414 1),(R u82 Z1334 82),Z2525,Z3903⟩,⟨Z632,Z1542,Z2946,(R Z3985 u93 93)⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),Z3321,Z4071⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),Z2230,Z3760⟩,⟨Z486,(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),(R Z3928 u103 103)⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),Z2995,Z4012⟩,⟨Z949,(R (R Z1979 u47 47) u55 55),Z3460,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z282,Z1222,(R Z2270 u112 112),Z3800⟩,⟨Z541,Z1425,Z2682,Z3947⟩,⟨(R (R Z748 u31 31) u47 47),Z1768,(R u128 Z3114 128),Z4031⟩,⟨(R u18 Z982 18),Z2064,Z3540,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),(R u98 Z2148 98),Z3617⟩,⟨Z382,(R u18 Z1302 18),(R u109 Z2365 109),Z3866⟩,⟨Z607,Z1500,Z2788,(R (R Z3972 u79 79) u112 112)⟩,⟨Z815,(R u98 Z1839 98),(R u128 Z3217 128),(R (R Z4056 u93 93) u112 112)⟩⟩,⟨⟨Z173,(R (R Z1151 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3684⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨(R (R Z665 u79 79) u93 93),(R Z1551 u93 93),(R (R Z2959 u123 123) u125 125),Z3991⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3328,Z4076⟩⟩,⟨⟨(R u65 Z225 65),(R u56 Z1189 56),Z2236,Z3764⟩,⟨(R Z509 u66 66),Z1400,Z2636,Z3934⟩,⟨Z716,(R u34 Z1723 34),Z3010,Z4016⟩,⟨Z953,Z2011,Z3467,(R Z4109 u103 103)⟩⟩,⟨⟨(R Z298 u66 66),Z1235,(R u109 Z2320 109),Z3826⟩,⟨Z548,Z1429,(R u61 Z2705 61),Z3953⟩,⟨Z778,Z1782,(R u63 (R u61 Z3128 61) 63),Z4035⟩,⟨(R u82 Z999 82),Z2093,Z3560,(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4144,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z2106,Z3579⟩,⟨Z314,Z1265,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3832⟩,⟨(R Z564 u79 79),Z1439,Z2736,Z3959⟩,⟨Z784,Z1799,Z3177,Z4042⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1103 82),(R u98 Z2158 98),Z3635⟩,⟨Z402,(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨Z616,Z1512,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1856,(R u128 (R u127 Z3291 127) 128),(R Z4062 u93 93)⟩⟩,⟨⟨Z184,Z1161,(R (R Z2221 u111 111) u123 123),Z3719⟩,⟨(R u65 Z446 65),Z1370,(R u98 (R u82 Z2583 82) 98),Z3920⟩,⟨Z692,(R (R Z1630 u31 31) u64 64),Z2968,(R Z3999 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),Z3397,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R u56 Z1200 56),Z2252,Z3774⟩,⟨Z519,Z1412,Z2647,(R Z3940 u79 79)⟩,⟨Z721,(R u98 Z1739 98),Z3091,(R Z4022 u103 103)⟩,⟨Z964,(R u56 Z2019 56),Z3495,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R u34 Z2119 34),Z3594⟩,⟨Z320,Z1285,Z2344,Z3854⟩,⟨Z593,(R u61 Z1454 61),(R (R Z2750 u119 119) u125 125),(R Z3963 u79 79)⟩,⟨Z790,(R u34 Z1813 34),(R u61 Z3185 61),Z4047⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1115 82),Z2170,Z3651⟩,⟨Z406,(R u82 Z1329 82),Z2488,(R Z3897 u79 79)⟩,⟨Z620,Z1525,Z2912,Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1898 109),Z3317,(R Z4067 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1178 u119 119),Z2226,Z3745⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),Z2604,(R Z3924 u93 93)⟩,⟨Z702,(R u128 Z1650 128),Z2990,Z4007⟩,⟨Z940,(R u98 Z1948 98),Z3449,Z4099⟩⟩,⟨⟨Z244,Z1213,Z2259,Z3791⟩,⟨Z529,Z1421,(R u56 Z2665 56),Z3944⟩,⟨Z729,Z1751,(R (R Z3096 u59 59) u64 64),Z4027⟩,⟨(R u18 Z971 18),(R u56 Z2028 56),Z3506,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4155,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1074 u93 93),(R u34 Z2131 34),Z3614⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1293 18),(R u109 Z2362 109),Z3862⟩,⟨Z604,(R u61 Z1466 61),(R u56 Z2768 56),(R Z3967 u79 79)⟩,⟨Z796,(R u98 Z1829 98),Z3197,(R Z4051 u93 93)⟩⟩,⟨⟨(R u65 Z130 65),Z1126,(R (R Z2191 u47 47) u59 59),Z3670⟩,⟨(R u1 Z417 1),Z1337,(R Z2537 u97 97),(R Z3906 u103 103)⟩,⟨(R Z643 u45 45),Z1545,Z2947,(R Z3986 u93 93)⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),Z3324,Z4072⟩⟩,⟨⟨(R u1 Z211 1),Z1182,Z2231,Z3761⟩,⟨Z497,Z1394,(R (R Z2620 u55 55) u59 59),Z3929⟩,⟨Z710,(R u34 (R u1 Z1666 1) 34),Z2997,Z4013⟩,⟨Z950,(R (R Z1982 u47 47) u55 55),Z3463,(R Z4106 u103 103)⟩⟩,⟨⟨Z287,Z1225,(R Z2275 u112 112),Z3813⟩,⟨Z542,Z1426,(R Z2696 u120 120),(R Z3949 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),Z1770,(R Z3121 u123 123),Z4032⟩,⟨(R u18 Z985 18),Z2068,Z3542,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R u98 Z2151 98),Z3618⟩,⟨Z391,(R u18 Z1303 18),Z2374,Z3868⟩,⟨Z610,Z1501,Z2789,(R Z3973 u79 79)⟩,⟨Z817,(R u98 Z1840 98),(R u128 Z3218 128),(R Z4057 u93 93)⟩⟩,⟨⟨Z174,(R (R Z1153 u31 31) u55 55),Z2198,Z3686⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨Z671,Z1606,(R (R Z2960 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z3333,Z4077⟩⟩,⟨⟨(R u65 Z226 65),(R u56 Z1191 56),Z2239,Z3765⟩,⟨(R Z510 u66 66),Z1401,(R (R Z2641 u119 119) u123 123),Z3935⟩,⟨Z717,(R u34 (R Z1729 u2 2) 34),Z3012,Z4017⟩,⟨Z960,Z2013,Z3488,(R Z4111 u103 103)⟩⟩,⟨⟨Z300,Z1236,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3828⟩,⟨Z554,Z1430,(R u61 Z2708 61),Z3954⟩,⟨Z779,Z1792,(R u63 (R u61 Z3135 61) 63),Z4036⟩,⟨(R u82 Z1000 82),(R u109 Z2096 109),Z3572,(R Z4139 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u109 Z2109 109),Z3582⟩,⟨Z315,Z1271,Z2329,Z3847⟩,⟨Z565,Z1440,Z2745,Z3960⟩,⟨Z785,(R u34 Z1800 34),(R u61 Z3182 61),Z4043⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1107 82),(R u98 Z2160 98),Z3639⟩,⟨Z403,(R u82 Z1322 82),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z617,Z1513,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3979 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1877 u45 45),(R u128 (R u127 Z3294 127) 128),(R Z4063 u93 93)⟩⟩,⟨⟨Z185,Z1167,(R (R Z2222 u111 111) u123 123),Z3721⟩,⟨(R u65 Z447 65),Z1381,(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨Z694,(R (R Z1631 u31 31) u64 64),Z2969,(R Z4000 u112 112)⟩,⟨Z917,(R u98 Z1942 98),Z3420,Z4091⟩⟩,⟨⟨(R u65 Z237 65),(R u56 Z1202 56),Z2253,Z3784⟩,⟨Z522,Z1413,(R u56 Z2652 56),Z3941⟩,⟨Z722,(R u98 Z1740 98),(R (R Z3092 u59 59) u64 64),Z4023⟩,⟨Z966,Z2020,Z3496,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1059,(R u34 Z2122 34),Z3596⟩,⟨Z329,(R Z1286 u93 93),Z2345,Z3858⟩,⟨Z594,(R u61 Z1456 61),(R (R Z2752 u119 119) u125 125),(R Z3964 u79 79)⟩,⟨Z792,(R u98 Z1826 98),(R u61 Z3186 61),Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1119 82),Z2174,Z3661⟩,⟨(R u1 Z408 1),(R u82 Z1331 82),Z2511,Z3900⟩,⟨Z621,Z1538,(R u61 Z2917 61),Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1901 u97 97) u103 103),Z3318,Z4068⟩⟩,⟨⟨Z194,(R (R Z1179 u95 95) u119 119),Z2228,Z3756⟩,⟨Z455,(R Z1391 u123 123),(R (R Z2615 u55 55) u59 59),Z3925⟩,⟨Z703,(R u128 Z1651 128),Z2992,Z4008⟩,⟨Z941,(R u98 Z1950 98),Z3452,Z4101⟩⟩,⟨⟨Z275,Z1214,Z2265,Z3792⟩,⟨Z530,Z1423,Z2671,(R Z3945 u93 93)⟩,⟨Z735,Z1752,(R u128 Z3108 128),Z4028⟩,⟨(R u18 Z972 18),(R u56 Z2031 56),Z3536,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1075 u93 93),(R u34 Z2134 34),Z3615⟩,⟨Z377,(R u18 Z1297 18),(R u109 Z2363 109),Z3863⟩,⟨Z605,(R u61 Z1467 61),Z2778,(R (R Z3969 u79 79) u103 103)⟩,⟨Z797,(R u98 Z1836 98),(R u128 Z3214 128),(R (R Z4053 u93 93) u103 103)⟩⟩,⟨⟨Z139,Z1129,(R (R Z2193 u47 47) u59 59),Z3680⟩,⟨(R u1 Z421 1),Z1341,(R Z2538 u97 97),(R Z3909 u112 112)⟩,⟨(R u109 Z651 109),Z1546,Z2948,Z3987⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z3325,Z4073⟩⟩,⟨⟨(R u1 Z213 1),(R u56 Z1186 56),Z2233,Z3762⟩,⟨Z498,Z1395,Z2623,(R Z3931 u112 112)⟩,⟨Z711,(R u34 (R u1 Z1668 1) 34),Z2998,Z4014⟩,⟨Z951,(R (R Z1983 u47 47) u55 55),Z3464,(R Z4107 u103 103)⟩⟩,⟨⟨Z288,(R Z1231 u120 120),(R u109 Z2307 109),Z3817⟩,⟨Z546,Z1427,(R Z2699 u120 120),Z3950⟩,⟨(R (R Z750 u31 31) u47 47),Z1780,(R u63 (R u61 Z3125 61) 63),Z4033⟩,⟨(R u82 Z997 82),(R Z2089 u45 45),Z3543,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u98 Z2152 98),Z3619⟩,⟨Z393,(R u18 Z1305 18),Z2375,Z3869⟩,⟨Z612,Z1502,Z2799,(R Z3974 u79 79)⟩,⟨Z820,(R u98 Z1841 98),Z3220,(R Z4058 u93 93)⟩⟩,⟨⟨Z175,(R (R Z1154 u31 31) u55 55),Z2200,Z3688⟩,⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3917⟩,⟨Z677,Z1617,(R (R Z2961 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3335,Z4078⟩⟩,⟨⟨(R u65 Z227 65),(R u56 Z1192 56),Z2240,Z3769⟩,⟨Z512,Z1403,(R (R Z2642 u119 119) u123 123),Z3937⟩,⟨Z718,(R u98 Z1735 98),Z3015,(R Z4018 u93 93)⟩,⟨Z961,(R u56 Z2014 56),Z3489,(R Z4112 u103 103)⟩⟩,⟨⟨Z308,Z1248,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3829⟩,⟨Z558,Z1432,(R u61 Z2717 61),Z3955⟩,⟨Z780,(R (R Z1794 u97 97) u103 103),(R u63 (R u61 Z3137 61) 63),(R Z4038 u103 103)⟩,⟨(R u82 Z1007 82),(R u109 Z2097 109),Z3575,(R Z4140 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
