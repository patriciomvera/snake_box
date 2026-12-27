import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 155655) (lf 63225878470707) (lf 1585320401323098144) (lf 3408241)) (node (lf 7674566190327676371080) (lf 1548349) (lf 139104127639725) (lf 138548666662936)) (node (lf 33537051025429) (lf 14564270279) (lf 1024107) (lf 12215238710)) (node (lf 3825541159) (lf 7852433491) (lf 3309875) (lf 786510))) (node (node (lf 2617434119) (lf 1396146674501828630) (lf 1892455) (lf 3539321)) (node (lf 14161240211) (lf 139101174472877) (lf 132506990739664) (lf 131951865233436)) (node (lf 18144022470681) (lf 7315497035) (lf 139104664527037) (lf 105565330604086)) (node (lf 129205167055019) (lf 1540279456911474758) (lf 3178821) (lf 16643981398))) (node (node (lf 2885787659) (lf 66524816023607) (lf 66528037642281) (lf 102264245534736)) (node (lf 47832447000599) (lf 614467) (lf 134156727894226) (lf 15435874334)) (node (lf 53330676293657) (lf 1504246261309063238) (lf 3449251) (lf 12482953274)) (node (lf 12684992653) (lf 136903761928345) (lf 3539279) (lf 16643981413))) (node (node (lf 918828891648401546) (lf 136351858475160) (lf 129207851638955) (lf 10200834072)) (node (lf 7969822190145161560200) (lf 56630687948871) (lf 1135043461982748884) (lf 1335374)) (node (lf 434217) (lf 132505178579089) (lf 3359007) (lf 126456722931776)) (node (lf 35737416572945) (lf 53332555767837) (lf 3514795) (lf 136355683172466)))) (node (node (node (lf 1335431) (lf 133602945163411) (lf 106994141370980030466244642) (lf 3506545)) (node (lf 5570224147) (lf 68723839311931) (lf 132507057627309) (lf 11678220316)) (node (lf 85837127663781805736280084) (lf 15638077641) (lf 876603) (lf 1425486)) (node (lf 3288670217) (lf 7852499029) (lf 3473719) (lf 15704342606))) (node (node (lf 11208351879) (lf 101717107957911) (lf 1612345848116068390) (lf 3342715)) (node (lf 46731190542357) (lf 1135011022429847708) (lf 1085497268139327664) (lf 286750)) (node (lf 18144022437905) (lf 6241755149) (lf 139104597409980) (lf 12214599734)) (node (lf 8633859947400709554314) (lf 1777753) (lf 3293509) (lf 15704342624))) (node (node (lf 5033385995) (lf 35737953542169) (lf 132506789404873) (lf 9664380944)) (node (lf 47830836371463) (lf 696397) (lf 2007157) (lf 16643981342)) (node (lf 106113677893777) (lf 1712209) (lf 3383707) (lf 126456320278586)) (node (lf 97318524510351) (lf 1810643) (lf 3359063) (lf 128658296356966))) (node (node (lf 43432789811215) (lf 4094124059) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 32437673631771) (lf 13423403142) (lf 1693419988130267224) (lf 15435874339)) (node (lf 1876141) (lf 131955422724240) (lf 3522847) (lf 136352327729216)) (node (lf 97318524526737) (lf 12839492372788570325020) (lf 3309923) (lf 97318524526737)))) (node (node (node (lf 89070240874630) (lf 1089971177395601554) (lf 1089999767986790562) (lf 3277173)) (node (lf 10134659219) (lf 68723839311901) (lf 9298240007367613317292) (lf 10469531676)) (node (lf 8117414157133615939724) (lf 1663051) (lf 8389566525) (lf 1876142)) (node (lf 10994736873683535806474) (lf 16443416787) (lf 3350935) (lf 16912449614))) (node (node (lf 13356032135) (lf 101167352135830) (lf 127558852821190) (lf 3383707)) (node (lf 116558434312338) (lf 1441187618913386528) (lf 7852679219) (lf 12482723870)) (node (lf 53328528793617) (lf 15906480331) (lf 1139544861982818492) (lf 128655075131446)) (node (lf 4094042157) (lf 66526963769431) (lf 3162443) (lf 16912449632))) (node (node (lf 11476787339) (lf 66524816023593) (lf 1080992019110461640) (lf 126453501706256)) (node (lf 83573018345606) (lf 1876169) (lf 112434676543674628493180980) (lf 12214255651)) (node (lf 319523) (lf 62128917192783) (lf 3375385) (lf 136351925076026)) (node (lf 96768768688294) (lf 14832787611) (lf 3539287) (lf 138553901154406))) (node (node (lf 96216999387275) (lf 103916399648923) (lf 68727060930637) (lf 10201251864)) (node (lf 10537361555) (lf 7047028807) (lf 136905641238745) (lf 16107044899)) (node (lf 10847144904496058220550) (lf 63227757748243) (lf 3309861) (lf 786499)) (node (lf 132503030849681) (lf 14832738461) (lf 3457383) (lf 132503030849681)))) (node (node (node (lf 4764803079) (lf 4094074901) (lf 1876195) (lf 3424633)) (node (lf 10403111059) (lf 103916399599773) (lf 1657386792527921200) (lf 10469810204)) (node (lf 1288047087694594070) (lf 15772246155) (lf 68727329366109) (lf 16241770610)) (node (lf 102815948431499) (lf 16443416725) (lf 3473729) (lf 15435874390))) (node (node (lf 83572548509830) (lf 35737953558581) (lf 1908841) (lf 9663963152)) (node (lf 47830433718291) (lf 106115490054304) (lf 134706483716307) (lf 704542)) (node (lf 35736342732817) (lf 15906480269) (lf 3260675) (lf 138550679928886)) (node (lf 11611234445) (lf 66526963769429) (lf 3359055) (lf 15705350250))) (node (node (lf 13624500363) (lf 136901614297241) (lf 7181459531) (lf 136349106503696)) (node (lf 7969714099905612644488) (lf 125358554317000) (lf 139104933028053) (lf 12885426211)) (node (lf 1368227) (lf 53331750395921) (lf 3244315) (lf 12885606464)) (node (lf 96218677297294) (lf 1663131) (lf 3408225) (lf 138554169589866))) (node (node (lf 82209907429036952849072140) (lf 103366643826842) (lf 139104396091627) (lf 128653061865496)) (node (lf 12550627475) (lf 7047159881) (lf 136905574121656) (lf 16643981347)) (node (lf 127005875298439) (lf 133055135768722) (lf 3309863) (lf 16241279043)) (node (lf 132504104607889) (lf 1135028616360984732) (lf 3309929) (lf 132504104607889))))) (node (node (node (node (lf 9518817198302440800262) (lf 92487031319405306755432466) (lf 1585320401323032608) (lf 3441009)) (node (lf 1204243) (lf 35738222026805) (lf 130307900154029) (lf 10469228572)) (node (lf 51129237069845) (lf 15638012103) (lf 1024059) (lf 12483674170)) (node (lf 2751782921) (lf 6241853525) (lf 3326259) (lf 827470))) (node (node (lf 4765048839) (lf 1396146674501730326) (lf 57731273252903) (lf 3187075)) (node (lf 14161436819) (lf 139101174472861) (lf 132506990739632) (lf 133051376877596)) (node (lf 18144022470673) (lf 6241787981) (lf 139104664395965) (lf 12214362166)) (node (lf 129204361715851) (lf 1540279456911474710) (lf 3195205) (lf 16912449622))) (node (node (lf 1812062219) (lf 31339772715033) (lf 108807456308923179341512744) (lf 105562780467216)) (node (lf 30238650327059) (lf 680003) (lf 134156727894194) (lf 15704342558)) (node (lf 53330676293649) (lf 1504246261309063182) (lf 3482023) (lf 12483035194)) (node (lf 15906349229) (lf 119311240331416) (lf 3162451) (lf 16644874360))) (node (node (lf 1171471) (lf 136352328261784) (lf 129758144512202) (lf 10939990040)) (node (lf 1269787) (lf 47834057990151) (lf 2039929) (lf 704547)) (node (lf 434221) (lf 132505178546321) (lf 3440927) (lf 128655746220096)) (node (lf 62126769446953) (lf 68725987057741) (lf 3539297) (lf 138554706460786)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 133606435250403) (lf 3539313)) (node (lf 3422773267) (lf 68723570860061) (lf 139104127393965) (lf 100066027552796)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 1702428836518248506) (lf 1425494)) (node (lf 7046832169) (lf 6241820693) (lf 3506487) (lf 16107044942))) (node (node (lf 13355835527) (lf 101717107859607) (lf 1612345298024710182) (lf 3375485)) (node (lf 10182981059645284720658) (lf 1135012671898615964) (lf 1990771) (lf 1335326)) (node (lf 35736342749209) (lf 100344827939109294114947084) (lf 139104597278908) (lf 12214640694)) (node (lf 8633913990596238000266) (lf 53332287348821) (lf 3342661) (lf 16107044960))) (node (node (lf 11476770955) (lf 66524816023605) (lf 136904835915977) (lf 9664462864)) (node (lf 47832447049751) (lf 11953940565911115726914) (lf 68727597867123) (lf 16912449566)) (node (lf 106113677861009) (lf 53331750412365) (lf 3293455) (lf 128655343566906)) (node (lf 97318524477583) (lf 1810635) (lf 3424599) (lf 131956831289446))) (node (node (lf 43432789794827) (lf 3959840795) (lf 129207784521898) (lf 105563317338136)) (node (lf 32437673615379) (lf 15436669062) (lf 1693419988130267192) (lf 15436374118)) (node (lf 15302230178) (lf 1728595) (lf 3178789) (lf 138551351017536)) (node (lf 132503030849709) (lf 16980353237) (lf 3342691) (lf 132503030849709)))) (node (node (node (lf 1105927) (lf 1089973376418857106) (lf 827491) (lf 3342709)) (node (lf 10403094675) (lf 106115557187757) (lf 1974385) (lf 10469621788)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 8389501021) (lf 15436464230)) (node (lf 102816082665643) (lf 14832836821) (lf 3375425) (lf 786518))) (node (node (lf 1122313) (lf 101167352037526) (lf 127558852821158) (lf 83572547584016)) (node (lf 116558702747794) (lf 1441187618644951072) (lf 64329148424243) (lf 12885426206)) (node (lf 53330676293663) (lf 14832771277) (lf 3162371) (lf 131953610063926)) (node (lf 7315267629) (lf 53332287348761) (lf 3244363) (lf 15435874405))) (node (node (lf 13624270987) (lf 66524816023577) (lf 1117020816129425608) (lf 128652524994576)) (node (lf 1253401) (lf 1745101) (lf 139104933028083) (lf 12215148598)) (node (lf 352291) (lf 53331750412305) (lf 3424537) (lf 138550948364346)) (node (lf 792729753094504590) (lf 14832722075) (lf 3244381) (lf 131957099724906))) (node (node (lf 96216999387271) (lf 103916399583387) (lf 68727060930605) (lf 10201333784)) (node (lf 102814874558603) (lf 4899528713) (lf 136905641238713) (lf 16107462768)) (node (lf 100617059360903) (lf 12470512450370236071954) (lf 3326245) (lf 15435874371)) (node (lf 106114751766673) (lf 16980353181) (lf 3506535) (lf 106114751766673)))) (node (node (node (lf 1543626759) (lf 7852236853) (lf 1908965) (lf 3449251)) (node (lf 12013723795) (lf 139100906021037) (lf 1657386792527724592) (lf 15369207836)) (node (lf 1288047087694594062) (lf 128656552321162) (lf 68727329235005) (lf 16644423800)) (node (lf 129205167038635) (lf 9003002018649834406036) (lf 3506497) (lf 15704342614))) (node (node (lf 1138699) (lf 66524279136309) (lf 66528037642343) (lf 10939924496)) (node (lf 17044108140551) (lf 106115489988768) (lf 134706483716275) (lf 786462)) (node (lf 53328528777233) (lf 44535523139655) (lf 3293443) (lf 105565599039546)) (node (lf 15906218155) (lf 66526963769417) (lf 3440975) (lf 16108003440))) (node (node (lf 42334217805837) (lf 136902151184537) (lf 130307900334283) (lf 138548129792016)) (node (lf 7969822190145161576596) (lf 1630279) (lf 1135043461982863588) (lf 12886237248)) (node (lf 1400995) (lf 62128917192777) (lf 3277083) (lf 12885688384)) (node (lf 1450033) (lf 120960373571738) (lf 3440993) (lf 133057014022256))) (node (node (lf 88520417992841) (lf 103366643761306) (lf 132507057873101) (lf 131951596797976)) (node (lf 12550627467) (lf 7047028745) (lf 136905573990584) (lf 16644333688)) (node (lf 819750800901554310) (lf 1744981) (lf 3326247) (lf 16643981379)) (node (lf 864788446912544912) (lf 53332555800657) (lf 3244397) (lf 864788446912544912))))) (node (node (node (node (lf 1138823) (lf 102816619585683) (lf 1585320401054597152) (lf 3457393)) (node (lf 1812111379) (lf 35738222026797) (lf 139104396091597) (lf 10469269532)) (node (lf 51131384569883) (lf 13490512009) (lf 942187) (lf 12886327360)) (node (lf 7046766631) (lf 7852466261) (lf 3359031) (lf 1876046))) (node (node (lf 9597689991) (lf 1396146124410372118) (lf 1612345848116297798) (lf 3219847)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 132506990543024) (lf 136349911810076)) (node (lf 35736342749213) (lf 7315529805) (lf 139104127525053) (lf 12214452278)) (node (lf 129205167022219) (lf 1540279456911376406) (lf 3227973) (lf 1876064))) (node (node (lf 2885804043) (lf 66524279136297) (lf 108807751456828358694338600) (lf 9664225296)) (node (lf 47830836371475) (lf 811075) (lf 134156727763122) (lf 16107044894)) (node (lf 88521223381137) (lf 1504246261309030414) (lf 3514795) (lf 12483076154)) (node (lf 15906218125) (lf 136354006204568) (lf 3277139) (lf 16912449637))) (node (node (lf 17043571204107) (lf 1531963) (lf 129758144512170) (lf 11678187544)) (node (lf 17044376608787) (lf 98531217785703672605851654) (lf 66528306077753) (lf 1335382)) (node (lf 10773348927599370633250) (lf 114912656949392) (lf 3473695) (lf 131954281152576)) (node (lf 62126769446929) (lf 53332555702301) (lf 3162467) (lf 138555109113976)))) (node (node (node (lf 1335435) (lf 837769598262853778) (lf 1053968771944571042) (lf 3359091)) (node (lf 5570256915) (lf 35738221977629) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 2072701) (lf 1425504)) (node (lf 7046897705) (lf 7852433429) (lf 3522871) (lf 16241279054))) (node (node (lf 11208417415) (lf 100617327796375) (lf 128108608643239) (lf 3391869)) (node (lf 86321931657363) (lf 1581121) (lf 7852679267) (lf 1425438)) (node (lf 53328528793625) (lf 14027432139) (lf 139104060407996) (lf 15369420854)) (node (lf 1417261) (lf 66526426882133) (lf 3211591) (lf 16241279072))) (node (node (lf 13624254603) (lf 66524279119897) (lf 136905372803273) (lf 9664503824)) (node (lf 100615582834835) (lf 1679561) (lf 68727597867093) (lf 1425443)) (node (lf 88521156264080) (lf 62127843434573) (lf 3457297) (lf 131953878499386)) (node (lf 96218744414351) (lf 1810587) (lf 3473751) (lf 133056342933606))) (node (node (lf 43432789794823) (lf 11584825526706189451290) (lf 1941613) (lf 10201096216)) (node (lf 32437673615371) (lf 1646665) (lf 1693419988130136120) (lf 15704342563)) (node (lf 1368103) (lf 63227757764691) (lf 3195173) (lf 639043)) (node (lf 106114751783057) (lf 14832803997) (lf 3359079) (lf 106114751783057)))) (node (node (node (lf 1006706695) (lf 4094074931) (lf 860261) (lf 3252619)) (node (lf 12013707411) (lf 106115557187741) (lf 62129454063665) (lf 10469687324)) (node (lf 8117414157133615890572) (lf 12175328511995280900106) (lf 8389500989) (lf 15704899690)) (node (lf 96218878664843) (lf 16443449557) (lf 3408193) (lf 827478))) (node (node (lf 84122371432583) (lf 100617260679318) (lf 127558852591782) (lf 85771570872336)) (node (lf 1237015) (lf 106115557171377) (lf 7718199347) (lf 548894)) (node (lf 35736342732825) (lf 15906513101) (lf 3187075) (lf 133053121708086)) (node (lf 11879686315) (lf 66526426882121) (lf 3342667) (lf 15436914790))) (node (node (lf 11476885643) (lf 106115288719513) (lf 1117024664621449416) (lf 131951059927056)) (node (lf 84628054252200188107210772) (lf 1876173) (lf 136905641320661) (lf 12482723875)) (node (lf 417827) (lf 62127843434513) (lf 3490073) (lf 12885450816)) (node (lf 96768768688270) (lf 1728715) (lf 3318163) (lf 133056611369066))) (node (node (lf 79174434898054) (lf 102816351084699) (lf 62129722466349) (lf 15369175064)) (node (lf 10537361547) (lf 7047094345) (lf 136905641107641) (lf 16241279011)) (node (lf 127005875364007) (lf 16309199059) (lf 3162407) (lf 15704342595)) (node (lf 132504104607917) (lf 139103053717661) (lf 3539303) (lf 132504104607917)))) (node (node (node (lf 2617368583) (lf 1499191) (lf 1941733) (lf 3473785)) (node (lf 14161207443) (lf 139100906021021) (lf 1657386792259289136) (lf 126454307012636)) (node (lf 1288047087694561294) (lf 1679437) (lf 14020088509751603462204) (lf 16912859260)) (node (lf 129204227498123) (lf 48934106587159) (lf 3522881) (lf 16107044950))) (node (node (lf 1006739467) (lf 35737953558569) (lf 62129454243913) (lf 11678122000)) (node (lf 30238650343447) (lf 106115221553312) (lf 134706483585203) (lf 827422)) (node (lf 53330676293661) (lf 44535523106831) (lf 3326211) (lf 12482797626)) (node (lf 12685025453) (lf 66526963769369) (lf 3457359) (lf 16241279077))) (node (node (lf 95118293049483) (lf 105565532897432) (lf 130307900334251) (lf 85772107743256)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 1117027414004498644) (lf 1335363)) (node (lf 1466531) (lf 53331750363153) (lf 3326235) (lf 12885729344)) (node (lf 35737416605713) (lf 1810525) (lf 3473761) (lf 136355548954736))) (node (node (lf 114909770817679) (lf 846779546229620890) (lf 132507057873069) (lf 133051108442136)) (node (lf 837755303000948874) (lf 99135754527527676485877768) (lf 136904768684216) (lf 16912449571)) (node (lf 1035927981061849222) (lf 5973385299) (lf 3309867) (lf 16912449603)) (node (lf 1080969475564863632) (lf 53332555800609) (lf 3285391) (lf 1080969475564863632))))) (node (node (node (node (lf 1204359) (lf 133603213631667) (lf 1859683) (lf 3482023)) (node (lf 3422724115) (lf 35738222026781) (lf 139104396091565) (lf 10940022812)) (node (lf 85835946946058649289785356) (lf 14564335817) (lf 942139) (lf 1425475)) (node (lf 3825606697) (lf 5973385237) (lf 3424567) (lf 15435874382))) (node (node (lf 10134610055) (lf 101717107957927) (lf 1612345848116297766) (lf 3309947)) (node (lf 29139004497941) (lf 864795044787617948) (lf 132506722107568) (lf 138548935098396)) (node (lf 53328528793629) (lf 7315628109) (lf 139104597410012) (lf 12214517814)) (node (lf 6862972516324592599178) (lf 1540278906820018198) (lf 3260741) (lf 15435874400))) (node (node (lf 5033287691) (lf 66524279136281) (lf 136905372803303) (lf 9664315408)) (node (lf 30238650327047) (lf 696393) (lf 133605831098546) (lf 16241279006)) (node (lf 106113677893785) (lf 1504245711217672206) (lf 3547567) (lf 15369453626)) (node (lf 8707709976289488486540) (lf 136354006106264) (lf 3342675) (lf 16913309820))) (node (node (lf 17043571204103) (lf 4094124083) (lf 129758144315562) (lf 100065759117336)) (node (lf 17044376608779) (lf 127007083520135) (lf 66527500640313) (lf 1335392)) (node (lf 1417379) (lf 131955422757008) (lf 3490079) (lf 133053792796736)) (node (lf 106114751783085) (lf 68725987057693) (lf 3228003) (lf 106114751783085)))) (node (node (node (lf 1335443) (lf 1089973376620322978) (lf 1089997568963535010) (lf 3195253)) (node (lf 5570453523) (lf 35738221912093) (lf 9298226494919463764140) (lf 105563585773596)) (node (lf 8117414157133615939732) (lf 8560262142083443769480) (lf 8389566557) (lf 1425509)) (node (lf 1400875) (lf 14564368595) (lf 3359035) (lf 16643981390))) (node (node (lf 13355901063) (lf 101167352135846) (lf 127008828350631) (lf 3416479)) (node (lf 117108525703317) (lf 1441187618913452064) (lf 7852679251) (lf 12214255646)) (node (lf 35736342749201) (lf 14832738507) (lf 1139544861982818492) (lf 126456051843126)) (node (lf 3020251149) (lf 53332287348809) (lf 3457353) (lf 16643981408))) (node (node (lf 10403045515) (lf 35737953443865) (lf 1117024664621465828) (lf 15369109520)) (node (lf 100615582834823) (lf 1745097) (lf 68727597867061) (lf 1425571)) (node (lf 105563922071696) (lf 53331750412361) (lf 3178773) (lf 133053390143546)) (node (lf 792729753094504590) (lf 14832787659) (lf 3490135) (lf 136354877866086))) (node (node (lf 9961376916589078724614) (lf 103916399648939) (lf 68727060930667) (lf 10201186328)) (node (lf 10404224881745549475850) (lf 5436416071) (lf 1693419987324829752) (lf 15704809578)) (node (lf 10846928731713944436742) (lf 47834460741651) (lf 3260709) (lf 704579)) (node (lf 132504104607919) (lf 16980353229) (lf 3424615) (lf 132504104607919)))) (node (node (node (lf 2617319431) (lf 7852171315) (lf 958565) (lf 3375481)) (node (lf 14161191059) (lf 139101174472891) (lf 1657386792527921232) (lf 10469769244)) (node (lf 17044242358287) (lf 15772262603) (lf 8389369917) (lf 16107552880)) (node (lf 129204361732267) (lf 16443482325) (lf 3440961) (lf 1876054))) (node (node (lf 110511187435657) (lf 1515577) (lf 127008761233574) (lf 9663922192)) (node (lf 17044108140563) (lf 106115490054320) (lf 13651113095330339110962) (lf 639006)) (node (lf 53328528777241) (lf 15906611405) (lf 3227907) (lf 136351656640566)) (node (lf 12684992683) (lf 66526426882073) (lf 3391821) (lf 15704342629))) (node (node (lf 13624369291) (lf 136902151184567) (lf 1925227) (lf 133050571571216)) (node (lf 84628054252200188107210760) (lf 1876181) (lf 139104664576213) (lf 12483584058)) (node (lf 811043) (lf 62128917192781) (lf 3522841) (lf 12885540928)) (node (lf 96768768655502) (lf 1728667) (lf 3375457) (lf 136355146301546))) (node (node (lf 95667109314694) (lf 103366643826858) (lf 110016824868412175078228012) (lf 126454038577176)) (node (lf 12550643867) (lf 5436416009) (lf 136905574121688) (lf 16241680498)) (node (lf 127005338427527) (lf 16309182611) (lf 3211559) (lf 16107044931)) (node (lf 132503030833297) (lf 139103053652125) (lf 3211625) (lf 132503030833297)))) (node (node (node (lf 4764852231) (lf 1396146674501828646) (lf 2007269) (lf 3506553)) (node (lf 12013756563) (lf 106115557073053) (lf 132506789224625) (lf 128653330300956)) (node (lf 1318945) (lf 6241755211) (lf 139104664527069) (lf 102266795671606)) (node (lf 102816082649227) (lf 48934106488855) (lf 3547567) (lf 16241279062))) (node (node (lf 1812045835) (lf 35737953558553) (lf 62129454243881) (lf 100065222246416)) (node (lf 47830836387863) (lf 581699) (lf 133605898215603) (lf 1875998)) (node (lf 53328528744465) (lf 43435743043599) (lf 3350935) (lf 12482887738)) (node (lf 15906250925) (lf 136903762026649) (lf 3490127) (lf 16242221170))) (node (node (lf 95118293082253) (lf 136352328261814) (lf 130307900137643) (lf 10200793112)) (node (lf 7969822190145161576584) (lf 56630151028807) (lf 1135041812513980628) (lf 639011)) (node (lf 1859747) (lf 62128917192721) (lf 3391773) (lf 15369502784)) (node (lf 62126769446957) (lf 68725987057749) (lf 3490145) (lf 138554572243056))) (node (node (lf 6493974569610265067656) (lf 102816283967642) (lf 139104127639757) (lf 136349643374616)) (node (lf 1286173) (lf 14027399367) (lf 1024115) (lf 16912769148)) (node (lf 3288670247) (lf 6241820755) (lf 3277107) (lf 704590)) (node (lf 1466419) (lf 1585320401323098192) (lf 3375473) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9e31e81e50e09 0xb623f4c3510681 0x18c42f647eb860e 0x158631885608fdb) (w 0x1fc608c87ef8b26 0x1fce3d3843b0f5d 0x16723fac7ef0561 0x15142cd459d8a8e)) (q (w 0x9e23fbc5670566 0x186c30c47f981c6 0x10c23fec5970ff7 0x186c2ed47ff8816) (w 0x1014401c6191003 0x1012403c4ed100b 0x10ec27448098266 0x20362b085d69017))) (q (q (w 0x175a407c6310c2d 0x1fb430b48118c62 0x204e21d880b084a 0x18da2c7c6310b1d) (w 0x15c240ac6c506be 0xb2c0b285a90baa 0x20662a185f0902f 0x17fa40dc80f0b09)) (q (w 0x151430f481d8c62 0x151e2a38568903f 0x11dc2d286150bf5 0x6840ec44778596) (w 0x33c0b982328ad3 0x208625c84628bf7 0x1ac2411c0e304f5 0x8c2412c6ad0342)))) (q (q (q (w 0x4bc3254827819a 0x139c24e48298266 0x175c2ff82b3080a 0x82c00844e78b26) (w 0x90410f482b82ba 0x125c40e85ec905b 0x7540298466905f 0x65c0f5847d1063)) (q (w 0x1fe614087f89067 0x20d609680bd0239 0x20de0db81bb0a51 0x128a41cc4790941) (w 0xa8c088483b888e 0x111c0ba8432907b 0x210626984c4907f 0x472421c47908c5))) (q (q (w 0x211e15888458fde 0x21263b582950ea5 0x2124151829d0e75 0x212e22684f69093) (w 0x177a426c6e50021 0x21462cd884f8bc2 0x181c2de48538806 0x16fe2f085be90ab)) (q (w 0x100a2c3c5410b0d 0x3d40084857901a 0x3dc36b80f581e2 0x216e42982b090b3) (w 0x4242ec6ff0021 0x1b9c00846db8db6 0x1b5e36b801090bf 0x14b4430c1bf0575))))) (q (q (q (q (w 0x5d40e848638542 0x219e318858490cb 0x13b240fc81f09d9 0x219c2c948698ffa) (w 0x21b62a2858a90d7 0x149a437c5670446 0x172a438c41d083e 0x21d62b188738c36)) (q (w 0x18c42e44877874a 0x158a43dc61710f3 0x21b4112487d8b0e 0x1b4c008487f8ace) (w 0x207e40f85ce8da7 0xaea440c8730b75 0x2216150888383ce 0x1d6439382410f41))) (q (q (w 0x22260ba8234910f 0x1cda445c3ef05b1 0x223639487270762 0x18b2447c8790bad) (w 0x15142b3462d8c5e 0x1d6c12087ae8a8b 0x1b940b545678e52 0x1bfc0b546e58f2e)) (q (w 0xa4c14b88918f8e 0x22560f3816a9127 0x1bfe3e386ff0e3a 0x9da44bc5a10595) (w 0x14a244cc15b02ba 0x5ac44dc41d083e 0x227644888999132 0x15ca44fc2a10575)))) (q (q (q (w 0x76229fc1650a7e 0x89c0088573809e 0x64c13d8277013e 0x228e26984fa9143) (w 0xa4c15b81b504ed 0x229e20f84c2914b 0x214415848a98832 0x22b60d081d09157)) (q (w 0xada457c1a108cd 0x134c26148b183de 0x22d620584649167 0x175c45bc6310b71) (w 0x1f7a45dc3451173 0x10a245ec7d1088e 0x134c27b48bf8bde 0x230e42a85649183))) (q (q (w 0x227a2a0c541117d 0x1ec4386816b112a 0xaea373c6e70f4a 0x47244ac2a103ea) (w 0x5d421a489f90ee 0x23160ba81d8917f 0x231e14482870d4d 0x232634482910e39)) (q (w 0x472465c43b0851 0x15cc13d48cd8fee 0x1b3c0084573833e 0x1b863708010919f) (w 0x234620c841f0981 0x114a469c19f03a9 0x235625284a30612 0x1d2436080e90d39)))))) (q (q (q (q (q (w 0x106c20f84f891af 0x334102823091b3 0xc1c18584a691b7 0x237e2a1860491bb) (w 0x238638583b10e35 0x238e0db81c308cd 0x123a306c6310c19 0x188c299448f883a)) (q (w 0x594001856b11cb 0x23a621c84ea91cf 0xa475c3bd09d9 0x882299c5350a66) (w 0x13ba29ac5490b0a 0x6aa2a4c2231036 0x206e0ec81d7036a 0x762476c281055d))) (q (q (w 0x206e40d815902b6 0x23be11f82410cfd 0x23c638082410e09 0x118a479c24709d9) (w 0x91c47548f5880e 0x23d647a842491d7 0x103e0af8419081d 0x15e02a805708d5)) (q (w 0x11aa47bc46d08c9 0x13ba47cc05100a6 0x11e423248fb8876 0x207640e85b891fb) (w 0x150c2cc48ff893a 0x240626485268a87 0x1812481c1a103a9 0xa0429545438a86)))) (q (q (q (w 0x11e429346058992 0x241e12086b2920b 0x882445c3eb1115 0x242e157890990d6) (w 0x24360dd81bf03a9 0x243e0db81bd03a9 0x14b21bcc39106f1 0x188c2e14911872e)) (q (w 0x13b2489c5a10b87 0x10e421249158992 0x16c631185b0922f 0x13ba48cc4cb0f21) (w 0x23b413c491b8872 0x24760ed849a91db 0x17ba48fc2470ed1 0xa2c34745ef8c36))) (q (q (w 0x24861c982d88517 0x1282407c80f0b71 0xedc276445388a6 0x249622884f69247) (w 0x882331c6630021 0x23942d049278b0e 0x1382472c2cb0006 0x98415c49298a46)) (q (w 0x24b620384c29257 0x9fa497c2070469 0xe542934931840e 0x103620c840c9267) (w 0x1012455c8ab0801 0x1784304493586be 0x24e61d98400926f 0x23c4110886b0565))))) (q (q (q (q (w 0x21ae38087050e36 0x24ee08c88750745 0xcc40e1845b0919 0x24f629585270982) (w 0x46249fc80d0801 0x81c2634941817e 0x88443e811c9287 0x251e14882ae928b)) (q (w 0x13a2434c869055d 0x10c426084390992 0x252e22384a69293 0xe944a6c88f0809) (w 0x25460a382b8929f 0x13bc0ed8439094d 0xb624a9c2530566 0x255646e84a30912))) (q (q (w 0x46c406c80d0809 0x2566034835312af 0x13ba4adc0e90231 0x201621d83bd100a) (w 0x250405f83b310ed 0x257e23f846292bb 0x130a49bc9370bbd 0xd6c24b4961840e)) (q (w 0x11f422a4963887a 0x11aa4b2c4d502d6 0x25a620589678632 0x25a426381a50419) (w 0x25ae00586cf0816 0xae44b6c8e302d5 0x101445c834092df 0x21b643685ce92e3)))) (q (q (q (w 0x238c43049738442 0xa0413d486182d6 0x25de0ff822092eb 0x46443ec87d0441) (w 0x249423e816a92f3 0x13e411b822092f7 0x162c2f984250872 0x25f61d285cf0bc2)) (q (w 0x19924bfc1ff0e02 0xb844bf83bf0182 0x101c4bd83a90e16 0x1b3c26a84c1098a) (w 0x25fe38987010e22 0x20062e588010801 0x32c34483a5024e 0xf741f682e111c2))) (q (q (w 0xf6c385870d0d5a 0x25ac389870912fe 0x203408c49818e02 0x26161a884969307) (w 0xefc33280c112f9 0x13140ff897b0752 0x1c4c38886cf09aa 0x21dc08c497d8e02)) (q (w 0x1ab44c4c0cb130f 0x4b4356498b81c6 0x49c07a8688931b 0x262c07ac6ad0d9e) (w 0x25f4386870b11c2 0x101c380870b05c2 0x1c244c0805508d6 0x24c24b5c96b0e26))))))) (q (q (q (q (q (q (w 0x6740b5497d834a 0x260638886cf12d2 0x1c724c5c34f0809 0xf6c1f5898f8a06) (w 0x1a224c9c7031323 0x25f44c94995824e 0x2574356499792d6 0xefc3868665131a)) (q (w 0x1c4436784d512f6 0x260438982e101c6 0x10940c2816e931b 0x173c2f085f30856) (w 0x15e42e383730742 0x14ec29e85d50b22 0x1c1c06480c50006 0xec35689870d9a))) (q (q (w 0x1c2c38482e101c6 0xdec255870d11c2 0x1542358407043a 0x1c3201dc9810e26) (w 0x1c244c6803b01ea 0xc644b5870b132e 0x131c22e827e8077 0x1c0a07ac9931056)) (q (w 0x1c7407c81858a06 0x3d404f84c509ae 0x3d6367803b0022 0x1c74263882b0309) (w 0x3d422d84c109ae 0x95c4b7403b8076 0x1b3c08f81410e0a 0x38c4ae40f58e22)))) (q (q (q (w 0x1c3407a83db0d5a 0x25fc385870905c2 0xefc1c986650e12 0x1c4436784d512f6) (w 0x9544b740f58e26 0x4b409986650e0a 0x25b413b496b823e 0x25b64a1820708ba)) (q (w 0x263a2d5c5ab0595 0x71408a496f89ae 0x2bc0a2816b11c6 0x25744ac86650c7a) (w 0x264407180fd079a 0x1c00287110d9e 0x25b44b587030d5a 0x1c4436787010d5a))) (q (q (w 0x2be384870b05c2 0x38c07b89950231 0xfb44ca840081fb 0xa8c4a8496b87ba) (w 0x4cc430870492db 0xf6c0718119023e 0x186c2eb856312d6 0xe942e485cb0c62)) (q (w 0x238405786ad0196 0x1c2c17087110d9e 0xec07a870d0e12 0x25bc38140af8e26) (w 0x1a2207ac4c11286 0x147447883e7052a 0x18c430b862b09da 0x9ec1d282810b92))))) (q (q (q (q (w 0x3d4380820d0196 0x1c2435682e111c2 0x1c741ec870b0e1a 0x132426a84d70e36) (w 0x116c22f84c1098e 0x11b43678713015e 0x10ca057c03b000e 0x13044b284310062)) (q (w 0x1b3c01d80af0816 0x20442c2403b8e22 0x3d64178424815f 0x16160608141129d) (w 0x172621d835101e9 0x251a2e5c5e10b9d 0x1632315c5e30b3a 0x24dc1ff458d8b3e))) (q (q (w 0xa04411482f892e 0x1fa440e849690c3 0x20041d2496586a2 0x25ae2c682249003) (w 0x5aa4b7c3510935 0x25fe241897b8d9e 0xee388803b05b2 0x16824c0c0cb0231)) (q (w 0x168616585e50c46 0x47c093810d0d11 0x25fe388897e821b 0x47c09982bb0e09) (w 0x263e1ba82d8931b 0xee01d871112fe 0x25ea4bfc43b0849 0xbc11a497b8e22)))) (q (q (q (w 0x16941654991886e 0x18541d783ab0b4b 0x10cc01882e89327 0x10c24ccc431132f) (w 0x111c27b499b88aa 0x267e2698526933b 0xffa4d0c45109f9 0x25ea4d1c3a5111e)) (q (w 0x269e38189a58336 0x119c0c2819b02d5 0x1c4416c86cf062e 0x222c4cf41858076) (w 0xec0c2871d1353 0x16a416541858e22 0x10942ea82df0b53 0x13040b284070ae2))) (q (q (w 0x132426684cf030e 0x182440584ef093a 0x177c2f0861f0be6 0x10ec41783ff08e6) (w 0x138426042df86a2 0xffc1ee852688e7 0x17b426486310bae 0x1c4c21d84251026)) (q (w 0x2402266c71706a2 0x185c1ff880b07ba 0x6cc23b44cf8bae 0x12741dd83b90367) (w 0x1c1c2ff84cf092e 0x11de38e843b0e1e 0x1002267c80309d1 0x14641ff45df824e)))))) (q (q (q (q (q (w 0x17b431885d708ee 0xd4421285c91026 0x1c24470840705c2 0x1c2c18b870d08c6) (w 0x1c5c0c2871b0876 0xc74389803b08ae 0x100a0c2c71105b2 0x4c403483431172)) (q (w 0x6d40b5447786a6 0x240638886cf094a 0x16f430385650235 0x26ae03483450b7b) (w 0xf6c31e80e30262 0x24041a4833306c2 0x1c3438486ad05c2 0x240618b84670e16))) (q (q (w 0x244e1b989130595 0x61245dc8bb0809 0xec38882d91202 0x7e431e41858e26) (w 0x240609981310e0a 0x1c124d6c3eb133d 0x4b44a749af8542 0xefc33289b1817e)) (q (w 0x1c5c49283510752 0x249638982e10e22 0x178425085f3122d 0xe944a785cf0692) (w 0xefc33280bf025a 0x32c11045cf8752 0x1c0c1038701122f 0x181c2c481ff0a06)))) (q (q (q (w 0x10e411b84250be2 0x24942e784f709f6 0x1c3438486ad05c2 0x101c4d6871d0e16) (w 0xec26a84c1098a 0x202a2c4c1850e26 0x20ba2e7c7e9101e 0xfac29345f188e2)) (q (w 0x18ae3158400901f 0x2496389897f0e2d 0x10ec16f83510be1 0x172428c881285bf) (w 0x1c7216fc2e105be 0x1c1c38b82df099a 0x1304203870f0d9a 0x1c72266c71305c2))) (q (q (w 0x20442f645c98a4e 0x17c638888d48bdb 0xd942f881f702d5 0x238426685f188a6) (w 0x1c4436787090e1a 0x1624385871b05a6 0x118a266c03b030a 0xb7c2e784070622)) (q (w 0x17c438b42df85c2 0x1b34383870905be 0x1c4c388870f0d9e 0x135c38e870d11c2) (w 0x1c6c38584cd0992 0x162401d818505a6 0x1c4448088d4830b 0x133617087e885bf))))) (q (q (q (q (w 0x162613781b7034d 0x13a22e7c31705b1 0x1c6c4cc88e10872 0x16e431886170be3) (w 0x1c5c18887090fd2 0x16e6388899b05b6 0x263425283490809 0x5ac30d81b50bb6)) (q (w 0x23842f886ad0c32 0x1b3c02c85890e22 0x132438684d50b72 0x118c45a84c70982) (w 0x173c0c2803b0816 0xec20584630e22 0x111c2504185830a 0x16e612988688b13))) (q (q (w 0x8ba2f8c0690235 0x2ca30cc231005a 0x57c2064631812a 0x84e0ae8212881b) (w 0x13720bdc15902f5 0x107c26f44dd883e 0x10460af841089bf 0x69a108c15d0421)) (q (w 0x56c0d541a782b6 0x6a60ad81a88357 0x136a0bec15902f9 0x57410744db883e) (w 0x8360ae820c841f 0x1232270c41f09c1 0x106c227448d883a 0x1b3e20d8450889f)))) (q (q (q (w 0x124222ac41b08a9 0xe5c4944491883a 0x54e0a981909023 0x13420c8c4150885) (w 0xb0418a4443882e 0x111620a8444862b 0x5ba101c1550405 0xb0c1b9416f82a2)) (q (w 0x5c60a8817086e7 0x1022172c2bf05c9 0x224c44e415782ae 0x13460b388a08813) (w 0x5aa2c2c3b30b09 0x14ec00140098012 0x14f629e80028a77 0xa29bc5370005))) (q (q (w 0x15ac0b240038a72 0x15ae2b681648a73 0x5922b6c56f02c9 0x168c16541658ae2) (w 0xb2e2d382ca8adf 0xcaa17ec5af05f9 0x189c285432b8b6e 0x142e314850a8ae3)) (q (w 0xcaa2afc62f0abd 0x186c2a9432b8c5e 0x1536303854c8aa7 0x155217ec60705f9) (w 0x167c2ab45558bc2 0x167e31185e48aaf 0x183a2bac6230ae9 0x18942b545a38c4a)))))))) (q (q (q (q (q (q (q (w 0x15be312856e8ad7 0x14da2d3c6150bcd 0x18542d245378c2a 0xe2fe80028b4b) (w 0xb2a2b6c5fd0ad9 0x17542a542cb8bfa 0x14ee2ea853a8a97 0x15722d4c5d50b51)) (q (w 0x16442bd455d8b22 0x160e2c885828af7 0x4229ec5910a79 0x57c008415982b2) (w 0x56e0ad801082bf 0x420aec15d0021 0x1b74008416782ce 0x16be35580108b23))) (q (q (w 0x422dbc6eb0021 0x1bcc00845d58dee 0x179634380108bc3 0x422f3c6fb0021) (w 0x18ec00845fd8dde 0x36006816a8023 0x55a007c00f02d5 0x10420abc413058a)) (q (w 0x107c408416b8832 0x104e14b88988823 0x2572303c13112b1 0x1074004460f825a) (w 0x614388898e8c2b 0x188e18b84628c37 0x1896006800902b9 0x1292313c287055d)))) (q (q (q (w 0x1540d44629866e 0x9e40db81a88c5f 0x150c24d463b84fe 0x14ec2c046878562) (w 0x13b443d83a28b03 0x1b762c682208d57 0x131a375c881068d 0xd1a1c8c4c30722)) (q (w 0x31429e46ef8b7a 0xaea379c11d0192 0x237c24d46f7853e 0x20460bc82328df7) (w 0x10e415987fd09dd 0x1ff625284a103b6 0x10d2409c36b0989 0x16f41a1487b82da))) (q (q (w 0x224e03483550b7b 0x8ba44cc1ff1259 0x5e4467489d885a 0x81c07d822f1143) (w 0x24b614b852c9253 0xaba4acc0bf1275 0x304355495d8b3a 0x2476236891c8d57)) (q (w 0x14aa4d6c46d08c5 0x6ec24849b3853a 0x1c4a4dbc46b136b 0x3041d149b99336) (w 0x26f601481589377 0x17e2355c2470d55 0x181427645f98b52 0x270630b89bf855e))))) (q (q (q (q (w 0x270e2e888790b3a 0x1c4416d82e11371 0x88425984ec9373 0x1fec2c98952938b) (w 0x43a4e3c5630ac2 0xae24e4c6890546 0x136429349cb8502 0x273623e84a289b3)) (q (w 0x150e15985430939 0x172626484cb0b91 0x149a4e7c4390941 0x95415c49d189ba) (w 0x4b438286650546 0xd2425049d38266 0x275e09e88aa93ab 0x6424ecc1bd12f5))) (q (q (w 0xabc3824191831a 0xfd41fb82d893b7 0x1c14151852d07eb 0x1c4409381330d12) (w 0x24ce1c9893287ef 0xaba4eec1f712f5 0x61c27549df8282 0xaea0c3c441093a)) (q (w 0x112421844418546 0x278e0fc82ba93c3 0x1c1431e86890546 0x47c0a0813f026e) (w 0x49c4e9868893cb 0xbfc25049d3823e 0xc2425149e78606 0x7e42534309894a)))) (q (q (q (w 0x27ae205847293d3 0xd024f6c40b08c5 0xd924f7c323063e 0xb4c25084a313ba) (w 0x13a421c89d1059e 0x27c638d85270992 0xd04023801b0a79 0x2241b949f3868a)) (q (w 0x171a4fac3a1074a 0xe94044837313e6 0x11243ff40898742 0x6dc4bd49f78076) (w 0x27e623c852d116a 0x17140c282ed0595 0x1c3c1d089f506d6 0x233a176c7190e0e))) (q (q (w 0x277431e49fb85ce 0x27761a48353094a 0x4f44d7c9af12f5 0x174c1f489dd080a) (w 0x1c74383870f0b4a 0x10e40de84a293fb 0x36401982fd12f6 0x199416e83a5016a)) (q (w 0xd3c202811f13ca 0x10141fb86ac8067 0x213c01989fd0646 0x185c30e861f10f2) (w 0x27c41ca8399059e 0x11e4296852713a2 0x238438583dd0e3a 0x13a40c884ec8067)))))) (q (q (q (q (q (w 0xbf60a482ba8323 0x64230ec45b07b5 0x13a20c8c56f0bee 0x25ea28cc4970a32) (w 0xfa230fc70510c6 0x188a1f4c5a50ba6 0x11c18a45d388f6 0x6ca311c3450682)) (q (w 0x10ec24b849d064e 0x279618b861a8367 0x1ffc4fb844913da 0x144040863c93fb) (w 0x233c1a9811f0096 0xbfc17383ff0802 0x21cc01d85db060a 0xf3c1d089ed08d6))) (q (q (w 0xb6c205836b06ee 0xabc42884008103 0x27ac167818493ff 0x236c45049eb8e22) (w 0x8dc21c84351143 0x20b2500c4ed09d2 0x13bc258843910f6 0x1c1438088f109da)) (q (w 0xe84257880a90f7 0x175c2ed88790ff6 0x277623c89dc9407 0xf74019837b13a1) (w 0x1c5427f871d08f2 0x119a019c7190a0a 0x281e1e58a05934a 0xffc2ed87fb13e2)))) (q (q (q (w 0x238423c89dd0066 0x141c38184ff0e3a 0xce38c85050e2a 0x47c38288630825) (w 0x25ea4f8c4051012 0x1c742e48a098902 0x1726282871509fe 0x282e07d831907b5)) (q (w 0x141c38185c91401 0xf6c22f827a941b 0x32c14b80fd0a5a 0x1c74506870110f6) (w 0x141438a8a0b09fe 0x16d243dc5070e06 0x283e3118a0d93e6 0xe841d289ef06e2))) (q (q (w 0x21e43fd887b05b6 0x176c2a3858d116e 0xf744f885e30bae 0x1c7428286cd0e0e) (w 0xd44283870309fe 0x8dc45082329423 0x32c257870109da 0xb6c4d183a1016a)) (q (w 0x141c3818a0b10f6 0x16342a385050e2a 0x1fec2eb88790bc6 0x10c243dc3ff0bb6) (w 0x125c13d843908ba 0x269a450c46d0a4a 0x119c28287150a0e 0x1c0c27f871d1142))))) (q (q (q (q (w 0x1c6428287150a0e 0x8c431880dc934f 0x12bc38084ed046e 0x268c1d080b50196) (w 0x269c16d8301060a 0x222c1f983cb079a 0x237c3fd887b07d6 0x175c2ee85db10f2)) (q (w 0x1c6c3888a1107fe 0x13fc38e88e10e16 0x1c5c1a886ad0e32 0x11d419543058066) (w 0x3bc29c83e500b6 0x13b444b855b049a 0xdb42998003030e 0xcfc02184af06e2))) (q (q (w 0x237c3fd811d0746 0x17642ed854710f2 0xb8c2f185d70bba 0x253c4c1840505ba) (w 0xd4428380bf025a 0x101c0ff84b68007 0x28040d2846b04fe 0x32c16d87010b92)) (q (w 0x18343fd83a30742 0x27c42eb85db10f2 0xdac1e483d507ae 0xd440018665060a) (w 0x1c1c38780330e2e 0x2384385871b0d9a 0x141c38184ff0e3a 0x1ab438c85050e2a)))) (q (q (q (w 0xb3c1e589d08007 0x1c5c23c845308c6 0x103c388834906a2 0x118c18889708067) (w 0x27c202dc47905be 0x1c5c50183ff07ba 0x103c170803300b6 0x1c6c35680030e26)) (q (w 0x13fc38e88e10e16 0x141438a85070e06 0x15e40b840038e32 0x16e25783a28067) (w 0x11ac01d81a513f5 0x186a0c3c40b13da 0x61c18b831913f6 0x27ac28183770e06))) (q (q (w 0x61e4fe89f90e3a 0xec0dd82cd0921 0x93620589ed08d6 0xc0c389eb07aa) (w 0xcae1738436860b 0xcaa19fc4390ffd 0x824467832b82f2 0x272438243eb8816)) (q (w 0x1014404811f024e 0x1fa416d894888a7 0x175c2ed88b70ff6 0x2541ed831108a6) (w 0x102c2638351013e 0xc6402a83da88a7 0x114c10683eb12d2 0x1ab42058185098e))))))) (q (q (q (q (q (q (w 0x125c16d833e87d7 0x177443c88df0742 0x20f4344433f8bae 0x202408f81270e0a) (w 0x69c025833f080a 0x27b4235846d0902 0xfac1b583d507ae 0x12e1a8840b0d5a)) (q (w 0x10dc310816d12d5 0x1c0417380cb1292 0x250c50581ff1056 0xfae2058185098e) (w 0x27b4236833f13e1 0x1ab41f5836b07aa 0x1c5c18283510096 0x2384385871b030e))) (q (q (w 0x27dc126404b8006 0x27ac1e7808113da 0x61e1ee88e10e16 0xc0e21b83030865) (w 0x130428f83cb13d9 0xd4441743058816 0x27f423684390e2e 0xf3c04089ed0ffe)) (q (w 0x12c1ee8187060a 0x12e00188e10e16 0x14b413f829b0351 0x20618d833107b2) (w 0x188405a85470231 0x8dc0bc84ed125e 0x38c07c8929119e 0x1314264808107b6)))) (q (q (q (w 0x61e356820713a6 0x129414b81db10d5 0xcb429681ff07ee 0xc6c1988081059a) (w 0x9c429543058d5a 0xdfc0c884c9098a 0x260c200834f0696 0x49c3fd85d71276)) (q (w 0x3f434485630ac2 0xc141ed80e301ee 0x1c3c0c387010196 0x140438e84210e0e) (w 0x1ab438a85090e06 0x1c2c47080030096 0x25ea0c8c4930e36 0x16413d83058536))) (q (q (w 0x1c740c880fb07b6 0x1c5428487030a02 0x26e44b841918096 0xb3419884bb07ee) (w 0xc4418d8081127a 0x1ab4470870b0e22 0x260a040c71706a2 0xf6c07180f7132a)) (q (w 0x61c38080cb0102 0x142438185010e3a 0xc02586ad0e2a 0xd4438d870b11c2) (w 0x21a2040c1910e2e 0x2cc38288f1021a 0x81c140829d052e 0x9fc13d84c909ae))))) (q (q (q (q (w 0xf6c02c804d127a 0x644040800b01f6 0x238438d87110d5a 0x1c0c280871d0006) (w 0x13602587150a12 0x1c1447881331385 0x43614b827a8103 0x61e103830504f1)) (q (w 0x64629584bd04f1 0x32c1d18081052e 0xf5c35681870e02 0x1c2c38d804d06d6) (w 0x140438e800311c2 0x12c38a85090e06 0x13142918278809b 0x1b429d8032860b))) (q (q (w 0x89407380e5048a 0x32c4c08221023a 0xc140ff82070e02 0x10042f185470b1a) (w 0x1c1c1e686ad024e 0x2384385871b0d9a 0x142438180030842 0x1341f9868907ba)) (q (w 0x12c38a85010e3a 0xc22025c04d0792 0x1c5c23c852d13b2 0xb2418a404d86a2) (w 0x46c04485b500d6 0x22dc43c89f301c6 0x175c06283db0a8e 0x10144a783110bc6)))) (q (q (q (w 0x4cc30f433f92e2 0x1ab4026833f023e 0x142438e8715030a 0x1b3438387030a06) (w 0xf3e38982e10956 0x13844e9804d067d 0x103422b8185059e 0x1c1c1038943098a)) (q (w 0x1c4c17084ab0d9a 0x2384001804b079e 0x1092026c6ad0e16 0x11cc203845b139e) (w 0x140438a8185059e 0x6a219fc7110e3a 0x9ec23c81bb00b2 0xcfc04082970a5a))) (q (q (w 0x13341a087170692 0x206407e83db0622 0x17442e6854710aa 0x13438080cb074a) (w 0x238438d83cf0d5a 0x12c38982e10006 0xe04405404d8e16 0x21e43fd80890742)) (q (w 0xffc2eb85db116e 0x9e219fc2e106a2 0xfe420883cf81ee 0x81c16682cf098a) (w 0x140c38a8703030a 0x275a1f5c71d0a02 0x7d44bd43f7850e 0xc240ed83f70e0a)))))) (q (q (q (q (q (w 0xfde284871508f2 0x100421c8901094d 0x20642ed8407084a 0x1734439834908e6) (w 0x6141d289a3059e 0x140438087150196 0x1c2c388871d07d6 0xe921f5c3dd11c2)) (q (w 0x81c43c87010196 0x1c0c20083050bae 0xfcc34483f7024e 0xf3435683eb1116) (w 0x1341ee833f0e2e 0x1c6c36687070e22 0xb8400184ab11c2 0x136385804b0e26))) (q (q (w 0x1a2435683e70bbd 0x2754202430581ee 0x249421282df0872 0x9fc261840708ba) (w 0x1c4c38d820709c2 0x23c421c89e887d7 0xd4c27684e90c7a 0x1004202850f0692)) (q (w 0x21e430b88730bb6 0x25ec23e82de87ef 0x140438a871b07ee 0x146419f42df8d5a) (w 0xb7c38b83510876 0x1c0c18286ad07d6 0x1c7428085030e2a 0x12ac38d86cd0e0e)))) (q (q (q (w 0x237c40c800306ea 0x185c43985db0b9a 0x1341b583a110f2 0x12c38982e111c2) (w 0x208448242df8e16 0x26b424b430588f2 0x24941a8843b080e 0xc1638983050e2e)) (q (w 0x64414b81870101 0xc1438a85090e06 0xb7c1ea83d70d5a 0x237c40c80030e36) (w 0x1341b583a10b9a 0x12c38982e111c2 0xe02683c90e16 0x462025c21104fd))) (q (q (w 0xc2c41c404d90ae 0x3cc13d4081860e 0x61e05680a481e7 0x9ea16fc7ff0e25) (w 0xcfe14983058336 0xfae1a68471092d 0x20e21fbc207045d 0x24405944538892)) (q (w 0xaba048c0df01c2 0xc38640df8c0a 0xfc41f682d88007 0x11ac19b89b481c3) (w 0x16c444b43ed88c6 0xc7c22ec62308b7 0xd4426683af05c2 0x113441c43838706))))) (q (q (q (q (w 0x11d61a483510e2e 0xada25bc5f90889 0x7e4252451984ae 0x16c624285268ab7) (w 0xe9a2e4c2130469 0xb622efc371018a 0xeac1ff45f9889a 0xc044cc460587be)) (q (w 0xefc16c460d8862 0x96c15e43bf8782 0xe4c19987ea8c3f 0x1204471852c8c7b) (w 0x1fae12d84fc8e37 0x12da410c289055d 0x125c24d82f90316 0x12de18b895e8317))) (q (q (w 0x20f6240829b0a59 0x147c503486b92f6 0x21ac445844b09ee 0x1c5243dc0030e22) (w 0x233e38e870310d6 0x9dc13d809f0421 0x141c28288ce91c3 0x1c5a467c71909fe)) (q (w 0x23c621c844d092e 0x13dc28f89a508d1 0x16d4311832111e2 0xc44035806d0a7a) (w 0xb841a083450bbe 0x21ec38986cd0e0e 0x237c2eb8879116e 0x1a2409384030bba)))) (q (q (q (w 0x1c44445847507e6 0x1c2c1ee80030e2a 0x1c3443d840f119e 0x1c5428387030d5a) (w 0x1c6427f871d0a0a 0x177e0cd846688d3 0x3f438988a1140d 0x26c42a388df05c2)) (q (w 0x1c2c2f185dd017e 0xf041ff87170cca 0x222c23a80810602 0x11a41d4886b07ba) (w 0x141438e87030e2a 0x1c3435684ff0a0e 0x3f638c80030e22 0x14b2234c53d0b69))) (q (q (w 0x21ee240886b854a 0x1832450c2a512f5 0x279412648cf8816 0xddc26348f18896) (w 0x1c4401d89a8924b 0x24f60e1852a9253 0x1c124a4c9370805 0x25ec34482a1027a)) (q (w 0xa044ae48a19142 0x257e05e811892bb 0x267c1a8846d105d 0xc2c223888b0e2e) (w 0x25a61d487110872 0x9e2408c0cf1021 0x140438a496b840e 0x173440c88f4932b))))))))) (q (q (q (q (q (q (q (q (w 0x27b438982e10742 0xec30d836b062e 0x10e41858995030a 0x23d638580fd0752) (w 0xf0433289b10d59 0x116a4d2c3a9030a 0xc7c289862312c6 0x176c26683ff0c0a)) (q (w 0x1734439885511be 0xd444d2836b0742 0xea438687070e1e 0x233c38982e108ae) (w 0x1c2c07e800311ea 0x199405f86ac934b 0xdac0c289a78782 0x26b61d483a1074a))) (q (q (w 0x26d6250847d12f5 0x61607e8185060e 0x25ec356890112a9 0x25561d48711080a) (w 0xe3c4aa83491369 0x26b443985db030a 0x1c4c17089a50e2e 0x3f43868003119e)) (q (w 0x26320c2c8f50e16 0x4cc4808705053e 0x22247ac97b0d5a 0x6144ca46058c0a) (w 0xb2431141858e3a 0x21e44f980890b6a 0x268c2eb80b9116e 0x28244cf40b987fe)))) (q (q (q (w 0x1c4c17080b907ba 0xc2c23a8665119e 0x115c38589290782 0x1c3425586cd0e0e) (w 0x3f40c280030752 0x88406586ac8173 0x8dc0ff82070e02 0x267c245897a88eb)) (q (w 0x269c388888b05b2 0x13141b5838f0746 0x175c2c6887908ea 0x1c2c26983a90bc6) (w 0x1284243897a8917 0xffc1a483510e2e 0x13e428487030916 0x134c1d4870d12d2))) (q (q (w 0x1c5400180fd030a 0x70c4bd448b8172 0x233e1ee899f0a56 0x3f40c284d30916) (w 0x1fa438b448b8006 0xb6422c899f090a 0x10e418584251116 0x1424381847509f2)) (q (w 0x17342c688551032 0xdac1c783a10ba2 0x103417084c10986 0x1c54385848b0e26) (w 0xea40c284d30172 0x1c3400180fd0e22 0x61619984a48173 0xb7e16d82e105bd))))) (q (q (q (q (w 0xbb42d983af0b49 0x1c3c22b82df0c46 0xbb222cc4ab0e0e 0x12ac16f845907f6) (w 0xe841b78a0c87f7 0x22dc43c82ed0c46 0x268c41785d708e2 0x1c54366870707fe)) (q (w 0x4cc037445986a2 0x100c2a5801d0286 0x1fb442785e90852 0x3d42ff860902ae) (w 0x11c22e847107d6 0x1c1c38784cd068a 0x11641d583af06a2 0x16840ab406f85c2))) (q (q (w 0x17bc2ff842507d6 0x147207ac5bb116e 0x100c264811f1396 0x96c427862d09f6) (w 0xfac38286090c02 0x3d422e806f08e2 0xebc1d583b30cca 0x23c438982e108b2)) (q (w 0x1c1c387849306a2 0x1c2c21c871d0956 0xc5c502406f8e2a 0xee226861b0076) (w 0x21e442783830c09 0x125c2ff8609116e 0x1bc389851305c2 0xec38b88f106a2)))) (q (q (q (w 0x1c1c38784390e16 0x140438a84ab0d9a 0xee38e85030e06 0xb241b784690629) (w 0x2241d080470036 0x22dc43c87e9068a 0xd441ff89a30bae 0x1be02f807e8037)) (q (w 0x25ec4648037028a 0x76c12d87050fce 0x13dc264851d09fa 0x176446f862d0936) (w 0x1ab201bc71d0bba 0xdc201407f8266 0xc74238807f0c36 0x1c3c1a2845d00c6))) (q (q (w 0x1c141d583af06a2 0x6c1d986650fd6 0x1c1c36684ab05be 0x1c7428087150e16) (w 0x3f405c870d0076 0x1fc20140378006 0x1c1401b88550bba 0x6c1d986650fd6)) (q (w 0x12ac366870706a2 0x140438a870b05be 0x1c3405c803b0e3a 0x9da00dc0fd0006) (w 0x119425184bb037a 0x13dc4bd847d0336 0x140438a801b0e2e 0xec38e85030e06)))))) (q (q (q (q (q (w 0xc07e870d0172 0x258c12687128037 0x237c3f4845d0622 0x1c54383870f10aa) (w 0x1c0201bc3510926 0x14fc11b823907ee 0x10ac0ef82af02da 0x62c0ab8705087e)) (q (w 0x17a43f584970936 0x16a433285ef0bfe 0xff42dd88b70b56 0xbb41fd83af0766) (w 0xd4401b85990b9a 0x138c36687070e1e 0x145c28187030956 0xb7c1f183df0a26))) (q (q (w 0x140438a801b0e16 0x1c3405c803b0e3a 0x101201bc0fd0006 0xbb443985db11ea) (w 0x1fac2ce89da80ff 0xff422e86650b82 0xd2403f83af0766 0x1c5c27e8237136a)) (q (w 0x1a2438582df006e 0x145c1f383df07c6 0x140438a803b0036 0x12ac383870f0e3a) (w 0x2e4386800301fa 0x228415789ae8037 0x11b42ce85290502 0x8dc1ff882f0bc6)))) (q (q (q (w 0x228442982ae806f 0x252201dc2370502 0x11b43448497027a 0xec295852907e6) (w 0xecc332825b0e0a 0x1c341a8870b006e 0x134c27b843909f6 0xc00d80fd0172)) (q (w 0xee2438528806f 0x1c0a03fc97b1142 0x103428484c308ea 0x1634494870b0e2a) (w 0x113422384fb0bc6 0x3f405c84d309ee 0x267a07ac0030036 0xdd444582d9090a))) (q (q (w 0x100c4ee840d0982 0x111c226807f01ea 0x1c3438880370e2e 0x2e400d84d309ee) (w 0x134c467800301fa 0xe00180fd0036 0x14e200dc293056d 0xb6201bc1570b3e)) (q (w 0x6ec0d3407f88f6 0x11f40fb84a48173 0x3f61d989ba81eb 0x62e44584d905b1) (w 0x93608d80e70de5 0x100216fc9370935 0x78c29f42ed9006 0xa5c13b438383be))))) (q (q (q (q (w 0xfee259822087d7 0xae21fec0cb0239 0xcbc490443f8292 0x11a621c843488b3) (w 0x1302238c0fb12f9 0x24cc16c447589aa 0x9fa245c4790102 0xec420244b38416)) (q (w 0x133e267840489b3 0x1272289c2d30919 0x14761af8935126e 0x13da001c0030e11) (w 0x167e293854b8c7a 0x14a22d0c0bd1289 0xe5426f45a5837e 0xb7c49a45d989f2))) (q (q (w 0x102c4cd42df86be 0xb404e81588c03 0x18160cf827a813b 0x1cda304c3e70c55) (w 0x68413f461b84a6 0x18b6205846a8c57 0x27fa332c5030e3d 0x14f2344c3bd04a6)) (q (w 0xaba366c0eb01da 0x1b4a124c2830492 0x1bce396800f001a 0x742381c0f704f5) (w 0x24379470983de 0xe541c784c08de7 0x1c3603981d6871f 0x9ea387c1f103a9)))) (q (q (q (w 0x102c1c747118342 0x1c4e0f581d4871f 0x227a38ac90d0945 0x7c40eb4717817e) (w 0x11b418888ae8e3b 0x200e45c83428fcf 0xf161e282cf078d 0x1bda1e3c72d0de5)) (q (w 0x82c13c46f383e6 0x44404981148def 0x27b420589b68127 0x1b4c4158924905f) (w 0x9ec04f827690a7 0x22860de84a4913f 0x125a464c5d70801 0x16fc1a683410642))) (q (q (w 0xc863f685ff0be6 0x15221a6c13b0d05 0x10c421b843902da 0x23c60f588d4919f) (w 0x572196c32d06c9 0x83426348f58136 0x24360ba82329203 0xa0414482790e81)) (q (w 0x56c0ac81d89243 0x5ee0bd84369253 0x2e623580b908c5 0x1f0a499c3f30d29) (w 0x148c26f494991b2 0x258e0e1849092ab 0x25a6014802b086d 0x1fa4bec4470865))))))) (q (q (q (q (q (q (w 0x1134250407f91ba 0x9bc1e4852a931b 0x28c10683d508d6 0x265626984c30982) (w 0x266e232833108d5 0x1ac44d2c3551355 0x12724d3c73f0c82 0x68400149ab86aa)) (q (w 0x200e4018404935b 0x32c1d149af86a2 0x26de1488696936b 0x1d6c35981310c85) (w 0x1adc07486929373 0x3a435049bb8e7e 0x1ec24e4c74d0d8a 0x273e3a189cb8a06))) (q (q (w 0x18924e8c3e70801 0x118c235819b083a 0x130405183d5041a 0x11f423249d38986) (w 0x275e065894493ab 0xd1a4ecc3510685 0x276e3c587cb05c2 0x266c232896304f5)) (q (w 0x13342a085ba92c7 0x14ec2be44cd85c2 0x195c0f687668a83 0x3400485d493bb) (w 0x79c00449e58f7e 0x27ae0f3862493d3 0x34004815b03a1 0x27c6006800902b2)))) (q (q (q (w 0x1d1c00680090dad 0x74402789bc93ef 0x3c4fb49bd83aa 0x27e644f89bc93ef) (w 0x9ea4f8c00f13e1 0x27ee0c989f993f2 0x16ba4fec6bf13e2 0x3c35f8009001a)) (q (w 0xe5c26e49ff8d7e 0x3c36d4a018a52 0x64c0cf80091407 0x345014a058ebe) (w 0x8d2501c75f0012 0x1382503c173019e 0x123a504c4c30722 0xcd625184a7066a))) (q (q (w 0x9e2176c2ed09d9 0xba2247c27f036e 0x102c21b4a0d8606 0x1d8417087589423) (w 0x285620584329427 0xa6c2408a011079 0x285e16d84369403 0x137250cc29b11c1)) (q (w 0x24f429349119222 0x7640cb881a927b 0x287624388f09437 0x65c50fc48108c9) (w 0x64c487827a9443 0x136e48884da9447 0x24461a9835f0f15 0x128a512c17303b1))))) (q (q (q (q (w 0x24643c64a2788f2 0x28a626985289233 0x11aa515c3370919 0x106c4cc4a2d8342) (w 0x14aa517c41905a2 0xb7a515c5291456 0x75a16fc3bd027e 0x27fa518c96902ee)) (q (w 0x1c40ac4a338326 0x28cc0ea81d100e6 0x9c01681d69467 0x28de0dd89fe946b) (w 0x8bc51cca3511e9 0x7ac4ff4a3b8466 0x28fe445852c947b 0x140c361819b0d61))) (q (q (w 0x6fc4fe4a418a02 0x65c4ea49fd8386 0x824007840f1487 0x13ec1858450948b) (w 0xb3c4d0445189f2 0x114622884df072a 0xd9e1b382cd06d1 0xda60dd81bf03a1)) (q (w 0xd024d0c3510805 0x1c0a440c3a11102 0x10b40e84703853a 0x128c0db89d5148f) (w 0x292e28286c69493 0x14aa526c5070d8d 0x11e42944a4f9116 0x294e1b182d894a3)))) (q (q (q (w 0x1ffa52ac1970d59 0x1ab2180c30b0602 0x27fa52bc46b0346 0xc642d74a5594aa) (w 0x12044ff4a5986ee 0xb9c52c847314b7 0x295423286bf059e 0x1c1744a5d8816)) (q (w 0x26644ea845494bf 0xc6452f85af0c2a 0x102c52a8a5d08ca 0x295e2058a5714bb) (w 0x27b40dd861505d1 0x18562058a5d08d6 0x11cc04f851f07b5 0x297e1bb84c1098e))) (q (q (w 0x16ba355c3b70d55 0xb3c1738a5714be 0x1afc52e89ed0c2a 0x28dc23546158816) (w 0x102c1738a5913da 0x266c51b89ec94af 0x295c2e7c2d90b9e 0x185426a840b0d7e)) (q (w 0x135435f85ce946f 0x1ac22e7c40b0c2a 0x173c173882b0a06 0x1b2c2058a37098e) (w 0x286c1ea80b885cf 0x274a05cc40b0982 0xc44ff80b9040e 0x130c05185af12d2)))))) (q (q (q (q (q (w 0xc620582e70982 0x27fc24088371169 0x75435640b989a6 0x67423281bf11f2) (w 0x102c30a80b90062 0xf74296403193fe 0x295452d84648173 0x27f410642e78816)) (q (w 0x130c2e7c6ad02ea 0x10dc22a82cf09c2 0x266c24880310ffe 0x102c52a846505ce) (w 0xb642e783908c2b 0x1afc24886150896 0x119401884370ffe 0xb9c2058a551336))) (q (q (w 0x173e4ea89fe85cf 0xb9e2058a5505ce 0x173e2058a550b9d 0x180616784d50c01) (w 0x1804239844b05b1 0x28c26089ff0902 0x119401887ff0d7e 0xb9c2058a551336)) (q (w 0x120427042e78b9e 0xe4416c844b13fe 0x11944cd82e70986 0x102c01887ff14aa) (w 0x140c36540318d7e 0xa9429842e78d62 0xedc33443f587ea 0x95c27e45318ea2)))) (q (q (q (w 0xec41db86728b9f 0x19fc1d987ae8c03 0xef433846158c02 0x28c10946ad8f26) (w 0x1ab43d04837897a 0xecc3bf46158c2a 0xecc33c49fd8cde 0xecc3d64a378f52)) (q (w 0xa8415b4a558cfa 0x1440e84a5783ce 0x8bc04d821280a3 0xec43b442138466) (w 0x20c60d1883094b3 0x182028c05103ad 0xc436340618672 0x13e41ca807e8063))) (q (q (w 0x257a03fc4fd066a 0xf0c27b43358242 0xb4420f82d70836 0x18dc0a186ba85af) (w 0x4f442d43399052 0xe5c4aa4829850e 0xce619c89b890b7 0x203a300c6010d59)) (q (w 0x3c31246ad89ae 0x203e0b48a1c8c4b 0x11ca389c1970e25 0xecc4d8447391a2) (w 0xfd60b483f492ab 0x1a22478c16911e1 0x6ec24646898282 0x1ec409386a692bf))))) (q (q (q (q (w 0x26e63a389f69363 0x265e3ff840b132d 0x196a0b7c02302dd 0x1a4a4fbc79106a6) (w 0x6aa50ec63506a6 0x296e0e880510376 0x297620d841d0945 0x297e3c882e10fa1)) (q (w 0x59a530c17511a9 0x298e1048a03032a 0x1152532c0551379 0x22fa181c4330606) (w 0x10ec3f2443385b6 0x1640d344558fa2 0x1e0202cc46508c6 0x12420d3c64b06aa))) (q (q (w 0x24a2248c4651336 0x27a4006899b801e 0x3c2f34a6783ce 0x29a63e18009001a) (w 0x27e221bca0d086d 0x65c0e84a0d8342 0x29b614989f094d7 0x9e2537c09904f1)) (q (w 0x121c296462f8c5e 0x121c26d803a94e3 0x29d60dd827694e7 0x57a53bc1a108c9) (w 0x1064004800d001e 0x29ee0ba830294f3 0x3453ec00f02b1 0x2a060f3801a94ff)))) (q (q (q (w 0x2a0e07380e50a79 0x189205dc0bb0a79 0x2a1613f827b0532 0x9da543c07303b1) (w 0xb41184a89840e 0x8c2545c20707ee 0x136c2944a8d8c4a 0x136c28984dc89b7)) (q (w 0x9c11944dd9456 0x13c48745138052 0x142547c27704fe 0x6fc26d4a91837a) (w 0x6fc2324a9389ba 0x5d41174a958922 0x173e2ec85ce952f 0x1ada2ecc0f91379))) (q (q (w 0xb840444a9985c2 0xedc06085488113 0x8041104549848e 0x3400786629537) (w 0x19d633a80090cea 0x3c00680090bf9 0x64c44f4a9d8f72 0x3c004815a953f)) (q (w 0x2a8e53c8a089543 0x243704aa584ae 0x2a9e3c2800f001a 0x25ea554c8b10005) (w 0x240ac815b0e12 0x2524384c00f001a 0x2aa655482a109c6 0x1c22555c4d309f1)))))))) (q (q (q (q (q (q (q (w 0x14a2384c41d090e 0x29744f84aad852e 0xea4bdc97b03de 0x7d455484a309e6) (w 0x7d6384897b0542 0x1c2628385050e95 0x25ee06580bd0ce1 0x34007800910bd)) (q (w 0x1ac405f87409553 0x2fc3934aaf8cd2 0x192a4bdc97b0cce 0x42094c129025a) (w 0x1e945544011801a 0x2ac62c385ba9553 0x3400780090b6d 0x3c4f247b58f6a))) (q (q (w 0x2ace065822293cb 0x226219ac0e90669 0x13ac41684270992 0x22663fd85870bde) (w 0x2a2250fc19b143d 0x4ac1574ab58336 0x32c3c94ab7847e 0x160c3094ab98d76)) (q (w 0x107c20d84f68b07 0x2af60f682ba9577 0x2afe13b822703a1 0xaea560c2070989) (w 0xb841a24ac383e6 0x156e23c855a958b 0x277a563c17506d1 0x68438149df84a6)))) (q (q (q (w 0x141c14280369593 0x6ce0d98402806f 0xeec2d58acb86ae 0x2b2c2d44acd8772) (w 0xeec25681570bd2 0x213c27784eb0772 0x16642cd87fb11be 0xa0c21d82af0b2e)) (q (w 0xe0c30944ad8496 0x13ac1dc821b0886 0x1b922f4c2af09de 0xeec4c5461383d2) (w 0x8601081709317 0x1dfa547c19f151d 0x5bc2134acb86a2 0x7520b7c43b12fe))) (q (q (w 0x15ec56644278346 0x237c427816f09de 0x16642cd87ed0ff6 0x25fe21d85930b2e) (w 0x14e43f6857502dd 0xabc2f482830c2e 0x10ec0f181df12fe 0x17fc56684048507)) (q (w 0x5bc2f987ed109e 0x92c1c185390aea 0xa0e0f181df0506 0x10da2f4c07111a5) (w 0xf9c34a45ff92d2 0x25fe22384f891a7 0x119a566c1eb0dc9 0x26aa567c47b062e))))) (q (q (q (q (w 0x140c3a04ad183ca 0x2b560b6822495a7 0xaec56bc29f0dc9 0x18c0eb4ad9828e) (w 0x2b760b681d095b7 0x2b6456fc1e70dc9 0x18c0b681ce95b3 0x1a5456c867095c3)) (q (w 0x2ada571c127025a 0x19c44bd823f1212 0x63c0e949098e4e 0x74e0f682fc831f) (w 0x1e8c17ec2a50dc9 0x100c23680b895cb 0x166c46f884f0936 0xcdc1df40b98b32))) (q (q (w 0x134c27d8a290a56 0x2e41598237110e 0x13244744ae786be 0x128c3d0888711d3) (w 0x1e6a574c99f0a4e 0x2bb623c8aeb8a12 0x14b2577cad315c9 0x1e8c3a08aed95da)) (q (w 0x2b4c3d183f315a6 0x7945734af195de 0x19245778af10f3a 0x1d643cb81450f26) (w 0x1e4a573cad30f46 0x6fc3724af186be 0xbf41f98af38a5a 0x26f257acad30f46)))) (q (q (q (w 0x6ec0e281110126 0x2b4c3d1852d0dca 0x2b9c57a8aef07e6 0xa9a049cad30f46) (w 0xe1c4724ae7837a 0x30c063803d06b6 0x46c05c83571156 0x1e543b7879312b6)) (q (w 0x42c2c985610dc6 0x16542af80e90212 0xf61ee82870562 0x2bca084c09315cd) (w 0x424566879d007a 0x2b4c3d1872703b6 0x1ae404986950eb2 0xc24445403d8e82))) (q (q (w 0xa9a1abc5250213 0x1e8c293835b8386 0x6cc3cc438795a6 0x237c42788b51596) (w 0xee42cc859b0f36 0xabc0db85090776 0x1e8444382a710d2 0x1dbc26484d30a42)) (q (w 0xa1c56987a30f2a 0x1e4c3ac87410d2a 0x1e6c23c81088367 0xee63cb8aed0a12) (w 0x14243cd84810dc9 0xf2426243bb8a5a 0x100a292c3bb0a43 0xabc2cd884f1596)))))) (q (q (q (q (q (w 0x1e4c29284d3110e 0x1a5414383bb07ba 0xee61dc879d0eb2 0xefc23c81851209) (w 0x22cc22384fb081a 0x8dc4438aab09a6 0x243c15341858f2e 0x164c2b0811b00c6)) (q (w 0x2b4c3d18185055e 0x1d0434a80e9050e 0x14841c341858eb2 0x24c0c2879d0366) (w 0xf41dc803d0d72 0x2b4c3d187410126 0x188413386dc807b 0x132426987a111d6))) (q (q (w 0x24e3c986710e4e 0x6162b0826b0231 0x25ec15785931212 0x1c9c338823f0d72) (w 0x158c13389268367 0x8fc0d982690232 0x19c435c897b0e4e 0xf63a08759007a)) (q (w 0x14e20d9c5070f3d 0x6cc3a043878aea 0x149624386e48773 0x149e3a0803d0365) (w 0x15d63d18ae50775 0x42c083838b0155 0x15f40a98163035e 0x114299853b0a9e)))) (q (q (q (w 0x256c08d80c3018e 0x1a54074826d0a12 0x15842c7855f0aea 0x1dbc15885930b2a) (w 0x1ae43ac87270dc6 0x1160ff81db01a6 0x117c4ec8ae90f39 0x75c0e8879300c6)) (q (w 0x27c1ed877f0622 0x20b40b6820d0146 0x219c45b87fb0f36 0xabc2c985970a12) (w 0x1c9c3a087a1110e 0x2b4c3d181ff0eb2 0x134c17e852a8157 0x1143d183b90156))) (q (q (w 0x2ae3a08ad30a4e 0x9b4031816d031d 0x219c2c7811b105a 0x221c15785930ac2) (w 0x3a43ac87270f42 0x267c1ad852a820f 0x1a540d9810709a6 0x7fc35c87a30156)) (q (w 0x1d045698527008a 0x5140e28060808b 0x27c04a810f0226 0x12ec41b89010016) (w 0x1a54107852b0a5a 0x149c0228281050e 0x1d6456987a30e82 0x80401e879e808b))))) (q (q (q (q (w 0xf6393874103fe 0x1ae44bd823f1215 0x14aa030c6710e4e 0x1ae44bd87a30126) (w 0xa043938671047e 0xf4022875900c2 0x1d040d9874115a6 0x30c0638540808b)) (q (w 0x6bc020895b02a6 0x157c136810b0a12 0x164c2ca85610b1e 0xfbc1df404181d2) (w 0x1e5c030c4d309f6 0xabc11b88870366 0xfcc34a80410eb2 0x1ae439386e30ede))) (q (q (w 0xa1c499404187ba 0x242a020c7590082 0x8fc1f98695050e 0x114020867112f6) (w 0x1e8c3938741007a 0xf635c875915a6 0x1ae401e81330f25 0x134c295403d8eb2)) (q (w 0x2b4c1dd87a28083 0xd4440240458e82 0x151c19a89328127 0x19c430a84010bc6) (w 0x2ae3c983dd0e4e 0x30e2438309147d 0xa8437240c78f2e 0x114085c7a3020f)))) (q (q (q (w 0x1dfa022cad3007a 0x17c2087c0e90be2 0x100c2f1877f0a8e 0x1b94063879d06be) (w 0x41c15d814b0c92 0x2ac56c869501d2 0x11456f83dd15c6 0x1d0456987a3007a)) (q (w 0x42a055c6b90f26 0x1a52063c03d15a6 0x178c2a383f3021e 0x7b4324835f0806) (w 0x2b8c0fa879d07ba 0x132083c6b90f26 0xfcc34a80e91596 0x31c15b825b12f6))) (q (q (w 0x1d043c98ae3020e 0xf405581f50f3a 0x1e8c02286b907ba 0x112c27e403d95a6) (w 0x237419b82d8808b 0xf438540ab894a 0x31e2058994807b 0x832083c6110885)) (q (w 0x11e4252410b8146 0x54e4bd86b8821f 0x832055c3930155 0x1e8a0b1c4c106ee) (w 0x102c21b418f95a6 0x80627f879e835f 0x119a107c19708cd 0x17e2136c1b5037e))))))) (q (q (q (q (q (q (w 0xcd625284a70912 0xcd41adc36114a5 0xd7e28187a2866b 0x243411780511471) (w 0x29840e8436182ea 0x11e437281eb032e 0xf43a08aeb0f2e 0x117e0288a3a8777)) (q (w 0xeee0c783bb0f39 0x213c20183dd1279 0x1a5414382af0b36 0xc24279834907ea) (w 0x2b3429284a3094a 0xfd63a082370dca 0x228c20785d30315 0x8c405a89830752))) (q (q (w 0x213434a8a4501d2 0x28ec51f817305fa 0x43c41883090692 0x1e5c23c8acd06c2) (w 0xbf61fa803d0e82 0x2baa1facaeb0e81 0x1ae43ce874105fa 0x63c3ac87930776)) (q (w 0xeee20581b285fb 0x5ba244c0cd1099 0xa142b580370aee 0xacc15882510496) (w 0x12743f6860b0b3a 0x1b8c3ca8acb09ce 0x115c01e821d0e82 0x12b41c140378876)))) (q (q (q (w 0x2b2c14181570bd6 0x1dbc3cc80370a0e 0x8743a086e30f2a 0xde22b87a1007a) (w 0x1d0401b83bb14f5 0x124c01e870b0f26 0x63c3ac83f50a1a 0x267a01bc70b05fa)) (q (w 0x12040cb84670796 0xacc1a880b882df 0x7440ed81bd0efe 0x11940b7840f02ea) (w 0x8dc3728481032e 0xc2c36740b9807a 0x1d040d988a31556 0x1b92141c0b90926))) (q (q (w 0xa0c0ba821302de 0xfd401e87930172 0x1d6438582fd006e 0xf742954037831e) (w 0x5b421440b98502 0x13bc1c2844282df 0xd8c253418f89d6 0x4cc35c42138892)) (q (w 0x1d643c980370507 0xbf61048924806f 0x128a1b1c05304d9 0x2b0c372407f80fe) (w 0x1f921c2c03715ae 0xaba1ddc7d70a02 0x160410144ad8482 0x1ce4280873089cf))))) (q (q (q (q (w 0x1496287886889d7 0x185c157851b09d9 0x149e0b9845e8a37 0x211a079c19f01e5) (w 0x56411a454180c6 0x18940078009001a 0xec41a9878e8a9f 0xa2afc4010806)) (q (w 0x1c436945759446 0x14dc2ac80ee8afb 0x70c0dd827a8a6f 0x16060c980028ab3) (w 0x1ea22c7c4ff0fc1 0x15742e345958a02 0x3be046837301de 0x157615f82c3074d))) (q (q (w 0x18c0b681d70005 0x22c273459983b6 0x78415944e782aa 0x9da2fcc23d0bd7) (w 0x21f44c046d38b02 0x120c23347958196 0x140427f87d4905b 0x21f611c8538906f)) (q (w 0x22ae14089ad04f5 0x274a46ec1a1150d 0x1892475c4bd097e 0x240c00145758aea) (w 0x24960b685689213 0x249e0e181bd1075 0x253a499c9ad04fd 0xb7616e83af069e)))) (q (q (q (w 0x274e2b1858715a9 0x10d251cc06307f9 0xec432c48bd917a 0x13622afc55f0802) (w 0x136250ec6a5143a 0x28741f387e513ee 0xd4432a455f8abe 0x882488c9110c8e)) (q (w 0x14143ec40af815e 0x163c3f24a1d8fc6 0x8fc060890a8b1f 0xe4c18583c29477) (w 0x752522c4fb09f2 0x2a1e0c98a5383d2 0x186e477861b0ccd 0x23be477891f0cd5))) (q (q (w 0x247e4bd80c10cbd 0x2a82127c24f02c9 0x29e44594acb801a 0x2b5e14d8aa895a7) (w 0x189256fc28f02c9 0x85c2734ae383ee 0x29d614d8a7495cb 0x9ea573c8d10f7d)) (q (w 0xa6c0dd893d079a 0x28e05183da95d3 0x2bae3c485050f19 0x9e2317c62f04ed) (w 0x2bbe2968aed879a 0x1414579c7bf13c9 0x29e4565846495eb 0xc1614d830495ef)))))) (q (q (q (q (w 0x18fa538c29b14e1 0x159257cc6590482 0x14143ed46fb8df6 0x2bf60ac822e95f7) (w 0x1ee257fc009001a 0x24dc4c24b018a0a 0xe6431849379342 0x1a8414887de8c63)) (q (w 0x1894565827e930b 0x7dc0848a709607 0xf842d54109890e 0x10542744b0587ca) (w 0x18945694417882e 0x2c1e22384fc95a7 0x2b2a584c48114f1 0x2bda53ac27714ea))) (q (q (w 0x2c2e23c810f03ee 0x119228bc5170a49 0x1b82292c5590336 0x422acc0fb01f2) (w 0x2c0a008c009001e 0xa040e34b038536 0x1f7c281874c838f 0x2c3e283878c961b)) (q (w 0x2bfa413c09f104d 0x57457e4aff8c4a 0x22dc43c808895fb 0x1f7c28087d28113) (w 0x9041d884ee9623 0x2c5614c89fe9627 0x11be3c4846f0f15 0x2c5e39282410f1d)))) (q (q (w 0x178258cc2a51371 0x2c6e0068009001e 0x2c76260810b0985 0xf6a58fc1c308c9) (w 0x285a590c31107ba 0xdb44724a1782da 0x2c961e5852c9647 0x1a3a593c3d904fd)) (q (w 0x141c39d4b29824e 0x2cb6281873a9657 0x2a72597c1b51595 0x1f52598c9b90a12) (w 0x1c26384874f0a12 0x1f563cf85050f35 0x599c2a114e5 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,174),(4,15302230151),(6,15302230155),(7,15302230163),(8,125355869470736),(13,869297544769175725),(16,1324114368224616471),(24,129208119345182),(25,1819510327235371014),(27,12886425686),(29,1139544862318100653),(30,12483739734),(32,1139547611231649980),(34,1121523315305423032),(37,8929066404872709161106),(38,29319845686869884500394006),(40,96768768655499),(43,129207784136843),(44,8707921672960638042284),(45,12618099930801560543254),(48,76473745663674071266033817),(55,53199119357155448965939336),(63,623997044324478273213512941740),(64,1139543212648243401),(68,68623707732133345900019043124610875426),(72,65289816507427531120648328),(73,299615645461932311582263738393),(78,116009685147786),(81,990902980709662867),(85,8892357585753643548848),(87,1589801458478759958),(92,139104596238397),(93,1012654900665982928595003260938),(97,9335137994164172882093),(99,9335174031210683621558),(111,96723400612527874823880736),(112,125359158263965),(119,34457485285851971472023562),(121,846779546028187787),(122,1085496716772614289),(126,12618009843415447429145),(131,14757953769650516557876),(132,9335137994164105748625),(133,116010960470195),(134,1139516821147566234),(135,1139543212648169648),(148,79167052046361),(169,100065759379479),(171,194621209395299),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(177,9003105606937009897651),(178,14905419600110310195234),(179,95117554827398),(181,16242262243),(183,1612380482799722566),(184,1324114368224616454),(189,8523413684433464967302),(190,126456052375686),(194,15237276345301798739990),(195,63475173277808086433841299),(197,9335174027361922941128),(199,931043344219167655751412285492),(200,76473524199153047258488986),(211,79172421288017),(212,1053937981860438154),(213,1053944578930204810),(215,1094503917570801798),(217,16241049659),(227,8707655931444491026493),(233,869298093920854161),(250,139104932995265),(256,16241369174),(257,11289920815357093109778),(262,102266796662930),(263,1062978718233125037),(264,133053122240658),(265,1085494517279621265),(292,11806208973589042167833),(294,8296213655892576140887563882962958),(295,1000285777286411091199117246489),(310,129206173704365),(321,53332085841953),(325,7084252354570109820987),(357,14794739153262386675778),(363,16711983256),(366,3579060206902842753046),(367,36574175493945280184918033),(370,12027736546106405347334),(371,16912957470),(374,36574286124867380446691360),(382,133605830877331),(384,1094503917571219657),(385,1117024664487215270),(386,1139539910891774106),(388,132506990485680),(394,1486246156249423882),(400,13245271208861257801798),(405,1040455772226904199),(406,114912589840528),(410,75264524628591469214933137),(412,12886081569),(415,1058452027854921882),(422,702614870398582801),(427,9335137994166387581104),(429,1085492868750647441),(431,16912138299),(432,1040432681274704047),(433,1058443230822129803),(435,16107839632),(436,130303873360038),(441,1522279351851835410),(444,134706416476306),(449,123616834470152191827386402),(450,837757502158413910),(451,10884029392041627942946),(455,1094503917571219669),(456,133605831123122),(476,16241868886),(477,138555110015096),(479,1121521666105114777),(482,16644776088),(483,12215222326),(487,103366643826845),(500,307039356319737415769300418588),(501,1139516821147631786),(502,9298240006267967611082),(506,15704997974),(507,1094477526137757862),(509,93696068076206599713513494),(510,10551929453568162258958),(516,106115422847100),(518,15705358563),(519,16242229475),(520,136355885326525),(521,139101174456492),(523,206716307021912),(531,1058442681200525451),(537,1044962119425318983),(539,127008760971398),(543,869298094524833937),(544,1139516820409286813),(545,13724936101522781667380),(546,13282196222757367775272),(551,136355549880550),(552,76171514204273412019093688),(553,9335137998015349522633),(554,9298276032309361516649),(556,1026942225639629000),(557,12212194982943049449538),(558,55497419007051623021921723318199173186),(559,828762948562706598),(564,127006881923177),(567,1080992561818869838),(568,1094503914618151051),(569,9298276039463033012434),(570,1121529913046376658),(571,3579082724901046706193),(580,6752197464743073595478),(581,9335137998015148269772),(582,1080994218401956012),(583,102816283992218),(584,9298240006267967209642),(598,11806461178467179749408),(601,1094477525197996179),(603,139103993348301),(614,279805884750272098667825020966),(615,36574286156395326617550880),(616,56826413437437686706446470),(620,12987052816778589241376),(621,1139547061408858300),(622,76473708765688922161774764),(623,138554908754132),(624,138555110105300),(627,282270278373146871828672757766),(629,138554170064950),(645,1837536825339363386),(649,101167351849095),(651,37783396393906147640672288),(652,1121502422705299632),(653,8357145076113027251948350610014240),(654,34155991763778151360233489),(656,134156727853234),(658,1058470169796780186),(659,828762948562706567),(664,9150422813659485626426),(665,14351864145614343323654),(666,1860017436120989718),(667,163425615864559321056148537350),(668,14315123789751604543522),(669,14942159955973048975366),(670,15089733908562725388294),(671,15089887040847405711394),(672,43221496398194943306489878),(673,34155991687204313848217632),(674,3514655),(675,3547423),(676,4464580488031405129753),(677,9187577554575086559441),(678,3481873),(679,125356607897750),(681,3449113),(682,3514649),(683,3547417),(684,102814740168782),(685,9335137998013805895825),(686,188022327369750),(687,871585959133831136440144814112),(688,3383583),(691,1116998272918749241),(692,1058448728514674830),(693,14499591230488700059682),(694,14794739135668052885538),(695,14499591248083033849922),(696,1819522426829881402),(697,846779546028261515),(698,1026923531391418510),(701,3350823),(702,55012581810496695578968118),(704,12550774955),(705,3055923),(706,29319661219450040407744537),(707,3449143),(708,1121528814205984976),(710,3547447),(711,138555110080632),(712,80273610948675),(714,15704498272),(716,3288653839),(718,3547457),(719,76473745668182069678473425),(720,16926990841650492131713038),(721,3219829),(722,1139544858761240749),(723,3252579),(724,14942313105852063088706),(725,15052993570294320398402),(727,80273610948638),(728,1139544862318362829),(731,1035908187906162790),(732,36574286084320138514137113),(734,24181431311140196295327758),(735,3514703),(737,3187027),(740,8929061901822569136274),(741,3514711),(743,76171514204269011489194167),(745,132506923581645),(746,1089951383434608754),(748,842269899086971035),(751,1062978718233223341),(752,1080944184179867760),(754,702641815480746012),(755,1116972981198831736),(756,842269899086766219),(757,11806208971938969419793),(758,2941281),(759,3449191),(760,10551893412126692425745),(764,11806208971389213605905),(765,828762948495417479),(766,1053922586415644778),(767,127008760971407),(768,10201538649),(770,846779546028163211),(771,3579064710499651502097),(772,37782510927659966457446429),(774,127558852821209),(775,3579060201952221806617),(777,97318524297302),(778,16644243545),(780,101167352135815),(781,1116992773347090489),(782,8744815161660094955674),(783,1121502421899804825),(785,100957481266335730660638790),(786,15302287532),(787,11806208973589243494429),(788,1085489020191482032),(789,1058448728716075162),(790,1094503917571096746),(791,8633923006042299809964),(792,134702188167317),(797,8633918497494601515146),(798,125359158403281),(817,684627416971264024),(818,102266796220470),(826,11543969816),(835,34156139261156903793066016),(836,4464548965583463874585),(853,4464634531228745654297),(854,139104530301141),(870,123615100291544634567647238),(871,131957033582792),(873,103366643826861),(875,837749804301860922),(877,864771402066083904),(878,1950089428668399638),(880,80273610948686),(882,1409110),(883,106113610514528),(885,1544778107864006670),(887,23879015370781403396653070),(889,869289846577012881),(891,1094478076094660755),(893,1292595222710714416),(895,138551418560636),(897,139100771664029),(900,16242262202),(902,792729752825897095),(903,1085463728873414798),(904,1058449279075868826),(905,1085496714558021774),(906,8892375575410322546830),(907,26599578080260235488075790),(909,1139539913106604205),(910,1085463728604979342),(970,26296202859679909463449626),(986,15436447846),(1002,16242262102),(1011,1058448728514207819),(1012,12322934001327489499206),(1013,1121523865061171353),(1014,3383655),(1015,2629919),(1016,1445673074652561430),(1017,1117019159009239136),(1018,1292568831210160160),(1019,1292568830941724704),(1020,102816283074587),(1021,3449209),(1022,596758433233301074223644999712),(1023,1094503917638443206),(1024,29319845722928920706416662),(1025,29319698112943136232964110),(1026,299615645461932312132019552281),(1027,36574286124865180886564896),(1028,12986944725439260139551),(1029,13872496542763753201752),(1030,1292586425275514912),(1031,9335169526511208620205),(1032,1040432681274515591),(1033,134156727500883),(1034,1080943081916342302),(1035,2028448957264014187371642338213922),(1036,3481959),(1037,8633913992245169733770),(1038,3023183),(1039,1544801200426909752),(1040,11806479192865622130720),(1041,103366643761179),(1042,129204092354590),(1043,828762947153240211),(1044,29319845686888028321480733),(1045,1094477525801844870),(1046,1058458625931321514),(1047,76171292834334579537576138),(1048,1062978716488294539),(1049,1085496714558021771),(1050,10551974489564368805902),(1051,16242262141),(1052,1139543212648366288),(1053,1121528814205984944),(1054,1139539913106481325),(1055,9187564043226314105007),(1056,1139547611231568050),(1057,1139543212648317130),(1058,1445673074652528654),(1059,19647258394216945615552526),(1060,851266649557827642),(1061,1121530463808848073),(1062,80273610948694),(1063,3514721),(1064,2892097),(1065,73450582312183234219262006),(1066,3481935),(1067,1292586425543950368),(1068,86322065752122),(1069,134706416558269),(1070,1134987379708313724),(1071,80273610948704),(1072,102815746203675),(1073,1139531664957218976),(1074,1040432131049119914),(1075,3383607),(1076,36574286084320138514333728),(1077,1139540462862180509),(1078,2810167),(1079,1292563883072208918),(1080,16980418780),(1081,3449175),(1082,2810143),(1083,1292581477405999126),(1084,3383639),(1085,1139539913106366621),(1086,960671696029278924051612762146),(1087,1292563332980850710),(1088,26599578134329822517215302),(1089,869298093920985248),(1090,1139516820342284448),(1091,1116998272918667321),(1092,1040432131183337622),(1093,139103523545288),(1094,136351656386614),(1095,2892119),(1096,16912842876),(1097,34155069322960886986653713),(1098,1139543209829310624),(1099,14315123807345938333762),(1100,8539496118570289373311757392994342),(1101,16980418748),(1102,8597223194669492920498),(1103,103366643761299),(1104,1085497266528559277),(1105,1139547611231617208),(1106,869297544769192109),(1107,133606032556210),(1108,16309330098),(1109,129205166882877),(1110,1058448728581857446),(1111,1062978718233223343),(1112,1085473625686343855),(1113,1139547611231699122),(1114,1094504467595583658),(1115,3383631),(1116,2892111),(1117,29319698112943135964528654),(1118,623997043955390235263103795302),(1119,1044962120432017583),(1120,1139547611231748312),(1121,2744607),(1122,1040432130981970062),(1123,1134992872366907451),(1124,1855536378965327904),(1125,13208413754460270542886),(1126,19647110820264355939139598),(1127,571996609764109550677930729494),(1128,16309330130),(1129,702630267856855126),(1130,9150670557827942875312),(1131,1035930179346415643),(1132,16711983288),(1133,842274297670213779),(1134,8670811983992216232071),(1135,3481969),(1136,1089974476467519658),(1137,129206173802669),(1138,2028448957264014187361744988487686),(1139,2028404384168011861222355525255174),(1140,1693488165703065656),(1141,1094503916228755635),(1142,96720965453179301778620448),(1143,1116998270905163831),(1144,9150670557827942441133),(1145,13872496542762075086873),(1146,98416425255046),(1147,129207784259693),(1148,129207784038539),(1149,13872496541113814548536),(1150,1139543212648317098),(1151,1508768004556062768),(1152,8966135548799832473746),(1153,1058448728581857422),(1154,1139544862318485724),(1155,864757652734271518),(1156,129205167063182),(1157,19647258430258388293386262),(1158,1040432681274695830),(1159,103915594293390),(1160,131951059804241),(1161,282280555201983913344918634514),(1162,1693488158186602552),(1163,11437373169657520209951),(1164,1135040155125456974),(1165,1693481561116835896),(1166,1657454966879428688),(1167,819738700904062999),(1168,6567734513308464062525),(1169,13872496542762007986201),(1170,1058448728514478119),(1171,1121528813870096557),(1172,788210208669253766),(1173,9150454358654328242328),(1174,1139540462862344379),(1175,1094477526070509718),(1176,1094477526070542490),(1177,129205167079578),(1178,12987016787981636993041),(1179,34156139369260889183739936),(1180,12986944727638752886809),(1181,26599578134303431016529942),(1182,139104597278893),(1183,1292586425544015904),(1184,10551929440923711389721),(1185,1094498968359362743),(1186,16926990841650492131688462),(1187,11806479192865420607517),(1188,15369437304),(1189,1121528813870252208),(1190,1544788004408262688),(1191,29319698144468883111936022),(1192,869298094524833945),(1193,7626978365443625745080110658355225),(1194,3579060207452397232153),(1195,29319698112917294823981070),(1196,26599578134303431016529945),(1197,10551803340134145040406),(1198,1950162546862784544),(1199,1080994218401956011),(1200,1099011914909311159),(1201,76171182131347188388020378),(1202,34156139369260888311283782),(1203,129207784259723),(1204,127008760782983),(1205,1094478076094898330),(1206,1139516820946133145),(1207,13577312604388260962352),(1208,29319698112943136233275424),(1209,1544765462205054998),(1210,102815746965565),(1211,1396214294534086678),(1212,16926990841650492131721238),(1213,100065758928919),(1214,1121528813870399654),(1215,1121530463808970936),(1216,10551929453568162258970),(1217,29319698112917294823981078),(1218,9298239962829606625341),(1219,26599578080260235488083990),(1220,26599578080272879938953242),(1221,12987052816778052313120),(1222,1121528814205796553),(1223,1094500067938238664),(1224,8523413676186859257991),(1225,119989577382464785461379138),(1226,9335174031210683580598),(1227,1094503917638443208),(1228,127558852821192),(1229,8412503522113875951750),(1230,1121530463808970968),(1231,1139547611231781084),(1232,12987016787981905813536),(1233,29319845722928921377816598),(1234,34155069304946488477171729),(1235,56220363783318729667117082),(1236,9335174031210750705864),(1237,13577312602188029493265),(1238,15772115115),(1239,34155733468823776722681870),(1240,1134992876326101023),(1241,1139544860908806301),(1242,12617969311018801094687),(1243,702630267789516861),(1244,12483657786),(1245,102265051004955),(1246,792729753094414482),(1247,7626978369070845925781767211909152),(1248,8357145114802306061043868258205728),(1249,849303339624973870246088081440),(1250,7626953570371634206016490371997718),(1251,710650428004830577800832614425),(1252,1080966175620202523),(1253,16912220219),(1254,1085496718383251629),(1255,16912957536),(1256,12987070831177165439005),(1257,1292624905967648790),(1258,1085496717980573866),(1259,26296202859679909463449614),(1260,12322934001327489499150),(1261,100954161410866409458188302),(1262,8929021365024385925136),(1263,11806461196059701379097),(1264,1085494518957547718),(1265,1085473625686147217),(1266,133056209191026),(1267,132506990485703),(1268,1026926829792256135),(1269,8412584590757808431250),(1270,1094504467595583690),(1271,1504253408134668358),(1272,125356138160300),(1273,8296332496021207130562548075782162),(1274,103375628089503363965288518),(1275,1134986279256858705),(1276,846779546095444138),(1277,846779546095444141),(1278,83569393999950),(1279,1409054),(1280,9335169527061300076717),(1281,12886310976),(1282,864793944537784384),(1283,824256600088977543),(1284,1135043461848514738),(1285,1058466872805515403),(1286,1058449279075877039),(1287,55497418957532510145617503549334413330),(1288,1094503917571063974),(1289,1035933472713662528),(1290,1094503917638443174),(1291,127008760193063),(1292,9335142475223409205418),(1293,6862977020473640075402),(1294,138554707361916),(1295,1139539913509134509),(1296,1139539913509036205),(1297,842269349196808334),(1298,824254950485901447),(1299,1139543212648366256),(1300,1139547611231781052),(1301,9335151511563211866284),(1302,1058470170803527855),(1303,1892581),(1304,1040455770549117063),(1305,6899875013318856024094),(1306,96768768532615),(1307,1053925882802675799),(1308,10552181672741024563231),(1309,26296534923593984359268377),(1310,132503030849566),(1311,1139540463399272636),(1312,95119232442398),(1313,1085496717980590253),(1314,1121530462466408600),(1315,8597223194668955984042),(1316,596758434229920705695758803117),(1317,16241221662),(1318,16240828446),(1319,1139544861445783740),(1320,1139544862318485692),(1321,788225053955334286),(1322,1089954680358510679),(1323,1139516820946280621),(1324,9150449805020680085568),(1325,8744810635517526139046),(1326,16175112368),(1327,1135033558256771143),(1328,614091105974070521880817033383),(1329,601696894284350887331099623488),(1330,792729752087707787),(1331,1026926829792256142),(1332,16644407416),(1333,1058442681200779430),(1334,8412584596256037666991),(1335,846779546229465235),(1336,1139543211641364653),(1337,9335169527061702738093),(1338,9335119979765663490226),(1339,1062978719843836079),(1340,1859756),(1341,9150666051479267631279),(1342,1026915284248772742),(1343,125355869659270),(1344,869297544769167533),(1345,123615100178952994481725446),(1346,1026923530787463322),(1347,842269349196734606),(1348,1094478076094898346),(1349,1094477526137757831),(1350,1026921882392559766),(1351,842270998598623371),(1352,851276548451647627),(1353,76473708765688922161774769),(1354,9298240006267967250602),(1355,1040432681274720431),(1356,56630687883294),(1357,11437499272096421175318),(1358,15704883306),(1359,846779546028318867),(1360,125355869692042),(1361,1135043461848121516),(1362,76171292622637906039029932),(1363,1409102),(1364,1409120),(1365,1139547611231748280),(1366,1139544861982597307),(1367,102264782405655),(1368,2744631),(1369,11437373169657520111647),(1370,8966176069101918019757),(1371,11806208974138932191257),(1372,6442901527),(1373,16711983320),(1374,869298093920878737),(1375,56826413437437686773571754),(1376,1099011913835569335),(1377,869298093786661009),(1378,12322888959833724805134),(1379,1067480117562171565),(1380,1139539910891790493),(1381,15302230187),(1382,132503030849622),(1383,132506923409578),(1384,13577312602188029632529),(1385,1139547611231715500),(1386,1396207697397170198),(1387,139100906020960),(1388,869290945887281238),(1389,96768768655375),(1390,96768768688167),(1391,1000285777286429105597358293021),(1392,792729753093464079),(1393,1085492866535792785),(1394,289712426013869455805281026054),(1395,15369650290),(1396,1139544862049657005),(1397,16242262094),(1398,121508652867762),(1399,1139540460714811570),(1400,62128178995217),(1401,16241754226),(1402,16241754219),(1403,129758144528556),(1404,9150404794861318774800),(1405,133057014005867),(1406,828762946549137542),(1407,1026921882392559762),(1408,15705350259),(1409,1139536062735409306),(1410,123314123386407213708361757),(1411,1121528813870317752),(1412,139104127639779),(1413,9335137998015148195985),(1414,138554572750960),(1415,16240984123),(1416,138554573144176),(1417,113643491624268673533354039),(1418,103916399468574),(1419,1116992768381034553),(1420,1139514622057095226),(1421,131956697563248),(1422,1099011914909302966),(1423,1058470169930997930),(1424,115459056443467),(1425,156546505898354161178027518096747805097990),(1426,139104060268732),(1427,111612981035178),(1428,7084252339176946802719),(1429,105565599457344),(1430,105565599539264),(1431,15302271147),(1432,15704998060),(1433,9335169527061702779053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f643e981f50fad 0x1cfc2848788966b 0x2ce61508a78966f 0x1f5a59dc2a11661) (w 0x1ac259ec7510a12 0x18d259fc6c30a12 0x18ba5a0c1270262 0x29d45774b438c4a)) (q (w 0x140c3a54a759136 0x14242808752968b 0x2d264d886ca968f 0x2d2e38f85090e61) (w 0x1b2a551c6251545 0x2bfa5a6c6c30a02 0xd3431b4aff801e 0x49c4ad434d9682))) (q (q (w 0x26e428188909683 0x141c28187e2969f 0x1d4c27f874e96a3 0x51c15d4b5196a2) (w 0x48c34b4b53852a 0x1864066815896ab 0x2b0a30cc231045e 0x29142954b578526)) (q (w 0x4cc096866a96b3 0x4cc0a0865e96b7 0x4b4093865c96bb 0x197c09b868296bf) (w 0x1eec58d4b5f96be 0x2d8617087ca9637 0x1922525ca4b0d85 0x425b1c671027e)))) (q (q (q (w 0x234c3d140118c9e 0x19bc4dd89408c9f 0x2d961f386a491a7 0x2d9e3ec80f50fbd) (w 0x2da634983e70f21 0x1e8a5b5c00106e5 0x2c6a5b6c6810766 0x1f920fcc1f303f2)) (q (w 0x4fc32f4b6596ca 0x4b4319413f8262 0x1e4209fc13f0c6e 0x2a8c4f2446f88de) (w 0x2a8e27f8af293cb 0x10fa5a2cb471689 0x1894459443f8546 0x134c020893d1672))) (q (q (w 0x1f4c284874c96df 0x16623c805896e3 0x28725b9c027125d 0x2d143ec4a1d906e) (w 0x14243e44b45968e 0x5241c24b758e92 0xa7c02e8112870b 0x5260a486f280bb)) (q (w 0x32379caa31121 0xd4c32b4b77853e 0x140c3f24b798f1a 0x1f7c27f87da96f7) (w 0x340048a7c96fb 0x16962d28a2a94fb 0x2bcc515c5071371 0x2e0627f889096ff))))) (q (q (q (q (w 0x1e725c1c4ff0f45 0x1e6a5c2c67b0766 0xecc3a04a37946e 0xecc34a4b878cd2) (w 0x87448f4b898cba 0x2c6614e8b18923f 0x2cea1c2c385006d 0x7d45994b3b852e)) (q (w 0x29be04d8a6e9667 0x2a8246aca5d11a9 0x5a40844aa1836e 0xcd60b483348213) (w 0x11422e7c2570b9d 0x297403f445191b2 0x2e2e20584c080ff 0xcd2055ca5d0155))) (q (q (w 0x4f4304433583ee 0x2e361a983428c13 0x9fa5c7c3531589 0x6ec5654b9182ba) (w 0x2a6654c86c09727 0x2e563a482e10e7d 0x195c5cbc5070c81 0x2e6e28386689733)) (q (w 0x14243344b9d8cfa 0x2fc4ad4b9f8cf2 0x2e8e42a8ac49743 0x2b12298c5310e81) (w 0x15743b74ba586aa 0x2a961498aa4974f 0x340078159086d 0xedc33c4ba98012)))) (q (q (q (w 0x8140ae4bab8f36 0x1d041d88742975b 0x1b145d086a0975f 0xd840014bb18cf6) (w 0x297c03487169767 0x1b2c32d86810f22 0x2d5435d4bb58f46 0x1b025aac34d0c96)) (q (w 0x1d2433b869d1742 0x2ec43a6469d8f32 0xec43d14bb18f3a 0xa7c4414bb78f62) (w 0x2ee627f87de9107 0x19425ddc1210d2d 0x7525dec78706aa 0x79c15b4bbf832e))) (q (q (w 0x140c3a8429f853e 0xaa60e182a89783 0x1eb2587cb0f0e7d 0x2aa25e1c7430a0e) (w 0x2f163728a690762 0x1ac2469c8d30d6d 0x141c3a44a4d949a 0x2f26283874c978f)) (q (w 0x1f743ce83b10f55 0x2f3628387509797 0x6cc5d74bcf8fc2 0x6ce5e18bcf0762) (w 0x2eaa5e7cbaf0ea1 0x14c62988b3d0a12 0x1d0c5d5c5090f51 0x2b0e1508ac297a3)))))) (q (q (q (q (q (w 0x109a5e9c1931595 0x56c248442780e2 0x1b6c129866297ab 0x2d6c5ae86b297af) (w 0x1cec0a0866897b3 0x9ec14d800c97b7 0x2816502827e97bb 0x6665ee81990019)) (q (w 0x9ec13c820502b5 0x2c0658087be97bb 0x1aca5efc5050fa5 0xe0c5824b299652) (w 0x68c4b34be19342 0x684102827e92cf 0x1d8c282876697c7 0x103417e870897cb))) (q (q (w 0x2fa6283873e97cf 0x2ca409e81330d05 0x2fae07c85e09653 0xfcc3524bed81f6) (w 0x2fc6038870e97df 0x2e465f181a11721 0x23c2128c2510bd5 0x18145ee45eb88fa)) (q (w 0x2f7650987568c0b 0x1f22100c2010f45 0x2e525f1c7cd0a0a 0x1a3a5f9ca5f0a06) (w 0x131a5fac76b07ce 0x1e42050c09f0142 0x4cc5014bf78a06 0x1afc099875e97f3)))) (q (q (q (w 0xdc61b88b2297f7 0x9fa591cbd303b1 0x10742504bfd833e 0x26b42324bff8836) (w 0x300e0ed81d09803 0x2f520a9c91f02a5 0x2b4248fc15f02ce 0x23bc3904bd591be)) (q (w 0x4bc092863491df 0x301e034865a980b 0x4fc33981290d75 0x1ea40998762827f) (w 0x1aca605c6c31813 0x3036347866b0242 0x20d2607c12b0cb9 0x91c4674c1180d2))) (q (q (w 0x129423e89fe9827 0xd4c42b85f0982b 0x9b41998628982f 0x494607432f865e) (w 0x51c4418a788c53 0xcce19984a0981f 0x1d6c34b81250d75 0x21bc08c4b299652)) (q (w 0x84e0f8821290df 0x1b1260cc4790611 0x14e260dc6b706a2 0x2af409f424b8496) (w 0x61436e4539823e 0x307e2f185d7183b 0x18a432f81350d05 0x64c3124135981a))))) (q (q (q (q (w 0x1c32314c27b04f2 0x7dc4dc470d82ee 0x76c14089f8981b 0x90444c4c21855e) (w 0x308e09785f09133 0x309603481e51199 0x4e634181390c6d 0x1aba610cc210565)) (q (w 0x104a613c7290266 0xa5c0f78c2993f6 0x28fe23c8a3e9857 0x1564b580551511) (w 0x4e2616c2a303a5 0x24643c74139980a 0x88c0ed8ae09233 0x151c2c682b3023a))) (q (q (w 0x9c0ec4ae18b3a 0x3016102822d02ba 0x15ca617c0271449 0x2c8c0014a919522) (w 0x7540014c3180c6 0x54c3574c3380c6 0x7ac001415392f6 0x30d643a83a692f7)) (q (w 0x1dfc39289d70d6d 0x30e623e840c986f 0x30ee0ea802902f9 0x27c261ec29711c1) (w 0x30f40c982971136 0x30fe034811c987b 0x211e03481e5108d 0xabc11b81db1765)))) (q (q (q (w 0x65c0b54bb38562 0x7a438681d1086e 0x233603188cc9883 0x2762621c0fb0331) (w 0x7140894c459186 0x311e074811a8227 0x2392542c0f71509 0x2392624c37f011a)) (q (w 0x22821c5c38b010a 0x6fc4a548a1890e 0x11f441d45898b12 0x35404281189077) (w 0x2c5324085816e 0x164c06f892291cb 0x94c2b185610ff6 0x1fec2c989be94cb))) (q (q (w 0x27024dfc5630ac2 0xd4445d49c18b26 0x110c2c182029177 0xb8446287cc8887) (w 0x21e408e83a500c6 0x160e2f185d70a8e 0x1f364e88a850d45 0x19f452a80bf0b06)) (q (w 0x312e0d087ad0f7e 0x2d440d087bf0f99 0x282a3e6c8370a1a 0xde42ea84df072e) (w 0x96427d85fb11b6 0x1e7c1d483b10fc2 0x1754207896686f3 0xe5e2fd88db121a))))))) (q (q (q (q (q (q (w 0x8dc12a89470ecd 0x2d454286a3072e 0x1f342f185830b3a 0x1e7c3638c4b06f2) (w 0x20dc5a881a10f1a 0x2bca1bcc7bf0a1a 0x150226fc2591402 0x2314140876703b6)) (q (w 0x103c13d810d06c2 0x175405a896701f6 0x137c2fd88db072e 0x16a21cbc6c70342) (w 0xb7449c83e507c2 0x19f452a80bf0b06 0x1e7c36386a3072e 0x1de43de87030ae2))) (q (q (w 0x115c13283790fc6 0xf3418243798342 0x14b226fc83d072f 0x27e413d81bf079a) (w 0x2bca2a0caf30536 0x2d4a2a0c5410326 0x19f4351876713ba 0x4b409381330262)) (q (w 0x1e3436387ad06f2 0x1d9a1bcc541143a 0x49c09986a30882 0x5d42074441823e) (w 0x65c24081d108ca 0xde45a8870915e6 0x9b40de8b248a83 0x150457985718902)))) (q (q (q (w 0xde61bc870916a2 0x1c454345418e32 0x17561b58ac08b07 0x1f36102809904fd) (w 0x2a3a505c2050462 0x76252aca91044e 0x8b431281d106c6 0x8140ac4363833e)) (q (w 0x2a16119823102e6 0xe92547c81d0685 0x13242ea4b25911e 0x119423e89628bab) (w 0x26460bc899092c7 0x21cc1128a17074d 0x3a43ca4b538b0e 0x34004899a9897))) (q (q (w 0x1c52389c7131337 0x30ec0e8471583d6 0x116022840e9877 0xa477c61b11dd) (w 0x38c3774c4d8ad2 0x3146243886a989f 0x27ea57acaf51539 0x6846104c5383d6)) (q (w 0x266417f843098ab 0x266658b875685ff 0x315e1db80bf0745 0x75a529c19714a5) (w 0x4ac4a04c5994ce 0x16742a382af0ff2 0x65c58f47f98256 0x316e14a81d2963f))))) (q (q (q (q (w 0x291a62ecc550005 0x2734372449f893e 0x68456681d1085a 0x1a540938792939b) (w 0x1b921c2c3850d72 0xe1608f838516ae 0xe143ac82830f25 0x1a5456c80028507)) (q (w 0x19240a187590276 0x4ee141879316c6 0x1b920a1c7f70235 0x125420242838532) (w 0x164c2eb84ef0566 0xe162b185610ff6 0x64c14981e713f1 0x1fde14986e4892b))) (q (q (w 0x2a1c61080631089 0x249c62948458326 0x2b6628087a2948f 0x2d8e3cd86e50536) (w 0x31c0d08b1f0921 0x124c01e8b630816 0x2b643cd4b638e16 0x22d4630ca2918bf)) (q (w 0x2a7c0c989bd037e 0x2d8c372870b0c52 0x1b925b1c03d0f2e 0x318e385803d092a) (w 0x319600181930dc9 0x164c32485610be1 0x4ec4fc8c210c26 0x319413d80e30e16)))) (q (q (q (w 0xa6c37249f98efe 0x1d6462f803d13f2 0x1ae45b18c63110e 0x70c0df8a0c93f3) (w 0x68445a86e516c7 0x27e601e89f90e16 0x221c21d8af10a85 0x7943ac813b0f42)) (q (w 0x2b7444c45438eb2 0x308432485970c26 0x1e8444385430876 0x27e43cc87270276) (w 0x1b9424a87590326 0x1194630413b807a 0x4ec61d81bd037e 0x27e401e86e50326))) (q (q (w 0x9b41ec86288277 0xf42068797037a 0x30ec4fc813b0dca 0xf409d840d0342) (w 0xefc451413b93f2 0x10240a58b568a87 0x184e1a884048813 0x1c9e385813b0f3d)) (q (w 0x11623280450315 0x2b42393cb830e4d 0x4ec3ea47978872 0x1b9209dc70b08ae) (w 0x4ec3cd803d107a 0x1c9c26f8a78910f 0x137e01e813b0f36 0x68426f83cb08d5)))))) (q (q (q (q (q (w 0x1c2c01e813b0f36 0x23f209dc727110e 0xf43ea84df8342 0x806100813b0f3a) (w 0x8040b589cd081d 0x1c2c09d879d007a 0x1c9e629870a8403 0x1c9a0c8c19107b5)) (q (w 0x4ec3ce86e50536 0x1fdc01e4727807a 0x221e3938ad88fef 0x4ec3ce8acd1875) (w 0xc443879b0342 0x2c7c1554899807a 0x80414188990816 0x1fdc01e80030e4e))) (q (q (w 0x1c2a100c8870f36 0x1e8c280879b141a 0xf6100803d0e4e 0x1e7401e8acd0005) (w 0xebc2d5403d8276 0x185c4a9413b8756 0x12bc4fa42018b26 0xa0e2e383a10702)) (q (w 0xaea155c5070e69 0x141c38f43af965e 0xb241b78a0e8e17 0x22dc43c80890742) (w 0xb8420285d70a12 0x6c410c88e686df 0x21406a8189002a 0x62608e80d70566)))) (q (q (q (w 0xabc0ee81e10495 0xd7444b41dd8562 0x316c00141e186b2 0x92e09286268433) (w 0x181444f80fb0bc1 0x67c5f5462782e6 0x189e0b986050c4e 0x189c393c29b1635)) (q (w 0x6dc0de85d88c4f 0x24c45be47f79636 0x189c58d81b70fee 0x189c0b986048c4f) (w 0x8cc313c17317da 0x7440de8b1a8fef 0x67c44cc627110f 0x7640278604913f))) (q (q (w 0x189c0cf889f000a 0x27ac24a89f08c0b 0x17c244fc7bb040a 0xacc2c985611046) (w 0x8dc0e8888703b6 0x1954362812f0f16 0x1fdc3138b2300e6 0x181410285e10f76)) (q (w 0x2f7a302c89f0eca 0x24bc3ed86050342 0x181631382350c4e 0x7f20c4c189055d) (w 0x67c02881d900e2 0x1fc63f882ae8c4f 0x2c6c0c9888704ed 0x1fde302822b0452))))) (q (q (q (q (w 0x3012411c90f1335 0x221e11681d9009e 0x181444c827704f6 0x27420689429133) (w 0x67c0d083f702ea 0x18143fb8afb113f 0x181644c81a10fa6 0x2afa3fbcb5b0eb5)) (q (w 0x2a040f381930526 0xe9c1be83729133 0x2a3c24d437d874a 0x1c3e0d0870e92a7) (w 0x10124a6c94d0745 0x303408748b99172 0x27e63f78c54939b 0x36a244c0cf0911))) (q (q (w 0x1aaa03dc0dd00f6 0x3f206dc4b1096a 0x107429740dd90f2 0x30d41fe452f883e) (w 0x20c45a246ab8196 0x2ae31e80aa941f 0x189231ec12f108d 0x2a060e8884783d6)) (q (w 0x8a446c8a910c49 0x2cbc617422d845a 0x8a446c8bad0a4e 0x4ac3fb42298006) (w 0x2f6433986bb0fef 0x1a0427f867c951f 0x2b365c287aa957f 0x8a6001822d0451)))) (q (q (q (w 0x12643b289850561 0x15942b088df0b26 0x26164db875a845b 0x1eaa4dbcbfb0f49) (w 0x2ffa568c911034e 0xb5616882d506ca 0xb542a788331439 0x81c001819f17e2)) (q (w 0x5d422842d58452 0x189a1b2ca9114aa 0x106c46c85cf044e 0x8a410383650a9e) (w 0xb5a16ac2d50006 0xa1b2c8d904b2 0x226c31244519132 0x1bca2e7c451052e))) (q (q (w 0x11462e78451040e 0x173e22888a515fd 0x229420c89611545 0x107c20e8aad0f8e) (w 0x1bca2e7c4510b9e 0x5a420e8961155a 0x9da313c419083e 0x22644f88acb056a)) (q (w 0x11442e786270006 0x173e52b8afe88a3 0x8dc313c4c905d9 0x95430a85390b9e) (w 0x14a429683dd0b9e 0xf2426045cf9136 0xa842918a790de7 0x27c415a8afe8a47)))))))) (q (q (q (q (q (q (q (w 0x21c42918b7e856b 0x11442e782a1056a 0x4416f8674856b 0x7bc0f682551636) (w 0x10744f88aff03b6 0x17216fc2b508da 0x130c1c8851f0162 0x103400588e50e12)) (q (w 0x22140f3814d0902 0x79c0dd81d500ea 0x178404986e080bb 0x1c45f385b70cc6) (w 0x89c0b981d500ba 0x6ec11b8255023e 0xda42438ac70902 0xb7c52b888503ce))) (q (q (w 0x2cf202ec451056a 0x2c602e84510902 0x1e843648ba117dd 0x1d4420085e30a8e) (w 0x19fc442811f08a2 0x14b430a805d07ba 0x295c12a82a10162 0x2dec02ec05d14d2)) (q (w 0xd32058c4510ea2 0x47c12a82bd03da 0x1154266414d96be 0x1e4418887df0fa2) (w 0x2d1428188e30f46 0x1d3417088ba8377 0x1d243a0873f179e 0x243c46a80630376)))) (q (q (q (w 0xa7c15b814d0386 0x6ee0f3845100ba 0x2abc09682e11001 0x1d04358873f0cd2) (w 0x101c50442b58e92 0xb84283842b06f2 0xb7e20085d70fda 0x2fc0a48c3f0ca1)) (q (w 0xb7c33b86c10d3a 0xb7e20085e30a8e 0x53608f88830299 0xd360e881971689) (w 0x19bc48c881318ad 0xbb416f84c90d6e 0x6ec11b822704aa 0x175c43c834d02da))) (q (q (w 0x5340f383b10802 0xd7c228805d0162 0x5b40dd42df80ba 0x2f3c15a825508be) (w 0x6ee22881e705be 0x79c0dd81750699 0xc6a0ddc45100ba 0x26427083db05a6)) (q (w 0xddc1048235098a 0xd242528910856b 0x13bc3fd85db080a 0x1cc01588bf0872) (w 0xb4e0ba845f046e 0x59c03a82b51881 0x14456383dd05a6 0x31640f381d1032e))))) (q (q (q (q (w 0x18540a6816902ea 0x5d40f3845f04aa 0x120c4c783da856b 0x23944188053061e) (w 0x5a403a83670072 0x2ec446189da8073 0x1c5c33d42d3935e 0x201c1a88c1b0676)) (q (w 0xc4447182b7046e 0xddc26284c905a6 0x193c5b4891f0412 0xf1401c814900e2) (w 0x18c1ee814d0c2a 0xbac2f5844f081e 0x10340cb81d102e6 0x2c40dd82b503ce))) (q (q (w 0x1d201cc45100ba 0xadc0a581c31062 0x5cc01c8255057a 0x79c206819703a2) (w 0x17405881bb056a 0xad650780748073 0xaf415b814b0386 0xb7e0f382550bf6)) (q (w 0xbae228805d1689 0x259c0e8817300e9 0xe40f382eb032e 0x11ac18882d285d7) (w 0x2da401c83b105be 0x2c40a681bb0c9e 0x524031845100ba 0x65c0e881750bd6)))) (q (q (q (w 0x47c373403983ce 0x17d42a385030236 0x232c17087928163 0x1e9c3d580e90162) (w 0x1ebc35d87810d2e 0x5d42f580390e86 0x11440cb81d102da 0xbac0a4806303ce)) (q (w 0x79c5a2819703aa 0x2d1201cc45100ba 0x129403e832d11c6 0x276a03ec1c30612) (w 0x2c63278b6913b2 0x100c566835113f9 0xc440a580b10802 0x2d1450788e300ea))) (q (q (w 0x175c2b2885500fa 0x149c15e829f0ac2 0x95c52b814d0386 0x5d4487806308a2) (w 0x79c28c81b703a2 0x311c365407d8072 0xad2058c7530d4e 0x1ac408e8aaf0296)) (q (w 0x70c0f382bd0a06 0xa7c48780630162 0x1464293814d14ae 0x1f40f3845104ae) (w 0x295c4e540398072 0xe43a1825700fb 0x1f43a140b188a2 0x272a03ec03908a2)))))) (q (q (q (q (q (w 0xe422887430542 0x1fec30084ee829b 0x2e843c941bb8ac6 0xfcc43d429f8e86) (w 0x14243d887a9056b 0x1aec14f86970a06 0x1ebc3a187f30376 0x79c15d811f0ce6)) (q (w 0x7440cb8baa8377 0x9540a681bb02ea 0x79c3d5807d046e 0x2c422880390e86) (w 0x1ec415080c280fb 0xe43a1807d0a06 0xe6228816903ce 0x140c3e8407d9552))) (q (q (w 0xd9457f40b18e92 0x2d3a061c03904ae 0x1f401c845100ba 0xd1201cc0030186) (w 0x25a450d405d86aa 0x1f60ba8437000a 0xe92061c1ed0579 0x6ee1d9814d8182)) (q (w 0x1cfa12bc4d30b49 0x8a4119429f97ee 0xb4e0b980028453 0x29ba16fc02916e5) (w 0x229a175c7cd036e 0x6dc565830f94f2 0xcee1038931065b 0xd365448a6f02b5)))) (q (q (q (w 0xa19dc33b12d5 0x7cc5a1419f833e 0x314c57941f3852e 0x121c579435f90b6) (w 0x222c226854b131a 0x1c241af8a1d1602 0xd965388af286bf 0xd7e50e870906be)) (q (w 0xd9650e83650e11 0xec412089bf1301 0xb841098be286cf 0x21e461f83a50cae) (w 0x10042f185d70a8e 0x1cd41d880cb024e 0x2bac1bc87d51496 0x222c1ee835f0fc2))) (q (q (w 0xfcc35187ad1602 0xd7e0018a1d06ca 0x12321b2c3b11015 0x4321b4c95f1432) (w 0x84453a410d97a6 0xa5c580810d01f2 0xc3848451143a 0x14cc43e8ab2821b)) (q (w 0x26d40358599011a 0x151c2c6887907fa 0x260c2f185d705c6 0x1de437a8405129e) (w 0xf1606581330f7a 0x2acc112823909cd 0xff4035806d0b32 0x113e06585470b1a))))) (q (q (q (q (w 0x10e409d8327092d 0x8dc11c84fd0706 0x211457943278752 0x178c3058403064e) (w 0x1ef43bc86f50e12 0x79432b80cb0266 0x77c1e283b10fc2 0xc1bc873503c6)) (q (w 0x1f6c1a8810d17ca 0x1f545758a4b06be 0x113c4c041df8f5a 0x1c2413281df0a8e) (w 0x4cc3ea8aeb0ef2 0x292c3d6810d17ca 0x77e00183790e6a 0x18c0718a2315e5))) (q (q (w 0x1c242a383fd1302 0x1eb40868be50266 0x292c00183790e6a 0xa6c57a41e38faa) (w 0xf74236852d064f 0x178c30584030936 0x2f9409981df03c6 0x292c3d68351021a)) (q (w 0x28741af87db15d6 0x26843e9410d8e12 0xee295803b07ba 0x113425481f70ca5) (w 0x100c3e9834906a6 0xf74445851f1342 0x121c4b787d283bf 0xec0ef852d08da)))) (q (q (q (w 0x2c0450e829b0f52 0x178c08685050e12 0x77e57a803b8c16 0xf740f1c3b10801) (w 0x141450e852b0f52 0x7c425341f7821a 0x10e43e986530006 0x13a41a4835106a6)) (q (w 0x18842f183b1080a 0x132408685050fae 0x1f5c2f181f70f52 0xe821afc10d0a0a) (w 0x1ac036833d06e2 0x10041a58b05049a 0x1ea44c583b1080a 0xac434f85930ac2))) (q (q (w 0x1c2450e8281053a 0x17443ba86ed0f6e 0x14140ef87d70bc6 0x77e0ef835f021a) (w 0x9ec1afc1931539 0xa04086850501c6 0x310c54243718e12 0x260408c8731016a)) (q (w 0xac4001823706e2 0x77c2ce85470566 0x43428287091602 0x146461e41df943a) (w 0x1a4001865303da 0x287414b810d0a0a 0xec54e43718e12 0xe439883fd0a8e))))))) (q (q (q (q (q (q (w 0x14140ef876306e2 0x27ec54e403b821a 0xc384810d0a0a 0x8ba01dc03b03b6) (w 0x21e402d41df8452 0x1c241938a1c8453 0x79437d85f0864f 0xf16039800286e3)) (q (w 0x136c34f81270075 0x1c2450e892d07e6 0x292c3ea8aeb064e 0x113e08685050f52) (w 0x28e10882750145 0xec4c183b10fad 0x38c07b869f024e 0xcc447080a304f2))) (q (q (w 0x1f4c1b4835107de 0x2bac1938709143a 0x141439880cb0f52 0xcc63ea8a4b021a) (w 0xc9c3848c2b0c5d 0xc6a1b4ca1d1666 0x238410880a30016 0xc11b88b08147)) (q (w 0x7dc2f1858d0442 0xfcc28f869f024e 0x2cd41b481ff0146 0x113c1988493090a) (w 0xc9c3848837143a 0x141439880cb0f52 0x28e3ea8a4b021a 0x2874198848715e9)))) (q (q (q (w 0xc6e2438a9c83ef 0x7dc198c03b09b5 0xc9c50e80a31812 0x141452587d515d6) (w 0xcc450e40a3821a 0x30243ea8aeb064e 0x141438480a308a2 0xa0fbca4b021a)) (q (w 0xec26e8a9313f6 0x1f545758327143a 0x1c2405184511812 0xc6c525810d0a0a) (w 0x7dc0868505143a 0x73c0de8a9c8077 0x3e42fe82df02e6 0xc01d827301f6))) (q (q (w 0x2a22051c03b0676 0xc01d80a306be 0x15602a834c8147 0x5d43e682eb0351) (w 0x2744a1840d02be 0x8c40cf809d8076 0x43601d8a8b07ee 0x27408680fb1261)) (q (w 0xec54583f70462 0x1b6c09287f0813b 0x21742d785e5052e 0xa04132885901f6) (w 0xabc501410d81c6 0x8dc08c85610b26 0xa5c14d813513fe 0x2a943b5419f8502))))) (q (q (q (q (w 0x25042b08593055e 0x1a9c3d186810242 0x140401d819f169a 0xa0404e82370146) (w 0x38c08680cf01ee 0xec54489310f9a 0x27411b80a30a02 0x1604448410d816a)) (q (w 0x28e08680a30a02 0x98a090c30f1645 0x67e067809d08a2 0x28a40d4c41d1725) (w 0xec13980a3033e 0x6dc09040a3821a 0xb7c051896b0c76 0x274115803b000a))) (q (q (w 0xddc068409d821a 0x27419680548147 0x56204ec03b021a 0x24bc07d80f905a6) (w 0x27601d809d0676 0x34639d85090ec5 0xdc1d88bab179d 0x1cf429b410d89c6)) (q (w 0x10c00a81010daa 0x21406b80d504d2 0x151c2ab82af023a 0x24ec1d185d10b3a) (w 0x14da090c0bf0256 0x10c00a81010daa 0x21406b80d504d2 0x151c2ab8119023a)))) (q (q (q (w 0x2cf427688690c42 0xb0c26284c909a6 0xec05f812106d6 0x27459f812b168a) (w 0x2e7c06880370257 0x222a0cfc237013a 0x2aec206893d0896 0x22cc2698a791182)) (q (w 0xe40cf83a90a62 0x67e04e8b450076 0x2aac459889d0819 0x2745a2803b039f) (w 0x94c095419f833e 0x2cf45cf83f50a62 0x2740cf803901a2 0xec12c81ce8257))) (q (q (w 0x67e095809d168a 0x1d0a0e7ca970005 0x34460481330a12 0x1904284865283ef) (w 0x9ce1ee84008457 0x762169c1cf0819 0x1440ca81db119a 0x281c05a80cd02ce)) (q (w 0x7dc00181751112 0x8dc12a80d11662 0x4ac59f840d05a6 0x7ac2534195813a) (w 0xd245b8843914fe 0x101430984e9045e 0x270c2eb8617046e 0x130c20f84c910f2)))))) (q (q (q (q (q (w 0x4345e884c70792 0xc503819f167a 0xe40688b370256 0x2745a2803b032a) (w 0xb844448b748257 0x4ac1d183a1016a 0xc01c810d166e 0x131c1b5819f167a)) (q (w 0x27401d819507ea 0x2f44086894c8257 0xe40fb419587ea 0x27604e8b3f0256) (w 0x4ae34685090d3d 0x8ac00182a31579 0x7dc09381310256 0x2d1408f8bd1167e))) (q (q (w 0x7de14e83ce833f 0x2ca455e81f30575 0xa5c44d811f16aa 0x190a0f9c1f71652) (w 0x4e434786b30246 0x4e60f9819e8247 0x7ce37f85011539 0xa4c54e85011121)) (q (w 0x7ca12ac19f0272 0x95415d8277036a 0x9560cf8139023e 0x2d34169c1330f61) (w 0xbae12a81390ed6 0x140409c8c091699 0x217209cc25505d6 0x1daa12ac5fd0a02)))) (q (q (q (w 0xb4e604850105a6 0x1fda175c4d30981 0x66c4ea40d381a6 0xc6e5b18a76861f) (w 0x305a055ca5d0155 0x9d444343278262 0xcb61618c4884eb 0xd9a198c35506e1)) (q (w 0x4bc612434d8266 0xcc6097833086bf 0x46a1b3c1a112c5 0x260401e43698fea) (w 0x1ea21b8c139013a 0x194a1e7c3a913a2 0x2c440f280030e1a 0x1e221fbc1db160e))) (q (q (w 0x131c1b583a705c2 0xf3c1fb840d0f92 0x9043eb803d0196 0x175c15882af046e) (w 0x158c2b088730b26 0x1a7c398829106e2 0x27401d87630fb2 0x95407b80e30272)) (q (w 0xf3e5a280fb01f2 0x131c1b58a5f074d 0x158c439803b081a 0x1ce406580e306e2) (w 0x2741e7850107ef 0x79401588bc889f 0x5dc386865b03ae 0x113c001842103b6))))) (q (q (q (q (w 0x2d1407d80f904aa 0x113e1e785010ed6 0xb1c17882f913e9 0x4ec3d842c7888a) (w 0x894101808f136a 0x1274116832502e2 0x10845838b11058e 0x4c132803b0956)) (q (w 0x1df407d80f904aa 0x237c2b188730b0e 0x8dc06584e30aca 0x15b42e2857f0a7e) (w 0xa342b585f70aee 0x3dc35382b1051e 0x8f437e87c5168a 0x1dac2b085930566))) (q (q (w 0x2741fb422d8a02 0x260c1778b04858f 0xea44c387b10802 0x8f429f82c7045a) (w 0xac4159828f051a 0x4e401e80cb089e 0x3dc353877d0ed6 0x175c2c987c50dfa)) (q (w 0x140439c83710ac2 0x38c5a2809d079e 0x8f62118170845b 0x80c0c7808f074e) (w 0x15ac2bf86110aee 0x2acc3ca817f0ada 0x6c4146803d0196 0x1f9412082b3055e)))) (q (q (q (w 0x161c4398593045a 0xdc42b185610ff6 0x1a9c39c86fd0f8a 0x2741e785010ed6) (w 0x99409c803b0956 0x95400980f701c6 0x80e5a280fb01f2 0x892116cbb70fc9)) (q (w 0x17141b9808f047a 0xdfc58282cb0af6 0x23e178840107ca 0x13a4276818d0f62) (w 0x261c1b584c50992 0x12ac3f2822d0746 0x1fec00981390076 0x2e9c2b085d70b0e))) (q (q (w 0x9541b8856310e6 0x32c07180fb01f2 0x1f145a280f70d4e 0x2414986d2858f) (w 0xbcc053881685e3 0x3541f2837f0306 0x6ec07e893901ae 0x243408b6d035a)) (q (w 0x1bf43e38ba704b6 0x229444841838f8a 0x4e45598183035b 0x21cc2c385530196) (w 0xdc42b085d70ac6 0x38c07d80f904aa 0xb1c5a280f70d4e 0x6b20c1c7b10406))))))))) (q (q (q (q (q (q (q (q (w 0x2d141018183046e 0x95417882028307 0x14043dc80fb01f2 0x2b920c1cb450306) (w 0x2acc48b84ed003a 0x6dc44841ad8086 0xff2101c27f04f2 0x80a163c5370086)) (q (w 0x2d1404e84eb0306 0x1fe223807e8407 0x9e40db87b91595 0x274275818304fe) (w 0xf41018501168a 0x16543d84183813a 0x60e0c18b4c8407 0x85c1c680870885))) (q (q (w 0x91c47980d50442 0x16342ab83b70182 0x85e43c86170ba2 0x9ce295827317a1) (w 0xbd40b2873d0b51 0x99c10a83230712 0x13b4277815102fe 0x88c1108401082e)) (q (w 0x21e42c685d70c2e 0xec40ca83a30ba2 0x14243a241658362 0x59415941958f6e) (w 0xe8c2e8859d055e 0x5961d88241055a 0x99e3ba85090e79 0xea156c9c30745)))) (q (q (q (w 0xbc60c1887116de 0x6ec17980871225 0x21e406b80d50442 0x188430b85570b1a) (w 0xbb4276832306fe 0x131412384c9100e 0x4e401d84ab167a 0x2d2c0608267032a)) (q (w 0x21e1b583b3013a 0x96c17888a900c1 0x245a030c1830076 0x174410b826b0b1a) (w 0x12ac04389b512b2 0x60c28681390076 0x138c59f809d1696 0xf7431385a4810f))) (q (q (w 0x2cec43188950576 0x2f440c181391662 0x95c15d42f3846e 0x95e01d81f51676) (w 0x95c59e83b105e5 0x291212bcbd10306 0xec26982f100c2 0x2cec15c40618306)) (q (w 0x21e12380868573 0x95e0c182570571 0xa5c1f5889b075d 0xbb212bc18304ae) (w 0xa5c57642b98762 0x6a449642f38306 0xbce0c183eb05e6 0x2cf415c84c90a41))))) (q (q (q (q (w 0x2f441ee81390076 0x148217ac23705e6 0x60c01d82f509a6 0x89411e84e885eb) (w 0x14ec27384c90af2 0x7c11d8245098a 0x3940d686d506d6 0x256c4da83a501ce)) (q (w 0x21e43fd898107fa 0x175c2ed85470b1a 0x2cf41d884010bc6 0x2f4409582f500c2) (w 0xec25583dd07e6 0x32c13381830272 0x2741798b4b167e 0x32c61f8b3680c3))) (q (q (w 0x6345b5808e8477 0xf840f085c309da 0x26d41d28401080a 0x161c43985d709d2) (w 0x8ec2b185610ff6 0x52c0a3822b0256 0x99c0ca803b0956 0x2d2a047c3b10196)) (q (w 0x2cf41d8809d010e 0x21e179806105e2 0x19c1f0853303c1 0x175c1fe8401080a) (w 0x174443c86d50a8e 0xe8c07480e701ca 0x23a0c6c0cb1276 0x6341b584c50992)))) (q (q (q (w 0x52c0a3822b0256 0xec1d88087173e 0x2745a582570272 0x2cf459f8267032a) (w 0x2f44179806105e2 0xedc090406185e6 0xdac0b28bd0810f 0x2d2c59f80cb0272)) (q (w 0x23e03080d1013a 0x239a090c0610219 0x10c00f8151042a 0xe940d8817f011a) (w 0xff41118221136a 0x163443c82b31302 0x188430b859d0a8e 0x1324090886909da))) (q (q (w 0xec120808f098a 0x34413381950272 0x2d2c59f80cb00c2 0x184c59b408d813a) (w 0x8dc4bf8bd116e2 0x175c1398281055e 0xe8c2e888790b3a 0x23e01d84d30196)) (q (w 0x293c4d481c31661 0x23c1d488c10896 0x22a4262840d06d6 0x23459e88b309a6) (w 0xec5a58b3f01a2 0x1840c18139013a 0x23e14d8a78811b 0xf4419b895f04f9)))))) (q (q (q (q (q (w 0x111c047852b1452 0x22cc26988c1081a 0x48604681830076 0x54629583d104f1) (w 0x6420b2c0fb17f9 0x6361ea83d71606 0xea409087c30792 0x48604681830076)) (q (w 0x18c0018a2314d1 0x1744071854707fa 0x1cdc06589b51276 0x23409c809d0d92) (w 0x23b2090c12106d6 0x174449d859d01c6 0x293a0c8c9b50196 0x134c0a841b1811e))) (q (q (w 0x23c01d8183011a 0x60c01d81211166 0x311408e4121811a 0x60c047808c82a3) (w 0x131c0c1808d14ea 0x48601d812103c3 0xea11dc9070d5d 0x21440f141e183c2)) (q (w 0x9161e481e0847b 0xff212bc3b10eb5 0x151c2c68617035a 0xe8c49d85d110f2) (w 0xec255875504ae 0x5c20d6c0cb04ca 0x2acc1d3857905c2 0x219c43c853b02c2)))) (q (q (q (w 0x164c0aa808b09ce 0x9e414082af1216 0x2604021806d01c6 0x22e065826507fa) (w 0x168c2b78415031d 0xb6418e81710aee 0x5fc14082150a5e 0xacc157802305c2)) (q (w 0x164c5598917074e 0x15843fd858710e6 0x32c286808b0ac6 0x1dc40c883b5075a) (w 0x12ac0d681910762 0x23403081830272 0x7841ba836b0242 0x37a045c2450076))) (q (q (w 0xd442f188070b3a 0xd2440340df8c26 0x16c424287fd0992 0x1ca439080df0e66) (w 0x1cb416c84e3111a 0x60c09c809d0116 0x7841ba812100c2 0xea045c2450076)) (q (w 0x7840468183031a 0x22e04582d1048a 0x1acc36280df1571 0x12e4047852a81bf) (w 0x121416c84490862 0x14aa0aac35b0ffa 0x101426485e312ba 0x55431b8353100e))))) (q (q (q (q (w 0xb6c54c80df0d76 0xab44e088790742 0x1acc35f837506d6 0x37c1d886ba81bf) (w 0x4e404e808b0d5e 0x48404680610306 0x22e122803b03c2 0xec04682450319)) (q (w 0x9040c181e10e5a 0x37e04e81210116 0x24ec0718a050005 0x1c84065875b0762) (w 0xdac045823b01be 0x18409c809d03c2 0x1d5a045c121011a 0x1e02030c08b00c2))) (q (q (w 0x37e04581210762 0x1324273821510d1 0x245c00f84c50086 0x219c1d2836b07fa) (w 0x27044e182ad137e 0x4e401d84ab069a 0x48404682650306 0x1db458b87810196)) (q (w 0x484271809d0e4a 0x7e06f80610116 0x37e045809d0e49 0xa34021801d09cd) (w 0xff44c08ab3122e 0x16742a3858d055e 0x1e0434981e30bc6 0xfcc06f82410eda)))) (q (q (q (w 0x12ac030801f07ba 0x9940c181390076 0x1adc0458121011a 0x76c56d401f8116) (w 0x27400f803c80c3 0x18c5df8002803f 0x79c48782ba8117 0x27660386ca811b)) (q (w 0x109203fc92700fd 0x25c206fc7ed17e6 0x2f6c3a141218766 0x2d7c5dd86728273) (w 0x58654a81d482ab 0x5fe33482530ea1 0x30ea0c1c1471105 0x2c03a418d832e))) (q (q (w 0x70c312418f800e 0x6464598041133e 0x1f720d6c23b0d91 0x78639987650482) (w 0xa10ac2531009 0xe54270423b892a 0x47c4418002848b 0x1040e1899e84af)) (q (w 0x9ce12088208083 0x69e1a189d9034d 0x30fc04581e90c81 0x7a42134279823a) (w 0xab661f864a84fb 0xa443a941298252 0xe82178c8c70d1a 0x219c4e042f385c2))))))) (q (q (q (q (q (q (w 0x12641a8846e85eb 0x6a423542f9893a 0x140c3b5432588c6 0x89443683a6869b) (w 0xe265b0878a86e3 0x2dfa155c2ab0e3d 0x175c309439582d2 0xd444aa8a4c874f)) (q (w 0xe541df8bc3173a 0x14b40db8b7e875b 0xc5c23f83ef08ce 0x2d4401d83ad075f) (w 0xec1d78b50875b 0x14ec1218032876b 0x3b42c68917044a 0x260c2f1826b01d6))) (q (q (w 0xefc5ce812d0c26 0x2f0c0658351076a 0xeb417082e3149a 0x1bd43bc83a9072a) (w 0x65c5bf40338e9e 0x122c56780030487 0xeb601d8b51072a 0x1f6c01985410e69)) (q (w 0x266a019c3ad0772 0x151c08e827900c6 0x4b430985e30006 0xefc3a68b9d155e) (w 0xe545a8803b0916 0xcc28386b10752 0x2d4401d83af1786 0x90c01d4033961e)))) (q (q (q (w 0x1a8c61687668487 0x9a4074859d156e 0x184c1d6c9830bc6 0xec58587db06a2) (w 0x203460843af8a0e 0x29345878b9916f2 0xeb420243cf9786 0xaac1e783af0692)) (q (w 0xe545a8850706f2 0x2fc0018bc3161e 0x2dfa1d6c3b9149a 0x10142f1854704f2) (w 0x2f0c5268b0f0076 0x27345cc42798006 0xebe1a883530e9a 0x2fc1d682790692))) (q (q (w 0x29345878b510076 0xea1d6cbc30772 0x2f0c5878b51075e 0x2bfc2408044875f) (w 0xd241d743cf84b2 0x2c2c3ed427984f2 0x5c21d7c35116f2 0x245c11285790302)) (q (w 0xb84171858d0a76 0x178c076826b01d6 0x32c2028983129e 0x5c628386f50ef2) (w 0x141c0b88349075d 0xf3c15580cb04f2 0x2d4401d83ad173a 0x2c3c1da8033072a))))) (q (q (q (q (w 0x5c65e183b9149a 0x4c409989dd0881 0x1a3412d896c8303 0x2e740c085070e76) (w 0x2d44099812d024e 0x2dfa0c0cbc3149a 0x9e65a8825b14ae 0xec022848116fd)) (q (w 0xed4019839516a2 0x17044ec874c808b 0x21ba1d6c73b15c2 0x5b44a283ad04d6) (w 0x744513808b0622 0x24f42b8871b09e6 0x9e4022823716fe 0x2e741e782ab0196))) (q (q (w 0xe5401d81710766 0xee45268b0f076a 0xcc00181811786 0xce001824316a2) (w 0x90c2338b0908d5 0xf2c5a8803b0006 0x12d41d140338066 0x175c5f082b0808b)) (q (w 0x141c3b341718b26 0x76c05541818e76 0x24e42f1859d0566 0x2f445cf83f50282) (w 0x8dc24583c101a2 0xcc55581f51182 0x113416882cd07ba 0x9e633287388487)))) (q (q (q (w 0xaae1678335169d 0x9b21d6c3bf0fd5 0x2ac5a7816908b2 0xcdc19940ab968a) (w 0x13dc07084d507f2 0x2ae01980ab1576 0x135416c832f169d 0x2ac20d8b450066)) (q (w 0xdc01c803c8157 0x252412d82a6806f 0x222c0b482d71136 0xbaa153c4e307e6) (w 0xb4456942d794f2 0x7c206816285d7 0x140c33441638066 0x140c3a2432f8d02))) (q (q (w 0x109405843338f8a 0xebe5a284070816 0xcbc09c81410699 0x1d941a887568273) (w 0xed65f980368283 0x2d1401982db0ffe 0xf3e09982e68773 0x166415885150935)) (q (w 0xc441f684070856 0x22dc3f688df0fd2 0x178c2eb85dd0b3a 0x1cec1a883cf1342) (w 0x2d141ee87530e9a 0x3140648536879f 0x100c2f18547023a 0x11dc03483530092)))))) (q (q (q (q (q (w 0x14da1e8c131064e 0xd0c06280c90092 0x151c45b811b023a 0x12620185e30bae) (w 0x1221f5c149169d 0xfac39d83cf0266 0x20bc1a880b1076a 0xf2c5a282ab0e9a)) (q (w 0xfe407f83d10c82 0xb9c4e782cd059e 0xdc36a873d053e 0x24e2024c3dd0066) (w 0x65c56540ff964a 0xc16c833708ce 0x1241e58b450726 0x12ec19243378e8e))) (q (q (w 0x96411884fb079f 0x2d40658aaf04f2 0xb9c5a28033006e 0xebc2f689a087a3) (w 0x2ac21c874d07da 0xf7401984fb09fa 0x49c14f83cb168a 0x1d1c02480e10d1a)) (q (w 0xfae19b82e7139e 0x2d3c0cb826d1875 0xfd65a2800304b2 0xdc1978b8701fd) (w 0xfde205832481ff 0xf741f580ff07ea 0x1a340938b450066 0x273c3a3804901c2)))) (q (q (q (w 0xf2c19b83d105ce 0x102c22383ec81ff 0x12407f8bf3132e 0xcc01b8b450796) (w 0x2abc36e871e8093 0x8dc1e082270bc6 0x2aac46084351342 0x90c2258b370e9a)) (q (w 0x7c15381ff0e86 0x1bcc1ee840b033e 0x3fe019804909a6 0x89e24088e31451) (w 0xdc16d80ff1729 0x112c113816281ff 0x150c46082eb04b2 0xd444aa86690782))) (q (q (w 0x90c39f86b10e9a 0x3fc1f782a70e86 0x1242698747006e 0xb5a024c3cb0066) (w 0xcc1e483cb044e 0xefc05f8b9e81ff 0xd4407488c1009a 0x1ea43e9812b0896)) (q (w 0x67c2068b37167e 0xfbc153824301fe 0x134c379841907e6 0x1424019803707ba) (w 0xaac3ef40ff8092 0xf0c4aa89f706a2 0xa7c0248503065e 0x2e2c5f989cf05ce))))) (q (q (q (q (w 0xcc01b83c9168a 0x2322095c39301fe 0xfc421c8b4901be 0x4ac1fa83bf09f2) (w 0x1f1c01b83dd0752 0x273c1e580490a06 0x2e2c05886f3080e 0x3fc1e48b450066)) (q (w 0x37c09688c88257 0xfd421c832f16da 0x2c409584fb09ee 0xf743798b8b080e) (w 0x1242818033006e 0xb9c1e583c9168a 0x1ffa095c0ff139e 0xb6c5f980e10896))) (q (q (w 0x21e45a083a50d4e 0x10042f185d70a8e 0xcbc5b680bf025a 0x2d14019803707ba) (w 0xb9c02485030f8e 0x2aa070c0ff139e 0x58e09580ff089a 0x188c1ff89930b65)) (q (w 0x17cc19085d70b7e 0xd4420383af01be 0x10e40b18b0d07da 0x2c45f983f509fa) (w 0x142401b83dd07ee 0x140c3be8333168a 0x273c14f83cb0092 0x37e070803301fe)))) (q (q (q (w 0x3a41a8836f0099 0x1a9c5a48b0d0162 0x13c41f880ab132e 0x37c1df83c10752) (w 0xb9c4e7812b01c2 0x1df437e87c7053e 0x12428180ff168a 0xcc25583dd006e)) (q (w 0xc441e784f88093 0x9e43f482590462 0x175c05a80cb116e 0xcbc5a283ff1346) (w 0xdc14f835112aa 0x2ae17389cf0066 0x32c13c83cf0461 0xb9c01b8b45016a))) (q (q (w 0xf7c3b540df8066 0x10f40b6845d18b2 0x169c0ab84250856 0x188c03182c10b66) (w 0x215440c8ac50fd2 0x253c1d281330b9a 0xefc18e831701be 0x2d14255841f09ea)) (q (w 0xc1d48333168e 0xa7c1a88955065e 0xb9c4e78033006e 0xf5446883be81bf) (w 0x37c27c83f5062e 0xd444aa832f0156 0xa7c5f982e7139e 0xea45a28033006e)))))))) (q (q (q (q (q (q (w 0x5a45a740ab8162 0xc0cb882c81bf 0x2d1406f83bf062e 0xebc2e940e1969e) (w 0x3fe5a284390d9e 0xd4403187131619 0xb9c09689550e2e 0x273c14f832f0752)) (q (w 0x3841e1838f17e6 0xc0198b4501be 0x1904281865a81c3 0xc2c18080aa8257) (w 0x2ae0708033168a 0x2c3425381eb169d 0xc2c18380030156 0x482055c03701c2))) (q (q (w 0xa7c188832f0272 0xaac58640e1939e 0x4861a983510256 0xa7c01b89cf01c2) (w 0x2fcc22583b881c3 0x10e40b74139806e 0x2c34031871482af 0x4b41a88717169e)) (q (w 0xdc19789550766 0x4e44e782e7053e 0x2c34034815082c7 0x7a40f5812b0672) (w 0x2aca0b7c9cf05ce 0x22c0b683471562 0x2d3c0cb816f03a2 0x32c0018163075a)))) (q (q (q (w 0xc5c188803701be 0x2d1409c82e7053e 0x22e05584fd046e 0x9e401c825901c1) (w 0x4e405584fd0116 0x11940cb8b4e8117 0x11b42f783af0006 0x2c343f489650b76)) (q (w 0x4e40458439089a 0x2d1414f83110066 0xecc1d2408b939e 0x17cc19785cb017e) (w 0x10e4106842504b2 0x13dc04a80b1076a 0x101c20584c509f6 0xb6423a84d50736))) (q (q (w 0xf5417389cf0116 0x2ac01b80df062e 0x22e0198049168a 0x111c1ba80ff05b1) (w 0x173458683db1032 0x183c1d2835101c6 0xa7c17380bf12aa 0xdc1d9808b01be)) (q (w 0xcbc4e780330092 0x3864aa82e6812b 0x1134586829f06a2 0xcbc01b89cf012a) (w 0xb9c0908954812b 0xb6207fc037053e 0x128427b847b09aa 0xcc1a48351161a))))) (q (q (q (q (w 0xa7c05580df168a 0x273c04a80ff01c2 0x2fca04ac32f006e 0x2d1401b809507ee) (w 0x30ea04ac08b0066 0x65c13689bd104e 0x13ec25c8b4f07b6 0xc192840b07ea)) (q (w 0x2d14055808b012a 0x2b4a045c0490066 0xcc04588710082 0x223c17940338092) (w 0x7a44ff40498c26 0xa5c14e81348117 0x28cc2ec84b2812b 0x2d3427f88250d8e))) (q (q (w 0x2ae132808b0d96 0x2aa070cabd151d 0x47c0704095812a 0xa4c4ff4095812a) (w 0x47c59481ed0576 0x1cc01a806e8157 0x27fc54f85af006b 0x2ac58a80f30116)) (q (w 0x1d5a037c11f012a 0x802045c693050e 0xa8c4954095876e 0xb8c1be40ab8072) (w 0x1b1409286a081c3 0x129424f846481e7 0x294c53440ff8946 0x1e3c2f88659167a)))) (q (q (q (w 0x1d44623806301d2 0xe8a090c0030d4a 0x49643c886707f6 0x28209acabb15a5) (w 0x2e8c2b240a18816 0x4e661f835300d2 0x58e03189250e75 0x2a6c00e80430a6d)) (q (w 0x20d408c80850446 0x18842a385570b1a 0x1dac26589d109da 0x1d5420283491072) (w 0x2f406983bd0db2 0x88c54d8162803b 0x2f42a3858d106a 0x10e400e814082c7))) (q (q (w 0x178c310840509de 0x1c843b483bd02c6 0x7633580d311de 0xa069c2f70715) (w 0x7ec087401d803a 0xea4451876882c7 0x8dc2eb840103c6 0x5be1fe89d70ac2)) (q (w 0x1aac2b18b5317b9 0x26cc0658b2907fa 0x1dac0ff80630d66 0x81c39087630a02) (w 0x7ee3ac80d1003e 0xfcc3598b2902dd 0x1d640fd83dd0eb6 0x12f425f876b0e42)))))) (q (q (q (q (q (w 0x34428081ff040e 0xdac0318763003e 0x2154562875883f7 0x190a100c11b0aca) (w 0x18c1008353078a 0x28443ab87610d66 0xbca113c0290056 0x16d409d83150dd6)) (q (w 0xbcc0198a588277 0xd2c56285bb10e6 0x1cec36680ed0276 0x1d743558721125e) (w 0x190a09dc6d90eaa 0x4e4019800311ba 0x90e1d8839d0ed2 0x190c1a988b91589))) (q (q (w 0x4ec121800300e6 0x4c22b8063044e 0x1d843ac86b3004e 0xac5088bdd0eae) (w 0xce2009c75b0052 0x1b6a009c013078a 0x18aa09dc04f01e2 0x43c1a642279056)) (q (w 0x50407c81f10e76 0x1b6c03b80750692 0x18c071804f0402 0x4c3ab875b0d66) (w 0x7c4087876a8487 0x50400186430a06 0x3a4100834906a6 0x89a100c7570eb6)))) (q (q (q (w 0xd4c321800300e2 0x18c2b28855158a 0x1c82143c75b0026 0x1cec14383fd0676) (w 0x2ca41218201050f 0x1d5c35980630d1e 0x1d5c03182868403 0xfcc43d8a028487)) (q (w 0x90c143c5030ed6 0x4c100813b0d66 0x89c143873a8487 0x90c19c800300e2) (w 0x4ee00982010276 0x22d450184810699 0x1dc10581cd0e76 0x1b6c1bb84c7086e))) (q (q (w 0x4ec3b0840b11f2 0x4d2009c7590026 0x29f40eb40778082 0x1dc3b44135950e) (w 0x7361ee88708277 0xe82100c8710c49 0x13643d342278762 0x71a121c7990f9e)) (q (w 0x71e15982af03b6 0x16e2143c1691661 0x21e41d0429d8c02 0xaae16d81ba854f) (w 0x146a16bc1770605 0xb8e2e888790b3a 0xbae0d0831b0921 0xbde53e8a7912f9))))) (q (q (q (w 0x26aa180ca671205 0x29b415d4307903a 0xc861d889d08617 0xe9219bc0cb0f3d) (w 0x29ca1a5c2e10762 0x18aa0b1c1631142 0x9c2b4434d91ea 0x91c111402d805a)) (q (w 0x5361db814c8717 0x28fa1abc3571209 0x6dc24f438f9832 0xe3c46a8af31442) (w 0x1c643df8a27021e 0xe4e019803b08f2 0x1c641c981eb15e5 0xe4e28187e304ca))) (q (w 0x1a8c41483510f19 0x1f8c1ee83f30f5a 0x1d9c1c987db0a06 0x2bcc0de81bf0a5a) (w 0xe6e0ed85030fc6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,174),(4,15302230151),(6,15302230155),(7,15302230163),(8,11543904272),(9,1094503914953367616),(13,869297544769175725),(14,5030619471559233034823523358998559),(15,1917106),(16,1324114368224616471),(22,1058448728514551943),(24,129208119345182),(25,2039994),(26,435807790716356108556700885127),(27,1523798),(28,1581239),(29,1982698),(30,1491030),(32,1139547611231649965),(34,12618090908758831423510),(36,279805582297415733729571758112),(37,8929066404872709161106),(38,29319845686869884500394006),(40,96768768655499),(42,8965964399369407094918),(43,129207784136843),(44,76473450479738993033724076),(45,12618099930801560543254),(46,12322933991431280402446),(48,96218407903247),(55,842269347316768798),(59,1139547611231650008),(61,65288783350142316842197135),(62,8523413677836462317741),(63,76171514199764861837574320),(64,1139543212648243401),(66,708186330525489717430808944659),(67,460550267830307604527801688089),(68,68623707732133345900019043124610875426),(69,864776895597092923),(70,869290946961080462),(71,139103456174267),(72,65289816507427531120648328),(73,299615645461932311582263738393),(74,1020135437826175645975857856537),(78,1134986279256711183),(80,1094503917570711699),(81,1094490718129545350),(85,9335169500118231785624),(87,1589801458478759958),(88,138553901662310),(92,139104596238397),(93,1012654900665982928595003260938),(97,869295894897623185),(99,9335174031210683621558),(104,128655746875456),(105,136128400686889749762659555718424179056646),(109,4464630027627306311705),(110,15237447501882203758617),(111,16913309882),(112,846853145309207049601808482311),(119,34457485285851971472023562),(121,1080949679992610849),(122,1085496716772614289),(126,12618009843415447429145),(127,72846488553457116522078378),(131,14757953769650516557876),(132,1139543209426657425),(133,116010960470195),(134,1053947878404202585),(135,1139543212648169648),(137,71636972226331059042861204),(144,86447346525261846580297759),(145,105563586428961),(146,1022573837773095336522956595222),(148,86443509197128211359801366),(149,138550948528144),(154,8412557567510642303118),(156,255044967754003262176997064721),(157,76473524199155796305444928),(159,10201727009),(160,1080969470195408960),(161,19647110820264355939172366),(164,106114483200145),(166,12618117929805699014681),(168,279803768244540444497489870862),(169,12215058455),(170,85772107784223),(171,1612416770911297606),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(176,76171182131347187582713998),(177,5132063721132262641663872142262416),(178,102816284008587),(179,95117554827398),(181,16242262243),(183,2821375053978210499967553649848489409566203918),(184,37634927289503532384265300704648922888827710996509),(189,8523413684433464967302),(190,126456052375686),(191,9150422813657874776121),(192,133053793386560),(193,869290946961055897),(194,15237276345301798739990),(195,63475173277808086433841299),(196,239478555724302879372056982676053456799775627191435274),(197,9335174027361922941128),(198,8671005642625155195053),(199,9866182799),(200,9335174031210213818588),(202,15704997989),(204,1139536062600921227),(207,15704997921),(211,12323073621712031006734),(212,1941675),(213,1053944578930204810),(214,1116998272918429726),(215,1094503917570801798),(216,9335151504965672435899),(217,136355683713113),(221,12618009843414642122777),(227,792352958149339777467081490464),(230,16980418653),(231,127005942538418),(233,869298093920854161),(238,7870367244415686452791706793541649),(239,1121499123901980838),(240,9150666030035837517881),(241,12987052816778924843040),(249,1135035761911275692),(250,139104932995265),(251,139100771729565),(252,106114751537264),(253,8966171578147009585216),(256,139102986330284),(257,16913350752),(262,102266796662930),(263,1062978718233125037),(264,133053122240658),(265,1085494517279613073),(266,299615645461932312132623532057),(267,6957173539756478022558477596229657),(268,106115422724241),(275,12618117935304398225478),(276,15237537589268316872726),(277,128655343878160),(278,138555109113945),(285,12953542829),(286,11843354684208932642848),(289,12987624847049795174432),(290,138555110105305),(292,11806208973589042167833),(293,11806208973589243486237),(294,8296213655892576140887563882962958),(295,1000285777286411091199117246489),(296,11806461178465904492561),(298,1135035758756839558),(299,106114483200033),(307,15704997955),(310,129206173704365),(313,96718677800160054364004384),(314,6899906540717217112215),(316,138550948839478),(318,1058442131310518411),(321,15054083459546891345990),(323,15705350330),(325,7084252354570109820987),(334,45943645779875041280000025),(335,16912957518),(339,1860035030454779974),(340,1135037410910355612),(341,12618469216075332902937),(342,86443509197128211426959382),(346,139103992914077),(348,36574286124867380379582496),(355,3189124992620875076991142087282901426303549446),(357,14794739153262386675778),(361,1135035761842987039),(362,9298280512273448853643),(363,9150666051479267565703),(366,3579060206902842753046),(367,1094477526070321287),(369,849264650346164774728439889952),(370,12027736546106405347334),(371,16912957470),(373,9298240006267967332527),(374,36574286124867380446691360),(376,1135009371148263485),(377,12618036865563303231567),(378,770075177110709532652544131104),(379,1121528813870416044),(380,911200040096166663786538475568),(382,133605830877331),(383,127558852821201),(384,8670996641473952604302),(385,1117024664487215270),(386,1139539910891774106),(387,12359827493323199086609),(388,132506990485680),(389,8412584595155787833504),(391,1085496717980688557),(394,1486246156249423882),(397,1058470169796796589),(400,106390084357094681826557981),(402,15772434634),(403,3579082724898160984081),(405,1040455772226904199),(406,2028471242300489109506482273075206),(407,138550948593688),(408,34156139256653302219358225),(409,16912957541),(410,1121528812594897041),(411,1089933785677684759),(412,12886081569),(413,133603213631642),(415,1058452027854921882),(421,103367622153040725921095702),(422,71031291772857638706036870),(427,76473561187229983676276912),(429,1085492868750647441),(431,34155069282441684479819793),(432,1040432681274704047),(433,581900734135753303782763716747),(434,113643491678320666228826199),(435,76170997623352613364146330),(436,19647258394216945615585294),(439,1271282688770091462077457424766480533688680471),(440,26297162157928486757777430),(441,1522279351851835410),(444,133053189316722),(446,103375628089502813068115986),(449,123616834470152191827386402),(450,710614156725252678529719926816),(451,10884029392041627942946),(452,1080990361923018823),(453,11437526291493953937430),(455,9335137998015148032176),(456,133605831123122),(457,133057081131067),(458,16242221242),(459,1139539913173590189),(461,1089976674819129403),(467,15200626076826783572000),(477,138555110015096),(479,1121521666105114777),(483,12215222326),(500,307039356319737415769300418588),(507,133606435250378),(510,10551929453568162258958),(516,869297542688546940),(518,15705358563),(519,16242229475),(520,136355885326525),(521,139101174456492),(523,206716307021912),(537,1044962119425318983),(539,127008760971398),(543,1139516820946133137),(553,9335137998015349522633),(554,9298276032309361516649),(557,12212194982943049449538),(559,828762948562706598),(564,127006881923177),(568,1094503914618151051),(569,9298276039463033012434),(580,824242854582894678),(583,102816283992218),(584,9298240006267967209642),(586,106115422871725),(598,11806461178467179749408),(601,1094477525197996179),(603,139103993348301),(615,36574286156395326617550880),(616,56826413437437686706446470),(620,12987052816778589241376),(621,1139547061408858300),(623,9335137998015013806255),(624,138555110105300),(629,138554170064950),(645,1837536825339363386),(649,101167351849095),(651,37783396393906147640672288),(654,34155991763778151360233489),(658,1058470169796780186),(665,14351864145614343323654),(666,1860017436120989718),(667,163425615864559321056148537350),(668,869298093920813089),(669,14942159955973048975366),(670,15089733908562725388294),(674,3514655),(675,3547423),(676,4464580488031405129753),(678,3481873),(679,125356607897750),(682,3514649),(683,3547417),(684,102814740168782),(685,9335137998013805895825),(686,188022327369750),(687,871585959133831136440144814112),(688,3383583),(691,1116998272918749241),(692,1058448728514674830),(695,14499591248083033849922),(696,139103992946861),(697,846779546028261515),(698,1026923531391418510),(702,55012581810496695578968118),(705,842269349196734603),(706,29319661219450040407744537),(707,3449143),(708,1121528813870252205),(710,3547447),(711,138555110080632),(712,80273610948675),(718,3547457),(719,76473745668182069678473425),(720,16926990841650492131713038),(725,15052993570294320398402),(734,24181431311140196295327758),(735,3514703),(737,3187027),(740,8929061901822569136274),(741,3514711),(745,132506923581645),(746,1094477526070108243),(748,842269899086971035),(751,1062978718233223341),(755,1116972981198831736),(756,842269899086766219),(757,9150670557278186627245),(760,10551893412126692425745),(764,11806208971389213605905),(765,828762948495417479),(767,127008760971407),(770,1080966727188471920),(771,3579064710499651502097),(772,4612122915974116999197),(774,127558852821209),(775,3579060201952221806617),(777,12987016787981637378080),(778,16644243545),(780,828762948696744074),(781,1116992773347090489),(782,8744815161660094955674),(783,1121502421899804825),(786,15302287532),(788,1026924081684275354),(789,1058448728716075162),(790,1094503917571096746),(792,134702188167317),(798,34155069282443883503075345),(817,684627416971264024),(826,11543969816),(835,34156139261156903793066016),(836,4464548965583463874585),(853,26297162157928485549760526),(854,139104530301141),(870,123615100291544634567647238),(871,131957033582792),(875,837749804301860922),(877,864771402066083904),(882,1409110),(887,23879015370781403396653070),(889,134156727894237),(891,1094478076094660755),(897,139100771664029),(901,102266796138550),(902,1040428282691068039),(903,8892389092256518381710),(904,1058449279075868826),(905,1085496718114807950),(907,26599578080260235488075790),(910,1085463728604979342),(915,1139542659805175920),(970,26296202859679909463449626),(971,13577853039091116417041),(986,15436447846),(998,842273747041968275),(1011,1058448728514207819),(1012,12322934001327489499206),(1014,3383655),(1015,2629919),(1016,19647258430245742634549270),(1017,1117019159009239136),(1020,1072112597870639041122626953241),(1021,3449209),(1022,596758433233301074223644999712),(1023,1094503917638443206),(1025,29319698112943136232964110),(1027,36574286124865180886564896),(1028,12986944725439260139551),(1030,1292586425275514912),(1031,9335169526511208620205),(1032,1040432681274515591),(1034,1080943081916342302),(1036,3481959),(1037,8633913992245169733770),(1039,1544801200426909752),(1041,125357010575502),(1045,1094477525801844870),(1047,76171292834334579537576138),(1049,1085496714558021771),(1052,1139543212648366288),(1053,9187564045425672847533),(1054,1139539913106481325),(1055,9187564043226314105007),(1056,1139547611231568050),(1057,1139543212648317130),(1059,1085492866535792815),(1060,851266649557827642),(1061,1121530463808848073),(1062,80273610948694),(1063,3514721),(1065,73450582312183234219262006),(1066,3481935),(1067,1292586425543950368),(1070,1134987379708313724),(1071,80273610948704),(1072,102815746203675),(1074,1040432131049119914),(1075,3383607),(1076,36574286084320138514333728),(1077,1139540462862180509),(1080,16980418780),(1081,3449175),(1082,2810143),(1083,1292581477405999126),(1084,3383639),(1085,1139539913106366621),(1087,1292563332980850710),(1088,26599578134329822517215302),(1089,869290946961080477),(1090,1139516820342284448),(1092,1040432131183337622),(1093,139103523545288),(1094,136351656386614),(1095,2892119),(1096,16912842876),(1097,34155069322960886986653713),(1099,14315123807345938333762),(1101,16980418748),(1103,73449143452635238231269527),(1104,1139543210836074669),(1108,16309330098),(1109,129205166882877),(1110,1058448728581857446),(1111,1062978718233223343),(1112,1085473625686343855),(1114,1094504467595583658),(1115,3383631),(1117,34155733468823776454246414),(1119,1044962120432017583),(1122,1040432130981970062),(1127,571996609764109550677930729494),(1129,86445058993886516537311264),(1130,1117025214578606256),(1131,1035930179346415643),(1133,842274297670213779),(1134,8670811983992216232071),(1135,3481969),(1136,1089974476467519658),(1137,129206173802669),(1140,1693488165703065656),(1141,1094503916228755635),(1143,1116998272919207993),(1144,9150670557827942441133),(1145,13872496542762075086873),(1146,98416425255046),(1147,129207784259693),(1149,13872496541113814548536),(1150,1139543212648317098),(1151,1508768004556062768),(1152,8966135548799832473746),(1153,1058448728581857422),(1154,1139544862318485724),(1156,129205167063182),(1157,19647258430258388293386262),(1158,1040432681274695830),(1159,103915594293390),(1162,1693488158186602552),(1163,11437373169657520209951),(1165,1693481561116835896),(1166,1657454966879428688),(1168,6567734513308464062525),(1169,13872496542762007986201),(1172,788210208669253766),(1175,1094477526070509718),(1176,1094477526070542490),(1177,129205167079578),(1178,12987016787981636993041),(1179,34156139369260889183739936),(1180,12986944727638752886809),(1182,139104597278893),(1183,1292586425544015904),(1184,10551929440923711389721),(1185,1094498968359362743),(1186,16926990841650492131688462),(1187,11806479192865420607517),(1189,1121528813870252208),(1191,29319698144468883111936022),(1192,869298094524833945),(1193,34156139261164601313984526),(1194,3579060207452397232153),(1195,29319698112917294823981070),(1197,10551803340134145040406),(1200,1099011914909311159),(1203,129207784300683),(1205,1094478076094898330),(1208,29319698112943136233275424),(1209,1544765462205054998),(1210,102815746965565),(1211,1396214294534086678),(1212,16926990841650492131721238),(1213,16174686381),(1216,10551929453568162258970),(1217,29319698112917294823981078),(1218,864776898751496253),(1219,26599578080260235488083990),(1220,26599578080272879938953242),(1221,12987052816778052313120),(1224,1040455771018903687),(1226,9335174031210683580598),(1227,1094503917638443208),(1228,1116998272918601785),(1229,125356071026830),(1230,1121530463808970968),(1232,12987016787981905813536),(1234,34155069304946488477171729),(1235,56220363783318729667117082),(1236,9335174031210750705864),(1238,15772115115),(1239,34155733468823776722681870),(1240,1134992876326101023),(1242,12617969311018801094687),(1243,15369502753),(1244,12483657786),(1245,102265051004955),(1246,792729753094414482),(1247,710654055225011279457386168352),(1248,1020139065046356348182167224352),(1249,849303339624973870246088081440),(1250,7626953570371634206016490371997718),(1251,710650428004830577800832614425),(1252,1080966175620202523),(1255,16912957536),(1256,12987070831177165439005),(1257,1292624905967648790),(1260,12322934001327489499150),(1263,11806461196059701379097),(1264,1085494518957547718),(1265,1085473625686147217),(1266,1135043460841439346),(1267,132506990485703),(1268,1026926829792256135),(1269,8412584590757808431250),(1270,1094504467595583690),(1271,1504253408134668358),(1272,125356138160300),(1273,8296332496021207130562548075782162),(1274,103375628089503363965288518),(1275,1134986279256858705),(1276,86749098369333628722675744),(1277,846779546095444141),(1279,1409054),(1280,9335169527061300076717),(1281,12886310976),(1283,824256600088977543),(1284,1135043461848514738),(1285,842274297670353043),(1286,1058449279075877039),(1288,1094503917571063974),(1289,1035933472713662528),(1290,1094503917638443174),(1291,127008760193063),(1292,9335142475223409205418),(1293,6862977020473640075402),(1295,1139539913509134509),(1296,1139539913509036205),(1297,842269349196808334),(1298,824254950485901447),(1299,1139543212648366256),(1300,1139547611231781052),(1301,12483657843),(1302,1058470170803527855),(1303,1892581),(1304,1040455770549117063),(1306,96768768532615),(1307,128653061865561),(1308,10552181672741024563231),(1309,26296534923593984359268377),(1310,132503030849566),(1312,95119232442398),(1313,1085496717980590253),(1315,9187564043223696793773),(1316,596758434229920705695758803117),(1318,16241868830),(1320,1139544862318485692),(1321,1058442131310518414),(1323,1139516820946280621),(1325,8744810635517526139046),(1327,1135033558256771143),(1328,614091105974070521880817033383),(1329,601696894284350887331099623488),(1330,710654055225011278907630157849),(1332,16644407416),(1333,1058442681200779430),(1334,8412584596256037666991),(1336,1139543211641364653),(1337,9335169527061702738093),(1338,139100838912178),(1339,1062978719843836079),(1340,1859756),(1341,9150666051479267631279),(1342,15302230183),(1344,8892357562661080481958),(1345,123615100178952994481725446),(1347,842269349196734606),(1348,1094478076094898346),(1349,1094477526137757831),(1350,1026921882392559766),(1351,12886147105),(1355,1040432681274720431),(1356,126449676247070),(1358,15704883306),(1360,125357010542730),(1363,1409102),(1364,1409120),(1367,102264782405655),(1370,8966176069101918019757),(1372,6442901527),(1373,16711983320),(1375,138554706690072),(1376,1099011913835569335),(1377,1139516820207960209),(1378,12322888959833724805134),(1379,1067480117562171565),(1380,1139539910891790493),(1381,15302230187),(1382,131951596798041),(1383,132506923409578),(1384,16107307089),(1385,1139547611231715500),(1386,1396207697397170198),(1387,139100906020960),(1391,1000285777286429105597358293021),(1393,1085492866535792785),(1395,15369650290),(1396,1139544862049657005),(1399,1139540460714811570),(1401,16241754226),(1403,129758144528556),(1404,9150404794861318774800),(1406,828762946549137542),(1409,1139536062735409306),(1410,123314123386407213708361757),(1413,9335137998015148195985),(1414,138554572750960),(1416,138554573144176),(1417,113643491624268673533354039),(1420,139100905775162),(1421,16107536496),(1422,1099011914909302966),(1423,1058470169931014317),(1424,115459056443467),(1427,111612981035178),(1428,12886179873),(1429,105565599457344),(1430,105565599539264),(1431,15302271147),(1432,15704998060),(1435,15704997966),(1436,139103456207037),(1438,136355146842232),(1439,15704997918),(1440,10551974491763392094230),(1442,16913350842),(1443,16912957547),(1444,138548935098401),(1445,128655344189494),(1446,16913350686),(1447,16912957612),(1448,16913416378),(1449,1042415336882693115867868577814),(1450,10470162465),(1452,9335174031757284933784),(1453,864774697848676383),(1454,83569393803297),(1455,85772108308513),(1458,9298275991627162722397),(1459,76170001260458759630487658),(1462,1134990677303369817),(1463,9335174031210213769409),(1464,131957100331120),(1466,128658297012326),(1467,1026926830597415051),(1472,16912842867),(1473,16912375894),(1476,702645111263797276),(1477,1099011915513651410),(1478,12322861933837510909966),(1479,100949106403997718168084494),(1480,71031291808897980798419078),(1483,102264246001680),(1485,102264782872600),(1487,128655343943704),(1490,100949475365900790123339790),(1491,22951780374),(1492,127008895680684),(1494,842273747645841542),(1495,102262702284858),(1497,11806956639297712128032),(1498,76170812822621860919967776),(1499,138546787590233),(1500,138554572169328),(1502,1035907086716551249),(1504,136351925117048),(1505,16241868896),(1506,16644407385),(1507,126456320385126),(1508,131953878524016),(1509,136355548889177),(1510,136351925076083),(1511,136351924822074),(1512,15704997984),(1514,15680241426590918516753),(1515,58034047809302028981575737),(1518,126456722677824),(1524,12483190862),(1529,1135033562417520711),(1530,9298023790046486437952),(1532,864785692964954143),(1535,16175112400),(1536,129758144512187),(1537,96218677297201),(1541,128655746220065),(1543,1022423230030520473),(1545,571996609764109550677863374870),(1546,1085496716772638750),(1549,131947905556510),(1550,1072180897788982561040507330582),(1551,106689880549023540245159958),(1553,10551893430268634284049),(1555,100059920646177),(1556,9334921799391759433903),(1559,824254950485975175),(1560,125356876283919),(1561,11812552719),(1563,6714966154390892969998),(1564,1085497817761079469),(1565,1035927981665935530),(1567,10551893412126692392977),(1568,8929264559408224190609),(1571,10551803340134145040398),(1573,215419400557778545337688121373),(1574,129205166981262),(1575,46848790428935384109146126),(1576,1139543211641249949),(1577,1085470876840091821),(1578,96722736381154319414001696),(1579,12618117929806504124441),(1582,11806974655895244832800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c641cd81e715e5 0xe7612c82308737 0x2bca1d6c2650065 0x1f8c38c803b1442) (w 0x1cd21d7c40f0a06 0xcde38c8379066e 0x1cd40eb8175075d 0x1c6408d898100c6)) (q (w 0x184c3c6439b8736 0x15842eb80330366 0xe4c3ed87ad0736 0xea1c9c79f0e9e) (w 0xe6e38c83930342 0x18c07f89d90fb5 0x243c0de81c30622 0xc6c470840f11c6))) (q (q (w 0x159442a8af30e32 0xde419b81190f1a 0xe6c3d687190076 0x60c57943938726) (w 0x49c33e87670d46 0xe6e38c812d0266 0xca418a83ab08b5 0xd0c2018405007e)) (q (w 0x153442a85d700f2 0x1a461f85650ac2 0x10c077403f86a6 0xec3888b5080f3) (w 0x3fc0a887da8653 0x238c61d83110f1a 0xe6c01d8379066e 0x70c0db81bd0f5a)))) (q (q (q (w 0x1c64579890f00c6 0xec15a832881ff 0x27ec3a780e90d46 0xe6c1c980e30e32) (w 0x54607f8af30f5a 0x140c3f185710075 0x5440da827b0e9e 0xe4c0718af301fe)) (q (w 0xbfa07fc7ad0736 0x1b1a0a8c589088e 0xe6408940ff81fe 0xad60de8a788227) (w 0x280a194c5c706f9 0x5d40e8803903d6 0x74415a8276866f 0x10e447f42b582ea))) (q (q (w 0xac1aa84350686 0x7a426883110c86 0x1d7c31281bd04da 0x7440ed856900c6) (w 0xcdc3b281750eae 0x2bf2015c0390342 0xac486851306c6 0x5d42b4875f040a)) (q (w 0x15c36d402b8072 0x18ac15a8099185e 0xe40d0802b1112 0xe41368a028057) (w 0x2314029817503a2 0x1d2029c0390db6 0x14c501800b03d2 0xe40ba88c503a2))))) (q (q (q (q (w 0x65c53c843680a7 0x602029c05302ea 0x2224029802f1422 0xbe01581750072) (w 0xe40e88a3114c5 0x6fc45a405382ea 0x102c0298b2f1406 0x60401780390ebe)) (q (w 0xae01c87050056 0x6ac0b380cd04c5 0xc1c02e402f8072 0x15e015803a80a7) (w 0x1d402881eb0019 0x60601c80270ebe 0xac0c0892f01a1 0xe4382817500ae))) (q (q (w 0x2a5c42383608303 0x140c294876a8357 0x296c4f884bb036e 0x28c416f88890e76) (w 0x74402886db146a 0xac38281750ebe 0x34215ac03900ae 0x7240fe81bd1512)) (q (w 0x60438280570056 0x6060c782b50072 0x75c46281b51405 0xe438281750302) (w 0x1c140f48a028303 0x7a0dac1810072 0x14438686db0412 0xac02b8181036a)))) (q (q (q (w 0x15e01c870502ea 0x19e20c0c2c70231 0x3fa0dac6810a02 0x7f616d81c99422) (w 0x19ca15ac99501fd 0x52433a42c796ba 0xa5e14b8c2885bf 0xc1e31f80690e49)) (q (w 0xcde32c80690f1d 0xa5e14b81e70825 0x4c43d743438006 0x253a1b1c6c90cb2) (w 0x15421bcc2e106a6 0x107c312437d90ce 0xe6e26380fe8727 0x1e821d5c84101fd))) (q (q (w 0x1da43ee863d0196 0x1c44f588470cb2 0x12cc3c781d903a2 0x1b2413d828104fe) (w 0xebe49887370f86 0xeba1dac87f187d 0xebe002893102fa 0x29a4481829b0775)) (q (w 0xa613d81d10052 0x9ec01481bd14d1 0xa613f83af1056 0xd5434388f70075) (w 0x28940398659025e 0x2a0460187dd0d92 0x84401c81730ed2 0x103c3c787c30502)))))) (q (q (q (q (q (w 0x84613d80070052 0xa42c78a1914d1 0x84610885e7040a 0x103c10889670075) (w 0x29a2014c27f0052 0x163a108c27b0536 0xd9c0d080290816 0xa60d0821114d2)) (q (w 0x9c450687c3108d 0x1f9c19842118052 0x27ac3b4812f1126 0x38c3e182110fba) (w 0x9c4506809f0f1e 0x1cc32c86c90052 0xa4027809f0bce 0x1da409783688423))) (q (q (w 0x63c4de81db13d2 0x1f0c03186c900ea 0xa04014804f01c6 0x19640d0821104ee) (w 0x1cc07c85e6825f 0x4be014804f025e 0xea108c3430775 0x2c003801f1056)) (q (w 0x179a198c12f04ff 0x8421aac07300e2 0x4bc01d4211825e 0x100c25f8b2086cf) (w 0x21542eb85ff171a 0x15942b087cf02da 0x32c1fe8139076a 0x7c0ff82070e6e)))) (q (q (q (w 0x1ebc1a987a100c6 0x18c406c43698f1e 0xea430a8027004a 0x255c2f3814f0a56) (w 0x13c07b8271079a 0xda400f83bb01c6 0x1b2403187af06a6 0xd9c1b186590f1e)) (q (w 0x4bc19883550422 0x9e25980fe804b 0x5040018ae30269 0x32c0b7804d00c6) (w 0x1dac0ff82070e42 0x190c0688501003e 0x1d8c3af86b3064e 0x2a1c501404d8eae))) (q (q (w 0x18c03480030c86 0x7fc103872102de 0x1acc280801f0ed6 0x3a439d87570ec6) (w 0x2c12026c6b3009a 0x1b408b8a8305ba 0x3940708a8281b3 0xea41d8813a81c3)) (q (w 0x190c084862481cb 0x38430986070eca 0x158c2b088730bae 0x1d643af87550db2) (w 0x3641fe40e18eae 0x170c07280e11302 0x32c16e8b05112e 0x34400f82070e42))))) (q (q (q (q (w 0xf745fa83e107ca 0x2ca42558757009a 0x1d5436c868f0d66 0x1363ad87590eba) (w 0x2ad40a0836f0e75 0x12ac41187131406 0x1d643af87550db2 0x1c3c39d40e18eae)) (q (w 0x253c07486430282 0x4c07089870272 0x1d64347875717ba 0xc59486b30eb6) (w 0xae026802b0ec2 0x280c0488a53029d 0x135416c830d0026 0x19ac12c84fb09fa))) (q (q (w 0xea41d883b30ed2 0x1d643af80030056 0xbaa048c04d0eb6 0x102c063831b05ee) (w 0x1d7c09c87610066 0x3863ac87210196 0x3843218a531405 0xc070c0130eae)) (q (w 0x1343ad83b10ed2 0x1acc3ac80911652 0x190c0ed803e81cb 0x65c529898303aa) (w 0x1d543898a030282 0x1d5c22b875f0eba 0x1d5c16e8013007f 0x32c07280030eb2)))) (q (q (q (w 0x1d6c02680910e42 0x2463ac86b31652 0x1d5c16e803f0005 0xac39080cb0026) (w 0x1acc026875b0eb2 0x1c4c367402b9652 0x3841fb825909fa 0xb343af8013062e)) (q (w 0xecc3b4866b0006 0x13401583a90762 0x1d643598b290eb6 0x21c40c8402b8122) (w 0x17fa01fc4d30de6 0x1634511822502da 0x106c2e886250006 0x7fc1d4860d136a))) (q (q (w 0x242c0fd404d8196 0x64c0ea828105a6 0x32c0ff8629092a 0x189410384eb007a) (w 0xbe40ed8003003e 0x13dc11b8b110872 0x13455d84fb133a 0xdac1eb8b530c06)) (q (w 0x32c10181ff0982 0xfc275803d169a 0x13600f8033040e 0x18c2ff89d307f9) (w 0x3ec12a40918196 0x64c0ec8a2302ee 0x47c18582d281c3 0x3842ff81cb0122))))))) (q (q (q (q (q (q (w 0x82c0ff86250006 0xfc2758b4d007a 0x107c00f8033040e 0xb4c1fe404d809a) (w 0x2d34070849500c6 0x151453c80030123 0x2d3427589170b16 0x8dc01e801f03fe)) (q (w 0x23c574852881c3 0x13e4070808f94f2 0x12ec01982070416 0x6c2070c01f009a) (w 0x237c17c40e58832 0x2440e8856503b6 0x24658882030326 0x4263c885010f11))) (q (q (w 0x39427580910005 0x10b4223844b14f2 0xf410580e10872 0x13425d8033040e) (w 0x40c077404d803e 0x75c2a38a388123 0x38630980030bc6 0xb8452f85010f91)) (q (w 0xa440b840e58212 0x1934322865b0472 0xac31a85610c72 0x3dc3ca8981134a) (w 0x7ac3148b1101c6 0x30ec0f381bd03d2 0x2aec31280030326 0xb7407281ff0752)))) (q (q (q (w 0x13ac06581090406 0xfc5a68207007a 0x134206801f0066 0x2ffc031857481df) (w 0x38c2a38b1107fa 0x26242e8834906a2 0x80c07783a5129e 0x4245a684eb0196)) (q (w 0x134206803f01ca 0x7c0198207007a 0x187c0f381f281cb 0xb4c09681b50006) (w 0x2d3410180e5023e 0xfe026840d007e 0x27fa026c2c70cd5 0x4fc12b82df025a))) (q (q (w 0x7b430f40e596be 0x40e0f4899a81df 0x188462b85d51245 0x3fc10387f90ba2) (w 0x4be0f58a6a822f 0x4ee1a98857187d 0x3fa0a7c8b501fd 0x130407f416f8986)) (q (w 0x64626280fe82e3 0x3fa0d8c40b01fd 0x12ac0b541cb9056 0x7ce25d80fe82d7) (w 0x3fa0fdc4bf01fd 0x135c07f421189a6 0x9561ba80fe8473 0x3fa138c37701fd))))) (q (q (q (q (w 0x135407f4207840e 0x82e10580fe8523 0x103a104c20901fd 0x250c07f42cd8956) (w 0xb7e23980fe85a7 0x3fa17cc7ff01fd 0x1ab407f430b8722 0xcc64f680fe861b)) (q (w 0x3fa1aac4ab0b91 0x214c07f4363905e 0xda637b80fe86cf 0x3fa1bac4ab1401) (w 0x265c07f43779412 0xebe2558a728723 0x3fa1dbca8b01fd 0x28a407f43b992c2))) (q (q (w 0xf0e25584da8783 0x3fa1e2cac101fd 0x26a407f43c99202 0xf4655a80fe879f) (w 0x3fa063c0c701fd 0x12ac47043e58c5a 0xfb658e80fe87d7 0x2d421f8cb8b01fd)) (q (w 0x2dbc07f43f58956 0xfe62558bc287ef 0x293217ec2fd01fd 0x12ac0d943fb8956) (w 0xffe47580fe8367 0x3102201c93101fd 0x227c07f440b8956 0x105650a80fe881f)))) (q (q (q (w 0x3fa213c96b01fd 0xcec07f44318de6 0x15602a80fe8677 0xea025c4ab0095) (w 0x12ac55f403b8956 0x28e05180fe887b 0x3fa220c8a901fd 0x2b4c07f40418082)) (q (w 0xe5625583948887 0x3fa050c0a101fd 0x12ac0b140138026 0x1de03b80fe82c7) (w 0x3fa222c47101fd 0xac07f41af835e 0xfe01f80fe8057 0x7d40f7807f1161))) (q (q (w 0x3fe1be80d480ff 0x25c2061c14b0185 0x49c36141f586a2 0xd0c39c437d8d3e) (w 0x1abc0938728889f 0x220c1e344518d16 0x1c82228c451023e 0x11460018451184e)) (q (w 0xbaa22cc36b02e1 0x25ec184445b8362 0x11760b4888b090e 0x133a237c80f0005) (w 0x11c659e8bd1021a 0xd241ad84390246 0x11bc0a788a10946 0xa840de81b70992)))))) (q (q (q (q (q (w 0x14b46288a71127a 0x121c186816908ba 0x11342cf84a88247 0xf041f781bd0316) (w 0x5a409180410422 0x29c40194123890e 0xa86237818b88ba 0x29221e0c03b0245)) (q (w 0x6f41e082a1090e 0xc091818b075e 0x62e4f389e08247 0x861108021043d) (w 0x1665288b3900b1 0x2a3c15185390005 0x2d7c35d421f82aa 0x87e10f83f30543))) (q (q (w 0x18c405980970735 0xe0417940978732 0x22643c83510112 0xdbc059c0331119) (w 0xf422887230da2 0xa9a1c0c3510e3e 0x268415a85d7111a 0xb2418f836306e6)) (q (w 0x16d42e38315063a 0xd144f98311008e 0x114439186d10fd2 0xd442498457007a) (w 0x2cc30940478362 0x1cbc02388b70bae 0xf1a023c4510702 0x21d408d40b382a2)))) (q (q (q (w 0x14f42e1806b13ea 0x3242d588970d9a 0x114c39c4151818a 0x5441bd83df05b2) (w 0x262c20283230692 0x1c8c368872b03c6 0x174c01e872d08a2 0x62c16c41518362)) (q (w 0x6c42e98479061a 0x10e416783908317 0x13240c584e905be 0x1fec1d0836b07e2) (w 0x5442eb85db10f2 0x6c40598737111a 0x212a059c03d0e5a 0x11e41e782110102))) (q (q (w 0x18fc0f887008103 0xdbc1a48353021e 0x1cbc13c8081111a 0x1b4402387330166) (w 0x1c7c39684510e46 0x11e394803d018a 0xfc40b782710419 0x1ca41a884cf0992)) (q (w 0x1ccc13c80c70e6e 0x10e40d8839f08a2 0xf4170872f05f2 0x5ea059c04705b6) (w 0xf241c980071486 0xb6412a830b07e2 0xbe405985d30892 0xb6c170872f0362))))) (q (q (q (q (w 0x11e01e872d008e 0x1c041f88a430725 0x112416c82550616 0x1cbc0d882f90ba6) (w 0xf439682db05c2 0x17fc0cb816a8167 0x5d44f881d703a2 0x10dc0d1816a82a3)) (q (w 0x28bc0a8416b9252 0x5ee0f582f682a3 0x68e5178a791751 0x956178828b0ed5) (w 0xa2e2808c010f71 0x37a11ec23d0959 0x300206fc8910516 0x122145c41d0832))) (q (q (w 0x1e141c887b5136e 0x2b9c3728bc506d6 0xb441458033072a 0x1eec3d281690836) (w 0xa9e01d803e8517 0x73411e42b58516 0xa0458c869b027a 0x14043e385090f4a)) (q (w 0x1f0c39686e50f72 0xad414383b91406 0x1064145841f0076 0x14043e3889b02d2) (w 0x241209ec28b0f72 0x2e0401d83250796 0x7360b4841f0832 0x73420c843110e1)))) (q (q (q (w 0x106406f841f027a 0x2b9a06fc169083a 0x104c51584410216 0x42e0b480df0072) (w 0x110457383ff0f71 0x37c01c8b810a02 0x37e0b4810b1122 0x42e12a82f10e75)) (q (w 0x4f6358812d0cd1 0x10bc1b881ff02dd 0x7a0b4c16d05b6 0x37c5bb41cd841a) (w 0x37c0c189f0841b 0xa1e61c88d484ab 0x222a145c0df05b1 0x37c00742b581be))) (q (q (w 0x3606f800c801f 0xefa004c0df0011 0x37c31242c981be 0xb4606f89f0859f) (w 0x29b216cc0df14c1 0x37c55042df81be 0xbde06f8a8c85e3 0x2bda17cc0df0a9d)) (q (w 0x37c581430b81be 0xc7606f8b0a862b 0x279218fc0df1595 0x37c1fb436381be) (w 0x66606f819886e3 0x1c4a1bdc0df0c51 0x37c618438181be 0xd6e06f835a8723)))))))) (q (q (q (q (q (q (q (w 0x29f21cac0df1335 0x37c221439f81be 0xee606f8846875f 0xd5a180c0df0601) (w 0x37c09a435781be 0x40e06f8102826b 0x6aa1c7c0df071d 0x37c0c541ab81be)) (q (w 0x20606f80808317 0xe2a06fc0df02f5 0x1a40d3417b8182 0x80a1c5c7810c96) (w 0xf6a101cbd1052e 0x34c06b42978822 0x43a069c32301aa 0x1b2c1a48815147a))) (q (q (w 0xefe1d88321080a 0xf063b780cb174d 0x1df41dc812305a1 0xc22b8501003e) (w 0x9560f782548793 0x4cc09687550cda 0x1aac0318380879f 0xb0c15f83cf0ede)) (q (w 0xe063b883c90eea 0x7c44ad89030e79 0x1a42e886450a8e 0x32c355855d00c6) (w 0x49c3b782c3057e 0xf243ba83810d22 0xe0638387710eda 0x12b40ed8281071d)))) (q (q (q (w 0x1ad21c7c2410566 0xacc3aa43818702 0x10e425381db03de 0x185c20284ef0692) (w 0x174443c859d0bae 0xb0c15f83b10742 0x1cf4281877c8793 0xd2421c85691072)) (q (w 0x10ac212816d00c6 0x215440c83470682 0xb1416082bf0b9a 0xf3e019877a858b) (w 0x89e16182bf044d 0x173442a87e90ee1 0xb0415f86b50782 0xe063b683810eee))) (q (q (w 0x31c50f839f0605 0x7a063c1b108b6 0x2d41ce43c1840e 0xec45d3866d0ef6) (w 0x16ec44088730766 0xb0415f87e906a2 0x1dbc1c087230586 0xe0439182070eda)) (q (w 0xec41e743df8ee2 0xb0415f83511102 0x1dc41ef876d0586 0x83a1e7c7770ede) (w 0x29e4235420f88fa 0xf7e107831f041e 0x16421f7c1b1107d 0x9641ce85fb0412))))) (q (q (q (q (w 0x2e9c1d980b50cda 0x1dcc18c82c50742 0xb0c15f83ef07be 0xe0439187070eda) (w 0xfc3b783cf0ee2 0x1dcc162876c8587 0xe741e08266873b 0xf3c1e482370356)) (q (w 0x1ad43b782270266 0x1c8c01c87550ee2 0x1dea113c7070702 0x2e9a113c2270586) (w 0x1dcc3b6803b058a 0x21cc5d34267844e 0x99c3bb87e90b76 0x1dc416082bf0eda))) (q (q (w 0x1cf418d82f884cf 0xe0439185070076 0xb3413380b5044e 0x472133c707044e) (w 0x16742a382b300c2 0x1ddc38e864480c3 0xd1c3f4835300c6 0xb0e16082bf0682)) (q (w 0x167437788610561 0x7442e0806303b6 0x5d40d082c30ad2 0x1ad409982c1057e) (w 0x1db43b880390eaa 0x141c39e82670076 0x1c1c1c08723044e 0x2e4407c8158844f)))) (q (q (q (w 0xa0a133c17312ce 0xd441b2834b13e6 0x172c30b83f90366 0x10a42f987ed0b7e) (w 0x2f3401b843b05c2 0x1b5c0198be90106 0x5b40b982670daa 0x108416689670a0e)) (q (w 0x12bc26742bf844e 0xfec09982c18092 0x1cec1fc81b306a2 0x2f3421d85070072) (w 0xb0e5f480370066 0xb061a8843b0581 0xb164b385591721 0x287c162802d05f1))) (q (q (w 0x1aea016c49305d6 0xb845c88b29189e 0xd44568879300e6 0x18c0ed802d12a6) (w 0x1c0c0e8846d0622 0xbac53b8a2d0ad2 0x259c15f82c30342 0xe421082cd0926)) (q (w 0xafe29e8328805b 0x5dc15d814b00e9 0x7440ea81c30632 0x65c61d814f07ca) (w 0xe4130800303ce 0x190c38e814083cf 0x1d845098379129e 0x2dc05d42c38eae)))))) (q (q (q (q (q (w 0x40c61940b7844e 0xd6c25240bb80c6 0xb45de849a8633 0x76c08d856511be) (w 0x15a40e8846d00c6 0xb3401d81a114ee 0xd06302874c8653 0x8cc158827512e9)) (q (w 0x158411b8593045e 0x18c0ed811b0286 0x15c0d0856903a2 0x10e45ea414382ea) (w 0xb6c61184350aca 0x50c4d38be9172e 0xec283805702ea 0xec0168bc6845f))) (q (q (w 0x99c1944275845e 0xd0411782cd04ea 0x2242117c5070076 0x6fc27f822f09be) (w 0x99c0d081d114ee 0x276442f42758076 0xb145c8834101f2 0x215413a88dd03e2)) (q (w 0x18c188811b0aca 0x6842b48a2d03a2 0xec4b3850704ce 0xec016834084eb) (w 0x16f2016cbc70a0e 0x75c25280630692 0x1a437742c585b2 0xdc0f882e1172e)))) (q (q (q (w 0x210c23c8311058a 0x2fa41fa8bc7005a 0xec16682750066 0xb1623c830a84eb) (w 0xb6601d8175025e 0x255c031810303ad 0x5d41fc8bcf06a2 0x8bc283834117d2)) (q (w 0x50c01983f505b2 0x50e00182750076 0x12a0ebc12d0f61 0x2ba117c03b0342) (w 0x4b417684010962 0x3132057c247017a 0x2ba13ac06302b2 0x288c1ca40af877a))) (q (q (w 0xe0622d80028653 0x8ce05a823302a5 0x1b2a1cec1b106ed 0x9fc5a241d783ae) (w 0x1054474816e8743 0x7fc0b6801f0362 0x161c3fd82210446 0x14e0f2805282df)) (q (w 0xca0d2c1a511f9 0x9b40de83d90e22 0xc01f83c1831a 0x12440f880748793) (w 0x29e400482d1001a 0xcc1d781a1072a 0x3600183c9007e 0x82414582910321))))) (q (q (q (q (w 0x56446a8309059a 0xc5c1ea817502e6 0x83c521812f03d6 0x2aa20b9c47d1066) (w 0x7ae5e889cf0ae2 0x83e23c818b11a9 0x90c18881b10649 0x1eac568838b174a)) (q (w 0x2f441fc81eb041e 0x158442a85d7139e 0x3a403485f10aca 0x1d0c34b864b0066) (w 0x2d5401b87810d76 0x65c510816083d7 0x9c40b8839b0726 0x259c181807502b2))) (q (q (w 0x255a0b0c1b105ae 0x90e3e788d70762 0x151c2eb84d90241 0x90a090c5c1116e) (w 0xdbc4c34243958a 0x18d41d882e101d2 0xcdc32886410c72 0xc26113824300d2)) (q (w 0x79439280390ead 0x10ec4c1851d0196 0x191c3c7878b0762 0x48418487871376) (w 0x7965688b55006e 0xec418bc36f06f1 0x1ac436486a90c6e 0xdc0f286c10d6e)))) (q (q (q (w 0x7961138ad116aa 0x5860f5800302c2 0x2fa41218069172d 0x181c32a438b87f6) (w 0x1e5c02b43af9392 0xb6c38583c9917e 0x2e5c034805d07fa 0x17742a388df075e)) (q (w 0xfec0d984050bc6 0xdc5aa8ad10716 0x15c04581dc875f 0x167429987250072) (w 0x19c03280cb018a 0x24d44ab89830bc6 0x191c3c7878b0762 0x1e0c36f873f1376))) (q (q (w 0xfec090838b075e 0x7ac0018b55006e 0x2d2a032c22715a2 0x1741fe82db0792) (w 0x1a4090854711be 0x2cfc5b885e30bba 0xc1d884050456 0x1940b08b3703ca)) (q (w 0xdc5aa81eb15a2 0x1760328161167a 0x2cf45e684790661 0x2d9412185bd0622) (w 0x3a41a983270242 0x1b243528659066e 0x7ac5aa80370ea2 0x5d40e4406580ba))))))) (q (q (q (q (q (q (w 0x1c2a033c2db0166 0x246a045c3f505b2 0x2d2c0d588bf046e 0xd1416d808b00ce) (w 0x178c2a383fd0486 0x176c3fd85d7116e 0xc22033c3b1080a 0x2e5c095822b0316)) (q (w 0x175c45b806700d2 0x1b02033c3b1080a 0x1aa431b8031062e 0x19c1fd8b3f0d62) (w 0xc5aa82270762 0xdc03281eb00ba 0x4ac0c5822a80cb 0x203c1854067972e))) (q (q (w 0x19c095822b08f2 0x7ac001806506a6 0x5cc553406580ba 0x19e0658725166e) (w 0x22e35b8003006e 0xdca059c80f154d 0x108417280010a0e 0x15bc2e285ad0166)) (q (w 0x157c0f183e10596 0x158443985d70746 0x22c08c89870ac6 0xc5aa835906ba) (w 0x1cfc35b878300ba 0xec432389bb0d26 0xdc0f580650f1e 0x19c4c14001844e)))) (q (q (q (w 0x26ec3c783b10002 0xdc02e80650d6e 0xcc0f5800316aa 0x1761d984048003) (w 0xa14036853b049d 0x3ac07682490312 0x260c02b8bb3023a 0x1a34342868b017e)) (q (w 0x167401b86830d32 0x10142f185570a8e 0x52c0774065844e 0xd9c17e884c80cf) (w 0x18c07183288117 0x3ae1fe89810167 0xca2077c3d907c9 0x119a090c22f031e))) (q (q (w 0x20f40cd848107a6 0x66c1f541618012 0x7260f6876482e7 0x2f220f2c3890c1d) (w 0x308c3c541eb81f2 0x311c0318a530caa 0xe7c12585930ac2 0x1d941188235046e)) (q (w 0xbf420680030072 0x1b1404f809901c6 0x3cc35080f90e9a 0x2f2407880390eca) (w 0x1b415f40f381f2 0x21cc3c5838900d6 0x1e7406589810ac6 0x1b1407186f10106))))) (q (q (q (q (w 0x89c0f580f30e66 0x1e2c1a587aa8107 0xcc3ee879d0196 0x20c08d856310e6) (w 0x1f2c36280f901c6 0x1eaa041c0f30e66 0x20c35086c5024e 0x28400f408381e2)) (q (w 0x3e4041809f1792 0xeac49983a08107 0x1c00581cb0106 0x118413f409f84e2) (w 0x64404f841107b6 0x72c1cd802706d2 0x9c4041800b000e 0xc5108b1a800f))) (q (q (w 0x1c5868b7103e6 0x19ec60781e0804f 0x23cc27686a10006 0x21e42a386171682) (w 0x874065834b0ba2 0x186433d409f8fba 0x1d94005823704a6 0x187429640a18072)) (q (w 0x21a415c828107ba 0xe43b281330142 0x6c43e5809f0e66 0x20c26480270736) (w 0x1eac3ce878b04e2 0x2dc4586874d0d8a 0x1c0198bcb0fba 0x245c2728424804f)))) (q (q (q (w 0x17442e6858d1032 0x1ccc065809f0696 0x82420387cb0712 0x6440b883f103fe) (w 0x2dc43ee8bcb004e 0x1b14003874d0066 0x9c43c5879d0f56 0x7a40c78a1a800f)) (q (w 0x2e005815102ea 0x1c00187110075 0x1c9c5dc40278106 0xff2003c007004e) (w 0x3172013c4ad0fde 0x89c29d4083847e 0x286113853c813f 0xb2a079c22707d1))) (q (q (w 0x89c2d54127844e 0x8ae113853283d7 0x932117c2270a6d 0x89c0c44235844e) (w 0x90e113836e8313 0x3620c0c2270301 0x89c04440d9844e 0x34e11380d28113)) (q (w 0x46a113c0f70805 0x99401b42498ac2 0x5560aa82a08497 0x83a09dc1310275) (w 0x2d9c5a740818102 0x1bf4121834906a2 0x83e1328b470a0e 0xd241a88b6706c5)))))) (q (q (q (q (q (w 0xdc3d8820f129e 0x83e1328b470a0e 0x196c4fb824306f1 0x1e4437e8507041e) (w 0x2edc3d88265006e 0xcf41d2420f89c6 0x271c04a811d10f2 0x2561a480bf0fca)) (q (w 0x1e441a887df0066 0x2db401c876b0266 0x1f92126c0370d02 0x155c0c482530066) (w 0x178c076859d0a8e 0x2fc12688091306 0x1bf43e2868116da 0x1dac0998265006e))) (q (q (w 0xb540b2424d8072 0x17ec0ef88db02b2 0x1d4a127c00304b2 0x1daa127c24f075a) (w 0x4cc32d868100ce 0x224212cc131025a 0xa163ef827f948e 0x178c150c54701d5)) (q (w 0x9643c882850c26 0xb6c234849c850b 0x17744aa81db11be 0x386309835101c2) (w 0x18c081c1030269 0x297c5da8717057f 0x1e8c3408b6d050a 0x1742142c6cb04b2)))) (q (q (q (w 0xa8606583a50542 0xbac0d081f11875 0x196c00682cd0076 0x1e4412c87d10272) (w 0x2e02165c7390196 0x8dc27e842d0816 0xb96033876b18aa 0x3e44de891d115d)) (q (w 0x2740d381210622 0x237c42a859305ca 0x116c0d085650ac2 0x96414282eb01d6) (w 0x1e8c36587390006 0x1e443d887df06a2 0x48600182a704fe 0x175c0d3c6130fbd))) (q (q (w 0x3ac0d08561159e 0x1ec43c886cb0f46 0x4841d482c9054e 0xc12c82850596) (w 0x1b2c3d187390066 0x178c0d341218f62 0x8dc0d18061148e 0x1dac3c8817503be)) (q (w 0x2cc38b41a78072 0x2fc0d38a5f0c1e 0x9343a980030f46 0x93c5ad868116da) (w 0x1ec436581210072 0x69e0ba80608243 0x255402e8a5f0bc6 0x2fc01c876b0266))))) (q (q (q (q (w 0xd4404a834083bf 0x1a04126825303be 0x4cc3f287910f46 0xa0a04ac0390ed6) (w 0xe0c21c84550866 0xabc15984ef0436 0x1f9437e87c5100e 0x1d4a0efc0390ed6)) (q (w 0x23d44c1857304d2 0x24340e78281016a 0x8dc2fd81751766 0x21e42ed87fb03be) (w 0x184c2f1859d0bae 0x2543d1813306a2 0x1e4401c876b0006 0x1b2c3d88121045a))) (q (q (w 0xd941608088839f 0x176c3fd81cf0fa2 0x1e8c37e86130bae 0x48411687e50f22) (w 0x1b2c01c876b0266 0xee414341cf8f62 0x6441038171169e 0x77e1b584c9095e)) (q (w 0xb3c47881c318a5 0x8dc10782310ea6 0x73c3ef81330fca 0x1ec43d18a5f0fa2) (w 0x48401c876b0006 0x1ac05041c38d96 0xd3c0f580f3046a 0xae440389ef06fe)))) (q (q (q (w 0x32406281df0386 0x21e41a582f3016a 0x1bf43e28561116e 0x1dac00181330fca) (w 0x48411687910072 0x73c3ef86cb0f62 0x2863d18a5f0fa2 0x1d4c06685e915f9)) (q (w 0x8dc10781c30bf6 0x7c4253843909de 0x185c202834913ee 0x25409987e50bae) (w 0x8b401c876b0006 0x1f7c36587b10242 0x1e8c52f87d1039e 0x7c402840a18142))) (q (q (w 0x33c61f885d0cb6 0x2d120e1c0b5019a 0xee40a8812f040e 0x4be0ba88891122) (w 0x175c0f889f70809 0x70c42e856100a2 0x4cc3c880cd019e 0x5d409780390ed6)) (q (w 0x2540e787df0142 0x8b43d886cb0006 0x18431040958242 0x10e44678b13085a) (w 0x84c38684a705d2 0x8b41a489f703e2 0x1b2c09987a30196 0x25439c82410f62))))))))) (q (q (q (q (q (q (q (q (w 0x5ba050c1210fca 0x201c2eb85db024a 0x90405080cf880a 0x8b43f287b10266) (w 0x25439c80cb0242 0x33a050c7a30d96 0x33e3d187390196 0x52c4f184090551)) (q (w 0x4961a489f7094a 0x8dc3a982df056d 0x4944c180cf01d2 0x1ec412a86a71362) (w 0x7bc3d187390196 0x151c51c871c824b 0x13bc2a4862102da 0xd244fb84a70872))) (q (q (w 0x1a040968247019e 0x2843b581ef024a 0x1f943d886cb0f46 0x25439c8121045a) (w 0x1dac12b88908143 0x1ec436581331692 0xff4061809c824b 0x91c2a3876b0d02)) (q (w 0x33c2f182370482 0x2843ef83510c26 0x1e4436587a30006 0x48411687e50f62) (w 0x27609280950e72 0x7c438e8157094d 0x1f7c1fe800300c6 0xd241a885471032)))) (q (q (q (w 0x253c2e885cd0cb6 0x1f4452f834b0272 0x1ce40658125013a 0x4843f2822d012a) (w 0x1e8c36587910f62 0x27612380d2812b 0x109a050c34912e1 0x89c44881b701ee)) (q (w 0x2422061c0391652 0x1584365811b00c6 0x6f407182af0b26 0x66c1e884030502) (w 0x8c2067c0390ed6 0x15610383b700aa 0xac40ed8903003d 0x46402785610b26))) (q (q (w 0x100c3e680e310ba 0x15405a840f0502 0x1dac10383b70462 0x7a027c0030072) (w 0x13c11b8891019e 0x13e06186cb040e 0x2712061c0cb0271 0x1cc38e40cf8482)) (q (w 0xb8446b811a8233 0x1a4a08dc3471532 0x46c39f86b7188e 0x48626484588237) (w 0x2141d280190301 0x15542a285cb01ae 0x6605e89170b16 0x35c0428015045d))))) (q (q (q (q (w 0x7c40e440158086 0x1cec09986b0810b 0x4be0f88a26824b 0x17e02f82a50229) (w 0x1c5a08aca790649 0x2032099c2e10766 0xe240a641518762 0x2f44bc41578cf6)) (q (w 0xd244ab40bd848e 0x111c0f886588303 0x6de45f83610682 0x4616881f10021) (w 0x3a0dec21905cd 0x1ea202fc0ad00be 0x5741bb40ad86fa 0x4943a141c382be))) (q (q (w 0x194c0a48a9c824b 0x302c36180ad0262 0x4440dc8a9c815b 0x51c14a80f704f6) (w 0x14341f3869f168a 0x221454e413187ba 0x4c43ec81470006 0xec411b8914828f)) (q (w 0x2a743eb8a57127a 0x1fec1ee803b06e2 0x51c34f8b410ac6 0x4c43ec83430e96) (w 0xe4398879b0196 0x1e22098c0030d86 0xc03386530276 0x2a720a3c3b10fae)))) (q (q (q (w 0x4ec329814b011a 0x1cc43cd80cb0f12 0x18c09886c30072 0x10042f1854707fa) (w 0xe43988131015a 0x51c001879b0d86 0x1b0c3cd80cb0262 0x172046c0390e62)) (q (w 0x642098c349109e 0x178c264858d12ee 0x23ca0a3c4010572 0x185c0f181498a1e) (w 0x8842c58867109e 0x1e6c1a180c10fb2 0x23433c8247015a 0x7c0ff80390e62))) (q (q (w 0x1f5a0dcc08d146e 0x194a0dcc1b9054e 0x1a7c03482a303a6 0x2d140ff85a11896) (w 0xa9c3eb8247003e 0x1b0c3c481b90e96 0xe439880ad0f36 0x2742056c08d0cf2)) (q (w 0x2b400141b98bae 0xc8c0938106815b 0x13bc05480a705f6 0x101420089d111e6) (w 0x213c30b80d501ae 0x8842c588670aaa 0x91c00f803b03fe 0xa0425640a7877a)))))) (q (q (q (q (q (w 0x178c264859d0a56 0xca054c405100e 0x147c1e582a70bbe 0x20f401941078c2a) (w 0x2db40838127854e 0x41e33a86150ce6 0xa9a0e4c93d0ce9 0xb3449b846d08c6)) (q (w 0x19bc226844b159a 0x10e410f83cb056a 0x41c0e483dd09ee 0xea430a867316da) (w 0x74e0198614839f 0x74c047c08f0861 0x2db408381c9039e 0xb545d641078ce6))) (q (q (w 0x41c286843c8393 0xfc47183d0839f 0x76e103848f07b2 0x74c0e786150cea) (w 0x28dc22d83c083bf 0x18cc19a85010006 0x41c28686730276 0x73c30a865f0cde)) (q (w 0x7ae0ef815303a6 0xa64107c37b0005 0xa440f5421381ee 0x2e241f3825d09f6) (w 0x77c1d486750426 0x41c30a81cf03a6 0x74c33a823b0ce6 0x66607d8198820f)))) (q (q (q (w 0x58615381610609 0x29d41028199109a 0xdc3728b6d0536 0x185408383b3007a) (w 0x3e407d8166839f 0x73a0e4c1c9091e 0x5840ae41cf89fe 0x6640aeca75040a)) (q (w 0x18540e98aa915ae 0x13fc04a4161839e 0x2aa20b0c16103bf 0x1ec456b82a702e6) (w 0x18540b0803309fe 0x8440474161839e 0xdc0ed86e482e7 0x41c30a83b3007a))) (q (q (w 0x5cc03b41cf82c2 0x8dc4c287f080ef 0x123c1db80e301ee 0xe410381c90eb6) (w 0x3aa0b9c0950d76 0x251c2c980030ac2 0x8ec3ad41eb847e 0x1ca4109869703d6)) (q (w 0x1dc554809502e6 0x1e4c08386bb017e 0x18540b081d3039e 0x95c55440778752) (w 0x1dc547810782aa 0x22ac3444077839e 0x2ea0b0c3dd079a 0x47400186490342))))) (q (q (q (q (w 0xdc0b089bf187e 0x5ce12986b90efe 0x1e8c0b980b505f1 0xdd43d080390eb2) (w 0x1e4c27f87a30076 0xc740b141cf806e 0xd241a987dd036e 0xe9402e861305b6)) (q (w 0x158c2b088730bae 0x58e283803b0072 0x250400180e30051 0x6dc1318162836f) (w 0x1ebc3c786c90ea2 0x141c01d803900ee 0x3ca0b1c4ff012a 0xbb44038323020a))) (q (q (w 0x21c1b684af053a 0xfec3a282dd0286 0x141c27f83f917d2 0x8a42eb40f384a6) (w 0x248a0a1c9390572 0x16e3fd887300b6 0x16c2cb8c5d0075 0x3cc0e9c07704a6)) (q (w 0x3ce03b805702c6 0x1f3c0db82e110ed 0x58e3c786c90ea2 0xd2c0a183dd1385) (w 0x2fa45958bc702fe 0x50e283807707f2 0x94c02d859718b9 0xec03b850702c6)))) (q (q (q (w 0x255426f814080b7 0x1d6c3598bdd0006 0xb340b1814300b6 0xec01c807701e6) (w 0x16e27f80950a0e 0xdd401c826305ed 0x23f417883c281e7 0x2aba0a1c479034a)) (q (w 0x25402d80b501e6 0x73c01d84ff0a0e 0x114110405b80ee 0x158c477858710e6) (w 0x1d4439b81b70686 0xec0a9803d0d92 0x3644a240458a0e 0x2bc1238019017a))) (q (q (w 0xfec36a874501b6 0x141c1fc8be90e16 0x1d6c00e86b2815f 0x114057834303a6) (w 0x54c01d84ff012a 0x7603b805b007a 0x75c1a1813d07f1 0x7454784ff0a0e)) (q (w 0x151c2ab8188803b 0x260c2f180ed0b3a 0x34c200404580ba 0x1ff4098859a80b7) (w 0x62057c479071e 0x6740a740d383fe 0x140d7839f0902 0x178c2ce89de800b))))))) (q (q (q (q (q (q (w 0x45a02ec05d0502 0xb5c00140d984a6 0x62c17e85e701b7 0x202079c1b1000a) (w 0xc1a887dd03e2 0xb840998955066e 0x1b243c780f30f9e 0x7459e80818f42)) (q (w 0x3cc281809481e7 0x20400f40f38ea2 0x26b41134081840e 0x15842eb840116ca) (w 0xeec3d086c9036e 0x7403b80f30102 0x6c44c8808a8103 0xdc2228207043a))) (q (q (w 0x1ac07381808117 0x5cc23c80b70ffa 0x14340fb86950a16 0x1ae4371824b006e) (w 0x2de22b82530efe 0x248414e850f0d11 0x254304869501ee 0x1e64049879d016e)) (q (w 0x81c3bf80770116 0x1d64129801d006e 0x81c00f80810072 0x1e2045c01d006e) (w 0x250408e8269020a 0xbb4310837f0a8e 0xfc426484ed053a 0x2fc129808706d6)))) (q (q (q (w 0x1dc02b803100f3 0x13241f98904816f 0xd241ad88070002 0x39e23c830d0ffa) (w 0x1d243d986e90089 0x2fc129809306a2 0xe941f989c281e7 0x94c1c481e51392)) (q (w 0x21ec5534105817e 0xe1407988d307e6 0x94c07380b7020a 0x1dc00e80810116) (w 0x306c10a86c0822f 0x94c07381170d8a 0x20404580b700ee 0xe7c1614117803a))) (q (q (w 0xc1f9887b017e 0x45c01586b30026 0x22c05b803900ee 0xae205bc01d0102) (w 0x94c28b86890a22 0x2dc04a8b2d022f 0x22c040803900ee 0x2bbc1a4805c816f)) (q (w 0x24c36284790ffa 0x13c35b80310d82 0x81c129811701b2 0xc07b832880bb) (w 0x174049c02b0026 0xe400e8077016e 0x6aa02ec08b0102 0x2de001803904c6))))) (q (q (q (q (w 0x184c2f181a70005 0x94c03b80b716e2 0x2de05f801f040e 0x5c41a584c9103d) (w 0xdac05b840d16ea 0x2cfc59b80bf010e 0x1dc129801f040e 0x344424837a816f)) (q (w 0x183c28480e30a02 0x1acc5ee87630006 0x17405b802b00ae 0xe400e80810116) (w 0x217c195828a80bb 0xfc417e84b70472 0x1a5a040c1b1000a 0x261c4e180e907e6))) (q (q (w 0x22e35d8793074a 0x2f4417080810f4d 0x273c043836b0116 0x1aec05f80d90e86) (w 0x1e4c00e80770f02 0x1743ad87af04a6 0xe4547405d8072 0x5bc2ed405d80ba)) (q (w 0x6ec13589728103 0x304c2b182db1302 0x91c06081b102de 0x188460e8616810f) (w 0x48c0f78058816f 0x3660d888ce80b3 0x51c2eb836b01b9 0x5c04e40dd8802)))) (q (q (q (w 0x175c06b82230802 0x21e407685570b1a 0x6ec4c489550ba2 0x2760758002802f) (w 0x14d44e040d7870a 0x48e00f83dd03fe 0x6ea098c44f0e41 0xddc16d81ff12e6)) (q (w 0x91c06081b101b2 0x4f62a3809c8183 0x53e62a87ef01d5 0x1e407383510209) (w 0x1dc30d8279008a 0x1b440a9803d003a 0x1abc38f87370e56 0xc1a0b8c05d0e4a))) (q (q (w 0x3a408e8065087e 0xd442f189830a8e 0x1c7c0c587330c26 0x1cca032c7250d5e) (w 0x18fc1a483510ab6 0x3a6170837912aa 0x3a4397826100c9 0x1abc00e81710e42)) (q (w 0xf40a982790e4a 0x1745a5807700ba 0x196418e87dc80cb 0xd241a98351012a) (w 0x1e3c36480450a06 0x1163e086f90ea2 0x1cfc3c380b711f5 0x2bc03c810501e6)))))) (q (q (q (q (q (w 0x1e603b8117012a 0xc454c8c1b129d 0x45c04a80af00f2 0x7403b861b008a) (w 0x19402e8153007a 0x16340c28224808b 0x3842f185d702da 0x1e3c0c587dd0c26)) (q (w 0x1e63648503012a 0xd241a8855b0fb9 0xb841bc89550cb2 0x140c04a80790f9e) (w 0x1da43a8878f0d92 0x36410b82aa80f3 0x5a043c247010e 0x1b643ae873b17ba))) (q (q (w 0xd2c3a440e1848e 0xd5a074c73f042e 0x5a02cca5100b2 0x5e12383890de2) (w 0x307c21d86130f0d 0x13bc2648059002e 0x3a405b88f3082e 0x1434123808701c2)) (q (w 0x306c2ad8636802f 0x1b044a783790692 0x1adc0188a990d66 0x155c00a4017802e) (w 0x262438b83210ba2 0xb6c2b185db0376 0x140c12380d902de 0x155c2eb805a802b)))) (q (q (q (w 0x174443c806b00da 0x6ec4c4871712aa 0x140c36a801517e6 0x254173829f0666) (w 0x11403c8247002e 0x740a9803d00ee 0x25200ac06500ba 0x186c08b80dd0246)) (q (w 0x5459e8153003a 0x1dc02e803d00ca 0x142436a8018802f 0x65405380ad03fe) (w 0x91c0688b3f003e 0x19400a8b3d002e 0x1740a9803d00ee 0xc18a8710802b))) (q (q (w 0x254532894101c6 0xf403b8161022e 0xf1a00bc6af0e6e 0xd0c0d88381061e) (w 0xd440428134808b 0x255431f80630006 0x1cbc17083790266 0x7400b8721008a)) (q (w 0x54c3578725002a 0x5e03b805d007a 0xee41e3829b13f5 0xafc00140458006) (w 0xe141af811d0c7e 0x16c022873280b7 0x14341a1813111de 0x1c9400b84eb003e))))) (q (q (q (q (w 0x54c03b87370d5e 0x1f7200bc01500ba 0x6dc0c58561074e 0x11628680870f1e) (w 0xe7430486f901a5 0x99402280950182 0x2bc06b815680b7 0x58c08b8095042e)) (q (w 0x7403b861b00b6 0x99402e8153007a 0x11202dc017002a 0x54c01e801d00ee) (w 0x11600b801500ba 0x8940dd816d03f9 0x7fc2b1858710e6 0x114060839d036e))) (q (q (w 0x54c01e801d00ee 0x11600b801500ba 0x158c0b6858702f5 0x6840f780eb03a2) (w 0x175c309838880cb 0x19403185610e2e 0x24c001830101d6 0x1fec47d406b807a)) (q (w 0x3ac03285630f16 0x1ac3ab87870006 0x16c0228163048e 0x54c01e801d00ee) (w 0x5c00a826500ba 0x185c0a48400808b 0x6ec43c82170bae 0x11436480311532)))) (q (q (q (w 0x17401e801d00ee 0x11600b801504ca 0x88400c810101fd 0x23bc3b48a3b0f2a) (w 0xeec00f834303fe 0x66132803d0df2 0x3f4479838d0121 0x15542e5861701aa)) (q (w 0x884021858b10ce 0x7c0ff80bd128a 0x1dc00c824701ba 0x1740a9803d003a) (w 0x11400b801504ca 0x88417a86b28033 0x2d341ee81ff0686 0x1b2412380dd003e))) (q (q (w 0x5400b80450032 0x54c01e801d00ee 0xdac0b4401580ba 0x5e06c83f1082a) (w 0x1eac04580590eb5 0x5c3d387f305c2 0x23cc27784c90872 0x1e043a189cf016e)) (q (w 0x5e3d782470d76 0x5ec0a684230f4d 0x161c439816f09de 0x5a00cc2470ff6) (w 0x642b186bb013a 0x40c5e840178f5e 0xff40318003002e 0x1e0400c85630252)))))))) (q (q (q (q (q (w 0x5439487af0d76 0xf400e807702a6 0x2ac0de401580ba 0x47c3418a8f027e) (w 0x5e00a8137025a 0x4fc0558219139d 0x5c08f8a8f02aa 0xd2418e4015802a)) (q (w 0xde433d894f0c66 0x1dc33b82c105c2 0x5e00a86710cfe 0xb640ba8a790605) (w 0x76001801986ea 0x19cc3378b9b002e 0xe8a00bc015058e 0x1fec2c38873019e))) (q (q (w 0x274022c5630087 0x5c21e40599736 0x19c403b80590cce 0x54163865f0cfe) (w 0x16618e867a802f 0x253c319834906a2 0x198a02dc2e106f2 0x62c00282fd01b6)) (q (w 0x16c33b805d8362 0x19cc337867100ee 0x118414b4065802a 0xb4c1e280991416) (w 0x15411880a30cc6 0x11141038015076e 0x1004447834a80ab 0x8dc1ce85170cee)))) (q (q (q (w 0x254197820700aa 0x19c433f807700ca 0x5416386730cde 0x184c33d4065802e) (w 0x19dc0b7818b0bb6 0x24fc04e406b80b6 0x1ac04a832f0a2e 0x5c032866711de)) (q (w 0x197c338867f00ee 0x19ac16386730cde 0x740a94017802a 0x19600a80171736) (w 0xb3416081430cf5 0x1dc5cd80650cee 0x19cc337867f0ce2 0x19600a866b058e))) (q (q (w 0x16002817917ad 0xd4c1a880590c65 0x1433b82430692 0x15411886690412) (w 0x198403b82370466 0x19cc337867f0ce2 0x2d400a866b058e 0x16032801702a6)) (q (w 0x15202cc01500b9 0x19fc03b80e704c6 0x5433582c70ce6 0x14032801702a6) (w 0x175c044880680bb 0x17433d861306a2 0x19400280590cee 0x19c433f866100ee))))) (q (q (q (q (w 0x19ac16386730cde 0x1600b8153002a 0xcba02cc0150879 0x54c02c823700aa) (w 0x3dc19d4055802a 0x154304865d065e 0x54c002809500b2 0x19ac03b8673002e)) (q (w 0x2b541814005802a 0x178c2eb858d030a 0x6c40c5867b0c26 0x54c02d86771736) (w 0x199c33880770cbe 0xd0c33486730072 0x543378015000a 0x47c0558154802f))) (q (q (w 0x18ca00bc005002e 0x101432e83530432 0x2742b085d70642 0xe4333867f065e) (w 0xcba02ac65f0d02 0x1540aa813f0432 0x1433880770ce6 0x543378015002e)) (q (w 0x83a00bc03b000b 0x1e5448580e30502 0x81c33388ef02a6 0x197c5cf801f03fe) (w 0xb1c00b80050ce2 0x2e7a00bc0150cd6 0x1400b81b50686 0x182434a4005802a)))) (q (q (w 0xa6c0ae4015846e 0xf400286e50332 0x1200bcb83006e 0xe5c09340558066) (w 0xe440994059854e 0x1640d1839f0f6a 0x2cc001405b800a 0x17605f8941023a)) (w 0x1402c805b154d 0x15400280591552 0xbc1df002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12483526800),(1,174),(2,2031768),(3,131953945895024),(4,1409159),(5,69822329095795205479751795),(6,136904634187890),(7,1409171),(8,132502896607248),(9,1058451475145834560),(10,55918575104330882351808577),(11,684610367426650137),(12,626472621950228675081820037235),(13,869297544769175725),(14,76473708734158773813698675),(15,1917106),(16,93702598165047054264844328),(18,1116995523670302840),(19,299607786041985620508739362830),(20,9150643509288452178040),(21,105563586183232),(22,8855473085561743728755),(23,5030616993865876554747850454548614),(24,129208119345182),(25,2039994),(26,435807790716356108556700885127),(27,1523798),(28,1581239),(29,1917043),(30,1491030),(31,16712024178),(32,1139547609687761010),(33,1042382087327481035551121268758),(34,710614156798999121878155976726),(35,581888040229869106081342677015),(36,279805582297415733729571758112),(37,6899902032168378056819),(38,105563317084184),(39,1135009922716500082),(40,96768768655499),(41,34155991682703463603642382),(42,1523864),(43,15503646784),(44,139104932552877),(46,10552379831123085352985),(47,76472675378679989813797009),(48,1072108970650359255324858507286),(51,1121502421832638609),(55,842269347316768798),(59,1245273),(61,65288783350142316842197135),(62,8523413677836462317741),(63,9187564043224099520687),(64,106696226521751309313826838),(65,96722736381093845603188761),(70,1053948425945301089),(71,1139544860975915122),(74,2064508),(75,1103506163989913714),(78,10552379831124628865055),(79,1823976541990764550),(80,63169953139574876915941408),(84,42041297796421577053251128640680681504),(88,138553901662310),(92,139104596238397),(93,96218677125135),(97,255044967754003274821447966737),(99,72544220187026724446658674),(111,1121528813869998255),(114,106113073422369),(117,86445095972907320600690719),(119,1058472917434851442),(122,1085496716772614289),(129,102816082436238),(131,106113073414177),(132,16913350734),(133,1135012671697158205),(134,1053947878404202585),(135,1139543212648169648),(137,606662256222175263997708968090),(138,15772237996),(140,1085463728604979335),(141,6775032978842226678361597319315470),(144,124252666609747),(146,105565598990369),(149,138550948528144),(151,9335137998015416361105),(153,255044967754003262176997089294),(156,255044967754003262176997064721),(157,3579082724898160951313),(158,15975722588795237040159),(160,1080969470195408960),(163,285857295099459439154265002365190611927062),(167,4766829299326549916224033975959583),(168,10588976087196347531296),(169,12215058455),(172,91819019944070),(173,94018043199622),(175,124804368777350),(178,102816284008587),(179,95117554827398),(181,571981194963987978050478325875),(183,127247965455200005283831830),(190,126456052375686),(193,869290946961055897),(195,63475173277808086433841299),(198,8671005642625155195053),(199,9866182799),(200,134154512908402),(207,15704997921),(209,1892524),(212,1941675),(213,1085494516138827951),(214,1116998272918429726),(216,129208120270962),(217,136351925035097),(220,15200680120022311632925),(225,9298275986130812846194),(227,792352958149339777467081490464),(228,9298280512273448804486),(229,842271545871089778),(230,128655344189586),(237,1121499123834790002),(238,7870367244415686452791706793541649),(239,2064499),(240,9150666030035837517881),(241,12987052816778924843040),(243,9150643512587658305650),(249,134705409581170),(250,34155733468823776722993184),(252,106114751537264),(253,124808731189362),(256,139102986330284),(257,128655813894240),(259,102816619585650),(260,100617327632498),(261,102816350888050),(262,106115556941963),(264,139104933027954),(265,12550774941),(277,1751918947952836614),(278,138555109113945),(279,17530678889124769464139782),(286,299610809352780439751368302624),(290,138555110105305),(292,1860004240370647054),(296,11806461178465904492561),(307,8670987630975894544551),(310,129206173704365),(312,14161174642),(313,96718677800160054364004384),(314,8670811968047418490895),(316,138550948839478),(318,1058442131310518411),(335,16912957518),(336,463042468444359171465726394399),(339,2040042),(342,86443509197128211426959382),(352,2454456322406842629050850762940448),(354,139104396075180),(358,15436898419),(359,1466540),(360,11812593836),(361,1017928977057505394),(363,9150666051479267565703),(364,9335137995813104771187),(369,849264650346164774728439889952),(371,16912957470),(373,9298240006267967332527),(380,12282331286),(383,127558852821201),(385,1117024664487215270),(387,819734300642762767),(390,139104060350578),(396,1085497266796888209),(397,1058470169796796589),(399,1409195),(402,15772434634),(404,102816082509966),(406,2028471242300489109506482273075206),(412,12886081569),(413,102816619380850),(415,1058452027854921882),(416,1080964527627829306),(417,16980123835),(421,103367622153040725921095702),(422,71031291772857638706036870),(426,6863013045421294633075),(442,9335169523209788039283),(444,255044967790932804960025493521),(451,10884029392041627942946),(455,792358098593123057195991621664),(457,16443138220),(458,11745460366),(461,124258908258418),(463,1409191),(469,1139547609016713330),(474,195611150781955346336275677201),(475,842274297670066290),(477,138555110015096),(479,58490798614115696094255323953840242717),(483,12215222326),(488,8670816494190054449266),(502,1099002566376079474),(506,16912957555),(508,12483190880),(509,12483190814),(513,842273747041992818),(518,15705358563),(536,134155587002482),(539,127008760971398),(542,138548666589208),(546,1058448729051324530),(559,828762948562706598),(568,614088988730383529770499047456),(580,824242854582894678),(583,102816283992218),(586,106115422871725),(620,12987052816778589241376),(624,138555110105300),(658,1058470169796780186),(675,3547423),(688,3383583),(691,1116998272918749241),(692,1058448728514674830),(696,139103992946861),(702,55012581810496695578968118),(705,842269349196734603),(706,29319661219450040407744537),(710,3547447),(718,3547457),(748,842269899086971035),(757,9150670557278186627245),(764,11806208971389213605905),(767,127008760971407),(771,3579064710499651502097),(777,12987016787981637378080),(780,828762948696744074),(789,1058448728716075162),(826,11543969816),(882,1409110),(901,102266796138550),(902,1040428282691068039),(986,15436447846),(1016,19647258430245742634549270),(1017,1117019159009239136),(1021,3449209),(1025,29319698112943136232964110),(1027,36574286124865180886564896),(1031,9335169526511208620205),(1032,1040432681274515591),(1037,8633913992245169733770),(1052,1139543212648366288),(1053,9187564045425672847533),(1057,1139543212648317130),(1063,3514721),(1074,1040432131049119914),(1075,3383607),(1077,1139540462862180509),(1082,2810143),(1085,1139539913106366621),(1090,1139516820342284448),(1092,1040432131183337622),(1094,136351656386614),(1110,1058448728581857446),(1115,3383631),(1117,34155733468823776454246414),(1122,1040432130981970062),(1127,571996609764109550677930729494),(1134,8670811983992216232071),(1137,129206173802669),(1157,19647258430258388293386262),(1158,1040432681274695830),(1186,16926990841650492131688462),(1189,1121528813870252208),(1191,29319698144468883111936022),(1192,869298094524833945),(1203,129207784300683),(1212,16926990841650492131721238),(1228,1116998272918601785),(1239,34155733468823776722681870),(1242,12617969311018801094687),(1244,12483657786),(1246,792729753094414482),(1248,1020139065046356348182167224352),(1255,16912957536),(1276,86749098369333628722675744),(1279,1409054),(1283,824256600088977543),(1291,127008760193063),(1296,1139539913509036205),(1301,12483657843),(1302,1058470170803527855),(1312,95119232442398),(1313,1085496717980590253),(1321,1058442131310518414),(1340,1859756),(1341,9150666051479267631279),(1347,842269349196734606),(1351,12886147105),(1356,126449676247070),(1363,1409102),(1364,1409120),(1372,6442901527),(1377,1139516820207960209),(1379,1067480117562171565),(1380,1139539910891790493),(1391,1000285777286429105597358293021),(1404,9150404794861318774800),(1414,138554572750960),(1417,113643491624268673533354039),(1423,1058470169931014317),(1427,111612981035178),(1428,12886179873),(1429,105565599457344),(1430,105565599539264),(1432,15704998060),(1435,15704997966),(1438,136355146842232),(1439,15704997918),(1442,16913350842),(1445,128655344189494),(1446,16913350686),(1452,9335174031757284933784),(1464,131957100331120),(1466,128658297012326),(1479,100949106403997718168084494),(1495,102262702284858),(1504,136351925117048),(1510,136351925076083),(1511,136351924822074),(1512,15704997984),(1524,12483190862),(1529,1135033562417520711),(1532,864785692964954143),(1543,1022423230030520473),(1546,1085496716772638750),(1549,131947905556510),(1559,824254950485975175),(1563,6714966154390892969998),(1565,1035927981665935530),(1567,10551893412126692392977),(1578,96722736381154319414001696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082588 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x141d583d70675 0x16e01e8037040e 0x123c1db80f70029 0x16c02786e50392) (w 0x81c00280770f26 0x5c3ac803d006e 0x13e0d187b4802b 0x3c13a81331551)) (q (w 0xcc2228009154e 0x54002804f007e 0x76c02a400f802e 0x3e00b8005001e) (w 0x14108829b16b1 0xfc5938324809f 0x1453c82cf063e 0x14019801700b7))) (q (q (w 0x15840dc868a80cb 0x1ae03b805d0426 0x158401585930105 0x17601f805d0426) (w 0x974027809500d6 0x54007803300ca 0x1ca2027c017000a 0xcc032804f00ba)) (q (w 0x1400b8015001e 0x1840b68222801f 0x13fc02c8094802b 0x1544ff8005002f) (w 0xc4153404f801e 0xc6027800f000a 0x844020808f0065 0xf644714041800a)))) (q (q (q (w 0x29041e8840300ab 0x104365803f0066 0x13c007800513fe 0x18dc07a89fe8083) (w 0xde41a48c1b007e 0x1b0454c81530b0a 0x1adc35786bb0d66 0x1403b8041007a)) (q (w 0x2a3c018804f001e 0x141a18032801f 0x3c020c1df0063 0x66c0778524809f) (w 0xfc01981b100b6 0x252027c005009e 0x25e202cc4ff0686 0x9b40ff801b046e))) (q (q (w 0x66c07183d904ee 0x16c19f806b0526 0x1040028033007e 0x25401c803d02a6) (w 0x305200dc00f0062 0xd2460d835103f2 0x2a641bc894f0c6e 0xfc00d86b70d82)) (q (w 0x54c01e800500ee 0x3c02780410072 0xcc15080028037 0x1aec3d3878105c2) (w 0x1dc027801b0e52 0x3c01c803d000a 0x3c07281068037 0x5c33a400f8036))))) (q (q (q (q (w 0x6e002800f0066 0x1401980170345 0x1416282a68063 0xa020c00f087a) (w 0x19ec0fa8311145a 0xa9c01980170082 0x19dc166866f05c2 0x19c400280770062)) (q (w 0xc6007804d0ce6 0xc9433a83d90a49 0x1401f80330362 0x13e0188041801e) (w 0x123a02dc00f0ce9 0xcc10383d100aa 0xc6018800500b6 0x174202ac2a70009))) (q (q (w 0x16e1d28033027a 0x154018866702a6 0x197c027867705c2 0x1403b804d0cde) (w 0x102018c00f0ce2 0xb8402d401b8036 0x3940a9801b0cee 0xe4333866f0cbe)) (q (w 0x1403b86730062 0x5aa002c00f0ce2 0x2314408890d019a 0x4740308063046e) (w 0xf2007c175000a 0xec27f822d0032 0xea00dc0030366 0x5dc0ac401d803a)))) (q (q (q (w 0xa42b480f901f6 0x159c62a4031804a 0x10607585610b26 0xec001801d111a) (w 0x1d6c27f822d0366 0x6c01883b10d76 0x6e001803b0366 0x25401e801d006d)) (q (w 0x2c4dc403189fe 0x151c00780b506aa 0xfe45f486130bc6 0x5d416c801d0682) (w 0x254283800300ae 0x184c3a6400b89fe 0x10c2cb85db071e 0xec3858bcd1656))) (q (q (w 0xd4c008400f8a0e 0x184c20281e10023 0x762c985d718aa 0x47404e80bb060d) (w 0x440a0404d8342 0x15842eb801d080a 0xec0078375009a 0x3aa007c4ff012a)) (q (w 0x1d5c3928be9008a 0xf1a007c00f0f1e 0x3c065870b06ea 0x3e27f80950076) (w 0x315406580430b2d 0x1d6c2b387290e86 0xc005800f0f5e 0xc4283803b0036)))))) (q (q (q (q (q (w 0xec00c83fa8017 0x1b12007c4ff012a 0x184c1df8439025e 0x166c3fd884f1626) (w 0x6b43578c550b2e 0xfec5648683001e 0x1b2435986bb0d6e 0x13fc04a80310016)) (q (w 0x2e001801b0076 0x111c06f82ff1295 0x3c41d8a78801f 0xe7c2ff400f81be) (w 0xcc00b839514f2 0x492005c0030016 0x13fc28380951592 0x2c008cb290076))) (q (q (w 0x27e4026400b8006 0x122417c4017807a 0x15a200cc03d000a 0x99c17c8c2f00ea) (w 0x6e4b389b90342 0x1d2438f80c30c81 0xca40c7804a803b 0xc60d08a2d07b2)) (q (w 0xb34018801d0e7d 0xb344b380190036 0xc6c51083f4803b 0x141c1668003003a) (w 0x6c018401d8016 0x141c00187430037 0x7416680030bd6 0x1fcc02940318016)))) (q (q (q (w 0xb8403480310f56 0x1d6c3c087a70c96 0x76005801d0f26 0x210c08783110141) (w 0x1cfc5d782e107ea 0x17ac00c87490ea2 0x6600182cd12ce 0x68445682671875)) (q (w 0x643a1403183e2 0xb340f880310a0e 0x6600e80030016 0xbe41ec88dd0699) (w 0x259c18d8a2d04ce 0xb61668003005a 0x1cfc5d782c10e99 0x30da021c7490ea2))) (q (q (w 0x7fc00389af1332 0x18ac02583b100c6 0xc441ec80290652 0xc02181a1145a) (w 0x64016803d059a 0x1ca2003c00b003a 0x1c3ad87430082 0x2c001802d007a)) (q (w 0x1e2838019003a 0x6631f8307171d 0x18aa003c033000d 0xc6c51683d9059e) (w 0x2c1668003000e 0x99400d400787f6 0xc52180070062 0x18aa00dc00b059a))))) (q (q (q (q (w 0xbac1ec83cb0402 0x6c003831b145a 0x1e00582cd0006 0x2e0be80751035) (w 0xa003c0070075 0xfd2003c0070022 0x7b40a582d11586 0x4600380050002)) (q (w 0x6e004839f086d 0x760028183181e 0x1c00881831455 0x1c02c80050006) (w 0x46563886a800f 0xcb200ac58d0029 0x88c20282ef0046 0x219c42783a5136a))) (q (q (w 0x166c17183e301da 0x9cc11e87f10b26 0xc62011c2410512 0x26c03d402983e2) (w 0x25c12281590736 0xf54529825f1442 0xfb44b3830305ae 0xc9400d807d1486)) (q (w 0x400180070362 0x824444402d800a 0x2194017c167005e 0x7c408c82d100a2) (w 0xc60ba80070356 0x117c432870d005d 0x29ec53c81e900a2 0xbe00381750062)))) (q (q (q (w 0x1c243830d0051 0xc0f882d10006 0x90404086128053 0x2dc40868b4b0196) (w 0xa459f8b3d166e 0xc016802f168a 0xac5948001006e 0x2f42014c033000e)) (q (w 0xa60198029005a 0xf641e5811309c1 0xfb458f8a2108ca 0x6c4192819700fa) (w 0xb60d18003000e 0x2d1400183f30021 0x46014802d0346 0x442017c18f0399))) (q (q (w 0x140a2805f137a 0x754017852d0352 0x14b40d481bf038a 0x2d1400183f3054a) (w 0xa401681a30022 0xf541cd40118066 0x1c53c82cf022a 0x158445b811a8053)) (q (w 0x70411b81c70b26 0xf2c104852d0c32 0x18c039815f0622 0x1204529827d08ce) (w 0xac01481971442 0xc00380011652 0xb60088037000a 0xb41f9887b0051))))))) (q (q (q (q (q (q (w 0xbe09c8658805b 0x38c2c9824905cd 0xe6411b80a5055e 0x3340c8861909c2) (w 0x1cc0e182710412 0xa4529827d00c6 0x4594802b0216 0x1c01680050006)) (q (w 0x1a45e788ba8057 0xa7c0958bf30a06 0x17ac4e782e7161a 0xdc00183390052) (w 0xc601680950022 0x82406680f1030d 0x9f401a81c304e2 0xc40a2802903d2))) (q (q (w 0xb400280030056 0x11c392402b800e 0xec4054402d8196 0x1acc36486af035a) (w 0xc2b8818c8063 0xd6008802b0052 0x1cfc3c783b10045 0x2c2011c7830dbe)) (q (w 0x90400a85d10696 0x25401b80031782 0x2cb404a80370046 0xdc003802d04f2) (w 0xd404a802b0022 0x492011c03505ce 0xd404a80230a06 0x8e0198035139e)))) (q (q (q (w 0x10ec024812108e1 0xec44078b7106a2 0x2cdc5ba8b451662 0xdc0018007167a) (w 0x2f440088023081a 0x46011819f0046 0x8e00a85d10695 0x100a008c0330021)) (q (w 0x57c0ad82d307ae 0x3e419d402b800e 0x81c0b28a070056 0xae0028003000e) (w 0x1c0d8831b0035 0x9bc0ec401b8006 0xed41ee816d0a56 0xc7a016c1ff0276))) (q (q (w 0xed40b681d90326 0xec401281030cb2 0xac01e8003111a 0xce00d801f03fe) (w 0xd61a98151187d 0x253a01bc7370c7e 0xd4c1da81f3142e 0x941dd8659005a)) (q (w 0xb600f81ff000e 0x2be448580b9028d 0x7cc0ff803d0c86 0xee003801f03f6) (w 0xec1d282db119d 0x140400a80950ba2 0xd4329864315f2 0xf40018037005a))))) (q (q (q (q (w 0x44019801b0056 0x40c039857c805b 0x9601281028067 0x40c03980710395) (w 0xc0168037800e 0xb6008801b003e 0x219c20083dd1381 0xec400a82210bc6)) (q (w 0x1e3c39289990212 0xf4001802d0eae 0x6c00f81ff0056 0xa3456f402d8022) (w 0x8bc04f825103ba 0x178c189859d0456 0xd4c30384d91006 0x1cc4019863f060e))) (q (q (w 0x1cac368888d0e6e 0x32c06487210e4a 0x7c105802d018a 0xf41328003000e) (w 0xb6008801b0056 0xa3c2fc83870041 0x1a0c2ce858d0436 0xf741f985e3047a)) (q (w 0xd4c01884d9100e 0x7c0ff80370c6e 0x6b435b83b1169a 0x1aa435986c90d5e) (w 0x1084001802d0d7a 0x4400d802b007a 0x158c01b82ac8043 0x159c55c816f003e)))) (q (q (q (w 0x1aec3c087af0e52 0xc003801b0042 0x31a010c0110056 0xac0018007001e) (w 0x17640e5848e801f 0x160c54381e900e6 0xb600180070326 0x1c010800f007d)) (q (w 0x21d4026400f8022 0xac01e80030696 0xd4c2eb84d88043 0x6600c863f116e) (w 0x1cbc00c802d078d 0x44015803d0e6e 0xbc3e74019801e 0xd40108650805f))) (q (q (w 0x86015803d005e 0x18c0098281004d 0xdc081802504ee 0xc00381a10042) (w 0xf400c80cb001e 0x8a009c0110056 0xd4328864315f2 0xdc01e80cb005e)) (q (w 0xc00c8013003e 0x4e008802b001e 0x18841d1812109d9 0x53c00a840d0ba2) (w 0x1c944cc83b10196 0x1c00987570f1e 0xac007803d0006 0x20e404a40138022)))))) (q (q (q (q (w 0x10e428783491836 0x13bc27684d903c6 0x165c2cd87fb109e 0xf41d8800318aa) (w 0x132421840158056 0x18dc1a988070062 0x10345a6801f006e 0x6b435b83b1002a)) (q (w 0x1c00986b30d92 0xac007803d0006 0x1a432540138022 0x7c0ff8037128a) (w 0x1ca42b38ab9002e 0x4c3ad86bb0f02 0x4e008802b0006 0xac00780070019))) (q (q (w 0x1ba006c0130022 0x4419c802d17f2 0xb4554800d0006 0x36008800d0672) (w 0xb440f388851689 0x40f6814b057a 0x340028003000e 0x46280808c801f)) (q (w 0x3c1a1801b012a 0x340028003003a 0xaec58f82d08027 0x6c00081ed0296) (w 0x1c00982030362 0x340028003003a 0x4063803e8027 0x4c12d806700fe)))) (q (q (w 0x140018007003a 0x7a009c00d0072 0x303c1f683930052 0x1400180070306) (w 0x1e007800d0072 0x83400480290015 0x19c000818312a2 0x14001800704b6)) (q (w 0x6009800d0072 0xc00684950051 0x4410140078002 0x2540028003000e) (w 0x680010686 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h23 h59 h61 h84 h90 h95 h97 h109 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1248,(R (R Z2458 u47 47) u64 64),Z3827⟩,⟨Z401,Z1500,Z2788,Z3939⟩,⟨Z677,(R u98 Z1827 98),(R u63 (R u61 Z3126 61) 63),(R Z4017 u23 23)⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3560,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1364 u31 31) u59 59),Z2594,Z3864⟩,⟨(R u65 Z450 65),Z1541,(R (R Z2906 u119 119) u128 128),Z3957⟩,⟨Z778,(R u34 Z1911 34),Z3221,Z4035⟩,⟨Z1064,(R (R Z2191 u47 47) u59 59),Z3632,(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z200 1),Z1401,Z2665,Z3902⟩,⟨Z522,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨Z796,(R (R Z1979 u47 47) u55 55),Z3333,(R Z4054 u107 107)⟩,⟨(R u82 Z1119 82),Z2269,Z3688,Z4149⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1444 u84 84) u90 90),Z2745,Z3920⟩,⟨Z617,Z1763,(R Z3017 u90 90),(R Z3994 u103 103)⟩,⟨(R u18 Z891 18),Z2053,Z3460,Z4073⟩,⟨Z1199,Z2342,Z3763,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1277,Z2513,Z3831⟩,⟨(R u1 Z421 1),Z1504,Z2795,(R Z3943 u23 23)⟩,⟨Z694,(R u98 Z1837 98),(R u63 (R u61 Z3139 61) 63),(R (R Z4022 u23 23) u103 103)⟩,⟨(R u18 Z982 18),(R u34 Z2134 34),Z3577,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z1370,(R (R Z2619 u55 55) u59 59),Z3872⟩,⟨Z472,(R Z1551 u90 90),(R Z2911 u128 128),(R Z3961 u79 79)⟩,⟨Z782,(R u34 Z1923 34),(R (R Z3225 u125 125) u128 128),(R Z4041 u112 112)⟩,⟨Z1072,Z2223,Z3639,(R Z4136 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1406,Z2679,(R Z3907 u107 107)⟩,⟨Z530,(R u34 Z1723 34),Z2965,(R Z3979 u79 79)⟩,⟨Z817,Z2011,Z3341,Z4059⟩,⟨Z1158,(R u111 (R u109 Z2303 109) 111),Z3716,Z4153⟩⟩,⟨⟨Z309,(R u61 Z1457 61),(R Z2751 u125 125),Z3924⟩,⟨Z621,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z3092 u59 59) u64 64),Z4005⟩,⟨(R u82 Z912 82),(R (R Z2062 u103 103) u112 112),Z3467,Z4077⟩,⟨Z1211,(R Z2354 u45 45),Z3773,Z1211⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1285 u90 90),(R Z2539 u97 97),Z3847⟩,⟨(R u65 Z434 65),Z1516,Z2805,Z3947⟩,⟨Z721,Z1852,(R u61 Z3184 61),(R Z4027 u23 23)⟩,⟨(R Z1046 u23 23),(R u98 Z2151 98),Z3613,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1390 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1630 u31 31) u64 64),(R u61 Z2919 61),(R Z3965 u79 79)⟩,⟨Z786,(R u98 Z1937 98),(R Z3229 u128 128),Z4045⟩,⟨(R u18 Z1087 18),Z2229,Z3661,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1412,(R Z2696 u84 84),Z3912⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1737 98),Z2990,Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,Z3432,Z4063⟩,⟨(R (R Z1177 u95 95) u119 119),(R u109 Z2309 109),Z3724,Z4157⟩⟩,⟨⟨Z329,Z1479,Z2767,(R Z3929 u107 107)⟩,⟨(R u109 Z651 109),(R u34 Z1802 34),Z3111,Z4009⟩,⟨(R Z940 u23 23),Z2080,Z3495,(R Z4085 u112 112)⟩,⟨Z1218,(R u109 Z2364 109),Z3789,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1305 18),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R u65 Z443 65),Z1534,(R (R Z2881 u55 55) u64 64),Z3953⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z1898 109),Z3194,(R Z4031 u23 23)⟩,⟨Z1057,(R u98 Z2163 98),Z3617,(R Z4118 u107 107)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1395,Z2647,Z3898⟩,⟨Z516,(R (R Z1655 u95 95) u128 128),Z2946,(R (R Z3970 u79 79) u107 107)⟩,⟨Z791,(R u98 Z1950 98),Z3323,Z4049⟩,⟨(R u82 Z1108 82),Z2235,Z3680,Z4144⟩⟩,⟨⟨(R u65 Z239 65),Z1430,(R u61 Z2717 61),Z3916⟩,⟨Z613,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3003,Z3987⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,Z3445,(R Z4068 u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 (R u109 Z2317 109) 111),Z3759,Z4161⟩⟩,⟨⟨Z377,(R (R Z1496 u95 95) u125 125),Z2781,Z3935⟩,⟨(R u109 Z663 109),(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),Z4013⟩,⟨Z963,(R (R Z2114 u97 97) u107 107),Z3505,Z4097⟩,⟨Z1228,(R Z2381 u112 112),Z3799,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1260,(R (R Z2459 u47 47) u64 64),Z3828⟩,⟨Z406,Z1501,Z2789,(R Z3940 u79 79)⟩,⟨Z678,(R u98 Z1828 98),(R u63 (R u61 Z3128 61) 63),(R Z4018 u23 23)⟩,⟨(R u18 Z973 18),(R u34 Z2128 34),Z3561,(R Z4106 u103 103)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1366 u31 31) u59 59),Z2604,Z3866⟩,⟨(R u65 Z452 65),Z1542,(R (R Z2907 u119 119) u128 128),Z3958⟩,⟨Z779,(R u34 Z1916 34),Z3222,Z4036⟩,⟨Z1065,(R (R Z2193 u47 47) u59 59),Z3633,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),Z1402,Z2670,Z3903⟩,⟨Z524,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨Z797,(R (R Z1982 u47 47) u55 55),Z3335,(R Z4056 u112 112)⟩,⟨(R u82 Z1120 82),(R (R Z2271 u107 107) u112 112),Z3697,Z4150⟩⟩,⟨⟨Z300,(R (R Z1446 u84 84) u90 90),(R (R Z2747 u119 119) u125 125),Z3921⟩,⟨Z618,Z1764,Z3071,(R Z3995 u107 107)⟩,⟨(R u18 Z894 18),Z2056,Z3463,Z4074⟩,⟨Z1200,Z2343,Z3764,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,Z2525,Z3832⟩,⟨(R u1 Z423 1),Z1510,Z2799,Z3944⟩,⟨Z695,(R u98 Z1839 98),(R u61 (R Z3149 u45 45) 61),(R (R Z4023 u23 23) u107 107)⟩,⟨(R u18 Z983 18),(R u34 Z2135 34),Z3578,(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1375,(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨(R Z483 u2 2),(R Z1552 u90 90),Z2912,(R Z3962 u79 79)⟩,⟨Z783,Z1929,(R (R Z3226 u125 125) u128 128),Z4042⟩,⟨Z1074,Z2224,Z3641,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1407,Z2681,(R Z3909 u112 112)⟩,⟨Z531,(R u34 (R Z1729 u2 2) 34),Z2966,(R Z3980 u79 79)⟩,⟨Z820,Z2013,Z3388,Z4060⟩,⟨Z1161,(R u111 (R u109 Z2304 109) 111),Z3719,Z4154⟩⟩,⟨⟨Z315,(R u61 Z1466 61),(R (R Z2752 u119 119) u125 125),Z3925⟩,⟨Z630,(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R Z3093 u59 59) u64 64),Z4006⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2064,Z3488,Z4078⟩,⟨Z1212,(R u109 Z2361 109),Z3774,Z1212⟩⟩⟩,⟨⟨⟨Z88,(R Z1286 u90 90),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u65 Z437 65),Z1528,Z2859,(R Z3949 u103 103)⟩,⟨Z722,Z1868,(R u61 Z3185 61),(R Z4028 u23 23)⟩,⟨Z1051,(R u98 Z2154 98),Z3614,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z141,(R (R Z1392 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3895⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1631 u31 31) u64 64),Z2922,(R Z3966 u79 79)⟩,⟨Z787,(R u98 Z1942 98),Z3317,Z4046⟩,⟨(R u18 Z1089 18),Z2230,Z3665,Z4141⟩⟩,⟨⟨(R u65 Z233 65),Z1413,(R Z2697 u84 84),Z3913⟩,⟨Z565,(R u98 Z1739 98),Z2992,Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z3434,Z4064⟩,⟨(R Z1178 u119 119),(R u109 Z2311 109),Z3745,Z4158⟩⟩,⟨⟨Z332,Z1481,Z2768,(R Z3931 u112 112)⟩,⟨Z652,(R u34 Z1803 34),Z3112,Z4010⟩,⟨Z960,(R Z2089 u45 45),Z3496,Z4091⟩,⟨Z1222,(R u109 Z2365 109),Z3791,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1306 18),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u65 Z446 65),Z1535,(R (R Z2883 u55 55) u64 64),Z3954⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1901 u97 97) u103 103),Z3196,(R Z4032 u23 23)⟩,⟨Z1058,Z2166,Z3618,(R Z4119 u107 107)⟩⟩,⟨⟨Z194,Z1398,Z2652,Z3899⟩,⟨Z517,(R (R Z1656 u95 95) u128 128),Z2947,(R (R Z3972 u79 79) u112 112)⟩,⟨Z792,Z1959,Z3325,Z4050⟩,⟨(R u82 Z1109 82),Z2240,Z3683,Z4146⟩⟩,⟨⟨Z267,Z1439,Z2732,Z3917⟩,⟨Z614,Z1746,(R Z3013 u90 90),Z3988⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,Z3446,(R Z4070 u112 112)⟩,⟨Z1182,(R (R u109 Z2327 109) u125 125),Z3760,Z4162⟩⟩,⟨⟨Z384,(R (R Z1497 u95 95) u125 125),Z2782,Z3936⟩,⟨(R u109 Z664 109),(R u34 Z1815 34),(R (R Z3120 u123 123) u128 128),Z4014⟩,⟨(R Z964 u84 84),Z2117,Z3506,Z4099⟩,⟨(R Z1229 u84 84),Z2446,Z3813,(R Z1229 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1273,(R (R Z2460 u47 47) u64 64),Z3829⟩,⟨(R u1 Z411 1),Z1502,Z2793,Z3941⟩,⟨Z681,(R u98 Z1829 98),(R u63 (R u61 Z3135 61) 63),(R Z4019 u23 23)⟩,⟨(R u18 Z974 18),(R u34 Z2131 34),Z3572,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z455,Z1546,(R (R Z2909 u119 119) u128 128),Z3959⟩,⟨Z780,(R u34 Z1917 34),Z3223,(R Z4038 u103 103)⟩,⟨Z1069,(R (R Z2195 u47 47) u59 59),Z3635,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z1403,Z2671,Z3904⟩,⟨Z525,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),(R Z3977 u79 79)⟩,⟨Z814,(R (R Z1983 u47 47) u55 55),Z3337,Z4057⟩,⟨(R u82 Z1121 82),(R (R Z2272 u107 107) u112 112),Z3703,Z4151⟩⟩,⟨⟨Z302,Z1447,(R (R Z2748 u119 119) u125 125),(R Z3922 u23 23)⟩,⟨Z619,Z1769,Z3086,(R Z3996 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2059 u103 103) u112 112),Z3464,Z4075⟩,⟨Z1202,Z2344,Z3765,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1282 u90 90),(R Z2537 u97 97),Z3833⟩,⟨(R u1 Z424 1),Z1512,Z2802,Z3945⟩,⟨Z719,(R u98 Z1841 98),Z3177,(R (R Z4025 u23 23) u112 112)⟩,⟨(R u18 Z985 18),(R u34 Z2137 34),Z3579,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),Z1381,Z2624,Z3874⟩,⟨Z486,Z1606,(R u61 Z2917 61),(R (R Z3963 u23 23) u79 79)⟩,⟨Z784,(R u98 Z1932 98),(R (R Z3227 u125 125) u128 128),Z4043⟩,⟨Z1076,Z2226,Z3644,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1410,Z2690,Z3910⟩,⟨Z541,(R u98 Z1735 98),Z2977,(R Z3981 u23 23)⟩,⟨(R (R Z825 u79 79) u112 112),Z2014,Z3395,Z4061⟩,⟨Z1167,(R u111 (R u109 Z2306 109) 111),Z3721,Z4155⟩⟩,⟨⟨Z318,(R Z1468 u31 31),Z2753,Z3926⟩,⟨Z632,Z1799,(R (R Z3094 u59 59) u64 64),Z4007⟩,⟨Z917,Z2067,Z3489,(R Z4079 u103 103)⟩,⟨Z1216,(R u109 Z2362 109),Z3784,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1293 18),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u65 Z440 65),Z1529,Z2878,(R Z3950 u107 107)⟩,⟨Z723,(R Z1877 u45 45),(R u61 Z3186 61),(R Z4029 u23 23)⟩,⟨Z1052,(R u98 Z2157 98),Z3615,(R Z4116 u107 107)⟩⟩,⟨⟨Z172,(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨Z512,Z1643,(R u61 Z2931 61),(R Z3967 u79 79)⟩,⟨Z789,(R u98 Z1943 98),Z3318,Z4047⟩,⟨(R u82 Z1103 82),Z2231,Z3670,Z4142⟩⟩,⟨⟨(R u65 Z237 65),Z1426,(R Z2699 u84 84),Z3914⟩,⟨Z588,(R u98 Z1740 98),Z2994,Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,Z3437,Z4065⟩,⟨(R (R Z1179 u95 95) u119 119),(R u111 (R u109 Z2313 109) 111),Z3756,Z4159⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1490,Z2769,Z3933⟩,⟨(R u109 Z653 109),(R u34 Z1811 34),Z3113,Z4011⟩,⟨Z961,(R u109 Z2096 109),Z3498,Z4093⟩,⟨Z1223,Z2374,Z3792,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1341,(R u98 (R u82 Z2586 82) 98),Z3862⟩,⟨(R u65 Z447 65),Z1536,(R (R Z2884 u55 55) u64 64),Z3955⟩,⟨(R (R Z749 u31 31) u47 47),Z1905,(R Z3203 u64 64),(R Z4033 u23 23)⟩,⟨Z1059,Z2174,Z3619,(R Z4120 u107 107)⟩⟩,⟨⟨(R u1 Z195 1),Z1399,Z2653,(R Z3900 u23 23)⟩,⟨Z518,(R (R Z1657 u95 95) u128 128),Z2948,(R Z3973 u79 79)⟩,⟨Z793,Z1965,Z3327,Z4051⟩,⟨(R u82 Z1113 82),Z2242,Z3684,Z4147⟩⟩,⟨⟨Z281,(R (R Z1441 u84 84) u90 90),Z2733,Z3918⟩,⟨Z615,Z1751,(R Z3015 u90 90),Z3991⟩,⟨(R u82 (R u65 Z864 65) 82),Z2029,Z3449,Z4071⟩,⟨Z1196,Z2329,Z3761,Z4163⟩⟩,⟨⟨Z388,(R Z1498 u125 125),Z2783,Z3937⟩,⟨(R Z665 u79 79),Z1824,(R (R Z3122 u123 123) u128 128),Z4015⟩,⟨(R Z967 u84 84),(R u34 Z2119 34),Z3524,Z4101⟩,⟨(R Z1234 u84 84),Z2448,Z3823,(R Z1234 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1274,Z2488,Z3830⟩,⟨(R u1 Z414 1),Z1503,Z2794,Z3942⟩,⟨Z692,(R u98 Z1836 98),(R u63 (R u61 Z3137 61) 63),(R Z4020 u23 23)⟩,⟨(R u18 Z981 18),(R u34 Z2132 34),Z3575,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),Z1369,(R (R Z2616 u55 55) u59 59),Z3871⟩,⟨Z471,(R Z1547 u90 90),(R (R Z2910 u119 119) u128 128),Z3960⟩,⟨Z781,(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),(R Z4039 u107 107)⟩,⟨Z1070,(R (R Z2196 u47 47) u59 59),Z3637,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z1404,Z2678,(R Z3906 u103 103)⟩,⟨Z529,(R u34 Z1720 34),(R (R Z2964 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨Z815,(R (R Z1984 u47 47) u55 55),Z3339,Z4058⟩,⟨Z1126,(R (R Z2274 u107 107) u112 112),Z3706,Z4152⟩⟩,⟨⟨Z305,(R u61 Z1454 61),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨Z620,Z1782,Z3091,(R Z4000 u112 112)⟩,⟨(R u82 Z902 82),(R (R Z2061 u103 103) u112 112),Z3465,Z4076⟩,⟨Z1210,Z2345,Z3769,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1283 u90 90),(R Z2538 u97 97),Z3843⟩,⟨(R u1 Z426 1),Z1514,Z2804,Z3946⟩,⟨Z720,Z1850,(R u61 Z3183 61),(R Z4026 u23 23)⟩,⟨Z1023,(R u98 Z2145 98),Z3589,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1389 u95 95) u123 123),Z2636,Z3875⟩,⟨Z498,(R (R Z1629 u31 31) u64 64),(R u61 Z2918 61),(R Z3964 u79 79)⟩,⟨Z785,(R u98 Z1936 98),(R Z3228 u125 125),Z4044⟩,⟨(R u18 Z1082 18),Z2228,Z3656,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1411,(R Z2695 u84 84),Z3911⟩,⟨Z546,(R u98 Z1736 98),Z2978,(R Z3982 u23 23)⟩,⟨(R (R Z827 u79 79) u112 112),Z2016,Z3412,Z4062⟩,⟨(R Z1176 u95 95),(R u109 Z2307 109),Z3722,Z4156⟩⟩,⟨⟨(R Z321 u23 23),Z1478,Z2755,(R Z3928 u103 103)⟩,⟨(R Z643 u45 45),(R u34 Z1800 34),(R (R Z3096 u59 59) u64 64),Z4008⟩,⟨(R Z938 u23 23),Z2068,Z3493,(R Z4081 u107 107)⟩,⟨Z1217,(R u109 Z2363 109),Z3787,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1297 18),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨(R u65 Z441 65),Z1530,(R (R Z2880 u55 55) u64 64),(R Z3952 u112 112)⟩,⟨Z735,(R u109 Z1886 109),(R u61 Z3187 61),(R Z4030 u23 23)⟩,⟨Z1053,(R u98 Z2160 98),Z3616,(R Z4117 u107 107)⟩⟩,⟨⟨Z185,Z1394,(R (R Z2646 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨Z513,(R (R Z1654 u95 95) u128 128),(R Z2936 u59 59),(R (R Z3969 u79 79) u103 103)⟩,⟨Z790,(R u98 Z1948 98),Z3321,Z4048⟩,⟨(R u82 Z1107 82),Z2233,Z3672,Z4143⟩⟩,⟨⟨(R u65 Z238 65),Z1427,Z2700,Z3915⟩,⟨Z590,(R u98 Z1742 98),Z2997,Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,Z3439,(R Z4067 u103 103)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 (R u109 Z2315 109) 111),Z3758,Z4160⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1495 u95 95) u125 125),Z2778,Z3934⟩,⟨(R u109 Z654 109),(R u34 Z1812 34),(R (R Z3118 u123 123) u128 128),Z4012⟩,⟨Z962,(R u109 Z2109 109),Z3500,Z4095⟩,⟨Z1224,Z2375,Z3794,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3863⟩,⟨(R u65 Z449 65),Z1540,Z2904,Z3956⟩,⟨Z777,(R u34 Z1910 34),Z3220,Z4034⟩,⟨Z1063,Z2179,Z3620,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z199 1),Z1400,Z2654,Z3901⟩,⟨Z519,(R u34 (R u1 Z1663 1) 34),Z2958,(R Z3974 u79 79)⟩,⟨Z795,Z1971,Z3328,(R Z4053 u103 103)⟩,⟨(R u82 Z1115 82),Z2265,Z3686,Z4148⟩⟩,⟨⟨Z287,(R (R Z1442 u84 84) u90 90),Z2736,(R Z3919 u79 79)⟩,⟨Z616,Z1752,(R Z3016 u90 90),(R Z3993 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,Z3452,Z4072⟩,⟨Z1197,Z2341,Z3762,Z4164⟩⟩,⟨⟨Z400,(R (R Z1499 u95 95) u125 125),Z2787,Z3938⟩,⟨Z671,(R u98 Z1826 98),(R u63 (R u61 Z3125 61) 63),Z4016⟩,⟨(R u18 Z971 18),(R u34 Z2122 34),Z3559,(R (R Z4103 u103 103) u107 107)⟩,⟨Z1235,(R (R Z2456 u47 47) u64 64),Z3826,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
