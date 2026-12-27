import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857237147676) (lf 155655) (lf 155655)) (lf 1482925) (lf 5973286983) (lf 7584194665)) (node (node (lf 96216999387271) (lf 16644423800) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510375) (lf 133605092925651) (lf 1711436585126035516)) (node (node (lf 7896026205551489900678) (lf 126458870415456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1396146674501828646) (lf 120410617757850) (lf 3506491)) (node (lf 1288047087694594062) (lf 35738221912093) (lf 128108608643239) (lf 3424627))) (node (node (node (lf 10134560903) (lf 119857371365406) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 15772377291) (lf 134706483585203)) (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 132503030849709) (lf 6241853525) (lf 3285391)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 123709890978005) (lf 3162439)) (node (lf 53328528793625) (lf 7084401006900703232156) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (lf 58827831877675) (lf 1679501) (lf 139104933028083)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 1540278906820018198) (lf 3490077)) (node (lf 102814874558611) (lf 136901614280857) (lf 9298167940976811344076) (lf 3391835)) (node (lf 123705863954589) (lf 11806208974138999439392) (lf 7181262891) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 16175079629) (lf 66528305946681)) (node (node (lf 47830836371463) (lf 14362124374) (lf 47830836371463) (lf 47830836371463)) (lf 4094107701) (lf 66526963769417) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 12685107355) (lf 128658297348258) (lf 3309923)) (node (lf 8265006124671624741008) (lf 11953940565911115726914) (lf 139104396091627) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 1646791) (lf 16175177961)) (node (node (lf 11745239183) (lf 12214362166) (lf 11745239183) (lf 11745239183)) (lf 11745452175) (lf 133604958691475) (lf 139104127525053)) (node (node (lf 84628054252200188107210772) (lf 136354475212896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639155) (lf 68725987057755) (lf 3408193)) (node (lf 10805829783) (lf 103916399665309) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 13355835527) (lf 128653464518686) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 1053962173263995018) (lf 134156727763122)) (node (node (lf 1812111379) (lf 12483076154) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 14295916693) (lf 3449251)) (node (node (lf 32437539397643) (lf 138554169589866) (lf 32437539397643) (lf 32437539397643)) (lf 66524279136281) (lf 139103053766869) (lf 3162443)) (node (lf 18143888220177) (lf 1581231) (lf 136905372803273) (lf 3539325))) (node (node (node (lf 5033287691) (lf 14630469667) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 1663119) (lf 139104664576181)) (node (node (lf 86321931657363) (lf 136352327729216) (lf 86321931657363) (lf 86321931657363)) (lf 133602810945683) (lf 14430126230) (lf 3490079)) (node (lf 120409073885339) (lf 136901614182553) (lf 9298167940976408625308) (lf 3539291)) (node (lf 123708011454623) (lf 1441187618644951072) (lf 129207851638955) (lf 131951059927056))) (node (node (node (lf 86321394720907) (lf 12215238710) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 15101141137) (lf 1693419987324829752)) (node (node (lf 118207768879251) (lf 133055269191766) (lf 118207768879251) (lf 118207768879251)) (lf 12685058227) (lf 1794139) (lf 3162419)) (node (lf 86322065875085) (lf 12550758555) (lf 860261) (lf 3309929)) (node (lf 811043) (lf 14228750536) (lf 139104127639725) (lf 131951596797976)))) (node (node (node (node (lf 89070240874630) (lf 10603487262) (lf 89070240874630) (lf 89070240874630)) (lf 127005875314855) (lf 15638012041) (lf 1990771)) (node (node (lf 11745222791) (lf 12214640694) (lf 11745222791) (lf 11745222791)) (lf 35737416605713) (lf 133605361344659) (lf 139104060407996)) (node (node (lf 101715631349911) (lf 16107044965) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 51133398229021) (lf 3522881)) (node (lf 720663361889681550) (lf 139100906021021) (lf 1908841) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 138549069316126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 7315628109) (lf 66528306159669)) (node (node (lf 5570453523) (lf 133053390143546) (lf 5570453523) (lf 5570453523)) (lf 132504104607889) (lf 1098999269653364884) (lf 3383707)) (node (node (lf 32437673615371) (lf 136355683172466) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023577) (lf 139103053766813) (lf 3342675)) (node (lf 53328528777233) (lf 1532063) (lf 1117020816129196200) (lf 86871082516496))) (node (node (node (lf 9597722763) (lf 15435874339) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 1974477) (lf 136905641074869)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 53332287348821) (lf 3227941)) (node (lf 120407194820747) (lf 33539064487979) (lf 1585320401323098144) (lf 3408225)) (node (lf 106113677893777) (lf 12953526433) (lf 129758144315562) (lf 85772107743256))) (node (node (node (lf 918828892453707914) (lf 14362722390) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218155) (lf 1728595) (lf 16712106168)) (node (node (lf 118207768879239) (lf 14630559834) (lf 118207768879239) (lf 118207768879239)) (lf 16443187381) (lf 1558295504352788506) (lf 3408183)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 7047274595) (lf 3342701)) (node (lf 1859747) (lf 15503794375) (lf 1080994218401956012) (lf 86871887822876)))) (node (node (node (node (lf 2617368583) (lf 102265185058846) (lf 2617368583) (lf 2617368583)) (lf 127005875298439) (lf 12175328511995280900106) (lf 1666395641519685682)) (node (node (lf 10035244966473436872712) (lf 133053121708086) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 62126769446929) (lf 1089990970954113170) (lf 3187075)) (node (node (lf 828750302635278484) (lf 128658296356966) (lf 828750302635278484) (lf 828750302635278484)) (lf 828762948696850582) (lf 68725987057741) (lf 3227973)) (node (lf 35736342749213) (lf 139101174472877) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 15906480331) (lf 68727597867061)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 1540279456911474758) (lf 3178773)) (node (lf 50031738707979) (lf 136902151184567) (lf 123709890863261) (lf 3490135)) (node (lf 53330676293657) (lf 864793395251757214) (lf 7315742795) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 16107044899) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 1646737) (lf 1135041812513849524)) (node (node (lf 47832447000599) (lf 16241279043) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 66526426882121) (lf 3162407)) (node (lf 8043618172539944263826) (lf 1414163272302936090) (lf 15101296800) (lf 3539297)) (node (lf 123705863905425) (lf 614467) (lf 68727060930637) (lf 102264782405656))) (node (node (node (lf 1215980696489771014) (lf 15436464230) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 12684992653) (lf 63228026183699) (lf 68727329235005)) (node (node (lf 118209782210711) (lf 133055537627226) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 120960977617098) (lf 3211577)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 6913024071) (lf 3285391)) (node (lf 1417379) (lf 15503777927) (lf 925799) (lf 102265050841116))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155772080156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 98967590600866) (lf 7047028807) (lf 7584194609)) (node (node (lf 9731956871) (lf 16912859260) (lf 9731956871) (lf 9731956871)) (lf 11879702699) (lf 118211795902611) (lf 139104664527069)) (node (node (lf 7896026205551422750854) (lf 128657893703776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501828630) (lf 1810525) (lf 3522875)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 128108608413863) (lf 3506547))) (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 14698504331) (lf 133605898215603)) (node (node (lf 6493974569610265067656) (lf 117660227125306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 7852466261) (lf 3293443)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 123709890977997) (lf 3211591)) (node (lf 35736342749201) (lf 9298023808194401697964) (lf 132506789404841) (lf 3441021))) (node (node (node (lf 2885787659) (lf 1335363) (lf 2885787659) (lf 2885787659)) (lf 58827831861259) (lf 15906611405) (lf 136905641320661)) (node (node (lf 14161436819) (lf 128655746220096) (lf 14161436819) (lf 14161436819)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3359007)) (node (lf 120407060603027) (lf 106115288604825) (lf 8265136760400524181660) (lf 3440987)) (node (lf 123705863954585) (lf 1441187618913452080) (lf 130307900334283) (lf 123154966773776))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 15101173905) (lf 1693419988130267224)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 7852204085) (lf 66526963769369) (lf 3326251)) (node (lf 85837127663781805736280076) (lf 103916399648939) (lf 133056343859362) (lf 3342691)) (node (lf 319523) (lf 1679561) (lf 132507057873101) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 133051376877596) (lf 1204363) (lf 1204363)) (lf 10847144904496058220550) (lf 15638012103) (lf 16175177905)) (node (node (lf 10671480971) (lf 117659958689846) (lf 10671480971) (lf 10671480971)) (lf 11745419407) (lf 133605361377491) (lf 139104597410012)) (node (node (lf 84628054252200188107210760) (lf 138553498501216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957911) (lf 53332555816989) (lf 3440961)) (node (lf 10671579287) (lf 139100906021045) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 1679437) (lf 133605831098546)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 16443482325) (lf 3482023)) (node (node (lf 50031738724379) (lf 133057014022256) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 121510733455517) (lf 3342667)) (node (lf 35736342732825) (lf 1581215) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 2885902347) (lf 14631067738) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 1630351) (lf 134706483601589)) (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (lf 133603213631667) (lf 118211594469526) (lf 3522847)) (node (lf 102815008776339) (lf 7084382990303170461848) (lf 1843297) (lf 3244381)) (node (lf 88521223381137) (lf 12953559225) (lf 129758144512202) (lf 133050571571216))) (node (node (node (lf 95118293082253) (lf 12483674170) (lf 95118293082253) (lf 95118293082253)) (lf 7315234829) (lf 16174882961) (lf 136905641238713)) (node (node (lf 87421443301511) (lf 136353804124246) (lf 87421443301511) (lf 87421443301511)) (lf 12148170901) (lf 1558296054712647754) (lf 3277107)) (node (lf 103914386186389) (lf 102816351084699) (lf 893029) (lf 3178861)) (node (lf 1368227) (lf 1630279) (lf 130307900154029) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 1663051) (lf 64329148424243)) (node (node (lf 11745353871) (lf 126456051843126) (lf 11745353871) (lf 11745353871)) (lf 62126769446957) (lf 981902380739747986) (lf 1139544861982818492)) (node (node (lf 101715094462601) (lf 16241279077) (lf 101715094462601) (lf 101715094462601)) (lf 12282388647) (lf 68725718605853) (lf 3547567)) (node (lf 1318945) (lf 106115557138589) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 1425443) (lf 40134926016521) (lf 40134926016521)) (lf 12416524455) (lf 7315496973) (lf 68727329415253)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 1761367) (lf 3326217)) (node (node (lf 50029859659787) (lf 138554706460786) (lf 50029859659787) (lf 50029859659787)) (lf 94300641436780481642561560) (lf 139103322218709) (lf 3359063)) (node (lf 53330676293661) (lf 1499311) (lf 1117024664621220008) (lf 10939924496))) (node (node (node (lf 10403029131) (lf 15436374118) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 1679505) (lf 139104664330421)) (node (node (lf 17044108140563) (lf 15435874371) (lf 17044108140563) (lf 17044108140563)) (lf 8929061901273753084066) (lf 53332287348809) (lf 3260709)) (node (lf 120409073868947) (lf 33539064487963) (lf 193520556802080) (lf 3440993)) (node (lf 123705863938193) (lf 12953460897) (lf 129207784521898) (lf 86871619387416))) (node (node (node (lf 1171471) (lf 14631157850) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 63228026200147) (lf 16712007864)) (node (node (lf 118209782161559) (lf 126458467762266) (lf 118209782161559) (lf 118209782161559)) (lf 16443220149) (lf 121510733439179) (lf 3424567)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 7047274567) (lf 3162479)) (node (lf 368681) (lf 127008023060679) (lf 1135037413930401964) (lf 10940022812)))) (node (node (node (node (lf 2617434119) (lf 105563719991326) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 14698520779) (lf 1666395090623021106)) (node (node (lf 9731956873) (lf 136351656640566) (lf 9731956873) (lf 9731956873)) (lf 11216124826914660876304) (lf 1744981) (lf 3195139)) (node (node (lf 828746454143238280) (lf 131956831289446) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515577) (lf 53332555702301) (lf 3260741)) (node (lf 53328528793629) (lf 139101174472861) (lf 66527500509225) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 13758980237) (lf 112434528969722038816768052)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 12617969311018801217558) (lf 3490073)) (node (lf 87421711769747) (lf 136901614297241) (lf 139103322218653) (lf 3539287)) (node (lf 53330676293649) (lf 1581121) (lf 7315742763) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 1974497) (lf 1135043461982617780)) (node (node (lf 30238650327059) (lf 16643981379) (lf 30238650327059) (lf 30238650327059)) (lf 3825639475) (lf 48934106505241) (lf 3211559)) (node (lf 8043618172539944263818) (lf 1414162721943142426) (lf 1859683) (lf 3162467)) (node (lf 123708011454617) (lf 680003) (lf 68727060930605) (lf 105563317338136))) (node (node (node (lf 87420906365067) (lf 15704899690) (lf 87420906365067) (lf 87420906365067)) (lf 15906349229) (lf 102157552558725185994768402) (lf 1711436585663037532)) (node (node (lf 118209782145159) (lf 136354072559706) (lf 118209782145159) (lf 118209782145159)) (lf 31339772796951) (lf 990912328639266970) (lf 3359035)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 6913024039) (lf 3457393)) (node (lf 1482915) (lf 127008023044231) (lf 876647) (lf 105563585773596))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 7047159881) (lf 7584161841)) (node (node (lf 96217938927759) (lf 102266795671606) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 133605361361107) (lf 139104664527037)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 1396146674501730326) (lf 53332555817045) (lf 3350935)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 127008828350631) (lf 3539315))) (node (node (node (lf 10134610055) (lf 10604027934) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 15772246155) (lf 134156727894226)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 14832804051) (lf 3326211)) (node (node (lf 50029859676187) (lf 133056611369066) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023607) (lf 139103322218715) (lf 3342663)) (node (lf 53328528793617) (lf 1581243) (lf 136904835915977) (lf 3473789))) (node (node (node (lf 1812062219) (lf 14362001443) (lf 1812062219) (lf 1812062219)) (lf 10994736873683535806474) (lf 15906480269) (lf 136905641320629)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945179827) (lf 14430126278) (lf 3408159)) (node (lf 102814874558603) (lf 136902151184553) (lf 9298167940976811344028) (lf 3473755)) (node (lf 106113677910161) (lf 1441187618913452064) (lf 130307900334251) (lf 126453501706256))) (node (node (node (lf 7453250302387237781643) (lf 16912449571) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 16174915729) (lf 1693419988130267192)) (node (node (lf 47832446984199) (lf 128657222615126) (lf 47832446984199) (lf 47832446984199)) (lf 4094074901) (lf 66526426767385) (lf 3211569)) (node (lf 103914654638235) (lf 12550824107) (lf 133056612294818) (lf 3178857)) (node (lf 352291) (lf 1745097) (lf 132507057873069) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 1908937) (lf 16175145137)) (node (node (lf 11745222795) (lf 119858981978166) (lf 11745222795) (lf 11745222795)) (lf 792729753094504590) (lf 120410953375891) (lf 139104597409980)) (node (node (lf 84122774184073) (lf 15435874405) (lf 84122774184073) (lf 84122774184073)) (lf 12416639143) (lf 68725718605909) (lf 3473729)) (node (lf 10671579279) (lf 103916399599773) (lf 127558852591782) (lf 3375481))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 6241755211) (lf 2007157)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 14832803989) (lf 3514795)) (node (node (lf 32437673615379) (lf 136355548954736) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023605) (lf 139103053766861) (lf 3162451)) (node (lf 53328528777241) (lf 1532087) (lf 136904835670185) (lf 83572547584016))) (node (node (node (lf 5033385995) (lf 15033172003) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 13557612686) (lf 139104933028053)) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (lf 133602945163411) (lf 14430027926) (lf 3178789)) (node (lf 120407194820755) (lf 9150449853405433594024) (lf 53332555800609) (lf 3318163)) (node (lf 106113677893785) (lf 12953559217) (lf 129758144512170) (lf 136349106503696))) (node (node (node (lf 112710479126669) (lf 12886327360) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 16175079569) (lf 16712106216)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 16443154611) (lf 1558296054712647706) (lf 3309875)) (node (lf 103914386186381) (lf 846779546229620890) (lf 958565) (lf 3244397)) (node (lf 1400995) (lf 12027736542807803314182) (lf 139104396091597) (lf 136349643374616)))) (node (node (node (node (lf 1006706695) (lf 11678236702) (lf 1006706695) (lf 1006706695)) (lf 127005875364007) (lf 50032947060747) (lf 1666395641519816786)) (node (node (lf 6420178585566483398790) (lf 128655075131446) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416572945) (lf 1089988771796639890) (lf 1139544861982818492)) (node (node (lf 6789122479188201341064) (lf 16643981413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388631) (lf 68725987057749) (lf 3178821)) (node (lf 18144022470681) (lf 139101174472885) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 9740205152083657170950) (lf 1425571) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 1679563) (lf 68727329415221)) (node (node (lf 12013707411) (lf 138550948364346) (lf 12013707411) (lf 12013707411)) (lf 8855301943827363070096) (lf 48934106587159) (lf 3244303)) (node (node (lf 50031738740763) (lf 138555109113976) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 123709890928797) (lf 3408215)) (node (lf 35736342700049) (lf 1499295) (lf 1925227) (lf 11678122000))) (node (node (node (lf 11476770955) (lf 15704342563) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 1843401) (lf 1135043461982863540)) (node (node (lf 30238650343447) (lf 15704342595) (lf 30238650343447) (lf 30238650343447)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3309861)) (node (lf 120409073868939) (lf 1414163272303001642) (lf 193520556769312) (lf 3490145)) (node (lf 123708011454621) (lf 869298094524989600) (lf 1941613) (lf 11678187544))) (node (node (node (lf 17043571204107) (lf 15033811040) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 63228026216531) (lf 2072701)) (node (node (lf 118208171532435) (lf 128657491050586) (lf 118208171532435) (lf 118208171532435)) (lf 16443154581) (lf 121510733439131) (lf 3506487)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 7047274535) (lf 3211631)) (node (lf 10773348927599370633250) (lf 15503909063) (lf 1135039063399170220) (lf 11678220316)))) (node (node (node (node (lf 4764917767) (lf 10603749406) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 15772262603) (lf 134706483716307)) (node (node (lf 97317584773261) (lf 138550679928886) (lf 97317584773261) (lf 97317584773261)) (lf 106114751783085) (lf 5973385299) (lf 3227907)) (node (node (lf 828750302635278472) (lf 133056342933606) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953558581) (lf 68725987057693) (lf 3293509)) (node (lf 18144022437905) (lf 139100905971869) (lf 108807456308923179341512744) (lf 3375485))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749897) (lf 1810637) (lf 112434676543674628493180980)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 1540279456911474710) (lf 3522841)) (node (lf 87421711769739) (lf 106115288703129) (lf 139103053717661) (lf 3293529)) (node (lf 88521357631641) (lf 35738222010417) (lf 7181459531) (lf 9664225296))) (node (node (node (lf 13624270987) (lf 16241279011) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 1843345) (lf 2039929)) (node (node (lf 47830836371475) (lf 119861129461846) (lf 47830836371475) (lf 47830836371475)) (lf 4094074931) (lf 66526426882073) (lf 3309863)) (node (lf 8043618172539877081226) (lf 12685107379) (lf 106993846205060452603936802) (lf 3195235)) (node (lf 7084274890716363292816) (lf 811075) (lf 68726792233005) (lf 10201096216))) (node (node (node (lf 9731956875) (lf 16107552880) (lf 9731956875) (lf 9731956875)) (lf 15906218125) (lf 102158438020455122562727954) (lf 1711436585663037500)) (node (node (lf 6715326495144419672198) (lf 138553095848026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772698647) (lf 120960977617050) (lf 3391803)) (node (lf 1302559) (lf 68723570860061) (lf 6912794663) (lf 3359091)) (node (lf 1417385) (lf 1035945575462789254) (lf 201218144944230) (lf 10469531676))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 12101532535098123534344) (lf 1657386792527921200)) (node (node (lf 10671497359) (lf 105565330604086) (lf 10671497359) (lf 10671497359)) (lf 11745452199) (lf 120410819158163) (lf 139104664395965)) (node (node (lf 31338296188951) (lf 133055940280416) (lf 31338296188951) (lf 31338296188951)) (lf 1396146124410372118) (lf 53332555817037) (lf 3375425)) (node (lf 10805829787) (lf 106115557187741) (lf 127558852821190) (lf 3277173))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 129207314768011) (lf 134156727894194)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 16443416787) (lf 3350935)) (node (node (lf 32437539397651) (lf 136355146301546) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136297) (lf 123709890977949) (lf 3424585)) (node (lf 53330676293663) (lf 1581239) (lf 136904835915945) (lf 3506557))) (node (node (node (lf 2885804043) (lf 14362632278) (lf 2885804043) (lf 2885804043)) (lf 129204361732267) (lf 1663175) (lf 139104664576213)) (node (node (lf 10182981059645284720658) (lf 133053792796736) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133603213615283) (lf 118211594469526) (lf 3440927)) (node (lf 120407060603019) (lf 136902151184537) (lf 9298167940976811278492) (lf 3490139)) (node (lf 123705863954577) (lf 1441187618913386528) (lf 130307900137643) (lf 128652524994576))) (node (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 16175079625) (lf 1693419988130136120)) (node (node (lf 87421443301523) (lf 131955757547606) (lf 87421443301523) (lf 87421443301523)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3244337)) (node (lf 121506840682651) (lf 12550824091) (lf 827491) (lf 3211625)) (node (lf 417827) (lf 1745101) (lf 139104127639757) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1646729) (lf 132506990739632)) (node (node (lf 10671480967) (lf 123157516910646) (lf 10671480967) (lf 10671480967)) (lf 1450033) (lf 133605092909203) (lf 139104597278908)) (node (node (lf 101715094462613) (lf 15704342629) (lf 101715094462613) (lf 101715094462613)) (lf 12416639127) (lf 68725718605901) (lf 3506497)) (node (lf 10671546511) (lf 139100906021037) (lf 127008761233574) (lf 3408249))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 7315497035) (lf 68727597867123)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 132504104607913) (lf 16443416725) (lf 3547567)) (node (node (lf 50029859659795) (lf 138554572243056) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023593) (lf 121510733389981) (lf 3293523)) (node (lf 35736342732817) (lf 1532079) (lf 1080992019110232232) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 15033720928) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 1843405) (lf 139104933028021)) (node (node (lf 117108525703317) (lf 14630469699) (lf 117108525703317) (lf 117108525703317)) (lf 133603213598867) (lf 118211594469526) (lf 3195173)) (node (lf 102815008776331) (lf 1531963) (lf 193520556802136) (lf 3375457)) (node (lf 123705863938201) (lf 12953559201) (lf 1062978719843958954) (lf 138548129792016))) (node (node (node (lf 918828891648401546) (lf 1425475) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 1080987069563076752) (lf 136905574121656)) (node (node (lf 118208171548823) (lf 123159932829786) (lf 118208171548823) (lf 118208171548823)) (lf 12685090997) (lf 1558296054712582170) (lf 3359031)) (node (lf 103914386137229) (lf 1548349) (lf 1892455) (lf 3309933)) (node (lf 1466531) (lf 14430052551) (lf 139104396091565) (lf 138548666662936)))) (node (node (node (node (lf 1543626759) (lf 100066161770526) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 58829979607051) (lf 1666395641519816754)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 1089990970819895442) (lf 3162371)) (node (node (lf 720660063086346376) (lf 16912449637) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617327796375) (lf 53332555767837) (lf 3195205)) (node (lf 18144022470673) (lf 106115557073053) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 84122371432583) (lf 12214255651) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 14832738507) (lf 68727597867093)) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 47834326425623) (lf 3522833)) (node (lf 50031738707987) (lf 106115288719513) (lf 139103322218701) (lf 3424599)) (node (lf 53328528744465) (lf 1433759) (lf 7315742819) (lf 100065222246416))) (node (node (node (lf 13624254603) (lf 15704809578) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 1974473) (lf 1117027414004367540)) (node (node (lf 47830836387863) (lf 16107044931) (lf 47830836387863) (lf 47830836387863)) (lf 8929061901273685835922) (lf 53332287348761) (lf 3326245)) (node (lf 6862900449933387776138) (lf 1414163272303001626) (lf 1585320401323098144) (lf 3514795)) (node (lf 106113677861009) (lf 581699) (lf 68727060930667) (lf 100065759117336))) (node (node (node (lf 17043571204103) (lf 1425509) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 63227757748243) (lf 68727329366109)) (node (node (lf 118208171532423) (lf 131956025983066) (lf 118208171532423) (lf 118208171532423)) (lf 9002857885867424759956) (lf 120410684874907) (lf 3522871)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 57731273252903) (lf 3244399)) (node (lf 1384611) (lf 14430036103) (lf 925803) (lf 100066027552796)))) (node (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (lf 8486322024707295297670) (lf 129207314784459) (lf 134706483716275)) (node (node (lf 11879456909) (lf 105565599039546) (lf 11879456909) (lf 11879456909)) (lf 97318524526737) (lf 7852433491) (lf 3260675)) (node (node (lf 828750302635262088) (lf 136354877866086) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136309) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 35736342749209) (lf 139100905906333) (lf 136905372803303) (lf 3391869))) (node (node (node (lf 1138699) (lf 12885426211) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 1941709) (lf 112434676557187076642734132)) (node (node (lf 12013756563) (lf 12885729344) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 1540279456911376406) (lf 3391773)) (node (lf 120407194837147) (lf 136902151184565) (lf 139103053652125) (lf 3359067)) (node (lf 88521357631633) (lf 35738221944865) (lf 7181459499) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 1974417) (lf 66528306077785)) (node (node (lf 30238650327047) (lf 123159664394326) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 66526963769429) (lf 3244331)) (node (lf 33537319477275) (lf 12685107371) (lf 133606435250403) (lf 3228003)) (node (lf 8265006124671624773776) (lf 630857) (lf 110016382146554406048989228) (lf 117657945423896))) (node (node (node (lf 87420906365063) (lf 16241770610) (lf 87420906365063) (lf 87420906365063)) (lf 8707709976289488486540) (lf 120410953392339) (lf 1711436585662906428)) (node (node (lf 7896026205551489900690) (lf 15033213024) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11437233557518980268054) (lf 120960977551514) (lf 3440955)) (node (lf 1288047087694594070) (lf 68723839311925) (lf 128108608643271) (lf 3391859)) (node (lf 1482921) (lf 1646665) (lf 1974385) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b249bc48b0989 0x24ee3da89398532 0x21f249ec4090899 0x250643c893f8bf2) (w 0x1c1c4a1c7ab0d85 0x1f924a3c17f128b 0x1eac383494989c6 0x25364a283c69297)) (q (w 0x24b448284e30fd1 0x254609a817e929f 0x23ec41788b3034e 0x25602d809492a7) (w 0x2402388c6af0e21 0x1c3a4a4c91f1292 0x255636483c90d5a 0x1c2c4abc7930f21))) (q (q (w 0x256e09a88a692b3 0x1d4a4aec55f0b0d 0x1e463c8895f8f26 0x258e33389618aaa) (w 0x22aa4b2c1a70aa9 0x1d3a4b3c8f3026a 0x25ae0c189699286 0x1d3a4b6c7ab0f19)) (q (w 0x1eac37d496f8f56 0x1b524b9c74f12e3 0xf840fa871d0e9a 0x25de0dd855492eb) (w 0x1bba4bcc2cd0021 0x108427c496d92da 0x25f611a85b292f7 0x25fe229845907d1)))) (q (q (q (w 0x11324c0c6af0d95 0x38c4a8498387d6 0x20224c3c1a7130b 0x93440c498986ea) (w 0x3c4266424d902a 0x17dc2fd891a9317 0x263e09a8180931b 0x68c3e14991834e)) (q (w 0xfd43e24993834e 0xb3c00849958f7e 0x1e64374499783de 0x1ba60fa82c10d9a) (w 0xf0a4ccc3250601 0xbc432d499b86ee 0x18e41bc867c933b 0x268620484cc933f))) (q (q (w 0x268e0d080d50305 0x1a324d2c2e705a1 0x1c1a4d3c26f04e2 0x26ae1aa89a992e2) (w 0x26b60d38377078a 0x172a4d7c6410c51 0x25140c149b18bc2 0xe1c45a49b3878e)) (q (w 0xcf410143879196 0xe6c1c8889e936b 0x1e843a84387870e 0xea440a49b78f3e) (w 0x73c41149b98756 0x26f618d811e9377 0x1d524dfc6b10f39 0x270e38789c18eae))))) (q (q (q (q (w 0x271e1e389c58aa6 0x1b0a354c6a90de5 0x25a42a946f3937e 0x1e7c3d087089393) (w 0x424e6c3c71397 0x1cfa4e7c143028e 0x274e3a789d18f56 0x1bf24eac6ad0e01)) (q (w 0x275e36286fd8f42 0x22924eac9d50e8d 0x424ecc83d139e 0x5040a2884b9096) (w 0x1e724ecc9d90292 0x14c448549db93a2 0x219e433801093bb 0x42420c8410021))) (q (q (w 0x20f4008484f909e 0x277e22a83e8907b 0x15644f0c5370a66 0x277e29189de93c7) (w 0x14de29b853307d1 0x13fa4dac3431369 0x5624f2c52d0836 0xfa20acc15b0016)) (q (w 0x1eac377415b889e 0x27a64b6830493cf 0x1c1a4f5c9590ccd 0x27be18289ed93ce) (w 0x1bd24f8c2b706ad 0x1b2418289f38d5a 0x27de3c9873693eb 0x27ee25f89f98d8e)))) (q (q (q (w 0x1e344fec7ab0e65 0x280635486c693ff 0x23aa41cc8390021 0x280e45c888b064a) (w 0x226a502c52d07d1 0x281e447888b09aa 0x1e7a504c9fd0e9d 0xd1c08f4a0b8f42)) (q (w 0x1b2635686c8941b 0x24224a5c94b0e65 0x283e44788bd064a 0x7d437c879b0d9d) (w 0x1ab43aa85528df3 0xb0c35086ea8d5b 0x211c10146a18da6 0x1c5638a83e0908f))) (q (q (w 0x1a9e0fa86a70dad 0x13f236bc733097d 0x19043384a11817a 0x28564e183c69427) (w 0x1bc250bc0bf0021 0xc1c1ab8a198dfa 0x287632086269437 0x1d0250fc55f0b99)) (q (w 0x288e39a8a218f42 0x19b2512c45b125d 0x167c4714a278c82 0x168c2c64a2991ce) (w 0x19c2516c20f1457 0x108c27c4a2f8636 0x20ac2fb88289463 0x28d623a88f29467)))))) (q (q (q (q (q (w 0x28de1bb8375101d 0x28e645583751009 0x28ee40583751161 0x28f63fa83851105) (w 0x4251fc9550305 0x4944774a41906a 0x17ac2e74a439006 0x1322522c41d048e)) (q (w 0x10342d84a478906 0x17e449145b18c1e 0x48c4024a498bf6 0x1dea525c8ab104e) (w 0x17dc43d46ab8d56 0x1354440477b90fa 0x144c4774a4d90e2 0x1742527c8031216))) (q (q (w 0x17d2528c26f04f6 0xf9c2374a53887e 0x1e4c3c04a5587ca 0x10a252bc6ff0f03) (w 0x1df252cc44d086a 0x29763838a5b8f56 0xd3252fc5d50c1d 0xf121a6c1fd0402)) (q (w 0x11fc1f44a619396 0x29963d086f094c7 0x26fc3be4a678efe 0x29a61fb844c937f) (w 0x422abc7910aad 0xd5a07ac0f701ea 0x1e6434b47919352 0x29ae0fa80030d9a)))) (q (q (q (w 0x199a536c5910cc9 0x18bc4174a6f89c6 0x1dfe3d0877e94e3 0x1df6358877d0c2d) (w 0x29ce49383251185 0xa538ca711061 0xff234cc6990d2e 0x18bc30c4a758812)) (q (w 0x29d653a844c94ef 0x1fb253cc4a50a91 0xd6253dc323064a 0xc944364a7d9352) (w 0x115c1f44a7f90d2 0x1abe35787029503 0x155c381c32914dd 0x7c42b14a6f89c6))) (q (q (w 0x2a0e4b8879c8ac7 0x2a1602f80610ba5 0x174a543c4210899 0xf2202ec05b00ba) (w 0x17842e64a89864a 0x2a3631686169517 0x1a3a547c62d0d15 0x1a2a548c62d06de)) (q (w 0xc9440d4a938bc2 0x2a5e15e861a952b 0x13e4502c5291409 0x2a6e4f683029533) (w 0x1a3a263c0e9098d 0x2a7e2818a9d8c5a 0x2a8634882f30d15 0x13e2551c2bd06ad))))) (q (q (q (q (w 0x129c24a4aa5890a 0x2aa630585f0954f 0x1a42555c2050b15 0x1e643964aad8956) (w 0x2abe31686668e5b 0x277a394c7990e51 0x24c52049df8a42 0x1084280408f811e)) (q (w 0x2ace326868e9563 0x1a0255ac93b10f9 0xca44644ab78bae 0x2aee1db886c9573) (w 0x113255ec48b0a01 0x11540ad4abf87ea 0x2b061f783e882b7 0x1fea291c52307d1))) (q (q (w 0x27a43324ac386fa 0x2b1655d881a93d3 0xad2563c43709f9 0xfdc26742b58402) (w 0x299653287409593 0x1962565c4a507d1 0x2b36336867305e2 0x1562291c5210a45)) (q (w 0x18b433641898312 0x19c411d85ae959f 0x86c2c44ad18cda 0x1ac43ce868095a7) (w 0xae415d8a6a8d63 0x1a1c179865a95ab 0x7de0fb801095af 0x1f5256cc46707d1)))) (q (q (q (w 0x154256dc8690646 0xf9c2a34a15942a 0x18422645458a8a 0x132256ec08b0322) (w 0x12ac3124adf8916 0x2b8e24284fd15c3 0x19c2572c5250d1d 0x220a573c66d0476)) (q (w 0x1a840fa4ae98d1e 0xd7e1af868c8d43 0x1402575c9690aa1 0x35c0bf4ac7958e) (w 0x2bbe2c2856295db 0x602578c7a10d89 0x68c1ab8af393ae 0x29941814af586ee))) (q (q (w 0x299623a82bd09da 0x2bde20684090b19 0xd6257cc55f0c49 0x9ec3454afb93ae) (w 0xc0c500818295fb 0xbbc13d820295ff 0x2c063388ae70d16 0xf12581c3850789)) (q (w 0x1ac439f49eb93d6 0x28242aa46b189d6 0x2272583c4bf160b 0x2bc43a04b0986ee) (w 0x4d427789510e83 0x11862308ad895e3 0x60456cc9690aa9 0x2c36091817e9617))))))) (q (q (q (q (q (q (w 0x2bb406b84d713f5 0x1eb40cb87d0961f 0x133e1fa84ce9623 0x1542589c50909dd) (w 0x2c5e2768b1593a6 0x1d1c30a87570f05 0x2c6e11c803c9633 0x106435287050e55)) (q (w 0x179c2e54b1d8006 0x1a02590c41d163f 0x16ca1dfc553077e 0x192c32182030bca) (w 0x2c960c983c49647 0x1ce2593c2b70c51 0x2ca618189f393e6 0x1fd2593c62d164d))) (q (q (w 0x64c0cd811f019e 0x2cb650083029657 0x17844414b2f82fe 0x2cce2f282029663) (w 0x1cde39b895f0aa1 0x1d5c37a857d060d 0x60a4afc0e30eaa 0x5fa59ac4bd13f2)) (q (w 0x27ec0bf4b3795b2 0x162259cc0e313f7 0x2cf61088b3b8b46 0xb041bd824506b5) (w 0x1c043d3899f0d02 0x14242a887550eae 0x1bb44a085e11106 0xc351874d0dc2)))) (q (q (q (w 0x20cc43780e101ba 0x267e09a85d50b6a 0x1fd259fc1a10fa9 0x19f4289836f02f2) (w 0x2cc44a04b418cf6 0x1d3c2a885091663 0x21ac4a886c30f56 0xe443fa46c3902a)) (q (w 0x142428588831687 0x257c3d586d6968b 0x2d1457446d78e9e 0x15424afc5030a12) (w 0xf8236bc0e30dae 0x4643ea471f8e3e 0x12fc18d81070326 0x1d4439a86670aa2))) (q (q (w 0x19ec3cf87a10f1e 0x191c25788830a12 0x84c59d41078c5a 0x1622574c2030bea) (w 0x7f45918587005e 0x1894325864715d2 0x1322574c3e70abe 0x2cee3218629062a)) (q (w 0x2d1e40a81a10d85 0x2d1c43a845b127d 0x250249fc879075a 0x2d2643a8b4788b6) (w 0x3e43ea893f09c6 0x220426480d101e6 0x2ccc56840f99676 0x19c249fc2c715ce))))) (q (q (q (q (w 0x2ec49f8b33934a 0x24fe32186290992 0x2cee33285750609 0x69459580390f69) (w 0x29fc1d2886b12a2 0x17941018b3b0636 0x1f5407788151282 0x1e3c36286f10e06)) (q (w 0x142433d879f0f42 0x21e443485d5106a 0x220c068864b0c5a 0x2cae2648b490c8e) (w 0xc0c2a8896f0ddd 0x2cee4e5868092df 0x2d2e1bb81b9078a 0x25ba5a6c9b910d9))) (q (q (w 0x21a44368a7f034e 0x17844418509074a 0x117c2fa496f9282 0x1ed43fa84b10a7a) (w 0x6940cd820105d6 0x20544b786c305a2 0x25be15b83e7106a 0xec44368b4b10d5)) (q (w 0x178444185090756 0x3bc3ea83291282 0x34443485d512de 0x154a4b7c4c90176) (w 0xc0c37787ab0e9e 0x21a44368a7f034e 0xf54158803c8ddf 0x12c42a281cd023e)))) (q (q (q (w 0xb440ff82eb05d2 0x142437789b5074a 0x25042f085e51106 0x138c3ea80ef102a) (w 0x132406880bb12de 0x2cac31482b70a96 0x3e441a893f1102 0x19b207ccb4910e6)) (q (w 0x190c56882b18c12 0x153c4db867a8a8b 0x191c44185090ddf 0x69436b493f8c5a) (w 0x21b41bb886a92df 0x20544dc83b1136b 0x1e9c340896f1657 0x14242a787550eae))) (q (q (w 0x178422f88830f6a 0xadc43c85d51282 0x2d2e526887110d2 0x1ed40d2899f0d85) (w 0xfc045807d102a 0xb34165801110d6 0x20d43148b4b05f2 0x24fc44088710c22)) (q (w 0xff422685d5149a 0x21cc07c8b490a8a 0x15163ab873881f3 0x265a361c0d1097d) (w 0x2c129473984a2 0x2a0c340499f85a2 0x554435837d06ae 0x48415b80bf0022)))))) (q (q (q (q (q (w 0x18a441a89cf0fea 0x140c29484ab1106 0x175407c850109f2 0x273e212801081f3) (w 0xc1a5a5c4c90176 0x21a40838577096e 0xb3405d866309d6 0x443c786f10e7e)) (q (w 0x1e7421287a10f56 0x20d4284867b0f3e 0xadc31684130baa 0x220c32188810c56) (w 0x15de2e186250c8e 0x2d225a7c3b11029 0x15de43988790aee 0x15dc5a8ca4d1691))) (q (q (w 0x21c42e186250c86 0x109c50b84fc8aef 0x18ac2558b4b0aee 0x3e42e188350c4a) (w 0x15de38986f681f3 0x1bde262802d0991 0x11325a9c33b0ce1 0x2b241fb8b55804a)) (q (w 0xeb41d389b49593 0x2cac4b78869136b 0xadc3ab87a70d02 0x24fc2a786290eaa) (w 0x190c158493f8a12 0x2b24438893f149a 0x116c22f88750f6a 0x3e443c85d51282)))) (q (q (q (w 0x41a49fcb3110e6 0x1cd433185730d86 0x19ec3cf87a10f1e 0x190c440862d0a12) (w 0x21e45a486471106 0x1bdc4388b510d87 0x24fc2e186250c86 0x24fe07c85d510e6)) (q (w 0x1c044b7c37d06ad 0x1d541b3875710d6 0x220c3fa81210a9e 0x2502598c875056e) (w 0x18a45988a4d0562 0x14a425588750dee 0x13e4281852b0a42 0x108449f80f90a02))) (q (q (w 0xdac12940f9927e 0x80c59e82d086d7 0x157c13887390bea 0x2cc61838868927f) (w 0x2c8c2c483170435 0x81459843178abe 0x17d42d18589062a 0x1e84378831703fa)) (q (w 0x15c0308b410f3e 0x2ec008893f0ba6 0xf9c2ea84c901a2 0x192c316883515d2) (w 0x18ac15b84ab095e 0x157c31286471106 0x10944bc431781f2 0x2c8c2e985890436))))) (q (q (q (q (w 0x1e7e2af81fd04e2 0x3443d48577060d 0x293428481070cf6 0x84422d886910ea) (w 0x161c2c483eb040a 0x1e7c2fa82030b46 0x1754439831710e2 0x18b441a8ae907ce)) (q (w 0x220431582b70c96 0x189432388830c86 0x285a083c0f90abe 0x41c57184f900c2) (w 0x2ba4312862b0956 0x3e641a80f90abe 0x41e3da80871029 0xc5e1f485e31281))) (q (q (w 0x10fc1f4479f81f2 0xdae02f836a927f 0xbc1088739133d 0x196c2d385870b12) (w 0x18ac2e982ed0406 0x17ac3cf855f0c4a 0x3e41f484390bce 0x274c2a940f9906a)) (q (w 0x69c4bcc4ed0f3f 0x21ac40a886d026a 0x267e1d683b5074e 0x1f5250bc1a71029) (w 0x38c5954ae38676 0x1ccc34084bd15d3 0x21a43ab87ab0f4e 0x153c4cf87550e9e)))) (q (q (q (w 0x2c8e52685090baa 0x120425388710562 0x17842f1888307d2 0x21d407c84711282) (w 0x1ed40d288149663 0x2d06071817e967b 0x2cc44398485062d 0x120449f431781f2)) (q (w 0x144c20986b09663 0x2d463fa8a3d0ba6 0x12f218bcb47062d 0x19c25abc75313ee) (w 0x8cc3394b598612 0x80a5adc5a70b12 0x129c32283e90bd6 0x157c5ad867116bb))) (q (q (w 0x1294580868e96bf 0x2c062f3864107d2 0x153a571cae310d1 0x2d8e3d58b618e9e) (w 0xdac27f4b658e7e 0x10e422185eb0ba6 0xdae2af848507d2 0x2d4238cc71907c1)) (q (w 0xd7413e886d02f2 0x12941d2836706ca 0x124c16882030952 0x189c061830905ce) (w 0x2cc45ad8b5f16ba 0x157c23885d509d2 0x3e45808883062e 0x84c0084b01906a)))))))) (q (q (q (q (q (q (q (w 0x13fc2d3805f0b12 0x10e42218b5d0ba6 0x12441b583e90c4e 0x20d45808873090a) (w 0xdae18b855f01f2 0x2c06108873905a1 0x161c2c4802f139d 0x7f413885b30ba6)) (q (w 0xb141fc821a939f 0x16cc10185870b12 0x16241fc8b009663 0x2c060ff855f0b0e) (w 0x12e45a8cb630e65 0x2c0411a858f07d6 0x157c2e988351662 0x2d7e1fc858e96bb))) (q (q (w 0x2d9e21280110426 0x21c42388b3116ba 0x273c2538627149a 0x3e449f84890902) (w 0x20d418b855f06d6 0x1d3c0c9855496bb 0x17c02a87ab02e6 0xfe425c80110e66)) (q (w 0x2c0411a858f07d6 0x2cc45b3855f0ba6 0x2d7428587f50abe 0x21c45268627139e) (w 0x120425484a7094a 0x11c441a893f0912 0xdac18b855f01f2 0x161c4be858e8e67)))) (q (q (q (w 0x21cc242893e92fb 0xf1a399c0f90e66 0x174c49d823f1356 0x21ac436844708ba) (w 0xdbc1ae83cf0326 0x17d415b868f0ab2 0x129c25289cf0c4e 0x20d449f83e70912)) (q (w 0x25f4399887501f2 0xdac18b887d0abe 0x1cce2cf866c86d7 0x220c22d8b2310e9) (w 0x21cc39988710bc2 0xfa42428481094e 0x3e4238836b0bc6 0x76c3ea40f9862e))) (q (q (w 0xc5e4348a7f0652 0xd6c1b5c1351655 0x190434549cf86aa 0x2b3e567867a9603) (w 0x3a4591cb3f1029 0x3d641a801101ea 0x2cc60d281bb1699 0x6ec3da4b3f8f6a)) (q (w 0x2d9e316867e96bb 0x12fa5b4c13509dd 0x1c741f04b5196a2 0x2dae20f84f88e3b) (w 0x189431582ed0cb5 0x2dbe53f83c496db 0x2dc60d081b91699 0x25045b9c45107d1))))) (q (q (q (q (w 0x69c0dd810696eb 0x29fc0dd83c4820f 0x21aa5bbc3b510da 0x2d0e09a81251686) (w 0x174412883151665 0x1bdc05d8b4b0022 0x2b425bcc8350992 0xeb44344b7b8c86)) (q (w 0x4d436b8b7d90d6 0x2dfe1e3886c8daf 0x8fc1b289cf10d5 0x28bc1e249cf856e) (w 0x26e4595886d145f 0x142432186d71703 0xc2418188689707 0x2e0c25a86710636))) (q (q (w 0x17442098b1309d6 0x1bd4380873f139e 0x1d3c3ab87ab0e1e 0x1ed459885530eaa) (w 0x2dec15b864308be 0x142407c887910e2 0x2e0e3ab874696f7 0x104c1ab89d509dd)) (q (w 0x80c4358a510256 0xba41ae8ae70fea 0x1a34281853d06de 0xadc32188351602) (w 0x2e145bd8882970b 0x2b425bdc87501f2 0x3e45bc8b7b08b6 0x2de65ba86430c52)))) (q (q (q (w 0x2cca5bdc1550a01 0x14041b280bf16b2 0x2d3c4354b338ba2 0x20d42108b3296b3) (w 0x18a407c8b7910e6 0xc0a599cb750c86 0x1bc0bc4b7981c6 0x49412482510fea)) (q (w 0x5fc1b7886b0242 0x1e9c365867f12a2 0x1d543ac87570e26 0x1ed428481a50aa6) (w 0x1f540dd8a6e8493 0xed4077886d10d2 0x1ed412488151372 0x2504223845f0ba2))) (q (q (w 0x220426484c501a2 0x105458942498a12 0x1db436b80030bbe 0x1e643c586e90d2e) (w 0x1b4407180e101ba 0x7d45a881a50d9a 0xb842b98b2b04d2 0x199c331867f045e)) (q (w 0x1eac3ca87a70e7e 0x1ed43aa874f0eae 0x25042ff845f0a9e 0x9244388a4d0d86) (w 0x184443b883310de 0x22041f380f90b6a 0x12bc31688791666 0x191c44185090956)))))) (q (q (q (q (q (w 0x25ec439424996ea 0x2d245ba84ab0492 0xb860d286d68493 0x20544dc8b2b16ed) (w 0x17442098b1305c2 0x1c3c380873f139e 0x1d543a787570f56 0x250422f854f0f6a)) (q (w 0x220443c80f90a12 0x2d62170c871056e 0x12c220ac1250256 0x29341704697819e) (w 0x18a45998b4710ea 0x2d8c37d42e18492 0x21ac526841506ae 0xdbc1ae88750fea))) (q (q (w 0x1a3428185330a7a 0x3e417088830d16 0x18a415b8b3316ea 0xf4c0b842e18492) (w 0x116c22f85470566 0x25042d884b10d1a 0xb440ff82eb05d2 0x94402f80550496)) (q (w 0xc545a580110ba2 0xb8426486f70176 0xf9c07c883509d2 0x9243148b3316ea) (w 0xed410082d084a3 0x17c05f815704a6 0x14ac2e8850106ca 0x1a2a170c97b0842)))) (q (q (q (w 0xb8443943158a52 0x2dd407c883504a2 0xd5a124c2490c52 0x4d42a8825192e6) (w 0x14cc34542e1834e 0x220a2a3c64707a7 0x140c28486c38d16 0x1b5e07188688d97)) (q (w 0x25ea39fc4130b95 0x164430747558a42 0xf24334828f12e7 0x29be4368a7f0376) (w 0xb340fe85b315a5 0xfe44cb801104a6 0x18ac312864312fa 0x9bc1294ad380c6))) (q (q (w 0x116c569436386c6 0x10d41f44ad3906a 0x287c2af85cb15a6 0x2c4a569c0f90492) (w 0x1e743a3867f06d6 0x1bec38087ab0eae 0x14241b289cf10d6 0x1bee1fa84c486d7)) (q (w 0x220c210836b10e5 0x18ac3168a1f0c8e 0x157c2e584130c4a 0x2b4c43a824901f2) (w 0xdae1b588828e8f 0xdaa3d5ca830cfd 0x107c21b88730d22 0x2b4c43a874707d2))))) (q (q (q (q (w 0xd8c20986250c5a 0x157c31585cb00c6 0x20d407c8249143e 0xd8e0f885608493) (w 0x86a16ac1ef05a9 0x7ac10f421b83d6 0xdae0f88564843f 0x952129c1ed04a5)) (q (w 0x7b412b425583da 0x8760f5821c84af 0xb4a16bc1ef05ad 0x7bc16842d383de) (w 0x15860f789a485a3 0x23a2b2c3bb1569 0x12ac56b408b8116 0x9160f28244811f))) (q (q (w 0x18f22cec5690b39 0xf6420c463d8ada 0x18fe2b6863e8833 0xb0a31dc56d0c75) (w 0x79c16042c383ce 0xafe0f382be8583 0x11f22efc56b0bbd 0xf6c23d447d87b6)) (q (w 0x82e0f1820a88f7 0x15721f6c3d707d9 0x3a4523455d83d2 0x1ba60f386e88e8f) (w 0xa41ac3d91639 0x1a9400146a38d46 0x1a6e34d80028d4b 0xa34ec69d0005)))) (q (q (q (w 0x1b340fa40038d3e 0x1b3636781f48d3f 0x7d2367c6d103e9 0x1b540fa46d18da6) (w 0x1b4e38b83e083eb 0x101a1f0c71b07c1 0x1ddc2fe44078e4e 0x1c5e3ba85fc8dab)) (q (w 0x1afa2fec7730bf9 0x1e4c20346bf8f42 0x1aee3ab86ba880f 0x1ada360c7570d81) (w 0x1c4c35e46b78e26 0x1c4e3cc875a8d7b 0x1b6238dc7990e41 0x1e642fe46d98f32))) (q (q (w 0x1c863cd875c8bfb 0x1b3234dc79b0d35 0x1e6c36946cd8f36 0x1c9e3c5875e8da7) (w 0x1b3a34ec78b0d39 0x1e2c38c46cf8f16 0xe3bc80028e33 0xf82368c7790da1)) (q (w 0x1d3439743e18ef2 0x1cf63a6873c8e5f 0x1c72351c74d0d45 0x1c14359471d8e9a) (w 0x1b8e38286e28d67 0x42352c7050d49 0x7ec00841eb83d6 0x7c60f8801083f7))))))) (q (q (q (q (q (q (w 0x420f6c1ed0021 0x7e400841ef83de 0x1c16421801083f3 0x423a6c8130021) (w 0x217c008475790a6 0x1d7642d80108eb7 0x423afc7f30021 0x215c008477390c6)) (q (w 0x463d980108eeb 0x80a004c0090405 0x3c101400d801a 0x159c1ee855c801f) (w 0x157621f8aa88407 0x56a3bbc1a1161d 0xc64434477987ce 0x8641b285608633))) (q (q (w 0xfe44be858f0ce2 0x129c0f6862708b6 0x10d403183e90912 0x157c2e58249143e) (w 0xd5a1b2cb4701f2 0x4ac4b7478b8dfa 0xc2e18585608f27 0x21ec3ccc5fb10f1)) (q (w 0x1e862fd887a8f37 0x1ece006800903dd 0x1f5440a813515d9 0x1fce0c981cf0382) (w 0x189a409c3750789 0x25d2421c4930186 0x20522cac5950b2e 0xed44344597876a)))) (q (q (q (w 0x1d040c04853902a 0x216e35186ec90af 0x12f242fc37706ad 0x38c431c66713fe) (w 0xd5a4b7c869062e 0x273e1ba89a58246 0x2d023c5c78b0d89 0x12945704a47824a)) (q (w 0x189c253862a9553 0x2b4e22d877a956b 0x2b4a56bc1811029 0x9ec2f8436586ca) (w 0xf4e1e98ad38d1e 0x25f2570c3830d4d 0x190c3994b0f87d6 0x2cce24086fa963b))) (q (q (w 0x25325a4c6a50ec5 0xeb443587f306ee 0x25364ac86688fe7 0x3400780091481) (w 0x2d8e23886289697 0x8142c64b75856e 0x4945764b778b22 0x76c0ea87d50fea)) (q (w 0xe9c36b4b858326 0x52443546d79372 0x2c0c1e287f506ee 0x2e261d6886a970f) (w 0x13b25c5ca0b0cfd 0x288c25e4b8d93b6 0x11d426e80d709da 0x2e4620a84ec971f))))) (q (q (q (q (w 0x27441be879d0cfd 0x10541d284ed10d6 0x2e5637d88709727 0x2e4e5c98b9788ea) (w 0x1e744e88b971721 0x2e4c4368a3d0cfe 0x14d43fa88830a06 0x18bc2908873094a)) (q (w 0x220c1b2887f1102 0x2d1e5a383e90a66 0x20543ea84dd12dd 0x1b125c8c1c903b6) (w 0x21ac0bf837d1716 0x2e2e4dc83a5032e 0x21b2431c0d910c5 0x19fc1c28b2b170a))) (q (q (w 0x1d244e889810f3a 0x2e1620a847509da 0x2d1c1f484ab15a1 0xe94532886a9727) (w 0x1f5443480d9082a 0xc6c28183470672 0xf0c3018680972f 0x1d244e887110f3a)) (q (w 0x21b451e841509da 0x220c2818475172e 0x19c45ca831b0fea 0x12ac25285331726) (w 0xfa429088730a6a 0x21f45a3836510fe 0xd145a5452188b6 0x1d042764b47867e)))) (q (q (q (w 0x1f540928aed1727 0x64c0e481db102a 0x4ac5c6867e972b 0x25141e24b8d86fa) (w 0x4d45c4896e972f 0x20543ea8b8f09ba 0x2e143fa81c1039e 0x18bc23a85210ab2)) (q (w 0xf224b7c36510fe 0xcc406b84bd1296 0x21b43ea881509ba 0x7540e781c11276) (w 0x15644a5c19303a6 0x220c4b785130fea 0x11d443e88810a42 0x2e3a4b7c36510fe))) (q (q (w 0x76440a87d5024a 0x2e2418b41c7838e 0x1c441e383c906ea 0x13b4436893b0e92) (w 0x64c0e38415172a 0x21f423a894b0fea 0x2d020e3c36510fe 0x21a418b881512aa)) (q (w 0xeb41d8886d1276 0x2e425c2c193074a 0xf3e1d383cf153a 0x37407080751069) (w 0x214a54ecb0d0302 0xd5c2788a9d057a 0x1c1c4a1897113a2 0x21b449d8375078e)))))) (q (q (q (q (q (w 0x10545c2886b079e 0x71c288845d0f6a 0x15640c9894b0fea 0x16d443e85211066) (w 0x25bc1b2887f08ea 0xfac26041c79102 0x17542e543cf889a 0xaf4597496f8ab6)) (q (w 0xc5c43580d5153b 0xe9c1d287d510d2 0xc5e0c981db1372 0x144c1c289cd0cfd) (w 0x1bec4a049cd8c5e 0x6240bf8814970b 0x25041fa84cd01a2 0xdbc1e387071286))) (q (q (w 0x220c5c284a70d1e 0xc5c436893b139a 0x15640c9887d082a 0xe44347418988ba) (w 0x2544317886b1106 0x13342ad80d10c2a 0xfd423884a712fa 0x250c52d89410df6)) (q (w 0x205419883c90e0e 0x704436893b0faa 0x6243fa81d5039e 0xfa42ac819308ba) (w 0xd9443f88810a42 0x6260e3887110fa 0x174c0e3c2710be9 0x158c1c8c5cb062f)))) (q (q (q (w 0x273626286fb088e 0x1dea5c2c5210ab1 0x36425e41898312 0x2ca615e8b289713) (w 0x1852431c32910c5 0x2e462ad8b8f8c5a 0x1e341e28a910ccd 0x2e5639d89fd0e22)) (q (w 0x2e662ef871d0edd 0x1d9e36687670b39 0x18525a4cb490405 0x2e7625c8b9b8af2) (w 0x1dea0c4c45b0311 0x25bc33e4b9f92f6 0x1c2452d8a0b0c2a 0x1dec1e384210e0e))) (q (q (w 0x25be0c9862f070a 0x38406e80751691 0x197c0bf81810c2a 0x13fc2fc86070242) (w 0x10844a18a5b0d56 0x17c4383870d0b6a 0xdbc13d85d5078e 0x25bc4418ae50d16)) (q (w 0x1fd45cf8471094e 0x21b449d87b5102a 0x76c0ec81c3039e 0x20cc43784dd0faa) (w 0xd9443f852107d2 0x290232fc19310fa 0x18426486f70172 0x11fc386c4f909fa))))) (q (q (q (q (w 0x2e8629083e91693 0xfac0c080730899 0x27f427f84b90242 0x17c438384211286) (w 0x1a2c1b7827b078e 0x20544b7888315ca 0x76c0e1886d1276 0x252c3fa845d0326)) (q (w 0x2e8e43e8b9f08e2 0x48427f84210ef5 0x12f439d898115da 0xfac5434ba581ae) (w 0x2e5413d84b90be2 0x25bc4418ae50d16 0x22c436893b0662 0x1f545d288150392))) (q (q (w 0x121c4a587f51746 0x11745cf8471094e 0x64c5d088710cbe 0x21fc29083e90ab2) (w 0x21cc440887d06ca 0x2bb20c4c45b0312 0x10bc41a465f833a 0x25be2898b8c9297)) (q (w 0x25d25c6c39b02e9 0x1e4a2edc5db0bb2 0xf1415e870712e2 0x21b4435886915b6) (w 0xec41da8b2b0fea 0x5f40e081c30392 0xbbc5a541c38326 0x19c4345868f0bd2)))) (q (q (q (w 0x2e2a0e4c64d15ce 0x144c092862d01aa 0x1f543fa867110d2 0x76c0ea83d1074e) (w 0x1d423c894a9717 0x13b4277868100ee 0x250c4e88a0b0302 0x4941e387070e12)) (q (w 0x20cc3fa8a3d0a26 0x27344384b9f9106 0x2e8643f847108ea 0x1a945d1c72507d9) (w 0x130425e812f0802 0x1d44a189fd15da 0xf2451f870700ee 0x1fcc56d4ba581ae))) (q (q (w 0x64c419886f174a 0x5fa3f9c1cf0faa 0x1bc4a181790242 0x8041c480050e0e) (w 0xd2c1dc80fd0792 0x19c4068830f0636 0x12a424184cd15ce 0x21c44e683f5094e)) (q (w 0x73c4a085f90fe6 0x21b443e893b173e 0x220c0e188151716 0x64c22e87b50b6a) (w 0x116c0e48ba110fe 0xd945c288730ef6 0xfa40c4852108b6 0xc3e569868a8387))))))))) (q (q (q (q (q (q (q (q (w 0x48427e43658c9a 0x24ee09084fe8fe7 0x250c32f8b4115c5 0x20544368b870e0e) (w 0x4840c3831b07a2 0x129c27f88830ce2 0x64c3aa84210392 0x11743da8b4910e2)) (q (w 0xf46326868a830f 0x2e1422d81870ef5 0x6241f485210386 0x6262108390830f) (w 0x13220e1c1211681 0x18b4338439188e2 0x49428984ec8a43 0x18b431786c28cbf))) (q (q (w 0x1d5617986908d87 0x1d0a4e6c2f30cad 0x2c642754ad38f02 0x1a2c4e6869095b7) (w 0x11945ae83c6939b 0x25da571c60f051e 0x119438787b51382 0x21b45a585a315c6)) (q (w 0x19241b7839b073e 0x140c2f686cb0d22 0x2852232c50b0fea 0x2d1434846cb8366) (w 0x8142c449778a06 0xaf433489990b22 0x21a453f886d10d6 0x20541da89b90762)))) (q (q (q (w 0x8be117859c95c7 0xed443582bd10d1 0x14f429f83e88b3b 0xe6c58cc6910a7f) (w 0x66c0d387f510da 0x2d0c58c87f4968b 0x156c30d4b5d824a 0x2e2e23884ea970b)) (q (w 0x172c5cfc41309d5 0x2e86124855f08e2 0x2e9632384810d2d 0x1f525d3cb710aa1) (w 0x282c33d4ba98372 0x2eb64cf88689757 0x133426280bd092d 0x177a5d8c3f3175f))) (q (q (w 0x2ece33d867f04d2 0x161a3b6c76d0bbd 0x2ec25dac3f30b42 0x11c42764bb187ca) (w 0x2ee606884c8976f 0x161a079c0f30435 0xfcc2664bbb87e6 0x2efe206860e977b)) (q (w 0x262a5e0c0ef0999 0x157c5b64bc387f6 0x2f1e2af85ca978b 0x2f2632384810c49) (w 0x189a5e5c3f30b19 0x6cc5a64bcd8c92 0x12141244b4d8336 0x8bc3334bcf87d2))))) (q (q (q (q (w 0x50c520422f8cc6 0x18542ad858697a3 0x178c20f85ca97a7 0x12340a38a4097ab) (w 0x1c325ebc4f909fe 0x2c8a386c5030916 0x3d607a80f701e2 0x2c8e5d983df045d)) (q (w 0x15422cbc59714fd 0x2f6e33f8bd9936e 0x21ac40a8377034e 0xe9c1d683b510da) (w 0x2f141f2824897bb 0x2f8636e820a97bf 0x3e413883e30be9 0x2f8e2af8bc70ba6))) (q (q (w 0x3ac09f807f0321 0x6ec3ea87f50f6a 0x20540c98b710366 0x16225f2c9b910da) (w 0x15425f3c58f0816 0xdd43654b5796ae 0x2fa61fd84cc8d97 0xc0a5f5c9c902fd)) (q (w 0xe944364bed856e 0x3c40748a4097df 0x13fc060849497e3 0x2fd60ea855897e7) (w 0x214e15e813510a5 0x2fde14b832f1335 0x2f8c5ef84131715 0x2f7e28185589717)))) (q (q (q (w 0x2fe61f28409175d 0x18525fdc0d10721 0x17b44e64bfd8406 0x30061c78b4a97ff) (w 0x2b32601cbfb09d9 0x297a602c5a907ca 0x282c1e38681051e 0x154c3ac87510e22)) (q (w 0x14bc29583e894bf 0x14bc2d28acc8a5f 0x6cc603c7f50a56 0x71a604c9b910da) (w 0x71e2e585d30886 0x1b7e36786df0489 0x297a07bc0f717d1 0xdd41ab4a5f8b3e))) (q (q (w 0x21ac43482bd1817 0xeac1d883b510da 0x26de4db8680981b 0x14741be8c0f8aa6) (w 0x304e017821a9823 0x161a2cec3b10b39 0x2d6c609c5891826 0x21b41a387d4982b)) (q (w 0x18b45174c178ce6 0x1cfe2f0873e945f 0x167c39984a71599 0x19cc1868c129833) (w 0x21b260dc58916b6 0x178c2e54c1d868e 0x30862d483e8983f 0x17ac611c05f04a5)))))) (q (q (q (q (q (w 0x161a2f5c5cb0ba6 0x16945dd4c258b4a 0x3ee07d8be89777 0x309e28a84d10a9d) (w 0x1ccc614c4ab1599 0xda46114c2b8b3e 0x301e0cd8c0686d3 0x28be1bb8a2f0cfd)) (q (w 0xe9c1d6886d10d6 0x306c5c8866c9847 0x2fcc27c4b918b4a 0x17a4528869097e7) (w 0x1a442f383e8985b 0x30b41b485d2985f 0xd1c339436989fe 0x30ce1bb83c49863))) (q (q (w 0xf1a61ac14309f9 0x167c60d4c3786ee 0x30ee20f8b1e9873 0x2b3236dc6db0415) (w 0x5fa61ec3e5081a 0xbcc32c4c039806 0x31061cf8690987f 0x80c5c74c438bd2)) (q (w 0x31163278b4a971f 0x61a5d4cba910d9 0x172a0c3c3e507ce 0x7fc32c4c478ac6) (w 0x2d2a32ccad10b5e 0x2852624c39d073e 0x31243474c4b86ee 0x3136281850b0fea)))) (q (q (q (w 0x140c2858c430fe9 0x31461b9869e989f 0x19fa629cc490d29 0x12443154a6194c2) (w 0x315e5028b0098ab 0xddc52f4c5981f2 0x31760d9886c98b7 0x31245a587f50732)) (q (w 0xd9c1684c5f85de 0xc2617380bf0612 0x1552630c0d502fd 0x10f41f44c638372) (w 0x319e281868098cb 0x1f5443684d718c5 0x24ea631c33b0672 0x14245b04c698a06))) (q (q (w 0x2d1c1a08ba896c3 0x1ac0514b479696 0x2d3e0d38b4e9753 0x1a32635c31b0ce5) (w 0xbbc6004c6d8bde 0x210e42186249803 0x94a637c55f1775 0xf9c5f9405b80b6)) (q (w 0x21e2638c189038e 0x21ec2fd877b0b3e 0x4840c68ad698e7 0x27f425c84710a02) (w 0x15443ac874f1302 0xfd42c34c7580e6 0x1cc0458ad698ef 0x31e620d8bf295af))))) (q (q (q (q (w 0xfb263dc41d07d1 0x1a9441a872507be 0x7402683df8156 0x12f425c84eb09da) (w 0x1d3c4fe89d118fb 0x9c41294c7f8a9e 0x320e027835a9903 0x1b9614d86cd0dc9)) (q (w 0x722642c64d15a1 0x32261f48c878a7a 0x21e2642c3e51909 0xdac63985fb18ee) (w 0x1f42264c8b90f6 0x2ebc25281c8991b 0x2c7a647c6fb07ea 0x2fe45d783e9088e))) (q (q (w 0x20c03e8a40963f 0x13ac07a879e8107 0x20c2268413084a 0x129c241873314aa) (w 0xfd42388baf099a 0x3d627488750df6 0x173c012808b0129 0x120c2758413089a)) (q (w 0x173e26284cd08e2 0x173e2e784470b95 0x32462a9874f13a2 0x117c3da86091662) (w 0x1d442ea8baa9927 0x305a5d5c5531922 0x18b45d58b710376 0x1ed41f48c930cda)))) (q (q (q (w 0x158c4a0845f08a2 0x13a443a8bf901ea 0xbbc1e583a0982f 0x19c44d3853d06be) (w 0x19340e485cd0d1a 0x25044418b1f0bc2 0x322c07a8c170ac6 0x1ca420c40f589d2)) (q (w 0x1ac3da435f8e2a 0x33c43681710376 0x2b9c3fa8347168e 0x18b41b7815f0ce2) (w 0x30f433d868107d2 0x57e0c981211106 0x185430d82df0c7d 0xf2e32683e885bf))) (q (q (w 0x21b415e81a716b1 0x19c4631834710d2 0x1ca630a861b0c5a 0x18b41df8c1d0ce1) (w 0x21f42ec867b0c0e 0x2b3a1dfc5910b3e 0x1c741df87170bb2 0x1ca410187610e42)) (q (w 0x274435587810f3a 0x21bc43b87450e86 0x134c2a98c270ade 0xefe2a784d70faa) (w 0x2e3a2ecc4d7174d 0x21f438b87330e42 0x17a434647458ade 0x2b3e5a38c5f134f))))))) (q (q (q (q (q (q (w 0x1e1c3b0820305bd 0x21b258fc3e10e3a 0x741ef4b59820e 0xf7e02684b9097a) (w 0x33c0e5806b02e1 0xd1c5a5886d147a 0xdbc3388ae70682 0x11bc33d86810c5a)) (q (w 0x1f54215842f07d2 0x134c26884d706be 0x48402685ff07be 0x282c27584ed0e8a) (w 0x1d444fe89d114b6 0x20cc43788770e9e 0x220c2b7847510ea 0x167431a8618971f))) (q (q (w 0x69c14b88150d4e 0xd1c5a3886d04b2 0xf3a2cec83310ee 0x46408f80d10136) (w 0x181a04dc671095e 0x318c2ce8c130b22 0x11bc5ad87630136 0x1ca42ff855b0406)) (q (w 0x27f452d86ab0e8a 0xfa40af879d0f4a 0x1341af842b085e 0x13ac27687d50826) (w 0xefc0c984d309ae 0x2e3c61385530a9e 0x21bc43b8883187a 0x15bc43f847510ea)))) (q (q (q (w 0x321c5c883e88137 0x13443fa8b1f0856 0x13b41ef841509a6 0x27f44e88a5b09d6) (w 0x1974419886f10ee 0x19d42b785b508ea 0x11346188b5882bf 0x321c1f483f10b4a)) (q (w 0x10541af87f50856 0x13ac2768413009a 0xefe2da886f10ee 0x19c43fa834718b9) (w 0x10341f4864d190e 0x1ca4215855b1836 0xefc3a18781163e 0x176426984d10faa))) (q (q (w 0x57c3a785530a9e 0x21dc2b7809b0cea 0x21fc23a865d10de 0x16d443a80f510e2) (w 0x18b415885ca8137 0x104c2bc861502bf 0x10bc0af867a877f 0xefc25c84d306be)) (q (w 0x13ac2768413009a 0x27f44e88a5b1416 0x21bc43b874f0ea2 0xfa424d85b508ea) (w 0x13aa026c45708a2 0x1344e888830e7e 0x1ed459885530e9e 0x21e42b1894108be))))) (q (q (q (q (w 0x21c443f84750136 0x12e2026c87501ea 0x21b426b81b90e6e 0xfac19d83390faa) (w 0x19cc43c8587182a 0x21ec1b58c730bf6 0x3d44388475009a 0x154a026c87f10ea)) (q (w 0x1ed440a81a512d6 0x11340398083031e 0x322c04dc0d10842 0x1bec1fa848d099a) (w 0x7245f940f590e2 0x129c4bd415f940a 0x303440a418f8956 0x14bc09087f51682))) (q (q (w 0xce6210897b0a02 0x2d9a1afc4d71711 0x1d643888b811656 0x260a1dfc7511416) (w 0x60c20ac4c100e6 0xce423883bf01c6 0x1c442108c2310d2 0x27f43ac86af1302)) (q (w 0xce63a88a0b0e9e 0x11321dfcc071811 0x62433680830afe 0xf9c253848714aa) (w 0xefc4bd8bf31832 0x220c61e8339077f 0x21fc07a84210966 0xce6026887310ea)))) (q (q (q (w 0x9c119830d0435 0x2bdc2d2844d0ce6 0xefc2a9430d87e2 0x1084186815f0672) (w 0x13443980f50966 0xcec60a40f590ea 0xd941f4430d8ce6 0xd961f38c788673)) (q (w 0x16942cf8a050672 0x306a1dfc36b1836 0x3d607a836b18e6 0xac41f484ab1691) (w 0x10ae21f8a53187a 0x1a0c2cec40d0cd9 0x10ac1b48a050bb3 0x10842e585d304e2))) (q (q (w 0x10ae43988711916 0x181e1f4818f0561 0x18d621f8c3d14a6 0x18d41b485d902bd) (w 0x10842e585d304e2 0xf441f4415f8ac6 0x57c3d043d1940a 0x21e42b1842b0966)) (q (w 0x136026887301ea 0x13fa07ac42118e1 0x1e1c16f415f8a5e 0x12e400e83ec85bf) (w 0x180433d442b897a 0x27322ecc62f0cc6 0x31f231ac3e90bce 0x1b0c56d46ab88ea)))))) (q (q (q (q (q (w 0x20c22684130b86 0x295425284830ab6 0x2ec42388baf12fa 0x21fc44086fb07ea) (w 0x11d463f472990e6 0x15bc3948871149a 0x13443a883310de 0x250443f88730b6a)) (q (w 0x1cfe3178b228e53 0x1e8c33d842f1765 0x80c30a8adb0f02 0x17f438b876b0e42) (w 0x129c54988830c5e 0x1bec5d78471094a 0x21cc2da856f07ea 0x2eaa3a2c5ff10fe))) (q (q (w 0x17842e747a38c5e 0x1d3c4e887a31106 0x1ed41f48b310aa6 0x158c5fc845f08a2) (w 0x21fc43988810e8a 0x27f452d8b9c8b9f 0x1d1623a862f16c2 0x1c5c52d872117f9)) (q (w 0x17fc317874516c2 0x15bc623474588ea 0x2c5c27583df0826 0x1d3c59889fd13a2) (w 0x178422f854f0f6a 0x293423a87451106 0x21cc39485cf10e2 0x220443a883310de)))) (q (q (q (w 0x173e2da887f009a 0x1bec266848d0135 0x1ca64a0809b87ea 0x1d4c50589570bb1) (w 0x21fc2ecc54f0ea2 0x20c4c1474590fa 0x11c40608a550972 0x28144bd84ff0c6a)) (q (w 0x63440a47a38842 0x11c425b85010306 0xcbc01a418d80e6 0xf2404c86b30662) (w 0xfb443689390e4a 0x63425e801d0dae 0x1ed40398b3118ea 0xffc1f88459089a))) (q (q (w 0x260435b89fd0f46 0x153c3ac874f0e22 0x220c438887d0ade 0x22042108a4d0e8a) (w 0x1ca44a08875009a 0x21d201ac5cf10ea 0x2cfc2a940998136 0x19ec3d389c108be)) (q (w 0x17542f088830c5e 0x21d404c85630b96 0x108443f804d1102 0x2a4a04cc0350b9e) (w 0x1dac39f8883140a 0x282c4ab85fd0eca 0xfa43a88753031e 0x15bc22884570a9e))))) (q (q (q (q (w 0x26e2ff85b510fe 0x1784441862f0ddd 0x26c2b185cb0baa 0x108401a8099149a) (w 0x13444088750b9e 0x20c52a403590fe 0xfd437d8baf0906 0x13345f887d48133)) (q (w 0x18141e4409b89c6 0x107460f418d8cd2 0x12e456b8982896f 0x13fc23881210182) (w 0x300a2e7c42112f6 0x220c5718b3116ba 0x31dc2c886630c5e 0x26042bb89d112ae))) (q (q (w 0x153c3ac874f0ea6 0x21cc43f888110ea 0x25f422f87b50c12 0x31dc206804d07ea) (w 0x3ca2fec03506d6 0x26c26687d5000a 0x11fc37d40f389c6 0x10344be845107d2)) (q (w 0x163c11a80f30bfa 0x220443a83f518ee 0x17f601a836b009a 0x86c17c8853057d) (w 0x8d401386310dda 0x113430a861b0d46 0x105c055858f0b0e 0xfac00e84130b7a)))) (q (q (q (w 0x12e425e84eb09da 0x1d3c4fe89d114b6 0x21bc43984750a9e 0x31200ec87b1066) (w 0x281444140ab8196 0x1824331862f0d86 0x18bc33f42bf8b22 0x14bc4418a3d0c63)) (q (w 0x111c27c46b3940a 0x1b5c238886d0d66 0x161c1f58b510972 0x255c3bd8457057e) (w 0x1d443a989fd1416 0x293400e854f0e9e 0x220443a85fd10e2 0x21fc01a836b009a))) (q (q (w 0x136206897c803b 0x7601a801d0f35 0x1a9a01ac3e50a85 0x6022fec293052e) (w 0x60a359c8150242 0xe6c34746b781c6 0x1bbe3fa85310ddb 0x1ca625c83eb17a5)) (q (w 0x1cfe23885bf0c35 0x1ba23a2c0f91741 0xfc44ae476585b6 0x13ac23882490b4a) (w 0x2f8c209842110e6 0x274400e89410ed7 0x2d3c5f747a38e9e 0x214e1f782488f4b)))))))) (q (q (q (q (q (q (q (w 0x2904124848907d1 0x21b249cc3f907e2 0x25ae1d383b5142e 0x1dec43a87a30a9d) (w 0x10745e347a39102 0x31bc5e480f907d2 0x2aa458049838abe 0x169462c80f91086)) (q (w 0x21c425c83eb12ba 0x157c57c84711306 0x1d3c4fe89410c82 0x19c45738ace942f) (w 0x285e3208a170aa2 0x114c22c8b3307d1 0x19b251ecb310f6a 0x1bbc1dc4acf8afe))) (q (q (w 0x1dea377c17d0336 0x21d444087a3142e 0x1344ae47a3803a 0x1dec026c3f50abe) (w 0x743d1865d142f 0x1dec5b28b8a95af 0x2b8e2108be295b7 0x2cce4398b238ef6)) (q (w 0x743d1865d15b6 0x12e256dc94110ea 0x210c23883e5161e 0xfc43a24b0f8c4a) (w 0x18b4331859112ba 0x27f44e88957161e 0x1974438874f0ea6 0x1dec2a7855f09d2)))) (q (q (q (w 0xfc4206895c8e8b 0x2c3e2af8c3b179e 0x29fc4cc8b770cd1 0x21b415b82cb10d2) (w 0x2d1e587877a8597 0x21d456b874510e6 0x250400e8adb0f46 0x27443b5877a8e8b)) (q (w 0x154a3b5c8810e9e 0xc6c18047a3947a 0x8c434811b147b 0xadc2bb82190056) (w 0x122455a87491482 0x3e41f48ba10952 0x163c2d282050492 0x1094439893912ba))) (q (q (w 0x157c5f18ae3083a 0x21c426b87d50ef6 0x8e440876b0f46 0x13123b5c6430c49) (w 0x114c5e747a390a6 0x8c4a0485388b2 0x8e3a2801d10ea 0x3e442184a51601)) (q (w 0x157c4c18b0f15f2 0x19b44a086410b4a 0x220400e80230c82 0x285c52640238ef6) (w 0x743a289410cba 0xfa2011c02310ea 0x1144540474588a6 0x1bec30e8c769273))))) (q (q (q (q (w 0x2dca50bc59f0e66 0x1e8e22b87a30902 0x1e8256bc48f0991 0x285c3d1c8790f46) (w 0x2b6e011801d142f 0x2e0425e80e31759 0x21cc321871113fa 0x1d643a78b3108e2)) (q (w 0x1ed41248bcf07d2 0x117c22884570a9e 0x2c743cc4ae390e2 0x2b8c43d84511502) (w 0x8c00e887515b6 0x120449c4adb9106 0x285e50b888095c7 0x1dc34f80af0d31))) (q (q (w 0xdfc14a8303008a 0x9640718b410306 0x2d2c5c083c50792 0x26042bb886910da) (w 0xcec1a383410e22 0x19c457387590636 0xfa459886430aa6 0x117c22884570f6a)) (q (w 0x285c43884d70faa 0x21bc43b888315b6 0x220400e88751066 0x129412440458046) (w 0xd8c554433b9526 0xac41f48b010676 0x19b42d4873308a2 0x7444080450c82)))) (q (q (q (w 0x120412440458046 0x88c36d4a1787d2 0x3944cc83c90d36 0x265c4348a7f007e) (w 0xadc419886f075a 0xe9416540e590da 0xed417088148597 0x1a042dd83548db7)) (q (w 0x2b8c37d4adb86ee 0xc623d1c7a315c7 0x25418d80e3004e 0x188c0458669102a) (w 0x172c2e8844d0ae6 0xfac068841307be 0x13b425c84bd09d6 0x21cc4fe89d112ae))) (q (q (w 0x2f3c3a787530912 0x117c228854f07d2 0x16d412480f908e2 0x2934438883310de) (w 0xba416840278cba 0x11c429784fc812b 0x12f409088730fea 0x2d044358985161a)) (q (w 0x21a41d289b90dae 0x2abc3144319874e 0xb2e1d682cb14fe 0xddc56d8b270cfd) (w 0x17ec43c82cb10d6 0x2ba434043df90da 0x13ac4cf85b910d2 0x11c424284bd10e6)))))) (q (q (q (q (q (w 0x282c3a789d113fa 0x2dba2b9c54f0ea2 0x21b440a8b2b076a 0xa4414a86e8955f) (w 0x21ac50a863915b6 0x21a41d689b517ba 0x12e40568aaf01c6 0x15cc1ef83eb097e)) (q (w 0x15dc388861110ee 0x282c4fe87590d5e 0x1d3c3a989570ea2 0x1ed418c886d0a9e) (w 0x260422883e908be 0x153c3a789fd0eb2 0x21ec22f87b51662 0x29344388883004e))) (q (q (w 0x21d43d184570cba 0x9e0228023003a 0x12045e486fb06c5 0xf7e22883e9142e) (w 0x29bc439836f0db5 0x21b432383150d1a 0xc4c4cc88688ae7 0x15cc304858d040a)) (q (w 0x18a416582b710d6 0x21b4323845f0f6a 0xf144cf8a7e8597 0x1214347887306de) (w 0x21b41658471094a 0x260438888710632 0x1d3c4fe87590aee 0x29342a8875312ae)))) (q (q (q (w 0xfa4323865d07be 0xb842cb42cb88a2 0x13e41b78873078a 0x15443ac87110d1e) (w 0x4ac60542e190da 0x281429e88730fea 0xadc072886b05c2 0x12fc23880ad0c52)) (q (w 0xfac22383f90972 0x15bc18c82cb10da 0xfa4323833b0f36 0x15dc35789fd08a2) (w 0x1d643a787111302 0xf7c4388a4d0aa2 0x117c3da40e58cba 0x39607282cb9662))) (q (q (w 0x392170c5e1177d 0x8c022802708ae 0x2b2a00ec01d10ea 0x27443554023886e) (w 0x9e2a8874f13fa 0x31da022cb1d1271 0x258433140e58b3e 0x163c2d180f28627)) (q (w 0x622079c3f518ee 0x945f485630bd6 0x2f5c0a483f7089a 0x140c3bd842109fe) (w 0x1424439851d0fea 0xcee43a801d1106 0x20c1efc3f90899 0x3040a38a551482))))) (q (q (q (q (w 0x3d427f8bf30ac6 0xcec3bd897b0842 0x1424439850301eb 0x21d400e851d0fea) (w 0x27f42e7433b9106 0x15543ac874f1302 0x10de00e850310ea 0x172c2e985e504a5)) (q (w 0x10dc52687330ac6 0x51c23f818f10e2 0x115c27f83e90292 0x140c4bd842108a2) (w 0x1424439851d0fea 0xc4a2b9c875003a 0x3942c888810c5e 0x220c43a879918ee))) (q (q (w 0x22022cbc87110f6 0x1e64079c0e501e6 0x21ec43a88710b2e 0x173e1b58c388b2f) (w 0x13f22f5c74f0aa9 0xfe42388a3117a2 0x198c2c885870e52 0x1b6e4e085548d57)) (q (w 0x1fd428189610d55 0x27f428488730a3a 0x7431785eb14b6 0x165c2e7888110ea) (w 0xcec441857306d6 0x15cc43d879910fe 0x1e622e7c33b1106 0x12cc2e78a4d1872)))) (q (q (q (w 0x15cc43d836b0b2e 0x220c43f88750676 0x1424439870d0677 0x15ce43a801d1106) (w 0x16322cbc4911869 0x121454045cf87f2 0x13f4355c41b0bd7 0xb6c160472989fe)) (q (w 0xddc5c386eb06ae 0xc6403a886d0006 0x260435789fd0302 0x1d3c07180dd0e22) (w 0x155459b87b50eb2 0x2054009845f08ae 0x51c09f886b1482 0x1dec39481210292))) (q (q (w 0x1844419886f086e 0xcec2cb857310e2 0x1424439851d0fea 0x7428188751106) (w 0x52621b87a08027 0x142443980451645 0x11600e88751106 0x21ec2288457179d)) (q (w 0x11443c89410bf6 0xcec2b98013149a 0x21d4441850910e6 0x2642264013803a) (w 0x1a4a022c3f5084a 0x129c2e1817f1686 0x1bdc5d7897d01a2 0x323c2268bf9099a))))))) (q (q (q (q (w 0x140c1fa87591302 0xcee0098873003a 0x112452a84971591 0x114520833b0106) (w 0x109407b8a40808b 0x11440a808b089a 0x268c5be404587ea 0x2f437d40f7931e)) (q (w 0x11419dc3f5099a 0x1dec43a855510e2 0x15ce118858c808b 0x1a4462485a30c1e) (w 0x129c37d46938bc2 0x18241f486950e53 0x2ed411a8c4908a2 0x1a4c1b5858f0b0e))) (q (q (w 0x1fd40098503008a 0x21d400e88730a16 0x133a022c87107ea 0x5d23cdc0c10172) (w 0x1f545a180c90396 0x21c40a80f70302 0x18b425840f780e6 0x173421282528f47)) (q (w 0x313c4bb899f8b96 0x25043d089b58bc2 0x21cc02288790ac6 0x11600e801310ea) (w 0x113444084250135 0x2ebc3498099190e 0x250204cc87507ea 0x1a4e2b1809b936a)))) (q (q (q (w 0x21cc28587f50132 0x26600e850310ea 0xac10d83110ce1 0x1334253897d046a) (w 0x163c2c380f3175e 0x1e641fa86fb1762 0x11404c887b06d6 0x11643a801310e2)) (q (w 0x27f4316878d0cc5 0x164411a842b189a 0x1c542c785870e36 0x18d44e683ff0b86) (w 0x141c281886f10ee 0x15bc43f84750a0a 0x181433140999102 0x1dfc388878f078e))) (q (q (w 0xe6c30a886d0f0a 0x170c34886c306de 0x2641f2897d0ab6 0x7428587f50a06) (w 0x21fc022847510ea 0x220443e801310e6 0x3ce2cc83128133 0x313c4bb805b0ba1)) (q (w 0x179c0e483e880b7 0x21d4281844d00b6 0x16c21a8c8880b7 0x21dc32e8b1f07fe) (w 0x141c009867510de 0x7428587f50a0a 0x16e2b785b510ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,138553498910752),(14,15033811036),(17,121510196502728),(19,156547503123621811077211596800598703620128),(26,8265136760399987286172),(34,8929233057850399047712),(38,9150679567226556440791),(45,503659280031295984295782538070361580912672),(46,129207784038539),(65,95667310698639),(69,10671505551),(71,136355885326525),(74,851282596369686674),(76,2765621837830583549783401981531092153061277728),(77,626468692756824961649172258907),(85,64383048328715367900954771),(114,1121528813870399703),(121,36574286196927723263828000),(122,623994928667364426272321421469),(123,3189350965702502511080575947260325403938218016),(124,1094505017351143598),(125,127008022913159),(131,783704956753944609),(164,67707926356006484484743200),(172,981886983952629915),(173,1843412),(175,986399382491603098),(195,15101239470),(196,9298240006267967594700),(198,931027628072796158036596424736),(199,134705946779861),(225,10552235715936553009183),(227,9298240006267967611082),(228,9335174026811630330030),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(257,194620672491619),(261,1324114368224616454),(269,819750800968704134),(270,1035927981128999046),(271,1035927981531652230),(279,931039717331005828323848421448),(290,1342130966025822218),(292,1094503916161794222),(294,1058439931279917086),(296,1589803657770450970),(297,837765199746654346),(298,1053944579064430763),(299,1053944578930204810),(344,136905574195437),(346,8855301946026721869968),(351,7626782768499973199968693178490968),(352,11289920813158069854226),(353,11289920815357093109778),(357,132502828884001),(360,837769598330101906),(361,1089973376620331187),(362,1089973376486105234),(363,1089973376620322962),(367,990463861641951598581708914770),(368,1139543212648112304),(388,12416606363),(389,837771247530205330),(390,9187523510829667696793),(391,9335151511563212128460),(393,4464634540575601393696),(394,1139544861982810325),(395,76171182140359338062610634),(396,846837432446869473892313522208),(412,76473745650166570851860680),(413,15503909011),(422,1116998273120780461),(431,12618009843415447429145),(433,15705358563),(434,1089992070801309901),(436,76473229078274415552708782),(437,16242262243),(451,851266649557827642),(456,14429634643),(479,626472924439951530761601597614),(485,1139547611365736648),(487,12618482751613226860566),(488,9335174027361318961352),(489,626471413208890032881827225804),(495,127007150162055),(496,14794739153262386675778),(502,1468229558448218118),(515,15532626932808100134920),(522,12618482721376321060879),(524,1486246156249423882),(533,103375185313602399407587400),(539,71032657030088467705159712),(560,16175079636),(562,42041764588988573802080704688280002648),(573,12470404365078758055954),(574,12470512453668838203410),(603,132506923581645),(611,968389381894381715),(615,127008023134358),(656,16711614581),(657,123709890977992),(663,121510733349021),(667,139103322218696),(671,139103053611165),(674,3514711),(675,1139544312227045589),(683,1697910392007360544),(686,130307832815788),(688,837771247731761298),(689,16242229475),(690,1080959577744744497),(697,1044962120431968425),(699,3547447),(714,20106703344301110340738612848971055138),(715,1094495670428213395),(718,16712106185),(728,9150670557827942449320),(743,127558852329607),(748,37783396492999085485949016),(749,20771479616325677961960456857401491490),(751,13429734148749316948012),(757,1094507215300747468),(766,123616834470152191827386402),(771,75264524669136513130922184),(792,14020088512500852293692),(794,76473708765686172443377864),(797,13724918087124272185396),(798,13724936101522781667380),(799,13724936103172250435636),(812,623997044361407792909817381064),(815,12765709898993713274909),(841,626470808561494742385832992859),(843,9003002017000365203609),(844,14351864145614343323654),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,1094507215300747467),(854,235851754471456),(855,3547451),(856,37782916774058281973399612),(857,10552321323368846721038),(859,10551929453568162258958),(861,3514649),(862,3547417),(863,3416349),(864,3514653),(868,3514655),(869,29319845722916825340444701),(870,14499591230488700059682),(871,14647165183078376472610),(872,14794739135668052885538),(873,14499591248083033849922),(874,217710819360870),(875,106114549735447),(876,3186983),(877,235851754438688),(879,262473513392650549699564290058),(881,3350827),(882,277328793864097631546246447120),(884,282280554095039643588122443794),(886,1139544860908855453),(887,5132053810658595515279968819224607),(889,3121439),(891,14430126215),(892,11548112178695171801122),(893,15503909074),(894,3416379),(897,13872496542762679066649),(898,80273610948675),(902,1094495120404103261),(904,3547457),(905,3187043),(906,14315123807345938333762),(907,215511796105318),(908,14647165200672710262850),(909,3187015),(910,14942313105852063088706),(911,15052993570294320398402),(912,3219811),(915,3252579),(916,134705678311637),(918,3187027),(919,3318099),(921,136905574195431),(923,1544788004676763680),(924,8966176068551625236614),(926,3318105),(927,13651540937295543025707),(928,2842911),(930,14228717713),(931,118211795427475),(934,711649014735487006),(938,1139545411738632373),(939,1035908187906162790),(941,1089951383434608754),(942,1080944184179867760),(943,702641815480746012),(946,282280554205729115229634494482),(947,2271889873848535090615370251567138),(949,1121529913046376658),(950,14610325769466728251436),(953,1116972981198831736),(954,1053922586415644778),(955,3579060201952221806617),(956,1843405),(957,16108044462),(958,1860050425496748082),(959,3416435),(960,3449203),(965,1292566082363998234),(968,1445688469694595098),(969,11585118278274758623261),(972,15436464235),(973,127008022683795),(975,190771777732640),(976,15704899687),(977,990909030103941237),(978,102816014934049),(981,1418702609883824188),(985,810746350761476242),(1017,120960977616923),(1033,11806208973589243494429),(1050,32039338462675541940060166),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1057,9003105606939157643476),(1059,963869287847886934),(1061,981864992377716826),(1063,1008886590141939808),(1065,1094503916765560977),(1067,1562766664964194318),(1069,11326598117525976858630),(1071,11585118263981107462170),(1073,36574286084332234618626073),(1075,1134987379708313724),(1179,133605361377478),(1180,1974484),(1181,120960977551387),(1182,13557637262),(1183,15906537672),(1184,16108011694),(1185,3383583),(1186,2629919),(1187,1445673074652561430),(1188,9150621011629736509529),(1189,32947139632030936394186758),(1190,1445722007819452472),(1191,9150666047626010296409),(1192,10551947470165694996502),(1193,5801383230797183359292692140400662),(1194,1292568830941724704),(1195,3449209),(1196,3088705),(1197,8264979067335235330075),(1198,1094503917638443206),(1199,9002853376764601409627),(1200,207264452116512),(1201,4464634536726706454560),(1202,1585320401054474271),(1203,8486484160886587252763),(1204,2892063),(1205,100616991678497),(1206,3088695),(1207,4612208486017445355549),(1208,3383611),(1209,132506990280809),(1210,2028448957264014187371642338213922),(1212,3579082731498653351962),(1213,129207382008018),(1214,9150666051479267770566),(1215,1736849),(1216,3547423),(1217,76473745663677920228073646),(1218,86441553801713007995387935),(1219,708131022280062442320593084447),(1220,8855139778499468304443),(1221,118210788794503),(1222,16108011627),(1223,10551947470165694996494),(1224,86441775180659589822799886),(1225,1008885485730537503),(1226,896295497529737232),(1227,1094477525801844870),(1228,11437526296992653131814),(1229,11806479192865622130736),(1230,1135043461982617785),(1231,8707921672960638042284),(1232,14430052502),(1233,10551974489564368805902),(1234,11584825526706189361181),(1235,1139544861915447469),(1236,2629947),(1237,1445688469694595114),(1238,309514328670813196232205615135),(1239,1139547611231568050),(1240,1139543212648317130),(1241,19647258394216945615552526),(1242,626470506330021824330029834331),(1243,1589839395187032124),(1244,1581086),(1245,5940563246797531381790),(1246,720660062952030265),(1247,3121523),(1248,3514721),(1249,2892097),(1250,176478126571552),(1251,3579082717203525926944),(1252,157786428899360),(1253,3121473),(1254,9335169527061367455956),(1255,11584848044704326213661),(1256,3383643),(1257,2892123),(1258,2842939),(1259,2580767),(1260,707150362641645626),(1261,3121499),(1262,8265136760946588352608),(1263,15101305051),(1264,16980386013),(1265,16980385952),(1266,139102919434394),(1267,3383607),(1268,36574286156372784414244886),(1269,36574286084320138514333728),(1270,2629943),(1271,1445686270402805782),(1272,1414228693312036890),(1273,2810167),(1274,1292563883072208918),(1275,3449175),(1276,2810143),(1277,26599578080260235488083990),(1278,3383639),(1279,3088727),(1280,2547999),(1281,9150548936445525671993),(1282,139103053766856),(1283,9150593984536427307062),(1284,2892119),(1285,3416445),(1286,9187347831406638301320),(1287,9150593972441799458873),(1288,990912324880752787),(1289,139104933011640),(1290,29319845722916825407553568),(1292,2580791),(1293,18136064257745605194104854),(1294,1139547611231699122),(1295,1094504467595583658),(1296,3416411),(1297,2842967),(1298,138553565610096),(1299,139104933011688),(1300,9187528005075795230806),(1301,1085494517078237350),(1302,1085494517078286505),(1303,940931153109499728499986358304),(1304,120960977617035),(1305,131957100101662),(1306,8486484121853924925523),(1307,1134992872366907451),(1308,8486340029205837258813),(1309,8929061886975671803965),(1310,1396217593001820198),(1311,19647110820264355939139598),(1312,95667310641286),(1313,8265123215508995563547),(1314,1058470171004756141),(1315,86441553801710807428620317),(1316,16108044391),(1317,8486340030308973068315),(1318,1117010367009792089),(1319,9298167939323382202461),(1320,129206173802669),(1321,138554573168812),(1322,131956429463696),(1323,3039547),(1324,1053962172860842122),(1325,3383667),(1326,3039553),(1327,5050916748228279694518374927663136),(1328,37783211921949166198521888),(1329,986406530055766216),(1330,2332704912893443004169322554933270),(1331,3039543),(1332,118211057139847),(1333,2028404384168011861222355525255174),(1334,1693481561117065272),(1336,9298275992726473170974),(1337,9150639008432972570679),(1338,1035945575596540038),(1339,13651153631026661179442),(1340,9298167940976341516444),(1341,1116976274834137143),(1342,1445688469694529562),(1343,864791195691196473),(1344,16174973132),(1345,3121467),(1346,129207784136843),(1347,129207314727054),(1348,11806461178466844147744),(1349,1139543212648317098),(1350,1666466560019808306),(1351,139104060407925),(1352,139102985822269),(1353,1139544862318485724),(1354,7084261359569871495198),(1355,13651108582383788974135),(1356,1139531116342493384),(1357,1445686270402904086),(1358,284744042757759830836367278102),(1359,139100838338653),(1360,139104060407989),(1361,11585073225236054728730),(1362,1094495670428672202),(1363,1103514963975757970),(1364,133605831188693),(1365,1044962122311188519),(1366,1139545411738575036),(1368,129207314825370),(1369,1139547609688088764),(1370,133605831123122),(1371,14020088508102268911676),(1372,9150449786876590481433),(1373,12886204480),(1374,1094495120404332698),(1375,127008023068814),(1376,118211728736455),(1377,7084252354570109820987),(1378,12885426206),(1379,120410617782426),(1381,121510196510920),(1382,1135044011537268948),(1383,1121530463137849543),(1384,1121530463741853896),(1385,3039579),(1386,16616688732438838669006218255830958086),(1387,133605092409491),(1388,157786428866592),(1389,940929335145896711482962829362),(1390,891800697821118603),(1391,133605361377430),(1392,1012672734756945604285477224482),(1393,133606837903575),(1394,1139544861244612796),(1395,16712106153),(1397,1292586425544015904),(1398,10551929440923711389721),(1399,133056142303399),(1400,27808651491856696322809878),(1401,1418651476888338446),(1402,309504657042854804172140847118),(1403,15503794342),(1404,1099011915513651410),(1405,1292566082363932698),(1406,1139544860908822701),(1407,16926990841650492131688462),(1408,1139547611231781084),(1409,11806479192865420607517),(1410,188572754444320),(1411,3579064714900315308054),(1412,9297978704020017471542),(1413,3579064684661128249358),(1414,10551803340134145040406),(1416,5756068777307792465944),(1417,12765709902292852490266),(1418,1562802403186245664),(1419,29319845736440270149648410),(1420,1139540461520126109),(1421,900821639964467334),(1422,1121529914053157077),(1424,139103993348301),(1426,1441240395807162424),(1428,12654984380961251581974),(1430,1292563883072307222),(1431,16926990841650492131721238),(1432,95664021446673),(1433,9298253519815963951194),(1434,26599578134303431016497166),(1435,3579064684661128249366),(1436,26599578080272879938953242),(1437,1445724207111176252),(1438,783713206245531681),(1439,95667176087585),(1440,10551929453568162258970),(1442,76473265854643675704074271),(1443,9335147007963383423150),(1444,990912328974901422),(1445,98967724851368),(1446,95664021446685),(1449,136905573720217),(1450,111063963197575),(1451,29319845722928921511723030),(1452,864786795564113953),(1453,136904701657257),(1455,127008760971399),(1457,134156727500883),(1459,1711502556964552764),(1460,12765561280205473407007),(1461,1058466873409683661),(1462,9298276039463033012434),(1464,95664021446681),(1466,134156726722611),(1468,11437373169657520209951),(1469,986403780672577675),(1471,11806780993964106711072),(1473,3514715),(1474,1666456664415027250),(1478,76472675527300427052957844),(1481,1292583676697788442),(1482,849303339624973870246088081440),(1483,1292568831210225696),(1484,2271899778577775247328590166507564),(1485,13651113095330674655303),(1487,1558357077675171922),(1489,1837524727892598790),(1490,76473524199155247959220377),(1492,53199119357155448965939336),(1495,1089990971021230278),(1496,1089998118048161993),(1498,1085494518957662409),(1499,1558361475721682970),(1500,14430126103),(1501,1121523315976626377),(1502,127008023060630),(1503,132506990485680),(1504,118210788843673),(1505,127008022667399),(1506,76171477315286115515269330),(1507,1094504467595583690),(1508,1139544311555875029),(1509,1044962121573015718),(1510,1139544311555596466),(1514,1085496717980950733),(1516,1715924790516842528),(1517,37783211944482009621430304),(1519,15100805213),(1520,1819510327235371014),(1522,8080457604843490779166),(1523,127008761258150),(1524,127008022642823),(1525,3579082699059637731350),(1526,1396214294534086678),(1529,8929215044004330766538),(1530,123709823656093),(1531,96718677800186443045756969),(1532,133055538454729),(1533,14429085719),(1535,76473708765689470978261197),(1536,9334903784443359903912),(1538,1135044011537342665),(1543,4612172460519632371744),(1544,4612172460517417549853),(1545,8560329705972183711912),(1548,9298280542513911357651),(1552,1121528814004502732),(1554,1121523315976511686),(1556,9298280544163245916381),(1557,9298280542513911357661),(1558,1139539913106604205),(1559,9335110968169972957372),(1560,136904768495769),(1561,11806479192865622130720),(1563,11806479192865622065184),(1565,1139539913509396685),(1567,1135041812513849533),(1568,1139540462862180509),(1569,1139539913106366621),(1570,9335174032306101125288),(1572,1139514621251879069),(1573,309514329667067985550121500704),(1574,76473560885451966210875483),(1575,76473228844061388218015835),(1576,960671696029296940649682370594),(1577,76473561164703735578165405),(1578,1094498968963268755),(1579,9335174031210750632136),(1581,5050916748228279694518374927654944),(1584,10551785325735635533849),(1586,14832795848),(1587,1711489362825150524),(1588,120410079993883),(1589,16712007737),(1590,1139544862318100653),(1595,127558852821207),(1597,129206845006024),(1600,1067455377946534026),(1601,11584893080700599877643),(1602,1139547611030405333),(1606,111063963148427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c04386b301ed 0x1c6c215408780e6 0x26422640f78e2a 0x140c31a8a55010e) (w 0xffc009850b0fea 0x14142b789fd01ee 0x21dc437801d0a0e 0x26043a78a5b00b6)) (q (w 0x21cc02284750eb2 0x16e43a855510fe 0x21e1b7839b16fd 0x2661f58b050971) (w 0x11423a887500b6 0x1e0a02dc87310fe 0xa3c04343118a8a 0x168c3c2860f0e22))) (q (q (w 0x1a443168c490c2a 0x26d42f08a930ab6 0x142c3fa850300b6 0x11423a8875003a) (w 0x1a4c009887310fe 0x21cc43a801d0026 0x167c04c858680b7 0x16661f38bfe8133)) (q (w 0x161c108860918a5 0x18b436b8a7f0b1e 0xfac20186690cc6 0x255c25e84b901ee) (w 0x15543a7875313fa 0x22042b7886f10ee 0x17bc5a546358132 0x31341f486910ca6)))) (q (q (q (w 0x140c2d185a11892 0x1dea349c50b0fea 0x141c00985030c6a 0x7428587f50a0a) (w 0x21fc022847510ea 0x1e6402d836b10e6 0x19ca02dc05b10f6 0x1ace2d386358692)) (q (w 0x1b0e6278c451899 0xdac186859f0ef5 0x21d400e86b30d86 0x21d404d8012861b) (w 0x21e42b187a1003a 0x293426b87d5061a 0x21cc02284b300b6 0x2fa2022c01310ea))) (q (q (w 0x113402c8a41004a 0x25ec210848d09fe 0x16e1fa801d0a06 0x279452080590899) (w 0x13341f4802b0836 0x163c2068b490676 0xfd402d836b18ee 0x4c022801d0a06)) (q (w 0x2fcc0e48a4c80b7 0x140c43a8421086e 0x21c40098045003a 0xfc4612409b80b6) (w 0x167c22385868393 0x1dea186c1c90672 0x258415f44378136 0x21fc43a85870b42))))) (q (q (q (q (w 0x13e420d830d1102 0x140c04d836b08e2 0x1140098437003a 0x11423884f9088e) (w 0x161a186c01d0a06 0x26422b8881057e 0x255c25c877b07d6 0x15543a7875313fa)) (q (w 0x16c438804510ea 0xc3443f809b06d6 0x2641df8a4c8133 0x4c43a805b0136) (w 0x10841b4405b808a 0x158c00980450a06 0x21e43d0801d00b6 0x260c026404580b6))) (q (q (w 0x161c11a8b4a809b 0x18941f88be705da 0x16e2af82490c56 0x157c58081c901f1) (w 0x26e58280f68133 0xffc07980f9151d 0x11c404c88810136 0x21f4026887100b6)) (q (w 0x21dc2b7855f136a 0x1414283850310de 0x21d4439801d189e 0x92202dc013008a) (w 0x26d4549861d08ae 0x16c4a0409b8a06 0x4c02288730136 0x1dea02dc875003a)))) (q (q (q (w 0x26e022805b15c6 0x38406e80750d31 0xed440a8951131e 0x22041968a7f0d3e) (w 0xf14148831b0cde 0x21bc43b831910da 0x88443589811066 0x31344af836f010e)) (q (w 0x191c38889fd0d1e 0x1ed41f487590e9e 0x21c422f84570aaa 0x1dec23286930136) (w 0x1fd400980450a06 0x21d400e88730a16 0x16c43d879900b6 0x2640268a4c80b7))) (q (q (w 0x4c022805b0ef6 0x13643a801d0a06 0x21e3208ae71899 0x21c5268ae30099) (w 0x74009804510e6 0x2502026c87500b6 0x1343ea8ba51272 0x21c4408a4d09c6)) (q (w 0x1fd402280130a06 0x21d400e88730a16 0x1c3400e404d80b6 0x4a02dc04d008a) (w 0x21e0268045168e 0x2d2c1fc82191455 0x2fc1748a4105a2 0x28c427e862906c2)))))) (q (q (q (q (q (w 0x1a3c2f785ed0bd6 0x191c49c40998d16 0x7428180870132 0x21e022804d0026) (w 0x13402d814910e1 0xe82026c08710f2 0xd041a38c0104f6 0x19c43ea868f1892)) (q (w 0x135c3208b0115ce 0x16c0268871149a 0x140c43a8013008a 0x117c07a4013803a) (w 0x4c2818b310f6a 0x14743fa850910e6 0x11643a801d1106 0x21d400e85091665))) (q (q (w 0x2cf2026c883008a 0x13202dc0830116 0x13643a80130596 0x2cc43da88530f41) (w 0x142443980450026 0x21e443a801d1106 0x11d425e4045809a 0x5ec034815c809b)) (q (w 0x21b4067839b02ea 0x5f40d081a70faa 0xfd45e040878326 0x2663d186188117) (w 0x45410285771479 0x13c401b80310e92 0x2b7420981211482 0xfac068844d0322)))) (q (q (q (w 0x26204dc4b9097a 0x11d404d87350efe 0x205404588710932 0x21ac04380cf057a) (w 0x2dc43d288690faa 0x15340c9805b12d6 0x11641f4850310fe 0x21cc28587f508a6)) (q (w 0x21d40098045003a 0xee409d819080b7 0x174a043c0d10dae 0x8142ad858f088e) (w 0x15dc3bf83070c36 0x22e25e873b0e6a 0x22c36b8b59010d 0x11d43bd8c4f04a6))) (q (q (w 0x21ac3a382bd10e2 0x2dc43d288690faa 0x64c02d800b12d6 0x11641f4887f0a9a) (w 0x21cc28587f508a6 0x21d40098045003a 0x16e43a8013167e 0x2502043c4750971)) (q (w 0xe7c2f8405b80b6 0x191c345868f01f2 0x1fd4229845907d2 0x140c02288750a16) (w 0x4c02d8b3f003a 0x4c165887510e6 0x9f42f8405b90ea 0x2d14377817b031e))))) (q (q (q (q (w 0x25ac0c989b90736 0x2dc43ea83e9019e 0x39c2118a408117 0x4fc0c88be509fe) (w 0x22c43683b9034e 0x25ac0c9845308b2 0x16c5b887d50f4a 0x4c00e8503008a)) (q (w 0x3245c6408b90ea 0x41c041886d0286 0x64c00e85030116 0x4c5b887d5008a) (w 0x2d343fa887500b6 0x2cfc22f88750026 0x27aa009c01310ea 0x123c262401d8c5e))) (q (q (w 0x11d459a404587de 0x288c260405b81ae 0x27541ac408b89d6 0x26e3088c048133) (w 0x3ce24583ef0989 0x4e009818702b5 0x1a3a07ac64f0ce1 0x10ec03740f78c92)) (q (w 0x41e09584ec81f3 0x7aa08ac55f12f9 0x21a209fc02b017a 0x14246254085810a) (w 0x86612785d08293 0x2262124c13b1071 0xcc444d42bf8c52 0x138c07787d68597)))) (q (q (q (w 0xc362a5889b140e 0x1a0218cc55f0ba5 0xfdc266433186fa 0x92609e824886c3) (w 0xafa1b4cb3b186d 0x1a9215fc62d0c5e 0xf121dac12d0262 0x19fa1dfc32d06fe)) (q (w 0xb8e1bf83c505c6 0x10de09781330d45 0x10ee29c853507d1 0xf12232c50b0d95) (w 0x2aca195c3710656 0x3441c45398a7a 0x142c58b45eb801e 0x17ae00485ea8d27))) (q (q (w 0x1132361c3b710d1 0x14242a746cb811a 0x1bbe50489648daf 0x2bba386c6c3102d) (w 0x16ec33e471b8c22 0x13fc06084f88f33 0x1e8e1ce868e8f43 0x1e9644383ab102d)) (q (w 0x723dac20f0b11 0xe4c2f547f586ee 0x2cc0bd4833872e 0x9dc34840b382ee) (w 0x8d410e485384e6 0x2f1c2af831690d7 0x20e44cb8c54862f 0xb1c322862690e7))))))) (q (q (q (q (q (q (w 0x5d413c806e90eb 0xd0c2f5487782e6 0x4940c04879867a 0x22061f883e890f7) (w 0x13f24afc1b10fe1 0x30a43364961940a 0x25de15e861692d7 0xc1232cc6591599)) (q (w 0x18b418d861514ce 0xa324bec66d0ce6 0xe840fe8273043a 0x131409f84cc9307) (w 0x7f415085b0932f 0x279653e83c6936b 0x7ba4f7c9ef0791 0x12946324a178176))) (q (q (w 0xb42515c50109fe 0x28f6315862505da 0x18aa520c48b0c55 0x2936245862505da) (w 0x122c52682d10c55 0x27be19189ee949b 0x161c2c782350435 0x29fe0dc87e094df)) (q (w 0x2a3e1ba81af078d 0x172a557c0c90231 0x163a564c5d31902 0x10245154add87ea) (w 0xfcc1f44ae9889a 0x2c3e1fa8a6e95df 0x186a58bc4210ba5 0x295c30c4b1f88e2)))) (q (q (q (w 0x2c9e15e86189647 0x104c595c5d50ba1 0x2cce21e846e9663 0x133259dc2bd0601) (w 0x159c5354b3d87ea 0x102c2664b3f87ba 0x1a1e3438c3e8817 0x11ba595c23f1655)) (q (w 0x12144b04b4395ee 0x167c2c44b4587d2 0x2d2629a815a968f 0x1ecc2f4838f0d19) (w 0x19c4573856105ce 0x190431386250186 0x173421c85d2969b 0x2d4607184bc969f))) (q (q (w 0x22f440d81a50f75 0x20ac091880896b3 0x17942e64b5d915e 0x2bfe0718afe96c3) (w 0x15845b2c3af0025 0x19c431386250186 0x34004875a96df 0x34004883c96e3)) (q (w 0x343a64b73801e 0x21025bbc00f0012 0x2df6004800d001e 0x17ce307843f0be5) (w 0x21022abc5570ccd 0x163a0a5c14b029e 0x157c2c4414f8abe 0x2e06252849296ff))))) (q (q (q (q (w 0x26d232bcaad0cad 0x17a42e64aad8bde 0x195c32a4b87848e 0x1424285880e8cab) (w 0x229c28587f88caf 0x2e2e2f0860e9713 0x23f25c6c48307d1 0x195e32b88010a3a)) (q (w 0x1c239bc7370099 0x17c2038c0a30882 0x18b45b144418886 0x195e32b8a4e8887) (w 0x110634684410d1d 0x118e231846907d1 0x293e15282a116ed 0x10f429b8a050a85))) (q (q (w 0x2d825b1c4ab0a7e 0xec08b4b8f848e 0x1ca639489389723 0x1d562f087551525) (w 0x17bc5df82a11029 0x1a345b18690973b 0x2e862cf860e96c7 0x1ca440f84d50625)) (q (w 0x1a2c41785b10c5a 0x24e4228852907a2 0x183c2c8845b1046 0x170452888288e53) (w 0x27441ac84ef0826 0x154c3ac874f0d5e 0x1ca4410850b0256 0x1ec40d7845b1046)))) (q (q (q (w 0x1fc4139836f03fa 0xe3c40c881b073e 0x17bc5ce8b630732 0x294603081568e53) (w 0x1a32394c45f0e51 0x20a25cec64f0716 0x1ccc5d3c8270bf6 0x2eae5ce85e10c9e)) (q (w 0x20525d6c64f0cd9 0x193449c4a4f949e 0x2ddc5e0cae71767 0x14dc3474bab9756) (w 0x2f464e283c4979f 0x140c29f87f106ea 0x2f3c41181b90d1e 0xcfc1a0881b0fa6))) (q (q (w 0x16a4327831b05de 0x2f4e2f0868c979f 0x193c5d68bcf0ce1 0x2eac40c8bc116ee) (w 0x2f3e50587349757 0x20825ebc2471029 0x2c5644bdd8a12 0x846108820f05a2)) (q (w 0x16225f1c43f178d 0x10745f14be58b4e 0x174c127881497df 0x157c244874d084a) (w 0x168c108858897e3 0xc5c138873916ee 0x111c2af8bc70ba6 0x2fc4312864b0c8e)))))) (q (q (q (q (q (w 0xfc45f783e9156a 0x2dda108c55f07f2 0x109c3a6473997ae 0x13744314bd78922) (w 0x178c2d083e890c7 0x16cc1f183168b43 0x19145f7c6490b42 0x2ddc1628627156a)) (q (w 0x93c1258bc714de 0x163c11a800500c6 0x92e108895d0abe 0x94c06182170e99) (w 0x191443a86250c4e 0x1d3410b8252858b 0x189431380c3058e 0xb1c3258bee858f))) (q (q (w 0x9c42e38b77058a 0x25742af858f046a 0x94a43ac24b0422 0x5d210ac215075a) (w 0x140c28487f11376 0xeb627884eb0256 0x46441181db1035 0x198c33284d5064a)) (q (w 0x1f4c1d6874312ae 0x304410881f10c6 0x9343a68bd7091e 0x85440b8815042e) (w 0x2db44188471027e 0xbcc17882f50c92 0xb1c417862d0c96 0x157c2c78201058a)))) (q (q (q (w 0x92c108895d0b22 0x1ce443a8bc70826 0x25742af858f046a 0x10943a642158422) (w 0x8442c78815042e 0x92e2af82150ba6 0x16845bb82c91569 0x25742c7823516c2)) (q (w 0x157c10a85cd0422 0x190c08a424d8496 0x16941f442c587ca 0x2ddc2f482c516da) (w 0x8d406182c90c4a 0x1734108895d0b1e 0x92c2af8215169e 0x17a432d424b849a))) (q (q (w 0x19242fa42c596ee 0xfa42d282c50402 0x9341258627156a 0x8d410a85cd169e) (w 0x157c108895d0b1e 0x22e23a808a8423 0x85645984dd0fb1 0x1f8a125c40d0b65)) (q (w 0x2422126c4d509ba 0x93612687ed09ae 0xb1646f84e30fbd 0xb52163c4e30fa5) (w 0xb5617686210186 0xb1612682c511d5 0xbce48184d70fcd 0xbd63f584d7120d))))) (q (q (q (q (w 0x14c1d6c44500dd 0x16860ba817b0d22 0x186a331c2111059 0x1ce623a804d0622) (w 0x1caa40ac19518c1 0x6ec411472b8dc6 0x1a4243ac9930f62 0xab42f549938bce)) (q (w 0x149c2ac49bb8552 0x2f5e066811e96c3 0xfa25f7c6530f45 0xea44344bf18ca6) (w 0x19c4255855897fb 0xdd40d989c697ff 0xbbc0c58170938f 0x62e0668bd7022e))) (q (q (w 0x2f5e07380eb1071 0x1a1a2aec2770ab9 0x15c07c46878956 0x30061d38bfc81f3) (w 0x21e2041c0890105 0x21d45ac4337866e 0x3b60768bd690f3 0x1eca18ac6470629)) (q (w 0x7a459f47b3801e 0x62e0de818a83d3 0x16520dec56b0bb5 0x1c08045958ad2) (w 0x14f45d240ff81fe 0x7140eb80fe8203 0x1a7435a8078838b 0x2ad432d862680f3)))) (q (q (q (w 0x1400381568bb7 0x1ad628184fc8d3b 0x21aa59fc42115d1 0x95a017c02f0b06) (w 0x160e2e3806304e2 0x1fea435c06314e9 0x2f9c2d94b59835a 0x2343a64ba58b12)) (q (w 0x2d3c2fa4bd78122 0x3c3b94c038b9a 0x23b2603c009001a 0x19fa604c8e90c5e) (w 0x183a4edc65f13b6 0x11d430a4c0b8b8a 0x17bc32a8c6c8c2b 0x3400781f0981b))) (q (q (w 0x3c0f54c158012 0x306e317889a982f 0x18921efc09107bd 0x122c37b4c1d8916) (w 0x308e21285d2983f 0x1a325bdc42716f5 0x19343384c258caa 0x300c13b85cc984f)) (q (w 0x30d623886b49853 0x19fa4dfc9bf0c61 0x209a221c4ed0886 0x8444144c398bf2) (w 0xaf41814c3d905a 0x31161db87d4987f 0xd6a57ecafd0d1d 0x13e409084711646)))))))) (q (q (q (q (q (q (q (w 0x243ba4b2389fe 0x7b2623c00f001a 0x183a624c00f0012 0x19ca625c66f0d0a) (w 0x17b45b14c4d8b56 0x16a4338864d07d2 0x48c40045a98ce6 0x304e2cf8c12989f)) (q (w 0xe645a5c3a91695 0x1b1a629c5a9072a 0x4d46274c558f02 0xabc2d58c4a989f) (w 0x1562157c5a918a6 0x17bc5a545a98a6e 0x312e1578345067e 0xabc1a2833f1695))) (q (q (w 0x183c3358c6c867f 0xcfc1cc82ab055e 0x3543ef42af9896 0x24427433f81c6) (w 0x1fc21a2c00d001e 0x1fe2335c12b026a 0x35c4454b4b824a 0x1f0a625c33f0fae)) (q (w 0x2dc2629c19d0342 0x38c1824b71801e 0x3176091881498b3 0xf1262fc9451681) (w 0x912630c323033e 0x318e1aa83570096 0x7b2222c4450be9 0x2412637c0e901e2)))) (q (q (q (w 0x31ce4818c718bee 0x5d40b8806d0a81 0x150623a8b2680db 0x276a593c00b05a1) (w 0x13ba4edc3850a26 0x312c54e40998132 0x17dc4734c759116 0x17bc63ec8e518f3)) (q (w 0x1dbc2ef4c7f9886 0x320628a871c8edf 0x1c7a1bfc37f15c1 0x3202570c5190a2a) (w 0x85c5af4c818a32 0x318c0f9820a96bf 0x30fc15e8b3b0036 0x82a643c97113ce))) (q (q (w 0xc7c3534c898036 0x1a40b84c8b864e 0x23a46048976991f 0x32462af88e292ef) (w 0x324e34f86d90415 0x91c50f4c958036 0x32662848552992f 0x2b8264dc4210f41)) (q (w 0x8042ed4c9d8d4a 0x32863568700993f 0xddc284813506b2 0x4c434c4ca3834e) (w 0x157c2fc88e2994b 0x32a62cf866e994f 0x2372655c5f911cd 0x25c41ac813515d2))))) (q (q (q (q (w 0x69c50183c50e0e 0x19c45014cad9172 0x32c645c89ad195f 0x23a44758bdf0c61) (w 0x237c0e7867117bf 0x31843ef879d1962 0xaf41aa89710e0e 0x222c45c837711d2)) (q (w 0x17ec514866e9967 0x22e44d68a030bee 0x4841448ae8996b 0x328c4b888dd06b2) (w 0x8fc1bb83c50e0e 0xc6c6574cb7834e 0x239431385c9196e 0x640c14caf9172))) (q (q (w 0xd641da80df060a 0x2b844a189e712e2 0xf1453084e10e0e 0x23344758a0313d6) (w 0xddc445884511c2 0x2f9265bc8b9034e 0x32e62af8be5841e 0x24e42e58ca711cd)) (q (w 0xa2449e83e9087e 0x8fc65188dd0842 0x18b465b864311ca 0x328e11f88b9195e) (w 0x14643b6c6cf0ed9 0x19f433f82670c06 0x1e7465883c70c5a 0xc6c190831d0e0e)))) (q (q (q (w 0xaf41aa89ad12e2 0x23840d38ca311d2 0x22e41bb888b108a 0x116c6554ca3847e) (w 0x189c2af8cab91c6 0x116c4734caf91ca 0xa1c2308ba49977 0x192c4728cab0abe)) (q (w 0x176a65ec1ff0c8a 0x211c655855f1972 0x32bc1238675197a 0x239440f8ca311be) (w 0x280c5928bde995f 0xd043384b259172 0x2c9265ecb2517bf 0x25c4383879d15ce))) (q (q (w 0xddc47482bd06aa 0x211a65fc88b1172 0x1f7c3ce8cbf197a 0xd544b8870718c2) (w 0x22e41bb88e9057a 0x64c1e34cbd9116 0x28a465fc5590c06 0x140c1438b250b12)) (q (w 0x185c33e867f0ab6 0x32ac2b78cbd0c5a 0x25c43c087070f3a 0x23a415e83550dfe) (w 0x222c65188df195e 0x8fc40f88b906ee 0x2372592c8e5048e 0x4d44738cad0d56)))))) (q (q (q (q (q (w 0x25c41ac85f70242 0x280c1e287070512 0x22e40d3823f06ee 0x2e8413885f28d57) (w 0x328e2b788e71452 0x1aac2fb873311cd 0x237c2fb8cba8d57 0xd8c40f86ab195b)) (q (w 0x2c9431386290b6a 0x17ec47146ab9146 0xa941508846995f 0x32bc2fb88e71946) (w 0x8fc33a8cb70c8a 0x1aac656862d0b6a 0x1aae451881f164a 0x25dc60485b70cf9))) (q (q (w 0x22e41bb867511d6 0xa042c44cad9116 0x17ec4718a291946 0x32b42fb85b50cea) (w 0x1bfc4b887810f3a 0x23a41b582bd06aa 0x8fc59285b50d56 0x228c45c83771116)) (q (w 0x237409a8b128503 0x24e2355c4130842 0x18a4592c8dd090a 0x19f4340862d0a12) (w 0x282c35585d10baa 0xf14383870913a2 0x237a651c377034e 0x328e6518cad88b6)))) (q (q (q (w 0x327c6014cbd903e 0x280c65e88e7194e 0x239a64fc8b90cea 0x328e47185f91946) (w 0x178c653c41d0ba1 0x19cc3218c20997b 0x328c18d8cbd0ce2 0x207c47185f911ce)) (q (w 0x7241f44ca391ca 0x328c2af8b4f156a 0x327e47288b9193e 0x2e0c3558cab11bd) (w 0x237409a83570e02 0xddc2b185d30842 0x1d8a651c8e9057a 0x25dc00d8203076a))) (q (q (w 0x296c4cc8c3f06ae 0x211446689e712e2 0x23a415e83770cea 0x10c43018b9892ef) (w 0x19f413384a1080a 0x266c33386650c62 0x25dc383878d0f3a 0x23344758a031812)) (q (w 0x22e41bb867511c2 0x186a4bbc88b11d2 0xed42ad873108f6 0x81400d80db0b12) (w 0x296c1808c3f06ae 0x142438389e712e2 0x69c52f83c50a2a 0x32b42cf82bd06ee))))) (q (q (q (q (w 0x14564748845119a 0x1a8c36e86e1190d 0xd5c00d80db0096 0x25c41808c3f1813) (w 0x26b41e2870713ce 0x321e15e8377034e 0xc0461f8c0906a9 0x302615e89e712e2)) (q (w 0x64c3018c670ab1 0x1c1c3ce83c51336 0x239c64388df1812 0xddc42288cd0a2a) (w 0x2394651856f11d2 0x178c20f85d08a2b 0x30262cf86728bc7 0x23742ad8b1f0a01))) (q (q (w 0x1aac09081350ba6 0x25c44e88a5b06ae 0x2c7e290867c8d57 0x1c1c3ce83c70c06) (w 0x69c60488e70d56 0x2ac446e46ab86ee 0x1864090813508e2 0x319e4b88a5b06ae)) (q (w 0x19fc33e8503197d 0x18b463387070f3a 0x237c33986711452 0x25dc28a831b0d56) (w 0x22e41bb8ca30ade 0x222c47482bd11ca 0x1aae64f881f0a2b 0x19de0d386770aa5)))) (q (q (q (w 0x19dc34085091649 0x239c1bb862d0c52 0x16ec65b46778bee 0x19dc45c83770cfa) (w 0x1c243878a0b1382 0x22e41bb81a7078a 0x25de2fb88e7195a 0x68c46f845d0f7d)) (q (w 0x121427e4b25834e 0x16ec1ac89390242 0x319c33b867c98cf 0x297c281850911ba) (w 0x17ec4718b2506ee 0x32b44b885f711ce 0x1c3c4bb8a0b1382 0xddc1e287070e12))) (q (q (w 0x22e42fb88e7164a 0x32a432189388cef 0x238c33b831b1406 0x19de2fb85fb11ce) (w 0x14d62ac853508c5 0x19de3558677103d 0x186c398863308f5 0x16fc09a83b50c2e)) (q (w 0xd541ab80db01be 0x279c4b88a5b187e 0xaf41bb83c50e0e 0x280c51486728c67) (w 0x17dc59286330636 0x23a445c8845119a 0x18ce657856f1116 0x228c14086ab0cee))))))) (q (q (q (q (q (q (w 0x2ad42494281903e 0xedc14046778c56 0x282c51084428503 0x1aae28e85528887) (w 0x25de09a8ca106ad 0x275c0c24c678a12 0xea41404c8786b2 0x327e21085d08503)) (q (w 0x1a0456d85d511ca 0x27407c4ca386ee 0xba4175817502f2 0x165c27f82d10402) (w 0x282c1418ca30a06 0x4d446e81210e12 0x25c41ab81230ffe 0xa3c59283c70e0e))) (q (q (w 0xa0415b88b906ee 0x18cc40f409d9146 0x27411f851501f3 0xf1c383897106aa) (w 0xa0415b828f164a 0x207c45188b906ee 0x2ac40b3897a813b 0x59e21085d30c46)) (q (w 0x36c06f84e11939 0x255c1818adb0cd2 0x1c2c4f389711416 0x280c1e287070e12) (w 0x17cc2c88a2911d6 0x211447088cd0bfe 0x22e41bb86751116 0x31e4319c8e50bf6)))) (q (q (q (w 0x8fc0b388e50486 0x80417682e71962 0x22e41bb8c6711ba 0x115c4734167856e) (w 0x2ac429788e50bee 0xb4406181430b2e 0xddc63388dd02ce 0x237c45182b71172)) (q (w 0x15bc5144167839e 0x1efc65586730532 0x280c35588df03b2 0x1c1c1e283c70636) (w 0xd5c38089711382 0xadc0b387ff0246 0x59e45188b906ee 0x312c1918a9b18c1))) (q (q (w 0x22e256dc88b0fbe 0x115c2974c79964a 0x188c651c97b193b 0xb9c658823f0ba6) (w 0x32a621082b705da 0x30c655c1431561 0xa044518ca905a2 0x18cc1218cb49953)) (q (w 0xadc10082ed05ce 0x32742cb463391ca 0x2374654863305a2 0x31e445c837718ce) (w 0x18ce4518281056e 0x238c2108be3062d 0x239c2fb85f911ca 0x319c46e86750c66))))) (q (q (q (q (w 0xadc63c88b906ee 0x207c04e88a30502 0x1c044e086aa8c67 0x1ffc355c12306ae) (w 0x31e445c83770c66 0x228c14082b7103e 0xc741488a6a8c67 0xf141e380db0642)) (q (w 0x1d4364870702fe 0x2bd4380897100ee 0x23725f1c37706ae 0x1efc5f1813516c2) (w 0x211447088cd0a6a 0x280c5ff846296c3 0x1efc38383c50636 0x48c1ab8be312e2))) (q (q (w 0x18cc46f8b610ffe 0x23844668c7902ce 0x2b6c04e888b108a 0xadc45c8377103e) (w 0x46204ec8a30502 0x1efc65888df03b2 0x1ffc091819917c6 0xb9c28a823f1966)) (q (w 0x3e405d80b505da 0x2b6c04e82d705a6 0x222c42288e1119a 0x22e41bb8281056e) (w 0x1a6204ec81f1146 0x8fc14640f981be 0xd54039820502cf 0x279c4b8818305fe)))) (q (q (q (w 0x272140c7071286 0xdf4355409d876e 0x118e2848bea85ff 0xea404e4515826a) (w 0x23945bf88e2813b 0x8c447385f70bf2 0x211a118c2a5046e 0x239a319c39d073e)) (q (w 0x168c5c546ab8b56 0x1a445df853e95b7 0x17a464b4b618bde 0x17dc2fc88e511c6) (w 0x280a5f1cb6111ce 0x29b25ffc31b1426 0x23ac5018a6d8c5a 0x319e580868b0c1e))) (q (q (w 0x1c1c4e88bb70c51 0xc6c46e83c9026a 0x1a3c17b85030a62 0xa844238649019a) (w 0x2ede1188633051e 0x2f9a63cc27502e1 0x325e471820f0abe 0x18ca654cbbf1409)) (q (w 0x23aa656c8ed0462 0x1a3c31686410e06 0x254446e8531195a 0x1c1c385894312ae) (w 0xc8c47688df0792 0x28745d24703851e 0x17e447288e30abe 0x8c45db88e70bee)))))) (q (q (q (q (q (w 0x27447688a3050a 0x17c25d2c81f1172 0x10e42e183e908ae 0x238a2f8c68b0c4e) (w 0x239c2c885930f6a 0x18744758c670cca 0x17c431686410d0a 0x237427f84fd090a)) (q (w 0x23922f8c121026a 0x17e44738b8b0bf6 0x2e2e107823511c6 0x6041ac807302cd) (w 0x23720b3c9711286 0x59c09a85f10a62 0xf14383870b12ae 0x18cc5c5839f1172))) (q (q (w 0x108447245f197fe 0x18742c488e30bf6 0x4d446e84ff09fa 0x2e2c2c881670242) (w 0x192447588470cca 0x1876347862d0c82 0x18745dbc5030aa5 0x1c2c38789571382)) (q (w 0x2ffc5f183c50e0e 0x238a2f8c8b90be2 0xfa447285fb15ee 0x30ba30ec5ed0bc2) (w 0x17dc2fc88e5192e 0x211c5c5861d11ce 0x1a3c34886470c92 0x17e464b88e4985f)))) (q (q (q (w 0x211c5df88e70bee 0x25e2341c6490d06 0x4d4341862908e2 0x140c298853f11ba) (w 0x17c41b78be3185e 0x14ec0e785588be3 0x17c62f888df0d07 0x48409a84ff11b9)) (q (w 0x228c5d285f092f3 0x17c604e88ed103e 0x3de31980f7108d 0x2e9627e848502b5) (w 0x3de429823101ed 0x207c47687030a76 0x108412b42319116 0x1cc46e828d00c6))) (q (q (w 0x59c4d1895112f2 0x31845c587071286 0x228c1b7839f0c66 0x1f7c625809d11da) (w 0x2f8c61740639116 0x4845d288dc8e07 0x1c1c4a1816712a2 0x18c6308b8b11be)) (q (w 0x228c381836f0c66 0x1f7c04e88ed1116 0x190457340639896 0x312c118806290a7) (w 0x228c04e87df103e 0x11c44d782c480c7 0x28843a784ed0aa2 0x4d44a886c51286))))) (q (q (q (q (w 0x14c429d88dd11be 0x17c462580630a06 0x23b440f88b91146 0x142c0834063813a) (w 0x17e464888e4858b 0x274416245f18bee 0xf14242870711ba 0x17c44738bff1272)) (q (w 0xdd4314862708e2 0x146c0b042c59172 0x1a6435c8715018e 0x36c06f82b9008e) (w 0x2c340c0835706b2 0x1c244a189710d7e 0xf1427084df0e0e 0x19044758a0313d6))) (q (q (w 0x238446682c50c5a 0x22e41ba888b108a 0x32ea063c1050246 0x56a162c6270be2) (w 0x31c46f82c50c8e 0x228c04e88ed0ffe 0x2052063c81f00c6 0x3182162c1231286)) (q (w 0x1f7c1ba82c50e0e 0x31c45c881f0ffe 0x18e44588a300c6 0x18fa063c5bf0c2d) (w 0x1a3c47642c5893e 0x89c64a44df86de 0x19944cc8c3f0aea 0x211447088eb1406)))) (q (q (q (w 0xdcc44588e9057a 0x239231fc8b906e2 0x28a442385f71886 0x15ec4718589046e) (w 0x60235cc55b040a 0x7a4098835b008e 0xc1c19080db01be 0x18fc32786b91676)) (q (w 0x255c26f862d0c2e 0x250c4f3897114b6 0xaf447687070e16 0xdc41b9888b11d2) (w 0x8dc33944df9172 0xa846218c7c8d73 0x205435c8846902b 0xc6c501868f0c9e))) (q (q (w 0xa3c47684df0792 0x207c26fc8b906de 0x13f439f88e48d73 0x4d44bc88dd0842) (w 0xd5c39fc3550242 0xf1c383897114b6 0x207c45c86b9051e 0x1ae644588e9057a)) (q (w 0x18cc34285ab0c1d 0x310c3598846902b 0x17dc2fc88e511c6 0x296c39f81669453) (w 0x59e47482bd12e2 0x280c3378a290d55 0x59c38383c50636 0x1e8c34786331716))))))))) (q (q (q (q (q (q (q (q (w 0x23720b3c8b91116 0x48409a847109fa 0x25c452d83570c32 0x211c5c5861c8c67) (w 0x239c40a869116c2 0x280c327864d1452 0x18b43198707078a 0x22e404e88ed02ce)) (q (w 0x228c44588e9057a 0x1e34101877c82cf 0x18142fe86650ec6 0x23844758a030792) (w 0x17e42fb88b9108a 0x17dc2fc82028c67 0x1a7c30e871311ce 0x193442382211716))) (q (q (w 0x255c30b863f0c9e 0x1c1c38589e714b6 0x23a415e884511c2 0x22e41b883731116) (w 0x88c649463f8c5a 0xaf44cc8c3f0036 0x25e2355c37106e6 0x16441ad8587088e)) (q (w 0x1e3430b86650b7e 0x1bc44f386fd0efe 0xdac2fd88e30d56 0xf2447385e111ca) (w 0x23844758a030c66 0x222c47482bd108a 0x18b434888b906e2 0x238a319c36f0d1e)))) (q (q (q (w 0x187447385f90d66 0x193c32688471716 0x1a4463f863f0c66 0x228c0b3836f0d1e) (w 0x313230ec09d11da 0x1ae430e46338692 0x18c40f809d1146 0x23942fb829a8c3b)) (q (w 0x7a42e686e700ea 0xe8412c826f0d9e 0x156c42288e10d22 0x18cc2f7884683d3) (w 0x18ce3b182028537 0x239c2fb85f90bfa 0x193c30b81e90536 0x36c06f86710c5a))) (q (q (w 0xc6c5018321063a 0xf141e38b0d0302 0x274476884511c2 0x25c438386ff0f02) (w 0xaf41ab87010d92 0xdd4091888b11d2 0x7a645188b90ffe 0x1876031881f0c3a)) (q (w 0x48c3ff80f70d71 0xf1c383897106ae 0x207c45c88ed051e 0x165c1ce82d081ef) (w 0xd5c09a88dd0e06 0x280c1e2870712e2 0x22e404e88ed1146 0x17c4312463f856e))))) (q (q (q (q (w 0xb4414d80c311ce 0x1904580868f073a 0x27447681670c7e 0x1c1c5ff83c482cf) (w 0x7a4091835712e2 0x228c07b81670ffe 0x207c45c809d11da 0x1a3a07bc61d056e)) (q (w 0xeb20b3c2e905da 0x5d40bc86950396 0x2fc05a820105da 0x7a616b82d30016) (w 0x5e40e5827d0759 0x2c05f80b502ea 0x1a4430f82d5147a 0xdd43ff81e90d1e))) (q (q (w 0x228c30e80f706de 0x3de45c809d11da 0xadc15e806311d1 0xf02031c88b1146) (w 0x207c625828f1536 0x7a644587df0646 0x312c191828118c1 0x207c0f487df1116)) (q (w 0x48c3c58c5c83d3 0x312c11884de8503 0xdd43ff87df103e 0x23b2118c8b903d2) (w 0xdd43ff836f0e06 0x3dc11888b903d2 0x8c6451809d00c6 0x186423887f318e9)))) (q (q (q (w 0x254446e868f0c5a 0x1bd437886c90efe 0xdbc11888e9187e 0x1f7c625832303d2) (w 0x23b444588a301ee 0x18c40f88b9013a 0x23744bb88de81ef 0x140c40f85310a76)) (q (w 0x8c6091879083d3 0x36c06f80410d31 0x1a7c0918b0d0302 0x1b04364816304ca) (w 0xc8418e83570e02 0x238446683c7078a 0x140c45c888b108a 0x7a43ff82310246))) (q (q (w 0x27545b44041903e 0x1a64023804906b6 0x5fc0c080db01be 0x11cc27341e9826a) (w 0x28843a784ed0aa2 0x23a40f486c51286 0x1a7c0fa873d1426 0xc6c50183250642)) (q (w 0x222c42288e1119a 0x22e409a83ff020a 0x1efc23588e68463 0x7a434f8295052e) (w 0x272442288e1119a 0x237c4e282310792 0x14c429f853b11ba 0xdcc1ba83710ffe)))))) (q (q (q (q (q (w 0x207c45c888b0082 0x4d45f540418a06 0x14ec46e88df03d3 0xa02118c5030a62) (w 0x312c11887ff06ea 0x18c07b80410fbe 0x274476888b1146 0x207c592881f1172)) (q (w 0x18b454940419172 0x276320868e80c7 0x2a8a020c3b70081 0x2cca07bc70712e2) (w 0x1abc5514231927a 0xea402042658eb2 0xa060968ca48083 0x80a07cc0db01f1))) (q (q (w 0x104438429b8e26 0x185c162861a8083 0x1a9c38987890406 0x157c5a642c58d3e) (w 0xb5e06182d085ab 0x207a1d6c6470d1d 0x14942ac43c19896 0x142409a844288e7)) (q (w 0x21c41d980408887 0x17402f8ae889bf 0x27c422144e78ba6 0x9dc2e84443826a) (w 0x2bc3b2427784da 0x1a322f8c35906aa 0x18f230cc2f105de 0x128e33286690946)))) (q (q (q (w 0x156230ec46b1631 0xedc43841d983b2 0x103c08b461f903e 0x263452489188c7b) (w 0x1a5619287f68c7f 0x23ea161c85b0585 0x199a355c9350a12 0x19e63c683c50cf2)) (q (w 0xe261c4838d0bd5 0x13021c6c9450301 0xb0a35cc3d707b6 0xf22057c1e7015e) (w 0x1b0619082c3852a 0x28cc41582111871 0x38c5968b408423 0x1b9e284867e8d9f))) (q (q (w 0x2dba381c9fd16a1 0x2e82311c6210c46 0x23da39ec27b04e6 0x104401e473f8bee) (w 0x1df623a865e8ecb 0x1f5a3c5c5a70b19 0x1f6a165ca7b0596 0x1f4a3c6ca7b1572)) (q (w 0x1efe2598c4b01b2 0x2f7a3efc00d1891 0x179c65347f38c9e 0x291c2858aea8fff) (w 0x21162168834902b 0xe2e1c7838b0689 0x1eda423c72307d9 0x174242dc7cd064a))))) (q (q (q (q (w 0x2f744184871884e 0x20241c2892e9117 0x202409288f691bf 0x2374071888c91d7) (w 0x5de035817691bb 0x22124bbc36f04fd 0xe7c0bb4979826a 0x27c62f08b9c82ef)) (q (w 0x280e0d981bb0f5d 0x28a61a086450ce1 0x29ee19284d50cd1 0x203254dc4ad022d) (w 0xc9460346958d2a 0x169c3374ab98bd6 0x3c3ae466f8692 0x186a575c00d0012))) (q (q (w 0x25d258cc2bd08ea 0x25d642c891111ae 0x1dd213fc06b04fd 0x9ec2f94b2d827a) (w 0x142447a4b338c1e 0x9e40b94b4d9252 0x30c2b042798746 0x1a8a5c5c6250c4e)) (q (w 0x305209bc1370272 0xe1c3fd41398692 0xcce37c8332870f 0x1fea37cc19b0ff5) (w 0x5144204ba58a16 0x2f7e1cc8c0c97bb 0x2f8e3d9800f0ced 0x2ffe0cd81a50f5d)))) (q (q (q (w 0xe5610083950881 0x1ec233bc7b30ced 0x2c324afcbff12be 0x65c4014bff8336) (w 0x2ade3ce8ab6985f 0x1f6a40ac19b1029 0x1f4a61cc1a70342 0x19da624c1a70372)) (q (w 0x212a33bc00f182a 0x3136007800d0012 0x31760d0819b0fa1 0x31743e981ad0fe1) (w 0x6940db87d2835b 0x1ec40d087ac836f 0xaa41ea41b7836e 0x10845644c5d83a2))) (q (q (w 0x4840398ae898cf 0x1ece3d98a1c98eb 0x267a5efc20117bd 0x27e44a8499f8bc2) (w 0xe5c62e4c7d809a 0x22d409a88fc98bb 0x32362128c8c98ff 0x2eba648c24b18ed)) (q (w 0x324e1fa86fb094e 0x360068009182d 0x22924d3c399134d 0x168c2f94b899712) (w 0x2c344a88800982f 0x325e0f685d2992b 0x32963f484d711cd 0x228a179c2f311c9))))))) (q (q (q (q (q (q (w 0x1112472c7d909ae 0x24c5eb444584fa 0x1efe17c87be8127 0xf4a5ebc2af17bd) (w 0x80460643d38a66 0x2e662b58b9897bf 0x14d23b6c56b0ed9 0x66c17f4c0d8396)) (q (w 0x2b560f38ad485ff 0x2d821e9c64707a5 0x9c43ef4b61873e 0x1a4e095869284e3) (w 0x1eba653c26106a9 0x2c443e94cad833a 0x20ac0ca88089623 0x2c440ca8cac995f))) (q (q (w 0x32c635c88cc995b 0x228e45184d5114d 0x32ce49285fb1239 0x32d649485fb1241) (w 0x257c3e18c2f1045 0x242c26a88ec92bf 0x22b42fd88aa91db 0x20142fd8806985f)) (q (w 0x23cc2fd88f4996f 0x32be65787e89977 0x41a65fc1951005 0x25c44e8835716ea) (w 0x2b7411a8c909983 0x122c27c4c7798ee 0x26961be89a49923 0x1ec2661cbbd07d1)))) (q (q (q (w 0x32b458887f10352 0x22bc2fc88aa8353 0x24142fc89009623 0x11c4281897a995b) (w 0x239c26a8904998b 0x228c4594cc7925a 0x332e28588fa9993 0x33363358c4f1041)) (q (w 0x247a667c1a50aa9 0x334e4968cd18bf2 0x206a66ac1ed1805 0x1d5a66bcc391892) (w 0x6f266cc75d0bf2 0x1b9a0dec85511aa 0x1e825ecc50917b2 0x323a66dc421038e))) (q (q (w 0x5045ee4c8f8396 0x52c40d819b0ff6 0x11c42818b568297 0x3a5abc50109fe) (w 0x14fc0bb8175073a 0x5de06480390076 0x18fa37cc6f91035 0x12043144bdd9846)) (q (w 0x33760e581709847 0x1d4c38889570319 0x22ea0c6c5550eb2 0xecc0094ba5974a) (w 0x6cc0d387f099bf 0x14c427e41b38df2 0x23040d388268df3 0x338e0d3874c99c3))))) (q (q (q (q (w 0x52e0d9814b0282 0x5e2671cce31081 0x17ec4614ce585d6 0x1dd2674c8c119cf) (w 0xb0a3abc7570bf6 0x9bc5ef42c3865e 0x176a4cfc99f1516 0x7b40fd81ef1516)) (q (w 0x17944da45db83e2 0x2f6e3178bda99d7 0x462344c6891951 0x14743fd4ca98396) (w 0xedc0094ced9196 0x33c617783a099df 0x33ce05f80c10c55 0x52a67ac1a716f9))) (q (q (w 0x1eea0a5c1b3028a 0x6c650187fb0362 0x280e57e83a10d1d 0x2a1c56483f90ac5) (w 0x2b92564c0050842 0x191c611416582ca 0x308e24084c895cb 0x123c3154cf782b6)) (q (w 0x12a408b42cd859a 0x265c0f88adc99f3 0x56a19dc3f50676 0xea40094cfb88fe) (w 0x295e52b8aa299fb 0x2fa41fd802b0b1d 0xf063df83c097d3 0x116c22783d302b5)))) (q (q (q (w 0x2db401181c687a7 0x175c0de41c79552 0x1efe0fc8cd4837b 0x2db61c2862f14c1) (w 0x24da3dfc1f10f7d 0x10ec2ac493795de 0x3356291855895df 0xf0a67fc43f0b95)) (q (w 0x221a1e1ca370f22 0x94266478d8f1a 0x6643d740298052 0x4d427647918346) (w 0x34064a887410f5f 0x6dc3f18c531045 0x240c0d388c2836f 0x20840d388ba98a7))) (q (q (w 0x314e62988289a07 0x1fec3ed81951035 0x1f460cf87d09a0b 0x251a53fca7f1175) (w 0x23ba4a3cc6101aa 0x16ac6264d079a06 0xc9c10383049a13 0x343603d87749a17)) (q (w 0x1f12185c0bb0615 0x1bf42214d0f8532 0x1892688c6c50887 0x2da2689c66d0afe) (w 0x1f423cfc1a70f3e 0x2c545b447d18332 0x6644114b15834e 0x34560d988bd1006)))))) (q (q (q (q (q (w 0x132451e80bb0c55 0x27d64fa817e9a2f 0x346606480e9022d 0xd268dc7890945) (w 0xcb434f403587c6 0xdd45cb8b0c9a3b 0x348633583569a3f 0xf224c4c9891189)) (q (w 0x2dd42764d238596 0x1d64357866b1a42 0x22ba5bac74f13a2 0x1fc2692c8ad0bee) (w 0x34143e887d30356 0x305e0fe8c168fa3 0x220e45a83af1105 0x163a3c5c20f0f15))) (q (q (w 0x1ec2682c3fb042e 0x20ba693c7f1035e 0x205a694c909034e 0x2d8a695c88f034e) (w 0x30543d94d2d8bc2 0x1e463c88d268f67 0x349e1ab8a830c61 0xa3c03982050519)) (q (w 0x15dc1e48183060a 0x1a2a697c7111302 0xea443f4d318562 0x205a69ac8c71a67) (w 0x2f8a1e0cc4b0782 0x4a322c8430c8a 0xa0c00948438542 0x266095809897c7)))) (q (q (q (w 0x4a4fcc9f90981 0x27540834d37851a 0x5fc4a88b4a9a73 0x34ee1d380409697) (w 0x10841b5899715b9 0xedc4164d3d87ea 0x34f62118d3c9a7f 0x5ca014c0290675)) (q (w 0x2fec2784d4180d2 0x20b41db887e97f7 0x3516178834a9a87 0x2a3a6a3c707186d) (w 0x2aba1c6c123071a 0x19445b84aaf8396 0x9f40bc4d4987d2 0x352e091818084fb))) (q (q (w 0x1cca6a6c48d099d 0x17945d04d4f8c9a 0xa04364817e9aa3 0x424054817e9aa7) (w 0x69c6a140a981a6 0x27c0bd40d39a6a 0x355629d8558813f 0x303440581991a85)) (q (w 0x34cc46380d3120e 0x111413d817a81a7 0x68c6a144458bea 0x34cc46380d30f96) (w 0x1fac0cf8d3e81a7 0x21fc69988c701a6 0x1a409e817281a7 0x34fe27185509a67))))) (q (q (q (q (w 0xdfa6a1c0910eb5 0x6743ed437f8446 0x356651084ea9aaf 0xaf46adc1230d9d) (w 0x357e15e86ce9abb 0xe1e09a8125070d 0x1a3a6b0c47509e1 0x358e327867105de)) (q (w 0x1502188c3110981 0x1d042784a5794ae 0x2b9c13787de8e83 0x21aa137c67105de) (w 0x95412b8005011a 0xd241a087de84ab 0xaf409a86ce90d7 0x359e4eb8b409acb))) (q (q (w 0xd626b4c08d0025 0x1e32134c26904c2 0x140c275478d8596 0x35b60e985589ad7) (w 0x11a429b4d6f8a76 0x221a6b9c1d91ae3 0x119c2d44d7599be 0x2a4c25384c48b53)) (q (w 0x35e632682b09aef 0x263a620c5ef1881 0x24e26bdc1350e82 0x11d42764d4f9a9e) (w 0x35fe502868e9afb 0x4c2b18b8f19cd 0x154c44f874f1982 0x1fec45e838f070e)))) (q (q (q (w 0x206c5be88c11176 0xe1e1b788790cea 0x19c05385fb1069 0x5845b4801700ea) (w 0x229c5a5887b02c6 0x200c41187c31486 0x21341c588ef1202 0x274435f89c10aa6)) (q (w 0x1c1c384870f1286 0xdbc43c8387078a 0x115c49c83d10c9a 0x353c22f845b08a2) (w 0x1824342866c814f 0x2df45e8834482c3 0x5841b780a7073e 0x29e22d845f10f2))) (q (q (w 0x29c18d8c271271 0x229c4098802814f 0x35e449c4161917a 0x2aca1c3c45716c6) (w 0xe2e22b89390a7e 0x29e5e080a7070d 0x19c21c3cb4b1149 0xe1a342c64f05de)) (q (w 0xac45ce4387992a 0x1d644c0864f070e 0x13241e042b18aa6 0x27c4453438781a2) (w 0x251c2fd83751206 0x200c44787e31486 0xe1c15888bd1202 0x19c42528341066a)))))))) (q (q (q (q (q (q (q (w 0x1a141c58d7f0d1e 0x8043278bab1272 0x116c43c8457014e 0x34c2053cd4f08be) (w 0x29e05385031766 0x29a158c5fb1205 0x67c4f7433599de 0x67c4a3438781aa)) (q (w 0x106439582448717 0x974027842d0833 0xd6c1ab87af09e2 0x1e143c186af1706) (w 0x2bb212ec1350c36 0x2c9430f4685833e 0x22e41d28d3a8c3f 0x119c577461f8c3e))) (q (q (w 0x21ee28485508e57 0x1024a3c025022d 0x3514339404196ca 0xb7435049ef8cda) (w 0x290e28584ee93e3 0x1106100864f0881 0x1d9a299c53308c1 0x73c3954767845a)) (q (w 0x18841b384fc8e57 0x13d4060849286cf 0x16e427744f5894a 0x19842a045b98d02) (w 0x15dc0718b51187e 0x1d0c3c089f70e92 0x2cac1ac462188ea 0x1c7a198c37d0662)))) (q (q (q (w 0x290a3a1c4d109a6 0x1d5444e4a438256 0x25be317896e9567 0x5413182e514d5) (w 0xf2405481090456 0x347200ac1830216 0xf1c1e28291052a 0x13e452884fc8153)) (q (w 0x42e0cc88128213 0x227a00ac0150789 0x1ada115c8b3064a 0x98e44c882d01a6) (w 0xb9647b8135115d 0xd52528cc391179 0x1e6637e8a0b0f32 0x16c60fe85ef0b61))) (q (q (w 0x30ca4d2c9d71349 0x13c2535cc3f13da 0x1b1437d8a2108e2 0x34447c8951026a) (w 0x2afc59e84131a7a 0xebc458808901a6 0x2fea577c3b7105a 0x2472592c951026a)) (q (w 0x24aa577caef0bf2 0x2bbe5778b2b88be 0x12fc260849d08f9 0x2e7632684b0893b) (w 0x1fac483872b1475 0xc9426e84d5078a 0x231e46380d3069e 0x34407184cd11d1))))) (q (q (q (q (w 0xfc41d9889903d2 0x23e42fc887f123a 0x14ec29f8531120e 0x34c51d83771266) (w 0x140c4588cef105a 0x2eae59e88e883d3 0x34c4a8898501a2 0xa25d9ccef105a)) (q (w 0x2f061fa8abf0d96 0x23a45a08c7504c5 0x2ecc47c84211782 0x24744a183b31132) (w 0x17e4383887f124a 0x34c0f483c70bee 0x7a64588cef105a 0x11c41f589f902fd))) (q (q (w 0x13fc27c844d0242 0x10842fb892484c7 0x226407182631783 0x33bc41680d30766) (w 0x1e825fdc1e90026 0x234048875b1782 0x2f060f48bfb10fe 0x1e8455f86cb1a85)) (q (w 0x249448e842107ea 0x23a42fb85f910fe 0x2dc25e0c1e91782 0x24c462187f30d66) (w 0xc8c1928a3b0fd6 0x30dc1e483c71266 0x22645d989430e0e 0x21fc492891d0766)))) (q (q (q (w 0x22c406985f70bf2 0x7a60f48bc111f2 0x23e248ec37103e9 0x20b40908135167e) (w 0x2edc4834a3b99de 0x34c210845d04c6 0x2bbc47480e30112 0x33bc41683b31132)) (q (w 0x2dc60678b9c84c7 0x24c449984711016 0x1304281850b05ea 0x154c4b28a7b0a2a) (w 0x1134483897f07d6 0x38c04480d308ba 0xecc44c8aef11d2 0x25fa5ceccef105a))) (q (q (w 0x24c4499880b16e2 0x29ec28a8a4305ea 0x38c069854b12ca 0x250c3a786c712ae) (w 0x33bc4168b690a06 0x241a521c6c51442 0x13c42388a4308ba 0x98c47c8b9d0826)) (q (w 0x28844ab89f70e9e 0x2d0436286c71286 0x2bbc04488e91476 0x22642fb8605124a) (w 0xa6443f87cb0766 0x33bc41680d303d2 0x98e59581e99162 0xc6c1928c091261)))))) (q (q (q (q (q (w 0x3440718baa924b 0x290c4928a3e9487 0x33bc41680d31966 0x167c251893095df) (w 0x1b442c487870b22 0xf141828371040a 0x1aa438389251866 0x60c363894312ae)) (q (w 0x34c42e89131486 0xa446598cef105a 0xdac4958aef052a 0x34c49283c88b13) (w 0xfac24e88e88da3 0xc14102858f15ba 0x4b41da8731124a 0x279c4fe8bb302fe))) (q (q (w 0x34c42e88d91286 0x1e1e677882d1486 0xdc437a8d530d3d 0x249456a83c50606) (w 0x1c1c36086d10522 0x1d46598a430f0e 0x244c46c858900ee 0x33bc41680d310ba)) (q (w 0xecc44c836b1256 0x1f2c0f488b10026 0x115c0af458984c6 0x48c210880b0f0f) (w 0x263c0c088f90242 0x250c677882d01a6 0x21143d7480b8e0e 0xfa423f88f9164a)))) (q (q (q (w 0x133426483ef08e2 0x290c4748563096e 0x34444c80e301b6 0x28ec43f817f0766) (w 0x202c039807700ea 0x2174383894313a2 0x16d4677882d01a6 0x109412785d29017)) (q (w 0xfa43a3875b108b 0xd8425b84cd07de 0x290c47487eb0ac6 0x5fc5a080d101aa) (w 0x2264677882d01a6 0xcac6284a438766 0x1d1c34c87eb0716 0x23641fb875b014a))) (q (q (w 0x20b4069885d1226 0x1824339432b99de 0xbd42e985cb10d6 0x231c22d84471262) (w 0xcac47480e3097e 0x12dc5c783e9108a 0x22641dd8cef105a 0x290c36389f70766)) (q (w 0xa3217ac3eb1476 0x15fc368828f1816 0xecc44c85630b0a 0xcac22b82f48657) (w 0x23a4463893085eb 0x2c4c49984c5066a 0x13c4483847112ca 0x113447c845b0826))))) (q (q (q (q (w 0x1d3c17a8585950e 0x290c36289431442 0x21fc1d988990d82 0x20b4069807700ea) (w 0x28ec40583bb19de 0x33bc2c2882c85eb 0xecc44c8a3b0776 0x8fc1bb8c868b0b)) (q (w 0x111c19a85d31266 0x38c25f88c71262 0x226436389f70776 0x161419583eb0766) (w 0x1b1451089430e9e 0x33bc4168a3b0302 0x34b449946d181a6 0xc8c1c58c3306de))) (q (q (w 0x1d6c1f487470fd6 0x1b4447483f707de 0x161419584b7108a 0x288440583b31132) (w 0x6044a1874f0d8a 0x24ac13187cb05ea 0x22c42c48a3b03d2 0x4c0698cef105a)) (q (w 0x178422485d085eb 0x30142d58d488657 0x158c3398671171e 0xc6c19289251262) (w 0x32f419589331866 0x4c1d982891132 0x1f2c2c4880b05ea 0x24ac45880d304c6)))) (q (q (q (w 0x178c53140d383d2 0xd441e241e98992 0x98e11182290602 0x2a4a069c0d31a69) (w 0x115c49c8a05031e 0xcae21084e685eb 0x2e421a8c0b91421 0x83414644e78396)) (q (w 0x108449e40818102 0x28fa2c2c073041b 0x5c22c4c32301aa 0x28404f41418282) (w 0x38c4fc86b6813f 0x13fc53c85008b57 0x1b460cf8a508a03 0x1d6e66b87e31046))) (q (q (w 0x1f2e1e389cb0dcd 0x21f23f5c43b1ad9 0x3294482480b8766 0x125e253849690bb) (w 0x21ae46288df078d 0x4a43ec88b1045 0x10d42264899848e 0x22c64d28b0c886b)) (q (w 0x1b9a153c2a70025 0xd5c373c7af0c26 0x1b1437e8a211416 0x231e284898f026a) (w 0xd9225cc4710971 0x255c53d43658a5a 0x16b62d6863491b3 0x18d61f2864d1afd))))))) (q (q (q (q (q (w 0x1552474c4d50aa1 0x11fc4b048f989aa 0x244009490787ca 0x191c2428628924b) (w 0x24c637c8d149257 0xf52381c4710e05 0x1eea4b2c2ad0686 0x1e443fd881b032e)) (q (w 0x269632086248f23 0x1b4219ac2af0669 0x75c4b246d1820a 0x1666296859883af) (w 0x2020dfc1bf1a65 0x67c2c440818546 0x1b7e0f286de8b13 0xe324b2c0c30991))) (q (q (w 0x15a43b3438d8332 0x1d9e1f2897e8ad3 0x224b2c0bb12c9 0x12f2004c343067a) (w 0x13542ab49cb972a 0x28ee54a88169423 0xf14521c9c311d1 0x24fa528c81b1046)) (q (w 0x4ac4014a79927a 0x2bbe23a8d00952b 0x3042592c47514ed 0x27643fc45d78bae) (w 0x13a4281851d09fe 0xc2e18586289657 0x1f8a5b8c6431a25 0x20ba0d6c1ad197e)))) (q (q (q (w 0x1ed25c8c8231a7e 0x215c27645a38b46 0xddc68889908f6b 0x564029817a90af) (w 0x9e40ba405382ba 0x94e593825284f3 0x18aa593ca8502b9 0x23225cac48f059e)) (q (w 0x28ec4174b9d9a52 0x8ae11588849757 0x225c46283251259 0x27413d8b009767) (w 0x2ede1928c3284f7 0x22d25e0c1df0239 0xe1651b87f9070a 0x5d251bc6490f45))) (q (q (w 0xddc1b4405380a6 0x56c4ef8aa486d3 0x9c42e94aa58842 0x27541ad42718b96) (w 0x2fee23a82bd09e2 0x27ce18389f30981 0x301646285f91181 0x24bc605c5f91241)) (q (w 0xddc15e89329823 0x209a499c35906b6 0x4a61cc89301c6 0x33bc3ad4c75970e) (w 0x22f40d787c2990f 0x21e20d7c1b11006 0x7c431541b18752 0x132427e8a170172))))) (q (q (q (w 0x324424586f7084e 0x30405f89ae992b 0xb8c133869e9967 0xf1c1e282290d02) (w 0x12c12d86de997f 0x3482025c35706aa 0x2dda660c7f106ea 0x1d6a673c29f0546)) (q (w 0x3240a04d118752 0x344e22d82108283 0x2a8a68ec4a502b5 0xdf4335810713aa) (w 0x207c5b284751032 0x140c68e87f10df6 0x205c21d85231042 0x20c466f8d13105a))) (w 0x1078a6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,869296444452053127),(6,98967590600871),(7,98967590600851),(8,657604719695413264),(9,174),(10,239478555724302879372056982676053456799775627191435274),(14,309521584070535900715876286496),(17,121510196502728),(19,156547503123621811077211596800598703620128),(20,127008022585482),(23,128106460790951),(26,1008927827197239452),(32,14362787926),(34,133605092827283),(37,6368939089060312379133258705018920),(38,12618090910408166268950),(41,4462669911486872350414054800654482),(45,284753715345052483775252078606),(46,129207784038539),(49,1139543212648267893),(54,41875225666782005104206695762565955729),(56,435806883542358030672054009992),(60,19948530483311984024567814),(64,788223404620783751),(65,9799082127),(66,819742553087795254),(67,12618090910408166268998),(69,34760011924705551143452694),(71,136355885326525),(73,96217066496030),(74,851282596369686674),(76,27808651491857247890653213),(77,1135044011469906035),(78,1139547611231649980),(79,8117414166479464726673),(83,1139547611097202846),(84,7870367244415686452791706793541649),(85,64383048328715367900954771),(87,282270278373146871828672757766),(89,8117414157133615882380),(99,13651113095330942828587),(105,16241868914),(114,1121528813870399703),(118,716156463526002742),(121,133605361377481),(122,139104932528309),(123,11843327642267988451354),(124,117570471175457090184601610),(125,127008022913159),(127,963870386419859607),(128,9335146994218279608473),(131,8523409193479429144606),(132,66499000698567076326113426),(133,11806208973589243486237),(138,74962367014719950362837190),(155,122407096840672632358789126),(156,9187500967539676381337),(159,116009685147786),(160,56826413324833400894414988),(164,309514329630174497402702397472),(165,58035339135439730027274273),(167,1094503917571063974),(172,981886983952629915),(173,1843412),(175,986399382491603098),(176,792349332072929274772731658272),(178,76473561115163589048770715),(179,139102986346675),(187,626446022704158281875865084041),(195,15101239470),(196,9298240006267967594700),(197,6678437513345541177480),(198,36574175444400737622622240),(199,134705946779861),(212,711654513233231905),(214,8264852999535111446559),(215,1008911880117420065),(216,1008902534402801697),(217,864778000343506977),(219,1008893188151312417),(222,579393721486876025016562384936),(223,8117283551094550700171),(225,10552235715936553009183),(226,7896075758342134489233),(227,623996742166846378499186073800),(228,136904701657289),(235,869298093518168209),(236,123709823328401),(244,72846451587902580582596758),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(257,194620672491619),(261,1324114368224616454),(262,129207314751630),(264,133606770196510),(266,9150422813659485626426),(268,1062978718233125003),(269,819750800968704134),(270,1035927981128999046),(271,1035927981531652230),(277,9150449853955188408377),(279,931039717331005828323848421448),(280,8855446083206707806350),(290,1342130966025822218),(292,6715331001493094449206),(293,136355549880488),(294,1117015863091470423),(296,1589803657770450970),(297,56221766037669437796352171),(298,8634112172070593200299),(299,1053944578930204810),(302,284758249185828961997027688479),(305,6491138615640113003696900110884896),(306,13023919262985399754778),(308,1414190210337841178),(311,136905573769387),(312,1058470170803470504),(315,129206173704365),(316,5111711971772808855189187672096916),(317,1139547611231649965),(318,71636972226331059042861204),(319,71333560125763489681875089),(320,117570471193471488694116358),(333,213862125977699),(339,12953460881),(343,139104932995265),(344,128657893679200),(346,8855301946026721869968),(351,63475320946320323218677814),(352,11289920813158069854226),(353,11806461178465904492561),(354,4125806661722910743014263376384913609589063714),(355,5829855740962542395422),(357,1116992773347090489),(358,1094498968694874259),(360,837769598330101906),(361,1089973376620331187),(362,9335174031210683621558),(363,950361788171845811),(367,990463861641951598581708914770),(368,1139543212648112304),(369,114859759342597481028821024),(370,8855419042361449373723),(377,8634085150470546735193),(378,139104396075227),(383,4612122900030191558685),(388,12416606363),(389,9003105598140916899991),(390,74960116147105199498666038),(391,9335151511563212128460),(392,1670883296013762582),(393,4464634540575601393696),(394,1139544312226996437),(395,76171292834334579537576138),(396,1094503917571096746),(405,129207784661131),(408,7708093146764150929878369727389722),(409,2434136759790973803798492227059736),(410,16980582641),(411,869296444452053046),(412,76473745650166570851860680),(413,127008022544518),(415,963853886832238615),(418,1008905284121591904),(422,1116998273120780461),(424,120960977133715),(431,12618009843415447429145),(432,14429634695),(433,15705358563),(434,1139543761330290893),(435,9039999091788108751027),(436,37782916774043986778521632),(437,16242262243),(447,1012672734756945604285275889698),(450,1135009371148263485),(451,2398324453952576544793),(452,6973711533059362496566),(453,2398346975798534291481),(454,19647221500728248306376718),(456,14429634643),(458,9335151511563211907253),(470,1139544311153205436),(474,123615100291544634567647238),(479,11806479223652350337056),(480,963870386419859479),(481,623968930305139101836910133274),(485,1139547611365736648),(487,12618482751613226860566),(488,9335174027361318961352),(489,139104530284769),(495,127007150432391),(496,14794739153262386675778),(502,1468229558448218118),(515,15532626932808100134920),(517,128107534688406),(522,12618482721376321060879),(524,3911052058432744284170),(533,103375185313602399407587400),(538,13758939278),(539,122407096840658888262115334),(541,123709890822301),(544,9335174029561348718773),(545,1032515439619671655611281924127),(546,623994324093756131316914692244),(560,16175079636),(561,37782510941152621719928854),(562,29319808829428677921341469),(569,139103322202272),(573,12470404365078758055954),(574,12470512453668838203410),(587,1103514964244193426),(590,846853145309220564801958363154),(593,931043344219167655751412285492),(603,132506923581645),(604,1540347076943732806),(611,968389381894381715),(615,127008023134358),(623,14362820694),(627,7416298266895443984529),(634,121510397894811),(640,76170591763467142023053466),(650,37782510941167465194053654),(656,16711614581),(657,123709890977992),(663,121510733349021),(665,139104395993309),(666,123705796829329),(667,139103322218696),(668,1139547609218121885),(671,139103053611165),(672,111829918476942290041921591),(674,3514711),(675,1139544312227045589),(683,36574286124867380446691360),(686,15906717873),(688,837771247731761298),(689,16242229475),(690,1080959577744744497),(692,277330306866150144393750085666),(697,1044962120431968425),(699,3547447),(705,130305752514731),(706,129207314751503),(708,2398324453952106733582),(714,2454431560583041301546289728946210),(715,1094495670428213395),(716,9335169527061702992077),(718,16712106185),(720,626464157735231702525732356240),(721,1085494518957334697),(724,139104395993248),(725,26297162157928485549760526),(726,136902687924377),(728,9335169526511208628397),(732,940939006552453628518105317402),(743,127558852329607),(747,37783101309056310470508573),(748,37783396492999085485949016),(749,74962367019223544285446278),(751,13429734148749316948012),(753,1085496717511073962),(757,819754099772031030),(760,52174511276858908223245567086349860904),(761,9298244509318241452204),(766,123616834470152191827386402),(771,75264524669136513130922184),(778,13651113095330339184727),(780,139104060121269),(782,9335137998562219237521),(783,14362001441),(784,859166961513258265664530341919),(785,1121529912039489715),(792,14020088512500852293692),(793,224307486441571),(794,1139547609620979900),(797,13724918087124272185396),(798,905311496300576916),(799,16108044518),(802,616567590146571189319584022696),(810,9150688575525389566132),(811,1135030266030686301),(812,76171514204273412018962632),(815,12765709898993713274909),(817,1058472916629209118),(821,711654509138894875),(823,1121530463137374361),(827,8966099522201434030248),(828,8357145076113027251948350610014240),(833,139103321694361),(834,10551929459065653248025),(835,134706416558269),(836,9335137990317962666160),(841,29319808829438023770046493),(842,9150404801458388541468),(843,9003002017000365203609),(844,14351864145614343323654),(845,14499438098204019736582),(846,837756402579759239),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,9298276025712023183453),(854,235851754471456),(855,3547451),(856,37782916774058281973399612),(857,136904701190297),(858,120410617364573),(859,10551929453568162258958),(860,188022327369750),(861,3514649),(862,3547417),(863,3416349),(864,11806208971389213605905),(865,12215115830),(868,3514655),(869,111063963394187),(870,14499591230488700059682),(871,26296202859679909463449626),(872,1008911871862104089),(873,14499591248083033849922),(874,217710819360870),(875,1585335794821455960),(876,3186983),(877,235851754438688),(879,32040223802813787805122570),(881,3350827),(882,277328793864097631546246447120),(883,517286689366230118061172669833153459150879),(884,282280554095039643588122443794),(886,1139544860908855453),(887,1544788004408139807),(889,3121439),(891,14430126215),(892,1139531116342124698),(893,15503909074),(894,3416379),(897,15237960912789815353375),(898,80273610948675),(902,12214255646),(904,3547457),(905,3187043),(906,14315123807345938333762),(907,215511796105318),(908,14647165200672710262850),(909,124807925784691),(910,14942313105852063088706),(911,15052993570294320398402),(912,3219811),(915,3252579),(916,1139543208487010334),(917,132506251927705),(918,3187027),(919,3318099),(921,136905574195431),(923,284755528881373903497283764246),(924,34760233285634986286137366),(926,1121528813870096557),(927,131956025942106),(928,1292583126337929242),(929,123314123386405015691821122),(930,14228717713),(931,118211795427475),(934,711649014735487006),(938,1139543212648267957),(939,1053968766440915078),(941,1008911880251703329),(942,1080944184179867760),(943,702641815480746012),(946,1049431081818857606),(947,1646737),(949,1121529913046376658),(950,277331515939561726010775109666),(951,14905473674646081077292),(953,1116972981198831736),(954,1053922586415644778),(955,3579060201952221806617),(956,1843405),(957,16108044462),(958,104576695600647841765384221),(959,3416435),(960,3449203),(963,1085487920276807834),(965,1121523314097250473),(966,1116998272919207993),(968,864778000343892001),(969,11585118278274758623261),(972,126035128903319903525101618),(973,127008022683795),(975,29319845736432572427624479),(976,120960977551507),(977,1139544860908757149),(978,100059853537310),(981,1418702609883824188),(983,12765561280206010277919),(985,9335174031206992150696),(986,27808651527870649867649038),(991,9298240006262598221958),(997,309520072249192106574746091552),(1000,864778000343957537),(1007,98967590625448),(1013,123708481183889),(1017,139104932503705),(1018,309521584070535900715809177632),(1023,139103993176234),(1029,16107626608),(1033,11806208973589243494429),(1034,29319808829440772280672285),(1049,7121294492848293650486),(1050,32039338462675541940060166),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1057,16174686381),(1058,129207784300683),(1059,1765467133854670854),(1061,981864992377716826),(1063,1008886590141939808),(1065,139104933011625),(1067,601676641603635984366515249166),(1069,9150404794861318774800),(1070,8855446079355061403737),(1071,11585118263981107462170),(1073,4464634531228745654297),(1075,1134987379708313724),(1077,792357796324581029851909455904),(1080,1062978719373934731),(1081,601707171482019217629267410998),(1082,1008893187613794337),(1083,544755278406032920444406988938),(1084,1008911880251637793),(1085,12987070831177367224352),(1086,9298167939323516395550),(1088,127007821758663),(1089,16912449594),(1093,9298140884736309698590),(1100,15772000427),(1105,8265105217604838694970),(1112,37781108803955435071840278),(1123,2535585955985303143781221217329166),(1132,127243907094933251748798519),(1134,8043744286519219970071),(1135,9298239962829606625341),(1138,7896044216647773003834),(1140,12987052816778924843040),(1141,8855419025868774957083),(1142,9298167937122211668057),(1148,1585333595798167584),(1155,1139531116678127770),(1166,1000285777286429109445917474850),(1170,1171591),(1173,1139544311086096562),(1176,626465367804920604102992543777),(1177,777502515926371432365142917146),(1179,8966158071747718054092),(1180,1974484),(1181,120960977551387),(1182,13557637262),(1183,15906537672),(1184,16108011694),(1185,3383583),(1186,2629919),(1187,5903647235703502340231),(1188,9150621011629736509529),(1189,32947139632030936394186758),(1190,1445722007819452472),(1191,9150666047626010296409),(1192,10551947470165694996502),(1193,5801383230797183359292692140400662),(1194,1292568830941724704),(1195,3449209),(1196,3088705),(1197,8264979067335235330075),(1198,1094503917638443206),(1199,1008893188419747873),(1200,1139531116342476954),(1201,4464634536726706454560),(1202,14429872275),(1203,8486484160886587252763),(1204,2892063),(1205,1135044011537268957),(1206,3088695),(1207,37783396492986989851140125),(1208,3383611),(1209,132506990280809),(1210,594245071879327059109264850984),(1211,8707655931444491026493),(1212,6863008500583537827867),(1213,129207382008018),(1214,616564261504849560192244039702),(1215,1736849),(1216,3547423),(1217,313091682872998208164800610350533086134406),(1218,86441553801713007995387935),(1219,708131022280062442320593084447),(1220,8855301932278463569979),(1221,118210788794503),(1222,16108011627),(1223,10551947470165694996494),(1224,86441775180659589822799886),(1225,1139539913106628796),(1226,896295497529737232),(1227,118210788909194),(1228,11437526296992653131814),(1229,11806479192865622130736),(1230,1135043461982617785),(1231,626472622208528154501192302766),(1232,14430052502),(1233,10551974489564368805902),(1234,1139547611231699154),(1235,1139544861915488429),(1236,2629947),(1237,1445688469694595114),(1238,309514328670813196232205615135),(1239,1139547611231568050),(1240,1139543212648317130),(1241,19647258394216945615552526),(1242,9150670557827942441133),(1243,1589839395187032124),(1244,1581086),(1245,7121262966551994310710),(1246,720660062952030265),(1247,13688047119174080364604),(1248,3514721),(1249,2892097),(1250,176478126571552),(1251,3579082717203458818077),(1252,157786428899360),(1253,42041297796418856933272514776873041942),(1254,9335169527061367455956),(1255,11584848044704326213661),(1256,3383643),(1257,2892123),(1258,2842939),(1259,2580767),(1260,707150362641645626),(1261,37783211917454912755327005),(1262,8265136760946588352608),(1263,15101305051),(1264,16980386013),(1265,16980385952),(1266,19647258443765338347929626),(1267,3383607),(1268,36574286156372784414244886),(1269,36574286084320138514333728),(1270,2629943),(1271,9187523489386238115992),(1272,2312442301262406305528384630046738),(1273,26297162157928486757777430),(1274,16926990787607296603275286),(1275,3449175),(1276,1292580927314640918),(1277,26599578080260235488083990),(1278,3383639),(1279,3088727),(1280,2547999),(1281,76473561092630749182853276),(1282,139103053766856),(1283,9150593984536427307062),(1284,2892119),(1285,3416445),(1286,9187347831406638301320),(1287,9150593972441799458873),(1288,36574286124867380379582496),(1289,139104933011640),(1290,29319845722916825407553568),(1291,98416425255046),(1292,2580791),(1293,18136064257745605194104854),(1294,1139547611231699122),(1295,1094504467595583658),(1296,3416411),(1297,2842967),(1298,138553565610096),(1299,139104933011688),(1300,136905506594969),(1301,120410080870554),(1302,1085494517078286505),(1303,940931153109499728499986358304),(1304,120960977617035),(1305,131957100101662),(1306,8486484121853924925523),(1307,1139544311152943261),(1308,8486340029205837258813),(1309,7084369466306188484638),(1310,8966135548799832473746),(1311,19647110820264355939139598),(1312,1094498968963571890),(1313,11843354684208932642848),(1314,1058470171004756141),(1315,86441553801710807428620317),(1316,16108044391),(1317,8486340030308973068315),(1318,73450582456316567458594962),(1319,1085466478122352670),(1320,37222278495847171376844260680000602142),(1321,138554573168812),(1322,131956429463696),(1323,287236849089221411937397956634),(1324,1053962172860842122),(1325,3383667),(1326,3039553),(1327,5050916748228279694518374927663136),(1328,37783211921949166198521888),(1329,986406530055766216),(1330,2332704912893443004169322554933270),(1331,3039543),(1332,118211057139847),(1333,309519768837001462063827255318),(1334,1693488165703065656),(1335,8523413684433464967302),(1336,9298275992726473170974),(1337,9150639008432972570679),(1338,1035945575596540038),(1339,13651153631026661179442),(1340,130306356625550),(1341,113643491624268673533354039),(1342,1445688469694529562),(1343,8043645190835213647905),(1344,16174973132),(1345,3121467),(1346,129207784136843),(1347,129207314727054),(1348,11806461178466844147744),(1349,1139543212648317098),(1350,1666466560019808306),(1351,11806208973588706598929),(1352,139102985822269),(1353,1139544862318485724),(1354,8264843959346414444571),(1355,13651108582383788974135),(1356,1139531116342493384),(1357,8154420235271450837128),(1358,284744042757759830836367278102),(1359,139100838338653),(1360,139104060407989),(1361,11585073225236054728730),(1362,133606435201243),(1363,1103514963975757970),(1364,133605831188693),(1365,1044962122311188519),(1366,9335169526511208620205),(1367,6789108968389319221393),(1368,129207314825370),(1369,72846451592388036992663606),(1370,133605831123122),(1371,15200680128819680215100),(1372,74960116241692341310070841),(1373,12886204480),(1374,1094495120404332698),(1375,127008023068814),(1376,118211728736455),(1377,7084252354570109820987),(1378,12885426206),(1379,120410617782426),(1380,73148683042790293212610695),(1381,121510196510920),(1382,1135044011537268948),(1383,1121530463137849543),(1384,1121530463741853896),(1385,3039579),(1386,2028404386284037923462673126735878),(1387,133605092409491),(1388,157786428866592),(1389,9335137998015349260457),(1390,127008761372838),(1391,133605361377430),(1392,123315045737123898500644930),(1393,133606837903575),(1394,1139544310817661106),(1395,16712106153),(1396,120410080493710),(1397,1080962878159519856),(1398,10551929440923711389721),(1399,284754017687187866718277197846),(1400,27808651491856696322809878),(1401,1418651476888338446),(1402,309504657042854804172140847118),(1403,15503794342),(1404,1099011915513651410),(1405,1292566082363932698),(1406,139104597278893),(1407,26296202859679909463449614),(1408,1139547611231781084),(1409,11806479192865420607517),(1410,188572754444320),(1411,3579064714900315308054),(1412,9297978704020017471542),(1413,3579064684661128249358),(1414,10551803340134145040406),(1415,8523413693779313803398),(1416,131956831895610),(1417,12765709902292852490266),(1418,240188176272918688670088126495),(1419,129207784661162),(1420,111829881506892948957519927),(1421,900821639964467334),(1422,1121529914053157077),(1423,14020646993489933729852),(1424,139103993348301),(1425,544759813427198308464242081834),(1426,111830250545370408986271794),(1427,71032730812567764683939986),(1428,12654984380961251581974),(1429,542278794823679445675146977338),(1430,70728027219221609805037674),(1431,16926990841650492131721238),(1432,129204025663563),(1433,9298244509318241558704),(1434,26599578134303431016497166),(1435,3579064684661128249366),(1436,26599578080272879938953242),(1437,11437499272096421175334),(1438,15503909014),(1439,129207314366606),(1440,10551929453568162258970),(1441,8855477610053501239440),(1442,9335146996416699236506),(1443,1121528813870399654),(1444,15101304989),(1445,86445058993852977741291542),(1446,9298212975316300472413),(1447,129207784546474),(1448,12617969311018801094687),(1449,136905573720217),(1450,111063963197575),(1451,542278793642921171429886263318),(1452,7084252339176946802713),(1453,136904701657257),(1454,8855274911783164182555),(1455,127008761045127),(1456,1139543208688459933),(1457,139104060244156),(1458,187),(1459,1711502556964552764),(1460,12765561280205473407007),(1461,1058466873409683661),(1462,309521584070553915114117136413),(1463,1121530463943147702),(1464,9187573050424696651975),(1465,837768498281513018),(1466,7160294778276284340555670570369083),(1467,810742502202261534),(1468,11437373169657520209951),(1469,1058466323049701515),(1470,864790096045736000),(1471,1094503917638443174),(1472,995415378779332754),(1473,3514715),(1474,1666456664415027250),(1475,1139539913509036205),(1476,8265123232005697019962),(1477,9003105606937009922230),(1478,968389932053233811),(1479,1085496717980590253),(1480,871584749322576784880501506073),(1481,1292583676697788442),(1482,1094498968694907027),(1483,1292568831210225696),(1484,277331515939597768003812868140),(1485,13651113095330674655303),(1486,9150593972440189042721),(1487,1558357077675171922),(1488,1121528814205984944),(1489,1837524727892598790),(1490,8043645193034236928064),(1491,128658296782878),(1492,53199119357155448965939336),(1493,9150449851754554531870),(1494,139104932921525),(1495,1089990971021230278),(1496,1089998118048161993),(1497,9150666030035837517881),(1498,1085494518957662409),(1499,96718677800160054364004384),(1500,14430126103),(1501,1121523315976626377),(1502,127008023060630),(1503,132506990485680),(1504,4543735175809477337035644383395976),(1505,127008022667399),(1506,76171477315286115515269330),(1507,1094504467595583690),(1508,1139544311555875029),(1509,1044962121573015718),(1510,1139544311555596466),(1511,3121495),(1512,3579082717203525992480),(1513,1139544862318485692),(1514,1085496717980950733),(1515,1139543762806513837),(1516,37783211944481459865616416),(1517,309521584070576447957808676896),(1518,1080990369574109323),(1519,9335169527061702738093),(1520,1819510327235371014),(1521,1450155),(1522,1121523315976298665),(1523,127008761258150),(1524,127008761372807),(1525,3579082699059637731350),(1526,1396214294534086678),(1527,1139531666299461789),(1528,1139545409590984885),(1529,8929215044004330766538),(1530,123709823656093),(1531,96718677800186443045756969),(1532,133055538454729),(1533,284753715308100463677694885914),(1534,12953501750),(1535,10551974491763392094230),(1536,1581110),(1537,9298240006267967209642),(1538,131956831944768),(1539,1116991675178483832),(1540,136905372786872),(1541,138553901154417),(1542,123705595469969),(1543,4612172460519632371744),(1544,138554573111420),(1545,75264524642109965081100456),(1546,124806650757288),(1547,9298244509318174343337),(1548,9298280542513911357651),(1549,9150404784419448447030),(1550,1099011914909573335),(1551,133605361377415),(1552,1121528814004502732),(1553,133605092925590),(1554,9335169527061367193780),(1555,139104932765880),(1556,9298240006267967250602),(1557,9298280542513911357661),(1558,1139539913106604205),(1559,128658297012282),(1560,136904768495769),(1561,11806479192865622130720),(1562,120406858768467),(1563,11806479192865622065184),(1564,8486322015906839584791),(1565,1139539913509396685),(1566,1040418382992457758),(1567,11437499272096421175318),(1568,1139543211641249949),(1569,1139539913106366621),(1570,10671554584),(1571,1053941280395296874),(1572,711652310518341665),(1573,963870386016215063),(1574,981883686357368922),(1575,981870484633411611),(1576,960671696029296940649682370594),(1577,8634085138376321482785),(1578,3039519),(1579,9335174031210750632136),(1580,11437373169657520111647),(1581,5050916748228279694518374927654944),(1582,869295894763380881),(1583,11843201538727830872090),(1584,11806208974138932191257),(1585,94911671576630870917136428),(1586,14832795848),(1587,8670987648568281907338),(1588,120410079993883),(1589,16712007737),(1590,1139544862318100653),(1591,968367938397724810),(1592,131956428595296),(1593,131957100642400),(1594,139103993348269),(1595,1117024664487215319),(1596,56826044448500371395133588),(1597,129206845006024),(1598,284753715345052498618726211606),(1599,9298140900131283918875),(1600,122408351372412926619615298),(1601,11584893080700599877643),(1602,1139547611030405333),(1603,123158188458017),(1604,1324114368224616471),(1605,123617129618052973334986786),(1606,129205905006731),(1607,56825306493165181198278795),(1608,1094495670428688586),(1609,1103514965116666071),(1610,1094503916833038551),(1611,8670987639219748421766),(1612,1585335794821455904),(1613,129207382007955),(1614,132505984000157),(1615,129758144454826),(1616,173179591688224),(1617,1085496717511114909),(1618,8855401009271242760281),(1619,11585046203638290464813),(1620,6789108968389319229585),(1621,1058466323049455763),(1622,131956832206944),(1623,8855148809893817745441),(1624,188030850195478),(1625,1139547611231117459),(1626,138554170458236),(1627,128658296766492),(1628,9187573052624927580329),(1629,128658297274458),(1630,132506923409578),(1631,64475265903537215234865257122017591328),(1632,777474102996887604790609461278),(1633,1040449725651320982),(1634,129207313866835),(1635,9150666047630171045977),(1636,9150593984536695742522),(1637,9150566911255912357917),(1638,981871590654828571),(1639,1585320401054195729),(1640,136354877866097),(1641,136355549855864),(1642,123709756604576),(1643,864778000075071521),(1644,1080990364205138054),(1645,9298240006267967594643),(1646,56825306493165181198278796),(1647,183),(1648,8486367051903113371681),(1649,58034269170230913495998497),(1650,66497856869826268782346380),(1651,6641625099887354978334),(1652,128658297061440),(1653,9150670557278186627245),(1654,9298023790046486437952),(1655,159),(1656,7084401006901038776476),(1657,133605830647955),(1658,58035080944080237218766879),(1659,133605764030614),(1660,7859263322892843270280),(1661,123709756727507),(1662,193),(1663,129207784546506),(1664,27808651527885493341773846),(1665,8043645194133748531233),(1666,1040455773166362759),(1667,8265123235304366096417),(1668,75264524651112766155096154),(1669,11437526317883373985814),(1670,70728027169676516144496746),(1671,8486150854381987700785),(1672,1008902534402867233),(1674,1008911880251736097),(1675,8966135551550222188726),(1676,7932820613957418115208),(1677,1010272715659251607974130942004),(1679,19647221536757595215470614),(1681,96723215973969593341706272),(1682,131957100331066),(1683,309521584070553912365539541018),(1685,8264961087019841667105),(1686,1139543212648104124),(1687,8782716688776668839248514517295126),(1691,96768433111182),(1692,11621863147636018077725),(1696,66496823744058005491163275),(1699,15200680102428179562528),(1701,10551803340134145040398),(1702,1040451924875460755),(1704,9187564045425672847533),(1706,139103321718941),(1707,7084234306634415071249),(1708,1878051628255952970),(1709,215419400557778545337688121373),(1710,284752505349182113926925770781),(1711,284752505349182113926925770778),(1712,12765664862997775466522),(1713,139104932823221),(1714,284753715308032908034016804895),(1715,11621840609843316252698),(1716,1171595),(1717,1558366973212639306),(1719,139103321694353),(1720,139103322218641),(1721,139103321661585),(1722,12885426230),(1723,76473450479735696445317318),(1725,27506087995559712257204238),(1726,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20aa40fc47510c5 0x209c416c5f908b6 0x17e44154107820e 0x12ac2304863904e) (w 0x343e2fc8d0e9a27 0x278a68ec3b3112d 0x35cc3e84d218326 0x1e42694c53b0752)) (q (w 0x4c29d8d290752 0x225454489269a53 0x6641e44a899186 0x49433587f89a63) (w 0x5fa092cc4f114a 0x169429b466b9726 0x2a8c54885409727 0x22ea548c77f0dfa))) (q (q (w 0x1eda627c7e10646 0x2232699c8870346 0xa9456d497992f2 0x20ac0cc880895b7) (w 0x20bc26e87d29a6b 0x34ee21f8ba089bb 0x19c269ec3e71271 0x190c24286290612)) (q (w 0x108422b89391456 0x214c17787b28613 0x33ca429c09d1426 0x29f40854cf38abe) (w 0x14f41d6410b86ea 0x29f65c58670875b 0x208a5c5c1ab1005 0x227a69fc88f0d9e)))) (q (q (q (w 0x1d642aa4d43875e 0x15dc61f8d429a8b 0x23242718d4501aa 0x152c368878d110e) (w 0x2102368c0130fb6 0x227a6a1c0e901e2 0xa240094d4596ca 0x1eae3d583588513)) (q (w 0x2ac402c81431081 0x35a44204d49924a 0x35264928d490922 0x2ac26a7c4690a45) (w 0x24946b488410922 0x35b65528d149aa7 0x232419a83311195 0x2a9445e433191d2))) (q (q (w 0x282c3a78c050662 0x352c36289430dfa 0x10844bd85031ada 0x21042488153113e) (w 0x1fec6a9812100b2 0x206c49280731a92 0x2ac2198c56f1576 0x174420849119e6)) (q (w 0x249419888c10abe 0x210405c8ade80bb 0x22e44928d5300b2 0x116c45e405d80ba) (w 0x22e604480128663 0x1d92429c27b10a5 0x68c4154765847a 0x205a552c8c50f92))))) (q (q (q (q (w 0x1cac6ab4abb9a66 0x1cac3d64d338f76 0x34ce699819f0346 0x352623a86210f5d) (w 0xfd46a9c4250d95 0x2cfc45d4d578676 0x5fc4a880730242 0x15026b6c0e30d6e)) (q (w 0x35b444f4d798c5e 0x1fc07581909adb 0x1a74297897a80ff 0x3ae1f28b3f090a) (w 0x238234ec13509e1 0x159c47889130c2a 0x135404345678ada 0x1f3459287ce8c2b))) (q (q (w 0x23e448048e18f82 0x2542471c8e3123e 0x25da489cc33128a 0x25de1e483c5051e) (w 0x4a592c6cb0025 0x109410c4d7f908a 0x2f405c8ab08433 0x33562348cd49b03)) (q (w 0xd526c1c5f7100d 0x7fc15a4a199432 0x104411e85b2856b 0x27f43888678847b) (w 0x117468a44118e76 0x180c60746798f22 0x2540478628981f 0x36164e18c32811f)))) (q (q (q (w 0x361e3e382991185 0x36260068c15168d 0xfa26c5c23f06b5 0xc2c3384d8d886a) (w 0xc2e24086430992 0x33926c7ccef19c1 0x3632672c2d1012a 0x274c2754d8d87ea)) (q (w 0x2b3e56784c493a7 0x3e1c98397001d 0x3646262857f1a2d 0x13146c8857f1729) (w 0x364e5c184ea9b23 0xa026cac5f7124d 0x365e0c1817f00ee 0x319a069c3af01a5))) (q (q (w 0x34c43f4c678656 0x21fe194830481a7 0x9142ef86e30ee1 0x10c03385bb048b) (w 0x177e0b1868104be 0x97c02180670831 0x28840b1835909de 0xbda021c6bf0dfa)) (q (w 0x76c2ac40678682 0x10661708d2c84bf 0x1b8e1fb80910899 0xdbc20c47718842) (w 0x366e36d870e9b33 0x8dc2b94d9d986e 0x13c2178244846f 0x27441b484ef04c2)))))) (q (q (q (q (q (w 0x972122cc370e0e 0xecc436426188ea 0x4ac3fd4573874e 0x367e1f2893890db) (w 0x368625584a50c51 0x368e4298b93144d 0x1f9c3f28d570025 0x9726d2c5f70bf2)) (q (w 0x1f5c2ad87e1057a 0x3ec682877108e2 0x1f9c3f280130dee 0x1fa42fb85f91b4a) (w 0x31143e9845b01f7 0x341237bc7d901a6 0x1f9c3f280130abe 0x1fa42fb85f91b4a))) (q (q (w 0x1bde5b286f708b6 0x34a622c4a7061d 0x12d4276414f829e 0x141c38a44b58a9a) (w 0xedc62447158a0a 0x34a3eac7d50fc6 0x110c0694a419482 0x31262a989088887)) (q (w 0x36963f480d9112d 0x27f43e9874f1721 0x1bda59cc4bf1672 0x149427e4b9181aa) (w 0x18ae31580d29b4f 0x1b125b1cbbf16c5 0x140c6804da99522 0x26bc0694a919522)))) (q (q (q (w 0xcfe5c8833e935f 0x2e46103820915a9 0x231256bcad701a5 0x36b64618dab8bee) (w 0x33563c8819319a9 0x8f42d9823b023d 0x119c08381d88477 0x288450585b8820f)) (q (w 0x16ce3ea87da847b 0xa7c1518cf519cd 0x1f140d188c08547 0x1f56133876c8b73) (w 0x1eb63d8819f0f59 0x1eb40da81a30fa5 0x217e09a885e8f5b 0x2f165e2864b15f1))) (q (q (w 0x8a415e831d0095 0x175e0cd85d699cf 0x20ba50fca1f01a5 0x122c06942c7858e) (w 0xb2616480d28917 0x34a325c64b01a5 0x189c06946498c92 0x189631280d28c4f)) (q (w 0x34a314c62901a5 0x18441b5455f8abe 0x190632080d286d7 0x34a323c64701a5) (w 0x121406944818902 0x122624480d2890b 0x126224ac6110929 0x124406944998c22))))) (q (q (q (q (w 0x123e24780d28923 0x34a169c61105a5 0xb3c06946438c86 0x2af655e80d2859f) (w 0x158a553c611154d 0x184456645638c22 0x2c0658080d2959b 0x27322a3c54701a5)) (q (w 0x18445d749cd8c22 0x2c7658e80d2975f 0x34a5e4cbc901a5 0x404069495d92ba) (w 0x2aa655480d28203 0x34a55acab501a5 0x18446154315862a 0x2f1e5e380d29857))) (q (q (w 0x2fca5d8c6111761 0x18445fc4bf38c22 0x45608a80d297f3 0x34a022c04501a5) (w 0x165c06940f381e6 0x293652680d28b2f 0x34a5b7cb6f01a5 0x184432c4317862e)) (q (w 0x2d165a280d28cb3 0x25aa439c87301a5 0x1844343496b8c22 0x195630886548d0f) (w 0x34a50eca1d01a5 0x30740694c1f983e 0x2f7e3088bde983b 0x30925e6cbcd01a5)))) (q (q (q (w 0x28f40694c258c22 0x315e62b80d2947b 0x34a56fcadf01a5 0x284c069409d813a) (w 0xb5616a80d29427 0x34a18cc31901a5 0x8440694cb99972 0x2be657c80d28423)) (q (w 0x2f5a649c6111925 0xb340694bd78c22 0x71e0e380d2859b 0x267a572cae501a5) (w 0x18442cc499f8c22 0x176e2ed80d28b33 0x2b2267accf701a5 0x345c0694ac98c22))) (q (q (w 0x324664880d299ef 0x34a5bacb7501a5 0x188c0694937926e 0x30663088c188c47) (w 0x34a33bc67701a5 0x269406946458c8a 0x289e51380d2934b 0x34a5bfcb7f01a5)) (q (w 0xf4c069436786ce 0xd96308836487a7 0x125a495c92b01a5 0x2dc406944978c22) (w 0x1dae3b580d296e3 0x34a13dc27b01a5 0x1ecc0694cb39966 0x325664a80d28f67))))))) (q (q (q (q (q (q (w 0x24ca51bca3701a5 0xc2406949338c22 0x2e565ca80d28613 0x34a42bc85701a5) (w 0xeb40694ae395c6 0x33ce67980d2875b 0x34a02ec05d01a5 0x18442b3408f811e)) (q (w 0x184642980d28acf 0x34a185c30b01a5 0x29f406948539846 0x3ae07580d294fb) (w 0x34a611cd9101a5 0x368c0694d179b42 0x28a651480d29b23 0x1eea069cbc501a5))) (q (q (w 0x353c0ec485b90b6 0x353e4c488ae978b 0x2db2665cccb1211 0x34e43c94b6d864a) (w 0x1c1c4f38c3e8f27 0x1a3c2f68bf09a73 0x135447d45ed8d22 0x2a0c33e4bf191de)) (q (w 0x1cfc47a4a8386aa 0x22542fb88968e7f 0x201c0cd88289b43 0x36be1d588869b47) (w 0x84e1fd82130b19 0x2fca6d8cbfd110d 0x36ce1f3841f0a5a 0x36c26dac1a71b61)))) (q (q (q (w 0x6e46d84db79a56 0x6ac0ca87a49b63 0x35cc6db41958fee 0x6543eb41ab8d86) (w 0x35bc44741958356 0x1f5c1d588870372 0x223a3d2c1950356 0x1e9440b81a11aaa)) (q (w 0x64c0d587d7032a 0x6546008aba832b 0x66438641958d86 0x6ae3fb8c01110e) (w 0x25fa3d2c193023d 0x6ac3d28c01819e 0x2e401288388f4b 0x30346954db780b2))) (q (q (w 0x36ee05f86289b73 0x3240b4807f1071 0x1a40c980ed022e 0xcdc4438db90356) (w 0x1fe3d281ab00d6 0x5a60d581930a69 0x62c66e82730745 0x1ec09e80a30762)) (q (w 0xeec0b48d2b01da 0x1fc0d581950326 0x5c203dc7a5021e 0x26ec41980a31b6e) (w 0x6ac0c9833d0686 0x1ec443410f821e 0x1ee03f87a5021e 0x64c03d8c01022d))))) (q (q (q (q (w 0x214695407b8356 0x6ac6068bfd110e 0x21660681aa80ff 0x18a4047864318c9) (w 0x2f3c026408f812a 0x19c444d830d0c62 0x22345c0808f0d0e 0x1040df85030a5e)) (q (w 0x43407780ed01ce 0x9240c880d10226 0x20cc1c488871a56 0x65444e819306de) (w 0xe401b803b0356 0x214447807f00f6 0x43464780ec811f 0x6ac0c982490322))) (q (q (w 0x23c03f807b006e 0x1ec6da881680f7 0x2aea03dc085111e 0x1ee5fe807b0d86) (w 0x67440b81b51b5d 0x156421d84690f6e 0x1ec3eb81ab0326 0x1fc6d8888e80ff)) (q (w 0xf0203dc07b0fae 0x25e203fc0d1167a 0x48403983af167e 0x1fc0bf8a3f010b) (w 0x348c44987071286 0x205c14c85f90026 0x1e340e088971b42 0x2fd42ac845b110e)))) (q (q (q (w 0x2d2422e87b700f6 0x2565a48558811f 0x39e44985f9112d 0x2140bf40ed88b6) (w 0x2540e7807f0306 0x3b4361881700f6 0x250c22d88691b42 0x30dc301867c810b)) (q (w 0x309c58440ed86ee 0xf241d7831b110a 0x221c0478299078e 0x1edc0ad81d5039e) (w 0x214383845d012a 0x1ec22d889710d2 0x1c24505867c810b 0x4360e7809481df))) (q (q (w 0xd74168408f811e 0x2842087c1670d1e 0x44e45988a70456 0x24e20b3caad0025) (w 0x59a0b4c5ef062a 0xedc68a4167866a 0x1020c5c1930b52 0x4843cd8aa31ace)) (q (w 0x1ca417c89610212 0x2734253818b076e 0xdbc5eb8a0515fa 0x17bc5df839f071e) (w 0xcd45ef816704e6 0x27aa084c01302d2 0x116c37d862d1992 0x4c57e84a70316)))))) (q (q (q (q (q (w 0x227c115868907d2 0x2f5c17c81091166 0xe7c1c7836f0b32 0x59c13985ef177e) (w 0x4260b4833517be 0x62e2a08a67187d 0x30920c8ccef1a29 0x34da0cac201071e)) (q (w 0xe7c0c841ab8b02 0x17bc1558b62836b 0x7066778878837f 0x64c2d483990369) (w 0x9260c985a8836b 0x2f7c34686471271 0x21e20dac1b50bde 0xabc0c842ab88be))) (q (q (w 0x14fc6204191836a 0xabc0c881c108d6 0x304a0c8c249036a 0x6d60fe8ba10542) (w 0x6fa124c84316c1 0x205440c41bf8732 0x1fe445288a71146 0x582157c2f90082)) (q (w 0x21b445d430d941e 0x1a442338034862b 0x6d439e836b1a5a 0x154c45340358bde) (w 0x18b434585030a66 0x1c3c4ab89c10cca 0x8ac44f83c50e16 0xcde30785911166)))) (q (q (q (w 0x154c1aeca9511dd 0x1c3c4b889c11546 0x4ac13243898e0e 0x58445d87fb0aa6) (w 0x23ea0b0c389078a 0xc5434a83250256 0x154c3ac86af1546 0x14cc17c8161141e)) (q (w 0xdbc13983370a06 0x92401a819517be 0x6440df81670212 0xf12095c2f90bde) (w 0x23ba0b0c66512b2 0x1bfc47d88bb11b2 0x3332132caa314ae 0x324c020826519de))) (q (q (w 0x4ac57e862d08b6 0x9cc3078591066e 0xd45ef819506de 0x4242f782f902ce) (w 0xd60df82490322 0x2dd2095c32502c1 0x24e42a983b70c8e 0x23ec66581618026)) (q (w 0x2e940b04167901a 0x4240b3812b1176 0x16440df82490322 0x58601a85ef0c1e) (w 0x584484812b1179 0x6442f7860f0b22 0x5864218335037e 0x22cc095884312e5))))) (q (q (q (q (w 0x5840c885ef16ca 0xcd40b081bf1a8a 0xcd41158bd082c3 0x6561c7889f114e) (w 0x255c1ab8a7b0629 0x1d643a981670d5e 0x6fc28181950aa6 0x129431482b70322)) (q (w 0x2b8c020860f0b22 0x92421e85430b62 0x17bc3458c6d04e6 0xd40b0862d0212) (w 0x33bc69f416785f2 0x1040b38a0f06ba 0x18a415b85b115c6 0x9cc21e8543094a))) (q (q (w 0x140c1248109032a 0x18b463685ef0d16 0x6440df803502c2 0xc6c509416185f2) (w 0x58619a816082cf 0x17bc0c8c54708c1 0x1a3201ac03502c2 0xd41b786911a26)) (q (w 0x10f42a141618bde 0x1a4434684ab02c2 0x424124803506de 0x2c6c54d40358bde) (w 0x1a020b0c4ad0232 0x1b4c366837b0bba 0x100c00f83ed0e46 0x32241804195844e)))) (q (q (q (w 0x17ec44941bf8606 0x2401b811e8493 0x213c0cd875e8013 0x213c0d2801084cb) (w 0x6b423481a88023 0x5f40d6853702fa 0x14ec67e875a8353 0x6a64dc817d0352)) (q (w 0x2e2a139c53b190e 0x2d6445e41b98372 0x1f420dcc5b30372 0x6a60d4827319de) (w 0x6be0d783ab12bd 0x35c40d78cef1a51 0x6bc67e8d14835f 0x9ce6d38930835f))) (q (q (w 0x24414685830899 0x290405d8ade8603 0x92444a4315949a 0x29041b38c1c8493) (w 0x2dec1244337862a 0x2b1c60f89371072 0xc5452082cf0916 0x55460f8872859f)) (q (w 0x2aa4167435d862a 0x2b7a167c33706ba 0x307c41c83378172 0x122c64884fd00c2) (w 0x5445f5881686bb 0x2ac46c081211072 0x1bec2918363111e 0xb3c245807b01e6)))))))) (q (q (q (q (q (q (q (w 0x34460f835d0a06 0x1da411742cf95be 0x22244488c811836 0xb4a117c9571136) (w 0xd045b9435d85d2 0x2cec5338b1886cf 0xe3e4df8d788713 0x36221ccc6ad0f05)) (q (w 0xa84604873305e2 0x29ac47e42a1854a 0xbc645d8a7f189e 0xf121d1c6ab1211) (w 0x17dc3f343b1864a 0x240a233c3230fd2 0x11ae2fb8929181e 0x12b61c28ac31195))) (q (q (w 0x1c44299c79d145d 0x150e52183b08a6b 0xf222ccc9e71675 0x13540c645a99386) (w 0x338c42745b1864a 0x12f44ff86688bbb 0x180e4e985528bdf 0x18c60c981730f21)) (q (w 0x1a1e4a881350e81 0xfa2158c2b11201 0x10d41b58af7090a 0x1a26012858f150e) (w 0x18c602c80510c61 0x1b0e02b806102e5 0x1b364778687114d 0x3502369c1cf0d85)))) (q (q (q (w 0x69c46247298396 0x1d7e20986868e83 0x18fa2b2c565078d 0x940168a8708b6) (w 0x1a2466f80bd0206 0x2f4081802d0056 0x48c085476999be 0x44453582790fee)) (q (w 0x158461780670636 0x9bc338887919d2 0xa341d483af047e 0x32d4009866d0c1a) (w 0x3442378335174e 0x13dc3b48a870056 0x10d407f844d09e6 0x337c081802d004a))) (q (q (w 0x125425483e5154e 0xebc12a4067817a 0x19b42d781fd0102 0xf94033845f0026) (w 0x945438495154e 0x337c05e8103005a 0x121449c863e80cf 0xb454380670103)) (q (w 0x337c05e8103004a 0x42e476893480cf 0x940168a870101 0x20666f80bd0206) (w 0x157400983af0601 0x270c471426f8d16 0x33a42fd8c2f186e 0x954146828f196a))))) (q (q (q (q (w 0x15741804255936a 0x12b41c2889e84f3 0xebc13c82548603 0x4c012802d0056) (w 0x12545538a5504de 0x13cc543802b0102 0x40c012802d089a 0x21e40338cdf017a)) (q (w 0x2c1425e40818ed2 0x249c481825589aa 0x34443c808104df 0xb4543804108e2) (w 0x2f40818769004a 0x19e67e806719be 0x2a1c033845f0c7d 0x2f40818025005a))) (q (q (w 0x21dc4af406799be 0xac34480668103 0x337c05e8103005a 0x23dc2fc88f280cf) (w 0x64c1c2c68704f3 0x25041d78b110ab2 0x53c20984710422 0x3445c0844d0852)) (q (w 0x1424983e7004a 0xb403384990056 0x11bc66f80bd0206 0x19c24983e707ca) (w 0x13543554495817a 0x27dc3a784bd0aa6 0x2322256c6c71286 0x12b412a84f792a6)))) (q (q (q (w 0x18342e4828c84ab 0x1b3412a866d14fa 0xea422688790826 0xb401580d1075e) (w 0x64c0404255804a 0x11c412a80128103 0x1254549845b0082 0x12645c08493094e)) (q (w 0x337c05e810300ce 0x14214844c84ab 0x180a256c025005a 0x94016844d0826) (w 0xebc0ae80810b5f 0x208c44588210026 0x116c2568a9304aa 0x40c0028471092a))) (q (q (w 0x12a41f38b8119be 0x2f40338493094e 0x95637784bc8103 0xea4602449589aa) (w 0x1a1c66444ad9282 0x12b41d781a704aa 0x53c10880d11282 0x124c1f384290056)) (q (w 0xb42268413000a 0x2040ec845f004a 0x337c081804101fe 0x2e0424c861108e2) (w 0x22301c0bd00ce 0x22ea344c1c5134e 0x125647d88ef092a 0x32b2377c5f91209)))))) (q (q (q (q (q (w 0x184434484950c06 0x84425384a901a2 0xf9c214802b029e 0xb422680050926) (w 0x2040ec845f004a 0x19c5c0849901fe 0x337c05e81030082 0x282436b460388e2)) (q (w 0x248426a8689897a 0x17ba36bc5f9123e 0x13542c981c5137a 0x1b5c47988fb092a) (w 0x24ba0e2c04101a2 0x71447b8cc70d12 0x2b4402080d1195a 0x10a40a782110c06))) (q (q (w 0xac0028471089a 0x12640128021005a 0x129c25483e707ca 0x2e040ec845f0926) (w 0x40c07f80670102 0x25fa016ccdf017a 0x29ba033c02d0902 0x3362040cd570abe)) (q (w 0x4c05e808d0bb6 0xb426180f10102 0x14246ac40ff99be 0x60c43384130d8a) (w 0x212c00887b30ba6 0x7dc0f881f9109e 0x4c049808d03da 0x2f423880d101fe)))) (q (q (q (w 0x1cc01680f100ce 0x24c6b481fa8127 0x24e01680f1017a 0x1134212893919b1) (w 0x2f407880810126 0xb424084c319be 0x24e28485ae8103 0xebc10883851621)) (q (w 0x113449c84130026 0x6dc0158025029e 0x1204033808101fa 0x337c05e847101a2) (w 0x2faa033c02d0986 0x29aa040c6cd024a 0x20c43e988190646 0x195c040881b102e))) (q (q (w 0x5741d481e110ee 0x6dc23880d1075e 0x2a4c20980fd000a 0x16ba07fc0bd092e) (w 0x71641188211116 0x113452a80ff0025 0x2f466f80fd004a 0x2ebc25284a907ce)) (q (w 0x3fe01684c300ce 0x20f20b9c1cd02e5 0x354c42788670a2a 0x4a0f0cb650026) (w 0x78442581f79aa6 0x7840fb874c83c3 0x164028817283c3 0x1d32028c425089a))))) (q (q (q (q (w 0x21e44af80510022 0x7845498a548023 0x34407f80f10022 0x129425480bd092e) (w 0xb42618067175e 0x1465498cd88023 0x1754209836f0d61 0x20f42e685d306da)) (q (w 0x14243358d010242 0x213c425805110ce 0x1d340f88a170676 0x11c406880f118de) (w 0x2ebc25280bd092e 0x14601684c300ce 0x34434380931105 0x24e5b286cc80b3))) (q (q (w 0x229202cc0d100b2 0x4c1d783a905e2 0x71402c888d11de 0x104c033847101a2) (w 0x14407e8025089a 0xb426180bd19be 0x2b742e1868a80b3 0x11342fc88f301ff)) (q (w 0x71607f8c8482e7 0x206a0b9c17311ed 0x1e3427b818d0da2 0x34400983af0752) (w 0xca400a88c483c3 0xb944968133074a 0x244446b88590fd2 0x13c40f0882b112e)))) (q (q (q (w 0x1c444c086bd13a2 0x3442aa87590e9e 0x17e407f894883c3 0x104c0f0894f089a) (w 0x3fe0128173089a 0x71407f80931045 0x117c226841300b2 0x34402880fd004a)) (q (w 0x2f424b8cdf08e2 0x130c0338baf094a 0x14609f8011005a 0x1a3c1e6839b00e1) (w 0x1d6c0108025134e 0x338a010c19301fa 0x1d3442782650dda 0x1efa010c02101e2))) (q (q (w 0x14401080f108be 0x130c5d784a50022 0x337c0168067092e 0x6843ec4021817a) (w 0x68407d40599032 0x162038c75b1372 0x117c3ad8071074a 0x19c02880110042)) (q (w 0x27542784059805a 0x229c1b781351546 0x23bc0d68b6500a6 0x113420980591046) (w 0x1ec01080fd004a 0x2f423880510326 0x2ebc25284a919be 0x323401684c300ce))))))) (q (q (q (q (q (q (w 0x4601684c30022 0x7dc0f681f10ba5 0x445438421004a 0x4601684c3017a) (w 0x8609f8add0c7d 0x24e4008848b06d6 0x130c592802d08fe 0xebc4504051805a)) (q (w 0x144211802080a7 0xb4245801106d6 0x86016847f1272 0x1132028c02514b1) (w 0x445d340598826 0xa457b8d8c80cf 0x24e45194071827e 0x24e01680110902))) (q (q (w 0x206c5d58a6b1061 0x26e440c868b10f2 0x39422f8609075e 0x161c0158b0f1466) (w 0x125c1b584a515ba 0x205c0338093175e 0x130c66f80bd01a2 0x19e0108011005a)) (q (w 0x23ec45d832514d5 0x18bc4f440938d0e 0x24e04988b30456 0x3ee47e86871169) (w 0x3fe44686871109 0x1a2c43c80fb0126 0x1b2c1d784130752 0x2c3c07285910c12)))) (q (q (q (w 0x24e22f836b0b0e 0x39661786871975 0xebc36584130362 0x81422f8093043e) (w 0x1a1c39f4093932e 0x87a040c0811712 0xac1d780fb961e 0x2041d48d1482e7)) (q (w 0x18439480fb02e6 0x295403e844d0826 0x265c01580fd0126 0x19c66f847101a2) (w 0x441b580bd092e 0x130c5d784a50952 0x3452015c021005a 0x104c07281930d86))) (q (q (w 0x34400986cb0752 0x1294254806708e2 0x2b7401084c3175e 0x441b5802d0056) (w 0x10a45aa875680fb 0x2ebc1f380bd00fa 0xac56e80210986 0x2d94008836b005a)) (q (w 0x1cfc3438d248057 0x24e423886cb0826 0x3445b280130902 0xac03380110042) (w 0x21e2033c02d0986 0xac240897f19fa 0x1d5a033c067005a 0x8426180bd00a2))))) (q (q (q (q (w 0x120403380710022 0x1d5a008c02d0056 0xb405e80250052 0x8467d8a588043) (w 0x86008802d0986 0x7b40f884490ba5 0xa601080bd004a 0x116c05e833b19b1)) (q (w 0x3182015c02d0022 0x301461f886313da 0x1a3c047836f1622 0x1e3415a8c291406) (w 0xebc37b83a9051a 0x30fa028cad10ac6 0xdbc58882bd1432 0x7743c6808f02f2))) (q (q (w 0x91c03785590752 0x11745688051047e 0x12a422a802308b6 0xebc0ad8481094e) (w 0xd2c338824a80a3 0xea414682b5046e 0x1442c68add0b92 0x113454383af02ba)) (q (w 0x129c22d845d086a 0xac078801302b6 0x34409f80210052 0xb42618cdf017a) (w 0x1b4c22640218022 0x392014c6310f22 0x19c463b8a33075e 0xdac01485590222)))) (q (q (q (w 0x120425484a704be 0x11740ad845b0046 0x1b2c67d841308aa 0x1407e80131aa6) (w 0xb426180110042 0x2f423880d119be 0x282425d401199de 0x36443f40218aaa)) (q (w 0xa631686288047 0x347a015c9451619 0x1842016c19901c6 0x38c65840518a06) (w 0x4459e4067919a 0xedc40e406f8df6 0x1f61a98b7880e3 0x2061918c610d0a))) (q (q (w 0x69c5a083530789 0x2de43fe872b11a2 0x22dc04087dd005a 0xc9460488da811f) (w 0x26042bb808f0636 0x38c35c873b0e22 0x24e1478d98811f 0x39619283c90762)) (q (w 0xdbc29f80630255 0x183c20c82e10b22 0xf7454b40638bc2 0x23c46640fb87b6) (w 0xea402988b700de 0xf6c1ec869c811f 0x23e047886e81fb 0x23c40e83b710dd)))))) (q (q (q (q (q (w 0x4462458ca2811f 0x2cfc4508985119d 0x5fc0398121075e 0x38c1ed83d70b56) (w 0x29d40758938827f 0x228407e88cf0842 0x23420aec81d075e 0x2243de81a508b6)) (q (w 0x2604510813f02ba 0x38c658873b0e6a 0x233404783b7103a 0xf645dc8686827f) (w 0x2faa0aec81d07b6 0x5ce28184c901a2 0x25ec46888750242 0x207422f845b1562))) (q (q (w 0x6661d488b70916 0x24e443a848102b9 0x664467845f08b6 0xebc45083a9116e) (w 0x1c209fc13f076e 0x4846c540fd81fa 0x5762108a2b0ba6 0x2e0c22b80fd119e)) (q (w 0x3ec3c287830d5e 0x158c1d788a1057a 0x4fe437808f027e 0x23520ccc6430ce1) (w 0x23c469813f0bf6 0x10840798a98811f 0x19c03840f38916 0x17e4469407190de)))) (q (q (q (w 0x2ac209fc08f11ae 0x19a0d6ccf30922 0x233c26780fd1446 0x3f20d8cab10176) (w 0x19c46787351442 0x19e437848f0922 0x207403381b10c55 0x2d7c3828cf3076e)) (q (w 0x21bc07d855f108a 0x17dc46a8783027e 0x21bc029808f11ae 0x14c2a2807080a7) (w 0x2222029c13f00de 0x14e43780530766 0x452033c4850ed5 0xf9455a862308b6))) (q (q (w 0x85c00940718abe 0x1daa07dc14f011f 0x116c12580fd8912 0x45611a81eb02b6) (w 0x2c51e80710925 0x25740a783af022a 0x1bc07d855f14de 0x111c18c407199be)) (q (w 0x93c0c340fb80e2 0x191c57c848903da 0x3ec1fc83f107d2 0x31ea08ac0710bce) (w 0x4542a38bc707e2 0x111c5e3411580e2 0x116c18b407180e2 0x1c42e3811507ce))))) (q (q (q (q (w 0x24fc038413f81f6 0x118418b4187827e 0x1c42e3811507c6 0x1c60c3813f01f6) (w 0x232a07dc5a513dd 0x25c446288c3156e 0x5fa08ac3570786 0x25540c0413f972e)) (q (w 0x6242108cfe830f 0x13fc3d081568313 0x7162108abc8363 0x1322055c4830155) (w 0x2bec0bf41dd94c6 0x1eec0ce881a83c3 0x7820fbc7ad0fb6 0x16a42a941fb826a))) (q (q (w 0x189a0ddc1bb043f 0x157c5f4423594da 0x24b45db88ae846f 0x91e49788c5112e) (w 0x4a125c8531985 0x157c1258b4f049e 0x86c0fe825284cb 0x18ac5bf82c9050e)) (q (w 0x123c5ca82cd1846 0x2d3c11b826503da 0x2be210dc55f0496 0x9fa069c0d30c92) (w 0xbfc4024237873e 0x92e4808921104e 0x2f6a129c4d70aa9 0x2d5a132c51d06fa)))) (q (q (q (w 0x24142598da510ba 0xb362b288c484ff 0x462178c40b1795 0x3240e78d190472) (w 0x84e2d382128473 0x237c0c086f30d01 0xc5e497882b1a6a 0x58c17184330ed9)) (q (w 0x1afc46f8859062e 0x2c0c11486c51416 0x1c1c4358809125e 0xeec41581811286) (w 0x1c1c435831704ce 0x20ac1dd81811286 0x9ac351876e862f 0x2b400b842f0092))) (q (q (w 0x197c27781630d02 0x274435f8a0b02fe 0x144c38387091286 0x35cc3e440ad80a6) (w 0x32bc0cd8197120a 0x225a0b1c8091056 0x353431f426b99be 0x23146a7838a8677)) (q (w 0x2d0426488e68697 0x34d44e787010d92 0x2e409083a9118a 0x20240a6882b0182) (w 0x54c45782bd0286 0x2d044734353912e 0xd6c0398af286db 0x174c2e5823f14f2))))))))) (q (q (q (q (q (q (q (q (w 0x10844bd81630a52 0x304090863f19b6 0xaf40a6882b0286 0x337c44b8153115e) (w 0x2f143e441638ac6 0x32bc0cd8197120a 0x177a0cbc8091056 0x78436286bf1416)) (q (w 0x239c0718b410337 0x24bc3e48ad706fa 0x2e4090852508ba 0x20240a988af1056) (w 0x25ec2818cdf112e 0x58c0cb863f0182 0x24121c2c14d0286 0xcdc47343a59392))) (q (q (w 0x140c1c283a51682 0x58c0cb863f12f6 0x3040908cdf112e 0x58e0a1814d1056) (w 0x24b44628d4f0761 0x50c0a98cb30752 0xd621c2c3b3112e 0x24bc1be867d0b76)) (q (w 0x1bf45058707070a 0x225c5a086c51286 0x18a41d988e70c5a 0x33cc491877b0676) (w 0x30405f80b90242 0x54c457814d1056 0x54e0b181431012 0x54c00983b306a5)))) (q (q (q (w 0x5360a68143032e 0xf1c1e282290be1 0x20aa0a9c7110d5e 0x149c482416399de) (w 0x8a641581970342 0x18a4255804507d1 0x13f45638adf0176 0x1dea022c491029a)) (q (w 0x2044628ab10752 0x1d642bb89810e22 0x1fa4652855102c6 0x12440a684fd0a06) (w 0x225c02288e7115e 0x241428189c88103 0xd1c61988c48677 0xcec27e43538636))) (q (q (w 0xd4a19dc491029a 0x24bc01d811f0e22 0x14bc06481cb0eb2 0x2d045ae85530df2) (w 0x20ac45785030676 0x13f402288e7120a 0x32fa19dc491029a 0x169461888c506ee)) (q (w 0x1be42978d97125e 0x2d7438889811416 0x154c5f587590ea2 0x22bc281891110b2) (w 0x2ac431f80531056 0x20ac071833b0f92 0x13f4482808119de 0x1144738491029a))))) (q (q (q (q (w 0x2d9c3144081912e 0x22c436282b71416 0xcee1be80e3161a 0x1c441d583b70599) (w 0x1674316867f0f52 0xdf419d882b08d2 0x369c2918809125e 0x13f428180810a4e)) (q (w 0x239c4578491029a 0x2832040c897008a 0x69c3e488c50076 0x1fa448280c9034a) (w 0x65c114852f0a4e 0x2040c98cef1056 0x206248814d09fa 0x47c05d899d0c51))) (q (q (w 0xec06481d109ce 0xa9e15383d483a3 0x12fc334857d0329 0x27f450589570046) (w 0x1d4c31b86390aee 0x28443ac874f0ea2 0x2164114832911d2 0x20ac07185031222)) (q (w 0xed45d1402380a6 0x2d0435b84bf00ee 0x2ac44c089fd1492 0x6942a987590e9e) (w 0x8c3f481d10f92 0x14ac297892f07fe 0x13f428188590df2 0x24b44578491029a)))) (q (q (q (w 0x2414473882b01c6 0x6560298045198e 0x2c340e8c96911d1 0x24140ca8809032e) (w 0x12440a684fd0a06 0x20ac071892d115e 0x24ba0cac04511ce 0x369c40481970676)) (q (w 0x20ac45785030a4e 0xddc37c892e8453 0x23140d385431a9e 0x20ac1148905032a) (w 0x12440a684fd0a06 0x24b402288e7115e 0x150c37c8d4e808b 0x1c4444b88c5048e))) (q (q (w 0x65649688e90eb2 0x225c0408cef0089 0x199a022cb6519be 0x22c2040cb7912da) (w 0x18fa114c809032e 0xb360a680c31562 0xcee37c83951a9d 0x8c3f481cd0231)) (q (w 0x7244828cc7125a 0x8e473852f0a4e 0x652114c2291055 0x72448288c5034e) (w 0x8a429785270046 0x38c27e8503115e 0x239c66f88971056 0x23145d9813e8047)))))) (q (q (q (q (q (w 0xe5419d827316ba 0x8c49786f90882 0x4c1db882b01c6 0x225c1ae82d305ce) (w 0x2d415b82cd19be 0xdac003800b142e 0x114061814d1562 0x131a011c96511ce)) (q (w 0x154c48240b587de 0x103c08d419582b6 0x69457f827f0636 0x2ba448280890f92) (w 0x20ac279852f0a4e 0x246a114c2f9076e 0x156c2bc82050b16 0x46c30d83070eca))) (q (q (w 0x1b1c1f5877f0d52 0x38c35b85ab0d8a 0x69412f890484e7 0x1c139825f954a) (w 0x239c05b8471008a 0x2f41db882b091a 0x56c42e42738f92 0x239c3f4819d166a)) (q (w 0xc6c12f8afe84ff 0x11c43e4827f04e6 0xedc41580e3090e 0x65212fc48d11ce) (w 0x65c35b89430e9e 0x2dc12f85030452 0xedc415848d11ce 0x534243897f017a)))) (q (q (q (w 0x97e2798ae88453 0xfb44f9840d1555 0x106c1f483ff07e2 0x2924391825f09fe) (w 0x2cfc34d836b0c7e 0x8a4039807700ea 0x2164052897f0f92 0x38c2438471008a)) (q (w 0x239c0a683b71056 0x8a668e8053091a 0xaf412fc3af115d 0x11411483b3112e) (w 0x14bc1a842298026 0x30fc31f8bb30392 0xdac37f86a904e7 0xbe40a682291562))) (q (q (w 0x9fe0688045115e 0x2ac41b586f104e5 0x22bc17c814d0452 0x1a02139c0d1008a) (w 0x23141bb85bb0d6a 0x2ac449186f9125e 0xd541398a0b115e 0xddc02282bd04fe)) (q (w 0x8a437c892f118a 0x29aa139c8af029a 0xb4a13fc0d5033e 0x8e022802305da) (w 0x1fa413fc32304fd 0x231413980c50192 0x33bc41588af008a 0x1be449782f90046))))) (q (q (q (q (w 0x4c1d4814d0452 0x1bc364836c8047 0x23144e7863f0e02 0x20240cb8b5d0752) (w 0xaf4677882b0046 0x1140a682291562 0x8e1358013115e 0x8a022c0e90991)) (q (w 0x2312011c013075e 0x5360d380c599fa 0x65e5ff89d7139d 0x8a61a1833d15d5) (w 0x2502139cd391025 0x30ca166c77b00e2 0x2b5a173c509138a 0xcee47382ed81d2))) (q (q (w 0xd461d889450d6d 0xe2a1a9c3a90599 0xd7645782e506ee 0xdbc1b6c3ad02b5) (w 0xb941ae838b125e 0x231466f889716ca 0x2540e781d50fd2 0xdf6677882b0046)) (q (w 0x2a921c2c77f0a81 0x30342818d0119fa 0x38c47b837d08ea 0x2d944578cdf112e) (w 0x15640118cef1056 0x103c01e4395839e 0x239c0748d190472 0x1c0e78c0d072a)))) (q (q (q (w 0x22bc1728a9c800f 0x23141918b65039f 0x2540c987e903aa 0x337c44b8007067e) (w 0x8c677882b06fa 0x260435e8014800f 0x16c39d80750e22 0x2a8a02dc053009a)) (q (w 0xebc45783a91312 0x33bc415800711d6 0x5fc36286fd0046 0x20ac011800711d6) (w 0x31204ac01319de 0x33bc00380951a6a 0xb4c0ac80aa812b 0x32c2588653075e))) (q (q (w 0x4c4f0815b0906 0xcfc06882f90046 0x20ac04a80e311ce 0x1e4a055c00719de) (w 0x97c28982bd0722 0x239c06888f7125e 0x202400980ab01c6 0x20ac04a8023000e)) (q (w 0x2ae135809599de 0xe0438386c10d41 0x2cbc09f894305ba 0x2ecc0718a47005a) (w 0x2943088cdf112e 0x202447b891110b2 0x33bc415800711d6 0x15640c980ab0046))))))) (q (q (q (q (q (q (w 0x6640ad40c5918a 0x4fc18d8bb30197 0x15640c9889701c6 0x237c00983b3118a) (w 0x1f240ed88c5018a 0x23ac19d81d90ab2 0x8c677882b000e 0x8f436240c58156)) (q (w 0x2c0c1d98bb282b3 0x2024491823d0e12 0x75646288df125e 0x2d9418b80ad048d) (w 0x237c0ea85b50766 0x202447b8859125e 0x19e4462882b11d6 0x8c28182cd13c2))) (q (q (w 0x1c67780ab018a 0x316071813e815b 0x2d4c33888970636 0x754321815a83ab) (w 0x353a0ecc8eb11be 0x19040ea8013075e 0x19e447580ad03b2 0x1c055833b118a)) (q (w 0x33f40118cef1056 0x225c1d7834a815b 0x1fa447582cd0766 0x8c41580ad06a6) (w 0x1e67780070156 0x231444b8bb30189 0x1424308892e8157 0x24145f588f70a06)))) (q (q (q (w 0x534056c8e701c6 0x225c00389050046 0x316677882b1016 0x7340648039023d) (w 0x24bc1cd85a0829b 0x1d3c2a8887b0a06 0x1f240d28b411286 0x4620eac8151012)) (q (w 0x1924325806d0172 0x3c57582c905ee 0x73406481d5029a 0x31466388151012) (w 0x8c47b8007120a 0x20ac473880b112e 0x2e463c406d99de 0x1b41cb811907aa))) (q (q (w 0x205440481cd0192 0x1c48280c5198e 0x202c44b802311ee 0x1b6677882b11ce) (w 0x196a0a6c0e3166d 0xec0eac4ab0a7e 0x2fc06081170c52 0x1ac0bd81710172)) (q (w 0x3c0a681a50f92 0x1b41a1833d0452 0x205440480c9039a 0x1c48280c5198e) (w 0x202c44b802311ee 0x3e677882b11ce 0x225c46281a70299 0x1fa40d0814c8077))))) (q (q (q (q (w 0x314663803b001e 0x2414677882b11ce 0x3e4058897000e 0x241459b848f1771) (w 0x3c677882b000e 0x3065dc817e80db 0x6843f482ed001d 0x1c4828cef1056)) (q (w 0x1144a7406d80da 0x3c247800700da 0x24bc0d0846280db 0x2ec07489af0fd2) (w 0x20ac47b84c901a2 0x123c003890519de 0x3e0368023001e 0x1a8a001c0530005))) (q (q (w 0x14c352406d80a6 0x31602987188177 0x1c720b8c05307c1 0x14c38f41cd80a6) (w 0x76e029869883b3 0x10da114c0530d35 0x14c013423980a6 0x91e02983b4804f)) (q (w 0x2e6212fc0530b29 0x14c570426b80a6 0x3e602980f8859b 0xa0216ec05315a9) (w 0x14c057428180a6 0x4de0298136815f 0x1d0a00ac0530029 0x14c03c42ed80a6)))) (q (q (q (w 0xbde0298d9680f3 0x2e4218bc0530e29 0x2343ae405380a6 0xd2e1a784de8677) (w 0x16a092c17d0249 0xc6c1e4405b833a 0x21e46998790833b 0x2a844c18690869f)) (q (w 0x2a64502847f14f2 0xea40a383af127a 0x108c55f8cdf00be 0x28c21a9c08d000a) (w 0x116c23f82b102e6 0xcac5ee8ba71272 0xea433c81210ac6 0x2342118abf00be))) (q (q (w 0xa321bec14702a2 0x80410e85f50c16 0x174468b82d103fe 0x148c21e83630a92) (w 0xd4c1be8c91062a 0x2c002805f028e 0x108c55f83af127a 0x108c5748cdf011a)) (q (w 0x9344fd4201811a 0xd4e5e08c4b043b 0x17dc0718a73027d 0xdf66d680ab1b42) (w 0xc6c6928d5f1b41 0x28cc1be83818ce2 0x1214553830f0602 0x148c0ad844f09f2)))))) (q (q (q (q (q (w 0x10449e800b08b6 0x108c046820119be 0xea433c81550242 0xe021bec14702a2) (w 0x4521c0c041154e 0xa3c6928da1057a 0x19c4017831b051a 0x28c428184ab12d6)) (q (w 0x17c090800b0702 0xbe0aa81470602 0x28ca08ac48516e1 0xbe0a88115005e) (w 0x2d021c0c5f71129 0x36841c8c0e313f2 0x10f427c84711466 0xfac49e802f07d2))) (q (q (w 0x29d466f80410d96 0x108c002808d0402 0x51c0a886790242 0x306427c402f8752) (w 0xbc49c81151856 0x2341008a750d96 0x315a017c423000a 0x29c19c843f06ca)) (q (w 0x23449e802f140a 0xea40a882010846 0x29e1e0821c805f 0x7f41a6803d06a5) (w 0x2a843488a330742 0x40c49e8a7912fe 0xf9c62241158082 0x27ec4114115822a)))) (q (q (q (w 0xf04126802103fb 0x1a3c50182ef0232 0x24e40ef84a70952 0x2814238811508be) (w 0x1b2c1f5893d1532 0x5540908423011a 0x19e4002800b0206 0xdf40a381510752)) (q (w 0x337c1008041005e 0x208c28e8a608043 0x206c41887f114e2 0x2c6c08c41159756) (w 0x45405384a919f2 0x29e0ef8041090a 0x9345838b39111d 0x28c428181610782))) (q (q (w 0x117c49c81df014e 0x23436583eb127a 0x2c08181210846 0xdf40a88679000a) (w 0x337c1008041005e 0x5540a380210602 0x2c1c0fe40a78752 0x230c09f8828822b)) (q (w 0x281c66385f714e6 0x20ba0b0c041022a 0xe020efcbab14a2 0x5840ef80ab01c6) (w 0x175c44741618082 0x225444287f7113a 0x38c2fb826e83bf 0x28cc18080ab03be))))) (q (q (q (q (w 0x58428184f908e2 0xbc0108301014e 0x108c36583eb06fa 0x48466f82010082) (w 0x5441d4867902aa 0x93408a4021828e 0x117405081190782 0x280c25482ef056a)) (q (w 0x17d454c8a050d1e 0x63c30582770cda 0x1c6c21f8a79051a 0xcac2e883190afe) (w 0x24f41d486790042 0x29d402086cb07d6 0x17c0908423011a 0x5440818155028e))) (q (q (w 0x80466f80050016 0x28cc0718da0800b 0x2340028ae88043 0x154c44740058846) (w 0x2364e486b6805f 0x325a002c0050025 0x140f880051936 0x184c18140a18f42)) (q (w 0x1f82053c3250cce 0x30da08ac7ef10be 0x30343f441479356 0x2a940d3819f120a) (w 0x546462882b1a6a 0x193457585ad07d1 0xdc3ae41558fe6 0x72c08c811d0192)))) (q (q (q (w 0xdc41b986de82c3 0x1b1437e8aa306b6 0xf1a0cfc2bd0302 0x3540e740f781ee) (w 0x17041ad41df8646 0x7f636286870dfa 0x1040718b4108ea 0xaf417c892300de)) (q (w 0x34459e84de8403 0xaf40e786cf043b 0x1b7a126c2e5115e 0x554338426f808e) (w 0x158c5c3823f0ffe 0x5fc068816082ab 0x5541ad87010d92 0xddc6a7892f108a))) (q (q (w 0x158c17288af057a 0x2ecc18d81df0fd2 0x1d7213bc3bb05f2 0x13241f4803f0906) (w 0x2fe41b0807908a6 0x5c26f80d101b6 0x1b240c08b4102fe 0x216413b8aa30e02)) (q (w 0x292404b82e5115e 0xa443e48b3d1236 0x5fc0688b4109be 0x4c4b88707078a) (w 0x3dc55187010d92 0x3e204bc2e5115e 0x1a7c372827780ea 0xf14190831d012e)))))))) (q (q (q (q (q (q (w 0x1b24383818102fe 0x2a8c07b870112e2 0xb9445788591222 0x1d40b087c8812f) (w 0x5fc06880f9007e 0x250201fc8590302 0xb142b787e902aa 0x1b1437e877f06b6)) (q (w 0x2ecc192869f007e 0x2164488831b0642 0x1fa417282bd05f2 0x353c1b9837103be) (w 0x25c1bb892f0776 0x1a0201fc8af0b6a 0x15420aac37b04d2 0x27f44e084bd186a))) (q (q (w 0x1bd20b0c7070e1e 0xecc4a042b58db6 0xcae0ed869e85df 0x4142a583b71a21) (w 0x33f40e041058026 0x11d4188434d8a96 0xc462ad855f1632 0x364a1a9c7411055)) (q (w 0x2c6439c87830a9a 0x187c23a858f0ab6 0x340c20980d101e2 0x2a1c2268031057a) (w 0xfe401b821700f6 0x152c08285b319be 0x4c1d788190cc6 0x21a1beccef069a)))) (q (q (q (w 0x1e0c2a28b83096a 0x2c9c2ad83111632 0x19430f807b0242 0xfac1fa83b31a06) (w 0x93c0348005084a 0x20641be874d1aa6 0x4c0d98663075e 0x174a1bec34d19de)) (q (w 0x1940a5889f0622 0x1421280e31a06 0x338c30f824f00d2 0xd341f583f907ea) (w 0x1960d38cef0366 0x156c15e82610c3d 0xc42c7889f01e2 0xdc10b83af029e))) (q (q (w 0x354c5438ce31a06 0x69c2b9807b00ca 0x152c08285b306fa 0x33bc1a680130b6a) (w 0x2062018c34d0106 0x232a032c89f034e 0x27a034c831034e 0x20e0d982a3073a)) (q (w 0x3401c8233023d 0x310c66b80cf0326 0x1714345409f8366 0xadc15e8ab50c8e) (w 0x2e7430a861e81e3 0x17e46708be515ba 0x2cfc3808d030a8a 0x28c1f5816d06aa))))) (q (q (q (q (w 0xdbc01c8ab5089a 0x1a3c3ef85c50b06 0x152c0c987a30d16 0x6cc6218cd70112) (w 0x1940788287047e 0xecc03d83af076e 0xc6c0c5861e81e3 0x45c08f80d118de)) (q (w 0x194c68187df0072 0x64c3168647031e 0x4160d98cd7019e 0x43c06182d30c49) (w 0x1e8c34580f10b8a 0xecc03d824f020a 0x6cc62183af00ca 0x2fbc04f40c3876e))) (q (q (w 0x33c04180c3051a 0x335c0d9897f0a7e 0x117c04483b702a2 0x337c03d408388b2) (w 0x30e60a8270813f 0x1cda078c54b0555 0x27546be41058a12 0x99c0a9411786b2)) (q (w 0x5b612788708297 0x62e281869110f9 0xca40d9c0d5165d 0x26a41d84233857a) (w 0x14fc2f6424f9546 0xa840094267873a 0x22ec09a889e85a7 0xa7c14e887886fb)))) (q (q (q (w 0xe0606783e8853b 0x53a1cac48d1955 0xa74009414f8986 0xe6e2478dba853b) (w 0xe862768ad314ed 0x229a1d2cce11201 0x50c27d406580ca 0x1a448543a9891a)) (q (w 0x149c0c9855880d3 0x25604a875c875f 0xd4a112c2250665 0x33f403783a50bf2) (w 0x117c03783a50dde 0xcce6778cfd10f2 0x11740fb810d0f21 0x33bc67e8333076b))) (q (q (w 0xede00884c48667 0x2eaa151c2a30025 0x314a1ddc85b0346 0x47a1e1c54b19de) (w 0x343408143cd8192 0x28c1e6811d004a 0xab401c8333074e 0xe5c1c98c470686)) (q (w 0x47a012c1930786 0xd0c01c802502de 0x64c1c98397188e 0xcf415340258786) (w 0x75c0c9806b188e 0x40a01cc3c3004a 0xe9c0048119165a 0x311c0668cdd18ba)))))) (q (q (q (q (q (w 0x75c199819318ba 0x2601c83c3004a 0x15840718c3f0c51 0x4f40a28829115a) (w 0x2ea2035c31b112a 0x1ac3ba8037128e 0x15dc4ab86670c5a 0x13d42a787590ea6)) (q (w 0x64c66e817b0a06 0x135418d8039074e 0xccc30f8347124e 0x2419e8c470552) (w 0x30041e1802503ae 0x18a427381d48013 0xc6c1a3833d14ca 0x13d428183a7112a))) (q (q (w 0x38c08c8cdd0242 0x2fc05c882911ea 0x3374456813b0286 0x2406481410166) (w 0x187c0c980250072 0xf0c1d388950666 0x961d588288013 0xf0c00487e70342)) (q (w 0x1f1c0d280248013 0xf0a004c3c30012 0x260048da30756 0xc1c47483790449) (w 0x1aa43a78aa302aa 0x1b1c4a186fd1416 0x38c5a086cf0d8a 0xbb42aa4025857a)))) (q (q (q (w 0x6418340398a32 0x38c4a189e70d6e 0x15dc5f6862880d7 0x154450887590c5a) (w 0x12341fb87748147 0x2ce00284c9099a 0x336347836f0761 0x258c3ac862d0e22)) (q (w 0xad461f411d8aaa 0x2408e413b8012 0x258a09eccfd1186 0x140c09e89290c5e) (w 0xaf4183413d8012 0x5161d9807e8283 0x35e20aac5a51409 0x4a0b7c98518aa))) (q (q (w 0x15e412e417b8f16 0x7343b041a18722 0x75602688fa834b 0x1c444c086bd0029) (w 0x94c59b87590262 0x896594804c83af 0x2cda129cd8510f5 0xec10842a7826a)) (q (w 0x9c5cd80868553 0x27f428484750c5e 0x21e43d874f14b6 0x1aa44fb80a70979) (w 0x41445a40a792ae 0x14246804105914a 0x4cc00a42ad88ea 0x260435e832315da))))) (q (q (q (q (w 0x227c41d88a90e22 0x13463e873b110a 0x1c1c00a404d81ae 0x279c09886bb0d92) (w 0xaf461f8b2f0dea 0x22ec44688a50646 0x35c026884911e2 0x13608288a6802b)) (q (w 0x339a06bc95b11dd 0xad661f8105877a 0x91a19ec1211615 0x30dc07b870700d6) (w 0xd0e1bb82bd0bfa 0x2aca1a3ccc90099 0x20dc01380870a06 0xe4e26a85b5111a))) (q (q (w 0x7564fb80a703a9 0x4d448a83170cd5 0x135426980e308ea 0xd2e1a58a0717e2) (w 0x19aa1c9c3931135 0xad461b43978a06 0xad638885770d5e 0x5021d3c75516ed)) (q (w 0xddc41f414181c6 0x1354317808717b2 0x13546688cc6810f 0x2eac0c6882a8757) (w 0x1b121dec81b105e 0x38c63e43c39522 0x247c2fd8926879b 0x38c2fd889487ab)))) (w 0x1ebcba71872 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,1794187),(3,131956496031856),(4,128649974784033),(6,98967590600871),(7,1080944732324888602),(8,1728663),(9,174),(10,36225357568351563639451569706118668313),(14,309521584070535900715876286496),(16,8855491097759551512599),(17,131956093378672),(18,93546610447365407402543579115395911905928722279251992),(19,19109802627395240610011181250072821792),(20,115460667252850),(21,11843075425293813653526),(22,26296534919090934823247901),(23,12987516734269787914272),(24,8671010151720326799393),(26,139104395567159),(28,1010265462141132823407740248096),(29,4868253728861743787808588166324250),(31,326710122738502948880034163708071736770591),(32,14362787926),(33,69288159443515199456957103638206169105),(34,118211594100883),(37,6368939089060312379133258705018920),(38,41875225666774144392830268248814780438),(40,139104931954781),(41,255045873415242229076319330314),(44,13288718411),(45,1282428976984032725543442498211747406125645841),(46,8670956108524597166144),(49,5132046387853694033956232042569760),(50,8265006138415519318049),(51,1121520566727778418),(52,9298167925029865488417),(53,124824800856404757194203143),(54,1823976541990764550),(55,1892567),(56,1058472921126355058),(60,1254459670602641915910),(61,12214255649),(62,767549120744280908782603853851),(63,1040431580085157911),(64,299616551602849651702133833759),(65,76473228925127284243570721),(66,123707273224246),(67,31904007499654687444016952791397785632),(69,34760011924705551143452694),(70,29319845718407726342856718),(71,15503515783),(73,1139543212646965297),(74,72543850833281343355224119),(75,39881261899389527615105454636196429855),(76,27808651491857247890653213),(77,1135044011469906035),(78,1139547609687883890),(79,442401),(80,1058466873409618054),(81,285857295099459439154265002365190611927062),(83,1042382087327481035551121268758),(84,7870367244415686452791706793541649),(85,41210936123061253803760776063729524762),(86,338961118836927814842548535442753462722586),(87,34456525915544701768908806),(89,1053962723757572202),(90,968389382095708307),(93,1841990940500246534),(96,10552505999532616835098),(97,1058456975187476648),(98,1787984033285242952),(99,13651113095330942828587),(101,136904298659954),(102,792358098703735967643838373920),(105,9150643533480057020530),(107,8265123232001669980187),(114,792358098593123057195991621664),(115,131956831862838),(117,581898015011903361951812608114),(118,940931148534666677368243314720),(119,1445724207648178236),(120,1085473073916551201),(121,1139539913039601778),(122,139104932528309),(123,284745856294081232413839851546),(124,14351814606019314769930),(125,75264155572101810371231896),(126,1121520566324584562),(127,4422025862299828705672540457263126),(128,9335020892325443477618),(130,6368961373795884011951493940174897),(131,8892344040315849678878),(132,1139543211574140983),(133,9298276029016866521177),(134,15100780697),(135,9335151500564605853842),(136,8892389109851388878962),(137,41210611604508806885528399841291878432),(138,6369300603218489616740098515394584),(139,284754017687187867269845041178),(142,5131994359914743292624947472949280),(146,981886983817388059),(149,36574286156377732552253472),(155,14942272559708702466054),(156,9187500967539676381337),(157,4746368605503639801154062942396438),(158,4746383463504526401794694638403639),(159,19647258430245742634549270),(160,93695994163116321102151711),(162,1040427731794460695),(163,309504657079788835163043348512),(164,309514329630174497402702397472),(165,589388003217035608222901295356299104829472),(166,29319698144455136666443802),(167,71032915266511447329529970),(168,1080969474289303585),(169,71946777714161043026866710741162213408),(170,9335174025712856965339),(172,86745039725303814443991066),(173,1843412),(174,94909347827396959434924082),(175,986399382491603098),(176,794823699591872109683300106262),(177,16107044894),(178,76473561115163589048770715),(179,139104931954745),(180,1139543211574141042),(182,1062978719373975691),(183,2535600816705940878207542775513119),(184,1805998431794724936),(185,66801084579469207219200026),(187,626446022704158281875865084041),(189,136904701427881),(195,19647110820264355939172366),(196,1135039063265132763),(197,71334888480496226650529822),(198,36574175444400737622622240),(199,134705946779861),(200,1139543212715417714),(202,12987588808357842747424),(203,29318849468124207614500886),(204,136903493353586),(205,3200327095783662961285102984577254770002280465),(206,1441253589946597408),(207,1282437145255753758576046882964208399417458698),(208,1282437145754741668977888429077720854991986714),(210,1598832848935682120),(212,139103053217825),(213,8597223194668955943054),(214,1058472920723120242),(215,1139532212364083233),(216,66499000662538279307149450),(217,16926990841650492131721241),(218,75264524664630714949877933),(219,1008893188151312417),(220,1008911880117485601),(221,3579082717203257491473),(222,579393721486876025016562384936),(223,93702598165047054264844328),(224,123158188392481),(225,10552235715936553009183),(226,1058466323384975474),(227,623996742056143391110653870194),(228,136904701657289),(230,1824012830304206920),(231,39881261899389527615064919489227513878),(232,10588976087196683132960),(234,8539508527287539113596986302324758),(235,1115169304108169165420240829376090429590806550),(236,1837523629186318408),(237,1751918947952836614),(238,986406529585971350),(239,39881261899389527615105451885873848345),(240,18136064199188913963876374),(244,72846451587902580582596758),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,864778000075456545),(252,95117554827398),(253,27505276271257128777539606),(254,47688224791941319975341748846529298454),(256,326709956848499012219974087259701291245594),(257,194620672491619),(261,1324114368224616454),(262,129207314751630),(264,131951999467550),(265,1121523315238051975),(266,9150422813659485626426),(268,129758144094347),(269,1058472920454709362),(270,127006075961367),(271,3579082717203257491488),(274,284753715345052498620337020950),(276,1769933346462318598),(277,9150449853955188408377),(279,4694644454641154232316379653527020616353906742),(280,8855446083206707806350),(281,299616248301339463385859964953),(282,113647624244424871515144248),(283,76473265746556739791331473),(284,14942272545964605792262),(285,74962256302711064495333524),(286,126035128862779262621941786),(290,170159794802573447013674270624883251871770),(291,15089702383366206349318),(292,128658296979510),(293,623991301299312499258460430386),(294,39881525649963996145275594637578600479),(295,299616248522722925113529073690),(296,1589803657770450970),(297,309514329630174497402702463008),(298,29319698144469982288011286),(299,1053944578930204810),(302,284758249185828961997027688479),(303,299613227610234533879222730786),(304,284758249185828964745806757919),(305,6491138615640113003696900110884896),(306,309521584070576445756839034909),(307,1139543210299138205),(308,1414190210337841178),(309,33853944816845430664527916),(311,32040223802813787805122575),(312,1058470170803470504),(313,284745856257174233466464870422),(315,117570065252510226595323919),(316,131956832157786),(317,1139547609687761010),(318,71636972226331059042861204),(319,37783174906860529969782809),(320,14351832620417824284678),(324,1400975),(333,213862125977699),(334,1008903634921177121),(336,1121528813869998255),(337,58035080966592741019230241),(339,29319808829425377574379542),(340,39880734546849308383950912892602867738),(341,1085490668384796705),(342,2535585955985303265378411156332566),(343,4543799557759496850596632258363447),(344,128658297323616),(346,71947000857817277339220382600986361878),(351,63475320946320323218677814),(352,11289920813158069854226),(353,11806461178465904492561),(354,4125806661722910743014263376384913609589063714),(355,9150296712870456139806),(356,99517816004722),(357,1116992773347090489),(358,15053106169082507141192),(359,986406528108871734),(360,837769598330101906),(361,136905372786865),(362,9335174026812368273522),(363,950361788171845811),(366,247605841542286926641138581510),(367,990463861641951598581708914770),(368,1139543212648112304),(369,114859759342597481028821024),(370,8855419042361449373723),(371,37782510941170765541081120),(374,15052993577442018517068),(375,16108011703),(376,1040449724912812182),(377,8634085150470546735193),(378,139104396075227),(379,963203790936997240536834424849),(383,4612122900030191558685),(384,1135012671697158205),(388,1121528814138777714),(389,1121514519010951282),(390,6490985159134950370192605347315744),(391,9335151511563212128460),(392,4766938253766190357717882698653718),(393,4464634540575601393696),(394,8338914727845095194738),(395,14315123814493904920648),(396,1058472919582457970),(405,247603725516224686323537100806),(408,132504036835392),(409,1761313),(410,16980582641),(411,986406526297202802),(412,76473745650166570851860680),(413,8855225365589321105520),(414,5718927560394475298830),(415,1013393482733314071),(417,37361029557394780168056576227783341733437218488351),(418,1008905284121591904),(419,343045836467974861322638279214001950031894),(421,4326682165845732437578272700086630968409194527),(422,9664471073),(423,8892195421527541555231),(424,299607786041985620508739362830),(425,8855301933377975492641),(430,4868318102953192130084776423186457),(431,12618009843415447429145),(432,14429634695),(433,15705358563),(434,1139531116610953331),(435,75262495293066586417733690),(436,37782916774043986778521632),(437,15705333875),(438,1139534413400612978),(446,8043645209524696244251),(447,1012672734756945604285275889698),(448,918844285683703957),(450,126034796857414182844719159),(451,2398324453952576544793),(452,284755831075917288663650066470),(453,2398346975798534291481),(454,19647221500728248306376718),(455,2535600816705977789725482202652727),(456,26297162157928485549760538),(457,2765620475870003446369590026058253428591083552),(458,1058466323385000083),(459,66796509210442440751923222),(460,203965917265952),(461,1098996516981465202),(464,309521584070553929409513275418),(465,9298276029017134923869),(466,8486511185786645037089),(467,626470506329994801637519245342),(468,8117553798961654112403),(469,614090803521236691977627181143),(470,1139527816330846322),(471,123709756252193),(472,11806461178467179749408),(474,123707944321057),(475,14430027927),(477,614076294640216609290952581153),(478,5030631850959625915637973905571870),(479,11806479223652350337056),(480,963870386419859479),(481,3200501320853966764643850474150350518963355670),(485,1139547611365736648),(486,284753715345052498620269723679),(487,12618482751613226860566),(488,9335174027361318961352),(489,139103926231154),(490,136355147202680),(491,8634112154476527411223),(495,127007150432391),(502,1468229558448218118),(515,15532626932808100134920),(520,849264650346164774728439889952),(522,12618482721376321060879),(524,1139543212648005808),(533,103375185313602399407587400),(538,13758939278),(541,123709890822301),(544,9335174029561348718773),(545,1032479775902164654429017956383),(546,623994324093756131316914692244),(562,29319808829428677921341469),(563,8855491081260635725879),(565,623992510224929416717212721184),(569,139103322202272),(573,12470404365078758055954),(574,12470512453668838203410),(578,120410819158130),(580,117112149532786),(581,120410953375858),(584,120410684416114),(590,846853145309220564801958363154),(593,931043344219167655751412285492),(598,16108011584),(603,132506923581645),(604,1540347076943732806),(615,127008023134358),(622,9150296712869919252510),(623,14362820694),(640,76170591763467142023053466),(650,37782510941167465194053654),(656,16711614581),(663,121510733349021),(665,1020159315623764066093530308640),(666,1072180602567601174110311768096),(667,139103322218696),(668,1139547609218121885),(671,139103053611165),(672,111829918476942290041921591),(673,299610809352780439751368302624),(674,3514711),(683,36574286124867380446691360),(686,15906717873),(687,129208120270962),(689,15436898419),(691,1666451723256750181),(692,277330306866150144393750085666),(697,1499200),(699,3547447),(706,129207314751503),(708,2398324453952106733582),(715,990912325082046578),(716,15237528551280588808230),(721,1085494518957334697),(728,36574175444400187866800160),(732,8486367044206531452959),(743,127558852329607),(748,37783396492999085485949016),(749,74962293205176722878677106),(750,67706930159792552986853409),(753,1085496717511073962),(757,819754099772031030),(761,9298244509318241452204),(766,123616834470152191827386402),(771,75264524669136513130922184),(776,139104932823154),(780,139104060121269),(782,9335137998562219237521),(783,14362001441),(784,859166961513258265664530341919),(788,134154512908402),(789,124258908258418),(793,224307486441571),(794,1139547609620979900),(797,13724918087124272185396),(798,905311496300576916),(799,16108044518),(800,139104933027954),(801,136905641074802),(802,616562451916671906465533198450),(803,139104664330354),(804,139104664068210),(810,9150688572223633391731),(811,1135030266030686301),(812,76171514195260713998024819),(817,1058472916629209118),(821,27808651527870649867649046),(823,1121530463137374361),(827,8043744285425212391538),(828,105563720744993),(833,139103321694361),(841,29319808829438023770046493),(842,9150404801458388541468),(843,9003002017000365203609),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(851,15089887040847405711394),(852,3449143),(853,9298276025712023183453),(854,235851754471456),(855,3547451),(856,37782916774058281973399612),(857,136904701190297),(859,10551929453568162258958),(864,11806208971389213605905),(868,3514655),(871,26296202859679909463449626),(874,217710819360870),(876,3186983),(879,32040223802813787805122570),(881,118211057410183),(882,277328793864097631546246447120),(883,517286689366230118061172669833153459150879),(884,282280554095039643588122443794),(892,1139531116342124698),(894,3416379),(897,15237960912789815353375),(902,12214255646),(904,3547457),(905,3187043),(907,215511796105318),(912,3219811),(915,3252579),(917,132506251927705),(918,3187027),(919,3318099),(921,136905574195431),(926,1121528813870096557),(927,131957100593242),(930,14228717713),(931,118211795427475),(934,711649014735487006),(939,1053968766440915078),(941,1008911880251703329),(942,1080944184179867760),(943,61356343022191452939870230),(947,1646737),(950,277331515939561726010775109666),(952,1058466323385147527),(953,1116972981198831736),(954,1053922586415644778),(955,3579060201952221806617),(956,1843405),(957,16108044462),(958,104576695600647841765384221),(959,3416435),(960,3449203),(963,1085487920276807834),(966,1116998272919207993),(968,864778000343892001),(969,37782326473739374294351901),(972,126035128903319903525101618),(973,127008022683795),(975,29319845736432572427624479),(977,1139544860908757149),(981,37783211921946417352228890),(982,711652313672458273),(983,12765561280206010277919),(985,9335173996571838972018),(986,27808651527870649867649038),(991,9298240006262598221958),(997,309520072249192106574746091552),(1002,277331515939561726011110653986),(1007,98967590625448),(1013,123708481183889),(1017,139104932503705),(1018,309521584070535900715809177632),(1023,139103993176234),(1033,11806208973589243494429),(1034,29319808829440772280672285),(1039,36574286205931623916429337),(1046,123705662169118),(1050,32039338462675541940060166),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1058,129207784300683),(1059,1765467133854670854),(1061,981864992377716826),(1063,1008886590141939808),(1065,118211795402866),(1067,309519467786282299260091490318),(1069,9150449851753615007760),(1071,94905288935630121780789279),(1073,131956831666206),(1075,1134987379708313724),(1084,1008911880251637793),(1085,12987070831177367224352),(1086,9298167939323516395550),(1088,127007821758663),(1100,15772000427),(1112,37781108803955435071840278),(1116,1187983),(1123,2535585955985303143781221217329166),(1134,8043744286519219970071),(1136,7505115550092362133623752429551632),(1138,7896044216647773003834),(1140,12987052816778924843040),(1142,9298167937122211668057),(1148,1585333595798167584),(1155,1139531116678127770),(1161,309512515282083774287235506198),(1166,1000285777286429109445917474850),(1170,1171591),(1173,1139531116543623282),(1177,777502511240898437642916806682),(1180,1974484),(1181,120960977551387),(1184,16108011694),(1185,3383583),(1188,9150621011629736509529),(1189,32947139632030936394186758),(1190,1445722007819452472),(1192,10551947470165694996502),(1195,3449209),(1198,1058473471284658290),(1200,1139531116342476954),(1201,4464634536726706454560),(1203,8486484160886587252763),(1205,1135044010866090099),(1207,37783396492986989851140125),(1208,3383611),(1209,132506990280809),(1210,594245071879327059109264850984),(1211,792352958149339777467081490464),(1212,8043618185727237677083),(1213,129207382008018),(1214,616564261504849560192244039702),(1215,1736849),(1216,3547423),(1218,86441553801713007995387935),(1219,708131022280062442320593084447),(1220,8855301932278463569979),(1221,118210788794503),(1222,16108011627),(1223,10551947470165694996494),(1224,86441775180659589822799886),(1225,1139539913106628796),(1226,896295497529737232),(1228,11437526296992653131814),(1229,11806479192865622130736),(1231,626472622171607639805522198643),(1232,14430052502),(1233,10551974489564368805902),(1234,1139547610090717298),(1238,309514328670813196232205615135),(1239,1139547609016713330),(1240,1139543212648317130),(1241,19647258394216945615552526),(1243,1589839395187032124),(1248,3514721),(1251,3579082717203458818077),(1252,157786428899360),(1253,42041297796418856933272514776873041942),(1256,3383643),(1258,2842939),(1259,2580767),(1260,707150362641645626),(1261,37783211917454912755327005),(1262,8265136760946588352608),(1263,15101305051),(1264,16980386013),(1265,16980385952),(1266,19647258443765338347929626),(1267,3383607),(1270,2629943),(1271,9187523489386238115992),(1272,2312442301262406305528384630046738),(1273,26297162157928486757777430),(1274,16926990787607296603275286),(1277,26599578080260235488083990),(1278,3383639),(1280,2547999),(1281,76473561092630749182853276),(1282,139103053766856),(1283,9150593984536427307062),(1285,3416445),(1287,9150593972441799458873),(1288,36574286124867380379582496),(1289,139104932528242),(1290,29319845722916825407553568),(1291,98416425255046),(1293,18136064257745605194104854),(1294,1139547610090455154),(1295,1062978720179241074),(1296,3416411),(1298,138553565610096),(1299,139104932921458),(1300,136901345615986),(1302,1085494517078286505),(1303,940931153109499728499986358304),(1304,120960977617035),(1305,131957100101662),(1306,8486484121853924925523),(1307,1139531664151781490),(1308,8486340029205837258813),(1309,7084369466306188484638),(1310,8338874179505261527154),(1312,1017933926738837618),(1314,1058470171004756141),(1316,16108044391),(1317,8486340030308973068315),(1319,1085466478122352670),(1321,138554573168812),(1323,287236849089221411937397956634),(1325,3383667),(1326,3039553),(1327,5050916748228279694518374927663136),(1328,37783211921949166198521888),(1331,3039543),(1332,118211057139847),(1333,309519768837001462063827255318),(1336,9298275992726473170974),(1338,1035945575596540038),(1340,130306356625550),(1341,113643491624268673533354039),(1344,16174973132),(1345,37783211994004011390222378),(1346,129207784136843),(1347,129207314727054),(1348,792356587177400500631468638240),(1349,1139543212648317098),(1350,1666466560019808306),(1351,11806208973588706598929),(1353,1139544862318485724),(1356,1139531116342493384),(1359,139100838338653),(1360,139104060407989),(1361,11585073225236054728730),(1362,8855301933380123099169),(1363,1103499570611110003),(1366,9335169526511208620205),(1367,6789108968389319221393),(1368,129207314825370),(1370,124259109585010),(1372,74960116241692341310070841),(1376,118211728736455),(1378,12885426206),(1380,71032472414028946530689139),(1381,121510196510920),(1382,1135044010866016371),(1383,9187577554025263587538),(1384,1121530463741853896),(1388,157786428866592),(1389,9335137998015349252265),(1390,127008761372838),(1391,120410952876146),(1394,1139528917520367730),(1395,16712106153),(1399,284754017687187866718277197846),(1400,27808651491856696322809878),(1402,309504657042854804172140847118),(1403,15503794342),(1406,139104597278893),(1407,26296202859679909463449614),(1408,1139547610761887858),(1411,3579064714900315308054),(1413,3579064684661128249358),(1414,10551803340134145040406),(1416,131956831895610),(1417,12765709902292852490266),(1418,240188176272918688670088126495),(1419,129207784661162),(1420,111829881506892948957519927),(1422,1121528813870293106),(1423,14020646993489933729852),(1424,139103993348301),(1425,544759813427198308464242081834),(1429,542278794823679445675146977338),(1431,16926990841650492131721238),(1432,129204025663563),(1433,9298244509318241558704),(1434,26599578134303431016497166),(1435,3579064684661128249366),(1437,11437499272096421175334),(1438,15503909014),(1439,129207314366606),(1440,10551929453568162258970),(1441,8855477610053501239440),(1442,9335038901779036323954),(1443,1121528813870399654),(1445,86445058993852977741291542),(1446,9298212975316300472413),(1448,12617969311018801094687),(1451,542278793642921171429886263318),(1453,136904701657257),(1455,127008761045127),(1458,187),(1460,12765561280205473407007),(1461,1058466873409683661),(1462,309521584070553915114050027549),(1463,1121530462801936498),(1465,837768498281513018),(1467,810742502202261534),(1468,11437373169657520209951),(1470,864790096045736000),(1471,1058473471284396146),(1473,3514715),(1474,1666456664415027250),(1475,1139539913509036205),(1476,8265123232005697019962),(1478,968389932053233811),(1479,1085496717980590253),(1481,9335174025712856998109),(1486,9150593972440189042721),(1487,1558357077675171922),(1488,1121528814205984944),(1491,128658296782878),(1493,9150449851754554531870),(1494,139104932921525),(1496,1040451375120064627),(1497,9150666030035837517881),(1498,1085494518957662409),(1499,96718677800160054364004384),(1501,1121523315976626377),(1502,127008023060630),(1505,127008022667399),(1508,1139534964968824946),(1510,1139534962686836850),(1513,1139544862318485692),(1514,1085496717980950733),(1517,309521584070576447957808676896),(1519,9335169526508390031475),(1520,1819510327235371014),(1521,1450155),(1523,127008761258150),(1525,3579082699059637731350),(1528,9150593986729276547159),(1529,8117553798412569755763),(1531,96718677800186443045756969),(1532,119861197480051),(1533,284753715308100463677694885914),(1535,10551974491763392094230),(1537,9298240006267967209642),(1538,131956831944768),(1539,1116991675178483832),(1540,136905372786872),(1541,138553901154417),(1543,37783101264017565484982304),(1544,138554573111420),(1546,124806650757288),(1547,9298244509318174343337),(1548,9298280541963484291187),(1549,9150404784419448447030),(1552,1121528814004502732),(1555,139104932765880),(1557,9298280541963484373107),(1558,1139539913106604205),(1559,128658297012282),(1561,11806479192865622130720),(1563,11806479192865622065184),(1565,1139539913509396685),(1566,1040418382992457758),(1567,11437499272096421175318),(1568,1139543211641249949),(1569,1139539913106366621),(1572,12987624843752468348960),(1574,981883686357368922),(1575,8043645190834743615543),(1576,960671696029296940649682370594),(1577,8634085138376321482785),(1580,11437373169657520111647),(1581,5050916748228279694518374927654944),(1583,11843201538727830872090),(1584,11806208974138932191257),(1585,94911671576630870917136428),(1587,1058470171944370350),(1588,120410079993883),(1589,16712007737),(1592,131956428595296),(1593,131957100642400),(1594,139103993348269),(1595,1117024664487215319),(1598,284753715345052498618726211606),(1599,9298140900131283918875),(1601,11584893080700599877643),(1602,1139547611030405333),(1605,123617129618052973334986786),(1608,990912328974811250),(1610,1058466873409724530),(1612,1585335794821455904),(1613,129207382007955),(1614,132505984000157),(1615,129758144454826),(1616,173179591688224),(1619,11585046203638290464813),(1620,6789108968389319229585),(1622,131956832206944),(1626,138554170458236),(1627,128658296766492),(1628,9187537021625127215218),(1629,128658297274458),(1630,132506923409578),(1632,777474102996887604790609461278),(1634,129207313866835),(1635,9150666047630171045977),(1636,9150593984536695742522),(1637,9150593986731289845789),(1638,981871590654828571),(1639,1585320401054195729),(1641,136355549855864),(1642,8302021227051413110817),(1644,1080990364205138054),(1647,183),(1650,544749839051600474697813344396),(1652,128658297061440),(1653,9150670557278186627245),(1654,9298023790046486437952),(1655,159),(1656,7084401006901038776476),(1657,1058472916428152946),(1658,123709487759474),(1659,8338896710697806643314),(1660,7859263322892843270280),(1662,193),(1664,27808651527885493341773846),(1666,1040455773166362759),(1667,8265123235304366096417),(1668,75264524651112766155096154),(1669,11437526317883373985814),(1671,1035907086716248113),(1674,1008911880251736097),(1677,1010272715659251607974130942004),(1680,16980385825),(1682,131957100331066),(1683,309521584070553912365539541018),(1687,8782716688776668839248514517295126),(1688,11806208971939439173661),(1691,96768433111182),(1693,1121528813870227632),(1694,1974477),(1695,4543710409148386094868209466605594),(1697,7932964726946336424000),(1699,15200680102428179562528),(1700,299616249518986732075724759071),(1701,10551803340134145040398),(1702,1040451924875460755),(1704,9187564045425672847533),(1706,139103321718941),(1709,215419400557778545337688121373),(1710,284752505349182113926925770781),(1711,284752505349182113926925770778),(1712,12765664862997775466522),(1713,139104932823221),(1714,284753715308032908034016804895),(1715,11621840609843316252698),(1717,1558366973212639306),(1718,5801351036498143792124092439855135),(1719,139103321694353),(1721,139103321661585),(1722,12885426230),(1723,76473450479735696445317318),(1724,916113412467674390415538610231),(1725,27506087995559712257204238),(1727,15772434571),(1728,129207314342035),(1729,128653330358300),(1731,8633940996796946661425),(1732,9187564043223227007144),(1735,1035933474257379361),(1736,1139547610426384498),(1737,1932094823784398922),(1738,136355146301553),(1741,176478126538784),(1742,37782510927659966658904096),(1743,1974473),(1744,131957100298294),(1748,5821678020403071053908916688052250),(1749,131954281111616),(1750,131957100380224),(1753,9335110967620351402099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225446189871159 0x261445a43d991ea 0x211a1edc8fd113a 0x1df43fb42298452) (w 0x1fda1eec085111a 0xddc4b7824f010a 0xf8e26a82a687c3 0xb21f2c0e3101a)) (q (w 0x223440088fb064a 0x102e6c1880887cf 0x1d3a206c50b17d5 0x2612051c0a30e06) (w 0x366c5db41d183a2 0x24bc2fb8928881f 0x10962fb89028847 0x10ce324839d17a5))) (q (q (w 0x216a21bc9b711d1 0x10fe1e383c50532 0x2a2207c4d5081d 0xdd4127444983b6) (w 0x19540ff82b2889f 0x2f7c20c8bd30c3a 0xddc55141ff8bc2 0xace464889b126a)) (q (w 0x33da20cc377049d 0x23b4102821b029e 0x242c2af8b3713ea 0x38c10d84de829f) (w 0x244c0a7446181a2 0x53e192813508c2 0x46401b80bd0205 0x1bc26f40bd823e)))) (q (q (q (w 0x1e1438883c68207 0x11a609a8b0a88c7 0x1a441428af70a7d 0x7fe2f0806303fe) (w 0xd6c12182630655 0x250c37e86a90e0e 0x263c0c386c50d8e 0x98e59780df01b6)) (q (w 0x332410a872b1695 0x1c1c38581d51286 0x22cc44280e501c6 0x1fda0eac4df113e) (w 0x1a4c2f585031886 0x223c5038393004e 0x80c12e81e7057a 0x15bc56d86d50e4e))) (q (q (w 0x4c23a85b50bfe 0x137c0ea845b00de 0x9520eaccdf00de 0x137c07188a71992) (w 0x1bc26f847508b6 0x79e66f889f110a 0x261c15e80e303f9 0x2424464889b124e)) (q (w 0x34fa0fec475026a 0x281c26a82bd064a 0xb0c1b9891c842b 0x2a60ed806d0152) (w 0x1edc3ac80750e22 0x384234845f11f2 0x223c448883701ba 0x5f410a83cd18fa))))) (q (q (q (q (w 0x13541e64255826a 0x95444388bd050b 0x1bc26f845b03fa 0x75666f81d503ce) (w 0x1f643fc872b068d 0x11d440f80e313b6 0x22d4317806f09be 0x75444f88b3110a)) (q (w 0x261410e41e799be 0xacc38086c912a2 0x1b3a0fec1351136 0xf8444e82bd064a) (w 0xd1e23a813504aa 0xd1c443816f1195 0x7f4037816f89be 0x7560ea8cdf03ce))) (q (q (w 0x79e6208a371829 0x4721a3c53d1271 0xd1c22d88a71992 0xaba1c9c8851166) (w 0x2214115839308b6 0x227c459806f19be 0xb245e642af82fa 0x2d7c33b85db0593)) (q (w 0x157c56d8b8f108a 0xdd41f2439380de 0x1c1c2e0830d06b2 0x1b144a18af10dfa) (w 0xf8609a898501c6 0x17043ac829102a5 0x201c26a881482a7 0x120649388951206)))) (q (q (q (w 0x1c1c186850b07c9 0xf864c283e11286 0x119447481531629 0x1edc3fb850b06ea) (w 0x223c448889b140e 0x137c24084df07c2 0x151450384b882a7 0x339438080e30c52)) (q (w 0x1541ac81fb0016 0xa3411f825700be 0x83c51683eb0896 0x1a2c33b836f0aba) (w 0xd1c1338c41075a 0x115c49c864702a6 0x117c157813508b6 0xee41c9806f09be))) (q (q (w 0x2e0ea8cdf02fa 0x1d3c22d88f91179 0x221c46489851286 0x337c03784df0016) (w 0x332443d400b855e 0x8b43504055914e 0xe0c1e48b7914f6 0x18e4388857712ae)) (q (w 0x1d643a98543025e 0x154284814d1422 0x22a426f88a71992 0x4fa02ac8b31076) (w 0x15202fc1250602 0x2214115805588b6 0x2c0ea889f116a 0x53c44e415399be)))))) (q (q (q (q (q (w 0x168c33b414f926a 0x176c49c848901a6 0x157c5c7884516be 0x242c0a6889c81a7) (w 0x8f43a8410b8216 0x281c447850910f6 0x38c489422d826a 0x8b6116889484cf)) (q (w 0x38c4898515141d 0x4d40858377045a 0x38c26a8b36845b 0x221c46488bd055f) (w 0x4d4069845b045a 0x75403784df02a6 0x2e0098cdf0016 0x116c47d88f911dd))) (q (q (w 0x137c5bc86f51382 0x22ec47d832500de 0x229466f888d057a 0x2fc458340d38016) (w 0x28b422d83eb11de 0xf9c1a38a37189a 0xee403784df11ba 0x22ec452817d006a)) (q (w 0x34c0058cdf111a 0x103c22d88ee81a7 0x34c47e806f09be 0x22ec47d8cdf111a) (w 0xd3a005c00b114a 0x2c0be80d388be 0x54e0378cc88017 0x6340eac4d50205)))) (q (q (q (w 0x225c5d9824c845b 0x229a1c9ccdf0016 0x54c459822b031a 0x263c13b895087c3) (w 0x1a7c16287851302 0x8745974277857a 0xdc413b83210d9e 0x15bc14c80f706e6)) (q (w 0xd2a10ec2bd026a 0x11d41e6825d0536 0x226c15e890909be 0xf842fb856f00de) (w 0x358213bccdf0726 0x37428389d1106a 0x9c3a7807700ea 0x281c47c846918fa))) (q (q (w 0x216c41b806f09be 0x4d42b78325141e 0x16c4081402787c2 0xd2e3db87c30537) (w 0x8540718ccf111d 0x25440688b3d09be 0x1c1c38789431382 0x9c1a582990792)) (q (w 0x9e1f0813502fa 0x25fc3fb80cf1951 0x11d463e869301a2 0x283c03784df140e) (w 0xd2e18d83250596 0x8541e6818d111d 0x9c1a5806f09be 0x17dc1f0813504ee))))) (q (q (q (q (w 0x9e66f817d0726 0x23dc477829b1119 0x337c005802711f6 0x24542fb821c804f) (w 0x85644d88b310c2 0x35cc3c6833f165d 0xaf433a82150f9a 0x22cc44d81fd026a)) (q (w 0x7c26c822883fb 0x2d44099812f0982 0x11d45a080e318b2 0x279c4fe806f09be) (w 0xa641e487071286 0x1ee200fc83b0ade 0x8ac00f821588ba 0x9c1c981fd110a))) (q (q (w 0x37441a401f99be 0x10c4a88d610a22 0x1c1c384894313a2 0xe34547807700ea) (w 0x1bc3fb84df06ea 0x216c41b80850532 0x17dc09a81fd064a 0x3584288883483fb)) (q (w 0x1c2406e89d10086 0x4fc03b80750e0e 0xa641ba838d1a62 0x20dc04287b70fee) (w 0x1bc26f8d5f026a 0x117409a85f703fa 0x9c66f8393003e 0x279c46e8c3e803f)))) (q (q (q (w 0xa641e4870700de 0x23f20fec88d11ee 0xf9c53581d313c6 0x1f0403784df11ba) (w 0x23ec446832503fa 0x337c013801f114a 0x2241e7401f8016 0x1bd400984130a8a)) (q (w 0x38c3108c3f09e2 0x11d466f807b141e 0x2e74683887901ae 0x69c30f817d00ca) (w 0x7da013c01f0666 0x299c4704089821a 0x64c1dd89e3187e 0x1ec15e83330c3e))) (q (q (w 0x1ec071821508ba 0x68c30f817d19be 0x7e013801f0666 0xe12013c0e30205) (w 0x261436786c50cc2 0xaf403784df079a 0xdf445d8573110e 0x7c2b94103913e)) (q (w 0x17dc04188c28347 0x21e445e850900d2 0x2de4645876283ef 0xdec12e85770406) (w 0x35e452b85f70f0a 0x7dc4f188cb0c5e 0x1ec15e8d490026 0xccc30f84750346))))))) (q (q (q (q (q (q (w 0x232446281030326 0x22fc45d837d113e 0x15bc0be801f107e 0xf84457401f8016) (w 0x7c0388cdf0016 0xa9c10d8cc68207 0x225c51e84610022 0x337c005800f120a)) (q (w 0x4d400f855f00e2 0x3a410d400f8206 0xdcc35382ec8347 0x312421f85070aaa) (w 0x7de4848861122a 0x3240e58177023d 0xddc1ba814f0d2a 0x47e165831b19e6))) (q (q (w 0x3240e580bd0c55 0x10341ab8695056e 0x68c26f81f7023e 0xc6c190831d0596) (w 0x1c4484813502fa 0x1d3c38386c50dfa 0x21143b989511286 0x226c230801316be)) (q (w 0x157c007810319be 0x1d143e640bd803e 0xadc14c8be7156a 0x27d459783c9040a) (w 0x25444a18707017a 0x337c2af889b08c2 0x3c0818135003e 0x76c628843e817b)))) (q (q (q (w 0x2c2c3ac80750e22 0x20dc44887b70aaa 0x23e43748250829f 0x2abc3fb41778526) (w 0x53c08f817708ca 0x281c15380d101c2 0x20e40d180a509be 0x283c196832f1122)) (q (w 0x1c418d83250596 0x3c081813519be 0x157c4228b5f017a 0x281c0c6411f803e) (w 0x255c11a414f911e 0x81436382b716fe 0x11844fa89850d9e 0x137c09a855f029e))) (q (q (w 0x5dc08f801282ef 0x40c00780bd00de 0x3e66f801f00e2 0x2f6007800b1a49) (w 0x1bc26f8cc70075 0x4d466f800b120a 0xc946d0403b817a 0x53c2d884248207)) (q (w 0x365403784df0206 0x3c66f800b0076 0x47e048833a8077 0x2ac1bb83d3125d) (w 0x7c005806f09be 0x2f409a800f19be 0x361c1e440ab8076 0x102c49487071ade))))) (q (q (q (q (w 0xb42fb89131286 0x40c6d080e3130a 0x2ac6ca806f09be 0x2c00780bd0076) (w 0xa6c477400f99be 0x1cfc47d88f700e2 0x2c66f800f111a 0xee2b9800f803e)) (q (w 0x22f403783e309bd 0x22ec00f807108c2 0xec44388c9113e 0x17dc461403b801e) (w 0x3c462803b0157 0xe0411d400f8016 0xee2af8b7f17ce 0x157c5c382c90ced))) (q (q (w 0xa4c15c826e817b 0x2fdc4cd885f06b2 0x61405e806906ee 0x279c36486fd0e0e) (w 0x83c62c86f50de2 0x211401d85dd040a 0x283c009845316be 0x21e448280d711fe)) (q (w 0x1d6c0328b9d1a0e 0x2c2da80710abe 0x7c0be86790326 0x337c03d80e3034e) (w 0x1ee00783330c3e 0x5f448285f718a5 0x5f40444103834e 0x40c0be867908ba)))) (q (q (q (w 0x1ee005800f00f6 0x1d9c50f81c70889 0xec10780bd050e 0xc400980c908a6) (w 0x157c3ad8879117a 0x5f433c819300e2 0xccc03d800b003e 0x1ec46280ab001e)) (q (w 0x3e417b400b8016 0xc74380869f0d92 0x3e14a8291020a 0xcf200fc0bb0599) (w 0xaca01dcac900e6 0x57c09082f51ace 0x137c0718197101a 0x226c484806f057a))) (q (q (w 0x108422b8cdf1166 0x1b1c0e1407b8016 0x137c07180a716ae 0x10840a9888500de) (w 0xc9409086ce8113 0xc0444e815f057a 0x150c44e40ab86ee 0x2ac05ec4d517b6)) (q (w 0x2842818a050157 0x115c03784df07be 0xec27f41038842 0x2ac26a85030142) (w 0x40c03782f509be 0x108422b8cdf0112 0x29aa01dc07b0016 0x137c03dc90b01c6)))))) (q (q (q (q (q (w 0x223c507806f05ea 0x337c005803b114e 0x834039808c8077 0x38c0cb880d0a5e) (w 0x284281806f09be 0x242415e801307be 0x22621088b31136 0x2812053c0e3014d)) (q (w 0x14c43fb8d4b0b0a 0x221444b85d9113a 0x1d643a98981014e 0x1bc26f84d511d2) (w 0xf7c00940ab8a06 0x2ac0a7c0a10207 0x277440140ab8842 0x137c0718d5b14d6))) (q (q (w 0x4c1ef80a100de 0x229c4478a0f057a 0x337c01d80890156 0x7b201dc00b0842) (w 0xc646338b5f035a 0x1084002803b0abe 0x48459b403b8016 0x137c26a80e316ae)) (q (w 0x232466f888700de 0x2c210803b117a 0x6c40c781648077 0x14944f1815b09fe) (w 0x53a044c0050842 0xec055c42113be 0xdc67c403b8016 0x25ec0508bf30022)))) (q (q (q (w 0x2c21084590a5e 0x34543ad83330326 0xde0be803b10f2 0xf7c0b2c52f0141) (w 0x157c2108c6708b2 0x5f468a8879006e 0x53a01bc03b0016 0x33540a7c5270842)) (q (w 0x2c01d803702fa 0xee1d78678806f 0x5de45988e9114d 0x7e4878855003d) (w 0x25843c68a6b1269 0x12343cd80d101d2 0x2b7468281eb1a9a 0x3a644d8005176a))) (q (q (w 0x50c37c84871271 0x6145af8772830b 0x5020d1c00506d6 0x279c035806d17c2) (w 0xf1c07b87070262 0x1d642a941ad857a 0xa4422f87cc8387 0x76e01c81c2838f)) (q (w 0xbdc4a189810e9e 0x71c353869f0dca 0x38c43089150bfe 0x226c18e8321126a) (w 0x3dc09681ac838f 0x226c4308321038e 0x24d4535893506ee 0x38c0cb880d0346))))) (q (q (q (q (w 0x4c15e80e909be 0x15bc45989091136 0x2c01b8cdf06d6 0x199c1b78a9e81d3) (w 0x1d4c3cb83b102ee 0x38c0538d2f0e16 0x42412b806f09be 0xe2084c153000a)) (q (w 0x1bc26f8c5906fe 0x1c442bb89c10792 0x199c2ab87970f2a 0x42445a862f003a) (w 0x54c442822b0026 0x337c454883b114e 0x76074800b006e 0x1fdc0c28b5f1071))) (q (q (w 0x426002836b06ea 0x1b45ff80171a95 0x904121894303ea 0x48c1e389e50e0e) (w 0x11c2248078802f 0x2ffc6a5835901c2 0x1d6438889810d5e 0x6143fb812311f2)) (q (w 0x22440028839014a 0x4245af8325106e 0x137c50783250026 0x3a466f801d00de) (w 0x54e005803706d6 0x225426a80e30275 0x270447c413b9206 0x4241e281778e1e)))) (q (q (q (w 0x23e2084c06f09be 0x424053c0a70ea6 0x42603784df09aa 0x1be43838aa70199) (w 0x4844f38531030a 0x357469f8b791006 0x1bc0be888f057a 0x3340848012819b)) (q (w 0x7403784df02a6 0xdc074800b19be 0x1d4c201822e819b 0x17fc47c8b070626) (w 0x305a084c4d50c5e 0x72c22b803d054a 0x424068811b0232 0x142b788390192))) (q (q (w 0x9943fb8377017a 0x4c5af84d5113a 0xc6c1658a0f064a 0x337c00e806f09be) (w 0xdc1b580e90016 0x29c44e403d819a 0x223a053c4d50fea 0x33401e80a700f6)) (q (w 0x3a400e806f09be 0x17dc496401d99be 0x8c3ae403d924e 0xf4192813b0bee) (w 0x34943bd84df16be 0x337c00e8da118ee 0x2c002803706d6 0x1ee0be82aa803b)))))))) (q (q (q (q (q (q (q (w 0x314c0d38c71003a 0x7601b817d003a 0x38c26a8123166d 0x1d3c0358280817b) (w 0x9615e8551004a 0x72c3dd8ad905ed 0x1a7c012850302ea 0x38c26a836f06f6)) (q (w 0xca418f83270286 0x22fc05e87fb0192 0x1d4447c4025907e 0x1ae31782bd0f32) (w 0x221c46480250f19 0x232c317806b0102 0x135405e87fb030a 0x2d7c420806f09be))) (q (q (w 0x15cc44382bd0026 0x227c005800506d6 0x22f401b88c31192 0x36ac0be82ab003a) (w 0x7601b801d1186 0x14c41dc8a2d03cd 0xbb423e8b34804b 0x7d435380770e5e)) (q (w 0x146c28b86e505ba 0xc841208243002e 0x78415d82b91392 0xdd40cb8bff005a) (w 0x28b200bc0e30246 0x301c3b9806b87f2 0x14c451b83b90b2e 0x782040c00502d2)))) (q (q (q (w 0xa3427e823f0242 0x163449c860d090a 0x1dcc048821707f2 0x4c22b852f0b2e) (w 0x2034040893506ee 0x1bc26f80e3002e 0x2454274817d0bfe 0xdc49388b310c2)) (q (w 0x20600580051136 0xf205ec3ed0939 0x2e744848cdf0102 0x20600e803702fa) (w 0x28c40f781f11481 0x32624585310b2e 0xc5406483fb0049 0x191c05f810e804b))) (q (q (w 0x114449c8b451256 0x2fe0058457140a 0x28543ac85bb0295 0x3261bb88e9086e) (w 0x18b425882eb05a1 0x16442428313057e 0x115c21a858d07d2 0x20e404883f9042e)) (q (w 0x140c28e87f70b2e 0x227426f80130192 0x22144488895140e 0x23a2064c005059e) (w 0x28e07184d50146 0x33627e81210299 0x13f4074c4851271 0x140c26a814d0242))))) (q (q (q (q (w 0xc9403784df0146 0x337c01b80bf0192 0x2fe005801d0102 0xc3440180d10055) (w 0x5f42458025099e 0x229c66f801d0016 0x1ac1a24025817e 0x14c42cb8a37109e)) (q (w 0x9426f802d1006 0x740be81690772 0x223c453800b000a 0x9666f80bf141e) (w 0xfb411384d90cd1 0x1cc436e849d0416 0x4b4123806d0e4a 0x2d0462c80190262))) (q (q (w 0x1bc26f80e306a2 0x250c4f389fd12ae 0xddc5db87070e16 0x223c50780251216) (w 0x15bc05f88a7109a 0x740408cdf09d2 0xdc6d040258016 0x1ae66f80250057)) (q (w 0x3494207811d0845 0x1ac19280a30a06 0xdc03784df09aa 0x31cc012801d0102) (w 0x31c2012c037004a 0x9462981a700f6 0x15cc012c17d006e 0x2ffc64e87fa80d7)))) (q (q (q (w 0x140c47487591302 0x135407180e9019a 0x17dc462806f09be 0x230c464889f003a) (w 0x1ac44388bd006e 0xd4a00ec00b004a 0x7443c85f708be 0x5f401288c3117a)) (q (w 0x9622d801d806e 0x2a22035c0371a4a 0x17dc0e987071b0e 0x30fc04a840b13ce) (w 0x1dec1928b5f1aba 0x1ac6d080e3007a 0x11cc0128c7709be 0x337c005800506d6))) (q (q (w 0xdc1e9801d006e 0x337c015406b803a 0xc946ca4025804a 0x48c205402b9766) (w 0x1ee180813f1a4a 0x130439284d907d9 0x64238824716a2 0x48462c84fd03c6)) (q (w 0x4fc1a889e713fa 0x108c5db83770e0e 0x1ec2938d25007a 0x1bc26f80e30056) (w 0x15bc035845b004a 0x337c00e80370016 0x7422d8daa804b 0xec01280371186)))))) (q (q (q (q (q (w 0x2e0be800b003a 0x762b183b3133d 0x22940928b8909dd 0xee1418062804b) (w 0x39438389d1004a 0x2a2c459801d110a 0x26c42108413133e 0x26201ec00b0ac6)) (q (w 0x35da035c50b06ea 0x2fe41f4853f088e 0x158c25b89b10842 0x20412a84de8103) (w 0x226c446806b0fee 0x104c545823f111e 0x742b189b10842 0x23ec035880c8103))) (q (q (w 0x25c438380e5061a 0x132a04cc12506b6 0x13c40688471088e 0x1c043648b8302fe) (w 0x4d45fd835b09be 0x26c42098a8b047e 0x23ea05fc2bd0ac6 0xaf404c80bf0076)) (q (w 0x108401e801d0102 0x2a2c4d8823f0826 0x760058563133e 0xee00e800b185d) (w 0x92201ec00b07a9 0x20600e800b19be 0x1a9c03a8295030d 0x138418b81d901f2)))) (q (q (q (w 0x1e7c3e38507027a 0x11441f4849b08be 0xaf41928b2f08ae 0x243c127837306e2) (w 0x9ba04cc13510aa 0x25c44cc835b040e 0x33c0bc40c993ce 0xfa402b8061019b)) (q (w 0x367c228853f0852 0x166c203870a80af 0x1a7c27080330586 0x265403a80f9062e) (w 0x113422f83eb0f3e 0x2144131805700e6 0x2642fd87e5121a 0xc945978233050a))) (q (q (w 0xdcc1b8836f057a 0x4d41278375196e 0x320c0cf40339976 0x61c36282950dfa) (w 0x15e09a82bd131e 0x1c1c07c82c30d3d 0x1f1c02b80c90092 0x243c42a891908be)) (q (w 0xdcc1b88325057a 0xb0a024c135049e 0x25c434f80790e0e 0x21441ad80f904c6) (w 0x17ec2e08417121a 0x37c06d80330092 0x93c597837106e6 0xf41928cbb026a))))) (q (q (q (q (w 0x20415e801d0016 0x7400582b10076 0x48448389388067 0x15e06880b28093) (w 0x4ec26f8049165e 0x1861248325057a 0x1bf43bf80c706b5 0x1994270856880f3)) (q (w 0x1c243c783c90cce 0x14c4347862d00f2 0xdbc1b883731472 0x214419282bd049e) (w 0x13544e540798bf6 0x137c298847101c6 0x4840248a4b0df2 0xc9403085fb00f2))) (q (q (w 0x2c0be8cdf0492 0xec019803d0bfe 0x2c00e82b1003a 0x740058b10803b) (w 0x13245c68cd88067 0x2504422836117f2 0x2cbc06885631642 0xaf413c8135064a)) (q (w 0x337c073828509be 0xcc6698cad04f2 0x6ea019c01d0016 0x331c25c403b8532) (w 0x29a454c83eb09be 0x47c3ae820d150e 0xf621080050046 0x83439d86af02b9)))) (q (q (q (w 0x126011811f007a 0x28424680b51409 0x252426f877119b2 0x1242fc818d0b62) (w 0x337c07382bd064a 0x158c6698b111282 0xcc6568421000a 0x137a019c01d0016)) (q (w 0xcc31f40499682 0x1a7a00ec00b003a 0x1b9c42f40338502 0x1c244b889d11416) (w 0xaca030c3770e0e 0x1aac09a83b31942 0x1a0203cc8b311f6 0x25c4505835918d2))) (q (q (w 0x122040c7070e12 0x28427f87710242 0x1b243ce86810a06 0x226c082870112e2) (w 0x2046198c370766 0x172c2e985d5047e 0xddc00980790842 0x158c48a88b3126a)) (q (w 0x1992024c5b50016 0x154c3a9895712e6 0x1e6284867b0baa 0xa3c03c86ad0f4d) (w 0x337c115821f0a12 0x20f203cc62f0a12 0x26600283950ee2 0x44c2088cc50979))))))) (q (q (q (q (q (q (w 0x221426f8cc901c6 0x2db43fc40b38456 0x2cc3b880991656 0x22942108cdf110a) (w 0x22d4317801300f2 0xfa203cc01d0092 0x2ce25b84570e8e 0x174c05986e303d9)) (q (w 0x88c13740b3908a 0x1abc4c789991266 0xdc415e89810aee 0x2ca05ac24f06e6) (w 0x2d43a48b690826 0x1c1a059c0130b6a 0xc940c383c90192 0xa5422f87ce818f))) (q (q (w 0x19a427081cd03ea 0x1e5c283850504be 0x1fbc06380b50166 0x93c119837106e6) (w 0x5bc44e82bd064a 0x31fc48b886519be 0x2c2b188fd1242 0x1e400e80490b6a)) (q (w 0xefc19786de8167 0x2984448804704b6 0x1f2c20c87ab00c2 0x18bc09a8509118e) (w 0x15d42cc40b586ee 0xc945db812b0e0e 0xddc31788f3111a 0x2c0598cdf016a)))) (q (q (q (w 0x1e400e80490b6a 0xc04090824e8167 0x7b424683951562 0xc9405384df0ee2) (w 0x1e1c28040a7800a 0x1ea435783590242 0x227460d83770cfa 0x175466f823f014e)) (q (w 0x4c21085cb0ba6 0x12403c80b317aa 0x12600e800b0ac6 0x106403cc3b3111d) (w 0x74485890901ae 0x29e0248013114e 0x20461983b3141d 0x172c2e985d5047e))) (q (q (w 0xddc00980a70842 0x158c02488a71216 0x9e2024c01d0016 0x2c6698cdf016a) (w 0x158c5888c110312 0x1242da801d0016 0x4c09580788103 0x242c317859306ee)) (q (w 0x229c4848901120a 0x7400580490102 0x2c00e8cb50093 0x2c02483d4803b) (w 0x37c3cc801e80f3 0x1c24098812d080a 0x4ac3fa8a6b14c2 0xaf41928bb70832))))) (q (q (q (q (w 0x1e43178cdf0492 0x124617801d06ee 0x2c02482b10016 0x334c00fc45b003b) (w 0x1a0c40240498016 0x1fa40ef889680f3 0x2c444c4810d0766 0x5f431f80891282)) (q (w 0x29e17780e68103 0x2ce58881350466 0x2042fc80790fc9 0x29a03ccb1106ea) (w 0x4d40598079049e 0x2c440be808904f2 0x2c00f8c110c7e 0xf12024c049003a))) (q (q (w 0x2062ea807981de 0x39a053c8590ed9 0x334c19280b38766 0x48c28f40b59282) (w 0x314134874b026a 0x1994300840504d6 0x15ac218897112ae 0x1e425087070e16)) (q (w 0x2d43fa8c3314c2 0x18bc5888377131a 0x152c024801f19a6 0x35d200ec00b003a) (w 0x26c421088bb017e 0x227c005856319d2 0x74602801d1196 0x1e1c3fd401f8016)))) (q (q (q (w 0x4841be81230842 0x2c6748c05113e 0x11c4a54049803a 0xd6c589867b01be) (w 0x2e0c3ce817f0302 0x1e0c52d89810d5e 0x1b7a023c5090f0a 0x2c4c332804f064e)) (q (w 0x1bf4510895706b6 0x15c406086c50d8e 0x11c423c80470c2e 0x349c1d0837906f6) (w 0x137c66f8887057a 0x22fc41f8509010e 0x23042fd862f113e 0x25c43ce867a808f))) (q (q (w 0xaf4591835b0a06 0x8fc2ea8cdf110e 0x22ec21085d30b96 0x227c2b18049008e) (w 0x33a4464801f0c5e 0x3014198800b003a 0x266200ec00b003a 0x25341e2401f840e)) (q (w 0x12656084cc808f 0x137c027c85308a2 0x250c0bf8b4101a2 0x21e44280e50e0e) (w 0x2d61b18bc91271 0x2fe1f7885307d1 0x602054c0750151 0x27c418140c18d92)))))) (q (q (q (q (q (w 0x7c34f40c59a16 0x31406f80f9015e 0x56a00fc133025e 0x108453a80af81d6) (w 0x15b42b5867c818f 0x3254281867e8193 0x290431483630c5a 0x1bf45058357056e)) (q (w 0xa945b940cf8916 0xecc442843300c6 0x36c17a812481b7 0x7455683b3010e) (w 0x4c6178b111166 0x142435640878016 0xefc1c1801e81b7 0x7e38786f5078a))) (q (q (w 0x2c4422d80db114d 0x20ec45488a5003e 0x22ac00983b3110a 0x24441e401f9166) (w 0x145588b3f0922 0x4c6178121003e 0x2c435480c4803f 0x2cbc33586c70706)) (q (w 0x13a058c17f027e 0x142405880c581a2 0x2c6459883b1152 0x2c406dc45b114d) (w 0x8ac00f888500aa 0x2c4445580130766 0x2c00e8087116a 0x2984316839a80ab)))) (q (q (q (w 0xc040ab8b2b0163 0x22d408881c50ee2 0x137a074c421000a 0x36c0be80e9055e) (w 0x8ac00f8055114a 0x21c45a83b3110a 0x22cc5888c2f0026 0x2c3200fc01d0016)) (q (w 0x242466589c9018a 0x1a54080893880ab 0x2a4a06dc055010f 0xb8449c853f0c8e) (w 0x10cc60380e9854a 0x137c4e4898681df 0x1fb448480db1996 0x4d444d83750716))) (q (q (w 0xb426f40db91f6 0xbd444d805501b6 0x33ac077880d0322 0xf542f080130766) (w 0x154a02ac93519a6 0x142c02180db8ea2 0x223404380ef86ea 0xc94507885b12f2)) (q (w 0x2d42da845f0f1a 0x2c00e801f19be 0x18c1528c4c810f 0x4d409289790866) (w 0x1edc07787f68203 0x426062817e81df 0x1c1c1e280930791 0x21c08081091286))))) (q (q (q (q (w 0x7400f8cdf016a 0x2ae2043c00b155a 0x2234077843301d2 0x117c2da8325141e) (w 0x20dc05487b68127 0x38c06e80e10e22 0x2cdc58587590ada 0x2a626a88f912c6)) (q (w 0x2a44478c5f01c9 0x337c080845f0126 0x2c556801d003e 0xf8a049c08709be) (w 0x24c1588cbb07ae 0x337c0be808709be 0x21e009800b003e 0x21a049c5e10321))) (q (q (w 0x17e451c408788b6 0x1ffc56040a99312 0xadc11f84cd15ca 0x3444b8835706b2) (w 0x2d61e2813f0e0e 0x246c2fe86051a35 0x25d2074c90d10a2 0x141c3e484e10d82)) (q (w 0x6544bf85550a0a 0x1d3c1e480e90bf2 0x1b1c4a189570e0e 0x14fc4c940e9864a) (w 0x34426683ef07d2 0x18fc1d680e902fe 0xdbc1b883730152 0xc9409a863f016a)))) (q (q (q (w 0x16c415440e981ce 0x32b407484df0756 0x39c00e805502fa 0x3a600f81350016) (w 0x2a61b7836d0151 0x4fa05ac63f016a 0x2d426f80e30152 0x39c09a832501d2)) (q (w 0x15466f808704f2 0x21e005801d003e 0x128c2ba80c513e9 0x1c1c36086a70f12) (w 0xc94363894312ae 0x34405f84cc8153 0x2fe63f817f016b 0xf141b883730151))) (q (q (w 0x1f3c05f89430e0e 0x219448b845108be 0xecc44e832518fe 0x24842fc892f0026) (w 0x2a408584de8153 0x15400983b318fe 0x21c49085f9144a 0x21e005801d003e)) (q (w 0xa2054c12102c1 0x272c33382d108e2 0x32dc3cb8597146e 0x28c0168d2f0a06) (w 0xc9426f83d709aa 0x5f466f8249062a 0x116c158402986c6 0x2ab412b80290147))))))))) (q (q (q (q (q (q (q (q (w 0x15400282f50026 0x74043800b003e 0xf42d880b28053 0x32b447c874f13fa) (w 0x18fc07984df0112 0x1540be80291282 0x74043800b003e 0xf619b81568053)) (q (w 0x140be8111038a 0xec403e8b408167 0x15dc66f889d064a 0x23e43ac87111302) (w 0x1f422d890a80fb 0x17e449780b309be 0x21c0148921196a 0x7c00e800b00aa))) (q (q (w 0x15622180da8053 0x7400f802906ee 0x38c5f5407d91f6 0x24241d1807c810f) (w 0x15203ec0290cea 0xc9444680558a12 0xb342a940b386ee 0x91c02384e1017f)) (q (w 0x60c18280770aea 0x270438389e71286 0x1c2450580c90e1e 0x1f0405a83771866) (w 0x2124479845108be 0x30cc3848443111a 0x2b02023c3770166 0x8fc42984cd197a)))) (q (q (q (w 0x11c09f835901a2 0x2cc619870712e2 0x314489404786ee 0xecc02388ef141e) (w 0x7c014801300fa 0x1c22023c01d0016 0x924059cbb70886 0xf5465d82b119be)) (q (w 0xddc00e800b008e 0x1f52023c01f0052 0x52421b8b15085e 0xcb444688370a12) (w 0x13541bb832f064a 0x94c207888c816b 0x99a05ac4d5016a 0x2d4477888f141e))) (q (q (w 0x4c2da807d0766 0x137c2ff801f0052 0x150c124407d808e 0x32ec158850919be) (w 0x11c26f807d07aa 0x7c01483770016 0x2cc073404788b6 0x4c1bb8cad0766)) (q (w 0x334c13c801f0052 0x1f600e800b008e 0x3440718cf509bd 0xecc07383251226) (w 0x11c13c8cd300fa 0x7c00e800b0026 0x2443b940478052 0x145588b3f0922))))) (q (q (q (q (w 0x5f4088803c80fb 0x1a9c01c403d800a 0x30dc2ea825b0d02 0x282c383874f0ba2) (w 0x250c190831d047e 0x2d0409f81e10d8a 0x226c01e84df01c6 0x4c03e81210766)) (q (w 0x21841ea89090842 0x4fa01ec377122a 0x1cc59f407d8152 0xc9428180b08123) (w 0x1dc41678c910bb6 0x2a62108005038a 0x2c60bf812116ad 0x96c001813106b1))) (q (q (w 0x38416086e90dd6 0x30dc02580b101ba 0x1d6438889810d5e 0x224441b8a0711f2) (w 0xcbc192832d141e 0xe21085b506ee 0x1adc025c1210121 0x270447c888f1682)) (q (w 0x30cc383870f1286 0xecc05484df0006 0xa4023803d06ee 0x4c005801d003e) (w 0x13541eb807c8007 0xc545db832509be 0xd8c1588cdf0492 0x2c0be803d0006)))) (q (q (q (w 0x11c00f802906ee 0x33a001c45b003a 0x2d0201ec1c50242 0xf426f83510096) (w 0x2edc38387091286 0x18fc66983b301ce 0xddc02380031282 0x74005801f0052)) (q (w 0x1f6c2718b368007 0x86402780d11a86 0x4c2f088c906fa 0xa9a00fc003003a) (w 0x7c26f84d501c6 0x227c00983b3110e 0xc46588bb1192 0x7c04988bc803f))) (q (q (w 0x7e001801d1196 0x137a014c0c50a29 0xecc443802903a2 0x22ec44f85090026) (w 0xc464801f0662 0xc0058c05003a 0x7e005800319d2 0x63c53a839b1081)) (q (w 0x2cfc210800501d6 0xe44443402980ba 0x25ec26f8cdf08e2 0x24e44bf82311922) (w 0x2a1c09083eb0052 0x1740be8421167e 0x7c0058003003a 0x11c014815a808f)))))) (q (q (q (q (q (w 0xc00e800b02fa 0x2c0018ce9003e 0x21e422f8cac8007 0xc0d3800b02fa) (w 0x7e22e85b8803b 0xa60be845d069d 0x17e4014845d1549 0x2c0be801d003e)) (q (w 0x2cc4340401d8006 0x34c602401f89de 0x5f40058003003a 0xc8414b83c88007) (w 0xa618d8c08803b 0xd5a023c09b07d1 0x1b142fe86fd05b6 0x2cdc0bf813f05da))) (q (q (w 0x18b40408ba08097 0x1ccc15083770636 0x25f2027c89d1812 0x1314068820508e2) (w 0x16941f98bbd0b1a 0x19c40b58cf080bb 0x241c23f84b10bd2 0xfa41e8864d0c6a)) (q (w 0x30ec5dd8081940a 0x7c41098c148127 0x18b42388ace8163 0x2ce2ad86170c36) (w 0xfa205ac5f710a9 0x11c4242842b07fe 0x13fc27e87250836 0x18aa062c121048e)))) (q (q (q (w 0x80a067c011142e 0x56a069c401034a 0x30644bd40db984e 0x15dc0a040dd9856) (w 0x3a6289879281c3 0x18f2080c531035d 0x116455881b7016e 0x36040c9852f0286)) (q (w 0x4260868800816f 0x11ea004c0091205 0x42e30d8617093e 0x28205dc0bb017d) (w 0x29e43b88a530a52 0x6045a0807309be 0x8fc1ad87010d92 0x158c15e85cb0ba6))) (q (q (w 0x3ac1fe40bf8842 0x3ae1068a8707d2 0x122046c5030119 0x1261f483ef076e) (w 0x4464528c991169 0x2a12022c48d0089 0x13e427f8471170a 0x116022874d084e)) (q (w 0x112089cb5f0eb9 0xb5c4d240459786 0x140d84119943a 0x4a08dc9df0842) (w 0xa7c009412b8516 0x4f652280128277 0x4a0a4cb8f0025 0x34bc009414b9972))))) (q (q (q (q (w 0x54e3b88012829b 0x4a0aecb5f0025 0x20c009416182da 0x5160a280128107) (w 0x4a0b4cadb0025 0x2fc009411f823e 0x44e0898012817f 0x4a027c04f0025)) (q (w 0x2a400940998132 0x2a6199861e8027 0x19c20b5ca710a81 0x157a0b6c5a50796) (w 0x1020b7c55b1632 0x5e626b817580de 0x218a0bec2051435 0x7d20c0ccfd0006))) (q (q (w 0x8241038373026e 0x2cec1aa835b05b2 0x18c4f38971149e 0x1ac07287f10e0e) (w 0xbd422f882110f2 0x206c41188251022 0x1734209823f057a 0x20bc40c85631362)) (q (w 0x33f40018bab104e 0x1ae0c085e105f2 0x18e2198a4f00c5 0x333428583750085) (w 0x117c3d880630fe2 0x208415580e50e12 0x208c40c85b505ea 0x6040358cfd1036)))) (q (q (q (w 0x10e67e8003105e 0x172c11f85d51505 0x2a2031c4210ba6 0x208443e8a61071e) (w 0x18c035c83106ee 0xddc15e856314e2 0x10c40d88191062 0xc41782f91756)) (q (w 0x23e4020406399fa 0x30cc38789c10026 0x20641bb8bab105e 0xaac67e80031036) (w 0x4e67e80031046 0x208c4108bab05cd 0x20c400982ab1036 0x33f4001882b1032))) (q (q (w 0x209c02185f900c6 0x33bc67e800305f2 0x33f40018827105a 0x35540d785588027) (w 0x33bc00940438326 0x18e67e8d6c8027 0x108410682890ba5 0x2c8464283e917f2)) (q (w 0x2444b341378ac6 0x2463678aff0242 0x108405f85311275 0x5fa05fc56318ea) (w 0x259c4798a350786 0x1040718805017e 0x60617c8013026e 0x202405f803f039d))))))) (q (q (q (q (q (q (w 0x38c0cb81810bf2 0x4dc0208b11057a 0x268205fc2f90026 0x10f44bf846f0022) (w 0xc2c13c813502e6 0x2fc58880f30c22 0x29e2008c013195a 0x24ac0508b01124a)) (q (w 0x272079c4210a62 0x340409f850306de 0x11c4079827912ce 0x24440282b7135e) (w 0x38c5888013005a 0x2b204ec01302ce 0x184429880ad85ca 0x104588802d1012))) (q (q (w 0x17e40b3801305f2 0x2fc0088041013a 0x4c17c8cad10c6 0x17e40a84011895a) (w 0x33f4008802d874a 0x18c40d401199de 0x2062031ccef19fa 0x78c019409d99de)) (q (w 0x1adc0a08b410032 0x261409a8da88067 0x2784044886304f2 0xbe40208b110022) (w 0x3484009813719de 0x278430840898022 0x4600880130112 0x9e4090842102bd)))) (q (q (q (w 0x133442f8aa307de 0x10438380d112e2 0x2441bb8c3314d6 0x4417c824b1242) (w 0x218c67e8c05057a 0x25c11f8b168113 0x17e44978377135a 0xaf42b180110112)) (q (w 0x33f46028cad1622 0x10840b2408990c6 0x142460780f68123 0xddc2fc827912ce) (w 0xfc6058cfd180a 0x301443180890312 0x158c0088cfd195a 0xb2044ccef1622))) (q (q (w 0xb6677808919fa 0x1bf42fc885f1241 0x5fc59786c5007e 0x9e409a82bd0022) (w 0x2b442538658807f 0x38c0208bf90992 0x624431803f01a2 0x4c2b1801105f2)) (q (w 0xfe6778b11095a 0xb4044ccfd0769 0x102016ccef007e 0xbe406880e315be) (w 0x4842818bea807f 0x25e21081c51922 0x2cfc27f80730119 0x17f401c408d8842))))) (q (q (q (q (w 0x1d3c18e8c37181e 0x5fc4a1813f0e0e 0x25c020808d0242 0x17e4428890d007e) (w 0xe4204bc37705f2 0x14bc1f58b6b08e2 0x3ac020812102ae 0x54c59f820d150e)) (q (w 0x25c0118cd9023e 0xb410882f9000a 0x9e204bc0111822 0x30441bb809700aa) (w 0x2c442568cad0422 0x31a02ac02d0022 0x26cc3848073007a 0x7c201ec377078e))) (q (q (w 0x343c003811f015e 0x140c4803f007a 0x3014588805508ba 0x3044016821119fa) (w 0x33d402040078022 0xb417c80d101c6 0x19f407680a6807b 0x96c35387890c76)) (q (w 0x32461b850f0a1a 0x28845058707003e 0xc8418e81e5047e 0x244c0fd86c51286) (w 0x9e409a803d12a2 0x8446088377000e 0x16d467e8b11180a 0xb400880130cba)))) (q (q (q (w 0x218a003ccef00aa 0x32b460281a719de 0xed2008c00719fa 0x33f4003801119de) (w 0x2d04090808c800f 0x1c1c2848a2e8023 0xc2c024401f8f3a 0x20f405c81dc805b)) (q (w 0x108404c81530a02 0x262a01ecbd5000a 0x1d1c41e803f87ee 0xe0c03b832a8093) (w 0x318436089a305c6 0x4bc38889811416 0x2fac3ac87510266 0x1f6406a85090aa6))) (q (q (w 0x117c3dc804900ab 0x20ec25b8d7f07d2 0x33f444f88a71152 0xf44528819116a) (w 0x26c0038013066a 0x4c0038563066a 0x1cc1f58058807b 0x27440c184c109d6)) (q (w 0x1d643a7898113fa 0x172c04d86068093 0x1662b183350842 0x142423a80490aa5) (w 0x1040718059114a 0x22d440c8451007a 0x1c19a82f9114e 0x3604264403d8026)))))) (q (q (q (q (q (w 0x54c23f85d303da 0x219a024c0050842 0x6ca04bc747007e 0x31fc3f780998646) (w 0x33f44658831012e 0x21046a18360812f 0x1d34284879e814f 0x212c42785d30826)) (q (w 0x1d1c053803f03da 0x1f6c06a8514807f 0x14ca053c8bd1176 0x25c400f40af8e0e) (w 0x9fc3f181150fc2 0x329a00fc2bd014e 0xb9a053c26b12e2 0x208c41087d30646))) (q (q (w 0x12401f801f1036 0x25c19a809b07d2 0x33f404d83e90092 0x114401e82bd066a) (w 0x158c6bf8013000e 0x31fc23a81a0803f 0xaf4418892111fa 0x22f415688ba807f)) (q (w 0x26144eb885e812f 0x104c2ea86b08173 0x25a05fc5d30b9a 0x342204bc81b01c6) (w 0x11c33886730ca2 0x38c535831b0172 0x25c40574047857a 0x31e11f80be815f)))) (q (q (q (w 0x208423a80af06aa 0xddc0a4804710fa 0x10402c803f012e 0xbe467e8451003e) (w 0x1c2b183350b6a 0x7e01e82bd0026 0x1f6447280d90099 0xf645382f90082)) (q (w 0x19ca00fccef003d 0x27ea01fc1991842 0xdcc2be86a705da 0x1b3c09f89f50572) (w 0xc6c01f404d81c6 0x2fac283804d0193 0x38c4a187070d82 0x23f41ed87cf18fe))) (q (q (w 0x20c4432890b1242 0x33f445a88cb122e 0xbe40208013000e 0x22640a681c2809b) (w 0xfc18d834916e6 0x227c00980071452 0x1424071805519fa 0x227c40c88a50f72)) (q (w 0x33f441d88a9114e 0x316202ac2f90082 0x9644f38b7900a6 0x4fc62687070262) (w 0xfc18d83491866 0x38c1bb88f11452 0x313c26b81d680a7 0x23cc07180530fc2))))) (q (q (q (q (w 0x208442488f111de 0xdf404340539176 0xb40208cfd1036 0xbe4009800708a2) (w 0xc6c17340878a12 0x33bc043803f807e 0x4c00384510612 0x38c0648912810f)) (q (w 0x14c04388bd1046 0x117c184804d00aa 0x10419a8cfd19de 0x1c00f8451005a) (w 0x702009c2f90026 0x33f4009801f88be 0x38c5774013800e 0x4a016c81b1176))) (q (q (w 0x29aa003c00708b6 0x2de2009c32301b2 0x22c2026c3c513da 0x18c020405381c6) (w 0x15617c800700de 0x20bc41184d50779 0x1c01b804119de 0x1c0378cfd05f2)) (q (w 0x21e037800680c7 0x43426e83c11395 0x32641780410a76 0x20c40b58a5d176d) (w 0x53c41084750192 0x32641782f90082 0x46c666844f0fe1 0x28ec40c881b0192)))) (q (q (q (w 0x33f40038037105e 0x33bc17c808700c6 0x2de05b8c9a80c7 0x1ae4178a7100d5) (w 0x208c01880b70106 0x28ec03188791a2a 0x206c40c82f9105e 0xed467e8007006e)) (q (w 0xc6677806319fa 0x5a40ff839d16ed 0x18e40d882f006a 0xb1c52d85030089) (w 0xddc3fa870714c2 0x20c4538806b176e 0xbe44178a3b00c6 0x11641182bd1036))) (q (q (w 0x1fd4418817701c9 0xbc40f4406389aa 0x26641aa8205047e 0x34466689e712e2) (w 0x204c139824f0e0e 0x10402287f106ea 0xbe44178a3b00c6 0x3c441182bd1036)) (q (w 0x5a41d340459046 0x29a031c0350a76 0x1c1c25084e50862 0xddc3fa807914c2) (w 0x18c4188a71176e 0x17fc2da872b0fa6 0x318a031c2bd105e 0x1b7437081bf03e6)))))))) (q (q (q (q (w 0x25c44cc801b00da 0x1c1c094812713ce 0xdd44098273049e 0x15bc2da80630fe2) (w 0x6e15e8811105e 0x1e42031c46d0f59 0x6c031872b020e 0x28ec40c881b008a)) (q (w 0x1c01b82f9105e 0x6e677803119fa 0x33f401b8cef0cc5 0x1e8a00dc01b000e) (w 0x1046ae87fb0a62 0x227c00382f90126 0xc600d864f19fa 0x2cbc06a87f30fb5))) (q (q (w 0xaf400d803106fa 0x3d2018ccfd113e 0x2df401880378636 0x6c67e8b5b18ea) (w 0x260402a4031800e 0x48437c40458f0a 0x1046ae86cf0ff6 0x11430d80b308e2)) (q (w 0xaf4003801b05f2 0x1562ad8cfd113e 0x1541be86cf02e9 0x227c15e800705f2) (w 0x148430b405599fa 0xaf400d804500c7 0xc6c2ad8cfd113e 0x33f440d803100aa)))) (q (w 0x11621080c28063 0x1566b1815513dd 0x31d45ad80450fe6 0xbe467e801b000e) (w 0xd7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136352328269855),(2,1794187),(3,129208052826167),(4,128657893703713),(5,1117019714067316767),(6,98967590600871),(7,10505725093935134790259932359498963096591505956874),(8,708172734943250677987398647839),(9,309519769648685224554079191065),(10,36225357568351563639451569706118668313),(11,85315159272417455037011896745006965187313896180146205),(13,136355213951031),(14,11806425149669825126432),(15,132506185105441),(16,8855491097759551512599),(17,131956093378672),(18,856722215074999740898906423327),(19,1040433772195209239),(20,136905372786745),(21,614090803668666511784893947959),(22,36225357499006671083436985640253055008),(23,12987516734269787914272),(24,626468691133205205950262599712),(25,3457004807909685036328169793717562286308327455),(26,139104395567159),(27,139104932503609),(28,1010265462141132823407740248096),(29,4169401060404111015953),(30,41875225666782609493293474889108742176),(31,41377109934637305763295823361112236064),(32,14362787926),(33,139103321702433),(34,1058466321036312744),(35,188591534561749936840674700083741457039612017675337759),(36,1058470171944607957),(37,84565774196354610400239336813181666923649888514424854),(38,215421214094086426220741001247),(39,5111783787106088913445938946031648),(40,139104931954781),(41,309511306134885213076501815325),(42,5132066193686983358075870123458712),(43,1053962723757211671),(44,75264524660126565097111667),(45,1282428976984032725543442498211747406125645841),(46,75264155635157148459876407),(47,41875103907943641952497364479131246614),(48,6510963002542203947807878729392159),(49,13651712112015071526962),(50,8265006138415519318049),(51,1121520566727778418),(52,9298167925029865488417),(53,9335110971468977487927),(55,1892567),(56,1058472921126355058),(61,343044507442738791097651472728267088453654),(62,436958948710481234456654919306464085663766),(63,1040431580085157911),(64,5132066194895909281285386630856890),(66,123707273224246),(67,129207046193207),(68,15100788769),(69,34760011924705551143452694),(70,581898012834786701848747442207),(71,15503515783),(72,1058466322378367110),(74,72543850833281343355224119),(75,304929226118659872957430184508468146659360),(76,19647073935783407774810137),(77,1135044011469906035),(78,12482723870),(79,442401),(80,1058466873409618054),(81,132506856505440),(84,704545),(85,129208120254683),(86,338961118836927814845204875627904517799967),(87,95212095336201290183565344),(88,616563963405992304086214656138),(90,15704399907),(91,71032657030079676243140641),(92,2535526531840143661293822783258655),(93,58488567363354081831256500390957498374),(94,465562444443013542663857479683499828068358),(95,581900129045392941349270601788),(96,1932061834408574990),(97,1058456975187476648),(98,3813726913821555814923711497695755853889757190),(99,581900127385037355377347756075),(101,136904298659954),(102,66498779238543056822280332),(103,1017896538175750258),(105,262474119626695511361494548551),(107,8265123232001669980187),(109,139104932864184),(110,76171514199767063679688819),(112,130870463116266168224366623),(115,131956831862838),(116,4612095891077415190557),(119,247751485985290462794836105957273145442330),(122,139104932528309),(123,284745856294081232413839851546),(124,14351814606019314769930),(125,75264155572101810371231896),(126,1121520566324584562),(127,4422025862299828705672540457263126),(128,1139532216457740321),(129,15503802503),(130,6368961373795884011951493940174897),(132,1013429773194182684),(133,916177787546131378791088799762),(134,15100780697),(135,9335151500564605853842),(136,106394770266987496846344224),(137,8855477611149120323696),(139,284754017687187867269845041178),(140,76473745587089785239273586),(141,8670983144968654405788),(142,5131994359914743292624947472949280),(143,131951194398832),(146,981886983817388059),(149,1368207),(156,9187500967539676381337),(157,11879686289),(158,129207784546477),(159,19647258430245742634549270),(160,93695994163116321102151711),(162,127004197453847),(163,309504657079788835163043348512),(165,1121525515335049330),(166,1072107455766801901202658549782),(172,86745039725303814443991066),(173,1843412),(174,15503999111),(176,129758144454795),(177,16107044894),(179,139104931954745),(180,1139543212648358057),(182,9335174025712856826040),(183,916146661986501892092209881143),(184,1805998431794724936),(186,15503638614),(188,1040431575991001113),(189,136904701427881),(190,50474866843942231130456086),(196,1135039063265132763),(197,71334888480496226650529822),(203,29318849468124207614500886),(204,136903493353586),(205,3200327095783662961285102984577254770002280465),(206,1441253589946597408),(212,139103053217825),(213,8597223194668955943054),(214,10505680474750054669412210551738883693013318754322),(216,66499000662538279307149450),(218,75264524664630714949877933),(220,1008911880117485601),(222,579393721486876025016562384936),(224,123158188392481),(228,136904701657289),(231,39881261899389527615064919489227513878),(234,1040433776624935001),(237,1069703517363240082515700670496),(245,91819019944070),(250,14905419600110310195234),(252,95117554827398),(256,326709956848499012219974087259701291245594),(257,194620672491619),(261,1324114368224616454),(262,129207314751630),(269,1058472920454709362),(270,11601224276475768768470177866736542921750614166983051638464529),(274,284753715345052498620337020950),(276,30830265051093924579459078),(278,571984517665078793186300067872),(280,8855446083206707806350),(283,76473265746556739791331473),(284,14942272545964605792262),(286,126035128862779262621941786),(290,170159794802573447013674270624883251871770),(291,15089702383366206349318),(292,128658296979510),(294,39881525649963996145275594637578600479),(302,284758249185828961997027688479),(304,284758249185828964745806757919),(312,1058470170803470504),(317,1139547609687761010),(318,71636972226331059042861204),(319,37783174906860529969782809),(320,14351832620417824284678),(324,1400975),(334,1008903634921177121),(337,58035080966592741019230241),(344,128658297323616),(346,71947000857817277339220382600986361878),(354,4125806661722910743014263376384913609589063714),(358,15053106169082507141192),(361,136905372786865),(362,9335174026812368273522),(367,990463861641951598581708914770),(370,8855419042361449373723),(377,8634085150470546735193),(379,963203790936997240536834424849),(383,4612122900030191558685),(384,1135012671697158205),(388,1121528814138777714),(391,9335151511563212128460),(392,4766938253766190357717882698653718),(395,14315123814493904920648),(409,1761313),(410,16980582641),(412,76473745650166570851860680),(417,37361029557394780168056576227783341733437218488351),(418,1008905284121591904),(419,139104395960477),(422,9664471073),(425,8855301933377975492641),(430,4868318102953192130084776423186457),(431,12618009843415447429145),(432,14429634695),(433,15705358563),(434,1139531116610953331),(435,75262495293066586417733690),(436,37782916774043986778521632),(437,15705333875),(446,8043645209524696244251),(451,2398324453952576544793),(452,284755831075917288663650066470),(453,2398346975798534291481),(454,19647221500728248306376718),(456,26297162157928485549760538),(459,66796509210442440751923222),(460,203965917265952),(468,8117553798961654112403),(474,123707944321057),(480,963870386419859479),(486,284753715345052498620269723679),(488,9335174027361318961352),(491,8634112154476527411223),(492,47524647472957889377966116950988480543),(494,7018270861774328734662755027959839),(517,131957100085276),(522,12618482721376321060879),(529,138554573144188),(530,128657893761120),(541,123709890822301),(544,9335174029561348718773),(561,1670871199909281824),(563,8855491081260635725879),(564,29319808829425377574379534),(565,623992510224929416717212721184),(578,120410819158130),(603,132506923581645),(623,14362820694),(650,37782510941167465194053654),(663,121510733349021),(666,1072180602567601174110311768096),(667,139103322218696),(668,1139547609218121885),(671,139103053611165),(674,3514711),(687,129208120270962),(689,15436898419),(691,1666451723256750181),(708,2398324453952106733582),(715,990912325082046578),(743,127558852329607),(753,1085496717511073962),(757,819754099772031030),(761,9298244509318241452204),(780,139104060121269),(793,224307486441571),(799,16108044518),(800,139104933027954),(801,136905641074802),(802,616562451916671906465533198450),(811,1135030266030686301),(821,27808651527870649867649046),(823,1121530463137374361),(843,9003002017000365203609),(847,14315123789751604543522),(851,15089887040847405711394),(852,3449143),(855,3547451),(857,136904701190297),(859,10551929453568162258958),(868,3514655),(871,26296202859679909463449626),(876,3186983),(879,32040223802813787805122570),(902,12214255646),(904,3547457),(905,3187043),(907,215511796105318),(912,3219811),(918,3187027),(921,136905574195431),(926,1121528813870096557),(927,131957100593242),(934,711649014735487006),(939,1053968766440915078),(941,1008911880251703329),(942,1080944184179867760),(943,61356343022191452939870230),(947,1646737),(954,1053922586415644778),(955,3579060201952221806617),(956,1843405),(959,3416435),(960,3449203),(975,29319845736432572427624479),(977,1139544860908757149),(983,12765561280206010277919),(985,9335173996571838972018),(986,27808651527870649867649038),(991,9298240006262598221958),(1007,98967590625448),(1013,123708481183889),(1017,139104932503705),(1023,139103993176234),(1033,11806208973589243494429),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1067,309519467786282299260091490318),(1071,94905288935630121780789279),(1084,1008911880251637793),(1086,9298167939323516395550),(1088,127007821758663),(1100,15772000427),(1116,1187983),(1123,2535585955985303143781221217329166),(1134,8043744286519219970071),(1138,7896044216647773003834),(1161,309512515282083774287235506198),(1173,1139531116543623282),(1180,1974484),(1185,3383583),(1192,10551947470165694996502),(1198,1058473471284658290),(1203,8486484160886587252763),(1205,1135044010866090099),(1208,3383611),(1211,792352958149339777467081490464),(1212,8043618185727237677083),(1214,616564261504849560192244039702),(1215,1736849),(1216,3547423),(1218,86441553801713007995387935),(1224,86441775180659589822799886),(1241,19647258394216945615552526),(1248,3514721),(1251,3579082717203458818077),(1252,157786428899360),(1256,3383643),(1258,2842939),(1260,707150362641645626),(1261,37783211917454912755327005),(1264,16980386013),(1267,3383607),(1271,9187523489386238115992),(1273,26297162157928486757777430),(1278,3383639),(1280,2547999),(1281,76473561092630749182853276),(1282,139103053766856),(1289,139104932528242),(1294,1139547610090455154),(1299,139104932921458),(1305,131957100101662),(1316,16108044391),(1321,138554573168812),(1325,3383667),(1327,5050916748228279694518374927663136),(1333,309519768837001462063827255318),(1340,130306356625550),(1344,16174973132),(1347,129207314727054),(1350,1666466560019808306),(1360,139104060407989),(1378,12885426206),(1381,121510196510920),(1382,1135044010866016371),(1383,9187577554025263587538),(1395,16712106153),(1402,309504657042854804172140847118),(1406,139104597278893),(1407,26296202859679909463449614),(1408,1139547610761887858),(1420,111829881506892948957519927),(1422,1121528813870293106),(1423,14020646993489933729852),(1433,9298244509318241558704),(1440,10551929453568162258970),(1441,8855477610053501239440),(1443,1121528813870399654),(1446,9298212975316300472413),(1453,136904701657257),(1458,187),(1463,1121530462801936498),(1465,837768498281513018),(1467,810742502202261534),(1468,11437373169657520209951),(1470,864790096045736000),(1473,3514715),(1481,9335174025712856998109),(1487,1558357077675171922),(1488,1121528814205984944),(1491,128658296782878),(1493,9150449851754554531870),(1494,139104932921525),(1496,1040451375120064627),(1521,1450155),(1525,3579082699059637731350),(1533,284753715308100463677694885914),(1535,10551974491763392094230),(1537,9298240006267967209642),(1540,136905372786872),(1543,37783101264017565484982304),(1546,124806650757288),(1557,9298280541963484373107),(1558,1139539913106604205),(1559,128658297012282),(1561,11806479192865622130720),(1563,11806479192865622065184),(1566,1040418382992457758),(1567,11437499272096421175318),(1569,1139539913106366621),(1574,981883686357368922),(1581,5050916748228279694518374927654944),(1584,11806208974138932191257),(1589,16712007737),(1593,131957100642400),(1594,139103993348269),(1599,9298140900131283918875),(1612,1585335794821455904),(1615,129758144454826),(1626,138554170458236),(1629,128658297274458),(1632,777474102996887604790609461278),(1638,981871590654828571),(1647,183),(1652,128658297061440),(1654,9298023790046486437952),(1655,159),(1662,193),(1667,8265123235304366096417),(1674,1008911880251736097),(1682,131957100331066),(1691,96768433111182),(1693,1121528813870227632),(1694,1974477),(1699,15200680102428179562528),(1704,9187564045425672847533),(1713,139104932823221),(1714,284753715308032908034016804895),(1717,1558366973212639306),(1725,27506087995559712257204238),(1727,15772434571),(1731,8633940996796946661425),(1732,9187564043223227007144),(1735,1035933474257379361),(1736,1139547610426384498),(1737,1932094823784398922),(1738,136355146301553),(1741,176478126538784),(1742,37782510927659966658904096),(1744,131957100298294),(1750,131957100380224),(1753,9335110967620351402099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b65b98d651899 0x1f6203cc7f30035 0x10467e88e5002a 0x7600e82c4802b) (w 0x1dfc38388f11092 0x1bc44f38373026a 0xaf461f804d0d9e 0x1b416c8079002a)) (q (w 0x21c02080e3039e 0x19742b785b505f2 0x1c00d8b5b0cea 0x135c112406d98ea) (w 0x1fcc02087d30782 0x20645bb882100de 0x2d6c018806b00da 0xbe400d800718ea))) (q (q (w 0x6c07a804480d7 0x6c0038c7516b6 0x30c23a875e80db 0x38c07a8b73189a) (w 0x2d6c17c80870082 0xc6c63a80070036 0x20c07a8b768107 0x31d4035831b00da)) (q (w 0x1ae00d800716b6 0x6c67e805d0101 0x30b4058405d800e 0x58455081b10752) (w 0x1742f3852d083e 0x1762ad801b000e 0x1142f48899193d 0xf42036c01b0fe6)))) (q (q (q (w 0x27bc02285a50bd2 0x1746d9806d00aa 0x33f400d800700d6 0x1934440404585f2) (w 0x11402ac17b15ce 0x1c035805d1b66 0x2b2c56740458036 0x1763278bb11ac6)) (q (w 0x1742f3861901e9 0x2b3a02ec0070036 0xfa43268afd094a 0x6c44c87ff1762) (w 0xfd40bd406d800e 0x3052040c01b000e 0x17602e808100da 0x1a3429c85c314f1))) (q (q (w 0x2bfc1b7812500e6 0x1b600d804d0d9e 0x1b2040c7f30029 0x193c04082bd006e) (w 0x1ac022805d0082 0xde17c801b0062 0x9423a8d6b1885 0x2a340364025914a)) (q (w 0x1d243c28025057a 0x104071855b029a 0x22642f485d10826 0xc4022806b00ba) (w 0x5b4339402585f2 0x9418d87ff00db 0x9600d80071132 0x1c00d86b30029))))) (q (q (q (q (w 0x1dfc162401585f2 0x23c4424837306e2 0x30fc188804d0de2 0x15bc2da8015057a) (w 0x10407186750cba 0xfac11082f900ba 0x31ac003801b02f6 0xdc0128c150b4e)) (q (w 0x1ac018801b000e 0x2e7c2e84015808a 0x17a444c839f0316 0x1f4c3f986b3182a) (w 0x15145c18cc106be 0x11d43c287830d5e 0xaf4037804102de 0x11400a88191042))) (q (q (w 0x6c003803100d6 0x4ac2c6401585f2 0x28142d283f1041a 0x1c21081030142) (w 0x1e41a240258036 0x1c00d8b5b18ea 0x22f406b80990fc6 0xc645382bd19fa)) (q (w 0x156c04382610081 0xaf401288ef0062 0x16d400a88a71046 0x2eb46c4401585f2) (w 0x542cf803502d2 0x5667780070036 0x1fcc5be81a716ed 0x33bc5ad8c750eb6)))) (q (q (q (w 0x54003801b19fa 0x1b46218138804b 0x1fcc1998db30202 0x17a444c82368063) (w 0x1fcc15186b3182a 0x33bc43c875b1a2a 0x54003801b19fa 0x6e40d487a2806b)) (q (w 0x22ea01bc64f0fe6 0x1c67e889f02de 0x9601a8024808b 0x2d6c01b8c750689) (w 0x33f400a80070036 0xc468a4035804a 0x1c00d8cef0eb6 0xc601a8cfd002a))) (q (q (w 0x11d4677825d1045 0xd42ad803111de 0x16d401288a7057a 0x163a00ac0150152) (w 0x360068271088e 0x193c6b18b930cd9 0x3663a8b5b001a 0x358c29b87f301f5)) (q (w 0x15400d4025982a 0x9400a8779000e 0xbe4003801b001a 0x56a006c01519fa) (w 0x3457e80258c9a 0x544f0801b002a 0x561bb8354801b 0x6c06e800d0311)))))) (q (q (q (q (q (w 0x42018c007001a 0x229c67e881900ca 0x4403289c88023 0x3452008c8a719fa) (w 0x15fc4b54035816e 0x40c14480a1150e 0xc42fa84210ba2 0x374003801b001a)) (q (w 0xc6003800d0036 0x40c05082890461 0xc420f85d108a6 0xde0068a53000e) (w 0xdc2f18be31a75 0xc6003801b0062 0x326401bccef00c9 0x11d427589d10e9e))) (q (q (w 0x229c45a88a50a12 0x232a02ac00d19fa 0x31fc5fd405d812e 0x2082032c83111fa) (w 0xa4c019406b9932 0x208a019cb4105ca 0x30dc190803300d6 0x1e0438385671866)) (q (w 0x25c436489c10d52 0xddc1aa87010dfe 0x3467e805d00ca 0xbe40208055057a) (w 0x8fc3ef82d919de 0x3400d8c0316b6 0x23f2019c031000e 0x6b2032c83104c2)))) (q (q (q (w 0x186c01c8477181e 0xc843ac87850686 0x237402682b5063a 0x23dc47888211092) (w 0xddc15e82f90082 0x20ac607846280d7 0x1ac05c850902de 0xbe4020856f0b6a)) (q (w 0x1e61bb855b057a 0x1e441180b911dd 0x1042da805d00ca 0x1e62ad82bd05f2) (w 0x3467e803319de 0x1042098055000e 0xd52019c03105f2 0x21f41bb84eb13aa))) (q (q (w 0xaf45fd81351036 0x21f46c9408188ea 0x156c0b7825d0f06 0x11d4040823f0b9a) (w 0xaf42da8d0700d2 0x104c02a803319de 0x1c018800d19fa 0x1ada019c2f90082)) (q (w 0x1d3c4c089fd082a 0x20607185530eb2 0x22d44538509013a 0x1044528475001a) (w 0xdc17c800700de 0x1abc00a408399fa 0x5bc12e87851036 0x19403c8d0708ea))))) (q (q (q (q (w 0x8fc04182bd19de 0xcc2e585d10ab6 0xbe467e806f0082 0x17d401880070b6a) (w 0x1dc11c4015801a 0x20640138beb0306 0xf1c1c18cef03ea 0xc7419087111302)) (q (w 0x44401d82990eb2 0x22d445287b90a12 0x22a444f88af114e 0x9e0038cfd1076) (w 0x1bc03c8a530b95 0x9c20e800719fa 0x34018801508a6 0x1ac1a18632804f))) (q (q (w 0x23c447e88ef1092 0xce17c804111ee 0x114c0e08cef004d 0xd9a00ac01519fa) (w 0x3401e8c090d66 0x6c00a806f0062 0x21f462d4027800e 0x80c03280471046)) (q (w 0x33f402e87170e42 0xc4006856f0b6a 0x1bc0208d3d0bfe 0xbe400380150036) (w 0x7046778027057a 0x5600a8cfd08be 0x1fea013c50918b5 0xaf404682ff0286)))) (q (q (q (w 0x227c45e88cb158a 0x40c0fc800d19fa 0x1400380150842 0x50c0cb880e8063) (w 0xf6418808d01c6 0xf41b48377181d 0x1a0415a87a8807b 0x242c411837701c6)) (q (w 0x4415e803d11fe 0x10401185030062 0x1bc67781f90142 0x10842e881030baa) (w 0x1c2da82f9000a 0x4600a8899001a 0x21c0208cef00b9 0x3417c8cfd113e))) (q (q (w 0x104c04040318022 0x2064020847500aa 0x22942848cef00de 0x1c17c88a7116a) (w 0xc5a01ec011001a 0x38c389866b09a6 0x11d41018135079a 0x245c47e80651062)) (q (w 0xc740194047857a 0x10415e80b9009a 0x2fa019c37705f2 0xcc410887d08ea) (w 0x22642b7804706ee 0x1e417c8041002a 0x21c01e85b50062 0x33f4003800d0022))))))) (q (q (q (q (q (q (w 0x242c0198822808f 0x1c2b785b5008e 0xf40188011001a 0x25da008ccef010e) (w 0x30243ac831b0e22 0x22d445285090aa6 0x37467e889f114e 0x9b413a85e5001a)) (q (w 0x1c00d80111aa2 0x14241cc4031802a 0x22f446588bb008a 0x1c440ce403399fa) (w 0x23f40b787851812 0x1f840668656807b 0x23ba022cc5b004e 0x48452d80451632))) (q (q (w 0x4c61b80f70e0e 0xc4019803d06ee 0x9d40208c2b0ab6 0x1bc49c81b5051e) (w 0x3742f28d510e7a 0x1c00d82f90022 0x7e2008c015001a 0x140818cef006a)) (q (w 0x540038cfd0842 0x81407040318022 0x22e43d78d370e92 0x11d443c829d1036) (w 0x232c45d8cef0a12 0x3467e889f117a 0x226401880110152 0x33f401b4033802a)))) (q (q (q (w 0x16046358388806b 0x34dc10280bf0ab6 0x21f423a88b906ee 0x341c43c8069053a) (w 0x33bc0d388990152 0x35c0be8d36806f 0xa7441188b901c6 0x22640548cfd10f2)) (q (w 0x242c1bb8cef006a 0xcc01a82bd006e 0x3400d800719fa 0x460188011002a) (w 0x43431689db0ff1 0xc6c19187d90ce2 0x5667e889f0036 0x5fc260812f0451))) (q (q (w 0x1d4383894313fa 0x136c2c483c90032 0x1f6414c805b070e 0x17c3f5810d0f72) (w 0x11542b780e3002a 0x33f444f88a91076 0x229423a800d116a 0x4403780410156)) (q (w 0x22bc04e82f9000e 0x143c0698390802b 0xf341be825d0a1a 0x22ec40d802d08ea) (w 0x16d467e88bf1196 0x1bc020800d0ade 0xbe400380110156 0x11743e7402d857a))))) (q (q (q (q (w 0x24bc47e8831043a 0x19742da8865122e 0x6c00880ab001a 0x3600a802d000e) (w 0x2e402981090fc1 0x43407487f08063 0xc441087d308ea 0x104016800d0026)) (q (w 0x1c00880ab00de 0x33bc00a82bd05f2 0x346778088801b 0x36008845b0022) (w 0x3f4322813d07d1 0x35fc3df80cf0436 0x7240c4814b02ba 0x6c008c2d50abe))) (q (q (w 0x4e003800d05f2 0x12dc321840907d1 0x4c2cf8b6f12ba 0x1c00d800d0abe) (w 0x12343ab400785f2 0x1c31f400d800e 0x1c67e8dac8027 0x6e1b28338802b)) (q (w 0x2c016ccef1465 0x2e003801319fa 0xdcc3bf87070039 0x13437889e706e2) (w 0x1f1a00ec2bd16f2 0xd9439f821d08a6 0x1bc519865d0cea 0x4c00a8d250016)))) (q (q (q (w 0x1c2fb8855121e 0x215400e831b00da 0x19d42b785f7121e 0x2c03780410cba) (w 0xbe400980151a4a 0x80200ec0071466 0x14fc00d873f05ca 0x7448281970816)) (q (w 0xdac0e48a330042 0xaf4005806f0082 0x1c00980151a4a 0x36a00dccef05f2) (w 0x254002824d0636 0xdac0ae8a33003a 0x6c00380130016 0x10c639401b99de))) (q (q (w 0x6c6778a33034e 0x11aa00dc007002a 0x2943ac81ad0072 0x240c3ba82b50686) (w 0xc7405a85f7121e 0xaf41bb804d0642 0x140118112803b 0x7408687e68063)) (q (w 0x1cfc00280310bee 0x8402980b90816 0x574037827f0082 0x15bc1b582f91466) (w 0xaf400d84230026 0x33f40038dad1a4a 0x33bc1a9401b99de 0x7600485f7120a)))))) (q (q (q (q (q (w 0x33bc018ccfd076a 0x27200dc0070036 0x1102019ccfd0006 0xbe450e811905d2) (w 0x349201ac01b000e 0x36441b14037800e 0x16945134039806a 0xc0b1403d8a7e)) (q (w 0x33f40018ac48087 0x10e67e8042808b 0x1d9c29f8453061d 0x14e21c8a78808f) (w 0x1f1c0b380510075 0x1c32080470bee 0x12c1e3403b8036 0x250c4e487070a36))) (q (q (w 0x1bc02080e31682 0x243c42a812306ea 0xbe401d85f70816 0x1c01a8363006e) (w 0x1c21280150016 0x11e0cc897e8077 0xb6003803b0059 0x2c04187892b00a5)) (q (w 0x8c298810f023e 0x1bc056403b8c82 0xd8c0168cef1056 0x6c0058007006a) (w 0xec00b88088097 0x216401b804b09d2 0x1bc02089231222 0x20ac67e88c5120a)))) (q (q (q (w 0xd41b1802d19de 0xbe400d800b000e 0x1ecc01e827a805b 0x1d6c3378a130682) (w 0x33f4677802d1a2a 0xd41b1801b0c82 0x1092016c0070016 0x10c0038d95045a)) (q (w 0x1c17c80450056 0x20c2015c01319fa 0x74015403599de 0x1a5a015c00719fa) (w 0x25fc321852b090a 0xb400384228077 0x1adc03b80ba807b 0xec4a189c10f8e))) (q (q (w 0x1c1c387812d0262 0x33f4619813f00f6 0x243c01680b506ee 0x17dc037804101c6) (w 0xac00a8013007a 0xbe4003801b006e 0x250c1238b408087 0xda43838077059a)) (q (w 0x361c3e38c371366 0xc6c19081bd008e 0x33f426984d10086 0x38c48780b506ee) (w 0xf42fb806f0082 0xdc01580150026 0x12e17c80070036 0x1461bb807d1865))))) (q (q (q (q (w 0xc6c0238d871b39 0xc74021404780a2 0x33f402384d30096 0x17dc037804101c6) (w 0xac00a8013007a 0xbe4003801b006e 0x250c6078d468087 0xbe467e83d9169a)) (q (w 0x11e2fb8377000e 0xbcc3f3832300a1 0xb407180470086 0xf42fb806f0082) (w 0x1c01b80150026 0x303c4e3402d85f2 0x30f2021c3770a3a 0x6c2fb802d19de))) (q (q (w 0x106c5a1402d8026 0x102c081808f0076 0x8c00280170eba 0x248c488885909d2) (w 0x5e17c806f0082 0xb944c2850902b1 0x1bc02080170e7e 0x4c015801b05f2)) (q (w 0x5401b803d06ee 0x5e003802d1246 0xd740bc805102e9 0x5c3f4832301aa) (w 0x4c00a803705f2 0xb40b1802d007a 0x33f400e800718e6 0x12140ad4013800e)))) (q (q (q (w 0x1c01c800a802f 0x32a00ec0130036 0x33f4086807b0636 0x1cc426d80bc8047) (w 0x27f412380c50e4a 0x1c1c09680770e7e 0x31841c589b31226 0x1f9c6c387c70646)) (q (w 0xddc52485f7016a 0x5c27e402b8846 0x1fa41ae838b0242 0x33f422e843b0056) (w 0x8c211837708aa 0x18fc03780410042 0x740058a3305f2 0x6c01b8013002a))) (q (q (w 0x119c03d4017800e 0x1040108023002e 0x33f4519863f00de 0x54009801b05f2) (w 0x33bc0058007003a 0x2e67780070062 0x204a009c3470239 0x75400987f11b36)) (q (w 0x208c5d5882f174e 0xc00382f91032 0x33bc005804519fa 0x116c0058cfd003e) (w 0xcd400540138016 0x33bc5d340138026 0x1c67e8003002b 0x1400684c8802f)))))))) (q (q (q (q (q (q (w 0x217c0208cbb06c2 0x3445d383d712e2 0x30cc5358cef0e0e 0x33a40098cb505f2) (w 0x1c61782bd19fa 0xc1c02b8040801b 0x4d44f38cbb0282 0xbe461b80f70e0e)) (q (w 0x30200dc2bd06ee 0x3c380813100ea 0x296c031400f820a 0x30dc00d87070af6) (w 0x215448c87c7001e 0x3e18d82bd121e 0xd544b8879d163d 0x6e15e85b70b7e))) (q (q (w 0x1d3c46381db0215 0x260400080190efe 0xbdc10586c51286 0x1a7c35386d90e5a) (w 0x90414881468003 0xbf4000401986ee 0x1d457a4001857a 0x7606f80f90502)) (q (w 0x741838a0105ed 0x6c00c869f0002 0x17ec428890d0f8a 0xc6c15e8377001e) (w 0x3400a8321063a 0x30bc00b800b08be 0x4c65a8cfd19d2 0x600382b1000e)))) (q (q (q (w 0x2415885fb1b1d 0x116c0038cfd0002 0x19c49c40018016 0x1c00083630016) (w 0x1d442b4009802e 0x91412d82950dbe 0x217c09a82b906b2 0x2465d8b4d015e)) (q (w 0xddc2ff890f0f8e 0x33a46178013196a 0x5c22f800119fa 0x2542000c00b000e) (w 0x1b1442f8c3305f6 0x142411e80af0e12 0x17ec0048cbb12ce 0x4c65a83770002))) (q (q (w 0x33f40038ce9185e 0x2c00380a3002e 0x28a000c007002a 0x1c22f8001069a) (w 0x4c01a40018016 0x366a004ccfd0006 0x20bc4118c3303aa 0xc00082f91756)) (q (w 0x114019800919fa 0x33f4005801f19de 0x13ea004c00b08b6 0x27cc238800d888e) (w 0xfac61587fb0286 0xbfc002820503d6 0x25c5a3815d0b0e 0x232c2cf836b057a))))) (q (q (q (q (w 0x10440d80e3117a 0x173a007c2f900de 0x14bc2cb4015811e 0x5e002884108ae) (w 0x1fec5ff81230335 0x22ec00b830119da 0x1eec071800f0a2a 0x227c465881b117a)) (q (w 0x17fc003801319fa 0xbe4037804108be 0x2c004859f002a 0x121c006400f8002) (w 0x20f4006c4511502 0x161c274800513b2 0x1c1b58c2b0b3e 0x400580090026))) (q (q (w 0x22c2de897c802f 0x5c452850908ea 0x22d4453881901c6 0x1bc0208013115a) (w 0xfac5a3820505f2 0x167c003836b0b0e 0x5e00580010012 0x2e842f98b3304f9)) (q (w 0x1ccc1698acd095e 0x1bd43648b410242 0xdac5a382050282 0x50c00640198b3e) (w 0x9c41080050e9a 0x5c00c88231062 0x3c00a806f0082 0xdac615859f0b0e)))) (q (q (q (w 0x2c00980010012 0x297a002c2f9000e 0x22d445387f90a3a 0xc0400480010016) (w 0x65a003ccfd0026 0x242c418880f01c6 0x56014804c801b 0x208c3f8851d18b5)) (q (w 0x1c15e800d002a 0x4c67e80050602 0x2c004806f0082 0x1600782f90002) (w 0x240028b1d1271 0x667780010016 0x40058cfd003d 0x205a000c00b08b6))) (q (q (w 0x33f4001800119be 0x4073400599de 0x10c44e400799be 0x8340488a050fee) (w 0x2272004c4210142 0x1fdc3888531186e 0xbc14c838d0eb2 0x2403988b90f6e)) (q (w 0x108408180a10a06 0x266d0888f112e 0xd046b18145072d 0x31d409d81aa8017) (w 0x2b9c00585eb1132 0xfa432686710cda 0x3640b84530ece 0x31d429f8d630bd5)))))) (q (q (q (q (q (w 0x17aa007cb5b0392 0x140c03f8c430d66 0x33f4443879f01fe 0x223423a8817110a) (w 0x4e000806f0082 0x19cc2f583490fad 0xfac2bf8c430eee 0x4c209844d0462)) (q (w 0x11d400680ef001e 0x17dc44789790082 0x1bc4468da1112e 0x221c44288170012) (w 0x4002800719fa 0x2e00580f4801b 0x1dfc0b8855b05bd 0x134c268842d001e))) (q (q (w 0x1ed46bd80ef0d8a 0x1cc45c899108d2 0x197433a800b001a 0x11d44bc888f1122) (w 0x22342fb8da10082 0x221440b800900de 0x1c0028cfd110e 0x30da006c001112e)) (q (w 0xddc2848c0f00c2 0x24446800d113a 0x221444b888f102e 0x1c0008cfd110e) (w 0x3682004ccef19be 0x1c00480110002 0x404f8cdf000a 0x2c0128a02800b)))) (q (q (q (w 0x11544428ccd0a6e 0x11d467e88170006 0x21408d8071111a 0x14003806f09be) (w 0x274429a40098002 0x22741ee85130e92 0xc038888d0012 0x33f444388170236)) (q (w 0x137c04287f7110a 0x4002800700de 0x337c0008da119de 0x162002c001013e) (w 0x120c41c400788a2 0x145406883610992 0x45a004c049111a 0x25e423a8509018e))) (q (q (w 0x2426f8007111a 0x221c442889d06ee 0x26c1f485631afe 0xc2288001066a) (w 0x223c40b800519fa 0xfc44640078002 0x221c44780070612 0x114419a889d110a)) (q (w 0x1467e88170006 0x33bc002845b0002 0x2619a804e800f 0x221467e8887000a) (w 0x1c32003c0070002 0x33f400380038006 0x412440078002 0x240014007800e))))) (w 0x221467e8887000a 0x27c66f80070002 0xb650002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h103 h104 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z910 82),(R u34 Z1801 34),(R u55 Z2860 55)⟩,⟨⟨Z332,(R Z4032 u23 23),Z332,Z332⟩,Z1156,Z2093,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z563,Z4135,Z563,Z563⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨(R (R Z748 u31 31) u47 47),Z1514,Z2624,Z3837⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3971,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R u103 Z1892 103),Z2948⟩,⟨⟨(R u104 Z399 104),Z4051,(R u104 Z399 104),(R u104 Z399 104)⟩,Z1212,(R u34 Z2128 34),Z3324⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,Z1399,Z2356,Z3642⟩,⟨Z784,Z1547,Z2679,Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3988,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1032,(R u104 (R u98 Z1944 98) 104),Z2992⟩,⟨⟨(R u65 Z450 65),Z4073,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,(R (R Z2196 u47 47) u59 59),Z3456⟩,⟨Z650,Z1436,Z2376,Z3735⟩,⟨Z807,(R Z1627 u31 31),(R u55 Z2716 55),Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),(R u104 Z2051 104),Z3087⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,(R u18 Z1299 18),Z2240,Z3524⟩,⟨Z694,(R u95 Z1476 95),(R (R Z2537 u97 97) u114 114),Z3773⟩,⟨Z828,(R u34 (R Z1729 u2 2) 34),Z2781,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,(R u104 (R u98 Z1826 98) 104),(R u104 Z2897 104)⟩,⟨⟨(R u103 Z336 103),Z4036,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u95 Z1169 95),Z2100,Z3223⟩,⟨⟨Z588,Z4139,Z588,Z588⟩,(R u95 Z1368 95),Z2332,Z3615⟩,⟨(R u95 Z756 95),Z1532,(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R Z1903 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4057,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,(R u98 Z2152 98),Z3333⟩,⟨⟨Z626,Z4161,Z626,Z626⟩,Z1404,Z2361,Z3661⟩,⟨Z788,(R u127 (R u95 Z1588 95) 127),Z2690,Z3879⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3997,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u104 (R u103 Z1988 103) 104),Z2998⟩,⟨⟨Z486,Z4077,Z486,Z486⟩,Z1271,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3465⟩,⟨Z654,Z1440,Z2381,Z3741⟩,⟨Z813,(R (R Z1631 u31 31) u64 64),Z2745,Z3914⟩⟩,⟨⟨⟨Z275,(R Z4017 u23 23),Z275,Z275⟩,(R u18 Z1094 18),(R u104 Z2055 104),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z542,Z4121,Z542,Z542⟩,(R u82 Z1319 82),Z2276,Z3553⟩,⟨Z702,(R u95 Z1487 95),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3961,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z952,(R u98 Z1841 98),Z2912⟩,⟨⟨(R u103 Z345 103),Z4042,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1196,Z2109,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,Z1375,Z2338,Z3619⟩,⟨(R Z772 u111 111),Z1536,Z2647,Z3860⟩⟩,⟨⟨⟨Z139,Z3980,Z139,Z139⟩,(R u82 Z997 82),(R u34 Z1922 34),Z2969⟩,⟨⟨(R u1 Z426 1),Z4062,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1228,(R Z2166 u108 108),Z3341⟩,⟨⟨Z632,Z4165,Z632,Z632⟩,Z1413,Z2365,Z3706⟩,⟨Z792,(R u127 (R u95 Z1595 95) 127),(R Z2697 u114 114),Z3897⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4005,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,(R u104 (R u103 Z2040 103) 104),Z3007⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1282,Z2224,Z3491⟩,⟨Z659,Z1452,(R (R Z2458 u47 47) u64 64),Z3759⟩,⟨Z817,(R u95 Z1638 95),(R (R Z2750 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4023 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1109 82),Z2064,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3574⟩,⟨Z718,Z1501,(R u55 Z2595 55),Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1778 103),(R Z2802 u114 114),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3965,(R u1 Z100 1),(R u1 Z100 1)⟩,Z963,(R Z1875 u39 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z378 u40 40),Z4047,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1202,(R Z2116 u97 97),Z3318⟩,⟨⟨(R Z614 u108 108),Z4153,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1391 u123 123),Z2343,Z3635⟩,⟨Z780,Z1541,Z2664,Z3866⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,(R u82 Z1010 82),(R u98 Z1937 98),Z2978⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨Z638,Z1427,Z2370,Z3722⟩,⟨Z796,(R u95 Z1600 95),(R u55 Z2703 55),Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4009,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u104 (R u103 Z2044 103) 104),(R Z3016 u114 114)⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,Z1288,Z2231,Z3498⟩,⟨Z667,(R (R Z1471 u31 31) u61 61),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3764⟩,⟨Z821,(R u34 (R u1 Z1666 1) 34),Z2767,Z3924⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),(R Z4028 u23 23),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u82 Z1119 82),Z2083,Z3196⟩,⟨⟨Z557,Z4130,Z557,Z557⟩,Z1341,(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨Z722,Z1507,(R u55 Z2606 55),Z3823⟩,⟨(R u82 Z902 82),(R u103 Z1791 103),(R u63 (R u55 Z2811 55) 63),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3952,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1802 34),(R u55 Z2863 55)⟩,⟨⟨(R u103 Z333 103),(R Z4033 u23 23),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u95 Z1157 95),Z2094,Z3220⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,(R (R Z1364 u31 31) u59 59),Z2329,Z3596⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,Z2630,Z3840⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3972,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),(R u103 Z1893 103),Z2958⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,Z1214,(R u34 Z2131 34),Z3325⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,Z1400,Z2357,Z3644⟩,⟨Z785,Z1548,Z2680,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3991,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1043,(R u98 Z1948 98),Z2994⟩,⟨⟨(R u65 Z452 65),Z4074,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1260,Z2211,Z3460⟩,⟨Z651,Z1437,Z2377,Z3737⟩,⟨Z810,(R (R Z1628 u31 31) u64 64),Z2732,Z3909⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),(R u104 Z2052 104),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z531,Z4118,Z531,Z531⟩,(R u18 Z1303 18),Z2242,Z3525⟩,⟨Z695,Z1478,(R (R Z2538 u97 97) u114 114),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2782,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3958,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u23 23),(R u98 Z1828 98),(R u104 Z2901 104)⟩,⟨⟨(R u103 Z341 103),Z4039,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u95 Z1172 95),Z2102,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z590,Z4140,Z590,Z590⟩,Z1370,Z2333,Z3616⟩,⟨(R u95 Z762 95),Z1533,(R Z2643 u119 119),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),Z1905,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,(R u98 Z2160 98),Z3335⟩,⟨⟨Z628,Z4162,Z628,Z628⟩,Z1406,Z2362,Z3670⟩,⟨Z789,(R u127 (R u95 Z1589 95) 127),Z2691,Z3881⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3998,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,(R u104 (R u103 Z1991 103) 104),Z3001⟩,⟨⟨Z489,Z4078,Z489,Z489⟩,Z1274,(R (R Z2220 u108 108) u123 123),Z3467⟩,⟨Z656,Z1441,Z2435,Z3745⟩,⟨Z814,(R u95 Z1633 95),(R (R Z2747 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨Z287,(R Z4018 u23 23),Z287,Z287⟩,(R u18 Z1095 18),(R u104 Z2056 104),Z3112⟩,⟨⟨Z543,Z4122,Z543,Z543⟩,(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3559⟩,⟨Z703,Z1490,(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2789,Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z3962,Z88,Z88⟩,Z953,Z1852,Z2922⟩,⟨⟨(R u103 Z346 103),Z4044,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1197,(R Z2112 u97 97),(R Z3228 u125 125)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,(R u95 Z1378 95),Z2339,Z3620⟩,⟨Z777,Z1538,Z2652,Z3861⟩⟩,⟨⟨⟨Z160,(R Z3981 u23 23),Z160,Z160⟩,(R u82 Z998 82),(R u34 Z1924 34),Z2971⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1229,Z2170,Z3359⟩,⟨⟨Z633,Z4166,Z633,Z633⟩,Z1420,Z2367,Z3716⟩,⟨Z793,(R u127 (R u95 Z1597 95) 127),(R Z2699 u114 114),Z3899⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,(R u104 (R u103 Z2041 103) 104),Z3010⟩,⟨⟨Z513,Z4091,Z513,Z513⟩,Z1283,Z2228,Z3493⟩,⟨Z663,Z1453,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3760⟩,⟨Z818,(R u95 Z1640 95),(R (R Z2752 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨Z300,(R Z4024 u23 23),Z300,Z300⟩,(R u82 Z1113 82),Z2070,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z548,Z4127,Z548,Z548⟩,(R u82 Z1332 82),Z2307,Z3575⟩,⟨Z719,Z1502,(R u55 Z2600 55),Z3818⟩,⟨(R u18 Z890 18),Z1780,(R Z2804 u114 114),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3966,(R u1 Z102 1),(R u1 Z102 1)⟩,Z964,(R u103 Z1880 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u104 Z386 104),Z4048,(R u104 Z386 104),(R u104 Z386 104)⟩,(R Z1205 u23 23),Z2117,Z3319⟩,⟨⟨(R Z615 u108 108),Z4154,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1394,Z2344,Z3637⟩,⟨Z781,Z1542,Z2667,Z3868⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R u82 Z1011 82),(R u98 Z1938 98),Z2989⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,(R Z2192 u47 47),Z3437⟩,⟨Z645,Z1430,Z2371,Z3724⟩,⟨Z797,Z1606,(R u55 Z2704 55),Z3903⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u104 (R u103 Z2045 103) 104),(R Z3017 u114 114)⟩,⟨⟨Z524,Z4099,Z524,Z524⟩,(R u18 Z1290 18),Z2232,Z3500⟩,⟨Z668,(R (R Z1473 u31 31) u61 61),Z2488,Z3765⟩,⟨Z822,(R u34 (R u1 Z1668 1) 34),Z2768,Z3925⟩⟩,⟨⟨⟨Z328,(R Z4029 u23 23),Z328,Z328⟩,(R u82 Z1120 82),Z2086,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,Z1344,(R Z2324 u111 111),Z3589⟩,⟨Z723,Z1509,(R u55 Z2607 55),Z3829⟩,⟨(R u82 Z903 82),Z1792,(R u63 (R u55 Z2817 55) 63),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R u34 Z1813 34),(R u55 Z2866 55)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,(R u95 Z1160 95),Z2096,Z3221⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,(R (R Z1366 u31 31) u59 59),Z2330,Z3613⟩,⟨(R (R Z750 u31 31) u47 47),Z1516,Z2636,Z3841⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),(R u103 Z1894 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,Z1215,(R u98 Z2148 98),Z3327⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1401,Z2358,Z3651⟩,⟨Z786,(R u127 (R u95 Z1583 95) 127),Z2681,Z3877⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3995,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1046 u23 23),(R u98 Z1950 98),Z2995⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1265,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3462⟩,⟨Z652,Z1438,Z2378,Z3738⟩,⟨Z811,(R (R Z1629 u31 31) u64 64),Z2733,Z3912⟩⟩,⟨⟨⟨Z244,Z4015,Z244,Z244⟩,(R u18 Z1088 18),(R u104 Z2053 104),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z532,Z4119,Z532,Z532⟩,(R u18 Z1305 18),Z2243,Z3546⟩,⟨Z700,(R u95 Z1484 95),(R (R Z2539 u97 97) u114 114),Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2783,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,(R u104 (R u98 Z1837 98) 104),(R u104 Z2904 104)⟩,⟨⟨(R u103 Z342 103),Z4040,(R u103 Z342 103),(R u103 Z342 103)⟩,(R Z1178 u119 119),Z2103,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z593,Z4141,Z593,Z593⟩,(R u95 Z1372 95),Z2335,Z3617⟩,⟨(R u95 Z764 95),Z1534,(R (R Z2645 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u34 Z1910 34),Z2965⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,(R u98 Z2161 98),Z3337⟩,⟨⟨Z630,Z4163,Z630,Z630⟩,Z1407,Z2363,Z3697⟩,⟨Z790,(R u127 (R u95 Z1592 95) 127),Z2693,Z3895⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3999,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3003⟩,⟨⟨Z497,Z4081,Z497,Z497⟩,Z1277,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3488⟩,⟨Z657,Z1442,Z2448,Z3756⟩,⟨Z815,(R u95 Z1634 95),(R (R Z2748 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨Z288,(R Z4019 u23 23),Z288,Z288⟩,(R u82 Z1103 82),(R u104 Z2057 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z544,Z4123,Z544,Z544⟩,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3560⟩,⟨Z705,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1769 u39 39),Z2793,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3963 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,Z961,Z1861,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z347,Z4045,Z347,Z347⟩,Z1199,(R Z2114 u97 97),(R Z3229 u128 128)⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,(R u95 Z1379 95),Z2341,Z3632⟩,⟨Z778,Z1539,Z2655,Z3863⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3982 u23 23),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),(R u104 (R u98 Z1932 98) 104),Z2972⟩,⟨⟨(R u65 Z440 65),Z4064,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1234,Z2174,Z3385⟩,⟨⟨Z634,Z4167,Z634,Z634⟩,Z1424,Z2368,Z3718⟩,⟨Z794,(R u127 (R u95 Z1598 95) 127),Z2700,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4007,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,(R u104 (R u103 Z2042 103) 104),(R Z3013 u114 114)⟩,⟨⟨Z518,Z4093,Z518,Z518⟩,Z1286,Z2229,Z3495⟩,⟨Z664,(R (R Z1469 u31 31) u61 61),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3762⟩,⟨Z819,(R Z1658 u128 128),Z2753,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z302,(R Z4025 u23 23),Z302,Z302⟩,(R u82 Z1114 82),Z2076,Z3177⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,(R u82 Z1334 82),Z2309,Z3578⟩,⟨Z720,Z1503,(R u55 Z2601 55),Z3820⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1789 103),(R Z2805 u114 114),(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3967,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R u103 Z1881 103),Z2946⟩,⟨⟨Z393,Z4049,Z393,Z393⟩,Z1210,(R u34 Z2119 34),Z3321⟩,⟨⟨(R Z616 u108 108),Z4155,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1395,Z2345,Z3639⟩,⟨Z782,Z1545,Z2670,Z3873⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1012 82),(R u104 (R u98 Z1942 98) 104),Z2990⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,(R (R Z2193 u47 47) u59 59),Z3439⟩,⟨Z646,Z1432,Z2374,Z3730⟩,⟨Z804,Z1617,(R u55 Z2712 55),Z3904⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4011,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u104 (R u103 Z2046 103) 104),Z3071⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,(R u18 Z1293 18),Z2233,Z3505⟩,⟨Z670,(R u95 Z1474 95),Z2511,Z3767⟩,⟨Z824,(R u34 (R u1 Z1669 1) 34),Z2773,Z3926⟩⟩,⟨⟨⟨(R u103 Z330 103),(R Z4030 u23 23),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1121 82),Z2089,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z559,Z4132,Z559,Z559⟩,Z1349,(R (R Z2325 u111 111) u125 125),Z3591⟩,⟨Z724,Z1510,(R u55 Z2613 55),Z3833⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R Z1824 u40 40),(R (R Z2885 u40 40) u64 64)⟩,⟨⟨(R u103 Z335 103),Z4035,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u95 Z1166 95),Z2097,Z3222⟩,⟨⟨Z571,Z4138,Z571,Z571⟩,(R (R Z1367 u31 31) u59 59),Z2331,Z3614⟩,⟨(R u95 Z753 95),Z1529,(R (R Z2641 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),Z1898,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u98 Z2151 98),Z3328⟩,⟨⟨Z624,Z4160,Z624,Z624⟩,Z1403,Z2359,Z3654⟩,⟨Z787,(R u127 (R u95 Z1586 95) 127),Z2682,Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3996,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1053,(R u104 (R u103 Z1985 103) 104),Z2997⟩,⟨⟨(R Z483 u2 2),Z4076,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1268,(R (R Z2218 u108 108) u111 111),Z3463⟩,⟨Z653,Z1439,Z2379,Z3739⟩,⟨Z812,(R (R Z1630 u31 31) u64 64),Z2736,Z3913⟩⟩,⟨⟨⟨Z262,Z4016,Z262,Z262⟩,(R u18 Z1089 18),(R u104 Z2054 104),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z539,Z4120,Z539,Z539⟩,(R u82 Z1316 82),Z2247,Z3547⟩,⟨Z701,(R u95 Z1485 95),(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2787,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R u104 (R u98 Z1838 98) 104),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u103 Z344 103),Z4041,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1182,Z2106,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z594,Z4143,Z594,Z594⟩,(R u95 Z1373 95),Z2337,Z3618⟩,⟨(R u95 Z767 95),Z1535,(R (R Z2646 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u34 Z1911 34),Z2966⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1226,(R u98 Z2163 98),Z3339⟩,⟨⟨Z631,Z4164,Z631,Z631⟩,Z1412,Z2364,Z3704⟩,⟨Z791,(R u127 (R u95 Z1594 95) 127),(R Z2696 u114 114),Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4000,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,(R u104 (R u103 Z2039 103) 104),Z3004⟩,⟨⟨Z498,Z4083,Z498,Z498⟩,Z1280,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z658,Z1447,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3758⟩,⟨Z816,(R u95 Z1635 95),(R Z2749 u119 119),Z3917⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4020 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),(R u104 Z2063 104),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3572⟩,⟨Z714,Z1500,Z2594,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1777 103),Z2794,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3964,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,Z1872,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,Z1200,(R Z2115 u97 97),Z3317⟩,⟨⟨(R Z613 u108 108),Z4151,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1381,Z2342,Z3633⟩,⟨Z779,Z1540,Z2656,Z3864⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u82 Z1009 82),(R u98 Z1936 98),Z2977⟩,⟨⟨(R u65 Z441 65),Z4065,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2185,Z3399⟩,⟨Z637,Z1426,Z2369,Z3719⟩,⟨Z795,(R u127 (R u95 Z1599 95) 127),(R u55 Z2701 55),Z3901⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,(R u104 (R u103 Z2043 103) 104),(R Z3015 u114 114)⟩,⟨⟨Z519,Z4095,Z519,Z519⟩,Z1287,Z2230,Z3496⟩,⟨Z665,(R (R Z1470 u31 31) u61 61),(R (R Z2461 u40 40) u64 64),Z3763⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),Z2755,Z3923⟩⟩,⟨⟨⟨Z305,(R Z4026 u23 23),Z305,Z305⟩,(R u82 Z1115 82),Z2080,Z3194⟩,⟨⟨Z556,Z4129,Z556,Z556⟩,Z1337,Z2320,Z3579⟩,⟨Z721,Z1504,Z2604,Z3821⟩,⟨(R u82 Z901 82),(R u103 Z1790 103),(R u63 (R u55 Z2808 55) 63),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,Z1886,Z2947⟩,⟨⟨(R u104 Z395 104),Z4050,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1211,(R u34 Z2125 34),Z3323⟩,⟨⟨(R Z617 u108 108),Z4156,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1398,Z2351,Z3641⟩,⟨Z783,Z1546,Z2678,Z3874⟩⟩,⟨⟨⟨Z194,Z3987,Z194,Z194⟩,Z1023,(R u104 (R u98 Z1943 98) 104),Z2991⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R (R Z2195 u47 47) u59 59),Z3452⟩,⟨Z648,Z1433,Z2375,Z3733⟩,⟨Z805,Z1620,(R u55 Z2713 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),(R u104 (R u103 Z2047 103) 104),Z3085⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,(R u18 Z1297 18),Z2235,Z3521⟩,⟨Z674,(R u95 Z1475 95),Z2525,Z3769⟩,⟨Z827,(R u34 Z1719 34),Z2776,Z3929⟩⟩,⟨⟨⟨Z331,(R Z4031 u23 23),Z331,Z331⟩,Z1126,Z2091,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z561,Z4133,Z561,Z561⟩,(R Z1362 u31 31),(R (R Z2326 u111 111) u125 125),Z3593⟩,⟨(R (R Z747 u31 31) u47 47),Z1513,Z2623,Z3835⟩,⟨(R u82 Z907 82),Z1799,Z2859,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
