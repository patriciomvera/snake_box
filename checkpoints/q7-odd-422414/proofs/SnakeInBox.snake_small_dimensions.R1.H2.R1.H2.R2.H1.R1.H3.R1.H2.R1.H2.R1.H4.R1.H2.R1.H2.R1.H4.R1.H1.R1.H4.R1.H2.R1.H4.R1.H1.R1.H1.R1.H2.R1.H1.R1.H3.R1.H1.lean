import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2573788 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (lf 12416524425) (lf 14027432077) (lf 1630362445917470794)) (node (node (lf 9961593105863866925062) (lf 1277980) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 132503030849709) (lf 12470404365078758055954) (lf 16309313747)) (node (node (lf 47832447000599) (lf 133055940280416) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 119311441666201) (lf 3227907)) (node (lf 51131384569877) (lf 113812943986823) (lf 53332690051161) (lf 3244351))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (lf 129204361715851) (lf 114363102478534) (lf 68726792478797)) (node (node (lf 44531361898505) (lf 1835104) (lf 44531361898505) (lf 44531361898505)) (lf 63225878454323) (lf 7852499029) (lf 139104664330421)) (node (lf 13745439023113) (lf 33539064422427) (lf 121510733373595) (lf 3490065)) (node (lf 53328528777233) (lf 7047159881) (lf 123709823844512) (lf 3359055))) (node (node (node (lf 900812294115631238) (lf 3408255) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686285) (lf 62128917192777) (lf 1080994218401956012)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 1089973376620322962) (lf 52232641470535) (lf 1693423836420964408)) (node (lf 6789122479188201341064) (lf 68723570860077) (lf 53332555702301) (lf 3227941)) (node (lf 1482925) (lf 58829040082955) (lf 56631493189671) (lf 3490139))) (node (node (node (lf 13624369291) (lf 131951059927056) (lf 13624369291) (lf 13624369291)) (lf 96218744414351) (lf 132506252353737) (lf 132506990543024)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638441930803) (lf 53332287348821) (lf 16980476124)) (node (lf 10404369013426299748362) (lf 630857) (lf 139103322218701) (lf 3309873)) (node (lf 819750800968704134) (lf 1053955576194228362) (lf 62129454243913) (lf 3408231)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 1695823) (lf 130307900334283)) (node (node (lf 113809185431687) (lf 119857237147676) (lf 113809185431687) (lf 113809185431687)) (lf 11879702673) (lf 133605361361107) (lf 1099011914909499570)) (node (node (lf 10256777027746147745798) (lf 133056342933606) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 3825655833) (lf 977398781112287384) (lf 3326211)) (node (lf 85837127663781805736230924) (lf 127008023109831) (lf 53332555735073) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (lf 1053937981860438154) (lf 113813011087502) (lf 13429734148749316948012)) (node (node (lf 44533509398541) (lf 1982578) (lf 44533509398541) (lf 44533509398541)) (lf 63225610002451) (lf 14295916693) (lf 1990887)) (node (lf 48932092846103) (lf 11584834534455803985946) (lf 120960977617050) (lf 3293463)) (node (lf 123705863938201) (lf 13490512009) (lf 1859683) (lf 3539279))) (node (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 123709085573325) (lf 62129722695729)) (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 12617996333166656897046) (lf 68727329366109)) (node (lf 7969822190145161576584) (lf 11658617006051033448476) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 30239321546759) (lf 12175256455500821782538) (lf 1612345298024710182) (lf 3318163))) (node (node (node (lf 42333143965709) (lf 1245208) (lf 42333143965709) (lf 42333143965709)) (lf 96218677297294) (lf 8855446076609906966728) (lf 64329148555347)) (node (node (lf 86321931657363) (lf 131955757547606) (lf 86321931657363) (lf 86321931657363)) (lf 34638441930775) (lf 5973401625) (lf 778303)) (node (lf 120407060603019) (lf 1745101) (lf 139103053652125) (lf 3359031)) (node (lf 1384489) (lf 7315497035) (lf 7584161833) (lf 3539303)))) (node (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 12322785372643846045710) (lf 129758144512170)) (node (node (lf 783705509597364358) (lf 133051376877596) (lf 783705509597364358) (lf 783705509597364358)) (lf 16174686381) (lf 133605361344659) (lf 7852679221)) (node (node (lf 118207768879239) (lf 138554169589866) (lf 118207768879239) (lf 118207768879239)) (lf 12416639157) (lf 51133398278171) (lf 3482023)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 106390194929471084095471648) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 53331750412361) (lf 132507057873101)) (node (node (lf 82209907429036952849072140) (lf 113261912113206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 100617462112403) (lf 16443482325) (lf 1892535)) (node (lf 84626873552489231146975240) (lf 12550815914) (lf 53332555817045) (lf 3244315)) (node (lf 10805780625) (lf 15638143177) (lf 194621209395299) (lf 3408215))) (node (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (lf 11142112670088899674150) (lf 132505178595529) (lf 13577380161132188991536)) (node (node (lf 12013707411) (lf 138550948364346) (lf 12013707411) (lf 12013707411)) (lf 93091568025198314593337364) (lf 14564384979) (lf 14020102025498824900700)) (node (lf 50029725442067) (lf 4228309039) (lf 123709890977949) (lf 3522861)) (node (lf 56628540137479) (lf 129206509478091) (lf 128108608413863) (lf 3473761))) (node (node (node (lf 918828892453707914) (lf 117657945423896) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189333009) (lf 1728595) (lf 1666395641519816786)) (node (node (lf 954848893111279762) (lf 126458467762266) (lf 954848893111279762) (lf 954848893111279762)) (lf 11437260579666835947558) (lf 6510288969) (lf 8658067553)) (node (lf 837755303000948874) (lf 56630687948871) (lf 6510338139) (lf 3506487)) (node (lf 7046832169) (lf 7315628109) (lf 132506789404841) (lf 3441003)))) (node (node (node (node (lf 4764852231) (lf 3309941) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 114912858300615) (lf 1941613)) (node (node (lf 927837190347636870) (lf 1523770) (lf 927837190347636870) (lf 927837190347636870)) (lf 8855234388183685070992) (lf 1744981) (lf 13724936101522781667380)) (node (lf 963870386017198226) (lf 12416524441) (lf 12765570287955624935450) (lf 3408135)) (node (lf 990879889489035404) (lf 5973286983) (lf 123709890961569) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 62127843434513) (lf 139104396091597)) (node (node (lf 97317584773263) (lf 126456051843126) (lf 97317584773263) (lf 97317584773263)) (lf 133603213631667) (lf 52232775721043) (lf 7852597305)) (node (lf 101715094462613) (lf 102816283967642) (lf 68725718605853) (lf 3522845)) (node (lf 1008894837687255184) (lf 1663051) (lf 16242262243) (lf 3539287))) (node (node (node (lf 10403045515) (lf 119856431841296) (lf 10403045515) (lf 10403045515)) (lf 11142112669538808283150) (lf 132505178595473) (lf 132507057660081)) (node (node (lf 14161207443) (lf 126457662455886) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 14430134423) (lf 139104664527069)) (node (lf 50031738707987) (lf 1507488) (lf 121510733389981) (lf 3457327)) (node (lf 127005338443943) (lf 120410416439435) (lf 15503777959) (lf 3162467))) (node (node (node (lf 43431850270727) (lf 128653061865496) (lf 43431850270727) (lf 43431850270727)) (lf 62125695639569) (lf 63228026216531) (lf 16443662563)) (node (node (lf 30238247673875) (lf 138553095848026) (lf 30238247673875) (lf 30238247673875)) (lf 12416639155) (lf 123709622509781) (lf 3162371)) (node (lf 33537319477275) (lf 12027664488512367419398) (lf 6376087631) (lf 3391803)) (node (lf 15637749927) (lf 15906480331) (lf 131957033337000) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (lf 15637881001) (lf 15906611405) (lf 1630362445917470762)) (node (node (lf 96216999387275) (lf 102265050841116) (lf 96216999387275) (lf 96216999387275)) (lf 11879702697) (lf 12470512451469814947858) (lf 16309313715)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 3825655861) (lf 123709622493337) (lf 3260675)) (node (lf 51131384569869) (lf 127008023060679) (lf 53332690051153) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 936862535504150670) (lf 68726792478765)) (node (node (lf 44533509398543) (lf 1884262) (lf 44533509398543) (lf 44533509398543)) (lf 63225475784723) (lf 14564368595) (lf 138554908754132)) (node (lf 48929945346069) (lf 32439015923739) (lf 120410684874907) (lf 3522833)) (node (lf 53328528744465) (lf 14027399367) (lf 123709823778976) (lf 3440975))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906250925) (lf 53331750363153) (lf 1135037413930401964)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 52232641470487) (lf 1693423836420833336)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 68725987057693) (lf 3309861)) (node (lf 12081004712) (lf 58829979639883) (lf 1612345848116297798) (lf 3539291))) (node (node (node (lf 13624500363) (lf 133050571571216) (lf 13624500363) (lf 13624500363)) (lf 96768768688294) (lf 123709085524113) (lf 132506722107568)) (node (node (lf 15944596496403) (lf 123159664394326) (lf 15944596496403) (lf 15944596496403)) (lf 31339772796967) (lf 53332287348809) (lf 139104597410012)) (node (lf 102814874558611) (lf 178126521466952) (lf 123709890863261) (lf 3162419)) (node (lf 1035927981531660455) (lf 1053962173263995018) (lf 7047274569) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 44535523139655) (lf 130307900334251)) (node (node (lf 113811198713999) (lf 123155772080156) (lf 113811198713999) (lf 113811198713999)) (lf 16174686383) (lf 120410819158163) (lf 2007157)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 3825639449) (lf 1008925627905540248) (lf 3350935)) (node (lf 121506840682651) (lf 118211393151111) (lf 53332287299617) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 1053944578930204810) (lf 1712209) (lf 13429788191944845393964)) (node (node (lf 44533509398537) (lf 2064508) (lf 44533509398537) (lf 44533509398537)) (lf 11289668611578937106450) (lf 14832836821) (lf 1990871)) (node (lf 48929945329673) (lf 11584834533905444192282) (lf 120960977551514) (lf 3375385)) (node (lf 10805813393) (lf 14564335817) (lf 63229100089443) (lf 3162451))) (node (node (node (lf 2885804043) (lf 83572547584016) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 132505178595533) (lf 62129722499121)) (node (node (lf 5570453523) (lf 128655343566906) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 12617996333166656798742) (lf 68727329366077)) (node (lf 7969822190145161560200) (lf 11658900734476825231388) (lf 123709890978005) (lf 3244331)) (node (lf 56628540153895) (lf 12175328513094859710474) (lf 15638257891) (lf 3375457))) (node (node (node (lf 95118293049483) (lf 100065759117336) (lf 95118293049483) (lf 95118293049483)) (lf 1450033) (lf 8265082710607389065360) (lf 64329148555315)) (node (node (lf 99516339658901) (lf 133055269191766) (lf 99516339658901) (lf 99516339658901)) (lf 34638307680295) (lf 6510288981) (lf 210015311609918)) (node (lf 120409073885339) (lf 14228750536) (lf 8265136760400524181660) (lf 3408183)) (node (lf 3288670247) (lf 6241787981) (lf 62129453998121) (lf 3342697)))) (node (node (node (node (lf 4764803079) (lf 3424627) (lf 4764803079) (lf 4764803079)) (lf 10994520702001000833034) (lf 12322848423588720623630) (lf 129758144315562)) (node (node (lf 927820697673220230) (lf 138548935098396) (lf 927820697673220230) (lf 927820697673220230)) (lf 11879653521) (lf 981902380739747986) (lf 68727329415221)) (node (node (lf 118209782145171) (lf 133057014022256) (lf 118209782145171) (lf 118209782145171)) (lf 12416639145) (lf 51133398212635) (lf 3514795)) (node (lf 990879889489084564) (lf 1035945575462789254) (lf 106390194929471083827036192) (lf 3211591))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 7315234859) (lf 62127843434569) (lf 132507057873069)) (node (node (lf 82209907429036952849072136) (lf 117659958689846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102816485367955) (lf 14832803989) (lf 1761463)) (node (lf 84628054252200188107210772) (lf 12550815898) (lf 53332555817037) (lf 3277083)) (node (lf 123705863905425) (lf 14564270217) (lf 133606435250403) (lf 3424599))) (node (node (node (lf 9597722763) (lf 102264245534736) (lf 9597722763) (lf 9597722763)) (lf 11142049619144025096206) (lf 114912858284177) (lf 13577380161132188794928)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (lf 12416622771) (lf 14564384967) (lf 14020102025498824900668)) (node (lf 32437539397643) (lf 1432179320012849198) (lf 139103053766869) (lf 3359023)) (node (lf 10847144912192706764806) (lf 129207314784459) (lf 15504007367) (lf 3490145))) (node (node (node (lf 1171471) (lf 119856968712216) (lf 1171471) (lf 1171471)) (lf 62125695688745) (lf 63227757764691) (lf 1666395641519816754)) (node (node (lf 954862087250813074) (lf 128657491050586) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437260579666835947542) (lf 53332287234073) (lf 1056881)) (node (lf 981870491076804746) (lf 47834057990151) (lf 6510338135) (lf 3522871)) (node (lf 7046897705) (lf 100344827939109294114947084) (lf 132506789159081) (lf 3457387)))) (node (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 114912858300559) (lf 68727060930667)) (node (node (lf 1187857) (lf 1687630) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 5973385299) (lf 139104664576213)) (node (lf 963870386017198214) (lf 833265998702641304) (lf 12765570287405265141786) (lf 3211535)) (node (lf 1318945) (lf 7047028807) (lf 123709890896033) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651596) (lf 62128917192781) (lf 139104396091565)) (node (node (lf 114909770817679) (lf 128655075131446) (lf 114909770817679) (lf 114909770817679)) (lf 133603213598867) (lf 48934106587159) (lf 7852466233)) (node (lf 101715094462601) (lf 33539064504349) (lf 68725987057749) (lf 3293473)) (node (lf 160532187676712) (lf 50033081294923) (lf 1892455) (lf 3359067))) (node (node (node (lf 11476787339) (lf 123154966773776) (lf 11476787339) (lf 11476787339)) (lf 97318524510375) (lf 132506252353741) (lf 132506789224625)) (node (node (lf 12013756563) (lf 128656685744206) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 14430036119) (lf 139104597410012)) (node (lf 50031738707979) (lf 1441952) (lf 139103053766813) (lf 3506479)) (node (lf 100616656707719) (lf 129206509461643) (lf 1044962122311188646) (lf 3309923))) (node (node (node (lf 43433863553039) (lf 131951596797976) (lf 43433863553039) (lf 43433863553039)) (lf 11215841098488869093392) (lf 50033618214931) (lf 16443662547)) (node (node (lf 47830433718291) (lf 126458870415456) (lf 47830433718291) (lf 47830433718291)) (lf 12416639143) (lf 119311441764505) (lf 3187075)) (node (lf 15944730714125) (lf 12027736550504451858438) (lf 6376054863) (lf 3473723)) (node (lf 12416589993) (lf 13758980237) (lf 1925227) (lf 3309933))))) (node (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (lf 1400875) (lf 14832738445) (lf 1630362445917274154)) (node (node (lf 113809185431691) (lf 113260167282716) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 12470512453668838203410) (lf 16309182643)) (node (node (lf 47832446984199) (lf 128658296356966) (lf 47832446984199) (lf 47832446984199)) (lf 31339772715033) (lf 123709622395033) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 118210990497927) (lf 53332690051105) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (lf 837765199746654346) (lf 114363102478478) (lf 68727060930637)) (node (node (lf 26939175837705) (lf 1917034) (lf 26939175837705) (lf 26939175837705)) (lf 32439284424723) (lf 14832804051) (lf 138554908754100)) (node (lf 31337759301641) (lf 11584834534455804051498) (lf 120960977617098) (lf 3211543)) (node (lf 1297054836503805968) (lf 14564270279) (lf 123709555343520) (lf 3457359))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 62127843385361) (lf 1135039063399170220)) (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 47834326425623) (lf 1693423835615526968)) (node (lf 7969822190145161576596) (lf 68723570810909) (lf 68725718556701) (lf 3326245)) (node (lf 1368103) (lf 50033081278475) (lf 1612345848116297766) (lf 3244381))) (node (node (node (lf 15944059559947) (lf 138548129792016) (lf 15944059559947) (lf 15944059559947)) (lf 96768768688270) (lf 132505178546321) (lf 1085497268139327664)) (node (node (lf 29139004497941) (lf 126458199326806) (lf 29139004497941) (lf 29139004497941)) (lf 31339772796951) (lf 6510288983) (lf 1056863)) (node (lf 120407060603027) (lf 1679561) (lf 139103322218653) (lf 3309875)) (node (lf 1035923583082487942) (lf 5436448843) (lf 7047274537) (lf 3457383)))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 44535523106831) (lf 130307900137643)) (node (node (lf 113811198697611) (lf 126454307012636) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849681) (lf 133605361377491) (lf 8389566579)) (node (node (lf 118207768879251) (lf 131957099724906) (lf 118207768879251) (lf 118207768879251)) (lf 3825541145) (lf 1794139) (lf 3416479)) (node (lf 121506572230805) (lf 127007486173319) (lf 106390194929471084095537232) (lf 3293509))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 53331750412365) (lf 13429788193594314162220)) (node (node (lf 82208726765350394861289480) (lf 123156980039726) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11289920815357093109778) (lf 16443449557) (lf 1990839)) (node (lf 48932092846101) (lf 102816351084699) (lf 120410617757850) (lf 3490073)) (node (lf 123705863938193) (lf 15638077641) (lf 194620672491619) (lf 3342675))) (node (node (node (lf 5033287691) (lf 85771570872336) (lf 5033287691) (lf 5033287691)) (lf 26941189316623) (lf 114912858316945) (lf 62129454063665)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 7852204085) (lf 12617996332616565440534) (lf 68727329235005)) (node (lf 1269787) (lf 4228341815) (lf 123709890977997) (lf 3309867)) (node (lf 30239724199943) (lf 12175328519691929477130) (lf 15638257863) (lf 3408225))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365777) (lf 8855378520966094717072) (lf 64329148424243)) (node (node (lf 117108525703317) (lf 138552827412566) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680279) (lf 53332287332377) (lf 1056893)) (node (lf 120409073868947) (lf 1630279) (lf 9298154428528259072156) (lf 3424567)) (node (lf 3825541159) (lf 7315529805) (lf 13282160193960348811304) (lf 3359083)))) (node (node (node (node (lf 1543626759) (lf 3473779) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 12322848423588720590862) (lf 1062978719843958954)) (node (node (lf 927837190414786698) (lf 1425454) (lf 927837190414786698) (lf 927837190414786698)) (lf 16174686377) (lf 1089988771796639890) (lf 8389566549)) (node (node (lf 819738705199775878) (lf 138554572243056) (lf 819738705199775878) (lf 819738705199775878)) (lf 12416639129) (lf 12765570287955625001034) (lf 3547567)) (node (lf 990879889489084556) (lf 1646665) (lf 106390194929469984315408416) (lf 3260743))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 62128917192783) (lf 139104127639757)) (node (node (lf 82209907429036952849055752) (lf 119858981978166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 133603213615283) (lf 9003002018649834406036) (lf 133056343752886)) (node (lf 84628054252200188107210760) (lf 12550750362) (lf 68725987057755) (lf 3293467)) (node (lf 15100813465) (lf 15638012041) (lf 15705358563) (lf 3473751))) (node (node (node (lf 10403029131) (lf 113259361976336) (lf 10403029131) (lf 10403029131)) (lf 11142112670088899674126) (lf 132506252353743) (lf 13577380161131920359472)) (node (node (lf 10403111059) (lf 119860592590926) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 14564384919) (lf 14020102025498824769596)) (node (lf 50029725442059) (lf 12416589985) (lf 121510733455517) (lf 3408175)) (node (lf 100617059377319) (lf 120410282221707) (lf 15504007335) (lf 3514795))) (node (node (node (lf 25839664226315) (lf 123155503644696) (lf 25839664226315) (lf 25839664226315)) (lf 62125695688721) (lf 63228026200147) (lf 1666395641519685682)) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579666835849238) (lf 6510288921) (lf 1056865)) (node (lf 981886983751221386) (lf 56630151012359) (lf 6510338127) (lf 3211577)) (node (lf 11879653543) (lf 14027432139) (lf 131957033582760) (lf 3506539)))) (node (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 114912858267791) (lf 62129722712141)) (node (node (lf 26939175854093) (lf 1753174) (lf 26939175854093) (lf 26939175854093)) (lf 32439284441139) (lf 6241853525) (lf 139104664576181)) (node (lf 963870385950048390) (lf 1531963) (lf 121510733439179) (lf 3244303)) (node (lf 18143888220177) (lf 5973352521) (lf 123709622460577) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 53331750395921) (lf 132507057627309)) (node (node (lf 114910844690577) (lf 131953610063926) (lf 114910844690577) (lf 114910844690577)) (lf 1089973376620331187) (lf 52232775721031) (lf 7047159865)) (node (lf 101715094446217) (lf 68723570860085) (lf 53332555767837) (lf 3178789)) (node (lf 1417385) (lf 58829174317131) (lf 57731273482279) (lf 3391835))) (node (node (node (lf 13624270987) (lf 126453501706256) (lf 13624270987) (lf 13624270987)) (lf 97318524510351) (lf 123709085556881) (lf 132506990739664)) (node (node (lf 14161240211) (lf 131955220676686) (lf 14161240211) (lf 14161240211)) (lf 1098979476296319124) (lf 972895731106496662) (lf 16980541676)) (node (lf 10404224881745549475850) (lf 12349472928) (lf 139103322218709) (lf 3522863)) (node (lf 100617059360903) (lf 129207314768011) (lf 1908841) (lf 3342691))) (node (node (node (lf 43433863536647) (lf 133051108442136) (lf 43433863536647) (lf 43433863536647)) (lf 11216124826914660876304) (lf 63227757748243) (lf 16443662515)) (node (node (lf 30238247673863) (lf 128657893703776) (lf 30238247673863) (lf 30238247673863)) (lf 828762948696850582) (lf 123709622509769) (lf 3195139)) (node (lf 51131384569883) (lf 118211393167559) (lf 12913153249393756520526) (lf 3522875)) (node (lf 11879653513) (lf 14832771277) (lf 59930565173291) (lf 3342701))))) (node (node (node (node (node (lf 141838208024582) (lf 3457393) (lf 141838208024582) (lf 141838208024582)) (lf 32438747504683) (lf 15906480269) (lf 1630361895557480490)) (node (node (lf 96216999387271) (lf 117658213859356) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 120410953392339) (lf 133605898215603)) (node (node (lf 10256632912558071889926) (lf 131956831289446) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3825655849) (lf 1008925627905638552) (lf 3293443)) (node (lf 85837127663781805736280076) (lf 127007083520135) (lf 53332555800609) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430763) (lf 114363102445710) (lf 68727060930605)) (node (node (lf 44531361882121) (lf 1966192) (lf 44531361882121) (lf 44531361882121)) (lf 63225878470707) (lf 16443416787) (lf 134706416484532)) (node (lf 48929945346057) (lf 11584834534455804051482) (lf 990912328639266970) (lf 3277079)) (node (lf 10805813401) (lf 15638012103) (lf 1013430876934635680) (lf 3490127))) (node (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (lf 1062946280693907596) (lf 62128917192721) (lf 1974385)) (node (node (lf 3422773267) (lf 123157785346106) (lf 3422773267) (lf 3422773267)) (lf 4094074931) (lf 12617996333166656897094) (lf 2072701)) (node (lf 7969822186296669536392) (lf 68723570745373) (lf 68725718491165) (lf 3162407)) (node (lf 30239724216359) (lf 58829174300683) (lf 1612345848116068390) (lf 3293535))) (node (node (node (lf 24740957921293) (lf 85772107743256) (lf 24740957921293) (lf 24740957921293)) (lf 96768768655502) (lf 132506252353681) (lf 1990771)) (node (node (lf 46731190542357) (lf 128657222615126) (lf 46731190542357) (lf 46731190542357)) (lf 34638441930791) (lf 53332287348761) (lf 1056831)) (node (lf 102814874558603) (lf 1745097) (lf 139103053717661) (lf 3522869)) (node (lf 1035927981128999046) (lf 6241755211) (lf 7584161865) (lf 3506535)))) (node (node (node (node (lf 9799024774) (lf 3359091) (lf 9799024774) (lf 9799024774)) (lf 58827831894059) (lf 12322848423588720623686) (lf 129758144512202)) (node (node (lf 113811198697607) (lf 131951865233436) (lf 113811198697607) (lf 113811198697607)) (lf 11879686289) (lf 120410953375891) (lf 7852679253)) (node (node (lf 100615582834823) (lf 133056611369066) (lf 100615582834823) (lf 100615582834823)) (lf 11511025036863824265240) (lf 51133398278219) (lf 3449251)) (node (lf 720662262378037388) (lf 963883583378350214) (lf 106390194929471084095537184) (lf 3342661))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 62127843434573) (lf 139104396091627)) (node (node (lf 82209907356971112272592904) (lf 102266795671606) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 102816619602099) (lf 14564368533) (lf 1892567)) (node (lf 48932092911641) (lf 102816283967642) (lf 1810525) (lf 3522841)) (node (lf 15100813469) (lf 14027399305) (lf 194621209362531) (lf 3359063))) (node (node (node (lf 5033385995) (lf 1179664) (lf 5033385995) (lf 5033385995)) (lf 34637770711055) (lf 123709085573321) (lf 13577380161132188991568)) (node (node (lf 10403094675) (lf 133053390143546) (lf 10403094675) (lf 10403094675)) (lf 7852236853) (lf 119311441748167) (lf 68726792364093)) (node (lf 32437539397651) (lf 4228341807) (lf 139103322218715) (lf 3391789)) (node (lf 56628540203047) (lf 120410416455883) (lf 15638257831) (lf 3440993))) (node (node (node (lf 918828891648401546) (lf 113259898847256) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688749) (lf 8855446076609772716176) (lf 63228563054643)) (node (node (lf 810733705035423890) (lf 123159932829786) (lf 810733705035423890) (lf 810733705035423890)) (lf 30239992635415) (lf 5973385241) (lf 8658067569)) (node (lf 120409073868939) (lf 56630687899719) (lf 9298167940976408625308) (lf 3473719)) (node (lf 3825606697) (lf 5436448781) (lf 132506789404873) (lf 3391851)))) (node (node (node (node (lf 2617368583) (lf 3539315) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 12322848423038629232654) (lf 129207784521898)) (node (node (lf 927837190414786694) (lf 1490998) (lf 927837190414786694) (lf 927837190414786694)) (lf 16174686353) (lf 1089990970819895442) (lf 8389566517)) (node (node (lf 963853893275631750) (lf 138554706460786) (lf 963853893275631750) (lf 963853893275631750)) (lf 12416622745) (lf 12765570287955625000986) (lf 3383707)) (node (lf 990878240020267148) (lf 5436416071) (lf 123709890961617) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 53331750412305) (lf 139104127639725)) (node (node (lf 97316511015049) (lf 123157516910646) (lf 97316511015049) (lf 97316511015049)) (lf 102816619585683) (lf 1761367) (lf 7852597337)) (node (lf 84628054252200188107194376) (lf 102816283967642) (lf 53332555816989) (lf 3490077)) (node (lf 15100813457) (lf 8560262142083443769480) (lf 16242229475) (lf 3490135))) (node (node (node (lf 13624254603) (lf 117657408552976) (lf 13624254603) (lf 13624254603)) (lf 11142112670088899641358) (lf 123709085573265) (lf 132507057856689)) (node (node (lf 12013723795) (lf 123159127523406) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 14430134471) (lf 14020102025498287898684)) (node (lf 50031738724379) (lf 1507504) (lf 139103053766861) (lf 3440943)) (node (lf 96218610196615) (lf 129207314800843) (lf 127008828350631) (lf 3539297))) (node (node (node (lf 25839664226311) (lf 126454038577176) (lf 25839664226311) (lf 25839664226311)) (lf 62125695672337) (lf 63227623530515) (lf 1666395090623021106)) (node (node (lf 1237015) (lf 133055537627226) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 5973286937) (lf 8657969249)) (node (lf 1286173) (lf 56630687883271) (lf 6376087639) (lf 3359035)) (node (lf 12416524455) (lf 14832738507) (lf 128108541313192) (lf 3178861)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3408249) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129205167055019) (lf 113813078204559) (lf 62129722712109)) (node (node (lf 44531361898509) (lf 1785946) (lf 44531361898509) (lf 44531361898509)) (lf 63225610018867) (lf 7852466261) (lf 134706483601589)) (node (lf 1253401) (lf 33539064487963) (lf 121510733439131) (lf 3375377)) (node (lf 53328528777241) (lf 7047094345) (lf 123709823844560) (lf 3457357))) (node (node (node (lf 756688309946753158) (lf 3383707) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906218155) (lf 62127843418129) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 133053121708086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1089971177462849682) (lf 52232775720983) (lf 1693423836420964440)) (node (lf 119309428007049) (lf 33539064438813) (lf 68725987057741) (lf 3195173)) (node (lf 1482921) (lf 58829979623499) (lf 57731273252903) (lf 3473755))) (node (node (node (lf 11476885643) (lf 128652524994576) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 132505178579089) (lf 132506990739632)) (node (node (lf 14161436819) (lf 133054732320846) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 1777753) (lf 16980541660)) (node (lf 10404368996933625331722) (lf 12349472928) (lf 123709890928797) (lf 3211569)) (node (lf 127005338427527) (lf 981897982156300426) (lf 7584161895) (lf 3359079))) (node (node (node (lf 9961593089371192508422) (lf 138548666662936) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11879702701) (lf 63228026183699) (lf 134706483716275)) (node (node (lf 47830433718279) (lf 131956428636256) (lf 47830433718279) (lf 47830433718279)) (lf 1515577) (lf 123709622509721) (lf 3219847)) (node (lf 51131384602653) (lf 127007486189767) (lf 1843297) (lf 3244349)) (node (lf 15637815465) (lf 15906513101) (lf 59930564976683) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246642d82751159 0x109248dc3ab06d5 0x3a48ec4290746 0x20fc3ef491f8222) (w 0x248e2ef88a29243 0x23ea492c8230ead 0x13d443b49278bbe 0x24ae02d80909253)) (q (w 0x21a2496c44d0849 0x24a447d492f89ea 0x24c641188209253 0x24ce41088231009) (w 0x1d4a280c50106d5 0x208c3e74935907e 0x164c49cc821126f 0x1afa49ec6c31277))) (q (q (w 0x20f4375493f8bbe 0x20fc40e49418e2e 0x251641f87ca9287 0x1f2c4a3c83f1079) (w 0x252e2c989498dd6 0x170c4a6c9211039 0x1dda4a7c5df127e 0x111c42e4951907e)) (q (w 0x111c4274953920e 0x1f243a14955914e 0x255e1b181bb0f1a 0x17244acc7110fc9) (w 0x251e4a3881c92b7 0x1da24aec93f0dd6 0xf5c29249439286 0x258610f833092bf)))) (q (q (q (w 0x3a4b1c3ad0bf1 0x246a4b2c02500ba 0x25a6213896787ea 0x20f44b5c83f1001) (w 0x1134229836a92db 0x25be49c86c2889b 0x25c620d83af0061 0x18ac3c5881b0ff1)) (q (w 0x1f54390462b86c6 0x25ce10f82688e43 0xcd24bac1cf04a1 0x24d44004977840a) (w 0x23d429b888e926b 0x25ee42386ea92f3 0x22624bec36d084d 0x164a4bfc895043e))) (q (q (w 0x10a24c0c4470346 0x15c444f496992d2 0x83c12a49839142 0x261e44a8899130b) (w 0x1d8a4c4c2bb001d 0x25ac3ef47639056 0x1b1449986508fbf 0x1bb430d85df1317)) (q (w 0xe44225836a931b 0x8fc36e498f8746 0x264e317865c9323 0x70a4cac62f0c1d) (w 0x20cc3e64997862e 0x11542d249999062 0x267638b882e9337 0x1e924cfc7d50fa5))))) (q (q (q (q (w 0xa541ae47a59012 0x268e23085a49343 0x1db23d3c7d50f4d 0x15dc44f49a58e1e) (w 0x26a61a68898934f 0x26ae0b28169001d 0x26b60b18167001d 0x1f2c3ddc83f0f75)) (q (w 0x1de64198778935f 0x22824d8c7bb105d 0x113c1b549b38b22 0x16942b0855d136b) (w 0xe2421049b78b42 0x26d62a689b49373 0x168a421c8430dd5 0x140c1b585610892))) (q (q (w 0xdaa4ddc9b70a0a 0xd6a4dec5610aba 0x265a4dfc6e10486 0xf3c29549978632) (w 0x13ec28049c18aae 0x1406356889689f7 0xdaa4e1c7110eb1 0x15ec44e49c58892)) (q (w 0x20fc3b449c79136 0x272e41187b29393 0x20743d7c83f0f5d 0x273e06a811c939b) (w 0x1bac3ac88091089 0x1d724e8c2570eb3 0x274e12b875d8e2a 0x132c4eac9cb0f45)))) (q (q (q (w 0x9fc1ad49d7882a 0x276e2ab836a93b3 0x20c24eec7af0f95 0x1f4c2c849df9066) (w 0xa0c0e147138e26 0x278e13f81c293c3 0x225a4f2c78706c5 0x27a644a89e786a2)) (q (w 0x1c2e0dd870b0e89 0x278a3a2c5731141 0x8f419849eb8506 0x87400749ed86ae) (w 0x98a4f8c8ad13df 0x87c30949f3843e 0x27de145835693eb 0x16524fcc3d9001d))) (q (q (w 0x16cc30849fb92de 0x27f62a785288b67 0x1f2c4ffc83f0f41 0x26f2501c4151403) (w 0x20cc3de4a0588c2 0x229a3d8c7b1140f 0x109a504c8ab140a 0x1bd44504a0b86fa)) (q (w 0x2496492876c941b 0x242507c29106b5 0x2846213842100ba 0xd3e44a834f1131) (w 0x284e44e89d71135 0x149250ac9a71139 0x8fc1314a1787b2 0x286622a82810cc2)))))) (q (q (q (q (q (w 0x229c50dc5df0b8d 0x195250fc8a3143b 0x229c2ef8a1f0fbe 0x63407a47df9146) (w 0x22720c6c0cf0966 0x16ac4524a1f8e8a 0x1652511c8a91443 0x228444088ab0a86)) (q (w 0x289e16a80f4944b 0x28a6046821d04c9 0x17da4c7c98f0cc5 0x28ae330865f075a) (w 0x211a516c28304cd 0x1bd447f48478faa 0xabc1984a2f8de6 0xeac1d886629463))) (q (q (w 0x201e38888069467 0x184c2dc4a358caa 0x14e44774a3780c2 0x191251cc88b1206) (w 0xda42374a3b87fe 0x7ec1ad4a3d86ce 0x1fb251fc2db0636 0x290e40e8a41907e)) (q (w 0x291632789330d89 0xc6a523c38d084d 0x1372524c1bd0382 0x36c15f4a4b88e2) (w 0x1942526c331066a 0x208c4094a4f926a 0x294e4b587ec94a3 0x295e3018a558ca2)))) (q (q (q (w 0x190a41fc83f101d 0x2966331865f07fe 0x17dc3314a5b8406 0x190c1b283ff14bb) (w 0x294c3014a5f9456 0x14b426b842894c3 0x298e2ba89831136 0x299645a81cf11e1)) (q (w 0xf3c20f84fb09b9 0x299e247810d0a5a 0x29a630d85df0c9d 0x114438b88a71002) (w 0x121c338836b101e 0x109c26e842b08e2 0x1a34372838b0222 0x29ae27d86ab1152))) (q (q (w 0x29b60448085001d 0xa9c44c816b0671 0x181c33982050536 0x207438b87ed101e) (w 0x29ac43484f50d86 0xe2c21483b9079e 0x225c2ba889b0dca 0x1aac454868d0d66)) (q (w 0x1804520882e94df 0x1144453861b0da2 0x15541b5837d084e 0x3c24785290a5e) (w 0x298c1dc83d9079e 0x260c3728a6f1356 0x1abc45185751136 0x287c35588a90d1a))))) (q (q (q (q (w 0xa9c19c889894df 0x181c33982050536 0x207438b87ed101e 0x299c43484f50d86) (w 0x1b941dc83d9001e 0x1acc44b85751136 0x229a538c6ab1152 0x10ac1b5845114d2)) (q (w 0x2842534c6e507fa 0x1c5c4008a6909ae 0x3c4078085011a 0x11c424784870ce2) (w 0x26ac538852d0a56 0x22a434685751136 0x20fc4004a738d56 0x121c534867114eb))) (q (q (w 0x14b4295842108e2 0x29a635588a90d1a 0x9d430c8661114d 0x1fb412b860104d6) (w 0xdaa53bc6e90ea6 0x177426e83b7090e 0x207436186c109be 0xf3c20d8a770e2e)) (q (w 0x29de03986e50772 0x204453cc8330ed5 0x2264153867305e2 0x73c53b8a6902d6) (w 0x840128895109e 0x29cc1c5808f0112 0x226c4c186e914de 0x228c35988970aea)))) (q (q (q (w 0x1aac454868d0d5e 0xa6c1984a6f943e 0x964178820514e7 0x204438687550ed6) (w 0xff42b74a7b8dd2 0x11c426e85250956 0x5c42108a7b0ce2 0x244005838b004a)) (q (w 0x73c039898300b2 0x29ee50f86af1146 0x29a653484d70a59 0x19cc36a899d101d) (w 0x267637282a70686 0x23c0448a7b1129 0x22640b68059001e 0x1aac4548881133a))) (q (q (w 0x22ac50f86b3112e 0xe2c2144a7b9306 0x29ec0b78a7d801e 0x228c4c18a6902da) (w 0x22044ce88990d5e 0x225c35588a90d1a 0x29ee4558a1f0d66 0x10ac27a819f13f5)) (q (w 0xe2c535842710d2 0x1a342ba889b0dca 0x27ee2a186ab1152 0x12ac26e80d70665) (w 0x5b424785290ade 0xf641e789fb001e 0x22642ba889b14f6 0x29bc4408543133a))))))) (q (q (q (q (q (q (w 0x22a434682ff114a 0x1abc45186ab1446 0x22ac50f86b3112e 0x229a535c9831142) (w 0x177c53fc6190cba 0x20bc36086d10bba 0x19cc4078717103a 0x136c20c80e10536)) (q (w 0x14a42b784b314d6 0x27ec007848f02da 0x1a344ce88990dca 0xf6435988971152) (w 0x22042a18a7b079e 0x1aac51188ab14de 0x229450f86af1146 0x22842ba889b05fe))) (q (q (w 0x5b453840e19306 0x73c53b44b38016 0x8444a884f09b7 0x3c4b2808f0112) (w 0xf64070841f0966 0x150c4ce889914f6 0x22a43468a6f1102 0x1aac44b88a31446)) (q (w 0x229444d86b30d5e 0xbfc50f89831156 0xcc2070c8a10aea 0x207436249658452) (w 0x218c355885694d7 0x1abc355890894ef 0x239435488ea9503 0x177c5224a819502)))) (q (q (q (w 0xcca522c6e50c36 0x277c40f4a8385a6 0x2a1e11e81c2950b 0xbc2544c1fb0385) (w 0x83c545c259124a 0x1be2546c6e9054e 0x1c39e8a8f9056 0x8241088a918376)) (q (w 0x13b434786c28413 0x84430383c106c6 0x1bf439380070212 0x1bec37f87050f0e) (w 0xde43c887930f2a 0x17142e4839b0036 0x1fbc3b687e305ea 0x1c5c386870f103a))) (q (q (w 0x1b943a987550eae 0x16ac2b985750dd2 0x5b4044800e8423 0x1644c1889b109e) (w 0xf062ba88990672 0x92404880110411 0x81414d833900b2 0xf0404d82711132)) (q (w 0x84412c8257040a 0x1ba454682a9053e 0x2284454829b00e6 0x13d43614211914a) (w 0x1bfe3558a1e8783 0x1a3433942118422 0x1bfc4558a231152 0xbc43b5870d1022))))) (q (q (q (q (w 0x2262108c6e90422 0x150c4ce8a7b0966 0x29bc346800f1102 0x2254454808f011a) (w 0x15d444d88ab114a 0x12ce50f86ab1306 0x228237fc8331021 0x287c3558a230966)) (q (w 0x2072108c2110967 0x1c9e3398705907e 0x84610881cf0965 0x1dac36184bf05e5) (w 0x204438b870d103a 0x12ce37486e5101e 0x12e417989430d85 0x1b9425986750986))) (q (q (w 0x1abc45144b38dd2 0x8443c8ca1f0987 0x1e5635988968423 0x83c12c42118422) (w 0x8461088a1e94f7 0x2a4e40888330fc1 0x2344348a67001d 0x150c4ce8898952b)) (q (w 0x3c440816d133b 0x2344c18a951356 0x2a5e2ba889b011e 0x33c1ae80b70281) (w 0x24400781b1021a 0xd6205bc05910d2 0x27b44b24a99834e 0x1c3440886730536)))) (q (q (q (w 0xd5c13582570eaa 0x21a40e78a9902e2 0x1ba405b800b112a 0x1ad454b807301c2) (w 0xc2433382df0b76 0x2de02c88a10422 0x21a45348a6713f1 0x26724b2c9831136)) (q (w 0x69c51388810666 0x13740a48147090e 0x21a453483cf09f6 0x1ad42ba89831136) (w 0x16ac33382df0b76 0x2c0148021004a 0x15d407080b712ca 0x16ac10883091142))) (q (q (w 0x199c16f85bb0d6a 0x22aa05bc7911156 0x229405b80e18d1a 0x84635588a8816f) (w 0x23aa05bc0b7143e 0x22fa3c8c8b30d5a 0x1e463c886b30d56 0x2dc3cac795143d)) (q (w 0x1bec37c8006816f 0x1bee1d183928df3 0x22ce114823d06ad 0x200a4b2c7ed0c09) (w 0xa2c331499d93be 0x259638b896493f3 0x19d2513c02d084d 0x250c3624a678d1a)))))) (q (q (q (q (q (w 0x1bec212494385ea 0x8f411546fb8852 0x2a5e419875494d3 0x2a6e1348a6904cd) (w 0x1c3c3f889770c0d 0xccc14d86731026 0x165254ec52d0772 0x1c3c2a1819f0f9e)) (q (w 0x1b0c53788211102 0x10ac27d88690612 0x134c2148427079e 0x226c4c186e509be) (w 0x1a3435988970aea 0x2262537c6ab1152 0xa6c1538a9f8662 0x2a8e13488949543))) (q (q (w 0x1372552c1c5039e 0xbdc2e480f706da 0x1c34552876b0fc2 0x1ba455086731022) (w 0x22a434686b3112e 0xd0c44c4aa18d56 0x3c36a888102da 0xe2c02f852f1356)) (q (w 0xee42148a630a4a 0x20d455082050c0e 0x228c4c186e50fe2 0x1a342ba889b0d5e) (w 0x2a8653786ab1152 0x27ec552c30910d1 0x10a426e83cf0222 0x5bc00788810716)))) (q (q (q (w 0x226454e816d02d6 0x1c3c4098673054e 0x1abc45189831542 0x1acc44b85751136) (w 0x29bc35588a90d1a 0x29be30d88a693f7 0xdac3f884510c02 0x204c1dc83cf0e1e)) (q (w 0x121c3388429084e 0x1a344fd847109ae 0x226c45588a51152 0x228c51188a10aea) (w 0x287c35786ab1306 0x23c11240b7816e 0x2894409c16b1356 0x16142c185810a56))) (q (q (w 0x1f2c41786d10a5e 0x22a4455868d0dca 0x16c307823f0c32 0x226c4c183d70c2e) (w 0x1abc35585b70aea 0x204a2c0c0b7143e 0x11441b5458380b6 0x100c21086450b0b)) (q (w 0x14b429584d7090e 0x1ba4153832a9027 0x28960e7825893f7 0x1d4c3bb89fb12fe) (w 0x1ba403985810e2e 0x22a445186b3112e 0x8fc409814d040a 0x1aac2db860f0c2e))))) (q (q (q (q (w 0x226c05b83d70d5e 0x160650f89830aea 0x27ec38ac7150ef9 0x5b436888991076) (w 0xe2c292800f0a5e 0x160402f842909ae 0x8fc1028813029a 0x183c30b868d0c32)) (q (w 0xf5c2db88971152 0x22ac35986af0d56 0x1b9450f89831136 0xf0205bc575016e) (w 0x73c2e443c18612 0x1df64a8882e8b03 0x1dba4a8c5430da1 0x18430b4a9d8e22))) (q (q (w 0x18643694aa180be 0x2aa61eb8428954f 0x204a05bc0b71141 0xf5c30b860f047e) (w 0x204e35786ab0b6e 0x197c33083ad08d5 0x16c02e86169557 0x2abe34684b2955b)) (q (w 0x2ac62ca89390d89 0x1842559c5df0d89 0x25ac3d04ab58c5e 0x25ae2ba889a8f43) (w 0x260c1eb8ab79142 0x2aee34586da9573 0x99255ec02f04cd 0x1a2c36f4abf843e)))) (q (q (q (w 0x1c5c40e83c11583 0x10a561c6e50ed2 0x134c01883b303fa 0x2b1e2238654958b) (w 0x18bc36d4ac98bbe 0x9ac12a88949597 0x16c0078357011e 0x14b4531848f00e6)) (q (w 0x8144b58a1f0dd2 0x73c13a825092d7 0x25ac0a689fb12fe 0x200438b87530eee) (w 0x229c2ef84470c9e 0x183c10286190c5e 0x22a442785b70c2e 0x2ae405b86e90dca))) (q (q (w 0x287c35788a30d56 0xc2443481b11142 0x16da3cac79505fe 0xd624b5c6ad0d62) (w 0x1e564c182ff0f2a 0x10a4212837d08dd 0x276e2a989da94c7 0x293c12a4acd8a4a)) (q (w 0x1ba437288ad1232 0x6e44cb8356915b 0x3c247852d0b06 0x260c456808f04ba) (w 0x2adc31b8619040a 0x249c30b805b00e6 0x16dc307862f11fe 0x1abc05b8ab90d56)))))))) (q (q (q (q (q (q (q (w 0x123c2964583943e 0x89400788ad82da 0x160c527c08b0112 0x2dc30786371306) (w 0x16dc30b805b156e 0x2ae450f86af0d56 0x293e02d8a4e8b07 0x2a52512c6e91449)) (q (w 0x25fc04789fb029a 0x1b1427a8a25112a 0x1c3c3a987771042 0x193c40088050e2e) (w 0x177c527884f088e 0x160c44b88a9114e 0x260c3ca86e500e6 0x185c10288a30d66))) (q (q (w 0x183c31786370c32 0x287c35786ab0b6e 0x160e55b80b71572 0x1d4e292855306d5) (w 0x160c21484d706fa 0x16dc3078635156e 0x2dc50f86af0d56 0x1d4a2c1c9831572)) (q (w 0x183c26b837d0c6a 0x1abc35585b70852 0x2ae405b8a1f156e 0xb4c1ac47539306) (w 0x23c1128333057e 0x260c296848f001e 0x16c3598ab70b06 0x183c31b87530c2e)))) (q (q (q (w 0x287c35786ab0b6e 0xd623bbc0b71572 0x1b7c353879585b6 0x28f41d584dd0a3e) (w 0x224012842108de 0x2adc2c189830716 0x183c31a862f0ea6 0x287c35786ab0b6e)) (q (w 0x160e3bb80b71572 0xdf421083ab09b9 0x14942a9882186d6 0x160c007848f01aa) (w 0x183c02d86350eee 0x1abc35585b70c2e 0x260c3a98a1f156e 0x26422c1c0b71572))) (q (q (w 0x8ac3a9c1c10d4e 0x14b4292816d0aa6 0x28f625686a68eef 0x8ac26e81c11322) (w 0x123c355816d01aa 0x28cc32086dc949f 0x35c15986a709ba 0x8ac114825d0666)) (q (w 0x14a42a9836b0ea6 0x1ddc1e7841f149e 0x1aac55b8583016e 0x1dde50f8983091e) (w 0x3c3bb816d0669 0x26ac2944a959306 0x43426e49ab8ab6 0x17741db4ab989f6))))) (q (q (q (q (w 0x207409a86c50066 0xbcc3b487170e56 0xc2427a81a1054e 0x22a4440884f1132) (w 0x154c1b588a1112e 0x137407b80d50a52 0x1acc05b86e90dca 0x123c55c88690d56)) (q (w 0x29fa019ca1f1306 0x1fbc2ca8601088e 0x1dac38b870d0f96 0x229a386c6e50ed2) (w 0x1654223872b8516 0x1cf22cac6e50f96 0x12040dd87ab1056 0x203c30386770416))) (q (q (w 0x98c2ca87170fda 0x1c3417881c50396 0x1a44347836b0762 0x14a4538852f0aa6) (w 0x137c1dc850d0dd2 0xa9c4d588810342 0x1aac45486b3112e 0x165632086e08903)) (q (w 0x7144df82630516 0x12042908ac305e2 0x213c44c8309054e 0x1ba445288971152) (w 0x228c51186b30e8a 0x287c35585830d5e 0x106c4c183cf016e 0x22c0dc8ab70116)))) (q (q (q (w 0x26ac43488a1156e 0x2a32240c0b71306 0x1204019470d839e 0xc2438688950116) (w 0x229444b88a91132 0x107c54a8ab910d2 0x2adc2c183cf0836 0x1abc45186ab0d66)) (q (w 0x26ac3bb80c100e6 0x260c0078a1f091e 0x155c4104033816e 0x14b429280d50aa6) (w 0x2dc007848f0066 0xce55b8983143e 0x10842a985571235 0xc2438644818a4a))) (q (q (w 0x225c4548899112a 0x8a419a470d914a 0x1c3419982bf0382 0x1acc4c185830a42) (w 0x287c35788a30d56 0x1d1616b86de8e1b 0x8a23bbc331149a 0x1fb63708777047e)) (q (w 0x213c44a830909b5 0x1b7c34588a5112e 0x1abc4518a230d66 0x9404486ab0b06) (w 0x13ec434870d0042 0x2dc1c58481079e 0xcc0058ab7011e 0x260c50f84d100e6)))))) (q (q (q (q (q (w 0x289454b88108903 0x2254153820f0cee 0x229444b88a91132 0x186455d44db9446) (w 0x8a2407c6710e1b 0x147c19a48118ea6 0x121c26d88110eee 0x9424084dd08e2)) (q (w 0x2dc019838b011e 0x1acc55b89830b06 0x287c35788a30d56 0xcd426d403380e6) (w 0x23402e852d08e2 0x1cc019805900b6 0x1acc55b89830b06 0x287c35788a30d56))) (q (q (w 0x147440887768067 0x135c243842907b2 0x1902240c6ab0d66 0x1a9c1b586db08a2) (w 0x1dde2978ac089b7 0x154c410c16d0a51 0xdf41c5836b001e 0x2dc2128427079e)) (q (w 0xcc55b8983143e 0x2ae448f84dc9357 0x287c1e7841909f6 0x3a27dcab71306) (w 0x14b4214816d0716 0xcc55b8983143e 0xcd42a9881094e3 0x14843f648118a52)))) (q (q (q (w 0x1aac3598a711022 0x260c55b80330902 0x1fb605b8583143e 0x1fb40b783d90a59) (w 0x287c2c180b70902 0x12060198ab71306 0x135c1be89db142d 0x276a3f6c3d90852)) (q (w 0x2046214852506fa 0x287c3598a4906b1 0x1b7451f835894e3 0x160c05b8a710c82) (w 0xdf421384510d66 0xf3c1b58033143e 0x114c0dc8ab71306 0xdac1be842709f6))) (q (q (w 0xf3c3f685530ab6 0x2dc50f80331022 0x1fca27dcab71306 0x181c3bd87f39012) (w 0x22a444c820f13f6 0xee427d8529029a 0x2adc4c180b71022 0x1aac35788a31446)) (q (w 0x287c35988970066 0x120444a8583114a 0x6f40df84da8903 0x14741b5897103c6) (w 0x10a4213800f079e 0x136426b848f090e 0x1abc35985830902 0x2adc01987ed0d56))))) (q (q (q (q (w 0x78e05b8a1f1306 0x12061b584510b29 0x1a9c13282430db5 0x109c24081c10ea6) (w 0x135c243851d0903 0x120226dc3cf0d56 0x1206355836b06fa 0x1b8411f824304c9)) (q (w 0x1dee37080b689f7 0xac36f84ad09b9 0x9941338a4f001e 0x10643bd86410cb2) (w 0x120426d85290fda 0x287c55b8983079e 0xcc0f184fb0b06 0x7d41324481816e))) (q (q (w 0x2a6c11581e70ef7 0x120421389ab0716 0x1fb435786b309f6 0x2adc01981e309b6) (w 0x2dc2c18a1f1306 0x7d401581e68903 0x1a9a27dc26504d2 0x8ac19986dd05ae)) (q (w 0x137427d87530c82 0xdf4213896708a2 0x12042a9852106d6 0x1acc2c183cf09b6) (w 0xcc3f686ab0d5e 0x2dc50f8983156e 0x135c40841e383c6 0x2adc01981e30852)))) (q (q (q (w 0xce05b8a1f1306 0x1f9205bc05f04d1 0x83c30241e3953a 0x136e30c86da8903) (w 0x1dac27dc8330fdd 0x1d4e25384948b07 0x109a3f6c31306ad 0x1964320481188a2)) (q (w 0x260e38a832492e3 0x9524d5c5ef0cb9 0x2a5c3f74935926a 0x1ba430382550fdf) (w 0x28fe25886e0943f 0x1e1c3d5c82b0f55 0x111c2ef8ab0949f 0x29fe34586c294e3))) (q (q (w 0x23823cbc82b0f2d 0x152c4da4a8d8d1a 0x2a562d085a5136b 0x176a54bc4550b3d) (w 0x9ac3294a9d8bba 0x2ade2a780e09563 0x2aca55dc4e90d89 0x186c36b4ab38dca)) (q (w 0x2b3e246852c9587 0x1f8a568c61b0ca5 0xe2421447e39046 0x2b4e2a6836a9047) (w 0x108256ac4ab06d5 0x17f43284ad786fa 0x17da56cc2510b8a 0x2b6e32e866103fe))))))) (q (q (q (q (q (q (w 0x2b7627c84fd06d5 0xdaa56fc4550cc1 0x29e43de4ae1874a 0x29e62a58ad28f7b) (w 0x1b0a571c9d31051 0x203c3004ae589d2 0x171c0f182f4901f 0x1d5c3f28ad883c7)) (q (w 0x1c5c38787111002 0xbd43b4876d0ede 0x1ba437283090bbe 0x1812387c275039e) (w 0x113c4e247118fe6 0x1da649a86528e2f 0x2aca3b6c4550841 0x1f9637481cf15c6))) (q (q (w 0xd8c0038a8f0f0d 0x38c01c80350f0f 0x674099813501ce 0xa741528a90926b) (w 0x1ae035818e938b 0xd6c1ac81fb0635 0x2b66230836a951f 0x2b8e2d283fd0b41)) (q (w 0x2b9e1b283690a12 0x2ba62d183ab0b41 0xe3a575c4ad0db5 0x111c2c94aed874a) (w 0x2bc63ea880a95df 0x1b7a579c3d70841 0xfdc2944af58a9e 0xc444f54af78a5a)))) (q (q (q (w 0x6dc22e85a295f3 0x1bac4a386c295f7 0x163a57ec68d128f 0x281c42049499292) (w 0x2c06375851515ff 0x2c0e2b886f10a6a 0x2c1601b830d0269 0x2c1e35586af0b6d)) (q (w 0xa9c28b87bd05e5 0x1e1a3dec34d08f2 0xf821ddc3bb078a 0x2c26294852500c2) (w 0x167c2d081ad08d9 0x190a585c36906ce 0xa5432f4b0d8806 0x2c4630d8600961f))) (q (q (w 0x2c4e26589dd0b25 0x2c56282850306d5 0x2c3256cc45b15b1 0x2c5e331865d0486) (w 0x1b1258cc2d70661 0x24ee2ef84f51276 0x9a258dc5350a31 0x164212477b8ef6)) (q (w 0x26bc2c74b1d80c2 0x18d430749af8a2e 0x2bc43e94b1f87a2 0x1784220864e8fa7) (w 0x1ecc49b858e95e3 0x24de21a864e8f67 0x163a590c4310b25 0xa4c1ae4b2389ea))))) (q (q (q (q (w 0x2c9e0fa81e4964b 0x211e37588470f6d 0x892594c8410dd5 0x150c4a44b2b847e) (w 0x2cbe29a8948965b 0x1bac41888331081 0xd8a420c6d11063 0x6d44dd478f8f1e)) (q (w 0x191411f86169663 0x20f44a2858c9667 0x1ede3ea87b6907b 0xcac4a2c7151091) (w 0x1e143b94b358dd6 0x1bac17988490ee7 0x2ce60808309166f 0x108259dc42b0c9d))) (q (q (w 0xc9a59ec4250052 0xbfc1ae4b3f8686 0x2d0e22a8b3c9683 0xe4a5a2c1b506b1) (w 0x1a625a3c421167a 0xffc2cf4699859a 0x25b43754b498806 0x2d2e2ef85c292db)) (q (w 0x2d363e789cb0991 0xd8a5a7c2d30385 0x2674368478b8f16 0xf445a34b518c9e) (w 0xf4c2a6852496a7 0x132c4ee858c96ab 0x1e363c6836296af 0x1afa315c2370c55)))) (q (q (q (w 0x20f43754b599272 0x104c5008590907b 0x293e52783629403 0x1f02501ca030b25) (w 0x5bc29647c18faa 0x25164a286ea96b7 0x1844307806307bd 0x25164a2832696bb)) (q (w 0x2d7e34d855d0db5 0x197c5b0c2910385 0x1bac57f851696c7 0x168c25585a495ff) (w 0x2d9e2a5895e96cb 0x3a5b4c371081d 0x27342634b6b81ae 0x24fe379893e96db))) (q (q (w 0x2c6a1e0c6f50781 0x1bdc4c04b1b8ae2 0x253e379894e9303 0x2c2a577c6f715dd) (w 0xd3c4c34b0b8abe 0x2b1626a8ac4930f 0x2cba589c5731625 0x15cc5ab4b2f8ae2)) (q (w 0x26be2b889ae96af 0x284a49dc6f51275 0x1bdc5384a13938e 0x1c1e383800694e3) (w 0x1a384c709000d 0x1c0400346fd8dfa 0x1e38180068e03 0x6ea00fc719003d)))))) (q (q (q (q (q (w 0x1cfc0dd47038e7a 0x1cf63a081ba8e33 0x8ea0ddc7430375 0x1d4411d473f8e9e) (w 0xb463b382d08477 0xd8a1a9c78106a5 0x1e7c1f943638f12 0x15f63e3857c87e7)) (q (w 0x1baa3a0c8490dd5 0x20cc39f46eb908a 0xfce40483f28e7f 0x1cda396c7d50e59) (w 0x1e1439147378faa 0x1cbe3c2872e8e47 0x8ea39cc7850e71 0x1e14168423b8f0a))) (q (q (w 0x1d0e41587d885a3 0x1d223a3c82b0e8d 0x20b43cc47499056 0x1bf641686fc8e9f) (w 0xd8a38cc82d0e31 0x206c3804363905a 0x1cf640d873c8e03 0x1a3a8c81b0f15)) (q (w 0x1f2439440078ffe 0x1cd63e487348e53 0x1e6a39dc7c90e75 0x1f2438347678f92) (w 0x1e063e4878c8e0f 0x1c222bec7c90af9 0xffc4b847098f06 0x1e1602f8a368f07)))) (q (q (q (w 0x1ef23c4c6f1165d 0xdb4210478b8aee 0x1e665b6893e8f1b 0x2da23cdc02f001d) (w 0x6f452e479f8786 0x2b6c3dec6430486 0x1f260ab8b3e8f8f 0x255a3eac4030cc1)) (q (w 0x17944ab47d9873a 0x17c11447ff8bc6 0xccc02f81729013 0x20ae06e83329037) (w 0x70a416c96d0ca5 0x1c1c3b24833852a 0x1b0c4e684c88ecb 0x21261488832908b))) (q (q (w 0x105a4b8c3cf168d 0x18e456d49d593aa 0x29763d8851a946f 0x1084597c05d07c5) (w 0x90c3214b3f884e 0x14625b4c65d0cc6 0x179c4ab4b6d9362 0x1c243ee4b6f8bd2)) (q (w 0x168a5b9c5af16e3 0x2dd62b1845d035a 0x2676329899d0da5 0xd6c18c831716c1) (w 0x20b25bcc35916ef 0xfd4292482d8c36 0x2df6135835a96f7 0x19cc2098a510f45))))) (q (q (q (q (w 0x2dfe30c86d08f47 0x21124d8c9b10a2d 0xbfc1ac48458202 0x55c4d886d49703) (w 0xe4c21349b18686 0xf8c5c1c05d0012 0x1f243368516970b 0xb6c5444b878daa)) (q (w 0x2ac630c8ab09713 0x255a5c5c4a70dbd 0x8fc3224b8d8bd2 0x2cce599860e971f) (w 0x3a5c8c1010991 0xc244224b93804e 0x2e563178b5c908b 0x1fee31487810ff5))) (q (q (w 0x2dc42d64b978472 0x2e661eb852a96e3 0x16ac49f8a431621 0x1cc4be4a438d1a) (w 0x2e6e087800e92fb 0x26c25cecb3d001d 0x18944ab49b18a72 0x9ac32a4b9f8c4e)) (q (w 0x1b1417f86b906ba 0x207435f8801103a 0x2e8e14d86729743 0x193a5d2c62312ad) (w 0x186c3274ba792da 0x2eae1dc85249753 0xf5c5994bad88e2 0x14e40ab8b869667)))) (q (q (q (w 0x2ebe18a8a98970f 0x120a5d8c3f70c1d 0xf0c5804483949e 0x20f621a883c9603) (w 0xdaa2f6c1f30bd9 0x1ff25d9c5670ad2 0x12ac57547fd8e16 0x2ed630d86d095d7)) (q (w 0x2b6a314c7f90c51 0xa5c1ad4bb78d5e 0xe9c1d1865c9773 0x19841d6865e9777) (w 0x2efe14b8662977b 0x1a6635f86990d89 0x2f061f583e7081d 0x103c02680150e11))) (q (q (w 0x3142424bc3882a 0x1eb25e2c4c70996 0x132c06284851786 0xfe41f047ad898e) (w 0x1afc2f686c29787 0x1d443e285488bdb 0x18c41e9860e8a93 0x103c02683cc8f8b)) (q (w 0xfc431543cd882a 0x18ae2ef864f0caa 0x2f1e1f883e70c01 0x14aa5dac68d1769) (w 0xcca5e4c16f07ba 0x2d342c74bcb8a42 0xeac1d88992969b 0x2f3e0b38334979b))))))))) (q (q (q (q (q (q (q (q (w 0x446088810d001d 0x2f4629580dd0929 0xda42a683d316aa 0x2f5656c85a297a7) (w 0x131a5ebc3b116d1 0x37c4154bd986e2 0x183c10d864497b7 0x86c19a4bdd8c2e)) (q (w 0x1896312864e97bf 0x2f865ea84f90b41 0x2da25f1c4610b3d 0x14aa5f2c3650bde) (w 0x3406e8be787c2 0x16da5f4cb09092a 0x18bc4c98b5d0bde 0x52c06680f497d7))) (q (q (w 0x150c2c840cd8292 0x15642aa836a97db 0x2fc614b835c97df 0x183c30b8403171d) (w 0xf343cb89e4971f 0x1c4e389897a97e7 0x16445fac9990dad 0x19825fbc5430686)) (q (w 0xee44074bf9852e 0x203e294852b08e2 0x183a5fdc4710a49 0xff448d4bfd8c62) (w 0x18c432e491b8956 0x2f465e8852497ff 0x1b82600c6190dc1 0x1d241094c038c6e)))) (q (q (q (w 0x294433847498e06 0x2b644c94c059086 0x11e0238786980f 0x198a3c3c2af0385) (w 0x11e45ec4c098856 0x2ffe56c8bfe97b3 0x1982423c84717b1 0x1f4c2c84c0b8856)) (q (w 0x303e30c86dc981b 0x304620183f90a49 0x2ea2609c3fd06d5 0x18ec36e4ba9886a) (w 0x305e1dc878c982b 0x14525c3c343170d 0x1ebc3dd84c7182e 0x2e3c1b48bd09833))) (q (q (w 0x128c5e84c1b9666 0xe945a34c1d92be 0x128c4af4c1f8842 0x308e1e78bd09843) (w 0xf2a612c7190ebd 0x1b723cbc9e50f2e 0x129c4af4c278c6e 0x139c5c84c298962)) (q (w 0x30ae1b48c229723 0x194a60dc3d71835 0x2fbc2954c2d8fa6 0x1a4c14f8672985f) (w 0xdac31a86e08d27 0x185c02d84249863 0x12ac6104c3387b6 0x30d61bf84209843))))) (q (q (q (q (w 0x1b525fec3d117f9 0x24e42c74c378d1a 0x743c983789873 0x15aa00ec5c506c6) (w 0x6c41ac4c3b86ce 0x17940e585c4987b 0x310617186c0987f 0x3062621c66d05e5)) (q (w 0x6ac1ac4c1988f2 0x311e1fb8ad4988b 0x3126248816d0a59 0x1972496c3d11259) (w 0x112c2c24c4b87f2 0x31362288ad68b0b 0xdaa5a9c36516a5 0x313e3178bcd15d6))) (q (q (w 0xe244dc8b2f084d 0x31461be8b3e965f 0x10943dec3f90f79 0x312c5b44c5395b6) (w 0x1ef63de8ada9897 0xce262ac5f1161d 0x1ef45a34c578576 0x20663c0881898b3)) (q (w 0x164a53fc2ff14fd 0x164a62dc64f0fa6 0xe7c2e14c5d89ca 0x317e1c68428873f) (w 0x1b825accb590b25 0x18ec0e14c618c72 0x31960fa81e098c7 0x1902633c3ff06d5)))) (q (q (q (w 0x1f4c32a4c6986d2 0x109a3e9c44715de 0x11e42644c6b8702 0x31be23c84c698db) (w 0x1372638c9890665 0x28440058025092e 0x30c64de8c3098e7 0x2cfa63ac3a5167d)) (q (w 0x31de1b283a5179a 0x1b7263cc69d0dbd 0x1e9c3fa4c7b8d3a 0x31f638a83288feb) (w 0x197263fc77305e9 0x1e2a640c36b0806 0x37c24a478b8202 0x32162a78a969907))) (q (q (w 0xd5a643c2430db9 0x2fd42c74c8984d6 0x30b45774bf58a86 0x1b9c4ce4c8b888e) (w 0x11dc17082aa933b 0x1d8c2d686710ce6 0x2e7c38587030fba 0xec40ff85f88ec7)) (q (w 0x1a5c34a8b9e991b 0x32461fd806e991f 0xd0c2f485e70ec5 0x1afc49f8347068a) (w 0x1b545da86d10d86 0x1f2c41f86e70d1a 0x1f3c49887cd13be 0x17a418686c48bcf)))))) (q (q (q (q (q (w 0x55c28b47638dce 0x185633f86149927 0x87c13381df0b69 0x94e0e282528cff) (w 0x28d264ac21f0671 0x1e2251ac7d10bbe 0x186c52b4c9789ea 0x32661a186d694af)) (q (w 0xdaa64dc2b50385 0x167c64ec5630abe 0x32862ae86e0993f 0x3192651c16b0669) (w 0x26ba632c02704be 0x21c1334ca58a6e 0x32a610f8334994f 0x87c4fa865904c9))) (q (q (w 0x196e32d82669957 0x196a656c28104c9 0x234214465b8b9e 0x32c62518492995f) (w 0x32ce3bd81e704d1 0x307265ac02f04d1 0x12ac5694cb787ae 0x14ac06e852495a7)) (q (w 0x302e30c8c0a9973 0x32ee25584a30a51 0x32f62da86890d69 0xf8a65fc7af14d5) (w 0x2ba42844cc187ea 0xdc44ea8bd89987 0x11e452e8bd893ab 0x146c3d884c694bb)))) (q (q (q (w 0x331615a833097b3 0x185c30883f907bd 0x141c1b3850a998f 0x142e40c86988a0f) (w 0x27fc2bd879f0f59 0x115c2d146998f5e 0xa4c18c835c8f5b 0x332618b83589033)) (q (w 0xcca665c28f06b5 0xfdc5704ccd8576 0x99a570c425084e 0xe9c2fb4ccf8116) (w 0x17640f34cd18b9a 0x1b144a685c699a7 0x6540678198929b 0x335e12186e099ab))) (q (q (w 0x98a66cc1f903cd 0x36c1984cdb83b2 0xdfc1b54cdd866a 0x19ec25386a699bf) (w 0x338e02c800e99c3 0x9a2672c28b0cc1 0x8040214ce7838a 0x684440413f827e)) (q (w 0x33ae1a1888099d3 0x203a676c9db0a51 0x1ef2407c4fb0dfe 0x99c44a4cef97ae) (w 0x33ce53a864e99e3 0x33d6046808f001d 0x19c267bc4510841 0xb5c15f4a939526))))) (q (q (q (q (w 0x181c529865499f3 0x6f41408a2a99f7 0x24fc382867099fb 0x171412586028e0b) (w 0x201c4ac87f30ca2 0x1d7412a424b8dca 0x14ac2528c1299ff 0x6f41154c138a5a)) (q (w 0x17c54d8cb303ce 0x33042134d019966 0x340e31186d29983 0xcd2682c9310d81) (w 0x77454d4d07843a 0x185c595860e9a13 0x342e3f786049657 0x249417b4d0d84aa))) (q (q (w 0x249637481cf144a 0x304a687c36d0b91 0x304e21484250746 0x19da688c3d70c2d) (w 0x16ac3384d1388e2 0x345e13a88529a2b 0x184a68cc2a70ce9 0x34761dc8d1b8c32)) (q (w 0x94268fc6ff0ce9 0xa9c1784d218eba 0x349614883569a47 0x346a693ca850d81) (w 0x10ac3294d1b840a 0x1254252852a9a53 0xa9c5574b5b96b6 0x34ae1218640955f)))) (q (q (q (w 0x1252542ca850da5 0x73c47d4d2d894a 0x20461c088109a5f 0x34c61b5848919d9) (w 0x11445b483a7084d 0x154c5c58cec9a67 0xcf4192455386ce 0x1c5a1a6c34d053a)) (q (w 0x1b822afc5a50abe 0xdfc4de4b8b8c7e 0x2aee3728aba99db 0x1b4a69ac3a70725) (w 0xe941c94d378c36 0x1940338a909a73 0x34f62d586729a77 0x34fe30883f90c2d))) (q (q (w 0x226c6a0c07b109d 0x351621c86549a87 0x316e37b843518b5 0x22aa697cd2f116d) (w 0x163a6a3c89f0a6a 0x18cc3084d498a86 0x3536377864e9a97 0x24da6a7c4350825)) (q (w 0x260c3a049378dee 0x171c12789409307 0xdc44ff8921082a 0x35461108268849f) (w 0x1d3610987070e99 0x18646a9c52f0dc1 0x26a64d488969aab 0x3a6abc4e5135d))))))) (q (q (q (q (q (q (w 0x9c02c8d5999ba 0x356e19a826504c6 0x1645c94d5d842a 0x70a5c9c26504c6) (w 0xc6418b8d5f9aba 0x358418a89e89ac3 0x278a6b0c3151352 0x27a46b08319062e)) (q (w 0x129424b49e3862a 0x8540e14d618a3e 0x1a9a6b2c3351ac7 0x1b846b3c6dd0962) (w 0x35ae17c83309ad3 0x1b9c1e18b6d1585 0x1c9c3604b6d8dd2 0x22a451180e10e4f))) (q (q (w 0x35b6373829b0572 0x2a163738a850d81 0x34126b7c2811725 0x2db2682c8350bbe) (w 0x1a344d84d718a6a 0x30e436149b188f2 0x35d606f852c9ae7 0x1b9c21b83c31401)) (q (w 0x86c6b54a018dd2 0x16a41dc87a29aef 0x1e8e37486110c26 0x35e60fd81f704c5) (w 0x300e31b8d671805 0x355a6b3c9210b89 0x124a6abc6e708f2 0x28fc3534d7b894a)))) (q (q (q (w 0x35f631d8cfc947f 0xcc26bfc2150669 0x28fc3524d8185a6 0x10dc22388dc8d4b) (w 0x14d429b8892947f 0x303660686549b07 0x220a6c2c6331455 0x32926c3c86d033e)) (q (w 0x13d44334d898dce 0x363627a88729b17 0x280a6c7cad90cc5 0x280e37486e7086e) (w 0x24ee0d184471275 0x364646385371105 0x103a6c9c62f0cbd 0x10040cc4d958786))) (q (q (w 0xf826cbc5630b46 0x104a6ccc52d15ee 0xecc09f4d9b8fea 0x2a0c15f8332827f) (w 0xc4c18881c29b3b 0x22242a188f89b3f 0x1a344874d839b06 0x219434688629b43)) (q (w 0x1ba43738d7290c7 0x10e403d89d69b47 0x31b24ebc6e906e2 0x1b9c5a647b38f66) (w 0x100c3204b4d8dd2 0x1b7c36e821f1b4b 0x36a616d8d811b4f 0x36ae43489e306b1))))) (q (q (q (q (w 0x1ba501c3711405 0x10160c78193080a 0x185a663c21f198d 0x1aa465e4dad843e) (w 0x36c62ed86b49b5f 0x35e40e14db38b72 0xd941b3856c9b6b 0x36e630c89f49b6f)) (q (w 0x2ba251ccd831471 0x3846d14dbb9b6e 0x220445484f5033e 0x36fe35485b49b7b) (w 0x37466e8689043e 0x58c2024dc1999a 0x36e44524405801a 0x2ed436883b91b73))) (q (q (w 0x5b444f85390a32 0x277c40e87bb029a 0x22726e1ca83103e 0x13a42ef8dc58986) (w 0x22046e186c30d82 0x370445480e1080a 0xa2417f82db05b2 0xd6445582b304fe)) (q (w 0x229c6d586e90dce 0x9fc14181c30516 0x1b7a202c9e906b6 0xb6c6d2c6dd1b4a) (w 0x33741ac821f1b87 0xa2c14181c3080a 0x10164f4835b04fe 0x371e131821f14b1)))) (q (q (q (w 0x226a6d4cda906b1 0x37262158439167a 0x201c30286530772 0x372e41788371482) (w 0x1a24355851f1af5 0x373622388a08a3f 0x2ed44548dbf0a3d 0x373e45286e70a5e)) (q (w 0x374645085431101 0x374e27a81a31915 0x228c018838d08d9 0x2b144c6811915ce) (w 0x168c57484df027e 0x47c5418dcf0b42 0x228416d82d305fe 0x9743748dab1ba6))) (q (q (w 0x10140078dcb04b6 0x22ac30d8205043a 0x70c1ac88a51b52 0xa2c453827f0506) (w 0x9ac4f48289109e 0xd6416983310dce 0x27a413f82830386 0x4fc4bf8330827f)) (q (w 0x92418e835905a6 0x27a413f82830386 0x10160eb8ca6827f 0x85410e800f0386) (w 0x21c041800e958b 0x2b14653c26515cf 0x4fe09f835a958b 0x1bbc5688db90ca5)))))) (q (q (q (q (q (w 0x1174231836a9b57 0x94015826688bb 0x372e11f81c29b73 0x373e14382810385) (w 0xff44de89db0ad5 0x35726eac4b11766 0x85c6a54dd78486 0xb2c1f587d89bb3)) (q (w 0x1b44327823503de 0x1f6637786510da6 0x376e44e84e51279 0x8aa6eec4350b21) (w 0x35e46efc26700b6 0x37860fd81f7037a 0x50a6f1c5df0ca1 0x2f9201dc1b10076))) (q (q (w 0x1b825f2c36715b2 0xff42b54de58c5e 0x1b746ea86e09bcf 0x37a623c889c9bab) (w 0x11941b282911555 0x2aae31d845108c2 0x104a6f5c2911779 0x15e41e1897b0f4e)) (q (w 0x37be03081709bdb 0x13946f8c6af1139 0x18ec5558dd49be7 0x37d656c859e9557) (w 0x213a6fbc62f0db9 0x66c0d18df99772 0x37ee29788691292 0x22526fec75d0f71)))) (q (q (q (w 0x37041144dff93ee 0xcc4199805f02e6 0x27e41144e01856a 0x18bc198833300be) (w 0x27dc4f44e038dba 0x227a702c2af05a6 0x276c44d8e078786 0x290423284590c0a)) (q (w 0x16340c587cb0372 0x1a244544e0986b6 0x383651188a29c17 0x191c3638a091c05) (w 0xf0c28c4e0f8dbe 0xa2c2158e089c23 0x383c45084f51c06 0xccc102805f0452))) (q (q (w 0x14bc43486e70662 0x18bc45286190dbe 0x37ec36f4e038dba 0x228427a8a0d1c06) (w 0x11941b54dfb90d2 0x37ee7078dfa9c07 0x170a704c16b0a51 0x186c5d34a939526)) (q (w 0xec42fc4ba78dde 0x384e10786029c1f 0x211270ac3dd001d 0x2aac330484589d2) (w 0x1cbc18681369557 0x1e3c01c81369c2f 0x9e41ab870b05fe 0xdc4ab4e1984d6))))) (q (q (q (q (w 0x5fc70b4e1b8072 0x109270bc0370302 0x17a43284e1d87ae 0x229c3778e17101a) (w 0x271c4a34e178d9e 0xd6422482ff13c6 0x13fc0da8b150b46 0x202c3294e1f89be)) (q (w 0x111401c80b50e42 0x21a470b870b0f1e 0x60c1a383451c3e 0x1bbc2a3817f0a8a) (w 0x1b3426f852f114e 0x32e4007417f8d9e 0x1c5c046808f0a96 0x385e1eb8af30852))) (q (q (w 0x240a70fc08b0849 0x1baa710c6ed0dea 0x22724adc5ab12b6 0x13a44d48e238d66) (w 0x26a2712c869063a 0x13a443a4e27863a 0x13d44384e2989ca 0xc4c1ae4e2b91c6)) (q (w 0xda42364e2d8506 0x38a47154e2f86ce 0x38ae144884e9c53 0xd5a718c8010c9d) (w 0x111c6064e3384fe 0x229c1358289109e 0x98a606c9f706ae 0x10ac2cf4e3580b6)))) (q (q (q (w 0x38e64f18b449c6f 0x38ee35984e51139 0x26a47128e391142 0x111c5f64e25863a) (w 0x6c40d3884f1102 0x38d41334bed8336 0xd9458a89a29c6b 0x11542338d429c73)) (q (w 0x38fe35488a89c7b 0x39060ff81f904cd 0x2472699c3651a65 0x2c4a721c36507c6) (w 0x13e438b4e4586e2 0x2b742d24e478b46 0x392e350836a9c93 0x1e0a726c4fd15a5))) (q (q (w 0x3746b047838486 0x15e02b8c909ac3 0x2062648c1a71991 0xbc66948198362) (w 0x2b463778ad099a7 0x2b0a61bc6ed186d 0x15dc6364ac38dde 0x1e7e2bc879e98db)) (q (w 0x316a63bc3ab18ed 0x1bdc6ee4c5b8aea 0x300e0e08c029bbb 0x211a5d4c6f71751) (w 0x12ac57048478af2 0x36a60e08da895c3 0x25726c2c1bd1b09 0x1bb457e495d8de6)))))))) (q (q (q (q (q (q (q (w 0x2d463778b5095fb 0x20f24b8c36512e1 0x15e452e483d8dee 0x2f662bb8bd894bb) (w 0x2d62645c6f71915 0x1bd46e94b598dea 0x2fb637b8bec9ba7 0x25a5d0c6f31741)) (q (w 0x46a04ac0950012 0x2bc204bc1190016 0x15cc5c841198dee 0x2bc62bb8c6e8237) (w 0x37725c8c5751a9d 0xaec6e04c6f8aea 0x2ed63798bb48577 0x2c0241ec5751079))) (q (q (w 0x1bc45fb4b018af2 0x2fae1b28bea97ef 0x93a4eac57b13a9 0x1bcc315424f8af6) (w 0x353e11f86408c57 0xb24155804f0ec9 0x145c28a80c301fe 0x11e463686770ce2)) (q (w 0x28b2155c6e90b56 0x8740e1800f03ae 0xb264f483351afe 0x17562ea86830b6d) (w 0xf8a516ca4906ad 0x5c26bfc0610a42 0x36220b8c0090016 0x14bc2944dc188f2)))) (q (q (q (w 0x393e2d585c49bbb 0x255a728c3d71825 0x3362729c61f0c3a 0x2fd22e8c02f0ba2) (w 0xd5a5fac6e90dce 0x10dc4324e558622 0x10dc4424e5791c2 0x8fc1154e59909a)) (q (w 0xd5a72dc2631c6a 0x39540e14e5d85f6 0x39861b885c69cbf 0x28aa6abc5351aad) (w 0x25ac17d8dd91cb6 0xd3c1898d9f0d62 0x37661ab831d1c4e 0x180a731c9df1585))) (q (q (w 0x18c37d4e658c36 0x39a618e834e9ccf 0x170a735c6b11c4d 0x22aa736c4c70cd2) (w 0x20744c88a411cca 0x1b1451188a50d4a 0x70c2ef8217047e 0x389437388a71146)) (q (w 0xc4c18882051bb2 0x98c356835705fe 0x132a4c8ce6b1c4e 0x1b9c1b885df197e) (w 0x1b9c7224cbf8dd2 0x39160db884e9bb3 0x10d421c8e659142 0x1c643ba830e9cd7))))) (q (q (q (q (w 0x1dd62ef890a861f 0xd5a737c53710b1 0x11b42cf4e7185fe 0x39ce1b38369094a) (w 0x264273ac6ad1151 0x6224c8ce271cba 0x1e3a72ec137014a 0x34ec05a4e778d1e)) (q (w 0x183c03182249cf3 0x26441a74e7b8c22 0x1e40594991863a 0x2ce69d818880f3) (w 0x38aa73ec2b105f9 0x38ae7348991088e 0x39fe42d843911ad 0x227a5ecc47917b1))) (q (q (w 0x2074578893f156e 0x1f9c490859f0f6e 0xdb41c985c7074a 0xbf40e2825f084e) (w 0x10ac712800b0562 0xa0c13f81c30622 0xa2442784391136 0x38ac4508e691322)) (q (w 0x1acc44e86ad1152 0x389c35888a30bbe 0xf5c684800e8563 0x3a2e3c42507b2) (w 0x159436f47e7811a 0x1a2c0708881156f 0x11e45ec879902ae 0x171c1b683b9113e)))) (q (q (q (w 0x1ba467a8427084a 0x226c2158e25063a 0x2644144884f0872 0x228c71588a11cd2) (w 0x227435688a90d62 0x3822e3ce270d66 0x24fc30c868b0dba 0x1ebc403881d0ca2)) (q (w 0x9ac71286e70f6a 0x177c35688a91322 0x1e6671386b11146 0xee42a78a431155) (w 0x385c2108529114a 0x132c636836d113e 0x3dc06a80d90f32 0x22a444e85c70562))) (q (q (w 0x1ac435686b31146 0x10ac7138e250dd2 0xa2442784391136 0x38ac4508e691322) (w 0x171e0478a268563 0x3c0318ce70fbd 0x389c37381130712 0x2644158864704d6)) (q (w 0x19523ccc36d1cd2 0x1ed440386b11246 0xdb43cc889d0996 0x1ba43738427084a) (w 0x26441358e271c4a 0x39a42e380f70562 0x227c4fe80e097b3 0x1ebc4988c6d0d7e)))))) (q (q (q (q (q (w 0x177c32a8801100a 0x1ac435688a31152 0x44c06a80d9113a 0x38943738bd919ea) (w 0x264473482b104d6 0x228a089c0f71c4e 0x21a43588981146a 0x1ba43738cf50216)) (q (w 0x213c158826b1c4a 0x389c4c88e690512 0x21a407581989303 0x6840d1852f1102) (w 0x22745898b570336 0x10941b680570f32 0x44c4508981084e 0x389437380f70b8e))) (q (q (w 0x70c144884f0562 0x39a44c8828304fe 0x686578889e8227 0x1acc3d783d7113a) (w 0x9a4400806314d2 0x1f7c2ef81c50caa 0x10941b686ad1152 0x389418e86e7084e)) (q (w 0x228c158864704d6 0x389c73489910d62 0x97c73e8cf48b8f 0x70c18881130b8e) (w 0x2644734828304fe 0x1ac445141139c4e 0x30da2e3c37104bf 0x1ac449147998686)))) (q (q (q (w 0x171c73649819c4e 0x228c454889d127e 0x1ba435886ad0d66 0x44c44d8e271c4a) (w 0x24c440089210f5e 0x9ac4c08655100a 0x44e37382b11322 0x171e1ac859b0dbd)) (q (w 0xd64450819b15dd 0x24fc34580e10b8e 0x202c402899f1262 0x228c45485df0caa) (w 0xc4408986b10d5a 0x9fc141884f0386 0x389437486e70512 0x39a44c8826b1c4e))) (q (q (w 0x34fc32241138562 0x177c48442b18c22 0x241ed86fa9017 0x23ac34688ec9303) (w 0x28d61e1860693fb 0x1caa534c3670721 0x44e4c88e690226 0xa2c18883131abd)) (q (w 0x27dc395c1131132 0x2d5e26984209323 0x36f25ecc21f1ab5 0xaec0b1816d1472) (w 0x80c6af82db1506 0xbfc66e821514b2 0x22645ec89e310d2 0x356a673c28b0226))))) (q (q (q (q (w 0xa2c673800f043a 0x339e45081131132 0x2c10a8d6f0669 0x22040b5889e9a13) (w 0x267c2c785430a6a 0x357c3628a83104e 0x29642ee820309ea 0x1b9c4558ce71a12)) (q (w 0x21a417f819b0dd2 0x44c44c8bd913c6 0x1b12673c8a10516 0x1b7c2ee852f1872) (w 0x1ba437382db1bf6 0x13d4089889905fe 0x24f261cc9e310d2 0x62c21586df0d16))) (q (q (w 0x2b1410181b90cc6 0x1b9c1968c390636 0x226417f819b0dd2 0x21a445084f50226) (w 0x280444f4d6f93c6 0x1a2c36f852f0ab6 0x198c44d842b127a 0x213c0dc8073011e)) (q (w 0xc6c56282c90406 0x356c27a8d6f1506 0x1ba4373800b1a12 0x278c43482ff0336) (w 0x22841458bd9114a 0x2806089889919ce 0x6e42288bb3032d 0x18e405d809300de)))) (q (q (q (w 0x34432f866304ce 0xc6c007820303ee 0xcd45418333043a 0x58c0dc445193c6) (w 0x198c1338d6f0176 0x226410181f71af2 0x30e205dc9e30226 0x114405d8d5f1c0a)) (q (w 0x339c450819b0516 0x2ee50081131132 0x339c05d863b1555 0x2fec0b940bb8516) (w 0x24c44e800b108a 0x22a432d86af01c2 0x11542cd83e10d52 0x1b9c3308a2b08b6))) (q (q (w 0x6dc0d7828b0dd2 0x2f442688b4888a3 0x18141e1889f0a4a 0x384360881d1482) (w 0xda430c86e71152 0x33443b64a0187f2 0x17dc3548a011136 0x190c586836507f2)) (q (w 0x2a0c102821d08a2 0x177410181c31b02 0x21a417f889714b2 0x2ec6ae8bd9114a) (w 0x44c44c899113c6 0x1ad2228c9f70516 0xdac2f783a709ba 0x16642ae8e011ac2))))))) (q (q (q (q (q (q (w 0xb6c54186df15ea 0x28060d782030386 0xf0c0398d9b0c09 0x35e444f8267040a) (w 0x338418d8b0903ee 0x115436f889b05b6 0x2804331842b1412 0x191c37486190c72)) (q (w 0x2ec6ae8bd9114a 0x27dc145899113c6 0x44c44c84510d8e 0x1b8450486609403) (w 0x2ec22886c71402 0xa2c323899113ee 0xd745078d9e88a3 0x2806145813f1323))) (q (q (w 0x874555c0d502e5 0x80c0e18d811506 0x191c504854f0cc6 0x940494a098d8e) (w 0xc6c0fb82671c6a 0x282436f8a9705b6 0x282604b828b09aa 0x1abc26a8be30bed)) (q (w 0x2b145868a2a958b 0x282452c82030d5e 0x6dc4f18451012e 0x2ec0d7828b17b2) (w 0x44c44c8a010e56 0xcd406a81148177 0x1cac05d82151a12 0x2264500845113c6)))) (q (q (q (w 0x6e205dc9f70226 0x1c2228c45908aa 0x3541994071880e 0x28c440483328e57) (w 0x79417e4a018382 0x226a504c00b01aa 0x228444e8e3b1406 0x1ac46a188a3109e)) (q (w 0xbc55488950d66 0x5cc08782fd004e 0xd5c14b81b5034e 0x3c50083590336) (w 0x6fc18886b11412 0x28c4702833300be 0x280e05d89e9069e 0x18bc562c54f0dc1))) (q (q (w 0x1d7412982fc9767 0x104c50987a901ee 0x94e21584e906e2 0x21a444e889b0772) (w 0x350c292859f1146 0x22542a584ad16ce 0x27a437486a30ea6 0xee46a182528f53)) (q (w 0x228c434889d1136 0x12a4292895f0b3e 0x3c444a854b095e 0x6e45d987a905ba) (w 0x9ac1ac86e902d6 0x1acc3568357052e 0x282451882051402 0xd3c70286b10666))))) (q (q (q (q (w 0x2ec4f481bf0622 0x355c44e42539406 0x22a4455889f1142 0x6bc0c58de5095f) (w 0x17c504825302e6 0x28c41998a01029a 0x66c35886ad0d66 0x6fc1888e0506b2)) (q (w 0x94e05d89e9069e 0x13d429a82ff1b45 0x227c450835701c2 0x212445488ab10d2) (w 0x18bc6b447a984a6 0x1fb2501c2530f52 0x2fee0e18be3852a 0x280c15c83310436))) (q (q (w 0xd3c12989e9034e 0x27a261cc19b0176 0x2122668c0bb0d5a 0x34261ab8ce784a6) (w 0x34244f18cd10f51 0x1a6c6f34cd18336 0x37944f18a030cc2 0x33441ab862f0dba)) (q (w 0x280e0cd8ce71872 0x33742d9878502e5 0x36143198bdf1a96 0x27a418981c30436) (w 0x339c05d834f04a6 0x339c1ab8a03035e 0x283c18981c28b67 0x2ec4f485b306ba)))) (q (q (q (w 0x27a22d9cce704a6 0x264667380bb1322 0x280e05d8d9f13d1 0x30e64f486b11455) (w 0x177444d84510cc5 0x24c428c86c10786 0x1b4441788350f76 0x53415c88a901c2)) (q (w 0x22ac29c83350662 0x30e430c823f0c76 0x1ba437381af1102 0xbfc67389e9069e) (w 0x2ec501899113c6 0x16ce44f85b3114a 0x1a2c60a86ad0f51 0x66c05d89e91b46))) (q (q (w 0x18ec37047a99322 0x14bc29a88ab1873 0x228427a889f0f52 0x278c50185b310d2) (w 0x1fb4673835705fe 0x16ce67380bb13d2 0x22823d4c1b510d1 0x13a42728869036a)) (q (w 0x355e0d5888099a3 0x357631d86a51829 0x5ac11f82f9065d 0x10ac2a188810cc2) (w 0x22ac070893d1b46 0x13d435688a91aba 0x339c12986e90dce 0xbfc1a785b30336)))))) (q (q (q (q (w 0x2ec4f48a031322 0x94e68489e310d2 0x35be17c823f0661 0x1ffa6cdc4550cc2) (w 0x1b4c1de84ef068a 0x207441786010d86 0x19cc40a883f0fe6 0x35b44548a2301c2)) (q (w 0x8fc198829b0572 0x229411686e70c32 0x21a417f88ab1456 0x36140d7888113c6) (w 0x366c44d86b11146 0x339c68483131406 0x228405d834f13d2 0x2b121a7c99104a6))) (q (q (w 0x94c450834f0c76 0x94e6848a030b66 0xd3e27a85431b45 0x1b0c36084f71719) (w 0x158c56e43bd8dce 0x151c1a28b6e8b67 0x1b4436986510a8a 0x28c40e149918dce)) (q (w 0x245434689129407 0x61c39c883a96df 0x2e361a380671586 0x339e518825b06ad) (w 0xd223a4c2310e91 0x26441a4c73d0efe 0x20fc41786d30226 0x205440386510bd2)))) (q (q (q (w 0x374c4274d098dce 0x94c45386e910d2 0x6bc45081a70356 0x22046b6c9a9027e) (w 0x229c11a8627068e 0xb3c1a4462784a6 0x186c56886d104f2 0x14621a4c1130dce)) (q (w 0x5ac6d5889f0772 0x2f6419a826b029a 0x277c1a488a5043e 0x1f443e687bb100e) (w 0x1ba437385910f96 0x111c313819b13d2 0x6bc45081ab109e 0x229c4d4813f1102))) (q (q (w 0x33d4133434984a6 0x3c1b481d707c2 0xb5406880f30386 0x14ac079c057032e) (w 0x87c10a8d6d04d6 0x5ac19a8333043a 0x14bc29a86cf113e 0x69c0d788a10692)) (q (w 0x4fc4f488810356 0x211444e43499352 0x21a444b88a9091a 0x18143f88a510cea) (w 0x81414d83b908e2 0xcd4199852b0a52 0x4fc0da86e90dce 0x48d9352)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289410566),(14,59485062437019035034756677438475403335),(15,125730867955240634914242567),(25,1835103),(29,7969898747490334834833),(35,25390246441280434306392070),(43,111611974123661),(53,6383294111765882896523),(56,1067447680156934282),(60,673463562802440916150167601159),(74,113261375783055),(75,117659959230615),(89,386576056161210955100556771191501174743046),(91,788221204657979531),(93,16174669887),(102,534854176828936409132123234440),(112,16912392307),(121,2609486670443764713576611410943496925884842122),(136,118207768879242),(137,516155),(140,13577312604388663763017),(141,12618009843415447429145),(159,102816552321087),(184,102265051635847),(191,4868335443482917141851408701825041),(198,121508115734677),(208,12618554794363924963398),(221,222104838832168),(241,257522660594037598166517596182),(260,32340684347767820887670790),(264,1761394),(285,130870204740245898366631948),(293,8620303888645783627377463232553007),(295,1022577161913338461127598268463),(297,1974335),(303,1499238),(341,276898478962457506218146157910980581873302523649376281),(344,9298240006267967209642),(349,1099011912291967123),(356,56523997492559349315387455),(360,130870499888155476302905364),(391,2103172047373022330904),(420,819723855886524444),(422,11585118260682304167978),(423,309520072249066000835498188825),(425,1783460090947747886),(433,216059672625224),(463,13208332681419164295238),(477,27506161805062804009533446),(478,62476068841204908745144815824388063257),(480,1693417238075727897),(486,6775141880085588885621298107613254),(505,128452353245149422426865676),(514,792729753027223687),(550,116562259992721),(552,8892272009660383592600),(558,123709286916241),(576,13355929156954310008879),(577,34457559077345613054541842),(582,4564086920634315345070986284064831),(599,623994928077041591006846517274),(601,35063091947850996377903154),(609,1761382),(621,139104597278829),(637,3416427),(640,1990710),(643,123159866687640),(645,7626502961103991870879596248924232),(655,73753441132047226266411154),(676,37480131907821365445066780),(681,139102919499930),(687,8302030247448095752349),(702,14942295097501807198286),(704,13208332681418425950255),(705,2974007),(706,132505379938511),(714,9335133493865228107948),(729,1013431426757615773),(739,1139544861244530872),(744,128106460790951),(746,15235178663),(755,874023450910601525535021981725),(758,931039717589260245355782144072),(778,74055672631994578025996458),(786,111225898334040836526440525),(787,819723855886524461),(788,14610325769466728251436),(789,7464233777429623068099558614106184),(813,8892380109248801398926),(831,68613440138143526198296711),(841,13651153627726985224245),(844,68623707742041399723032641328600703046),(850,134706416681140),(885,233105055793214),(892,213856219643910),(893,8486466158039661658246),(894,216055242899462),(895,3416435),(896,218254266155014),(897,213308745809960),(898,35063092028924588582436946),(899,222652312666118),(900,224851335921670),(901,224853617901608),(902,139102985822317),(903,2292177235514390813459393577926673),(904,1914089222441615402),(905,38689205319407381120532512),(906,3547451),(907,123709286916303),(908,216057524879400),(912,3514641),(913,3547409),(915,38689906390264372535951410),(916,3318039),(917,102816283811987),(918,3514649),(919,3547417),(922,3318043),(923,3514653),(924,3547421),(925,3318049),(926,218256548134952),(927,126034501461787381667807244),(928,237503102304318),(929,3187043),(930,139102986346675),(931,3186983),(932,18438258805648117498970122),(934,17531121683048928624328710),(935,3219787),(936,218258695880776),(937,1103514963975757970),(940,166584602312766),(942,3547439),(945,13872460498570215497753),(946,168776242905094),(947,3318091),(948,2596428236360241198103724942508046),(950,1085491219147604166),(953,3547447),(954,1135033558256984169),(955,16979501149),(956,3416379),(957,96218677321870),(958,3121467),(960,222656742391880),(961,130307833077937),(962,1090000867430719627),(963,842273747646120104),(964,4612122917624927993888),(965,2332704912893443004169322554933273),(966,114363102478407),(967,224306009833544),(968,7651115062),(970,16443154592),(971,32039633624114613744893962),(972,14020088509200773636125),(973,109412615340170),(975,100949254004974105169363023),(976,3023183),(977,39216992662846552842121521952415170574),(978,3481935),(979,3514703),(980,15100813336),(981,3187027),(982,1013430876330262673),(983,3383639),(984,2842967),(985,21269980649851854681295169527417667606),(987,3514711),(989,3383643),(990,76171219020333936612565192),(992,3514715),(994,1085496717980950733),(995,76171219020333936612573384),(996,94905288935628472513347613),(1001,2596428235151942711924780267995153),(1002,1085489020191482032),(1004,63145794036037720617211347521329856569),(1007,72544035255656394342662182),(1009,3449191),(1010,2292167329575966641278903319388174),(1011,932341339932188806),(1014,12282364073),(1015,2973999),(1017,3481963),(1018,2974031),(1021,33853944816845430664527916),(1022,200664362090536),(1023,3874280172425214066732),(1027,3481969),(1028,1053937981860438171),(1029,1089997561312190569),(1031,1032518465439651539981880352866),(1032,1085481323139809415),(1033,9298217479472999424154),(1036,11342651537),(1037,8043622687135694553234),(1040,990912328639144083),(1041,1040449725315760270),(1045,116011027546259),(1046,316950433158366405036788400176),(1048,209465555796030),(1049,132503232192684),(1054,4169401060405654708286),(1055,3383667),(1056,38690238436163497690366014),(1057,230906032537662),(1058,38689906295679433438584857),(1059,316947410474810426097557692478),(1060,16174710961),(1073,1135040156668960784),(1110,986406529451647123),(1113,1053943479552794762),(1164,8264925050529462878257),(1165,14832836817),(1166,113813011112078),(1167,968358042658816138),(1168,3383655),(1169,15435964521),(1170,255044362110371238002880069646),(1171,1035951067181686880),(1172,1035951069798907993),(1173,783720353071489158),(1174,1058459725644046478),(1175,10201342041),(1176,3449209),(1177,3088753),(1178,5679292589441038684265956960772106),(1179,13577312604388730871887),(1180,3088737),(1181,34155954870293303012827153),(1182,316947712484917911668748910624),(1183,1693417239149863000),(1184,227057741840446),(1185,316944085375273541672513093654),(1186,38689094494810157191938074),(1187,4722888952109372784696),(1188,38689205319407381657403424),(1189,38689205319405182097276960),(1190,38689463614354610006196262),(1191,4280153588489935061062),(1192,114852675792886373586575389),(1193,8855473062466563088465),(1194,131951059804241),(1195,3099395317540793450536),(1196,3481959),(1197,316947410622438425180156444710),(1198,4280153588489666625598),(1199,1058466873409683663),(1200,129205167079599),(1201,131957033410728),(1202,1860046026913169450),(1203,119311240405195),(1204,977397681265098894),(1205,1859767),(1206,202868486029374),(1207,1589841044991311928),(1208,8486488679886492393677),(1209,1058448728514674830),(1210,91277699689437103546294314),(1211,12550619179),(1212,8855419025868775497821),(1213,235304079048766),(1214,114363101405199),(1215,129204092354606),(1216,8671005660219421343883),(1217,38689094494810157191938090),(1218,91277847263391892245962766),(1219,11142671185715952746510),(1220,1094477525801844870),(1221,38689795678274732215959600),(1222,37783101309059610951745584),(1223,72846340956976084891861126),(1224,63145794036037720617211324978589696029),(1225,1139543212648366288),(1226,1139543212648317130),(1227,12416549017),(1228,3121505),(1229,1085491219751624864),(1230,309520072839564486373655674928),(1231,3514721),(1232,132503500562592),(1233,1085491219751575712),(1234,3449143),(1235,14630510679),(1236,12483739711),(1237,1085497268072218825),(1238,102814874558598),(1239,316941969902793790644325449754),(1240,316950433232094832887673085981),(1241,106393736843944824777867296),(1242,1013431426891784399),(1243,1139534415280070816),(1244,1040449725382910154),(1245,1139534414675706009),(1246,139103322218696),(1247,139102986281120),(1248,1139531116141191322),(1249,3481903),(1250,17833685210871661313736710),(1251,14362984543),(1252,3383607),(1253,3449175),(1254,3088727),(1255,963870386218524806),(1256,38689094494803559316766734),(1257,15975159617400802164750),(1258,284757342233196325944452268046),(1259,2292167327460309667052344253267985),(1260,11745468576),(1261,139103053766856),(1262,2892119),(1263,3416445),(1264,98967926202540),(1265,12416393279),(1266,213310893555784),(1267,12214329391),(1268,12215238719),(1269,12081045679),(1270,102816686686381),(1271,842269349062525062),(1272,67706745750898610778406958),(1273,1058448728581857446),(1274,1062978718233223343),(1275,16174743727),(1276,132506722107567),(1277,94904920018759747295854618),(1278,1135040161366581334),(1279,3383631),(1280,8633918500243850543278),(1281,842273747176341672),(1282,1139543211977187537),(1283,3416411),(1284,569508035411287266775788642451),(1285,968388282987126926),(1286,1835137),(1287,16174653600),(1288,7674777888649368436870),(1289,64685131804301781553561614),(1290,14631485535),(1291,990912328639307915),(1292,8892344067255361183910),(1293,1612350795918393382),(1294,1612420614906757158),(1295,264948790594866604011866636302),(1296,128650578813027),(1297,133056611278947),(1298,91277699838055891182370830),(1299,936862532081139847),(1300,932347939015483531),(1301,1085497268004847784),(1302,100067370705048),(1303,16107962497),(1304,102816619602090),(1305,132505715417264),(1306,13355924648408021327914),(1307,9335137995265026924744),(1308,1135030266030686301),(1309,1135039063399211180),(1310,134706416525492),(1311,1080977166776803345),(1312,3383659),(1313,37783175123059703584325706),(1314,309519165923816336767138267192),(1315,1040445877024571527),(1316,101717040799896),(1317,972895730300797011),(1318,1089973926376145066),(1319,186372858675272),(1320,3449203),(1321,3023211),(1322,13392912720395093475376),(1323,316950433158366410535554383914),(1324,9298244509318241452204),(1325,76171219020309195453202601),(1326,284757342233196325944452268058),(1327,76171219020333934464827560),(1328,1661887643309064234),(1329,594278926635913260167079264398),(1330,8486484158686758821927),(1331,1666400589322010674),(1332,1035945026109628550),(1333,1855553422200864824),(1334,113809252556943),(1335,131949784834155),(1336,279805582297433748676091838481),(1337,12550750259),(1338,3039601),(1339,79172488314896),(1340,123709890977992),(1341,91277847263391892178780174),(1342,7933032307878446350474),(1343,1693488162481897560),(1344,7651246166),(1345,102816753819802),(1346,37783211994028200914550840),(1347,98967926169768),(1348,101716906614956),(1349,153521491862228812826698629134),(1350,1135020363647705166),(1351,100067639034008),(1352,1918659564040838266886),(1353,35063091988392191936053318),(1354,1013430327178813600),(1355,1085491220020134095),(1356,12349317273),(1357,8633913992245169733770),(1358,1040455772025438313),(1359,11946770490),(1360,129207784136843),(1361,93469629595694),(1362,10201014327),(1363,14020592919508079771708),(1364,1058466322848465038),(1365,981870491076845706),(1366,129207784038539),(1367,37783175041983912222326839),(1368,13577871088677286715472),(1369,13872460506818700574776),(1370,1139543212648317098),(1371,139104597319837),(1372,7933045819780329840787),(1373,13872419970023470596121),(1374,896313094615187591),(1375,1058448728581857422),(1376,16980344949),(1377,14020088508102268911676),(1378,139104060448987),(1379,111225898279992692725645329),(1380,111225898279992142969831441),(1381,1139544862318485724),(1382,1139531116342493384),(1383,1094495120404332698),(1384,13577366650333239574576),(1385,1013431426891849928),(1386,121510599164104),(1387,968388282987135177),(1388,132506252378321),(1389,1085497268005109960),(1390,123709622509772),(1391,1085497267669557424),(1392,995414828620832910),(1393,123709555318944),(1394,13872528067959399579673),(1395,96217066512527),(1396,123709823721632),(1397,139104060383445),(1398,977398780709625990),(1399,106389641527148872540094481),(1400,12618090910408166268998),(1401,1058466322915647686),(1402,139104597319899),(1403,120410617782426),(1404,101717107941551),(1405,123709823754385),(1406,4612203984067488104504),(1407,38689094629935189986885658),(1408,38689574245281106435366974),(1409,4612122917624525439038),(1410,84628054184646193696653329),(1411,1859799),(1412,8634067138824709456076),(1413,8855450584058294812829),(1414,1135037413930541228),(1415,132506990739625),(1416,13356005721448725102666),(1417,316941969755201819257287737366),(1418,123709622419609),(1419,9298244509318241820880),(1420,134702725243050),(1421,12765709902292852490266),(1422,114363102093451),(1423,1139539913509298381),(1424,871548476862227118711013711904),(1425,106390194929471084095078425),(1426,101166412464273),(1427,1035925232752582790),(1428,228707009282110),(1429,8670987639222433071242),(1430,316950432568012044583183843357),(1431,70730683825120790760251596),(1432,139103322103961),(1433,76171182131347190535807180),(1434,38689094494809606832078874),(1435,38689094494807957900247062),(1436,38689094607401247119392793),(1437,13577744960948678787176),(1438,114363102478471),(1439,8634058125577939419334),(1440,11812470841),(1441,1085491219147604103),(1442,15101001881),(1443,8486466158589753508040),(1444,130307229155533),(1445,1612350795918622790),(1446,240188176162233725026115518486),(1447,101716839465128),(1448,37783212016548400826384464),(1449,8671005660219488985293),(1450,1058469622188753101),(1451,977399330599723210),(1452,35062686128492424460894240),(1453,599229175598864247485581377675),(1454,8707921672962785788108),(1455,1139544312227045589),(1456,132503232192680),(1457,1085497268139098280),(1458,123709354016928),(1459,8670983144970466771151),(1460,9298244509318241714380),(1461,98416425255046),(1462,2535581007247497584407427622076442),(1463,1135040163111411824),(1464,3911169165215450349574),(1465,4206317070394803175430),(1466,123708816728209),(1467,132503567597721),(1468,16174547097),(1469,990912328639324365),(1470,1310769),(1471,14020592919508079771740),(1472,1310777),(1473,69521130771167260804972683),(1474,4746653365566915466453483746058440),(1475,517286693199637728055689100903967705489437),(1476,134702590992556),(1477,139102986543277),(1478,2535581007247497377216003957800977),(1479,9298240006267967611082),(1480,12322934001327489499150),(1481,792729753094414482),(1482,76473450479738995181469900),(1483,33853944816845430664527933),(1484,1058466873409659034),(1485,824242854582960266),(1486,936862535503724682),(1487,37783101318056363772248104),(1488,15200837754806436823120),(1489,1666430276203339874),(1490,309517956997911143298609086504),(1491,37783101309060161110409278),(1492,111225787599529900205940815),(1493,120960977616971),(1494,120960976576587),(1495,12282208409),(1496,1062978719844114637),(1497,1139543212648308955),(1498,14020088509202183315548),(1499,1085497266998477000),(1500,16174547089),(1501,132506990485703),(1502,132506990485680),(1503,132506722107537),(1504,12322848430735546228806),(1505,1067481768373346442),(1506,6937420966373282454330931436748870),(1507,1630361895557636173),(1508,1058466873409495179),(1509,995415927796752562),(1510,1139543212648243401),(1511,102815746990219),(1512,8929215044004330766538),(1513,8929282601297611768013),(1514,1085491220020101280),(1515,76171219020326789786992841),(1516,129205167063215),(1517,14161502355),(1518,76171182131347189529133243),(1519,129205167038618),(1520,1085491220020125856),(1521,16174735529),(1522,9298244509318174744777),(1523,70730278001249820706291850),(1524,599233709292125307270466224332),(1525,626470808782878213465190285513),(1526,106391412666798571898282078),(1527,121510733349021),(1528,132503500488849),(1529,55497418992198156086805039802011418694),(1530,309517654397539365418002808861),(1531,309517654397566396361548759069),(1532,132506990542993),(1533,132503433543852),(1534,1085496717980852429),(1535,8892389116998885998797),(1536,16980344941),(1537,139104463184045),(1538,38689906390261073732845630),(1539,9335137998015416770772),(1540,132506721845329),(1541,132502963200081),(1542,455614829684462991752785788960),(1543,16980541549),(1544,130306826453197),(1545,986402131404865678),(1546,139104597450925),(1547,114363101438023),(1548,8377150211930636942867534420050007),(1549,623994928667413969166757707983),(1550,599234011523580212577161568458),(1551,8486479672687237652682),(1552,1058466323519676623),(1553,73148129640483477639520461),(1554,167679013257256),(1555,139104597401773),(1556,1103511116020621519),(1557,8929215044004330725581),(1558,13023977838920902246448),(1559,986399382491603098),(1560,1139539913442230472),(1561,1058470171206344843),(1562,1040445877025063113),(1563,1711436585595797564),(1564,139104395952301),(1565,8265136760399987286172),(1566,12349284497),(1567,1612345298024587305),(1568,113643749932732747138621479),(1569,767558189680284468151704805398),(1570,12349317265),(1571,121510599155912),(1572,1094495119531794579),(1573,9298244509318241714379),(1574,1085485721589465289),(1575,1139543212648243404),(1576,70730204196260227071967433),(1577,623994626214575608730402488462),(1578,132506990731433),(1579,1094477525197996179),(1580,623994626214575612029004538056),(1581,34156139369260888915304480),(1582,106390194929471083759927328),(1583,1040445326933213319),(1584,139104395952333),(1585,1139543212782157992),(1586,100067437764751),(1587,130306356682952),(1588,1080994218402029740),(1589,936862535436583047),(1590,12618090910408166268950),(1591,12987016787981905813536),(1592,1094477524124123270),(1593,329429557023886424276479991291152797139087),(1594,70730204205267426326708425),(1595,9335137988668561154249),(1596,139104530170037),(1597,139104530301109),(1598,15975159623998677270554),(1599,15975159621799385546774),(1600,8892375600151817486536),(1601,1089988771796639923),(1602,9335137992516986142927),(1603,139104596926637),(1604,1507377),(1605,279807093454717274161278091281),(1606,131957033476273),(1607,4612213001713512677416),(1608,12147990681),(1609,104575551798932480008347677),(1610,1058448728716075162),(1611,4612122917623182917657),(1612,114852675792881974466011165),(1613,1094477525802123432),(1614,123709890822301),(1615,1013428677374443677),(1616,139104060448981),(1617,120409073991837),(1618,316941969865886788396133883930),(1619,792729753094340753),(1620,129205167055002),(1621,72846451542859436610936974),(1622,1085463729074946190),(1623,932356186829086859),(1624,981904030141407378),(1625,8486322025257252274310),(1626,896312544523829383),(1627,73148683047312037668110543),(1628,120960977551507),(1629,120411087610010),(1630,73753109108664451860971698),(1631,279805581965369832403850690582),(1632,70730204160228680669446282),(1633,68010194898114104391893144),(1634,133603213615274),(1635,71032730812578761746538634),(1636,12148015257),(1637,11611144337),(1638,133603213394067),(1639,932341891634348177),(1640,10805256279),(1641,109413622153383),(1642,990879889489027212),(1643,139102986313901),(1644,1049465169229701254),(1645,1040428282691272873),(1646,12550750355),(1647,1040448076048335047),(1648,16443400372),(1649,85221950218374),(1650,132506990543023),(1651,6899911046516270555303),(1652,85768416796689),(1653,85770296074299),(1654,9335092956520846581959),(1655,623994626214575613678271955147),(1656,96768164479022),(1657,13688060625574446301264),(1658,113811198722191),(1659,1085481323207401670),(1660,1103514961828012178),(1661,2596428236058895349062786290679850),(1662,1085497268004839597),(1663,15975159617400802197518),(1664,579425458483194356600140841094),(1665,114852675792886373519163437),(1666,14056995508698240311352),(1667,102816082509963),(1668,7525083483027609291761457295654956),(1669,1364650067902414890),(1670,267427389981714203185978359822),(1671,1612398074918617126),(1672,1058470171944542378),(1673,1666447868322136114),(1674,13651113095330943262802),(1675,6862837375892594237487),(1676,13651113095329265180727),(1677,129206173147179),(1678,129204025663563),(1679,1878064824006098994),(1680,15975159617400802197542),(1681,93695994050526330485137446),(1682,16174743725),(1683,1715941834557816888),(1684,13577744960948678787120),(1685,1080994218401956017),(1686,1089992620221554834),(1687,8486511180284925698087),(1688,9335146996416699236506),(1689,9298244509316563935374),(1690,1049465171377447046),(1691,114852675792886373922201660),(1692,1035947225669755014),(1693,15717511525130361974661126),(1694,13651113095330943262770),(1695,129207784546474),(1696,79170139185167),(1697,113259361722383),(1698,111225898279992691517685777),(1699,138553095626845),(1700,871548477895258300936769241117),(1701,1085496717980573866),(1702,13577366650333306880080),(1703,1080994218401956011),(1704,1058442130840731787),(1705,16980475997),(1706,16979435613),(1707,10805714972),(1708,102815746834566),(1709,102816149790890),(1710,1139543762806407341),(1711,842272098177376424),(1712,133055739748507),(1713,842272098110234792),(1714,842272098110210202),(1715,1860043827621675046),(1716,139104463192244),(1717,102816753836202),(1718,819741451092484144),(1719,1067455928440643757),(1720,2535581007247682051848164717592602),(1721,316947712484917913868309037088),(1722,986399381082292371),(1723,1058448729185902765),(1724,101716571013289),(1725,995415378779332754),(1726,1139543212312354989),(1727,1053963822531436699),(1728,102816753819818),(1729,1135026963334570077),(1731,6862891440531216744481),(1732,240187873930756292923244126234),(1733,702645111263797276),(1734,981868288160776281),(1735,1085495068646342832),(1736,8264979100320718872634),(1737,1139543212648366256),(1738,100949253964441708053258310),(1739,1013422626838913172),(1740,8634062630277010899082),(1741,596755108650700936755635683501),(1742,8929066406522781909138),(1743,12416639148),(1744,1089999761073676394),(1745,35062427851554094177517600),(1746,1139544862251368620),(1747,76473561182699992212930731),(1748,9335133468024087371936),(1750,1058470170803527855),(1751,73753441168072177142382770),(1752,73148572393866443120623782),(1753,73148646207864335723053222),(1754,833264898855501994),(1755,1135028616763613340),(1756,96768768532615),(1757,9298172442926029996188),(1758,623994925567739394357226569753),(1759,16309371107),(1760,2332717292293872877564855278870554),(1761,9335133493862879109292),(1762,835670),(1763,623994626140594960057253593254),(1764,909801349347680273),(1765,130304208887976),(1766,123152886276113),(1767,132503232192687),(1768,123155772317789),(1770,139104060317896),(1771,130304678682797),(1772,2089328376143321542761969745133590),(1773,529877026720451951737302351904),(1774,120410617364573),(1775,70729023428980979902275750),(1776,1053944579802652841),(1777,13577380161132188983344),(1778,139104396075228),(1780,117655462436947),(1781,132506990485677),(1782,38689574240771459292577806),(1783,914332989407846546),(1784,1892438),(1785,15502942297),(1786,1085491220020134100),(1787,139104597450987),(1788,16174546960),(1790,2810159),(1791,16174743598),(1792,604188190048865276904458256540),(1793,1085484072456257681),(1795,119853948723275),(1796,990912328639144093),(1797,1099002567986659442),(1798,133056612319331),(1799,131957033476264),(1800,104576031423286146071388186),(1801,13355929156955920621615),(1802,1058466322579603590),(1804,3122258150047347368223871160762706167203004433),(1805,25390246351217788077613065),(1806,1058466322915647630),(1807,936862535503962257),(1808,16913268865),(1809,1499222),(1812,123159664853081),(1814,100617059377312),(1815,1080981022584717456),(1816,15200693639618629533776),(1817,12349464749),(1818,96768768655499),(1819,123709823844433),(1820,1085491218744606873),(1821,12281716825),(1822,1085491219280551951),(1823,1892466),(1824,128104850071694),(1825,8634058125027780444298),(1826,15100813328),(1827,8302025744398761451680),(1828,1013428127618662560),(1829,1139545409590984885),(1830,1013431426891849943),(1831,13208386729564038815782),(1832,1058466322848104590),(1833,34156176276252687316975656),(1834,12282405040),(1835,9298086833846011830353),(1836,7600761199081552486428),(1837,8744810635517526139046),(1838,3167086949730206889318536343312767618132377617),(1839,100617126510760),(1840,13208337187767973437478),(1841,15385147569556775731260),(1842,10805313552),(1843,69521130766643865874161798),(1845,88518270001231),(1847,8043428987816261165072),(1848,1441849),(1849,72543851184605551442641040),(1850,1499250),(1851,1837532977115529288),(1852,370240508544743051130977787889309097984006),(1853,8707921672960638042284),(1855,8265069165717538734161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573788,get4 s2573788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36041ab826b1a11 0x1a1445482bf0cea 0x94c453829b065a 0x1b3c452848d02da) (w 0x189c1a2852f0d9a 0x150c4508539113e 0x342623889a90692 0x13401b82a91521)) (q (w 0x2c405a86050cea 0x20043918a41107e 0x9ac6e48653101a 0x94c453819b0dce) (w 0x213c0da88690022 0x225c4d4813f036e 0x13dc3c04037840a 0x264413c8e190376))) (q (q (w 0x209439789df100e 0xbfc1de8829103e 0x189c12988a70336 0x6042a28547068a) (w 0x6d443486cf0d9a 0x150c45081b7109e 0x2c64d4813f0692 0x19ec24480f105b9)) (q (w 0xd5c4f580371152 0x148c68483310162 0x6d40bb89e908e2 0x12340b7816d001e) (w 0x150c450813f114a 0x14bc0c186cd0d9e 0x227c4d48627068a 0x38da01bc3490a72)))) (q (q (q (w 0x2004135865302fe 0x18140588a4106ae 0x94c45386e7040a 0x6dc42786cf0a5e) (w 0x4fc1a485431142 0x1c5c1f040b19352 0xb542cf84b507ea 0x9ac4f5817f05ae)) (q (w 0x2c41988d5b0a5e 0x213c01b85250772 0x5bc0db825313d2 0x228409f88a5091a) (w 0x14bc36686cf0a86 0xd2429c889f1352 0x12a425382dc806f 0x23c55e84288163))) (q (q (w 0x19145838bd2816b 0x5fe10f89f50c2e 0x22a444d84390f45 0x9a40398181909e) (w 0xf4c32286110baa 0x70c15a817f07ae 0x2e4c14d827f0506 0x87c1988cdd066a)) (q (w 0x22840db889f006e 0x1b1c2a185390d9a 0x229c4d4813f13d2 0x229a01bc34904a6) (w 0x22fa0bfc2530302 0x38445441818d1a 0x9a4039817f0307 0x70c30882b50baa))))) (q (q (q (q (w 0x2e4c13f82830c8a 0x27a436383d707a6 0x26a409f81b704a6 0x1b1c0c1448d8536) (w 0x4fc735889a8cf7 0x1b3612988a71352 0xf3c5238add0d69 0x10ac2cf86cd011e)) (q (w 0x1b4441b88070ca6 0x36041ab826b0cf6 0xdc4f486e7056a 0x186c0b7800f0a42) (w 0x337419a848d114a 0x94c45389a90662 0x12344f58d5a891b 0x19ea246c9e91352))) (q (q (w 0x6d43d1c5090d56 0x167c1b48365027e 0x87c1f0854d07ea 0xf864d489e9043a) (w 0x1b424c8c2b50cf5 0x1814520882f07c2 0x229430d82050772 0xdc3738253114e)) (q (w 0x26a44f4848d043e 0x26a415d867a87c3 0xb2255ec68b13d2 0x3c047867b056a) (w 0x26a410e832d157a 0x36fc34442c993d2 0xb2419985230cf6 0x20bc368868b07c2)))) (q (q (q (w 0x229430d86051482 0x1b9c2468205043e 0x94c45389a913d2 0x5ca164c3b9006e) (w 0xf8619a8cdd00c2 0x1fcc41b87a30da1 0xfdc30d86050b3e 0x22941b2836907ea)) (q (w 0x81410e821f07c6 0x27a437382c907c2 0xd240bb8253114e 0x26a409f81b5006e) (w 0x34a421242c98772 0x1b9c514808d04d6 0x1a41df83f2891b 0x1b0c27783bd087e))) (q (q (w 0x21a442788970612 0x6dc12988a70dce 0xef64d4813f036a 0x1b4441b88351262) (w 0x26a4735813e87e7 0x22923d1c253114e 0x2af630c861b13ea 0x3c2684c59d183d)) (q (w 0xaec34482dd0162 0xad44ef86d10d16 0x194c0e185b51006 0x28ec135828313ea) (w 0x1b1c3738e3306ae 0x6d401b834902ee 0x229c1648abd027e 0x10ac4d489e904a6)))))) (q (q (q (q (q (w 0x1a2c1f9889e8163 0x2d400782bb1892 0x28a451d89f5114a 0x1ad405883551492) (w 0xd1431386c70dce 0x4fc0da80370692 0x94c45382c9157a 0x227a058c9a913d2)) (q (w 0x3c65c80f1877a 0x1234329826b016a 0x20dc41a88071262 0x19ec5ee86d1114a) (w 0x112405886ab160e 0x1b1c373842b0b36 0xd241a28627027e 0x229c1648abd006e))) (q (q (w 0x2c64d489e904a6 0x1ad41c98c491b6d 0xfce2ef86c0877b 0x1aac33d8d050da1) (w 0x2f7612988a70dce 0x2f7460f83bd0b3d 0x9741ab82ff1146 0x1084046800f19ba)) (q (w 0x1b1c0588b3d084a 0x2af401b834902ee 0x27a412988a70592 0x189c07840b19352) (w 0x24c441b8349068a 0x2af433d86d1106a 0x27a412988a70592 0x3c601b86e71352)))) (q (q (q (w 0xef60b68d750665 0x22925eec08f18bd 0x33741de821f01e2 0x201c2468bdd001e) (w 0x1aa433d86d1106e 0x2af401b86e70162 0x27a412988a70592 0x13a46f840b19352)) (q (w 0x177c36188a301e3 0xd5c17f86e710d2 0x201c498865304d6 0x1b445a88837106a) (w 0x2af40da80370dce 0x27a412988a70592 0x4fc058889b0f46 0x13a465f42c99352))) (q (q (w 0x225c44e83090202 0x2af612988a710d2 0x1aac3548c5f9146 0x2c444d82c90cf6) (w 0x2c64d4813f036a 0x194c0f88c2504f5 0x9ee21a86e7126e 0xa2430d8bd91149)) (q (w 0x279c4f4884f04f6 0x201c1a483450c4e 0x4fc0cd8c6f0fa2 0x94c45380371352) (w 0x22a213dc0b11142 0x16a44f58673056a 0xcc43088bd90536 0x186c36588a5043e))))) (q (q (q (q (w 0x1f2c41f89e90c32 0x26a409f819b18de 0x228412988a7006e 0x322432942c98162) (w 0x26c0dc89e30592 0x31bc3e8880704f6 0x4fc0cd86e7086a 0x5dc12988a71352)) (q (w 0x2c445080370692 0x1a2429180b484f7 0x70c15a8e010666 0x99c33f821503ae) (w 0xaec67a800f04ca 0x27a44d48bd91452 0x9ec44d868b0cf6 0x21a205ac34902ee))) (q (q (w 0x267c4988bed0782 0x2d43688839106a 0x26a409f86e90dce 0x228401b8253114e) (w 0x30b201bc8970162 0x6e44278bed088e 0x1b9c01b826b0512 0x26a409f89e90dd2)) (q (w 0xd240bb8253114e 0xf8201bc0b11142 0x229410f89f507ae 0x226c01b86190c36) (w 0x26a41a4817704f6 0xde12988a713d2 0xad413481df0b6d 0x356c00789eb011e)))) (q (q (q (w 0x27a44d4833119ba 0x18444fa83db0163 0x22944d48619043e 0x27a412988a70c36) (w 0x1cc33d817e816b 0xad42db81df04d2 0x18414489eb001e 0x337419a8d5b0536)) (q (w 0x27d430880b50662 0x186430d88a5043e 0x94c45389a913d2 0x70c4c8899c816b) (w 0x9ac13f82830d9a 0x2d401b8253114e 0x5fe4d4833113d2 0x9ee37487a30825))) (q (q (w 0x5fc4d48d5b13d1 0x28ec2eb842282ff 0x2343c285b704d2 0xcd405882b507b6) (w 0xa0c15881c30662 0x26a412989e904fe 0x27a4363817f1ab6 0x23c6ac417f9352)) (q (w 0x27a44d48a2904ca 0x9ac05a8d6c8577 0x10ac33d899c8593 0x9a4007802f084e) (w 0xcd467a82b502de 0x14e444f8cdd0662 0x2d401b8253114e 0x9fc0e189a904d6))))))) (q (q (q (q (q (q (w 0xb2444089e90506 0x1e6c21343498576 0xcd467a8b1d04d2 0x175e4f489a919ba) (w 0x175a313c02f084d 0x20dc40386530856 0xaec13583491586 0xdc12988a70dce)) (q (w 0xaee0bf88a5016a 0x194c00c822f0e99 0x201c13d840f0c0a 0x5540a889ff1482) (w 0x2b0c5b6882f106e 0x44c37486e70a72 0xdc12988a713ce 0x226c1e187a3016a))) (q (q (w 0x8be0bf88a50576 0x5340b58d71113d 0x4fc0d783351142 0xdc12988a71352) (w 0xaec44d817f114a 0x3940088d3a84f7 0x61c0c2800f01c6 0x337419a814d02de)) (q (w 0xd264d4813f0336 0x61407180e51a75 0x1c39945d7830e 0xd24434467f82c2) (w 0x22840db81b5109e 0x194c3278c6f03e2 0x20e439c8807133e 0x1b9c561883b106e)))) (q (q (q (w 0x229c4d4813f0336 0x229405a803704a6 0xaec44d87a302fe 0x9ec440822f113e) (w 0x1e1619a89a88693 0x200c4ef867b0da5 0xaec44d87a30c9e 0xdc3738253114e)) (q (w 0xdc434c479b816a 0x1e6c33386ab113a 0x229c373864f1002 0x1e8c45280b504a6) (w 0xd242a282bb1136 0x177c0bf827b1102 0x36ca34cc253114e 0x9a43578029191a))) (q (q (w 0x228c35481df1726 0x27a42cf84df0d32 0x150c450817f04a6 0x5bc00783490a5e) (w 0x8bc44f878502da 0x1a664d4827b1102 0xa0c01489631b65 0x1aa40ef8b9304d2)) (q (w 0x226c0bf89e918be 0x5b40b7800f036a 0x1a64117889f0f0a 0x22041a485431142) (w 0xaec4d4813f04f6 0xc24542417f84a6 0x94c453867b0bbe 0x228c44b80b5006e))))) (q (q (q (q (w 0x5fc117c6ab0d5e 0x150c45081b510d2 0x4fc13d88810692 0x3f42eb417f9352) (w 0x6bc0da888110d2 0x1ba437385911142 0x9ee4d4813f0336 0x227435786ab1c19)) (q (w 0x22840da88690202 0x5fc10f813f0a86 0xaee44b89e91352 0x227c1a4c16b0a55) (w 0x22040d788a10a6a 0x9e413d852f0576 0x180c30286530772 0x1ce45208807133e))) (q (q (w 0x20ec41788371072 0x94c453813f0dce 0x229410280b5006e 0x27a44d4817f043e) (w 0x3cc199427b912e 0x14d444f816b0a56 0x69c0d782c91142 0x85410f821d027e)) (q (w 0x14bc4d489e902fe 0x8be117889c81e7 0x22840da88690202 0x2b0c07988810a86) (w 0xdc12988a7027e 0x26a40bf821f114a 0x1d8a079c89713d2 0x3f40c285d70246)))) (q (q (q (w 0x6d444088690576 0x111c30188a1035e 0x9ec39c8a411262 0x3cc41d882f106a) (w 0x229c09f819b0136 0x81405a803704a6 0x26a40bf821f114a 0x61213dc89713d2)) (q (w 0x2b0c091883b0e72 0x2204434854317ea 0x6dc0d581b11142 0x4fc0cd827b109e) (w 0x2d401b8253114e 0x26a40bf821f114a 0xfbc023427b93d2 0x1ce44cf81890b22))) (q (q (w 0x13b4091883b1072 0x2fd407e8ac309e6 0x228444088690a86 0x1b9c0db81ab0362) (w 0x229c09f819b0dd2 0x229405a803704a6 0x27a44d4817f043e 0x11e13d80c3112e)) (q (w 0x229c22284ef0f1d 0x127c16842bb84a6 0x9e41d087030f1e 0x19c15d86530c9e) (w 0x66c37381230312 0x94c45389a9027e 0x29c56840678e72 0x48e72e8189026e)))))) (q (q (q (q (q (w 0x4843c78445015d 0x19c091817b01ce 0x1c6c1e183bf0102 0x1c2437c86fd0cfe) (w 0x66c4f3811301fa 0xdc12988a7027e 0x213c06182e905da 0x1ce43978723112e)) (q (w 0x13c41b88071076 0x3cc4178a410c0a 0x229405a8205008e 0x27a44d4817f043e) (w 0x2fb4450406784f6 0x26a409f86e9036a 0x572090c253114e 0x19fc399851300ce))) (q (q (w 0x48443480fd000e 0x29044cf8605009e 0x11c079882f1072 0x2d4089827b0186) (w 0x5fc10f88a5040a 0x1e44b89e91352 0x1cb400383091269 0x2ca023c897109e)) (q (w 0x19e1808305025a 0x1c0c69d82770475 0x29c05286528167 0x1cb437381310312) (w 0x9e405940a58e6e 0x5ec072812b015a 0x66c0238067014a 0x1cdc3908007027e)))) (q (q (q (w 0x213c41b88071076 0xf0c04083bf0df2 0x2b0c4178a410c0a 0x81412988a7006e) (w 0x5fc10f88a5016a 0x1bf438d89e91352 0x1942023c89713ce 0x39c13c878f0bd6)) (q (w 0xefc02381850bae 0x1cdc09f819b0dce 0x29043028837100e 0x229c01b8ac3105e) (w 0x229405a820504a6 0x27a44d4817f043e 0x2b42023c709109e 0x1a413c83c90f46))) (q (q (w 0x11c33f81870bae 0x66c08987090f3a 0x20dc4038737027e 0x2b0c4178a410c0a) (w 0x81412988a7006e 0x5fc10f88a5016a 0x11e42789e91352 0x38c033c3090149)) (q (w 0x201c003819b008e 0x229c01b8ac3106e 0x87c45280b504a6 0x225c42789e902fe) (w 0x61a023c9a9027e 0x24d2040c04f00ca 0xe6c1d0801f05ce 0x2740dd864f0f02))))) (q (q (q (q (w 0x277c37382790152 0x1a401a8837100e 0xdb40e4801e813b 0x226c3c784210e16) (w 0x10ac7358445013e 0x39c072809d15a2 0x61c0c28b8d00d2 0x201c4ef872d000e)) (q (w 0x11c01a83b9106e 0x20bc52086050102 0x81412988a71586 0x5fc10f88a5016a) (w 0x66c01b873713d2 0x225c42789a9027e 0x229c0bd8066803f 0x26a409f819b04a6))) (q (q (w 0x228c411889c80cf 0x17841cd80730996 0x111432780af0742 0xf0c1df889b0f02) (w 0x1cf40dd873102c2 0x1ba4373827904ee 0x26a409f819b0226 0x1edc3908253114e)) (q (w 0x109444d40698772 0x2b42158e6b00e6 0x39c072806915a2 0xd400f80670312) (w 0x213c04080470006 0x1c44b813f0336 0x20dc40387370e42 0x20bc52086050772)))) (q (q (q (w 0x94c45380371586 0x87c45280b5040a 0xe4f489a902fe 0x31bc2158e1f1135) (w 0x1b9c0db88a10b22 0x4fc0cd89e90dd2 0x7e12988a71352 0x6bc45084470b21)) (q (w 0x7c42780031102 0x20bc52086050772 0x66c37486e71586 0xdc12988a7027e) (w 0x87c4528205016a 0xe4f489a902fe 0x213c45084f515dd 0x66c37481ab035e))) (q (q (w 0x26a412988a7027e 0x11e274822e803f 0x228c36186a90cf5 0x9dc39f898d103e) (w 0x39401c87810376 0x24d4099813500ca 0x66c3738309160a 0xdc12988a7027e)) (q (w 0x87c4528205016a 0x225c4f489a902fe 0x1e4278047000e 0x151c2a288a1036e) (w 0x4fc39680030a86 0xe00f88811352 0xc2436286a91245 0x20e436980470cf6)))))))) (q (q (q (q (q (q (q (w 0x229c3738003104e 0x225c05a803704a6 0x6dc00388808007 0x1f5c397813f035e) (w 0x1f2c520860507ce 0x1b9c36984a1040a 0x1f344ef8ac3016a 0x5fc10f88a50006)) (q (w 0x229c01b89e91352 0xd24440400784a6 0x228429a8543113e 0x2b0c1dc852f000e) (w 0x1f3452089df0c0a 0x94c45380030f96 0x229410280b5006e 0x27a44d4817f043e))) (q (q (w 0x1f342a18e628007 0x69c09088a11102 0x22940018869036a 0x229c01b817f043e) (w 0x26a44f4813f04a6 0x9d439e83528007 0x111c327865303e2 0x213a003c1130dce)) (q (w 0xd141a38007187a 0x1f3440389df1586 0x278c00182df0fa2 0x66c1ac40078c36) (w 0x7c71d858e803f 0xc37486e7000e 0x38ec001400793c6 0x11e473a40379142)))) (q (q (q (w 0x1bf439281068073 0x145402781510036 0x1ebc6c48b4d098e 0x1ba42c787cb0f76) (w 0x227416f80390dce 0xbf201cc0030d66 0x6c4087829903b6 0x5b41ac8357001e)) (q (w 0xccc10f821b00be 0x22644f180030662 0x1ab40c140478226 0xe4023889e80cb) (w 0x1c4528647003e 0x163a003c86913c6 0xae4454801f0bce 0x1ba43738037000e))) (q (q (w 0x228408988990006 0x229a003c86913c6 0x1e003803784a6 0x220443489e31531) (w 0xee43094007800e 0x5340b5889f1636 0x194c4528619066a 0x1f443dd880715a2)) (q (w 0x111c0d185910f96 0x225437486e704ea 0x44c44c8253114e 0xa3c14987868073) (w 0x213c0d5835f008f 0x44c44c80030072 0x1a6023835680cf 0x20608988990006))))) (q (q (q (q (w 0x19c04081b906b1 0x19e003811f1142 0x1b44ef8b7f048d 0x1b0c427881f008e) (w 0x3843c3803909ea 0x19c17f83131b7a 0x1b1c37382b91152 0x228408988990006)) (q (w 0x44c54f4007800e 0xcc2003c0070073 0x8f41ad40678572 0xc44189806d8386) (w 0x66c1ac819b0006 0x163c49c893e8103 0x1ac471d80651146 0xc36386e90dce))) (q (q (w 0x94c45380070102 0x126c3ec40079142 0x20bc35f86c10ce2 0x29044988a511002) (w 0x288c2ef86030fe2 0x22a4452861b0dce 0x1b74040c8ab00ca 0x70c10d823f0d4a)) (q (w 0xc4c1298311114e 0x226435886ad1146 0x370a04ec2050226 0x2af444d409f8382) (w 0x1aa435588a3168e 0xfe420186df0d4e 0x19041b2836907fe 0xc45589e90176)))) (q (q (q (w 0xf8c3c684ca814b 0x5b43d7859b0ac2 0x368c67a881d1142 0x404274889b0d8a) (w 0xccc44e8abd0bbe 0x1aa433e86ab1146 0x1b8434586a50a5e 0x99c71a80a50dba)) (q (w 0x27c6af81bd03ee 0x66c1aa88ab17b2 0xc44b80bb114e 0x1ba437389e9027e) (w 0x21a417f81131132 0x274198409f93c6 0x44c44c809f05f2 0x27e3738726813b))) (q (q (w 0x2c8a052c5391101 0x141a053c6e90dce 0x6dc6e840a98b32 0x13a463640b38356) (w 0x35a463486a6816b 0x111c49e40f39b4a 0xb6c07940fd89ea 0x1ba437380fc820f)) (q (w 0x20741758d6681fb 0x177c51186c1013e 0x1a2c45388970dce 0x2ec6d2869d1152) (w 0xd5c1418e330386 0x27a404e80031156 0x1b8460886408243 0x11c423c889f0a9e)))))) (q (q (q (q (q (w 0x228c357889d108a 0xc2407e88a10242 0x229c44b86e90dce 0xa24427813f0336) (w 0x369434e88a90d16 0xa0c71981c30176 0x27400188ab06ae 0x27a40898899043e)) (q (w 0x4842618dda81fb 0x1a2c0cd86e90dce 0x111c10f8e331b4a 0x3f443481b51142) (w 0xd5c144884f027e 0x44c44c80031156 0x27a405d88a7013a 0x2d641b68a9c8243))) (q (q (w 0x1abc44e84e51626 0x96c0cd86e90dce 0x369434e85b90d16 0x87c1418e330386) (w 0x21a40da88a1088e 0xa24427813f01fa 0x226400188ab06ae 0x2ec453809d0226)) (q (w 0x225c09082e913d2 0x195453a86728247 0x48c45185df1446 0x2284223812105c2) (w 0x22a407e8869036a 0x87c6d2868b0d3a 0x229c44b813f0dce 0x38cc0e1826b0176)))) (q (q (q (w 0xd5c144884f0506 0x44c44c80031156 0xf8207ec9e9013a 0x123405841218a42) (w 0x205440386530d9a 0x27a405d88a70dce 0x1abc6f440b184d6 0x19dc2db8af5113e)) (q (w 0xa6c36e86190162 0x62c09086170b52 0x369419a86df027e 0xad445480bb1632) (w 0xa0c71981c30662 0x226400188ab06ae 0x48e4f4809d0226 0x228464586b71819))) (q (q (w 0x16a405886730246 0x62c45481210c2e 0xa6c15a86190a5e 0xcc436e86df1b4a) (w 0x1b9c07e8b19066a 0x66c05d88a70dd2 0x38cc0e1826b027e 0xd5c144884f0506)) (q (w 0x44c44c80031156 0x338a001c9e9013a 0x28c444c40b1804a 0xda05dc0030226) (w 0x12743ec40fd8bbe 0x35a2091c61b176a 0xd5c095c0f30486 0x20bc49f81231156))))) (q (q (q (q (w 0x205441f8807103a 0x22945118673013e 0xc03388a9013a 0xa6c05d81131132) (w 0x3f412988a70072 0x24fc6688e228073 0x186432888051262 0xd5c1358d6906b2)) (q (w 0xc033809d0dce 0x229c05d81131132 0x184205dc0fd04a6 0xd5c07ec2b10486) (w 0x19c2dd85b7013a 0x94c08988990006 0x213a01cc0bb0072 0x2741ab40bb84ea))) (q (q (w 0xc01c825e8247 0x4844b586168073 0xcd434586df0316 0x19c454803901c2) (w 0xd6408988990006 0xabc04e83570256 0x22a401c80e10662 0x44c44c800300ce)) (q (w 0x20201bc0370c8e 0x85410288a701e6 0xdc0898899043e 0xe600186b11146) (w 0xdc41dc84291135 0x1ebc52084cb0c0e 0x4b601b82050dd2 0x227a098c61915b5)))) (q (q (q (w 0x14b209bc7af016a 0x1ab400141518772 0xdc473587de82bb 0x5cc0178aa91136) (w 0x228c50481e5113a 0x6ac19986b10d66 0x7d411482990172 0xd64135823d04b6)) (q (w 0x44c44c86e706ae 0x229c01b8003013a 0x37720b0c1c504a6 0x6bc257417b88e2) (w 0x2aa430681731ad2 0x213c4eb889b0852 0xa0c14988950452 0x94c4538037037e))) (q (q (w 0x228c4f680f702ba 0x2c40a683570d62 0x13a401683590336 0x354007810f10d2) (w 0xbf408988990666 0x2740b086b3113a 0x2cc003417f8006 0x20410f8299036e)) (q (w 0x81408988991156 0x228c12988a7006e 0x3762003c0030d62 0x2284213889b1cd6) (w 0x229c14c81b7017a 0x24fa059c19b04a6 0x288c096868b103a 0x2cc10f88a51b4a))))))) (q (q (q (q (q (q (w 0x21a4274817f000e 0x2c4007802d021e 0xccc1ab835901aa 0x3dc4f688a3113a) (w 0x58417e86b10d66 0x274089889902ba 0x94c45380370006 0x8545ef88b2800f)) (q (w 0xdc196809d0f0e 0x44c44c8003000e 0xae412980388163 0x22640018007055e) (w 0x273449f40398226 0x35a444f80e1016a 0x22a4157860d07ae 0x2c40de82290572))) (q (q (w 0x1f4c45081b510d2 0x1ba4135819b0bbe 0x22544eb889b0dce 0x11c4278253114e) (w 0x334435888a30246 0x226401b800706b2 0x1acc44e809d0226 0x2002059c0390006)) (q (w 0x1c5c3278553026e 0x2cf46e486191476 0x275c44d80b30c1e 0x3c15c88a9065a) (w 0x6f41148895056e 0x6d4434896b0162 0x228c2ef87d31142 0x1acc44e8cd10d62)))) (q (q (q (w 0xc023884f0336 0x94c453812304d6 0x1c1ac86e70dd2 0x2740898899006e) (w 0x49473c40b38072 0x24c435f86c50d22 0x195440688050e46 0x14e460c881c825b)) (q (w 0x22ac070889f127e 0x183444d8d6907ae 0x4b42158dc90872 0x220443480b301f6) (w 0x1f4c45081af036a 0x22740cd8cd10bbe 0x1ac435983591146 0x48c1358047109e))) (q (q (w 0x6f40f480390452 0x22a400780110162 0x1c15c82af056e 0x44c44c86e90dce) (w 0x229c01b8003013a 0x17c199400784a6 0xdc0898899000e 0x3cc04088a28073)) (q (w 0x94c45382050d62 0xae400382190446 0x226401b8003055e 0x30da003c0390226) (w 0x171201bc6ed1062 0x30da01cca230bbe 0x198a023c58f1332 0xa5456f408188aa))))) (q (q (q (q (w 0x2c61418cda813b 0x226a059c16d1725 0x6d41ae412386e2 0x4044a1412d8632) (w 0xbca09bc30909d2 0x36046da415d854e 0x5fe10a8cdc82c3 0x61646c81cf1161)) (q (w 0x18e40c3cdd50cc1 0x83c68589848313 0x16ac47841c98226 0x235c1e188ee83b7) (w 0x384c2c182f083cb 0xa9c1a885ab039e 0x71410282628433 0x78e0e781e2845f))) (q (q (w 0x252211dc6f50e25 0x240443e86f509ea 0x15403742478066 0x252a02ac1990326) (w 0x44c69142538dea 0x9ee115826484f3 0x220215cc009004e 0x15e444d42bb82ae)) (q (w 0xae615c81e68593 0xb4630c83b90c09 0x198a170cd210e81 0x1bbc37542e788b2) (w 0x44c4a242e98226 0xbb610a8a8885d7 0x191217cc20504a1 0x11e468c4301880e)))) (q (q (q (w 0xdc41e18904860b 0x24121a9c4150826 0x95c4c288bb039e 0xf9e30d8e12877f) (w 0x14221f7c28906b5 0xdc420a448d895a 0x1bbc21c882c895f 0x141e3178bf889db)) (q (w 0x99a2c1c1df0bb5 0x14ec3c045d783ae 0x17ae21d86248bc3 0x189629f853b0f1d) (w 0x2c82322c3dd0c2d 0x14fc2f0467b89e2 0x95400b81d28bc3 0xc0c38541d384a2))) (q (q (w 0x58c007467f860e 0x1a960b58b988d33 0x74e381874703a5 0x291a366c4911041) (w 0x1fcc30146fd8112 0x1c9629a85908e47 0x2cf2393cc9b0661 0xf64212473387ae)) (q (w 0xf5c5a14737810a 0x18a639e86288e73 0x285239fcc7d0e81 0x16923a3c9c707ae) (w 0xe9c32e476388ae 0x10dc389478595b6 0x14623c6c8870a86 0x215a2ffc6d70bfe)))))) (q (q (q (q (q (w 0x11244b8479b9592 0x6d458a8a948f47 0xda42a68c228fa3 0x1bbc22387248fbf) (w 0x111c2a187128e4b 0x209e377803311c6 0x27da418c4491629 0x17c46c9483785a6)) (q (w 0x248e0138cd89073 0x167a49ac3ff1629 0x14dc64949398e2e 0x25160e282f09287) (w 0x2646019854f1429 0x26660198e29128d 0x16842d1850308b9 0xcfe19f8702933b))) (q (q (w 0x37824d4c3171689 0xfca4e6c2031b26 0x14dc38949d78de6 0x100c1b549e38226) (w 0xb9a4f3c6611466 0x71c1784a29852e 0x16c42e24a3b860e 0x44c107898294eb)) (q (w 0x642d885c89307 0x1d0c2d645b18fba 0x1a6c36f4a858e06 0x2a7e348870a953b) (w 0x1eb255ec62f0cc1 0x12ac4f347ad836e 0x2b7e26f859e9593 0x37634480dd0a3d)))) (q (q (q (w 0x26a41ad831916c1 0x24d4370451f86b2 0x24d62a785a30b42 0x304a590c9bd0b41) (w 0x2c8e30b8aad00be 0x184a0e9c20f03a5 0x380a5a6c23d0486 0x83c192445f88be)) (q (w 0x273614389cc96db 0x19da5bfc2db0db9 0x2ef46ea4b8d8b56 0x9ac6044b998cc2) (w 0x2fd629786de97bf 0x198a3fec7fd0c59 0x1fa232c5ef08ca 0x181a5fcc7010e3a))) (q (q (w 0x30362d58b2909f6 0x279e5b289e70b49 0x44c4a04c198b46 0x30962f9836a9847) (w 0x2672240c3c30901 0x332c0e1499d8366 0x22443468892985b 0xab63b282ac9123)) (q (w 0x2f3a3b2c21514b1 0x13942c74893843a 0x2fe21580be979f 0x33c262fc08f04cd) (w 0x9ac03981c5049a 0x31e06382ac849b 0x9a2156cb931129 0x396462e4b93811e))))) (q (q (q (q (w 0x150c72b8c5c98d3 0x21825e7cbcf18d2 0x215651f8855086a 0x164c29a843711a9) (w 0x4044344a3f8b1e 0x31a64b6865498bb 0x33724e8c1cf13a1 0x31f615f800d0452)) (q (w 0x2f0a604c5dd1811 0x23d25e1c0630c1a 0x2162646c9150a6a 0x5ca42cc8650a6a) (w 0x14f43c74c9b80b2 0x38fc451453d8a82 0x1b541f68b96997f 0xf9428c4b978da2))) (q (q (w 0x14cc5948713140e 0x2400581728a67 0x336616b81c299a3 0x338e2aa80ed0321) (w 0x29d2685c0eb0325 0xa9c1754a758e86 0x34860e78e609a33 0xcca4bbc9770c09)) (q (w 0x11e433b4d23856a 0x56c3834d29854e 0x186c5a84d5982b2 0x2a1e0ff8a869abf) (w 0x3ca6b3c1cf1c9d 0x38433948339066 0x1e344764d6d854e 0x7046d2478d90ae)))) (q (q (q (w 0x2ee05d88a69ae3 0x35d63ae89871149 0x3616466820f1219 0xa626c4ccc90385) (w 0x2fc26c9c1bf0382 0x33a44274dab8362 0x36ce56888aa99d3 0x30f268bcd171199)) (q (w 0x10d44534db5862a 0x81430c87689b7b 0x36fe4938d448ed3 0x213c44e84e50fa5) (w 0x252a6e1c0bb114e 0x37464278dc9888e 0x374e434819f1101 0x6e26ecc62f18a9))) (q (q (w 0x376e1ac8357052e 0x212a437c4f510dd 0x1644437843709ea 0x13d443f484b8b1e) (w 0x22142a188e090df 0x163c29a8e569bbb 0x150c4474de18b26 0x14d44374de7922a)) (q (w 0x23da6f0cde11096 0x139c44e4de995fa 0x380622886609bf7 0x21a2701c1ab06b9) (w 0x38364278e058346 0x237a70bc3131341 0x234c44288d51b82 0x23d42f388f691ab))))))))) (q (q (q (q (q (q (q (q (w 0x1b522f3c88911f2 0xd7a46fc8ed13fa 0x38660d588f7851e 0x2caa5f8c1ab17e1) (w 0xd045534e1f87ae 0x1afc2ee87ff0cba 0x1ab457e88a8954f 0x2292713c0071c4b)) (q (w 0x6ac5dc4a6f94de 0x1286250850a9c57 0x39ea285c1c11ab9 0x142c2db8d5d8c5e) (w 0x2ab44c04e378d62 0x387272ecb2b155b 0xd6414c80b9017a 0x300c0e183111caa))) (q (q (w 0x1e1c50080f29cc3 0xd640c58dda9cc7 0x70c1888a011bca 0x376e28587870666) (w 0x14ac2968687171d 0xccc2a98c828d0f 0x320e0b5855b1c12 0x28fa734c4351295)) (q (w 0x378442c88f91b1a 0x6ac665484b9096 0x245457e8912947f 0x164c21a8ddc9bc3) (w 0x150c3ba4ddd8b1e 0x24c44a386c51122 0x24fc4464e6d9086 0x39b46f0488d9122)))) (q (q (q (w 0xabc50048918b1e 0x2184431893e9403 0x25045354e6d92a6 0x376e5f18dda94d7) (w 0x29aa643cc871b49 0x24ec4294e798bbe 0x2c2273ec8c9119a 0x1b84353863f094e)) (q (w 0x3644462463f8dbe 0x25043648e309b23 0x10d42ef895d107a 0xc4c51f81c2907b) (w 0x17c452c4e318622 0x2a9a740c1bd052a 0x389c454830b01c2 0x14ec40e882f0d5a))) (q (q (w 0x25244a0842b0a7e 0x1c35888a304a6 0x2a9e27a88991156 0x2a9c0cd8e051bf1) (w 0xd040dd4aa7823e 0x20bc2f08b9f0da6 0xc3418584410a76 0x2bf412989491282)) (q (w 0x389e27a88ab01c2 0x378c2f0826f0375 0x1b242208801061a 0x25244a08a6b0d2e) (w 0x228c2ef895d04a6 0x1c71388a90d52 0x1a5e45384f51156 0x38144278e3106b1))))) (q (q (q (q (w 0x2a9c34b819b1ba6 0x128234bc899023e 0x257440e843b0882 0x177c4a082531292) (w 0x288c6008e128943 0x22641248e37114a 0x136c6f14aa79146 0xc343c081bb04de)) (q (w 0x29ac345868f0d22 0x229c2ef895d0882 0x252429783eb154e 0x200427a869704a6) (w 0x22a459484fb1282 0x1ac445180070d5a 0x305445343eb803e 0x251c0e185df0d16))) (q (q (w 0xbfc188831314d6 0x13d435888a307d6 0x229a1f5c0070d2e 0xabc4278849088e) (w 0xd641ab83330356 0x227c2a1888102d6 0x267c3c489490b26 0x3844ae42af92f6)) (q (w 0x38ec00f82ae8d2f 0x7e45583eb000e 0x7c17f84f51c49 0x1f2a00fc0071156) (w 0x226c21a8593049e 0x1acc0b9889d1cc2 0xcc419982231412 0xa3c14980691cc6)))) (q (q (q (w 0x177c3e9884f188a 0xd640cd835704d6 0x7c3568ddb114e 0x9242bf811f07d6) (w 0x1a671d86b11146 0x1ab46ed8e79114d 0xbfc27a86b11146 0x47c1f5801f00d2)) (q (w 0x7e003857f0492 0xd7a034c2430531 0x25b46a2424f834e 0x9d432a43eb84ea) (w 0x31a26edc5df088e 0x186c6f14c698bbe 0x2186432885f10c2 0x244c4868b6f1a79))) (q (q (w 0x368630d8da09c0b 0x2424482868d1a6d 0x2de269bc9071216 0x38ec4ae4b79834e) (w 0x21a40708b79114e 0x1c35688a9003e 0x1b52712c6b11146 0x22042a1834300ca)) (q (w 0x22ac4a0882f1c4a 0x21a2712c0071132 0x21a25d7c01f175e 0x14bc5534e27803e) (w 0x2ca427d8e3b1292 0x1c71286b10d5a 0x25044008dda954f 0x1ac455388a3114e)))))) (q (q (q (q (q (w 0xc5461e884f19d2 0x2a9e0038baf1c4e 0x1f2c6ee8de71291 0x186c4204baf9282) (w 0x2f3c3c688d29bbb 0x379a3c6c9410f96 0x25244a58e6d088e 0x23b2469c941103a)) (q (w 0x215c4748887104e 0x209e2bf88d309ca 0x183a469c95315a1 0x37940b9862f0a42) (w 0x70c504805f1402 0x34943c383310666 0x379e2158b9c92a7 0xc540038e3b055d))) (q (q (w 0x22ac553801f10d2 0x21a418a8a9919d2 0x16dc4a942af803e 0x38961ab86b1052a) (w 0x228c2ef86b31b85 0x33a471288a70d62 0x1ab46da82af1532 0x7c5538869062a)) (q (w 0x150c72c401f8492 0x111c44742af9cae 0x109c42a484d909a 0x372448a4aa78856) (w 0x1a344ae4db590ca 0x372673e886c9b87 0x233c441868d069d 0x361c089886d11a2)))) (q (q (q (w 0xfdc6bf434f8226 0x1c612280709107 0xc9a122c2450601 0x44c19443018226) (w 0xca6089832a864f 0x1f22192c1130649 0x44c4c2432b8226 0x12be2bd84ae8f93)) (q (w 0x250a2bdc5791b29 0x35c39549438ae2 0x17ae37785ea81af 0x25422bac5750cf5) (w 0x1bcc6f1467b8de2 0x1c962b887248e57 0x1b7a4a8c6f31bb5 0x128c73949858aba))) (q (q (w 0x282606d8a089aff 0x2cd24e8c35113a1 0x1bd449e4b358226 0xefe08983be927b) (w 0x1f4a0f1c35103c5 0x15dc1a947d38dee 0x15de089873e86a7 0xcd22b8c5710f65)) (q (w 0x44c5c341218242 0x1ece37889488e7f 0xaaa2b9c573179d 0x44c0ae42ab8226) (w 0x15d637a857482bb 0x384251dc3511475 0x44c5b645798af2 0x261634d898496db))))) (q (q (q (q (w 0x20b25c3c31119cd 0x35dc0e1482d8dde 0x339e7028906979f 0x2f9a6c3c4471cd9) (w 0x366424a84a506d2 0x23a45b78ae497cf 0x90c4194d9590f6 0x223a6edca011ad2)) (q (w 0x244c47a88e91b82 0x21342238e6e911f 0x21364a4894b12f2 0x214a4bcc1571949) (w 0x1f4a652c8cd1916 0x20fc15547d38bbe 0x29c3e587af0f76 0x233c43688c51b22))) (q (q (w 0x44c46588c31192 0x392a053c57f1c52 0x276c155c6df18c2 0x36460e282fc8f77) (w 0x8a26e0cd931ca9 0xc441ac4de3847a 0x384630d88fc9c0b 0x235c47781e513a9)) (q (w 0x10ac2ee866483cb 0x1f2425785c304d6 0x1ffa4eac07b06e2 0x188431184730542) (w 0x16ac7098c050ce6 0x294437587f30d1a 0x7c45044739086 0x229c4ae825e9c4f)))) (q (q (q (w 0x38c6454800701c2 0x227471dc4e910d1 0x2962718ce311c97 0x22646928a011092) (w 0x1c12488a508e6 0x2bca239c8ab0bba 0xdc444f889b08aa 0x395e2658c6d06da)) (q (w 0x2b60568bdf015d 0x186444f85391081 0x38f46a1865d1c3a 0x49469d80ad00e6) (w 0x11cc72b80fb01fe 0x213c18586b11146 0x1c7c43488ab1102 0x177417f88431396))) (q (q (w 0x250440e86bf03e6 0x38c40708007128e 0x6d444e8e3b1152 0x66c71381af036e) (w 0x48e09188a2815f 0x2ba092c4e910fd 0x29fc1ab40af8d5a 0x181a185cddb15ea)) (q (w 0x22641078b350cde 0x14940a683b90616 0x227c238854f0a52 0x22841248c6d0992) (w 0x1edc4a0881d003e 0x229437587f312f6 0x227a185c0071152 0x19cc23c868b15ea))))))) (q (q (q (q (q (q (w 0x814198829b0cee 0x288c12f44738c06 0x28046b4861908e6 0x11ce45288a90492) (w 0x2ec70089d51135 0x39da337c84f04d6 0x11e45788c0506de 0x1d4384879d0792)) (q (w 0xfa4337825500f6 0x288c6068e130c32 0x227443484e9109e 0x1d744bd87b70f4e) (w 0x1bac3f989590e82 0x229410780071152 0x6bc239889904be 0x294437587f3036e))) (q (q (w 0x3fc07d80071086 0x21a405784e90616 0x227400f88a1036a 0x35a430c872a81f7) (w 0x9246e080bb114e 0xc4c1888bce81ff 0x25b407f425f9c4a 0x92435888a304be)) (q (w 0x22840db81af000e 0x186473d40ff803e 0x1ac44b588a30e56 0x2ec45389411002) (w 0x3ec60180ff1c6e 0x6dc05780070492 0x2be356801f1142 0x372c11f88330fd9)))) (q (q (q (w 0x35aa07dcd69066a 0xd5c58484511a9e 0x1d4c6ed8b490b3e 0x153c0b68af5147a) (w 0x3ec6b481b5035e 0x30a471740fb9402 0x2bd451e86a70b3e 0x34ac37040ff8a9e)) (q (w 0x217a12fc54f0fbe 0xc2e1078d8504ea 0x385c5078e050385 0x16945b2850886df) (w 0x29ac57e87748793 0x38c418a835888e7 0x259c5e8466f815e 0x2c542d2471f8b46))) (q (q (w 0x19bc057836e8f3b 0x16842818bd48cdf 0x20ce05783588fdb 0x4ac31b8dcb1405) (w 0x177c0e9485f9ad2 0x23f434889c30bd2 0x300c4cc86eb14d6 0x70c7148113045a)) (q (w 0x74e48088ff118e 0x8b62d08a3d0dbd 0x26f44db871718e9 0x321a2f4c55d0a9e) (w 0x157435381c31806 0x9ac42f81d3045a 0xbfc189831506b6 0x381416f801f1066))))) (q (q (q (q (w 0x70a00fc0af0cde 0x381400f8a0f1c2e 0x186c395401f815e 0x74e21c84ae815f) (w 0x19be714892714d5 0x20ce47384e910f1 0x19a00fc6ad003d 0x168a033ce0500da)) (q (w 0xa0c44a406d8a9e 0x1cac499893e90bf 0x23f40f288fa90f3 0x217a0f2c8e31202) (w 0x44c44c4933803e 0x25b60ea89f292cf 0x24ce189893306ad 0x29e08980a7118d))) (q (q (w 0x23fc47e882f1769 0x209c4a089031202 0xa240cd8a39000e 0x186c34688789333) (w 0x23fc47e88fb13ab 0x252253fc9031202 0x38a453f80071a8e 0x186c4664af184d6)) (q (w 0x2f3e65288cb11a2 0x66c4cc81a715e1 0x27f44ff83529333 0x223c21a87cb0bce) (w 0x252446a858f1b46 0xadc197814d03ca 0x22c0418087001e 0x66c10a826500e6)))) (q (q (q (w 0x3782041ca3905fe 0x20c053824708e6 0x38a417f819b05be 0xc540dc81c31472) (w 0x242c34689088107 0x368c4318b6f14e2 0x1dd4346880a814f 0x1f3c49e89310d8a)) (q (w 0x21646468aef088e 0x16ac38240a7814e 0x23ec477868d08f2 0x238c48088ff11fa) (w 0x1e246f441e59206 0x6ac0f280a71b6a 0xbfc18a8e290106 0x66c4cc8e5506ae))) (q (q (w 0x20e00f88951266 0x2f3c0b587870665 0x361c45340a78226 0x29c4a0894b103a) (w 0x66c7148a7f0372 0x29e144827f04d6 0xbf410e816d1735 0x1e1c5c38a310666)) (q (w 0x2f3c1ab827f0386 0x7961ab828904d6 0x177c2a1844716a1 0x239444388570c36) (w 0x27f447688e911ce 0xd5c14481e509ca 0x43c17e41e59532 0xcc45c3816d13e2)))))) (q (q (q (q (q (w 0x70c46387870666 0x22541ab827f03ca 0x23ec40080ae821f 0x250448188ff11fa) (w 0x2a640878113104e 0x20c499819b014e 0x22541ab828904d6 0x5ac6b240a7803e)) (q (w 0x361a057c1131b92 0x25044a58de1103a 0xbfc0cd81b9015e 0x5fc65340af9c52) (w 0xd3c18881c3042a 0x2242087c31505fe 0x6ac08789410f96 0xc4417f819b015e))) (q (q (w 0x2be18a8e2906aa 0x231c14d82150661 0x249c2d58113013e 0x23f447d868d15fa) (w 0x70c481890111fe 0x38a418882ff015e 0x24cc04180a7062a 0x20e358801f112a)) (q (w 0x231a04fc21f1405 0x233446488530fa6 0x361c47a40a78226 0x36d44a5881d0a6a) (w 0x38a40cd89411292 0x23fc6e188fa815f 0x29c05789031202 0x231a087c19b1c52)))) (q (q (q (w 0x29c0bfc8c309ca 0x26c444540a78226 0x238c48088ef118e 0x43c54c88271206) (w 0x66c1ab826b014e 0x252c0d38e28821f 0x7960cd88550f1a 0x23fc42d8dbf11ad)) (q (w 0x306c4a0880103ca 0x16dc0cd80a7021e 0xa2404f835704d6 0x3722087c35704fe) (w 0x231a123c11317b2 0xd3a15bc1c31aee 0x91c0d581c31aee 0xc4417f8113056e))) (q (q (w 0x792123c31506aa 0x2be2db80af1836 0x7964818afd1201 0xade7148a391291) (w 0x6ac15b8c1b175d 0x66c12381e5015e 0xc5471482ff0b6e 0x22540418933021e)) (q (w 0xbf2041c6b1003e 0x96c10e817301aa 0x1caa057c3310666 0x43e2d5861b14c2) (w 0x79643b887d10fe 0x23b4475810f11c9 0x21ea087c1e509d2 0x229a0f2c8e909d2))))) (q (q (q (q (w 0x91e45188a90d2e 0x43c1028a3113d5 0x91c41981e504d6 0x29ac239880a821f) (w 0x23942748876856f 0x21f4346887e869f 0x177c36089fd09d2 0xd4e6ca82b7069e)) (q (w 0x2074087835705fe 0x6d444a80071282 0x2752087c01f0106 0x233c46688c909d2) (w 0x232c43688c311a2 0x1cac30d88aa88e7 0x242c1a18d368bcf 0x179c6d089108d2f))) (q (q (w 0x223434b872b12ba 0x49447645e78226 0x20cc1a7872b0c36 0x207441788a70bce) (w 0x11cc08989411002 0x250440e8352824b 0x9ac1ab82ff12ce 0x6d40d7810f024a)) (q (w 0x9fc5ec410f8106 0x91a092c895013e 0x1e6443f42478226 0x237a1a9c86710fa) (w 0x13a447688870686 0x10ac2cf852f06a6 0x2504400882f0caa 0x79426f81130bbe)))) (q (q (q (w 0x79644c8247069e 0x91e44c8113056d 0x250440e81830d81 0x229c123834f0bbe) (w 0x794135835705fe 0x43c09288990226 0x6d40d78933003e 0x1b02041c6b10106)) (q (w 0x35bc0e1410f8fb2 0x70c10a8d6a824b 0xa2c5f189f71caa 0x8fc3588cfc83cb) (w 0x39540e182fb04c6 0x22541458be313ee 0x198a041c083003e 0x33a445042479a6a))) (q (q (w 0xd4e00f8894869f 0x7c44a8af906b1 0xadc6f0401f8106 0x20c00f835a856f) (w 0x20e145835a803f 0x27ac44a4473912a 0x1a5e055864e8bcf 0x214a222c4450f01)) (q (w 0x23b2382c8c715de 0x7a3bac90309ca 0x9d442e401f8d5a 0xe4451478d920e) (w 0x1acc00f4039914e 0x1f4e2238858803f 0x151634a85450da1 0x10fe0dd843f0889)))))))) (q (q (q (q (q (q (w 0x13bc222cb9f0fb1 0x14e43cc44f789ee 0xd4e35983528f33 0xc446f2818b12a5) (w 0x1e1c70283331402 0x2f8c2db850b0386 0x228c003895c904f 0x321c3458e29114e)) (q (w 0x354518821d1736 0xccc1aa8b8705fa 0xa0c13f87870256 0x1b82419c01f06a6) (w 0x97c2a78be91822 0x1d4c41981af015e 0x2e1c35082fd01aa 0x4ac64387870666))) (q (q (w 0xd4c1aa827f0506 0x4946b440af803e 0x2bc1ab8e550626 0xa0c4b640af803e) (w 0x4aa04fcc03013e 0x1acc057835b1c0a 0x27e00f8353013e 0x2f8c1458d7d1cbd)) (q (w 0x2bc356809e815f 0x393a04fc01f06a6 0x240447d88fd124e 0x26f4370412591fe) (w 0x22040ce884e84bf 0x9ac72a483390d2 0x1caa42cc0a70386 0x98a431c26b181e)))) (q (q (q (w 0xa0c0ea88679bbe 0x21b604f896683ab 0x1a3c21fc61f087d 0x2574395830d0caa) (w 0x21d4337885b124e 0x374448088fb11fa 0x229c71486eb100e 0x70c161835704d6)) (q (w 0x66c4368e3303aa 0xd5a186c09f06a6 0xd4c186866f8512 0x14bc4b88594861b) (w 0x163c426842b10aa 0x16564bd899f1296 0x195434781ed087d 0x249c4ae8e790e56))) (q (q (w 0x23fc47d86eb100e 0x240447e812510b6 0xb0c1ab826b0b2a 0x75442187e30386) (w 0x27c1a9801f1c66 0x13943cd88e4824b 0x9ac45084e511d2 0x6c40d3812506ae)) (q (w 0x1bac403819b061a 0x1a2c643412590da 0xd5c4218931127e 0x6d472588a3114e) (w 0x496436801f024a 0x7564538e791145 0x49417f83151c96 0x19bc0dc412590da))))) (q (q (q (q (w 0x1a2c431430d86a6 0x66c6e888fb12ba 0x229c37588071c52 0x259c1868c4506ae) (w 0x300c6cf801f013e 0x1b12186c01f024a 0x2d644988691061e 0x1c142ef84470f9e)) (q (w 0x214c0bf81e904ee 0x233c46688c9118e 0xb7c0898859014e 0x2ab465c8de6814f) (w 0x213442a852f07ae 0x22842db894b1292 0x300c08f80a7034e 0xc340d8801f024a))) (q (q (w 0x8ea0bfc09f0336 0x239442b84470c56 0x201c27584f109ca 0xc3e0cd88a10dd6) (w 0xc5647484e511fd 0x6c4053817f061e 0x27c363830d023e 0x7c60185fb0336)) (q (w 0x186443c409f824a 0x1a2c4318356814f 0x754451893f05fe 0x210c3758931100e) (w 0x392c00f8007114e 0x27e356809f036a 0x70a08fc28306b9 0x38141a989d91c5a)))) (q (q (q (w 0x227a04fc6b3013e 0x2bc1a941258576 0x19a00fc01f013e 0xd6c1ac812b0626) (w 0x159411640679c0a 0xd6c3c186e0813f 0x7a095c5650b46 0x2b1c430401f8d62)) (q (w 0x234c482417f8bbe 0x32e20eac17f1216 0x2e3c65c422d87ae 0x2144c0430d87ae) (w 0xd4e0b48c2e861f 0x109221fc5370ae1 0x19122cac08507b6 0xf5c37d46458442))) (q (q (w 0x1b1630c86048cdf 0x2292382c4791719 0xdaa3cdc89b1602 0x18bc3c2484d946e) (w 0x215e2858d5c8f0b 0x10841b283f915b5 0x112c4264859967e 0x1c3c4486186d2)) (q (w 0x161412384208f13 0xe941d48146848f 0x21de2c2842090db 0xbf40fc8b270cc5) (w 0x21ee06a80db1412 0x221e03080590df5 0x222e45285791135 0x1cda446c2ff1b21)))))) (w 0x2b3c37d473788b2 0x447c3d9011a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491007),(3,63),(14,59485062437019035034756677438475403335),(15,12281970782),(25,1835103),(27,4612203984067756539964),(28,13208958759842963308582),(29,7969898747490334834833),(35,2596457949037431564993809785258016),(42,66498447125093785481150608),(43,111611974123661),(50,16912932981),(51,9335133493863013343392),(52,8855504605810728960144),(53,6383294111765882896523),(54,1139534415481405600),(56,130302598029450),(60,673463562802440916150167601159),(64,1085495068646301872),(65,16174669984),(74,113261375783055),(75,117659959230615),(78,1085497267669557417),(79,9335142496113995808925),(82,85770296336475),(83,8744279170624422346800),(84,995414829023109272),(86,673512227711312025688995889160),(87,1139543212312420527),(88,127005338452137),(89,8080516174183870578843),(90,12618090910408098652182),(91,788221204657979531),(93,131951059410991),(95,6493907013966452818001),(99,34456525915544701768908806),(102,534854176828936409132123234440),(107,12550594707),(110,9003105606939358675099),(112,16912392307),(120,15502876697),(121,9335142504363957059756),(125,42041744289245996728374562481704911009),(126,9298240006267967250602),(127,626470808745984729166799863952),(131,76473598085224479904440492),(135,517291678899872040087439672139484333023316),(136,118207768879242),(137,516155),(140,13577312604388663763017),(141,12618009843415447429145),(143,101166815191200),(144,995407130629849244),(145,126457662332999),(146,119857236893723),(149,1139539363685990557),(150,123706870669465),(152,1085493967993765997),(155,38689463542282721310326809),(159,102816552321087),(168,120410617364555),(174,11437499272096421175318),(176,842274846889312426),(184,102265051635847),(189,120406858768467),(191,61149599567608196705190763348494131248),(192,1089971173771354166),(193,16913416309),(194,8486430115490425069607),(195,1139543212715212976),(196,1139543210634838192),(198,121508115734677),(208,12618554794363924963398),(221,222104838832168),(228,32644945066125572801159182),(233,100949475365900790123339790),(234,61149599567608199878102809867583234096),(237,8486484121854260568154),(241,31435871654542306642878486),(242,132503702003887),(260,32340684347767820887670790),(264,1761394),(268,284758853980834193189330411567),(278,1058466873409659027),(279,96768767647783),(285,3579091739247529934880),(290,138554573168781),(291,596756620066342474160625025158),(293,8620303888645783627377463232553007),(294,3288653839),(295,101166882201753),(297,3579091737048506679328),(303,139104060448968),(316,11437499272096421175334),(317,70729023428980979902038154),(341,1139543211641471157),(342,792727003308638254),(343,76169927396920719559073873),(344,9298240006267967209642),(347,5111766455643270326551850632331320),(348,4746653355894328173782950527434919),(349,85768014356507),(356,13825204315),(360,1630433370859986986),(368,38689094494803559316799526),(371,1085495067438088337),(372,1909594969065898043),(373,4722789854223926706202),(374,6899915548466362048683),(380,11142603570144931602470),(384,1414163272303001626),(386,111829918476942290041921591),(389,594281947880267333963476230187),(390,76171182131347190535807123),(391,8671005660219421368459),(394,1080987070233444441),(402,1414163272303001642),(403,1414163272302936090),(404,1414162721943142426),(405,11585118278274758623261),(415,14314948153214964662301),(420,990912328102273181),(422,11585118260682304167978),(423,123155772473377),(425,986399382491603083),(433,216059672625224),(439,16174735520),(463,13208332681419164295238),(477,27506161805062804009533446),(478,120410080764051),(479,747786514375139103323181146126),(480,1693417238075727897),(484,8301998717852187885720),(486,6775141880085588885621298107613254),(496,981896331747737756),(499,109412398870107956040917039),(501,316946806048807612779791245329),(503,11745362065),(505,13872528067961144795192),(514,792729753027223687),(543,2596433184796258281169245700333590),(546,4237642504136466491769222900821201007961079848),(550,116562259992721),(552,8892272009660383592600),(558,123709286916241),(559,132505379938449),(562,1085494517279621265),(569,16174546990),(576,109411771653779054783848495),(577,34457559077345613054541842),(582,1103501220080320664),(592,21270163233633991685530478405805916192),(599,12322888959833724805134),(601,35063091947850996377903154),(609,1761382),(621,139104597278829),(630,309519165923775795572653817873),(635,517290344743221007296047717370555764375577),(637,3416427),(640,1990710),(643,1139543212648169617),(645,139104463233197),(655,132506251952281),(665,316941969976580760890507526170),(670,1837521980522823709),(674,14020102025498287841309),(676,37480131907821365445066780),(681,139102919499930),(687,8302030247448095752349),(696,2596433184796295188168745448374294),(697,7140032164530623563781103084560416),(698,1585320400450560032),(699,4722789854223926640666),(700,12765628834750780792858),(701,12322906976431257542726),(702,14942295097501807198286),(704,13208332681418425950255),(705,8560329705973257461895),(706,132505379938511),(714,1058460275534078091),(728,1010267275124060900622499700743),(729,1013431426757615773),(739,1139544861244530872),(744,128106460790951),(746,15235178663),(747,792729753027199111),(752,1824026575072108616),(755,12081045550),(756,76473192180283217456758944),(757,13577366650333038387277),(758,931039717589260245355782144072),(767,517286689427102108695301729244003095109658),(778,74055672631994578025996458),(786,1837537373954220104),(787,936862533154881671),(788,33853944816841031007174696),(789,7464233777429623068099558614106184),(799,626470808524556242988467388589),(802,1058470171944280203),(813,8892380109248801398926),(823,71032878391039350438740102),(829,14020088509751603503133),(831,224853953536044),(835,623995230898868868974619549850),(841,13651153627726985224245),(843,911162558709718157055353823241),(844,842259452384067718),(850,8670960626971927077021),(866,1630433364417265706),(870,1094495670428459155),(885,233105055793214),(892,213856219643910),(893,8486466158039661658246),(894,1040445877024596103),(895,3416435),(896,218254266155014),(897,213308745809960),(898,111829881547431942942285874),(899,222652312666118),(900,224851335921670),(901,224853617901608),(902,139102985822317),(903,2292177235514390813459393577926673),(904,1914089222441615402),(905,38689205319407381120532512),(906,3547451),(907,123709286916303),(908,216057524879400),(911,599230989209031176004224843936),(912,3514641),(913,1914089222441812010),(914,106390084321065885076029457),(915,1094477525332345000),(916,3318039),(917,1657386792527913008),(918,3514649),(919,3547417),(921,1058466322915647623),(922,3318043),(923,1085487920612253835),(924,8892389113150192607367),(925,3318049),(926,218256548134952),(927,63145348290971402350547985950191345693),(928,237503102304318),(929,3187043),(930,139102986346675),(931,129206979223647),(932,18438258805648117498970122),(934,17531121683048928624328710),(935,3219787),(936,218258695880776),(937,1103514963975757970),(940,166584602312766),(942,3547439),(945,1013428677307007121),(946,623994626214584604382704558251),(947,3318091),(948,4807354490248677042680364276244494),(950,1085491219147604166),(953,3547447),(954,1135030265761988697),(955,16979501149),(956,3416379),(957,96218677321870),(958,3121467),(960,222656742391880),(961,130307833077937),(962,9335137998015282413767),(963,842273747646120104),(964,563003285842886688),(965,2332704912893443004169322554933273),(966,8855473062466562695215),(967,224306009833544),(968,7651115062),(970,16443154592),(971,32039633624114613744893962),(972,14020088509200706527261),(973,70729761082525511001456702),(974,1013424279059169433),(975,100949254004974105169363023),(976,3023183),(977,8486515704233438339277),(978,3481935),(979,3514703),(980,15100813336),(981,3187027),(982,123709823770769),(983,3383639),(984,2842967),(985,37782510954696409776373792),(987,3514711),(989,1139543211574362293),(990,76171219020333936612565192),(992,3514715),(994,1085496717980950733),(995,76171219020333936612573384),(996,11142315338119512449038),(1000,1013430326574809241),(1001,76170370064718250629636177),(1002,1085489020191482032),(1004,63145794036037720617211347521329856569),(1007,8929237562002467578061),(1009,3449191),(1010,2292167329575966641278903319388174),(1011,932341339932188806),(1014,1085491220019675289),(1015,2973999),(1017,3481963),(1018,2974031),(1021,33853944816845430664527916),(1022,37480832969660159670714408),(1023,3874280172425214066732),(1027,3481969),(1028,1053937981860438171),(1029,1089997561312190569),(1031,1032518465439651539981880352866),(1032,1085481323139809415),(1033,9298217479472999424154),(1036,11342651537),(1037,8043622687135694553234),(1040,990912328639144083),(1041,1040449725315760270),(1043,76473487400250937307488430),(1045,116011027546259),(1046,37783101309054662612598832),(1048,1013429227197423769),(1049,85772108693537),(1051,132503299317935),(1052,9335137998015349260457),(1054,2596457948433190029627278106419262),(1055,3383667),(1056,38690238436163497690366014),(1057,230906032537662),(1058,38689906295679433438584857),(1059,316947410474810426097557692478),(1060,16174710961),(1061,58491143521560541045309085747474317344),(1062,9335137995265295384776),(1066,1080977169931051089),(1067,76473487400253688703828142),(1068,72846414743955678869184710),(1071,11879653422),(1072,9335137995264959815880),(1073,13577943183108252508263),(1075,8633913992795529773222),(1078,7416487435122425118868),(1079,1134990677303369817),(1083,1085484072322023622),(1084,4280153591239049674800),(1085,4888630229769055693131983080284294),(1089,128657693171867),(1091,8486466158036507517062),(1093,12766200854575686836250),(1094,824256598410469415),(1095,601708380407928900403772612742),(1097,102816082534539),(1110,986406529451647123),(1113,1053943479552794762),(1147,101166680899729),(1164,8264925050529462878257),(1165,14832836817),(1166,113813011112078),(1167,968358042658816138),(1168,3383655),(1169,1049465169229701263),(1170,255044362110371238002880069646),(1172,1035951069798907993),(1173,783720353071489158),(1174,1058459725644046478),(1175,10201342041),(1176,3449209),(1178,1139534415481012377),(1179,13577312604388730871887),(1180,1013430876934668495),(1181,34155954870293303012827153),(1182,35062427860561294573109280),(1183,1693417239149863000),(1184,227057741840446),(1185,12765583798204147130397),(1186,11437733460926311882802),(1187,4722888952109372784696),(1188,38689205319407381657403424),(1189,38689205319405182097276960),(1190,38689463614354610006196262),(1191,4280153588489935061062),(1192,13577312601639481630737),(1194,131951059804241),(1195,3099395317540793450536),(1196,3481959),(1197,316947410622438425180156444710),(1198,4280153588489666625598),(1199,1058466873409683663),(1200,129205167079599),(1201,131957033410728),(1202,1860046026913169450),(1204,977397681265098894),(1205,1859767),(1207,1589841044991311928),(1208,8486488679886492393677),(1209,1058448728514674830),(1210,91277699689437103546294314),(1211,13356284967165677625418),(1212,316941969865886788397945847837),(1213,235304079048766),(1214,114363101405199),(1215,129204092354606),(1216,8671005660219421343883),(1217,38689574254271261716135983),(1218,139104530211029),(1219,11142671185715952746510),(1220,1094477525801844870),(1221,38689795678274732215959600),(1222,37783101309059610951745584),(1223,72846340956976084891861126),(1224,139103053725791),(1225,1139543212648366288),(1226,1139543212648317130),(1227,12416549017),(1229,1085491219751624864),(1230,123709823328401),(1231,3514721),(1232,132503500562592),(1233,1085491219751575712),(1234,3449143),(1235,14630510679),(1236,15100977305),(1237,1085497268072218825),(1238,102814874558598),(1239,316941969902793790644325449754),(1241,106393736843944824777867296),(1242,1013431426891784399),(1243,1139534415280070816),(1244,1040449725382910154),(1245,1139534414675706009),(1246,139103322218696),(1247,139102986281120),(1248,1139531116141191322),(1249,3481903),(1250,17833685210871661313736710),(1251,14362984543),(1252,3383607),(1253,3449175),(1254,9335137971074227364009),(1255,963870386218524806),(1256,38689426680315922522431502),(1257,15975159617400802164750),(1259,1693417239149862968),(1260,11745468576),(1261,139103053766856),(1262,2892119),(1263,3416445),(1264,98967926202540),(1265,316941969976580762539573641245),(1266,213310893555784),(1267,8892344074954157195424),(1268,12215238719),(1269,12081045679),(1270,102816686686381),(1271,842269349062525062),(1273,1058448728581857446),(1274,1062978718233223343),(1275,16174743727),(1276,132506722107567),(1277,94904920018759747295854618),(1278,1135040161366581334),(1280,1053945129424298158),(1282,1139543211977187537),(1283,3416411),(1284,69520023853914703256576147),(1285,968388282987126926),(1286,1835137),(1287,16174653600),(1288,7674777888649368436870),(1289,64685131804301781553561614),(1290,14631485535),(1291,990912328639307915),(1292,8892344067255361183910),(1293,1612350795918393382),(1294,1612420614906757158),(1295,264948790594866604011866636302),(1296,128650578813027),(1297,133056611278947),(1298,91277699838055891182370830),(1299,936862532081139847),(1300,132506722099345),(1301,1085497268004847784),(1302,100067370705048),(1303,16107962497),(1305,132505715417264),(1306,13355924648408021327914),(1308,1135030266030686301),(1309,1396146124410445865),(1310,134706416525492),(1311,11611119761),(1312,3383659),(1313,37783175123059703584325706),(1314,309519165923816336767138267192),(1315,1040445877024571527),(1316,101717040799896),(1317,972895730300797011),(1318,1089973926376145066),(1319,186372858675272),(1320,3449203),(1321,3023211),(1322,13392912720395093475376),(1323,316950433158366410535554383914),(1324,9298244509318241452204),(1325,76171219020309195453202601),(1326,284757342233196325944452268058),(1327,76171219020333934464827560),(1329,594278926635913260167079264398),(1330,8486484158686758821927),(1331,1666400589322010674),(1332,1035945026109628550),(1333,4722834908913844338744),(1334,113809252556943),(1335,131957099831405),(1337,12550750259),(1338,117581244339748101895807014),(1339,79172488314896),(1340,123709890977992),(1341,91277847263391892178780174),(1342,7933032307878446350474),(1344,7651246166),(1345,102816753819802),(1346,3911169165217732329512),(1347,128105185681579),(1348,101716906614956),(1349,153521491862228812826698629134),(1350,1135020363647705166),(1351,100067639034008),(1352,1918659564040838266886),(1353,35063091988392191936053318),(1354,1013430327178813600),(1355,1085491220020134095),(1356,12349317273),(1357,8633913992245169733770),(1358,139104530170069),(1359,1842036576742637608),(1360,129207784136843),(1361,93469629595694),(1362,10201014327),(1363,8855328947281171587153),(1364,1058466322848465038),(1365,981870491076845706),(1367,37783175041983912222326839),(1368,13577871088677286715472),(1369,13872460506818700574776),(1370,1139543212648317098),(1371,139104597319837),(1372,7933045819780329840787),(1373,13872419970023470596121),(1374,1139543212648169648),(1375,1058448728581857422),(1376,16980344949),(1377,14020088508102268911676),(1378,139104060448987),(1380,1085489020795486384),(1381,1139544862318485724),(1382,1139531116342493384),(1383,1094495120404332698),(1384,13577366650333239574576),(1385,1013431426891849928),(1386,121510599164104),(1387,968388282987135177),(1388,132506252378321),(1389,1085497268005109960),(1390,123709622509772),(1391,123709823778905),(1392,995414828620832910),(1393,123709555318944),(1394,13872528067959399579673),(1395,96217066512527),(1396,123709823721632),(1397,139104060383445),(1398,977398780709625990),(1399,106389641527148872540094481),(1401,1058466322915647686),(1402,139104597319899),(1403,120410617782426),(1405,123709823754385),(1406,4612203984067488104504),(1407,38689094629935189986885658),(1408,38689574245281106435366974),(1409,4612122917624525439038),(1410,84628054184646193696653329),(1411,1859799),(1412,8634067138824709456076),(1413,8855450584058294812829),(1414,1135037413930541228),(1415,132506990739625),(1416,13356005721448725102666),(1417,316941969755201819257287737366),(1418,123709622419609),(1419,9298244509318241820880),(1420,134702725243050),(1421,12765709902292852490266),(1422,114363102093451),(1423,1139539913509298381),(1424,1139534415280013472),(1425,8670987648569691422859),(1426,101166412464273),(1427,1035925232752582790),(1428,228707009282110),(1429,8670987639222433071242),(1430,316950432568012044583183843357),(1431,70730683825120790760251596),(1432,139103322103961),(1433,76171182131347190535807180),(1434,4722789853673566847002),(1435,38689094494807957900247062),(1436,38689094607401247119392793),(1437,13577744960948678787176),(1438,114363102478471),(1439,8634058125577939419334),(1440,11812470841),(1441,1085491219147604103),(1442,15101001881),(1443,8486466158589753508040),(1444,130307229155533),(1445,1612350795918622790),(1446,129206173704365),(1447,101716839465128),(1448,37783212016548400826384464),(1449,8671005660219488985293),(1450,1058469622188753101),(1451,977399330599723210),(1453,599229175598864247485581377675),(1454,8707921672962785788108),(1455,1139544312227045589),(1456,132503232192680),(1457,1085497268139098280),(1458,123709354016928),(1459,8670983144970466771151),(1460,9298244509318241714380),(1461,98416425255046),(1462,11585037196439035723823),(1463,1135040163111411824),(1464,3911169165215450349574),(1465,4206317070394803175430),(1466,123708816728209),(1467,132503567597721),(1468,16174522521),(1469,990912328639324365),(1470,1310769),(1471,139104060121269),(1472,1310777),(1473,69521130771167260804972683),(1474,4746653365566915466453483746058440),(1476,134702590992556),(1477,139102986543277),(1479,9298240006267967611082),(1480,12322934001327489499150),(1481,932341341542989959),(1482,76473450479738995181469900),(1483,63140926257732844179407098236942032968),(1484,139104396083376),(1486,936862535503724682),(1487,37783101318056363772248104),(1488,15200837754806436823120),(1489,1666430276203339874),(1490,309517956997911143298609086504),(1491,37783101309060161110409278),(1492,111225787599529900205940815),(1493,120960977616971),(1494,120960976576587),(1496,1062978719844114637),(1497,1139543212648308955),(1498,14020088509202183315548),(1499,1085497266998477000),(1500,16174547089),(1501,132506990485703),(1502,132506990485680),(1503,132506722107537),(1504,12322848430735546228806),(1505,130305953980587),(1506,6937420966373282454330931436748870),(1507,1630361895557636173),(1508,1058466873409495179),(1509,995415927796752562),(1510,1139543212648243401),(1512,8929215044004330766538),(1513,8929282601297611768013),(1514,1085491220020101280),(1515,76171219020326789786992841),(1516,129205167063215),(1517,14161502355),(1518,1040445326933483655),(1520,1085491220020125856),(1521,16174735529),(1522,9298244509318174744777),(1523,599233709255209296722970951818),(1524,599233709292125307270466224332),(1525,626470808782878213465190285513),(1526,106391412666798571898282078),(1527,121510733349021),(1528,132503500464273),(1529,55497418992198156086805039802011418694),(1530,16980541533),(1531,309517654397566396361548759069),(1532,2877773149089082458118),(1533,132503433543852),(1534,1085496717980852429),(1535,8892389116998885998797),(1536,16980344941),(1537,139104463184045),(1538,38689906390261073732845630),(1539,9335137998015416770772),(1540,132502963167313),(1541,132502963200081),(1544,130306826453197),(1545,986402131404865678),(1546,139104597450925),(1547,114363101438023),(1548,1085491219214500000),(1549,623994928667413969166757707983),(1550,599234011523580212577161568458),(1551,8486479672687237652682),(1552,1058466323519676623),(1553,227057741840443),(1554,1085495617529675945),(1555,139104597401773),(1556,1103511116020621519),(1557,8929215044004330725581),(1558,98967322099857),(1560,1139539913442230472),(1561,1058470171206344843),(1562,1040445877025063113),(1563,1711436585595797564),(1564,139104395952301),(1565,8265136760399987286172),(1566,12349284497),(1567,1612345298024587305),(1568,113643749932732747138621479),(1569,767558189680284468151704805398),(1571,121510599155912),(1572,1094495119531794579),(1573,9298244509318241714379),(1574,1085485721589465289),(1575,1139543212648243404),(1576,70730204196260227071967433),(1577,623994626214575608730402488462),(1578,132506990731433),(1579,1094477525197996179),(1580,623994626214575612029004538056),(1581,34156139369260888915304480),(1582,83568722632727),(1583,932341891634348167),(1584,139104395952333),(1585,1139543212782157992),(1586,100067437764751),(1587,130306356682952),(1588,38689795655751235984146480),(1589,936862535436583047),(1590,12618090910408166268950),(1591,12987016787981905813536),(1592,1094477524124123270),(1593,329429557023886424276479991291152797139087),(1595,9335137988668561154249),(1596,139104530170037),(1597,139104530301109),(1598,599233708074473546525510582444),(1599,15975159621799385546774),(1600,8892375600151817486536),(1601,9335142492817742848157),(1602,9335137992516986142927),(1603,1139544862251368625),(1604,1507377),(1605,279807093454717274161278091281),(1607,4612213001713512677416),(1608,12147990681),(1609,104575551798932480008347677),(1610,1058448728716075162),(1611,4612122917623182917657),(1612,114852675792881974466011165),(1613,981870491076804751),(1614,123709890822301),(1615,1013428677374443677),(1616,139104060448981),(1617,120409073991837),(1620,129205167055002),(1621,72846451542859436610936974),(1622,1085463729074946190),(1623,932356186829086859),(1624,981904030141407378),(1625,8486322025257252274310),(1626,896312544523829383),(1627,73148683047312037668110543),(1628,120960977551507),(1629,120411087610010),(1630,73753109108664451860971698),(1631,933990),(1632,70730204160228680669446282),(1633,68010194898114104391893144),(1634,133603213615274),(1635,71032730812578761746538634),(1636,12148015257),(1637,11611144337),(1638,133603213394067),(1639,932341891634348177),(1640,119857237680263),(1641,109413622153383),(1642,990879889489027212),(1643,139102986313901),(1644,134702188298408),(1645,1040428282691272873),(1646,12550750355),(1647,1040448076048335047),(1648,16443400372),(1649,66196547657538609962229900),(1650,132506990543023),(1651,916151800327122249307646722098),(1652,85771571437601),(1653,85770296074299),(1654,9335092956520846581959),(1655,623994626214575613678271955147),(1656,96768164479022),(1657,13688060625574446301264),(1658,113811198722191),(1659,1085481323207401670),(1660,1103514961828012178),(1661,2596428236058895349062786290679850),(1663,15975159617400802197518),(1664,579425458483194356600140841094),(1665,114852675792886373519163437),(1666,14056995508698240311352),(1667,102816082509963),(1668,69521536640073127620591777),(1669,8117382631936224346265),(1670,267427389981714203185978359822),(1671,1612398074918617126),(1672,1058470171944542378),(1673,1666447868322136114),(1674,13651113095330943262802),(1675,8855274904080005603375),(1676,38689869402176441069002778),(1677,129206173147179),(1678,129204025663563),(1679,1878064824006098994),(1680,108202698242195238399959087),(1681,133603213615258),(1682,16174743725),(1683,1715941834557816888),(1684,111829881506892948957519927),(1686,1089992620221554834),(1687,8486511180284925698087),(1688,9335146996416699236506),(1689,9298244509316563935374),(1690,1049465171377447046),(1692,1035947225669755014),(1693,15717511525130361974661126),(1694,13651113095330943262770),(1695,129207784546474),(1696,79170139185167),(1697,113259361722383),(1698,111225898279992691517685777),(1699,138553095626845),(1700,871548477895258300936769241117),(1701,1085496717980573866),(1702,13577366650333306880080),(1703,1080994218401956011),(1704,1058442130840731787),(1705,16980475997),(1706,16979435613),(1707,10805714972),(1708,1824007880823758854),(1709,102816149790890),(1710,76473450479738993033724076),(1711,37783212016547851070570576),(1712,133055739748507),(1713,842272098110234792),(1715,108203104088588605979025455),(1716,139104463192244),(1718,13651725584879661310007),(1720,1139544862251368629),(1721,316947712484917913868309037088),(1722,15975934312411535114254),(1724,101716571013289),(1725,995415378779332754),(1727,8855450582408893153424),(1728,102816753819818),(1729,1135026963334570077),(1732,94569275588761),(1733,702645111263797276),(1734,981868288160776281),(1735,1085495068646342832),(1737,1080963428250927248),(1739,1013422626838913172),(1740,8634062630277010899082),(1741,596755108650700936755635683501),(1742,8929066406522781909138),(1746,1139544862251368620),(1747,76473561182699992212930731),(1748,9335133468024087371936),(1749,132503500431505),(1750,1058470170803527855),(1751,73753441168072177142382770),(1752,73148572393866443120623782),(1753,13577938607485915627568),(1755,1135028616763613340),(1756,96768768532615),(1757,9298172442926029996188),(1758,131947905556559),(1760,1080964528030990480),(1762,835670),(1763,623994626140594960057253593254),(1765,130304208887976),(1766,123152886276113),(1767,132503232192687),(1769,85772108308513),(1770,139104060317896),(1771,130304678682797),(1772,1139543212648358057),(1774,316950433269073898224575283262),(1777,1053939631262097546),(1778,139104396075228),(1781,132506990485677),(1782,38689574240771459292577806),(1783,914332989407846546),(1784,1892438),(1785,15502942297),(1786,1085491220020134100),(1787,139104597450987),(1788,16174546960),(1789,117654254460953),(1790,2810159),(1791,16174743598),(1792,72846488427326089379152024),(1793,101166882201745),(1794,12282405024),(1795,119853948723275),(1796,990912328639144093),(1797,1099002567986659442),(1798,83572548182049),(1799,131957033476264),(1800,8634085101539662078048),(1801,13355929156955920621615),(1802,1058466322579603590),(1804,101166680875153),(1805,25390246351217788077613065),(1806,1058466322915647630),(1807,71032730817082911062605962),(1808,16913268865),(1809,1499222),(1812,123159664853081),(1813,16174522513),(1817,12349464749),(1818,96768768655499),(1819,76473487400253686019449006),(1820,1085491218744606873),(1821,10201276503),(1822,1085491219280551951),(1823,1892466),(1824,128104850071694),(1825,8634058125027780444298),(1826,15100813328),(1827,8302025744398761451680),(1828,1013428127618662560),(1829,14362542169),(1830,1013431426891849943),(1831,13208386729564038815782),(1832,1058466322848104590),(1833,34156176276252687316975656),(1834,12282405040),(1837,8744810635517526139046),(1838,581901340037648775830119596206),(1842,10805313552),(1843,69521130766643865874161798),(1844,316946805790553200696800821280),(1845,88518270001231),(1848,1441849),(1850,1499250),(1852,38689795655751236521017400),(1855,8265069165717538734161),(1856,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2952448c4890e2d 0xf9e37283e70c36 0x22aa164c2c9113d 0x1a2c05348c387ce) (w 0x230a053c6df0dc2 0x136c39548c38176 0x14a405d8dc119c2 0x29044c888010f5a)) (q (w 0xee452186071156 0x22544e380331826 0x22a435888a30b56 0x230a466c8a70d5a) (w 0x15440d7812b0f5a 0x229c2ef88cd02e2 0x16ac44a8899041e 0x229445486b11146))) (q (q (w 0x13a4004896b1c3e 0x1ab43ef87d110d2 0x32ea461c9c70066 0x26440d78a9702e2) (w 0x20443de884d0792 0x271c0198b4308aa 0x4ae0d7812a919b 0x1f4446688c31139)) (q (w 0x1f7c4b58e1f0d62 0x244e380330d5a 0x22ac4c880a69187 0x229c05d85df07ce) (w 0x39c455d43e79132 0x9ac49886630bba 0xee43038a1f0fe2 0x13a41f38b4308aa)))) (q (q (q (w 0x228c434820f0b56 0x225435888991152 0x1f44461808900e6 0x271c01986ad0fbe) (w 0x15440d785a28113 0x2294044889c87cf 0x25ac4e380091c3e 0x230e6148af48113)) (q (w 0x38745a187171836 0x7740478a9b07ae 0xcc4b586ad0112 0x19a044c9c70012) (w 0x2a4a033c03301f6 0x1afc07dc4b9097a 0x38430d824b104a 0x22a451180671156))) (q (q (w 0x177c44a88a50dca 0x19e45386b11146 0x22225cc0fb10f1 0x19e44e86ad00ce) (w 0x70c69282911b35 0x1f1c62585f31402 0x19c5a18455104e 0x1ac43d186ad0112)) (q (w 0x1b82033c033138e 0x288c25c44bd9322 0x22a4032861b0bbe 0x1ac435688a71146) (w 0x16ac2ef8a568973 0x12e43c888e511d2 0x1b946a784bd1156 0x1ac43d188a505be))))) (q (q (q (q (w 0x9ac5c982050066 0x19c04781dd04ce 0x1eec0e144b9938e 0x204414387c7097b) (w 0x99c10a84b908aa 0x19c0ee808f1726 0x271c01986b10f46 0x2bd459940678112)) (q (w 0x112438b8c2912d6 0x19c1eb8b43167a 0xca033c033138e 0xbb4134408995ba) (w 0x1c5c59e41dd84ce 0x1acc03342ed8066 0x223a033c6b3142a 0x17421344b9910e))) (q (q (w 0x1e464de859e80bb 0x228c4548a43114d 0x21e652188ea904f 0x22ac44e84e9104d) (w 0x14a41dc854f10d2 0x35406c810b0a5a 0x3c50a86ad0066 0x3452085c8a500ce)) (q (w 0x253c40e84c1107e 0x384260c0fb127e 0x223e2ef88a91446 0x21a405d84e9014d) (w 0x1f7c3e887ad113a 0x229c50a8033138e 0x24fa053c991112a 0x19412580fb104a)))) (q (q (q (w 0x22742ef88a91446 0x225405388ab0c36 0x228c45388a50d5a 0x2aec4468038814f) (w 0x14a440f87e101be 0xe635688a9101e 0x9fc07dc2fb1cb5 0x5b437086411c66)) (q (w 0x1f7c3e888690072 0x229450a8033138e 0x288c4c888a70bbe 0x42c05386ad1146) (w 0xe644e8067001e 0x22a451180650981 0x20bc08740658bbe 0x1fc452089311002))) (q (q (w 0x1b945218b1109de 0x29e2d5861b0bbe 0x20bc1b689211695 0x14bc4da8bb50842) (w 0x42e2d580331972 0xee405387d110e1 0x19447589fd0216 0x1f7c45280391156)) (q (w 0x285401986ad138e 0x19c00788a71146 0x306c4c88cb88073 0x19c007803907ae) (w 0x271c50a86ad0b6e 0x1963a986de8073 0x42e006816f16b5 0x1252087c88f1149)))))) (q (q (q (q (q (w 0xcc296852b0a96 0x341ec88870497 0x19c01c86ad142a 0x70431f4039938e) (w 0xcc2a786e10c82 0x17d401f83b68983 0x29045118b1089df 0x1b9430d864f1002)) (q (w 0x1f862388d148c7f 0xee44008525107e 0x177c346863f0c9e 0x22a4452861b0dca) (w 0xe635980388c7f 0x209460f88071675 0x137c521893f0772 0x1fc62ef861b0dca))) (q (q (w 0x193a407c20f1131 0x21c6372860114a6 0x1b9430d8cf31a29 0x70451e8af4911b) (w 0x223c65b8640911f 0xcc3ef854f0dc2 0xda41fc8bd0919b 0x2c74356824a919f)) (q (w 0x1154033800f07b2 0x92e50a80390066 0x17dc65d820310f5 0x2e41738a33109a) (w 0x34e405784271422 0x19c2a78a970b46 0x285401c803308aa 0x1d1c67740af8496)))) (q (q (q (w 0xcc22a89711a12 0x1d1c5eb42e7942a 0x266c2d18c1f15a6 0x2854019845512e2) (w 0x34cc0db809090f7 0xb9c54b854b06d6 0xcc22a897110f6 0x2e46c748d3942a)) (q (w 0x19bc57980911a6a 0x3422a806711a6 0xb9c54b854b0496 0x285401c80af10f6) (w 0x3ec700424b8066 0x1f440f2828b13ee 0x2a5c2a8845512e2 0x2854057887b05ce))) (q (q (w 0x3ee12580330072 0x185c69a825d1b1d 0x3ec3a3866f15e6 0x2a5c2a5824b12d6) (w 0x19c057887b05ce 0x285401c803308aa 0x13e427e884c8073 0x100c3e3406788aa)) (q (w 0x2be42c837d15b6 0x312a01cc6b30071 0x307c1eb87bd0762 0x1acc01c89c681f7) (w 0x2c7429540398d62 0x123c41041e587b2 0x19be67588988497 0x21ee58483dd0a49))))) (q (q (q (q (w 0x234e56e83ff0dc1 0x21a246ac4870e2d 0xe444b48df962a 0x21a41848a4491c7) (w 0x11c43de852491cb 0x1b0c40e883f1a2a 0x1b9463088ab0d1a 0xc2456e84fd09be)) (q (w 0xcc2cf84ff10d2 0x22a445288e3138e 0x87c44a48e79146 0x23b65bd8b0891d3) (w 0xcc3708b490981 0x23d618487a88983 0x290a480c8e30066 0x137c26888a71756))) (q (q (w 0x22a4019859f11ce 0x22944e386af1146 0x121c56c88a691cf 0x239c21588ed0c7e) (w 0x271c35788a30066 0x1b842688c108c7f 0x1302473c03315ba 0x167c476848715b2)) (q (w 0xcc31f88ab11ce 0x13445aa44c1938e 0x35426e463f95ba 0x239e4e38391001e) (w 0xc74476c1af02e1 0x1e9420849278066 0x1ba4178889b0ede 0x24041b68a7311c6)))) (q (q (q (w 0xd142a387fe8823 0x1b44360826d1102 0x277c40e82570da6 0x1dbc3b589c91386) (w 0x104426e80f705ea 0x2cc44a8e3d039e 0x1b9430c86590c1a 0x10ac47189c70dd2)) (q (w 0x119c42783b91202 0x10460198ad90932 0xa7c0568d3b1101 0x49c2ee85e501f2) (w 0x1b0417a82f110d2 0x269439081b50d86 0x28943ab875b1262 0x87c44a8e3d039e))) (q (q (w 0x38242088611040a 0x239c00889271132 0x1b942308467109e 0x167c45188e30dd2) (w 0x1a342d089010336 0x2d5443d85250a52 0x9d472240ad8066 0x27ec44c821f112a)) (q (w 0x195430c8611040a 0x209438a88070c9e 0x229c2ef86c11052 0x1b94294814d015a) (w 0x167c21588a311c6 0x1a3401985a11202 0x3e64748610815b 0xa9c30c82751132))))))) (q (q (q (q (q (q (w 0x201c533864f0caa 0x1b0440e8825107e 0x1174453884f0bbe 0x2b4238848715b2) (w 0x238c4e386e50d1a 0x24042cf842b1146 0x193a056c0330b42 0x2b0436041279802)) (q (w 0x1b94208c8051262 0x229c2ef81270bcb 0x10ac45186e51bca 0x22ac2d089010b3e) (w 0x1abc019863f015a 0x13044e38b071152 0x1046208864e815b 0x2aba260c3cf15b9))) (q (q (w 0xe444b803311ea 0x1d6e26080328c7f 0x1d6c29284cf0841 0x133e019859f015a) (w 0x15f23adc8ed0065 0xb0c10481bb08fa 0xa6c15f8a671476 0x181410282310662)) (q (w 0xcc2bf86e50da6 0x2e8a118c68d0072 0x95445983310bfa 0x1864330826b06aa) (w 0x290441f89df0462 0x207440f875d0ee6 0x1b9434686bf1052 0x23c44a88a90dd2)))) (q (q (q (w 0x2da452385dd00e6 0x137c471840905ce 0x3c00888a51156 0x277c118887c85cf) (w 0xc243b98a41107e 0x262c40688011006 0x176c05d85dd0ca2 0xe340478027112a)) (q (w 0x10243728a470dfa 0x186c00885b911c6 0x21e2118c8a5114e 0x229c11888a3021e) (w 0x1434007875b05ce 0x22ac3ef8b1509be 0xcc2d184cf114a 0xee429480ad142e))) (q (q (w 0x18fc45442318a4a 0x8c2173c89d1132 0x22ac2d182e71042 0x1252118c4cf0066) (w 0xb9c11884a317b6 0x133c45580330b46 0x2b43a38c1c8463 0x17bc2f884bc8afb)) (q (w 0x291c1c680270bb6 0x223c2dc80390d6a 0xcc2be8231119a 0x12ca25ec0ad099e) (w 0x21a415383091582 0x208444e88991152 0x2c5447184bd001e 0x1f7c2be823103ca))))) (q (q (q (q (w 0x12ce05684cf0066 0x28cc2138c651b61 0x128c28483b1074a 0x16e411888cd0966) (w 0x1f7c01c8b150afa 0x167c01980ad099e 0x29c45c42318066 0x230445f886b0302)) (q (w 0x29e01c88bd1176 0x60630d85ab10e1 0x229c45185df114a 0x12ce01984550856) (w 0x99c102826b19f5 0x177c387889504d2 0x21fc48a88650b56 0x1b9425989111216))) (q (q (w 0xcc22b84550856 0x200410289648967 0x186c44a864f04d2 0x202c48789170e1e) (w 0x244c4848a7710fa 0x45401580a70966 0x115421580390dca 0x247c07b803308ae)) (q (w 0x106c20c84dd01aa 0x285c29485250772 0x1abc2248089096e 0x235405680330462) (w 0x29e05680330462 0x8c405388d512bd 0x1902053c033015a 0x12ce3708783145a)))) (q (q (q (w 0x2d9c50b8039123e 0x137406a844908aa 0x14a446985250832 0x8c40538717090e) (w 0x2aba053c0ad0066 0x226445488690612 0x1b0a06ac8e3113a 0x1b9440289311702)) (q (w 0x17742c18894897b 0x1b94568864f0176 0x12f4267c8a70c36 0x1fc447544bd89be) (w 0x3c25e88a3021e 0x149420c80d51042 0x2c542ce84a3142e 0x229c22484570856))) (q (q (w 0xcc118871708aa 0x16e40c188ab015a 0x12d206ac0a7114a 0xcc415f8b1905aa) (w 0x20045208605040a 0xee420c800f099e 0xe450b85251042 0x16e438b84570856)) (q (w 0x115445388a50c36 0x12f605680330462 0xe3420c810b001d 0x160e1ec810a8afb) (w 0x258c19881bf057d 0x2ec12a85db040a 0x10a444a8073004e 0x115c01c86e917ba)))))) (q (q (q (q (q (w 0x25da2cec03308aa 0x29042ce83b90a46 0x133c40688010eba 0x12f4245857d001e) (w 0x16e438b84570856 0x115445388a50c36 0x29c2c180330462 0x2eb4446448b815a)) (q (w 0x43c2ef88eb0302 0x8c422a88a70856 0x60c45580ad0066 0x1682087c0a7114a) (w 0x228c06a848b05ce 0x29c4558033021e 0x95468d865281ab 0x205c40a875d100e))) (q (q (w 0x22a2087c6e90dca 0x225405d810f0ce2 0x3c5548073011e 0x16841738bc90afa) (w 0x115445384570856 0xcc11887171842 0x11c405387471972 0x16dc2d480ad12be)) (q (w 0x11540c180d51836 0x22ac05680330462 0x2cc425940a7814e 0x115405384490072) (w 0x35605680330462 0x1c5c06a8c290dbd 0xcc05380ad0462 0x1440e78748814f)))) (q (q (q (w 0xa7c2e486d30c02 0x186461f8603054e 0x2b6c2d58d3d06da 0x277c35788a310b2) (w 0x207c4908a41107e 0x21a418486c3103a 0x2a5c26f84ff09fa 0xb2450a80330dca)) (q (w 0x2294454868d11c6 0x305c4a740ad814e 0x229c34682c9104e 0x35645488a30b56) (w 0x352087c39912ad 0xcc05686af15be 0x2b605388a5142a 0x24c42e28c411a79))) (q (q (w 0x20044028921107e 0x228c2ef85ab0c9e 0x115445386af0c36 0x1b9445280ad0856) (w 0x238c1648a150066 0x2b605388a90d1a 0x2b7206ac3d115b9 0x3544dc8adb0c62)) (q (w 0x2d5a0c0ca9709fa 0xb2450a803301aa 0x22ac05680330b3e 0x22450a40d5814e) (w 0x29c3578a148113 0x122e13c88988463 0x184410f8267038a 0x2ec44a860f0836))))) (q (q (q (q (w 0x193c32a861904d6 0x20a44128773100e 0x1b942d089010d82 0x177c2db808911c6) (w 0x115c22482311146 0x22ac34680ad0856 0x35422a88a71152 0x22605382c90066)) (q (w 0x1c62056c0670065 0xa0c3c981c30586 0x19541cb837904fe 0x187c102826304d6) (w 0x10841dc86010c0e 0x73c0e8836d112a 0x17145a58c3f038a 0x20944908a41100e))) (q (q (w 0x229c55985df103a 0x1abc45185ab015a 0x167c2d184df1202 0x22a450a89a70dca) (w 0x22447182c90812 0x2b605388a50066 0x1b044128807024d 0x10ac37286df0d16)) (q (w 0x112456e89b71202 0x1abc45185df0112 0x2b422a88a7142a 0x2b605382c90066) (w 0x35627c84fd1861 0x1042093c0330b3e 0x10ac372860f0c32 0x16dc46989b71202)))) (q (q (q (w 0x229c11888a30bbe 0x224056812708aa 0x29c1648033142a 0x18642f2864e86f3) (w 0x228c2ef86e50db6 0x229c4db89010462 0x10ac01988d308aa 0xb2404480ad024e)) (q (w 0x22521cbc0a7142a 0x22640e7826b157e 0x201c0ae82f50caa 0x20a441280f70ee6) (w 0x1a2c25386c109ba 0xde420d8419072e 0x240411888a30bbe 0x238c45486e90dca))) (q (q (w 0x115445387170856 0x2b409388d3136e 0xb240198089142a 0x29e3558089814e) (w 0xcc056c1b70175 0x79465c8b9c824f 0x317444e4231938e 0x98c0e282f506f3)) (q (w 0x1dcc5208605040a 0x49c414881d112a 0x186c4c68ab304d6 0x24041dc88a7162a) (w 0x8c445180fb0f46 0xcc37486a90b46 0x229447189c70112 0x3ee26f80a71156)))))))) (q (q (q (q (q (q (q (w 0x2c5435488e51145 0x10ac22a8449114e 0x22401984df01f6 0x22ac45288e3138e) (w 0xb5407740fb814e 0x6d425a8cbd019e 0x24c4360868b035e 0x228c2ef864f100a)) (q (w 0x240424485290d52 0x167c2d0842b0e2e 0x186c04480390dca 0x271c07d8a97114e) (w 0x29c45288ab0066 0x226414a872681df 0x229444a82290392 0x1864039828b04d6))) (q (q (w 0x28cc32e896919ae 0x79442683b1074a 0x271c35482310772 0x3bc2cf8089014e) (w 0x2ec3f240fb8066 0x262a093c8a711c6 0x39c72986e50d2e 0xbcc09a8133053a)) (q (w 0x31744408869160a 0x3c366889d1132 0x6bc0938895011e 0x22401986e9109e) (w 0x1cc0cd88e3138e 0x201c41487730e5e 0x177c4808ab3104a 0xe944b481b7114e)))) (q (q (q (w 0x2a741b580fb072a 0x79445187a3162a 0x167c2d184df0d52 0x271c01980ef0112) (w 0x1c5a073c0a7114a 0x271c07380fb930a 0x22401980ef014e 0x257c448823081cf)) (q (w 0x39c05389c70e8e 0x2252053c0890066 0x1aac50a40e79966 0x1692044c089014e) (w 0x3be01980a79202 0x95c093c1b71a85 0x1864672889483cb 0x277c2e286d1039e))) (q (q (w 0x1b0440e881f1242 0x14bc3728b170bba 0x8c645588e30112 0x8c44538d051769) (w 0x1a3435788a30b56 0x153c455852f0dca 0x22a40198089114a 0xcc2a68add01de)) (q (w 0x2b7405340ef8112 0x8c601980890a9a 0x1b4441d875d03c9 0x198c32e826b0c32) (w 0x14bc01986e90dca 0x3dc63f41e58112 0xe9c36084dd1052 0x1b940e781e50bba))))) (q (q (q (q (w 0xcc2d288e30dd2 0xa6c4b08898853b 0x3dc3b982f302ba 0xe9c36084dd1052) (w 0xa7444a89f90bba 0x1a3447186e90dca 0x7944fc8894853b 0x19c436085bd0bba)) (q (w 0x20bc41a883f1262 0x147430786190da2 0x14bc372829d08e2 0x2b742d2854b06d6) (w 0x153c455868d0a9a 0x9620f2c0890066 0xcc37481cf024e 0x87c337412791c6))) (q (q (w 0x18441028127112a 0x277c36a86d10c32 0x1b04414881f0eba 0x228c0f288a70bbe) (w 0x1b943468b070d5e 0x22ac45485510a5e 0x169411880ef0a9e 0xcc044854d15ba)) (q (w 0x6dc4fb809081df 0x79655c800e824f 0x8c60198e4d0111 0x49c524835514bd) (w 0x224019854f0072 0x17cc35785a503ca 0x942a78af31896 0xdf428e84dd084e)))) (q (q (q (w 0xdac62683d90462 0xcc044854b0a9a 0x8041ab412781de 0x80c1ab429d8506) (w 0x13bc141829d076e 0xcc2d281b70122 0xcc2a5854d06d6 0xf6421380250112)) (q (w 0x137401281e50842 0x108428e83d9084e 0x49c2a5836b06fa 0x153411880ef0d5e) (w 0x3be35580890066 0x201c093cb7d0ca9 0x21a418486c1104a 0x14741ee84dd0222))) (q (q (w 0x2d4430d88a5171e 0x1abc451868d0bbe 0xdac45383a3160e 0x22a447188ab15b2) (w 0x15342a7852f0dca 0x165c2cd842b0a96 0x1aac044803301de 0xcc2a8888081df)) (q (w 0x26d405341e58112 0xcc07789c70112 0x2c5455286c2814f 0x8c601986e509be) (w 0xce42ed829b1289 0x2a5436082e70bba 0x18141028231014e 0x20d43b98a411262)))))) (q (q (q (q (q (w 0x186c368883b105e 0x2f941dc8521114e 0x2bcc21085b9114a 0x1b9435a818306fe) (w 0x238c29780390dd2 0x271c4da854f1156 0x2242a5854d06d6 0x2420c1c0ef0066)) (q (w 0x343c210423184ba 0x2c4433983b905c6 0x20bc4908a41107e 0x186c2d586e50da2) (w 0xb8e1318894853b 0xb9e14d837905e5 0x153418488df014d 0x29e47180890066))) (q (q (w 0x78c4a684bf1139 0x3c25c8895039e 0x238c372836d0702 0x152c2a6836b138e) (w 0x29c0c180330112 0x3bc45388a30bbe 0x3264624889883c7 0x22ac29786e503c6)) (q (w 0x79404480330a9e 0xc6c45943398306 0x262415a87d1011e 0x1a2c44c8689066a) (w 0xe437286d11932 0x16d40f288ab0a5e 0x17cc69981830d52 0x1db41ec85210a3a)))) (q (q (q (w 0x26d42a78b17074e 0x2242a5854d06d6 0xe607789c70066 0x1a2c3e882e70d11) (w 0x20d43b989310d82 0x153437486e51076 0x22401988e3138e 0xb9e07780a70306)) (q (w 0x226419982b516c1 0xcc2a788ab0686 0xe5e0c181e50112 0x225415a880f1249) (w 0xa4414583790386 0x229445188e30fa2 0x1a2414d8d3300e6 0x19841cb86d50d16))) (q (q (w 0x17cc29080390c32 0x177417388ab0a5e 0xe9c3b6851d0dca 0xdac4da854f162e) (w 0x271c019854b0a9a 0x1aa42da808901de 0x333444c40398306 0xb9c19c8c990a42)) (q (w 0x14bc37281e30922 0x228c2ef85b503ca 0x229c30d81830d52 0x153c45588a50072) (w 0x22520f1c0890066 0x8141bc808f124a 0xcd43e8829b1312 0x326434588990d12))))) (q (q (q (q (w 0xf6403982e70da2 0x1084213851d0a42 0x229c2ef861b03c6 0x1b9445285b50072) (w 0x22ac471854d0a5e 0x271c04489b50a9e 0x1aa445181e50066 0x185a01cc0ef0306)) (q (w 0x2420f1cc330462 0x1a042968b1d0516 0x38744c780b903c6 0xdac57983a705da) (w 0x307c54a854b0a9a 0x60c354803907ae 0x3bc4e38089136a 0x2aec43441e38066))) (q (q (w 0x248440e889d0fa2 0x2ccc2ef85a90b86 0x2bcc1b681e3114e 0x29c35488a30072) (w 0x2244da854f0a9a 0x60c01980ef138e 0x26e41fb8b2e8073 0x2240198455015e)) (q (w 0x29e01c82c9142a 0x2164057c37d1379 0x2240198455014e 0xe450a86af0592) (w 0x2ed414e8d26814f 0x22429786e50d1a 0x177c01c88e30592 0x26f42b08c5081df)))) (q (q (q (w 0x22401980ef1156 0xe445282c9142a 0x22ac3468d5e81df 0x10ac224859b0bd2) (w 0x29c45385df01de 0x2242978033114a 0x1abc45188a90592 0x185a053c039142a)) (q (w 0x81444c80ef87c2 0x22540e7825104f2 0x177433189f904d6 0x1d743b989310d82) (w 0x1a34368883b106a 0x2edc64f88ab0c32 0x14bc37486e5137a 0x1abc45188e30112))) (q (q (w 0x2b744cd890108aa 0xb2450a8b0717fa 0x36da0c1c0390066 0x266c0f1c089035e) (w 0xb2450a803315ba 0x2e463941e58072 0x79455e8ab504ba 0x60c1b3837d084e)) (q (w 0x11545fe8add1336 0x2c1c45482c90066 0x22220c1c039142a 0xa9c19483430576) (w 0x28944be8a1a83cb 0x226410f8895039e 0x1864308820503ca 0x24844ef8c370da2))))))) (q (q (q (q (q (q (w 0x207440f875d0e2a 0x327c48086c11052 0x2e3c3468c470b4a 0xcc37289bd1156) (w 0x238c16480890a5e 0x79601c88a70bbe 0x285427e81e30b49 0x22620f1c0390066)) (q (w 0x9e4178820514e6 0x238c37481cf144a 0x292a118c7730eba 0xa9c0ae867501ee) (w 0xa7601c88e3142a 0x2264173c21f07c1 0x20fc1188895053a 0x1b04414881d0ee6))) (q (q (w 0x177c01c88a90dca 0xa7604480330aca 0x1dbc4e180ad04ad 0x1ba40e78279015b) (w 0xd5a176c8e30066 0x183436e43399af2 0x2cc443184ef0672 0x10840f1829d0d16)) (q (w 0xbb444a808b011e 0xb241be842700e6 0x169448088a7101a 0x29c0c181e509fa) (w 0x228c01988a9160e 0xe5e01c8a150d5e 0x227c10282bb0651 0x2cc427782830672)))) (q (q (q (w 0x23c04583970e2a 0x226415382ed112a 0x13f42d2890111c6 0xb241be842700e6) (w 0x228c0f281e30aca 0x2c1c05381830d5e 0xcc01c88a9142a 0x2b417842ed8112)) (q (w 0x8c43f485c50cd6 0x238c01986e9039e 0x2b41738894815b 0x78c2b2829d05da) (w 0x1084213890100e6 0x79427e837d0b4a 0x22a416480890066 0x60c45385df160e))) (q (q (w 0x285435788a3014e 0x73c47440ad8072 0x1dcc0ae82f51132 0x21a418486c11052) (w 0x137430880f70222 0x2d441ed84190c32 0x12944558b8f0d1a 0x166c2cb8717136e)) (q (w 0x229c2ef80ad0856 0x1abc45180a70306 0x1ba437288a9160e 0x2854044852f0066) (w 0x1aac01c88e30592 0x2c22019c039142a 0x215a01cc3690912 0x7f401f40898666))))) (q (q (q (q (w 0x167a01fc663076e 0x39470d40a78a3a 0x1812056c133026a 0x87465941118c36) (w 0x78e53c80388307 0x50c0a482d901e9 0x7961ff860e81eb 0x7f637986ed1229)) (q (w 0x227a118ce5b0cc1 0x3834450429d8f36 0xb9e64888488593 0x18142bc83211585) (w 0x25043f987c1105e 0x1bbc08982e912f6 0x962176c0330c36 0xc8601981cf0eb2))) (q (q (w 0x2b6a19cc3fd0fa9 0xbb21cbc3fd0806 0x384447f42ed8786 0xffe30d848087c3) (w 0x70c08fc319023d 0x69c64889d90823 0x112623185a48837 0x12ce23181b30b49)) (q (w 0x436074810d0285 0x30ea25ac62f1779 0x36f444d44b986ca 0x22941078328897b) (w 0x235a25fc7c30e2a 0x1bcc45344cf8dea 0x83c37a88fc89df 0xa44332451d912a)))) (q (q (q (w 0x160e4e987c28afb 0x228a224c1b70891 0xfbc16445979696 0xaec180459d8336) (w 0x17260d583ee8603 0x19822f2c4fd1379 0x15f22f4c1c30522 0xaec44545fd8c76)) (q (w 0x19965dc82c88c7f 0x2142335c6ed1155 0x358a337c85d039e 0x224c6384671856a) (w 0xcd433883328ceb 0x224c34c86748ce3 0xf861f089028ceb 0x93a34bc1a70635))) (q (q (w 0xfdc4fa424f8632 0x9ac17c46998806 0x241c0e788bc85f3 0x1b3627589568d87) (w 0x1b4e6d28c871459 0x2bfa36dc81b0661 0x381c45246e58066 0x283401989b28dd3)) (q (w 0x1e643be832a8dfb 0x1c3e0198d728657 0x164a263c033098d 0xcc2c745938066) (w 0x146601985188b1f 0x145228bc0330a2d 0xcc2c845158066 0x1636019858c8b23)))))) (q (q (q (q (q (w 0x1332265c0330995 0xcc26444cd8066 0x146e019851a8993 0x1052209c0330825) (w 0xcc20744158066 0x105e0198416881f 0x2bba393c0331291 0xcc57e472f8066)) (q (w 0x1d260198b368e8f 0x25023acc0331671 0xcc4a3475b8066 0x1d0601987408efb) (w 0x2ca23ccc0331085 0xcc4bd479b8066 0x1bae01986ea8fa3 0x21121e6c0330799))) (q (q (w 0xcc59a47d58066 0x1fa60198bc48fcb 0x2f0239fc0330e7d 0xcc5fb47f18066) (w 0x200e0198bf28fff 0x322a402c0331845 0xcc4a5480b8066 0x20560198c92901b)) (q (w 0x256a40bc033174d 0xcc602481b8066 0x2096019893c903f 0x1c4a413c0331275) (w 0xcc4ae47138066 0x20d60198bec9053 0xda41dc0331081 0xcc17540378066)))) (q (q (q (w 0x13b601984ec85d7 0x8ea129c03304a5 0xcc174423b8066 0x17fe01985fe85d3) (w 0x20b241fc0331305 0xcc4f1482d8066 0x1ece01987b29083 0x2742170c03305c1)) (q (w 0xcc29948438066 0x15de01985768a67 0x1282422c0331a31 0xcc15b44a18066) (w 0x218e0198e78856f 0x20f2438c0331bb9 0xcc1f5483d8066 0x21e60198d4887d7))) (q (q (w 0x29aa425c0331095 0xcc596487b8066 0x7e019801e90fb 0x39a2023c033008d) (w 0xcc63448898066 0x2d1c1fc8b848067 0x132a446c4550cc2 0xde444b488f8f6e)) (q (w 0x2246145889486f3 0x19822bec63d0af9 0x1ee2319c633169a 0x225c26681cf18fe) (w 0x224e37388a30246 0x2a5a013c02703cd 0x24c13348bf94f2 0x98c4918264919b))))) (q (q (q (q (w 0x238e042842691bf 0x65a472c9e717c1 0x8f4544419781a6 0x1f444cf858c91cf) (w 0x50a475c6f509ca 0x1e6a0a1c5a1031a 0x1c416418d93be 0x23d610787e491db)) (q (w 0x2bca480c4f50b1d 0x184a484c3ab074a 0x2e4c3f3490f8242 0x244666084288fcf) (w 0x2b92489c5091691 0x11e437249178d1a 0x18bc25a825e9243 0x2ffc2f8884c84bf))) (q (q (w 0x21361b2836908b6 0x103a491cc25180d 0xa1c44a49258856 0xf7e1fb83de924f) (w 0x399a499cdfd0999 0x89c1158009011a 0x24f66768b3e9277 0x14a24a0cd811499)) (q (w 0x2cfa0b2c165032e 0x1f042bc4197874e 0x8a4031810a928b 0x1a244b58dae8217) (w 0x8e41198326928f 0x25262a78be88473 0xbda4a5c56118c1 0x25cc44a494d854e)))) (q (q (q (w 0x254e4d18b20929f 0x255e31c862f1611 0x167c36c89ab1379 0x26f42cd8bea92b7) (w 0x42c113495d8a9e 0x232442188ae8217 0x33446ce4227877e 0x22be3178dd4877f)) (q (w 0x232630783f516b9 0x1e6a4b0c8070dd5 0x116433049659a3e 0x87c1458d5a92cf) (w 0x25ae1eb852c92d3 0x1fb2388c7110dd5 0x163a4b6ce39193a 0x17c433149778a6a))) (q (q (w 0x85413f8d5a92f7 0x260e014838e92fb 0x98a4c2c7f30dd5 0x422013c265004e) (w 0x337a000c0050002 0x11342128427079e 0x42606f82be800b 0x12ca4c5c4470b21)) (q (w 0x26364de84b38a0a 0x8fc6b44991933a 0x14624d3c9411333 0x77c5c949ab8a6e) (w 0x262c6aa86529363 0xb5c0794447888e 0x271e10a89b39b4a 0x99c331841d0bb5))))))))) (q (q (q (q (q (q (q (q (w 0x9a63f3826893a3 0x35a23f3cb190db9 0x17bc6c749d396fe 0x260a4eac9bd0aba) (w 0x25ec13385db0746 0x25b24c1c5f103b2 0x1e9c3e8496d8352 0x1a965f786a493c7)) (q (w 0x279e2ed8c65084d 0x2ad24f8c6a10db9 0x202217ccabd05f2 0x2dfc6c08a830c5e) (w 0x1c461e1871093eb 0x202619988090661 0x356a4fcc1b506f1 0xc5c4fb47658eca))) (q (q (w 0x11e41e1851a93f7 0x226c44f88a51152 0x16dc668808893fb 0xd940cb40899422) (w 0x1abc2698858832f 0x2d1c1fb8b8493ff 0x28561fb84209407 0x95c12c830b1a2d)) (q (w 0x2b6c3048b468617 0x1e7a304cb070b6a 0x10bc3c7479f93c6 0x239c1ac442f8866) (w 0x2b7454b443386b6 0x1aa42dc85da91cf 0x164c4ee8c6c942f 0x150c38949dd89ce)))) (q (q (q (w 0x55c4d54a1f8de2 0x26f42cc83b69357 0x223c3e84a238b36 0x2032512c371111f) (w 0x1a3441d41138226 0x10f422189e49077 0x14946f785288887 0x18dc30a8c2693cb)) (q (w 0xd141a387028c2b 0x28c6274877c8c6f 0x115c0458ae10ec5 0x181e4c286068ec7) (w 0x1f924c2c67d0665 0xe1c2ed4a37854e 0x1d7405d8254870f 0x290e37787d09483))) (q (q (w 0x16d436e860b0661 0x19e635486790d06 0x132c266849b0909 0xf6c1108616890b) (w 0xf6e1eb8b228443 0x2472234cb0b08d1 0x6a42d1468387ae 0x3060608708948b)) (q (w 0x2a62529c0db1935 0xb4c2194a55932e 0xecc56a4a5786b2 0x30c20a0c141028a) (w 0x2b221d9c5030a0a 0x316c45045039236 0x229c6a2884e94c3 0x229c5d488aa94d7))))) (q (q (q (q (w 0x1322538c8a51136 0x1e644e5872702f6 0x22ac537865082f7 0x15845c54a73914e) (w 0x243e111890e94ef 0x2282530ca61114d 0x39fc47f4a7f9a8e 0x1c4c450485590aa)) (q (w 0x2a6e10f86109527 0x201c52881d519cd 0x231a0eac6eb0f32 0x70a28ec51d0dea) (w 0xd72556c1f71506 0x2ace0db8aaf8512 0x336c2ed860b142d 0x2ae662a81d90be2))) (q (q (w 0x182255dc1010995 0xf4422588770ba6 0xf461b2836917fa 0x221a563c02f1221) (w 0x62c09048878012 0x2b2619883350e8a 0x247421287831ba9 0x1b841fc8d4e95a3)) (q (w 0xb5c1998ad11106 0x87c6d2826713d6 0xfd42134ad192fa 0x272c3cc4ad38852) (w 0x5c60b8852a95ab 0x2b7e0d78e05013d 0x7a572c4ef003d 0x388400f4aef8cd6)))) (q (q (q (w 0x2be63568e3695e3 0x198257eca0d003d 0xc4c188845518c6 0x27fc63b850895ff) (w 0xd544db806d16ca 0x2bfe22a8b3115fe 0x1b42d18c771379 0x1b7a585c455136e)) (q (w 0x2a5c3598b11891a 0x279258ecb31137a 0x284436f800b0ea6 0x166463b84fd074a) (w 0x145a3a9c1b708aa 0x11e46ba82bb0f86 0x22a43e1c899113a 0x22924f2c073113e))) (q (q (w 0x12fc28c41c98392 0xee444c889f0576 0xbf414d89e5084a 0x45e22a8895022e) (w 0x45c00680911c85 0xdf43318b2704d6 0x2cfc1d3837f0702 0x1d4c54b8c850a5e)) (q (w 0x2c2c0db8b1d06ca 0x115456f8b3115fe 0x2bbc3568af915fa 0x286208bc89b15ca) (w 0xc4418981c305f6 0xbf6356850a85f7 0x7c0e182fb1c42 0x226c4fb83110626)))))) (q (q (q (q (q (w 0x15aa08bcae5022e 0x183c0c584b10a42 0x37945fe8df70c5e 0x17c18889f71166) (w 0x1e1c19883330386 0x1ac42858be30b6e 0x2b9408b84cf15e2 0x28240b942fb803e)) (q (w 0x2f8c48787870666 0x34945d98de50c5e 0xbec0d7801f0cd6 0x5ce57286b1022e) (w 0x5cc5f187871011 0x27dc57281171a4a 0x142c0e1411795ca 0x45c189831115ca))) (q (q (w 0x1ab4572836f15de 0x2c242538be8822f 0x704526417398c2 0xc466128d8e85f7) (w 0xc4e2a78add1be9 0x12fe6a782fb0c81 0x23c1c583cf0851 0x1d4e272858e899f)) (q (w 0x1b425688d30e3d 0x238c50844ad8b42 0x163e297858e8e3f 0x352a459c36917fd) (w 0x1bc443c48d38436 0x155e2ab8c6090f3 0x262a471c35112e9 0x1bc44bb490f8dee)))) (q (q (q (w 0x65e1d6819692eb 0x233a2a2c6ed0a89 0x1bb448b48cf8806 0x25de6eb8a9a922f) (w 0x6024c5cb83168d 0x1bd4387418188aa 0xe5e1b283968e1f 0x1c7a4f2c1c113e9)) (q (w 0x1c67f471f8012 0x21c6377887093eb 0x11a378c6f110f9 0x1bcc01940478dda) (w 0xa76003829c8067 0x11a243ec2871305 0x1bdc41e446986ce 0x27e0d7809e907b))) (q (q (w 0x5fa4c1c0071481 0x7f415b417f8dea 0x271e10f89c6856f 0x752056c19d0159) (w 0x1bcc431419d8dea 0xc861a8832083ab 0x22221a8c6ed1075 0xda423446f38dee)) (q (w 0x20ee0e089a688d3 0x1a222c7c7cb0b1d 0x23c2eb4689930a 0x73c2ef813690c7) (w 0x1b7c33c80dc9113 0x139438740dd8666 0x25401849859142 0x269e27288a0812b))))) (q (q (q (q (w 0x10ca504c6a90245 0x1092508cc91034e 0x340a50cc91d18ce 0x6bc2d04a418682) (w 0x153c0b986de9537 0xc4a0b9c1170812 0x2c240b98313890e 0x155c08b84090a9e)) (q (w 0x24961dc892482e7 0x2bf400f854f0cd5 0x2bc611f8a2a95bf 0x2b7e5778adf1bc9) (w 0x116c2518c4f1611 0x5ca22dc06d17aa 0x2bbc2778adf0d5a 0x29720b9cafd003e))) (q (q (w 0x22a4359889d09d2 0x228c0ab81170d5a 0x45c0b9889f0786 0xa2c72a4a5d8d62) (w 0x2f8c3c381c31012 0x17ec52e889905fa 0x229217ec01f0cd6 0x7c33582fd1bca)) (q (w 0x6d443481af1102 0x72444c42fd95fa 0x229450083c30393 0x227c08b86190c5e) (w 0x1acc3e14787912a 0xb5c4ae88a91012 0x10243c386dd0d3a 0x14bc0b9889f035e)))) (q (q (q (w 0x9ac17e801f0cd6 0x225403d88490522 0x15fc73281170516 0x166c330411795fa) (w 0x5ce57e82fd022e 0x39540b9863b17f5 0x2b9400f866b022e 0x228c0918a1a822f)) (q (w 0x23420b9c89d114e 0x45c1b742fd8dda 0x227c23c8a66822f 0xd6c3538c8686df) (w 0x13ba359c9bf0aba 0x74a00fc01f022e 0x48c263411793c6 0x203415787268ddb))) (q (q (w 0x22845068900855f 0x1f0e00f88968f0f 0x992468c7450385 0x2a1c32e426581fa) (w 0x34fc31888c90cc2 0x228464b88aa9193 0x102480c869113e 0x1060a381450362)) (q (w 0x9a500c3090ef9 0x340494217842e 0x29fc3894a5d8016 0xb1406340038006) (w 0x228a063c2f705ea 0x1e6449883f387e6 0x1b8455883568e27 0x2ac615d8576950f))))))) (q (q (q (q (q (q (w 0x229c4278309104d 0x2284451889710d2 0x117c1d1846a904f 0x117e32f86630c72) (w 0x2282235c7f50825 0x1c48040038006 0x1fd61b884c68cbf 0x2b7e2958d2d0a59)) (q (w 0xb24572cc91069d 0xd4e1ec835295df 0x2be656d84fd0b3d 0x320201ec03d0199) (w 0x313248dc4ab1236 0x1761be858500ba 0xfba57fc9471151 0x19d44544b1d8336))) (q (q (w 0xde42748a248ceb 0x2c864348007113a 0x115c22e846708d1 0x11a65ba8e4915ba) (w 0x2482195c2a70655 0x1bbc0038333029a 0xa6c4b24b239132 0x1abc44e84791646)) (q (w 0x14bc00380e10656 0x32744408a79113e 0x1ac435488a9112e 0x229c4de88ab0dde) (w 0xc245a288689647 0x1d1a593c89705fe 0x212418b886901e2 0x2c9c003835906b6)))) (q (q (q (w 0x1f5623c87d481e3 0x3c40da88691be2 0x22a4591866b01c2 0x227c35888970d52) (w 0x3c64de88ab14f2 0x166c098c13106a1 0x3c4455852f000e 0x210a591c8a9137a)) (q (w 0xa2c09888951c7a 0x1c591835b04d6 0x22ac07888a30a5e 0x225c45489bd0cd6) (w 0x4c438988a68263 0x3c400388690612 0x22a44de80e10cd6 0xbfc5a24131912e))) (q (q (w 0x177c3ad881d0d82 0x6d428f4713800e 0x4c438988a70a3f 0x38433580f11146) (w 0x4c600f88a9137a 0x22541028d430641 0x228c6d68617168e 0x2ac468d8c988e27)) (q (w 0x225465588990686 0x2294039807b0772 0x1e7c257840f109e 0x2204003842b08ce) (w 0xe5c5b2836a881f 0x1e94091840f1647 0x1c3ad882f0dd6 0x19ac44d86ab113a))))) (q (q (q (q (w 0x22ac07888a30262 0x327453c889f137a 0x1154591440f8a5e 0x1c4a207c0f1081e) (w 0x182435580ef0c1a 0x22643568897036e 0x22ac53c852f1932 0x4c43358c9d1102)) (q (w 0x2b6c20187c70c32 0x6342cd89bd01e2 0x103c4de80070cd6 0x1ab40da8b20831b) (w 0x1aac44d840f1146 0x4c44de866b031a 0x1aac098418d81e2 0x33d43138268881f))) (q (q (w 0x25fc64a8c571312 0x31a304c899112a 0x73c50d8377098a 0x55435688970c12) (w 0x145428c814d0576 0x14bc5a3898b0772 0x32744408a79113e 0x228c52187c10cce)) (q (w 0x25643a0877301e2 0x22ac45386ef0dd6 0x4c40c68007137a 0x286a063c40f113a) (w 0x3c44518501039e 0x229c37786eb12b2 0x63400389bd1156 0x30457344c58262)))) (q (q (q (w 0x105c427842f078a 0x1cc24c8117082a 0x1c34c897306d6 0x146402889c48183) (w 0x2ac41808c990472 0x30444c83430576 0x286c0e281cb03a2 0x131444a86ad112e)) (q (w 0x2274063889b0246 0x29e444f852f081e 0x1f043d38c9d1102 0x20bc07888a31486) (w 0x25643a087150eb6 0x22ac45386ef0dd6 0x4c40c68007137a 0x11ec0aa8a908183))) (q (q (w 0xa7444581cb03a2 0x1aac5018173113a 0x7c1a28347112e 0x14bc06088a51586) (w 0x32744408a79113e 0x3c44518a430f82 0x1bac4ac875b105e 0x26f445588a70dde)) (q (w 0x306098818d000e 0x1bbc3ad8801024d 0x228c2ef8007114e 0x304215859b114e) (w 0x26f445580f1031a 0x12bc3d086548183 0x26ec41940c78bbe 0x45e2b2876301e3)))))) (q (q (q (q (q (w 0x264400f84ef1641 0x15842ae845d1c92 0x45e45181171136 0x276408f89a90385) (w 0x159408b8833024f 0x70c18b835e822f 0x26f20aac8330532 0x6fc18c8b15007a)) (q (w 0xf62b0855d0aca 0x7043558c030d65 0x229c27780c683a3 0x8e66a1889b1146) (w 0x8e2180c42b0b49 0x74444e83010176 0x225401e8155162a 0x15842b2883301e2))) (q (q (w 0x1a9c36e40f1822e 0x90c0e081178d56 0x104a0aaccd70aba 0x186c6a641d18786) (w 0xcd452983308473 0x1f443e089fc8603 0x103e1078576878b 0xc12217c29512f5)) (q (w 0x2a3a23dc6ff1582 0x2d7c49144c5803e 0x334419a45018c5e 0x229c09185968aef) (w 0x18262778a008b2f 0x189e70789630b49 0x2b7234cc1b51c71 0x742e146ad9166)))) (q (q (q (w 0x1ace16d86de803b 0x11e463687b11029 0xcd415a84328e27 0x310c26447638666) (w 0x18023d0c7af1392 0x2a721f2c3e507da 0x1f1446443ed8ace 0x1f16272880c8f63)) (q (w 0xdaa459c20f11c5 0x185a464cc211212 0x1e9c20b4909960e 0x23e0478894882f) (w 0x29e2491c9891929 0x2ec45ca498b8966 0x1da430b49bb8c5e 0x68c40647698c1e))) (q (q (w 0xec44cd41a3886e 0x22aa406c5f50bee 0x3841f949c986de 0x227c38288a49407) (w 0x91430747059146 0x1edc264405780ae 0x289e0128a26848b 0x60e004808d0305)) (q (w 0x3a521cdb91129 0xac20b8ccb902e2 0x20c42d042b192ee 0x20ac36d48318b46) (w 0x22ac40b88a68db7 0x99466285b6902f 0x87c55f828b13d6 0xd601a807884cb))))) (q (q (q (q (w 0x32b452481a70601 0x296410a8a0f1c66 0x27ec0e14079803e 0x20ac10189f69057) (w 0x8541808cac9057 0x20ac286835b034e 0x197c363850d00f2 0xd6c0cd86c70a1a)) (q (w 0x22dc09b887480f3 0x20ae57888de8603 0xac20d6c1ad08d1 0x139443c42b1843e) (w 0xcbe508832e88d3 0x96243ac16b0665 0x1fb203bc1cd00ee 0x387a4bbce3914f2))) (q (q (w 0x2b246d449eb87b6 0x7c10f8dad149a 0x76414389d093ef 0xa2c03c49d18be2) (w 0xac012897280f3 0x294e18482f48057 0x2aea21ac435143d 0x87c58c4a9d89d2)) (q (w 0x2afe0da88309577 0x22ba561cae10b49 0x7e443344b5896a 0x7c17d48af837a) (w 0x18c4884ae1842a 0x174421340638852 0x12d455e45d184ce 0x4d40558592896b)))) (q (q (q (w 0x17462e886628157 0x1e72573c37f19ed 0x195c46f479d836a 0x1b2e365867295e3) (w 0x1d4415184770ced 0x1ff43fb87f90df2 0x8dc0f886490c5a 0xb841cd804d0032)) (q (w 0x1d043ae8e4f04b2 0x1e6c37f86eb12b2 0x7c62d5860707d2 0x2a5c4ad84b10d45) (w 0x1c41442a388aa 0xde1a180368737 0x16821f4c9e30af5 0xd0c17544778aca))) (q (q (w 0x2bac28442eb8dde 0xde2284c62f179a 0x1864240457b803e 0x9e411783248c5b) (w 0x8be15387730e2a 0xc962c384bb0a2d 0x1efc3f9862d0db9 0xdcc20a45178af2)) (q (w 0x161c28a83bb00fa 0x1f6271858b09c2 0x1f426680c30649 0x65203ec3710fea) (w 0x1f2c22343258ab6 0x1abc43e43739002 0x20ec18d80f313a2 0x62c0dc43bb8b72)))))))) (q (q (q (q (q (q (w 0x41e0838da4882b 0x117c55c81231425 0x363c21585851c52 0x1a6c18d82030cc6) (w 0x22741bc80dd05b6 0x1cc1ab801f0d56 0x244a223cd5b065a 0x28c222fc64106ca)) (q (w 0xbfc44e84ef000e 0x111c6d2868b06ae 0x1aac434897d17b2 0x1edc50484ca888f) (w 0x1c27482f30ee2 0x262462f8869112e 0x98422383330536 0x22746ad821d05fe))) (q (q (w 0x1aac00f837906ae 0x70c34e80dc888f 0x138655681f7065a 0x356c270844704cd) (w 0x25f44cb835712fa 0x1a746d3444786ae 0xa0c13f81c3198a 0x3542223c4470516)) (q (w 0xcc465480590baa 0x202c45044e1843e 0x51c26f884f114e 0x842bb854f0372) (w 0x3c01581df12e6 0xb544fb85b709c2 0x87c0c5833119ba 0x1b7c6d286191952)))) (q (q (q (w 0xa2413584470dba 0x70c6d483550336 0x2282270c28b0506 0x2a4a2bbc00704a6) (w 0x15e6297819b000e 0xc540038961150d 0x215451785790aee 0x36a41aa819b0512)) (q (w 0xc5614181c30516 0x2b1400384ef0789 0x111c18a81b508be 0x2aec1458da9113a) (w 0xb5c199814d0d42 0x2b4414181c309c2 0x138458c825d04b6 0xc5614582830386))) (q (q (w 0x99e13385d90851 0x62c133808b0371 0x2a0c16d86df1106 0x265c1ad86b50776) (w 0xd5c00f8941043e 0x1aca133c447062a 0x80c35a81c313aa 0x87c08382670102)) (q (w 0xc541ab801f1282 0x275436f4267888e 0x1eec50683c488bf 0x227400381b908ca) (w 0x53436f818b08be 0xd6c1dd8a8305b6 0x250410f8107132e 0x111c18a8357003e))))) (q (q (q (q (w 0x111c00f86b504ce 0x87c10a82fa843f 0xbea10fc01f088e 0x99e0e0801f1332) (w 0xc5600f823d1459 0x13a44348609112d 0x1b4c44e868b10d2 0xeee10f801f13d2)) (q (w 0x28b21e2c1c10989 0x6f400f86e100d2 0xeec0908614888f 0xf140db84470316) (w 0x87c18a83350662 0xebc0a143bb84ce 0x4743ce89bd162a 0x15942a78cdd19a2))) (q (q (w 0x6d43b189bf0866 0x29dc13381c1003e 0xeec5248d248287 0x16320a1c01f0286) (w 0x22844aa84e512de 0x14bc51786dd0d16 0x332c4df82ff0486 0x22741ac835b141e)) (q (w 0x30e44aa43bb8286 0x2614272852f104a 0x66c0a1889d1142 0x117e17f83bb0362) (w 0x2ec427880b114d 0x305430c88a109ca 0x227422f868b0dba 0x66c10f88950286)))) (q (q (q (w 0x1b721ddc3bb0362 0x27b41ab82430cfa 0x111a121c2670776 0xd5c692828f082a) (w 0xcd41e28143043e 0x90c5248243062a 0x364c1ab4143803e 0x90e00f8a4d1282)) (q (w 0x7c1ad8d93151d 0x13bc44488a284cf 0x27a44348897114e 0x7c10f889d112a) (w 0x96410488a4851f 0x109c33c807305f2 0xdb409184510d6a 0x132c07180e50026))) (q (q (w 0x1edc5828133026a 0x1dbc3b889c30e5a 0x2c9c27481cf05ea 0x225c440884f1146) (w 0x22544f4837910d2 0x87c44e819b035e 0x2a3a009c28f003e 0xa3c009835913ca)) (q (w 0x1ad2009c21f003e 0x2a3c16d82d301ba 0x4c0db80e386b2 0x7c0714013803e) (w 0x1a7415a80dc81c7 0x23fc2ef830081cb 0x4ce5178d2f11f6 0x228217cc67d0d69)))))) (q (q (q (q (q (w 0x28a442743018026 0xc0437a81370bba 0xa3c0038895039e 0x70a09bc21f113a) (w 0x28a41ab820313ca 0x4dc42e4315852e 0xa3c0a1821f062a 0x2ac12b41379136)) (q (w 0x1dc44e1872d133e 0x283418482f50ede 0x2842c940ab839e 0x1dc4396899f026a) (w 0x2ac506830905ea 0x66c09b88a3039e 0x38a40718007112a 0xc042bd821f0026))) (q (q (w 0x1ee43b98a528143 0x228c0e783710996 0x38a400388950142 0x15ec10f889d0026) (w 0x4e00f889710d2 0x2861b884371625 0x164a055c9b31011 0xdb450b40e38dea)) (q (w 0xbcc3b887b70996 0x4d641c88090536 0x20246d2867d020d 0x176c1b6888e826f) (w 0x1aa44a089d30c16 0x80c09a8a2f026e 0xa4c1ab82ff03ee 0x1e1a09bc01f13d2)))) (q (q (q (w 0x132c3d788690f96 0x21a44cf8786851f 0x226a180c2f50ee2 0x17744b1842114c2) (w 0xdb418081c50bb6 0x182c30c852f051e 0x36045bf86df0c1a 0x70c0cd82ff05b6)) (q (w 0x1834564428f836e 0xb5c5e5856a8603 0x1b8436e89f107ee 0x1e843e543018602) (w 0x387425e88250b26 0x2204184843f113e 0x2e405e88691142 0x28bc055828f06ae))) (q (q (w 0x39445489e90356 0x38a41bc81370386 0x4c3e1819b036e 0x50c00f889d043e) (w 0xa5c4f283568173 0xde409b81c30172 0x87c44e81b71c52 0x1f0c009801f0286)) (q (w 0x1f543bb85708173 0x21a450688a1113e 0x1f0c44e81b91906 0x22a471480b90336) (w 0x1e842c786de817b 0x39405e41378d16 0x7dc0038134817b 0xa542f8835705fe))))) (q (q (q (w 0x87c44e80bd0386 0x38a400987c30286 0x257205ec01f06f2 0x14246f28df70546) (w 0x4d600980bd0d52 0xbca147c54f1279 0x21ca151c773164e 0x132c266847909d2)) (q (w 0x288c011803e862b 0xdb450b859b137a 0x195c15187b9062a 0xb5c054854f0dba) (w 0x6fc4f2835711a2 0x1f0c00380b9113a 0x1aa4454801f06f2 0x202414d80bd0026))) (w 0x31f410f8143026a 0x7c35481351012 0xfe0098143043e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252047977019793419),(1,76170591758951442801098784),(2,8523382166934332252302),(3,63),(9,1139537163924758680),(14,7261360160768925175141195976376392),(15,183),(19,8486322025807343861928),(21,1058448728514551943),(25,508963388110913584),(26,673463562802440916150704545799),(27,4612203982966231621661),(28,8966171583096624423118),(29,7969898747490334834833),(30,9335065932720569057433),(31,9335137986467524255896),(32,534850550051423518200377278598),(35,37783175050993862202327072),(42,66498447125093785481150608),(43,76171182131347187381174413),(46,8892299034010014261387),(49,8634058125027579355278),(50,9335142493367498858642),(51,76473450457220447221768399),(52,8855504605810728960144),(53,6383294111765882896523),(54,1139534415481405600),(56,130302598029450),(59,91276187024893463522058247),(60,72846414716917036459466843),(62,471007627089978491174436629306830823481377),(64,1085495068646301872),(65,16174669984),(68,23112693358535177049150766490489973722223033417872),(71,113809051148334),(74,510091144433862215064691474567),(75,117659959230615),(78,1085497267669557417),(79,1139543761732665501),(80,2596403474235204747070208190103569),(82,85770296336475),(83,8302021240249109840075),(85,76473487395749536703299756),(86,46524764912514075155380629188968103953),(87,9335065932723656450247),(88,127005338452137),(89,8080516174183870578843),(90,12618090910408098652182),(91,788221204657979531),(92,9335016374432433373329),(93,131951059410991),(95,6493907013966452818001),(96,15101305032),(99,316946806011882599985877221390),(102,534854176828936409132123234440),(106,1139539913442271447),(107,12550594707),(110,1139544862452310194),(112,16912392307),(113,1585320401054597152),(114,139104529899701),(115,8486322022506594091054),(119,8670987648018593169564),(120,626470203914095002178764800033),(121,9335142504363957059756),(122,534854175943384603354314457224),(124,1062978719843835950),(125,1139544311488717007),(126,9298240006267967250602),(127,626470808745984729166799863952),(131,9335142504363957100716),(132,1089987120515678387),(133,73148646149317538956542123),(134,65289927079803932852248712),(135,26901698881742490174849064),(136,13356005721448724906026),(137,4722803380417380966432),(139,1139540462526955700),(140,13577312604388663763017),(141,12618009843415447429145),(143,96218610139289),(144,995407130629849244),(145,126457662332999),(146,119857236893723),(147,123706803486873),(149,139103926231197),(150,123706870669465),(152,133056008265928),(153,4868347825001033374535783723548719),(155,2821218511628279503543343392013972950978134038),(159,102816552321087),(160,66800678634040638034854036),(161,139102583742637),(168,120410617364555),(170,1139534415212716205),(174,11437499272096421175318),(176,842274846889312426),(178,990912325082046604),(184,8117553791813754781834),(185,13208949747144808054822),(189,4442229027421021012352150330933270),(191,7464550728467797449355859845718064),(192,8892389113150259781839),(193,8486434621845811880075),(194,8486430115490425069607),(195,1139543212715212976),(196,1139543210634838192),(198,132506252452040),(203,1053970420540760265),(206,41875590804630883204293350975152209968),(208,12618554794363924963398),(209,38689205292378635322466321),(214,123709487816849),(221,222104838832168),(228,70729023122680671581364238),(232,12322906976431257542670),(233,100949475365900790123339790),(234,508963388647784504),(237,8486484121854260568154),(238,6899915548466227757198),(241,73450877631245545411035336),(242,1058470171273437386),(248,174245177230202167180350143428537725829158),(254,16913399937),(260,32340684347767820887670790),(264,1761394),(267,71032878224385271357874344),(268,284758853980834193189330411567),(271,139102583742639),(272,1058470171138973835),(275,6125867125761287662362824324538382),(278,1058466873409659027),(279,1072109273214080734491128037431),(280,72846414644858892733243558),(284,13577366650333239771216),(285,436899746759032864),(289,8929305098402007433360),(290,1932092624492707862),(291,596756620066342474160625025158),(293,990912328974688403),(294,3288653839),(295,96768365928601),(297,436897547735777312),(303,1139543212648308912),(306,9298217485518434066574),(307,1080959578819199120),(308,932341341542989970),(316,11437499272096421175334),(317,70729023428980979902038154),(327,626468390562259068385643585740),(334,8634058124473125273682),(341,1139543211641471157),(342,792727003308638254),(343,5111677298569826727285816451121184),(344,9298240006267967332527),(347,76171255940843673741672504),(348,4746653355894328173782950527434919),(349,85768014356507),(356,123155504037921),(360,1630433370859986986),(368,4722645732437975711782),(369,96768433111086),(371,132503030702233),(372,233104854622267),(373,4612194957624229470234),(374,37783101309053563839307835),(380,1103508366905753779),(381,1089973926376087722),(382,138550948405306),(384,626468692535360457125691400348),(386,111829918476942290041921591),(389,6125881982250684735367682497757198),(390,76171182131347190535807123),(391,8671005660219421368459),(392,8892344070006086434985),(393,76473450434699150415782092),(400,4722830383870988599310),(402,9335038877586894831756),(403,1414163272302936090),(404,1414162721943142426),(405,4612203982416274448413),(407,842270997390508185),(412,132505983885488),(415,14314948153214964662301),(420,990912328102273181),(422,11585118260682304167978),(423,123155772473377),(424,563013182588420158),(425,986402131270672523),(433,216059672625224),(439,13651572467991029932082),(441,1020139061652119414769252040721),(444,117659959230487),(451,8560329705973458714759),(459,132506587996365),(461,63779258556504),(463,13208332681419164295238),(473,1139539913442271385),(478,120410080764051),(479,599228872371208599905661763719),(480,1693417238075727897),(484,8301998717852187885720),(486,827043686533867342118183862342),(488,132506923425997),(493,1058470171944542347),(495,995415378242396298),(496,9298240005718076661856),(498,1630361895557537869),(499,123709756670109),(500,38689574240771459292643390),(501,38689795660246588066226193),(502,139104530112669),(503,11745362065),(505,13872987441720407760952),(511,896306371543924372040243961903),(514,792729753027223687),(519,4722848401019082498074),(520,810744151738155161),(521,1504246261309063182),(523,1932087675817869326),(525,11745337497),(535,132506654998697),(537,12080996512),(538,37783101264010418793480221),(545,1747449987371507729),(546,4237642504136466491769222900821201007961079848),(548,123709555286161),(550,116562259992721),(552,8892272009660383592600),(557,626470505961059946005140193440),(558,123709286916241),(564,12987070831177098330141),(565,1634850650502807566),(569,16174546990),(571,1139534415279685789),(573,1032518465439183130984138104887),(576,109411771653779054783848495),(577,34457559077345613054541842),(578,846853145309220564801958363154),(581,11437819058456290058278),(582,1103501220080320664),(592,2596455472855711875675106824405024),(598,76473598085216232627986592),(599,12322888959833724805134),(601,123708548259985),(602,139104396075184),(604,1008927827197239452),(606,131955220553809),(607,73148867591322213893497014),(608,8302021240799134081227),(609,1761382),(610,12080906392),(611,1540279456911474758),(612,1540279456911474710),(615,8080642292017880490119),(621,139104597278829),(630,37783101309046415067316241),(631,1966209),(635,517290344743221007296047717370555764375577),(637,3416427),(640,76473524293741836055969961),(641,132505983983792),(643,1139543212648169617),(645,139104463233197),(650,1558296054712647754),(651,5132053776805204168304699088691226),(652,1558296054712582170),(653,1558295504352788506),(654,8634085135078860529707),(655,16175079577),(665,38689205305888334693007386),(670,1837521980522823709),(674,1711436585125978141),(676,37480131907821365445066780),(681,139102919499930),(683,139104395944141),(687,8302030247448095752349),(697,7140032164530623563781103084560416),(698,1585320400450560032),(699,123151208546336),(702,1085495067505434797),(704,13208332681418425950255),(705,12802319636722759286798),(706,132505379938511),(712,12987084341976316379168),(714,1058460275534078091),(715,13208949747144270299223),(718,123157047607329),(728,1010267275124060900622499700743),(729,1013431426757615773),(739,1139544861244530872),(740,11745337489),(744,72845455409661261185933454),(747,792729753027199111),(752,1824026575072108616),(754,1139534415615697111),(755,12081045550),(756,1085497266528485544),(757,13577366650333038387277),(758,931039717589260245355782144072),(766,1139543212446843053),(767,63145347830456800377835441619514777626),(771,4722848421910810181674),(786,1837537373954220104),(787,1080992018774425760),(788,33853944816841031007174696),(789,7464233777429623068099558614106184),(793,1085496716772851885),(795,1747465378990456861),(799,104580717400719211002290235),(802,1058470171944280203),(813,8892380109248801398926),(815,1135030266030653472),(818,1085490666237263905),(821,2064513),(823,8486322008206566809616),(824,1094477525533655194),(826,842269348122902642),(828,139104530227387),(829,14020088509751603503133),(831,224853953536044),(833,1058466322848489614),(835,623995230898868868974619549850),(836,8966135548799899549850),(841,13651153627726985224245),(843,6826115061372037636253),(844,132506252288153),(850,8670956116774760177821),(854,8892389116998886039767),(857,139102986379445),(865,8855473083357954695207),(866,1630433364417265706),(869,111830250518345513156714546),(870,29319734988413035375591464),(877,981900729794314396),(882,4722780864068645797914),(884,128657490829387),(885,28455206974),(886,12618608887587232473170),(888,4612122915973915475997),(889,4169401058206027333664),(892,213856219643910),(893,8486466158039661658246),(894,1585390220311396384),(895,3416435),(896,218254266155014),(897,213308745809960),(898,111834272426527463511351346),(899,222652312666118),(900,224851335921670),(901,224853617901608),(902,139102985822317),(903,4280081524847911829536),(904,38689611206323248063561770),(905,284754017687192385712879280150),(906,3547451),(907,123709286916303),(908,216057524879400),(911,936862535235518603),(912,3514641),(913,1914089222441812010),(914,106390084321065885076029457),(915,4722803382616941117472),(916,3318039),(917,1657386792527913008),(918,3514649),(919,12987016787981636993041),(921,1058466322915647623),(922,3318043),(923,1085487920612253835),(924,8892389113150192607367),(925,3318049),(926,218256548134952),(927,7708172398800220013494626989596701),(928,28992077886),(929,3187043),(930,139102986346675),(931,563013181245997112),(932,4722645736836559159318),(934,17531121683048928624328710),(935,3219787),(936,218258695880776),(937,12987084341976316436512),(940,4722758330125778305049),(941,27717009470),(942,3547439),(946,76171219020335034714685615),(947,3318091),(948,39050656700918794710910926383992922126),(950,1085491219147604166),(953,3547447),(954,1135030265761988697),(955,16979501149),(956,3416379),(957,96218677321870),(958,576524529883922488),(960,222656742391880),(961,130307833077937),(962,9335137998015282413767),(963,1585390220311003161),(964,563003285842886688),(965,2332704912893443004169322554933273),(966,8855473062466562695215),(967,224306009833544),(968,1139534415280079048),(970,16443154592),(971,32039633624114613744893962),(972,28186771518),(973,27918336062),(974,123709018439833),(975,316944992623171196288982704190),(977,8486515704233438339277),(978,3481935),(979,3514703),(980,15100813336),(981,3187027),(982,123709823770769),(984,8892389113699075989684),(985,4612122918174683807776),(987,3514711),(989,1139543211574362293),(990,76171219020333936612565192),(992,3514715),(993,54),(994,4722803379867625177120),(995,76171219020333936612573384),(996,11142315338119512449038),(1000,28723642430),(1001,76170370064718250629636177),(1002,38689906390257224972165145),(1004,63145794036037720617211347521329856569),(1007,8929237562002467578061),(1008,13651540937845836177511),(1009,3449191),(1010,576493191252230170),(1011,1139540460647653546),(1012,846853145309220565352855535686),(1014,1085491220019675289),(1015,2973999),(1016,1504253408134668358),(1017,3481963),(1021,33853944816845430664527916),(1023,37782916796570231252451357),(1025,6774587278111916776881606179225670),(1026,27717009467),(1027,3481969),(1028,1053945129088696492),(1030,8597218689971897303200),(1031,102261762416683),(1032,1085481323139809415),(1033,9298217479472999424154),(1034,12765561280206010277917),(1035,9298239935891034996798),(1036,11342651537),(1037,38689869460746876463071270),(1039,4722888963654916128830),(1040,990912328639144083),(1041,1040449725315760270),(1043,8855473106452397359248),(1045,596757527350867870458148397224),(1046,4612194984014522073136),(1048,1013430876330262681),(1049,85772108693537),(1050,12987232991552560046177),(1051,132503299317935),(1053,9335142475223610605741),(1054,37783101291041913907568702),(1055,4722848401019082522671),(1056,38689205305889983759122461),(1057,4722830383871055749134),(1058,4722884429816101527578),(1059,316947410474810426097557692478),(1060,16174710961),(1061,7140032168159245733069956756283424),(1062,9335137998014946844841),(1066,1080987069696835665),(1067,76473487400253688703828142),(1068,72846414743955678869184710),(1071,11879653422),(1072,9335137995264959815880),(1073,932341891634372743),(1075,8633913992795529773222),(1078,7416487435122425118868),(1079,1134990677303369817),(1080,4612208498113751253054),(1082,120409074057373),(1083,1085484072322023622),(1084,12987070831177165439005),(1085,576517932814155832),(1086,72846304045474638944657577),(1089,128657693171867),(1091,1035945575932190859),(1093,12766200854575686836250),(1094,4888640139939974774716667598012592),(1096,16174686254),(1097,4665464295146954218476022064865302),(1110,986406529451647123),(1111,8634125667475641458857),(1113,91277847448039477437923375),(1119,8892344073855182692552),(1121,9335110970919221895375),(1124,1058466323519627468),(1126,62266173752288552179286150),(1127,1090001416650145997),(1128,1139531664017686696),(1129,1085496717980688557),(1130,8302021239699354034383),(1135,8597218666330316988586),(1137,11142297321521979711530),(1138,8892344071655622312096),(1139,8892344074404871397580),(1140,129205167022126),(1141,436899747228942398),(1142,563012083009585200),(1146,4722848400468722704410),(1147,101166680899729),(1152,9298167939323113488416),(1156,129207046324394),(1159,12987016787981905428497),(1160,8634058125027579117706),(1163,13872514556610761654297),(1164,8264925050529462878257),(1165,1085495068377948360),(1166,113813011112078),(1167,968358042658816138),(1168,38689869393186286123597850),(1169,73450914353572713774268550),(1170,1504317188130594886),(1171,132503030800430),(1172,1035951069798907993),(1173,783720353071489158),(1174,1058459725644046478),(1175,10201342041),(1176,3449209),(1177,1364638521352568854),(1178,1139534415481012377),(1179,13577312604388730871887),(1180,1013430876934668495),(1181,70730646913613845308473515),(1183,1693417239149863000),(1184,1089973926577488042),(1185,12765583798204147130397),(1186,15827788350986566361114),(1187,9003105611336935686322),(1188,5132048863433349210006662137102540),(1189,139104395993293),(1190,93695994050526330417889302),(1191,1058448727910498350),(1192,13577312601639481630737),(1193,1139543211977146528),(1194,131951059804241),(1195,76473450488742895968469198),(1196,3481959),(1198,626470808782878217314353397921),(1199,1058466873409683663),(1201,131957033410728),(1202,4722888963653842223154),(1203,1085497266461343889),(1204,132506923262127),(1205,1058466323049865370),(1206,132506251927705),(1208,8486488679886492393677),(1210,12987070831177367224352),(1211,1085491219952566425),(1212,316941969865886788397945847837),(1213,1085494517749383337),(1214,12550791341),(1215,129204092354606),(1216,8671005660219421343883),(1217,15975961310911032279054),(1219,11142671185715952746510),(1220,1094477525801844870),(1221,1013431426891325585),(1222,1139534415615172753),(1223,72846340956976084891861126),(1224,139103321661585),(1225,1139543212648366288),(1226,1139543212648317130),(1227,12416549017),(1229,1085491219751624864),(1230,123709823328401),(1231,3514721),(1232,132503500562592),(1233,1085491219751575712),(1234,3449143),(1235,15033114711),(1236,15100977305),(1237,12765583798203610259485),(1238,102814874558598),(1239,316941969902793790644325449754),(1240,1040445325121503367),(1242,1013431426891784399),(1243,1139534415280070816),(1244,1040449725382910154),(1245,76473450479738995382894798),(1246,139103322218696),(1248,1139531116141191322),(1249,3481903),(1250,17833685210871661313736710),(1251,76473487395723697643184299),(1252,13651725641505651220530),(1253,3449175),(1254,9335137971074227364009),(1255,963870386218524806),(1256,8892371099300633370793),(1258,9335137995815923720368),(1259,1693417239149862968),(1260,11745468576),(1261,139103053766856),(1262,2596433184796258276661797782233110),(1263,3416445),(1264,98967926202540),(1266,9335137971623983227054),(1267,574474002033364376239985836209),(1268,12215238719),(1269,8670987648569691291822),(1271,842269349062525062),(1273,1058448728581857446),(1274,1950085030084952078),(1276,1013427576117665815),(1277,132503299285145),(1278,104581012674759272432328730),(1279,72846414689911934054695119),(1280,4722888948809093013529),(1281,113648325238686582794231864),(1282,1139543211977187537),(1283,3416411),(1285,968388282987126926),(1286,1835137),(1287,16174653600),(1288,11476902041),(1290,995409880751382726),(1291,1053969871657287846),(1292,1067469673812541582),(1293,1612350795918393382),(1294,1612420614906757158),(1295,4612122911575868964893),(1296,128650578813027),(1298,38689426653311919024750614),(1299,114363102060679),(1300,132506722099345),(1301,1085497268004847784),(1303,16107962497),(1305,132505715417264),(1306,13355924648408021327914),(1307,4722884429266077171738),(1308,1135030266030686301),(1309,1396146124410445865),(1310,134706416525492),(1311,11611119761),(1312,114852675792886373519155245),(1313,96767157788718),(1314,1013430876397346969),(1315,1040445877024571527),(1316,101717040799896),(1317,972895730300797011),(1318,1089973926376145066),(1319,186372858675272),(1320,3449203),(1321,11437260579115939078166),(1322,11544010905),(1323,12013887648),(1324,9298244509318241452204),(1325,76171219020309195453202601),(1326,113259563843727),(1327,76171219020333934464827560),(1329,594278926635913260167079264398),(1330,8486484158686758821927),(1331,1666400589322010674),(1332,1035945026109628550),(1333,111230030490289986723242032),(1334,113809252556943),(1335,131957099831405),(1336,111230473644551600941629537),(1337,111230473644551595707138096),(1338,117581244339748101895807014),(1340,123709890977992),(1341,91277847263391892178780174),(1342,7933032307878446350474),(1343,138553499271261),(1344,7651246166),(1345,102816753819802),(1346,3911169165217732329512),(1348,101716906614956),(1349,153521491862228812826698629134),(1350,1135020363647705166),(1351,100067639034008),(1352,1918659564040838266886),(1354,1013430327178813600),(1355,1085491220020134095),(1356,12349317273),(1357,123709823844509),(1358,1540278906014588953),(1359,1842036576742637608),(1360,129207784136843),(1361,93469629595694),(1362,10201014327),(1363,8855328947281171587153),(1364,1058466322848465038),(1365,981870491076845706),(1367,101166815117457),(1368,5755960661781489606698),(1369,123707407589521),(1370,1139543212648317098),(1371,139104597319837),(1374,1139543212648169648),(1375,123709823770777),(1376,16980344949),(1377,8302030243050049241230),(1378,139104060448987),(1379,70730204160208885702017159),(1380,9334966834837874622625),(1381,1139544862318485724),(1382,1139531116342493384),(1383,1094495120404332698),(1385,113813212414094),(1386,23019388990),(1387,968388282987135177),(1388,132506252378321),(1389,1085497268005109960),(1390,123709622509772),(1391,8929210537655118545042),(1392,133053457752237),(1393,123709555318944),(1394,1008905832602140705),(1395,1085494517682487497),(1396,123709823721632),(1398,977398780709625990),(1399,123157450194977),(1400,72846525437937515333279914),(1401,1058466322915647686),(1402,139104597319899),(1403,120410617782426),(1404,72846488530935822803460304),(1405,123709823754385),(1406,1835191),(1407,9003065067944904376434),(1408,38689574245281106435366974),(1409,4612122917624525439038),(1411,1859799),(1412,8634067138824709456076),(1413,1139543211977072800),(1414,1135037413930541228),(1415,132506990739625),(1416,9335043412526429175960),(1418,123709622419609),(1419,9298244509318241820880),(1420,134702725243050),(1421,12765709902292852490266),(1422,11745239073),(1423,1139539913509298381),(1424,7896026202251344011343),(1426,101166412464273),(1429,8670987639222433071242),(1432,139103322103961),(1433,76171182131347190535807180),(1439,8634058125577939419334),(1440,11812470841),(1444,130307229155533),(1445,1612350795918622790),(1447,101716839465128),(1449,8671005660219488985293),(1450,1058469622188753101),(1456,132503232192680),(1457,1085497268139098280),(1458,123709354016928),(1459,8670983144970466771151),(1460,9298244509318241714380),(1461,98416425255046),(1462,11585037196439035723823),(1463,1135040163111411824),(1464,3911169165215450349574),(1465,4206317070394803175430),(1467,132503567597721),(1468,16174522521),(1470,1310769),(1471,139104060121269),(1472,1310777),(1476,134702590992556),(1479,9298240006267967611082),(1480,12322934001327489499150),(1483,63140926257732844179407098236942032968),(1484,139104396083376),(1487,37783101318056363772248104),(1488,15200837754806436823120),(1490,309517956997911143298609086504),(1497,1139543212648308955),(1498,14020088509202183315548),(1499,1085497266998477000),(1500,16174547089),(1501,132506990485703),(1502,132506990485680),(1503,132506722107537),(1505,130305953980587),(1507,1630361895557636173),(1512,8929215044004330766538),(1513,8929282601297611768013),(1514,1085491220020101280),(1520,1085491220020125856),(1522,9298244509318174744777),(1523,599233709255209296722970951818),(1525,626470808782878213465190285513),(1527,121510733349021),(1528,132503500464273),(1530,16980541533),(1532,2877773149089082458118),(1534,1085496717980852429),(1537,139104463184045),(1539,9335137998015416770772),(1540,132502963167313),(1541,132502963200081),(1545,986402131404865678),(1548,1085491219214500000),(1551,8486479672687237652682),(1552,1058466323519676623),(1555,139104597401773),(1557,8929215044004330725581),(1558,98967322099857),(1562,1040445877025063113),(1563,1711436585595797564),(1566,12349284497),(1567,1612345298024587305),(1571,121510599155912),(1572,1094495119531794579),(1574,1085485721589465289),(1577,623994626214575608730402488462),(1578,132506990731433),(1580,623994626214575612029004538056),(1582,83568722632727),(1583,932341891634348167),(1584,139104395952333),(1585,1139543212782157992),(1586,100067437764751),(1589,936862535436583047),(1590,12618090910408166268950),(1591,12987016787981905813536),(1596,139104530170037),(1597,139104530301109),(1598,599233708074473546525510582444),(1601,9335142492817742848157),(1602,9335137992516986142927),(1603,1139544862251368625),(1604,1507377),(1607,4612213001713512677416),(1608,12147990681),(1610,1058448728716075162),(1612,114852675792881974466011165),(1614,123709890822301),(1616,139104060448981),(1617,120409073991837),(1620,129205167055002),(1623,932356186829086859),(1624,981904030141407378),(1625,8486322025257252274310),(1626,896312544523829383),(1630,73753109108664451860971698),(1631,933990),(1633,68010194898114104391893144),(1634,133603213615274),(1635,71032730812578761746538634),(1636,12148015257),(1638,133603213394067),(1639,932341891634348177),(1640,119857237680263),(1641,109413622153383),(1642,990879889489027212),(1644,134702188298408),(1646,12550750355),(1648,16443400372),(1649,66196547657538609962229900),(1650,132506990543023),(1651,916151800327122249307646722098),(1652,85771571437601),(1656,96768164479022),(1660,1103514961828012178),(1663,15975159617400802197518),(1664,579425458483194356600140841094),(1667,102816082509963),(1669,8117382631936224346265),(1670,267427389981714203185978359822),(1672,1058470171944542378),(1673,1666447868322136114),(1678,129204025663563),(1680,108202698242195238399959087),(1681,133603213615258),(1682,16174743725),(1684,111829881506892948957519927),(1687,8486511180284925698087),(1688,9335146996416699236506),(1689,9298244509316563935374),(1690,1049465171377447046),(1692,1035947225669755014),(1694,13651113095330943262770),(1695,129207784546474),(1696,79170139185167),(1697,113259361722383),(1699,138553095626845),(1705,16980475997),(1706,16979435613),(1707,10805714972),(1708,1824007880823758854),(1709,102816149790890),(1710,76473450479738993033724076),(1712,133055739748507),(1715,108203104088588605979025455),(1716,139104463192244),(1718,13651725584879661310007),(1720,1139544862251368629),(1725,995415378779332754),(1727,8855450582408893153424),(1728,102816753819818),(1729,1135026963334570077),(1732,94569275588761),(1733,702645111263797276),(1734,981868288160776281),(1735,1085495068646342832),(1737,1080963428250927248),(1739,1013422626838913172),(1740,8634062630277010899082),(1746,1139544862251368620),(1748,9335133468024087371936),(1749,132503500431505),(1750,1058470170803527855),(1753,13577938607485915627568),(1755,1135028616763613340),(1756,96768768532615),(1757,9298172442926029996188),(1762,835670),(1763,623994626140594960057253593254),(1765,130304208887976),(1766,123152886276113),(1767,132503232192687),(1769,85772108308513),(1772,1139543212648358057),(1777,1053939631262097546),(1778,139104396075228),(1781,132506990485677),(1782,38689574240771459292577806),(1784,1892438),(1785,15502942297),(1786,1085491220020134100),(1787,139104597450987),(1788,16174546960),(1789,117654254460953),(1791,16174743598),(1793,101166882201745),(1796,990912328639144093),(1797,1099002567986659442),(1801,13355929156955920621615),(1802,1058466322579603590),(1804,101166680875153),(1806,1058466322915647630),(1809,1499222),(1812,123159664853081),(1813,16174522513),(1818,96768768655499),(1821,10201276503),(1822,1085491219280551951),(1823,1892466),(1824,128104850071694),(1825,8634058125027780444298),(1827,8302025744398761451680),(1828,1013428127618662560),(1829,14362542169),(1831,13208386729564038815782),(1832,1058466322848104590),(1837,8744810635517526139046),(1838,581901340037648775830119596206),(1842,10805313552),(1845,88518270001231),(1850,1499250),(1856,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c43484ef0eb1 0x1f0c003803f113a 0x1a843068bd08153 0x153c57a8ac501fe) (w 0x227c56a80b4817b 0x22a405e886909de 0x2a440483310d52 0x87c44e800706f2)) (q (w 0x2e4009801f0286 0x255412940a9807e 0x7c10f89e91142 0x2a471480b90336) (w 0x4dc387403f807e 0x21a44508881033e 0x1f0c44e8c8306f2 0x39445482ff027e))) (q (q (w 0x38a416d86df0a5e 0x7c54789e5145e 0x2a610f803f06b2 0x28bc0548921113d) (w 0x394454813f113a 0x2a0c10f814d13ca 0x2a3c16d86df0a5e 0x2a601f8359003e)) (q (w 0x176c224837f15d9 0x4c66881e1137a 0x17c6f1860b04ce 0x15945bf8d811506) (w 0x189c16d8af50dbe 0x2a3c4f2835b03f6 0x87c01f8359003e 0x283437540138152)))) (q (q (q (w 0x183a01fc2571386 0xfa054c62f0602 0x33443dd88111a86 0x7d40e1829903c2) (w 0x225452a81c518ca 0xd5c135801f13d2 0x265c1ac81b1036a 0xfe009821f0286)) (q (w 0x2e666883870f75 0x273c436891b0081 0x1f9c32b85db0172 0x2024196874505aa) (w 0x70c07286b50152 0xd5c52a801f052a 0x265c1ac803f036a 0x2a6009821f0286))) (q (q (w 0x24ac1c7846f0849 0x29342ed86350c1a 0x229a05cc6b50156 0x3ba05ec60d0ed2) (w 0x2f466e86171c2a 0x11bc21388551a86 0x225455086350122 0x202417c8da481ff)) (q (w 0x2e4354839301fe 0x350c05e40b9945e 0x1834436842910aa 0x2440078cdd019e) (w 0x2e41b286411542 0x273c4f48895145e 0xa640ff8d9304d6 0x276c0328acc8173))))) (q (q (q (q (w 0x2c00f86b5070e 0x338436c852480cb 0xcb4306806501ba 0x334414c81ff1b26) (w 0x6d40d8803f0172 0x2a400f8a5506ae 0x87c0a1899706b2 0x48436f403f8026)) (q (w 0xcc452686170cfa 0x364c52a801f007e 0x6c41ab821f0152 0x4c0a1899706b2) (w 0x369433e80aa807f 0x87c0a1803f1012 0x19f467c403f8152 0x12e41b5406581b6))) (q (q (w 0x2024307852107ee 0x1b8436e84b100ca 0x6d452a801f007e 0x87c0a1899706b2) (w 0x1f5c37e403f8026 0x264c6a189f50856 0x364c1808877040a 0x35a429784b11632)) (q (w 0x225452a86e10dba 0x6d40cd835704d6 0x50c4cb83590362 0x90a032c013043e) (w 0x174c032862f0c16 0x19e42dc85b70b96 0x265c1ac81b1007e 0xfe009821f0286)))) (q (q (q (w 0x19637b875b06e5 0x9ac42788a71142 0x47425580408153 0x42c004856b0972) (w 0x1b746fb86391bc6 0x39416b82b305aa 0x2a414a884911a2 0x6c401f83350666)) (q (w 0xd5c1ac819b036a 0x4c4f48a55132e 0x4e00f821f0286 0xfe4a985e517c1) (w 0x153c585845b12a5 0x2a6124851c8083 0x70a055c80f1149 0x250415a81fb02aa))) (q (q (w 0x4c198835906b6 0x2ae102801f0156 0xd7205ccd8106b1 0x70a05ec29514b6) (w 0x81405e8a0f0172 0x2ac0fe8a0f0156 0x229410780ab05fa 0xd6c6c08a888157)) (q (w 0x2a45178a0f06b2 0x2502054c2050156 0x2ae009801f0d56 0x350c44581cf0b05) (w 0x153c62688a3113e 0x2b2409886af0a5e 0xa5442486ab11a2 0x2ac692835704d6)))))) (q (q (q (q (q (w 0x4c1988335029a 0x1b9c0db88990cd6 0x83c05484ef0f86 0x2a65068205114a) (w 0x2ae03984271a85 0xbcc0e784c306f1 0x21a44d2830905e2 0x2ac12a8757112e)) (q (w 0xa5c135801f0dce 0x2e61aa85c7036a 0x228c56e83830f21 0xbc417981cf06f2) (w 0x7c44b81b50dce 0x1aa400982c0817b 0x238c6a188a30712 0x2f43b789c304aa))) (q (q (w 0x1b9c44b88690612 0x33e0da829b003e 0x1dac15d87790651 0x33c15980bd1132) (w 0x9ac14b85c70172 0x2bd444f81af06aa 0x225c0da88690612 0x2e6424801f0536)) (q (w 0x2f62b086390dc5 0x2f405c8b4f06b1 0xa4466c8a0d0152 0x2e6277866b052a) (w 0x31f205ec3650311 0xb4c00f82bd1076 0x228c0e78a8a819f 0x2046a188970dce)))) (q (q (q (w 0x13bc354831b0406 0x28340da81b7019e 0xd6c1ab82ff05a6 0xa6c0548249003e) (w 0x109205cc66b0172 0x11c449940cf88aa 0x228c44b8cbd11c6 0x227436c898f04d6)) (q (w 0x2eec1c083a706f2 0x2cfc147836d06fa 0x153c05c80a9003e 0x15843ce89bd0aba) (w 0x19ac502889b0cd6 0x2ac1dc81c881bb 0x2b7424683a50eda 0x186431c88090dbe))) (q (q (w 0x20432e85fd04d6 0x2cc422a87ad152e 0x226c33580b90492 0x1abc03340e581ba) (w 0x2a5c1d88b11152e 0x374072889b1662 0x1a5c50740678cd6 0x7040de80dd9a4a)) (q (w 0x19c50640e5803e 0x3fe285880880cf 0x1812085c6ab0025 0x1fbc301412188d6) (w 0x1b9c0e785ab04b2 0xd5c0da831a826b 0x31ec09bc01f06b6 0x224a09fcc7b16c2))))) (q (q (q (q (w 0xb741bc82ff0d52 0x11c4249879d01a6 0x1574355889d128e 0x70c34e8c7915ea) (w 0x18ec05c801f0f06 0x1024506813f0c72 0x224a0a1c66b00ce 0x34c16e82ff06f2)) (q (w 0x124c56c89d50f3a 0x1aac44e894708e2 0x1a7463c8af50aba 0x19c20480b9003e) (w 0x50c0e1866b141a 0x283409f863b0c72 0x318c335413f8cd6 0x1b7c16d83568287))) (q (q (w 0x145c45241558cd6 0x626033866b0576 0x23c443983090431 0x7c0c488b511e6) (w 0x202444c41898c32 0x27543ce8189033f 0x15742b286d915b2 0x9240aa852f0a9e)) (q (w 0x19ac31c863b0172 0x4fc4548143141a 0x2294240889e8287 0x350c12a875509f6) (w 0x19c20480a90dce 0x50c14b826b0c32 0x2b74350894882ab 0x6262a78af50b3e)))) (q (q (q (w 0x214c1e1807b1a19 0x6240aa88cb118a 0xa5c3c188090386 0x18ec31c814304d6) (w 0x2a412486e70c32 0x19c204866b0172 0x67a0a1c13f141a 0x19ac05c82490a16)) (q (w 0x6dc5dc4155827e 0x281c31f889e8313 0x9ac6a182550eaa 0x153c3538b7f06ae) (w 0x328436e812b0a5e 0x102405486e70dc2 0x19ac506818900ce 0x4ae09f814302aa))) (q (q (w 0x1ec71e8e650b45 0x2c24374413f8afe 0x10ac36f8121094e 0x27546c786190c72) (w 0x10242f88c5512f6 0x22a2090c295114a 0x4d41b3889f03c6 0x226430c83110902)) (q (w 0x9244048b99017a 0x22940de84090172 0x73c12c875509f6 0x19ac03381211146) (w 0x28340958295112e 0x2a605486e7003e 0x2a4188855d027d 0x283414a8067017a))))))) (q (q (q (q (q (q (w 0x19e277866b0256 0x13ba054c69d1ae1 0x22205cc06704be 0x301c5f585ef1776) (w 0x15944de8cd915b2 0xa5c63d8ca10a9e 0x9243178de51bee 0x19ac05c80670382)) (q (w 0xa4425a408989de 0x22403384ef0386 0x14bc23d40898cd6 0x13bc14a84b48173) (w 0x19e03380890cd6 0x2832044c1b50fd9 0xae472d406780ce 0x2f60338895003e))) (q (q (w 0x79c6dc802f09b9 0x19c44a828b003e 0x24c52e83be805f 0x167c25f84551612) (w 0x28f44f98ce106d2 0x42c0ee8e350d4e 0xd6c0d781b7003e 0xb6c09b81f70dc2)) (q (w 0x22541ab8a0d0dbe 0x2734277409380ce 0x19c44a8357026e 0xd5c3598093141a) (w 0x33440cb88cc8127 0x36042fb802f00be 0x87c35786db1506 0xb4c03388950406)))) (q (q (q (w 0x8c42e780bc805f 0x198410181c3005e 0x6bc0db84b50cc6 0xd5c00f81b51492) (w 0x22541ad859b0b32 0x2834049854f00ce 0xa2c277402f89de 0xbe0338895005e)) (q (w 0x19aa033c9e11129 0xfe43b6402f805e 0x1b2440f40938c86 0x1bac3f986011602) (w 0x2f601783c3000e 0xdd43a8839f07d1 0x181c109874d0e96 0xbc3cc87e30786))) (q (q (w 0x4862b0828e8217 0x2672095cdb70181 0x325444a41358182 0x3a6074800e826f) (w 0xb640cc840100a9 0x19bc03d8184827f 0x5563458df68287 0x13d450087770e4d)) (q (w 0x1abc0094185805e 0x12f427a85768313 0x6dc0d888a110d2 0x65e6a182970336) (w 0x22a20cfc69f1151 0x199c35341c98d3a 0x7864c488a883bb 0x22a20f1c6670b71))))) (q (q (q (q (w 0x199c15f41e78d02 0x7ee333849683eb 0x1afa0fec69b1151 0xbc36041ff805e) (w 0x86624488a88427 0x22a210fc6670929 0x1a1445442438922 0xa3e017865284bf)) (q (w 0x1b4214cc02f0c9d 0xbc36b42a3805e 0xae60178650856b 0x1b5215ec02f0b21) (w 0x199c35a42bf805e 0xb5e01786548583 0x16da16ecacf1151 0xbc39342f38cce))) (q (q (w 0xbf6017874885f3 0x26ba180c02f0eb1 0xbc3ad4315805e 0xdce017877c8653) (w 0x1d021c1c02f0bd9 0xbc3cc4389805e 0xe7e017879a871f 0x1baa1ddc02f0fa1)) (q (w 0xbc3f243bf805e 0xf16017873e8787 0x22a21f4c66717a1 0x199c5e944019892) (w 0x10fe0178846882b 0x22a2223c02f1009 0x199c6b0445b9a62 0x11960178dec88bf)))) (q (q (q (w 0x22a2235c02f1035 0xbc40f447b999a 0x12263338b6e8903 0x3ca246c6671ad1) (w 0xbc2ff40f38cce 0x1256017883e8923 0x210224bc6670fbd 0xbc17044cb805e)) (q (w 0x1336017884285c3 0x14ca270c02f172d 0xbc2b944ef805e 0x1426017884489eb) (w 0xada250c02f0941 0xbc1f542b78cce 0x145e3338c0287d7 0x25e228ec6871151))) (q (q (w 0x199c2854533805e 0x15ae017884a8a17 0x21ea2b8c66719cd 0xbc64c4573805e) (w 0x15ee33388568af3 0x27a2c1c667119d 0xbc190409f8cce 0xe601c88a88643)) (q (w 0x1b922c6c6711151 0xbc14e458f805e 0x16460178920853b 0x25022c9c66717cd) (w 0x199c52645998cce 0x89e01782268b37 0x33e22dbc66712b9 0xbc51b45b98cce)))))) (q (q (q (q (q (w 0x175601789dc8b8f 0x181a2f2c02f1449 0xbc38845ed805e 0x17de33389fc8be3) (w 0x44a2fec667138d 0x199c6154113805e 0x181e017879e8bff 0x5ea304c02f0ea5)) (q (w 0x199c25f417b805e 0x182e0178a6a897f 0x12b230ac02f14e5 0xbc15744ad8cce) (w 0x189e0178964855f 0x2902316c6891151 0x199c17d4639805e 0x676333819c85f7))) (q (q (w 0x22a231fc66715bd 0x31e445445018a02 0x193e0178b208c93 0x23d2063c02f018d) (w 0xbc1f94651805e 0x194e0178a0087e7 0x4c232ac02f0fa9 0xbc00141318cce)) (q (w 0x195e0178ab08007 0x22a21f6c3ed1151 0x3314454466b9a46 0x103e017840e8ce3) (w 0x22a233cc02f1405 0x199c084467d9246 0x3ee07d88a88213 0x2b820d1c02f0345)))) (q (q (q (w 0xbc3e246818cce 0x7c601781f08d0b 0x282083c667020d 0x31ec454402f805e) (w 0x3fe33380fe8143 0x2672054c0a91151 0x35fc0fd46679316 0x1a1e2d58a3483f7)) (q (w 0x240a344c1bd14b5 0x27bc19a469790de 0x25141dd447b88f6 0xc9a34dc0070a72) (w 0x55c29c83430922 0xefc2d58722864f 0x1c46c88db0923 0x17c40ed86028d3b))) (q (q (w 0x23ba0edc3bf0fe6 0x1c0ed469f89ca 0x17c600385f083b7 0xa3a351c0070775) (w 0x1a9e45388a112aa 0x228c4528a211c25 0x33540ba81948d53 0x1aae2ef8e4e82eb)) (q (w 0x1942240c0070901 0x117c10846b5854e 0x150c01b46bf89ba 0x149425183e88d83) (w 0x1b464e5838e8947 0x9ac3e446d398da 0x190620386408dab 0xd7a0a0c9970281))))) (q (q (q (q (w 0x391c54d46d7932e 0x113c72446db835e 0x6bc36d8c9d0ac6 0x158e3578378889f) (w 0x32722afc55f0b41 0x14d411d46db8a0a 0x276c31d8dea8dcb 0x283a373c63b0dc2)) (q (w 0x84444e46eb8336 0x17144ac83be8ddf 0x6d425c81868deb 0x7043708d250636) (w 0x283c148863b037a 0x39607286e705be 0x9e0de8215004d 0x374a0c3c28b0969))) (q (q (w 0xd3c14b88a10dae 0x199225cc6eb0336 0xb9c36b463b8336 0x12e40cd863b0dd6) (w 0x321c16d81dc85cf 0x159c0cd835b06b2 0x10442ce41dd85ce 0x2a0225cc19b13b2)) (q (w 0x70c51f895511d6 0x9ac45984c50632 0x12e444a835906b6 0x77405483890eba) (w 0x1c297819b1132 0x2294173801f112e 0xb6c36c81168153 0x4c1ad8359190e)))) (q (q (q (w 0x159c173819b0152 0x45e27281d48153 0xd6417f8211113a 0x38fc45180070336) (w 0x2bbc25c41dd914e 0xb6e0cd889507de 0x12e60e78b8104f1 0x1c0cd83890ee6)) (q (w 0x1dc0d244c58986 0x185c39d8d59040a 0x17ec00385ad0fb6 0x397444d40778b52) (w 0xee403b85bb00fa 0x34a408d85150b52 0x131444e859108f2 0x227c0bb852f1132))) (q (q (w 0x1e9c1c4875d0492 0x29441dd87c10f6e 0x130a03bc007071e 0x9ac2cc820511c6) (w 0x1dc009835b06b2 0x77416d83890eba 0x1c173819b0152 0x1de2ad801f112e)) (q (w 0x1c4a03ec5651142 0x55c080878b025e 0x392444e80131132 0x227c419888108c6) (w 0x153c2b0813110d2 0x225c03e852f0336 0x374c45040a9803e 0x1f603e80a90237)))))))) (q (q (q (q (q (q (q (w 0x122c28b81c5142d 0x4c1c482ff0ee6 0xe8c1d786af019a 0x2c543ce80f1075a) (w 0x66c0e08a0f137a 0xd3c2b0855d00fa 0x2a600f8897000e 0x1f40cd803d1b11)) (q (w 0x1f201ec34f0152 0x7d201ec03d131a 0xccc0c982d501a2 0x23e418487468153) (w 0x189a066c1010da6 0x1b4c346874705ca 0x21ac439887f08f2 0x4be528838e81e3))) (q (q (w 0x189a0abc5370629 0x186c248419388f2 0x7061dc8b02834b 0x13220eec79d1065) (w 0x227427282db8da2 0xb5e2ee82d6862b 0x169a231c5511061 0x2afa0d9c4570366)) (q (w 0x47404b8a27136a 0xb6a22bc01f01b2 0x11c407b8007134e 0x115e22b82db913a) (w 0x213c4538dcd102d 0x35ec55f448b914a 0x7c06c8457012e 0x13142378a26898b)))) (q (q (q (w 0xda41b3801f023a 0x11be06c84570926 0xb400483e30851 0x70421444c5804a) (w 0x228444f88ab000e 0x11bc54b84c51596 0x474012802d08e2 0xda46bd8cb1003e)) (q (w 0x36422b8493094e 0x35ec0d982da804b 0x25c22b80251962 0x1b0a012c01f01b2) (w 0x92016c257051e 0x21c4455402589b2 0x2ec26640d99a8e 0x23453688950367))) (q (q (w 0x29c21141c180e6 0x304a053c4870e2e 0x9d445942db87b2 0x216c47d88c711fe) (w 0x8ec3ae88b711fa 0x73c4a644238712 0x269445188971132 0x135408e4457871e)) (q (w 0x2a62237c01f0012 0x7c00481150276 0x52c03589968277 0x2408a81a70276) (w 0x2a62035c46f003e 0x2408a806b0272 0x6cc451406b803e 0x4ee26688a28273))))) (q (q (q (q (w 0x84417e82a71131 0x2a6400380f705fe 0x47408a806b02ce 0x7c44b801f0012) (w 0x4561f7889480d7 0x2a620a5c3191341 0x1ac48f41b396ee 0x28ac3188a5e80d7)) (q (w 0x6642038bb688df 0x38ac2378355027e 0x1abc1b2831b05b2 0x4fe00f8a4918c2) (w 0xa543448631161d 0x283c0e141998406 0x66409f81a7062e 0x112c629413f98c2))) (q (q (w 0xd940398d4307a2 0x7c09d88968637 0xd5c1358bf10636 0x4ee1ab88910d5e) (w 0x4ea18dcbfd0f61 0xb0209dcc61027e 0xfe42f4413f803e 0x15f40e143558896)) (q (w 0x10bc1aa84210b9a 0x316209fc44b027e 0x112c1b28e3f10c2 0x70a09fc13f06ab) (w 0x7c6308e8101ba 0x2284017884e81bb 0xde4714889b1146 0xd745f8819b034e)))) (q (q (q (w 0x7c44e82950d12 0x28ac31e846e805f 0x4fc630802f1092 0x172c5b1402f81ba) (w 0x179444d40dd98aa 0x38a409fc3791146 0x6641ae81a7000e 0xc6c06e88491456)) (q (w 0x2274017863107a2 0x28aa017cc61003e 0x50c67f40dd837e 0x2520a1c2e10712) (w 0x1c0a14095812e 0x184c1028895012f 0x9ac1458adb07ea 0xbc715801f01ba))) (q (q (w 0x3761e8863106ca 0x1c07880cd112d 0xda41e983e8819b 0x37471f8e29019a) (w 0x3244630801f113a 0x33444e40dd805e 0x38a471f8c61003e 0x173404a40f19922)) (q (w 0x1974007828b0b9e 0xf541fa81650cc2 0x3c42c183e907f6 0x32440218369003e) (w 0xd9401781bf1c56 0xb2448040439c7e 0x38ac6488c61000e 0x38fc02185ff005e)))))) (q (q (q (q (q (w 0x7c16083548087 0x4fa04ac04301ba 0x38a400f889d000e 0xbc6488043012a) (w 0x38a4066402f8276 0xe5c71f81c31922 0xa4414a85590ad2 0xff45db889d0672)) (q (w 0xbc00f840306ca 0xbc0d78ae2805f 0x1be419d833e805f 0xa9c0a9814f092a) (w 0x10e0e381cd0d6a 0x32fa04ac10114a5 0x2a7405a85730b7e 0x21a41bc8309012a))) (q (q (w 0x1edc1c4877305be 0x175205ac0070776 0x336434889d06f2 0x227445089550d09) (w 0x227471d80b481bb 0x3c66488410816b 0x38414d812f0ce5 0xac433883310b52)) (q (w 0x22ac41688a512fe 0x226445380070492 0x4bc5778064825f 0x229c4aa81c3109e) (w 0xa2c141828904fe 0x196450800704d6 0x170c33b836d1495 0x4ee2a885a6825f)))) (q (q (q (w 0x2ccc1eb81e50e65 0x50e3a281f4827f 0x225a0b2c78710d1 0x1f400f80e10782) (w 0x24bc19482f9103a 0x85a0ccc52f10d2 0xa1444a41bd837a 0x37600380dc83cb)) (q (w 0x85e16382cf0325 0x178c2e1839903fd 0xb3e003838e850b 0x2ad216fc9bb1bc9) (w 0x2f0c37042238446 0xcee00386f48637 0x1a1219fc4e501c5 0x139c0714355800e))) (q (q (w 0xa1e143866281c7 0x24321b2c44d0b29 0x73c04a43698b56 0x1b6c4184095800e) (w 0x168a0d4c1a90abe 0x95a1c7ce490ac2 0x1c12a4257800e 0x946003825084ab)) (q (w 0xbd212cc00704b1 0x1c17842f5800e 0xbde00382f685e3 0x2c0a17cc00705f1) (w 0x1c3a34397800e 0xbf600382fc8777 0xca2180c0070601 0x1c1b94329800e))))) (q (q (q (q (w 0xe26003838886e7 0xefa1cfc007073d 0x1c21f43bf800e 0x94e003825287a7) (w 0x11aa1eac00708c9 0x1c11d43f5800e 0xfe600384ec8477 0xb821fdc0070f65)) (q (w 0x1c27742e1800e 0x100e00384a087fb 0x75215bc007056d 0x1c43841d5800e) (w 0x1046003883c880f 0x15ca1f5c00707d5 0x1c378443f800e 0x119600386f28897))) (q (q (w 0x163a019c0070065 0x1c2c8446b800e 0x124e00388ea88df 0xd42185c0070615) (w 0x1c2f64351800e 0x129e0038a1e8943 0x5ea262c0070c0d 0x1c157417b800e)) (q (w 0x13560038626855f 0x194a0cec0070339 0x1c40b44ed800e 0x68e00381a289df) (w 0x7c221ac0070869 0x1c08541f1800e 0x4ce00381328217 0x122a0c2c0070309)))) (q (q (q (w 0x1c22b448b800e 0x145600386c088af 0x69208bc007022d 0x1c06c41a5800e) (w 0xde003803681b3 0x108a18ac0070629 0x1c3724423800e 0x124600384908ab3)) (q (w 0x29ea016c0070059 0x1c0cc455d800e 0x64e00381928333 0x27e2003c007042d) (w 0x191c0bf4217803e 0x15861bf871e82ff 0x3425b88870c7d 0x1ac47118e7507b2))) (q (q (w 0x1cc042830a896f 0x304c1ed8d008617 0x244118183160e 0x159e04684b707b2) (w 0x32bc2ec80b71825 0x2404685670df6 0x243c428408d87b2 0x228a05bc8bd116e)) (q (w 0x159e453884f12a2 0x229405d89551b65 0x20044508569914e 0xf6429545738652) (w 0x163e40385668afb 0x228427284c70f6a 0xa4433144c7912a 0xb240a48997098e))))))) (q (q (q (q (q (q (w 0x47444e819b011a 0x34e469a836d096e 0x3423883a9083a 0xb6c04280090726) (w 0x66c07a88328523 0x4ec148852c81eb 0x34e41b383a901ea 0x2141ec841d0726)) (q (w 0x24006811d0336 0xb207ac2db096e 0x1d7440088ff1232 0x22541c483290926) (w 0x10ac2b986130c32 0x6542978bef076e 0x22540a483190bea 0x227408e805b00e6))) (q (q (w 0x340048325096e 0xb241a78ce310ee 0x66c16d8053010a 0xb604680f507b2) (w 0x4760c7813d1531 0x47401683ab0e3d 0x234164834f06a6 0x66c16d8053010a)) (q (w 0x12a4661402d81ea 0x154429381911536 0xb6c02983d908c6 0x1e7207ac02d0336) (w 0x47655f89b50a9a 0x21401680f51066 0x26d42b0402d85b6 0x38fa07ac08d14f2)))) (q (q (q (w 0xf64006802d0c7e 0xc2c2b48d2e805b 0x20040ca8bef00ba 0x27ac1c483290eba) (w 0xcd467186af05e6 0x2254164834f064a 0x14c02d8085011a 0xb416e819b05b6)) (q (w 0x772029c4b707b2 0x1762a889b50a9a 0x17429388d50b45 0xf640cd802d00a6) (w 0x228a016c2db010a 0x343b688970382 0x15f407a84b707b2 0x4e444b405385b6))) (q (q (w 0xb6c03980f5010a 0x15f425b808d112a 0x4e60f383da81eb 0x14c1d380f516d2) (w 0x152c4da8a79043e 0x342be854f0a9a 0x26d456b83d90a5a 0x14e1ec857d14f2)) (q (w 0x108421583350845 0x121c02d808510ee 0x14bc35782f307b6 0x14c1ec82dd0a56) (w 0x23444a82db005a 0x2ea02dc4d7096e 0x16c2964085810a 0x91c042405b87b2))))) (q (q (q (q (w 0xe243ae822704d6 0x1cc04688950012 0x129425b805b05b6 0x38fc1ec852d0a56) (w 0xf6402d800d0c7e 0x21402d8012810b 0x22ac27283fa810b 0x14c01680851142)) (q (w 0x14ac297805b113a 0x14b431f813907b2 0xb61ec800d00b6 0x17c1ec89091301) (w 0x22aa029c02d00b2 0x16e4508881094e 0x10ac2c28487159a 0xd3c48e84250df6))) (q (q (w 0xf640048737019e 0x216016805902d2 0x1eac1bb80150909 0x9cc44e8703138a) (w 0xb1c15282350f6e 0x1a8c19082e10422 0x73c35a83c3081e 0x228c44c88a7041e)) (q (w 0x2142868897114a 0x225425b804500a6 0xb40b7814d011a 0x1cdc067834e808b) (w 0xb402c816907b2 0x21671f804480a7 0x22ac2d48d131599 0x22941758a5107b6)))) (q (q (q (w 0x226435a82a7059e 0x14c45380851102 0x5340468895112e 0xf6448e816f02d2) (w 0x14e25b802d00b2 0x2282042c6ff073d 0x2b345b388ab0ffe 0x2864042867708e2)) (q (w 0xf6c30985a90c32 0x225435a82a7114a 0x247402f814d011a 0x225c02984250856) (w 0x220402c83d9096e 0xb40b7889902d2 0x3a016c0451c7e 0x912022c02d045a))) (q (q (w 0x13b417e86a30cda 0x2722029c3090202 0x16614d82cf14a2 0x11202fc0fd04c5) (w 0x24c416740858e66 0x3d60f88490811b 0x1a8a080c58708dd 0x192209cc371082e)) (q (w 0xeec455413b8a9e 0x14bc3708a7e827b 0x6460c2886882d3 0xd420e0c5bd0ce5) (w 0x10cc2cd41dd8a6a 0xa2420d8ce883cf 0x13b210fc19b06b6 0xeec455807d1582)))))) (q (q (q (q (q (w 0x84400f88970612 0xc2421f407d925e 0x229c0ea84c2844f 0x177451488a6848b) (w 0xb3a123c43f03aa 0x2abc44a4263934a 0x1f603e88688523 0xa96103820d1521)) (q (w 0x2032163c3090775 0x246c62382951372 0x266c5f08c1909fa 0xc240ea429588aa) (w 0xb76195888085b7 0x1abc2b2808d0cf1 0xb646cb80550422 0xa2c17f81c3114e))) (q (q (w 0x27641ad83590506 0x66c58e883300ab 0x228216cc07d1142 0x2bea03ec1ad00fa) (w 0xbae27e8add0182 0xbac2d084490181 0x66c03e811b05d7 0x16cc4d1826680fb)) (q (w 0xb24419819b193a 0x912133c2d900fa 0x16845f084df0612 0x21a403e82c904ce) (w 0x1f600f88970336 0x4340fd806b09b9 0x327410883a3075e 0x15442d2844f12da)))) (q (q (q (w 0x79a035c4ff0b42 0x22ac01b88991352 0x168401e852f1102 0x7c03e806b09fe) (w 0x66c17582110336 0x66c18c8c2c807b 0x66c47b410d80fa 0x2c940e141e7821a)) (q (w 0x43608681e70336 0x228a0f3c54306a1 0x28430c8e3f0e56 0x43418b8c3c83f7) (w 0x2a14339410d80fa 0xf445042459476 0xf40868ae484cf 0x66c1ad42c980fa))) (q (q (w 0xd3a164c2c91092 0xf408682d99532 0x23b4482430b80fa 0x9ac07e858b0066) (w 0x2c1c1ad8a110776 0x66c45386af0422 0xc2c17f86c70592 0xf4086834f00fa)) (q (w 0x1b82019c03d1142 0xd6c18c806900ee 0x87c164819b06b2 0xcc455834f04ce) (w 0xce03e803d021a 0x225201ec679114d 0x133444a40698116 0xa3444a407d80e6))))) (q (q (q (q (w 0x18429183e281fb 0x162411a82b4821b 0x1e0414c82b90376 0x87e34a85eb191e) (w 0x110424986c90531 0xc1c18181ff043e 0x10fc4ef8801103a 0x87e272839f0652)) (q (w 0x10fa03cc0791129 0x24ea133c2531812 0xa3646f88af1056 0xfd2164c30904cd) (w 0x94200bc0170032 0x22520f7c1ef03da 0x85444a430b92fa 0xd4e2ee860a842b))) (q (q (w 0x227a1bbcca91129 0xf4c44f4393816a 0xe8e44e88a31136 0x1fa21d4c52f05f1) (w 0x1fc429d8431149e 0xbe412989cb0f4a 0xb3a1d5c2cf077e 0x9fc0de43af9396)) (q (w 0x36b444a41bd803e 0xf0e2728788876f 0x94a013c281004d 0x11e405e42818882) (w 0x288444f88ab114a 0x139420140bd913a 0x7f60fe858487a7 0x16a10fc5df043d)))) (q (q (q (w 0x285459f43d9897a 0x10b429f82bc87b7 0xfee57388be857b 0x100e2a788c31271) (w 0x103e53c89b51869 0x105e1bf84530841 0x10762f789e70cc5 0x1b7a211c32305ed)) (q (w 0x1b2216c54f095a 0x76c34e406d81f6 0x13ac278862a81f7 0x13c427044319002) (w 0x14d42ac878909d6 0x180a229c329105e 0x51a105c20b046e 0x187414c4147962a))) (q (q (w 0x14c43a8423787ca 0x118e426850087cb 0x12162268a0b06d5 0x212252c9bd1271) (w 0x182419f852f0856 0x21e04388948953 0x115469987bd019d 0x11c43458afe895b)) (q (w 0x1194218823a896f 0x8e41e644318652 0x1d3c1b183990742 0x357411e84b486c7) (w 0x112453c423d956a 0x29e21d0c1b70b42 0x2dcc25043cd8a0a 0x103c4af44c3841e))))))))) (q (q (q (q (q (q (q (q (w 0x13860da8976898f 0x70a27ec1af17c1 0xa0c144827f15de 0x9521aec19b06ba) (w 0xa961c4875d054a 0x11b2280c26b06bd 0x130a291c5a315d2 0x2d0417e45278772)) (q (w 0x82e2d7820a8a63 0x14aa29ac55b0dc1 0xb462ad853505a2 0x9ce139826f1389) (w 0x9ac29acb4105e9 0x158645981cf0ab7 0x15962148cb51965 0xc82140c4f10501))) (q (q (w 0x2272211c1cf0846 0x1742278c033043e 0x12522b4c4590116 0x2cca150c2a1067a) (w 0xf5c30784031692 0x2441458080867b 0x29e44648449074e 0x387457980850a9a)) (q (w 0xe9e22a802d0e72 0x20c135807d1585 0x11540d78c190b46 0x112610883788807) (w 0x119e23382971831 0x153654a87a31191 0x168c1e483b1162d 0x138414a8a950082)))) (q (q (q (w 0x107c60f43b188aa 0x266c2d183db1586 0x2caa1e4c455052a 0x29b4045824305e6) (w 0xb41eb896b1ca2 0xc8c5a082f087b7 0x1dcc266832104d6 0x15ce45181cf0712)) (q (w 0x15cc00ac01517f1 0x227c0ad83ef112a 0x26c20480c31132 0x9cc38585b08ae7) (w 0xc8c47181ef04de 0xbd417b82c5054e 0x56c44a8423039e 0x228c44f88a707de))) (q (q (w 0xe243b9875d1132 0xbda0f7c2cf0fc6 0x29fc0e782b5063e 0x141c44a86191156) (w 0xfbc14b845912ce 0xe243b981ef1146 0x17ec44c8329105e 0x7be0a683db0ae6)) (q (w 0x22c33b85a913d5 0xad64b58e5108e2 0x37c40828b711a51 0xb3415242c58b76) (w 0x1c742d6807f0ce6 0x140438487010fba 0xbdc17f81ed039a 0xfbc44a82c502ba))))) (q (q (q (q (w 0xad444f815902b6 0x7bc2dd8e3f054e 0x29441c487730bf6 0x102404d8899059e) (w 0x276413d41ef829a 0x5213dc08b0512 0x14d400ac0490186 0x73c459832104d6)) (q (w 0x228c1f78895041e 0x22641c487730eba 0x7bc45284090136 0x9f40278110854b) (w 0x1c640dd875f0e0e 0x10c2934111869a 0xdac440841702a6 0x22ac4e082d10aa6))) (q (q (w 0xbbc5b682350222 0x261c2ae81eb039a 0x1d7420480c3002a 0xe7c27d83890e2a) (w 0x83c2dd814d0136 0xbfc28040c3912a 0xa9c71f411185fa 0x1d744c38111056b)) (q (w 0x1c6c03f42cd8712 0xd040e381cd0e32 0xd343b98b6d05ee 0x14a203fc715041e) (w 0x1fc15381c78432 0x1cc02480050aaa 0xe2416888ab059a 0x2254107839f09f6)))) (q (q (q (w 0x102404d814d1132 0x27143ee820a859b 0x73408880430e12 0x1d744c3855d03d6) (w 0x22541cf84fb0712 0x1fc2a988aa863f 0xc7c0398005056a 0xb344408153029e)) (q (w 0xb413d88950186 0x102404d88990712 0x162dd814d114a 0x8ea003c0071be1) (w 0x16bc2898e130c96 0x9f40dd80070986 0x2db43ed8761046a 0x7ac0e682ef1ab2))) (q (q (w 0x102400a89870aba 0x13ec1c487150eba 0x5642dd88a5073e 0x82a003c89502b6) (w 0x35644e282a70fb6 0x15740f581cd0222 0x13ec1c4875d130e 0x5644a815b073e)) (q (w 0x2fe40e6855b04a1 0x22541078007002a 0x227c0ac815b07de 0x229415285bb000a) (w 0xe243b9875d03de 0x2284204809b1132 0x2aa40fb8cd2800b 0x22c1448ccf0522)))))) (q (q (q (q (q (w 0x8ea003c01f0492 0x29b4215822d0a5e 0x228a00acaa915e6 0x27ac2d485810ba6) (w 0xdb416787e3112a 0x228400a800700ff 0x146408c83e4800f 0xd2c1dc86190efe)) (q (w 0xb2c45386170c22 0x9e411e8205040e 0x226417985090b8e 0x1b1c4518895039e) (w 0xe04074803a8187 0x109c1b58379074a 0x3dc00f892d090a 0x227201dc365089a))) (q (q (w 0xbc41088273020a 0x9ac106835f05fe 0xec03984cd0642 0xfb42268507114e) (w 0x1a8c3e081770186 0xca440083890ee6 0xfbc44a81cf1132 0x2c1c595403b9146)) (q (w 0x10ac25d8595113a 0x14dc26583b905f2 0xec44089ab1286 0xff444c86a30f82) (w 0x8342e3403b87de 0x126c06287970906 0x25d4235839d0976 0x22ac53f80031636)))) (q (q (q (w 0x1f04204801f0076 0x22642fd86a3133e 0x1c44f88a107fa 0xee1f78895000a) (w 0xa4c45381fb0385 0x38641af826b052e 0x141c1b68a1c8187 0x132c1dc842b0842)) (q (w 0x1f0406188811356 0x1f8c19488010d46 0x83419040c3859e 0x126c212879700e6) (w 0x11ac215839d0772 0x29fc0018b1b12ea 0xa9c17f80c31156 0x73c01d82f705ea))) (q (q (w 0x1f04204801f1146 0xe243b986a3133e 0x22841fe88990bf6 0x22540028007113e) (w 0x40c6f8403b87de 0x14cc1a540c3858a 0x1dfc15382450d76 0x11fc1cb82cb0e7a)) (q (w 0x6ec3b387070796 0x5740e681ed0596 0x81c10680c305ee 0x38fc28482a70b8e) (w 0xfbc44a803b0b76 0x29441c487730812 0xff444c85fb059e 0x14003889f1142))))) (q (q (q (q (w 0x22742728246800f 0x228c2b0821105ca 0x22641c487730eba 0x228435a86511c7e) (w 0x225445280051132 0xee003802d04f6 0x30e4518b7d1165 0x83c1778b7d04a1)) (q (w 0x143c3628168818b 0x228444e83150c12 0x267c45286af113e 0x3141cf84fb0d46) (w 0x226410786510186 0x45445283890eba 0x1600380050076 0xf44298814118b9))) (q (q (w 0x34c14582a7113a 0x3c0488243091e 0x10ac4aa87330c66 0x14ac012852f0476) (w 0x2264016896b1ca2 0x12a444e400787ae 0x185c17986af004b 0x1a8c4cf85c7040a)) (q (w 0x9201dc3d71132 0x1a8c4cf80258422 0x53401d80248123 0x1e351899f000e) (w 0x18642158ce512a9 0xee429786010476 0x19dc238852d0a52 0xe7c27d82cf14a2)))) (q (q (q (w 0xc046648868804b 0x1abc058889d0386 0x8ac0128a211146 0xa9c016889513b2) (w 0x28c11d40259132 0x10c0be855d04a2 0x83c5b682d11102 0xe2438a875d004a)) (q (w 0x534427839f09f6 0x21a2012c899054e 0x14541e088810836 0x2254058c8ab01c2) (w 0x2284194881d0187 0x16ac36540c59132 0x2069c8a30d52 0x181408886cf0c12))) (q (q (w 0x57c03a804f130e 0x6ec06487290e6a 0x38451d8a670782 0x1dcc3ae86a3133e) (w 0xb3c5288329103a 0x83c124839f09f6 0x2db41a083430542 0x22641c48715054e)) (q (w 0x143401280c51156 0x6452884f1142 0x54c0a781050e11 0x1394440853d02f6) (w 0x1bc44e83250c12 0x267c44a89d90422 0x270444c802d0d46 0xd5444e4025829a))))))) (q (q (q (q (q (q (w 0x22cc19082110146 0x83c427804f9146 0x31671f80759132 0x270422d8395004a) (w 0x960a683890eba 0x25c4145828d16d1 0x22741aa842b12aa 0x7c44a8e3f0422)) (q (w 0x94c27186248193 0x28c44e870b0476 0xc84108826d04e2 0xd343ae88a31166) (w 0xe2438a8899041e 0x267c3048df081d3 0x38fc07441038d46 0x94082c8ab0192))) (q (q (w 0x1c452884f0002 0x24ba000c0051142 0x25540e182531992 0xd6c145827f0506) (w 0x198a012c6b5112a 0x446215828b051a 0x22741e98355114e 0x225471f82111146)) (q (w 0x1b1c0628119803e 0x9408283890eba 0x213c00388a50002 0x600288991142) (w 0x1e20d819902e9 0x2204265818712a9 0x1bc00340c5913e 0x27641798b1f0442)))) (q (q (q (w 0x1abc0664007912a 0x106c0c38955000e 0x227c44c801f018a 0x20c4534007912a) (w 0x225400388ab0e4a 0x213c44f86a3133e 0x8ec6aa828e800f 0x20044aa88a70176)) (q (w 0x5a4081406f8652 0x1bc317823d05e6 0x198a062c2491142 0x3ac1b58849076a) (w 0x21a40a4814501da 0x3dc13c82ff0252 0x7c4518457039e 0xbc08184df1132))) (q (q (w 0x229c26f842b1102 0x1c944ba8559078a 0x1c06288ab14fe 0x1dcc351899f0f82) (w 0xca441783890e2a 0x444f88a11132 0x372003c005109e 0xbe44a82110106)) (q (w 0x177432e81fd1bed 0x18bc11e85a90b8a 0x92416787e300de 0x31671f88a3039e) (w 0x13ac35b8a750885 0x1c9416787e308a6 0xc351899f12ea 0xbc0e780c51156))))) (q (q (q (q (w 0x17ec0038e3f1146 0x444f88a1003e 0x136a003c005109e 0xa2c5c486a70332) (w 0x22841ad835904d6 0x2c444a89d90836 0xbe4508899112a 0x16ac0e781f10b01)) (q (w 0xb3c3f188a30d52 0x316107839f09f6 0x144c26a870d0c09 0xe7c27d852f0a22) (w 0x83c36380c50206 0x34a066c899054e 0x3344558a7f0206 0x94092802f16da))) (q (q (w 0x20041c48715054e 0xb3c5288329103a 0x228444c839f09f6 0xd52012c8a5113e) (w 0x38fc44e80dd0222 0x2254450801f0422 0x2264107804e805f 0x10bc1f68584809f)) (q (w 0x14dc32488810386 0x39402781030a5e 0x227c1c4875d00de 0x28c190404f909e) (w 0x228a037c20f1166 0x29fc2ac806f0206 0x94017804f1156 0x227c4278007114a)))) (q (q (q (w 0xe243ae88991142 0x242a000c001000a 0x73c33786c30e4a 0x1dd43978914800b) (w 0x1c94455400790ca 0x9644f884f114e 0x225a017c0830af5 0x10c2000c01f0002)) (q (w 0x2074058404f8d8e 0x2252051c899088e 0x1dcc44c80a30972 0x229c25e804f0712) (w 0x17ec450889b1146 0x6cc434404f8002 0x38428a83c11102 0x2c64558447103a))) (q (q (w 0xbcc01788991142 0xd546f8404f809e 0x406ec4bd019b 0x37da075c8a1009e) (w 0x3946ec81c30f2a 0x3b4058889881db 0x13e450804f01d6 0x2274058c4bd06a9)) (q (w 0x12f453f823a81d7 0x1a340c98df081db 0x5543394105854e 0xbe2017c02f0b52) (w 0x1f6c2f087810936 0x38453386730b5a 0xaf41678a510aea 0x446351899f1156)))))) (q (q (q (q (q (w 0x1e3c348861f0e15 0x2f1c339849d126e 0x31bc2ef8281187e 0x229c1538a2108ca) (w 0x267c44c889b1146 0x1f8c19488010d46 0xe7c27d82cf14a2 0x23645468d3c8253)) (q (w 0x409488a48283 0x3ac35788a1009e 0x1b52075c8a10002 0x22545dc835b1a86) (w 0x22641c4875d0106 0x3ac0278001114a 0x125406980c4809f 0x13ec1678a51054e))) (q (q (w 0x139408940d3873e 0x12f444c8211113a 0x13c00088a101d7 0x36ac17f82668227) (w 0x193c21b884f052e 0x1394450801f0aee 0x228c0898211113a 0x4450889b1c7e)) (q (w 0x52c6c44001809e 0x7c44d88a30c9e 0x1f6c2d784a0809f 0xeac2f0840b06e2) (w 0x15d41aa84e50c12 0x2e62089c6a3133e 0x225a0a2c0a11092 0xea000c01f0002)))) (q (q (q (w 0xee1eb852b029a 0x213c00a808b00fd 0x14bc4ed890f0d06 0x2284351899f0076) (w 0x21a43578dfa802b 0x2e3c41a82f905e6 0x1a8c01d899f0a5e 0x5445583d7114e)) (q (w 0x5645388a10002 0x24ba01dc1a70321 0x14dc4aa82f90362 0x226401d88810996) (w 0x14423a879680ff 0x250c2e383fd0882 0x220415d84cb1356 0x92028c6a30f82))) (q (q (w 0x267c02881ab00fe 0x17ec20480010d46 0x227c45388a11132 0x1abc4944015802a) (w 0x28842ef801c80a3 0x150444e86af1146 0x243c397833f093a 0x69c42789551102)) (q (w 0x1a8c4cf84090362 0x229c14082cf0fc6 0xc040ea8dc4803b 0x74434892f0612) (w 0x228444c82a7114e 0x15e200ac001002a 0x1fe30d801d8a86 0x229c05884311b89))))) (q (q (q (q (w 0x1b1c2fd84bd1136 0xd4266837a8117 0x200c44a80bb1a82 0x139c27980a30f26) (w 0x6ac4348363109e 0x16c41a85590a7e 0x42fd808b1156 0x1a8c4cf87a70e42)) (q (w 0x8ec24e83291002 0x22844538465097a 0x4a201ac0151136 0x228401a88a501ba) (w 0x132c44f4015802a 0x255444c80911102 0x91a01ac1b1034e 0x228c413808b8612))) (q (q (w 0x7c71f892f10d2 0x3ac00a8001006a 0x1bba01ac8a1002a 0x229c00a86c707a6) (w 0x1fc6ab40919146 0x20bc04888ab0916 0x229c45183290bbe 0xd445280011132)) (q (w 0x1bba00ac0151c7e 0x54450403581c6 0xbcc0c3823c802b 0x1fe00a862f028a) (w 0x227427283a91bc9 0x1fe00a807f0d5e 0x220402d8c0b0039 0x20bc45582970356)))) (q (q (q (w 0x24bc16340918652 0x1fc45580a390d2 0x69c28a88808163 0x21444d40b18162) (w 0x15dc0d1852f0856 0x267c497865f02ca 0x24442788690d46 0x400a889900fe)) (q (w 0x225410388e281bb 0x127c135828b0ff6 0x10f430c82bf0cc2 0xd0c225842b073a) (w 0x220402d801d0a86 0x191c45180dd034e 0xe243ae88ab0bf6 0x2444278329105e))) (q (q (w 0x400a889900fe 0x2440588e3e8123 0x2264000807f1156 0x393c35c827880ff) (w 0x19cc1458867038a 0x31451082a7112a 0xe243b988a31132 0x1b1c1678a510fc6)) (q (w 0x1b1c08c409181ca 0x2441c4875d00ea 0x1d600a807f114a 0x6c4434892f0115) (w 0x1d6451800100ea 0xca440e80d30185 0x1bc064889e8117 0x213c440805b064e)))))))) (q (q (q (q (q (q (w 0x229400081b1034e 0x1d7435187c11132 0xca441783890e2a 0x322037c8ab00fe) (w 0x197c42788ab01d2 0x229444c808b00de 0x1be03f88a300ea 0x259c44086190039)) (q (w 0x22ac03782970356 0x2264194882f00ea 0x128200ec0150002 0x294433b847102a2) (w 0x244108406f859e 0x213c21b8355113a 0x1fc45280010362 0x1d600a801d1136))) (q (q (w 0x10ac42785dd177d 0xc242bb81a3087e 0x5403a8869125e 0x16a03ac01d1136) (w 0x6c40d3884f086e 0x112c27386ee8163 0x10dc42781ab1102 0x2c4434808b006a)) (q (w 0x1a8c4cf80751156 0x229400088991136 0x200ec07f003a 0xdfc20e40358076) (w 0x70c32487bb03c6 0x37cc2bb842b085e 0x40c2978537113e 0x10dc066403b803e)))) (q (q (q (w 0xb2203ac89b109e 0xa5c0d88869125e 0x401d80750117 0x54072801d00fe) (w 0x38a201ac0351102 0x1b24709403b80a2 0x28c2d784ed0192 0x110c0d3874310d2)) (q (w 0x150c29d85771102 0x40c6f9884f14fe 0x16ec45280010116 0xe7c27d80351156) (w 0x5444c807f003a 0x24bc0d1884e803b 0x226c05888690116 0x5401a8001003a))) (q (q (w 0x9e40e082128003 0x228200ac2a70d1a 0x137c11340018002 0x7659889b710d2) (w 0x264401acb7d0c15 0xd2028c8a70bbe 0x2004028864f05d6 0x226c44c801f088e)) (q (w 0x229c45185df003a 0x146108864e806b 0x220444f8bf51029 0x5c4492889a80eb) (w 0x153c19e86450b3e 0x1704334889500ea 0x9e4097868b039e 0x137c44e80f707e6))))) (q (q (q (q (w 0x1f043b987e314a2 0xc0417e881d0f4e 0x1a8c1c482cf03aa 0x226417982a7088e) (w 0xc2445388a30bbe 0x2274274843e80ff 0x228c045c5df0422 0x6bc434807f0612)) (q (w 0xd64538035036a 0xa645d0861f021d 0x1a4444e838f0856 0x8dc33987050d1e) (w 0xa9c21681cb1696 0x177c44c86ab1442 0x1f8c1948801114a 0xe7c27d82cf14a2))) (q (q (w 0x49c44a407f9146 0x226c4c8884f07d6 0x1fc00e889b00a2 0x7600f88a30bbe) (w 0xa9c0ae80f7025d 0x1f8c1c487731442 0x227410882cf14a2 0xc240ea84df1c76)) (q (w 0xd400e81b510d2 0x226445388a30bbe 0x153c06a85a0803b 0x1fe2748052806b) (w 0x2036c42d00d9 0xb40b840c3803a 0x350c26640c587ae 0x2e423740c98176)))) (q (q (q (w 0x2e7c1ca846c8173 0x1f641d0833d0f3a 0x126c26f886916aa 0xc1c184830308e2) (w 0xa9c01e8a67127e 0x201c2ef82f301c2 0x207444c88ab05d2 0xb3c5288329105e)) (q (w 0x1532066c8a71146 0xc2404540d38422 0x228c06981b510d2 0x182c12681d28117) (w 0x193c0b98667109e 0x228c2ef801f113a 0x22c108889b114e 0x25643d28807019a))) (q (q (w 0x229c44c88ab05d2 0x21a40d6806a8117 0x6bc1828309113a 0x226416e80e1007a) (w 0x2944194881d1156 0x6d46dd403d859e 0x2d40d48abf0182 0x195a035c89f0422)) (q (w 0x3c410288810686 0x16a444a81bd00be 0x165c69081b5038a 0x84444e864f02e6) (w 0x227c01e806b1136 0xba42ef89590116 0x226445388a31156 0x30c000803d803e)))))) (q (q (q (q (w 0x228c5108d6c80bf 0xb3c528808b9132 0x9dc18480ac819b 0x213c43483791c76) (w 0x14bc2a387ad157e 0xf9c44085790a8a 0x177c11c872b0856 0x228c45588a514de)) (q (w 0x1a8c3968899114e 0x2274194882f1002 0x2b600f80cd0422 0xb6a066c3cd157d) (w 0x6a42af886909be 0x227c1938881035e 0x229c45188ab114a 0x1c5435187c11132))) (q (q (w 0x2b4194882f0712 0xbac282864e815b 0x168c2d2884f0182 0x13bc2158e6b0872) (w 0x228c452889b0bbe 0x2252069c01f114e 0x2b406940d58512 0x30c000805f015b)) (q (w 0x9ac145807c80bf 0x11543c28abd084e 0x2840e1407d9146 0x2ecc16f82f308c6) (w 0x1f631780e500fa 0x73c44a88910461 0x112418482f5038a 0x2cc422a809110d2)))) (q (q (q (w 0xe243b988a51146 0x13a050c01f00fa 0x24445240c3807e 0x30c0da864f0422) (w 0x39445180a11136 0x402f807d003e 0x2d4c201856c8123 0x115414a8b650b46)) (q (w 0x2204195806a8143 0xe9c44f80a1035e 0x228c44c805f0002 0x2272035c0911156) (w 0x118425780c117c2 0x13341358c190856 0x119c04188951a86 0x1a8c3d3889b1146))) (q (w 0xc2400a82108107 0x20c0da88690c9e 0xb3c3b9881d14a2 0x1ac44d83890652) (w 0x7c44c88a31156 0x56048805f0002 0x35c3b10791 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123157785010208),(1,9298167939325126901792),(2,3925274199448751257291472777364877342654390304),(3,7140032174809002102960247389560864),(9,16980295867),(10,1058472368751960096),(11,517972787932028935),(14,9335133491666540249143),(15,183),(18,106394770366084283988975648),(19,8892366574258851537069),(21,1058448728514551943),(22,14698537099),(23,916152102521661120426407780402),(25,1761313),(26,9335110970919221911712),(27,563013181514407965),(28,8634067138824910782578),(29,123155503693913),(30,76171182131349389961543735),(31,1139543211977138336),(32,1139543211977171104),(33,34760565182894980355907613),(34,1058466873409659014),(35,37783175050993862202327072),(39,8892366589103869100192),(40,819738702716395599),(41,517962341498150937),(42,8302003203307189018768),(43,76171182131347187381174413),(44,1135026964878221399),(45,1135030261869314080),(46,8302030249097363062817),(47,1080990366888812576),(49,8634058125027579355278),(50,123157182013498),(51,98967926177838),(52,113809185431598),(53,8892384612299746959520),(54,1139534415481397408),(55,66194370739048437453832234),(56,130302598029450),(58,104581418548164886960685115),(59,9335061429120135864353),(60,72846414716917033103745070),(62,9335137998015282552887),(63,63227757518873),(64,1085495068646301872),(65,8892366595151182954551),(66,1058466873409667279),(67,79724190687278),(68,132506252443801),(69,111834936527335117399416887),(70,377),(71,113809051148334),(72,1139537162044629024),(73,623994626325274096917018099884),(74,11437445244293988343833),(75,69520835506133846121111594),(78,1085497267669557417),(79,1139534412863742067),(80,41875570509840670049815395764781506615),(81,684615870555365431),(82,85770296336475),(83,557139214337006854426701906062),(84,66497819980831275630149747),(85,936857583808274447),(86,76171182126845790334173239),(87,9335065932723656450247),(88,76170591502230319041994784),(89,8080516174183870578843),(90,117657945464887),(91,871582331471045670604538036256),(92,1032518461565258786913173037082),(93,131951059410991),(94,76170960693850508305948751),(95,6493907013966452818001),(96,15101305032),(98,8670960626971927068828),(99,34155954825249611701420046),(100,8855364976075572961327),(102,1013430327245922457),(103,1085491219147604110),(105,9298240005718480265422),(106,11879456814),(107,12550594707),(108,9298140861647639371873),(112,16912392307),(114,139104395567159),(115,8486322022506594091054),(118,76171182081803195714904096),(119,8670987648018593169564),(121,9335133493862543491187),(122,307043890308155370335036063782),(124,1062978719843835950),(125,579425459663894030720105799722),(126,132503030603822),(127,76473450475213952392740979),(128,34760196392147388622708762),(130,8522958775235260145719),(131,9335133493862879035507),(132,950359589014364275),(133,1193230080741448620356065272052773300587347978),(134,1053958324973297819),(136,623956540328314743257964101664),(137,2535583483127760618109514008576032),(138,10738606126),(139,508963389251969080),(141,123155772538913),(142,123709756661913),(143,96218610139289),(144,76473192207307015183794383),(145,126457662332999),(146,119857236893723),(149,1135030815988334748),(150,123706870669465),(152,123709890822259),(153,594280740356571456852512661551),(154,123708481151121),(155,1058448728715903022),(156,463918595677175822),(157,1139534415481184370),(158,138546183340088),(159,76171182131347190535807111),(160,916151799884247203722090364978),(161,9335043393282626437235),(163,68009604453651418717520008),(171,29319808829438021958082586),(174,11437499272096421175318),(176,842274846889312426),(178,1585390224338026528),(184,8117553791813754781834),(185,13208949747144808054822),(191,911200039874400410935493402672),(192,8892389113150259781839),(193,8486434621845811880075),(194,1139464035729932313),(196,16980435131),(198,132506252452040),(201,522480784801194034),(203,927838840822292495),(206,5111761502069724527677946787676208),(207,134704470073458),(208,12618554794363924963398),(210,4612203994514123972650),(212,123708950945945),(222,129208052736173),(227,990912328840200306),(228,139104664068210),(232,12322906976431257542670),(237,69521277926230652866912298),(238,563013182588461147),(240,842271545871089778),(241,15705333875),(242,97318121644078),(243,563013182588461085),(250,819754100241612915),(255,206715971502168),(260,32340684347767820887670790),(264,1761394),(265,206715971502136),(266,102815948431406),(267,123709420740631),(268,120410819158130),(271,37783101291041913840263201),(273,9335137998015013806219),(279,1072109273214080734491128037431),(285,53332488618016),(289,120410684416114),(293,990912328974688403),(295,96768365928601),(297,53332220182560),(298,1360113478899417102),(299,1360113478899384334),(300,1360112928808026126),(303,14161436786),(305,311),(306,9298217485518434066574),(308,932341341542989970),(316,11437499272096421175334),(320,62128917127200),(322,13873563895874768879689),(323,1085495067505189033),(327,1657386792527724592),(328,101165808361518),(332,1657386792527921232),(334,1053962173397303378),(336,4612203991212367454255),(337,1711436585663037532),(341,1139543211641471157),(342,792727003308638254),(343,76169927396920719559032864),(344,9298240006267967332527),(347,9298240003511738368056),(348,1657386792527921200),(350,12987070831176561827872),(352,126458199982195),(359,420),(360,109417121713999877736587306),(363,1657452763560935472),(364,1008907481869582369),(368,26391433527334),(369,96768433111086),(371,16175071265),(373,123709487841425),(374,37783101309053563839307835),(376,1396146674501828646),(377,15436898419),(378,1396146674501730326),(379,1396146124410372118),(380,53332488683552),(381,842273197487636595),(382,30790016974870),(384,47832447205401),(386,111829918476942290041921591),(389,12550774830),(390,76171182131347190535807123),(391,8671005660219421368459),(392,8892344070006086434985),(393,76473450434699150415782092),(397,1139531665829879979),(400,463901001343385614),(403,940939013525403961419945697309),(404,413),(407,842270997390508185),(412,132505983885488),(413,57181517660198),(415,1585320400987488288),(420,990912328102273181),(423,123155772473377),(424,68727195140188),(425,13577884630263567867952),(426,53332153073696),(430,123157651775521),(436,8855491060922825105507),(439,13651572467991029932082),(441,7785349176),(443,129205166882862),(444,117659959230487),(449,113652309221987349571502152),(451,8560329705973458714759),(452,432),(455,1139534415212970144),(457,119861129969719),(461,63779258556504),(463,416),(464,123709756735633),(465,8486484176286730051672),(471,343),(473,1139539913442271385),(475,1058470170803527726),(477,68727194976312),(478,120410080764051),(479,424),(481,563003285842878496),(490,481935193277063182),(492,76171182081796595289694240),(495,995415378242396298),(496,9298240005718076661856),(500,8117553798412569755763),(506,517972787932479526),(508,4612194984014454849553),(509,72846304040973788767707338),(511,896306371543924372040243961903),(512,986399381619105906),(514,792729753027223687),(515,563013732679901276),(519,8523409193480704614602),(520,4612194981816639881295),(521,1504246261309063182),(522,8670983144970533838963),(525,11745337497),(534,1139534415481012339),(535,132506654998697),(537,12080996512),(538,4612194978516896579613),(543,6980042808),(546,4237642504136466491769222900821201007961079848),(549,563003285641101341),(551,123709488226461),(552,8892272009660383592600),(553,37783212012043701217615904),(558,123709286916241),(559,121510196109427),(562,508960090113040416),(563,132506251952273),(564,12987070831177098330141),(567,517964540790104090),(569,16174546990),(571,1139534415279685789),(573,842269347921576050),(576,63779392733266),(580,1135039055345377392),(582,139104060080243),(584,517973337956999210),(585,53332488675408),(586,481918149437308975),(587,8302021239149329752179),(592,58830449360938),(593,8117553800061971415155),(594,9335065929974676054216),(595,563003285104230429),(596,106394143082204135221288992),(598,76171219020333937753448590),(601,123708548259985),(602,139104396075184),(603,8634040094680714985555),(606,131955220553809),(607,72544293987523164351414387),(608,8302021240799134081227),(610,3948067152569081397327),(611,71032915311551844602994890),(612,1540279456911474710),(614,463901001410535438),(615,8080642292017880490119),(618,63779392602162),(624,132506252435609),(630,63777580441625),(632,4612194981816639610913),(634,871585957584304634248542478368),(635,517290344743221007296047717370555764375577),(637,3416427),(638,1085491220020125853),(640,12349341745),(641,132505983983792),(645,139104395567219),(651,139103992914035),(652,1558296054712582170),(653,1558295504352788506),(654,623994324019964650324212531314),(655,16175079577),(657,72543851202616101191286928),(676,37480131907821365445066780),(678,71032878418063697452327072),(683,139104395944141),(689,127005808066583),(690,69520872489714885332385934),(691,13577884628614300573743),(692,8892262988718240293009),(693,871585958027251676400140951584),(696,916151800253308249208303517746),(698,1585320400450560032),(699,123151208546336),(704,13208332681418425950255),(705,1067473522573025395),(706,132505379938511),(710,842269348861263986),(711,15680813453017189457967),(713,579422134970316159343226077299),(716,842274847359058035),(717,842273197957398643),(731,626470506330017346576241139827),(732,1103481976277581939),(740,11745337489),(744,72845455409661261185933454),(747,792729753027199111),(755,12081045550),(760,486447589735653418),(763,104580717454789895864901658),(766,76473413370052224239362163),(778,13577938677313427013680),(788,33853944816841031007174696),(790,8338874180054748971122),(795,1747465378990456861),(796,14020088509751536082989),(800,1080994218401693837),(807,963870386016804943),(810,4280162589091381567513),(813,8892380109248801398926),(815,1135030266030653472),(819,123709756219537),(821,102816485163122),(824,102816485294194),(826,842269348122902642),(828,13873086576987235819576),(829,14020088509751603503133),(830,71031291772857637833588850),(831,224853953536044),(832,102816082665587),(835,109412029908202684592807978),(841,13651153627726985224245),(843,1135030261601239129),(844,132506252288153),(845,4612167953620597448730),(847,1008926169338945623),(849,428),(850,8670956116774760177821),(853,13208386732862775025702),(854,8892389116998886039767),(857,139102986379445),(858,4243233054552609906714),(863,8154433776309922652310),(865,8855473083357954695207),(870,29319734988413035375591464),(884,128657490829387),(886,12618608887587232473170),(887,933974),(903,4280081524847911829536),(906,3547451),(907,123709286916303),(926,218256548134952),(929,3187043),(942,3547439),(946,76171219020335034714685615),(953,3547447),(957,96218677321870),(961,130307833077937),(966,8855473062466562695215),(967,224306009833544),(977,8486515704233438339277),(979,3514703),(980,15100813336),(987,3514711),(989,1139543211574362293),(992,3514715),(995,76171219020333936612573384),(996,11142315338119512449038),(1001,76170370064718250629636177),(1008,13651540937845836177511),(1009,3449191),(1011,1139540460647653546),(1017,3481963),(1032,1085481323139809415),(1033,9298217479472999424154),(1036,11342651537),(1040,990912328639144083),(1048,1013430876330262681),(1049,85772108693537),(1050,12987232991552560046177),(1051,132503299317935),(1060,16174710961),(1068,72846414743955678869184710),(1071,11879653422),(1073,932341891634372743),(1082,120409074057373),(1084,12987070831177165439005),(1086,72846304045474638944657577),(1089,128657693171867),(1093,12766200854575686836250),(1094,4888640139939974774716667598012592),(1096,16174686254),(1110,986406529451647123),(1113,91277847448039477437923375),(1124,1058466323519627468),(1129,1085496717980688557),(1135,8597218666330316988586),(1137,11142297321521979711530),(1138,8892344071655622312096),(1139,8892344074404871397580),(1140,129205167022126),(1159,12987016787981905428497),(1160,8634058125027579117706),(1163,13872514556610761654297),(1171,132503030800430),(1173,783720353071489158),(1176,3449209),(1178,1139534415481012377),(1189,139104395993293),(1191,1058448727910498350),(1194,131951059804241),(1195,76473450488742895968469198),(1196,3481959),(1201,131957033410728),(1204,132506923262127),(1206,132506251927705),(1208,8486488679886492393677),(1217,15975961310911032279054),(1225,1139543212648366288),(1226,1139543212648317130),(1227,12416549017),(1231,3514721),(1234,3449143),(1236,15100977305),(1238,102814874558598),(1240,1040445325121503367),(1242,1013431426891784399),(1243,1139534415280070816),(1249,3481903),(1256,8892371099300633370793),(1259,1693417239149862968),(1260,11745468576),(1263,3416445),(1271,842269349062525062),(1277,132503299285145),(1279,72846414689911934054695119),(1291,1053969871657287846),(1293,1612350795918393382),(1296,128650578813027),(1300,132506722099345),(1301,1085497268004847784),(1305,132505715417264),(1308,1135030266030686301),(1309,1396146124410445865),(1313,96767157788718),(1314,1013430876397346969),(1315,1040445877024571527),(1320,3449203),(1323,12013887648),(1324,9298244509318241452204),(1326,113259563843727),(1327,76171219020333934464827560),(1329,594278926635913260167079264398),(1330,8486484158686758821927),(1331,1666400589322010674),(1332,1035945026109628550),(1335,131957099831405),(1336,111230473644551600941629537),(1340,123709890977992),(1342,7933032307878446350474),(1345,102816753819802),(1352,1918659564040838266886),(1354,1013430327178813600),(1355,1085491220020134095),(1356,12349317273),(1357,123709823844509),(1359,1842036576742637608),(1360,129207784136843),(1361,93469629595694),(1362,10201014327),(1363,8855328947281171587153),(1365,981870491076845706),(1369,123707407589521),(1370,1139543212648317098),(1371,139104597319837),(1375,123709823770777),(1379,70730204160208885702017159),(1380,9334966834837874622625),(1381,1139544862318485724),(1385,113813212414094),(1388,132506252378321),(1390,123709622509772),(1395,1085494517682487497),(1400,72846525437937515333279914),(1403,120410617782426),(1404,72846488530935822803460304),(1406,1835191),(1412,8634067138824709456076),(1413,1139543211977072800),(1414,1135037413930541228),(1419,9298244509318241820880),(1422,11745239073),(1432,139103322103961),(1439,8634058125577939419334),(1444,130307229155533),(1445,1612350795918622790),(1450,1058469622188753101),(1460,9298244509318241714380),(1461,98416425255046),(1468,16174522521),(1470,1310769),(1472,1310777),(1479,9298240006267967611082),(1480,12322934001327489499150),(1484,139104396083376),(1490,309517956997911143298609086504),(1498,14020088509202183315548),(1501,132506990485703),(1502,132506990485680),(1514,1085491220020101280),(1522,9298244509318174744777),(1541,132502963200081),(1545,986402131404865678),(1552,1058466323519676623),(1555,139104597401773),(1558,98967322099857),(1563,1711436585595797564),(1567,1612345298024587305),(1582,83568722632727),(1583,932341891634348167),(1589,936862535436583047),(1591,12987016787981905813536),(1602,9335137992516986142927),(1604,1507377),(1608,12147990681),(1617,120409073991837),(1631,933990),(1635,71032730812578761746538634),(1636,12148015257),(1639,932341891634348177),(1646,12550750355),(1652,85771571437601),(1656,96768164479022),(1667,102816082509963),(1669,8117382631936224346265),(1672,1058470171944542378),(1678,129204025663563),(1682,16174743725),(1687,8486511180284925698087),(1690,1049465171377447046),(1695,129207784546474),(1696,79170139185167),(1697,113259361722383),(1705,16980475997),(1706,16979435613),(1709,102816149790890),(1715,108203104088588605979025455),(1727,8855450582408893153424),(1728,102816753819818),(1729,1135026963334570077),(1732,94569275588761),(1733,702645111263797276),(1734,981868288160776281),(1740,8634062630277010899082),(1746,1139544862251368620),(1748,9335133468024087371936),(1755,1135028616763613340),(1757,9298172442926029996188),(1763,623994626140594960057253593254),(1765,130304208887976),(1767,132503232192687),(1784,1892438),(1786,1085491220020134100),(1788,16174546960),(1791,16174743598),(1793,101166882201745),(1796,990912328639144093),(1797,1099002567986659442),(1812,123159664853081),(1813,16174522513),(1821,10201276503),(1822,1085491219280551951),(1823,1892466),(1824,128104850071694),(1825,8634058125027780444298),(1828,1013428127618662560),(1829,14362542169),(1842,10805313552),(1850,1499250),(1856,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da471d85dd087d 0x227c1088971113a 0x21a44408309064e 0x115403581b5035e) (w 0x22ac35187c11132 0x20bc1c48715114a 0xb3c528808b0652 0x7c27080508187)) (q (w 0x22044b6805081bb 0x226c06e889f064e 0x20bc528808b0186 0xca416787c10e2a) (w 0x22ac45286a30712 0x14600f88991146 0x24402f8001002a 0x22741808868802b))) (q (q (w 0x22641538035126a 0xecc23b8124806b 0x1abc44e80b50172 0x226401a889f073e) (w 0x125c46440359c7e 0x220202fca950d5e 0x148c2978551006e 0x227418088690cce)) (q (w 0x13542388b550d5e 0x226471f82a700be 0xdc082889e806f 0x226401a88ab01c2) (w 0xc046f840359c7e 0x226471f82a7006f 0xd402fc1b510d2 0x24600a80010117)))) (q (q (q (w 0x21a418483bb1c7d 0x2a5445584df019a 0x10b471f40b980da 0x3365be83f88187) (w 0x1324276829b096d 0x21a426f830100a6 0x199c1d0889d06f2 0x22ac066884f05d6)) (q (w 0x229c05c889b0186 0x7c35187b7114a 0x13e438b838e8173 0x30e59889b7016a) (w 0x22040d4844f0169 0x30e06188ab064e 0x4944348c91013d 0x1f0415385f70602))) (q (q (w 0x27e44e8e3f0d46 0x2e444f80c30d5e 0xe2438a8329105e 0x226445286a30f82) (w 0x13e422e8054819b 0x106c54d85a3016a 0xbb444a88810a5e 0x33445583ff064e)) (q (w 0x2e444f80c31136 0x1f0445288a71132 0x20bc1c487150d46 0x1561cf84fb0652) (w 0x2e671f856302b9 0x24402fc05f00a9 0x2252048c0150002 0x75c44a40cd83be))))) (q (q (q (q (w 0x38e124892a81bb 0x8a2074c2490449 0x87444a40eb8492 0x3de130889481e3) (w 0x225204cc2490131 0x76444a410384ba 0x46612d8894821f 0x2252092c77b1129)) (q (w 0x333c44a41278cb6 0x4be68388948253 0x22520a2cda91129 0x371c44a41499ab6) (w 0x53e6e788948297 0x22520a8ccc71129 0x175c44a41539c82 0x5660b0889482ab))) (q (q (w 0x2252059c0b31129 0x276444a415b906e 0x58633a889482bb 0x22520b4c58d1129) (w 0x172444a417591be 0x47e08f889482f7 0x22520bec9fb1129 0x21f444a418792d2)) (q (w 0x6663b288948323 0x22520d1c5fd1129 0x2acc44a41ad9362 0x6ee26788948367) (w 0x22520e0c8631129 0x9a444a41cb963a 0x74e2028894839b 0x22520eac9d11129)))) (q (q (q (w 0x60c44a41d78cfa 0x76615888948307 0x22520efc2651129 0xac44a41eb98be) (w 0x7b634088948057 0x225207fc24901fd 0x8bc44a41ef95e2 0x7de2e8889483e3)) (q (w 0x22520fdc9ef1129 0x11ec44a4027804e 0x196032889483fb 0x2252103c2871129) (w 0x15a444a41bd837a 0x8362b288948417 0x227210ec35d1129 0x206461642218066))) (q (q (w 0x13c445542259992 0x186428082b8844f 0xc3c2d480e90c22 0x73c2b381730676) (w 0xbfc345821d184e 0x45c1cd88010fc6 0x177c1138329059e 0x228c019819b114e)) (q (w 0x411088a109ca 0x3a4173800081d3 0x5ce070830481d3 0xbfc10e85011165) (w 0x22840cd88a7022e 0xe243ae88a51146 0x226407480010442 0x11ca074c00105ce)))))) (q (q (q (q (q (w 0x47c6c441178336 0x66c17e8c5d02ba 0x87417f82a70442 0x3a471f80011132) (w 0x206418c82d8823f 0xc044348cc90386 0x4110819b0a2e 0x3a471f8899054e)) (q (w 0x8765c083ba82bb 0x22ac11084e50336 0x38fc450800102ba 0x1243e4415d81d2) (w 0x1cc41af815f04d6 0xeec39e847d05fe 0x384150863914ce 0x83c28682d11156))) (q (q (w 0xe243ae8329105e 0xe7c27d82cf14a2 0x1902024c881029a 0x1b8c1ad88490482) (w 0x1dc3458d0b032a 0x12444f81730326 0x53443481791102 0x1ad402984951476)) (q (w 0x1dcc452819b054e 0x13941678a510712 0x57471f82211142 0x3a4000811f1132) (w 0x4ea000c01f112e 0x137c44e81c300a6 0x114464288e7085e 0x5c41e7809101ca)))) (q (q (q (w 0x2afc03681af10d2 0xb400a80010a9e 0x308454d80c48093 0xf5c20780850e2e) (w 0x17c00040538002 0x13b2036c05300bf 0x2a5c26f8e3f01c2 0x13845f2886914f2)) (q (w 0x1b6000805300da 0x1d2024c0150092 0x5cc35187c1156e 0x227418284790d16) (w 0x294444c889f0d5e 0x540008e3f059e 0xd400e40498092 0x1240cd80011616))) (q (q (w 0x228c050803c806b 0xcc0cd80010a9a 0x227a03ac0350092 0x1d40298e3f02e6) (w 0x226401a82cf14a2 0x7201ac0490442 0x14e0008b0b00aa 0x14c000806b0159)) (q (w 0x1b4061889e80ab 0x2264452805300aa 0x1f04194882f0336 0xd41c487150d46) (w 0x7201ac0490002 0x2024c00100fa 0x16dc37040538116 0x2944029862f005e))))) (q (q (q (q (w 0x12471f82a7059e 0xbe44c80350002 0x5401e819b0105 0xdc434403d8002) (w 0xa9c082889f09c2 0x22ac01e8e3f00a6 0x226401a8001005e 0x7600e8000805f)) (q (w 0xd400e80e5009d 0x5600a80330336 0x401780510159 0x1ec0e84015802a) (w 0xbc02f401d8872 0x10404f4037802a 0xdc00a8001007e 0xf601a802f1132))) (q (q (w 0x7c1c487730171 0x21a41848899002a 0xf6000803d036a 0xdc5f280c10111) (w 0x54017803d0002 0x137c1dd8038807f 0x7c201cc5a117aa 0x1dcc13c80431122)) (q (w 0x6bc44083431c7e 0x22ac43483090072 0x2f9453c8389114a 0xf40008037006a) (w 0xfc44c8015005e 0x2d427e8880806b 0x22ac0c6889f064e 0x1f04194882f114a)))) (q (q (q (w 0xd41c487150d46 0xdc5f28899007e 0xf400a8001005e 0x563e086a28003) (w 0x600f8001112d 0x264c297842b0925 0x10fc34585dd1596 0x3a017c4e506e6)) (q (w 0x2e3c0224035811e 0x228201bc3d7027e 0x3f4105403981da 0x1394017813c807b) (w 0xf5c46483fa805f 0x241a01fc6af082a 0xc4c584404186d2 0x4d2021c54f0aae))) (q (q (w 0x112c47040458966 0xbe2024c8d7110a 0xc74000404f89ca 0x36c290814280a3) (w 0x185c00083350662 0x23a417981d900a7 0x84400940558002 0xf7428e405f8002)) (q (w 0x2cc06e81d7026e 0x19c40e1885f05c6 0x17c00088e90616 0xd202ac01f00aa) (w 0x60c1eb820d0802 0xbcc73a800111d2 0x1ae00083d7076e 0x854083806506ad))))))) (q (q (q (q (q (q (w 0x3692036c00100a2 0xcc466e80758b72 0x1b6000806d05f6 0x10a425f85210dc1) (w 0x3c1c5808f0376 0x1de00080f102da 0xd2203ec05500d9 0xd44302852f0772)) (q (w 0x1bc2d5890b0c36 0x5ac43a829b0ae2 0xb3c52883bf0fe6 0x22b401a406f8002) (w 0x2d2c1dc836d0852 0xefc4ac85ab0942 0x20e00080f1040a 0x20c485861b03cd))) (q (q (w 0x227423488aa8107 0x20e19487cb0106 0x188431182850d99 0x122443c8c3f053e) (w 0x245402085710922 0x220404188bd120e 0x1f2c45288a100de 0xefc4ac8329103a)) (q (w 0x20e10282cf14a2 0xb02042c1cb19d1 0x20e041808b8066 0x2362048c1a51155) (w 0x24404fc90b086a 0x220404280a1914e 0x81445288a100de 0xf84248406f8106)))) (q (q (q (w 0x9ac0bf408391f6 0x71455182e300d2 0x328c44040ad8d56 0x242c30d868d0cf6) (w 0x20044538001015a 0xefc4ac8329105e 0x30665180008173 0xca440085df14e1)) (q (w 0x13ac5d2409f813e 0x21e461f829f0cf6 0x15c424482bd0aea 0x237448389150082) (w 0x20bc3e5809f117a 0x29441df89590652 0x22040428041859e 0x229445080b90182))) (q (q (w 0x1be02a807d00de 0x228a03ec3350001 0x24645288a70122 0x2041c08311f9) (w 0x86c000409f8566 0x30e47480008173 0x2062c1e10001 0x5b400040dd82de)) (q (w 0x3a60b5800081cb 0x2082c32d0001 0x58c000411f82ce 0x4de1988000826b) (w 0x209dc3370001 0x854000413d8666 0x3c60788000827f 0x20aec8210001))))) (q (q (q (q (w 0x4bc000415f99ba 0x5160a28000825f 0x20a4c1490001 0x544000414b8296) (w 0x58e4a7800082a3 0x20b3ce090001 0x3604000416b9506 0x35e06b800082db)) (q (w 0x20b7c3bd0001 0x2cc000415982b2 0x5c64d680008167 0x20b0c1610001) (w 0xd24000416982d2 0x5e62cc800082e7 0x20bfc59b0001 0x1f9c000418d86ee))) (q (q (w 0x65635280008327 0x20c3c1870001 0x66400040f981f2 0x68e0d180008333) (w 0x20ddc30b0001 0x92c00041cb897e 0x3be077800083a3 0x20ebc8d30001)) (q (w 0x2b2400041e18c5a 0x7c617d800083cf 0x2105c66b0001 0xcbc000420d8ce2) (w 0x1e603c8000841f 0x20c1c1830001 0x77c00041d983b2 0x85643a800083bf)))) (q (q (q (w 0x2015c02b0001 0x7b400040138026 0x3fe07f800083db 0x2085c0510215) (w 0x2a400041fb83f6 0x9e01380008153 0x1920fec1fd0001 0x624000405180a2)) (q (w 0x626456800080cb 0x70a000c2230001 0xf644504125824a 0x1bc02f421b81d2) (w 0x5a42f381c08447 0x58607481610416 0x7ec062824303c1 0x22ac2348880844f))) (q (q (w 0x22840b08211113a 0x88c03783290f96 0x74e0f281d282c3 0x226c45581131149) (w 0x227445082050a1a 0x1bc0b082230422 0x1194024405580aa 0x88c10d807c8093)) (q (w 0x4a02ac05502c2 0x87c455406f8066 0x44e11088a3114e 0x154037c06f112e) (w 0x5dc04240559142 0x15600f805482c3 0x1bb20bbc9270381 0x16a0e0c89d09ca)))))) (q (q (q (q (q (w 0x23c1c584270856 0x224452f41e58582 0x70c3dd81e48437 0x9c04781771022) (w 0x1afc35941e580aa 0x22446ff8a431466 0x39400787bb070a 0x87e02a82c101e2)) (q (w 0x186445184911149 0x30c102821f091a 0x3843f088a4843f 0x227426f84dd1146) (w 0x290c27a82af0052 0x1f2c49381d302aa 0x86c1678a510652 0x79402a8027043e))) (q (q (w 0x3a407880e5001e 0x79609e88a10186 0x1614408897106d5 0xebc0e0421b811e) (w 0x864450800f0436 0x1540f084710486 0x16d40f2821101e2 0x67c70541e18186)) (q (w 0x5dc10d81c30432 0x1b644ab421b8422 0x7240e189271732 0x3f40e98a5e8393) (w 0x11c470581c909ea 0x3a4108889d0382 0x1a8c3db83290f96 0x784072800f0436)))) (q (q (q (w 0x9c2da81e501e2 0x9e45080c300aa 0x137420f841903ed 0x36640a782c10a06) (w 0x37c04f816f02ba 0x3c402a81fb16d6 0x3f60618027020a 0x3f4005815b03e9)) (q (w 0x366207ec02700aa 0x3140b4817704be 0x3c4013810501fa 0x2ca013c0550186) (w 0x15403e80fd9122 0x7c02a8117004e 0x15604f80f2804f 0x5a60478ac703d5))) (q (q (w 0x227a0bbc18d00d9 0x229444d88a30d0e 0xec0d286968383 0xbfc70187d28077) (w 0xec15b825305f2 0x206443241a5849e 0xbe45da890f0076 0x27c0e181a51b06)) (q (w 0x20bc3e5816903f6 0x20c078813f0652 0xa6c2b88205114a 0x7641678a51027a) (w 0x3540ce403b85e6 0x4f414d803b04d6 0x7641028083004e 0x77201dc17705e6))))) (q (q (q (q (w 0x696478890b0c36 0xdb4488810306bd 0x139415b81a105fe 0x1edc01d819b0442) (w 0x20c07880270d46 0xbcc0bb81d9040a 0x1524343890a8077 0x76c27583f10c36)) (q (w 0x5042328c6f0502 0x1fcc19487cb0ae2 0x5061678a51077e 0x7260d381ab0ad5) (w 0xa6c107817b0ad5 0x1f2c05088810282 0x28617981d90652 0xcc11084e50745))) (q (q (w 0x20c45280a10283 0x81401d82f303b2 0x69201dc02702ee 0xa6c09d4083815a) (w 0x229445080830ae2 0xb3c52882f303b2 0xca440083bf12b2 0xa6c135819c8143)) (q (w 0x72409d835b022a 0xca43e580411102 0x22840a082f303b2 0x28417981d9114a) (w 0xee01381770076 0x5a40fe404180be 0x9c10581c310be 0xec061813f0306)))) (q (q (q (w 0x104076403b80fa 0x226a050c03b004e 0x22ac45388a30822 0x104050822109ca) (w 0x1b201dc8a10076 0x38406c40418186 0x30c45288a70143 0x10602f80270082)) (q (w 0x255441a89970521 0x9c32f88ab0006 0x10419487cb027e 0x40434f4003914e) (w 0x23c488836d0342 0x9c440813503f6 0x1a8c3db8183029a 0x1060b082210186))) (q (q (w 0x225c020805f0225 0x512001c03b0006 0x76430b817f03ce 0x20c453404185e6) (w 0x2004452806d0107 0x1041df89590652 0x92056c0270006 0x17c0dd812500d2)) (q (w 0x23c5634025841a 0x4dc0af80c5039a 0xca43e58024818b 0x960018027015a) (w 0xefc40089590105 0x4c0ec88a50652 0xd3a041c03305e6 0x1a6047806902e2)))))))) (q (q (q (q (q (q (q (w 0x229c0e285df0675 0x16a403481631146 0x312034c05f03b2 0x940418069004e) (w 0xec01381830006 0x9655081508007 0xbcc012806d01d9 0xee013803b0006)) (q (w 0x1a60af8075026d 0x9c076803b00bd 0xe450806f0006 0x96012812f02a1) (w 0x9201dc1870005 0x1244451402585e6 0x2e640a48619040a 0xec448805f114a))) (q (q (w 0x1e4455406d8006 0xec0368003113e 0x1372001cafd004e 0x130453c837d01ae) (w 0xc247818903a2 0x9e03e81fb0582 0x109c05389b50a51 0xb0460984c10716)) (q (w 0x9e0018027011e 0x30c0fd848f1b31 0x9c160812f00fa 0x153c18d852a8077) (w 0x70c2f3815480db 0x1d6069800280df 0x1f4061800300da 0x4640184079804e)))) (q (q (q (w 0x2c5c5de83b50206 0x2b646fa8a79161a 0x136426884d700f2 0x3664243806d027e) (w 0x1f409780c30b26 0xc013803b0016 0x1c5c635836a804f 0xee2a581c68063)) (q (w 0x89c3d1808f0061 0x1ac03e85b50422 0xb6001803b005a 0x4ea01dc0f1044d) (w 0xec03e406b84be 0xee013818d0b6a 0xec09f820b00dd 0x6d41ad406d804e))) (q (q (w 0xebc3768e4b00f3 0x3664238806d0206 0x22740c6803b0012 0xc013802d0422) (w 0xec0048d9900d6 0x26013802d031a 0x81a013c1750101 0x70c22a8dff0406)) (q (w 0x4fc09e809f0346 0x2bc59f402d8006 0xee22a894b11ce 0x7ec047838b00c5) (w 0x240c682c1005a 0x15602a813c805b 0x53c26e8a690621 0x27c06f8b6b0386))))) (q (q (q (q (w 0x252c1608add027a 0xc0c681fb00aa 0x229202ac0f1027e 0x16e436e861901f6) (w 0xb402a800b027a 0xb61028009031a 0x63401682050121 0x18e4d485e680ab)) (q (w 0x34d432189ff1691 0x3dc081814b0cc2 0x11542568859011e 0xc004818d00aa) (w 0x33c2016c02d027e 0x15652c8a5f03f2 0x1ae0fa82d306ad 0xb41df87f30381))) (q (q (w 0x1f4004818d040a 0x8441c98896805b 0x82c0e1885f025a 0x4fc01680090006) (w 0x227c53785f08013 0xb645288ab1136 0x1b604085f31119 0x228c44d86e90271)) (q (w 0x297c02a806d00e6 0x1f202ac89d0006 0x160c0e540098012 0x30c2a786e100ee) (w 0x81400480030122 0x134c252406d8186 0x3c406189111c86 0x1dc081835680ef)))) (q (q (q (w 0x41c07986a10582 0x30c09f80031b4a 0x30c102809100da 0x23c1c5842680db) (w 0x40c19c87c680ef 0x27fc256837d152e 0x7ec072803b10b2 0x1b422a82c100ee)) (q (w 0xee00480c30006 0x13fc036c4ed10d1 0x160c5a484df112e 0x3694370868b0396) (w 0x2a42041c0910a9e 0x188c065829f078e 0x120433984a1187e 0x38444d8a210922))) (q (q (w 0x228c44b88a51156 0x4404182c10086 0x81400180e503f6 0xefc4ac8009027e) (w 0x30c01d82cf14a2 0xec1df87f30382 0x14a008c2050186 0x1ab42cf403b85e6)) (q (w 0x7640f786590582 0x3e405985210076 0xee17980030c2e 0xc2a78143026d) (w 0x10e004801101ca 0x228c45385df0c29 0x12b2029c3291002 0x2cc1358053006a)))))) (q (q (q (q (q (w 0xec07280dd0006 0xd602180090022 0xec01a804300e9 0x2407e80090022) (w 0x2aac26e40358022 0x39c22f818b083e 0x392403b86ad0302 0x10422a81ef0582)) (q (w 0xc30b8d3f01f2 0x244201dc18305e6 0x1060c180e70716 0x104047815f001d) (w 0x2401d81830582 0x1a201dc0350022 0xec012801103da 0x9400180d3006a))) (q (q (w 0x222a008c0350076 0x1a8c3e0889f1aa6 0x1ba43008619029a 0x1fcc4518a211136) (w 0x10601288a5077e 0x2f457c842b07a9 0x8cc085804b0082 0xfc423a847f0c32)) (q (w 0x288428d86010a5e 0x227c37481c11116 0x4445188a51136 0x1a8c1df87c10fe6) (w 0xc01a803b004a 0x17c008c009029a 0x83403382e2804b 0x25642e281c5037a)))) (q (q (q (w 0x228c45385df077e 0x4401281d90b52 0x224401340358186 0x9e00180c3006a) (w 0x864705819f00dd 0x1e8c0fd808f0062 0x4fc2da80e50422 0x240088027020a)) (q (w 0x1e405a40318006 0x177c30a826b0422 0x229c4518897113e 0xca4400805f0062) (w 0xc601380110006 0x4fc072821b03f5 0x40c02a4035820a 0x84401a805f095a))) (q (q (w 0x24001813f0062 0xc601385b50022 0x24059820d0bcd 0x4406280310022) (w 0x9e01880270306 0x6cc42f8a5d0559 0x6f410681590386 0x94061800303be)) (q (w 0xc601380110012 0x86010802302c5 0xc108801301a5 0x8e01380310022) (w 0x228c44d84e10c9d 0x8c00880270422 0x4410840238006 0x1a6c52288808023))))) (q (q (q (q (w 0x14bc21580251156 0x227c44584c50c9e 0x227445188a51136 0x8c35187c10022) (w 0x240a680270062 0x18c41940038006 0x3a40cd835b022a 0x462fb889c8013)) (q (w 0x3a001c01f0005 0x212011c0e501ba 0x17e2012c8a1042a 0x109c2ed83ad02a6) (w 0x9e066838d011e 0x35450b8aa705ad 0x3341c6808f04d6 0x30c00181fb00d6))) (q (q (w 0x265c05180068063 0x43c42f83570252 0x22843578065027e 0x27c01888a6800f) (w 0x4f409f80070386 0x2004351899f0006 0x285a003c8a10652 0x7ec1c68a4712c6)) (q (w 0x40c42f85e7013e 0xbdc17f81c506ae 0x1c52b821705fa 0x4f414d83890ee6) (w 0x1e06180030d5e 0x11c423c85291169 0x23045da8a670a5e 0x20bc52888bd1176)))) (q (q (q (w 0xa6c19482cf000e 0x1abc44e8065027a 0xb2003c0c30006 0x3c410286af0b26) (w 0x30c003800300ca 0x37c6cc802c8063 0x30c10280070062 0xc032813d01e2)) (q (w 0x295a003c0031c7e 0x1f409e80070336 0x70c0ad813c800f 0x1c00180651d02) (w 0x109a003c0c3027e 0xe3404785db024e 0x17bc1c3402d819a 0xd602788a08063))) (q (q (w 0xa003c00700f9 0x194001403b8d5e 0x22ac29c846e8083 0x10e0208881113e) (w 0x9c0fd813501ca 0xc357889d004f 0x1c0a680c303c6 0xfa41d08d7e8097)) (q (w 0x14bc1dc84a30a4a 0x10d45da86051142 0x220403288ab0c36 0x1abc45388a51136) (w 0x20bc102800301d2 0x12c1df87f30652 0x42027c0c3000e 0x1a8c3e0804f0076))))))) (q (q (q (q (q (q (w 0x30c003814d0096 0x53401380028023 0x9e11080c303c6 0x17dc08280090049) (w 0x88401386a30f82 0x30c003814d0022 0x1a3404682128013 0x66417f85dd1156)) (q (w 0x70c3dd88911bfe 0x4fc01686af0322 0x3940fd80cd0062 0x2406181e3000e) (w 0x2b9c15540118006 0x252c22a83e30242 0x11e42728156804b 0x9444f88811142))) (q (q (w 0x7540e180f1029a 0x44357889d027e 0x78c01681fb026a 0x1c00180090186) (w 0x6e42e68092804b 0x5f422881990cc2 0x9400184731122 0xb40e181fb026a)) (q (w 0x4fc001803d03aa 0x2406181e3000e 0x227400a85f6804b 0x53400180158d5e) (w 0x9400880c3000e 0xc71f8009022e 0x4601180068013 0x225c0708e3b00d9)))) (q (q (q (w 0xb540288415028e 0x22740bf813702f2 0xac01080410d5e 0x1c00180b30022) (w 0x16409b40118012 0x44357889d00ca 0x3a008c0090006 0xd4c44d4021835a)) (q (w 0x2a8c0148087142e 0xca4400800f019a 0x374059826b0042 0x24003800301ca) (w 0x47c01040238022 0x1abc44e8043026a 0x24003814d0006 0x4401180150046))) (q (q (w 0x1e003814d0006 0x1c44880090291 0xc35880031c7e 0x362c29b8d8c8007) (w 0x84a003c23b04a6 0x9bc326878f153e 0x1b0c24c843b0882 0xdf412a825906d6)) (q (w 0x10ac212842100e6 0x22841ab82ff000e 0xcc40c81ab0526 0xca440e81e90026) (w 0x2600183bf1386 0xc00480e314c5 0x1e32004c013040a 0x10ac14782990bbe))))) (q (q (q (q (w 0x229c0db80e3084a 0xca4400800b0012 0x2fa004c00302de 0x1c41ab80070402) (w 0x20640d582931142 0x25a003c0130066 0x6dc00340118176 0x5bc00480990022)) (q (w 0x8fc075860d0c6a 0xc24686191b96 0x7d4006800b040a 0x227a003c13d14ae) (w 0x4f2004cc370a72 0x6ac219401583ea 0x28e408d81648043 0x2064351899f0042))) (q (q (w 0x295a011c0b90386 0xc3409e8023036e 0x69c32f402585e6 0x34ba013c18f0336) (w 0xb82002ca65000a 0x28e405b80050176 0x1a8c4cf8027069e 0x275c2ef84f6800b)) (q (w 0x18dc3a185ad0736 0x2434683450ce6 0x6bc3d488811156 0x34400288a714ae) (w 0x9402b813d0536 0x200440e882f14a2 0x70c0f48329059e 0xbcc2fd80b9061a)))) (q (q (q (w 0xc00a8091040a 0x42002c007040a 0x4ca004c2050042 0x137444e8e290092) (w 0x15bc25583670722 0x46c453815d15ee 0x2064004800b0046 0x81400880b90386)) (q (w 0x2609e810901ae 0x4400481b70865 0xc1028007000a 0x1c1028091002a) (w 0x34075400580fa 0x142c42481f5096a 0xc002807d027a 0x27430680ce800f))) (q (q (w 0x204c44f84531142 0x2645585fb0c8e 0x22847328e3d11c9 0x350c04d88190146) (w 0x81419080730012 0x22ac42481c300fa 0xb04451889701c2 0xbcc0eb80070006)) (q (w 0xc0c1784009800a 0x134548400b853e 0x124425080170c46 0x10ac2bb400d8642) (w 0x9ac04086bd0cc6 0x6c266889b05ea 0x34104801906ea 0x19cc00585dd0552)))))) (q (q (q (q (q (w 0x73c6b38c3f0b02 0x38445288ab1442 0x26941df89591146 0x225c00182cf14a2) (w 0x1600380050012 0x12003c2ff122d 0x322447140058116 0x1f40b582051146)) (q (w 0xc1df89c3000a 0x73c1704005912e 0xefc4e182548013 0xe2c54c83788017) (w 0x196468880ab01de 0xd5c17b8197052e 0x57c14d800f06b2 0x814308813702da))) (q (q (w 0x145508009099a 0xb3c4d281cf05e6 0x38f42cf400d8006 0xdcc450852f09be) (w 0x22ac07080a306a2 0xc5c30c82050642 0xd5c51582ff02f2 0xc451800d04d6)) (q (w 0x2282006c897037e 0xc6410180a30102 0x3e424889706ae 0xc84051807b1cc9) (w 0xd6c1ab82050632 0x3c44d889702fe 0x228c0e188491156 0xbcc00681d70006)))) (q (q (q (w 0x22842758444801b 0xc241cc88691352 0x177c50d83070736 0x229c0e780e10cf2) (w 0x256445188971156 0xefc400881d105e 0xb0c001800d0652 0x20645528678801f)) (q (w 0x2e400481c30176 0x207445388a3040a 0x3c44b817f0652 0x2a004c003001a) (w 0x16145dd842700e6 0xf7c258826b06d6 0x1b7425a852107ee 0x44ca82050dc2))) (q (q (w 0xbcc0018ab50c5e 0x3941eb8a7c8003 0x6c4112400d9542 0x8140358136801f) (w 0x4612b825904d6 0xc84008820502bd 0x355428c4011839e 0x227c21583b90532)) (q (w 0xdb400684270852 0x445385df1436 0x4c002814d05e6 0xca440086a30f82) (w 0x645183bf12b2 0x26c4508e6505d5 0x3c4348185001b 0x4403980011a86))))) (q (q (q (q (w 0x228c0e783bf1386 0x225c00480130006 0x19cc15482088003 0x1a4c190868d187e) (w 0xefc4ac82cf14a2 0xbd417f8d248013 0x24135801b14b2 0xfd416789a5099a)) (q (w 0x25646b385dd039e 0x59c02d4015877e 0x184441810d07c6 0x10a4569842b08aa) (w 0x28a400a80730156 0x359c2ee88ab1442 0xfd41b683bf12b2 0x1aaa00ac1cf114a))) (q (q (w 0x256445288a7039e 0xc4518001077e 0x40028015002f 0x220200ac0031146) (w 0x10340068e2b094e 0xfd41ba80091a82 0x227400b8003039e 0x288400a889b0246)) (q (w 0x445283f51156 0x2600188a3039e 0x220c3c18425032d 0x50c035819306b2) (w 0x36c08281f505a6 0xfd200ac07301fe 0x7c4034401781ea 0x5c1028011002a)))) (q (q (q (w 0x1b1c45188a5039e 0xe243ae80050012 0x644b80010006 0x12f419f400580ca) (w 0xa3c1028d1c8013 0x85200ac4130023 0x12f4088805b0536 0x5e44d80391142)) (q (w 0x2ec4c184390029 0x21a200ac8a7109e 0x6dc0228359000e 0x1abc44e8015000f) (w 0x1e9c400881d002e 0x226c1c486a30652 0x142dd80031156 0x2e0200ac0010bf6))) (q (q (w 0x66450802f0162 0x6e04486990261 0x227403f88690032 0x400a889b0d5e) (w 0x3444e4015800a 0x5c2bf8019800e 0x20746a185fb0b76 0x1445580030652)) (q (w 0x1c45040178002 0x220444e84690043 0x207400b8e2b0d5e 0x22ac3518329133e) (w 0x400180151a86 0x344274015800a 0x227c374801d1722 0xfe200bc8a50006))))))))) (q (q (q (q (q (w 0x76453884f0176 0x2e4402d83b902e5 0x5c006857f097a 0x7445386a30f4e) (w 0xc45288ab1136 0x22740048020801b 0x384203852f001a 0x1a8c4cf88a7003a)) (q (w 0x22940018329103a 0x226c00288ab002a 0x10dc0588df88013 0x3627088a106aa) (w 0xa6c14e820f0149 0x17dc1b78479029a 0x1fc434800d113e 0x400486af113a))) (q (q (w 0xb3c52886a30f82 0x226c00288ab002a 0x3607480a88013 0xe402d852f0356) (w 0x226c2bf84bd18de 0x644504015914e 0x2074351899f002a 0x350c00288ab0652)) (q (w 0x129a00ac0030012 0xca4417867b1816 0x22847328466802f 0xa5c7158881002e) (w 0x350c03d801501c2 0xc455889b0012 0x131c4504009800a 0x38424084a908e2)))) (q (q (q (w 0x267c1eb80370b52 0x14357889d0d46 0x4c200ac0010012 0x6d455f81a91b76) (w 0x227c05a83c31142 0x24357889d002a 0x5600080051156 0x18a43f583610705)) (q (w 0xb2c1a381f30cfe 0x11c38782a303fe 0x1f3c2a189df1262 0x139425488810f9a) (w 0x227445080e1032a 0xf5c357803f15ce 0x1445580090b76 0x5432385fb0002))) (q (q (w 0x663578000802f 0x1445583c31141 0x5c44f8019113a 0x8e0988abe8043) (w 0x38432a88690d32 0x227c00c889d0042 0x140048015002e 0x20d40068880802b)) (q (w 0x3645080a30cf6 0x3403f8abf10d1 0x1f2c07084070a5e 0x364558329105e) (w 0x2afa00bc0a11141 0x38420380b50a5e 0x29bc006889f002e 0x24357889d114e))))) (q (q (q (q (w 0x22ac00a88a50002 0xbfc54c400d800a 0x139423483731102 0x22845f28022802f) (w 0x38403f8869002e 0xca444e87cb001a 0x2445580150d5e 0x7c44b80050002)) (q (w 0x85452b80c08003 0x2284272821c800b 0x4c45582210336 0x4445240098066) (w 0x7421c800b0826 0x1a8c3d3889b1a86 0x213c45383291002 0x36dc098400b8176))) (q (q (w 0x2c55f81a900ba 0x1fc40e8869000e 0x7c44b82210652 0x2401980131156) (w 0x22003c0030002 0x1e00380010036 0x225c003807f10d1 0x60008221003e)) (q (w 0x98c04a40079c7e 0x2e000805e8013 0x21a445180090ddd 0x225c00380010006) (w 0x69c0024009803e 0x3c00440058012 0x3e5bc8008801b 0x1c450858f077d)))) (q (q (q (w 0x112a008c003001a 0x2c455888109ca 0xd3c0008211113a 0x164508005001a) (w 0x410880351139 0x2c008800f1472 0x34007834f000a 0x9d406340058022)) (q (w 0x214445e88b90872 0x227427080031162 0x400286670422 0x12005c01f0012) (w 0x2a007c009023a 0x2e00780011c7e 0x427080c9197d 0x199c0078d430016))) (q (q (w 0x2e00180050012 0x3e004851f0009 0x32441881a90255 0xc44b80071146) (w 0x844009800b003e 0x400281b5001a 0xf0012 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h55 h61 h79 h94 h95 h96 h123 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u60 := (R (R (R Z3979 u15 15) u79 79) u124 124)
  have good : Claims4 f s2573788 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1010 82),(R u98 Z1944 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z326 u15 15),(R (R Z3940 u15 15) u79 79),(R Z326 u15 15),(R Z326 u15 15)⟩,Z1212,(R Z2086 u33 33),(R u123 Z2952 123)⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,Z1397,Z2258,Z3321⟩,⟨Z690,Z1779,Z2436,Z3609⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1065,(R (R Z2005 u111 111) u119 119),Z2761⟩,⟨⟨Z360,(R (R Z3972 u15 15) u79 79),Z360,Z360⟩,Z1242,(R u34 Z2134 34),Z3010⟩,⟨Z567,Z1455,Z2311,Z3397⟩,⟨Z792,(R u34 Z1813 34),(R (R Z2484 u111 111) u128 128),Z3680⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3882,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1114 82),Z2028,(R Z2802 u114 114)⟩,⟨⟨Z406,Z4049,Z406,Z406⟩,(R Z1287 u81 81),Z2181,(R u60 (R Z3093 u59 59) 60)⟩,⟨Z612,Z1509,Z2344,Z3491⟩,⟨(R u82 Z910 82),Z1862,Z2610,Z3739⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3914,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,Z2054,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,Z1342,Z2224,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R Z644 u15 15),(R u34 Z1719 34),Z2369,Z3550⟩,⟨(R Z964 u81 81),(R Z1901 u97 97),Z2653,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,Z1958,Z2732⟩,⟨⟨Z333,Z3951,Z333,Z333⟩,(R u96 Z1216 96),Z2096,(R Z2963 u125 125)⟩,⟨⟨(R Z534 u15 15),Z4155,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u60 Z1404 60),(R Z2273 u124 124),Z3327⟩,⟨Z697,Z1789,Z2450,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1072 u81 81),(R (R Z2010 u111 111) u119 119),(R Z2776 u50 50)⟩,⟨⟨Z369,(R (R Z3978 u15 15) u79 79),Z369,Z369⟩,Z1251,(R u98 Z2152 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z575,(R Z1471 u61 61),(R (R Z2325 u111 111) u125 125),Z3428⟩,⟨Z816,(R u98 Z1829 98),Z2488,Z3688⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3886,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,Z2039,Z2872⟩,⟨⟨(R u1 Z424 1),Z4059,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),(R Z2193 u59 59),Z3194⟩,⟨Z616,(R Z1521 u32 32),Z2354,Z3517⟩,⟨Z925,(R Z1874 u33 33),(R (R Z2620 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨Z262,(R (R Z3919 u15 15) u79 79),Z262,Z262⟩,(R (R Z1181 u95 95) u119 119),Z2058,Z2920⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,Z1347,(R u60 Z2233 60),(R u63 Z3246 63)⟩,⟨Z653,(R u98 Z1739 98),Z2375,Z3572⟩,⟨Z970,(R u34 Z1911 34),(R u60 Z2665 60),Z3792⟩⟩⟩,⟨⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z1039,(R Z1981 u55 55),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z347 u79 79),Z3958,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u96 Z1223 96),Z2109,(R u60 Z2969 60)⟩,⟨⟨Z547,Z4161,Z547,Z547⟩,(R u96 Z1421 96),Z2283,Z3335⟩,⟨Z719,(R Z1795 u97 97),Z2459,Z3642⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,(R u18 Z1081 18),Z2016,Z2782⟩,⟨⟨Z377,Z4038,Z377,Z377⟩,Z1264,(R u98 Z2160 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨Z586,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2330,Z3445⟩,⟨(R u96 Z820 96),(R u98 Z1839 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3718⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3901,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1151 u55 55),Z2043,(R Z2881 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4064,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1311,(R u123 Z2199 123),(R Z3198 u61 61)⟩,⟨Z625,(R u63 Z1571 63),Z2359,Z3534⟩,⟨Z937,Z1881,Z2630,Z3761⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3929,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1188,Z2064,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z507 u66 66),Z4127,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1363 u59 59),(R u60 Z2240 60),(R u63 Z3267 63)⟩,⟨(R Z665 u79 79),Z1763,(R u63 Z2385 63),Z3578⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z2680,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3848,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,Z1985,Z2753⟩,⟨⟨(R Z352 u79 79),(R (R Z3965 u15 15) u79 79),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1231,Z2117,(R Z2990 u50 50)⟩,⟨(R Z561 u79 79),(R u96 Z1437 96),(R Z2300 u61 61),Z3342⟩,⟨(R Z723 u94 94),(R u34 Z1801 34),Z2474,Z3663⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,(R u18 Z1094 18),Z2021,Z2793⟩,⟨⟨Z387,Z4044,Z387,Z387⟩,Z1274,Z2171,(R u60 Z3086 60)⟩,⟨Z594,(R (R Z1499 u95 95) u125 125),Z2339,Z3458⟩,⟨(R Z825 u79 79),Z1852,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3908,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1155 u55 55),Z2047,Z2901⟩,⟨⟨(R u65 Z447 65),Z4108,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1328 82),(R u123 Z2212 123),Z3220⟩,⟨Z637,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2364,Z3540⟩,⟨Z950,Z1893,(R u123 Z2640 123),Z3765⟩⟩,⟨⟨⟨Z307,Z3935,Z307,Z307⟩,Z1201,Z2076,(R u123 Z2940 123)⟩,⟨⟨Z515,Z4132,Z515,Z515⟩,(R u123 Z1371 123),Z2250,Z3317⟩,⟨Z674,(R Z1768 u33 33),(R u63 Z2396 63),Z3591⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z2699 u114 114) u124 124),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1011 82),(R u98 Z1948 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z329,Z3945,Z329,Z329⟩,(R u96 Z1213 96),(R Z2088 u33 33),(R u123 Z2953 123)⟩,⟨⟨Z528,Z4140,Z528,Z528⟩,(R u60 Z1398 60),Z2262,Z3323⟩,⟨Z691,Z1780,Z2437,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,(R Z2006 u111 111),Z2762⟩,⟨⟨Z363,(R (R Z3975 u15 15) u79 79),Z363,Z363⟩,Z1245,(R u98 Z2145 98),(R (R Z3012 u114 114) u124 124)⟩,⟨Z569,Z1464,Z2320,Z3399⟩,⟨Z795,(R u98 Z1826 98),(R (R Z2485 u111 111) u128 128),Z3683⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3883,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1115 82),Z2029,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2183,(R u60 (R Z3094 u59 59) 60)⟩,⟨Z613,Z1510,Z2345,Z3495⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1866,(R (R Z2615 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3915,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1177 u95 95) u119 119),Z2055,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,Z1343,Z2228,(R (R Z3229 u94 94) u128 128)⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2370,Z3553⟩,⟨(R Z965 u81 81),(R Z1903 u97 97),(R u60 Z2655 60),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z1959,Z2733⟩,⟨⟨Z336,Z3952,Z336,Z336⟩,(R u96 Z1217 96),Z2097,Z2965⟩,⟨⟨Z541,Z4157,Z541,Z541⟩,(R u60 Z1410 60),(R Z2274 u124 124),Z3328⟩,⟨Z701,Z1790,Z2453,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1074 u81 81),Z2011,(R Z2778 u50 50)⟩,⟨⟨Z372,(R (R Z3980 u15 15) u79 79),Z372,Z372⟩,(R Z1256 u17 17),(R u98 Z2154 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z580,(R Z1473 u61 61),(R (R Z2326 u111 111) u125 125),Z3432⟩,⟨(R u96 Z817 96),(R u98 Z1836 98),Z2499,Z3697⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3895,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,Z2040,Z2875⟩,⟨⟨(R u1 Z426 1),Z4060,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),(R Z2195 u59 59),Z3195⟩,⟨Z617,(R Z1526 u32 32),Z2356,Z3521⟩,⟨Z926,(R Z1875 u33 33),(R u123 Z2622 123),Z3758⟩⟩,⟨⟨⟨Z281,Z3923,Z281,Z281⟩,Z1182,Z2059,Z2921⟩,⟨⟨Z497,Z4121,Z497,Z497⟩,Z1352,(R u60 Z2235 60),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z654,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2377,Z3574⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2666,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3837,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1044 u17 17),(R Z1982 u55 55),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z348 u79 79),Z3960,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u96 Z1225 96),(R Z2112 u97 97),Z2972⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,(R u96 Z1425 96),Z2285,Z3337⟩,⟨(R Z720 u94 94),(R Z1796 u97 97),Z2460,Z3644⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R u18 Z1083 18),Z2017,Z2783⟩,⟨⟨Z378,Z4039,Z378,Z378⟩,Z1267,(R u98 Z2161 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨Z588,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2331,Z3446⟩,⟨Z821,(R u98 Z1840 98),Z2525,Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3902,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1152 u55 55),Z2044,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1316 82),(R u123 Z2204 123),(R Z3199 u61 61)⟩,⟨Z626,(R (R Z1574 u15 15) u32 32),Z2361,Z3536⟩,⟨(R Z941 u17 17),Z1886,(R u123 Z2634 123),Z3762⟩⟩,⟨⟨⟨Z300,Z3930,Z300,Z300⟩,Z1189,Z2067,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z509 u66 66),Z4128,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1364 u59 59),Z2241,(R u63 (R u60 Z3269 60) 63)⟩,⟨(R Z666 u79 79),Z1764,(R u63 Z2388 63),Z3579⟩,⟨(R u18 Z985 18),Z1929,Z2692,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,Z1988,Z2755⟩,⟨⟨Z353,(R (R Z3969 u15 15) u79 79),Z353,Z353⟩,Z1235,(R u34 Z2119 34),Z2997⟩,⟨(R Z563 u79 79),(R Z1444 u124 124),(R Z2302 u61 61),Z3384⟩,⟨Z777,(R u34 Z1802 34),Z2476,Z3668⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,Z1100,Z2025,Z2794⟩,⟨⟨Z388,Z4045,Z388,Z388⟩,Z1280,Z2174,(R u60 Z3087 60)⟩,⟨Z599,Z1506,Z2341,Z3473⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,Z2594,Z3733⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3909,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1156,Z2051,Z2904⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),(R u123 Z2216 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z638,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2365,Z3542⟩,⟨Z951,Z1894,(R Z2643 u119 119),Z3773⟩⟩,⟨⟨⟨Z310,Z3936,Z310,Z310⟩,(R Z1203 u32 32),Z2077,(R u123 Z2941 123)⟩,⟨⟨Z516,Z4135,Z516,Z516⟩,(R u123 Z1376 123),Z2253,Z3318⟩,⟨Z676,(R Z1770 u33 33),(R u63 Z2399 63),Z3594⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),Z2700,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1023,(R u98 Z1949 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z330,Z3949,Z330,Z330⟩,Z1214,(R Z2089 u33 33),(R u123 Z2954 123)⟩,⟨⟨Z532,Z4153,Z532,Z532⟩,Z1402,Z2267,Z3324⟩,⟨Z694,Z1781,Z2439,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1070 u81 81),(R (R Z2008 u111 111) u119 119),Z2767⟩,⟨⟨Z365,(R (R Z3976 u15 15) u79 79),Z365,Z365⟩,Z1247,(R u98 Z2148 98),(R (R Z3013 u114 114) u124 124)⟩,⟨Z573,(R Z1469 u61 61),(R (R Z2323 u111 111) u125 125),Z3424⟩,⟨(R (R Z798 u15 15) u32 32),(R u98 Z1827 98),(R (R Z2486 u111 111) u128 128),Z3684⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,(R u82 Z1121 82),Z2030,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4055,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),Z2185,(R u60 (R Z3096 u59 59) 60)⟩,⟨Z614,Z1519,Z2348,Z3496⟩,⟨Z917,Z1867,(R (R Z2616 u55 55) u59 59),Z3745⟩⟩,⟨⟨⟨Z249,Z3917,Z249,Z249⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R Z2911 u128 128)⟩,⟨⟨Z471,Z4118,Z471,Z471⟩,Z1344,(R u60 Z2229 60),(R u63 Z3235 63)⟩,⟨Z651,(R u98 Z1735 98),Z2371,Z3560⟩,⟨(R Z966 u81 81),(R u34 Z1906 34),(R u60 Z2656 60),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,Z1965,Z2736⟩,⟨⟨Z342,Z3955,Z342,Z342⟩,Z1218,Z2102,(R u60 Z2966 60)⟩,⟨⟨Z542,Z4158,Z542,Z542⟩,(R u60 Z1414 60),Z2276,Z3331⟩,⟨Z704,Z1791,Z2456,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2013,(R Z2779 u50 50)⟩,⟨⟨Z374,Z4025,Z374,Z374⟩,(R Z1260 u17 17),(R u98 Z2157 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z581,Z1490,(R (R Z2328 u111 111) u125 125),Z3437⟩,⟨Z818,(R u98 Z1837 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3896,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1135,Z2041,Z2878⟩,⟨⟨(R u65 Z434 65),Z4061,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3196⟩,⟨Z618,(R u63 Z1566 63),Z2357,Z3524⟩,⟨Z934,(R Z1877 u33 33),(R u123 Z2628 123),Z3759⟩⟩,⟨⟨⟨Z287,Z3924,Z287,Z287⟩,Z1185,Z2060,Z2922⟩,⟨⟨Z498,Z4123,Z498,Z498⟩,Z1353,Z2236,(R u63 (R u60 Z3265 60) 63)⟩,⟨Z663,Z1746,Z2380,Z3575⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R Z2670 u50 50),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3839,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R Z1983 u55 55),(R Z2751 u125 125)⟩,⟨⟨(R Z350 u79 79),(R (R Z3963 u15 15) u79 79),(R Z350 u79 79),(R Z350 u79 79)⟩,(R u96 Z1226 96),(R Z2114 u97 97),(R u60 Z2977 60)⟩,⟨⟨(R Z559 u79 79),Z4164,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u96 Z1426 96),(R Z2297 u61 61),Z3339⟩,⟨(R Z721 u94 94),Z1799,Z2461,Z3647⟩⟩,⟨⟨⟨Z146,Z3876,Z146,Z146⟩,(R u18 Z1087 18),Z2019,Z2787⟩,⟨⟨Z379,Z4040,Z379,Z379⟩,Z1268,Z2166,(R (R u123 Z3068 123) u124 124)⟩,⟨Z590,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2332,Z3447⟩,⟨(R u96 Z822 96),(R u98 Z1841 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3721⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3906,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1153 u55 55),Z2045,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),(R u123 Z2206 123),(R Z3200 u61 61)⟩,⟨Z627,(R u96 Z1649 96),Z2362,Z3538⟩,⟨Z948,Z1887,(R u123 Z2635 123),Z3763⟩⟩,⟨⟨⟨Z303,Z3931,Z303,Z303⟩,Z1192,Z2070,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4129,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1366 u59 59),(R u60 Z2242 60),(R u63 (R u60 Z3270 60) 63)⟩,⟨(R Z670 u79 79),Z1765,(R u63 Z2390 63),Z3582⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R (R Z2695 u114 114) u124 124),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,Z1991,Z2756⟩,⟨⟨Z356,(R (R Z3970 u15 15) u79 79),Z356,Z356⟩,Z1236,(R u34 Z2128 34),Z2998⟩,⟨(R Z564 u79 79),Z1447,Z2307,Z3385⟩,⟨Z788,(R u34 Z1810 34),Z2479,Z3670⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,(R u82 Z1103 82),Z2026,Z2795⟩,⟨⟨Z399,Z4046,Z399,Z399⟩,(R Z1283 u81 81),Z2175,(R u60 Z3091 60)⟩,⟨Z605,Z1507,Z2342,Z3488⟩,⟨(R u82 Z906 82),Z1855,Z2598,Z3735⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3912,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1158,Z2052,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1337 u94 94),(R Z2218 u111 111),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R Z639 u15 15),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2367,Z3543⟩,⟨Z960,Z1898,Z2647,Z3774⟩⟩,⟨⟨⟨Z319,Z3937,Z319,Z319⟩,(R Z1208 u32 32),Z2080,(R u123 Z2942 123)⟩,⟨⟨Z520,Z4136,Z520,Z520⟩,(R Z1388 u95 95),Z2254,Z3319⟩,⟨Z681,Z1777,(R Z2404 u15 15),Z3596⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z2707,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3829,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1025,(R u98 Z1950 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z332,Z3950,Z332,Z332⟩,Z1215,Z2091,Z2958⟩,⟨⟨(R Z533 u15 15),Z4154,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u60 Z1403 60),(R Z2272 u124 124),Z3325⟩,⟨Z695,Z1782,Z2448,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1071 u81 81),(R (R Z2009 u111 111) u119 119),Z2768⟩,⟨⟨Z366,(R (R Z3977 u15 15) u79 79),Z366,Z366⟩,Z1248,(R u98 Z2151 98),(R (R Z3015 u114 114) u124 124)⟩,⟨Z574,(R Z1470 u61 61),(R Z2324 u111 111),Z3427⟩,⟨(R u96 Z815 96),(R u98 Z1828 98),(R Z2487 u128 128),Z3686⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3885,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1126 u94 94),Z2031,Z2859⟩,⟨⟨(R u1 Z423 1),Z4056,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1293 18),(R Z2191 u59 59),Z3177⟩,⟨Z615,Z1520,Z2349,Z3498⟩,⟨Z922,Z1868,(R (R Z2619 u55 55) u59 59),Z3755⟩⟩,⟨⟨⟨Z261,Z3918,Z261,Z261⟩,(R (R Z1180 u95 95) u119 119),Z2057,Z2912⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,Z1346,Z2230,(R u63 Z3236 63)⟩,⟨Z652,(R u98 Z1736 98),Z2374,Z3570⟩,⟨(R Z967 u81 81),(R u34 Z1910 34),(R u60 Z2664 60),Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3833,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1038,(R Z1979 u55 55),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z345,Z3957,Z345,Z345⟩,(R u96 Z1222 96),Z2103,(R u60 Z2968 60)⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,(R Z1415 u32 32),Z2281,Z3333⟩,⟨(R Z718 u94 94),(R Z1794 u97 97),Z2458,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2014,Z2781⟩,⟨⟨Z375,Z4034,Z375,Z375⟩,Z1262,(R u98 Z2158 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨Z584,(R (R Z1494 u94 94) u95 95),Z2329,Z3439⟩,⟨(R u96 Z819 96),(R u98 Z1838 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3716⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3897 u15 15) u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1146,Z2042,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z437 65),Z4062,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1306 18),Z2198,Z3197⟩,⟨Z624,(R u63 Z1568 63),Z2358,Z3528⟩,⟨Z935,Z1880,(R u123 Z2629 123),Z3760⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3928,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1186,Z2063,Z2932⟩,⟨⟨(R Z506 u66 66),Z4124,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1355,(R u60 Z2239 60),(R u63 Z3266 63)⟩,⟨Z664,Z1754,Z2381,Z3577⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),Z2679,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3841,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,(R Z1984 u55 55),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z351 u79 79),(R (R Z3964 u15 15) u79 79),(R Z351 u79 79),(R Z351 u79 79)⟩,(R u96 Z1228 96),(R Z2115 u97 97),(R u60 Z2978 60)⟩,⟨⟨(R Z560 u79 79),Z4166,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u96 Z1432 96),(R Z2299 u61 61),Z3341⟩,⟨(R Z722 u94 94),(R u34 Z1800 34),Z2472,Z3661⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,(R u18 Z1089 18),Z2020,Z2788⟩,⟨⟨Z385,Z4041,Z385,Z385⟩,Z1273,Z2170,(R u60 Z3085 60)⟩,⟨Z591,(R (R Z1498 u94 94) u125 125),Z2333,Z3456⟩,⟨(R u96 Z823 96),Z1850,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3722⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3907,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1154 u55 55),Z2046,Z2898⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),(R u123 Z2210 123),(R Z3201 u61 61)⟩,⟨Z628,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2363,Z3539⟩,⟨Z949,Z1892,Z2636,Z3764⟩⟩,⟨⟨⟨Z306,Z3934,Z306,Z306⟩,Z1198,Z2074,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,(R Z1367 u59 59),(R u60 Z2243 60),(R u63 Z3272 63)⟩,⟨Z671,Z1766,(R u63 Z2394 63),Z3589⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R (R Z2697 u114 114) u124 124),Z3810⟩⟩⟩,⟨⟨⟨⟨Z113,Z3859,Z113,Z113⟩,Z1064,Z1997,Z2757⟩,⟨⟨Z357,(R (R Z3971 u15 15) u79 79),Z357,Z357⟩,Z1239,(R u34 Z2131 34),Z3001⟩,⟨Z565,Z1453,Z2309,Z3392⟩,⟨Z790,(R u34 Z1811 34),(R (R Z2482 u111 111) u128 128),Z3675⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3881,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1109 82),Z2027,Z2799⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,(R Z1285 u81 81),Z2177,(R u60 (R Z3092 u59 59) 60)⟩,⟨Z611,Z1508,Z2343,Z3489⟩,⟨(R u82 Z907 82),Z1860,Z2604,Z3738⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3913,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,Z2053,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4111,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,Z2223,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R Z640 u15 15),(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2368,Z3546⟩,⟨Z962,(R Z1900 u97 97),(R u60 Z2652 60),Z3784⟩⟩,⟨⟨⟨(R Z322 u15 15),Z3939,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u96 Z1210 96),Z2083,Z2947⟩,⟨⟨Z521,Z4137,Z521,Z521⟩,Z1394,Z2256,Z3320⟩,⟨Z687,Z1778,Z2435,Z3601⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z2710,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
