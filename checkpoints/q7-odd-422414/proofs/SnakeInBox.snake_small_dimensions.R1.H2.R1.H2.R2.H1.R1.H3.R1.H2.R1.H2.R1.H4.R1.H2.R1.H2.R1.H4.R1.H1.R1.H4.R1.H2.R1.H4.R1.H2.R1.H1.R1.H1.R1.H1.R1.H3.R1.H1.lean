import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62128917192781) (lf 113260167282716) (lf 141838208024582)) (node (lf 990878240020267148) (lf 123709890928797) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97318524510351) (lf 1024117) (lf 97318524510351) (lf 97318524510351)) (node (lf 68723570860077) (lf 3522881) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 13624270987) (lf 745555) (lf 123159127523406) (lf 13624270987)) (node (lf 123708011454621) (lf 123709823844512) (lf 123708011454621) (lf 123708011454621)) (node (lf 106114751783057) (lf 14020102025498287898684) (lf 106114751783057) (lf 106114751783057)) (node (lf 14228750536) (lf 3375457) (lf 14228750536) (lf 14228750536))) (node (node (lf 1204243) (lf 1777753) (lf 1204243) (lf 1204243)) (node (lf 11879653543) (lf 16175145129) (lf 11879653543) (lf 11879653543)) (node (lf 417811) (lf 3285391) (lf 417811) (lf 417811)) (node (lf 15638012041) (lf 3219847) (lf 15638012041) (lf 15638012041))) (node (node (lf 85232590957988797898440714) (lf 1810525) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1053937981860438154) (lf 139104396091565) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1515577) (lf 3260709) (lf 1515577) (lf 1515577)) (node (lf 14832771277) (lf 123154966773776) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 9799024774) (lf 132505178595529) (lf 131951865233436) (lf 9799024774)) (node (lf 157232310468622) (lf 139103053717661) (lf 157232310468622) (lf 157232310468622)) (node (lf 96768768655502) (lf 139104664330421) (lf 96768768655502) (lf 96768768655502)) (node (lf 1581121) (lf 3342661) (lf 1581121) (lf 1581121))) (node (node (lf 1171471) (lf 6241820755) (lf 131956025983066) (lf 1171471)) (node (lf 1417385) (lf 23757406307) (lf 1417385) (lf 1417385)) (node (lf 132504104607917) (lf 3129472) (lf 132504104607917) (lf 132504104607917)) (node (lf 1468216364308684806) (lf 3309923) (lf 1468216364308684806) (lf 1468216364308684806))) (node (node (lf 12013756563) (lf 14564360392) (lf 12013756563) (lf 12013756563)) (node (lf 11879653513) (lf 130307900334283) (lf 11879653513) (lf 11879653513)) (node (lf 12081062034) (lf 3449251) (lf 12081062034) (lf 12081062034)) (node (lf 58829979639883) (lf 3359103) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 120409073885339) (lf 68725718605901) (lf 120409073885339) (lf 120409073885339)) (node (lf 11879686315) (lf 13577380161132188991536) (lf 11879686315) (lf 11879686315)) (node (lf 532537) (lf 3408175) (lf 532537) (lf 532537)) (node (lf 1695823) (lf 1277980) (lf 1695823) (lf 1695823)))) (node (node (node (lf 11208351879) (lf 132506252353741) (lf 131953878499386) (lf 11208351879)) (node (lf 2214830097) (lf 53332555800609) (lf 2214830097) (lf 2214830097)) (node (lf 62125695688749) (lf 1693423836420964408) (lf 62125695688749) (lf 62125695688749)) (node (lf 106115288670369) (lf 3490127) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 3154239499) (lf 14832804051) (lf 138553498501216) (lf 3154239499)) (node (lf 1368103) (lf 15637995687) (lf 1368103) (lf 1368103)) (node (lf 132504104607889) (lf 1056881) (lf 132504104607889) (lf 132504104607889)) (node (lf 113263121064070) (lf 3482023) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 1269787) (lf 1558296054712647706) (lf 1269787) (lf 1269787)) (node (lf 1400875) (lf 1941613) (lf 1400875) (lf 1400875)) (node (lf 12148170901) (lf 3383707) (lf 12148170901) (lf 12148170901)) (node (lf 129207314800843) (lf 3473791) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 1286173) (lf 123709890978005) (lf 1286173) (lf 1286173)) (node (lf 1433647) (lf 132506789224625) (lf 1433647) (lf 1433647)) (node (lf 1414163272303001642) (lf 3424567) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 114912858267791) (lf 1687630) (lf 114912858267791) (lf 114912858267791)))) (node (node (node (lf 5033385995) (lf 132506252353681) (lf 128655746220096) (lf 5033385995)) (node (lf 6509830161) (lf 12987084341976047943712) (lf 6509830161) (lf 6509830161)) (node (lf 62125695688721) (lf 68727329366109) (lf 62125695688721) (lf 62125695688721)) (node (lf 178126521466952) (lf 3539287) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 113811198713999) (lf 16443482325) (lf 113811198713999) (lf 113811198713999)) (node (lf 11745435815) (lf 1908841) (lf 11745435815) (lf 11745435815)) (node (lf 3959857203) (lf 3162371) (lf 3959857203) (lf 3959857203)) (node (lf 14564270279) (lf 3375481) (lf 14564270279) (lf 14564270279))) (node (node (lf 6107127827) (lf 120960977617098) (lf 6107127827) (lf 6107127827)) (node (lf 102816082665643) (lf 68727060930637) (lf 102816082665643) (lf 102816082665643)) (node (lf 170428060811302) (lf 3473695) (lf 170428060811302) (lf 170428060811302)) (node (lf 6241755211) (lf 102264245534736) (lf 6241755211) (lf 6241755211))) (node (node (lf 121506840682651) (lf 139103053766869) (lf 121506840682651) (lf 121506840682651)) (node (lf 1360113478899417126) (lf 132506722107568) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 12550815898) (lf 3277117) (lf 12550815898) (lf 12550815898)) (node (lf 113813011087502) (lf 1966192) (lf 113813011087502) (lf 113813011087502))))) (node (node (node (node (lf 1138823) (lf 62128917192777) (lf 119857237147676) (lf 1138823)) (node (lf 990879889489035404) (lf 139103322218701) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97318524477583) (lf 8389566549) (lf 97318524477583) (lf 97318524477583)) (node (lf 68723839311925) (lf 3547567) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 11476885643) (lf 6107586579) (lf 131955220676686) (lf 11476885643)) (node (lf 123708011454609) (lf 123709823778976) (lf 123708011454609) (lf 123708011454609)) (node (lf 132504104607919) (lf 16980541676) (lf 132504104607919) (lf 132504104607919)) (node (lf 1630279) (lf 3490145) (lf 1630279) (lf 1630279))) (node (node (lf 3422773267) (lf 729173) (lf 3422773267) (lf 3422773267)) (node (lf 12416524455) (lf 131957033337000) (lf 12416524455) (lf 12416524455)) (node (lf 102816485367955) (lf 3293443) (lf 102816485367955) (lf 102816485367955)) (node (lf 8560262142083443769480) (lf 3375485) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 102814874558611) (lf 68725987057755) (lf 102814874558611) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 1080994218401956012) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 4362543157) (lf 3309861) (lf 4362543157) (lf 4362543157)) (node (lf 15906513101) (lf 128652524994576) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 2617368583) (lf 132506252353743) (lf 138548935098396) (lf 2617368583)) (node (lf 19193397262) (lf 139103053652125) (lf 19193397262) (lf 19193397262)) (node (lf 96218677297294) (lf 16913440948) (lf 96218677297294) (lf 96218677297294)) (node (lf 35738222010401) (lf 3162439) (lf 35738222010401) (lf 35738222010401))) (node (node (lf 3154255887) (lf 6241853525) (lf 138553095848026) (lf 3154255887)) (node (lf 1482921) (lf 1917155) (lf 1482921) (lf 1482921)) (node (lf 106114751733905) (lf 1056893) (lf 106114751733905) (lf 106114751733905)) (node (lf 13893181639) (lf 3391851) (lf 13893181639) (lf 13893181639))) (node (node (lf 14161240211) (lf 15034163400) (lf 14161240211) (lf 14161240211)) (node (lf 15637815465) (lf 130307900334251) (lf 15637815465) (lf 15637815465)) (node (lf 3825639475) (lf 3482023) (lf 3825639475) (lf 3825639475)) (node (lf 50033081278475) (lf 3383707) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 120409073868947) (lf 68725718605853) (lf 120409073868947) (lf 120409073868947)) (node (lf 15906218155) (lf 13577380161132188794928) (lf 15906218155) (lf 15906218155)) (node (lf 466985) (lf 3457327) (lf 466985) (lf 466985)) (node (lf 43435743043599) (lf 1425454) (lf 43435743043599) (lf 43435743043599)))) (node (node (node (lf 13355835527) (lf 123709085556881) (lf 113262583201856) (lf 13355835527)) (node (lf 4362346525) (lf 53332555735073) (lf 4362346525) (lf 4362346525)) (node (lf 35737416622121) (lf 1693423836420833336) (lf 35737416622121) (lf 35737416622121)) (node (lf 12953518256) (lf 3408215) (lf 12953518256) (lf 12953518256))) (node (node (lf 3154239495) (lf 16443416787) (lf 131957099724906) (lf 3154239495)) (node (lf 3154452519) (lf 1859751) (lf 3154452519) (lf 3154452519)) (node (lf 8855234388183685070992) (lf 1056865) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416071) (lf 3391859) (lf 5436416071) (lf 5436416071))) (node (node (lf 3959660571) (lf 1558296054712582170) (lf 3959660571) (lf 3959660571)) (node (lf 58827026571307) (lf 68727060930667) (lf 58827026571307) (lf 58827026571307)) (node (lf 16443154611) (lf 3244315) (lf 16443154611) (lf 16443154611)) (node (lf 120410416439435) (lf 3506559) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 33537319477275) (lf 123709890977997) (lf 33537319477275) (lf 33537319477275)) (node (lf 26941189349391) (lf 132506990739664) (lf 26941189349391) (lf 26941189349391)) (node (lf 1414162721943142426) (lf 3506487) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 114363102478534) (lf 1785946) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 10403029131) (lf 8855378520966094717072) (lf 131954281152576) (lf 10403029131)) (node (lf 6510092321) (lf 123709890961569) (lf 6510092321) (lf 6510092321)) (node (lf 106114751783085) (lf 14020102025498824900700) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679561) (lf 3391835) (lf 1679561) (lf 1679561))) (node (node (lf 113811198697611) (lf 22951952466) (lf 113811198697611) (lf 113811198697611)) (node (lf 11745419399) (lf 7584161865) (lf 11745419399) (lf 11745419399)) (node (lf 434227) (lf 3187075) (lf 434227) (lf 434227)) (node (lf 14564335817) (lf 3424633) (lf 14564335817) (lf 14564335817))) (node (node (lf 3959644171) (lf 120960977617050) (lf 3959644171) (lf 3959644171)) (node (lf 102816082649227) (lf 68727060930605) (lf 102816082649227) (lf 102816082649227)) (node (lf 20804206642) (lf 3490079) (lf 20804206642) (lf 20804206642)) (node (lf 6241787981) (lf 105562780467216) (lf 6241787981) (lf 6241787981))) (node (node (lf 121506572230797) (lf 139103053766861) (lf 121506572230797) (lf 121506572230797)) (node (lf 1360113478899417102) (lf 7852417075) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 12550750362) (lf 3350935) (lf 12550750362) (lf 12550750362)) (node (lf 1712209) (lf 2064508) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1204359) (lf 123709085573325) (lf 123155772080156) (lf 1204359)) (node (lf 2214813711) (lf 123709890863261) (lf 2214813711) (lf 2214813711)) (node (lf 96768768688294) (lf 8389566549) (lf 96768768688294) (lf 96768768688294)) (node (lf 68723839311917) (lf 3178821) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 13624369291) (lf 679955) (lf 138552290541646) (lf 13624369291)) (node (lf 123156108116112) (lf 123709555343520) (lf 123156108116112) (lf 123156108116112)) (node (lf 132503030849681) (lf 16980541660) (lf 132503030849681) (lf 132503030849681)) (node (lf 5302198343) (lf 3514795) (lf 5302198343) (lf 5302198343))) (node (node (lf 5570256915) (lf 794713) (lf 5570256915) (lf 5570256915)) (node (lf 15637749927) (lf 1925227) (lf 15637749927) (lf 15637749927)) (node (lf 102266662445202) (lf 3326211) (lf 102266662445202) (lf 102266662445202)) (node (lf 1663051) (lf 3391869) (lf 1663051) (lf 1663051))) (node (node (lf 102814874558603) (lf 53332555816989) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094009387) (lf 1135037413930401964) (lf 4094009387) (lf 4094009387)) (node (lf 466997) (lf 3326245) (lf 466997) (lf 466997)) (node (lf 15906611405) (lf 131951059927056) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 4764852231) (lf 123709085573265) (lf 119859250413626) (lf 4764852231)) (node (lf 19193348110) (lf 8265136760400524181660) (lf 19193348110) (lf 19193348110)) (node (lf 1450033) (lf 16443408564) (lf 1450033) (lf 1450033)) (node (lf 11806492703664571351088) (lf 3342663) (lf 11806492703664571351088) (lf 11806492703664571351088))) (node (node (lf 5301739535) (lf 7852466261) (lf 128657893703776) (lf 5301739535)) (node (lf 1482925) (lf 1908935) (lf 1482925) (lf 1482925)) (node (lf 132504104607913) (lf 8658067569) (lf 132504104607913) (lf 132504104607913)) (node (lf 13490512007) (lf 3457387) (lf 13490512007) (lf 13490512007))) (node (node (lf 14161436819) (lf 1794139) (lf 14161436819) (lf 14161436819)) (node (lf 15637881001) (lf 130307900137643) (lf 15637881001) (lf 15637881001)) (node (lf 7852204085) (lf 3514795) (lf 7852204085) (lf 7852204085)) (node (lf 58829979607051) (lf 3408255) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 120409073868939) (lf 68725987057741) (lf 120409073868939) (lf 120409073868939)) (node (lf 11879686285) (lf 132507057856689) (lf 11879686285) (lf 11879686285)) (node (lf 12416614568) (lf 3506479) (lf 12416614568) (lf 12416614568)) (node (lf 1504246261309063182) (lf 1523770) (lf 1504246261309063182) (lf 1504246261309063182)))) (node (node (node (lf 92368641532038) (lf 132506252353737) (lf 119859653066816) (lf 92368641532038)) (node (lf 6509830173) (lf 12987084341976316444752) (lf 6509830173) (lf 6509830173)) (node (lf 62125695688745) (lf 1693423835615526968) (lf 62125695688745) (lf 62125695688745)) (node (lf 12953518240) (lf 3424599) (lf 12953518240) (lf 12953518240))) (node (node (lf 5301985295) (lf 14832836821) (lf 138554169589866) (lf 5301985295)) (node (lf 3154436103) (lf 15235342503) (lf 3154436103) (lf 3154436103)) (node (lf 8855301943827363070096) (lf 1056833) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5973286983) (lf 3424627) (lf 5973286983) (lf 5973286983))) (node (node (lf 6107144219) (lf 1558295504352788506) (lf 6107144219) (lf 6107144219)) (node (lf 58827831894059) (lf 62129722712141) (lf 58827831894059) (lf 58827831894059)) (node (lf 12416622741) (lf 3408159) (lf 12416622741) (lf 12416622741)) (node (lf 1053955576194228362) (lf 3539327) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 51129505521691) (lf 139103322218715) (lf 51129505521691) (lf 51129505521691)) (node (lf 26941189316623) (lf 132506990739632) (lf 26941189316623) (lf 26941189316623)) (node (lf 102816351084699) (lf 3522871) (lf 102816351084699) (lf 102816351084699)) (node (lf 114363102478478) (lf 1835104) (lf 114363102478478) (lf 114363102478478)))) (node (node (node (lf 10403045515) (lf 1728595) (lf 138551351017536) (lf 10403045515)) (node (lf 106113677893777) (lf 123709890896033) (lf 106113677893777) (lf 106113677893777)) (node (lf 106114751783081) (lf 14020102025498824900668) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745097) (lf 3490139) (lf 1745097) (lf 1745097))) (node (node (lf 113811198697607) (lf 22951952454) (lf 113811198697607) (lf 113811198697607)) (node (lf 95668787273862) (lf 7584161833) (lf 95668787273862) (lf 95668787273862)) (node (lf 3959840787) (lf 3195139) (lf 3959840787) (lf 3959840787)) (node (lf 15638077641) (lf 3449251) (lf 15638077641) (lf 15638077641))) (node (node (lf 6107127819) (lf 120960977551514) (lf 6107127819) (lf 6107127819)) (node (lf 129205167055019) (lf 139104396091627) (lf 129205167055019) (lf 129205167055019)) (node (lf 20804206630) (lf 3522847) (lf 20804206630) (lf 20804206630)) (node (lf 14027432139) (lf 113259361976336) (lf 14027432139) (lf 14027432139))) (node (node (lf 720662262378037388) (lf 139103053766813) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1360112928808026126) (lf 203417436569682) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 102816283967642) (lf 3375425) (lf 102816283967642) (lf 102816283967642)) (node (lf 62127843434573) (lf 102265050841116) (lf 62127843434573) (lf 62127843434573))))) (node (node (node (node (lf 1204363) (lf 123709085573321) (lf 128653330300956) (lf 1204363)) (node (lf 19193397274) (lf 139103322218653) (lf 19193397274) (lf 19193397274)) (node (lf 96768768688270) (lf 8389566517) (lf 96768768688270) (lf 96768768688270)) (node (lf 95509714816837451367415836) (lf 3293509) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 918828891648401546) (lf 14228807826) (lf 123159932829786) (lf 918828891648401546)) (node (lf 160532187676712) (lf 1013430876934635680) (lf 160532187676712) (lf 160532187676712)) (node (lf 106114751766673) (lf 16980476124) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302181895) (lf 3539297) (lf 5302181895) (lf 5302181895))) (node (node (lf 12013707411) (lf 15034163412) (lf 12013707411) (lf 12013707411)) (node (lf 12416589993) (lf 1630362445917274154) (lf 12416589993) (lf 12416589993)) (node (lf 12483723443) (lf 3350935) (lf 12483723443) (lf 12483723443)) (node (lf 50033081294923) (lf 3416479) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 120407060603019) (lf 68725718605909) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094042157) (lf 13577380161132188991568) (lf 4094042157) (lf 4094042157)) (node (lf 4362543145) (lf 3211559) (lf 4362543145) (lf 4362543145)) (node (lf 15906480269) (lf 138548129792016) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 11208302727) (lf 132505178595473) (lf 128655343566906) (lf 11208302727)) (node (lf 1318945) (lf 1843297) (lf 1318945) (lf 1318945)) (node (lf 35737416622125) (lf 1693423836420964440) (lf 35737416622125) (lf 35737416622125)) (node (lf 11806492703664302850080) (lf 3457359) (lf 11806492703664302850080) (lf 11806492703664302850080))) (node (node (lf 43433863553039) (lf 14564368595) (lf 131956428636256) (lf 43433863553039)) (node (lf 12081004712) (lf 1908903) (lf 12081004712) (lf 12081004712)) (node (lf 132503030800529) (lf 8658067553) (lf 132503030800529) (lf 132503030800529)) (node (lf 13893165191) (lf 3375473) (lf 13893165191) (lf 13893165191))) (node (node (lf 117110136348821) (lf 1558296054712647754) (lf 117110136348821) (lf 117110136348821)) (node (lf 15637749897) (lf 129207784521898) (lf 15637749897) (lf 15637749897)) (node (lf 12416622771) (lf 3547567) (lf 12416622771) (lf 12416622771)) (node (lf 129207314784459) (lf 3441023) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 981870491076804746) (lf 68725987057693) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15906250925) (lf 132507057660081) (lf 15906250925) (lf 15906250925)) (node (lf 1531963) (lf 3522863) (lf 1531963) (lf 1531963)) (node (lf 1504246261309030414) (lf 1572928) (lf 1504246261309030414) (lf 1504246261309030414)))) (node (node (node (lf 1812062219) (lf 123709085524113) (lf 123158187999296) (lf 1812062219)) (node (lf 4362346513) (lf 12987084341976316444704) (lf 4362346513) (lf 4362346513)) (node (lf 62126769446959) (lf 2072701) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953452704) (lf 3490135) (lf 12953452704) (lf 12953452704))) (node (node (lf 96216999387271) (lf 16443449557) (lf 138554572243056) (lf 96216999387271)) (node (lf 1324083581899038726) (lf 127558517047462) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1466419) (lf 8657969249) (lf 1466419) (lf 1466419)) (node (lf 14027399367) (lf 3252619) (lf 14027399367) (lf 14027399367))) (node (node (lf 3959644179) (lf 121510733373595) (lf 3959644179) (lf 3959644179)) (node (lf 58827026554891) (lf 62129722712109) (lf 58827026554891) (lf 58827026554891)) (node (lf 16443187381) (lf 3440927) (lf 16443187381) (lf 16443187381)) (node (lf 1053962173263995018) (lf 1179664) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 51131384602653) (lf 123709890977949) (lf 51131384602653) (lf 51131384602653)) (node (lf 25841409253391) (lf 132506990543024) (lf 25841409253391) (lf 25841409253391)) (node (lf 12550815914) (lf 3522875) (lf 12550815914) (lf 12550815914)) (node (lf 114363102445710) (lf 1917034) (lf 114363102445710) (lf 114363102445710)))) (node (node (node (lf 11476787339) (lf 696403) (lf 119860592590926) (lf 11476787339)) (node (lf 123705863938193) (lf 123709823844560) (lf 123705863938193) (lf 123705863938193)) (node (lf 132503030849705) (lf 14020102025498824769596) (lf 132503030849705) (lf 132503030849705)) (node (lf 1745101) (lf 3318163) (lf 1745101) (lf 1745101))) (node (node (lf 7674566190327676371080) (lf 22951903302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541159) (lf 16175145161) (lf 3825541159) (lf 3825541159)) (node (lf 483379) (lf 3227907) (lf 483379) (lf 483379)) (node (lf 15638143177) (lf 3187075) (lf 15638143177) (lf 15638143177))) (node (node (lf 6107389979) (lf 120410617757850) (lf 6107389979) (lf 6107389979)) (node (lf 129205167022219) (lf 139104396091597) (lf 129205167022219) (lf 129205167022219)) (node (lf 20804157478) (lf 3178789) (lf 20804157478) (lf 20804157478)) (node (lf 14832738507) (lf 119856431841296) (lf 14832738507) (lf 14832738507))) (node (node (lf 990879889489084564) (lf 139103322218709) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97318524510375) (lf 203417436438578) (lf 97318524510375) (lf 97318524510375)) (node (lf 68723570860085) (lf 3440961) (lf 68723570860085) (lf 68723570860085)) (node (lf 62128917192783) (lf 105563585773596) (lf 62128917192783) (lf 62128917192783))))))
set_option maxRecDepth 65536 in
private def p2500260 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0221cc1bb0341 0xef41dd4381869e 0x63c188837f0777 0xd441e4832886ff) (w 0x10ee1e583c886a3 0xa641d0c3290742 0x10ee21d83b8887b 0xb0a21fc1d104b1)) (q (w 0x77421c4441837a 0xf241e583ae83bb 0xf2e1a7835c8793 0xf5221cc3d30651) (w 0xd761ae8329069e 0x110e1b583b106b1 0xf82222c05f0111 0x7da1f0c09b012e))) (q (q (w 0x110c0444447841a 0x5160a781448893 0xd061a08361014d 0x105420b82750839) (w 0x112e16e82f286c3 0xa84151822f03b9 0x22226c25d04b6 0x82c152444f81b6)) (q (w 0xe8e1d283a288a3 0xa921c7c3b1071d 0xe941c84453842a 0xd261a483708723) (w 0xdc603180650011 0xd940cc83470711 0x115e10381a088ab 0xa84152828304fe)))) (q (q (q (w 0x115e139845688b3 0x6821e7c3cf0651 0xdaa22dc28304fe 0x8140d0434b8696) (w 0x5741a68372840b 0xef41ca436b86b6 0x117611e8357072b 0xdba22fc34906ad)) (q (w 0x9ec0d0436f869e 0x118e1e383c488c3 0x105a1a6c34d06b5 0x46c057435b82d2) (w 0x119e1c2819888cb 0xd1e053834706c9 0x64a1b2c11d08c9 0x85422d44658246))) (q (q (w 0xe6e1e3839a88d3 0x4a40cb43938726 0xfec19683f888d7 0x11be110841488db) (w 0x11c62028055084d 0x22a1e9c3a507a5 0xccc217447386ba 0x6fc17c44758662)) (q (w 0x9ac21344778376 0x7da23cc4050862 0x1240a4447b835e 0xed223ec17702f6) (w 0x78c17243b5877a 0x7521dec2f905ea 0x11fe12d825f03be 0x7da240c3b90629))))) (q (q (q (q (w 0x53c0bc448383f6 0x121e07480ae890b 0xd7c244c3bf0671 0x35c1afc0a70002) (w 0xf1c1d940d381a6 0xece0b4841881af 0xce619d83390001 0x38a19dc30105fd)) (q (w 0xf1c1b4448b81d2 0x42c2458108891b 0x123e06a83ec8917 0xc7a1a7c34f06ed) (w 0x7440fc431f8602 0x12460b4818e86ef 0xc32230c27908c1 0xec41d64493846e))) (q (q (w 0xec606a82c6875b 0xb8a24ac3c70755 0xafc17942ef85de 0xeae24683aa892f) (w 0x2ba246c239064d 0xc04212449985c2 0xa9413884568937 0x82c14f44578542)) (q (w 0x127e13981a0893b 0x4d2250c2350341 0x6e40d04135815a 0x9c6138849e8947) (w 0x81224fc3ad058d 0x82c0f94205840e 0x2b40998196840f 0x12241c244a58156)))) (q (q (q (w 0x6521c2c1990002 0x31c0b64145828a 0x129e0cb81950913 0xa8210ac2150341) (w 0x67c12482a503c2 0x85c0d044a98336 0x115622a80a68957 0x22256c1b90361)) (q (w 0x7ca257c01d0022 0x9d419244b183a2 0xca421d83128967 0xa5a25ac3010877) (w 0xe6c1e643a18742 0x12e6194824f096f 0x71e0e381cb0709 0x96c12c802503a9))) (q (q (w 0x56c22f808a8977 0x12fe0a9830c897b 0x5da10ac2110429 0x2441f444c182a6) (w 0x117c0ad44c387ae 0x117622e808688bf 0x8f419483d3072d 0x13161e6832887a7)) (q (w 0xca41e283c70799 0xe240cc43c58636 0xc761e1831c8713 0xf521cbc3a5072d) (w 0x5ce1948173069e 0xf541bac38306e9 0xca21c1c32902b6 0x9cc12c43c78792)))))) (q (q (q (q (q (w 0xe1c0cc43c9839e 0xe1e1d2839c8333 0xe7619484b704a1 0xe9615182350549) (w 0x21a1c3430001 0xcf40004345868a 0x619f8000867b 0xca2053c363014d)) (q (w 0xf44194433f87aa 0xd8e1df838a8653 0x219ec3c10679 0xe7c1a14001876e) (w 0x6661cf81988687 0x12fa1a2c37b0689 0x78c177437b8466 0xf3c1ca823e83c7))) (q (q (w 0xe2e01180e085df 0x75a1cfc35106f9 0x860fb81f30042 0xe120c2c185068d) (w 0x13120ebc1a7034a 0x27c15143478736 0xe7e1cf818e876f 0xefe21c834d010d)) (q (w 0xc921e0c1610329 0x6940e343cd8466 0x11521eac1a707a3 0xb9a16dc2db05b2) (w 0xe340d443c7878e 0x1440434345868a 0x1541358250871b 0x12de0e484b888ab)))) (q (q (q (w 0xa26144828b0341 0x65a145c2d30635 0x6f417a44b98262 0xea415444bf85ee) (w 0xa2e180828a898f 0x5e2264c25702f1 0x6fc22544cb80d2 0x1940bd44cd8376)) (q (w 0x12c11340df81be 0x73c1e484cf84ba 0xa8a0e7c19f04e6 0xb641734273842a) (w 0x13460ea825c8793 0x12ec11380070096 0x112e15f844a8097 0x96225dc225047d))) (q (q (w 0xed417e4259899e 0x7840d042fd879e 0x134e1708322899f 0x10fa117c22f087d) (w 0x8ba119c2390466 0x1b4004422f846a 0x7140fa406d80d6 0x10fe16f8326846b)) (q (w 0xb8a26ac0c10179 0x88411d44d7833e 0x136e0dc802089b3 0x66c0dc84cd0041) (w 0x13760268226899b 0xb6a26fc0ef0645 0xb6a183c307060a 0xd0a15ec2bb057a))))) (q (q (q (q (w 0x68216dc05900ba 0x29a142c2850502 0xc9a087c10f0226 0x1a40bd44e184fe) (w 0x4408184d489c7 0x40e01b81088023 0x42226ac0dd02f5 0x922178c2af05e2)) (q (w 0x6741254249846e 0x8341514247848e 0x49e09381968497 0x7d40fb81df0945) (w 0x5ec02481768947 0x139e230825a89cb 0x133a0f9c20903e5 0x82612f825d0462))) (q (q (w 0xeae07d83ab058d 0x7e40fa81b70411 0x35e06b82fe8413 0x89a17fc36f01f1) (w 0xf3427344cf8462 0x5c213cc19d04f2 0x81209cc13902fe 0x128a0bfc2a50502)) (q (w 0x92c102c2a5074a 0x6ac22d43cd841a 0xd401583dc8947 0x13a601a847289cf) (w 0x13ae20b809907b5 0x104a276c1ff03d9 0xd420944ef822e 0x41c257810489e3)))) (q (q (q (w 0x13ce0bd84e5095f 0x412026c04d04bd 0xc3227ac0c70186 0x53c0bb448d891a) (w 0xc2e246830a89ef 0x99613182650815 0xbd2246c21505f1 0x9bc21542f585ba)) (q (w 0xf9a132c2650806 0x31c243426f8602 0xb8e0f282e2890f 0x13dc192832301ba) (w 0x37416744f982ae 0x13f627a80ae89f7 0xc92132c26508f1 0x652171c32305c6))) (q (q (w 0x84c255447989f2 0x116c230828c8427 0x78611c828903c2 0x13d4084801f01c5) (w 0x8e606380c30152 0xc9a230c2dd064d 0x94a0f0c32303c2 0x1a412d42538392)) (q (w 0xcb416983c68957 0x13d60df82c2878f 0x9141fa44f9819a 0x6740cf821a89ff) (w 0x42400f8104833b 0x32c0628108803f 0x86e13b844c818b 0x78a226c3090341))))))) (q (q (q (q (q (q (w 0xf8427540ef81de 0xc7e195831e83c7 0x11e21f0c1bb0999 0xcac25a4479815a) (w 0xa2e198828a896b 0x133621880950815 0x38a0e8c1d10411 0x7e082801f01d6)) (q (w 0x12a415184a10549 0xee01d800881c7 0x952082c4d9084d 0x48c0cb44a18392) (w 0x140613a832689d7 0x134e170830b09a5 0x1ba1a0c34106f1 0x96272817b004a))) (q (q (w 0x136035804d02f1 0x42a1bcc0dd09e5 0xc2c1914503806e 0x91e14d82468617) (w 0xb8c18584d70619 0x92282c15709af 0x1ac257425784ae 0x13f627b84fc8a0f)) (q (w 0x22422280530805 0x10840e48426888b 0x1fc00d80268a13 0xccc21e401b8106) (w 0x20e01583d680ff 0xbe217fc2ff067d 0x534053450b841e 0xd4210414d817e)))) (q (q (q (w 0x4161cb81048a1b 0x65a1cfc169073d 0x60c0c2450f8242 0x61610083c88307) (w 0x8d2100c14302f1 0xa0410942358052 0x422109c2a50542 0x53c23242818052)) (q (w 0x119616082f48793 0x8e203ec0ed00f9 0x682076c0cd05ea 0x79617b847703ca) (w 0x5ca11cc1310a15 0xd7a09ec057027a 0x6040af80b50166 0x4f40b9817100b6))) (q (q (w 0xcfc1a783750272 0xe940f282a280b7 0x114209cc131016b 0xd0a05ac20b016a) (w 0xbda09ec0330062 0x8641db417185ba 0x606051824a82e7 0x3b217ac20b05f1)) (q (w 0x55c19140ed823e 0xe940f282a4869f 0x7241d841e58546 0x8d611a82c6874b) (w 0x142a19dc2210675 0xd4c03043b18582 0x110c07e40018002 0x4241f540618116))))) (q (q (q (q (w 0xd4e22f808681fb 0x140a0c3c341030d 0xf4085434181ba 0xb6e01982da876f) (w 0x10ba221c02d08e5 0x5a41f7445f865a 0x140e01583e488ef 0x52400380e109c9)) (q (w 0x144600e806e8a17 0xe1202fc05f077d 0x14037451380b2 0x45c1cf40038006) (w 0x4bc1d8406f866a 0x87e10f8384825f 0x9521d8c09507fd 0x10da0e6c05d039a))) (q (q (w 0x4ca28ac337065e 0xfba28bc0ab015a 0x2541f445198136 0x26604c83d68a37) (w 0x1372269c0ad09a5 0x9f4255817904f2 0x7fc21e427980d2 0x1f60c8807c84fb)) (q (w 0xb8a0c8c3510901 0xb041de448189be 0x12ae054812d077b 0x1032088c111014d) (w 0xf121fec3fd00aa 0x112407d44dd85a6 0x61619681848893 0xe7a12bc25702f5)))) (q (q (q (w 0x67c268439f866a 0x89e23f82270462 0x8c6192843f0899 0x10b2070c0e901c1) (w 0x8cc0ce40e985a6 0x12cc249830d053e 0x77412c419d84ea 0x136c07141dd8546)) (q (w 0xa8a119c4a9054a 0x4741f5444d84ea 0x12a627583ea88ff 0x10c21b2c36507d5) (w 0x4e415244d1848a 0x136e122842e8273 0xc9a245c0b10915 0xa1c151819701de))) (q (q (w 0xec604d83b081df 0x104a26fc09b0825 0x128620c84150942 0x87a275c1530649) (w 0x284077421f844a 0x41e08383ea81df 0x22112c0dd07d5 0x32400a451d835e)) (q (w 0xbda00ac2f90386 0x2641fa401f803e 0x32626f84208133 0xfd226fc09b0829) (w 0x24c201451f8a32 0x137e26f84268a43 0xf5a04cc4b90131 0x85c1524523812e)))))) (q (q (q (q (q (w 0x149612983e2842f 0x10ba293c09307d1 0x7fc21440e981d2 0x53c0ca4529883e) (w 0x25c1ee452b815e 0x24c20243dd8826 0x21a1d8c3b1082e 0xb7425f436b86d6)) (q (w 0x12fe08b818c880b 0xfba10bc0a3042d 0x24c20e45278a4e 0x1154200440b8816) (w 0xef605483bc8803 0x10c2081c0bb0205 0x129424440e981d2 0x10c222ac197032a))) (q (q (w 0xfd222fc51508be 0xf2c04544898136 0xd541cd8250894b 0x8fc11083f286ab) (w 0x107c11084008a2b 0xd340454401884a 0x11f2296c0fb06da 0x94167452f815a)) (q (w 0xd40f742cf81ba 0x14ce02980888a63 0xe1229ac02b0a59 0xa52114c229008a) (w 0xccc12284390746 0xfe03d803e870b 0xe6203dc35d0119 0x6e4258435d894a)))) (q (q (q (w 0x136420a41bb8376 0xee1db803a8963 0x9521cec2210739 0x47c1f545378442) (w 0x14ee19a83ee8a73 0x821b0c22106c1 0x13dc23e40218946 0x12be25783ea8947)) (q (w 0x94a29ec10b07d5 0x9d40254253870e 0x14fe141843e8097 0x112e22d829d0895) (w 0x7822a0c22104a1 0x4dc0ad41e185ba 0x15160b484128a87 0x13122a3c397047d))) (q (q (w 0x73428940d781ae 0xe6c134826704aa 0x131425b81a7034a 0x69611081c905de) (w 0x8fa0e6c0350119 0x7ae12a808d03d6 0xa5a11fc49f0651 0xb0417c42ef84c6)) (q (w 0x36408d84f28737 0x6c600981b0893f 0xb4c19683510639 0x3ae075830a863b) (w 0x2ec1db44b78946 0xbe40f882b6876f 0xec08541f18212 0x13ce1a7830a8077))))) (q (q (q (q (w 0x116c13f82bf0919 0xadc0db81b084ff 0xb0405c839b0212 0x43415c837e8363) (w 0x7da0dbc2f705e6 0xc8a008c2b70022 0xb741c542f38612 0xbde1a784f7090a)) (q (w 0x5da11fc1c9047d 0x12821bfc1790716 0x121c0ca438b88de 0xaac15b439b832e) (w 0x116c14d81c288df 0xdec0bc41c3853a 0xa6e13a832504b6 0x101a1bdc5210829))) (q (q (w 0x105a21ac43504d6 0x5b40c944878a32 0x6b60d682b6891b 0x1442224c02b0891) (w 0x53c1cd44a18092 0x1e401f439b832a 0x144629d8438807f 0x95a277c4ef0845)) (q (w 0x5dc0bd84eb00f2 0x144e015847284af 0xfa228cc33107f1 0x1122290c3ed0a66) (w 0xf8422d405380a6 0x82c22c844d0546 0x1126124832487c3 0xa5a195c32b07f5)))) (q (q (q (w 0x8dc0ee4297848a 0x9ec21f41dd8542 0x9ee19782ee846f 0x1372177c0ad05ed) (w 0x47c0d842f7865a 0x6de19a81b68363 0x12da13ec33704f9 0x86c293432d815a)) (q (w 0xa060868280865f 0xfda19ac33107c9 0xcc42044337891e 0x104619884108813) (w 0x2ba21fc51b07e9 0xff4044444d89d6 0x3a411f4089888a 0x117c2138421085a))) (q (q (w 0x107c131842481d3 0x98e02883be847f 0x97612e84cf04bd 0xfaa12fc0690435) (w 0x124420c42cf859e 0x5ec250817687fb 0x49c2358334888b 0xf8c0488406824f)) (q (w 0xd561aa8086880f 0xd1e29d83470715 0xbf2153c1fb054d 0xe941f942a98552) (w 0x25c1ef438b87ee 0x3141f543a5882a 0x13d422082a4818b 0x11660ab8324854b)))))))) (q (q (q (q (q (q (q (w 0x68611781bb0341 0xfaa080c10107d5 0x148c1f7403d807a 0xf7c19d83e68377) (w 0x10e421e8104845f 0x4d60558134820b 0x33e0e080cf0585 0xc1421d822b0635)) (q (w 0xdf40c681830712 0xba415d83510786 0x9420c1c351075e 0xc0c15441c18726) (w 0x7241a181c70752 0xe1c12741c78396 0x46608c85348457 0xca423983ad0469))) (q (q (w 0x11f412b8478846b 0x7c2128c0dd09f6 0x47e16080b9023e 0x7820f8c0dd0981) (w 0x88c0f541e1880a 0x88e13083a083d7 0x42608482b103ed 0xbe20b8c1e102e1)) (q (w 0x6ac0f941098212 0x7ce05d834083c3 0x1ce03a8073063d 0xa8203ac3010639) (w 0xaa60478527050e 0x16e09f80d500b5 0x6c206ac1230a31 0x55c249816d093a)))) (q (q (q (w 0xcc41fc827f064a 0x3540c983790556 0x6c2158c33307ea 0xcb40b684d7023e) (w 0xe3424242c18556 0xde419f83cb0582 0x292160c2b10326 0xacc085428f851e)) (q (w 0xfd42598251088a 0x7c41928079051e 0x11e409084d501ba 0x48c08d811d015e) (w 0x23c15883be80f3 0x54c0bc805108f2 0x2bc09180790902 0xb8a03cc11b023a))) (q (q (w 0x23c16040dd8a0a 0xfd203cc079032e 0x2b4075410b8666 0x4641ef40ad8a5e) (w 0x145c0c940eb8852 0xb8a08cc47d0946 0x46e1bf84d702a6 0x8f408ec1a308dd)) (q (w 0x4dc0ad8373072e 0x5e2091c46506fe 0xdd40ad8137071a 0x68c11e83990796) (w 0x128c27982cb056e 0x30c066812301ba 0x30e095819302c2 0x113206ec2cd04ad))))) (q (q (q (q (w 0x14423881790446 0x50c12e4123877e 0x98c05680af02f2 0x2b423a84ff0246) (w 0x54c264828c8247 0xc9c19182f303be 0x2bc08d812301ba 0x1e404784ff0186)) (q (w 0x276051809d015a 0x27409882ef0325 0x28c27f80c3015e 0x27604780ad00f2) (w 0xf5c26c802b06b9 0x2941f5827907e6 0x13fc04e808f00f2 0x2942258460814b))) (q (q (w 0x8613a80208187 0x116c0e1800f0029 0x14540d1846f053a 0x8427384a50732) (w 0x9d414e832305da 0x64c2268153048e 0x27404780ab05de 0xdfc052853f07d6)) (q (w 0x142c03c80ad0186 0x2b403c80c306fe 0x3c03c811a801f 0xd7428a4015815a) (w 0xc2c16582b70346 0x145c09980c10196 0x64c0b084bc814b 0xa6c0418119014a)))) (q (q (q (w 0x4dc00a811902ea 0x3c04e808f015a 0xd5200ac07907d6 0x3ac14f822104c2) (w 0xadc27c80cd0882 0x13cc0ae82cb0162 0x20c052819302c2 0x3c04e85150346)) (q (w 0xdfc0bb80d107d6 0xe541a48079015a 0x5e4028808706ae 0x962052c08f002a) (w 0x14040ce8309059a 0x5dc05282750966 0x2b403c801506fe 0xf5a00ac00f013a))) (q (q (w 0x23c1f584750a26 0x27400a8079001e 0xeec15c8314801f 0x68c1ab80b1056e) (w 0x10fc22e808706d6 0xfc014807a802b 0x14415b80cf0882 0x43417f83ea807f)) (q (w 0x6b4144409d832e 0x2c401f82ad0012 0x11d400a8063013a 0x344063816109fe) (w 0xb2c02882ef08aa 0x8c0cb807901c2 0xc941a784f7090a 0x3c0ca84a702ae)))))) (q (q (q (q (q (w 0x85c0d584ac802b 0xc05e845b056e 0x8c07082cb08aa 0xa1c1a784f7090a) (w 0xa940ab84b3064a 0x129c1778197018e 0x5403c800f032a 0x14ec19b832b0007)) (q (w 0x23c086852c801f 0xa40fb84e6802b 0x4c404180148047 0x4a4007852b0a76) (w 0x11b400ac53b025a 0x10240298334807f 0x14ec04780a10146 0x10240488052813b))) (q (q (w 0x11c057807d024e 0x5140a780c70092 0x14ec208809d032a 0xc00a810d001e) (w 0x56085803f0a76 0x53c0a3832d0a15 0x54078853b0326 0x130c29040158656)) (q (w 0x11e13a825a807f 0xfc419582830041 0x14b2010c32b08d2 0xc9412481b90046) (w 0x127417a808f021a 0x3c1f0820b0302 0x841f8832b0a76 0x12740df84488047)))) (q (q (q (w 0xcac010802307e2 0x134c1bf40218216 0x1260d182b68047 0xcaa029c48d0a75) (w 0x55c0c9407d8932 0x9fc195853b064a 0x1f603e810b0656 0x3ec1b484950715)) (q (w 0x840f4800f09ce 0x1f4098810d05a2 0xc24025409d8a76 0xbc1d5404b8966) (w 0x103c20683d90392 0xdfc057804b013a 0xb7c03e810d0262 0x3c429d82d105c2))) (q (q (w 0x7a41958015001e 0x12e2017c10b0042 0x222025c53b0146 0x139c07d836d069a) (w 0x6540c9808f021a 0x3bc13a830d069e 0x3c19384e10646 0x42c025802103d2)) (q (w 0x3c400a832b0046 0x182011c02f0a76 0x4b40cb402f811e 0x4740f7404b8a76) (w 0xbc05882f903f6 0xfc1ac838f001e 0x2a40c980cd06fe 0x4b401a80f1002a))))) (q (q (q (q (w 0x12c29d80a10146 0x3e010810b0046 0x5610682050301 0x125a007c00f0a31) (w 0x1184270845b042a 0x3c19883f905ba 0xfaa007c10b0656 0x8629d800f00f2)) (q (w 0x64c02980ed0a31 0x8429d800f07d6 0x8e29d819308b2 0xbe401082af003d) (w 0xfac0cb829d02e2 0x42c011853b001e 0x3c1f580d50a32 0x12fc007c32b0a76))) (q (q (w 0x860078438803f 0xbf2011c00f0885 0xbe00782210602 0x3c13482d90789) (w 0x1740e58254807f 0x14e02c81ea8097 0x63a030c3d503d9 0x3c0c64079801e)) (q (w 0x226007829880fb 0xc3a04ec00f0625 0x3c18840a5801e 0x2ae00782ea8153) (w 0xc82056c00f05cd 0x3c17440bd801e 0x30e00782948183 0xe82063c00f08e5)))) (q (q (q (w 0x3c1c140cd801e 0x35600783d2819f 0xcfa06ec00f06a1 0x3c1e740eb801e) (w 0x3be00784c481db 0xefa085c00f0651 0x3c17f4119801e 0x47600784e88237)) (q (w 0x17a091c00f0321 0x3c1ce405f801e 0x4a600781a4824f 0x1ea095c00f052d) (w 0x3c06b407b801e 0x4c600783fc81af 0x71a099c00f0305 0x3c0824145801e))) (q (q (w 0x51e0078234820b 0x82007c00f00b5 0x109a02dc26b04a6 0x13c0404153848a) (w 0x55e0148482809f 0x3b20bac13f019d 0x84a0bbc4d9072a 0x5fc1504183813e)) (q (w 0x63606e837c82ff 0x136204cc08f0131 0x109a0c7c2210382 0x220c8c403012a) (w 0x53c0c9419d83e6 0x1f60c6807c829f 0x2aa0c6c26b0a81 0x151c01040ab83f6))))))) (q (q (q (q (q (q (w 0xf8c00783e6834b 0xa14139400f87b2 0x5e20cdc19f0336 0x56a0c5c18b0a86) (w 0x1840f7419f86b6 0x1e4086817080c3 0xa04045410d82d2 0x1e61c083cb00f2)) (q (w 0x3520b8c2290475 0xb6c04341c18346 0xe4428840878116 0xe44030408b8a62) (w 0x9dc26141c38042 0x74c003825c838f 0x72e0a0815e800f 0x77e0038067087d))) (q (q (w 0x19c0ef820d0985 0x74c003801d03ea 0x19e0288118803b 0x56a003c007003a) (w 0x760b4809d05f6 0x21426c8291024d 0x2761448230810b 0x56e09f83c1019d)) (q (w 0x2f2092c12507d5 0x304053829301ce 0x6141838199015a 0xc6405640a7860a) (w 0x2940538203070a 0xebc1dc816b02ca 0x3bc06e812308c6 0xd8c0d440a5848a)))) (q (q (q (w 0x122c0af40a788ce 0x3ac06383750052 0x2f602c8118815b 0xfb2073c13f02bd) (w 0x127c1f54123827e 0x36606c83ea82cb 0x8ea016c02d0801 0xeec1a48395003a)) (q (w 0x5c0ed8170803b 0x3341cb81b3001a 0x8406a8119018e 0x3360bb8105084e) (w 0x3561ca801d0961 0x5da082c0630401 0x6640a6416b848a 0xfcc02f83ec829b))) (q (q (w 0xa1c04f824a80bf 0x3412180a6813f 0x6940bb808d036a 0x76407583cb039a) (w 0x884010838704aa 0x11dc0ba400d824e 0x4741f8408d87da 0x9d40ee8324814f)) (q (w 0x58425a83fa823b 0x142429b41718482 0xfaa0bac42d084e 0x29c05b4037806e) (w 0x2c05f833d06ce 0xd2400b805701ce 0x33c07680c70232 0x9c2005c3ed027e))))) (q (q (q (q (w 0x5e05182a1042e 0x15e044827b0a51 0x1fe063815700fd 0x1440e881230159) (w 0x1c06381190052 0x1fe0e0807e8113 0x22602f80890015 0x5e12080170105)) (q (w 0x111c10e8047001d 0xfd400b81c10476 0xa4015805103a2 0x840638119072e) (w 0x2241f5805f0016 0x2c122807e801f 0x284119400b801e 0x23c0ad400f8416))) (q (q (w 0x115a005c3ed0016 0x5e04781cf0342 0x52023c24102fd 0x7341f840158072) (w 0x83c01c810880bf 0x20e10c81388073 0xfaa044c4b90985 0x9f421b40ad8a1e)) (q (w 0x4ac11f824500ae 0x2de09083ea80af 0xfaa05dc0bb07d5 0x2e41f540bf81b6) (w 0x36e07f83ea8173 0xfaa073c2f107d5 0x141c1f540ff89fa 0x4861e483ea8213)))) (q (q (q (w 0xfaa081c10307d5 0x3c407041238362 0x3c61db83ea81c3 0xfaa01dc03b07d5) (w 0x113c1f5411f823e 0x4fe0ce83ea8273 0xfaa03cc07907d5 0x541f540398072)) (q (w 0xe60928038802b 0x2320abc22b0041 0x45c098400b8016 0x4940f2408d8866) (w 0x27c293415b8432 0x56c0dd409f8376 0x5be0b7800a82b7 0x2a0c2c4e30015))) (q (q (w 0x50c005417b82f6 0x666112800a8287 0x2a035c06b0015 0x194005406980d2) (w 0x18e031800a80cb 0x2a0bec17d0015 0x364005417982f2 0x2fe05f800a81b3)) (q (w 0x2a06fc0df0015 0x1214005419d89ca 0x6a627b800a8343 0x2a012c0250015) (w 0x3fc005404d809a 0x426084800a81ff 0x20c3c16f030d 0x1b4005400182de)))))) (q (q (q (q (q (w 0x5be1b8800a80db 0x2a0d8c4a30015 0xb3c00541b388fa 0x5960b2800a839f) (w 0x2a0e9c4cb0015 0x111400541d984be 0xe001800a83bb 0x2a09cc1390015)) (q (w 0x62c005413f827e 0x2e082800a8317 0x2fc0ea804d044d 0x664074404d846e) (w 0x11dc06740e981a2 0x5260a78148820b 0x130a04fc003013d 0x23c0ad414f802a))) (q (q (w 0x23c05684c282b7 0x2dc08340ad80d2 0x14dc0e48434820f 0x16c20e41c9824e) (w 0x1064209841507fe 0x7560ec852680b7 0x8f40a982210349 0xb0a0ecc021072e)) (q (w 0x7dc15b81bd018a 0x31605d81af007a 0x6bc23d844108dd 0x11fc1b281430272) (w 0x58405881930202 0x3ac1ba80cf02be 0x2c60cc8179026e 0x841d1805707e9)))) (q (q (q (w 0x31c050802c80af 0x52405b822f00ae 0x2fc09b82270736 0x841c3800302f2) (w 0x66405880ed076a 0x3f401480c6805b 0x50c05780b908fe 0xb60bc80d9005a)) (q (w 0x5e4016808f0735 0xb60bc8137020a 0x5ea02bc2610515 0x15420a402d805a) (w 0x2bc09081788143 0x36401680030956 0x39c0fb40b18332 0x2ec0d7803d056e))) (q (q (w 0x2e615681f6807b 0xf409c814302f1 0x364016811f015e 0xef201ec1990556) (w 0x2fc11340e78a72 0x28402d40fd8332 0x5ac218405b87fe 0x4a420940a18856)) (q (w 0xf9a080c419082a 0x13a011c4250046 0x6dc1088215004e 0x5cc01183010202) (w 0x6b2011c28508ee 0x1541a34027857e 0x11c2027c3ff082a 0x1e41a983a70256))))) (q (q (q (q (w 0x116c04e804f02d2 0x98409c80bb004e 0x134057844d0286 0xaac06c802d0246) (w 0x4dc01e80b10332 0x5a4067404d82f2 0x1e60508101009f 0x8c04081e705c9)) (q (w 0x2c405f8079050a 0x2ec0138151026e 0x2bc0a180fd0272 0x36401682ab01ce) (w 0x66401e804d02f2 0x8c027805a8047 0x39c057814301fa 0xf40bc8137009a))) (q (q (w 0x66406c802d0162 0x4e400580ae8047 0x49401c81030246 0x12a40ad83b103c6) (w 0x3641558023011e 0x2e0bd802d0332 0x2a011c26b024d 0x27c1d8402780ce)) (q (w 0x53c1fa402d8006 0x8c2054039811e 0xfa404a803906f6 0x4e40358063005a) (w 0x6641558051018a 0x1a408e83b08047 0xaa40ba4039811e 0xd1c04d801d0482)))) (q (q (q (w 0xe602880030072 0xf603480ad0a4d 0x1452026c08507e5 0x36c23f82a50092) (w 0xaac02680e9032e 0xe92024c199011e 0x60c13083dd0a4a 0x90407483e90542)) (q (w 0x35404d80970126 0xf403d8049068e 0x3b41cb83870072 0x9c04780230042) (w 0x8e0cc800b00a2 0x18c09281030271 0x12a40ad83b103c6 0x2c0118027011e))) (q (q (w 0xec15a81f88047 0x73c0ce81dd004a 0xee078806c804b 0x3c4036816f0049) (w 0xb60b7802c804b 0xf941f3826b05ed 0x541ef826f080e 0xfa404a83f50122)) (q (w 0x9401d808f02de 0x9c01180f1005a 0x5bc29340158016 0x8c00580f1002a) (w 0x3fc0ca4015804e 0x6ca012c08f02ca 0x194257813f026a 0x94293802500c6))))))))) (q (q (q (q (q (q (w 0x9601380230016 0x12bc1b281a90329 0xa4083402d80c6 0x2440e4807b07be) (w 0x841c380510802 0x42405b84c28077 0x8c01683e90076 0x841c38039011e)) (q (w 0x94013801501da 0x1b41bd402d8016 0x5bc1f4840b031a 0x841c3803900a2) (w 0x32c152403981da 0x4c01b846f03c6 0x1405d84af0a7a 0x54012802d0072))) (q (q (w 0x9c04780230016 0x4e0ad81e2800b 0xec40928063095d 0x14254815b0026) (w 0x8c0058027011e 0x2e05183cc800b 0x562009c0f702bd 0x5f200ac13b02c6)) (q (w 0x572011c13701a2 0xd407683490a8a 0x454089841a804b 0x3ea013c0b30236) (w 0x652016c10b0696 0x8c0af40378342 0x3e2011c0eb06ea 0x52c01180270222)))) (q (q (q (w 0x72c0af815d027a 0x8e075836f06ea 0x3741d780ab028d 0x33c0b183ee804f) (w 0xcc018835f0276 0x53201cc0050166 0x8ec06b822d036a 0x10c02284bb019e)) (q (w 0x9c16b82d50072 0xe5c01180f501ee 0xfe402880050042 0x1bc21140238232) (w 0x1062013c0350826 0x140138023011a 0xd82011c0dd06fa 0x7040d28231048a))) (q (q (w 0x2bc0fb81a30356 0xc5c1ed812f041e 0x14269802b0052 0x34c08780f8804f) (w 0x560ae801502ce 0x5401cc0f5073d 0xdd41b78033027a 0x56013800501d6)) (q (w 0x9c00a8043009d 0xe401240158232 0x572012c0350826 0x4c41d9802781ea) (w 0xdd40118025002a 0x1406e80eb06fa 0xc1f740158006 0x5600a80c68047))))) (q (q (q (q (w 0xfe2012c0a70009 0xe6011800500de 0x3ac1cf8375004d 0xe04086402782d2) (w 0x54011803901d6 0xddc035851c802b 0x9c1f7402383a2 0x1403783ee804f)) (q (w 0x2f41a2403987f2 0x3340ec8153036a 0xbc04384c68077 0x74401d800b07be) (w 0x8408c834d00a2 0xc401483fb03d2 0x94063802b0066 0xe41628005002a))) (q (q (w 0x7ec0798146805f 0xebc16983c70182 0x4c163403d81ba 0x8240bc81c5026e) (w 0x3ac1ba8029000a 0x119a009c0ef092a 0xaec01f833904ce 0x9bc1ef81410516)) (q (w 0x4c01d800b045e 0xc40f4803d05a6 0xed406e83c30066 0xac1fb805101da) (w 0x31c01780290232 0x5401283fb0072 0x136c03f4013800a 0x4c281800b085e)))) (q (q (q (w 0x1401c80c70052 0x9c002400b804a 0x134426c4013818e 0x1c01140158856) (w 0x83c05c8238800f 0x31c014802b07ae 0x2c01280050026 0x97402080008017)) (q (w 0x22c0e28019034e 0x105c03881ff09da 0x6028824d0762 0x752009c003090d) (w 0x66005808f0006 0x13c420d80010399 0x841c8834d0826 0x74c1cd81848003))) (q (q (w 0x732012c08f0047 0xfa404a842100e6 0x4c0008025099a 0x3741e18021069a) (w 0x17a000c0050016 0x941f483fb00e6 0xf0c000801907de 0x2c01080dd069a)) (q (w 0xfc0eb4001800a 0x6940fe81d68027 0x884029805d0386 0x35420a81cd0486) (w 0xd3420984f10836 0x3b40108387072e 0x75c0fe81c28033 0xd40d2804b0486)))))) (q (q (q (q (q (w 0x1094110817700a6 0xe5c1a6842b086e 0x5ea012c021070e 0x144013c1790736) (w 0x3420f402b811e 0xd3400c802b039a 0x1400580010042 0x360c5807c8003)) (q (w 0x6241fc835b022e 0x86c07583750136 0x1404783e900d2 0x6600580010126) (w 0x2cc01680e5030d 0x57408b801f0276 0xd6c217850d033e 0x26c0c483170552))) (q (q (w 0x3ac1ba83810126 0x14c02e8012803f 0x137c1808243039a 0x6240ec80c907f2) (w 0x841c38397069a 0x74120801f004a 0x5a4006401381da 0xdd40028429022e)) (q (w 0x984153400d81d6 0x69c0a2824f03da 0x88402981a5036a 0xd40e68051001a) (w 0xe5c1c8834d011e 0x9040028021070e 0x4ca006c0ed003a 0x90c09d80b3057a)))) (q (q (q (w 0x33c0ae803f0152 0x13bc211849b083e 0x94009800d0a8a 0xee400e8241003e) (w 0x3ac06e80ed06ea 0x2c00081890032 0x8c0444001800a 0x36005808f07de)) (q (w 0x90401b8051031d 0x6c130828508a6 0x4b40b683f302aa 0x130c0cb819b032a) (w 0xfbc23580990106 0x4005808f001a 0x14419784888003 0xfc401a808f00f6))) (q (q (w 0x1400580010312 0x1840ed824e8003 0x90c0d381d707a2 0xe1c02c805d034a) (w 0x1ec11081770722 0xd400083f30042 0x2a000c00507e2 0x75428f400d8a4e)) (q (w 0x2a009c00b011e 0x1dc14540198a3e 0xa400383f700ea 0x3741e1807300f6) (w 0xc1fc83e9099a 0x8c00980010016 0x1e009800b011e 0xf0c0c0805707f5))))) (q (q (q (q (w 0x3741fb83f90986 0x23c00380170046 0x2c00980030002 0xa40e281f8800f) (w 0x841c3807b04aa 0xfa402a81268027 0x9a00bc19104ca 0x9b410f401b811e)) (q (w 0x29411d80c30576 0x14dc214842702a6 0x11ec0fc81fb038a 0x2401480310066) (w 0x6c028806300f6 0xe8c1c3800501be 0xc0108397002a 0x6c403280e08013))) (q (q (w 0x240cb8195004e 0x404781d90346 0x2c0038003002e 0x352001c019000a) (w 0x1c04780ed008e 0xc006800b0002 0x6940d18012800b 0x261f9822100aa)) (q (w 0xfa40bf81710329 0x27c003808f0012 0x2c00280030002 0x8840e281568007) (w 0x9dc0dc83f3040e 0xa8c29380e304c2 0x6ec107801908a2 0x4001800b011e)))) (q (w 0x125c1648010800b 0x6e405a800f03c2 0x82c1518285037e 0x71c261808f08a2) (w 0x26410580830546 0x23c0008003000a 0x16 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2500260 : (runProg 5 (evenMask 217) (s2500260,get4 s2500260 0) p2500260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h51 h55 h59 h61 h76 h79 h94 h95 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u115 := (R (R (R Z3934 u12 12) u51 51) u76 76)
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have u27 := (R (R (R Z3923 u12 12) u76 76) u91 91)
  have u43 := (R (R (R Z3929 u12 12) u76 76) u107 107)
  have u57 := (R (R (R Z3937 u12 12) u76 76) u121 121)
  have u60 := (R (R (R Z3938 u12 12) u76 76) u124 124)
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2025,Z3949,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z722 u94 94),Z2368,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1158,(R u60 (R u57 Z2966 57) 60),Z1158,Z1158⟩,⟨Z1509,Z3619,Z1509,Z1509⟩⟩,⟨⟨(R u65 Z233 65),(R u57 (R u43 Z2076 43) 57),Z4105,(R u65 Z233 65)⟩,⟨Z819,(R (R Z2484 u111 111) u128 128),Z819,Z819⟩,⟨Z1216,(R Z3201 u61 61),Z1216,Z1216⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3758,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z406,Z2223,Z406,Z406⟩,⟨(R u82 Z997 82),(R u115 Z2680 115),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3324,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u98 Z1841 98),Z3868,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z643,Z2329,Z643,Z643⟩,⟨(R Z1072 u81 81),Z2794,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1394,Z3493,Z1394,Z1394⟩,⟨(R u98 Z1942 98),Z3909,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2043,Z3957,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2374,(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3010,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1606,Z3641,Z1606,Z1606⟩⟩,⟨⟨Z300,(R u34 Z2122 34),Z4129,Z300⟩,⟨(R u82 Z906 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1223,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1223,Z1223⟩,⟨(R (R Z1769 u33 33) u51 51),Z3773,(R (R Z1769 u33 33) u51 51),(R (R Z1769 u33 33) u51 51)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z2273 u76 76) u107 107) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1008 82),Z2732,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),Z3333,(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩,⟨Z1866,Z3880,Z1866,Z1866⟩⟩,⟨⟨Z654,Z2337,Z654,Z654⟩,⟨(R u82 Z1103 82),(R Z2881 u55 55),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 (R u27 Z1401 27) 60),Z3538,(R u60 (R u27 Z1401 27) 60),(R u60 (R u27 Z1401 27) 60)⟩,⟨Z1958,(R (R Z3918 u12 12) u76 76),Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2051,Z4061,(R u65 Z126 65)⟩,⟨(R u15 Z779 15),Z2448,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1186,(R u60 (R Z3093 u59 59) 60),Z1186,Z1186⟩,⟨Z1649,Z3686,Z1649,Z1649⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z2148 98),Z4140,(R u15 Z314 15)⟩,⟨Z917,(R u115 Z2630 115),Z917,Z917⟩,⟨Z1228,(R u63 (R u60 Z3269 60) 63),Z1228,Z1228⟩,⟨(R (R Z1794 u97 97) u107 107),Z3830,(R (R Z1794 u97 97) u107 107),(R (R Z1794 u97 97) u107 107)⟩⟩,⟨⟨Z618,(R (R Z2299 u47 47) u61 61),Z618,Z618⟩,⟨Z1023,Z2753,Z1023,Z1023⟩,⟨(R u82 Z1322 82),Z3341,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1892,Z3884,Z1892,Z1892⟩⟩,⟨⟨Z671,Z2356,Z671,Z671⟩,⟨Z1129,Z2904,Z1129,Z1129⟩,⟨(R (R Z1469 u31 31) u61 61),Z3575,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z1991,(R (R Z3928 u12 12) u76 76),Z1991,Z1991⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2057,Z4074,(R u1 Z212 1)⟩,⟨(R u15 Z786 15),(R Z2460 u47 47),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1192,Z3194,Z1192,Z1192⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3724,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z336,(R u98 Z2160 98),Z336,Z336⟩,⟨(R u115 Z950 115),Z2647,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u27 Z1236 27),Z3317,(R u27 Z1236 27),(R u27 Z1236 27)⟩,⟨(R u98 Z1827 98),Z3858,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z2323 u111 111) u125 125),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1051,Z2767,Z1051,Z1051⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3464,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R u34 Z1910 34),Z3902,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z701,Z2361,Z701,Z701⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2910 u119 119) u128 128),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3602,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2010 u111 111) u119 119),(R (R Z3936 u12 12) u76 76),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2028,Z3951,(R u65 Z24 65)⟩,⟨(R Z723 u94 94),Z2369,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1161,(R u57 Z2971 57),Z1161,Z1161⟩,⟨Z1513,Z3620,Z1513,Z1513⟩⟩,⟨⟨(R u65 Z237 65),(R u43 Z2077 43),Z4110,(R u65 Z237 65)⟩,⟨Z823,(R (R Z2485 u111 111) u128 128),Z823,Z823⟩,⟨Z1217,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1217,Z1217⟩,⟨Z1746,Z3762,Z1746,Z1746⟩⟩,⟨⟨(R u1 Z423 1),(R u60 (R u43 Z2226 43) 60),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u82 Z998 82),(R (R Z2699 u114 114) u124 124),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1267,Z3325,Z1267,Z1267⟩,⟨Z1850,Z3873,Z1850,Z1850⟩⟩,⟨⟨Z650,Z2332,Z650,Z650⟩,⟨(R Z1074 u81 81),(R Z2802 u114 114),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u27 Z1395 27),Z3495,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u98 Z1943 98),Z3913,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2045,Z3960,(R u1 Z100 1)⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),Z2375,(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z3013 u114 114) u121 121) u124 124),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1618,Z3642,Z1618,Z1618⟩⟩,⟨⟨(R u15 Z308 15),(R u34 Z2128 34),Z4132,(R u15 Z308 15)⟩,⟨(R u82 Z907 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1225,(R u63 (R u60 Z3265 60) 63),Z1225,Z1225⟩,⟨(R u115 Z1778 115),Z3803,(R u115 Z1778 115),(R u115 Z1778 115)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2274 u76 76) u107 107) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1009 82),Z2733,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1290 18),Z3335,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1867,Z3881,Z1867,Z1867⟩⟩,⟨⟨Z663,Z2339,Z663,Z663⟩,⟨(R u82 Z1109 82),(R Z2883 u55 55),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u60 (R u27 Z1403 27) 60),Z3540,(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩,⟨Z1971,(R (R Z3922 u12 12) u76 76),Z1971,Z1971⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2052,Z4067,(R u65 Z127 65)⟩,⟨(R u15 Z780 15),Z2450,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1187,(R u60 (R Z3094 u59 59) 60),Z1187,Z1187⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z3718,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z2151 98),Z4158,(R u15 Z317 15)⟩,⟨(R u27 Z922 27),(R u123 (R u115 Z2635 115) 123),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1231,(R u63 (R u60 Z3270 60) 63),Z1231,Z1231⟩,⟨(R u34 Z1800 34),Z3835,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2300 u47 47) u61 61),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1027,Z2755,Z1027,Z1027⟩,⟨(R u82 Z1323 82),Z3445,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1893,Z3885,Z1893,Z1893⟩⟩,⟨⟨Z674,Z2357,Z674,Z674⟩,⟨Z1132,(R (R Z2906 u119 119) u128 128),Z1132,Z1132⟩,⟨(R (R Z1473 u31 31) u61 61),Z3578,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2005 u111 111) u119 119),(R (R Z3930 u12 12) u76 76),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z2060,Z4075,(R u65 Z225 65)⟩,⟨(R u15 Z787 15),Z2474,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1210,(R Z3198 u61 61),Z1210,Z1210⟩,⟨(R u98 Z1735 98),Z3735,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z342,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z342,Z342⟩,⟨(R u115 Z962 115),(R u60 Z2664 60),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3318,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u98 Z1836 98),Z3860,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z2325 u111 111) u125 125),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1063,Z2768,Z1063,Z1063⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),Z3465,(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59)⟩,⟨(R u34 Z1916 34),Z3903,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z706,Z2363,Z706,Z706⟩,⟨(R (R Z1153 u31 31) u55 55),(R u57 Z2922 57),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3613,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2011,(R (R Z3939 u12 12) u76 76),Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2039,Z3952,(R u65 Z25 65)⟩,⟨(R u15 Z726 15),Z2370,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2977 60),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1515,Z3632,Z1515,Z1515⟩⟩,⟨⟨(R u65 Z238 65),(R u57 (R u43 Z2080 43) 57),Z4113,(R u65 Z238 65)⟩,⟨(R (R Z825 u76 76) u79 79),(R (R Z2486 u111 111) u128 128),(R (R Z825 u76 76) u79 79),(R (R Z825 u76 76) u79 79)⟩,⟨Z1218,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1218,Z1218⟩,⟨(R u43 Z1751 43),Z3763,(R u43 Z1751 43),(R u43 Z1751 43)⟩⟩,⟨⟨(R u1 Z424 1),(R u60 (R u43 Z2229 43) 60),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u82 Z1000 82),Z2700,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1282 u81 81) u91 91),Z3327,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,⟨Z1852,Z3874,Z1852,Z1852⟩⟩,⟨⟨Z652,Z2333,Z652,Z652⟩,⟨(R u18 Z1081 18),(R Z2804 u114 114),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u60 (R u27 Z1398 27) 60),Z3496,(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩,⟨(R u98 Z1948 98),Z3914,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2046,Z4055,(R u1 Z101 1)⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),Z2377,(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47)⟩,⟨Z1182,(R (R (R Z3015 u114 114) u121 121) u124 124),Z1182,Z1182⟩,⟨(R Z1628 u31 31),Z3651,(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩,⟨⟨(R u15 Z309 15),(R u34 Z2131 34),Z4136,(R u15 Z309 15)⟩,⟨(R u82 Z910 82),(R u123 (R u115 Z2628 115) 123),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1226,(R u63 Z3266 63),Z1226,Z1226⟩,⟨(R u115 Z1782 115),Z3806,(R u115 Z1782 115),(R u115 Z1782 115)⟩⟩,⟨⟨(R u65 Z452 65),Z2276,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1011 82),Z2736,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),Z3337,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1872,Z3882,Z1872,Z1872⟩⟩,⟨⟨Z664,Z2343,Z664,Z664⟩,⟨(R u82 Z1114 82),Z2898,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),Z3542,(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩,⟨(R (R Z1982 u47 47) u55 55),(R (R Z3924 u12 12) u76 76),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z2054,Z4069,(R (R Z188 u66 66) u76 76)⟩,⟨(R u15 Z781 15),(R Z2456 u47 47),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1189,(R u60 (R Z3096 u59 59) 60),Z1189,Z1189⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z3719,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z2154 98),Z4161,(R u15 Z320 15)⟩,⟨(R u27 Z934 27),(R u115 Z2636 115),(R u27 Z934 27),(R u27 Z934 27)⟩,⟨Z1234,(R u63 (R u60 Z3271 60) 63),Z1234,Z1234⟩,⟨(R u34 Z1801 34),Z3837,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z2302 u47 47) u61 61),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1038,Z2756,Z1038,Z1038⟩,⟨(R u82 Z1328 82),Z3462,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z1901 u97 97),Z3886,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨Z675,Z2358,Z675,Z675⟩,⟨Z1135,(R (R Z2907 u119 119) u128 128),Z1135,Z1135⟩,⟨Z1490,Z3579,Z1490,Z1490⟩,⟨(R (R Z2008 u111 111) u119 119),(R (R Z3931 u12 12) u76 76),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2064,Z4078,(R u65 Z231 65)⟩,⟨Z817,Z2476,Z817,Z817⟩,⟨Z1213,(R Z3199 u61 61),Z1213,Z1213⟩,⟨(R u98 Z1736 98),Z3739,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z345,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),Z345,Z345⟩,⟨(R (R Z964 u81 81) u91 91),(R u60 Z2665 60),(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R u27 Z1247 27),Z3319,(R u27 Z1247 27),(R u27 Z1247 27)⟩,⟨(R u98 Z1837 98),Z3861,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z2326 u111 111) u125 125),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1064,Z2781,Z1064,Z1064⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),Z3467,(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59)⟩,⟨(R u98 Z1932 98),Z3906,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R Z718 u94 94),Z2365,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3614,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2014,Z3945,Z2014,Z2014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2042,Z3956,(R u65 Z28 65)⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),Z2371,(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 Z2978 60),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1525,Z3639,Z1525,Z1525⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z2114 u97 97) u107 107) u121 121),Z4124,(R Z296 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2487 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1222,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1222,Z1222⟩,⟨(R u43 Z1764 43),Z3764,(R u43 Z1764 43),(R u43 Z1764 43)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z2272 u76 76) u107 107) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 Z1007 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u121 121),Z3328,(R (R (R Z1283 u81 81) u91 91) u121 121),(R (R (R Z1283 u81 81) u91 91) u121 121)⟩,⟨Z1854,Z3875,Z1854,Z1854⟩⟩,⟨⟨Z653,Z2335,Z653,Z653⟩,⟨(R u18 Z1087 18),(R Z2880 u55 55),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u27 Z1399 27),Z3500,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u98 Z1950 98),Z3917,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2047,Z4060,(R u65 Z117 65)⟩,⟨Z777,Z2435,Z777,Z777⟩,⟨Z1184,(R u60 (R Z3092 u59 59) 60),Z1184,Z1184⟩,⟨(R Z1631 u31 31),Z3684,(R Z1631 u31 31),(R Z1631 u31 31)⟩⟩,⟨⟨Z310,(R u98 Z2145 98),Z4137,Z310⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u123 (R u115 Z2629 115) 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1227,(R u63 Z3267 63),Z1227,Z1227⟩,⟨(R u115 Z1791 115),Z3826,(R u115 Z1791 115),(R u115 Z1791 115)⟩⟩,⟨⟨Z504,(R (R Z2297 u47 47) u61 61),Z504,Z504⟩,⟨(R u82 Z1012 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z3339,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1886,Z3883,Z1886,Z1886⟩⟩,⟨⟨(R Z666 u79 79),Z2345,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u82 Z1115 82),Z2901,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1447,Z3543,Z1447,Z1447⟩,⟨(R (R Z1983 u47 47) u55 55),(R (R Z3925 u12 12) u76 76),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2055,Z4070,(R u1 Z205 1)⟩,⟨(R u15 Z785 15),(R Z2458 u47 47),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1191,Z3177,Z1191,Z1191⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z3722,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z332,(R u98 Z2157 98),Z4164,Z332⟩,⟨(R (R Z940 u17 17) u51 51),(R (R u115 Z2643 115) u119 119),(R (R Z940 u17 17) u51 51),(R (R Z940 u17 17) u51 51)⟩,⟨Z1235,(R u63 Z3272 63),Z1235,Z1235⟩,⟨(R u98 Z1826 98),Z3854,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u15 Z630 15),Z2311,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1039,Z2757,Z1039,Z1039⟩,⟨(R u82 Z1329 82),Z3463,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z1903 u97 97),(R (R Z3895 u12 12) u76 76),(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨Z687,Z2359,Z687,Z687⟩,⟨Z1141,(R (R Z2909 u119 119) u128 128),Z1141,Z1141⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3596,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2009 u111 111) u119 119),(R (R Z3935 u12 12) u76 76),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u57 (R u43 Z2067 43) 57),Z4104,(R u65 Z232 65)⟩,⟨Z818,(R (R Z2482 u111 111) u128 128),Z818,Z818⟩,⟨Z1215,(R Z3200 u61 61),Z1215,Z1215⟩,⟨(R u98 Z1739 98),Z3756,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z401,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),Z401,Z401⟩,⟨(R u18 Z972 18),(R u115 Z2679 115),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3321,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u98 Z1839 98),Z3866,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z2328 u111 111) u125 125),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1069,Z2793,Z1069,Z1069⟩,⟨(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),Z3488,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59)⟩,⟨(R u98 Z1936 98),Z3908,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R Z720 u94 94),Z2367,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1156,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1156,Z1156⟩,⟨Z1507,Z3616,Z1507,Z1507⟩,⟨Z2019,Z3946,Z2019,Z2019⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2500260 ok2500260)
