import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2568333 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564335817) (lf 1966192) (lf 141838208024582)) (node (lf 963853893275631750) (lf 9076798002144061571270) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482921) (lf 136904835915945) (lf 1482921) (lf 1482921)) (node (lf 1466515) (lf 16443613373) (lf 1466515) (lf 1466515))) (node (node (lf 92919001325703) (lf 14027432077) (lf 92919001325703) (lf 92919001325703)) (node (lf 86322065875085) (lf 119311441666201) (lf 86322065875085) (lf 86322065875085)) (node (lf 1400875) (lf 1941613) (lf 1400875) (lf 1400875)) (node (lf 136902151184553) (lf 3473729) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 11745239183) (lf 132506252353743) (lf 11745239183) (lf 11745239183)) (node (lf 999887088542466190) (lf 123709890863261) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1360113478899417102) (lf 132506990739664) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 12953559213) (lf 3457393) (lf 12953559213) (lf 12953559213))) (node (node (lf 10134659219) (lf 14564368595) (lf 10134659219) (lf 10134659219)) (node (lf 10805813393) (lf 1013431976714764448) (lf 10805813393) (lf 10805813393)) (node (lf 106114751783081) (lf 2007253) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115489988768) (lf 113259898847256) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 9799024774) (lf 14564270217) (lf 131954281152576) (lf 9799024774)) (node (lf 7969714099905612644488) (lf 9076798001593970114710) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 96218610196615) (lf 1080992019110232232) (lf 96218610196615) (lf 96218610196615)) (node (lf 16443154611) (lf 15839494332) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403045515) (lf 122609439694991) (lf 10403045515) (lf 10403045515)) (node (lf 8117288054694580748428) (lf 136904298930377) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11745452171) (lf 1941709) (lf 11745452171) (lf 11745452171)) (node (lf 1116998273120764072) (lf 3359055) (lf 1116998273120764072) (lf 1116998273120764072))) (node (node (lf 11745222791) (lf 123709085556881) (lf 11745222791) (lf 11745222791)) (node (lf 122056126677134) (lf 1008927826794610844) (lf 122056126677134) (lf 122056126677134)) (node (lf 96768768655502) (lf 16577896675) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548445) (lf 3449251) (lf 1548445) (lf 1548445))) (node (node (lf 14161207443) (lf 16443449557) (lf 14161207443) (lf 14161207443)) (node (lf 12953329817) (lf 1892579) (lf 12953329817) (lf 12953329817)) (node (lf 132503030849681) (lf 16712130791) (lf 132503030849681) (lf 132503030849681)) (node (lf 1745097) (lf 136349643374616) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208302727) (lf 13893214411) (lf 136353267253326) (lf 11208302727)) (node (lf 10537361555) (lf 66526426882073) (lf 10537361555) (lf 10537361555)) (node (lf 11879653543) (lf 15906660523) (lf 11879653543) (lf 11879653543)) (node (lf 12685058197) (lf 3350935) (lf 12685058197) (lf 12685058197))) (node (node (lf 86321394720907) (lf 62128917192783) (lf 86321394720907) (lf 86321394720907)) (node (lf 10805797007) (lf 9150593986187843240136) (lf 10805797007) (lf 10805797007)) (node (lf 11879686315) (lf 15906480301) (lf 11879686315) (lf 11879686315)) (node (lf 12685041835) (lf 3440993) (lf 12685041835) (lf 12685041835))) (node (node (lf 114908697059469) (lf 8265082710607389065360) (lf 114908697059469) (lf 114908697059469)) (node (lf 53328528777241) (lf 14967038159) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737416622121) (lf 135256306630866) (lf 35737416622121) (lf 35737416622121)) (node (lf 12685058205) (lf 95667175669776) (lf 12685058205) (lf 12685058205))) (node (node (lf 86321931657363) (lf 16443416725) (lf 86321931657363) (lf 86321931657363)) (node (lf 15101075617) (lf 1108013067185963174) (lf 15101075617) (lf 15101075617)) (node (lf 132504104607913) (lf 1693419987324829752) (lf 132504104607913) (lf 132504104607913)) (node (lf 56630687948871) (lf 1425454) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 11208417415) (lf 14832738507) (lf 136354475212896) (lf 11208417415)) (node (lf 10537361547) (lf 119311441764505) (lf 10537361547) (lf 10537361547)) (node (lf 15637815465) (lf 15839543466) (lf 15637815465) (lf 15637815465)) (node (lf 66524816023577) (lf 3359023) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 43433863553039) (lf 123709085573325) (lf 43433863553039) (lf 43433863553039)) (node (lf 14966546583) (lf 1810525) (lf 14966546583) (lf 14966546583)) (node (lf 15906250925) (lf 1657386792259289136) (lf 15906250925) (lf 15906250925)) (node (lf 12617859226) (lf 3539297) (lf 12617859226) (lf 12617859226))) (node (node (lf 7674566190327676371080) (lf 5839151123) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 53328528744465) (lf 1585320401323098144) (lf 53328528744465) (lf 53328528744465)) (node (lf 62126769446929) (lf 135255098540210) (lf 62126769446929) (lf 62126769446929)) (node (lf 1441187618644951072) (lf 123154966773776) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 10268893331) (lf 1540279456911376406) (lf 10268893331) (lf 10268893331)) (node (lf 123708011454617) (lf 66528037642343) (lf 123708011454617) (lf 123708011454617)) (node (lf 8855301943827497320592) (lf 1121531563521933496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1035945575462789254) (lf 1687630) (lf 1035945575462789254) (lf 1035945575462789254))))) (node (node (node (node (lf 1138823) (lf 15638077641) (lf 2031736) (lf 1138823)) (node (lf 119309428007061) (lf 8191327264458147414166) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482925) (lf 136905372803241) (lf 1482925) (lf 1482925)) (node (lf 7852204085) (lf 16376496348) (lf 7852204085) (lf 7852204085))) (node (node (lf 92919001391241) (lf 15906611405) (lf 92919001391241) (lf 92919001391241)) (node (lf 121506572230805) (lf 136904298930389) (lf 121506572230805) (lf 121506572230805)) (node (lf 11745468587) (lf 1974509) (lf 11745468587) (lf 11745468587)) (node (lf 136902151184537) (lf 3506497) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13892722831) (lf 123709085573265) (lf 13892722831) (lf 13892722831)) (node (lf 122056529363094) (lf 15101304989) (lf 122056529363094) (lf 122056529363094)) (node (lf 97318524510375) (lf 132506990739632) (lf 97318524510375) (lf 97318524510375)) (node (lf 1581245) (lf 3506545) (lf 1581245) (lf 1581245))) (node (node (lf 10403094675) (lf 14832804051) (lf 10403094675) (lf 10403094675)) (node (lf 12953329821) (lf 1013431976714698912) (lf 12953329821) (lf 12953329821)) (node (lf 97318524493969) (lf 2007221) (lf 97318524493969) (lf 97318524493969)) (node (lf 106115221553312) (lf 117657945423896) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 2617434119) (lf 15638012041) (lf 123159127523406) (lf 2617434119)) (node (lf 7969822190145161576596) (lf 1777753) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127005338443943) (lf 1117020816129196200) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685090997) (lf 2023647) (lf 12685090997) (lf 12685090997))) (node (node (lf 11476787339) (lf 999913480378695822) (lf 11476787339) (lf 11476787339)) (node (lf 8117414157133615939732) (lf 123709622395033) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1433771) (lf 1941677) (lf 1433771) (lf 1433771)) (node (lf 1116998273120764056) (lf 3490127) (lf 1116998273120764056) (lf 1116998273120764056))) (node (node (lf 13892706439) (lf 132506252353737) (lf 13892706439) (lf 13892706439)) (node (lf 1318945) (lf 15101321431) (lf 1318945) (lf 1318945)) (node (lf 96218677297294) (lf 16577896627) (lf 96218677297294) (lf 96218677297294)) (node (lf 12953559221) (lf 3187075) (lf 12953559221) (lf 12953559221))) (node (node (lf 12013756563) (lf 14564368533) (lf 12013756563) (lf 12013756563)) (node (lf 15100813465) (lf 1612345848116297798) (lf 15100813465) (lf 15100813465)) (node (lf 106114751766673) (lf 2023655) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745101) (lf 1277980) (lf 1745101) (lf 1745101)))) (node (node (node (lf 10134610055) (lf 13893197963) (lf 123159664394326) (lf 10134610055)) (node (lf 10537361547) (lf 66526963769369) (lf 10537361547) (lf 10537361547)) (node (lf 12416524455) (lf 15906463915) (lf 12416524455) (lf 12416524455)) (node (lf 16443220149) (lf 3482023) (lf 16443220149) (lf 16443220149))) (node (node (lf 95118293082253) (lf 53331750412305) (lf 95118293082253) (lf 95118293082253)) (node (lf 14966595739) (lf 8265118743802991411352) (lf 14966595739) (lf 14966595739)) (node (lf 12684992683) (lf 1974385) (lf 12684992683) (lf 12684992683)) (node (lf 12013887643) (lf 3473761) (lf 12013887643) (lf 12013887643))) (node (node (lf 114908697059465) (lf 8855446076609772716176) (lf 114908697059465) (lf 114908697059465)) (node (lf 35736342732817) (lf 1827031) (lf 35736342732817) (lf 35736342732817)) (node (lf 35737416622097) (lf 135256306630834) (lf 35737416622097) (lf 35737416622097)) (node (lf 12684992669) (lf 1179664) (lf 12684992669) (lf 12684992669))) (node (node (lf 99516339658901) (lf 1761367) (lf 99516339658901) (lf 99516339658901)) (node (lf 88521223381137) (lf 1108013067185733798) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030800529) (lf 136905641238713) (lf 132503030800529) (lf 132503030800529)) (node (lf 118211393167559) (lf 105564793733166) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 13355901063) (lf 15906480331) (lf 136355548954736) (lf 13355901063)) (node (lf 1269907) (lf 123709622509769) (lf 1269907) (lf 1269907)) (node (lf 12416524425) (lf 15839346858) (lf 12416524425) (lf 12416524425)) (node (lf 106115288703129) (lf 3506479) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 9731956875) (lf 132505178595533) (lf 9731956875) (lf 9731956875)) (node (lf 14966546575) (lf 6510321693) (lf 14966546575) (lf 14966546575)) (node (lf 15906349229) (lf 132507057856721) (lf 15906349229) (lf 15906349229)) (node (lf 11946770586) (lf 3359079) (lf 11946770586) (lf 11946770586))) (node (node (lf 7674638247921714299016) (lf 14430150867) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 53330676293657) (lf 1585320401323032608) (lf 53330676293657) (lf 53330676293657)) (node (lf 106114751783085) (lf 204517015191604) (lf 106114751783085) (lf 106114751783085)) (node (lf 11806208974138999439392) (lf 131951059927056) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 10268893319) (lf 119311441748119) (lf 10268893319) (lf 10268893319)) (node (lf 123708011454609) (lf 66527500755017) (lf 123708011454609) (lf 123708011454609)) (node (lf 8855301943827497287824) (lf 1121531563521802424) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14027399367) (lf 1753174) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1204359) (lf 14027399305) (lf 113262583201856) (lf 1204359)) (node (lf 119309428072601) (lf 9076798002144061571222) (lf 119309428072601) (lf 119309428072601)) (node (lf 12081004712) (lf 132506789159081) (lf 12081004712) (lf 12081004712)) (node (lf 12416622771) (lf 16376496316) (lf 12416622771) (lf 12416622771))) (node (node (lf 110511187435657) (lf 1504246261309063238) (lf 110511187435657) (lf 110511187435657)) (node (lf 103914386186381) (lf 123709622493337) (lf 103914386186381) (lf 103914386186381)) (node (lf 96218878664843) (lf 16175177933) (lf 96218878664843) (lf 96218878664843)) (node (lf 136901614182553) (lf 3522881) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 11745222795) (lf 132505178595473) (lf 11745222795) (lf 11745222795)) (node (lf 122056529363086) (lf 14832803997) (lf 122056529363086) (lf 122056529363086)) (node (lf 96768768688294) (lf 132506990543024) (lf 96768768688294) (lf 96768768688294)) (node (lf 1548469) (lf 3342709) (lf 1548469) (lf 1548469))) (node (node (lf 14161191059) (lf 16443416787) (lf 14161191059) (lf 14161191059)) (node (lf 15100813469) (lf 1013431976446263456) (lf 15100813469) (lf 15100813469)) (node (lf 132503030849705) (lf 16712114357) (lf 132503030849705) (lf 132503030849705)) (node (lf 178126521466952) (lf 123155503644696) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 9597689991) (lf 5302231115) (lf 126457662455886) (lf 9597689991)) (node (lf 7969822190145161576584) (lf 66526963769431) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 127005338427527) (lf 1117024664621220008) (lf 127005338427527) (lf 127005338427527)) (node (lf 12416622741) (lf 2015454) (lf 12416622741) (lf 12416622741))) (node (node (lf 13624270987) (lf 999912930287337614) (lf 13624270987) (lf 13624270987)) (node (lf 8117414157133615939724) (lf 136904298930329) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11745452171) (lf 16175177933) (lf 11745452171) (lf 11745452171)) (node (lf 1116994424494424216) (lf 3359063) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 113811198697607) (lf 123709085524113) (lf 113811198697607) (lf 113811198697607)) (node (lf 18143888220177) (lf 15101321423) (lf 18143888220177) (lf 18143888220177)) (node (lf 1450033) (lf 16443531443) (lf 1450033) (lf 1450033)) (node (lf 12953559213) (lf 3383707) (lf 12953559213) (lf 12953559213))) (node (node (lf 14161240211) (lf 16443482325) (lf 14161240211) (lf 14161240211)) (node (lf 12953329809) (lf 1612345298024710182) (lf 12953329809) (lf 12953329809)) (node (lf 132504104607917) (lf 2023639) (lf 132504104607917) (lf 132504104607917)) (node (lf 14228750536) (lf 113260167282716) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 11208351879) (lf 113263389532298) (lf 136353804124246) (lf 11208351879)) (node (lf 1286299) (lf 123709622509781) (lf 1286299) (lf 1286299)) (node (lf 15637749927) (lf 15235375275) (lf 15637749927) (lf 15637749927)) (node (lf 1515577) (lf 3547567) (lf 1515577) (lf 1515577))) (node (node (lf 918828892453707914) (lf 62127843434513) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 10805764239) (lf 761939) (lf 10805764239) (lf 10805764239)) (node (lf 15906218155) (lf 1657386792527921200) (lf 15906218155) (lf 15906218155)) (node (lf 12617924778) (lf 3490145) (lf 12617924778) (lf 12617924778))) (node (node (lf 114910844690577) (lf 1728595) (lf 114910844690577) (lf 114910844690577)) (node (lf 53328528777233) (lf 1827023) (lf 53328528777233) (lf 53328528777233)) (node (lf 62126769446959) (lf 135256306499762) (lf 62126769446959) (lf 62126769446959)) (node (lf 1441187618913452064) (lf 105562780467216) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 954862087519248530) (lf 1540279456911474758) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 123708011454621) (lf 1108012517094375590) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084346957107568115856) (lf 136905641107641) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 118211393151111) (lf 131953073193006) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 13356032135) (lf 14832771277) (lf 13356032135) (lf 13356032135)) (node (lf 1269899) (lf 123709622509721) (lf 1269899) (lf 1269899)) (node (lf 15637881001) (lf 129757540335786) (lf 15637881001) (lf 15637881001)) (node (lf 136902151184565) (lf 3375425) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 9731956871) (lf 123709085573321) (lf 9731956871) (lf 9731956871)) (node (lf 14966513807) (lf 15101305045) (lf 14966513807) (lf 14966513807)) (node (lf 15906218125) (lf 132507057856689) (lf 15906218125) (lf 15906218125)) (node (lf 1548349) (lf 3506535) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252850316) (lf 117661972979858) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 53330676293649) (lf 1585320401054597152) (lf 53330676293649) (lf 53330676293649)) (node (lf 97318524526737) (lf 2040053) (lf 97318524526737) (lf 97318524526737)) (node (lf 106115490054320) (lf 136349106503696) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 14429659287) (lf 118211661586583) (lf 14429659287) (lf 14429659287)) (node (lf 160532187676712) (lf 136905372803303) (lf 160532187676712) (lf 160532187676712)) (node (lf 8855301943827363070096) (lf 1121531562716496056) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14564270279) (lf 1835104) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1204363) (lf 15638143177) (lf 126456722931776) (lf 1204363)) (node (lf 6789122479188201341064) (lf 9076798002144061472918) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1368103) (lf 1117024664621465800) (lf 1368103) (lf 1368103)) (node (lf 12685058227) (lf 16376365244) (lf 12685058227) (lf 12685058227))) (node (node (lf 900812294115631238) (lf 1504246261309030414) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 121506572230797) (lf 136903762026649) (lf 121506572230797) (lf 121506572230797)) (node (lf 1417387) (lf 16175177901) (lf 1417387) (lf 1417387)) (node (lf 864792845361676440) (lf 3178821) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 13892706443) (lf 132506252353741) (lf 13892706443) (lf 13892706443)) (node (lf 122056529330318) (lf 14832738461) (lf 122056529330318) (lf 122056529330318)) (node (lf 96768768688270) (lf 132506722107568) (lf 96768768688270) (lf 96768768688270)) (node (lf 1548461) (lf 3424633) (lf 1548461) (lf 1548461))) (node (node (lf 12013723795) (lf 14832836821) (lf 12013723795) (lf 12013723795)) (node (lf 10805780625) (lf 1859683) (lf 10805780625) (lf 10805780625)) (node (lf 132504104607919) (lf 2040055) (lf 132504104607919) (lf 132504104607919)) (node (lf 1679561) (lf 126454038577176) (lf 1679561) (lf 1679561)))) (node (node (node (lf 10134560903) (lf 5302214667) (lf 131955220676686) (lf 10134560903)) (node (lf 7969822190145161560200) (lf 53332287348761) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 126455112851590) (lf 15906660555) (lf 126455112851590) (lf 126455112851590)) (node (lf 16443187381) (lf 3162371) (lf 16443187381) (lf 16443187381))) (node (node (lf 13624500363) (lf 1712209) (lf 13624500363) (lf 13624500363)) (node (lf 8117414157133615890572) (lf 136903761928345) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1400971) (lf 16175177901) (lf 1400971) (lf 1400971)) (node (lf 1116998273120665752) (lf 3375457) (lf 1116998273120665752) (lf 1116998273120665752))) (node (node (lf 13892968591) (lf 8855446076609906966728) (lf 13892968591) (lf 13892968591)) (node (lf 35736342732825) (lf 1843423) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737416622125) (lf 16577749171) (lf 35737416622125) (lf 35737416622125)) (node (lf 12953559197) (lf 85771570872336) (lf 12953559197) (lf 12953559197))) (node (node (lf 14161436819) (lf 14832803989) (lf 14161436819) (lf 14161436819)) (node (lf 15100813457) (lf 1108013067185963206) (lf 15100813457) (lf 15100813457)) (node (lf 106114751733905) (lf 1693419988130267224) (lf 106114751733905) (lf 106114751733905)) (node (lf 1630279) (lf 136349911810076) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13355835527) (lf 14027432139) (lf 131956428636256) (lf 13355835527)) (node (lf 10537361555) (lf 136903762043093) (lf 10537361555) (lf 10537361555)) (node (lf 12416589993) (lf 15839543498) (lf 12416589993) (lf 12416589993)) (node (lf 66524816023605) (lf 3326245) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 1171471) (lf 62128917192721) (lf 1171471) (lf 1171471)) (node (lf 14966595727) (lf 761931) (lf 14966595727) (lf 14966595727)) (node (lf 12685025453) (lf 1657386792527724592) (lf 12685025453) (lf 12685025453)) (node (lf 12617924762) (lf 3514795) (lf 12617924762) (lf 12617924762))) (node (node (lf 6493974569610265067656) (lf 5839167571) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 53330676293661) (lf 1585320401323098192) (lf 53330676293661) (lf 53330676293661)) (node (lf 62125695688721) (lf 134155586912434) (lf 62125695688721) (lf 62125695688721)) (node (lf 1441187618913386528) (lf 113259361976336) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 1237015) (lf 1540279456911474710) (lf 1237015) (lf 1237015)) (node (lf 123705863905425) (lf 1908841) (lf 123705863905425) (lf 123705863905425)) (node (lf 8855234388183685070992) (lf 1121531563521933528) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 963883583378350214) (lf 1572928) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 84122371432583) (lf 15906513101) (lf 84122371432583) (lf 84122371432583)) (node (lf 121506840682651) (lf 136903762043081) (lf 121506840682651) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 15168258218) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288604825) (lf 3440961) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 96216999387271) (lf 132505178595529) (lf 96216999387271) (lf 96216999387271)) (node (lf 87971266216078) (lf 15101305037) (lf 87971266216078) (lf 87971266216078)) (node (lf 1433647) (lf 132507057660081) (lf 1433647) (lf 1433647)) (node (lf 12953559221) (lf 3375473) (lf 12953559221) (lf 12953559221))) (node (node (lf 7674638256168252850312) (lf 1744981) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 10805813401) (lf 123709890896033) (lf 10805813401) (lf 10805813401)) (node (lf 132503030849709) (lf 16712114357) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115490054304) (lf 1245208) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 14429642887) (lf 135804116164759) (lf 14429642887) (lf 14429642887)) (node (lf 1417385) (lf 132506789404841) (lf 1417385) (lf 1417385)) (node (lf 1482931) (lf 1121530463204868280) (lf 1482931) (lf 1482931)) (node (lf 15638012103) (lf 1884262) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def p2568333 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5660ab815907e5 0x5641e8815507a9 0xf4610081ec82b3 0xeee1ce83cd0775) (w 0xf9a1f9c2f907fd 0xe721f3c2f90526 0xe541d2439d879a 0xe961e483c6872b)) (q (w 0xba4177439f873e 0x107e15081ec883b 0xec2210c3cd0731 0xf1e16e83c70792) (w 0xe621e4c0130011 0xac1e44399873a 0x8ac10b83d0873b 0x10961e683be8847))) (q (q (w 0x762213c12b0295 0x108c116442982aa 0x10ae0c080088847 0x10b609981350709) (w 0x10be16780f1018d 0x412218c3230681 0x1f406344338336 0xfc402783f8886b)) (q (w 0x1f41508088886f 0x10e61db83b48543 0x10f616d843b8746 0xeaa21fc24b05c9) (w 0x24c00443ab876e 0x8f40f640918122 0xb8417282bf057a 0xafc11c82e28883)))) (q (q (q (w 0x110415582a503da 0xaf40f64441859a 0x4e40f04443857e 0x10ca222c1cd0712) (w 0xa6420f4433833e 0x8e611c81ec883f 0xb8417182ab054a 0x11261e683ac888f)) (q (w 0xff41fd828d0805 0x113622483ae8897 0x312227c1150209 0xfe2228c09d008e) (w 0x56c08244418882 0x1156027814688a7 0x3f607e8391072d 0xe4604d80790185))) (q (q (w 0x10221cbc35d06f5 0x58422944578672 0x11660e181b688a7 0x27422dc09b0011) (w 0x108621083ae88bb 0x32222fc43b03ad 0x322230c09d008a 0xe32231c04f05aa)) (q (w 0xf341d44465859a 0xbca234c3af08cf 0x1d2179c10b05fe 0x11ae031826f0146) (w 0xd141a182030615 0x804103834688db 0x11c61c983c088df 0x11ce0f481eb04a5))))) (q (q (q (q (w 0x6ae0d781010355 0x6be07f81030359 0x30a23ac15303b1 0x6da23bc07d01be) (w 0x41223cc1850316 0xf2c1c7447b8262 0xf2e1358074871f 0xfea104c209004d)) (q (w 0xe640eb447d86da 0x1c04043998282 0x6c115447f8006 0x120e11f81ec8903) (w 0xb6015802d063d 0xe82212c4250751 0x4ac0a343938726 0xe4e1c983c0890b))) (q (q (w 0x221e0c3230705 0x4dc0a344878092 0x4440a341338266 0x44400c810e8913) (w 0x22088c1470296 0xe1a245c07b00f2 0x54c1ed448d8386 0xfd609f815507ea)) (q (w 0xc2a247c1f303d9 0x12461a083450232 0x7b2249c26903d9 0xa2214ac2950536) (w 0xaa40f6428983ea 0x5ec07f81788553 0xdec08e830882f3 0x8f411c417b86ee)))) (q (q (q (w 0x78c0c581e08473 0x4040818177092b 0x41c783a6892f 0x45c0d6400183ca) (w 0x7b20f2c1e103be 0xec062424b8496 0xe9e12681ec871f 0xb8224cc1c10371)) (q (w 0xe0a24dc2e30402 0x117c16c449d84d2 0x127e1db83c288bf 0xe5a250c26d06a1) (w 0x3ac1c8439786ce 0x4741bd44a3859e 0x924171411d86ee 0x83c00044a581f6))) (q (q (w 0xbf41a34001841a 0x83e22682dc841b 0xa940f644a784f2 0xa8c15444a98556) (w 0x92e123824a8547 0xaa60c481930369 0xbe414983c706e1 0x1226244814a878f)) (q (w 0xed2255c0e7018d 0x11a4112449f893e 0x73c0ef446985ba 0x12be097842a895b) (w 0x222258c0f903bd 0x12ce03d80c7001a 0xd6a25ac231066d 0x740fb41838306)))))) (q (q (q (q (q (w 0xe0a1adc2ef05e2 0x46418444b786ba 0x12ee08a83088973 0x9e613c844d05ad) (w 0x2c12c82570001 0xbb4112827505f6 0xef41d483ad05d6 0xed41d783b7079a)) (q (w 0x60f882d704f2 0xc6418b802f0429 0xd8415e83828017 0x8960338008805f) (w 0x212bc2d10511 0x5c40824001851a 0xcb4248425982da 0xb5e13184a08513))) (q (q (w 0xbae1a9826506b1 0xdc2037c06f04b9 0xbdc17dc1d9073e 0xe7e1a28341029a) (w 0x4121d4c1c30711 0x220cec19d0342 0xed601e83ad8076 0x31a1dbc3230015)) (q (w 0xe4c19c43bd807a 0x64c1c4439383b2 0x113610c8316879b 0xb1616282c703d9) (w 0x1272163c1370711 0x80c1a1449d84ce 0x60c1b844a1868a 0xd8c1a9418386de)))) (q (q (q (w 0x72c0b7810486df 0xbd40ff82f086e3 0x8041038430897b 0x26604c81b8897f) (w 0xe32260c24b05c5 0xdac20e44c386d6 0x131609381b8883b 0x18403a44c78382)) (q (w 0x412030c08d011e 0x7b2047c1c5038e 0x7b214bc29f052e 0xf4214fc2af054e) (w 0xd02157c267043a 0x71c1c443d1864a 0xd9408244c98656 0x133612584308997))) (q (q (w 0xd521e8c24b07a1 0x15a267c35f02fe 0x72416444d18066 0x134e1ae84b7070a) (w 0xd4a26ac32f0709 0xac2037c35100de 0x135e19184bf093a 0x78c0ef816b06e1)) (q (w 0x13660f482c886e3 0x7b211dc23b0905 0x120e19184bf093a 0x12fe0f381eb0561) (w 0xb7226dc1810375 0xa3416e44dd893e 0x13860d2837c89bf 0x6da24fc49f0671))))) (q (q (q (q (w 0xcbc0ce44e38856 0x5bc0b58104865f 0x13960e483ea82df 0x66420144e78576) (w 0x13ae09581ba89d3 0x7d414382610845 0x4bc0dd41f584ae 0x108e247828684af)) (q (w 0xf4a247c1870375 0x9841a844ed8466 0x1224082426984d2 0xfe01f814886a3) (w 0x9a2277c169028d 0x57c0a344f185d2 0x13d6130825c89e7 0x13de244810f0295))) (q (q (w 0xdac278412d825a 0xe2c027822a89e3 0x13ee0bf81b489f3 0xc7c18c821b0429) (w 0x6e4033839c842b 0x19e06180c5036e 0x6da1cec19b03bd 0xbe417d41818302)) (q (w 0x4e41c442fb82aa 0x1ac0da44fd826e 0x104276406b8372 0xb2221bc3f1086e) (w 0xe1c1c284ed8446 0x5400b82f489ff 0x14061988388802f 0xe1410c81b10639)))) (q (q (q (w 0x1ba18ec3290706 0xd741a9831d052e 0xe1214bc36704d2 0x614082832b038e) (w 0xd4c14b837b023a 0xc7a14bc36706ba 0x100210dc3190436 0x1ac004431d82aa)) (q (w 0x51c0a280150052 0xe0e09180298372 0x121a281c09d0371 0x57c0a28149024a) (w 0x121e25e81f6824b 0x6d2282c2e905e9 0x44c0a245078316 0x39c1de4509822e))) (q (q (w 0x142e131825c877b 0xe2c169838706aa 0x48c09981b88a1b 0x141e0c285068267) (w 0x143e1198237081d 0x144616780eb018d 0xfaa193c32708d9 0xc8c1a145138576)) (q (w 0x145e1b6838c8a2b 0xb041718221015d 0x8861698516815f 0x274062802b0371) (w 0xb0608b847a8057 0xe3228bc35d0709 0xe41e9451986ce 0x2341e580868a37))))))) (q (q (q (q (q (q (w 0x147609585068797 0x1e604d8079017d 0xc7a28fc12b0429 0x4ac284431f8256) (w 0x6fc28e81de8a13 0xd5c1b6850a8a3b 0x42401f450b86a6 0x92612483a6807f)) (q (w 0x87c101833b049d 0x87422182c88407 0xe0a127c26d058a 0x12ea19dc13b0272) (w 0xe9e1bc837b040e 0x22225dc23105b5 0x70c0ee4521804a 0xc8c1e683c08a47))) (q (q (w 0xe141278388879b 0xbf617e8342849f 0x14961b281c50709 0xe12293c1a10a45) (w 0x7f420e45298646 0xc0417841fd840e 0x14ae17482968603 0x14b6201829107bd)) (q (w 0xa46146829107c9 0xa441f4828f0831 0x104c14983e28523 0x10fa148c291082a) (w 0x5221f1c1e70952 0x41208ac119022a 0x8921f2c11308f2 0xfa60db81b90252)))) (q (q (q (w 0xb92209c12b0551 0x7ac1594415852a 0x1ec1de441983ce 0xc9e07f8326877b) (w 0x89a0fac2d103e9 0xb460f882330072 0xfb20d7c1af03b9 0xc3221fc3cf0466)) (q (w 0x1ba186c2f1097a 0x38c25642d785ae 0x12f60c98378895b 0xf661ec82350815) (w 0xfea205c48705e9 0x8dc1e944878a5a 0x14c607c81e28a5f 0xd0a299c1c5036d))) (q (q (w 0x77229ac3790702 0x99c164417182e2 0xdfc1518387095a 0x7741c2832d067a) (w 0x7740b681710996 0xd741bc41718386 0xcbc0b8432d86ce 0xcf60e181b4865f)) (q (w 0x5c21bfc1c30709 0xdcc26a419d833a 0x7340b681710686 0x5020b6c32f033a) (w 0x3b40f041718842 0xcbe0bf836e833b 0x9a1a1c15503ad 0x1022029c20500a6))))) (q (q (q (q (w 0x13ba0acc3f502b2 0x7c4113436f8082 0xfd61b5846486e7 0x17609e813900b9) (w 0x4f6024807b017d 0x10860ae81630209 0x102a04bc0970011 0x24c1c7440b802e)) (q (w 0xba40858300871f 0x1196108831a8603 0x132e1ac82eb04b9 0x7620fbc1fb03ed) (w 0x8141a341d9887a 0x44104420b8416 0x62c0c8808b010e 0xb8c15282488413))) (q (q (w 0xd741c3424985c2 0x66e0cd84b0887b 0x142a258c3230689 0xb821abc35700da) (w 0x4e418d44ef8886 0x62c1c2450b8262 0x12841274537831e 0xcb410384b88943)) (q (w 0xc140f644b9872e 0x92607b8248860b 0x104204cc1290131 0xb6416d828d0466) (w 0x4ec09a81b88a73 0x4141818400826b 0x14f60a983d28a77 0x13d229fc28b08bd)))) (q (q (q (w 0x58c01f454180da 0x136026814a807f 0x14e416c828d07b9 0xfbc21f84de82c7) (w 0xf5c11883da87bb 0x81c15943d78a1e 0xf6e1bd837904ce 0x576091815d028d)) (q (w 0x1ba1f7c4e907bd 0x13b428b406f86ba 0xca4232443f887a 0xd7408e810488cb) (w 0xc8c20d44df8716 0x13160e384c489d3 0x41408e8329053d 0xca61c5835d02fe))) (q (q (w 0xa7c08e44ed826a 0xe2c18d81050432 0x145c0d884b706ba 0x5c416d41b18a4a) (w 0xe240dc82b90242 0x13b426281b082e3 0x75c19b84088363 0xee41d9839508e2)) (q (w 0xc0c1eb815905ba 0x4740d2828b06f2 0xe2c1908381020a 0x115a10cc1bd07e2) (w 0x11c41eb815903ae 0xecc17b8303072a 0x21416c83790772 0x137c08282b90516)))))) (q (q (q (q (q (w 0x32c1c5835d096e 0x6f40e3821907e2 0x32c0d881b70a66 0xff407380b305aa) (w 0x58c15d83dc810b 0x11c419b840082c7 0xf5c0ac81630766 0x6c61f883210646)) (q (w 0x75c0de851b02e1 0xfe40b183b9072a 0x6c41f883d702b2 0x124417f835a82e3) (w 0x4141a681e7043a 0xe1413681890592 0x6261c581b70712 0x6f410cc53d03ad))) (q (q (w 0x58c1dc83950312 0xfc413981b102e2 0xbbc197844e82e3 0x101c0f782e905ea) (w 0xebc23382d1044e 0xf540b182330072 0xe2c2628171080a 0x2cc07383fd07e2)) (q (w 0x21416a80cb01be 0x5c60aa84b4810b 0x18e031827100e9 0x626118849f0975) (w 0x7620d8c21d04a1 0x7661f883d702b2 0x214128c2d307f5 0xbdc2708104810b)))) (q (q (q (w 0x75c1d084710672 0x9b61c5823102aa 0x10fa138c4a10961 0x2b2139c397054e) (w 0x1c400440338066 0xce0e98032815b 0x21a0e9c30306f9 0x74405542a780e6)) (q (w 0xc402b407380e6 0x2ae191827080af 0xdda0e8c38b0815 0xcc402e829f0406) (w 0xd7428b850d0652 0xf3a02ec0790716 0x1740ec80d701ba 0x4d404a8273032a))) (q (q (w 0x1e4286832909aa 0x145c1ae82d5010a 0x6da02ec43d0572 0x145c02e80bb09da) (w 0x84133808880bb 0x88c23581050592 0xd341c283870656 0x25404e82150012)) (q (w 0x6e4035817f0172 0x222035c2d5036a 0xe2401082c9097e 0x18c1888009020a) (w 0x1434265836306c2 0x4bc1c580b90366 0xb5a010c06b024e 0xe2c1c283870622))))) (q (q (q (q (w 0x25404d802080c7 0xe6c1d582d08043 0x5c0a083d307fe 0xd340048037007a) (w 0x840db8181017e 0x484031812f0916 0xfe41fd838b00d6 0x2141f8805d05aa)) (q (w 0x6940e9401785a6 0x9bc04440218716 0x84082405d84ce 0xfc4055831c8043) (w 0x9b200bc017029a 0xfac27380d70a7e 0xb540de840107f2 0x18e0e481c5038e))) (q (q (w 0x104406b828d08bd 0x12ec20d406b87da 0x117c1d1828d0872 0x1ac1f580d703ae) (w 0xb5403183fb0a26 0x82031c1c9037a 0x35c15d845f0516 0x71c0e281bd09ca)) (q (w 0x5cc27483448043 0xb6c146822f020a 0x10e415d816308be 0xfac06b81d70746) (w 0x71c0e481c5037a 0xb5401083fb0666 0x14d2010c3f100c6 0x4141c58303034a)))) (q (q (q (w 0x97c0c14063829a 0x3f403082f7078a 0x65c01184d70a2a 0x654082840307a6) (w 0xec41ca83a503aa 0xaec22582d90772 0x53c0e383eb01ae 0x7240a6815302a2)) (q (w 0xc7403181bd038a 0xfc40e281c70042 0x5e1698017010a 0xff2010c2d507f1) (w 0xd341c24017802e 0x18618a830f036a 0x11ea00bc01707ed 0x6404440638232))) (q (q (w 0x61c0c9835280d7 0x6fc1ce40798716 0x4040818176810b 0x3a4042810481fb) (w 0x142c0308214826b 0x131c09381e1013a 0x5c07481350382 0x3a40e181de80c3)) (q (w 0xb5400b8061033e 0xf841498410802f 0x7340b5819c80c3 0x4d61ae83a6824f) (w 0xbe411b81570671 0x3600680528283 0xc02029c13f02b1 0x3841c7414f86d2)))))))) (q (q (q (q (q (q (q (w 0x54e080820882a3 0x10d209ac3670269 0x133a0abc0e905a6 0x12a4172415986ce) (w 0xb8415284c082c7 0x9e105802682d7 0xbea0b9c16103c5 0x39c1c841778332)) (q (w 0x60e04a80668303 0x7b20c3c4dd0671 0x3ac17041938512 0x71607882e0832f) (w 0x224046818d00e9 0x5ce0cf8172831b 0x3de12680f705c9 0x110a0cfc1e709b1))) (q (q (w 0x26427141cd8536 0x254169847683a7 0x26404b81d283b3 0x93407782e4812f) (w 0x74e03e84aa8133 0x7920c4c2f90311 0x93c24841e3892e 0x45c25c42038646)) (q (w 0x5600a810e8413 0x43e23a843b05b9 0x38604a80e10185 0x95a053c0a700b1) (w 0x544245420b813a 0x4a4099835082a3 0xf4417f81928267 0x64e0f381eb048e)))) (q (q (q (w 0xe1a0f5c3050999 0xd941bd82158316 0xfbc1fb42238716 0x1be1b3806e846f) (w 0x3be077809909dd 0xb8203ac0750111 0x93a072c2c301ca 0x8fe11f8455067e)) (q (w 0x2e18b82170015 0x3ba123c50706f5 0x45417840ef859e 0x4561c5830d03a2) (w 0x7461ba818f0351 0x2a2126c2ff068d 0x1d2038c00900e2 0x12f203ac1e90402))) (q (q (w 0x56c01440a98316 0x9720c5c1230382 0xd64175806d80da 0x1e60bf8079036e) (w 0x560a380150289 0x3da0a3c29f072d 0x3de12484430556 0xb720e0c1390a2d)) (q (w 0xb5411542018462 0x93e19185368493 0x30a036c26300d9 0x6411242578916) (w 0x77a112c42709d6 0x44212fc1e10582 0x894088c12906d6 0x9b6027845d08c6))))) (q (q (q (q (w 0xc027822508c5 0x64095804c84e3 0x9ce0278426809b 0x11cc15482c90919) (w 0x4ac242816708a6 0x59e07180f101da 0x8fc1a5847309fd 0xe540eb81bd036a)) (q (w 0xff415d82db0772 0x59c1fb822f0196 0xfac095822d0422 0x1540a68271012a) (w 0x9cc00e84f9090a 0x13c1c5804d018e 0x904264817c83af 0x121402a81d705be))) (q (q (w 0x8b410881670212 0x31c139801d09f2 0x9b4027838b009a 0x117411280c8803b) (w 0x1182003c0070716 0xe2c00380090222 0x1c00c8426800f 0xbb41dd81da809b)) (q (w 0xfec0da81f1037a 0xd9c1b6834f046e 0x5340a1851f05ce 0x41c08683ff090a) (w 0xfdc065800307f2 0x31c2178511084e 0x741c58007009a 0x124022845a800f)))) (q (q (q (w 0x4ac26d404d800e 0x124004804d009f 0x30a003c007008a 0x26c027404d8122) (w 0x3840f38034809f 0x4400c830b00b6 0x5241a380090212 0x5741b781690252)) (q (w 0x8cc11883d30802 0x4fc1c5822f086e 0x1c1fe801d07f2 0xd6027836706d6) (w 0xaec00082e70a3d 0xe2c064809507d6 0x1c1b3840307fa 0x741fc836b07fe))) (q (q (w 0x24024803508fa 0x60c1f5404f809e 0x129c15d84e70196 0x13a02ac38b04f2) (w 0xe2c02a807708c2 0xdb41b3844b07fa 0xdac1ff81f1000e 0xd423e801d07f2)) (q (w 0x125428e80fc800f 0xdfc188833c803b 0x148201ac349069e 0x464218404f81e6) (w 0x11e412f40558962 0x7240dc80e3095a 0x4ac244405b812a 0x31e09785028187)))))) (q (q (q (q (q (w 0x29a070c231078d 0x71c280409f813e 0xf6420b40a7857e 0x4ac18c40e387ae) (w 0x1e003838c81e7 0x85c11540fd85aa 0xb4c0e94107845a 0x26616780988213)) (q (w 0x3ca03cc38b00f1 0xb2c20a40f38676 0x1d610280748223 0x4ca0a1c1370381) (w 0xb3c0724133813a 0x4ce022813281cb 0xd5c036803506a9 0xd60e181b7091a))) (q (q (w 0xb820aec08f070d 0xb406140f581ea 0x18c1a0402d8a3e 0x86c192800b068a) (w 0x18e0e480968017 0x12da005c00b076d 0x5da04bc43d0276 0x103c1f0841100c2)) (q (w 0x14ac1844061881a 0x4ee1b381010152 0x22600f80e70111 0x2a410383230275) (w 0x10f425b83670446 0x4ee1b3817a8153 0xbe41b984250671 0x5a60e5819a82cf)))) (q (q (q (w 0x4720bdc2cf032d 0x73c0f2411d86ba 0xc8c01781ea82fb 0x65e0c782148307) (w 0x6dc0dc817f04bd 0xbf410f820c8337 0x96c14c82848383 0x1540ba41c785a6)) (q (w 0xdac28240558962 0xc8c22683b68397 0x6fe0df84fa83a7 0x6fc08282090a4d) (w 0xe5c15183da83af 0x51e1ae8367028e 0x76e27881fd03d9 0x302035c01f00d5))) (q (q (w 0x12020f3c03d00f6 0xb3c07b40138026 0x10a421d820081ef 0x24c01d80c083d7) (w 0x4cc094848e8127 0x2cc1c641fd87d2 0x664149810e8403 0xb1c02a410f81b6)) (q (w 0x111a02ac3230962 0x58a0ccc2cd01f2 0x724033416381f2 0x10ac22c4067812a) (w 0xd20e4c0b10092 0x44c0d9810506c6 0x7240a4411387ca 0xa411081290226))))) (q (q (q (q (w 0x70c0f081dd0316 0x41409581be8053 0xa6014816102b6 0x10b4098835d035d) (w 0x50c0f241138386 0x4a608181c303c2 0x10ac221807b00e9 0x4a40da81630136)) (q (w 0x1114015819b04be 0xb3c05380f100b6 0x10aa03ac1030386 0x67c1b082b10966) (w 0x4e423581b5070a 0xac0cd825f0346 0x16c22281df03c2 0x5c08181c301d2))) (q (q (w 0x802015c0750052 0x148c09c83850696 0x44c0da84990252 0x126203ac1c30056) (w 0x40c0d683670402 0x44c094807501fe 0xc440eb402b8056 0x70c28b852b052e)) (q (w 0x78a03ac16d0056 0x1d401481c301e2 0x77c12781e4814f 0x1d40e180a701e2) (w 0x63c0c28034814f 0x3ec081c1df03ca 0x29e03a81c3014e 0x3ee03a81c30205)))) (q (q (q (w 0xd61b1817f0069 0xea2081c2b505b1 0x41c1298313033e 0x6d4058822b045a) (w 0x3b40e1805b036e 0x12c11540b185aa 0xd2c27f84730856 0x29c05880c7071a)) (q (w 0x3ec07681c300b6 0x5041e940b185aa 0x9d2063c40307fe 0xf0c22484390206) (w 0x7bc20080c7077e 0xff406582910162 0x1d4053802907e2 0x2c607d80ed07f6))) (q (q (w 0xecc23880c70801 0x3b405880e305ba 0x32c14883f107fa 0xa4053807501f6) (w 0xd412c80aa814f 0x130a053c0a70386 0xfe405380ab85aa 0x31e02d83ea8163)) (q (w 0x77c0f2824f0039 0x107422781ca803b 0x119c11381ef006a 0xff411982dd075e) (w 0x14b4053802b01e2 0xfc401c807507f6 0x7406580b10052 0x7603a81c307a6))))))) (q (q (q (q (q (q (w 0x7600e80ed01f5 0x7421980e903bd 0x5aa00ec1c30056 0x14ac25c402981f2) (w 0xd60c783868057 0xe61fc816f0a35 0xe0c0a38017034d 0x5741c281390662)) (q (w 0xb4c03a8105011e 0x1140964075859e 0xdb414340038006 0x23e0c58104808b) (w 0xffa053c0f707a5 0x1940c640b18986 0x7ec10282a10506 0xabc0728443057a))) (q (q (w 0x7ec022406580fa 0xfda022c07d055e 0x22c08d800d02ae 0xfac137805d01ae) (w 0xff402282c503da 0xabc065807d00ca 0x3441fe400d843a 0x116162844307d6)) (q (w 0x36c06880c707ed 0x2640e6801c80bb 0x33c06683f707a6 0x1741fe82c307d6) (w 0xdc2022c3df008a 0xff202ec1270866 0x19606b80d3014e 0x3541fe82bf0221)))) (q (q (q (w 0x17416983d3001a 0x32c03283f7003a 0x16c1fb400d808a 0xfac16183fd01ba) (w 0x2b4027405b801a 0x22e16281510126 0x79c03d80a3009d 0x27a045c2c50116)) (q (w 0x122a049c1e7007a 0x30402c80998062 0x29c01d8256814f 0x22c15780930122) (w 0x2fa045c2c5004a 0x24e04f80590132 0x2fc245807b03f9 0x2e402740998082))) (q (q (w 0x24c15780990146 0xb0c04580170082 0x16c1e982c5004a 0x32c022800d07d6) (w 0xf40488070801b 0x9606280510076 0x9601283bd0121 0x21c1c3811703a1)) (q (w 0x284052848b0112 0x16405380310122 0x96012805d00be 0xec01e848b0099) (w 0x1cc0824025804a 0x7c01180910066 0x108402b848a803f 0x8e0208073017e))))) (q (q (q (q (w 0xc621084d10209 0xfc0188197054d 0x10401180910172 0x32c00f8025002e) (w 0xfda00fc0f7001a 0x7c1f5806500ba 0xa5400e401f8196 0xff416780ef094a)) (q (w 0xfac06780d107ee 0x8e00f83df001a 0x12b40ce803502dd 0xb3c0334025839e) (w 0xfdc06d803187fa 0xf7c00680cb004a 0x5f200fc023003e 0x2bc1ba818f0106))) (q (q (w 0x8e0e780f5070e 0x961ef84450865 0x3641fe82cf0045 0xf4c00680cb004a) (w 0xe1a011c4ad003e 0xb3c24d80f50926 0x3640124033839e 0x12b4011803307fa)) (q (w 0x7c1e9800d0196 0xfdc06e80308047 0x7c1e980cb0046 0xe40b380b08047) (w 0x14c40b9814d07e2 0x100c2228433020a 0xab40b4840107f6 0x5ec014822f053a)))) (q (q (q (w 0x66422082cf05c6 0x34c1ef83fd07ee 0x8c1f580cd01aa 0x32c006801f07a6) (w 0x7e16784c2801b 0x5541d084710669 0x21404740238686 0x434092402582e6)) (q (w 0x52a002c005020a 0x7b2014c049021a 0xf22018c2b10382 0x9fc1c64033808e) (w 0x47c0ae403585aa 0x3c09d81ab060e 0x3ac04083f50032 0x5e4132823d00d2))) (q (q (w 0xb541308263038a 0x96c120824301fa 0xb54228400f8472 0x98c00782e08033) (w 0x3e16a823904c2 0x20407584f505c9 0x2d4115403980d2 0xb5413d827d05ca)) (q (w 0x4c01c403d801e 0x3e00782d5007a 0x8bc107403987fa 0x204148801304ee) (w 0x1a412a807707f6 0xb5428c800f05aa 0x122a007c0350072 0x8b2007c00f0426)))))) (q (q (q (q (q (w 0x2ac0fc40138066 0x9f4034825d03d2 0x1a4009401b8036 0x34007801b05aa) (w 0x42c0b28148801f 0x2ec26d80088027 0x121400dc12b0092 0x53c001832d0232)) (q (w 0xe16781a5002e 0x5b40d0802b0a45 0xe2c134806e8057 0x139c16c403385a6) (w 0x7541d1843907fa 0xac006819507ee 0x10f40de82cf0516 0xd61c5811d04ce))) (q (q (w 0x3fc08080230a75 0xac00683f705ee 0x99c21e81bd0642 0x4d40a283f1065a) (w 0x120c0ed8209006a 0xb4c00182cf0832 0x474019849d0622 0x5c401040238716)) (q (w 0x10a41d0847107fa 0x10041fb84d30642 0x8428483f08043 0xacc103832d032a) (w 0x47420c84830046 0xc00682d30716 0xf7a001c02b059e 0x8a40164021851e)))) (q (q (q (w 0xc7c07981050186 0xff2011c2d300f2 0x88400e402b85b6 0x2c0e983cc805b) (w 0xce16980788017 0x6e201ac36d038d 0xa0201cc131026e 0x841fe400f801e)) (q (w 0x1b40ac402184a2 0xf6169807508f2 0x91a010c2cf0041 0xfe1c5812b0826) (w 0x8bc00082b708d1 0xfc40f584008083 0x8e1fc80230016 0x10041918041073d))) (q (q (w 0xba41ff81f101c2 0xfec1fc802305ce 0xb54201802105a6 0x741fb402187de) (w 0x341fe802105a6 0xfa00ec3df059e 0x5fc0ac84eb0a82 0xf41ed402185a6)) (q (w 0xe2c1ae80970047 0x2a201ec01d05a6 0xd7c169838b0046 0xb3c00e8003003a) (w 0x414167803c8047 0x7600e80030046 0x8ea011c0e90049 0xba4019402586c2))))) (q (q (q (q (w 0x11bc13580308067 0x2dc05e808d010e 0x57c1b784f3004e 0x6a408280050246) (w 0x1600e801705a6 0xbcc126804903ed 0xcc002801302ca 0x7400b82d30716)) (q (w 0x26c26d400585aa 0x41409180290012 0xba408a40138266 0x1401980130216) (w 0xb5400e801705a6 0xc1ae8074800b 0x1629580048007 0x54c0c884f500d5))) (q (q (w 0x52c0da83550012 0x26c05d80b90166 0x82c275812b0826 0x74169838b02fe) (w 0x52c00883ca8027 0x2ec05c80b309ee 0x6a400a80390136 0x4c00e81050246)) (q (w 0x4cc00d80c28023 0x5c00280130022 0x840014005803a 0xe00e8017000a) (w 0x254031813d0039 0x7400b800301be 0xb3c00e80170046 0x60a002c4c30007)))) (q (q (q (w 0x7fc24840118326 0x56001838c8027 0x4e19180130861 0x3c001841f0845) (w 0xc0f681f3083e 0x5e0018518801f 0x322003c003000d 0xc062401b8006)) (q (w 0x8600183bc803b 0x602011c00307c5 0xc03340278006 0xa609f81748007) (w 0xfc2018c13f00a9 0x4c1244007800e 0x3a009c2450086 0x6f41cc400f806a))) (q (q (w 0x12c03f81f48067 0xe604e8008806b 0x6a01ec3ad0039 0x24073803b08fe) (w 0x484019403b807a 0xae117802a8067 0xca00cc0190011 0x6c0db81bb006e)) (q (w 0xf9c201401b800e 0x55411881eb0726 0x3400283fd00c2 0x8dc1fb80070802) (w 0x139c0004033802e 0xb9c1a4822f0a52 0x54191800b073e 0xfe41fe83ff0806))))))))) (q (q (q (q (w 0xfec11b83f7001a 0x5c11080050522 0x88424340018066 0xf7c006800702ee) (w 0x92c1cf40338806 0x11f42968323005e 0xffc0198401002a 0x8dc0068403000a)) (q (w 0x600083f7002e 0x8bc120810f07f9 0x4c19183d3073e 0x88424382fb0802) (w 0x1c1ef83ff0806 0x40028017046e 0x6016800d07ee 0xc8c008802908d9))) (q (q (w 0x7c00080f7000e 0x4e11a81668023 0x42200fc45d0075 0x7c0008027076a) (w 0x7e0008021004e 0xfac1ff82bb0311 0x10041fe840307f2 0x14029800103b2)) (q (w 0xfcc0c34029800e 0x14c017c403051a 0xa41fd83fd01c6 0x1400f8007002e) (w 0x406f80028053 0xa601484008007 0x39c01080270031 0x26c00d40198002)))) (q (q (q (w 0x119409784af0012 0x1f41b68035001e 0x14bc01740098002 0x241fd83fd00a6) (w 0x5c00c805307ee 0x10040148005000e 0x6c42484009801a 0x2c1a483c1033e)) (q (w 0x5c00a80030646 0x2e002801f0012 0x1c1e080250061 0xe8c21c802a801f) (w 0xae400383f70432 0x67c2488203037a 0x5c001801f001e 0x1400483230016))) (q (q (w 0x1ec01c4003801a 0x3ac2518511003a 0x4c1ff40098002 0xf4c22084010806) (w 0x5c00380f700a6 0x2401b83fb000a 0xc00080eb0442 0x110c27e8326800f)) (w 0x1400380230022 0xc000801701d6 0x5a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568333 : (runProg 5 (evenMask 217) (s2568333,get4 s2568333 0) p2568333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h27 h55 h61 h79 h91 h95 h109 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u53 := (R u63 (R u61 (R u45 Z3138 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R (R (R Z4034 u27 27) u29 29) u91 91)
  have u117 := (R (R (R Z4045 u27 27) u53 53) u91 91)
  have u121 := (R (R (R Z4047 u27 27) u57 57) u91 91)
  have u126 := (R (R (R Z4049 u27 27) u62 62) u91 91)
  have good : Claims4 f s2568333 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1836 98),(R (R Z4046 u27 27) u91 91),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z562 u91 91),Z2217,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u82 Z907 82),Z2682,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u126 Z3221 126),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨Z175,(R u98 Z1944 98),Z175,Z175⟩,⟨Z702,Z2258,Z702,Z702⟩,⟨Z1023,Z2753,Z1023,Z1023⟩,⟨Z1438,Z3617,Z1438,Z1438⟩⟩,⟨⟨(R u79 Z334 79),Z2045,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u79 Z772 79),Z2370,(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2906 u119 119) u128 128),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u93 Z1528 93),Z3829,(R u93 Z1528 93),(R u93 Z1528 93)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2145 98),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u79 Z805 79),(R Z2484 u128 128),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1213,(R u126 (R u121 Z2997 121) 126),Z1213,Z1213⟩,⟨(R (R Z1656 u95 95) u128 128),Z3928,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1840 98),Z4075,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z613,Z2222,Z613,Z613⟩,⟨Z949,(R Z2696 u114 114),Z949,Z949⟩,⟨(R u82 Z1323 82),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1999,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z719,Z2266,Z719,Z719⟩,⟨(R u93 Z1063 93),(R u126 (R u117 Z2787 117) 126),(R u93 Z1063 93),(R u93 Z1063 93)⟩,⟨(R Z1442 u91 91),Z3680,(R Z1442 u91 91),(R Z1442 u91 91)⟩⟩,⟨⟨(R u79 Z343 79),Z2052,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u79 Z776 79) u95 95),(R Z2377 u109 109),(R (R u79 Z776 79) u95 95),(R (R u79 Z776 79) u95 95)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u121 Z2940 121),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z3861,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2157 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u79 Z809 79),(R u121 (R u117 Z2525 117) 121),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1218,(R u127 Z3049 127),Z1218,Z1218⟩,⟨(R u98 Z1736 98),Z3938,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u117 Z1881 117),Z4112,(R u65 Z117 65)⟩,⟨(R u79 Z645 79),Z2233,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u82 Z997 82),(R u117 Z2733 117),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1331 82),Z3328,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z275,Z2019,Z275,Z275⟩,⟨(R u79 Z752 79),Z2270,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u82 Z1103 82),(R u126 Z2799 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u93 Z1478 93),Z3760,(R u93 Z1478 93),(R u93 Z1478 93)⟩⟩,⟨⟨Z383,Z2059,Z383,Z383⟩,⟨Z790,(R u127 Z2425 127),Z790,Z790⟩,⟨Z1187,(R (R u121 Z2959 121) u125 125),Z1187,Z1187⟩,⟨(R u126 Z1545 126),Z3900,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z486,(R u98 Z2163 98),Z486,Z486⟩,⟨(R u79 Z813 79),(R Z2642 u119 119),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1226,(R (R Z3096 u59 59) u64 64),Z1226,Z1226⟩,⟨Z1763,(R (R Z4017 u27 27) u91 91),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1936 98),Z4139,(R u65 Z128 65)⟩,⟨(R u93 Z652 93),Z2253,(R u93 Z652 93),(R u93 Z652 93)⟩,⟨(R u82 Z1009 82),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1413,Z3536,Z1413,Z1413⟩⟩,⟨⟨Z310,Z2039,Z310,Z310⟩,⟨(R u79 Z763 79),Z2329,(R u79 Z763 79),(R u79 Z763 79)⟩,⟨(R u82 Z1115 82),(R (R Z2884 u55 55) u64 64),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),Z3764,(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩,⟨⟨Z401,(R u45 Z2077 45),Z401,Z401⟩,⟨Z795,(R (R Z2458 u47 47) u64 64),Z795,Z795⟩,⟨Z1202,(R (R u121 Z2964 121) u125 125),Z1202,Z1202⟩,⟨(R (R Z1631 u31 31) u64 64),Z3909,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z2195 u47 47) u59 59),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z822,Z2652,Z822,Z822⟩,⟨Z1232,(R Z3119 u128 128),Z1232,Z1232⟩,⟨(R Z1796 u97 97),(R (R Z4038 u27 27) u91 91),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1837 98),(R (R Z4048 u27 27) u91 91),(R u65 Z24 65)⟩,⟨Z607,Z2218,Z607,Z607⟩,⟨(R u82 Z910 82),Z2691,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u18 Z1303 18),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z184,(R u98 Z1948 98),Z184,Z184⟩,⟨Z704,Z2261,Z704,Z704⟩,⟨(R u93 Z1051 93),(R u126 (R u117 Z2781 117) 126),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1439,Z3618,Z1439,Z1439⟩⟩,⟨⟨(R u79 Z335 79),Z2046,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u79 Z773 79) u95 95),(R u126 Z2371 126),(R (R u79 Z773 79) u95 95),(R (R u79 Z773 79) u95 95)⟩,⟨Z1156,(R (R Z2907 u119 119) u128 128),Z1156,Z1156⟩,⟨(R u126 (R u93 Z1530 93) 126),Z3831,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2148 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u79 Z806 79),(R Z2485 u128 128),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1214,(R u126 (R u121 Z2998 121) 126),Z1214,Z1214⟩,⟨(R (R Z1657 u95 95) u128 128),Z3929,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1841 98),Z4105,(R u1 Z102 1)⟩,⟨Z614,Z2223,Z614,Z614⟩,⟨Z950,(R Z2697 u114 114),Z950,Z950⟩,⟨(R u82 Z1325 82),(R u127 Z3258 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z2009 u119 119),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z720,Z2267,Z720,Z720⟩,⟨(R u117 (R u93 Z1064 93) 117),(R u126 (R u117 Z2788 117) 126),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R Z1443 u91 91),Z3686,(R Z1443 u91 91),(R Z1443 u91 91)⟩⟩,⟨⟨(R u79 Z344 79),Z2054,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z777,(R u127 Z2414 127),Z777,Z777⟩,⟨(R (R Z1181 u95 95) u119 119),(R u121 Z2942 121),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u126 Z1539 126),Z3866,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2158 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u79 Z810 79),(R (R Z2615 u55 55) u59 59),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1222,(R u127 (R u121 Z3055 121) 127),Z1222,Z1222⟩,⟨(R u98 Z1739 98),(R (R Z3944 u27 27) u91 91),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u117 Z1894 117),Z4115,(R u65 Z125 65)⟩,⟨(R u79 Z646 79),Z2242,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u82 Z998 82),(R u117 Z2736 117),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),Z3335,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z287,Z2020,Z287,Z287⟩,⟨(R u79 Z754 79),Z2271,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u82 Z1107 82),Z2859,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u93 Z1490 93),Z3761,(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨Z386,Z2063,Z386,Z386⟩,⟨Z791,(R u127 (R u79 Z2427 79) 127),Z791,Z791⟩,⟨Z1190,(R (R u121 Z2960 121) u125 125),Z1190,Z1190⟩,⟨(R u126 Z1546 126),(R (R Z3901 u27 27) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z497,Z2170,Z497,Z497⟩,⟨Z814,(R Z2645 u119 119),Z814,Z814⟩,⟨Z1227,Z3112,Z1227,Z1227⟩,⟨Z1777,Z4019,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1937 98),Z4163,(R u65 Z129 65)⟩,⟨(R u93 (R u79 Z656 79) 93),Z2254,(R u93 (R u79 Z656 79) 93),(R u93 (R u79 Z656 79) 93)⟩,⟨(R u82 Z1010 82),(R (R (R u117 Z2750 117) u119 119) u125 125),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1432,Z3542,Z1432,Z1432⟩⟩,⟨⟨(R u79 Z328 79),Z2040,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u79 Z765 79),(R u45 Z2333 45),(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R u82 Z1120 82),Z2897,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z3784,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩⟩,⟨⟨Z402,(R u121 Z2093 121),Z402,Z402⟩,⟨Z796,(R (R Z2459 u47 47) u64 64),Z796,Z796⟩,⟨Z1210,(R (R (R Z2990 u50 50) u57 57) u62 62),Z1210,Z1210⟩,⟨(R Z1632 u64 64),Z3914,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨(R u79 Z543 79),Z2200,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z823,Z2655,Z823,Z823⟩,⟨Z1233,(R Z3120 u128 128),Z1233,Z1233⟩,⟨(R u98 Z1826 98),(R (R Z4039 u27 27) u91 91),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1838 98),Z4067,(R u65 Z25 65)⟩,⟨Z610,Z2219,Z610,Z610⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2692,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1316 82),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z185,(R (R Z1979 u47 47) u55 55),Z185,Z185⟩,⟨Z705,Z2262,Z705,Z705⟩,⟨Z1052,(R u117 Z2782 117),Z1052,Z1052⟩,⟨Z1440,Z3619,Z1440,Z1440⟩⟩,⟨⟨(R u79 Z340 79),Z2047,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u79 Z774 79) u95 95),(R u126 Z2374 126),(R (R u79 Z774 79) u95 95),(R (R u79 Z774 79) u95 95)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2909 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z3849,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z2151 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u79 Z807 79),(R Z2486 u128 128),(R u79 Z807 79),(R u79 Z807 79)⟩,⟨Z1215,(R u126 Z3004 126),Z1215,Z1215⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3931,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 Z1854 45),Z4108,(R u65 Z115 65)⟩,⟨Z616,Z2229,Z616,Z616⟩,⟨Z962,(R Z2699 u114 114),Z962,Z962⟩,⟨(R u82 Z1328 82),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2010 u119 119),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z721,Z2268,Z721,Z721⟩,⟨(R u117 Z1065 117),(R u126 Z2793 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1444 u91 91),Z3716,(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨Z345,Z2055,Z345,Z345⟩,⟨Z788,(R u127 Z2416 127),Z788,Z788⟩,⟨Z1182,(R u121 Z2947 121),Z1182,Z1182⟩,⟨(R u126 Z1541 126),Z3881,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2160 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u79 Z811 79),(R (R Z2620 u55 55) u59 59),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1223,(R u127 (R u121 Z3056 121) 127),Z1223,Z1223⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3949,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1900 u97 97) u109 109),Z4122,(R u65 Z126 65)⟩,⟨(R u93 (R u79 Z647 79) 93),Z2250,(R u93 (R u79 Z647 79) 93),(R u93 (R u79 Z647 79) 93)⟩,⟨(R u82 Z1000 82),(R u117 Z2745 117),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1394,Z3339,Z1394,Z1394⟩⟩,⟨⟨(R Z298 u66 66),Z2021,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u79 Z755 79),(R u61 (R u45 Z2282 45) 61),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u82 Z1109 82),(R (R Z2881 u55 55) u64 64),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),Z3762,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩⟩,⟨⟨Z399,Z2064,Z399,Z399⟩,⟨Z792,(R u127 (R u79 Z2428 79) 127),Z792,Z792⟩,⟨Z1191,(R (R u121 Z2961 121) u125 125),Z1191,Z1191⟩,⟨(R (R Z1629 u31 31) u64 64),Z3903,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2191 u47 47) u59 59),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z819,(R Z2646 u119 119),Z819,Z819⟩,⟨Z1229,Z3113,Z1229,Z1229⟩,⟨Z1790,Z4030,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1942 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 (R u79 Z658 79) 93),Z2256,(R u93 (R u79 Z658 79) 93),(R u93 (R u79 Z658 79) 93)⟩,⟨(R u82 Z1011 82),(R (R u117 Z2751 117) u125 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1433,Z3614,Z1433,Z1433⟩⟩,⟨⟨(R u79 Z331 79),Z2042,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u79 Z768 79),(R u126 Z2367 126),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u82 Z1121 82),Z2898,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1500,Z3791,Z1500,Z1500⟩⟩,⟨⟨Z403,(R (R Z2112 u97 97) u109 109),Z403,Z403⟩,⟨Z797,(R (R Z2460 u47 47) u64 64),Z797,Z797⟩,⟨Z1211,(R u126 (R u121 Z2992 121) 126),Z1211,Z1211⟩,⟨(R (R Z1654 u95 95) u128 128),Z3916,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z545 79),Z2211,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2678,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1234,(R Z3122 u128 128),Z1234,Z1234⟩,⟨(R u98 Z1827 98),(R (R Z4041 u27 27) u91 91),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1839 98),Z4073,(R u65 Z28 65)⟩,⟨Z612,Z2221,Z612,Z612⟩,⟨Z917,(R Z2694 u114 114),Z917,Z917⟩,⟨(R u82 Z1319 82),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1983 u47 47) u55 55),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z706,Z2265,Z706,Z706⟩,⟨(R u117 (R u93 Z1058 93) 117),(R u117 Z2783 117),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R Z1441 u91 91),Z3632,(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨(R u79 Z341 79),Z2051,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u79 Z775 79) u95 95),(R u126 Z2375 126),(R (R u79 Z775 79) u95 95),(R (R u79 Z775 79) u95 95)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z3860,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2154 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u79 Z808 79),Z2488,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1217,(R u127 (R u121 Z3045 121) 127),Z1217,Z1217⟩,⟨(R u98 Z1735 98),Z3934,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 Z1867 45),Z4110,(R u65 Z116 65)⟩,⟨Z617,Z2230,Z617,Z617⟩,⟨(R (R Z967 u81 81) u91 91),(R u117 Z2732 117),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1329 82),Z3317,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z239 65),Z2011,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z723,Z2269,Z723,Z723⟩,⟨(R u117 (R u93 Z1069 93) 117),(R u126 Z2794 126),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨(R Z1445 u91 91),Z3758,(R Z1445 u91 91),(R Z1445 u91 91)⟩⟩,⟨⟨(R u79 Z346 79),Z2058,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z789,(R u127 (R u79 Z2418 79) 127),Z789,Z789⟩,⟨Z1184,(R u121 Z2953 121),Z1184,Z1184⟩,⟨(R u126 Z1542 126),Z3896,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2161 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u79 Z812 79),(R Z2641 u119 119),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1225,(R (R Z3092 u59 59) u64 64),Z1225,Z1225⟩,⟨Z1746,Z3959,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1932 98),Z4137,(R u65 Z127 65)⟩,⟨(R u93 Z650 93),Z2252,(R u93 Z650 93),(R u93 Z650 93)⟩,⟨(R u82 Z1007 82),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1407,Z3496,Z1407,Z1407⟩⟩,⟨⟨Z300,Z2031,Z300,Z300⟩,⟨(R u79 Z759 79),(R u61 (R u45 Z2284 45) 61),(R u79 Z759 79),(R u79 Z759 79)⟩,⟨(R u82 Z1113 82),(R (R Z2883 u55 55) u64 64),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R (R u93 Z1496 93) u95 95) u125 125),Z3763,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R u93 Z1496 93) u95 95) u125 125)⟩⟩,⟨⟨Z400,(R u45 Z2065 45),Z400,Z400⟩,⟨Z793,(R (R Z2456 u47 47) u64 64),Z793,Z793⟩,⟨Z1192,(R (R u121 Z2963 121) u125 125),Z1192,Z1192⟩,⟨(R (R Z1630 u31 31) u64 64),Z3906,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z512,(R (R Z2193 u47 47) u59 59),Z512,Z512⟩,⟨Z821,Z2647,Z821,Z821⟩,⟨Z1231,(R Z3118 u128 128),Z1231,Z1231⟩,⟨(R Z1794 u97 97),(R (R Z4035 u27 27) u91 91),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1943 98),Z172,Z172⟩,⟨Z701,Z2257,Z701,Z701⟩,⟨Z1021,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1021,Z1021⟩,⟨Z1437,Z3616,Z1437,Z1437⟩⟩,⟨⟨Z332,Z2043,Z332,Z332⟩,⟨(R (R u79 Z771 79) u95 95),(R u126 Z2369 126),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨Z1129,Z2901,Z1129,Z1129⟩,⟨(R u93 Z1527 93),Z3826,(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩,⟨⟨Z404,Z2117,Z404,Z404⟩,⟨(R u79 Z804 79),Z2476,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1212,(R u121 Z2995 121),Z1212,Z1212⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3923 u27 27) u91 91),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z2212,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u82 Z906 82),Z2680,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z3123 u128 128),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u98 Z1828 98),(R (R Z4044 u27 27) u91 91),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568333 ok2568333)
