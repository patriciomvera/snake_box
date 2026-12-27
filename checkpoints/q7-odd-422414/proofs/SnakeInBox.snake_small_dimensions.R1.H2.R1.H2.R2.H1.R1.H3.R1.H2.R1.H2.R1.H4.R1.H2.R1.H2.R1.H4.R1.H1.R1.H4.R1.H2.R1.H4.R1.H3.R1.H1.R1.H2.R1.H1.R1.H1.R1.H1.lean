import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2521993 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (lf 846763051944411276) (lf 4362592287) (lf 1810525)) (node (node (lf 95118293082253) (lf 3391851) (lf 95118293082253) (lf 95118293082253)) (lf 3288670217) (lf 15638012041) (lf 127558852821158)) (node (node (lf 1812111379) (lf 1277980) (lf 1812111379) (lf 1812111379)) (lf 96768768655502) (lf 132505178595533) (lf 64329148424243)) (node (node (lf 84628054252200188107210760) (lf 126458467762266) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443154581) (lf 12617996333166656897046) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11208302727) (lf 11208302727)) (lf 87421510402190) (lf 12953518256) (lf 123709890977997)) (node (node (lf 43432789794827) (lf 3408249) (lf 43432789794827) (lf 43432789794827)) (lf 3154485291) (lf 5436448843) (lf 132506789404841)) (node (node (lf 14161240211) (lf 119857371365406) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 8855378520966094717072) (lf 13724918087124272185396)) (node (lf 972878684850651272) (lf 136902151184553) (lf 53332287348761) (lf 3375377))) (node (node (node (lf 900812294115631238) (lf 3342675) (lf 900812294115631238) (lf 900812294115631238)) (lf 18143888220177) (lf 12027664488512367419398) (lf 6376087631)) (node (node (lf 113811198697611) (lf 3383707) (lf 113811198697611) (lf 113811198697611)) (lf 4094009387) (lf 8707854109071898132620) (lf 199018181902378)) (node (node (lf 954862087250813074) (lf 1785946) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607889) (lf 118211795902611) (lf 136904835801273)) (node (lf 120407194837147) (lf 12685107371) (lf 119311441666201) (lf 3408159))) (node (node (node (lf 10403045515) (lf 3408225) (lf 10403045515) (lf 10403045515)) (lf 12081004712) (lf 5973286983) (lf 123709823844560)) (node (node (lf 79724190736521) (lf 131951059927056) (lf 79724190736521) (lf 79724190736521)) (lf 1433647) (lf 1712209) (lf 62129454063665)) (node (node (lf 118207768879239) (lf 126456722931776) (lf 118207768879239) (lf 118207768879239)) (lf 4094074931) (lf 7852499029) (lf 1711438234393477180)) (node (lf 8043618172539877081226) (lf 4362575901) (lf 51133398278171) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (lf 8117414155484147122316) (lf 1581121) (lf 53332555816989)) (node (node (lf 918828891648401546) (lf 3408241) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653543) (lf 6107553867) (lf 1908841)) (node (node (lf 5570224147) (lf 117658213859356) (lf 5570224147) (lf 5570224147)) (lf 62125695688749) (lf 114912858284177) (lf 1666395641519685682)) (node (node (lf 101715094462601) (lf 131956428636256) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023605) (lf 119311441748119) (lf 3285391))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (lf 10671538318) (lf 1745097) (lf 123709890928797)) (node (node (lf 81605370723237347941498886) (lf 3506553) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3154468875) (lf 5436448781) (lf 136905372803273)) (node (node (lf 46731190542357) (lf 133051511095326) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 1728595) (lf 136355885498580)) (node (lf 32437539397643) (lf 1116998273120764072) (lf 53332287332377) (lf 3277077))) (node (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (lf 53328528777233) (lf 127007486189767) (lf 6375989279)) (node (node (lf 113811198828687) (lf 3506559) (lf 113811198828687) (lf 113811198828687)) (lf 7315267629) (lf 44535523106831) (lf 7584194605)) (node (node (lf 47830433718291) (lf 1982578) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827363070096) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 120407060603019) (lf 846779546229620890) (lf 136903762026649) (lf 3522847))) (node (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (lf 1324114368224616454) (lf 7047159881) (lf 1884387)) (node (node (lf 114908697059465) (lf 86871619387416) (lf 114908697059465) (lf 114908697059465)) (lf 11142112670088899674150) (lf 62127843434569) (lf 13577380161131920359472)) (node (node (lf 963857191877664914) (lf 119860592590926) (lf 963857191877664914) (lf 963857191877664914)) (lf 7852204085) (lf 14295916693) (lf 210015311609918)) (node (lf 51129237069837) (lf 106115557187757) (lf 12765570287955625000986) (lf 3457327)))) (node (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (lf 18144022454287) (lf 96718788228421268288241712) (lf 6241869853)) (node (node (lf 17043571204107) (lf 3506545) (lf 17043571204107) (lf 17043571204107)) (lf 12416589993) (lf 12175256455500821782538) (lf 66528037642313)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 132506252353741) (lf 1099011914909499570)) (node (node (lf 119307280490633) (lf 136354877866086) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023577) (lf 118761685926038) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 13745036271623) (lf 13745036271623)) (lf 35736342749213) (lf 47834058006599) (lf 1008927827197329564)) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (lf 96218878664843) (lf 15906480331) (lf 1080992019110232232)) (node (node (lf 99516071190675) (lf 105564793733166) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 63228026216531) (lf 66528306077753)) (node (lf 32437673615371) (lf 1531963) (lf 103972048106303450790821912) (lf 3375385))) (node (node (node (lf 5033287691) (lf 3391835) (lf 5033287691) (lf 5033287691)) (lf 53330676293657) (lf 118211393151111) (lf 106390194929471084095537184)) (node (node (lf 7600842271574581174410) (lf 86871082516496) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12684992683) (lf 12322848423038629232654) (lf 7584194605)) (node (node (lf 47830836371475) (lf 119859250413626) (lf 47830836371475) (lf 47830836371475)) (lf 1378133375302656018) (lf 1089990970819895442) (lf 1990843)) (node (lf 120407194820747) (lf 35738222026781) (lf 136903761928345) (lf 3178789))) (node (node (node (lf 24740957921293) (lf 3424615) (lf 24740957921293) (lf 24740957921293)) (lf 126455112851590) (lf 14564270279) (lf 57731273252903)) (node (node (lf 114910844559497) (lf 113259898847256) (lf 114910844559497) (lf 114910844559497)) (lf 97318524510375) (lf 62128917192781) (lf 132506990739664)) (node (node (lf 1253401) (lf 133054732320846) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 16443482325) (lf 1056833)) (node (lf 86322065875085) (lf 106115557138589) (lf 14832853203) (lf 3162419)))) (node (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (lf 86441664369572614550798350) (lf 106115557171377) (lf 6241820701)) (node (node (lf 25840603766799) (lf 3424627) (lf 25840603766799) (lf 25840603766799)) (lf 15637881001) (lf 120410416439435) (lf 13282196222757367775272)) (node (node (lf 10403111059) (lf 102265185058846) (lf 10403111059) (lf 10403111059)) (lf 62125695672337) (lf 123709085524113) (lf 66528306159669)) (node (lf 972861642219094152) (lf 106115288703129) (lf 1777753) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 3539279) (lf 84122371432583) (lf 84122371432583)) (lf 53328528793625) (lf 56630687948871) (lf 6510338135)) (node (node (lf 113810124972175) (lf 3473789) (lf 113810124972175) (lf 113810124972175)) (lf 95669055742090) (lf 14027432077) (lf 7315480619)) (node (node (lf 117108525703317) (lf 1523770) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 12470404365078758055954) (lf 13872528070710125199416)) (node (lf 50031738707979) (lf 11584834534455804051482) (lf 123709622509769) (lf 3375389))) (node (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (lf 160532187676712) (lf 1035941177416278150) (lf 123709823844560)) (node (node (lf 44532435656719) (lf 105562780467216) (lf 44532435656719) (lf 44532435656719)) (lf 15906250925) (lf 936862535504150670) (lf 1974385)) (node (node (lf 87421443301523) (lf 136351925076026) (lf 87421443301523) (lf 87421443301523)) (lf 133052988022930) (lf 6241820755) (lf 7315628093)) (node (lf 8043492070650799079562) (lf 4094124077) (lf 9150562459341049888920) (lf 3309861))) (node (node (node (lf 95117487743115) (lf 3260777) (lf 95117487743115) (lf 95117487743115)) (lf 3825541159) (lf 15638077641) (lf 128108608643271)) (node (node (lf 936845489248256140) (lf 126454038577176) (lf 936845489248256140) (lf 936845489248256140)) (lf 792729753094504590) (lf 62127843385361) (lf 1085497268139327664)) (node (node (lf 48929945346057) (lf 126458199326806) (lf 48929945346057) (lf 48929945346057)) (lf 12416622741) (lf 48934106587159) (lf 8657969249)) (node (lf 103914386137229) (lf 864795044787617948) (lf 14698569931) (lf 3211577))))) (node (node (node (node (node (lf 141838208024582) (lf 3522875) (lf 141838208024582) (lf 141838208024582)) (lf 990878240020267148) (lf 4228341807) (lf 53332555817045)) (node (node (lf 112710479126669) (lf 3457387) (lf 112710479126669) (lf 112710479126669)) (lf 7046832169) (lf 8560262142083443769480) (lf 1044962122311188646)) (node (node (lf 5570207763) (lf 102265050841116) (lf 5570207763) (lf 5570207763)) (lf 96218677297294) (lf 114912858316945) (lf 63228563054643)) (node (node (lf 84122774184073) (lf 131956025983066) (lf 84122774184073) (lf 84122774184073)) (lf 9002857885867424759956) (lf 12617996333166656798742) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (lf 87421510402190) (lf 106115490054320) (lf 123709890977949)) (node (node (lf 25840603750407) (lf 3424633) (lf 25840603750407) (lf 25840603750407)) (lf 3959791659) (lf 6241755211) (lf 136904835915977)) (node (node (lf 14161436819) (lf 123155906297886) (lf 14161436819) (lf 14161436819)) (lf 106114751783085) (lf 8855446076609906966672) (lf 136905641320661)) (node (lf 1269787) (lf 136902151184537) (lf 66526426882121) (lf 3490065))) (node (node (node (lf 900812294652502150) (lf 3359063) (lf 900812294652502150) (lf 900812294652502150)) (lf 35736342732825) (lf 12027736546106405347334) (lf 6376087583)) (node (node (lf 96217938911367) (lf 3408255) (lf 96217938911367) (lf 96217938911367)) (lf 7315234859) (lf 1695823) (lf 1941613)) (node (node (lf 954862087519248530) (lf 1835104) (lf 954862087519248530) (lf 954862087519248530)) (lf 7084346957107568115856) (lf 120410819158163) (lf 136905574121688)) (node (lf 102814874558611) (lf 12685107355) (lf 136903762043033) (lf 3440927))) (node (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (lf 1368103) (lf 7047028807) (lf 1859683)) (node (node (lf 97316511015053) (lf 133050571571216) (lf 97316511015053) (lf 97316511015053)) (lf 26941189349415) (lf 53331750412365) (lf 13577380161132188991568)) (node (node (lf 118208171532435) (lf 131954281152576) (lf 118208171532435) (lf 118208171532435)) (lf 7852171315) (lf 14564368595) (lf 1056863)) (node (lf 1286173) (lf 4094074909) (lf 51133398212635) (lf 3326251)))) (node (node (node (node (lf 9799024774) (lf 3440961) (lf 9799024774) (lf 9799024774)) (lf 990895282651824268) (lf 35738221944865) (lf 6241869909)) (node (node (lf 918828892453707914) (lf 3441009) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524455) (lf 50033081278475) (lf 66528037642343)) (node (node (lf 3422773267) (lf 119857237147676) (lf 3422773267) (lf 3422773267)) (lf 35737416622121) (lf 132506252353743) (lf 1666395090623021106)) (node (node (lf 119307280507017) (lf 136354475212896) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119897) (lf 119311441649815) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (lf 87421510402190) (lf 1745101) (lf 123709890863261)) (node (node (lf 87420906365067) (lf 3539321) (lf 87420906365067) (lf 87420906365067)) (lf 3959775243) (lf 7315628109) (lf 136905372803241)) (node (node (lf 10182981059645284720658) (lf 136350046027806) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 97318524493969) (lf 50033618231379) (lf 134706416484532)) (node (lf 50031738724379) (lf 1116998273120764056) (lf 66526963769417) (lf 3293461))) (node (node (node (lf 5033271307) (lf 3539287) (lf 5033271307) (lf 5033271307)) (lf 53330676293661) (lf 113812943986823) (lf 1843297)) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315365933) (lf 12322848423588720623686) (lf 893005)) (node (node (lf 17044108140551) (lf 2031736) (lf 17044108140551) (lf 17044108140551)) (lf 1466419) (lf 1089990970954121427) (lf 136904768684216)) (node (lf 102815008776339) (lf 1548349) (lf 136904298930377) (lf 3178785))) (node (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (lf 127005338443943) (lf 5973286921) (lf 1982691)) (node (node (lf 114910844559503) (lf 1245208) (lf 114910844559503) (lf 114910844559503)) (lf 11142112670088899674126) (lf 62128917192783) (lf 132507057856721)) (node (node (lf 963853893275631750) (lf 123159127523406) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094074901) (lf 14832836821) (lf 1056889)) (node (lf 85835946946058649289785356) (lf 106115557187741) (lf 12765570287955624935450) (lf 3506479)))) (node (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (lf 17044242358287) (lf 96718788228421268288241696) (lf 6510321749)) (node (node (lf 43431850270731) (lf 3539313) (lf 43431850270731) (lf 43431850270731)) (lf 11879653513) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 10403094675) (lf 136349911810076) (lf 10403094675) (lf 10403094675)) (lf 62125695688721) (lf 123709085556881) (lf 2007157)) (node (node (lf 119309428007061) (lf 133057014022256) (lf 119309428007061) (lf 119309428007061)) (lf 66524279021593) (lf 972895731106496662) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 3440975) (lf 22541666230281) (lf 22541666230281)) (lf 53328528793629) (lf 56630151028807) (lf 1008927827197264028)) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (lf 102815948431499) (lf 13758980237) (lf 1117020816129196200)) (node (node (lf 117108257235091) (lf 123156980039726) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849681) (lf 50033618214931) (lf 66528305946681)) (node (lf 50029859659787) (lf 33539064422427) (lf 123709622509781) (lf 3473689))) (node (node (node (lf 2885902347) (lf 3440987) (lf 2885902347) (lf 2885902347)) (lf 53330676293649) (lf 127007486173319) (lf 106390194929471084095471648)) (node (node (lf 7600842271574581174406) (lf 95667175669776) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906218155) (lf 114912858267791) (lf 132507057627309)) (node (node (lf 47830836371463) (lf 123157785346106) (lf 47830836371463) (lf 47830836371463)) (lf 1378164161628233746) (lf 1089990970954113170) (lf 1794235)) (node (lf 120409073901723) (lf 4362575931) (lf 9150593986187843240136) (lf 3195173))) (node (node (node (lf 42333143965709) (lf 3457383) (lf 42333143965709) (lf 42333143965709)) (lf 126455515504774) (lf 15638012103) (lf 1612345848116297798)) (node (node (lf 792713258540826760) (lf 117657945423896) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524510351) (lf 53331750395921) (lf 132506990739632)) (node (node (lf 31337759301653) (lf 136353267253326) (lf 31337759301653) (lf 31337759301653)) (lf 12148170901) (lf 14832803989) (lf 8658034801)) (node (lf 103914386186389) (lf 106115557073053) (lf 121510733439131) (lf 3277107)))) (node (node (node (node (lf 4764917767) (lf 3260741) (lf 4764917767) (lf 4764917767)) (lf 86441664369572614550765582) (lf 106115490054320) (lf 6241755165)) (node (node (lf 43432789811215) (lf 3342709) (lf 43432789811215) (lf 43432789811215)) (lf 15637749897) (lf 113263389532298) (lf 13282196226605859799080)) (node (node (lf 12013723795) (lf 105563719991326) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 132505178546321) (lf 7852679221)) (node (lf 972878684850667668) (lf 136902151184565) (lf 53332287348821) (lf 3211529))) (node (node (node (lf 92919001391241) (lf 3260753) (lf 92919001391241) (lf 92919001391241)) (lf 35736342749201) (lf 47834057990151) (lf 6510338127)) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (lf 102266125508746) (lf 15906611405) (lf 199018853187658)) (node (node (lf 117110136316053) (lf 1572928) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 12470512451469814947858) (lf 13872528070710125068344)) (node (lf 87421711769747) (lf 11584834534455803985946) (lf 136904298930391) (lf 3490077))) (node (node (node (lf 10403029131) (lf 3244381) (lf 10403029131) (lf 10403029131)) (lf 1417385) (lf 1035945575462789254) (lf 15101296856)) (node (node (lf 82209907429036952849072140) (lf 113259361976336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992653) (lf 114363102478478) (lf 62129722695761)) (node (node (lf 118207768879251) (lf 113262583201856) (lf 118207768879251) (lf 118207768879251)) (lf 133053390676114) (lf 7852433491) (lf 1711438234930479196)) (node (lf 8043618172539944263826) (lf 4094124061) (lf 9150593986187843141784) (lf 3326245))) (node (node (node (lf 112709673787531) (lf 3309929) (lf 112709673787531) (lf 112709673787531)) (lf 2751782921) (lf 14027399305) (lf 128108608413863)) (node (node (lf 936845489248256136) (lf 131951596797976) (lf 936845489248256136) (lf 936845489248256136)) (lf 96768768688294) (lf 62128917192721) (lf 1990771)) (node (node (lf 48932092846089) (lf 131955757547606) (lf 48932092846089) (lf 48932092846089)) (lf 16443187381) (lf 48934106488855) (lf 8657969217)) (node (lf 121506572181645) (lf 851282596235411612) (lf 120410684874907) (lf 3309881))))) (node (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (lf 990895282651873428) (lf 4228341791) (lf 53332555817037)) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (lf 7046897705) (lf 1663051) (lf 127558852591782)) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 123709085573321) (lf 1666395641519816786)) (node (node (lf 101715094462613) (lf 136354072559706) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 12617996332616565440534) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (lf 10671571094) (lf 178126521466952) (lf 121510733455517)) (node (node (lf 43432789794823) (lf 3449251) (lf 43432789794823) (lf 43432789794823)) (lf 32438747488267) (lf 7315497035) (lf 136904835915945)) (node (node (lf 7748434236364146507923) (lf 126454441230366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524526737) (lf 8855446076609906933904) (lf 136905641320629)) (node (lf 32437673631771) (lf 136901614182553) (lf 66526426882073) (lf 3522833))) (node (node (node (lf 1138699) (lf 3408215) (lf 1138699) (lf 1138699)) (lf 53328528777241) (lf 12027736550504451858438) (lf 6376054863)) (node (node (lf 113810124955783) (lf 3441023) (lf 113810124955783) (lf 113810124955783)) (lf 4094042157) (lf 44535523139655) (lf 925805)) (node (node (lf 1237015) (lf 1884262) (lf 1237015) (lf 1237015)) (lf 8855301943827497320616) (lf 133605361377491) (lf 136905574121656)) (node (lf 120407060603027) (lf 12550824107) (lf 136904298930389) (lf 3473695))) (node (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (lf 56628003282983) (lf 5973352521) (lf 7718363235)) (node (node (lf 114908697059469) (lf 136349106503696) (lf 114908697059469) (lf 114908697059469)) (lf 26941189349391) (lf 62127843434573) (lf 13577380161132188991536)) (node (node (lf 118208171532423) (lf 136352327729216) (lf 118208171532423) (lf 118208171532423)) (lf 4094107701) (lf 14832804051) (lf 1056831)) (node (lf 33537319477275) (lf 4094009373) (lf 50033349713947) (lf 3359023)))) (node (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (lf 1302559) (lf 35737953509409) (lf 51133398294557)) (node (node (lf 918828892453732493) (lf 3457393) (lf 918828892453732493) (lf 918828892453732493)) (lf 11342766217) (lf 5302214667) (lf 66527500755017)) (node (node (lf 5570256915) (lf 123155772080156) (lf 5570256915) (lf 5570256915)) (lf 62125695688745) (lf 123709085573265) (lf 16443662547)) (node (node (lf 119309428007063) (lf 131956831289446) (lf 119309428007063) (lf 119309428007063)) (lf 35737953443865) (lf 118211661586583) (lf 3326211))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (lf 18144022470681) (lf 14228750536) (lf 1008927827197329612)) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (lf 10994520702001000833034) (lf 14027432139) (lf 132506789159081)) (node (node (lf 10182981059645553156114) (lf 1425454) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030849705) (lf 63227757764691) (lf 136355885252788)) (node (lf 32437673615379) (lf 1116994424494424216) (lf 53332287234073) (lf 3211543))) (node (node (node (lf 1812062219) (lf 3211609) (lf 1812062219) (lf 1812062219)) (lf 35736342700049) (lf 127008023060679) (lf 53332555735073)) (node (node (lf 7600770206283894702214) (lf 83572547584016) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7315234829) (lf 12322848423588720623630) (lf 892973)) (node (node (lf 47830836387863) (lf 105565599039546) (lf 47830836387863) (lf 47830836387863)) (lf 63225878454323) (lf 981902380739747986) (lf 1121530463204868280)) (node (lf 120407194820755) (lf 35738222026805) (lf 123709622395033) (lf 3244321))) (node (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005338427527) (lf 99135754527527676485877768) (lf 1892455)) (node (node (lf 97316510998665) (lf 102264782405656) (lf 97316510998665) (lf 97316510998665)) (lf 11142112670088899641358) (lf 53331750412305) (lf 132507057856689)) (node (node (lf 963857191877664902) (lf 126457662455886) (lf 963857191877664902) (lf 963857191877664902)) (lf 7852236853) (lf 16443449557) (lf 1056881)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 12765570287405265141786) (lf 3522863)))) (node (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (lf 86441664234464075638292494) (lf 96718788228421268288176160) (lf 6510321741)) (node (node (lf 17043571204103) (lf 3359091) (lf 17043571204103) (lf 17043571204103)) (lf 15637815465) (lf 113813212455051) (lf 62129453998121)) (node (node (lf 12013707411) (lf 95668115193886) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 132505178579089) (lf 8121131123)) (node (node (lf 119309428007049) (lf 136355548954736) (lf 119309428007049) (lf 119309428007049)) (lf 11511056563710483300376) (lf 118761685827734) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (lf 18144022437905) (lf 43435608825863) (lf 995415378645057692)) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (lf 102816082649227) (lf 14832771277) (lf 1117024664621220008)) (node (node (lf 99516339626131) (lf 131953073193006) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 63227757748243) (lf 66527500640313)) (node (lf 50031738740763) (lf 32439015923739) (lf 136903762043093) (lf 3490073))) (node (node (node (lf 5033385995) (lf 3473755) (lf 5033385995) (lf 5033385995)) (lf 87046201075363972919820304) (lf 127008023044231) (lf 106390194929471083827036192)) (node (node (lf 1187857) (lf 1179664) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 113813078204559) (lf 16108069036)) (node (node (lf 10256524826167014998022) (lf 126456320278586) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 102816485367955) (lf 1744981) (lf 16242131130)) (node (lf 120409073868947) (lf 4094124085) (lf 8265118743802991411352) (lf 3227941))) (node (node (node (lf 9887797121271134789642) (lf 3178857) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1384489) (lf 13490512009) (lf 1612345848116297766)) (node (node (lf 936828446616682632) (lf 119856968712216) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318524477583) (lf 62128917192777) (lf 132506990543024)) (node (node (lf 31338296188951) (lf 119861129461846) (lf 31338296188951) (lf 31338296188951)) (lf 16443154611) (lf 9003002018649834406036) (lf 8658034785)) (node (lf 121506572230805) (lf 864795044787683500) (lf 14832853195) (lf 3309875)))) (node (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (lf 86441664369572064459407374) (lf 12953551032) (lf 105180088500219139439820828)) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (lf 8560118009301034123400) (lf 119860459298954) (lf 136905372803303)) (node (node (lf 14161207443) (lf 113260301500446) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 132506252353681) (lf 8121131093)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 53332287348809) (lf 3326221))) (node (node (node (lf 110511187435657) (lf 3162451) (lf 110511187435657) (lf 110511187435657)) (lf 53328528793617) (lf 56630151012359) (lf 6510338079)) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (lf 1417261) (lf 14832738445) (lf 199018853187626)) (node (node (lf 117110136348821) (lf 1687630) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 120410953392339) (lf 13872528070709319761976)) (node (lf 87421711769739) (lf 11584834533905444192282) (lf 123709622509721) (lf 3522845))) (node (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (lf 1482921) (lf 1646665) (lf 15101296848)) (node (node (lf 82209907429036952849072136) (lf 119856431841296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 114363102445710) (lf 62129722695729)) (node (node (lf 87421443301511) (lf 119859653066816) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 6241853525) (lf 1711438234930479164)) (node (lf 8043618172539944263818) (lf 4362575925) (lf 9150593986187708924056) (lf 3162407))) (node (node (node (lf 95118293049483) (lf 3342697) (lf 95118293049483) (lf 95118293049483)) (lf 7046766631) (lf 15638143177) (lf 127008828350631)) (node (node (lf 936845489248239752) (lf 136349643374616) (lf 936845489248239752) (lf 936845489248239752)) (lf 792729753094504590) (lf 101553901283135817486237712) (lf 64329148555347)) (node (node (lf 84628054144109948558278664) (lf 136353804124246) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12685058197) (lf 47834326425623) (lf 8657838145)) (node (lf 121508719730837) (lf 4362592315) (lf 14698569883) (lf 3359035))))) (node (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (lf 990895282651873420) (lf 4228243487) (lf 6510321755)) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (lf 7046766601) (lf 50033081294923) (lf 127008761233574)) (node (node (lf 3422740499) (lf 113260167282716) (lf 3422740499) (lf 3422740499)) (lf 35737416622125) (lf 132505178595529) (lf 1666395641519816754)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542169) (lf 119311441748167) (lf 3260675))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (lf 10671571086) (lf 1679561) (lf 121510733389981)) (node (node (lf 43433863667727) (lf 3473785) (lf 43433863667727) (lf 43433863667727)) (lf 3959808043) (lf 6241787981) (lf 128108608430249)) (node (node (lf 15944596496403) (lf 131951999451166) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849709) (lf 8855446076609772716176) (lf 136905641074869)) (node (lf 50029859676187) (lf 864792845361676440) (lf 66526963769429) (lf 3178773))) (node (node (node (lf 1812045835) (lf 3424599) (lf 1812045835) (lf 1812045835)) (lf 35736342732817) (lf 118211393167559) (lf 6376054815)) (node (node (lf 113811198697607) (lf 3473791) (lf 113811198697607) (lf 113811198697607)) (lf 3288702989) (lf 44535523139599) (lf 7584194637)) (node (node (lf 17044108140563) (lf 1966192) (lf 17044108140563) (lf 17044108140563)) (lf 8855234388183685070992) (lf 120410953375891) (lf 136905573990584)) (node (lf 102814874558603) (lf 12550758555) (lf 123709622493337) (lf 3490079))) (node (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (lf 56628003266567) (lf 7047094345) (lf 194621209362531)) (node (node (lf 97316511015049) (lf 85772107743256) (lf 97316511015049) (lf 97316511015049)) (lf 25841409253391) (lf 53331750412361) (lf 13577380161132188794928)) (node (node (lf 711652314142883974) (lf 117661569302606) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825639445) (lf 16443416787) (lf 778303)) (node (lf 51129505521691) (lf 106115557187765) (lf 12765570287955625001034) (lf 3408175)))) (node (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (lf 18144022454295) (lf 96716463925156082222497824) (lf 6241869901)) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (lf 15637749927) (lf 6107521035) (lf 66527500754985)) (node (node (lf 5570453523) (lf 126454307012636) (lf 5570453523) (lf 5570453523)) (lf 35737416622097) (lf 132505178595473) (lf 16309313747)) (node (node (lf 101715094446217) (lf 133056342933606) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023593) (lf 118761685926086) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (lf 18144022470673) (lf 1630279) (lf 8265136760400524181660)) (node (node (lf 113809185431691) (lf 3219847) (lf 113809185431691) (lf 113809185431691)) (lf 102816082665643) (lf 14832738507) (lf 1117024664621465768)) (node (node (lf 86321931657363) (lf 102266258800686) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783057) (lf 63228026200147) (lf 2039929)) (node (lf 50029859659795) (lf 1116998273120665752) (lf 66526963769369) (lf 3277079))) (node (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (lf 53328528744465) (lf 127008023109831) (lf 106390194929471084095537232)) (node (node (lf 7600842263877932630150) (lf 85771570872336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11879686315) (lf 12322848423588720590862) (lf 7584194637)) (node (node (lf 47830433718279) (lf 113262180548666) (lf 47830433718279) (lf 47830433718279)) (lf 63225878437907) (lf 1089988771796639890) (lf 1990875)) (node (lf 102815008776331) (lf 35738222026797) (lf 136904298930329) (lf 3326241))) (node (node (node (lf 15944059559947) (lf 3359079) (lf 15944059559947) (lf 15944059559947)) (lf 95668787273862) (lf 14027399367) (lf 57731273482311)) (node (node (lf 114910844559501) (lf 105563317338136) (lf 114910844559501) (lf 114910844559501)) (lf 11142112669538808283150) (lf 62127843434513) (lf 132506789224625)) (node (node (lf 963857191810515078) (lf 131955220676686) (lf 963857191810515078) (lf 963857191810515078)) (lf 12416622771) (lf 14564368533) (lf 1056865)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 121510733439179) (lf 3211569)))) (node (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (lf 86441664369572614550798358) (lf 96718788228421268019740704) (lf 6510321693)) (node (node (lf 43431850270727) (lf 3391859) (lf 43431850270727) (lf 43431850270727)) (lf 12416524425) (lf 120410282221707) (lf 13282160193960348811304)) (node (node (lf 14161191059) (lf 1294366) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 132506252353737) (lf 66528306159701)) (node (lf 828746454143238280) (lf 11511308765289616048152) (lf 118211594469526) (lf 3547567))) (node (node (node (lf 9740205152083657170950) (lf 3490127) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35736342749209) (lf 56630687899719) (lf 6510338139)) (node (node (lf 96217938927759) (lf 3441021) (lf 96217938927759) (lf 96217938927759)) (lf 102266259734699) (lf 15906513101) (lf 7315677259)) (node (node (lf 99516339658901) (lf 136351119769646) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 63228026183699) (lf 13872528070710125199448)) (node (lf 50031738707987) (lf 11584834534455804051498) (lf 119311441764505) (lf 3522841))) (node (node (node (lf 5033517067) (lf 3490139) (lf 5033517067) (lf 5033517067)) (lf 87046201075363972919787536) (lf 963883583378350214) (lf 123709890961617)) (node (node (lf 9346855575561) (lf 102264245534736) (lf 9346855575561) (lf 9346855575561)) (lf 11879686285) (lf 114363102478534) (lf 15906472108)) (node (node (lf 10256777027746147745798) (lf 131953878499386) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 102266662445202) (lf 5973385299) (lf 7852630109)) (node (lf 120409073868939) (lf 33539064438813) (lf 9150593986187843240088) (lf 3260709))) (node (node (node (lf 86321394720907) (lf 3211625) (lf 86321394720907) (lf 86321394720907)) (lf 3288670247) (lf 14564335817) (lf 1612345298024710182)) (node (node (lf 7674638247921714299016) (lf 123155503644696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96218744414351) (lf 53331750363153) (lf 132506722107568)) (node (node (lf 31337759301641) (lf 123159664394326) (lf 31337759301641) (lf 31337759301641)) (lf 12685090997) (lf 1761367) (lf 8658034753)) (node (lf 121508719730843) (lf 864795044787683484) (lf 14832853147) (lf 3326259)))) (node (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (lf 87421577519247) (lf 12953551024) (lf 123709890978005)) (node (node (lf 25840603750411) (lf 3375481) (lf 25840603750411) (lf 25840603750411)) (lf 1400875) (lf 1679437) (lf 132506789404873)) (node (node (lf 12013756563) (lf 117658348077086) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 8265082710607389065360) (lf 8121131061)) (node (lf 972878684850667656) (lf 106115288604825) (lf 66526963769431) (lf 3244303))) (node (node (node (lf 110512261177481) (lf 3277139) (lf 110512261177481) (lf 110512261177481)) (lf 53330676293663) (lf 56630687883271) (lf 6376087639)) (node (node (lf 113810124955787) (lf 3359103) (lf 113810124955787) (lf 113810124955787)) (lf 3288703019) (lf 15906480269) (lf 199018852991018)) (node (node (lf 954848893111279762) (lf 1753174) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030800529) (lf 133605092925651) (lf 136905641238745)) (node (lf 102815008792731) (lf 12685107379) (lf 136903762043081) (lf 3359007))) (node (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (lf 1482925) (lf 5436416071) (lf 15101264080)) (node (node (lf 82209907429036952849055752) (lf 123154966773776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488486540) (lf 113813011087502) (lf 62129722499121)) (node (node (lf 118208171548823) (lf 123158187999296) (lf 118208171548823) (lf 118208171548823)) (lf 3825639475) (lf 5973385237) (lf 1711438234930348092)) (node (lf 8043618171440365453450) (lf 4362575917) (lf 1794139) (lf 3211559))) (node (node (node (lf 112710479093899) (lf 3359083) (lf 112710479093899) (lf 112710479093899)) (lf 3825606697) (lf 14564270217) (lf 127558852821190)) (node (node (lf 1204243) (lf 86871887822876) (lf 1204243) (lf 1204243)) (lf 96768768688270) (lf 123709085573325) (lf 64329148555315)) (node (node (lf 84628054252200188107210772) (lf 123159932829786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443220149) (lf 12617996333166656897094) (lf 3162371)) (node (lf 121508719730829) (lf 4362592303) (lf 990912328639266970) (lf 3391803))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ce46f83131265 0x24c6189831f1261 0x24c4469831111b1 0x24c623b842c91a7) (w 0x265e26f846f09b5 0xbaa4ccc42f0b1d 0x2304437499b8132 0x1efe46087be90df)) (q (w 0x16bc47c499d900e 0x26864608806933f 0x136a4d1c99d0829 0x20424d2c0bb0a06) (w 0x267c4c348118f2e 0x2294451499f9322 0x105a405c80b134f 0x152400549a9863e))) (q (q (w 0x26b62e0842c9357 0x24b23f2c8c10fc9 0x18f432a49af87fe 0x1a2c39b49b1847e) (w 0x26d6012800a9367 0x1efc42f49b78236 0x1e6445f87689373 0x1e44451873a9377)) (q (w 0x26fe460885e937b 0x217c4e0c8c1117d 0x271632a89c38ed2 0x21ca3fec8c10ff9) (w 0x271e33b88738f26 0x1da44e0c9c1113d 0xa3c35a49b39366 0x272e01284dc9393)))) (q (q (q (w 0x13744e6c4ad1261 0x27464608886939f 0x142421649d3917e 0x125421645098a06) (w 0x275e3cb87c893ab 0x22443d1c8690f45 0x276e3f2888693b3 0x27764c186091221)) (q (w 0x232a4efc8c90ed1 0x1f263e487690f2e 0x27863f4888f0f89 0x278e27d824f0ca9) (w 0x8624f2c3fd1271 0x273c26f49e7836a 0x27a615382ea939f 0x237a4f5c9151232))) (q (q (w 0x1ba24f6c23f0476 0x105c32a89ef8e6a 0x27c6403885f110e 0x27ce4ba844f1301) (w 0x1fc24fac50d09b9 0xd4c3e887f1915a 0x125426b49f784b2 0xf4c20849f98a02)) (q (w 0x27f61bd872c93f7 0x1dac38f83d50eb9 0xc3434986e493ff 0x8601080429403) (w 0x280e23784770b29 0xd5a502c9e10431 0x1ff44034a0786de 0x1e243eb82589413))))) (q (q (q (q (w 0x282e2b189cc8faf 0x109442d889d1031 0x206c212461d8c3a 0xe6413047898f12) (w 0x206e1cf83231033 0x197a42dc5cf0341 0xad40054a0d8b9a 0x22cc45a8860941f)) (q (w 0x284e285865e9423 0x8a21cbc7f9072d 0x57c49f4a1582be 0x28660648226942f) (w 0x24f250dc0bd0015 0x24b250ec92d0192 0xe7c1304a1b9436 0x105250fc3f107e6))) (q (q (w 0x21a44334a2187fa 0x20d2512c80f1447 0x145c32f4835911e 0x20de4348836944f) (w 0x26e43294a298fd6 0x22cc45a88089373 0x2a516c4151457 0x2a517c1c50392)) (q (w 0x213a518c1c3038e 0x28d642f8a339182 0x1ffa51bc7951001 0x28ee3e08a39916a) (w 0x22c251bca3710ad 0x6f40054a3d9466 0xfea520c1bb147f 0x290e20e842105aa)))) (q (q (q (w 0x1f6c212878f103d 0x291e282842c948b 0x291a524c44f09ad 0x23143b44a4b8c42) (w 0x29361cf8818918b 0x163a4d6c5b71359 0x1e4c3f44a4f8a8a 0x294605f800a8fd3)) (q (w 0x76a529c2ed1259 0x10b20edc1dd0012 0x18fc4a041dd89fe 0x77252bc93f14ab) (w 0x196c32e85cd0b8e 0x296e0e8800a94b3 0x202c39d4a5d839a 0x250c31b894094bf))) (q (q (w 0x211e452884694c3 0x1fb2421c8c11085 0xc8c20f47ed8f2e 0x24fc2cf894a94c7) (w 0x210c42f4a659286 0x29a645a88b294cf 0x1d1a3e3c7950f8d 0x219c3294a6b8b86)) (q (w 0xca413047958f2a 0x29be1f48a6d87ce 0xb5449c8a6d1259 0x89a536c421083a) (w 0x29ce0e78a71817e 0x98253ac3e91499 0x29d449c4a778646 0x29ee0e7800a94f3)))))) (q (q (q (q (q (w 0x29f649e8a730015 0x1f6a53fc8150849 0x207c3c7c2590f1e 0x89a1b3c42506ce) (w 0x56411247db817a 0x2c541c1cb1503 0x29de1948a76950b 0x2a3e9c7d304b1)) (q (w 0x24e2543c1cf0396 0x289420a4a85950a 0x2a2e05e822a9513 0xffc50e4a8d839e) (w 0x3241154a8f9276 0x2a4e198841a9523 0x89254ac0670015 0x23044174a97839a))) (q (q (w 0x133c54dc85f1533 0x2a7e45a8850953b 0x1dac4b24845908a 0x113c26e4aa18ee2) (w 0x216e1d1885a9547 0x1dac4ca8331126d 0x20d43e24aa58eda 0x1dbc3b5898a954f)) (q (w 0x24a429889209553 0x2ab619b841e9557 0xdf42b981fd0285 0x135c03280ca8287) (w 0x12bc21640cb89ba 0x13fc557c65d09ae 0x50e08881429563 0x245648a8405125d)))) (q (q (q (w 0x245420384031231 0x10544d088be922b 0x26861f0892f8ed2 0x2aae3a987511555) (w 0xbfa559c6270405 0x1aca55ac0c1056a 0x2ade37a86f308f2 0x86a464c8691191)) (q (w 0x11f437b47c98f92 0x1e4c4464ab988ee 0x2434308897e9577 0x10a42158526957b) (w 0x2b0631c8942957f 0x137243fc8c110fd 0xa9c1dd4ac388a6 0x9741d54ac587b6))) (q (q (w 0x97c1d643ab875e 0xc3c20b43af84b6 0x22664528898958f 0x2252564c4ad0939) (w 0x1b0c37948959182 0x1bcc25b86d69183 0x2b3614c8acb8dee 0x12dc567c6b30ded)) (q (w 0x57c1124ad1884e 0x96c12f83a895a7 0x2b06560893e95ab 0x104a56bc2910685) (w 0x18f448b4ad99456 0x3145284adb9286 0x2b7e1bb83fa95bb 0x22da570c89f0e79))))) (q (q (q (q (w 0x1e46451875f0f22 0x2a451c63b1279 0x2b960b28ae382c6 0x296a573c4e109b9) (w 0x29a44504ae982ca 0x89c0b28a8695d7 0xb3c1304aed8452 0x2bc6456877e95df)) (q (w 0x2bce12c80030fa2 0x24aa57ac2a10552 0x22d444b4af78e2a 0x2be618286f4912f) (w 0xa57dc2a705dd 0x116a3bfc7810efe 0x240b5478188de 0x26f445b4afd800a))) (q (q (w 0x2bfe5348888937b 0x1c22580c02d09b9 0x1e0426d4b038e2a 0xb3c15d478189be) (w 0x2c1e45a87e6960b 0x2c1418047ff8ffe 0x28241dd4b098606 0xcf41fd841a9617)) (q (w 0x24da586c25b04ba 0x250a587c959054e 0x141c21648a39146 0x2c4e08c800a9623) (w 0x22c23cbc7971005 0x31411448038ffa 0x2c5e345873c962b 0x2032417c9d1105d)))) (q (q (q (w 0x2a3c9c88d0f26 0x223c441488d8186 0xb4416a82fe9107 0x274614482fe911f) (w 0x220258cc2a70d7d 0x159c2a74b1b916a 0x2c7e28384dc963b 0x2a590c37506b1)) (q (w 0xeda591c15d02b2 0x276c1754b258f2e 0x2206583888093b7 0x20f2451cadd1145) (w 0x20a241ec815115a 0x187c5254829915a 0x2c1e32d865f1497 0x3f2593c50b0cb1))) (q (q (w 0x1d8c4d44b2988fe 0xc3c47049a98ece 0xb841888935926a 0x24d646989349657) (w 0x8aa596c6c50ec1 0x10b2597c0c50056 0x165c2c884470b66 0x16e422385949663)) (q (w 0x2cd636286e69667 0x137a438c8a510e1 0x188421648a5889e 0x2ce61ed8904966f) (w 0x2cee015802f0b2d 0x135a59ec56b0859 0x97c1a44b3f888e 0x1bd414a86b29683))))))) (q (q (q (q (q (q (w 0x16e42164b438de2 0x165a5a3c5b3168b 0x142c37a4b4988a2 0x2d362e5842c9697) (w 0x10b257cc6c315f1 0xdec3954b4f8aca 0x2cda5a8c7430e96 0x169439d4b538c3e)) (q (w 0xe14344874a96ab 0x1d1c14c86b096af 0xa543a54b598e86 0x2d7644186be96b7) (w 0x137a0eec50503b9 0x142c26b4b5f8192 0x141427f8b4e96c3 0x2d96320894096c7))) (q (q (w 0x2d9e2108377083d 0x2da612e825f068e 0x1d825b2cb651279 0x20523ccc7991162) (w 0x2056212800315e2 0x4a409380350062 0x2bc6120817f0302 0x281c1ab83710839)) (q (w 0x1cb61bf872c86af 0x8025b5c29104c1 0xeb203ec07d07e6 0x2db620f841d0522) (w 0x89a5b7c5170859 0x12d432d4b718156 0x10ac2ec8b738cbe 0x4641144b75884e)))) (q (q (q (w 0x10b25bcc22716ef 0x191449f4b7b8a32 0x291412c4b7d927a 0x108416a841c948b) (w 0x197423b865a96ff 0xfe01f842c9703 0x19425c1c47108ad 0x10ac3194a899512)) (q (w 0x13ec32a46318c62 0x2e1605f82288c67 0x2a5c3c8691121 0x1d1a5c4c061004e) (w 0x23525c5c7430532 0x2e3e4968b8d8132 0x85a5c8c32f05fd 0x1f025c9c647029a))) (q (q (w 0x144c32e4b95916a 0x1da44e0873a972f 0x19425ccc7151383 0x2a7c46149c39386) (w 0x2e763b485e71737 0x2e7e31b876f0c0e 0x2e8601983930301 0x122e243848b1029)) (q (w 0x2e8e23c846f0d09 0x9825d2c5bb0b21 0xf842094ba785ba 0x297c2094ba98ee2) (w 0x12ec36b4a5f8eee 0x1b041da870a9757 0x179c3cc884e975b 0x213e19e86f28f33))))) (q (q (q (q (w 0x13ac2668a9b0c9d 0x2ec636286ba975f 0x11d601184750085 0x1a7437b4297852e) (w 0x160c53386549767 0x6d4202821694cf 0x21465ca8850976b 0x2e560da85eb176a)) (q (w 0x2ede299852b1029 0x2ee62e685c70859 0x2eee18286890ded 0x2ef61c884170e7a) (w 0x2dba5a6c5c51699 0x69c2f54b6f8a22 0xb645d54bbf8912 0x9825e0c6f70de2))) (q (q (w 0x9b4135800b0562 0x10140d282169787 0x233411788e6978b 0x3e400f8042978f) (w 0x113c2cb4bc981fa 0x2f3630385ea9797 0x136a4e8c9d10605 0x24ea5e7c06900c2)) (q (w 0x28d43284bd1847e 0x219a5eac5e917a7 0x7041134867970e 0x1a1c147826e970f) (w 0x2ac1104bd78cfe 0x2f6e27586e297b3 0x10825eec4e70ca9 0x23244244bdf8676)))) (q (q (q (w 0x230c3b448c98ed2 0x2f8e30b89c297c3 0x10725f2c6071385 0x22d44614be787d6) (w 0x1d6c459c7691166 0x207e40f8424916b 0x1d82461c8b10eb9 0x26fc3274be99456)) (q (w 0x21a442448bf917e 0x26fe3cb88ca9093 0x16425f5c769077a 0x135a5f6c58f005a) (w 0x137a5f7c4db0052 0xf6c1dc4bf1804a 0x2fd62cc874a97e7 0x2fde5f684590b1d))) (q (q (w 0x2fe626b8bef08b5 0x19625fdc5bb16b1 0x28d43294bfd8b76 0x274e4e9876897ff) (w 0x1a94340828b0e95 0x1a0401784569803 0x114c3434c038cfe 0x19fc4e48686980b)) (q (w 0x301e34e87429393 0xef2604c85f0ca5 0x1c4c3af4c0b836a 0x303e0da85ea981b) (w 0x1a6a40ec81d0849 0x9f6339867704fa 0x1da2608c5bb17ed 0x2a6c32948bf917e)))))) (q (q (q (q (q (w 0x305604d8c13899a 0x14cc60bc52b0915 0x20f641e84249833 0x215a54eca9d0ca9) (w 0x26fc3b4485790d2 0x138437449bf8772 0x1da45cd85e89837 0x19742b5865e9737)) (q (w 0x307e08d800a983b 0x1bc2610c44f0b1d 0x2a7c2f34c238d3a 0x309e04d8218984b) (w 0x82614c42f099d 0x2a945504021851a 0x24d62048934954b 0x26c2396c5710e59))) (q (q (w 0x228c56d49b18efa 0x2ed63218bb49147 0x278a5e6c6371799 0x1dcc50049e38ef2) (w 0x27ee1fe89fa9403 0x2eba319c7790c65 0x24544f54baf8ef2 0x27ae31c8a66922b)) (q (w 0x2f92533c77d1511 0x18dc5ea4a898c6e 0x2ac62138ab097ab 0x27c24d0c7711341) (w 0x1e2c00149f18eee 0x1e363c680028f17 0xa3c1c7830005 0x1e1c00147858f0a)))) (q (q (q (w 0x1e1e3e882588007 0x9623e8c7d504b1 0x205c21242598fb2 0x11b6413846c884b) (w 0x1da23eac8cb0ed1 0x21a43da4769918e 0x1eee43487ba8f6b 0x1e92236c86908d9)) (q (w 0x204c3db47a59026 0x1ef640987bc8f6f 0x1f723ecc8ad1041 0x22b43f047dd915a) (w 0x1e0e45787828fc3 0x10923e9c8af0fa5 0x22743c24425915e 0x1f4644e87d08f0b))) (q (q (w 0x21e2409c8851075 0x22140014817910a 0x1eae42e87aa8007 0x20723c5c85d0f15) (w 0x20143ce481d90ba 0x1f3e40287ce8f3b 0x1fda3f1c8050fc5 0x20143c647f7900a)) (q (w 0x20163b889fa8f1b 0x2eba410c4031589 0x190c5ca48278c76 0x21763b78a889077) (w 0x1342434c4af0cb1 0x20d42f685850426 0x23143b48a9f108e 0x2a7c418487997c2))))) (q (q (q (q (w 0xb6412d8ace910b 0x22b65a1889d8dae 0x1162457c1ab17e5 0xf4420948c78052) (w 0x27ee2328a449197 0x1a3e346868f1489 0x1b9a544c9bb100d 0xcf41304ac593a6)) (q (w 0x124c5fc4acf866e 0xfac0df8204972b 0x2f965538218975f 0x2fce04781a3044d) (w 0x19424e4c2b8bd6 0x30be26e84d7185b 0x1bc437b82d90dad 0x54c0a8878c9863))) (q (q (w 0x1e3a61ac21b1867 0x28f42f54c3787be 0xf6c30881ab0ec2 0x30ee3918c069873) (w 0x6f411380590405 0x30fe1f9841e987b 0x10525dfc611177d 0x4742a64be997d2)) (q (w 0x4441be81409883 0x310e1128203040e 0x1e3a622c62b172d 0x2bfc3ae4c478506) (w 0x312e1218ba89893 0x1332626c431176d 0x2f9604d84ef17ca 0x2fa2627c69d1781)))) (q (q (q (w 0x1bc437b86c3060a 0x1b145624be98d3a 0x314616a8342958b 0x30ea02bc0570921) (w 0x1f1c10b4c538b8a 0xf2c20f4c5593be 0x133a62cc30518af 0x122a21ec097087a)) (q (w 0x22142f345378a6e 0x3176408841298b7 0x160262fca3d0bd1 0x1d7a630c5e9108a) (w 0xe841304c639162 0x2a242094c658736 0x1d8436186f498cf 0x317c3af4c69860a))) (q (q (w 0x1d6a62fc3db0356 0x29a42f387050d6e 0x22bc38085e88d6f 0x28b43af47018ebe) (w 0x28b638a861107c2 0x2a635c1450b29 0x31be0588c6d8156 0x122a3c8c7910e75)) (q (w 0x31ce21d8c718862 0x21f263ac7130e09 0x21dc34b4c778f1a 0x2c411448778fa6) (w 0x108418280dc98f3 0x2e4a0bbc38502ee 0x184462f4c7b846a 0x31f61f8826098bf)))))))) (q (q (q (q (q (q (q (w 0x291263fc33b05aa 0x1ba2640c6d10d9e 0xe143988421060a 0x107416a83469907) (w 0x320c39e4c858842 0x227c39b8887113e 0x321e1e5841c9907 0x107a52eca5d0bfd)) (q (w 0x1b8a644c33707d2 0x1b143714c8b93a6 0x323e1bb8260991b 0x20963c688250885) (w 0x1642648c69d1805 0x6ac3804c938a52 0x18442f447018c22 0x44c0a04c95834e))) (q (q (w 0x2bc20a0c20b040e 0xa42cb4c978f6e 0x20f641e853a9933 0x193a5cec4891739) (w 0x13ac45f4c9b9446 0x32761428696917f 0x88a64fc15f0b21 0x8a2650c1a3011e)) (q (w 0x1d6a463c595118e 0x6ec0054ca38d8a 0x10bc294858e994b 0x4742a84ca78bce) (w 0x19fa654c5950b1e 0xd0420f4cab8d3e 0x32be226867e995b 0x32c6239846f0de1)))) (q (q (q (w 0x132a659c3410ded 0x1e3265ac4a70946 0x133c26580510026 0x32e6258849a996f) (w 0x327639b8c9d0e75 0x2a65dc11d0015 0x43c29c4cbd838a 0x1aea65fc7070e0a)) (q (w 0x21f2660c4ab0946 0x2844328487d8f1e 0xa241374cc38ebe 0x331e38a8ca2998b) (w 0x1a02664ca4d0839 0x1652665c68708e6 0x26e410b4ccd88aa 0x333e14582609373))) (q (q (w 0x2a668c807082d 0x1972669c16102b6 0x2a245104cd596de 0xbc1374cd787a6) (w 0x336e21c857e99b3 0x104266ec7330ebd 0x1c74640838f063a 0x337e3b0875f0e3e)) (q (w 0x10740cf81430341 0x33542d9865a8287 0x10a42378ca899c3 0x10a42268ca899c7) (w 0x109c34f8c3099cb 0x33a60a28c9299cf 0x2a553caa70999 0x9465d4ceb82ca))))) (q (q (q (q (w 0x189c312842c99db 0x33c61a0842099df 0x1d7c1c287130e89 0x21844088a690826) (w 0x2fa4270865310d6 0x33ce0b2859497d3 0x277a5f4c69d17d1 0x1d5c35d47958f2a)) (q (w 0x33de2c385fe99eb 0xf6c3298a110ec1 0x23c1134a118c2e 0x1a0466c867e99f3) (w 0x33ee2cc874699b3 0x164267ec12306b1 0x23c6144cff95c6 0x3362614c22b0b2a))) (q (q (w 0x5442c24d019802 0x1aa42164d038a6a 0x16fc2da842c9a0b 0x3426351867e9a0f) (w 0x300a351c6a3195d 0x10b2657c67f08e2 0x10822e8c5d10b92 0x15c45a84d0b8746)) (q (w 0x15ac25a89309a1b 0x10a43548b509263 0x34461d282609a1f 0x86a689c3a30e95) (w 0x104a0bcc0dd02f2 0xf4c5104d1587a6 0x131467a8cbe9a2f 0x2d42262c27d0872)))) (q (q (q (w 0xab267ac42908f2 0x1c123f0c7870fc2 0x1caa68cc8c51132 0x14da358c6b104ba) (w 0xf4c533452f8a5e 0x28d651a85ea8a6f 0x336a68dc4e10ded 0x1bd2464c8c90a62)) (q (w 0x2b643af4cdb89c2 0x2fa61e98be895b3 0x31f268ec47719cd 0x13ac6464d1f87e6) (w 0x348e1f4841a9a43 0x89a380c3db0e01 0x113c33f4d258172 0x135c2388bf89a4f))) (q (q (w 0xb541bf82609a53 0x19943394d2b852a 0x34be39387469a5b 0xc8619087d30fdd) (w 0x1fbe22889cb0b29 0x2a4e5c5670859 0x1d22698c0b5015e 0x89a3a4c713070a)) (q (w 0x219c3734a3f947e 0x2b760ac8adc9a67 0x16042bf801b0885 0x10a42238ca88887) (w 0x34de03184da9a6b 0x1d7a69cc1330249 0x208c2204d3b8e2a 0x34f633a8425003a)))))) (q (q (q (q (q (w 0x18ba69fc4251045 0xc743c7462f8852 0xd7c4fb4d41862e 0x351621786729a87) (w 0x1a126a3c4af1679 0x12c43784d498d12 0x140434e8a491a97 0x2c462808b109a9b)) (q (w 0x10b428386a91861 0x35462838b3e9a9f 0x281a6a9c5490b21 0xa4437b4d558236) (w 0x292461684dc9aaf 0x10ac2e94c2d889e 0x1a41134d59884e 0x22726aec4df1ab7))) (q (q (w 0x352c618489d8962 0x227644e8b429a97 0x2d3a6afc48509bd 0x1fcc1a84d61895e) (w 0x206619a88189ac7 0x30c26b2c59f0ca9 0x124c3398d678d12 0x35a626e84db085e)) (q (w 0x33626b5c45309bd 0xaac3604d6d8d3a 0x35c62b185509adf 0x113c2ca811d1841) (w 0x48408c8bca9ae7 0x19fc23e89c89aeb 0x35e61bd82609aef 0xe9635283a50e95)))) (q (q (q (w 0x105a684c4491a11 0x201c32a873d0dc2 0x23144dd8a23134e 0x219c3744d7b93be) (w 0x35fe29885809afb 0x2a6c0c5310afd 0x1c5452f4d838932 0x179c422858494bf)) (q (w 0x28de51b83ba908b 0x10b26c2c471185d 0x1e5c1dd4d878ae2 0x10b425d86f09b13) (w 0x363627f8b4c9b17 0x1d2a6c7c74f16a1 0xf9c1304d918742 0x36562b6872a9b27))) (q (q (w 0x34cc3194d978e8a 0xcd41304d3389f6 0x9246614d998676 0x2f3c5894d9b8c2e) (w 0x1d9438a87909627 0x367605c82288f23 0x367e38f871d1901 0x1d9434983930e79)) (q (w 0x368e0d585e89b43 0x32ea6d2c3e918c9 0x89c48b4cbb8056 0xc044964da78462) (w 0x15162a289489b53 0xd9a29bc6070a6d 0x9fc16384a90abe 0x3292163c1ef03da))))) (q (q (q (q (w 0x185c533436780c2 0xe444a544a987c2 0x16bc0af88ea8abf 0x36ae325894b14ca) (w 0x12726d6c32f0601 0x1d82281c4df0a06 0x1a4c6404daf87b6 0x1e4c59a4db18d22)) (q (w 0xfbc1f682608f27 0x6b40d8878c9b67 0xe241ee84129b6b 0x104c1b4875e9b6f) (w 0x2c2c68b4db987ba 0x10b26ddc3d31617 0x104a6dec62b0c52 0x9626dfc3cd070e))) (q (q (w 0x1d2a6e0c3070616 0xa5e23a82970536 0xa6e31583e11201 0x33126e1c4ed11a9) (w 0x2f52662c02705ea 0x2cc1804bd58c12 0x371e19982fe9b8b 0x28d60da8a350c9d)) (q (w 0xbfa6e4c0bb1259 0x2b942cb4dcb864e 0x7340ac822a9b9b 0x37460ae82289b9f) (w 0x15326e9c0c109bd 0x9c41814dd58ac6 0x9ac1304dd793a2 0x376e30889009bb3)))) (q (q (q (w 0x23526eec02f0605 0x15ac59b4ddf863e 0x378615d82fa966f 0x1a026f1c3330601) (w 0x6fc1134de584d6 0x37a606484dc9bcf 0x176a620c5631881 0x10822ebc5d70852)) (q (w 0x37ae19d85db873e 0x347c20e8819083d 0x10726f6cdeb1033 0x37c61f88def8732) (w 0x2ee261fc335187d 0x70c1024df3988a 0x37de1f8841c9beb 0x37e6200877d13bd))) (q (q (w 0x3d407c829308e9 0x37d609a8df49bf7 0x16526fec28f04e1 0xbea6ffc2290052) (w 0xfa46c94e0184d6 0x287405b8dc29b27 0x2e449e4dc3925a 0x380e27d84eb11aa)) (q (w 0x80c10282db0111 0x381e0d588209c0b 0x15ac68e8c4f0bb1 0x251c27788d49c13) (w 0x197470480b71c17 0x10e427089450cbe 0x56426884cd127e 0x286c244864102c6))))))) (q (q (q (q (q (q (w 0x24b40478025143a 0x69c32182189c13 0x383e224842c9c1b 0x23fa708c0610015) (w 0x200c5964e138492 0x31d2401c3db1042 0x34343a14e159132 0x2d443588b589a1b)) (q (w 0x385e28384d68d63 0x165270cc7d11055 0xbaa70dc58f1976 0xa9c4ed4e1d8fda) (w 0x9470849db966a 0x387e6b885949c23 0x1372710c02b1611 0x388e5af8ac99592))) (q (q (w 0x1652712c0671611 0x2d7c505c4dd1416 0x1d72713c4511692 0x2ba41134e298d9a) (w 0x58c54b4ae98452 0x38b623884589c57 0x2bca717c5970b22 0xc6412c4e318582)) (q (w 0xc7c3c98d168633 0x126e24d85fe8f27 0x389e06481651c4d 0x8a26aec0bf1ab9) (w 0x158c2ca4e3382ca 0x26a271ac4511692 0x220435f49a9849a 0x38de0b182249103)))) (q (q (q (w 0x23ca451ce2b1145 0x113c3434e3995c6 0x38f60e882269c77 0x2f5a71fc44d0859) (w 0x228c5604e41889e 0x38ac5748adb14c2 0x228e56d8a611582 0x2986133826515e5)) (q (w 0x1102560c31311ad 0x12d429344419a7e 0x2ba63a9893895b7 0xba2384c8970e11) (w 0x282c5e54d3f8fda 0x273a505c44f114a 0x348a721c5630b0e 0xa47164d23866e))) (q (q (w 0x1a1a716c5970b22 0x1642722c0270052 0x1d72723c5410ad6 0x112c58f4aeb95d6) (w 0x30c423984dc8897 0x1a743404b1f8a0e 0x392e31481dc9c93 0x892726c65b0cbe)) (q (w 0x31456141138226 0x39466a3865c9c9f 0x19724dec9bd198d 0x228c32d8e539b1a) (w 0x395e239845a9cab 0x2bca72cc47108b5 0x1c1a037c06f00e2 0x1aa437840718cca))))) (q (q (q (q (w 0x27405388d09cb7 0x247404c88da9cbb 0x13bc3744e5d9cba 0x39864d7893a9cbf) (w 0x1f22731c407122d 0x27b448b4e65814e 0x6fc11249ed9276 0x24740d289069ccf)) (q (w 0x185c3284e69929e 0x39b618889469cd7 0x24b2737c76d0dc5 0x1de45ed4e719cc6) (w 0x2c9659287d497b7 0x2ffc2f54e7387a6 0x2ffe3b387650c12 0x20d437486710995))) (q (q (w 0x19c63b387651576 0x101453c8a631499 0x89c0ae8a1a9ceb 0x8a273bc2e1044a) (w 0x39ee0ae8e798186 0x2a0252dce7714b6 0x39fe52d8e7d839a 0x24b2740ce75122e)) (q (w 0x251a741ca790806 0x3a1627084ef0dea 0x1d9c2f588850999 0x23c16e8e850912) (w 0x18440d582d105fe 0x29e44808a1d11aa 0xbfc05b82e107e6 0x250420f8e8305a2)))) (q (q (q (w 0x3a0c73a8e81122e 0xe7c1cc8261083e 0xbfc5c482fa9ceb 0x3a0620289389713) (w 0x2934741c3231259 0x206c73a4e858806 0xf243a883589037 0x199433886749d0f)) (q (w 0x13bc244886f0d16 0x24f445888b9128a 0x3143088cc71c8a 0x1d4411489490cd6) (w 0x24040ae83050eca 0x74c0df8a871282 0x251c46a8a831d0e 0x252c1678c89066a))) (q (q (w 0x24e440d8e71149a 0xe6473a84191d0a 0x3a0448b46718746 0x21be20089169037) (w 0x15942a848b99276 0x20bc2664e758be6 0x3a062778489166a 0x2bae3b28aeb0e71)) (q (w 0x3a02742c3271711 0x2baa740c7670eca 0x22e2575c6c50d16 0x19c449d4e898ce2) (w 0x5640e5822a8ce3 0x3a3605e888c9d17 0xbec18082b11119 0x1224609488d864e)))))) (q (q (q (q (q (w 0x304e3b3876509da 0xbea747cccb08ad 0xc0a748c2910516 0x304c5474e259c4a) (w 0x14c46124e93811e 0x1d4c4a048319062 0x3a561128e88984b 0x5740ac8a1b044d)) (q (w 0x19c41ff8e891d2a 0xa4414582f89d2b 0x24e473d8a8685f3 0x19c41fe8e89135e) (w 0x13ec4b746719d2a 0x1d945ea49af89da 0x244c2d788e69d2b 0x26142d788f49d2f))) (q (q (w 0x3a6e5b786f69d33 0x2a7274ec03300dd 0x2a763b3876509da 0x240274fc9e51275) (w 0xb4420f4ea18c12 0x16642178a9c9d47 0x16ec4a185910b2e 0x48448085910482)) (q (w 0x287446a822506ce 0x58c17f808f016e 0xbfa54ec2e1000e 0x19c44758a9d1d1a) (w 0xe6c1d082610646 0x9841918ea31d3e 0x2a7674f839b0742 0x2a7449684031271)))) (q (q (q (w 0x36843488d9e953b 0x22a437386e90e76 0x2bc43d987b51576 0x1d942cc8b47093e) (w 0x251c18281451296 0x1ed621486348f67 0x196c5b9865f0a42 0x24f427789010f66)) (q (w 0x21aa3d9c8d5128e 0x2ffc4f18487192e 0x13bc3d989430b5e 0x1d9c13888a5127a) (w 0x9044a381451296 0xcbc181890111aa 0xbe417f89410662 0x11403381d100d2))) (q (q (w 0x5940d18a410016 0xe14114822702c6 0x2a7433888eb1d3e 0x1ba17cc403125a) (w 0x36c06e8da10062 0x20e441987a5134e 0x16442178599099e 0xcc44a384ef1b9a)) (q (w 0xd741bb841f060a 0x2a744a58e9f0ece 0x3fc50e80bd011e 0xd9c48082410242) (w 0x30c50d8163044a 0x2dc46a867111d6 0x121e201892d05f2 0xeb419483fb083d))))) (q (q (q (q (w 0x58c1128367090e 0x3a7c17c80c31436 0x24b454e8671075e 0xa2c13842f98806) (w 0xbfc17d80c306cf 0xc6640e8318890f 0x199e3c7886d0ccd 0x1332265c4890995)) (q (w 0x6ec71b47b38912 0x197425c820a90db 0x19c15d48a98c56 0xbe617c8938953b) (w 0x72c71b4af195da 0x2ffc7468af097ff 0xa2c1804af185f2 0x3736061822a992f))) (q (q (w 0x2bb271bcae30455 0x3a1a576cbff1d1a 0x10b2751c3c906de 0x19ec3a14ea58a82) (w 0x2bc65788e609d4f 0x8aa754c7510aa1 0x3aa2755c1650052 0x3aa62cb85950ac6)) (q (w 0x2ffc0b282290052 0x3a1c5438ead8ea6 0xe6c5ff841f059e 0x2bc417c8c6507d2) (w 0x1d9c62d84d09d5f 0x3ac63a8894898b7 0x3ace30386171215 0x238a75ac71512e1)))) (q (q (q (w 0x18443c848e38e2a 0x3ab675682f88f23 0x3ade32d8b730c69 0x24044a587911291) (w 0x196c5d5884e8f23 0x1c545758943128e 0x252c4a489451b56 0xa2c34087910b32)) (q (w 0xddc1f583ad0532 0xebc57883850796 0x1d4433586711d5e 0x73c11287531282) (w 0xbe45ff8ead0016 0x73c11380631d46 0xbe45ff8ead0016 0x97c15c83c895d7))) (q (q (w 0x1d9c6304af186de 0x1694308853118c3 0x23ac480894b1292 0x74c0df89410ea2) (w 0x39841cd8af10346 0x19c457e8145127e 0x26dc1e44af195d6 0xa4457749b7844e)) (q (w 0x1a2460d865e95df 0x21543a189431576 0x31842f485990b42 0x214a60dc7670eca) (w 0x17a460d86651c2a 0x18443438531128a 0xac3a8866b1292 0x6fc5438901005a))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c4a089b70346 0x98464482cf128e 0x107c1828291075a 0x39843b38af111d6) (w 0x19c457e8145127e 0x46c743485395d6 0x10e44a24af18792 0x251421c8c5a9837)) (q (w 0x1a1c24485310c22 0x24f43a8866b1292 0x2c5404780270052 0x2bac49f88530452) (w 0x25040df8901150e 0x316e1e18e7103a6 0xf2c1c287510f21 0x31944a585a507d6))) (q (q (w 0x316c112885307d2 0x24fc33888eb1cc2 0x1e466128e7115d6 0x2bd2429cd931cc1) (w 0x1af4382843f0e36 0x210c43f88950b0a 0x2cb429886651162 0x25244a286110d8a)) (q (w 0x1d9c3b2892d1202 0xcf414a89470d02 0xf2c1f5885304ea 0x108420e866b198a) (w 0x1e4473081450ea2 0x24fc07f87531282 0x894738800b17fe 0x10ec62648959ce2)))) (q (q (q (w 0x22541138e7095eb 0x31361128e70912b 0x39c46268025044d 0x316e3a2894a989b) (w 0x251c46a8e811279 0xcec11380bf011e 0x10841828853067a 0x1d4c4a08e610f22)) (q (w 0x10747388c4d112a 0x2352429c7911cc2 0xf0c4294895813a 0xf0e7308791083a) (w 0xc0a3c8c3e70839 0x39ec4754853878e 0x3a245364c4d8786 0xf0c17083b111d6))) (q (q (w 0x31366268c619172 0x89a70ac0bd1509 0xf0c70a8e61950e 0x318462688eb0762) (w 0xf9c1aa83c8989b 0xbcc191832904c2 0x38561e08e9098c3 0x222609c2491825)) (q (w 0x8041028e71897a 0x3a2674682269d03 0xac4294ea38786 0x3a341e18a870452) (w 0x1082751cea30786 0x89a667c3e7199e 0x2502756cea30396 0x3822749c24f1d26))))) (q (q (q (q (w 0x25044a484891062 0x3a4c418c943127e 0x2ffc62682e10ece 0x3ab405b88d5151e) (w 0x8943a887530786 0x2502704cea30396 0x12e432e89430c0e 0x382430082031c0a)) (q (w 0x243a982250222 0x3ab405b8ea30396 0x109c3da4e098786 0x184460988308f6b) (w 0x1d4c3a882251282 0xb843b38e091202 0x23c7518bff0396 0x3ab405b88d5151e))) (q (q (w 0xbcc20f48318786 0x2af67598abc951f 0xbea609c7b51701 0x26dc1f48c61199e) (w 0x20c41e18ead0012 0x26de75181cb044a 0x20c44db83c1151d 0x1082418c3c31d5a)) (q (w 0x36c46be49b78742 0x366c69989e30e3a 0x29b2547c24109f6 0x22e41e182e10762) (w 0x16bc6994ccf9062 0x166430089bc9c13 0x1c543b2865f0cba 0x18042cc865a937b)))) (q (q (q (w 0x29a44d38cc70e76 0x138437388891116 0x1c547048943137a 0x1d943a889490d8a) (w 0x252c1c28c4d0ece 0xcbc46a83050736 0xf0c45c8331128e 0xcbc46a82351062)) (q (w 0x22e46678c4d0786 0x22e41f3841f1062 0x38546c948899062 0x20c445c83c3083e) (w 0xf0c17083b114da 0x222453b88311172 0xf0e41888b90786 0x22262c88bed02cd))) (q (q (w 0xf0e41883c3122d 0x20c6722826d0601 0x222e3a8866b0d01 0xc02289c51316f5) (w 0x9824dec0250056 0xc9c1304a6d85a6 0x129c4fd4b7b865a 0x1b8c162827f06ca)) (q (w 0x1db4372875d0eb6 0x11ac00880368dc7 0x148c2138524806f 0x1496215851e8a47) (w 0xaea4fdc4eb0ca5 0x96c748830100c6 0x1b92626c2910516 0x2dbc6734ccf8d16)))))) (q (q (q (q (q (w 0xa242114ce78852 0x1a743794e098516 0x277c41b84cc9c2b 0x1962749c6410912) (w 0x12242f54ea396de 0x3abe28d842c9d5b 0x3ae632d85711d6d 0x1544654800708b1)) (q (w 0x1db43628c8a9d77 0x192c45185369917 0xa6423e86b48a6f 0xa9c35e4ebd8e82) (w 0x3b0635286809d7f 0x3b0e22b80070a99 0x3b1628680bb09b5 0x16642cf874b1255))) (q (q (w 0xfdc12f83f89d8f 0x108434e83ae87ef 0x12bc61743f98de6 0x257a764cbf908b6) (w 0x1da2765c76f0ee2 0x21124e3c665138e 0x19c40cd48458a62 0x252c2d288ea9d9b)) (q (w 0x347c53182609d9f 0x11e43a583a10736 0x1ed2768c629085a 0x3b4421484791b1e) (w 0x3b465b9865f0cb6 0x1a7406480b70a41 0x107c1688487111e 0x1d1c1cd82610646)))) (q (q (q (w 0x10b42b88b8b0e86 0x2dcc32f865b1da2 0x107469584209da3 0x24fc17c87470e96) (w 0x166476889430b42 0xbc70d4d2b9036 0x34ac49d4ed3800a 0xec4201892d07fa)) (q (w 0x3b5623c86b49a57 0x163c0b185f31d11 0x206c2378a030f6a 0x375c0b18a948be7) (w 0x3245988c21044e 0x10b429085651c4e 0xcc41978d1f0be6 0x196c20e84210652))) (q (q (w 0x250c17c8b730cbe 0x252c76785af127e 0x24b4475881b1a56 0xff41d885991276) (w 0x169447b42f98806 0x16844c545f38b3e 0x23ca2f9c5f311fa 0x361a479c9770b5e)) (q (w 0x197c5b9865b08f2 0x10a4215852092ef 0x17cc479897c9a57 0x163c2398bf68be7) (w 0x25f603182fa91e7 0xdfc76687471b55 0x16644a1826106fa 0x10841918329083a))))) (q (q (q (q (w 0xec44968e9f0ce2 0x1026c3c2f90806 0xca41978e2788f6 0x197c32d84210286) (w 0x3a263388e7b1d3e 0xec42cc8d87125a 0x101448b82f90806 0x361e6d886e685f3)) (q (w 0x289a4bec97d0601 0x3972766c4271772 0xc0276bc50b0a3a 0x2c7a76cc295051e) (w 0x12744cb4b1f884e 0x1aac5654edb884e 0x3b7e1d1841c9dbb 0x24f2770c3a317cd))) (q (q (w 0x10b2771c94709d6 0x16cc0ee4ee58e4e 0x2d1c32f4ee78cba 0x2dbc28983469dd3) (w 0x361e6c386e89dd7 0x24f2776c0a71279 0x16e459b4eef912a 0x130c3228b65127e)) (q (w 0x16246204ef19146 0x39d60908e749883 0x345a01bc27b006d 0x190c607427b8ee2) (w 0x345e3b68b34981f 0x34ea6fac3ed1be9 0x1db45964d3b8ed6 0x35fe31f8d7e965b)))) (q (q (q (w 0x206a779c15d18f1 0x190c64a4ef59d1a 0x309e3248c26992b 0x338a5dfc641177d) (w 0x190c4f34ce388ee 0x3bde2df8ce493cf 0x36da681c6471a05 0xff46df4db78ed6)) (q (w 0x37e631e8df89b7f 0x2ac24fdc77913f5 0x1de46904ab18856 0x232632088c89a43) (w 0x200a6ddc3fd1b75 0x1dec3c948038eda 0x12a612584a88f27 0x26ca76ec25b1db9))) (q (q (w 0x1dac5cc49b38ee6 0x2e562138b949733 0x22fa516c76b1459 0x19245f248bf8ef2) (w 0x2b663b88ad897cb 0x36e2699c7791a65 0x1dbc6cd4db98ee2 0x335e1fe8cd69b37)) (q (w 0x30d2739c3fd1ce5 0x5d40bb4c358c8e 0x21e6324887882ef 0x2ef2641c7731905) (w 0xff45f44bbd8eee 0x34400280d287fb 0x5a4003816c81a3 0x5a620289e681a7))))))) (q (q (q (q (q (q (w 0x34d20b6c63f1b01 0x1d4c75444058b7e 0x27ee31d89fa93cf 0x36ea5f4c773198d) (w 0x18ec45f4cc78ee2 0x2e763208b9c917f 0x388a508c76f1421 0x1dc466b4d358192)) (q (w 0x36063b88e7299af 0x276a422c63f1089 0x1df41fe49db8eda 0x36ee1e8892e87fb) (w 0x10e4276809d099d 0x1e7c0544e238c72 0x9464c40a98f0a 0x1e7e1f08ad88f0b))) (q (q (w 0x160c4a08145152d 0x133c419884702da 0x1cea419c81b0ece 0xcc421083850e2a) (w 0x24b474f82f90eca 0x18646404a978806 0x1ba264cc9011a76 0x1d9418282f51a92)) (q (w 0x3af43358c029ce7 0x39cc2108ed10b96 0x1bec06488870db2 0x10e44a2842f0aee) (w 0x3a7c0478ef51066 0x100c4968a1d05f2 0x19fa754c3b11036 0x3aa44a3869d0cd6)))) (q (q (q (w 0x20cc2178439128a 0x3bd450e808f05f2 0x206c37d8403125a 0x16ec7684ea98762) (w 0x24b47548ef9927e 0xec474f881b0806 0x24043088d3a9d53 0x250411283cb1482)) (q (w 0x2bac7158163083a 0xebc1bb8dd89df7 0x108420f86850ce2 0x251c6418e730d12) (w 0x10bc21c8945152e 0x252c77d893f1066 0x227c44382f91d52 0x28740478e9f1162))) (q (q (w 0xec440d80c31dea 0x347a419c403125a 0x19c4210841d0652 0x93c12488eb1202) (w 0xbe43b387650caa 0x24b405b88d51d3e 0x2a5e1d8881b0806 0xc141988b35128d)) (q (w 0x347c6ed4b358eca 0x1d3c4a08c4d165a 0x1d043794dd98796 0xeb41308ed105ba) (w 0xddc6ec8947189a 0x2cd4210841f0ce2 0x2a5c4a188331292 0x22c44438403125a))))) (q (q (q (q (w 0xec474f881b10be 0xbfc4478a9c9067 0x107a54ec331083e 0x345c18284211bb2) (w 0x100c4968a9d128e 0x3a7c11388b1110e 0x2a7641983b11036 0xd741e583f11931)) (q (w 0x19c4015816a966b 0x108457584210602 0x89c08c83311933 0x46464c4dd98452) (w 0x206c74f8229044e 0x1a443498b349933 0x10741bf87451296 0xb43424b358d12))) (q (q (w 0x2514575816b04da 0x19c41cd894b0d16 0x1b9c1308689166a 0xc1419183290dd2) (w 0x25246ec89471932 0x8a41138119153a 0x221c201892d0eca 0xec474f881b1162)) (q (w 0x1a543eb48339066 0x156c09587a90f12 0x6ac74a81ed0206 0xd74198894705f2) (w 0x924191832904c2 0xec474f832f11aa 0x2502081c403125a 0x2aec37481031cfe)))) (q (q (q (w 0x195443588650f7a 0x284430b86d10d9e 0x347c4808d9b0492 0x5c4338841d0796) (w 0x206c17c87670eca 0x251c19788d5060a 0x100c49683290662 0x316a081c3b11d3e)) (q (w 0x347c1bf8901151e 0xd743b283cb0832 0x23ac191832904c2 0x23543b382f9060a) (w 0x24b41988947065e 0x4ae1d88e9f0806 0x1a443498d9f0e75 0x10741c2839b1296))) (q (q (w 0x269c37486890256 0x34cc43288631576 0x40c475824f13c6 0xca446a894704c2) (w 0xc1419783310646 0x3a7c17c87670eca 0x4ae1d88403125a 0x98220cc02b0451)) (q (w 0x107c1bb8c97111e 0x24b474f812b0842 0x1a12095c3b10806 0x251421782990516) (w 0x206c575893f0872 0x2a643b384cf0762 0x1b1450846959066 0xb7448083f9128e)))))) (q (q (q (q (q (w 0x251434a82611a3e 0x23ac49f824f0872 0x107c3388aeb06ee 0x23542678e9f0842) (w 0x1d9c047892d016e 0x100c50e88331532 0x250c09583b11036 0x12c1668af287f3)) (q (w 0x37406d8031050e 0x1b9c374835d049e 0x40c4a3826111d6 0xc1419883230652) (w 0x21943d28abb07f2 0x133407f88d510d6 0x287477a80b7152e 0x1d944a1812b011e))) (q (q (w 0xec440d8e9f0ece 0x20cc54c8403125a 0x4d40dd8e808097 0x36a081c00907e2) (w 0x224c3d280dd1d3a 0x10e421d89451ce6 0xc1440d8163127e 0x9841ae8331128e)) (q (w 0x90407f83230652 0xec474f832f11aa 0x133c2178403125a 0x4ae4198a990ece) (w 0x734143c4891281 0x1d9c266812b044a 0x24045bc88331532 0xc8c19482610206)))) (q (q (q (w 0xec474f832f1036 0x2de40478403125a 0x1482095c3b11036 0x2e0432e8a7f093e) (w 0x7ac01a86010252 0x1e943de80df03de 0x1b4437340358482 0x1bc1eb80351126)) (q (w 0x235418287650f0e 0xd741988947065e 0x3a7c191832904c2 0x3bd411381a30986) (w 0x12c201892d0256 0x1d1201ac3b11036 0xe6c20e81ef86fe 0x3684344894b059b))) (q (q (w 0x1d9444988ab0dd2 0xcc44a3830505f2 0x24b4191832904c2 0xf5e1d88e9f0806) (w 0x224423684311df1 0x252c0948e5f14fe 0x2e840be8073050a 0x1e943db80df0302)) (q (w 0x1dfc01a803307ae 0x251c18282f90eca 0x3bd411481450662 0x25c025881b0256) (w 0xcbc46a82410126 0x100c49683b11d3e 0xe1464381ea8067 0x1ef40be817f01ae))))) (q (q (q (q (w 0x345a01ac2410f6e 0xcc09380351126 0xcbc46a830505f2 0x8a40a28331128e) (w 0x3bd411381a31d3e 0x206c201892d0256 0x6f471040338762 0x89c201892d1482)) (q (w 0xd61d8881b0452 0x15dc0b58afd1c41 0x3bd440d822900e7 0x100c49688eb0256) (w 0x74414340938762 0x24c49f81650016 0x133440d82270452 0x3bd401a89010066))) (q (q (w 0x23ac0958a990ece 0xec4201892d1066 0x100c039892c8067 0xec440d822916f2) (w 0x19c2278dd6806b 0x24fc0b2800b1aba 0x8a41138b79006a 0x24b4019893d143a)) (q (w 0xce1d8881b0806 0x184449e8c730bd5 0x68c6ae852b0a66 0x296c73b842f1282) (w 0x2c8c0ac85810b06 0x24fc4808197028a 0x173402083f106fa 0x3a2473d841d0b7a)))) (q (q (q (w 0xca413080330ce2 0xbe43b3832f0646 0x210c201892d1d3e 0x206c02588331466) (w 0x2d3476840338762 0x17fc6268621075a 0x4742c08c171282 0x210c17c81450232)) (q (w 0x10c4338841f06ee 0x121477a80ff0876 0x1d9c04784cf099a 0x326450e88331532) (w 0x1084575893f0096 0xec440d8e9f0066 0x368a01ac403125a 0x25042458c170c1a))) (q (q (w 0x8940dd81cd1202 0x10c421d80ff006a 0x3bd449f84cf099a 0x3264575808f143a) (w 0x3a7c3b380330842 0xec440d8403125a 0xce4198a331532 0x98201ac74f1291)) (q (w 0xd44a0404b9db2 0x24e332867480e7 0xc04181806b1609 0x382a04bc4e109b6) (w 0xc0406bc32f0662 0x24b474f8097127a 0x25e01983b10806 0x24b401980d71931)))))))) (q (q (q (q (q (q (q (w 0x37e1d88e9f0806 0x49e017867b1bf9 0xbc1148b13044d 0x25c06f893d09ba) (w 0xcc27083b11036 0x1bdc14c8ba6812f 0x108420f8b670dea 0x35c46a84ef128e)) (q (w 0x138404b8a1d016e 0x3a7c40d892d0066 0x241a019c4030762 0xaea04bc8cf09da) (w 0x35e17d897d05a6 0x1a1a06fc4891871 0x11642ca412989a6 0x5f676d845a8257))) (q (q (w 0x1ad2143c0671711 0xe5217cc6811996 0x89a1ebc7d30ff2 0x148432c43f9837a) (w 0x100e214842b0aca 0x112a236c87d0d31 0x13bc4b5444b818a 0x2dc114460d91be)) (q (w 0x1a5674786868ce3 0x76234cc4890d81 0xf2c54946b58232 0x8542448aa68f53) (w 0x28f43af4215834e 0x109c36b47b7992a 0x2b2c1988ab70d66 0x18ac5a347bd8662)))) (q (q (q (w 0x13e627c8c808ff3 0x372419c3e504b1 0x159c395486393b2 0x21f638a89928e57) (w 0x252a09fc13f0705 0x22ae4a488918e2a 0x1ac24eccecf127d 0x1a2c39c49e38ae2)) (q (w 0x2a3e0638d6a94b7 0x1e3254bc4fb11a9 0xf0c40d4a9d8296 0x2c166068746954f) (w 0x2bfe5968aff1a2d 0xf2259acabb1a2d 0x207a5d3c3eb0386 0x19644914c0d9a82))) (q (q (w 0x11e423b874a982f 0x31ce18988d098b7 0x22ce3b588b31a75 0x2e2264bc3291c01) (w 0x10e448e4c9983aa 0x318e4dd8c629a67 0x1a943a28d950e95 0xa4c0a14d6b8742)) (q (w 0x1cda6cdc4210cb6 0x1dac6408db10b46 0x35ce6b9800a8b47 0x36862c785ef09ad) (w 0x37662bb81651c71 0x5a4705c1a51215 0x22044f44e398432 0x2602440c033054e))))) (q (q (q (q (w 0x12244bf4e738cca 0xcc49c4e7792d6 0x382e0da8e0a9cff 0x2fb241dc4891075) (w 0xa9c49c4b4f969e 0x3a063ba879497db 0x82c102805b0111 0x3a3e3ba89c49d13)) (q (w 0x1401382bb05fd 0x6ac0da88fe9d2b 0x3aa60d389029d3b 0x3b3e475814d127d) (w 0x1ecc49e4ed1922e 0x8d411c88de8f67 0xbac4f081689db7 0x28a42664ef58066))) (q (q (w 0x121435f4a2985d6 0x26477a4ef98d86 0x34fe69f87d49deb 0x3bd277dc10d0e15) (w 0x1bda77ec2a7047a 0x11dc5274eff8a1e 0x1db43b44a4f88de 0xcc4df4f018066)) (q (w 0x3c0e2b689fc937f 0x1052782c0250449 0x1a946c84f078622 0x141ce81669e13) (w 0x25dc3a54f0b8012 0x33ea4bbc5cf0e8e 0x3a40204cfb8e26 0x234c4b14f0d88f6)))) (q (q (q (w 0xa441a24b2b9656 0x1dec3bb8994868b 0x3c463628ebe9e1f 0x107a789c62b1771) (w 0x1dc43db4f15865e 0x34423dbc3e10c22 0x2dc6e3439d873a 0x3c5e19a841e9a23)) (q (w 0x17aa78cc439099d 0x26410c4a37946e 0xa9c77a4f1b836a 0x3c76309881c9deb) (w 0x226a1eec3dd186d 0x184c40f489b9a82 0x226c3904c378c2a 0x16ac5ee436986d2))) (q (q (w 0x226e30a8f1c8e43 0x30125eece7d0015 0xa142364c0584da 0xbac00a826888db) (w 0x3b6417c401585d2 0x6fc6924ed98d02 0x1b94398875c9e3b 0x3c8603b82009e3f)) (q (w 0x3c8e3c387dd0029 0x89a05ac0b51585 0x220c35e4f25816e 0x3ca630386529e4f) (w 0x1a52795c0c105fd 0x3bcc0054f2d9c8a 0x3cc60de8b709e5f 0x136a799c4991975)))))) (q (q (q (q (q (w 0x1dfa79ac0af0932 0x1a743a24f378362 0x3cee2e787469e73 0x2882760c26b1d81) (w 0x2b2a57cc76115f2 0x3c0279ece1505a6 0x1f5279fc6c51e4e 0x8fc6334d899b12)) (q (w 0xc144024c678c7a 0x230634488c09e83 0x37cc7a1c50d0cbd 0x196c31485129be7) (w 0x2ee47a3c65f1e8b 0xc7c72f4f49988a 0x5640dd82209e97 0x1d8435c85ea8443))) (q (q (w 0x3d3e14f8b909e9b 0xcc1dd8a3b0439 0x1c941cd87469ea3 0x1db427d8f289ea7) (w 0x3d56289865e9e53 0x26e27abc3051441 0x18f401981b50c0e 0x11ec37b4f598ede)) (q (w 0x2ee432d44818902 0x30362788c0c9eb7 0x368a7aec0271bf9 0x1aa474d4f5f8c12) (w 0x33542e2865a9ec3 0x88473d8a3e9ec7 0x19742e385128443 0x2b6c26d4a3f8cb6)))) (q (q (q (w 0x1dcc52d4adb932e 0x3d964eb8c2694b7 0x1bd455c84bb0859 0x3da61a08efe9ecf) (w 0x1e1c79bc1ad1e6d 0x3db62d5864e9ed7 0x2c9601982a71649 0x197a7b7cb4d144d)) (q (w 0x18ac0ee8f71969a 0x18ac5a64f738c52 0x1e2a7bac65d0cbe 0x19727bbc0a3013e) (w 0x15ac7b34f798a3a 0x3cee1d18f3a9ecf 0x303a7bdc9e105d5 0x21342d84f7d8912))) (q (q (w 0x1b4c68245b1884a 0x3aba369c6f50dee 0x1b4e369884d8a2a 0x350a682c2a7076d) (w 0xcc1dd83b70216 0x3abe332870a9a87 0x1bda6f0c97d1bc1 0x136228dc69f0a36)) (q (w 0x2c6c360469f890a 0x335a7bfc66517c2 0x29c0b44f818622 0x3e1601989ba9f07) (w 0x10b27c3cf771b81 0x122458c46ad8d5a 0x3e265a6865a9633 0xa9c4f487ff0775))))) (q (q (q (q (w 0x203659a880c8fff 0x194c2cf84ed12e5 0x27841774b358ca2 0x1aac4a349e18436) (w 0xc3c46a4f8b84c2 0x3e3e21784d89f1b 0x105a7c8cb891259 0xc1476e4f938636)) (q (w 0x3e5e1f089069f2b 0x3e6616e82d51c29 0xc0a369c3390da5 0x167c4724f9b818e) (w 0x359259acb350ca2 0x2cd430b8913012e 0x251434e8946966b 0x236c27588e09acb))) (q (q (w 0x14c464a49af935e 0x3e7e35286849f3b 0x25a27d0c76d1311 0x19543038fa389da) (w 0x181c6314fa58ca2 0x1aac19f86f698c7 0xc9417f433f8a1e 0x3bb448b4325855e)) (q (w 0x157e2af88ea9ddb 0x5347d3c0a70435 0x3eae188892e9f53 0x15e642b85790bd1) (w 0x1eb24e9c9d30dd1 0x31520abc1570f06 0x15e64e189df0af2 0x251a3d6cf8d0829)))) (q (q (q (w 0x1a2468d4fad89d6 0x32e60358cb89a37 0x2f6e4fd886717b5 0x35f62758d7d13f5) (w 0x260a7d7c60711b9 0x38327d8c911034e 0x6d42bc4fb393ae 0x3ed60da8c548af3)) (q (w 0x3ede4b481ab120d 0x1d2a7dcc2890de5 0x6bc40a4fbb8d3a 0x3efe3e38e0c9f7b) (w 0x1e5454f84a10bd5 0x30da250c60517c2 0x3b943a34fc187ba 0x3f0e0da89389dcb))) (q (q (w 0x80a7e2c0830405 0x24e2312c6250272 0x1dec7d54fc79f06 0x92c12988ce9f57) (w 0x3db62738f6c9f93 0x14be2f5852f0bd1 0x3f2e2b585730331 0x80a7e6c6c512dd)) (q (w 0x4e40d04fcf9262 0x2f660de8bd89fa3 0x3f4e1fa82db0405 0x3f560db81b90f15) (w 0x205234dcc770d35 0x8cc4824c778a5a 0x302e1538c0a9faf 0x1bca7ecc6091209))))))) (q (q (q (q (q (q (w 0x83c2f44fdb85ba 0x17b2107c5311afe 0x250a7eec1b3091e 0x29d42104fdf8ede) (w 0x3ece7d9885894eb 0x3f8624481a717c9 0x3c6e48e8f1b11b5 0x3f8e119823d119d)) (q (w 0x2082639cc73124d 0x2564489892b034a 0x3f9e15389569fcb 0x2efa53aca75083d) (w 0x384c4684fb39f66 0x2b044ab4e139fc6 0x25bc18988da9583 0x3fa61e18e7e9fc7))) (q (q (w 0x24327f5cc8904c1 0x22c45964fed845e 0x3fc61f48f169fdf 0x3fce47d825112c5) (w 0x3f1e49e8fc71281 0x3fd611c823311cd 0x3fd4474824511fd 0x23c42d789729feb)) (q (w 0x23942d788cc9fef 0x19443298ff709da 0x275c3d281789fef 0x23c47348b9282f3) (w 0x3fee30b89129ff3 0x3fda7fec6171221 0xcec4db4fff8c0e 0x8f412788e8a003)))) (q (q (q (w 0x234411c88cca007 0x3f343b05003a006 0x401e7068904a00b 0x108a804c27704d1) (w 0x39a462a500b866a 0x39a2806ce631cca 0x403e10d8217014e 0x3e92808c4eb1389)) (q (w 0x3fdc7ff8faf1d32 0x3e961f9900a9d33 0x18b27ffcd770b29 0x1e407b500b896a) (w 0x23740da88d680f3 0x404e10d82170132 0x403a80ac42b0bb9 0x7242ff500f9cc6))) (q (q (w 0x3ffe2278ffea02f 0x30846728f331491 0x349c6bb89c91daa 0x16526bbc2f9089e) (w 0x26ec5704ed5889e 0x273a799c68b15c3 0x1a845655019889e 0x407612d833d2037)) (q (w 0x292437a84b1185d 0x162c5c1501f889e 0x347c2114b83805a 0x274e34589d2a043) (w 0x1c2811c68b1915 0x345a4c9c99310fa 0x2ed4485502589f6 0x28141755027978a))))) (q (q (q (q (w 0x23ec2d0897a940b 0x40a6596898292f7 0x40ae27084dd135d 0x2422816c1bd14e1) (w 0x38f2817c8e70b42 0x2ac6ad4e3d8156 0xcdc7ed841ea063 0x3e423d80429fb7)) (q (w 0xfcc556503381e6 0x40d605f822a955b 0x2caa786c01f1e19 0x57c6ec4b2b85c2) (w 0xee601983b89bb3 0xef21ddc0330775 0xcc1db43bd8066 0x22be01988ae876f))) (q (q (w 0x3c624f4c03313d1 0x19042654f198c8a 0x3d2e3bd8f4a8997 0x3f727afc6371ebd) (w 0x97c0814fdd8c86 0x35ae12e8d6a8207 0x1c826cdc39f1b35 0x1dcc66747218c76)) (q (w 0x3ca631b8f28999f 0x2b1a3ffc0330ffd 0x1dd47b64ac787fe 0x14de01985369edb) (w 0x276a201c5630805 0xcc71c49db8066 0x28de0198a369c73 0x3ea27b0c4291ec1)))) (q (q (q (w 0x8bc7f046458c8a 0x2fae0198bea9f53 0x319a31ec63d1371 0x1dbc63149b98efa) (w 0x319e3248e6498c7 0x1c026c4c0331b11 0xcc6dd47018066 0x39963b789c29b77)) (q (w 0x5e231cc6391669 0x18fc1074179846a 0x18fe3b58d86841f 0x384259ac77b19bd) (w 0x1dd43904cdf8232 0x18ee31d8f6c8e43 0x34126c3c6411d59 0x11dc67a4d058066))) (q (q (w 0x35f63bc8d7c99eb 0x302a322c4070c89 0x1db45624c0b8066 0x26e620089b8958b) (w 0x319a31bc63718c5 0x19042974c63880e 0x190627684cc8a5f 0x2632292c4290a49)) (q (w 0x387a4c9c9951326 0x2f52633c7850052 0x33e44f44bd58356 0xb3c15c4cf98346) (w 0x1c741c984f8859f 0x1cf437286e90e3e 0x225c35b43938e6e 0x34cc49244f9953e)))))) (q (q (q (q (q (w 0x246470389208d6f 0x2a44bc7510e9e 0x30742ec4d339e62 0x2dd429085d98cbe) (w 0x387e03080ce9c23 0x17fa756c5630bfd 0x3ab432d4f6d80ca 0x40de11a88ce9fc3)) (q (w 0x23a281cc22f1c19 0x8b44884bc7978e 0x8b45e2503b924e 0x40fe5dc865ea07b) (w 0x40de5e3822d206d 0x410632d85c719a9 0x160c6bf84391301 0x8a470f8224a087))) (q (q (w 0x197c6c285d89c3f 0x28044ff86669b0b 0x3c62333c6c51e22 0x2dd46c24a0189de) (w 0x3c4627789da9b0b 0x2ca632f8b291791 0x23e25e4c0031ac5 0x1024bcc9790b4a)) (q (w 0x395c37b44818902 0x237c7f689229ac7 0x389c0d04e139c26 0xcbc62b4e278cbe) (w 0x298e1f98a6298af 0x26227f6d03b11f5 0x8b4486503b9266 0x31ae2178c6aa08b)))) (q (q (q (w 0x2432823c4fb1f5d 0x32043714e979d2e 0x3ffc1478d768dc7 0x3c42147cd271c76) (w 0x6941dc4d778626 0x254411682149e23 0x85648188ed129e 0x29a441a84cf2009)) (q (w 0x324a7ffc7c10f8a 0x2a8c72e4c938b32 0x2d82551c08f1dae 0xd047b34b61889e) (w 0x3b5c551865f0cba 0x12245b08f1a9547 0x200451b87c7090a 0xf6c44b8e9d0c22))) (q (q (w 0x246447f8921054e 0x1f7c0008268912f 0x9dc000c7d313ee 0xeec17782c506c2) (w 0x1fa415389e91816 0x6d43e087c51472 0x23fc12088d084ef 0x24725b0d037178e)) (q (w 0xca42104bc79ff2 0x3b5e30489849817 0x18ca78dc1ab1b0d 0x3a341fc4ff9847a) (w 0x412612788d8a06f 0x23ba825c4e11f1d 0x3f5c48d5049a092 0x3f667ec895c9faf))))) (q (q (q (q (w 0x3f5c125823f11fd 0x256c11f891c9faf 0x413e1e7878ea09b 0x215c4e18c930bd1) (w 0x324e62a814513be 0x1c42828c8850995 0x10e44b84f039e06 0xffc5448ac692e3)) (q (w 0x10a42b1812a9513 0x1404046412b8aa2 0x2b1e0358d36811b 0x3aba69bc0ad1b8d) (w 0x25c44c74eaf8a62 0x38ba4b8cd7f0b06 0xe3c7c9412b8256 0x109c2588b42931f))) (q (q (w 0x2d52717cc2f09ae 0xaac1dd4b558722 0x330e38a8cc29f27 0x2412829cb1109ad) (w 0xafc4fb50558c2e 0x94c12888cca0af 0x416e24985fea0b3 0x3f24482824911b1)) (q (w 0x31de29a8c769f93 0x164279ac50f1e69 0x28241dc505d8b32 0x282650483baa0bf) (w 0x1c71a85511691 0x319e0038c669693 0x38d63b3879f1205 0x2b6671a83d315b1)))) (q (q (q (w 0x162c71ac1dd09ad 0x1372830c8a30b66 0x163471a506380ca 0x2fea71ac8a30a7e) (w 0x3a9459850658e46 0xe4456c4b319666 0xbfc4964ad98ece 0x2d0c25d88ac9667)) (q (w 0x1e2752ce2f088e 0x2eac37a40798672 0x116623984588673 0x241c4a786111b5d) (w 0x24f27e6cfcd12d2 0x126a324c9170c92 0x2d1a24dc0090232 0x197445150678926))) (q (q (w 0x24fc3238916a0d3 0x16cc0ee88a28c8f 0x192483486471146 0x2502835c8a30cb6) (w 0x3682321c9170c86 0x2d14324842d088e 0x228c83586210c3e 0x368652588a2968b)) (q (w 0x191c5a2906b0c92 0x29242578c2c8c8f 0x191c32146499d4a 0x191e4f18b588c87) (w 0x1e4a4f1ca5d0c85 0x24f446a893909de 0x2746bb4a5d928e 0x24dc4ac8995168b)))))))))) (q (q (q (q (q (q (w 0x1ffa49bc97311ca 0x24b449c809d07a2 0x3a9649e890111aa 0x31e2835c2471199) (w 0x3bc449e4c7982ca 0x197c4514ef1a0d2 0x3bc432c88a2a0d3 0x1962778c8a316a6)) (q (w 0x57c338506d96a6 0x3bc67788b64a0df 0x233a838c5a511e1 0x2b64839c243049a) (w 0x77c08f87110e26 0x19a411280b9017e 0x292483084db0b0e 0x190c6a38aaf1b7a))) (q (q (w 0x16f44758c1d0c02 0x3bc43a888a30cbe 0x3c0c396841c95b3 0x2fc0ef811f0e22) (w 0x136c2c38669044a 0x351c5578a4920c2 0x307477890691b7a 0x2abe32187511146)) (q (w 0x312a56ccad91276 0x197c2de88eb0abe 0xf8459688bd1022 0x2abc4ca89131276) (w 0x1d9c56c86491b7a 0x19743008ef11146 0x2ffc00546499146 0x136c5f780bf0eaa)))) (q (q (q (w 0x228c32f865d1a8e 0x19263248ef10c86 0x190c3b3c1631aa5 0x2b6683588e6955f) (w 0x190c45181631661 0x192483688a29663 0x2fbc2c389e29897 0x228c8338b3709ae)) (q (w 0x295c62586491de2 0x278e002849c8c93 0x1924625cb530cb9 0x57458a46499146) (w 0x228c2dc865e9aa7 0x3c0e52b8ef18c92 0x2df2830c31f15fd 0x17bc32c4ef19de2))) (q (q (w 0x419e1f08b2c8bdf 0x251a835c5f509ad 0x27f420e506d965a 0x11c4835472d8e5a) (w 0x3bc4781864920d2 0x1c42324c8a30cba 0x1c8c29f8747140e 0x190c2288cf293fb)) (q (w 0x24044108938940f 0x23547a589469043 0x1a746574cf3927a 0x240c83389569de3) (w 0x3d2e1448edc9e07 0x35b66b6869d0d02 0x228c32f85bb14ad 0x172c6254a578c92))))) (q (q (q (q (w 0x295c45186490cbe 0x2d9c1d684208c93 0xc7c40689a894af 0x3042406c64909c2) (w 0x26a62dd8c3b0a7e 0x35cc5c28d611c69 0x281c28286431842 0x2e1632488a30cae)) (q (w 0x228c285880d128d 0x30ee0b8855f0c92 0x1924451850d11a9 0x15c43884c3b9876) (w 0xd5c2168e358aca 0x19a461d893b0ea2 0x141427f8aaf170a 0x2d9432488a30cae))) (q (q (w 0x89c53d8754955f 0x2cc42b2858f09a6 0x13fc3218aaf03ba 0x19244518657140e) (w 0x2d8c64f4a0796ca 0x195c3218a0711d6 0x281e5b286491146 0x2d1c53dc65b1145)) (q (w 0x281c451864909fe 0x142c4a34a0796ca 0x2954503893e955f 0x2cc66de865a940f) (w 0x15942b88c2117f5 0x14140ee865b0b76 0x16ec5b286490a16 0x375a503ca071146)))) (q (q (q (w 0x5ac1144b63856a 0x281c49f4b6596f2 0x5946ff4a0794aa 0x2e16237858e94ab) (w 0x228c32b8b530be2 0xc7c46b4c3b8c92 0x2aec3ae8d1707a6 0x1cec45088a714d2)) (q (w 0x192427087630e2a 0x203447e4dff8d8a 0x20362af8dff11ca 0x345a6ffc0290015) (w 0x2aec3ae906998b2 0x1d8c45088a714d2 0x229e362864909c2 0xc141e58c491a2d))) (q (q (w 0x1cec1c28421083a 0x13843b186c5114e 0x1e1411447638c92 0x17fc0e8800b02ca) (w 0x8923c2c6431c56 0x27343c285fd0b12 0x228c61d8a7b0b66 0x190e50386490c86)) (q (w 0x108420f83af15bd 0x229e6d086488f0b 0x291c321c64316f9 0x12d44518a070c3e) (w 0x2abc32149cd8c92 0x24ea523c6491146 0x22ac5dc880d0ec6 0x190c28684ff1292)))))) (q (q (q (q (q (w 0x1d4c3a78a470c92 0x228c32d8599140e 0x24e227fc94b139a 0x3952324c8d50f26) (w 0x13fc5038643114e 0x190e062822a89ff 0x58c723476382ca 0x10b2406ceb703be)) (q (w 0x18a40dd8ceb1406 0x105a451c4b5101a 0x22bc48048a7954a 0x201c3fe89411272) (w 0x9841c1834b114e 0xb847428b8913a2 0xfdc03080670012 0x3a944f28409037a))) (q (q (w 0x229e28e81bd0346 0x122415383d3146d 0xc3c46d88dd11ae 0x13fc18282ff125a) (w 0x22be8398ad89157 0x180428e88ab114e 0x18403381bd0346 0x229e2af84090756)) (q (w 0xc0c455c2a71259 0xd2c71a867d139b 0x3c0c1e983b90776 0x201c40487fd14d2) (w 0x1d444f28601082e 0x39b44964a039e1e 0x291e18282ff140f 0x29ee1e9905f0821)))) (q (q (q (w 0x2a9647682431205 0x1ff433e89cd0775 0x10441a588071c6a 0x280c55283d314f6) (w 0x157c4538f0f148e 0x15cc5fb858f13ca 0x3adc75c8a150aca 0x6f403380610f6a)) (q (w 0x197c0d187511146 0x2e24198893a914f 0x1ffa4e6c0670012 0x280e49e88d5013a) (w 0x280c53dc3db1201 0x41446c34a038a3a 0x295a552c951129e 0x280c49d8305203a))) (q (q (w 0x6f40d189cd125a 0x258c1ed8afe939b 0x2e24182832f120a 0x24044018946955f) (w 0x2abc56cc92d1007 0x10bc55289cd0a42 0x28542b28bf70b1e 0x19c03087b51d6e)) (q (w 0x229c4518009037a 0x13840d187510c02 0x163a451c65f096a 0x11e423787430e1a) (w 0x163c33c89fc914f 0x26a483287430012 0x10b475c880d0aca 0x12d445188a71b7a))))) (q (q (q (w 0x37fa406c7510cbe 0x16442ca822b0a92 0x27a2451c80d15ca 0xf4c20788070fca) (w 0x1dc4209440f9272 0xeec3fe88070fcb 0x41cc12388e6939b 0x157c73f830f081e)) (q (w 0x1fb44f4440f91aa 0x13fc7db84cf1072 0xc1449c84e11406 0x38d433c8fdb1596) (w 0x10bc207893b06ae 0x24b44d48bf70b1e 0x14840af808f0aca 0x8941138eb70fb6))) (w 0x1d443da865f16e6 0x20344518b710012 0x81f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458149229023189350547495),(1,220453289410566),(10,747804643539526401888490962984),(16,109962371203209),(25,516155),(26,1794162),(27,1188999232510689289),(31,954875282531164297),(37,1049437680969285774),(43,12175256455500821782571),(55,15717511525130361974661126),(56,1666395641519857714),(57,933978),(60,72845455256518530608226440),(62,7121222421509420777611),(70,72845492303143909704466573),(73,1612351895497400358),(75,7600761199081552486428),(84,23575750664013640577925126),(90,1040445877024596103),(101,62871780463815627174445190),(104,927837191354318991),(105,117658348617879),(107,1067455378080784550),(111,38689611147776452907720733),(129,7121258451406152687760),(137,87421241958547),(147,15637995687),(148,8523413690482456576143),(149,599232500292500697545736077446),(159,4949432886693967323635782427803794),(160,66498742345067553988214924),(161,8154433764214355206280),(171,3172948079714691530758),(180,10551947470165694996494),(182,12618090910408166268998),(187,673497714993779046120530518030),(188,71946372038738822674740844661039046670),(190,569518312424582741825109966982),(237,981886983952629915),(238,123709286916303),(247,1121523863249158325),(263,7018560508610361091499881717309471),(266,296760455348864271237907161773885507158030),(272,788217356501590158),(300,222104838832168),(315,5821333837407952465225612857171982),(317,1441187618846277664),(318,891425031574052344718489616454),(323,792729752087707787),(327,74962330121229603585056975),(331,1121515067826962569),(333,1013431425951080509),(355,386576056749472643801173466243810168381466),(358,136904768495797),(359,97318457401482),(380,9150666051479267508390),(396,279799839124937236307484409873),(400,33851841631294956146851856),(402,842269349196734606),(412,1085489020191244460),(415,1121528812259319953),(418,8855301948225745174700),(427,106115355795602),(435,126456253702278),(436,297140974715081595626671513649),(457,62481180045574414073728220729698361361),(459,14462787817083144306712),(462,136901614207129),(466,1121523315305160857),(469,136352328261784),(471,136351858401432),(475,1414163272303001642),(476,1414163272303001626),(477,1414163272302936090),(478,1414162721943142426),(481,1531967),(491,2361439975203838165016),(494,224854490456104),(507,105565801365660),(508,87421711663243),(510,5050916748227246663339448310652960),(513,8855450582408893153424),(514,9187568539678377894089),(519,4929182673506229621163016773165212),(524,91819892392071),(530,216059672625224),(542,100949106390483070995275783),(544,25995004526041467670028294),(545,6937391252185562137352696987500616),(549,1085481323139948679),(556,1049465170840576134),(566,36271648864101102483046444),(570,109412682498185),(576,8892123369431062618246),(579,8486335536606225973407),(581,27506161805062804009533446),(589,66499000698578074529357971),(592,316941969976580760890507526170),(596,29319919509893120379977757),(610,18582440459704435528977437613009687764801839902920584116953160),(613,1504252308690165830),(636,1032480682670397408140445048914),(639,95),(641,65894168840374084862853258),(644,116562259992721),(649,123709286916241),(653,1085494517279621265),(657,1080987069898670224),(658,1008923428546789520),(663,856689267197407851383156326406),(667,29319808829428677921341472),(674,120410953375858),(687,136349642924089),(700,21269615559050744215693932671453626399),(721,7626485627525553365355790273511464),(728,36271058496239748084465688),(744,136903761952921),(747,1117015867454570648),(748,9150598488137800417432),(749,106114684625049),(759,8302021240249109840075),(761,1117015867252736089),(774,8265069165717538734161),(782,29017651170518961222123548),(786,8080633257327412322444),(791,8265136760399987286172),(792,123160135155868),(793,106389641527148872540094481),(795,522470889196339260),(796,7140022261010309280738903891566624),(797,12987052816778924777545),(798,2596388617443280787467614304813078),(799,111225640025564664534827056),(800,100948885029553636389298190),(801,932332544376094855),(802,86441406191725022686732313),(803,75264561576132710787383496),(804,6862837375894070763552),(819,63145794622822810432672121154013880364),(824,96217938968721),(839,36573880323514957748928556),(842,8523413693231168536710),(844,1630356947285434410),(845,297139463225581012236298698758),(847,936862535235256395),(849,1121523315976626377),(854,1085495617529675945),(856,75264561576132710451806408),(858,8043492070650799120522),(859,8486430102296889712670),(873,1121528812594897041),(881,517290344560671890502310452308502714417192),(896,7708172398800219968447085843800093),(900,1878064824006098994),(912,12987052816778052313120),(917,134706416476340),(918,1117027412595081409),(932,1121523865060548665),(945,968387730009702535),(947,1094493471136538771),(948,233105055793214),(959,213856219643910),(960,8486466158039661658246),(961,216055242899462),(962,9150454357554413928600),(963,213308745809960),(964,220457719136328),(965,222652312666118),(966,224851335921670),(967,224853617901608),(968,106115422945461),(969,4169324484366635892753),(970,38689205319407381120532512),(971,3547451),(972,316945294522589212418289254460),(974,3350797),(975,35062243262501873021878301),(977,3514641),(978,3547409),(980,1085473625417834557),(981,3318037),(982,792325151194808753520040599584),(985,12323352834444372869134),(986,121510666248348),(987,4280054497751045759005),(989,3514653),(990,74962293182684565748416680),(991,3383583),(995,3514655),(996,38689094494794762149871630),(999,3350817),(1000,218256548134952),(1001,216057524879400),(1002,237503102304318),(1003,220455571390504),(1004,3187015),(1005,96217939001483),(1006,3186983),(1008,17531343052985563827470346),(1009,3350827),(1010,11806208975238779568160),(1012,3481903),(1014,3547439),(1015,972895730972352647),(1016,3186995),(1019,3350835),(1020,1013431426757615773),(1022,3383611),(1023,2213875027614594449422),(1025,8855139767503949258778),(1026,1441187618846343216),(1029,3088705),(1030,4929182673506229621163016773165211),(1032,3547457),(1033,3285329),(1034,3099395317538511470598),(1035,3285353),(1036,869287097596584081),(1037,12483543103),(1038,222656742391880),(1039,224306009833544),(1040,1414232548045086746),(1042,30830486416546749686562822),(1043,34155733486843123370377230),(1044,3187019),(1047,3023183),(1048,1040455770549117063),(1049,1819487788052316189),(1050,3481935),(1051,3514703),(1053,27808651514374694459662358),(1054,34457559077345613054541842),(1057,3383639),(1058,34760011924705551143452694),(1059,3449175),(1060,3514711),(1062,132505379938449),(1063,1085497268139204777),(1064,2842911),(1065,842269348727054478),(1067,3514715),(1069,9187491964736656015496),(1070,436899197540089888),(1073,111526358554691710335696904),(1075,3023201),(1076,1013428677374484683),(1078,118208171581587),(1079,10603733055),(1080,3449191),(1081,3481959),(1083,33853797224871843798024232),(1084,2596373760651725951946609912168479),(1086,1090003059340124272),(1087,3383659),(1088,3984830018732503195662),(1089,3481963),(1090,2842959),(1092,7969961829221736317074),(1093,127558852501670),(1094,8892118868581690892434),(1095,103915594293390),(1096,16643956851),(1098,79170139185167),(1099,1489766024434616524658892606502583833910662001065682272286),(1100,3449203),(1101,222657614946376),(1102,9150670554527931392200),(1105,4929182673506229621163016773165194),(1106,1040449725315760270),(1107,9187573042178493653193),(1108,1013422628717961364),(1109,11677425707),(1110,9150670554527931400392),(1111,702645114417717281),(1113,4464630031478080127036),(1114,4722888959806357078078),(1116,12886196287),(1119,4169401060405654708286),(1120,132502963200105),(1121,1855553423006335036),(1122,230906032537662),(1123,69521204589668203077296278),(1124,316947410474810426097557692478),(1125,792320313167227029267520159773),(1129,864786795631353905),(1137,1089950282781990928),(1145,8597218685024632193230),(1162,91280762353413122446049294),(1175,38689094508322055652769824),(1176,14832836817),(1177,8264925050529462878257),(1178,1080959577744744497),(1179,74962256181106178914386040),(1208,6937183316948720518830955654995990),(1211,136904298659993),(1212,8486466127797655748697),(1213,8855401009271242760281),(1214,96768768655499),(1223,792320315233275877970132860945),(1225,111834788989416825252872242),(1227,113813011112078),(1228,118761685925959),(1229,91276186993368266130579473),(1230,2629919),(1231,9150621011629736509529),(1232,3468280653921256734749),(1233,86745150216600577596850208),(1234,932357836364963985),(1235,3449209),(1237,1094492921112117382),(1238,119311441690777),(1239,1080977169931051089),(1240,12986944725439260139551),(1241,36574286196931022201487422),(1242,83022926962826),(1243,136902151110825),(1244,436884902009831455),(1245,227057741840446),(1246,96768768532615),(1247,4722789854223926706202),(1248,38690090862203211029659704),(1249,38689205319407381657403424),(1250,38689205319405182097276960),(1251,38689869442727530151264294),(1252,9150666051479267770566),(1253,134704336044232),(1254,160950945671178494501399560218),(1255,977397681265098894),(1256,96218677321870),(1257,316949224232528776009104212016),(1258,954876934080757899),(1259,3547423),(1260,136353804386393),(1261,4169324481067362934798),(1262,8855419025868775497821),(1263,235304079048766),(1264,1906700021514556485133593624100878),(1265,119860459298951),(1266,12482781247),(1267,968382784086392978),(1268,1360119526280519694),(1269,316941969755201819257287737366),(1270,1008911880251637793),(1271,911162559004888571988586995760),(1272,68457696234288978104637167672406442016),(1273,8043712770668483002454),(1274,1013423728900579470),(1275,4206091864026900660242),(1276,1085481323408703627),(1277,12987016787981905813536),(1278,616567590146562182670152319122),(1279,1711434386102509621),(1280,100949475365900790123339790),(1282,1906700021816972425492386522808334),(1283,131953072807985),(1284,1445688469694529562),(1285,1040449725315334286),(1286,123709018415257),(1287,842269349062525062),(1288,32644576221327636767703069),(1289,132506252411087),(1290,118208171548814),(1291,87421443301462),(1292,113811198828698),(1293,716152614698401838),(1294,87420771614766),(1295,869298644347756697),(1296,96718788228420168709439520),(1297,3514721),(1298,2892097),(1299,132506252411081),(1300,1906744597028558015456429025345550),(1301,3121473),(1302,299616249481976136593360289821),(1303,120407060603014),(1304,102814874558598),(1305,3383643),(1306,21269615559050744215698446167692501023),(1307,232760536037143348928926007322),(1308,3416379),(1309,2580767),(1310,3121499),(1311,123709823328401),(1312,87421711769734),(1313,869296995013394588),(1314,3099395317540793450536),(1315,1080957378587271217),(1316,1040449725382910154),(1317,1013431426891784399),(1318,106115288629401),(1319,1094495120404390089),(1320,932332543839166598),(1321,11142617080943813640206),(1322,118761685508231),(1323,1116998822272499864),(1324,123709823770777),(1325,13872496542763753201720),(1326,8855364999168068689952),(1327,299616249371295672151908483104),(1328,31131758528153741401669642),(1329,106114617548957),(1330,136354475982937),(1331,1967626492090138453476072975892512),(1332,3416445),(1333,1121530462063755417),(1334,130304208887976),(1335,869298644482138287),(1336,113810125045899),(1337,113812004135051),(1338,106115422879897),(1339,106114953126063),(1340,869298644347723834),(1341,10469482555),(1342,842260551291682894),(1343,213310893555784),(1344,87421510426771),(1345,102815008759955),(1346,716156462653554746),(1347,102815008776326),(1348,38689094508318756245340177),(1349,788217356300238987),(1350,842269348257251467),(1351,1040445326933483655),(1352,932341340804694166),(1353,1085473625686343855),(1354,94018647244934),(1355,79172421296209),(1356,3383631),(1357,2892111),(1358,15089576277628300705802),(1359,3416411),(1360,16644571265),(1361,596756922703639250538875707407),(1362,539804123670739123829350023194),(1363,1294399),(1364,16644833409),(1365,842259997576028190),(1366,132504104575133),(1368,123708951339206),(1369,8080597228530393317516),(1370,932347939015483531),(1371,9150670557827942449320),(1372,132505715417264),(1373,3481969),(1374,123159933321309),(1375,1080987070167130256),(1376,8855274904080005603375),(1377,1040445877024571527),(1378,508958440308588592),(1379,114363102224523),(1380,8043712772873949134986),(1381,132506721845420),(1382,1085469226834428073),(1383,132504104632497),(1384,74962293214230106118422696),(1385,118208171557017),(1386,136352328261805),(1387,7084382987553988771984),(1388,8855220867483828707354),(1389,72543814313632103021019278),(1390,932332544308994191),(1392,38690090808160015501213752),(1393,968361341193633926),(1394,118208171532426),(1395,113812742193233),(1396,1794106),(1397,118209916428351),(1398,118210050777247),(1399,101716906614955),(1400,6936818043812565958807),(1401,1918659564040838266886),(1402,27506272503543844068450314),(1403,1116979576859156510),(1404,63144820767606640298420601475708706848),(1405,11142112676136213594126),(1406,117657945956491),(1407,508957340796944432),(1408,936862532081139847),(1409,1666398390298755122),(1410,114857140314817162126262332),(1411,123709756735695),(1412,837765749099577482),(1413,2596309380213084992755351517659162),(1414,8892199940523017183388),(1415,1116994973847191595),(1416,132505379938511),(1417,936862532349649030),(1418,113810125013127),(1419,113643749955255696299327544),(1420,13355929148158552530991),(1421,3416427),(1422,1103514963975757970),(1423,132505044328590),(1424,134706416214162),(1425,87421443301514),(1426,4722789854223926706223),(1427,1085491220020134095),(1428,68009751991583457846370444),(1429,1080969473349263407),(1430,208914793332796),(1431,932336942758183047),(1432,123709555277981),(1433,96768432914478),(1434,7708107967586952826349834320986172),(1435,1013431426891849928),(1436,864776894657568827),(1437,118211594215559),(1438,121510599164104),(1439,968388282987135177),(1440,8855301946026721869968),(1441,9150670557827942711496),(1442,508950192561971217),(1443,123709622509772),(1444,8929206034605582499975),(1445,1085497267669557424),(1446,136904298930380),(1447,8154433776310325674119),(1448,1121529363693240532),(1449,123709890977992),(1450,113643749955257344492838937),(1451,136903694032953),(1452,9187577558973267247304),(1453,1121515066820534441),(1454,233653469265962),(1455,932356186829086879),(1456,711654513233231905),(1457,8486344543253510054022),(1458,963857741633405062),(1459,12953493680),(1460,1080970025589129360),(1461,101716906614956),(1462,1116998823077904536),(1463,132506252378321),(1464,87421510361227),(1465,15101264077),(1466,1117016417008984216),(1467,87421577486478),(1468,10671513742),(1469,132503232192687),(1471,12953518253),(1472,15101296841),(1473,119310837670039),(1474,972895731106586825),(1475,120407194837134),(1477,136905573990569),(1478,79167991570447),(1479,95667175546895),(1480,869290946759630990),(1481,86441406115155582617075737),(1482,8486488679886492393677),(1483,123709823754385),(1484,4464630031477811691576),(1485,38689094629935189986885658),(1486,4722780864068645937214),(1487,436899197137535038),(1488,693282995252667918627511648273),(1489,127007620407462),(1490,1121520016703504534),(1491,7121285483450149871763),(1492,11806208975238510936093),(1493,15906611372),(1494,916185041101049062167285293083),(1495,8117436689975294009492),(1496,199019188731978),(1497,1121528813870252208),(1498,10551947470165694996502),(1499,27506272503542194532073478),(1500,123709622419609),(1501,132505110650929),(1502,62480206769714182103696266515259326489),(1503,1558295504151109661),(1504,132506722214096),(1505,8523206506205483950226),(1506,86441664356061815668711446),(1507,47524079486250547640523421628393570336),(1508,2140056527769685803014),(1509,1040449725517127830),(1510,1558298803491651610),(1511,114363102093451),(1512,105559626096671),(1513,104879037654952797627154464),(1514,316941969865886788397945847837),(1515,1040455772025503878),(1516,716158662482206859),(1517,34156139369260889183739936),(1518,986375739837333638),(1519,106115221495953),(1520,228707009282110),(1521,38689205319405180889071645),(1522,279798327893830694733579763729),(1523,106115422945437),(1524,1711434386572714076),(1525,4722789853673566847002),(1526,12482633771),(1527,114363102478471),(1528,932356186828890247),(1529,10670530575),(1530,136904768421977),(1531,8486475169637500305608),(1532,8486466158589753508040),(1533,75264635363109005894017224),(1534,1121520017039089872),(1535,118210050646163),(1536,1121523315976634537),(1537,8560329705974331457736),(1538,1040455772629491847),(1539,1121530463808970968),(1540,124524082223690521716064288),(1541,106115221545129),(1542,279803768429039432424491483185),(1543,12765561280205473407007),(1544,75264118786712700272099528),(1545,123709689503900),(1546,21269615559050743809829540848082346001),(1547,8117540284311528013854),(1548,27506272503543844001349638),(1549,126449676312647),(1550,15101239504),(1551,98416425255046),(1552,1040450275608510671),(1553,1121528814205984976),(1554,1531994),(1555,86441110967250403264249873),(1556,6774859662702258768415708425093199),(1557,104577949884669811864715279),(1558,8523377664984039940300),(1559,981899081869263046),(1560,132506722107596),(1561,1842020078430904330),(1562,1012721393541556220450100592650),(1563,224306882388040),(1564,38689611147776452572176413),(1566,990879339733221515),(1567,106114483200145),(1568,119861331779735),(1569,66498742214450520209424524),(1570,123708816728209),(1571,1842029975445053484),(1573,123709756670152),(1574,102266997956777),(1575,1121528813870358736),(1576,7084401001952498221200),(1577,9187573055923462873301),(1578,38689094494794762149904406),(1579,106114617319485),(1580,12952510513),(1581,136903225057464),(1582,130870942632534542473691168),(1583,38689906295681632461873181),(1584,58337570675922776699854991),(1585,4722722293080878473238),(1586,136902151184556),(1587,8929206034601757237383),(1588,114856845130852397012713521),(1589,118761684787223),(1590,716152614832693382),(1591,87420973490319),(1592,225331384385924658206408327174),(1593,8855148803289835233310),(1594,1666466560019808338),(1595,34759827421229969580310534),(1596,118208171483271),(1597,86441406115155032525709329),(1598,869298643475431581),(1599,869298643810885777),(1600,4169455099202062680104),(1601,124526480408516941180502096),(1602,8855306451275415355536),(1603,12953518141),(1604,132504104689837),(1605,508963938806399038),(1606,1657395039200673872),(1607,103916265373864),(1608,75264524642109967228846280),(1609,35725598775337662270839568324890976282),(1610,1558295504352436253),(1611,1040437628540108969),(1612,8080516174183870578843),(1613,129662016957052695708631120),(1614,7627077366491404415415201427030088),(1615,972895731106177177),(1616,87421240958991),(1617,1711438234930520156),(1618,716158662817693830),(1619,856719797112265680849350508615),(1620,8929206035155875692742),(1621,1085494518957547718),(1622,132504104698001),(1623,8560329705974532849870),(1624,132506990485703),(1625,1085495067505336465),(1626,12322848430735546228806),(1627,1012735900909727103666564030482),(1628,130305953980587),(1629,116009685147786),(1630,986374640459923590),(1631,916177787583101432530488442964),(1632,199018182058061),(1633,2596448045517117281951610592264224),(1634,11879637135),(1635,2398342468351354470426),(1636,106115489955993),(1637,127008761258150),(1638,1040450275608019079),(1639,13577348635934797389872),(1640,124524082079557739037982752),(1641,118207768879242),(1642,132506252443860),(1643,423374103060545568),(1644,1044962122310992040),(1645,132506990280785),(1646,114852675774858779662188601),(1647,10403111055),(1648,132506252443863),(1649,1089990971021205705),(1650,8929264583050610270409),(1651,132506655137993),(1652,118761684885527),(1654,116008611340426),(1655,121510733349021),(1656,132504104665233),(1657,13577884615420161097793),(1658,136905439715529),(1659,66499000730108219589451930),(1660,11142549525300135714843),(1661,136901546647641),(1662,133055068405939),(1663,7969961829221803311238),(1664,9187523510829668040878),(1665,12618090908207934595091),(1666,1414163272303001647),(1667,136903762043084),(1668,1121523315976560841),(1669,136902151110809),(1670,1121529363693281496),(1671,1121529364297220297),(1672,1085463728873529489),(1673,1121523865061171353),(1674,96718788228421268221132832),(1675,202317723467824),(1676,38689906390261073732845630),(1677,132502963167313),(1678,132506655072457),(1679,106115557032093),(1680,1657386792259428431),(1681,1085473625619234989),(1682,113810125045905),(1683,1044962122311327951),(1684,8486479672687237652682),(1685,1080981022584717456),(1686,1612351895497400390),(1687,1121515068766748853),(1688,113809252556943),(1689,716158662213771398),(1690,8043712770123626700938),(1691,1085463728873414795),(1692,64383048328715367900954771),(1693,1711434386572542012),(1694,59485062437019035034756677438475403335),(1695,38689094494803559316799526),(1696,1842034374364004401),(1697,777460801270952862130324717608),(1698,1612398074985767010),(1699,121510599155912),(1700,127006881923177),(1701,132506722107595),(1702,9187564043225576104141),(1703,1121528812595175628),(1704,1085485721589465289),(1705,113810125037703),(1706,102266997989527),(1707,1085495067505270953),(1708,1117015867454570701),(1709,111611101692043),(1710,113812742332555),(1711,113812742193227),(1712,121510196502728),(1713,72846267097939996992471174),(1714,136904834941030),(1715,132505111461993),(1716,886437913989574825051809439842),(1717,1121529363625943209),(1718,1121528813870399662),(1719,1630356946144419851),(1720,1089990971155439762),(1721,8523368657784717525126),(1722,1040449725315375251),(1723,4169319977467668209678),(1724,134702590951592),(1725,21270102383924464616588045829473239072),(1726,34155991763780352463994912),(1727,12618090910408166268950),(1728,423374103060561962),(1729,986402131471908998),(1730,74961702832842558601289880),(1731,1558296054712623130),(1732,4722789854223926640666),(1733,8892375600151817486536),(1734,1121520016837714127),(1735,1121523865262686420),(1736,1121523865061171369),(1737,106115557187752),(1738,134706416525492),(1739,9187568547375093317812),(1740,106114953126033),(1741,1013428676367556761),(1742,113810125013137),(1743,4464639049123836264488),(1745,104575551798932480008347677),(1746,1121502422772441273),(1747,693632412302975005),(1748,96768164479022),(1749,1116980128896524377),(1750,869290946491195534),(1751,14020102016151365050397),(1752,4464621032526035189812),(1753,103916399558813),(1754,1842004685268148230),(1755,11806461178467313950752),(1756,114859759193963849717293088),(1757,38689094508320405579890717),(1758,123709890822301),(1759,96718788228419618550841369),(1760,1819489987075645487),(1761,716150962343518254),(1762,792729752825897095),(1763,1085463728873414798),(1764,113809185431598),(1765,1085463729074946190),(1766,788217356300238983),(1767,986375739837407374),(1768,87421443227783),(1769,932356186829086859),(1770,981904030141407378),(1771,1035924132972314758),(1772,968361341193633816),(1773,10469744731),(1774,896312544523829383),(1775,79172421034033),(1776,837766299459616934),(1777,1085463728604979342),(1778,1044962122311000233),(1779,102815008792718),(1780,936862535235526815),(1781,106114214731921),(1782,106113409425553),(1783,106115490029721),(1784,106115020071065),(1785,1013423726149181585),(1786,990894734506696851),(1787,106115221594269),(1788,235301998436383),(1789,7674741834561635860620),(1790,128108541042822),(1792,1040428282691272873),(1793,716150963417391185),(1794,66498447057536491931697290),(1795,1414180314733207581),(1796,106115489931431),(1797,981870484633411611),(1798,86441553689108172293513230),(1799,1040448076048335047),(1800,614090803336724210853124178064),(1801,1008893188419747873),(1802,1121528814205984944),(1803,1085481323207401670),(1804,181972664418344),(1805,972895730300936330),(1806,15975159617400802197518),(1807,7600842272124739649670),(1808,6862977008377401524359),(1809,100949106403997718168330257),(1810,837765749099683982),(1811,557138306461838821665126088838),(1812,1711438234930085933),(1814,8486470663288824971407),(1815,74962293182698311858643142),(1816,18438037404183536125165574),(1817,118208171458695),(1818,1094498969097773234),(1819,7932816108707785031814),(1820,708167594684214036332414230542),(1821,1040455773166624934),(1822,120407194738827),(1823,1040449725651321031),(1824,8523413693780991524998),(1825,977399330801049742),(1826,127008760782983),(1828,1121528813870399654),(1829,1013431426220679325),(1830,123709555335325),(1831,1040445877024710791),(1832,1013429227130282184),(1833,1121520017039106255),(1835,1049465171377447046),(1836,1035947225669755014),(1837,1121528814205796553),(1838,927828394320977935),(1839,111225898279992691517685777),(1840,102815008669830),(1841,10603716655),(1842,3579091739248066805792),(1843,102815008792726),(1844,7600896314770914394139),(1845,106390194929471083826642973),(1847,1657386792527921232),(1848,995390085313699978),(1849,1035947768780972122),(1850,133055739748507),(1851,1008926177123631179),(1852,96217938968711),(1853,96217938993287),(1854,120407194804371),(1855,1523775),(1856,36573585135081780064796704),(1857,106114751766574),(1859,6936818043812565958802),(1860,66498447197157976588845200),(1861,842260551761551502),(1862,96217938935951),(1863,36573585135079581041541152),(1864,101716571013289),(1865,4722776354421503148046),(1866,6862981525173181931655),(1867,9150593952648576835612),(1868,58491062391922126438627389958469173280),(1869,1085495068646342832),(1870,711654509138894875),(1871,12886425663),(1872,85768417288283),(1873,1085491220020134100),(1875,9187577554024525258919),(1876,6862891406993494630427),(1877,968383331963191431),(1878,8117553800061904306330),(1879,13651108585133172252722),(1880,1532018),(1881,119857237205085),(1882,1089984367642452046),(1883,1013429777423040668),(1884,1103505618395398300),(1885,4908912642396202648349303235002568),(1886,131957033476281),(1887,1630362445313171503),(1888,1121523315976298665),(1889,65894353330339971014918343),(1890,1013423729169260689),(1891,70124486651089690659840030),(1892,569519219266552935536223912070),(1893,15033958529),(1894,132506252288153),(1895,117657944973335),(1896,117658348617751),(1897,118761685573767),(1898,1040450275608486038),(1899,9150566911255912357917),(1900,74962256293718159898493070),(1901,1008885483583037465),(1902,136905372336297),(1903,136902151209113),(1904,1121502422637977753),(1905,131955220553809),(1906,9187451438390478045365),(1907,1013430877001801935),(1908,123709488234700),(1909,68009899714159784504950952),(1910,113260301246479),(1911,113259361722383),(1912,75264524642109967430238414),(1913,87421443252359),(1914,27505239328232134236430353),(1915,9187568546825404866761),(1916,199027511091242),(1917,13651108582381641228307),(1918,29319808698814942073315345),(1919,1085495067438088337),(1920,233104049160251),(1922,87421510344839),(1923,792320314938127972792055226400),(1924,1121523315305357481),(1925,9187311814154826997899),(1926,114910240563337),(1927,136355549028417),(1928,11584825526706189361181),(1929,1013431426757140633),(1930,106115489980561),(1931,106115489964177),(1932,12322888959833724805134),(1933,12765561280205808951325),(1934,932347937874485393),(1935,7708226811946639649682388093968432),(1936,6936682921528617214091),(1937,6125540258811087567217190901202984),(1938,96217939001489),(1939,233653469462570),(1940,12987016787981838319633),(1941,932341891634380939),(1942,8523413693231168536719),(1943,716156463190515850),(1944,87421711687819),(1945,316949224232528776009641082936),(1946,1085487920612253835),(1947,1751932692720738310),(1948,1121530463808970936),(1949,1121530462734917785),(1950,9187564043776405405867),(1951,508960640271343658),(1952,1441249191900176440),(1953,123709555335313),(1954,1013428677441200273),(1955,123709554925713),(1956,123705595469969),(1957,136905372278951),(1958,7708172342583914874185374192984090),(1959,869290945081884715),(1960,232750863449850680044907839502),(1961,1121529912375124149),(1962,123709555376273),(1963,96720596293068917616107552),(1964,29319808793396580555415574),(1965,123709823746201),(1966,128108541042831),(1967,12765583798204147130397),(1968,1121528813467541680),(1969,136905372737756),(1970,130869134838088025434701841),(1971,1085489020795486384),(1972,1085495067438227601),(1973,17833574498879822037737478),(1974,8117553796209653702795),(1975,1121528813467566281),(1976,136904298856652),(1977,1121520017106133149),(1978,136904298856605),(1979,1823983689688825871),(1980,132506252443793),(1981,10588710347877613125646),(1982,12765561280205808951327),(1983,38689869442727530419699754),(1984,4169387534761419202592),(1985,86441553765684210439553055),(1986,227057741840443),(1987,19646963250823612227272719),(1988,136904298954956),(1989,1121524412400894064),(1990,79169199677487),(1991,936862535503691847),(1992,792727003308638254),(1993,1414163272302805003),(1994,136905372278833),(1995,927827290380312637),(1996,1121528813870096557),(1997,932341341542989959),(1998,12765664862997775114269),(1999,1121523314097201318),(2000,131956428775520),(2001,8043708210992957235217),(2002,869295894763380881),(2003,708130115142863273691581767702),(2004,34155512067353146827186193),(2005,34155622684767196247613472),(2006,131947905556559),(2007,981863890114289680),(2008,8855419025868774957083),(2009,27505977261037230997348366),(2010,316941063171404971189557518358),(2011,8043708243427744768027),(2012,1085497268139008167),(2013,1121528813870317752),(2014,225330477396380492665574211590),(2015,129660651740331165289259022),(2016,3579087224651779645480),(2017,102260688543771),(2018,8117490716677812420753),(2019,86446239810705904330080287),(2020,864776900026572833),(2021,995412625906122888),(2022,940906973449774146599471022158),(2023,8006828266634064593036),(2024,7969952807728763314312),(2025,544751652698615851515485831316),(2026,1824007880823758854),(2027,864778000343506977),(2028,8043645193034236928064),(2029,132506721984685),(2030,1558295504352436235),(2031,1835137),(2032,8302025745498138820762),(2033,8855364976073895190575),(2034,94909827262565352731508783),(2035,1080966172666880043),(2036,63),(2037,1085473625619202216),(2038,8855148809893817745441),(2039,226506979377212),(2040,106115422855313),(2041,8855301930079440609313),(2042,711654513232846881),(2043,58491062362195244701993486051009331232),(2044,106389641527148872540086289),(2045,1116978477548707933),(2046,1080949679992873053),(2047,47690922637158718621532428028172795918),(2048,136902151053457),(2049,711652313672720417),(2050,114856808228357050339016764),(2051,5801244562770927887930891243347982),(2052,1324114368828596230),(2053,1008927827197329617),(2054,34231393810884068181906870472183898134),(2055,47524079486250547640262190856686264342),(2056,316946805790553200696800821280),(2057,47524322875161557932398246693529968662),(2058,9150593986187239162008),(2059,8117553796212875042955),(2060,8523373161384681005198),(2061,1085494515601866921),(2062,132506654875817),(2063,72846304009446391815987376),(2064,869295894964797597),(2065,4464621029226762076222),(2066,1657386791789264913),(2067,708167594684214036332414230550),(2068,14020606479782770327612),(2069,8855328947281171587153),(2070,113810125070475),(2071,7895909108658951888924),(2072,111611101716619),(2073,53198934853679317580349574),(2074,932332544376094859),(2075,788217356501532811),(2076,86441553689107622403383310),(2077,8855446057364291846193),(2078,86441664356061265778647062),(2079,123709018439833),(2080,132506252443801),(2081,6937153602757642903437406078885910),(2082,8264843959342521901081),(2083,8043428996612623147089),(2084,7084234350619175419937),(2085,932356183070220359),(2086,7600923336364719194145),(2087,15089729419809256800296),(2089,1085484072322023622),(2090,864776896872423488),(2091,34456304550111119189278738),(2092,684626314707607585),(2093,8117553796213210980506),(2094,118211594076249),(2096,4169378535808904429585),(2097,936862535571259531),(2099,1711429986982305821),(2100,1657430773328379965),(2102,208923316158524),(2103,968370137823649937),(2104,7600743172038122463310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a454f85e92051 0x2e7481449a989fe 0x2cac7f1841f0796 0x3f9a501c76b060a) (w 0x1fa450182eb1a2e 0x2f843b48a691576 0x24b473f89370ed6 0x163c29488a709fe)) (q (w 0x13845b7852108de 0x18ac32f87db011e 0x2dc4207862907f2 0x1d44300880d1146) (w 0x35e06b86f4881f 0xafc41f827f0fad 0x156c29d827b1b72 0x203608784130ebe))) (q (q (w 0x228e01480250b29 0x37a49bc2a7198d 0x256c501c6c50eda 0x13fc4b1890512ba) (w 0x241c6c3890a955f 0x28e454f83bb07b6 0x13fc70590270f82 0x23fc501892695bf)) (q (w 0x280e27f8921123a 0xeec4d4880d0771 0x29a451c83d30ee2 0x20363e087bf100e) (w 0x13fc5018e0b1c72 0x24f461388d49353 0x24f404d88d496fb 0xf4c3b88af89713)))) (q (q (q (w 0x1efc40387c114d2 0x1dac3b6899495f3 0x2036019880c9877 0x1d4444b82a715bd) (w 0x38d2624c4ff0a3a 0x307c0668b090cfa 0x12040d04cc78ea2 0x104c18283851c02)) (q (w 0x12061e9877104f6 0xcc471a867d12f9 0x201c240893b06ae 0x409c56f87bf053e) (w 0x24b466380091112 0x2d3c2b986011892 0x16440a28bf716e6 0x245c28e87511036))) (q (q (w 0x3adc2b2858f0f6a 0x120627f840f0cbe 0x222611d8231119d 0x19e41cc8fdb04c1) (w 0xd5c6cd8e351c4e 0x2d840ad88891276 0x103c3a889170902 0x2fdc5b98b4f0ae6)) (q (w 0x14742b2858f0b22 0x120675b87b50cbe 0x23c0538b911259 0x25ba5a7c4ff099e) (w 0x2abc5a78fcd0eda 0x203414f8a69106a 0x409c56f87c10f8a 0x203627f8a031c16))))) (q (q (q (q (w 0x23c447a86c501bd 0x13fc501822d1fda 0x29c6d6892c81bf 0x3ffc10e4adf811e) (w 0x38d433e893d15be 0x2abc06f815b06ae 0x30ec48083db0462 0x10bc0a2880d1036)) (q (w 0x15dc30086fb0ea2 0x56e27f8a031c16 0x19e44fe811b1c69 0x16442c787510e86) (w 0x56c290467d8aca 0x13845b9840f0902 0x19f42c785910cbe 0x3ae43da856517ee))) (q (q (w 0x69c552415b9d6e 0x120648c89511206 0x120233ec8851b0d 0x15942c7842f02b6) (w 0x180432f8eb709c2 0x197a0adc40f0ea2 0x56c240c62916de 0x24845ce891c901b)) (q (w 0x13fc0da85e8910b 0x2614811898093fb 0x215c44289fd1306 0x14a4387867f13be) (w 0x11bc453858f1876 0x13843a8881b08f2 0x180432f8dbd09fe 0x24e4406840f02b6)))) (q (q (q (w 0x21444fe415b8ea2 0x9ec49d440f976a 0x1494805470f9022 0x8944518a40901b) (w 0x1bd2442c15f0452 0x216436188111e82 0x13fc1e985e70f32 0x28cc61584d08f33)) (q (w 0x2012453c4ff1532 0xf4c40388b118d2 0x14a44cc88a693fb 0x12242af879913fa) (w 0x24f4442893b1282 0x3b2c31886010f33 0x32ec584488582b6 0xd0c74690370452))) (q (q (w 0x57c463499984be 0x12ec37a8999074e 0x1594386862d0e8e 0x1aac35488f30a92) (w 0x18c43a88885189e 0x1c42442cbc102b6 0x58c1ab8e350e5a 0x163c2c888f30cf2)) (q (w 0x22544f446798ea2 0x12242f388590fda 0x14a449e894109fe 0x1d1a33cc6010cf2) (w 0x313c479870d18ca 0xc14198892d0cf2 0x22145568bab0dea 0x19e65e0815b0c62)))))) (q (q (q (q (q (w 0xce2386caa90f31 0x23ca19ccaad0682 0xce43868c4f1356 0x18045e086791e62) (w 0xce652a815b0c62 0x14942b28f3119fd 0x295419c84b50c5a 0x132a19cc15b0c62)) (q (w 0x122454c8a33194e 0x6d4649452589fe 0x250c27f8033122e 0x245a33cc6011282) (w 0x217c5198489181e 0x250427f89431fee 0x3b2c33c470d9552 0x56c19c89ed0cf3))) (q (q (w 0x25a477e88da8e5b 0x1c323ccc96b123a 0xfc46f8841d0736 0xcc44968799159e) (w 0x3b6c491470d860a 0x2b3a3ccd00311ee 0x1c34442c7991be2 0x1cb45568bab0dea)) (q (w 0x203419c86310c02 0xce433c470d82b6 0x41344b5467982b6 0x20365e889428e5b) (w 0x245a44ac23f12b9 0xce433c880d901a 0xa64130433982b6 0x33c45b38acb0cf3)))) (q (q (q (w 0xce4463c341187e 0xce60ad86310e1a 0x262446f860d0f25 0x1494604470d92be) (w 0x13fc38689af11e7 0x25744d787928e1b 0x1c344bf88dd1306 0x3cc452a800a8e1b)) (q (w 0x1c36765893d0e1a 0x25ac4ad825311b5 0xf4c30690609333 0x26ae4af898911be) (w 0xf4c1298b2d11c1 0x6f43ed88d2954b 0x2a944b1800b1a2e 0x2572552c8871162))) (q (q (w 0x2a92554c8dd04a6 0x26bc5548a550a4a 0x3fba552c9991356 0x34cc5524aa98a4a) (w 0x18043b3870d14aa 0x1c360ad83390c62 0xc5c1af810713ed 0x104c5da83b904fe)) (q (w 0x20444eb879704f6 0x6d41e99005117a 0x24744b7896912b6 0x2cb218bcecb0066) (w 0x248c1e98c0f147a 0x257c4c4897f1cee 0x23ce27f88f28773 0x23ca4fbc0331a29))))) (q (q (q (q (w 0x1bec18b89411f5a 0x2aa2552c3b91d96 0xf4c11f892709d6 0x303c54f8be09553) (w 0xcc2448aa91236 0x22544904aa989fe 0xee4552872d1552 0x3b2c19c86010e1a)) (q (w 0x3f8c4ed470d82b6 0xfe44d7892d011e 0x2c0de8f310fb6 0x35da44ac96b12de) (w 0x237c4b7c92d011e 0x6f479887db07f2 0x26ba4edc9890016 0x23cc4a04aa59a66))) (q (q (w 0x276c5528aa98ede 0x2b7e3b38a55112a 0x1afc0478f4f1259 0x220c46f81691f06) (w 0x216442a8be513ae 0x248c3628c0f036a 0xcc4c4897f1cee 0x12f419780f8969f)) (q (w 0x3e0c316808f125a 0x16444eb856502d2 0x20ec607814510b2 0x138427589af124e) (w 0x20ee30088f30912 0x20ec4c184eb1551 0x24f45a7876f0c02 0x20ee318860115be)))) (q (q (q (w 0x23ce3b38a551129 0x98401d839f0285 0x23c446d8df1187e 0x23cc48e8239047a) (w 0x93c47d48f392d6 0x3cc411288e102be 0x2cb2554c00b037a 0x22c43738adf98b2)) (q (w 0x23725c8c6c5110e 0x3cc41fc87db12de 0x2e44292800b037a 0x1dbc5528aa914aa) (w 0x25be3b38a5513b6 0x2cb43068c571259 0x220c4588b911632 0x303c42ac8551466))) (q (q (w 0x39dc491876d0d8a 0x238252ac98912fe 0x8e411e88fb1bda 0x14945c848fb924e) (w 0x14963b788fb09d6 0x8f447a8ded11b9 0x295429289210472 0x180441d88f312de)) (q (w 0x56c19c870d0c62 0xce63a8893882b7 0x56e3a8815b1271 0x20245198a691e99) (w 0x3edc4e689f7100e 0x25cc4788dbd0722 0x16f42dc83d30ee2 0x25ac4b4895b0b76))))))) (q (q (q (q (q (q (w 0x149627f80330c02 0x28cc2668bf31b0d 0x1c3627f84891532 0x201c0d58a331b0d) (w 0x24ec41dc27b1202 0x16e47b38dbd060a 0x23ce0ad86010cae 0x20fc0018435114d)) (q (w 0x6dc2ad853b107a 0x361c2f3875f0372 0x201c4048a3314d2 0xf4c7b3830504f6) (w 0x18b44af849f096a 0x18042bb848911e6 0x56c292856b0df6 0x2a82001c94109fe))) (q (q (w 0x56c0018ecb0b76 0x24b419988d88007 0x241448d8e07184e 0x3a74182803304f6) (w 0x216440889d70f2e 0x23720dbce9d1b0e 0x24dc613892d0666 0x24844ae8e0b15f2)) (q (w 0x36f40db83050066 0x180432b85b91ece 0xc14408827a836f 0x12d46078f6710b2) (w 0x25fc4af8e771246 0x180400181b70c5a 0xe0ad85250ad6 0x68c11287db15c9)))) (q (q (q (w 0x3e405b8a06836f 0x12f441d830514ba 0x10d63008635155e 0x10d229dca2b13ed) (w 0x16e432b856b1b7a 0x242c29d8dae886b 0x36f455086c50722 0x260c4ae898511ea)) (q (w 0x16ec30084350a77 0x56c3a885b90b7a 0xc0ad85251286 0xa7c523883a886b) (w 0xf4c4d48a37011e 0x12240198aaf1d3a 0x14ec3008dbd09fe 0x16ec2de85b90c02))) (q (q (w 0xee40ad86fb0aee 0x18042928003086a 0x90c483400382b6 0x16f42dc8dbd11e2) (w 0x240221ac96b12b6 0x28cc292c9411e36 0x24ec2af8aa113fa 0x16ec2de85b91b7a)) (q (w 0x250c0ad86010cae 0x14ee0ad8003086a 0x20ee51988b120d9 0x23c36283111101) (w 0x6dc1138911125a 0x361a0dbc1a30356 0xf4c24481b71076 0x23d4121890a836f))))) (q (q (q (q (w 0x16f43008dbd036e 0x36f455741b78b72 0x6de2dc81b71103 0x68c453cf251259) (w 0x28cc43f8d871632 0xf4c3628b2d1162 0x25fc4af89891356 0x10d4300853b036e)) (q (w 0x28da0dbc15b0006 0x14ee27f84891d3a 0x14ec49082311215 0x8b448d453b87a6) (w 0x14ea43fc90511de 0xccc496887f054e 0x16e47b38dbd16c2 0x14ee30086570b7a))) (q (q (w 0x3d9c51b83331155 0x27b425a83d3036a 0x25fc4af8e771246 0x15ac300853b0c5a) (w 0x239a21ac4ff086a 0x37c501853b846e 0x16e44408f0f1b7a 0x10d41dc85bb0b7a)) (q (w 0x56c3008003036e 0x6ac1ed8a368007 0x6de24480df89fe 0x24f415389011282) (w 0x3d9c6de8331125a 0x56c30086570b72 0x37c43a085dc8773 0x3d9c19e82611bee)))) (q (q (q (w 0x2ab421384b51782 0xee431884358c5a 0xee6001815b0ad6 0x149441dca7b1075) (w 0x18042dc8dbd127a 0x361c1d98b2c8a4b 0x220c42b88b10d7e 0xcc78089df1376)) (q (w 0x220627f86c50eda 0x1b143b6885512d5 0x58c0b289da90ab 0x21546c381a3044a) (w 0x18c44bf896b1312 0x56c30083b90a4a 0x22ac50243b98006 0x24b455188971c16))) (q (q (w 0xcf41a083310d66 0x2f047b38dbd060a 0x1d4432b85bb0b72 0xee4001803302b6) (w 0x3d9442c452589fe 0x231c60781b511be 0x25fc4b58e771246 0xcc30085250c62)) (q (w 0x2502292c3b90006 0x280c705883b1b0e 0x18042dc8dbd127a 0x20ec5a7896a9077) (w 0xc0ad86010a4a 0xd045b045258772 0x16f42dc8f671b7a 0x22147b348558cae)))))) (q (q (q (q (q (w 0x18c431688c7096a 0x25aa42ac56b10aa 0x149442a883b14aa 0x56c30080030772) (w 0x1944387886a8007 0x13fc3b785990c02 0x2a7c6c3895c8773 0x27a43ff87e707a6)) (q (w 0x68c0dd8e8d125a 0x57c1148225011e 0x23ac128893a8a4b 0x18c430083b90a4a) (w 0x3d9c182893d0c96 0x15ac325862d096a 0x22521dcc00302b6 0x376477982250376))) (q (q (w 0x26641288f3111e2 0x401445d8a230ca2 0x1dbc325895b07a6 0xf4c814470f89fe) (w 0xcc4e1483b92ba 0x225627f8599110b 0x3a344b18ef31269 0x23c0dd88271552)) (q (w 0x57c2928229044a 0x193c386885e8a4b 0x12242928ff309d6 0x326c45d452589fe) (w 0x260c41d84eb104f 0x2254292883b89fe 0x18041dc870f0b32 0x56c32586310b32)))) (q (q (q (w 0x14da1dcc0030ede 0x192c4b4895b0e5a 0x25747be891a8a4b 0x217c4088a3304f6) (w 0x203427f865110d6 0xc14292876f0c96 0x12d43008f670b32 0x56c2b5864b0c5a)) (q (w 0xc5a292c3b90006 0x13fc44243178e5a 0x13ac4138b2c8e1f 0x13fc1e9823f124e) (w 0x246c2758a348e5b 0x13fc244872d12c6 0x149418b883b0e1e 0x1bec300876f0772))) (q (q (w 0xc325815b0b32 0x18c42b58434862f 0xe6c6fb43b98c96 0x14968008260886b) (w 0x58c552470f886a 0x26bc11282270162 0x28cc6c3870d0346 0x37b438785dc8e5b)) (q (w 0x1c3e32589af187e 0x1cb44c190692051 0x29a44328abb10be 0x1664387864f10c2) (w 0xee43b7893d09fe 0x18b421386310c02 0x56c2b580030c96 0x1dbc32843b9862e))))) (q (q (q (q (w 0x39744f487eb1446 0x3d9c1828331125a 0x16643008855118e 0x192c31684b50c62) (w 0xc5c0ad856b0006 0x2502387c4ff0772 0x217c51989171efa 0x13fc30085990ca2)) (q (w 0x209e56f8d168e5b 0x21944308abb14d2 0x23ec275864f1077 0x1664300872d09fe) (w 0xee4387876f127a 0xc3258631062e 0x3bcc652400382b6 0xce20adc22517b2))) (q (q (w 0x10a431640038006 0x1c946034317884e 0x23dc12688de8673 0xcf44db43b9a0b2) (w 0x26e45348cdc8c5b 0x1c3e27f8be11386 0x2c12396c23f1285 0x1cb448b4855870a)) (q (w 0x347c65688d48e5b 0x2206244888090cb 0x361a442c5190cbd 0x249a44acb2d147a) (w 0x2d6c4db48978d8a 0x8c429d48ab8742 0x22ee36289888a77 0x26da463c1a30449)))) (q (q (q (w 0x23ee13088f38652 0x302a49ac6c51631 0xdbc20e4937873e 0x26662448bb092df) (w 0x13fc11f8bd3181d 0x26ae7eb89429353 0x18ba28dc3330a35 0xe243c3462f884e)) (q (w 0x276e1888410939b 0xee61dc904912bd 0x244a4fec55f082d 0x90c4744a0387c2) (w 0x14ee43f853b1202 0x24ec4808231122d 0x23a61ff8f0690ff 0x23a2503ce0d1201))) (q (q (w 0x13b460a4a2b9456 0x28de12d901a946b 0x371251ac4ff1469 0x169c41e4a3d84da) (w 0x291e1358f9e907b 0x115622a826d0d0d 0x2cb252ac999124d 0x8f451a4a2b9456)) (q (w 0x15942b58bf6946b 0x29ee3b78fa094bb 0x235a550c57116b1 0x91c46848d78136) (w 0x2da45b64aa391fe 0x2aa627f8b9a954b 0x3aea444c8891545 0x29760018bf714ba)))))))) (q (q (q (q (q (q (q (w 0x3392551ceb512e5 0x85a557cdbd0ff2 0x13fc10d421789fe 0x15fe27f857e8437) (w 0x194232ac4ff0ca9 0x13fc10c465189fe 0x87627f821c8433 0x17a22f5c4ff0bd5)) (q (w 0x13fc2f345e989fe 0x194e27f86528bcf 0x160a327c4ff0c9d 0x13fc2c2458389fe) (w 0x160627f85808b0b 0x27c22f6c4ff0bd9 0x13fc26649f189fe 0x133e27f84ce899b))) (q (q (w 0x1f22268c4ff09a1 0x13fc4d047c989fe 0x270e27f89c29343 0x18ca533c4ff14cd) (w 0x13fc5cc463389fe 0x2be627f8bc495bf 0x317a4ddc4ff1375 0x13fc4e04b0589fe)) (q (w 0x1f5627f87d49383 0x2f82462c4ff1189 0x13fc4ef4b1989fe 0x1da627f876893bf) (w 0x2faa5a7c4ff196d 0x13fc62a4b5b89fe 0x1c0627f870096d3 0x10f25ccc4ff1871)))) (q (q (q (w 0x13fc65a443d89fe 0xff627f83fc9737 0x28425e2c4ff1851 0x13fc7c24a1189fe) (w 0x110e27f844297a3 0x27125e9c4ff19ad 0x13fc6c049c589fe 0x12a627f84a897c3)) (q (w 0x322a5f2c4ff1b45 0x13fc4e34beb89fe 0x2fce27f8d18938f 0x1e52604c4ff1b75) (w 0x13fc4d9479589fe 0x1ece27f87b29367 0x22d2514c4ff1451 0x13fc45948b589fe))) (q (q (w 0x26fe27f89be9167 0x3a02605c4ff1d1d 0x13fc7804c1589fe 0x30ae27f8f3e9853) (w 0x2c9261cc4ff1e99 0x13fc5624b2589fe 0x312627f8f80958b 0x3d42497c4ff125d)) (q (w 0x13fc7bf4c5589fe 0x317e27f8e6498af 0x15e2634c4ff1a7d 0x13fc250457989fe) (w 0x322e27f8d888943 0x3eaa0bcc4ff02f1 0x13fc5024c9389fe 0x326e27f8f32940b))))) (q (q (q (q (w 0x278210ac4ff0429 0x13fc82149e189fe 0x190627f8640994b 0x404a653c4ff204d) (w 0x13fc81e4cb589fe 0x331e27f8e6a996f 0x2b8266bc4ff1d31 0x13fc8064ae189fe)) (q (w 0x339627f900e99bb 0x13e25f1c4ff17c5 0x13fc66144f989fe 0x2a2627f8a889987) (w 0x40424b8c4ff12e1 0x13fc6bd4ceb89fe 0x274e27f89d299ff 0x3e9a68ac4ff1f69))) (q (q (w 0x13fc7fc4d1989fe 0x34ce7df89de89ff 0x297269fc85713bd 0x9c1384d7796a6) (w 0x36063558d909af7 0x3602697c39b1a5d 0x97435583a11b2e 0x36463b8893a9b13)) (q (w 0x245a6cbc8490b05 0x160442589d719ca 0x3686198892c99cb 0x98206fc61101bd) (w 0x1c945b543398672 0x1aa416c87430e96 0x2efa392cf611cb6 0x24044a0893d153e)))) (q (q (q (w 0x19f25b5c2170f82 0x23fc2658e9d0c22 0x247435b89211232 0x1d947058b6a8cfb) (w 0x1adc46b82148d6f 0x252428b8724842b 0x2dac10a8e688a2f 0x8945b08ed10cfa)) (q (w 0x1c441ab8d55023e 0x1d1c2b2893f0cd2 0x3ae475b8f3b180e 0x1d447b18d910eca) (w 0xc270851d1292 0x3644509865f155a 0x360413089491ec6 0x2d4c4a48d911ea6))) (q (q (w 0x339208fc5171ec6 0x1c70f8ed116c2 0x1c442948dd51882 0x10742cc8a4306e2) (w 0xcc46de892d127e 0x1cfc3a084210682 0x2f046a38d290cd2 0x25246c88751189e)) (q (w 0x195c2e785cb0b76 0x172c59b8f63023e 0xc0208fcf63023e 0x856138897d019a) (w 0xd5e17d8f5d05fd 0x12244c08f1912e9 0x2ed47544517899a 0x133c49e4657842e)))))) (q (q (q (q (q (w 0x19f63b689468cd3 0x292235bc09b0435 0x9463347258926 0x235e63584ce8ecb) (w 0x301c7dd837b0e55 0x2dae03b82029487 0x207a557c623155d 0xe9a2d4c5a90b5a)) (q (w 0x10bc26743a786f6 0x12241538a289883 0x1a747a5888a9453 0x31ae335868698cf) (w 0x197a672c0af09b9 0x12ac3734d559ece 0x13c442f88870ca6 0x1d1c35489ca9b03))) (q (q (w 0x29c26749cb8e96 0x138c30286529b47 0x36ee07783489b5b 0x1e326e2c1a50431) (w 0x3dec10d4dd5828e 0x1efc42f86549bb3 0x156408688149bdb 0xba613c82e8821b)) (q (w 0x14c00c82791c61 0x86417682eb020a 0xd944eb87ed0436 0x308c16c8bb29bff) (w 0xba61748f229847 0x204420b8dff0829 0x5fc08082169c0f 0x288c3274101828e)))) (q (q (q (w 0x382e3ba859f13be 0x682715ca4d0845 0x3f2718c2031262 0x82a71ac1991262) (w 0x275c3ea4e3981de 0x298c21a88fa9c8f 0x395605e8dca91f7 0x2cd272dc5cd1109)) (q (w 0x1f544dd88111162 0x39963b8803307a6 0x56c734cf311645 0x39ae5348b1882b7) (w 0x3f2143c009050d 0x64604182030322 0x39b603b81bd0405 0x2d6a649c3ff1925))) (q (q (w 0x2a6c2674b5b854e 0x266a54dc4eb0caa 0x266e1068e630626 0x23ba056c0ad0649) (w 0x2b2426f4e81846a 0x136c046806c9d0b 0x20be41784cc811b 0x214c747c02f1d09)) (q (w 0x3a662988aa890a7 0x17b2752c84902d9 0xb6c07e4ea98a62 0xcb44964eb585aa) (w 0x214642885ec9d97 0x248a76dc8731a59 0x98277ac8df1dea 0xddc5c58efd85a2))))) (q (q (q (q (w 0xc0c4964f018e8e 0x39644f18d289e07 0x361a4f1cc2f1a0e 0xb0c1dd4f0790ae) (w 0x157c49d42c38596 0x3c6633289449e1f 0x144c32e4f1b8e0a 0x3cce11b86449e47)) (q (w 0x24b279fc6591285 0x3aec2a54b7b96f6 0x6d442881689d77 0x33464dd8cd09e83) (w 0x24e27a5c0990431 0x14c42f44f4d93d2 0x28ee51d83ba8bd3 0x25427a7c5310b09))) (q (q (w 0x3a1232bcca70cae 0x11bc33f4951800a 0x2aec3b4446f9806 0x16940a68580994f) (w 0x3d7618f86e69ea3 0x1da46688abb13dd 0x3d86424858493df 0x3ef2384c7091631)) (q (w 0x183c30585ed1fba 0x2e7421d8431153e 0x14c424488791632 0x3d961f58f1490f3) (w 0x1f527bdc50f0de9 0xe407d4c5d98ba 0x2d743b44f7d8166 0x3dfe3158fc496bb)))) (q (q (q (w 0x41027c0c1bb1501 0x3a1a7c1cecd1b7a 0x181c3284f859be2 0x214e06388529f3f) (w 0x3f3a51ac4891469 0x1a8437b4fa181ca 0x20c28a80fc9f4f 0x7be1bb81ee8a2b)) (q (w 0xe9e3a183a70e95 0x1da27d5c39b0835 0x26ec4614fad9106 0xbea461c6c50eda) (w 0x27ea6bdc2ff1af6 0x124c7074fb58c0e 0x3ede28484db09ba 0x19527dec4fb0ca5))) (q (q (w 0x18242f54fbf89d6 0x3f361368f9a9f8b 0x1a0a7e7c31f2049 0x1a0e18086f709a6) (w 0x277a43bc28310ed 0x331426e4fd7906e 0x3f9e05c84dc9fc7 0x24ea5aec48916b9)) (q (w 0x12242f64cf399e6 0x250449e85311fdf 0x39ae73587609fe7 0x135a7fbcb530cb5) (w 0x2c8c1124ff9895e 0xbbc1538ac09fff 0x14440a500385da 0x2f9460781090aae))))))) (q (q (q (q (q (q (w 0x86400988570942 0x6945b489df0f8e 0x303e3ca89c308ca 0x13c00982a315e5) (w 0x1f1c5b482190776 0xcc58c8a3913be 0x166c2ce881ea00b 0x1dcc58b8944a017)) (q (w 0x227c5de4b179296 0x139440f4bbd900e 0xb1443b500d89d2 0x107c577841c90ef) (w 0x1dbc30b879495df 0x3f160d58fc4a01f 0x277a582c7151609 0x404621c8d979b2e))) (q (q (w 0x38ca809c8b31295 0xdac579501b8186 0x5fc140800f058a 0x86c0c084170202) (w 0x4061e98e6a801f 0x29fa140c7151169 0x351a162c4f309ee 0xdae26d84dd08e2)) (q (w 0x11c65fe85bb1aed 0x232a6bbc5cb0cbd 0x21be106886f0462 0x2c62007c00f0825) (w 0x2682209cd911172 0xdac7a14e6b8462 0x143432e850d0176 0x3eb67d686c0a047)))) (q (q (q (w 0x2402812c16d1281 0x173472850278462 0x2cda814cf430a1a 0x2cde7a18a3f1cb6) (w 0x33441f08dff11fd 0x24ea6ffc7d5125e 0x275c8035027a04e 0x22e46c887d51bfe)) (q (w 0x22e46c88dff12ba 0xc144968917204e 0x2e40478df3166e 0x40a428684db2046) (w 0x9841f38dee9173 0x24b43ea87ed1e9a 0x23c2e78c3b1fd2 0xcd41a08f4309b6))) (q (q (w 0x408c81488b90676 0x1dfa45cc50d060a 0x1db44ef4b3780a2 0x37fe1968e009be7) (w 0x22a50ac0b91429 0x22e07d80fd00b2 0x2812417c82f0dcd 0x1a9c24150078132)) (q (w 0x66c23f8b3c8d4f 0x24c47b34b3d832e 0x408e2758ac49ecf 0x2332813c665130d) (w 0xc4468b50378b42 0x36f46228f88a07b 0x249c44b86e49f13 0x3d3e21c8f4ea087))))) (q (q (q (q (w 0x277c824c3ff1275 0x25ec4c4504d9b22 0x41462b3855092f7 0x262282ccd710e8e) (w 0x410a306c9af0c1a 0x26be4dd87c9110e 0x86a821c3e1119d 0x391c0b4505f829a)) (q (w 0x28d63038a349c8f 0x15e2646cd911919 0x13bc26750618c0e 0x24f40ee8f74a0cb) (w 0x41ae233846ca0d3 0x1082836c4851761 0x2ddc50c5073865e 0x214c5434b778192))) (q (q (w 0x214e3a98a91151a 0x137272cc58b1cb1 0x2cb283ac4df095a 0x26482f5077957a) (w 0x23fc46788e71212 0x401e0d29006919f 0x3a6a82fcd17124d 0x124c26f46ad8d5a)) (q (w 0x194274dc0c708a2 0x1aac37b50798b3e 0x32e67280caa0f7 0x39f47798e3d0015) (w 0xcec1cf842299cb 0x246c11788d89cfb 0x35da444c889120a 0x1dbc6634d778a0a)))) (q (q (q (w 0x34662038d18998f 0x23a24fbc77113ed 0xac472a477b8ef6 0x39563bc8fbc91d3) (w 0x37127cfc76f1f3d 0x1de47df4dc58066 0x6de30881b69f7b 0x232a6c0c7791b01)) (q (w 0x1ddc4c748cb8066 0x263e3b58b048eef 0x2782502c4071409 0x101c65a49e1880e) (w 0x32d60198d14960b 0x26a224dc11d0935 0x1db451549a98efa 0x28a60198a289457))) (q (q (w 0x164268ac4071bb1 0x100473541238246 0x40601981009bb3 0x15e2065c0050195) (w 0x1dbc5f145798066 0x330e3b58cc297c7 0x1eb24e9c77313a5 0x2d8446743ff87fe)) (q (w 0x233e3be8cfe8f5b 0x2e4213bc03304ed 0x1df4387476d8eda 0x1df62008e068e1f) (w 0x303a1c9c7730725 0x2e426d4b918066 0x364420a4c0f8a1a 0xb472c44158812)))))) (q (q (q (q (q (w 0x1dce3b98c9a99ff 0x48a54dc7791535 0x1dac14041238236 0x4063b881008503) (w 0x1eb23bcc77919d5 0x3fa45e347ad9cc6 0x1006200870e978f 0x26418789a30431)) (q (w 0x268e16e86d68e1f 0x89264dc15d1b99 0x24c45244ceb8382 0x381e6f88aee9b9b) (w 0x2612714c3d91c51 0x107a489c913177e 0x256272cc323111e 0x14c45814e638ed6))) (q (q (w 0x260c50089809cd7 0x28424c0c97511ba 0x3efe2758a118d8a 0x40be4e2900f205d) (w 0x23d283ecfd71401 0x195432985a10c0e 0x3fd482288f6a0ff 0x3fd6303894291ef)) (q (w 0x82a822c0810411 0x76e0f081db00b6 0x25620f0cfd30409 0x10827e9c8ed0722) (w 0x28da840c261189a 0x1a02144c26f0512 0x38027dcc6a11f72 0x24b26f2cde5052a)))) (q (q (q (w 0x22ec5ae4325864a 0x29ee53d897f12d6 0x380611e84ed0f29 0x24ea108c2110999) (w 0x18245c850838842 0x421674e8c8a9723 0x2342843c7c70431 0x422648d8927063e)) (q (w 0x24f26f6cded0431 0xf84481508b8ef2 0x76c102490387a6 0x4236303896883b7) (w 0x384a847c4390afd 0x20ca848c7991be2 0x39447a1483386ca 0x3946609850d181e))) (q (q (w 0x362e2b589311b15 0x237a849d08f1289 0x3f24486895f048e 0x258c275895a9f93) (w 0x2a862b58aa0a12b 0x41ea84bc93713d9 0x333c4a5507b865a 0x30da667c947128a)) (q (w 0x4266328865509ce 0x3542163c465058d 0x11962238b1120c6 0x682831d0970f31) (w 0x14647c450978ae6 0x40a4762509b9eea 0x312e72d8c4aa053 0x31147748b471e89))))) (q (q (q (q (w 0x22c454f8c389e8b 0x3a744dd8b19210a 0x29344ec8b169d3b 0x3ea446a5085870a) (w 0x361a7d4c9471202 0x12242664d3f9a7e 0x39be3628e6ea13b 0x67e0cf83790331)) (q (w 0xfe19d803f0115 0x22e6c88cd11275 0x2df284fc5cf1f75 0x322a5bec9df0f8e) (w 0xcf47d350a1854e 0x3f0e7e189409f4f 0x25744c28b5511e9 0x23ba5aacd9112ea))) (q (q (w 0x251a851c95b0c8a 0x13bc7ae477b8ef6 0x429618886e69ebb 0x35ca853c5991f3d) (w 0x1fbc52484dd00ca 0x1fbe69e867280cb 0x343a3a7c74f0005 0xe6c3c84d3d8df6)) (q (w 0xa1413c86748f23 0x385425b8bb29ae7 0x42ae66a89eca153 0x11a423588630dd1) (w 0xf44504886e88d7 0x14fc2db859090c7 0x28263b788b490df 0x2712856c66512a9)))) (q (q (q (w 0xbc4a850af8b3e 0x254606483031bae 0x2a52858cdbd0cb9 0x3c946888e7b02b2) (w 0x20dc2684a958ce2 0x31e063892c9a23 0x27b2792ce5b16a5 0x245a859cfc9170e)) (q (w 0x42d649d88d50476 0x3a0646c8f831d01 0x8dc11d8f831199 0x181c7054e819d02) (w 0x2c40ae82229c17 0x894692849aa16f 0x93c4e250b98382 0x3c145c350bb89da))) (q (q (w 0x1a246a24f058382 0x258c5958d169a8b 0x42fe65386e8a17b 0x430618780990ef9) (w 0x284a861c3e1121d 0x1abe35786b308fa 0x39ae46e8e6b11c9 0x3abe4928eaf1241)) (q (w 0x2664708099124d 0x2fba862c0ef0401 0x3ad41fa50c7895e 0x430686087d4a193) (w 0x2e4a863c4b5218d 0x26745da50cb9e6e 0x9458050cd93ee 0xb7c25d82069603))))))))) (q (q (q (q (q (q (q (q (w 0x3045b142df810e 0x37f44be44bb800a 0xb4415d8acb000a 0x2a4c1988edd1af6) (w 0x1ec563806c96c7 0x2f3e0578bcf092a 0x197c51f84bd1771 0x3fde72d8ff6a19f)) (q (w 0x402108c2110bd5 0x4065e987950dbe 0x17aa36fc2871259 0xc4466850d190ae) (w 0x2d0612e8b40a1a7 0x102482489ef1815 0x1ccc31b49ef8622 0x3b6286acc5d1386))) (q (q (w 0xbe286bce4504da 0x2a17cc6810532 0x1cd437150d996ee 0xa02371c389071e) (w 0x26ec42f864f0db6 0x14ec81489aa8e6b 0x2fac49350299112 0xd7c0839004a1b7)) (q (w 0x31744df8b690636 0x1dc41e9803317a6 0x1dc651289f68637 0x349c71d86ef1fc5) (w 0x16ec32f4a25889e 0x1aac6ab874a9fc7 0x2e165c28bf69aaf 0x2c2a481631795)))) (q (q (q (w 0x406680c80c5017e 0xb415a8ae30d29 0xe9a86ec6870606 0x322456550df9706) (w 0x24a457b84f8a1c3 0x3a1227cc7511556 0x24a671d844f05ee 0x10845b38c890cf1)) (q (w 0x34fc4b54679a1c2 0x1dbe3b7902e9557 0x86c10b80951e6d 0x1c8424840958066) (w 0x20b43038615186e 0x329e653863e9a7f 0x2a18cc6910631 0x31e4798902f90da))) (q (q (w 0x36fe6df8f6aa1c3 0x364a7b5c59f198d 0x2e5c5a650e397be 0xcf435650e58cb6) (w 0x439e2e78d9a8d5b 0x38ca3cdc7830f35 0x2d4c8204e33818a 0x3dbc5a94ecd9d9a)) (q (w 0x207a7b1cf630c42 0x270c4e2860309ce 0x277c5118dad0b52 0xc2c1c68cd09edf) (w 0x35566aa865c871b 0x28fc7a188b91ecd 0x7ee0fd81a09e87 0x6bc5b481090bd9))))) (q (q (q (q (w 0x2f72820c9df10ae 0x1eec1634bdd9c7a 0x277c5f1900f18ba 0x6f43ed42c78c2e) (w 0x9ac19686828f77 0xcc433c46838d42 0x403e1788aca8cf3 0x15d2874c36b0cbd)) (q (w 0x2e6c80550eb8e4e 0x2d3e0a8857b169e 0x43b6611869d08dd 0x43be26f806b1d09) (w 0x3cf26eacdd50b51 0x169c4e14f3d8d3a 0x13cc12c889b103a 0x36dc3bb831509ee))) (q (q (w 0x137218ac9bb100e 0x270e37b8301024e 0x2ecc34e84d30cfd 0x43ce7b38480a1e3) (w 0x10246c8873118b9 0x43de11a86b6a1eb 0x287cc1b50439 0x27a41778361061a)) (q (w 0x1f1451c87e9077a 0xa9c10e8c550f82 0x6c40d687828003 0xc2413480010fbe) (w 0xa9c68a89e1061a 0x79c0f28d3a8003 0x79e17a892c83cb 0x3d5a177c2fb1259)))) (q (q (q (w 0x1b0c42c86f51022 0x18445cc81ab0bd6 0xf6c459430d87a6 0x315638a88c293c3) (w 0x2e1268ac30f1199 0x2c9c32c8ea30a7e 0x119621484649eaf 0x132a032c44f00c9)) (q (w 0x293c5a944cb9fae 0xf4c42a89f6949f 0x3f5e332899890ab 0x1ada527ca4f0005) (w 0x29fa87dc09b11ae 0x2f62302c6030c0a 0x3c643834bd995fa 0x43fe2988940a1fb))) (q (q (w 0x26123bac7750ca9 0x161429888f50b4a 0xa9c80351018b06 0x24b448088d51272) (w 0x2dbc7ba50079cfe 0x9406751038c52 0x4416112822715fa 0xe6c3b5c76b1295)) (q (w 0x441e6c883e7083a 0x3224130833d1599 0x364261dcd911876 0x30ec1d0867d1fd6) (w 0x19f261dcd91220e 0x30ec2109107159e 0x24e261dcbed1b22 0x10bc34f4feb984a)))))) (q (q (q (q (q (w 0x144c2e78b288d3f 0x2d2c49e4b299eaa 0xb744808941036e 0xe841308d1f1ec6) (w 0x36447ef8c3b0ed6 0x1bec3aa4b4b86ee 0x3d8c731811f0eab 0x10847ef8b4b1cc6)) (q (w 0x3694210411f9b22 0x47e3b58d91023e 0x47e08f841f1b21 0x23c5a5c50b09b5) (w 0x37c3ff893d090a 0x24e448081ab036e 0x10741e583e707e2 0x2b3c7b1839b1282))) (q (q (w 0x3f7c61d811f060a 0x38ba06fc76b1b22 0x47e35984730a0e 0x89a283c6891ed1) (w 0x19f20efcb7903be 0x343c21640df81be 0x3dea5bccf531a5e 0x26c5004c3b8682)) (q (w 0x31947cc8d7a9403 0xcc4210841f0c5a 0x1dac6c880df125a 0xb446324d0f8cfa) (w 0x343c3b58421083e 0x37c4968d910662 0x2bf40ef40df8cfa 0xb474242d18452)))) (q (q (q (w 0x28645b28229039e 0x1d4c6098e110192 0x29bc20e82610736 0x19f61948323065e) (w 0x15544a58ca7128d 0x304c2ec84e11dd6 0xf9c20e839b0ea6 0xc1412e825f06ba)) (q (w 0x37c1e181710cfa 0x1d4474c89488ed7 0x366430891050346 0x19f406f893f1282) (w 0x5c40f1876b0786 0x1d5c5f943c38ea6 0x1da444186bb173a 0x19f606f84891fd2))) (q (q (w 0x37d23a8d08713bd 0xfb409a82011ce2 0x2d823abc25f0386 0x1d5e3ab888914ea) (w 0x84219ccc230671 0x103457042118912 0x221c34884e90dd2 0x3c7a206c0df1376)) (q (w 0x10441c4838f1902 0x1dae40f8d4101be 0x1d4606f80a70ea1 0x342a537d07b1259) (w 0x37c4ed4a75865e 0x85610a892c93b7 0x2e7616b82d50281 0x320606f8fc316f9))))) (q (q (q (q (w 0x2fca3dbc5310f6d 0x343e06f85310e2a 0x37c30786cf1169 0x2edc05084cc8d9f) (w 0x22d621d84311832 0x405a5dbc2331421 0x250260cc49919de 0x185c45f4d418c22)) (q (w 0x24f44a389011286 0x16ec6978f549b23 0x1c4638889489a5f 0x19aa394c6fb0e51) (w 0x37c20b466b8df6 0x104606f8410882f 0x15421acc6fb06b1 0x37c32a45518df6))) (q (q (w 0x194606f86508cab 0x1cf239dc0df0e75 0x37c39b473d81be 0x1ce606f87388e6f) (w 0x152a29fc53f1291 0x1bec2a7454b8df6 0x154e37d85528a9f 0x1b9a2a4c5491291)) (q (w 0x37c3ad46e781be 0x1d8606f87608eb7 0x1d72372c0df0dc9 0x37c329475d81be) (w 0x193e06f864e8ca7 0xd6a3afc0df0ebd 0x1c8c4a4435b8df6 0x1ba606f86e88e47)))) (q (q (q (w 0x1f22510c0df1441 0x1bec58e47c981be 0x27ae06f89ea963b 0x32a25a8c6fb16a1) (w 0x314c4a44ca98df6 0x26ee06f89ba98a7 0x32724e0c0df1381 0x37c3ea4c9d81be)) (q (w 0x231606f88c48fab 0x277a58cc0df1631 0x37c3b449df81be 0x2da606f8b688ed3) (w 0x2e62380c0df0e01 0x1bec67a4b9981be 0x338e37d8ce299eb 0x23226d2c6fb1ded))) (q (q (w 0x37c5e848c981be 0x101637d840497a3 0x1ac24e2c0df1389 0x1bec68646b18df6) (w 0x37d637d8e749a1b 0x271a708c0df1d25 0x37c5f949c781be 0x38be06f8e5e97e7)) (q (w 0x3022471c6fb11c5 0x37c3ca4c0981be 0x18f606f863c8f2b 0x35aa43ec6fb10f9) (w 0x37c4df4d6b8df6 0x365637d8d94937f 0x2c9261cc0df1871 0x37c4974b2581be))))))) (q (q (q (q (q (q (w 0x315e06f8c56925f 0x15e2634c0df18d1 0x37c631457981be 0x128606f84a098c7) (w 0x18e2645c0df1915 0x1bec147463981be 0x2f5606f8bd4851f 0x264a66bc0df19ad)) (q (w 0x37c57049938df6 0x36be06f8dae95c3 0x2a2266ec0df19b9 0x1bec4b84a8981be) (w 0x32d606f8cb492e3 0x2d223b2c6fb0ec9 0x1bec0954b498df6 0xe00189488257))) (q (q (w 0x2aa24fec0df13f9 0x1d9c4a44aa981be 0x191e37d86468ecf 0x3622551c6fb1545) (w 0x1bec5214d898df6 0x36b606f8dac9487 0x3a623bec0df0ef9 0x37c6684e5f81be)) (q (w 0x398e37d8eba99a3 0x1caa590c6fb1641 0x37c802472b8df6 0x232e06f88ca9ce3) (w 0x3a1ffc0df07fd 0x37c808400f81be 0x20be06f882e9ceb 0x34ca43cc0df10f1)))) (q (q (q (w 0x37c7d64d3381be 0x2d7606f8b5c9d27 0x41e25c8c0df1721 0x37c6cb4e9981be) (w 0x3aee06f90609b2f 0x416277bc0df20fd 0x37c4d74f538df6 0x35c637d8d70935f)) (q (w 0x41f2384c0df0e11 0x37c3874f5581be 0x3da637d90508e1f 0x37b2714c0df1c51) (w 0x37c51a4ded81be 0x2df606f8b7c946b 0x31723a7c74f1291 0x37c7ae4c5d81be))) (q (q (w 0x3a7606f8e9c9ebb 0x328a5adc0df16b5 0x37c7234ca381be 0x3eb606f90989c8f) (w 0xe32235c0df08d5 0x37c860438d81be 0x401606f90a09fbf 0x2aaa808d0191291)) (q (w 0x37c8694aab81be 0x1cd606f8734a02f 0x3802080c0df0201 0x37c4f74e0181be) (w 0x329e06f8ca693df 0x3dba80cc0df21a9 0x37c85f4f6f81be 0x13e606f84f8a0a3))))) (q (q (q (q (w 0x4292437c86f1291 0x37c6df505981be 0x33f637d8cfc9b7f 0xb1a830c0df2175) (w 0x37c43142c781be 0x410606f904090c7 0xc52585c0df1615 0x1bec557431581be)) (q (w 0x41e606f90ae955f 0x2522186c0df0619 0x37c2654f579eae 0x3c7e06f8f1e8997) (w 0x252206fc0df10a9 0x1bec6354855949e 0xce619c89488df7 0x28fa469c8d314a5))) (q (q (w 0x397480149499e4a 0x100e2018550949f 0x1a622a8ced71315 0x96c56646998cca) (w 0x2b363ca894294a7 0x3fa43088f0713bd 0xf6c61c83ba98d7 0x194a76bc1ab0c22)) (q (w 0x6f45454f0789c2 0x3c962af8cd09517 0x6f44a087011201 0x341c603470183a2) (w 0x1da43328f26a0fb 0x41fe7f4896d1e4f 0x220c5ae8e730d79 0x167c4c24e738ed2)))) (q (q (q (w 0x3fa4739508792fe 0x426614f86c31ce7 0x1eec5b18b0d0f79 0x1ef640d8aeb1d3e) (w 0xcc44be8dfd1595 0x1bfc3ae4aeb800a 0x2bac4b08be107a6 0x220c35e8665215a)) (q (w 0x1ef44dd87691162 0x19c2ff842b0a9e 0x2eac36b86d50012 0x42643a982bb056e) (w 0x32e4169829f0d86 0x1bfe361829f20fe 0x8223dece6317ed 0xe143d44b63826a))) (q (q (w 0x39241788f3c8f53 0x26ec458875c9973 0x27964f2893907a6 0x27926fed00f0d01) (w 0x1d724f2c94b0e2a 0x252c49d87390f52 0x26ec4d388b11122 0x1a244f28fe9118a)) (q (w 0x1b0c36a8cb91bfa 0xb4c15b86ff0cd6 0x279609e82088f53 0x196274fcb5d1279) (w 0x280c3b04f3d8b7a 0x26ec458893b0502 0xeac09f4a03957a 0x81c3948a031e7a)))))) (q (q (q (q (q (w 0x3fa4536841f0ea6 0x1a0434a86a10dda 0x19ac3618d6d0512 0x19c00480050dfe) (w 0xad41e283c100ba 0x1b5c25b842b1756 0x4fe16987a90daa 0x3dc66b8cd51ced)) (q (w 0x1a5482e873c8f53 0x1ea239ec2f71296 0x1cf407b822b2156 0x3c3c1c181170222) (w 0xf143a983ab0086 0x10e1e383c11062 0xa04551891315ed 0x215c55e8e771412))) (q (q (w 0xbdc34a473d93be 0x335439e8aed1d16 0x269c44186bf0086 0x277c46287691446) (w 0x109c3a9829f0d86 0x32e42158729096e 0x20c40058b630d12 0x37f43508a6d0dda)) (q (w 0x1b5437f866b0572 0xf045d586d7097e 0xb4c09f82bb078e 0x12de38a87388087) (w 0x12dc4b98b5d1309 0x106c1c288c5134e 0x1d4c14f86c30086 0x37f437686891972)))) (q (q (q (w 0x1b5437f866b0572 0xb4c09f82bb0782 0x39fc74f40439fd2 0x1b0c14f80431d62) (w 0x10e02180351282 0x3fa44f98edb0ed1 0x3834492413f885e 0x275c4398d2d121e)) (q (w 0x1d8225bc7d50ed2 0x1d5c25b46a194d2 0x3fa483d8a6d16c6 0x23c21784bf1756) (w 0xf041e3800b0176 0x116c2bb813f0192 0x2b2c344842717de 0x3ac415c84db05e6))) (q (q (w 0x140456382bb0ea6 0x1b5c21584b120a6 0x2b82376c04305a6 0x4bc2c88f0f0b32) (w 0x12dc10481170222 0x252c14c841b2156 0x15dc09f86ed023e 0x109c5d58fe908b6)) (q (w 0x10ac829842f097e 0x2fbc00580bb011e 0xf047588753078e 0x2b2c34480c90576) (w 0xae425884db05e6 0x10c36b8501158e 0x167c79f413f85a6 0x1d6a25bc16d0b32))))) (q (q (q (q (w 0x12dc48487150c22 0x1f043e18a69108e 0x166460b44b7940e 0x228443087371ed6) (w 0x23fc48f861109f2 0x250475884b715ee 0x252c5368b630eae 0x4fc4948cb9146e)) (q (w 0x324565866b0d12 0xf1c3a98eb10782 0x23c05d82f30016 0x2fbc15d82b9085e) (w 0x12fc563905309b6 0x1b5c21585010962 0x3fa416986c31756 0x271c4aa40438086))) (q (q (w 0xb4c02186d4827f 0x24943328ebe8087 0x34141b6870885a7 0x12de3ea8797069a) (w 0x1b9225fc68b0125 0x2b9a27cc6e720d6 0x13d460646d7811e 0x290463c88d48dcb)) (q (w 0x250c7f4862f20c2 0x1bb61228c5e8c5f 0x23ac31781c11202 0x3fa42dc85c11286) (w 0x23aa317c5990c02 0x22cc4a585c30dda 0x240449c894307b6 0x18040e081d316a6)))) (q (q (q (w 0x1cf631886ff8b32 0x22cc1c28c871e1d 0x16f43abc94b15be 0x16643008fe90b76) (w 0x288c31d852e8eb7 0x2352297c9df10ae 0x165c3b28dfb20c2 0x14bc4a585c311d6)) (q (w 0x250c39e8a41001a 0x12f437f89410eb6 0x24f40d18fe9085a 0x15ac49885990c02) (w 0x16443178df50b22 0x2502297cdf5127a 0x14bc49f8e5f0bee 0x14be30081a31fd2))) (q (q (w 0x24e210fc21f06d5 0x18044a5890113c2 0x1bb44a1436b9fd2 0xdac2e185bb11d6) (w 0x24047f485990c02 0x16ec3a9863086d7 0x18ee1228be28c5f 0xf2c1f0841d1275)) (q (w 0x252c56f88b3070a 0x24042cc86010c5e 0x186440e88328c5f 0x328c62a86910c36) (w 0x348c56546ed850a 0xe1437689470662 0x227c45887370d12 0x16644488adf1376)))))))) (q (q (q (q (q (q (q (w 0x1bb64a58fe91202 0x2f8c2af85bd1285 0x3fa4480859915be 0x16645f146ff9296) (w 0x24ec11886fe8e7b 0x2bb448b89010dda 0x3fa439e89008ddb 0x245c2e188f70dff)) (q (w 0x1bb42dd894315da 0x1cf62cc8c5e8ddb 0x235463c8a8715a5 0x914124891711d6) (w 0x1bfe48086ff0466 0x1d6e1208b9711a9 0x25042708e1114f9 0x1d4c32e8bff011e))) (q (q (w 0x30923d4ca87044e 0x245c3e1cb8f1a66 0x8a23d4cb970f52 0x1d4c418c1650eca) (w 0x2e5c3d487c3122e 0x2d1c2de88eb0eb6 0x18bc48086ff1286 0xdac317c6ed1fd2)) (q (w 0x18641c58db086d7 0x278456f875d0e6e 0x24042cc83db1122 0x22c444f894b1fd2) (w 0x251c376c93917a2 0x16f447585b319aa 0xdae1b5862f0b76 0x251a37fc4272029)))) (q (q (q (w 0x166431d475b8ef2 0x24041b589431fd2 0x1f0e30b89e08f53 0x1ea447585c31296) (w 0x18bc49c836b1286 0x23521b5cfe91202 0x245c475862f99ca 0x1ea611982450492)) (q (w 0x2d3431084ad0cb9 0x31dc218893c9067 0x24b4155800d16be 0x73441083bb0016) (w 0x10bc2ff81a30e02 0x240449c83db0a52 0x24e465b89171066 0x127c31088eb0ea6))) (q (q (w 0x22c44808b4d0b9e 0x1e5c42b87c71376 0x35fc4a085810faa 0x16646cb89df1092) (w 0x10c61b5893f1fd2 0x8cc124862f122d 0x250c31d8be311d6 0x16646bf89410862)) (q (w 0x24fc4ef88491202 0x3642218cfe906d6 0x23546858d9d0682 0x92c12489171276) (w 0x18ec5f188eb0466 0x18be48085991286 0x2c31dc0c31259 0x1840d181cd1042))))) (q (q (q (q (w 0x1c0611482250ea6 0x397a419c7d50f2e 0x20cc4a08611118e 0x51431785cf1da2) (w 0xdac49f89010862 0x14744a344319fd2 0x1bc2d1865d11aa 0x7ac3ae86010c32)) (q (w 0x10740d183cb03da 0x5d41c58173044a 0x23ac7878149029e 0x1be0a283851296) (w 0x34ec30887011281 0x5ce480841d0796 0x186466a85a3128d 0xe2469d875d0c02))) (q (q (w 0x171c0b9893b07c2 0x22c43dc890100de 0xa141c287d50f2e 0x22444dd889f0e6e) (w 0x252c56f836b127e 0x5142cc8fe90862 0x251c28886f880df 0x1d7418286dd0d86)) (q (w 0x5ce34483e11bb2 0x3b340bacc55128d 0x7ae69d86111282 0x7ac1f183e507ad) (w 0x3b440a68bb902e6 0x22c4480806f122e 0x26ec44f8737050a 0x2b7c1b5893f1122)))) (q (q (q (w 0x16647f484311296 0x79472f8fea80df 0x16645f186170f86 0x3fa44dd88b11202) (w 0x10c44a5836b127e 0x7961ed8ae882e7 0x7944dd88b103d5 0x21240378d7f1282)) (q (w 0x24041b5893f13be 0x3fa44a581731286 0x4320f5c4310b32 0x1a5c161843f0352) (w 0x23ac1c586ed0f1e 0x207449c887b03d6 0x1d7430d8753103e 0x22c448081e51a76))) (q (q (w 0x2b7c14287d50f2e 0x365c2318d7f1282 0x26ec44f894b0e6e 0x160429684311122) (w 0x21240b9894300de 0x24fc2cc8fe913be 0x28410e406f86d6 0x14b453f8c771e6e)) (q (w 0x365c2c084630876 0x5ce4ef88490f8e 0x251c46a8b8920c9 0x245c8128ecd188a) (w 0x7ae49e8849106e 0x2c0c1a68e2907ad 0x24e40b981eb0afa 0x102452c8be7127a)))))) (q (q (q (q (q (w 0x22c41c289df122e 0x1cdc14288c51132 0x2b7c38a89bb113e 0x24fc0b88599154e) (w 0x1bc2e68dbd0b7a 0x3e4a0b9cbb9093e 0x32720f5c77f1e6e 0x7ac43a87870da2)) (q (w 0x31520f5c3d30eba 0x205c3eb8c9d07be 0x19bc0f583510fe6 0x15f42318b0317e6) (w 0x1e5c46288991162 0x227c39b82850faa 0x2b7c1c487151376 0x7ae0a881530b32))) (q (q (w 0x251c49c83d31185 0x2a9c8128f830ea6 0xf7445941ed927e 0x1604296881f0c3a) (w 0x7b423181eb1afe 0x24fc24f81731276 0x1bc0f185bd1772 0x277c42489170c96)) (q (w 0x26ec44f8737050a 0x16645538adf0e2a 0x8d40bb821a82e7 0x251c46a8b8f0db6) (w 0x10845678d990652 0xf2c1f88d1f0eba 0x5cc4758f0f083a 0x227c45887c70e6e)))) (q (q (q (w 0x26ec4ef83850f42 0x1664397871515be 0x5ce553891700de 0x43dc0d1905b1279) (w 0x14a47c488d518f6 0x21246bf85811282 0x18ac47589df0f8e 0x172c2e7893f1d9e)) (q (w 0x5cc4a585bb169a 0x245c0378599154e 0x179c305878882e7 0x41c0aa84890f5e) (w 0x35fc0b68b030036 0x24fc0b8820d0a62 0x21245dc849f0b7a 0x231444c89df10ae))) (q (q (w 0x17346de8a59127a 0x227c44887370d22 0x251c2cc8fe91376 0x252c0b9806f1f06) (w 0x45c2a741558b9e 0x25040e085ff0406 0x42c425684b902aa 0x17345dc85c71b7a)) (q (w 0x55603781730b7a 0x5de21684b91885 0x15bc57e8fa11c09 0x8940bb842b0b66) (w 0x188c5c0865d044e 0x39404441eb8382 0x81411182db00b2 0x2c5449e40e58406))))) (q (q (q (q (w 0x68c5208ea918e2 0x6c0a2814901ca 0x212442b857f0b02 0x15bc49f89df0a62) (w 0x166421585550b66 0x7ac4a088eb1fd2 0x5cc037865d02aa 0x35fc42388c481cb)) (q (w 0x5140b2893f0293 0x41446a4894483db 0xc4c3b2893f1192 0x30c0138029125a) (w 0x3c8c46a84e10452 0x77449e8cd5128e 0x29040f6865d01ca 0x3fa40aa81eb1282))) (q (q (w 0x5dc2cc817300de 0x5cc5c0865d01ca 0x1d5a013c15500de 0x9c30089311eea) (w 0x1bc7f4859902aa 0x24ec11f885c804f 0x250c03785991dc2 0x14475440e5804e)) (q (w 0x1dfc0d9821902ab 0x302c62f845f0c0a 0x1f1c0a4815102a6 0x83a0b9c9df10ae) (w 0x3944a581730c0e 0x277c4248857204a 0x9c4a18599127e 0x3fd2072c941122e)))) (q (q (q (w 0x1cd439b41ed804e 0x32b44a381ed1122 0x8f449d88d507d6 0x250c0378599047e) (w 0x21744a58fe9004e 0x3942e189bb113e 0x3fa401389430b32 0x2172072c941122e)) (q (w 0x250407288eb0472 0x9c4a185990ea6 0x24ea072c9171fd2 0x8e411f88eb1dbe) (w 0x9c39e894283db 0x3f2107c6011fd2 0xfc468f8d990076 0x23ac49d88d503fe))) (q (q (w 0x8e411f823d03da 0x9c4a1806f041e 0xf5a107c931122e 0x1cdc14283d907aa) (w 0x16644488adf1166 0x227c11c823f1296 0x180410789bb18be 0x3fa401389430b32)) (q (w 0x83e0728939122e 0xfc40ba8acf0841 0xe147f4841d0796 0x1bc2cc893b15be) (w 0x24fa0bacfe91296 0x2fcc2218663051e 0x1e3c411881f0ab2 0x24f420a83cf0fa6))))))) (q (q (q (q (q (q (w 0x26cc7de86e1128a 0x217c4038939128e 0x129c4ef88491376 0x1664013894318be) (w 0x1cc41c7838908ce 0x1c5439b421d9296 0x26ec2cc889f1296 0xf3c6238cd085b7)) (q (w 0x1c6487a8731103e 0x1e3c61b436b8e2e 0x1bda1ebc0271286 0xf5c1e78a21060a) (w 0x27041c4838f043a 0xb6c344846706d6 0x26c462f84e1094e 0x201c42f8175047e))) (q (q (w 0x250c2cc894b1376 0x24e448b8fe9004e 0x347c20f417581ca 0x876128893b2002) (w 0x9ac19580b70601 0xcae61f8a4c85b7 0x88c07a80771645 0xe646cc841e86d7)) (q (w 0xf8e7798a4087af 0x22c441380351a81 0x13844a389bb110e 0x2dcc32e8cd5004e) (w 0xf96480842b1fd2 0x24e426084851f89 0x21478b8ff105ba 0x251c1e58b2c810b)))) (q (q (q (w 0x2145268cf1083a 0x26ec4ef88b110ae 0x91447586171fd2 0x25044a1824911aa) (w 0x8cc48b8ef317ba 0x914475824911aa 0x21648083e51286 0x251c218c9bb0ed9)) (q (w 0x235404284e1109a 0xf944a182490c2e 0x2164808fe90856 0xc141a08ac5128d) (w 0x30e21f2c4e11fd2 0x277c64588b110ae 0xf2c53c81ab1376 0x3fa41f28421083e))) (q (q (w 0x2f744a089430c2e 0x19c456c43e59de6 0xb740d581890dea 0x107c5268a791d6a) (w 0x25044a186170842 0x24041f28ef317ba 0x12b60d5880287cb 0x10746c9857d9272)) (q (w 0xcec1978a4d125a 0x185c1f28341066a 0x2f744a089011286 0x1d821f2ca3f1de6) (w 0x2b8438f88b11b62 0x250430889c11376 0x107c1c287530796 0x15547f484210f0a))))) (q (q (q (q (w 0x252c2cc8f79128e 0x250c872865b1e46 0x24041f288eb048a 0x36641ae8ca68b47) (w 0x13844a585a3060a 0x19748728555128e 0x9144a18f231ef2 0x24047f483e511d6)) (q (w 0x23ac7ad8942848b 0x91446a82410492 0x2352042c0851202 0x8bc4758943147e) (w 0x21448b822d0466 0x1ea431840859202 0x91648080851286 0x92668580f110b5))) (q (q (w 0xcd40788a4d0341 0x1c7c087835287cb 0x22cc0d589bf17ca 0x107c1e58a790ebe) (w 0x9244a583e50842 0x26ec4ef88b110ae 0x40fc5dc842d0ae6 0x250472d86011fd2)) (q (w 0x95c3e587f11292 0x83432580d502e2 0x65407e42498812 0x403465343e58842) (w 0x37bc1e5875f0e3a 0xd046cc894706ba 0x252c45883e5060a 0x12f45b985cf1376)))) (q (q (q (w 0x1f3c49e8249096a 0x5c44a482571ca2 0x21430084091fd2 0x914106864b1202) (w 0x15f4496424981aa 0x18041a0832f0786 0x9c001894111d6 0x2143108e5116e6)) (q (w 0x95e48082450492 0x2dd412b89b71651 0x2dcc72880270006 0x2142158621097a) (w 0x225212bc249048a 0x251c49c89410356 0x14746c98b53127a 0x3dc44db85190a1a))) (q (q (w 0x95c12280850c02 0xf0e480841f0796 0x22c43488d9f0ec1 0x27644dd8c831382) (w 0x14744a388b310aa 0x3fa431a8c1d09c2 0x95c12280850c02 0x252c20f83cb070a)) (q (w 0x2d9c1e183ad04ea 0xfa1f2c4210492 0xfe5a9861f0a32 0xeb401f8e5107c9) (w 0x10845b383c3075e 0x95c1248245010a 0x30742708ca6807f 0x2147f486350aaa)))))) (w 0x251c1828257048a 0xfc6cc835d0682 0x3ad9296 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,155187536730347703246735335051260894232582),(1,995415378846400626),(7,3568508561317422121716039446288125228463865866),(10,747804643539526401888490962984),(16,109962371203209),(19,15101272179),(25,516155),(26,1794162),(27,1188999232510689289),(31,7121235933407948709921),(33,1941675),(37,1049437680969285774),(43,12175256455500821782571),(50,1040450275608494287),(55,14563901555),(56,1666395641519857714),(57,933978),(60,72845455256518530608226440),(62,7121222421509420777611),(66,120959232344097),(69,864725217074085920),(70,40047192331988312521137636160897663115),(73,1612351895497400358),(74,117578587760862821385158673),(75,7600761199081552486428),(76,8855148803294063091727),(84,23575750664013640577925126),(86,842269349196734603),(90,1040445877024596103),(99,113809051148334),(101,7674777888649368551563),(104,927837191354318991),(105,117658348617879),(107,8892267494516890919078),(111,940931153109909556066077073440),(114,119309562265715),(128,34155733486830477845684256),(129,7121258451406152687760),(134,28110587807869520008265734),(137,87421241958547),(143,74962293196215708481609896),(145,118761685672083),(147,15637995687),(148,8523413690482456576143),(149,569518312461471699435135221875),(159,69520097334589041714610214),(160,66498742345067553988214924),(161,8154433764214355206280),(164,4243161012903638188054),(170,104576326557677773400432651),(171,3172948079714691530758),(173,87421711753361),(180,10551947470165694996494),(182,12618090910408166268998),(185,20106906153539146450547651042078883871),(186,136354005762163),(187,544757698065646726459652522136),(188,8782503735888970096005641551355918),(190,569518312424582741825109966982),(200,4462667441652123926058495919726737),(207,972877035583225992),(219,409871000759779357),(237,544759510679549846363074363538),(238,123709286916303),(239,8043618173089699971210),(240,66498004466297406351425684),(242,14697340957),(243,97317987409966),(245,8302021240795375575192),(246,1121499667818094623),(247,136904768463029),(253,66801121355896757796577416),(263,121510598787187),(264,856755455886031752880697122847),(266,569514684244995685410338291758),(267,10551816850933027127318),(268,10551816850933027127310),(269,10551816850933027094542),(270,75262126232069474487640089),(271,66801158357498784466034839),(272,788217356501590158),(290,123158255599649),(292,7121159370564814643233),(299,7564034352370643247137),(300,222104838832168),(315,710612040699212945765163065358),(317,1441187618846277664),(318,891425031574052344718489616454),(320,544998784078938174),(323,96768768565387),(324,1085494515467608198),(327,74962256293718162583183475),(331,1121515067826962569),(333,1013431425951080509),(353,1414190210337841178),(354,1747449987371507729),(355,240180014953599019112328306714),(358,136904768495797),(359,97318457401482),(360,65894353213217790045126798),(361,896338107506932260831465168926),(365,1040427732532715665),(367,61964385023750113577902234),(372,6125540258811272052672876463357994),(375,96768433111086),(380,9150666051479267647654),(390,596749966435813976744113995805),(394,299610808946852989287950188561),(395,123160135155913),(396,2454451368228132777430305919533073),(397,2398342459554523201553),(400,33851841631294956146851856),(402,842268247806033966),(405,869296443445420177),(412,75264524642104469267742834),(415,1121528812259319953),(418,8855301948225745174700),(427,1049465168827113642),(428,98968060182643),(429,102266595065971),(435,126456253702278),(436,297140974715081595626671513649),(437,515031116937019153477515985032),(454,2398355978600413659161),(457,7627097171416117595212426112081937),(459,14462787817083144306712),(462,136901614207129),(466,1121523315305160857),(467,9187523502581048737944),(469,136352328261784),(470,74961444465805295923372065),(475,1414163272303001642),(476,1008911879848984609),(477,1414163272302936090),(478,1414162721943142426),(491,869298094591910033),(494,224854490456104),(497,716158662817816721),(507,105565801365660),(508,87421711663243),(510,616566985867583820107105132576),(511,11806564761258609205280),(512,36573585126059736060657695),(513,594279228978066643760893263987),(514,9187460451637516640371),(518,299615644908448921279753863201),(519,27808651527885493341773846),(520,11806208975238779568176),(521,27918860446),(522,11806208975238779502624),(523,11806208975238511067168),(524,91819892392071),(530,216059672625224),(536,869256856664145982),(538,136902151151773),(542,12322888955985366491143),(544,25995004526041467670028294),(545,846849518089030855946956030024),(549,1085481323139948679),(554,1040455773166362759),(556,1049465170840576134),(562,1085485721589457035),(565,279801350429790208583092281358),(566,36271648864101102483046444),(567,8560329705974331482318),(568,75264118786712700137881800),(570,109412682498185),(576,1085491220087242909),(579,8486335536606225973407),(581,27506161805062804009533446),(589,8117553794013985955987),(592,3579078220201102409754),(596,3579064702805150662685),(598,72541304975409945319432221),(603,4243120466211461570607),(605,1035941726299480203),(607,13208413755560453529638),(610,18582440459704435528977437613009687764801839902920584116953160),(613,409871551857999934),(614,1504246261309063182),(615,1504246261309030414),(616,1504245711217672206),(636,7464223873909382567510261274902572),(639,12987016787981636984849),(641,65894168840374084862853258),(643,1085481322602963049),(644,116562259992721),(649,123709286916241),(650,8892253978219175354504),(651,100953792421997814362005518),(653,1085494517279613073),(657,1080987069898670224),(658,1121502422168338577),(663,8154388709524437647475),(667,29319808829428677921341472),(669,864778000343957537),(671,118211795902578),(674,120410953375858),(676,118211661160562),(677,981902380739747955),(679,963886882650996851),(680,9150593986731289845789),(681,981902380672106611),(687,136349642924089),(700,29319845736439718850330655),(703,1540279456911474758),(704,1540279456911474710),(705,1540279456911376406),(706,1540278906820018198),(724,1837521980254421017),(728,36271058496239748084465688),(744,136903761952921),(747,1117015867454570648),(748,9150598488137800417432),(749,106114684625049),(755,1558296054712647754),(756,12765664863547799822362),(757,1558296054712582170),(758,1558295504352788506),(759,8302021240249109840075),(761,1117015867252736089),(770,1747449987975569480),(774,1080987069696835665),(786,8080633257327412322444),(790,136905372475561),(792,123160135155868),(793,12987016787981636993041),(795,522470889196339260),(796,871584748658485019619367772192),(797,87420772081710),(798,240188175866973202366140203030),(799,111225640025564664534827056),(800,12322861933837510909966),(801,932332544376094855),(802,86441406191725022686732313),(803,75264487744115471537471603),(804,6862837375894070763552),(807,1585320401323098192),(808,1585320401323098144),(809,1585320401323032608),(810,1585320401054597152),(811,708167595791297905581151739926),(819,63145794622822810432672121154013880364),(820,1504315530608689166),(821,1859699),(824,96217938968721),(828,132504104689839),(830,517967839324946511),(833,8892371099300633370793),(839,36573880323514957748928556),(842,8523413693231168536710),(844,13355960679953819361322),(845,297139463225581012236298698758),(847,936862531476611143),(848,229255422902332),(849,1121523315976626377),(851,69823436013043914066174088),(854,8892344070006086574249),(855,9150634525732053311656),(856,75264487744112722489966707),(858,8043492070650799120522),(859,86441110967250403264217105),(871,522479685289484350),(873,1121528812594897041),(875,113812741693455),(879,96767426256942),(881,63145794026134200302842725932959539257),(882,34155733450810477121011761),(883,1657386792527724592),(884,1657386792259289136),(893,127006881923187),(895,1117015867454496920),(900,522480784197009458),(902,15237726727808483983439),(903,160950945671124438110993334289),(904,1099002567986659442),(912,12987052816778052313120),(913,136905641074802),(914,8523382168583667310797),(916,136355885252723),(917,134704335847539),(918,123155906043937),(923,1693419988130267224),(924,1693419988130267192),(925,1693419988130136120),(932,1121523865060548665),(935,121510464962674),(936,2914864812663677116442),(938,14631256179),(941,8854874052928253444128),(942,208914994790460),(943,208914994659388),(944,208914457788476),(945,968387730009702535),(946,981902925864427635),(947,972895727683526770),(948,3473470),(949,4237642536536500301068520452436151732745502772),(950,1855589156932780112),(951,64683287418134133270364192),(952,1589806406549569568),(953,4464621029226359275576),(954,12987052816778656350240),(955,96718529974004235079254033),(956,4169401058206027333664),(957,11806997106822836772896),(958,130868618266211813188427790),(959,213856219643910),(960,8486466158039661658246),(961,216055242899462),(963,213308745809960),(964,220457719136328),(965,222652312666118),(966,224851335921670),(967,224853617901608),(968,136902151200949),(969,4169324484366635892753),(970,436899746759032864),(971,3547451),(972,1008893188151312417),(973,145686498721798),(974,3350797),(975,35062243262501873021878301),(977,3514641),(978,3547409),(981,3318037),(982,708166385832460672309781717020),(985,1504315531346968590),(986,121510666248348),(987,35063091929836598472204317),(989,96217939026059),(990,569518312498405754068088193139),(991,3383583),(993,4464630033125334278173),(995,3514655),(996,279240771163570190),(1000,218256548134952),(1001,216057524879400),(1002,3539006),(1003,220455571390504),(1004,3187015),(1005,96217939001483),(1006,3186983),(1008,17531343052985563827470346),(1009,3350827),(1010,11806208975238779568160),(1012,3481903),(1014,3547439),(1015,7261360160768925175141195976376392),(1016,3186995),(1019,3350835),(1020,1013431426757615773),(1022,3383611),(1023,2213875027614594449422),(1025,8855139767503949258778),(1026,1441187618846343216),(1029,3088705),(1030,123158188507169),(1032,3547457),(1033,3285329),(1034,3099395317538511470598),(1036,869287097596584081),(1037,12483543103),(1038,222656742391880),(1039,224306009833544),(1040,1414232548045086746),(1042,30830486416546749686562822),(1044,3187019),(1047,34156139261164601313984526),(1048,981902926938169459),(1050,3481935),(1051,3514703),(1053,1589876778917920848),(1054,2454453841690544221455374980022290),(1057,3383639),(1058,34760011924705551143452694),(1059,3449175),(1060,3514711),(1062,132505379938449),(1063,1085497268139204777),(1064,1292583126337929242),(1065,932347938948243606),(1067,3514715),(1070,436899197540089888),(1073,19647221536763092773609498),(1074,1085473624343945232),(1075,3023201),(1076,1013428677374484683),(1078,118208171581587),(1079,968391028141899890),(1080,3449191),(1081,3481959),(1083,33853797224871844402069553),(1084,4243161012353345503263),(1086,1080930438875078768),(1087,105563720744993),(1088,508957341535297595),(1089,3481963),(1090,123709555286161),(1092,864778000343892001),(1093,127558852501670),(1094,8892118868581690892434),(1095,103915594293390),(1096,16643956851),(1098,4169378541857157906458),(1099,131951999426590),(1100,3449203),(1101,222657614946376),(1102,9150670554527931392200),(1105,118761685377159),(1106,1040449725315760270),(1107,87421510361134),(1108,1013422628717961364),(1109,136903694753961),(1110,9150670554527931400392),(1111,702645114417717281),(1113,544998783004950588),(1114,6774550139004006957274239905357855),(1116,1013423727491358865),(1117,131956428611680),(1119,4169401060405654708286),(1120,132502963200105),(1121,63779258220604),(1122,3440702),(1123,10671538203),(1124,34760417753075723381891134),(1125,11806208973589243494429),(1127,299615645240530842604924239904),(1129,747773818587826706363290271758),(1131,100953275899579284265820174),(1137,648584874647511056),(1140,1085463729074856075),(1145,136902151102633),(1149,136902151102621),(1153,102265050898493),(1162,91280762353413122446049294),(1175,292768064666468384),(1176,14832836817),(1177,8264925050529462878257),(1178,13355951666156689383471),(1179,106114617516185),(1188,123709756219537),(1192,8486484172436359430303),(1207,106115490029747),(1208,846820507706404471567714803734),(1211,136904298659993),(1212,8486466127797655748697),(1213,8855446079355061403737),(1214,96768768655499),(1216,6774919088359793276237139554197518),(1223,4464630029828141572125),(1225,111834788980404120722473010),(1227,113813011112078),(1228,1630365194092503119),(1229,11142342353119804121105),(1230,2629919),(1231,9150621011629736509529),(1232,292768063861030941),(1233,15906472125),(1234,932357836364963985),(1235,3449209),(1236,240188176272918688670088126495),(1237,1008911880251736097),(1238,119311441690777),(1239,594258975264059326702890958862),(1241,4464634545523806371902),(1242,83022926962826),(1243,136902151110825),(1244,436884902009831455),(1245,3383358),(1246,96768768532615),(1247,32989308665882),(1248,544999332492329016),(1249,8892267506061763010702),(1250,436897547735777312),(1251,517970586694565926),(1252,9150666051479267770566),(1253,9187564034978970435768),(1254,14315218372491477352488),(1255,977397681265098894),(1256,96218677321870),(1257,4464621029225822404656),(1258,954876934080757899),(1259,3547423),(1260,136353804386393),(1261,96718234826099057001693231),(1262,8855419025868775497821),(1263,3506238),(1264,4464630030376555208733),(1265,75264118755188602257924300),(1266,66498779238556251163148428),(1267,968382784086392978),(1268,1360119526280519694),(1269,29319698144468883111936022),(1270,1008911880251637793),(1271,36574175444396339576037408),(1272,8356652372349728709480075435048992),(1274,1013423728900579470),(1275,1441187618846343200),(1276,1085481323408703627),(1277,12987016787981905813536),(1278,96723215838813775563456544),(1279,1711434386102509621),(1280,100949475365900790123454481),(1282,14508844018487257410519054),(1285,1040449725315334286),(1286,123709018415257),(1287,842269349062525062),(1288,4169401053806638399517),(1289,132506252411087),(1290,968387730009694353),(1291,87421443301462),(1292,113811198828698),(1293,716152614698401838),(1294,87420771614766),(1295,869298644347756697),(1297,3514721),(1298,8892371099301170503857),(1299,132506252411081),(1300,27506014231101416629723150),(1301,4169378527562231570464),(1302,299616249481976136593360289821),(1303,120407060603014),(1304,102814874558598),(1305,3383643),(1306,436899196935856145),(1307,132506654736553),(1308,3416379),(1309,1292566082363932698),(1310,1040428282691068039),(1311,123709823328401),(1312,87421711769734),(1313,9187564043225643245683),(1314,3099395317540793450536),(1315,1121523314097250473),(1316,1040449725382910154),(1317,1013431426891784399),(1318,106115288629401),(1319,6125881973788204061160754041446438),(1320,932332543839166598),(1321,132503567728809),(1322,109416641823901944197537822),(1323,1116998822272499864),(1324,123709823770777),(1325,13872496542763753201720),(1326,69521389070625237620080840),(1327,299616249371295672151908483104),(1328,31131758528153741401669642),(1329,106114617548957),(1330,136354475982937),(1331,240188176162134634838995894304),(1332,3416445),(1333,1121530462063755417),(1335,1121528812326428718),(1336,113810125045899),(1337,113812004135051),(1338,1121502421832638609),(1339,106114953126063),(1341,72543814300120747268882474),(1343,213310893555784),(1344,87421510426771),(1345,102815008759955),(1346,716156462653554746),(1347,102815008776326),(1348,292764765259038737),(1349,788217356501565579),(1350,842269348257251467),(1351,1040445326933483655),(1352,932341340804694166),(1353,1085473625686343855),(1354,1085463728135282833),(1355,79172421296209),(1356,3383631),(1357,34155733468823776454246414),(1358,15089576277628300705802),(1359,3416411),(1360,9187559539076595622088),(1362,74962256122560483270262928),(1364,414381199000584218),(1365,67707446389373749988671514),(1366,132504104575133),(1367,8523409193480435769459),(1368,123708951339206),(1369,8080597228530393317516),(1370,932347939015483531),(1371,9150670557827942449320),(1372,132505715417264),(1373,3481969),(1374,123159933321309),(1375,1080987070167130256),(1376,8855274904080005603375),(1377,1040445877024571527),(1378,62127776186416),(1379,114363102224523),(1380,8043712772873949134986),(1381,132506721845420),(1382,1008856899435085856),(1383,132504104632497),(1384,74962293214230106118422696),(1385,118208171557017),(1386,136352328261805),(1387,7084382987553988771984),(1388,8855220867483828707354),(1389,72543814313632103021019278),(1390,932332544308994191),(1391,544998782736515128),(1392,544992735422562360),(1393,968361341193633926),(1394,118208171532426),(1396,1794106),(1397,8892366577556916633739),(1398,118210050777247),(1399,106115490021547),(1400,6936818043812565958807),(1401,1918659564040838266886),(1402,27506272503543844068450314),(1403,1116979576859156510),(1404,10551803340134145040406),(1405,11142112676136213594126),(1406,117657945956491),(1407,508957340796944432),(1408,114363102060679),(1410,708167595791243854139286085654),(1411,123709756735695),(1412,837765749099577482),(1413,160950945671178490103353049114),(1414,8892199940523017183388),(1415,1116994973847191595),(1416,132505379938511),(1417,936862532349649030),(1418,113810125013127),(1419,13873068562588591915064),(1420,3407934),(1421,3416427),(1422,1103499570611110003),(1423,132505044328590),(1424,134702188085363),(1425,87421443301514),(1426,32989308665903),(1427,1085491220020134095),(1429,1080969473349263407),(1430,208914793332796),(1431,932336942758183047),(1432,123709555277981),(1433,96768432914478),(1434,7708107967586952826349834320986172),(1435,1751941487941246982),(1436,864776894657568827),(1437,118211594215559),(1438,8154379716068944035988),(1439,968388282987135177),(1440,1080969475833340048),(1441,9150670557827942711496),(1442,508950192561971217),(1444,8043748803866770071667),(1445,1085491219147604110),(1446,136904298930380),(1447,6774564996098088503714114319933463),(1448,1121523865061326963),(1449,123709890977992),(1450,931005870987166365753912754266),(1451,136903694032953),(1452,9187577558973267247304),(1453,32438948847642),(1454,486438792837185578),(1456,711654513233231905),(1457,66497856869814173953056908),(1458,963857741633405062),(1459,12953493680),(1460,279240771163602966),(1461,8117274542246028517515),(1462,1116998823077904536),(1463,132506252378321),(1464,87421510361227),(1465,15101264077),(1467,113811198828691),(1468,9187564034978500583605),(1469,132503232192558),(1470,7600707110801684815898),(1471,12953518253),(1473,119310837670039),(1474,8486475169637500330190),(1475,120407194837134),(1476,113259361591311),(1477,136905573990569),(1478,79167991570447),(1479,95667175546895),(1480,3579078210303484485661),(1481,86441406115155582617075737),(1482,8486488679886492393677),(1484,486438792501616669),(1485,1504253408134668358),(1486,66498742309037108775592088),(1487,436899197137535038),(1488,693282995252667918627511648273),(1489,127007620407462),(1490,1121520016703504534),(1491,7121285483450149871763),(1492,11806208975238510936093),(1494,916185041101049062167285293083),(1495,8117436689975294009492),(1496,199019188731978),(1497,1121528813870252208),(1498,10551947470165694996502),(1499,4169401053806638391325),(1500,123709622419609),(1501,132505110650929),(1502,8356949506672030896337829201444889),(1503,1558295504151109661),(1504,132506722214096),(1505,8523206506205483950226),(1506,827009236169709322316370542671),(1507,5801279234161443803774831741747232),(1508,2140056527769685803014),(1509,1040449725517127830),(1510,1558298803491651610),(1511,936862535705043083),(1512,3383355),(1513,35738087718944),(1514,29319808829438023770046493),(1515,1040455772025503878),(1516,7895922622210304516235),(1517,34156139369260889183739936),(1519,106115221495953),(1520,35738087735338),(1521,436897546527571997),(1523,106115422945437),(1524,1711434386572714076),(1525,62129386946622),(1526,12482633771),(1527,114363102478471),(1528,932356186828890247),(1529,522480785270915134),(1530,136904768421977),(1531,8486475169637500305608),(1532,8486466158589753508040),(1533,75264635363109005894017224),(1534,1121520017039089872),(1535,118210050646163),(1536,1121523315976634537),(1537,8560329705974331457736),(1538,1040455772629491847),(1539,1121530463808970968),(1540,292766414593589277),(1541,4464548963385447268384),(1543,1013423729169129617),(1544,75264118786712700272099528),(1545,123709689503900),(1546,4464548965584470523936),(1548,8080619774019407945867),(1549,126449676312647),(1550,15101239504),(1551,98416425255046),(1552,1040450275608510671),(1553,1121528813870252205),(1555,86441110967250403264249873),(1556,28455084091),(1557,62128984121386),(1558,8523377664984039940300),(1559,981899081869263046),(1560,132506722107596),(1561,1842020078430904330),(1562,1012721393541556220450100592650),(1563,224306882388040),(1565,1085497266461483153),(1566,990879339733221515),(1568,1504311682318065678),(1569,66498742214450520209424524),(1570,123708816728209),(1572,508942495980576800),(1573,1013430326641500305),(1574,102266997956777),(1575,1121528813870358736),(1576,7084401001952498221200),(1577,9187564043226247241842),(1578,544998784414236732),(1579,517970586963001386),(1580,12952510513),(1581,136903225057464),(1582,292768064666533920),(1583,436899747295903776),(1584,58337570675922776699854991),(1585,355810211233259542),(1586,136902151184556),(1587,1121528813870080169),(1588,279249568330498086),(1589,50033080901658),(1590,716152614832693382),(1591,87420973490319),(1593,8855148803289835233310),(1594,1666466560019808338),(1595,34759827421229969580310534),(1596,118208171483271),(1598,869298643475431581),(1599,869298643810885777),(1600,65894058065304358045876255),(1601,124526480408516941180502096),(1602,8855306451275415355536),(1604,132504104689837),(1605,32989308600346),(1606,1657430223572762704),(1607,103916265373864),(1608,75264524642109967228846280),(1609,508942496047685664),(1610,1558295504352436253),(1611,1040437628540108969),(1612,8080516174183870578843),(1613,788217356300263559),(1614,931039717331005828323848421448),(1615,972895731106177177),(1616,87421240958991),(1617,208914994831452),(1618,846820508149126327687409426454),(1620,8043753311868605218931),(1621,1085494518957547718),(1623,8560329705974532849870),(1624,132506990485703),(1625,1085495067505336465),(1626,409860003831472150),(1628,9187564043226314039467),(1629,116009685147786),(1630,986374640459923590),(1631,916177787583101432530488442964),(1632,199018182058061),(1633,36574249231379233027620896),(1634,11879637135),(1635,1585320401054203933),(1636,106115489955993),(1637,127008761258150),(1638,1040450275608019079),(1639,13577920662914649129008),(1640,292768064398032928),(1641,118207768879242),(1642,132506252443860),(1643,871584749101432061770966245408),(1644,1044962122310992040),(1645,132506990280785),(1646,510087517066062468189822115862),(1647,10403111055),(1648,132506252443863),(1649,981902930294153331),(1651,132506655137993),(1652,118761684885527),(1653,120407194837142),(1654,116008611340426),(1655,121510733349021),(1656,132504104665233),(1657,13577884615423382650984),(1658,136903225057395),(1659,66499000730108219589451930),(1660,11142549525300135714843),(1661,136901546647641),(1662,116010557792371),(1663,126458401448087),(1664,9187523510829668040878),(1665,12618090908207934595091),(1667,136903762043084),(1668,1121523315976560841),(1669,136902151110809),(1670,1121523865396904051),(1671,4464630033677036478526),(1672,1932087675817869326),(1673,1121523865061171353),(1674,5608458752491461664792),(1675,202317723467824),(1676,10551893420373096783894),(1677,132502963167313),(1678,132506655072457),(1679,106115557032093),(1680,1657386792259428431),(1682,113810125045905),(1683,1044962122311327951),(1684,8486479672687237652682),(1685,1080981022584717456),(1687,9187491976833968545937),(1688,113809252556943),(1689,3357586662186302021646),(1690,8043712770123626700938),(1691,1085463728873414795),(1692,64383048328715367900954771),(1693,1711434386572542012),(1694,1121528812863561843),(1695,1010265461993545357818950057994),(1697,777460801270952862130324717608),(1698,1612416773058781282),(1699,121510599155912),(1701,132506722107595),(1702,9187564043225576104141),(1703,1121528812595175628),(1704,1085485721589465289),(1705,113810125037703),(1706,132506252345520),(1707,1121528812863619241),(1708,1117015867454570701),(1709,111611101692043),(1710,113812742332555),(1711,113812742193227),(1712,121510196502728),(1713,72846267097939996992471174),(1714,136904834941030),(1715,132505111461993),(1716,886437913989574825051809439842),(1717,1121523313761656947),(1718,1121528813870399662),(1719,1630356946144419851),(1720,981904029939548275),(1721,1612345298024603689),(1722,1040449725315375251),(1723,136904298848457),(1724,134702590951592),(1725,1035924683063902376),(1726,34155991763780352463994912),(1728,15200626076826045120544),(1729,986402131471908998),(1730,74961702832842558601289880),(1731,1558296054712623130),(1732,1121528811319795827),(1733,1085495068377948360),(1734,1121520016837714127),(1735,1121523865262686420),(1737,106115557187752),(1738,134704738500723),(1739,396364600662540310),(1740,106114953126033),(1741,1013428676367556761),(1742,113810125013137),(1743,4464639049123836264488),(1744,132504104607790),(1745,12322785372643577421855),(1746,9187519000082476769395),(1747,693632412302975005),(1748,96768164479022),(1749,1116980128896524377),(1750,12986944727088460570656),(1751,1711427238203187229),(1753,103916399558813),(1754,1842004685268148230),(1755,11806461178467313950752),(1756,114859759193963849717293088),(1757,72543260780689007853240461),(1758,123709890822301),(1759,53170438334111096570304130470648160262),(1760,1819489987075645487),(1761,716150962343518254),(1762,10551803340134145040398),(1763,1085463728873414798),(1764,113809185431598),(1765,1085463729074946190),(1766,8523391176882903441610),(1767,986375739837407374),(1768,87421443227783),(1769,932356186829086859),(1770,240187269024894923367306575878),(1771,1035924132972314758),(1773,10469744731),(1774,896312544523829383),(1775,79172421034033),(1776,837766299459616934),(1777,1085463728604979342),(1778,1040455770481967273),(1779,102815008792718),(1780,936862535235526815),(1781,106114214731921),(1782,240186966941153587736965496846),(1783,106115490029721),(1784,106115020071065),(1785,28723519550),(1787,106115221594269),(1788,235301998436383),(1790,72846340961487379489980587),(1791,1085494515534741673),(1792,3579082724900241399825),(1793,716150963417391185),(1794,66498447057536491931697290),(1795,869298093652418713),(1796,106115489931431),(1797,4464548965035184619582),(1799,1040448076048335047),(1801,1008893188419747873),(1802,1121528814205984944),(1803,1085481323207401670),(1804,181972664418344),(1805,972895730300936330),(1806,15975159617400802197518),(1807,7600842272124739649670),(1808,6862977008377401524359),(1809,100949106403997718168330257),(1810,837765749099683982),(1811,557138306461838821665126088838),(1812,208914994389037),(1813,869298093988085913),(1814,8486470663288824971407),(1815,13577312602188029493265),(1816,517514552801962505459857457288),(1817,118211392823431),(1818,547222695745580433061920735368),(1819,7932816108707785031814),(1820,66498631664601462463430801),(1821,1040455773166624934),(1822,120407194738827),(1823,1040449725651321031),(1824,8523413693780991524998),(1825,977399330801049742),(1826,127008760782983),(1827,3357586677029776121870),(1828,1121528813870399654),(1829,1013431426220679325),(1830,123709555335325),(1831,1040445877024710791),(1832,8302016731698190057617),(1833,1121520017039106255),(1834,12987016787981905428497),(1835,1049465171377447046),(1836,106114617548942),(1837,123708548259985),(1838,927828394320977935),(1839,4243165518152533000218),(1840,102815008669830),(1841,569518312498392242719450267763),(1842,4464621023177971605563),(1843,102815008792726),(1844,716158662683582609),(1845,916150590515426508145647042576),(1846,8117283551094550700171),(1847,202317723664464),(1848,148570638288726494013376643090),(1849,8486484121854327513130),(1850,3800425643785434152982),(1851,1008926177123631179),(1852,96217938968711),(1853,96217938993287),(1854,869298093518168209),(1856,72846082531392026856136735),(1857,106114751766574),(1858,981898531508961418),(1859,6936818043812565958802),(1860,66498447197157976588845200),(1862,96217938935951),(1863,8043712753078981705863),(1864,101716571013289),(1865,53881036324906),(1866,6862981525173181931655),(1867,9150593952648576835612),(1868,12987052816778924843040),(1869,8080642292017880490119),(1870,47758325673310047439388731),(1871,927800902973636650),(1872,85768417288283),(1873,1085491220020134100),(1874,15827824379233628250182),(1875,9187577554024525258919),(1876,12765664862997775466522),(1877,968383331963191431),(1878,8117553800061904306330),(1879,916145150349301292709144051742),(1880,1532018),(1881,119857237205085),(1883,1013429777423040668),(1884,1103505618395398300),(1885,29319808824923429026398239),(1886,131957033476281),(1888,1121523315976298665),(1889,65894353330339971014918343),(1890,1013423729169260689),(1891,70124486651089690659840030),(1892,569519219266552935536223912070),(1893,132503030800430),(1894,132506252435609),(1896,117658348617751),(1897,118761685573767),(1898,1040450275608486038),(1899,14021083914119762370589),(1900,74962256293718159898493070),(1902,136905372336297),(1903,136902151209113),(1904,1121502422637977753),(1905,131955220553809),(1906,9187451438390478045365),(1907,1013430877001801935),(1908,123709488234700),(1909,68009899714159784504950952),(1910,113260301246479),(1911,113259361722383),(1912,75264524642109967430238414),(1913,87421443252359),(1914,4543650983795260045979859840000032),(1915,106393515591103980252037152),(1916,199027511091242),(1917,13651108582381641228307),(1918,103915929821352),(1919,1085495067438088337),(1920,1121530462130905259),(1921,93469629595694),(1922,120407194837127),(1923,1585381974309830688),(1924,1121523315305357481),(1925,9187311814154826997899),(1926,114910240563337),(1927,136352327991353),(1928,11584825526706189361181),(1929,1013431426757140633),(1930,106115489980561),(1932,15435980899),(1933,1666458313749848146),(1934,932347937874485393),(1935,940945655496914586780666634288),(1936,6936682921528617214091),(1937,123709823811729),(1938,9150269643441586962464),(1939,517973337688227882),(1940,12987016787981838319633),(1941,932341891634380939),(1942,8523413693231168536719),(1943,716156463190515850),(1944,87421711687819),(1945,86441406191734919298015257),(1946,1085487920612253835),(1947,1751932692720738310),(1948,1121530463808970936),(1949,1121530462734917785),(1952,27506087995559712257204238),(1953,1085491219147202705),(1954,123709487816849),(1955,123709554925713),(1956,123705595469969),(1957,86440483710397902728937489),(1958,1360189345268883470),(1959,103367400792108542871592982),(1960,12618117929806504124441),(1961,9187460449436949430387),(1962,34155954825249060804501518),(1963,72846267147486191104483442),(1964,29319808793396580555415574),(1966,13577312604387052888081),(1967,12765583798204147130397),(1968,1932092074401251350),(1969,136905372737755),(1970,869297544165040273),(1971,132505983983792),(1972,1103501769634365555),(1974,8117553796209653702795),(1975,123314012678913476434067481),(1976,136904298856652),(1977,1121520017106133149),(1978,136904298856605),(1979,1823983689688825871),(1980,132506252443793),(1981,1085497266461343889),(1982,7674638264415126954119),(1983,8301958157414907936913),(1984,87421711753363),(1985,132506251927705),(1986,477901681577526655508297228434),(1987,19646963250823612227272719),(1989,1121524412400894064),(1990,79169199677487),(1991,936862535503691847),(1992,792727003308638254),(1994,136905372278833),(1995,927827290380312637),(1996,1121528813870096557),(1997,932341341542989959),(1998,12765664862997775114269),(1999,1585320401255989280),(2000,65591937160266257146192015),(2001,8043708210992957235217),(2002,869295894763380881),(2003,1085494517749522601),(2004,72541305209597127284998175),(2005,1121502422705283248),(2006,15054128484548048707616),(2007,981863890114289680),(2008,8855419025868774957083),(2009,27505977261037230997348366),(2010,12987016787981838704672),(2011,8523382166934332252302),(2012,1085497268072366249),(2013,1121528813870317752),(2014,12987016787981637378080),(2015,4169401053256882585629),(2016,3579087224651779645480),(2017,119859249930267),(2019,86446239810705904330080287),(2020,1008911880117420065),(2021,995412625906122888),(2022,1040445325121503367),(2023,1657386791789404177),(2024,7969952807728763314312),(2025,9150422813657874776121),(2026,1824007880823758854),(2027,13355960685452182904911),(2028,8043645193034236928064),(2029,132506721984685),(2030,1558295504352436235),(2031,2398355978599809671185),(2032,8302025745498138820762),(2033,136904298914000),(2034,94909827262565352731508783),(2035,936862535235395729),(2036,63),(2038,8855148809893817745441),(2039,1558295504352829466),(2040,106115422855313),(2041,12766128796983192379418),(2043,1013430327178371217),(2044,995409880751382726),(2045,1116978477548707933),(2046,1080949679992873053),(2047,87421510426762),(2048,136902151053457),(2049,747788326140383911643862843406),(2050,32989308641306),(2051,56221470781658617476284447),(2052,1324114368828596230),(2053,1837521980254511180),(2054,1837530776011939919),(2056,69823472938063306794721394),(2057,1116955935681003580),(2059,4169256928722756689952),(2060,299610809352798454150012043296),(2061,118209245339783),(2062,132506654875817),(2063,72846304009446391815987376),(2064,869295894964797597),(2065,508960089508921392),(2066,12618554794363924963398),(2067,1035951067315855456),(2068,7637816833862081413153),(2069,8855328947281171587153),(2070,113810125070475),(2071,968361341596287110),(2072,111611101716619),(2073,53198934853679317580349574),(2074,932332544376094859),(2075,5608458770086332391440),(2076,86441553689107622403383310),(2077,8855446057364291846193),(2078,1657386790648553519),(2079,123709018439833),(2080,3357640721874572009491),(2081,702640711069573136),(2082,66497856833785376934101137),(2083,8043428996612623147089),(2084,12885418031),(2085,932356183070220359),(2086,28724166703),(2087,15089729419809256800296),(2088,508963937866727472),(2089,1085484072322023622),(2090,864776896872423488),(2091,34456304550111119189278738),(2092,13577312604387119996975),(2095,13577884589027586605086),(2096,3579064710501731868689),(2097,8264929567876005888033),(2098,12322933991431280402446),(2099,1711429986982305821),(2100,1121520016501743694),(2102,199025228652642),(2103,968370137823649937),(2104,7600743172038122463310),(2105,106115221545105),(2106,113813212414094),(2107,14020534422193027555388),(2108,4464548962835691454496),(2109,1121528812326477993),(2110,9187577559523090161868),(2111,8486430078658799058986),(2112,7121280980950436929708),(2113,12349472832),(2114,931005871429888224074912858225),(2115,9150593986729276547159),(2116,8855301933380122583070),(2117,7600567518458448166944),(2118,981897974974750798),(2119,12618036865563303231567),(2120,8265010639266368323617),(2121,12618608822715979284559),(2122,8855365002463449587776),(2123,8154433775209471484040),(2125,136904298438801),(2126,1504252308690165774),(2127,9187564043226247004313),(2129,5801279235974610861471135504269343),(2131,1585386372356333600),(2132,1121528813870227632),(2134,1035930176594927674),(2136,123709018407069),(2137,8265127738903054368801),(2138,105563720646689),(2139,716157013416091783),(2140,66499000671530635087732881),(2142,111230030706471563319312431),(2145,1035913683047817277),(2146,63173310847859545213141137),(2147,121509928083591),(2148,62871227020967617787732104),(2149,7890565463819395271046019865059334),(2150,27505460738705562454450198),(2151,1013424275636494477),(2152,1932094823784333338),(2155,9150666051479267565703),(2156,932341340804563078),(2157,8855148781301683175454),(2158,4685796229607872440474244247380110),(2159,616564264862611905650470617239),(2160,118208171581585),(2161,869298644482195601),(2163,1121520015226773657),(2164,1013431426153570446),(2165,75263749811297729922900116),(2166,75264524642109967228846253),(2167,981898531509198990),(2168,75264524642109966758838415),(2169,1085491220086915229),(2172,86441553689123015700430862),(2173,55501070128021961757398629006233034769),(2174,1666458313749848114),(2175,119854485659731),(2176,846825948315481241548315213846),(2177,1121528813467705501),(2178,64685132191654785854931088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7960f288b30069 0x18041d68fe91296 0x77a1d6c901010a 0x3ac5b28b53000a) (w 0x3dc469787910a32 0x95c01f8d99075a 0xfe12280850492 0x11ec0208f0d1ba1)) (q (w 0x173c1d1865f0286 0xc8c56c41dfa1ce 0x9260428601159e 0x73c49c81a31005) (w 0xeb6635893c84af 0xbfc49682571426 0x50c1cc8a4d0492 0x18044988d9b0082))) (q (q (w 0x24e403381a302ba 0x7443da8941039e 0x90447582291646 0x914113803f11aa) (w 0xeb2124c901010a 0x2504124865f043e 0x89c59181a303a2 0x235412088eb0452)) (q (w 0x24040428245007e 0x160457a8582843f 0x2f470f893d028a 0x2f60028045017e) (w 0x2082124c6011b0d 0x28746a98257950e 0x8940d18249127a 0x215c3cb80bd1646)))) (q (q (q (w 0x24fc4ef87d51092 0x18842cc85bd1282 0x3fa481f865f093e 0xfc46a824111d6) (w 0x87c4808085048a 0x215c3cb8ed6817b 0x277c3ea89391162 0x2fc6958c891376)) (q (w 0x177c75b8fcb1646 0x3c340a18a4d1fd2 0x2f4498821f1b36 0xfc46a824111d6) (w 0x2f64808085048a 0x3fa405e81e51281 0x9140ef894b0c02 0x235412088eb010a))) (q (q (w 0x31aa01fc901007e 0x24f44a080bd834e 0x2354498850d1fee 0x50e11688eb045e) (w 0x240412280850cbe 0x20820efc03f122e 0x1074839892d21c6 0x25043ea8797034e)) (q (w 0x235404281431896 0x245c11688eb045e 0x3fa41228901007e 0x6546cc8e348287) (w 0x50c1cc818d0326 0x23540ef8bb9097a 0x245c116822f11d6 0x24040428245007e))))) (q (q (q (q (w 0x201c1828410807f 0x65486789bb1c6a 0x3fa4498818d0326 0x2bfa042c385147e) (w 0x28fc2708601060a 0x21432f851d128e 0x235412188eb07c2 0x24ec1258943048e)) (q (w 0x2dc20a1c901007e 0x2c8c05580f300b6 0x21475b8a3f1f96 0xf8412188eb1292) (w 0x91c46a8231122e 0xfc49d824b1286 0x8a202dc1431202 0x16c01d8f0d0312))) (q (q (w 0x23ac1f080850cbe 0x235411889170486 0x24ec1258943048e 0x2cf202dc901007e) (w 0x2252042c42b0ae6 0x3c344a38da70346 0x18041f08c1d0a3a 0x394449e8941147e)) (q (w 0x250c11889171292 0x91c46a803b0496 0xfc49d824311d6 0x68c12b41439202) (w 0x19c41128797125a 0x50c75b818b0faa 0x250c4a48fe90072 0x23ac12388d50496)))) (q (q (q (w 0x24ec11889170486 0x65a0a1c901007e 0x2c4591800b0226 0x235412188eb0156) (w 0x24ec1188917048e 0x50c02d8901007e 0x24c484b85128227 0x65486780f4832b)) (q (w 0x28fc02d81430226 0x91c4a188eb11aa 0xfc49d824b0486 0x7ec330403f9202) (w 0x37c46cc405b9772 0x2c8c396893b0227 0x20320a1c03f032e 0x4dc0f88d9906d6))) (q (q (w 0x20c03b805b0286 0x50e01f80f501f6 0x2c49d90b70e59 0x7e40f8812f0846) (w 0x420a0cac03f00ee 0x6540cb8b230e5a 0x3be077803f00ee 0x3bc5dc8fd10a25)) (q (w 0x2c8a077c03f0972 0x31fc49d872d1cda 0x6840cb89311c72 0xf8c11341df807e) (w 0x4dc6cc893b0e5a 0x3bc0798f4903be 0x347a0a1c03f0286 0x24ec0efc4231bd6)))))) (q (q (q (q (q (w 0x3ac0978c6f0e5a 0x79601f8f490286 0x7947188cdf032d 0x3be0a1803f01de) (w 0x8020f2cf7f1771 0x7ee01f80fd18fe 0x24ec0fd80e303bd 0x2c08c81e50e5a)) (q (w 0x684077803f1646 0x77e0a18197004a 0x5bc101820f0e9d 0x2ac03b80af00c2) (w 0x65c01281df0012 0x77e0a1803f0342 0x24ec0f2cf490e59 0x6520fdc03f1b32))) (q (q (w 0xfc07e808300b6 0x7ea02dc1df01de 0x31bc02d803f026e 0xfc0a181df025e) (w 0x347c71a820a80b7 0xfc1cc839f1b32 0xd12077c193031a 0x50e07980f5109a)) (q (w 0x8047d083772191 0x63473381bb0446 0xfc0f281958326 0x323a0efc93b00b6) (w 0x3f410581fb8522 0x426c289862b15aa 0x38e210fc42b007e 0x3d40a1893105aa)))) (q (q (q (w 0x1cb43388c6f01e6 0xfc21581df043e 0x24ec02d8193031a 0x654637822883bf) (w 0xfc0ef8bb90e5a 0x65649d805b031a 0x78410283710249 0x15ac2b18f2f0376)) (q (w 0xfc0c68e670326 0x6ec55c842c8377 0x10444ed8305128e 0x24e41e989bb100e) (w 0x1cb43388e67125a 0x65404180771772 0xe1401f8fe91276 0x3ba0cac05b031a))) (q (q (w 0xfc0ca8a4d0102 0x42dc00540ef80b6 0x2c8c0cc812f03e2 0x79401f807701de) (w 0xfc0408a4d1276 0x26d4079407780b6 0x9841fa8291038e 0x80c105811906ee)) (q (w 0xfc84d862915aa 0x654734872c832b 0x61403b803f0812 0x337c100419580b6) (w 0xe7c6cc8d1f01e6 0x6ee0c2803f0732 0x80456a81fb01f9 0x1cb408c909b0a26))))) (q (q (q (q (w 0x61401f8b230016 0x1dc0dd893b032a 0x180480941df80b6 0x80c84d874f0796) (w 0x184396816f0402 0x77c00480ab015e 0x61401f8fe9004a 0x16c03b81bb1276)) (q (w 0x80416a814283bf 0x2c8c0ae8a410f76 0x3cc07a85130e5a 0x6ec49d819503be) (w 0x1dc02d803f030a 0x144c114872c8287 0x66409c807701ea 0x65601f80ef0286))) (q (q (w 0x144c1d4829101f9 0x654637872d2136 0x67c03b805b0812 0x50c0cc812f0272) (w 0x16a03bc03f01de 0xfc03b893b0656 0x2c24b84c080b7 0x4e409782dd085a)) (q (w 0x181c10182071282 0x80a03bc03f0c02 0x31bc01a812f0006 0x347c459893b0e5a) (w 0x3be01f8fe90796 0x10b4005806305bd 0xfc1008139025e 0x2cf40778d588287)))) (q (q (q (w 0x2e40cd820301df 0x1cb46378159025e 0x50c68f893b0752 0x250c01f825f00ee) (w 0x3bc0cd40779296 0x1cb463780b902b2 0xddc1f886011276 0x98409b82010406)) (q (w 0x1de4a5803f00ee 0x24ec68f832b0845 0xfc03b8a410e5a 0x3a401d8039007a) (w 0x1de02d80e101ce 0x1cb46378a411501 0xfc03b8d0b1276 0x3d2402d80e70072))) (q (q (w 0x3d2401f4077807e 0x1cb4520822681c3 0xe401f8d1f1276 0x38403b805b0076) (w 0x60c7908b228077 0xe401f8a410446 0xe601d807700b6 0x1cb449d81890839)) (q (w 0x16c01d80e10072 0x83c195819a81cf 0x38401c872d1276 0x174a074c03f01ce) (w 0x2161eb819b010a 0x21bc284811301f1 0x1dc07480850006 0xec4a1891703da))))))) (q (q (q (q (q (q (w 0x38401c872d1276 0x16c01e803f19de 0x293459e403d81ce 0xfc01e80830102) (w 0x38401c872d1276 0x3664211403d81ce 0x1de01f8137031e 0x82c04080ed1c55)) (q (w 0x1cb449d8077007a 0x16c070803b0072 0x2c8c0cb4039807e 0xee2ed8c3d0526) (w 0x29644a38b451279 0x245c11e89431f06 0x347c49b892d0076 0xfc5f3841d1272))) (q (q (w 0x107a01dc03911aa 0x29341f9820b05ae 0x2b1201dc03f0076 0x19744a384e1063e) (w 0x24ec12989431f06 0x235401f8fe90076 0x1224417403b8072 0x24b404e803d8d8a)) (q (w 0x138449e8b230f76 0x11ec4a0831f0332 0x251c2e68a0d0a0a 0x250c7c18dbd0c46) (w 0xfc49d90b504a6 0x16e01d803911aa 0x27403bc3130079 0x6845268a63125a)))) (q (q (q (w 0x1484311847b1282 0x16c01f89470a46 0x24c4270803911aa 0x20649e803b096a) (w 0x11ec0d08aad1499 0xfc0408f830a3e 0x12d4498805b0072 0x2b3c2ed40818076)) (q (w 0x2166f88aad04c2 0x2b745c340e1807e 0x11ec18b89170332 0xfc4a18527047a) (w 0x235449880e1096a 0xe401f80811c96 0x40fa040c05b0076 0x29c400540e18c56))) (q (q (w 0x3a66a980e79482 0x250c11e89171f02 0x235401d808101c2 0x251a076c03f0072) (w 0x3be49c833d168a 0x80468f83eb0bb6 0x6f41fc892d00b2 0x24f411e89170f76)) (q (w 0x204070894301da 0x235401f803b00b6 0xc2e941138072 0x6647e583a30a5e) (w 0x33ac00f8317032e 0x2c8c00582250452 0x245c7c080ed0226 0x2040708943047a))))) (q (q (q (q (w 0x235401f803b00b6 0x333449f401f8072 0x274c4a189451c16 0x252c32d89470c1a) (w 0xe8c0c98305159e 0xe47f4841d083e 0x7cc097800b026e 0x2504112801f03ea)) (q (w 0xee01f8b2319d6 0x24ec18783d30ffd 0x68c0df89390076 0x24b404e8b23044a) (w 0x24f401c88d51cf6 0xfc00f812f0016 0x138401e89408077 0x196c32f89470c46))) (q (q (w 0x94c18789431f06 0x24b401c88d5013a 0x7c11281870f76 0x347a01ec03f037a) (w 0x10745f3842101de 0x8940c2803d1276 0xec3dd81bd125a 0x7c01c88d5007e)) (q (w 0x1dc496403b927a 0x10744a08a4d14c6 0x2e2432d81fd0c46 0x3e0c4a384ef216a) (w 0xec48b823d1286 0x7c01c88d5127a 0x2d14496403d807e 0x347c49c893700b7)))) (q (q (q (w 0xf40c9841d17ce 0x8f44a18f83128e 0x24f401d8917216a 0xfc00f803911aa) (w 0x4e40ee865c8077 0x38401d803f003e 0xfc00f813903ba 0x3a448b403d8076)) (q (w 0xec01e8943047a 0xe446a801f025e 0x23c17f401f807e 0x41643d9829f125a) (w 0x20dc3498d9f1d3e 0x277c57089c1110e 0x7ac4a0840d1376 0x24ec7878237122e))) (q (q (w 0x166400f88eb1fd2 0x251c286893d09c2 0xfc84d894b0a3a 0xb6c49a892c8073) (w 0xfcc4a08939210a 0x7ac5d784211a3e 0x144c2b7801f083e 0x14744a3850d127a)) (q (w 0x220c4dd889f0072 0x3d1484d8fe90ed2 0x183c45a4039807e 0x160c01a89410422) (w 0xe448b8ed11ea2 0x277c41b884910ae 0x166400f88eb1fd2 0x143449e84e1004e)))))) (q (q (q (q (q (w 0x3d1449f909b1296 0xfd201cc65d007e 0x38e407582d51bce 0x245c791865d0ade) (w 0xe46cc893b046e 0xe600f88eb007e 0x201401dceb11271 0x251c36186f8807b)) (q (w 0xc142058b350ec2 0x3fa449d8f0f007a 0x2db203bc94b003e 0x1dc6cc80fd03fe) (w 0x11fc4dd88071162 0x24c422e847d0b96 0x3fa401c86011b7a 0xe6013801f007e))) (q (q (w 0x27046cf88b10ec1 0x117435689471376 0x18046de862b0ad6 0x9d42cc803f1fd2) (w 0x213c4a340779296 0x13843b086c30eda 0x24b2040c8b10cba 0xeec14f82fb17da)) (q (w 0x30f43cb8e050346 0x144466a856f0faa 0xfac49c828b1fd2 0xe144db80770cba) (w 0x107c1e58d1f0842 0x245c126893b007e 0x7c47588d5046a 0x345c4ff831881c3)))) (q (q (q (w 0x183c30586c51cde 0x24ec44388b10102 0xfc0f58941049a 0x1974270894b04ea) (w 0x7c4758235122e 0x1dc07089471376 0xe1414c89b71272 0x10841e58d1f07d6)) (q (w 0x93449d8fe9083e 0xfc00f88eb11aa 0x2067f48ac480ef 0x27a430086a10fcd) (w 0x20427080d90cba 0xca449c892d0d8a 0x2db41e58d1f07d6 0x2b3c4a38305007e))) (q (q (w 0x2354126893b00ee 0x20600f88eb0072 0x6fc194805b1271 0x2e740bb906904c2) (w 0x172c7ba85c51b7a 0x1dc56789470102 0x8d412689171276 0x23ac01f803911aa)) (q (w 0x33d45984039803e 0x934218893a80b7 0x36f4270851911aa 0x3fa432d865f0c02) (w 0xe400f88eb007e 0x20628e865e80ef 0xfc06cc4810cb5 0x38403b894681c3))))) (q (q (q (q (w 0xc2468b40398072 0x367c3b086670c9a 0x221c45888830d22 0x1da456f8ae11382) (w 0x251416d892d1376 0x43842f98fe90ee6 0x10841c283cb1296 0xfac49c8d1f04ea)) (q (w 0x23546cc821d16da 0x24ec11c8917049e 0x23ac01c894304a2 0x251a03bc03f003e) (w 0x347c210807714a6 0x23546cc821d16da 0x94449d803f049e 0x7c47580391286))) (q (q (w 0x1de1f8841e8073 0x23ac01f82511276 0x3d1a070c039003e 0x94446a8943004e) (w 0x7c475803f049a 0x338c4ec8ade81d3 0x196c32f8dbd0c46 0x252c1c2801f1fd2)) (q (w 0xfc1f8841d0736 0x9c01c80e91276 0x250c2d78ade81db 0xe141cd894b01da) (w 0x3a449d83f1083a 0x7c475803f1fd2 0x2e1c4a040e98072 0x3fa427080eb1c16)))) (q (q (q (w 0x10d44a590e1127e 0xe401f8239122e 0x94449d824f11aa 0x3ae070801f11d6) (w 0x89c1148ac31625 0x1dcc701893d128a 0x3fa43038e0b117e 0x252c87085f3127e)) (q (w 0x245c6fb8385086a 0x251c01f80390472 0x24ec12788d50682 0x38400f88eb04a2) (w 0x802075c94301d6 0x38e0e08b8701c6 0xde407180eb1281 0x235448b83f11bee))) (q (q (w 0x93c11c80e11276 0x23ac01f894304a2 0x1f42070c039003e 0x1a4c3f680150542) (w 0x1dcc57087d50fba 0x251c4ec87cb0f9a 0xd048708255125a 0x78c7f480d5065e)) (q (w 0x834325835d003e 0x10d44a58409060a 0xfc01c8df7070a 0x3884114401581c2) (w 0x1eec746800b1bce 0x11f45e040e3807e 0x2a947758a2701d7 0x3a246de862901c6)))))))) (q (q (q (q (q (q (q (w 0xde445480150206 0xfc1f884351bee 0xe412f825d003e 0x201c01e401581c2) (w 0x235484d8f0f1376 0xc1400a893b049a 0x7c475803f1fd2 0x3de200ac0e101d2)) (q (w 0x183c59a40e3a1e6 0x38c4a386910ed6 0x22c438e803d0816 0x26ec4e08807110e) (w 0x27644a58f0f15c2 0x93446a8f452136 0x23ac01f8fe91276 0x3a401c835d003e))) (q (q (w 0x1dc00a894101c2 0xd401c803f002a 0x2d9c49d401581d2 0x23ac00a8917046e) (w 0x30aa01ec039003e 0x198c49c807797da 0x3d4429487111d62 0x3d1449f89df1092)) (q (w 0xdbc07080e91fd2 0x10741cd894b06f6 0x24b401e8341128e 0xfc411a88d51e2a) (w 0x5448b82371276 0xfc01c801f11d6 0x24ec787800e802b 0x24b40d989391eca)))) (q (q (q (w 0x16943228b93176a 0x252c00a8171029a 0x7e68f8f14801f 0xe67a380271d61) (w 0x2c5c3458c831e1d 0x26ec44f894b128a 0x198c4e4403d9fd2 0x1cc2658999085e)) (q (w 0x3fa46148883007a 0x24e449e8947004e 0x11dc28e850d0072 0x426c7a489d909c2) (w 0x17aa01ccf471e8a 0x53c24584d11942 0x245c2958533028a 0x3c84984391cea))) (q (q (w 0x26ec3d8880711d6 0x215c42488370f8e 0x3e4a28fe913be 0x5448b8ed11969) (w 0x220468e8946807b 0x1274607893d001e 0x24fc4ec803d17b2 0x176422e86231282)) (q (w 0x3d1c01c865d0c02 0x3d247a2909b188a 0x3e7a380270076 0x3fa401cc1491d61) (w 0x24fc768803d1272 0x51401c403b93b2 0xe67f481bf044a 0x24ec78783d30fc9))))) (q (q (q (q (w 0x6e44df403d802a 0x1e9c3f8877f06a6 0x5fc38f8031025a 0x1ec400a89c10302) (w 0x1b6c78f40319376 0x2b3c4a3863f0726 0xe2c2108df7060a 0x221c0f18031070a)) (q (w 0xc64dd88b1113e 0xe143d5812d02fd 0xf541ec841d04b2 0x14ac29980310796) (w 0x540a48ba10b02 0x21244dd87b103c6 0x2c54520403193be 0xf40188145044a))) (q (q (w 0x276449f88eb1296 0x24e47f489bb100e 0x3c46a803b0072 0xd201cc9d9127e) (w 0x188c32d803b804e 0x317201cc0391282 0xf649c801507a6 0x3ba201fcee70cb5)) (q (w 0xfc6de862b0a0a 0xf67f4803c807f 0x3b4201cc03f0071 0x88a070c1451daa) (w 0x306c49f40e39482 0x42c44a387f919ce 0x134427084ef0cba 0x12244ef88370f66)))) (q (q (q (w 0x3c46a89411fd2 0x3a601d8039127a 0xfe46f38e211481 0x24b448b8229044e) (w 0x3a4047809d0136 0xe449e800f11aa 0xc4732893a8137 0x29040b2893f13b2)) (q (w 0x24e41148227028a 0x23547f4808f1bce 0x1174300894b001e 0x2dbc4a386231282) (w 0x197c32d8dbd0c52 0x20dc3d9403191d6 0x13847f480e993be 0x36f428286231282))) (q (q (w 0xc6018865f0cb6 0x23c04e82211259 0xc441b87b301db 0x14144a0893d13be) (w 0x197c6de862309c2 0x3c46a8fe90cb6 0xd407489408063 0x2964270893d01da)) (q (w 0x2ee42e6862b2162 0x3fa401880270136 0x24b2018c00f11aa 0x1e4c5a2893b11f6) (w 0x310c00a81bf1272 0x144425c9069128e 0x173c5a685c51262 0x3dd4270800f11aa)))))) (q (q (q (q (q (w 0x1c34458409b8062 0x250430084e11946 0x251c3149069006a 0x11e43a187132206) (w 0x26c7ba865b1b7a 0x9c02d409b8062 0xc60188f750136 0x133c49f842f1951)) (q (w 0x41a45c48a0109de 0x235431186291ee6 0xc448b800f0cb6 0x108202dc947004e) (w 0x130c7178cf3060a 0x24f204dc0d5128e 0x1a2c443809b1c9a 0x26ec44f8a5b070a))) (q (q (w 0x235204dc9471fd2 0x252c448809b001e 0x37cc41b802700b6 0x16e4a289471fd2) (w 0x26e32c84e121f5 0x16e01380d900b5 0x3e0c7688aaf0135 0x5400788d50d6e)) (q (w 0x24f402d8027122e 0x3fa44ef88370f8e 0x2e2484e405b8062 0x13bc4ef8837127a) (w 0x251c007893d11aa 0x3fa448b894100b6 0x188c32d405b8062 0x196a02dc05b004e)))) (q (q (q (w 0x14146de809b804e 0x9c32f405b80b6 0x2a6487d405b80b6 0x1a7467940d58f7e) (w 0x29a43ae40d98d12 0x36347ba40e99012 0x3b66bb8dbd0cb6 0x235427780150f25)) (q (w 0x449640ef801e 0x64a28015148e 0xe6c13080870281 0x10ec0008d1f083a) (w 0x1f1441a9065085e 0x24fc7688f550d6e 0x173c2dd8b4d0b8a 0x16c7f480150cb6))) (q (q (w 0x2e24077893b11aa 0x24f40188917001e 0x188c72389408003 0x251c0768b890002) (w 0xc47f48917002a 0x1f22000c00f1272 0x3fa400a8f831da2 0x245c0078b890002)) (q (w 0x188c00140878062 0x3a8c6298f568007 0x16c04385bb0006 0x3932000c0ed0002) (w 0xe4001ca591e26 0x3202000c0010073 0x245c00a800f006a 0x402d80311fd2))))) (q (q (q (q (w 0x1e52000c05b1d62 0x32c4655400f8c0e 0x21e1588f2a8063 0x3be12d82af1af5) (w 0x105c4078a230ca5 0x27b2089c9651316 0x3824137412da122 0x242c119897e8283)) (q (w 0x10846cc8c848287 0x174c1d18df11ad6 0x24ec4a28a490baa 0x2fb43628c491e4e) (w 0x24b42158427002a 0x1d4c49c80270db2 0x35620a7c49300de 0x5de2808d6d1492))) (q (q (w 0x161c60c8cbd0bfd 0x2fbc3358177172a 0x189c249850120a6 0x9c03784270856) (w 0x22446b3873682ef 0x269c2cc8d071296 0x1d4c5f6417f918a 0x5fc694848518ae)) (q (w 0x5de1708177128a 0x20740bfc87b1939 0x184c4d3873708ce 0x317c46289c5094e) (w 0x19b46b6894b1122 0x9c4a18599002a 0x27120c0c66b128e 0x6040bb818f89c2)))) (q (q (q (w 0x250c2cc8015128e 0x63a0bbc2e1004e 0x9c4a18599002a 0x2e4c1d988c2831f) (w 0x2ec435f89170dfa 0x7142ff84852172 0x19b405a84430016 0x21243e3818f0d8a)) (q (w 0x235458c8b1b13be 0x13d453f87d909f6 0x24fc4e284a70c26 0x30642e888eb1a0e) (w 0x10b42b187531272 0x250c62f860100de 0x3fa400a8599004e 0xaac24841938986))) (q (q (w 0x251478c8f270d76 0x177c3a989390326 0x20a458c8b1b0d8a 0x129c30984f514fe) (w 0x166400a89c518be 0x9c4a184c31fd2 0x3c9c02b86ba8327 0x15e7f489451e32)) (q (w 0x29fc4a388290d8a 0x10a422e8d091a9e 0x29fa0cac66b127a 0x10dc21f89172196) (w 0x3c646b486730192 0x30c4344869d1aca 0x5dc3a9892d1272 0x24f40ca8193128e))))))) (q (q (q (q (q (q (w 0x21c44e284a7031e 0x1f1c58c8b1b118a 0x23ac683893f13be 0x250462f86130ba2) (w 0x1664013894310ba 0x3c6413e4193802a 0x21c40cac9450872 0x139c275893f118a)) (q (w 0x250c2cc8015138a 0xe140454197804e 0x2ecc79c83050682 0x63c216856d032e) (w 0x13ac4a38d070e5e 0x207443d84ed11aa 0x129c309819309ce 0x166400a89c518be))) (q (q (w 0x3f02045c0271286 0x24b449d8415071a 0x2ecc28d8cb3060a 0x6544dd8807002a) (w 0x207443d808b08fa 0x13b4273894711aa 0x63c309819309d6 0x544e28c5f094e)) (q (w 0x21c401389430b32 0x341c49f872f118a 0x2fca045c5d111d6 0x19ca0c7c52d0ac2) (w 0xd420c9c467086e 0xd7c29a868f1c52 0x1fd45f987070e6e 0x64c40e889115be)))) (q (q (q (w 0x129c4a28f19031e 0x166400a89c518be 0x21c44d380271286 0x2c6453488c51132) (w 0xd941ca418f9296 0x21ec64e8c551f82 0x119c142881d0ff6 0x184c4488adf0e6e)) (q (w 0x129c01389430b32 0x14c422141939296 0x226c448817e832b 0x5c42eb417f9296) (w 0x1a243358d270326 0x24f433688910e6e 0x166400a89c518be 0x23144d380271286))) (q (q (w 0x65e7f4808b1296 0x65630287d90329 0x2172019c03315d1 0x6ee4a081b99fd2) (w 0x9c4a180150b32 0x77e0458174837b 0x22c2618197031d 0x13b40ad88d4831f)) (q (w 0x26b449f818f127a 0x16640138943138a 0x56e0ef806f002a 0x3c142c48f6d0015) (w 0x175c4368b87044a 0x18040ef81c102b6 0x542cc8c5f0116 0x6f4013894300de))))) (q (q (q (q (w 0x64a019c1bd0066 0x32fc37f81710cca 0x1cdc2338789107e 0x127c4e2894b134e) (w 0x317c30988c51132 0x16644a1885d1122 0xcc6ac8577002a 0x422a045cfe9004e)) (q (w 0x21744a08033029e 0x166400a89c509c2 0x3c620a7c0271286 0x25120adc14f0302) (w 0x22c3978181098a 0x2c6c462889910e2 0x226c43d815b1632 0x24f42738789107e))) (q (q (w 0x2504496814f02ee 0x317c30989c510ba 0x9c4a180150b32 0x1072045c033093e) (w 0x3fa4045414f9a3e 0x1a246908d648117 0x235419990a882b7 0x24f427584ed128e)) (q (w 0x6447be8a2e82ef 0x13b44a388d50666 0x138462f86010ef2 0x6062cc8015138a) (w 0x86440f81531b69 0x23c30984f70b06 0x135c26d88d5085e 0x60449e8493134a)))) (q (q (q (w 0x245c045849f00de 0x109c2ea80e51272 0x211c62f80330856 0x13844ef87c7118a) (w 0x3fa400a893f138a 0x60601389430b32 0x54453f8b371d51 0x180c0da845f0036)) (q (w 0x250481281491c8e 0x27144238a9f0302 0x24fc62f88c51632 0x9c4a180150b32) (w 0x245c7f48033093e 0x3a4a0c0c0e51272 0x1441de85ed0e06 0x2a7c51c81b5009e))) (q (q (w 0x63e00a8e471632 0x1dfc7b782c50151 0x52c0a3818f0f1a 0x27147238cb50c06) (w 0x170c475801518be 0x245c07289390302 0x9c4a182e11fd2 0x5da054c08b0b32)) (q (w 0x3eb20bbc4e10e4a 0x51c49e80a10f1a 0x86410b800d1d36 0xcc03781a3145e) (w 0x170c47589170116 0x5405489410302 0x217c01389430b32 0x3fa44ef87c71376)))))) (q (q (q (q (q (w 0xbf401080f6831f 0x2cc19986d30576 0x1de446a89470106 0x1474d893d20c2) (w 0x1384475842b084e 0x35a010c015138a 0x2ce83d833304e2 0x1de449e84931349)) (q (w 0x2ce00a80b3128e 0x24f42498cf709ad 0x8405988d509da 0x27142708177031e) (w 0x170c05489410c4e 0x1bc00a85990302 0x22c01980271286 0x860ba80e51fd2))) (q (q (w 0x40ba054c08b2036 0x8403780a90f76 0x2c8c07140a98116 0x27143dd8e7b1b86) (w 0x542cc80a90baa 0x109c013894300de 0x3fa417080330856 0x152a019c08b0042)) (q (w 0x3fa453d408b8ac6 0x24f43ad89428153 0x15942a540b3802a 0x984136888c81af) (w 0x9b418140e5800e 0x3a8472f40f78186 0x5de81b88de82eb 0xc9c7dd8d79180d)))) (q (q (q (w 0x32434a4181865a 0x73c3ed418f9db2 0x64e21587288323 0x64486c866b1809) (w 0x2a1c13690dc8323 0x64411382290cd6 0x6f61368e60832f 0x364a0efc331083d)) (q (w 0x63a0efc1df203a 0x30c6b5826b0cd6 0x65c1f381df04c2 0x1a5417a841e831f) (w 0x65c0c780c30cd6 0x14c4384418f8322 0x6443358694832f 0xd5474641df8186))) (q (q (w 0xbdc0618a870792 0x2aec06c81ee8187 0x22ca06ccfe90ed2 0x7864ae89050c22) (w 0x2d520f1cddb1165 0x269c38a81e31506 0x252c7468fe9118a 0xf2c6d9875301b2)) (q (w 0x77c13582610186 0x30e0c78191016e 0x27646cb842f0d0d 0x57473040d9927e) (w 0x3663358fe901b2 0x8ac0d181d31fe5 0x3620efcb19153e 0x3fa449f81df028a))))) (q (q (q (q (w 0x3660618191037a 0x1a1c1a4802d0ce1 0x6441808e490d2a 0x3640de866b1d82) (w 0x30e49680c3031e 0x17a206cc9031671 0x22c406f418f8c22 0x29a458c41919022)) (q (w 0x1b1479341bd965a 0x78e05f89b483bf 0x79623289d520a5 0x7ae057850909b1) (w 0x7b65da81b510a1 0x7be02f80690405 0x3fa43e4808f09bd 0x7ee7b089de83e3))) (q (q (w 0x9401685f909bd 0x25320ffc11d02de 0x248a06cc0d91206 0x234449390db09f6) (w 0x8465c787c8841f 0xb4002849d09bd 0x1534215816f004a 0x2b020ffc11d03fe)) (q (w 0x245a10ecc7321f2 0x7c448b421f996a 0x142400581610f32 0x4740a28ced09b2) (w 0x5860ff858d0a7a 0x374c48b80150421 0x5147f4816103d6 0x5860ff853d0b1a)))) (q (q (q (w 0x1341b1810b1791 0x2da45f9870b175a 0x5478c800d0f92 0x2c6c46288990016) (w 0x14a40a28fe91632 0x32ec71d8485023a 0x151433581610932 0x24e2085c91703fe)) (q (w 0x3caa0b0c94103da 0x390451280c121de 0x418c0b041f18cd6 0x9c425d8dd3090a) (w 0x386c28781f104e6 0x7c6654842b185e 0x29aa108ce4104e5 0x2b414782611e16))) (q (q (w 0xac10884bb04d6 0x26ac1978f2a815b 0x2dac10880ad02c2 0x137c242806b00d2) (w 0x30bc0f88abf015e 0x51470d802b02ce 0x4747b489170a52 0x15942b4842b0cd6)) (q (w 0x7fc2c4858d1952 0x43bc181406b8216 0x2dac32b40ad8182 0x16426f4161960a) (w 0x5820f7c20303de 0x85a0b0cfe9002a 0x1f1c0b081a3002a 0x3fa4056892d13be))))))))) (q (q (q (q (q (q (q (q (w 0x15942b48917028a 0x42c2c4858d1952 0x2a056c1ff00d6 0x2b424e816197e2) (w 0x1634654842b023a 0x2b60ff810b0b12 0x10ac24e811d02c1 0x7fc2c4858d1952)) (q (w 0x71c0f741618216 0x50c64a890083df 0x3fa44ef885703de 0x2af42f389408287) (w 0x3fa424289df10ae 0x3fa43e4808f09be 0x7bc5b58b8e83df 0x50c5b487c90346))) (q (q (w 0x38ec05681610976 0x19ac2b4856500d6 0x14a40a28fe91952 0x7fc085858d0b12) (w 0x2b6758806b922e 0x23544a38e551285 0x24e420789408287 0x42c4a041618a52)) (q (w 0x26244998ef483df 0x12146e9892d0c0e 0x12140f541f183da 0x7bc49c81ed03e2) (w 0x58429f81e50a52 0x42c48b806b015a 0x540a281ff0b1a 0x2c0128e8480d7)))) (q (q (q (w 0x1ac085858d023a 0x17bc26c406b83fe 0x1272056c53d03ba 0x58626c810b90d2) (w 0x7960ee85650cb5 0x4744da80ad02c2 0x1ac0ff858d0b12 0x16340f280ca815b)) (q (w 0x7fc2c4806b015a 0x14146b0865a82c3 0x5840608dd309ba 0x16242c6806b015a) (w 0x153c01a406b83fe 0x25320b0c54d015b 0x24144af89631422 0x41d42fc849c83cb))) (q (q (w 0x5ac57e80c5005a 0x24b20f5c06b023a 0x219c79441ed9bae 0x124c2a641ef9a2e) (w 0x182472a41f18856 0x251c46a89411202 0x2b920ffca231286 0x7ac035858d1aba)) (q (w 0x127405f8d5a83d7 0x1ac0f5815f03e2 0x7ac0ae8d83023a 0x24fa0f5c06b023a) (w 0x514217858d0b0a 0x78c26f41f18a52 0x3fa44ef884903e2 0x1ae0f5806b023a))))) (q (q (q (q (w 0x7ba08ecfe903f5 0x5458241e389f6 0xfac7038f8483d7 0x162c2db89ce83df) (w 0x24dc526902083e3 0x163a108caad0662 0x88660c84470b82 0x245c4ef87c703d5)) (q (w 0x250410f893883d7 0x3d6449c421f802a 0x245c00a89431282 0xcdc0308ada8453) (w 0xb5c19a82010416 0x107420f8185149a 0x82c1f5821e8417 0x59c110803f028a))) (q (q (w 0xfe002816f00d6 0x8840a281ef043d 0x1ac01f816700d2 0x76a01fc00502de) (w 0x3cc25a833b18fa 0x18403f8fa501ea 0x1b5207ac1c70392 0x7dc0ed84c107e6)) (q (w 0x71c07a8523083a 0x1fc2de80690392 0x8744bf40f5935a 0x288c3f682eb0c9e) (w 0x277c3ea829f0f8e 0x24b40688e5d00da 0x166449b860d1036 0x17046a386010b7a)))) (q (q (q (w 0x9841f58ab30406 0x1fc10083f107e6 0xcec07e41db935a 0xfc41f9826103b6) (w 0x1fc07a82011c62 0x61c0c6818b135a 0x140b3816f028a 0xa4c210407f807e)) (q (w 0x140b3818901eb 0x140b38189029e 0x68403e8a4c81fb 0x1fc002816701fa) (w 0x3d343f687d480fb 0xadc03640fd925a 0xc143a980fc830f 0x4dc13083291fd2))) (q (q (w 0x7aa07ec1850846 0x1fb4175829f15e2 0x19a20c4c1450faa 0x120c21789df106e) (w 0x397407e81888317 0x39f41948fe9125a 0x108c1828b7f04c2 0x1f409b8185007e)) (q (w 0x62a07ec00502ce 0xb8c4cd4189852a 0x83c0c5c8d5128e 0x1fb472e8a4f1e9a) (w 0xa74344881b0faa 0x347c00282730312 0xfac40d892d1cba 0x62632d860d0a46)))))) (q (q (q (q (q (w 0x347c0c4844d0d4d 0x61a0c4c65b0a46 0x6242168229092e 0x514068865b0c1a) (w 0x5bc49b83eb07e6 0x60c0c2807f007e 0x347c00281670272 0x1f407e81f903fa)) (q (w 0x61407e8d1f17be 0x1f6002816700fa 0x7cc52680f50341 0x24e2068c3f31a3e) (w 0x3d649e89411452 0x206c48b80150f91 0x196c30680f481fb 0x68449681f51cba))) (q (q (w 0x108c18282930652 0x332207ac39f1cfa 0x3f209cc2ff0646 0x34409c892d1cba) (w 0x71c0338145007e 0x59c03f807d00c2 0x34407a8819000a 0x1fc03e81c9038e)) (q (w 0x2140028167007e 0x145201fc00502ce 0x335c4a140618682 0x1fe5688ab680fb) (w 0x21619e8a530841 0x3463ea8eef1c39 0x544a1885d1281 0x401207ac5f31fd2)))) (q (q (q (w 0x420207ec3cb0346 0x15841b4413996ce 0x230c0de8c5d125e 0x8640f480748307) (w 0x277c3d187c701b6 0x1b24363881f0f3a 0xc4c235855d0dce 0x4143cd803680eb)) (q (w 0x86c10c80dd0032 0x275c3d2817905da 0x194c03a88930fda 0x217a01bc3130c66) (w 0x36a01bc0371376 0x266c02387eb0f46 0x11e18982a9140a 0x23c0238407006d))) (q (q (w 0x11e5318138806f 0x292437a84b11359 0x1ac76a406580ca 0x4e668380759842) (w 0x5e667781c50409 0xc020c2c5bb00e9 0x166406f4187865a 0x63685380de8313)) (q (w 0x1d20d0c3d11e21 0x16cc4e741db9b9a 0x3b0a0f4c44f00ea 0x6cc10c41eb8b0e) (w 0x51c54e41b38142 0x7d63358eb083e7 0x33420c3c26b030d 0x105a0fbc31f0476))))) (q (q (q (q (w 0x1e3a0fcc219133a 0x34e20fec3070616 0x16bc62f42058a82 0x85e51d82168417) (w 0x3bdc4bd84fb02ed 0x5de4dd885f10ba 0x23aa10ec85d1285 0x201c3bd421f8b42)) (q (w 0x1df2110d0491376 0x10b2114c7d5014e 0x250c72d8a3f0536 0x13ac679822d8aaa) (w 0x1e3c4e9868b201a 0x9e44a582c1128a 0x1fa455d82ed05d6 0xc4411083650ed2))) (q (q (w 0x102480b8f0f127a 0x13a4116881c8463 0x274c12c84e509d6 0x252c4a282cb071e) (w 0xc443b48abb199e 0x23542048f0f06ca 0x88480b8231013a 0x8864a38409127a)) (q (w 0x2092116c1451415 0x167402681af002e 0x5243e48b6903f6 0x118439b40178a62) (w 0x250a026c68d0ce6 0x167c3ba41af8ca6 0x8c67f487d483f7 0x190211ac5a10ca9)))) (q (q (q (w 0x277c41b8e010bc6 0x2b2445242379fd2 0x1d42e1828e8473 0x26244a488e08477) (w 0x249c7f68233045e 0x20c100422f9222 0x2bec7c38c68847b 0x9067f487690fd2)) (q (w 0x1482111c0b90445 0x316c391851303ba 0xe8c79d865f16e6 0x3fa417642438b9e) (w 0x91e7f482ea848b 0x1052124cfe9082d 0x3fa410d424b9fd2 0x8667f482188437))) (q (q (w 0x27c2126cfe90fc9 0x3fa43e4424f9fd2 0x94e7f489a084a3 0x299a12acfe918bd) (w 0x3fa45cf42579fd2 0x9e67f48ba884eb 0x26ea13ecfe915bd 0x3fa44e042939fd2)) (q (w 0xa6e7f48a2c8533 0x2c6214ecfe91189 0x3fa44ef42b79fd2 0xb6e7f48768858b) (w 0x2da216ecfe91869 0x3fa461342df9fd2 0xbb67f488c885d7 0x36da17acfe91b71))))))) (q (q (q (q (q (q (w 0x3fa452f42fb9fd2 0xc267f489c485fb 0x2faa18bcfe90951 0x3fa44e343199fd2) (w 0xcd67f48bf28657 0x18f21a2cfe90f29 0x3fa44d943639fd2 0xdae7f488b286d3)) (q (w 0x30521b8cfe91815 0x3fa4497438b9fd2 0xe567f48c688727 0x12821cfcfe90c6d) (w 0x3fa457043a99fd2 0xebe7f48be2875b 0x233a1e1cfe90ef1 0x3fa44fe43d79fd2))) (q (q (w 0xf8e7f4879e87b3 0x397a1f2cfe91551 0x3fa417443f19fd2 0xfce7f486b685d3) (w 0x400a1facfe919a1 0x3fa45de44079fd2 0xa067f482808813 0x39d2205cfe90eed)) (q (w 0x3fa443c440d9fd2 0x10467f48d32881f 0x3a4a20acfe91185 0x3fa45ae44179fd2) (w 0x108e7f48d96883b 0x3eca218cfe91d75 0x3fa43b744359fd2 0x10ee7f489ae886f)))) (q (q (q (w 0x37b221fcfe90e1d 0x3fa47d444439fd2 0x11767f48b7c889b 0x3a72232cfe918b9) (w 0x3fa472344779fd2 0x11ee7f4903888f3 0x3f7a1c6cfe90719 0x3fa4555447d9fd2)) (q (w 0x12067f4901688ff 0x3d2a080cfe90201 0x3fa480c44839fd2 0x125e7f490508917) (w 0xb1a250cfe920c1 0x3fa482042c79fd2 0x12a67f49022894f 0x2c2a25ecfe90d9d))) (q (q (w 0x3fa418a44c59fd2 0x132e7f48750862b 0x234a26ccfe91a1d 0x3fa483c44e59fd2) (w 0x13de7f490fa89d3 0x782282cfe918a9 0x3fa479241e19fd2 0x83e7f4820e8a1b)) (q (w 0x1f0a068cfe901a1 0x3fa406a45139fd2 0x77e7f481de81ab 0x5d228acfe913c1) (w 0x3fa456641759fd2 0x44e7f481128a33 0x6f2007cfe9001d 0x3fa479341bd9fd2))))) (q (q (q (q (w 0x147e7f48afa8a37 0x12da09fcfe9027d 0x3fa405944b79fd2 0x5ce7f481728167) (w 0x6ca0c1cfe90305 0x3fa40fb41b39fd2 0x7e67f481f883ef 0x85a105cfe90415)) (q (w 0x3fa40bb42179fd2 0x8767f4821c82ef 0x8a20a4cfe90291 0x3fa411042299fd2) (w 0x65e7f481968443 0x93200bcfe9002d 0x2401f4521900e 0x148e5808b12807f))) (q (q (w 0x9ca293ce951bc1 0x8cc5c842738512 0xa261068cdc8467 0x14ae03a8d711795) (w 0x91a296c34f16b5 0x1fb410c824b0766 0x413411887c71022 0x14ce22480ca8a5f)) (q (w 0x14d64f68e811111 0x1e022a6c1a51915 0x101a2b0c499000a 0x9c2203c08f015e) (w 0xe4c49d456584b6 0x140338dd68ad7 0x15b60608499114a 0xe0c1c2836b0225)))) (q (q (q (w 0x24c42b885731a1a 0x17fc06c83f70c02 0x42cc29e82611832 0x2c4419686ef15d6) (w 0x136c27089971e6a 0x12ec01a800906b6 0x22942b68dd70562 0xc1406080050932)) (q (w 0x221c68b89468227 0x136c27081130526 0x44e18280c10932 0x2d4c0ee853d0bfd) (w 0x126406084db132e 0x136c0798abe865b 0x2b2c138828d00ba 0xac46e9897d024e))) (q (q (w 0xcb408980051bae 0x30424c88a50ada 0xa366ef839281e7 0x4fc4a3893b07a6) (w 0x1ac54890630842 0x10b428484b50bfe 0x49c1458acb01e6 0x44c4be826304e2)) (q (w 0xd46eb82b1065a 0x10bc4cb80050ada 0x229425d84db1ba6 0x251a079c0c10932) (w 0x250a089c93b0c92 0x4fe49c8901176e 0x72481480d90ad5 0xa1c18281d103ae)))))) (q (q (q (q (q (w 0xb7c443905e8517 0x4fc763432d8526 0x250c1a283091ffa 0xcb47688a4d14b2) (w 0x29645b0432d927e 0xc8c53b832d025a 0x49c1458331065e 0x17dc1438303060a)) (q (w 0x19c0e481d703a2 0x136c2708dd30346 0x4b607984990182 0x2d4c0e8cfe103b9) (w 0x126409684db132e 0x11c1fd428b8182 0x11e1978f1516ce 0x2afc56d81610bfd))) (q (q (w 0x304181c4db0012 0xc8e09680f30932 0xc8c1978087008d 0x2b2a023c28b0ea6) (w 0x25f40438127824e 0x12646e980470662 0x49e093897c808f 0xcb640882491275)) (q (w 0x212c1adca650afd 0x67478743f7927e 0x290c1fb832d070a 0x4f4294806b0ac6) (w 0x1bbc6fe808d1832 0x10bc1308127060a 0x2c4401a866b1ba6 0x1e040c3804109b6)))) (q (q (q (w 0x42cc002899701e6 0x4b479a80471696 0x21a046c0c10932 0x1b2043c08d064e) (w 0x36ea046c2b105ae 0x304046806d13a2 0x61e4988eac824f 0x14ec06c839303c9)) (q (w 0x1d1c0cf83790402 0x89c0b781871e02 0x3b1428480f10e4e 0x3b64352804b0692) (w 0x49c02e82f10d02 0x13840048305011a 0x1d4c002878109b6 0x126401a866b01e6))) (q (q (w 0x21c02380c1025a 0x40cc31289aa8097 0x4f45b5408d844e 0x4ec0cd40f199de) (w 0xe143ed816f2066 0x3c406c81e508ca 0x3b142848187011a 0x1d4c26d84e1132e)) (q (w 0x2f0c1358087008e 0x3cc3c0800912fa 0x12c17f805d000a 0x11e0608499025a) (w 0x21c023828b0645 0x126430f8fe0808f 0x12c0ee84da8097 0x1264181404b8932))))) (q (q (q (q (w 0x2bdc4cd887c80bb 0x21c4cd8994810f 0x238c472408795ee 0x47449f4087810e) (w 0x296429e85291da2 0x265c5a981dd0bfe 0x126426f842f09b6 0xa7c0438f1a811b)) (q (w 0x12e43f6889900da 0x10b4118829d0d62 0x229429e8e431622 0x265c26d8047125a) (w 0x1b629480350932 0x14a4162884906b5 0x15840c38a43127e 0x24036805d02c2))) (q (q (w 0x126426f842f09b6 0x146202ec08d006a 0x17fc60c86011c26 0x136c270808d00ba) (w 0x1761138499132e 0x36bc4a9406d9c7a 0x8ba043c8bb121a 0x21c1a289ab0eda)) (q (w 0x136c27082931162 0x17fc60c860116a6 0x17479a84990ea6 0xe8c646408780da) (w 0x3fec68087470d12 0x19ac1a284e91ffa 0x2dac4a18293110e 0x24fc2b085851da2)))) (q (q (q (w 0x159c2b4853d1092 0x138428482c5030e 0x126426f84db085e 0x1b4023805d1e6a) (w 0x542f880870a52 0x3c64385405d810e 0x265c025805c80db 0x3062025c0350932)) (q (w 0x14ca02ec009015a 0x21e0238b531496 0x1082046c5630a9d 0x742056c207143e) (w 0x161c04640f18932 0xd407880cb0cb2 0x11c24c80090bfe 0x197a046c04b017e))) (q (q (w 0x21c52584991a52 0x2cfc02580bf011a 0x12640468b531496 0x1e344168056810f) (w 0x864082851f0032 0x1f1c49c82d304a2 0x1fb415b8b1b058a 0x62c63940578462)) (q (w 0x23605f80af080e 0x10b4361849f00ad 0x2345888d510dea 0x8c43f68f4d060a) (w 0x14f43a9866b1c82 0x11400285df0986 0x2fc0478047125a 0x126401a80150096)))))))) (q (q (q (q (q (w 0x1b0c169891880af 0x134c0a286f50436 0x2347b3858f0b22 0x1fb458d8f4d060a) (w 0xb1411882b70f8e 0x15c3a985ff03b6 0x11c4968499006a 0x5402580bf011e)) (q (w 0x32e2698d6280af 0x180468682811fc9 0x1e5c05f85ff1832 0x1b0c82981871c2e) (w 0xc1406584d70dd6 0x3d340468499000a 0xd411887ed011e 0x24b4025875300ae))) (q (q (w 0x409c38240f1808e 0x8247f2871509d2 0x2c742f885690e86 0x1bac4d180f10a52) (w 0x5405f80590012 0xa7444c8797010e 0x1384829818713f2 0xc1404680cb09ae)) (q (w 0xd411887ed1e9a 0x11c496808f127e 0x1402580570ea6 0x294c58640f18932) (w 0xe8c21b894281e7 0x80c07986b31396 0x4163a985f10ad2 0x4142ff8601035d)))) (q (q (q (w 0x1bcc46a830f1276 0x27e40c384e101e2 0x32c8298e1709ae 0x1fb47a68305011a) (w 0x1416282311446 0x23c023892d0932 0x540258059015e 0x23602b8753010e)) (q (w 0x2792065d0071229 0x3c619b82611a3e 0x15a40788c510411 0x11c6778c1900ba) (w 0x15c0258059015e 0x32c3f6823080bb 0x3ee437a830500ba 0x5405f80af011e))) (q (q (w 0x2f5c26984490ea6 0x19ac0028047011a 0xda02ec04b006a 0x250c46a894709f6) (w 0x98c3408689041e 0x24b411887ed080e 0xa0201bc0bf015e 0x252c16e86bf1a7e)) (q (w 0x288c3e3894317da 0x2be15b8b1b058a 0x2bdc495859f0e6d 0xa4c44f80af1246) (w 0x1a0402e86890d86 0x23401b82731ada 0x143a980350cd6 0x23c023892d008a))))) (q (q (q (w 0x21c00a804b017e 0x86201bc057127e 0x12e16287c7171e 0x1e5c0e481a31041) (w 0x24b401b81d70462 0xf6c6454037808e 0x24b45f689011272 0x15e2648582808f)) (q (w 0x21da02ec1450435 0x26e41fa84e706da 0x8fc2748299075a 0xc3c04e8246810f) (w 0x24c43982da811b 0xf7c1c78786815f 0x201c17d839307ea 0x3ccc47640cb8526))) (q (w 0x35ba078c94f1232 0x10640054105891a 0x40b46a990d8824f 0x4ee0458124825b) (w 0x2c2209ec6c517b5 0xc020b0c2bb0aca 0x5be197907306ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1843357),(1,123708950945945),(7,53332421509152),(10,33),(11,2332729673507765141262236626706454),(15,869290946625511569),(16,14563917939),(19,15101272179),(24,1085497268072366281),(25,1777779),(26,1794162),(27,14698537099),(28,136354543034525),(29,15101288665),(30,12482781240),(31,869281600038428811),(33,1941675),(35,102266259603482),(37,783705502147403802),(38,113652235457531251960594505),(43,103366404595865470422401039),(45,15100780659),(46,1288112508703596558),(48,8892253987565024190600),(50,72846303995931744575815833),(53,14161666199),(54,1666458313682468914),(55,14563901555),(56,1666395641519857714),(57,933978),(58,127008090284239),(59,837731659675033647),(60,72845455256518530608226440),(62,871584749322847063538360516640),(63,9150670554527729844392),(64,132506252411025),(66,16174817449),(67,20106845318691549277119608291326361631),(69,981904030141407347),(70,11142189240628413808657),(73,1612351895497400358),(74,117578587760862821385158673),(75,7600761199081552486428),(76,8855148803294063091727),(77,15101296755),(84,8855446081557708406826),(86,66498041314736912911769740),(87,63228898762790),(89,131956429406296),(90,1040445877024596103),(94,50033080918045),(97,69823362131476081516896302),(99,113809051148334),(101,1747463180235702304),(104,927820691297132586),(105,117658348617879),(106,1022603762376443580140264611857),(107,995415378779332723),(108,105565599793213),(111,940931153109909556066077073440),(112,8523368653383382794263),(113,716158662482182278),(114,72846303838287613058605191),(115,932332544577388678),(116,176479401771068),(117,1085489020795486409),(118,136904298848413),(119,1035930730445004973),(120,5801279234161443785724697627803695),(121,8892199940522480312476),(122,1117015867521679512),(123,1040427732599824519),(126,103914251182127),(128,4169401060404111040544),(129,7121258451406152687760),(130,1630356946479964171),(133,8302016736649281101962),(134,28110587807869520008265734),(137,8855301948773285625888),(142,47834259308566),(143,74962293196215708481609896),(145,118761685672083),(147,752188558744338570),(148,8523413690482456576143),(149,569518312461471699435135221875),(150,932341340804718745),(156,1121523315238363340),(157,4422102624257213091369524367876211),(158,4169432588352093806624),(159,8264979100322060959775),(160,869298093853827206),(161,12987588814957059997728),(164,517963990832963606),(167,106115221487773),(170,104576326557677773400432651),(171,3172948079714691530758),(173,13577925162657395777615),(176,69520097604860550063407238),(180,10551947470165694996494),(182,12618090910408166268998),(183,8486371564851475628166),(185,2454456317570696588201617558601759),(186,5755902118286949277722),(187,39881383673105234429523128596029956128),(188,8080574727574888022163),(190,569518312424582741825109966982),(191,7626800063993263472034110709104712),(192,9187564043225642967215),(193,4427732050174582161440),(194,1121523315909517519),(196,940931153109351108063015690272),(198,63145470000320873704917182894846730272),(199,12765664862997775097882),(200,1072180602568011001676402483232),(201,136355885195379),(202,56826829549478661405584010258208637000),(203,522480784801194034),(207,972877035583225992),(208,11584848044704326213661),(217,10551947481160811274251),(219,409871000759779357),(220,53332421574688),(221,119853277708320),(222,7584055356),(239,63229502742570),(240,65893541421349664530628668),(241,4169401059853214154769),(243,97317987409966),(244,1040455223410811022),(245,65894464010804413272228039),(246,1035921382314131502),(247,7121285471904204005522),(248,8006855315719552426126),(249,1841989291702673418),(250,1859771),(251,508942495779119121),(252,19647110820264355939172366),(253,12987052816778589241376),(254,1842007985212497967),(255,129666149599750533340594208),(258,64987621918987124745617555),(261,544988887400054809),(264,1085473624813707417),(266,569514684244995685410338291758),(267,18136064199188913963876374),(268,1288047087694594062),(269,1288047087694561294),(270,123151409938464),(271,83569393999959),(272,74962256289203557771894816),(273,932332544376094865),(276,2914878324013321682975),(278,1040449725315268631),(280,432),(281,436899195593678877),(282,12986944724889504055321),(283,29319808788877587429597198),(284,69823509831548704830636170),(285,72544072590571531473723507),(286,7564011833272860573841),(288,160950038681611827457787420690),(289,9187559536325937012850),(290,1360113478899384334),(291,1360113478899417102),(292,1441187618644951072),(293,1441187618913386528),(294,1441187618913452064),(295,1020099166546597742856454406176),(296,17594266599438),(297,35737349390365),(298,53332488683552),(299,29319845722916825407553568),(300,222104838832168),(313,132502829457542),(314,53332421525578),(315,710612040699212945765163065358),(316,1441187618644819997),(317,1441187618846277664),(318,66528171720760),(320,66528171884636),(323,96768768565387),(324,62266542601536204991356950),(326,648580473110888480),(327,74962256293718162583183475),(329,413),(331,1121515067826962569),(333,36574249204342789171839005),(334,420),(347,416),(353,1414190210337841178),(354,428),(355,29318849472627257553166362),(358,136904768495797),(359,97318457401482),(360,65894353213217790045126798),(365,424),(366,123623216985036756824997898),(367,17594266632214),(372,747746613439932897057971732522),(373,10551893412126692425745),(374,4243215057748501389391),(375,96768433111086),(378,14020966698481915174944),(380,9150666051479267647654),(381,1441218405574549536),(382,36574249190831991095230496),(388,53332220182560),(390,596749966435813976744113995805),(394,36573585076520139421384721),(395,436897546729029661),(396,7584153680),(397,2398342459554523201553),(400,33851841631294956146851856),(402,842268247806033966),(405,63228831383590),(410,63779392733266),(412,75264524642104469267742834),(415,1121528812259319953),(418,53332488618016),(427,1049465168827113642),(428,98968060182643),(433,29319845686869884500394006),(436,544999334170386520),(437,66528171753532),(440,544988887132012576),(453,544988887400448032),(454,292759817054060569),(457,35738154827808),(458,26391433527334),(459,14462787817083144306712),(462,136901614207129),(463,63778184716348),(466,1121523315305160857),(467,9187523502581048737944),(468,436899196801646618),(469,136352328261784),(470,66527433523256),(471,53332219789341),(475,1414163272303001642),(476,1008911879848984609),(477,1414163272302936090),(478,1414162721943142426),(481,508960090113040416),(491,36574175444400737622622240),(492,11807033183448947097632),(494,224854490456104),(497,4280058992004220321821),(498,50583642456090),(504,517964540790104090),(505,10551893412126692392977),(506,35737886392352),(508,87421711663243),(510,616566985867583820107105132576),(511,11806564761258609205280),(512,36573585126059736060657695),(513,594279228978066643760893263987),(514,9187460451637516640371),(516,1020135437826175646525613670425),(517,11806461178465904492561),(518,463919145969901590),(519,517963990765789215),(520,409845160357371918),(521,27918860446),(522,7785553980),(523,6577274922),(526,59379735453738),(529,48384350666774),(530,216059672625224),(536,3579078225698459222047),(538,3357663223379967320078),(541,72541378816405794373943310),(542,12322888955985366491143),(543,19647258389713345988214801),(544,25995004526041467670028294),(545,29319698112917294823981070),(549,1085481323139948679),(550,8855139796093399326751),(554,1040455773166362759),(556,1049465170840576134),(558,927820690223259674),(562,35738154893344),(565,279801350429790208583092281358),(566,36271648864101102483046444),(567,8560329705974331482318),(568,75264118786712700137881800),(570,109412682498185),(571,5829873739417730383931),(572,409860003831472142),(573,10551947454772330766350),(574,292759816450072593),(575,8265069139327850340378),(576,508942495779250208),(577,10551749296938616569873),(579,8486335536606225973407),(581,36573585126074030047592480),(587,62129386946608),(589,8117553794013985955987),(592,436897547668365329),(595,409868250168680467),(596,62128917176368),(598,72541304975409945319432221),(603,517959041084203055),(605,1035941726299480203),(606,63779258458189),(607,13208413755560453529638),(610,19647258443765338347929626),(613,355810211233259546),(614,1504246261309063182),(615,1504246261309030414),(616,1504245711217672206),(620,544998783407841367),(626,91280983714334314741415950),(628,544988887064903712),(635,6775032974612055878588697816588305),(636,7464223873909382567510261274902572),(639,12987016787981636984849),(641,65894168840374084862853258),(642,66528171925564),(643,1085481322602963049),(644,116562259992721),(646,1116976274834063392),(649,544998783340470301),(650,544998783004925981),(651,100953792421997814362005518),(653,63229167198250),(655,1360119526213337102),(656,1855518784631537696),(657,114363102093463),(658,1121502422168338577),(659,837766299459616903),(661,69823509831548701609443443),(662,517946395894956051),(663,475388622307086762605864542222),(666,8892195421527541555231),(667,29319808829428677921341472),(671,118211795902578),(674,120410953375858),(676,118211661160562),(677,981902380739747955),(678,270248416054075421),(680,9150593986731289845789),(681,981902380672106611),(687,136349642924089),(693,105557143191584),(700,29319845736439718850330655),(705,1540279456911376406),(706,1540278906820018198),(724,1837521980254421017),(728,36271058496239748084465688),(748,9150598488137800417432),(749,106114684625049),(757,1558296054712582170),(761,1117015867252736089),(774,1080987069696835665),(790,136905372475561),(792,123160135155868),(793,12987016787981636993041),(796,871584748658485019619367772192),(797,87420772081710),(801,932332544376094855),(802,86441406191725022686732313),(803,75264487744115471537471603),(808,1585320401323098144),(809,1585320401323032608),(810,1585320401054597152),(821,1859699),(824,96217938968721),(828,132504104689839),(830,517967839324946511),(833,8892371099300633370793),(839,36573880323514957748928556),(842,8523413693231168536710),(844,13355960679953819361322),(845,297139463225581012236298698758),(847,936862531476611143),(849,1121523315976626377),(855,9150634525732053311656),(858,8043492070650799120522),(873,1121528812594897041),(875,113812741693455),(879,96767426256942),(881,63145794026134200302842725932959539257),(882,34155733450810477121011761),(883,1657386792527724592),(884,1657386792259289136),(893,127006881923187),(895,1117015867454496920),(912,12987052816778052313120),(916,136355885252723),(917,134704335847539),(923,1693419988130267224),(924,1693419988130267192),(925,1693419988130136120),(932,1121523865060548665),(938,14631256179),(942,208914994790460),(943,208914994659388),(944,208914457788476),(945,968387730009702535),(946,981902925864427635),(947,972895727683526770),(952,1589806406549569568),(958,130868618266211813188427790),(959,213856219643910),(960,8486466158039661658246),(961,216055242899462),(963,213308745809960),(965,222652312666118),(966,224851335921670),(967,224853617901608),(968,136902151200949),(971,3547451),(977,3514641),(982,708166385832460672309781717020),(987,35063091929836598472204317),(989,96217939026059),(990,569518312498405754068088193139),(991,3383583),(995,3514655),(1000,218256548134952),(1001,216057524879400),(1003,220455571390504),(1005,96217939001483),(1008,17531343052985563827470346),(1009,3350827),(1012,3481903),(1014,3547439),(1015,7261360160768925175141195976376392),(1016,3186995),(1019,3350835),(1022,3383611),(1029,3088705),(1032,3547457),(1033,3285329),(1034,3099395317538511470598),(1039,224306009833544),(1048,981902926938169459),(1050,3481935),(1051,3514703),(1053,1589876778917920848),(1054,2454453841690544221455374980022290),(1057,3383639),(1058,34760011924705551143452694),(1059,3449175),(1060,3514711),(1062,132505379938449),(1063,1085497268139204777),(1065,932347938948243606),(1067,3514715),(1073,19647221536763092773609498),(1074,1085473624343945232),(1080,3449191),(1081,3481959),(1087,105563720744993),(1089,3481963),(1090,123709555286161),(1093,127558852501670),(1095,103915594293390),(1096,16643956851),(1098,4169378541857157906458),(1099,131951999426590),(1100,3449203),(1101,222657614946376),(1102,9150670554527931392200),(1105,118761685377159),(1107,87421510361134),(1109,136903694753961),(1110,9150670554527931400392),(1111,702645114417717281),(1116,1013423727491358865),(1120,132502963200105),(1123,10671538203),(1125,11806208973589243494429),(1131,100953275899579284265820174),(1140,1085463729074856075),(1145,136902151102633),(1192,8486484172436359430303),(1207,106115490029747),(1208,846820507706404471567714803734),(1211,136904298659993),(1212,8486466127797655748697),(1214,96768768655499),(1216,6774919088359793276237139554197518),(1223,4464630029828141572125),(1225,111834788980404120722473010),(1231,9150621011629736509529),(1235,3449209),(1236,240188176272918688670088126495),(1238,119311441690777),(1243,136902151110825),(1246,96768768532615),(1247,32989308665882),(1249,8892267506061763010702),(1252,9150666051479267770566),(1253,9187564034978970435768),(1254,14315218372491477352488),(1255,977397681265098894),(1259,3547423),(1260,136353804386393),(1262,8855419025868775497821),(1265,75264118755188602257924300),(1266,66498779238556251163148428),(1267,968382784086392978),(1268,1360119526280519694),(1269,29319698144468883111936022),(1270,1008911880251637793),(1271,36574175444396339576037408),(1274,1013423728900579470),(1275,1441187618846343200),(1276,1085481323408703627),(1277,12987016787981905813536),(1285,1040449725315334286),(1287,842269349062525062),(1289,132506252411087),(1290,968387730009694353),(1291,87421443301462),(1292,113811198828698),(1293,716152614698401838),(1294,87420771614766),(1295,869298644347756697),(1297,3514721),(1298,8892371099301170503857),(1301,4169378527562231570464),(1303,120407060603014),(1304,102814874558598),(1305,3383643),(1306,436899196935856145),(1307,132506654736553),(1309,1292566082363932698),(1310,1040428282691068039),(1311,123709823328401),(1312,87421711769734),(1313,9187564043225643245683),(1314,3099395317540793450536),(1315,1121523314097250473),(1316,1040449725382910154),(1320,932332543839166598),(1322,109416641823901944197537822),(1323,1116998822272499864),(1326,69521389070625237620080840),(1328,31131758528153741401669642),(1330,136354475982937),(1335,1121528812326428718),(1337,113812004135051),(1338,1121502421832638609),(1339,106114953126063),(1343,213310893555784),(1344,87421510426771),(1345,102815008759955),(1346,716156462653554746),(1347,102815008776326),(1348,292764765259038737),(1349,788217356501565579),(1350,842269348257251467),(1351,1040445326933483655),(1352,932341340804694166),(1353,1085473625686343855),(1354,1085463728135282833),(1355,79172421296209),(1356,3383631),(1357,34155733468823776454246414),(1359,3416411),(1360,9187559539076595622088),(1362,74962256122560483270262928),(1368,123708951339206),(1370,932347939015483531),(1372,132505715417264),(1374,123159933321309),(1377,1040445877024571527),(1379,114363102224523),(1381,132506721845420),(1383,132504104632497),(1385,118208171557017),(1387,7084382987553988771984),(1393,968361341193633926),(1394,118208171532426),(1398,118210050777247),(1399,106115490021547),(1400,6936818043812565958807),(1401,1918659564040838266886),(1403,1116979576859156510),(1404,10551803340134145040406),(1406,117657945956491),(1411,123709756735695),(1412,837765749099577482),(1415,1116994973847191595),(1416,132505379938511),(1421,3416427),(1423,132505044328590),(1424,134702188085363),(1426,32989308665903),(1427,1085491220020134095),(1429,1080969473349263407),(1430,208914793332796),(1431,932336942758183047),(1432,123709555277981),(1433,96768432914478),(1437,118211594215559),(1440,1080969475833340048),(1441,9150670557827942711496),(1444,8043748803866770071667),(1445,1085491219147604110),(1446,136904298930380),(1447,6774564996098088503714114319933463),(1448,1121523865061326963),(1449,123709890977992),(1451,136903694032953),(1452,9187577558973267247304),(1453,32438948847642),(1456,711654513233231905),(1457,66497856869814173953056908),(1459,12953493680),(1462,1116998823077904536),(1463,132506252378321),(1464,87421510361227),(1467,113811198828691),(1468,9187564034978500583605),(1469,132503232192558),(1473,119310837670039),(1474,8486475169637500330190),(1476,113259361591311),(1477,136905573990569),(1478,79167991570447),(1479,95667175546895),(1484,486438792501616669),(1485,1504253408134668358),(1489,127007620407462),(1490,1121520016703504534),(1491,7121285483450149871763),(1495,8117436689975294009492),(1496,199019188731978),(1497,1121528813870252208),(1500,123709622419609),(1501,132505110650929),(1503,1558295504151109661),(1504,132506722214096),(1506,827009236169709322316370542671),(1507,5801279234161443803774831741747232),(1508,2140056527769685803014),(1509,1040449725517127830),(1510,1558298803491651610),(1511,936862535705043083),(1512,3383355),(1513,35738087718944),(1514,29319808829438023770046493),(1515,1040455772025503878),(1520,35738087735338),(1524,1711434386572714076),(1526,12482633771),(1527,114363102478471),(1530,136904768421977),(1531,8486475169637500305608),(1532,8486466158589753508040),(1533,75264635363109005894017224),(1534,1121520017039089872),(1535,118210050646163),(1536,1121523315976634537),(1537,8560329705974331457736),(1538,1040455772629491847),(1539,1121530463808970968),(1540,292766414593589277),(1544,75264118786712700272099528),(1545,123709689503900),(1551,98416425255046),(1553,1121528813870252205),(1557,62128984121386),(1558,8523377664984039940300),(1559,981899081869263046),(1561,1842020078430904330),(1563,224306882388040),(1565,1085497266461483153),(1568,1504311682318065678),(1572,508942495980576800),(1574,102266997956777),(1575,1121528813870358736),(1577,9187564043226247241842),(1580,12952510513),(1584,58337570675922776699854991),(1585,355810211233259542),(1586,136902151184556),(1587,1121528813870080169),(1589,50033080901658),(1590,716152614832693382),(1591,87420973490319),(1594,1666466560019808338),(1595,34759827421229969580310534),(1596,118208171483271),(1602,8855306451275415355536),(1605,32989308600346),(1608,75264524642109967228846280),(1609,508942496047685664),(1611,1040437628540108969),(1612,8080516174183870578843),(1613,788217356300263559),(1615,972895731106177177),(1617,208914994831452),(1618,846820508149126327687409426454),(1620,8043753311868605218931),(1623,8560329705974532849870),(1625,1085495067505336465),(1626,409860003831472150),(1628,9187564043226314039467),(1632,199018182058061),(1633,36574249231379233027620896),(1634,11879637135),(1635,1585320401054203933),(1637,127008761258150),(1638,1040450275608019079),(1641,118207768879242),(1642,132506252443860),(1643,871584749101432061770966245408),(1644,1044962122310992040),(1645,132506990280785),(1648,132506252443863),(1649,981902930294153331),(1651,132506655137993),(1652,118761684885527),(1655,121510733349021),(1656,132504104665233),(1658,136903225057395),(1660,11142549525300135714843),(1661,136901546647641),(1662,116010557792371),(1663,126458401448087),(1665,12618090908207934595091),(1667,136903762043084),(1668,1121523315976560841),(1669,136902151110809),(1670,1121523865396904051),(1672,1932087675817869326),(1673,1121523865061171353),(1674,5608458752491461664792),(1675,202317723467824),(1676,10551893420373096783894),(1677,132502963167313),(1678,132506655072457),(1679,106115557032093),(1680,1657386792259428431),(1682,113810125045905),(1684,8486479672687237652682),(1685,1080981022584717456),(1688,113809252556943),(1690,8043712770123626700938),(1691,1085463728873414795),(1693,1711434386572542012),(1694,1121528812863561843),(1697,777460801270952862130324717608),(1698,1612416773058781282),(1699,121510599155912),(1701,132506722107595),(1702,9187564043225576104141),(1705,113810125037703),(1706,132506252345520),(1707,1121528812863619241),(1708,1117015867454570701),(1710,113812742332555),(1711,113812742193227),(1714,136904834941030),(1717,1121523313761656947),(1718,1121528813870399662),(1720,981904029939548275),(1721,1612345298024603689),(1722,1040449725315375251),(1725,1035924683063902376),(1726,34155991763780352463994912),(1728,15200626076826045120544),(1730,74961702832842558601289880),(1731,1558296054712623130),(1732,1121528811319795827),(1733,1085495068377948360),(1735,1121523865262686420),(1737,106115557187752),(1738,134704738500723),(1741,1013428676367556761),(1742,113810125013137),(1744,132504104607790),(1745,12322785372643577421855),(1746,9187519000082476769395),(1748,96768164479022),(1749,1116980128896524377),(1750,12986944727088460570656),(1753,103916399558813),(1754,1842004685268148230),(1758,123709890822301),(1759,53170438334111096570304130470648160262),(1760,1819489987075645487),(1762,10551803340134145040398),(1763,1085463728873414798),(1764,113809185431598),(1765,1085463729074946190),(1767,986375739837407374),(1769,932356186829086859),(1770,240187269024894923367306575878),(1771,1035924132972314758),(1774,896312544523829383),(1775,79172421034033),(1777,1085463728604979342),(1778,1040455770481967273),(1780,936862535235526815),(1783,106115490029721),(1788,235301998436383),(1791,1085494515534741673),(1793,716150963417391185),(1799,1040448076048335047),(1802,1121528814205984944),(1804,181972664418344),(1805,972895730300936330),(1809,100949106403997718168330257),(1810,837765749099683982),(1811,557138306461838821665126088838),(1812,208914994389037),(1814,8486470663288824971407),(1817,118211392823431),(1819,7932816108707785031814),(1821,1040455773166624934),(1823,1040449725651321031),(1824,8523413693780991524998),(1826,127008760782983),(1828,1121528813870399654),(1831,1040445877024710791),(1833,1121520017039106255),(1834,12987016787981905428497),(1835,1049465171377447046),(1836,106114617548942),(1838,927828394320977935),(1841,569518312498392242719450267763),(1843,102815008792726),(1844,716158662683582609),(1845,916150590515426508145647042576),(1848,148570638288726494013376643090),(1849,8486484121854327513130),(1851,1008926177123631179),(1852,96217938968711),(1853,96217938993287),(1857,106114751766574),(1858,981898531508961418),(1859,6936818043812565958802),(1862,96217938935951),(1863,8043712753078981705863),(1864,101716571013289),(1867,9150593952648576835612),(1868,12987052816778924843040),(1873,1085491220020134100),(1874,15827824379233628250182),(1875,9187577554024525258919),(1877,968383331963191431),(1879,916145150349301292709144051742),(1880,1532018),(1881,119857237205085),(1883,1013429777423040668),(1884,1103505618395398300),(1886,131957033476281),(1888,1121523315976298665),(1890,1013423729169260689),(1892,569519219266552935536223912070),(1893,132503030800430),(1894,132506252435609),(1896,117658348617751),(1897,118761685573767),(1899,14021083914119762370589),(1900,74962256293718159898493070),(1902,136905372336297),(1903,136902151209113),(1904,1121502422637977753),(1905,131955220553809),(1906,9187451438390478045365),(1910,113260301246479),(1912,75264524642109967430238414),(1913,87421443252359),(1915,106393515591103980252037152),(1916,199027511091242),(1917,13651108582381641228307),(1918,103915929821352),(1919,1085495067438088337),(1921,93469629595694),(1922,120407194837127),(1923,1585381974309830688),(1924,1121523315305357481),(1927,136352327991353),(1932,15435980899),(1934,932347937874485393),(1940,12987016787981838319633),(1942,8523413693231168536719),(1944,87421711687819),(1947,1751932692720738310),(1952,27506087995559712257204238),(1953,1085491219147202705),(1954,123709487816849),(1959,103367400792108542871592982),(1961,9187460449436949430387),(1966,13577312604387052888081),(1967,12765583798204147130397),(1969,136905372737755),(1971,132505983983792),(1979,1823983689688825871),(1981,1085497266461343889),(1984,87421711753363),(1985,132506251927705),(1989,1121524412400894064),(1990,79169199677487),(1991,936862535503691847),(1992,792727003308638254),(1994,136905372278833),(1995,927827290380312637),(1996,1121528813870096557),(1997,932341341542989959),(1998,12765664862997775114269),(1999,1585320401255989280),(2001,8043708210992957235217),(2003,1085494517749522601),(2005,1121502422705283248),(2006,15054128484548048707616),(2007,981863890114289680),(2008,8855419025868774957083),(2010,12987016787981838704672),(2011,8523382166934332252302),(2013,1121528813870317752),(2014,12987016787981637378080),(2015,4169401053256882585629),(2017,119859249930267),(2019,86446239810705904330080287),(2020,1008911880117420065),(2022,1040445325121503367),(2023,1657386791789404177),(2025,9150422813657874776121),(2026,1824007880823758854),(2027,13355960685452182904911),(2028,8043645193034236928064),(2029,132506721984685),(2030,1558295504352436235),(2033,136904298914000),(2035,936862535235395729),(2039,1558295504352829466),(2040,106115422855313),(2041,12766128796983192379418),(2044,995409880751382726),(2047,87421510426762),(2048,136902151053457),(2050,32989308641306),(2052,1324114368828596230),(2053,1837521980254511180),(2056,69823472938063306794721394),(2061,118209245339783),(2062,132506654875817),(2063,72846304009446391815987376),(2066,12618554794363924963398),(2067,1035951067315855456),(2069,8855328947281171587153),(2070,113810125070475),(2072,111611101716619),(2074,932332544376094859),(2077,8855446057364291846193),(2078,1657386790648553519),(2081,702640711069573136),(2082,66497856833785376934101137),(2083,8043428996612623147089),(2085,932356183070220359),(2086,28724166703),(2087,15089729419809256800296),(2090,864776896872423488),(2091,34456304550111119189278738),(2099,1711429986982305821),(2102,199025228652642),(2103,968370137823649937),(2104,7600743172038122463310),(2106,113813212414094),(2107,14020534422193027555388),(2110,9187577559523090161868),(2111,8486430078658799058986),(2115,9150593986729276547159),(2116,8855301933380122583070),(2118,981897974974750798),(2119,12618036865563303231567),(2122,8855365002463449587776),(2125,136904298438801),(2126,1504252308690165774),(2127,9187564043226247004313),(2129,5801279235974610861471135504269343),(2132,1121528813870227632),(2134,1035930176594927674),(2142,111230030706471563319312431),(2145,1035913683047817277),(2146,63173310847859545213141137),(2147,121509928083591),(2150,27505460738705562454450198),(2152,1932094823784333338),(2155,9150666051479267565703),(2159,616564264862611905650470617239),(2160,118208171581585),(2163,1121520015226773657),(2164,1013431426153570446),(2165,75263749811297729922900116),(2166,75264524642109967228846253),(2167,981898531509198990),(2168,75264524642109966758838415),(2174,1666458313749848114),(2175,119854485659731),(2176,846825948315481241548315213846),(2178,64685132191654785854931088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61e1f082c70725 0x62e21c8d110589 0x3ef41b2846908d9 0x201c42f824b0492) (w 0x6be854907c833b 0x138c26684a30689 0x6720e4c2c5106e 0x67637486e70596)) (q (w 0x351c19e8a490d5d 0x35542dc85bb1b16 0x7462858a1319c2 0x1d20edc7130eb9) (w 0x13020eeca0b03e2 0x165a0f2c4d509a6 0x17fa0f8c5951ae2 0x24ea0e2c547038a))) (q (q (w 0x1bd45954207915e 0x2044118420f860a 0x8fe69b892c845f 0x802145c3331259) (w 0x8c209bc13707da 0x1272100c3110efa 0x140a034c0690bf6 0x2d600280b508a6)) (q (w 0xa6616f8ce907c9 0x1642158c6791259 0x2c2215dc54702c6 0xb1e0028ed31146) (w 0xbfa165c0a51b69 0xb4e1988cb921e2 0xc0e1848d1b0759 0x14e0298055082d)))) (q (q (q (w 0x242c4ae831712fd 0xc8e193892c862f 0x24b2157c2af1259 0xbb44a2432d948e) (w 0xbf2176c93d1282 0xf3c17442fd87a6 0xcce3b88f9e85d3 0x102219bd0d71259)) (q (w 0xcf64f5884309c2 0xb14128884900ad 0x5cc75240578612 0x14c10c41739bf2) (w 0x5b422f819486b7 0xb1412a83091092 0x524652896882db 0x6566e5892c8293))) (q (q (w 0x28410c80550315 0x2e6c273908f18ee 0x54c4eb8847106a 0xa7416d82550612) (w 0x62e21c840d0462 0x402a0b9c59f02e5 0x5b400b83a91866 0xdb60c5893c86cf)) (q (w 0x2ba077c32701dd 0xa7c131851b1182 0xfde298867c864f 0xfee48f86651242) (w 0x2402203c40f1281 0x103600089411f3a 0x11e2207c0011201 0x24e47e1836702aa))))) (q (q (q (q (w 0x24fc16288571286 0xd9e53280b282ab 0x24fc4a081751285 0x24e4119890082eb) (w 0x60a119c9411286 0xf44232418387a6 0x95482389468833 0x24047df8946886f)) (q (w 0x251a22fc93d1272 0x11a649d89390306 0xfce1f989d70461 0x181c1a284c70bd5) (w 0x11b616287c70432 0x9a2246cfc31286 0xc2c00c87830fbe 0x1224253877e8033))) (q (q (w 0xb143e381b314fe 0x104c54f848c84d3 0x12364a08015041a 0x2354480851d0619) (w 0x24ec18d80010912 0x12662468939036a 0x197432f8d1d1b79 0x126429a887f0a3a)) (q (w 0x12364a0848d041a 0x1d2116c08f0459 0x8b423c44998066 0x552116c939196a) (w 0x8b449f8155881a 0x8342098a9f127a 0x24f2116c48d0cda 0x3ddc3fa448d891a)))) (q (q (q (w 0x3fe4617435386a6 0x5a613b8168893f 0x3d042948cd31795 0x1bfc24a8485011e) (w 0x1d46168a4909ba 0x5148664277889e 0x26b429f8f0f1796 0x1d413b85011622)) (q (w 0x3c3c18281f884ef 0x7a42de901f011e 0x6d403a82770a16 0x123411689391276) (w 0x8b6218894283f3 0x4480861108ed 0x8b449d820d07a6 0x7e60fc8939127e))) (q (q (w 0x1a2413d880b0e6d 0x1c5437a86f1060a 0x9ec5dd873684ef 0x22f445b8811134e) (w 0xf4c13b86c30eba 0x7e44a042778e2a 0x11b20fcc947002a 0x24f40da82c510ae)) (q (w 0x11b64a089431272 0x93e18f84fb049d 0x167c23bc075127d 0xf5c4a1448d8b32) (w 0x23c0ee44b594ca 0x1c8413444b988f2 0xea44fd855d1296 0x11e405281b50786)))))) (q (q (q (q (q (w 0x24e44a1829310be 0x9a64a0893d03f2 0x448086c51731 0x250449e89390912) (w 0x59a134c1f904d2 0x282c0ee82390012 0x157a05ac0bb016a 0x7dc46f41dd8972)) (q (w 0x12041eb892d016a 0x1d4227859903ba 0x413c73840b5841a 0x180c27a8151103e) (w 0x15e42748cb50752 0x6d44a18389071e 0x252c05a893f096a 0x2d649c826903f2))) (q (q (w 0x7760f4808f08f1 0x32d41e881511ce1 0xe241c780011202 0x106448041e9836a) (w 0x24fc0f4800103ef 0x24e405a894b03ba 0x5449d894104d2 0x138c30a8652816b)) (q (w 0x1e3c2d48fac83bb 0x13da0f4c1dd070e 0xc244eb88370b32 0x1b8a0fcc231058a) (w 0x3cdc4e642398e66 0x54c1858307010e 0x29c02b84cb0a5e 0x77480540878b3e)))) (q (q (q (w 0xb7c052885f1b6a 0x9a612880570526 0x21e2cf83c3010d 0xa342328a3f0abd) (w 0xea6480894707a2 0x13b40fc43d780b6 0x38a41c7832083f3 0x106638a89f705f6)) (q (w 0x132c0d881ad0031 0x10640538c630a3e 0xa4c458880703f2 0x250c5e982310fda) (w 0x19b449e894b1272 0x13b420c40198db2 0x22c4403808709d2 0x24e44a18bd30526))) (q (q (w 0x6449f893d1296 0x27da00cc66d0db2 0x27ec1e1855d0472 0x221c42f88070e42) (w 0x24f44a382931162 0x644a589391286 0x169c7d64019802a 0x21e0ee8721103e)) (q (w 0x1cda00cc0191275 0x1c5411cc17f08ce 0x19b42748e990b3e 0xa4c44f885f0db2) (w 0x252c4a18499127e 0x1b9413d43c38032 0xa4c4038fb70aaa 0x804496441989d2))))) (q (q (q (q (w 0x235420c808f0176 0x251c25a824f0712 0x24e44a589430526 0x2d41e1828f127e) (w 0x24ec00a80190cd6 0x6401a80b48033 0x94416582de8033 0xa247a28e5c816b)) (q (w 0xb143e3820d0436 0xd7c0838e708513 0x6940d08af90597 0x11941c9890104fe) (w 0x1e5c16287c701b2 0x24e400081a18462 0x6600a893b0032 0x41fa1e1c47f12fd))) (q (q (w 0xf442a644199ce6 0x286050821888cf 0x15542d58cc10881 0x142418484e90716) (w 0x1ce21c5c4c309c2 0x22c42d385ab0dc6 0xa4c1b48887113e 0x255c4aa868b0e2a)) (q (w 0xc5427e436992b2 0x32c14083450d96 0x1fc4409889b010e 0xd443f987f50fee) (w 0xbec0268707021e 0x288c44f88711132 0xa4c14e86d91022 0x8c438a82c5066a)))) (q (q (q (w 0x25644aa90ad06d2 0xa8c36686bc8197 0xd345308240862b 0x401459281b1035a) (w 0x2912120c92d161e 0x38a478c8945009a 0x18543098389071e 0x119444f88b110e2)) (q (w 0xf4c149829d0802 0x64065894b0e2a 0xda62ac8a448197 0x134714827f1982) (w 0x2c6c232836b05f6 0x201c44f88b110e2 0x104c1e98bd3066a 0x261c38a8bd1053a))) (q (q (w 0x32c81389531316 0x1af2065c019041a 0x862151c2a30592 0x51c6df878b0122) (w 0x1e1c19080950296 0x3a4126409584b2 0xe1c04a40e98d86 0x3e0c0d0409584fe)) (q (w 0xb8404a88fd0297 0x201c58d82a30482 0x199420984650f8e 0xf4c5e982c517a2) (w 0x64106899112b2 0x1f5a04ac6d90196 0x3643f9875d0d9a 0x3f4c1c78f8306a2))))))) (q (q (q (q (q (q (w 0x1b2c660828081b3 0x1ce41ef85570d1e 0x43c06c846504fa 0x226458d82fb0e0e) (w 0xcd4403889f1162 0x42b4149829d0826 0x23aa06cc71512aa 0xf4c23283910296)) (q (w 0x64065809501b2 0x1341b44095841a 0x1b144c68665066a 0xe243ae84ab0592) (w 0x227c458887104fe 0xa745e9846506d6 0x24e41e987150526 0x24ec00c80951296))) (q (q (w 0x41c1a68e708033 0x3f0a04ac2df137e 0x3fbc49e40cb806a 0x13c0ab40d99282) (w 0x26fc6458391020e 0x4c49c83d313ee 0x1f1c7e182df0432 0x15dc14982c5100e)) (q (w 0x54482b404f9296 0x3f0c16f89bf1916 0xf4c5e989f7071e 0xa4c40382fb1272) (w 0x644a5804f127e 0x2c7c44e8b4a809f 0x166414c414b8a16 0x13a0d0c6070372)))) (q (q (q (w 0x5449d8019006a 0x26447a789848033 0x3eec0c08ad6809f 0x11bc8768ef11766) (w 0x355c19c42418d3a 0x7cc052821a8533 0x1d22052c1b11b6a 0xc6420a89f70d12)) (q (w 0x235c10d42c987a6 0x217c54c886b13ae 0xd4602186f48673 0x216451985990321) (w 0x12243038bcd1352 0x250449c81b5127a 0x16420c8c9430032 0x42a40d78d070e56))) (q (q (w 0xda630085fe835f 0x20e42c889d700b9 0x13ac54d84cf0b32 0x184c38d86e480bb) (w 0x14f42da8bf68713 0xe462df8d3c871f 0x62a237ca3b0431 0x3a470a418ba016)) (q (w 0x6041e983850e26 0x3a60198fbb180e 0x64074866b1ad9 0x2d5c33944799272) (w 0x3e2c1ae832088ff 0x2f4c18a8d730da6 0xf446a8f1916a2 0x21c436c89450066))))) (q (q (q (q (w 0x3e224cc2e1053a 0x165404184590052 0x2134019890116a2 0xc140d2814511aa) (w 0x24b411484cb18c6 0x10b449c81f90932 0xa649e8391071e 0x54c6da80a10f19)) (q (w 0x774134900b1a06 0x217c4a2836d0872 0xb1442487c70526 0xa449f8939127a) (w 0x83423c84131636 0xe4a014c1910032 0x2861498887033a 0x3e63e985a9072d))) (q (q (w 0x2fdc5ac852918e9 0x251c77182c8833b 0xa4c40389390066 0xa600c802904d3) (w 0x24021b6c0350321 0x3f0c000838f98d6 0x2d4a1cbc941127a 0x37145c4865b110a)) (q (w 0x24e416289010f8e 0x9e1cb805b004e 0x116648081a50995 0x9e1cb80270069) (w 0x11b21cbca7511d5 0x32cc46a446d804e 0x138477184ed0d3a 0x14f471f4479927a)))) (q (q (q (w 0x23aa24cc5910b2a 0x24040f98627015a 0xcbc1438513010e 0x11d2143c07b008a) (w 0xd040308627015a 0x138477189011f4e 0x132c6d18dc50346 0x1ec143892d1dda)) (q (w 0x235421785470016 0x7e424c85950b22 0xcc49e820d199a 0x1f1c149885f1296) (w 0x1860a282c5106e 0x299474c86d902fd 0x19b4030893f06ce 0x1c8444f893908da))) (q (q (w 0x9c4a1829310be 0x21a030c94b127a 0xa4c42f8061016a 0x24f401389431296) (w 0x35446a40619272 0x34844be8887065e 0x363c3448d650cf6 0x56c6c7407b8cda)) (q (w 0x24b46d18a99110e 0x10bc2a3800b00f6 0x12642ca85910856 0x11e449e866d199a) (w 0xc2441b8b4e80f7 0x1ec49f82c5068a 0xcc49e846d028a 0x9c4a1806108f2)))))) (q (q (q (q (q (w 0x69430b8362815b 0x3562598208816b 0x2c08881c50936 0x28bc68f8cef007e) (w 0xb1c35180b51202 0x11e449c820d0cd6 0x59a01fc0331e12 0x208c0b88445001a)) (q (w 0x163c21285b10a8e 0x133421784610946 0x195441a855d1b46 0x346419c87c50ca6) (w 0x1ec01f892d1dda 0x11b4336820d0aee 0x11e43978033127a 0x2b4013894300c2))) (q (q (w 0x23541cb892c801b 0x15c1f98c630b42 0x184056800d127e 0xd449e80271286) (w 0x1b5c184400d88da 0x5544a0402784a2 0xfe49f82c510ae 0x1c4c39d83850335)) (q (w 0x10b42a181330aea 0x137400584930892 0xcc0478ac309b6 0x66a02bc4e1006e) (w 0x11240978179143e 0xdc56184dd0016 0x27a4804851e80c3 0x235427f894680f7)))) (q (q (q (w 0x1ec49680bb0422 0x24043c187df00c2 0x15c10c8dc50362 0x13a474c84e10c02) (w 0xfc583894314ca 0x5140a9815101c2 0x217c261866d041a 0x1f1c49c8bd1113e)) (q (w 0x24fc11887ed058a 0x252c006803300ea 0x108c217802680af 0x44a18a65004f) (w 0x24e402b8af91202 0x1d449f82c50f8e 0x11a02bc00d0066 0x11e49c8901034a))) (q (q (w 0x2c2409f867b2055 0x19b46b2804714ea 0x37140478943006e 0x2c1c7dd814f1202) (w 0x3841d18d13007e 0x24e4261866d041a 0x3403a82c50f8e 0xfe01980571e12)) (q (w 0x9a023c3a3029d 0x250c02388eb0b42 0xfc57c89010002 0xb143e380571e12) (w 0x24e40198075127e 0x10c44a04027801a 0x3b5c480403f9272 0xfc4a1803900af))))) (q (q (q (q (w 0x215c3cb80351282 0xa4c16282311162 0x24fc49c8027001a 0x2a3c6e9800a8073) (w 0x3d040b48485125a 0x250404785290a92 0x113c01a8a0b1796 0x3433681450072)) (q (w 0xb7a01cc939004e 0xe601380390196 0x90a01fc0270069 0x8b4030c3a3213e) (w 0x24fc768803f1282 0xe449c8027041a 0x110c6988a96807f 0x23c2a48943128e))) (q (q (w 0x16642dd8fc31a9a 0xd409c8a0b1796 0x340a2803f00ea 0x2502006c039004e) (w 0x24e40068035196a 0x41c44b9400d804e 0x2c4403285dc804f 0x1d455c8bcb0ac6)) (q (w 0x19ac1698d6c8073 0x2c1c5a98e52807f 0x1ee251810c80cb 0x251a006c0150019) (w 0x3403bcf1900ee 0x24fa056c92d006a 0x25044a184310342 0x5405680b59f86)))) (q (q (q (w 0x2cb42948368815b 0xed41d984850e16 0x251478c81df1762 0x22c44a380350346) (w 0x2c6c14e88990526 0x375a070c00d056e 0x252a097c4df1bba 0xcbc34588eb1a16)) (q (w 0x2e2469081dd1baa 0x1214097893d0166 0x77c5d8829f0556 0x251405689431e32) (w 0xa4c443885f128e 0x23c00682b71636 0xb7c10c80350026 0x2d416287c701c2))) (q (q (w 0x1c1c2ad8538815b 0x129424840b58e16 0x2b600a80ac81c3 0x72425080a50b51) (w 0x1f1c46a893d1712 0x38420b40a5858a 0x210405a83b50a36 0x22640a681f3105a)) (q (w 0x6b40d881b5053a 0xbc6af8416816b 0xbfc1808161053e 0xdc05a8251011e) (w 0x84447580a50986 0xcc40d28fc31202 0x2960068f19128a 0x1294231857b0881)))))))) (q (q (q (q (q (q (q (w 0xcac04983090aaa 0x1384588851b082e 0xc044e1829f04c6 0x23c0098b8905fe) (w 0x29416f821905d6 0xb1414e87c710e2 0x344a28f1911aa 0x8ca009c0ad0662)) (q (w 0x8340d08ed10422 0x32c16f80351282 0x7a009c0ad0026 0x371a00fccf1189a) (w 0x37140478de3064e 0xb143e3801f1202 0x296198800d128a 0x2d628780bb1385))) (q (q (w 0x29400f80350465 0x2c92009c0ad0026 0x2e3a00fc34d07aa 0x147c0498eed0a0e) (w 0x55a049c92d041a 0x318c7d6818b1baa 0x6b46da882d0922 0x2f4442f81b50362)) (q (w 0xa9c4a2851b094a 0x30ec49e40a5801a 0x99c05284cb0096 0x1b0c43887ed0126) (w 0x146c14e8231082e 0x251449682a71e32 0x24e065804b801a 0x41c1b083530431)))) (q (q (q (w 0x2d6c80282df0f8e 0x24b40258093058a 0x544a180ad0026 0x2a4c49640139272) (w 0x24e72c85268097 0x2c1a052c0010025 0x5ba01dc0130076 0x23c5c4832f0126)) (q (w 0x29401d89011b8a 0x3416287c71272 0x116449e400d802a 0x4c49c80010127) (w 0x5401d800d125a 0x197407585d8801b 0x3b340e88b071ec6 0x15c4a040138a16))) (q (q (w 0x215c3cb88b11272 0x29416282310526 0xe3c49e400d801a 0x1354694403b9282) (w 0x284c32e849f21d2 0x389202bc50b03a2 0x28640648b77024e 0x28644a88067014b)) (q (w 0x3574571859680cf 0x113c71990110ac6 0x3f420f40ad80ea 0xe540478305044e) (w 0xa9c11887ed0a3e 0x73470182268177 0x114c344800b0632 0xd403b86fb0d02))))) (q (q (q (q (w 0x2ec61582630cc6 0x24b45f689431272 0x245c4a38037014a 0x31644f44077801a) (w 0x124402a8051200a 0x1b043e886cb1056 0x3c6400f851b062a 0xadc58d82310fda)) (q (w 0x25141328035128a 0x2ec5f685df0986 0x24e401b80a5125a 0x1bea028c00d122e) (w 0x8940a28423085e 0x1384727800b039a 0x1d449f8a6503f6 0xd401f80331296))) (q (q (w 0x1dc511826300a2 0x29449682c50176 0x245c4a18939006e 0x148c6924051801a) (w 0x3c0a184e11b3a 0x250c00689170c0e 0x1561628a231282 0xd3425b85e50779)) (q (w 0x14b203bc2310f2e 0x38612c8a611faa 0x3004023c04711d5 0x3d7c53285a11202) (w 0x1d449f853102da 0x24e426180330cd6 0xb1442b866d1286 0x3f6256890081d7)))) (q (q (q (w 0xb0a093c31303c5 0x1dc07082a319f2 0x1fb43cb8b1b091e 0xadc20b826504ce) (w 0x3c6428d80bb0462 0x1d9c0054077928a 0x38600689171c66 0x29942d0862d008d)) (q (w 0x240481680e1127e 0x22c40dc8ed70b32 0x8c414988570f2e 0x1dc02a8943058a) (w 0x2504033892d17da 0x14400689171272 0x11c0758940808f 0x138414c407780a2))) (q (q (w 0x9541a2859914ca 0x1dc05686071286 0x1444a08055008e 0x11e00689171286) (w 0x982028cc9f127d 0x18b434e8fdb059a 0x25cc38a807080ab 0x121c210407192da)) (q (w 0x3bf420f40778662 0x1de198807716ce 0x347c11283a11b55 0x2504210841f0382) (w 0x12a4059800f060a 0x250c7718947127a 0x3448b894308be 0x33c446a40ad808e)))))) (q (q (q (q (q (w 0x9f4184838509da 0x24040e082251b56 0x2d6a070c94b0a26 0x7c530834f1df6) (w 0x24b418a81050176 0x15403b89451e32 0x2c6c14e88990c5a 0x36ac463401f856e)) (q (w 0x250424481b9179a 0xb1442b801f01c2 0x24f44a18939015a 0x7e023800d122e) (w 0x2504303883b13f5 0x250c4a38ee3006a 0x7c01a4077927a 0x8948008daa815b))) (q (q (w 0x24040d188d510ca 0x3c76b8bcd09da 0x2b44a084890372 0xa4c42b87971162) (w 0x250c49c82c50462 0x1dc0068917127a 0x267a00fc047003e 0x1d7a023c59900ea)) (q (w 0x185c1ed83af19f6 0x35ea03bc2931162 0xa9c496833101e6 0xcbc49640ad853e) (w 0x2c1c2e580648177 0x4e009805680cb 0x24b202bc2e104dd 0xb8406740e184da)))) (q (q (q (w 0x3ae17082b8819f 0x24b2079c2e10685 0xca44964105856a 0x2de05b892c825f) (w 0x24b2099c2f71259 0x32449640c18182 0x4fe179892c8193 0x24b20a1c26b1259)) (q (w 0xb841a3414d85e2 0x54655a892c829f 0x32120a9c88f1259 0xb8466c415585c2) (w 0x56e69a892c82af 0x39020b0c2e117ad 0x29dc496416985c2 0x5c673d892c82df))) (q (q (w 0x24b20bcce911259 0x3a34496417f98c2 0x66e762892c8317 0x24b20d0ca911259) (w 0x37a449641ad937a 0x706338892c8363 0x24b20e2cc991259 0x374c49641c99f36)) (q (w 0x7463ed892c839b 0x35b20eeca8d1259 0x3b0449641e385c2 0x7e622a892c83e7) (w 0x24b20fdca3d1259 0x23a4496420986ae 0x8466bd892c841b 0xb3a116d06f1259))))) (q (q (q (q (w 0x37fc496423385c2 0x9667e6892c8487 0x24b2132c8531259 0xb84139426b9936) (w 0x9be6f2892c84db 0x24b2139c6831259 0x12ec4964287952a 0xa8e1708aa48533)) (q (w 0x1392153c2e12209 0xb840a042ab85c2 0xad6507892c8283 0x24b215cc7bb1259) (w 0x60449642c39db2 0xb1e602892c8303 0x24b2077c0ef1259 0x39449642cd9972))) (q (q (w 0x3de07b892c81cb 0x24b2167caed1259 0xb8481d42d39516 0xbc664b892c85c3) (w 0x24b2179ce791259 0x406c496412d825a 0x2d605a892c85ef 0x24b2052c0a51259)) (q (w 0x3a4496406780ce 0xbfe479892c81d3 0x8e07d80231cad 0x19e03380370149) (w 0x3ee2cc85a108ed 0xb4200fc015003d 0xb4606480a507f2 0x1bc32d86010a29)))) (q (q (q (w 0x1ca180c0011202 0x215c3cb83011dae 0xa4c16282311162 0x448089391296) (w 0x18040de4301803e 0xc4e000806f0cb6 0x25040d586111129 0xf6c189893d006a)) (q (w 0x251c00089011272 0x184407e4313803e 0x19403380fd9282 0x448089390626) (w 0xc0400f800d122e 0x2b40db89408627 0xc4c0098f63127a 0x448089390602))) (q (q (w 0x18440de40ad803e 0xf6c0de41b79282 0x2404037865b0c02 0x1be02a89470002) (w 0x1940c280fd05a1 0x1bc03080011202 0xc0405680551272 0x360068917003e)) (q (w 0xd44a084891731 0x1bc362800d127a 0x2b41808055128e 0x7c49c80011202) (w 0x7e7c08fc8801b 0x88a02ad0e90cb9 0x33d432340618346 0x1962dd8fe30cb6))))))) (q (q (q (q (q (q (w 0x1be84a800f12b9 0x201c30381890371 0x632056c2931162 0x1ff451188071162) (w 0xa2c05a40fd9002 0x61657e82d2816b 0x257a0c4c50f1fcd 0x181c1fe406f80de)) (q (w 0x57c5218590831b 0x3449d41bd8b86 0x256c7eb895c8447 0x612168c96112c6) (w 0x7c1dc4185825a 0x13e200fc0b70316 0x42f2169c6c507be 0xc064b188d909f6))) (q (q (w 0x4e622790750271 0x27427786b90999 0x66a046c08d1eba 0x3f9a052c0a52062) (w 0x8e77f850f0046 0xdc6e782c70015 0x2e4011419b8192 0x275c048835a8047)) (q (w 0x3c1c37a40918462 0xa7c28d86c30eb2 0xfd41828edd0422 0xa4c42f8807049a) (w 0x29bc1a88210849b 0x3400c89168627 0x250430381008633 0x24ec49c89471286)))) (q (q (q (w 0xe2c0d84327801a 0x19cc46a801d085e 0x3c6412784bf0d16 0x251c4a1894b128a) (w 0x21c4149800d1276 0xc6415b8b1b053a 0x6c401a83268363 0x157c0cd89408363)) (q (w 0x24fc53284b502da 0x251c4a1894b122e 0x130c335828f1276 0x6c4336800d0032) (w 0xd410e894082db 0x5b44a1894b091a 0x1cbc234416d8362 0xb241c484148363))) (q (q (w 0x201c1e98bd30202 0xcc4a189470526 0x5b4006893b1272 0x235427d81128203) (w 0x6c2089c947001a 0x5b408081b1801a 0x19c48b4101802a 0x5b60be8e8480cf)) (q (w 0x24ec2b5831d0129 0x1cbc2348939001a 0x251c48b8019034a 0x404000890107a2) (w 0x25649c800d1276 0xf444a380a50519 0x3449d80011202 0x5408080951272))))) (q (q (q (q (w 0x12441a68e18812b 0x146c36083b70d96 0xa7c10840a5862a 0xc140da8edd014a) (w 0x9ec1e9831b04fe 0x201c01e87971636 0x2f4411882b70122 0x251449c893b1e32)) (q (w 0xc6a01ec00d0032 0x2d446a803d0196 0x3449d80950986 0x161201ec0671272) (w 0x6842178145067a 0x61452088eb02b6 0x14c45ea8901025a 0x3c3c17e40679282))) (q (q (w 0x250c53280670336 0x252c0198075127e 0x3a400c8917058e 0x3404a893b1272) (w 0x1d52033c66b007a 0x19c5a58b270bea 0x3a400c89170192 0x3449d80950066)) (q (w 0x1ca033c03d1272 0x24ec04a8073831a 0x64033803d1272 0x3352048c00d122e) (w 0x142c052cc53189e 0x245c00c80911286 0x19c01e8095001a 0x250c24681b88033)))) (q (q (q (w 0x121418640919296 0x142c0008b4b1202 0x250c0c680908197 0x32401a89410196) (w 0x24e401e80670032 0x6604a800d1276 0xf61c88d071dc9 0x152033cdc511cd)) (q (w 0x5400c40918a16 0x25662489468033 0x3449d8939002a 0x138434f40cb8032) (w 0x401403083fe8203 0x24ec071890107a2 0xa4c4038939001a 0x160c50b40618032))) (q (q (w 0x1374204842f11d6 0x252c6d5837109c2 0x51416288490526 0x38c048894281c7) (w 0x24ec18c80cb00c2 0xa945304061801a 0xf3c07f8247048a 0xffc005830f079a)) (q (w 0x23c05c80bf11aa 0x8c440387ed00c2 0x3449d83190526 0x18600c89451272) (w 0x2465f78ef91685 0x11442c9806909bd 0xc2449f85990ec6 0x3144a580e309d2)))))) (q (q (q (q (q (w 0x1a4285894280d3 0x2fb404884e10a02 0xadc0308b1b0896 0x32c00c800d1276) (w 0xba2030c0150632 0x324c24087ed079a 0x9da034c3110462 0x1a4184894709c2)) (q (w 0x24e4006893b0cda 0x644a58061091a 0x123401a81ba80d3 0x2fb403080691296) (w 0x3552030c0191286 0x1a6604850b060a 0x24041e88c93128e 0x3449d89390002))) (q (q (w 0x18600a80610032 0x23545e983051ef5 0x5428d86c308fa 0x3f41dd4091928a) (w 0xf4c4a08fc30c0e 0x3449d8091006a 0x2fb403080151272 0x19ac0f140918032)) (q (w 0x244039c07301c7 0x24e4006893b0032 0x2bca048c061002a 0x28c04f8147070e) (w 0x85c43183070616 0x23ac5f684c508de 0x69421f88d51e86 0x250c000890107a2)))) (q (q (q (w 0x5448b80cb0122 0x64006893b1272 0x32e1b282d28123 0x142426e8bcf1c1d) (w 0x51e6a584da825b 0x3449d80951271 0x23520bec019012b 0x2f4c182830f0046)) (q (w 0x61605689408047 0xaec0c2418d806e 0x3f46a141858066 0x14dc303827f060e) (w 0xd42cc89410666 0x63400581850ece 0x8a07ec3d31c66 0x250c5f680fd00e6))) (q (q (w 0x64006893b1272 0x66030817d0122 0x24ec49c80691201 0x5f400c8001001a) (w 0xa44a14019802a 0x64006893b122e 0x24ec1b689168047 0x8e0118019001a)) (q (w 0x16bc46a822d11d5 0xd9c14980b3049e 0x8c00c89471296 0x438422f40618446) (w 0x8e01180190226 0x184111801904d1 0x360452240619286 0x16741b28285079e))))) (q (q (q (q (w 0x324c24b82930b36 0x8c49f80b30902 0x24e44a38ee30622 0x64030800d1276) (w 0xc444f780a080c3 0x1844a1406989d6 0x3b8c274818280c3 0x88c03080191272)) (q (w 0x250c4a38023127e 0x18041e88d3a8047 0x2f441eb89011162 0x24ec49c80011296) (w 0x25c2030c00d0046 0x3292013c969004e 0x9c21c804f12f2 0x33d432c404fa202))) (q (q (w 0xa7444c85bb033a 0x22c430080de80e7 0x3c645e88073100e 0x342dd893b1272) (w 0x1ce01180610032 0x10e44658f1908fd 0x4019893d1202 0x21cc00c800d1276)) (q (w 0x24e4118881105b6 0x184039893f0046 0x1ce01a8061928a 0x12240d5860121a1) (w 0x250448083a9058a 0x24ec49c8001127a 0x1cc00c8023001a 0x1cc03081b080e7)))) (q (q (q (w 0x119418e82ca80c3 0xf4460482df137e 0x448b8901034a 0x3449d8939128e) (w 0x1b7c00540738046 0x70445381fb0232 0xe4c182831f11aa 0x251c000890107a2)) (q (w 0x8c006893b1272 0x8e04a807300c2 0x18632280a700cd 0x3702011c0150045) (w 0xbec1e98d3b1136 0xa401a406797a6 0x6400681911286 0xbac19040298446))) (q (q (w 0x275c15f827f06be 0x119c2328393137e 0x24040d283d10462 0x1b6400c8939127a) (w 0x8c7c180738046 0x24e2048c0290446 0x8c7c180190126 0x1ca048c0910052)) (q (w 0x1ce11180290002 0x3a8c23886a91a19 0x8c00c853d16de 0x647e340938b76) (w 0x1cc006904d0f8e 0x2540498544812b 0xc641448145174a 0x24e014801900e6))))))))) (q (q (q (q (q (q (q (q (w 0x25600c800d2145 0x1914297909b1a29 0x41343e380a700c2 0x11f484d88da80c3) (w 0x2540788061178e 0x64006904d0f8e 0x24403980290632 0x7a2030c093127e)) (q (w 0x1ce5e989f7060e 0x88a030c061122d 0x246011893901d2 0x3eec3df83850a41) (w 0x240401983d11b8a 0x24ec49c80011dda 0x2440118019001a 0x24e01480610632))) (q (q (w 0x8c6298b6f0149 0x18401480930632 0xc0a014c015122e 0x252c78788eb0b5e) (w 0xa2c011800d1286 0x1860118029050e 0x68c29485fd01b1 0x24fc6d58bc50b22)) (q (w 0x20d442b84e906e2 0x235416d82c509da 0x250c49e894b0066 0x18601480610032) (w 0x217c458872100cd 0x24f44a58bd1100e 0x3449d89391286 0x7da030c0610032)))) (q (q (q (w 0x24ec49c80011e1e 0x1840118ecd001a 0x16e02d806080cf 0x14a429880511e1d) (w 0x2244308898f07c6 0x24e401989411202 0xa40338223001a 0x14600a894b00b6)) (q (w 0x4404652843912f1 0xae47ff4027804e 0x1e341a78be080b7 0x3c6414f8cc1103e) (w 0x2c50d804503da 0x16b449f8bc502c6 0x157402d88eb046a 0x13b41848345087a))) (q (q (w 0x24ec52088a711aa 0xcc00c893d001a 0x24e45e8885f128a 0x11616d8883106a) (w 0x24fc02dc5a105d9 0x23ac00c82f71e0a 0x2444a1804502e2 0x23d47a788f8808b)) (q (w 0x21240a4406191e2 0x540224067858a 0x11602880290002 0x165404e84ed1881) (w 0x24fc870815f11aa 0x24e00c893d1286 0x388c46a8e690449 0xcc00089430126))))) (q (q (q (q (w 0x20d44a280291482 0x11400c893d05b6 0x23ac1c680728127 0xa4c403885f0126) (w 0x24e4006893b002a 0x6449e80011286 0x6f422b4093808a 0x15c61186851746)) (q (w 0x1a7400c83a504c2 0xcc7dd8c0706f6 0xa4476e40958046 0x1a747dd8095074e) (w 0xa4022800d0126 0x24e019802300a2 0x2f4a014cef30051 0x5401488d5061e))) (q (q (w 0x11449c800d1276 0x217c03940298126 0x23ac149838d100e 0x24e44a1893d0052) (w 0x5400c800d1276 0x1ea014c0450002 0x1b0406f801d0866 0x3c6433a87050ce6)) (q (w 0x82414f8c8b0352 0x1d1c3a587130d12 0x22c443988831132 0xa741828385100e) (w 0xe4c232829305b6 0x240404883d1128a 0x24e400a893d0066 0x14400c800d1276)))) (q (q (q (w 0xe1403b401d8052 0xa448083d108ca 0x24ec00a80511272 0x2044a14045801a) (w 0xe4c18788d5008a 0x54019890107a2 0x8c006893b1272 0x122a00ec01d0052)) (q (w 0xd44a0860707a6 0x24e4006893b003a 0xd2011c94b1286 0x6ac635401d803a) (w 0x744a080011202 0x6600c8939127a 0x24ec05680150046 0x250c00a8939001a))) (q (q (w 0x3600c801d1282 0x1d4c00640198762 0x8e0ef8944803b 0x251a014c3e11275) (w 0xa7c01140358046 0xd540064023928e 0x1461f3800c808b 0x32039c3ed0019)) (q (w 0x754006407783ae 0x2060e9800c80f7 0x32048c1cf0019 0x6fc0064093838e) (w 0x2861e3800c812b 0x32052c1cb0019 0x70c00640a787d6 0x2ce1e4800c815b)))))) (q (q (q (q (q (w 0x3206cc0190559 0xf0400640df9d62 0x3c6157800c81d3 0x3207ec1050019) (w 0xf14006410587d2 0x5261df800c8227 0x320b8c2b30019 0x2a0c006417d87de)) (q (w 0x616543800c8307 0x2a120a8c1510019 0x2ebc006418d8032 0x66e6c9800c8323) (w 0x320cec9e70019 0x3a1c00641a595e2 0x6ae5ff800c8353 0x320d8c88b0019))) (q (q (w 0x3b84006417f82fe 0x6ee5d3800c836b 0x320dec0190fc1 0xc9400641bf838a) (w 0x70e518800c8383 0x320e2cff10019 0x319c00641c783ba 0x73e6d9800c8397)) (q (w 0x320e9c2650019 0xa6400641d58562 0x6600c8bc883af 0x320eec7910019) (w 0x7bc00641df856a 0x3be077800c83d3 0x320f7cf1d0019 0x29cc00641f7859e)))) (q (q (q (w 0x30e061800c83f7 0x3210bce670019 0x4dc00641f583ea 0x24ec1468946801b) (w 0x41c084806c826f 0x26240c3891080db 0x2244382410792c6 0x35c459d41099e32)) (q (w 0x1d946d4802f1c36 0x14144a34223800e 0x8d625f8944845b 0x136a127c3cb0165) (w 0x3c4a042659b92 0xa7c05442699dc6 0x250434c893c8153 0x99446a4277928a))) (q (q (w 0x3c794848509c2 0xa4c42f8f191762 0x251c4a082db1106 0x7413480df003a) (w 0x6f2132c943002a 0x82456541bd8d9a 0x102c1ee427b81de 0x169c200881f1022)) (q (w 0x13cc118893b0b56 0x7540dc8607001e 0x245c4a5894111aa 0x9fe00e8265016a) (w 0x3b74632819b0095 0xf7407c404b9b42 0xc4c182839307be 0x13cc6b982f509c2))))) (q (q (q (q (w 0x9340dc8607001e 0x250478c88d51276 0x20444588873128a 0x2d4118829305b6) (w 0x9fc025872f003a 0x250c06f826501de 0x3e40ea89ec81f3 0x36207cc265016a)) (q (w 0x21c1cf82c10fc6 0x24f444882770366 0x8c44eb89411296 0xb6c441829310be) (w 0x36607c801d122e 0x129c13a859f1079 0x12246d687210372 0x217c4a58941127a))) (q (q (w 0x7406c89170526 0x6f206cc94301f2 0x181c6b986bb05ea 0x9dc12684890366) (w 0x251478c893d1276 0x8c44eb88111282 0x220c43982931162 0x3bc02580df05b6)) (q (w 0x7406c8943122e 0x36600a80f904ca 0x137207ccdc90381 0x19940a3c1471a8a) (w 0x3f7410982dc8367 0xfc20dcc3f12016 0xb40e941bd8c12 0x3240eb815b02da)))) (q (q (q (w 0x84e0fb801d03a7 0x14c4084424d81b2 0x226449f82659282 0x9d600e81f7053a) (w 0x7dc0e9427f81b2 0x9fe13f80de83a7 0x2424142c6091b0d 0x241a143c97512ce)) (q (w 0x5b20dec969037a 0x75c0d0815b005a 0x3620adc1f70192 0x286c0f6416d844a) (w 0x514030815903be 0x212449f805b02da 0x740ad81f7058a 0x1820b6c0df01b2))) (q (q (w 0x51406f806180b6 0x212431d826b0456 0x24fc0ad82c502da 0x5b600e80d903ee) (w 0x9ae0a2815d00c1 0x13b447a8ef311b9 0x2af41a283f10513 0x24fc0de805b030a)) (q (w 0x5b404a81a3003a 0x37c06c81f7049a 0x3a0c130416d9286 0x18468581dd05fe) (w 0x8941138145003e 0xb14424893f1286 0xbca00fc1d303ee 0x212400f818504d6))))))) (q (q (q (q (q (q (w 0x7dc49f8943058a 0xbfc130401f83a6 0x7400f80de80c3 0x7e13f80d902da) (w 0x36649f8ed12201 0x5bc0b6c0511bdd 0x52c09f835082df 0x74e00f80230a16)) (q (w 0x1141c182050e51 0x334c09883850796 0xf64124839304c2 0x3f407883051d96) (w 0x9da102c293100e 0xb6c4418249853e 0x10820e9c01d03a6 0x2a0bcc21102f2))) (q (q (w 0x7b40bc824d82fe 0x3a3c0e4427783ae 0x75c13b80c70393 0x4bc1388f0284ef) (w 0x5b476842719666 0x2ec2018e2d04c2 0x5e40bf8e83025e 0x9c4047821b028a)) (q (w 0x9a05dc2c50f8e 0x5bc0ce893f1da2 0x3c0c599802b005e 0x5bc7684027800e) (w 0x23c3b2821b02f2 0x9dc48b80bb004e 0x21243e381d31296 0x9e00e801f058a)))) (q (q (q (w 0xf6400182531201 0x8d413182ef060a 0x2cc1a589931276 0x252c00f822d0796) (w 0xb6c4398293100e 0x9c0e9829d1132 0x25147eb89408007 0x2cc1a5899300e2)) (q (w 0x2264001822d0796 0x7416d829d1106 0x9ea001c1d31296 0x8459340279b42) (w 0xae285811f1782 0x44808b890821 0x3b2c01589171282 0x74c001827b0516))) (q (q (w 0x4da001c01d003e 0xf84125402f8796 0x1c649d80011202 0x247449088970839) (w 0x25040d3840e823f 0x4be16287c70432 0x44808bbf1279 0x5e600f816f9282)) (q (w 0x284001c00301bd 0x69e116894a833b 0x7240f641d38796 0x182c3f741c983ae) (w 0x2fa425e804d09b2 0x249c49086650d16 0x21cc10c892515ee 0xb6c44f88b10f8e))))) (q (q (q (q (w 0x252c2618293058a 0xaa10dc1c9011e 0x7c10d827b1d96 0x740ce80030346) (w 0xb1442b81788007 0x37c48b801d0006 0xc1411780708007 0xe00a80028057)) (q (w 0x18607881dd00c1 0xa7c078804b0069 0x31c12641798006 0x31e0eb81c90422) (w 0x9840cec1050351 0xfec48e421b800e 0x86c05d822d924a 0x1940ee82ff018e))) (q (q (w 0x199452a4027804e 0x196492891d1242 0xc00e8179004d 0x215c0b74027803e) (w 0x9c06f40bb858a 0x31e077804a804f 0x248447f818f127d 0x23c0908219174a)) (q (w 0x3b40e481d90d6a 0x1f1c0d1801f03ae 0x9c0bc82c510ae 0x192013c01d0006) (w 0xb6c44180270176 0xc063801d003e 0x4bc48b402781be 0x8c0e48065811e)))) (q (q (q (w 0x2e12063c01d003e 0x2fea076cce31cc6 0x338c5c280ed0ace 0x11cc65440ed8b76) (w 0x11c45fe84291a1a 0x5ba076c5bb01da 0x7c0638121953e 0x8b400e80270826)) (q (w 0xc00f80c701da 0x142c7f140c7803a 0x5e60638003003e 0x3b245fc90c70939) (w 0x842858d3d164e 0x7c00181d7003a 0x88a0bcc179018e 0x1bbc104821501fa))) (q (q (w 0x14742b387431716 0x34f42388c110f7a 0x48420941c98b76 0x7c00e802702f2) (w 0x7406381c9045a 0xe0bc801f0006 0x37a013cca31f61 0x9d4001c0150006)) (q (w 0x89c31d816a818f 0x37a090c1f7044a 0x62c11340c7818e 0x740ad41798306) (w 0x2bf40e3415b8006 0x5fc10841c783ee 0xbfc11380610242 0x2c01581ac80c3)))))) (q (q (q (q (q (w 0x31c03081c70456 0x5e40c5801f0006 0x9240f6401f8006 0x2ca015c2db1106) (w 0x2602017c11b005e 0x4dc8618f971fae 0x106414f802f042e 0x251c015808f0d8a)) (q (w 0x184168801f000e 0x220c1628837114e 0x31c00e817905b6 0x37c00181f702b6) (w 0x1141278392805f 0xc4c1308305027e 0x2872030c0ef14de 0x24ec03084e10a2e))) (q (q (w 0x7c003802b011e 0xbc07780df0096 0x56c00e82c5106e 0x7e063800303ee) (w 0x25401d82130005 0xc00f81a30102 0x1dc0054003802a 0xe6420d401f80f6)) (q (w 0x50c0a6826101b2 0x3c487782c3085e 0x106a015c66b051e 0xac099813f05f2) (w 0x24fc53290248057 0x1a1a017c2c51092 0xbc21790ef0266 0xc00e866b051e)))) (q (q (q (w 0xf2c282894a8077 0x19ac16288490056 0xae4a38003003a 0x44808029034d) (w 0xa606f803b0056 0xae00e816f023d 0xa400e82690151 0xb1442b829f0056)) (q (w 0x982014c0150052 0x74c06f402b820a 0x44c014c0290166 0x167c21b84e88077) (w 0x984741841e8097 0x25bc1ac4061808a 0xbc4014814900c2 0xa6a030c03b0006))) (q (q (w 0x24ec4a088d5063e 0x22e406c40a99202 0x10bc1628849005e 0x2d0409684291392) (w 0x2c1ac81510182 0xbe3358003051e 0x250c4a380010151 0x11413080f90096)) (q (w 0x24fc00e826f005e 0xc12c894b051e 0x19ac030803b0052 0xbe13489428053) (w 0xee01780bb122d 0xea025c0210b21 0x37c00a8029003a 0x330a01dc1d50053))))) (q (q (q (q (w 0x240453289430c2e 0x4cc87740619296 0x43ba054c44f1c76 0x4a205dcda90cf6) (w 0x2b2c37a80bb0266 0x421c18b40c781e2 0x5140cf8ed081b3 0x356455e80d9108a)) (q (w 0x12bc5b18055127e 0x136c242849d0966 0x43bc0d8842f0dde 0x31c182813f029a) (w 0x3a401880a90082 0xec07e801d0086 0x3c41398261016a 0xa433582c703be))) (q (q (w 0x3b2c51b40558006 0x31e203893c816b 0x64c04440d9927e 0x36f41d58b630706) (w 0x22609a8f451f06 0x250c1028cdb001d 0xc0fc81df1282 0x3f4044893b0cd6)) (q (w 0x3c405a82610076 0x10c01880e9003a 0xc0fc81df0052 0x2f448040318cd6) (w 0x10e48b893d1282 0xc600e80550062 0x22649f80c7122d 0x44c02a801d0062)))) (q (q (q (w 0x8403a4031802a 0x73c02140558006 0x2d6001824300aa 0x250448088910f6d) (w 0x245c05ec01d1276 0x2d449f81cf01df 0x90c059801d0336 0x2d601880030052)) (q (w 0x5442858c1f0071 0xc0fc8a25203e 0x3347b390448073 0x2408a81950b22) (w 0x33f41308b7b034a 0x44e001824306b2 0x25044a18a3511a9 0x245c000823f127a))) (q (q (w 0x52408980450016 0xc400e803903f2 0xa433580b50006 0x7433580390086) (w 0x250a014c029016a 0x24fc49d894102e6 0x3bc48b894b0002 0xec00e8029127e)) (q (w 0xfc2014c0df002a 0x63a018c9210c22 0x117448b4039953e 0x2d605080288077) (w 0x2a077c2590015 0xc03d8077066e 0x3ba03bc66b0052 0xa0203dc0ad0126)))))))) (q (q (q (q (q (q (w 0x251c4a086c50c22 0xc4a5807b1202 0x1ee03b80b50052 0x7e4077c1c30085) (w 0x68c0018ff3127e 0x215c03b866b0052 0x7a03bc07b058a 0x240203dc00304b2)) (q (w 0x8643e089410072 0x23c6ba8917127e 0x68c5998f910386 0x2d403d800304b2) (w 0x2f449f40398052 0x23fc14d891a817b 0x28940e180bd1242 0x1ec01c83051b42))) (q (q (w 0x1dc01482591296 0xe63358003016a 0x68c0df828b0075 0xe405a80770052) (w 0x2c0fc80d88077 0x245c02180ad0126 0xc33580390076 0xa606f80150052)) (q (w 0xe9a01cc0210e95 0xe741bc80d30276 0x3eac02280bb0072 0x3c40f9826101d2) (w 0xc014801d0152 0x1c9c2a540398cd6 0xee0228383024a 0x1de12890890875)))) (q (q (q (w 0x3b441ce81310075 0x1a043448077028a 0xe404781331b92 0x3a47d5801d0152) (w 0xc33581f304c2 0xe0a01cc02901e2 0x16542cb873f022e 0x4d4021407b808a)) (q (w 0x98433f807b0076 0x74078866b03e6 0x1ee001802901d2 0xe0465785870249) (w 0x1ec33d87450e96 0x19ac0f98261008a 0x1ee07880030052 0x24fc049c0c7023d))) (q (q (w 0x19fc39f8ca90153 0x1c9c01c801d053e 0xc33581f304c2 0x1d2a056c02901e2) (w 0xe0c056867b1706 0x3a4022807b0222 0xc33581f304c2 0x1ee01c802901e2)) (q (w 0x2b633f8ebd0b29 0x2b433d81eb16a1 0x2b66d281250a82 0x2d633f8ebd1c35) (w 0x2b405a867b21bd 0xe741bc8093127e 0x11407e829f00f6 0x9840748fab003a))))) (q (q (q (q (w 0x3c4001866b03e6 0x24f203dc0390052 0x18044a38943027a 0x98484d808316c6) (w 0xc014866b03e6 0x10d449e408381e2 0x24e48b89411202 0x251c49e805d1285)) (q (w 0x20c21689170a82 0x23c06680932136 0x36a434a8689085e 0x1ec3408ccb0d0e) (w 0x3f400e80e90072 0xc014866b03be 0x10b411e8b408073 0xe0c0698727036a))) (q (q (w 0xee09a80450076 0x136c06b80d50939 0x2d0406990c5024a 0x4d401d839b073a) (w 0xee074801d008a 0x16643a38713004d 0x5d442488b1204a 0x2af449f82c50526)) (q (w 0x94c47f4027803a 0xe6c1fa893a80bb 0x98448b8027070a 0x9e078866b03e6) (w 0x1664270810b09b5 0x212444390250dd2 0x9c4a382c50526 0x77c07e801d0076)))) (q (q (q (w 0xc1407881f304c2 0x10bc34086891996 0x24fc335814d0d0e 0xe409f80290272) (w 0x181c6be40278006 0x251c4a0893d1286 0x2cc4021403b860a 0x1a5400e803b0b76)) (q (w 0x1a046658689004e 0xa43358039029a 0x7405440278006 0xa7c00182c703f2) (w 0x5401340398cd6 0x59a013c0a10072 0x2a01cc52b0476 0x6a413081530182))) (q (q (w 0xc01381f504de 0x17c6a389e48077 0x1d1c33d81cd139e 0x2cc590836f0e8a) (w 0x7d4684826f039e 0x95a02fc0c11e06 0xdf44a185750b32 0x842ba407b8796)) (q (w 0x24ec03d80b306e6 0x1ee3938631157a 0x1ec4fa8b4d1d4d 0xd24096842b0e4e) (w 0xc14781805f03ba 0x97c00581510182 0x9bc01c85530076 0x9c001802903ea)))))) (q (q (q (w 0x33f45e5403b803a 0x9840be80b3034a 0x94202fc44f065a 0x3a0c7688b33011e) (w 0x235203dc1b5122e 0x251c4a1893b1f9e 0x1ec041c293110e 0x9bc130800101f2)) (q (w 0xc014805f0cd6 0x66c09b405f804e 0x107c041407b8796 0x2fd4812407b80f6) (w 0xb141fa8849070a 0x3c0c742842f0cf6 0x3b442e481988107 0x1a240f28077085a))) (q (q (w 0x23c0f386810d0e 0x69449d81150106 0xb5416b82d90166 0x2403d83051d06) (w 0x15449f80f91a12 0x9c335826f04c2 0x1de00180290c62 0x172032c0651665)) (q (w 0x24ec041808f025e 0x1dc03283051d06 0x3e40208055127e 0x19ac1378d0904c2) (w 0x9c001802900be 0x10601d8009003a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1843357),(1,1884206),(6,815237854552858764),(7,53332421509152),(9,1085493969134674113),(10,33),(11,2332729673507765141262236626706454),(12,234215219377815558),(14,219),(15,14698111110),(16,14563917939),(17,131956831772787),(19,1080957929417236526),(20,16644292654),(21,106115557130408),(23,1080987070502649888),(24,65892286858086370156716058),(25,1777779),(26,131956831313962),(27,14698537099),(28,39881525669780711870175308857073516659),(29,4868290859810917178732924081913888),(30,75264524570040276549542003),(31,9187564043225039118451),(32,4868290866460156796594771238174752),(33,119860593148060),(34,12148170899),(35,74961665925839760250421337),(37,968389379210002547),(38,113652235457531251960594505),(39,56829527426905171605481103130450649110),(40,12953559221),(41,6576889867),(43,92370185011247),(45,69521278336062066577301529),(48,74961665921308120593170464),(51,69521278336062065973321750),(52,34155917976796909860675616),(53,14161666199),(54,1666458313681985555),(55,72543814300120753711349792),(56,1441275588701978656),(57,12685058205),(58,127008090284239),(60,72845455256518530608226440),(62,871584749322847063538360516640),(63,9150670554527729844392),(64,14698143899),(66,16174817449),(67,15054128497742792220704),(68,981902380336660595),(69,981904030141407347),(70,911224825362320074575377195025),(72,10671579275),(74,10671595675),(75,7600761199081552486428),(76,8855148803294063091727),(77,15101296755),(82,10671579283),(83,12953559197),(87,63228898762790),(89,103366039781530),(91,87420906364974),(97,8523359626942741372974),(99,981897976182661151),(100,113810124955694),(101,911160140858051884759569080368),(103,7600707155339020124207),(104,927820691297132586),(105,117658348617879),(111,114),(112,127004801294382),(113,1121528813869490223),(114,72846303838283764163731502),(115,932332544577388678),(117,94569476735023),(118,616566683599811958333995860083),(119,981897979068899462),(120,11611234350),(121,7084346956007787855919),(122,1117015867521679512),(123,1040424983082360878),(125,1040445319886348313),(128,932323193627697223),(129,7121258451406152687760),(130,12953559213),(131,72543814182999670240051226),(132,1666468217004908626),(134,28110587807869520008265734),(142,47834259308566),(145,118761685672083),(147,4169401059853147045905),(149,569518312461471699435135221875),(160,869298093383794735),(163,108207753123015370616922210),(165,9150670554529072275598),(167,8855234387083904811055),(169,103915459821614),(170,8855306451275012505647),(171,1044962122310942767),(176,1040455772025176111),(180,8523413693780991197231),(182,12953493657),(183,1558369180759736351),(184,11611234443),(186,8265123247398859989018),(187,39881383673105234429523128596029956128),(190,12684992669),(192,9187564043225642967086),(193,10671562899),(194,10671579270),(195,436884900130562074),(196,1085481322938622097),(198,87421443195014),(200,990898031565185172),(202,1085462629361762350),(203,522480784801194034),(205,12953559208),(206,7121253955503979184274),(208,932332544376094766),(210,846775697401921687),(211,136355548913724),(212,846775697401921682),(213,14429708435),(215,616566985868115293249096302707),(217,108207753123015370617020519),(219,119854351220765),(220,31608162070390173024551524938227094539430564978711),(221,869292596027170963),(222,539804122564038071545196298266),(224,95117487751214),(225,10537361542),(226,12953428113),(229,136905372786857),(231,12684951709),(232,87421510311982),(233,136355549519987),(234,16174817326),(237,208923651833916),(238,16711688373),(240,65893541421349664530628668),(241,1121528813870399535),(244,869281050081304722),(247,113810125070481),(248,8043748798918967836787),(250,227),(251,14429708334),(253,13892837515),(254,1842007985212497967),(255,129666149599750533340594208),(256,4169256920474808737806),(259,864776900563828769),(261,544988887400054809),(262,1085462628623540270),(263,8707800057076181770287),(268,1288047087694594062),(270,123151409938464),(271,83569393999959),(272,74962256289203557771894816),(276,2914878324013321682975),(280,432),(281,97318255804463),(283,29319808788877587429597198),(284,511825888371419580332691601131236343087185),(288,616566985868164851538708660368),(290,1360113478899384334),(291,1360113478899417102),(296,17594266599438),(297,35737349390365),(298,53332488683552),(306,13651707633711123947607),(308,1080983771161567264),(309,56829162313818116125715946161419591767),(310,132502359425071),(311,1040455770146414638),(316,1441187618644819997),(318,66528171720760),(322,12765583798203945558042),(323,856720401538786438359559094298),(324,539789916910813279914606321688),(329,413),(331,1121515067826962569),(334,420),(337,74962256122560481793802287),(339,64685132124098042531020847),(341,91280983579209279060885518),(347,416),(354,428),(358,9187564043226314006574),(365,424),(368,8855446040868395819055),(381,1441218405574549536),(384,111230030706471564460163119),(388,53332220182560),(401,132503030833198),(405,63228831383590),(410,63779392733266),(412,874050957662197947152369704974),(415,1121528812259319953),(418,53332488618016),(437,66528171753532),(456,1121528812796452979),(457,35738154827808),(470,66527433523256),(481,8265123242996786757658),(498,50583642456090),(504,517964540790104090),(507,517967839324987471),(511,11806564761258609205280),(514,9187460451637516640371),(518,12766160328777653739551),(521,27918860446),(522,7785553980),(538,3357663223379967320078),(550,8855139796093399326751),(562,35738154893344),(565,279801350429790208583092281358),(568,75264118786712700137881800),(573,10551947454772330766350),(576,508942495779250208),(577,10551749296938616569873),(613,355810211233259546),(616,1504245711217672206),(628,544988887064903712),(646,1116976274834063392),(658,1121502422168338577),(680,9150593986731289845789),(749,106114684625049),(761,1117015867252736089),(774,1080987069696835665),(790,136905372475561),(792,123160135155868),(793,12987016787981636993041),(796,871584748658485019619367772192),(801,932332544376094855),(808,1585320401323098144),(809,1585320401323032608),(821,1859699),(842,8523413693231168536710),(845,297139463225581012236298698758),(883,1657386792527724592),(917,134704335847539),(942,208914994790460),(943,208914994659388),(944,208914457788476),(945,968387730009702535),(958,130868618266211813188427790),(960,8486466158039661658246),(966,224851335921670),(977,3514641),(982,708166385832460672309781717020),(990,569518312498405754068088193139),(995,3514655),(1012,3481903),(1014,3547439),(1032,3547457),(1034,3099395317538511470598),(1048,981902926938169459),(1051,3514703),(1060,3514711),(1063,1085497268139204777),(1067,3514715),(1074,1085473624343945232),(1080,3449191),(1081,3481959),(1089,3481963),(1096,16643956851),(1100,3449203),(1109,136903694753961),(1110,9150670554527931400392),(1111,702645114417717281),(1207,106115490029747),(1211,136904298659993),(1243,136902151110825),(1253,9187564034978970435768),(1259,3547423),(1260,136353804386393),(1262,8855419025868775497821),(1265,75264118755188602257924300),(1271,36574175444396339576037408),(1276,1085481323408703627),(1290,968387730009694353),(1297,3514721),(1301,4169378527562231570464),(1320,932332543839166598),(1323,1116998822272499864),(1326,69521389070625237620080840),(1328,31131758528153741401669642),(1330,136354475982937),(1344,87421510426771),(1348,292764765259038737),(1355,79172421296209),(1360,9187559539076595622088),(1368,123708951339206),(1374,123159933321309),(1379,114363102224523),(1381,132506721845420),(1383,132504104632497),(1385,118208171557017),(1393,968361341193633926),(1394,118208171532426),(1399,106115490021547),(1411,123709756735695),(1421,3416427),(1424,134702188085363),(1427,1085491220020134095),(1429,1080969473349263407),(1431,932336942758183047),(1444,8043748803866770071667),(1446,136904298930380),(1448,1121523865061326963),(1449,123709890977992),(1452,9187577558973267247304),(1456,711654513233231905),(1462,1116998823077904536),(1464,87421510361227),(1468,9187564034978500583605),(1477,136905573990569),(1478,79167991570447),(1490,1121520016703504534),(1496,199019188731978),(1500,123709622419609),(1511,936862535705043083),(1531,8486475169637500305608),(1532,8486466158589753508040),(1533,75264635363109005894017224),(1534,1121520017039089872),(1537,8560329705974331457736),(1545,123709689503900),(1551,98416425255046),(1553,1121528813870252205),(1559,981899081869263046),(1563,224306882388040),(1590,716152614832693382),(1591,87420973490319),(1596,118208171483271),(1608,75264524642109967228846280),(1609,508942496047685664),(1634,11879637135),(1635,1585320401054203933),(1643,871584749101432061770966245408),(1651,132506655137993),(1658,136903225057395),(1662,116010557792371),(1663,126458401448087),(1667,136903762043084),(1670,1121523865396904051),(1675,202317723467824),(1682,113810125045905),(1685,1080981022584717456),(1694,1121528812863561843),(1701,132506722107595),(1705,113810125037703),(1714,136904834941030),(1717,1121523313761656947),(1722,1040449725315375251),(1728,15200626076826045120544),(1730,74961702832842558601289880),(1732,1121528811319795827),(1738,134704738500723),(1741,1013428676367556761),(1758,123709890822301),(1775,79172421034033),(1811,557138306461838821665126088838),(1819,7932816108707785031814),(1826,127008760782983),(1828,1121528813870399654),(1834,12987016787981905428497),(1845,916150590515426508145647042576),(1851,1008926177123631179),(1857,106114751766574),(1858,981898531508961418),(1867,9150593952648576835612),(1868,12987052816778924843040),(1877,968383331963191431),(1879,916145150349301292709144051742),(1881,119857237205085),(1883,1013429777423040668),(1884,1103505618395398300),(1902,136905372336297),(1903,136902151209113),(1905,131955220553809),(1910,113260301246479),(1913,87421443252359),(1915,106393515591103980252037152),(1921,93469629595694),(1927,136352327991353),(1932,15435980899),(1942,8523413693231168536719),(1944,87421711687819),(1961,9187460449436949430387),(1989,1121524412400894064),(1990,79169199677487),(1991,936862535503691847),(1992,792727003308638254),(1994,136905372278833),(1995,927827290380312637),(1996,1121528813870096557),(1999,1585320401255989280),(2001,8043708210992957235217),(2005,1121502422705283248),(2007,981863890114289680),(2010,12987016787981838704672),(2028,8043645193034236928064),(2062,132506654875817),(2067,1035951067315855456),(2074,932332544376094859),(2078,1657386790648553519),(2081,702640711069573136),(2085,932356183070220359),(2090,864776896872423488),(2099,1711429986982305821),(2102,199025228652642),(2107,14020534422193027555388),(2118,981897974974750798),(2126,1504252308690165774),(2160,118208171581585),(2163,1121520015226773657),(2165,75263749811297729922900116),(2168,75264524642109966758838415),(2174,1666458313749848114),(2175,119854485659731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521993 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xdfc02ac0210e8d 0x10402280b306ee 0xee01380290076 0x69467e804b0111) (w 0x9bc130817d0166 0x7401380030cd6 0x23c0e040418076 0x240449e844d086a)) (q (w 0x9bc48b82611282 0x9c00180410cd6 0x152020c03b003a 0x1cc059837506de) (w 0x10c01380410052 0x70c01dc01d0076 0xe66ba80388083 0x5d4206803111fd))) (q (q (w 0xe449f82c510ae 0xc335801f0082 0x3ba018c03b0346 0x7e01d8031003e) (w 0x38478181f51c89 0xc400a801e8063 0x7e06f8003004e 0x6bc0d281191f21)) (q (w 0x65467a90f11922 0x9846118f990646 0x37c33582cd0396 0x840c040278006) (w 0x1a74013825f1596 0xc014801f01be 0x6840a981a4803f 0x3dc00540218192)))) (q (q (q (w 0x294048800301e2 0x41420f4029803e 0x7c0fb80c31d06 0x69411240318006) (w 0x2dc0e04039839e 0x2624833890c8077 0xe43068abd068a 0xa4c458801d00de)) (q (w 0x24ec6ef80708073 0xa4c4038039128e 0x3c4014802104b6 0x30c01d803104be) (w 0xe6001801f03ee 0x2c0be8183040d 0xe411281d1034a 0xa407b80310076))) (q (q (w 0xc061825f01e2 0xc606f801f03ee 0x5f4030403983aa 0x65c4a040418796) (w 0x1c5402080b30696 0x27641d64041927e 0x60c7878c030d12 0x74335804119ce)) (q (w 0x3c44a5825f0042 0x782010c1f70186 0xf2c0be801d115e 0x841128183034a) (w 0x394005894b0072 0x834014803b004e 0x30c12f825b01e2 0xc400f81f70006))))) (q (q (q (q (w 0x11ec470400381be 0xd2c44890fc803f 0x226401181d30166 0x10347574021853a) (w 0x1492013cba5127e 0xcec20d4029820a 0x71413040318742 0x22a014c0290062)) (q (w 0xc63958b8b0b76 0x101420a871317f5 0x1eb201cc0d301da 0xc401c8ba5036e) (w 0x22c4130907721ce 0x29c08283cb0526 0x2442018c2c50f8e 0x249c04c8983003e))) (q (q (w 0xb143e380a70062 0xc66ca8744803f 0x250c46a8127128d 0xe600a80011282) (w 0x2d8401dc1ff0589 0xa7444c8857004e 0x33f401c8edf058a 0x7c05981a50696)) (q (w 0x8c010801d0052 0x404776401f8006 0x2ec4173832b011e 0x3c6401a8201207a) (w 0x104c58d89451276 0x251c48b8293110e 0x7e00a801f0006 0x8617382e30ef9)))) (q (q (q (w 0xdac3ae84ab0219 0x8e087801906c2 0x8c133801b0655 0x1f1c128821900a6) (w 0x226438388b1058a 0xb6c439804d053a 0xdaa011c293113e 0x1e344a18361186e)) (q (w 0x27c776814b0032 0x43c011808f0146 0x252c4488707009a 0x251448b81091e32) (w 0xa7444f88731132 0x7c001829305b6 0x1b0c1e581da8033 0xe84427841b0e9a))) (q (q (w 0x744a04027959e 0xcd41b0875f0bc2 0xaf4530871b0e0e 0xa7444c82931162) (w 0xc143be893a8053 0x9847c58edd004e 0xa0c34d40278db2 0x2bc122801b08c6)) (q (w 0xa4013401b8656 0x86403680530036 0xcc39786d904a2 0x22c416287c70462) (w 0x226416d87e90526 0x9e78c8945053a 0x3bb45c6850f0365 0x21cc0138029811e)))))) (q (q (q (q (q (w 0x644a2891705b6 0x6600a801f0006 0xdbc38387471121 0xa7c059834b06ea) (w 0xa7444c8051006a 0xcaa00fcf190066 0x8427084851f1e 0x3bb401a903d1762)) (q (w 0x7c49d8201011e 0x251448b89471e32 0xb6c11888871106 0x7e00c80030526) (w 0x8616d87e9048d 0x2982013c0511f55 0x94415482a100da 0xb6c3f48021048a))) (q (q (w 0xa201cc29d1132 0xa648b82db10e6 0x6c49d830714c1 0x1b641ae872f004e) (w 0x2244011401b860a 0x14c00d894b0212 0x94410c803900da 0xb143e3835d0052)) (q (w 0xa7444c82db0fd2 0x7c78c8917128a 0x2ca00cc0190006 0x6200dc05112de) (w 0x412c33b4019802a 0xb9c17286e7090a 0x251c01a86c51762 0xa744388293110e)))) (q (q (q (w 0x251478c82b71636 0x143c0a3401f811e 0x235449e808f003e 0x251424184cb0432) (w 0x275c4388f19122e 0x640d18231053a 0xce47da40198006 0x240400089431dc6)) (q (w 0x25040638435127e 0x24f40198947003a 0x8a417d81fc803f 0x2192011c2311022) (w 0x744a08043046e 0x21c011893b203a 0x245c265894b1dda 0x19ac0f182c51446))) (q (q (w 0x740b74023927a 0xb1442b80231286 0x640018eed003e 0x13c40dc401f922e) (w 0x8743038531002e 0x250c00e8941001e 0x1f1c26189170cda 0x24fc4a382c510ae)) (q (w 0x1032007c03300ea 0xb1442b800f160e 0x7c03a893f122e 0x3a62007c0330032) (w 0x250c53284e90472 0x5e448894b127e 0x339c5938b530819 0x217c44f8857002e))))) (q (q (q (q (w 0x1b640718293058a 0x7c03a893f001e 0x643368033122e 0x221c065400f8006) (w 0x5e14984811926 0x261200cc50f00f1 0x3a00fc98b1f3e 0x94067400f802a)) (q (w 0x89a011c227044a 0xf84515402998da 0xc0678e36806b 0x740174039801e) (w 0x1060fd800a805f 0xc02021c00f005e 0x952022c293110e 0x60c82a88ef01f6))) (q (q (w 0x1164af804503de 0x60c49f81771281 0x11418880168097 0x1cbc0018043128e) (w 0x5e007802f0cda 0x114c59781f50d0d 0x5e017800f002e 0x157400880491029)) (q (w 0x18cc06e80db08d6 0x23546c084fb1caa 0x288c3f682ab1286 0x8c414980210f46) (w 0x23c05c8b2b058a 0x251c07f81630456 0x1e04332906c8023 0x250a022c9470172)))) (q (q (q (w 0x7406580450096 0x24ec64983110902 0xa4c15b88871636 0xbc39780030022) (w 0x3c0218947002e 0xb400e8e848023 0x1400bc643018a 0xbc0078011005b)) (q (w 0x10e0b28b488023 0x257c4ae8fd907e1 0x324c1f0890a808b 0x2af4083804507e2) (w 0x68c0178043127e 0x440c28081012a 0x4600a8003001e 0x19b449e80691285))) (q (q (w 0xc4a3893b0442 0x60c286402f8022 0x7ec00589470622 0x4400780031276) (w 0x3c017802d005e 0x194c4f78550805f 0xb1451189431202 0x26244ee86528093)) (q (w 0x1261628a230092 0x14344a18ef3152d 0x24ec02489470622 0xbc0408095030a) (w 0x54008800f0006 0xbe0f180028023 0xc2484e817b11e9 0x13b404e8a8901ba))))))) (q (q (q (q (q (q (w 0x3acc7988faf061e 0xb1441b87a3211a 0xe1413c80968093 0x1647a985690406) (w 0x29745fb87bd0156 0x9541a28599044e 0x204449d83910092 0x4ac0af89430462)) (q (w 0xc005866b005e 0x12600e8011001e 0x94c3b086c3041d 0xd14270809707c2) (w 0x12e14988b1157a 0x5f41c98f9504c1 0x12c00681a90796 0x24ec113806300b2))) (q (q (w 0x13b477b404b96e2 0x12c026c8f1119a 0x24fc1628a2300b6 0x12e5b8866b0482) (w 0x25ac4bf902707ed 0x2dc433582410096 0x74024893f0016 0x126008800f0006)) (q (w 0x250c025c05b11d5 0x74335802f127e 0x3c02481830356 0x82c47740498022) (w 0x95474b827912ca 0x3c3c66b90e1157a 0x8c440882c51446 0x12400e800f15a6)))) (q (q (q (w 0x9b434a40519286 0xa7444c826480a7 0x19ac028893f00a6 0x1240088003003a) (w 0x3d477980228093 0x3aac0f84051800a 0x1e00e800702ca 0xb14424826b0449)) (q (w 0x743358011005e 0x3c0248007127e 0xc00e800700a2 0x1e4a18049001e) (w 0x43aa024cef71285 0x64130803d06f2 0x10b4456833f052e 0x2c01b8bcf0c62))) (q (q (w 0x111c67f858d02c6 0x285428781890456 0x5a400781ef0172 0xf200cc0030cd6) (w 0x5c456382610a02 0x1d2c59086ab0166 0xe4c1c283cb0e8e 0x2c46a830f1512)) (q (w 0xc335816919fe 0x2b9201bc00f02c6 0xdc2c78d0713f2 0x3c00880191276) (w 0x82a01bc00700d6 0x239446f88cd1f5e 0xdc787893b1512 0x3c00c801d02be))))) (q (q (q (q (w 0xde00380110006 0xa7c05980330245 0x3e341c980210796 0x8ac047800b1276) (w 0xc00c8037206a 0x660088007001e 0x10bc08e801d21fd 0x51449f800f0312)) (q (w 0x89c05f818c8043 0xb54059403782d6 0x1aac37a823301e6 0x30bc5fc8d4b0962) (w 0x278c69e403d88b6 0x124270803d084e 0xdc00481590236 0x288c3358003005e))) (q (q (w 0x64010893f058a 0x3c003801d0022 0x1c00c80368013 0x9f400f4011801e) (w 0x440ac85f31e1e 0x288c007801d0012 0x3c1128019058a 0x1e003800f005a)) (q (w 0xfc44bf81871215 0xa144a04009957a 0x215c4a1893d1202 0x20404a81a3058a) (w 0xa22008c00f000e 0xa1c1f881bd0b42 0x215c1e186530ca2 0x1a00cc2c51446)))) (q (q (q (w 0x3a1200fc00f030a 0x24400f80c508a2 0x4400780070102 0x24fc00480448023) (w 0x1c04080950346 0x1e00a8011001e 0x260a7802704c1 0xb8468b40119ad6)) (q (w 0x31bc113401f9312 0x460b880108043 0x8940ee802b0349 0xb612f819c8057) (w 0x266b580110012 0x288c4438cd7003d 0xe400482c50526 0xc00e80210c1a))) (q (q (w 0x26003800f15a6 0x1342008c34114ad 0x25ac46f8e77013a 0x20dc511801119ae) (w 0x10bc80e801d058a 0x19ac0048161005e 0x1c0078ad30006 0x46010800e8013)) (q (w 0x22ac1d082950061 0x774031802b136e 0x29c1518031844e 0x4401c801d0076) (w 0x1c0078ad30006 0x3441828026806f 0x9e14f817104c2 0xe6c7a9803317ed)))))) (q (q (q (q (q (w 0x2c013802d04c2 0x841c88d89003a 0x3c0038009006e 0x7403e40098006) (w 0xb1451180210012 0x3c0d5800f15a6 0x1834134801e8013 0x7e14988870052)) (q (w 0x8633580530005 0x89c31680630055 0x16c02681e90c72 0x44010800b1286) (w 0x217c007801d003e 0xc004893f0526 0xbc0254011800e 0x7407a894304d2))) (q (q (w 0x2449f80110306 0x89a004c00f0cd6 0x1401180118162 0x1600780030012) (w 0x3e8a004c00f030a 0x164429488d507ca 0xf0c12a83450b32 0x68c0b28c79157a)) (q (w 0x3c0028081012a 0x2af400c401f8012 0x20404a8009003e 0x1600780050346) (w 0x39c692801d0075 0x2600780050ec6 0x98426d849516f1 0x2c563802d017e)))) (q (q (q (w 0x9541a2859909c2 0x250c6c4800f0ec6 0x1d8c00e80e7157a 0x1c004800f000a) (w 0x138452881b28017 0x21c412a8345008e 0x240058943053a 0x1d8c00e80e7157a)) (q (w 0x6ac007800515a6 0x10c0c24009801e 0x1400780090102 0x3c02080048013) (w 0x24fc10f82548017 0x64408882248033 0x250c00c86011d66 0x240058a81003a))) (q (q (w 0x7ec00b800f000e 0x614003c005001e 0x1684663400b801e 0x217c4bf890b11ea) (w 0x2c6a9829307e2 0x68c0408095157a 0x14004893f000e 0x176a002c015001e)) (q (w 0x940a0819b198a 0x6ea003c225044e 0x26053810315de 0x2ff2005c029001d) (w 0x16ec6868b511a56 0x35943088034802f 0x5c49d89011282 0xc00e80ed0cda))))) (q (q (q (q (w 0x410c2324017800a 0x24ec1c280199512 0x11c45fb85111396 0x5c1368e491a7a) (w 0xc33580050b76 0x6449d40178016 0x2c00b8f0f0033 0x5e00280010006)) (q (w 0x24ec46a830f00e1 0x861188811003f 0x3c00b816b0449 0x196c28e8aa0802f) (w 0x19c2cc865f1d6e 0x304c22b8161009e 0x8e49f82c51092 0x19ac11281450002))) (q (q (w 0x3c00281ab003a 0x1400b80210006 0x7c00140018006 0x3c00280011a4a) (w 0xa000c2311022 0x1400080110042 0x5740054001801e 0x2e0078183044a)) (q (w 0x197c67a8dbd0031 0x25dc2e783850cb6 0x40058003000a 0x1fc04689468023) (w 0x3cc7cb86951772 0xdbc73580571c4e 0xdcc12e825f001a 0xf2c05981a90696)))) (q (q (q (w 0x221c44c893b07fe 0xa7441b88110fda 0x16416282310526 0x57c49f80cf00c6) (w 0x8940ae801d0cd6 0x3c00282270306 0x44000800b0006 0x60c112815d0082)) (q (w 0x8a000c00f0002 0x2cc00e80a715c6 0x2dc40e28c1f01d6 0x940a280031a4a) (w 0x140078225044e 0x2140d3400b8cd6 0x6c5b682610796 0x33c0188063005a))) (q (q (w 0x89c1128163004a 0x9400181630082 0x2c0078225044e 0x134c3a0865e801b) (w 0x35ac0b0815702aa 0x2d3475c8b588023 0xc008845b1562 0x4a008c0051826)) (q (w 0x19ac0028011007e 0x142c0e982a28023 0x2400e80111b0a 0x340b582a70236) (w 0x89c01280030016 0x26002800f044a 0x89401281830051 0x2e0078009044e)))))))) (q (q (w 0xb42cc8d9b04c1 0x33c796806300ce 0x10449f866b02da 0x2b4c003801d0016) (w 0x51401280090306 0x3c0018225044e 0x540004003800a 0x180404d40018006)) (q (w 0x68c49f894107e2 0x3c0008081000a 0x404081851062 0xdf001e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h27 h55 h59 h80 h91 h95 h117 h125 h126 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u53 := (R (R (R Z4045 u27 27) u91 91) u117 117)
  have u62 := (R (R (R Z4049 u27 27) u91 91) u126 126)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z718 u80 80),(R u63 Z1563 63),Z2329⟩,⟨⟨Z287,Z3803,Z287,Z287⟩,(R u18 Z982 18),(R u98 Z1841 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u1 Z411 1),(R (R Z3944 u27 27) u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1180 u95 95) u119 119),Z2040,Z2922⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,(R u82 Z1334 82),(R Z2193 u59 59),Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z771 u80 80) u95 95),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2357⟩,⟨⟨Z315,Z3859,Z315,Z315⟩,(R u53 Z1027 53),(R u34 Z1906 34),Z2680⟩,⟨⟨(R u65 Z450 65),Z3971,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,Z2060,(R Z2989 u50 50)⟩,⟨(R Z617 u80 80),Z1438,Z2230,Z3392⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3706,(R Z190 u66 66),(R Z190 u66 66)⟩,Z788,(R Z1768 u33 33),(R u63 Z2396 63)⟩,⟨⟨Z342,Z3881,Z342,Z342⟩,(R u18 Z1081 18),Z1955,(R (R (R u53 Z2726 53) u55 55) u61 61)⟩,⟨⟨(R Z509 u66 66),(R (R Z4040 u27 27) u91 91),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1228,Z2094,Z3117⟩,⟨Z648,(R u125 Z1482 125),Z2258,Z3462⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3759,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1801 34),(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z380,Z3914,Z380,Z380⟩,Z1129,Z2011,Z2878⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,(R u18 Z1293 18),(R u34 Z2134 34),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z670,(R u62 Z1516 62),Z2283,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,Z722,Z1606,Z2333⟩,⟨⟨(R Z296 u66 66),Z3827,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z997 82),(R u53 Z1866 53),Z2647⟩,⟨⟨(R u1 Z421 1),Z3950,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1186,Z2044,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,Z1407,Z2200,Z3324⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1736 98),Z2368⟩,⟨⟨Z323,Z3863,Z323,Z323⟩,(R u53 Z1039 53),(R u34 Z1918 34),Z2690⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,Z1213,Z2064,(R (R Z3012 u114 114) u126 126)⟩,⟨Z626,(R Z1442 u91 91),Z2236,Z3417⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3722,(R u1 Z200 1),(R u1 Z200 1)⟩,Z792,Z1778,(R u63 Z2402 63)⟩,⟨⟨Z346,Z3885,Z346,Z346⟩,(R u18 Z1089 18),Z1965,(R u53 Z2757 53)⟩,⟨⟨Z516,(R (R Z4047 u27 27) u91 91),Z516,Z516⟩,Z1234,Z2106,(R Z3121 u123 123)⟩,⟨Z653,(R Z1494 u95 95),Z2265,Z3467⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3763,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z941 u17 17) u27 27),(R u34 Z1813 34),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z386,Z3919,Z386,Z386⟩,(R Z1151 u55 55),Z2017,(R Z2884 u55 55)⟩,⟨⟨(R Z561 u91 91),Z4104,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u18 Z1303 18),(R u98 Z2152 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z680,Z1528,(R Z2299 u61 61),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,Z726,Z1628,(R u62 Z2339 62)⟩,⟨⟨Z302,Z3831,Z302,Z302⟩,(R u82 Z1007 82),(R Z1874 u33 33),Z2664⟩,⟨⟨(R u65 Z434 65),Z3957,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1191,Z2051,(R Z2962 u123 123)⟩,⟨⟨Z606,Z4156,Z606,Z606⟩,Z1413,(R (R Z2219 u111 111) u123 123),Z3333⟩⟩,⟨⟨⟨Z146,Z3682,Z146,Z146⟩,Z780,Z1751,(R Z2378 u126 126)⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,Z1052,(R u98 Z1937 98),(R Z2696 u114 114)⟩,⟨⟨Z488,Z4019,Z488,Z488⟩,Z1217,Z2076,Z3086⟩,⟨Z632,Z1447,Z2247,Z3432⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3735,(R u1 Z207 1),(R u1 Z207 1)⟩,Z796,Z1790,Z2458⟩,⟨⟨Z350,Z3897,Z350,Z350⟩,(R u82 Z1107 82),(R Z1984 u55 55),(R u62 Z2768 62)⟩,⟨⟨Z525,Z4055,Z525,Z525⟩,(R (R Z1256 u17 17) u27 27),(R Z2115 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z659,Z1503,Z2269,Z3488⟩⟩,⟨⟨⟨Z261,Z3787,Z261,Z261⟩,(R (R Z967 u81 81) u91 91),(R u98 Z1827 98),Z2604⟩,⟨⟨Z398,Z3928,Z398,Z398⟩,Z1156,Z2025,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,(R u82 Z1319 82),(R u98 Z2160 98),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z702,Z1538,(R u125 Z2308 125),Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,Z748,Z1643,(R u62 Z2348 62)⟩,⟨⟨Z308,Z3837,Z308,Z308⟩,(R u82 Z1011 82),Z1893,(R Z2671 u50 50)⟩,⟨⟨(R u65 Z443 65),Z3965,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1198,Z2055,Z2969⟩,⟨(R Z613 u80 80),Z1432,Z2223,Z3341⟩⟩,⟨⟨⟨Z172,Z3688,Z172,Z172⟩,Z784,Z1763,(R u63 Z2388 63)⟩,⟨⟨Z335,Z3877,Z335,Z335⟩,(R (R Z1072 u81 81) u117 117),(R u98 Z1944 98),(R u53 Z2710 53)⟩,⟨⟨Z498,(R (R Z4034 u27 27) u91 91),Z498,Z498⟩,Z1224,(R Z2086 u33 33),(R Z3093 u59 59)⟩,⟨Z638,(R Z1470 u61 61),Z2254,Z3451⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1795 u97 97),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z362,Z3903,Z362,Z362⟩,(R u82 Z1115 82),(R Z2006 u111 111),Z2859⟩,⟨⟨Z539,Z4063,Z539,Z539⟩,(R (R Z1285 u81 81) u91 91),(R u34 Z2122 34),(R u62 Z3197 62)⟩,⟨Z666,(R u62 Z1509 62),Z2273,Z3495⟩⟩,⟨⟨⟨Z276,Z3797,Z276,Z276⟩,(R u18 Z972 18),(R u98 Z1837 98),Z2623⟩,⟨⟨(R Z403 u80 80),Z3934,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1176 u95 95),Z2030,(R Z2911 u128 128)⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,(R u82 Z1328 82),Z2174,(R u63 Z3272 63)⟩,⟨Z714,(R Z1550 u126 126),(R u125 Z2319 125),Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3596,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z719 u80 80),(R u63 Z1568 63),Z2330⟩,⟨⟨Z288,Z3806,Z288,Z288⟩,(R u18 Z983 18),Z1850,(R Z2643 u119 119)⟩,⟨⟨(R u1 Z415 1),Z3945,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1181 u95 95) u119 119),Z2041,Z2932⟩,⟨⟨Z593,Z4129,Z593,Z593⟩,Z1337,(R Z2195 u59 59),Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z772 u80 80) u111 111),(R (R Z1658 u80 80) u128 128),Z2359⟩,⟨⟨Z317,Z3860,Z317,Z317⟩,(R u53 Z1032 53),(R u34 Z1910 34),Z2681⟩,⟨⟨(R u65 Z452 65),Z3972,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1210,Z2061,Z2994⟩,⟨Z618,Z1439,Z2231,Z3397⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3716,(R Z191 u66 66),(R Z191 u66 66)⟩,Z789,(R Z1769 u33 33),(R u63 Z2398 63)⟩,⟨⟨Z343,Z3882,Z343,Z343⟩,(R u18 Z1083 18),Z1958,Z2753⟩,⟨⟨(R Z510 u66 66),(R (R Z4041 u27 27) u91 91),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1229,Z2097,(R (R Z3118 u123 123) u128 128)⟩,⟨Z650,(R u125 Z1483 125),Z2259,Z3463⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,Z917,(R u34 Z1802 34),Z2488⟩,⟨⟨Z382,Z3915,Z382,Z382⟩,Z1130,Z2013,(R Z2880 u55 55)⟩,⟨⟨Z551,Z4075,Z551,Z551⟩,(R u18 Z1297 18),(R u98 Z2145 98),(R u63 Z3235 63)⟩,⟨Z671,(R u62 Z1519 62),Z2285,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3616,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z723 u80 80),Z1620,(R u62 Z2335 62)⟩,⟨⟨(R Z298 u66 66),Z3828,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z998 82),Z1867,Z2652⟩,⟨⟨(R u1 Z423 1),Z3951,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1187,Z2045,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z600,Z4139,Z600,Z600⟩,Z1410,Z2205,Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z776 u95 95) u111 111),(R u98 Z1739 98),Z2370⟩,⟨⟨Z328,Z3864,Z328,Z328⟩,(R u53 Z1043 53),(R u34 Z1922 34),Z2691⟩,⟨⟨(R Z483 u2 2),Z3979,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1214,Z2065,(R (R Z3016 u114 114) u126 126)⟩,⟨Z628,(R Z1443 u91 91),Z2240,Z3418⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3724,(R u1 Z201 1),(R u1 Z201 1)⟩,Z793,Z1779,Z2435⟩,⟨⟨Z347,Z3886,Z347,Z347⟩,(R u18 Z1094 18),(R Z1979 u55 55),(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨Z517,(R (R Z4048 u27 27) u91 91),Z517,Z517⟩,Z1235,(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨Z656,Z1500,Z2266,Z3469⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,Z950,(R u34 Z1814 34),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z389,(R (R Z3923 u27 27) u91 91),Z389,Z389⟩,(R Z1153 u55 55),Z2019,Z2897⟩,⟨⟨(R Z562 u91 91),Z4105,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u18 Z1305 18),(R u98 Z2154 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z692,Z1529,(R Z2300 u61 61),Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,Z735,Z1629,(R u62 Z2341 62)⟩,⟨⟨Z304,Z3832,Z304,Z304⟩,(R u82 Z1008 82),Z1880,Z2665⟩,⟨⟨(R u65 Z437 65),Z3959,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1192,Z2052,Z2965⟩,⟨⟨Z607,Z4162,Z607,Z607⟩,Z1414,(R Z2220 u123 123),Z3335⟩⟩,⟨⟨⟨Z158,Z3683,Z158,Z158⟩,Z781,Z1752,(R Z2379 u126 126)⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,Z1057,(R u98 Z1938 98),(R Z2697 u114 114)⟩,⟨⟨Z489,Z4025,Z489,Z489⟩,Z1218,Z2077,Z3087⟩,⟨Z633,Z1455,Z2250,Z3436⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3737,(R u1 Z211 1),(R u1 Z211 1)⟩,Z797,Z1791,Z2459⟩,⟨⟨Z351,Z3900,Z351,Z351⟩,(R u82 Z1109 82),Z1991,Z2795⟩,⟨⟨Z530,Z4056,Z530,Z530⟩,(R (R Z1259 u17 17) u27 27),(R Z2116 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z660,(R u62 Z1504 62),Z2270,Z3489⟩⟩,⟨⟨⟨Z262,Z3789,Z262,Z262⟩,(R (R Z969 u81 81) u91 91),(R u98 Z1828 98),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z400 u80 80),Z3929,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1158,Z2026,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z568,Z4112,Z568,Z568⟩,(R u82 Z1322 82),(R u98 Z2161 98),(R u63 Z3269 63)⟩,⟨Z703,Z1540,Z2309,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3637,(R u1 Z103 1),(R u1 Z103 1)⟩,Z749,(R (R Z1654 u95 95) u128 128),(R u62 Z2349 62)⟩,⟨⟨Z309,Z3849,Z309,Z309⟩,(R u82 Z1012 82),(R (R Z1901 u97 97) u117 117),(R Z2673 u50 50)⟩,⟨⟨(R u65 Z446 65),Z3966,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,Z2056,(R u62 Z2972 62)⟩,⟨(R Z614 u80 80),Z1433,Z2224,Z3352⟩⟩,⟨⟨⟨Z184,Z3692,Z184,Z184⟩,Z785,Z1764,(R u63 Z2390 63)⟩,⟨⟨Z336,Z3878,Z336,Z336⟩,(R (R Z1074 u81 81) u117 117),(R u98 Z1948 98),(R (R (R u53 Z2721 53) u55 55) u61 61)⟩,⟨⟨Z501,(R (R Z4035 u27 27) u91 91),Z501,Z501⟩,Z1225,(R Z2088 u33 33),(R Z3094 u59 59)⟩,⟨Z645,(R Z1471 u61 61),Z2255,Z3456⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3745,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z906 82),(R Z1796 u97 97),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨⟨Z377,Z3906,Z377,Z377⟩,(R u82 Z1119 82),(R (R Z2008 u111 111) u119 119),Z2871⟩,⟨⟨Z542,Z4067,Z542,Z542⟩,(R (R Z1287 u81 81) u91 91),(R u34 Z2125 34),(R u62 (R Z3198 u61 61) 62)⟩,⟨Z667,(R u62 Z1510 62),Z2274,Z3496⟩⟩,⟨⟨⟨Z277,Z3799,Z277,Z277⟩,(R u18 Z973 18),(R u98 Z1838 98),Z2630⟩,⟨⟨(R Z404 u80 80),Z3936,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1177 u95 95) u119 119),Z2031,Z2912⟩,⟨⟨Z585,Z4120,Z585,Z585⟩,(R u82 Z1329 82),Z2179,(R u63 Z3273 63)⟩,⟨Z715,(R Z1551 u126 126),Z2320,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z720 u80 80),(R u63 Z1569 63),Z2331⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,(R u18 Z985 18),Z1852,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u1 Z417 1),Z3946,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2042,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z594,Z4131,Z594,Z594⟩,Z1394,(R Z2196 u59 59),Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2362⟩,⟨⟨Z318,Z3861,Z318,Z318⟩,Z1037,(R u34 Z1911 34),Z2682⟩,⟨⟨Z455,Z3975,Z455,Z455⟩,Z1211,Z2062,Z2995⟩,⟨Z621,Z1440,Z2233,Z3399⟩⟩,⟨⟨⟨Z194,Z3718,Z194,Z194⟩,Z790,(R Z1770 u33 33),(R u63 Z2399 63)⟩,⟨⟨Z344,Z3883,Z344,Z344⟩,(R u18 Z1087 18),Z1959,(R u62 (R u53 Z2755 53) 62)⟩,⟨⟨Z512,(R (R Z4044 u27 27) u91 91),Z512,Z512⟩,Z1230,Z2102,(R (R Z3119 u123 123) u128 128)⟩,⟨Z651,(R u125 Z1491 125),Z2261,Z3464⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,Z924,(R u34 Z1810 34),(R u53 Z2499 53)⟩,⟨⟨Z383,Z3916,Z383,Z383⟩,Z1132,Z2014,(R Z2881 u55 55)⟩,⟨⟨Z556,Z4077,Z556,Z556⟩,(R u18 Z1299 18),(R u98 Z2148 98),(R u63 Z3236 63)⟩,⟨Z674,(R u62 Z1520 62),Z2294,Z3536⟩⟩⟩,⟨⟨⟨⟨Z88,Z3617,Z88,Z88⟩,Z724,Z1623,Z2336⟩,⟨⟨(R Z299 u66 66),Z3829,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z999 82),(R u53 Z1868 53),Z2655⟩,⟨⟨(R u1 Z424 1),Z3952,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1189,Z2046,(R u125 Z2944 125)⟩,⟨⟨Z601,Z4154,Z601,Z601⟩,Z1411,Z2211,Z3327⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,Z778,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2376 u126 126)⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,(R Z1044 u17 17),(R u98 Z1932 98),Z2692⟩,⟨⟨(R Z484 u2 2),(R (R Z4017 u27 27) u91 91),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1215,Z2067,(R (R Z3017 u114 114) u126 126)⟩,⟨Z630,(R Z1444 u91 91),Z2241,Z3424⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3726,(R u1 Z205 1),(R u1 Z205 1)⟩,Z794,Z1780,Z2450⟩,⟨⟨Z348,Z3895,Z348,Z348⟩,(R u18 Z1095 18),(R Z1982 u55 55),(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨Z519,Z4050,Z519,Z519⟩,Z1242,(R Z2112 u97 97),(R Z3123 u128 128)⟩,⟨Z657,Z1501,Z2267,Z3471⟩⟩,⟨⟨⟨Z244,Z3774,Z244,Z244⟩,Z962,Z1824,Z2594⟩,⟨⟨Z391,Z3924,Z391,Z391⟩,(R Z1154 u55 55),Z2020,Z2898⟩,⟨⟨(R Z563 u91 91),Z4108,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u18 Z1306 18),(R u98 Z2157 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z694,Z1532,(R Z2302 u61 61),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,Z746,Z1630,(R u62 Z2343 62)⟩,⟨⟨Z305,Z3833,Z305,Z305⟩,(R u82 Z1009 82),Z1882,Z2666⟩,⟨⟨(R u65 Z440 65),Z3963,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1196,Z2053,(R u62 Z2966 62)⟩,⟨⟨Z611,Z4163,Z611,Z611⟩,(R Z1415 u27 27),(R (R Z2221 u111 111) u123 123),Z3337⟩⟩,⟨⟨⟨Z159,Z3684,Z159,Z159⟩,Z782,Z1753,(R Z2380 u126 126)⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,Z1063,(R u98 Z1942 98),(R Z2699 u114 114)⟩,⟨⟨Z491,Z4030,Z491,Z491⟩,Z1222,Z2080,Z3091⟩,⟨Z634,Z1464,Z2252,Z3437⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3738,(R u1 Z212 1),(R u1 Z212 1)⟩,Z801,Z1792,Z2460⟩,⟨⟨Z353,(R (R Z3901 u27 27) u91 91),Z353,Z353⟩,(R u82 Z1113 82),Z1997,(R (R (R Z2801 u114 114) u117 117) u126 126)⟩,⟨⟨(R Z533 u27 27),Z4059,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1267,Z2117,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨Z663,(R u62 Z1507 62),Z2271,Z3491⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3793,(R Z272 u2 2),(R Z272 u2 2)⟩,Z970,(R u98 Z1829 98),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R Z401 u80 80),Z3930,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1161,Z2028,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z571,Z4114,Z571,Z571⟩,(R u82 Z1323 82),Z2166,(R u63 Z3270 63)⟩,⟨Z704,(R Z1548 u126 126),(R u125 Z2310 125),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,Z750,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2351⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,Z1021,(R (R Z1903 u97 97) u117 117),Z2678⟩,⟨⟨(R u65 Z447 65),Z3969,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,Z2057,(R u62 Z2977 62)⟩,⟨Z615,Z1436,Z2228,Z3380⟩⟩,⟨⟨⟨Z185,Z3697,Z185,Z185⟩,Z786,Z1765,(R u63 Z2392 63)⟩,⟨⟨Z340,Z3879,Z340,Z340⟩,Z1076,(R u98 Z1949 98),(R (R (R u53 Z2722 53) u55 55) u61 61)⟩,⟨⟨Z504,(R (R Z4038 u27 27) u91 91),Z504,Z504⟩,Z1226,Z2091,(R Z3096 u59 59)⟩,⟨Z646,(R Z1473 u61 61),Z2256,Z3458⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z907 82),Z1799,(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨⟨Z378,Z3908,Z378,Z378⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),Z2872⟩,⟨⟨Z543,Z4069,Z543,Z543⟩,Z1288,(R u34 Z2128 34),(R u62 (R Z3199 u61 61) 62)⟩,⟨Z668,(R u62 Z1513 62),Z2275,Z3498⟩⟩,⟨⟨⟨Z281,Z3800,Z281,Z281⟩,(R u18 Z974 18),(R u98 Z1839 98),Z2636⟩,⟨⟨(R Z405 u80 80),Z3938,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1178 u119 119),Z2034,Z2920⟩,⟨⟨Z587,Z4122,Z587,Z587⟩,(R u82 Z1331 82),Z2185,(R u63 Z3274 63)⟩,⟨Z716,(R u63 Z1557 63),(R u125 Z2321 125),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z721 u80 80),(R u63 Z1573 63),(R u62 Z2332 62)⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,(R u18 Z986 18),Z1854,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u1 Z420 1),Z3949,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1184,Z2043,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z595,Z4135,Z595,Z595⟩,Z1406,Z2198,Z3323⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1735 98),Z2364⟩,⟨⟨Z320,Z3862,Z320,Z320⟩,(R u53 Z1038 53),(R u34 Z1916 34),Z2683⟩,⟨⟨Z460,Z3977,Z460,Z460⟩,Z1212,Z2063,Z3007⟩,⟨Z622,(R Z1441 u91 91),Z2235,Z3412⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3719,(R u1 Z199 1),(R u1 Z199 1)⟩,Z791,Z1777,(R u63 Z2401 63)⟩,⟨⟨Z345,Z3884,Z345,Z345⟩,(R u18 Z1088 18),Z1962,(R u53 Z2756 53)⟩,⟨⟨Z513,(R (R Z4046 u27 27) u91 91),Z513,Z513⟩,Z1231,Z2103,(R (R Z3120 u123 123) u128 128)⟩,⟨Z652,(R u125 Z1493 125),Z2262,Z3465⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,Z936,(R u34 Z1811 34),(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z385,Z3918,Z385,Z385⟩,Z1141,Z2016,(R Z2883 u55 55)⟩,⟨⟨(R Z559 u91 91),Z4103,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u18 Z1302 18),(R u98 Z2151 98),(R u63 Z3246 63)⟩,⟨Z675,Z1527,(R Z2297 u61 61),Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,Z725,Z1627,(R u62 Z2337 62)⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,(R u82 Z1000 82),(R u53 Z1872 53),Z2656⟩,⟨⟨(R u1 Z426 1),Z3955,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1190,Z2047,(R u125 Z2955 125)⟩,⟨⟨Z605,Z4155,Z605,Z605⟩,Z1412,(R (R Z2217 u111 111) u123 123),Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,Z779,Z1746,Z2377⟩,⟨⟨Z330,Z3868,Z330,Z330⟩,Z1051,(R u98 Z1936 98),(R Z2695 u114 114)⟩,⟨⟨Z486,Z4018,Z486,Z486⟩,Z1216,Z2070,Z3071⟩,⟨Z631,(R Z1445 u91 91),Z2242,Z3427⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,Z795,Z1789,Z2456⟩,⟨⟨Z349,Z3896,Z349,Z349⟩,(R u82 Z1103 82),(R Z1983 u55 55),(R u62 Z2767 62)⟩,⟨⟨Z521,Z4053,Z521,Z521⟩,Z1254,(R Z2114 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z658,Z1502,Z2268,Z3475⟩⟩,⟨⟨⟨Z249,Z3784,Z249,Z249⟩,(R (R Z964 u81 81) u91 91),(R u98 Z1826 98),Z2597⟩,⟨⟨Z395,Z3925,Z395,Z395⟩,(R Z1155 u55 55),Z2021,Z2904⟩,⟨⟨(R Z564 u91 91),Z4110,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u82 Z1316 82),(R u98 Z2158 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z695,Z1534,Z2307,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,Z747,Z1631,(R u62 Z2345 62)⟩,⟨⟨Z307,Z3835,Z307,Z307⟩,(R u82 Z1010 82),Z1887,(R Z2670 u50 50)⟩,⟨⟨(R u65 Z441 65),(R (R Z3964 u27 27) u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,Z2054,Z2968⟩,⟨(R Z612 u80 80),(R Z1418 u27 27),(R (R Z2222 u111 111) u123 123),Z3339⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3686,(R Z165 u2 2),(R Z165 u2 2)⟩,Z783,Z1754,(R u63 Z2385 63)⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,(R (R Z1071 u81 81) u117 117),(R u98 Z1943 98),(R u53 Z2706 53)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,Z1223,Z2083,(R Z3092 u59 59)⟩,⟨Z637,(R Z1469 u61 61),Z2253,Z3439⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3739,(R u1 Z213 1),(R u1 Z213 1)⟩,Z802,(R Z1794 u97 97),Z2472⟩,⟨⟨Z354,Z3902,Z354,Z354⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨(R Z536 u27 27),Z4061,(R Z536 u27 27),(R Z536 u27 27)⟩,(R (R Z1282 u81 81) u91 91),(R u34 Z2119 34),(R u62 Z3194 62)⟩,⟨Z664,Z1508,Z2272,Z3493⟩⟩,⟨⟨⟨Z275,Z3794,Z275,Z275⟩,(R u18 Z971 18),(R u98 Z1836 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z402,Z3931,Z402,Z402⟩,Z1167,Z2029,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z573,Z4115,Z573,Z573⟩,(R u82 Z1325 82),Z2170,(R u63 Z3271 63)⟩,⟨Z707,(R Z1549 u126 126),(R u125 Z2312 125),Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,Z761,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2356⟩,⟨⟨Z314,Z3858,Z314,Z314⟩,Z1023,Z1905,Z2679⟩,⟨⟨(R u65 Z449 65),Z3970,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2059,(R u62 Z2978 62)⟩,⟨(R Z616 u80 80),Z1437,Z2229,Z3385⟩⟩,⟨⟨⟨Z186,Z3703,Z186,Z186⟩,Z787,Z1766,(R u63 Z2394 63)⟩,⟨⟨Z341,Z3880,Z341,Z341⟩,(R u18 Z1077 18),(R u98 Z1950 98),(R (R (R u53 Z2724 53) u55 55) u61 61)⟩,⟨⟨(R Z507 u66 66),(R (R Z4039 u27 27) u91 91),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1227,Z2093,Z3111⟩,⟨Z647,(R u125 Z1480 125),Z2257,Z3460⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z910 82),(R u34 Z1800 34),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨⟨Z379,Z3909,Z379,Z379⟩,Z1126,(R (R Z2010 u111 111) u119 119),Z2875⟩,⟨⟨Z545,Z4070,Z545,Z545⟩,(R u18 Z1290 18),(R u34 Z2132 34),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z669,(R u62 Z1515 62),Z2276,Z3500⟩⟩,⟨⟨⟨Z282,Z3801,Z282,Z282⟩,(R u18 Z981 18),(R u98 Z1840 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z406,Z3940,Z406,Z406⟩,(R (R Z1179 u95 95) u119 119),Z2039,Z2921⟩,⟨⟨Z588,Z4124,Z588,Z588⟩,(R u82 Z1332 82),(R Z2191 u59 59),Z3317⟩,⟨Z717,(R u63 Z1562 63),(R Z2324 u111 111),Z3591⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
