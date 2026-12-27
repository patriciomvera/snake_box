import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2573951 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138554572243056) (lf 155659) (lf 155659)) (lf 15637881001) (lf 47834460741651) (lf 1121530463204868280)) (node (lf 927837191354310790) (lf 133603213631667) (lf 136903762043033) (lf 3424567)) (node (lf 84628054252200188107210760) (lf 9150449853405299277976) (lf 16242262243) (lf 3473785)) (node (lf 87971601793166) (lf 14027399367) (lf 1892559) (lf 113261375242286))) (node (node (lf 11208351879) (lf 3288703019) (lf 6241820693) (lf 139104597410012)) (node (lf 12013756563) (lf 16443187381) (lf 120960373571738) (lf 3342661)) (node (lf 7969822190145161560200) (lf 68723839311931) (lf 62129454243881) (lf 1753174)) (node (lf 123705863954589) (lf 15772262603) (lf 7852679267) (lf 123157785346106))) (node (node (lf 5033385995) (lf 1360113478899384334) (lf 1540278906820018198) (lf 3547567)) (node (lf 47832447000599) (lf 35737953558581) (lf 16980353237) (lf 3293529)) (node (lf 12550643867) (lf 12953518256) (lf 15906726115) (lf 126454038577176)) (node (lf 12081004712) (lf 14832771277) (lf 68727597867123) (lf 117661569302606))) (node (node (lf 112161729912970) (lf 106114751783085) (lf 66526426882121) (lf 3162407)) (node (lf 118209782161559) (lf 136901614297269) (lf 1585320401323098144) (lf 3539303)) (node (lf 8117288054694580748428) (lf 113812943986823) (lf 139104127639757) (lf 133051376877596)) (node (lf 1035927981531660455) (lf 62127843434573) (lf 1135043461982617780) (lf 128657893703776)))) (node (node (node (lf 1204363) (lf 58827831894059) (lf 133605092925651) (lf 942187)) (node (lf 1812127763) (lf 1089971177462849682) (lf 136904298930377) (lf 3277117)) (node (lf 101715631349911) (lf 4094124059) (lf 1612345848116068390) (lf 3219847)) (node (lf 18144022470681) (lf 14564335817) (lf 1974385) (lf 113261912113206))) (node (node (lf 13356032135) (lf 7315267629) (lf 16443416787) (lf 139104597410012)) (node (lf 46731190542357) (lf 1396146674501828630) (lf 14094516378) (lf 3359055)) (node (lf 32437673631771) (lf 35738221912093) (lf 136904835915945) (lf 1966192)) (node (lf 106113677893785) (lf 15772246155) (lf 7718330419) (lf 133053390143546))) (node (node (lf 13624254603) (lf 11879702695) (lf 118211661586583) (lf 3244315)) (node (lf 30238650327047) (lf 35737953558553) (lf 16980353181) (lf 3440993)) (node (lf 10671579275) (lf 696397) (lf 130307900334251) (lf 136349643374616)) (node (lf 56628540203047) (lf 15906480269) (lf 13724936101522781667380) (lf 131955220676686))) (node (node (lf 25840603750407) (lf 132504104607913) (lf 66526963769417) (lf 3162411)) (node (lf 100615985488007) (lf 101717107875993) (lf 123709890961569) (lf 3285391)) (node (lf 990879889489035404) (lf 118211393151111) (lf 139104396091565) (lf 102265185058846)) (node (lf 3825541159) (lf 62128917192777) (lf 1693419988130267192) (lf 138553498501216)))) (node (node (node (lf 2617368583) (lf 102815948431499) (lf 133605092909203) (lf 2072701)) (node (lf 5570256915) (lf 7852171315) (lf 8265118743802991411352) (lf 3473729)) (node (lf 119309428007061) (lf 102816351084699) (lf 15638257863) (lf 1245208)) (node (lf 53328528793625) (lf 14564270217) (lf 1657386792259289136) (lf 128655075131446))) (node (node (lf 110512261243017) (lf 15906218155) (lf 14564368533) (lf 3227907)) (node (lf 954848893111279762) (lf 101717107957911) (lf 68725987057741) (lf 3539279)) (node (lf 87421711769747) (lf 1581121) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 864779649745649816) (lf 6241755211) (lf 134706483585203) (lf 117660629778496))) (node (node (lf 11476885643) (lf 1450033) (lf 118761685827734) (lf 3490079)) (node (lf 87421443301523) (lf 66524279136281) (lf 123709890863261) (lf 3539297)) (node (lf 6862900449933387776138) (lf 1745101) (lf 15772246187) (lf 102265050841116)) (node (lf 10847144912192706764806) (lf 1504246261309030414) (lf 139104664576213) (lf 123159664394326))) (node (node (lf 96217938911371) (lf 63225610018867) (lf 123709622509781) (lf 3440943)) (node (lf 6715326495144419672198) (lf 136902151184565) (lf 123709823778976) (lf 3506545)) (node (lf 1288047087694594070) (lf 1035941177416278150) (lf 1135037413930401964) (lf 123155906297886)) (node (lf 11879653543) (lf 132506252353737) (lf 136905641238713) (lf 136354877866086)))) (node (node (node (lf 9597689991) (lf 129205167022219) (lf 6241820755) (lf 8389500989)) (node (lf 14161191059) (lf 12416622771) (lf 14832787611) (lf 3178821)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 15503777959) (lf 1490998)) (node (lf 53330676293661) (lf 58829174300683) (lf 132507057856689) (lf 138550679928886))) (node (node (lf 1812062219) (lf 1433647) (lf 48934106488855) (lf 3350935)) (node (lf 17044108140563) (lf 101167352135830) (lf 15101305045) (lf 3424599)) (node (lf 102814874558611) (lf 1441187618913386528) (lf 7315742819) (lf 105563317338136)) (node (lf 160532187676712) (lf 7315628109) (lf 134156727763122) (lf 131954281152576))) (node (node (lf 95118293049483) (lf 62125695688745) (lf 66526426882133) (lf 3227941)) (node (lf 100615985504407) (lf 66524816023593) (lf 9298167940976408625308) (lf 3359079)) (node (lf 51131384569877) (lf 56630687899719) (lf 68727060930637) (lf 123155772080156)) (node (lf 127005875314855) (lf 13893165199) (lf 139104664330421) (lf 133055269191766))) (node (node (lf 113810124955783) (lf 102816619602099) (lf 136904298930391) (lf 3277107)) (node (lf 7896026205551489900678) (lf 136902151184537) (lf 194621209395299) (lf 3252619)) (node (lf 88521357615255) (lf 7047094345) (lf 1974447) (lf 133051511095326)) (node (lf 12416589993) (lf 1080987069898670280) (lf 136905574121656) (lf 136355146301546))))) (node (node (node (node (node (lf 141838208024582) (lf 136355683172466) (lf 141838208024582) (lf 141838208024582)) (lf 15637749897) (lf 63227757748243) (lf 1024115)) (node (lf 1812111379) (lf 133602945163411) (lf 136904298930389) (lf 3473719)) (node (lf 84122774184073) (lf 1531963) (lf 1892455) (lf 3506553)) (node (lf 87971601760398) (lf 14564270279) (lf 1892527) (lf 117659421818926))) (node (node (lf 13355835527) (lf 4094009387) (lf 7852433429) (lf 16980541676)) (node (lf 14161240211) (lf 1098979476296319124) (lf 14765670554) (lf 3211591)) (node (lf 1269787) (lf 68723570860061) (lf 13282160193960348811304) (lf 1835104)) (node (lf 106113677910169) (lf 13758980235) (lf 7852679251) (lf 126456320278586))) (node (node (lf 5033517067) (lf 1360112928808026126) (lf 119311441748167) (lf 3424537)) (node (lf 30238650327059) (lf 31339772813337) (lf 14832803997) (lf 3244381)) (node (lf 102815008776339) (lf 12953518240) (lf 15906726091) (lf 128653061865496)) (node (lf 1368103) (lf 15906513101) (lf 68727597867093) (lf 123159127523406))) (node (node (lf 1171471) (lf 106114751783081) (lf 66526426882073) (lf 3211559)) (node (lf 100615985488019) (lf 106115288719529) (lf 1585320401323032608) (lf 3211625)) (node (lf 990879889489084564) (lf 127008023060679) (lf 139104127639725) (lf 136349911810076)) (node (lf 1035923583082487942) (lf 53331750412361) (lf 2039929) (lf 131956428636256)))) (node (node (node (lf 9799024774) (lf 58827026554891) (lf 16309199059) (lf 942139)) (node (lf 3422740499) (lf 1089973376486105234) (lf 123709622395033) (lf 3350935)) (node (lf 119307817394327) (lf 3959840811) (lf 1612345298024710182) (lf 3342715)) (node (lf 35736342749213) (lf 15638077641) (lf 1657386792527921232) (lf 117659958689846))) (node (node (lf 7305658333200028598407) (lf 7315365933) (lf 14295916693) (lf 3162371)) (node (lf 86321931657363) (lf 1396146674501730326) (lf 1810525) (lf 3440975)) (node (lf 32437673615379) (lf 68723839311917) (lf 136905372803273) (lf 1982578)) (node (lf 123705863938201) (lf 1053955576194228362) (lf 63228563054643) (lf 136351925076026))) (node (node (lf 10403045515) (lf 11745452199) (lf 118761685926086) (lf 3359007)) (node (lf 47830836371463) (lf 66524816023607) (lf 139103322218709) (lf 3473761)) (node (lf 12550660251) (lf 178126521466952) (lf 130307900137643) (lf 138548666662936)) (node (lf 56628003266567) (lf 1695823) (lf 139104933028083) (lf 133054732320846))) (node (node (lf 43432789794823) (lf 1080961229026328744) (lf 53332287234073) (lf 3244331)) (node (lf 118208171532423) (lf 136901614297257) (lf 123709890896033) (lf 3375473)) (node (lf 1302559) (lf 127008023044231) (lf 139104127393965) (lf 105563719991326)) (node (lf 3825606697) (lf 123709085573325) (lf 1693419988130136120) (lf 128658296356966)))) (node (node (node (lf 4764852231) (lf 129205167038635) (lf 16309182611) (lf 8389566557)) (node (lf 10134659219) (lf 4094107701) (lf 9150562459341049888920) (lf 3506497)) (node (lf 101715631349897) (lf 12550815914) (lf 15638257831) (lf 1277980)) (node (lf 53330676293663) (lf 15638012041) (lf 16175177905) (lf 131953610063926))) (node (node (lf 109962438189190) (lf 11879686285) (lf 16443482325) (lf 3285391)) (node (lf 954862087250813074) (lf 100617327796375) (lf 53332555702301) (lf 3293523)) (node (lf 87421711769739) (lf 35738222010417) (lf 1117020816129196200) (lf 86871619387416)) (node (lf 1008894837821505688) (lf 7315497035) (lf 133605898215603) (lf 123158187999296))) (node (node (lf 13624369291) (lf 35737416622125) (lf 118211594469526) (lf 3522847)) (node (lf 100615582834835) (lf 35737953542169) (lf 139103322218653) (lf 3162467)) (node (lf 1286173) (lf 14228750536) (lf 1062978719843958954) (lf 105563585773596)) (node (lf 100617059377319) (lf 1504245711217672206) (lf 139104664576181) (lf 126458199326806))) (node (node (lf 113810124955787) (lf 32439284424723) (lf 136903762043093) (lf 3457327)) (node (lf 7895918115861830975622) (lf 136901614280857) (lf 123709555343520) (lf 3539313)) (node (lf 1288047087694594062) (lf 1035945575462789254) (lf 1974507) (lf 126454441230366)) (node (lf 12416524455) (lf 8855446076609906966728) (lf 136905641107641) (lf 138553901154406)))) (node (node (node (lf 10134560903) (lf 837765199746654346) (lf 7852433491) (lf 8389369917)) (node (lf 10403111059) (lf 12148170901) (lf 14832722075) (lf 3195205)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 1044962122311188646) (lf 1523770)) (node (lf 53330676293657) (lf 1486246156249423882) (lf 132507057660081) (lf 105565599039546))) (node (node (lf 2885804043) (lf 26941189316623) (lf 1540279456911474758) (lf 3449251)) (node (lf 17044108140551) (lf 101167352037526) (lf 15101305037) (lf 3473751)) (node (lf 10537361555) (lf 1441187618644951072) (lf 7315742795) (lf 113259898847256)) (node (lf 1417385) (lf 14027432139) (lf 1099011914909499570) (lf 133053792796736))) (node (node (lf 112710479093899) (lf 62126769446959) (lf 53332287348809) (lf 3260709)) (node (lf 118208171548823) (lf 66524816023577) (lf 1843297) (lf 3424615)) (node (lf 121506840682651) (lf 56630687948871) (lf 68727060930605) (lf 126454307012636)) (node (lf 100617059360903) (lf 936862535504150670) (lf 1135043461982863540) (lf 136353804124246))) (node (node (lf 113811198828687) (lf 133602945179827) (lf 123709622509721) (lf 3309875)) (node (lf 7896026205551422750854) (lf 136901614182553) (lf 133606435250403) (lf 3375481)) (node (lf 88521357615247) (lf 5436416009) (lf 1925351) (lf 136350046027806)) (node (lf 11879653513) (lf 1080987069898653896) (lf 136905573990584) (lf 138554169589866))))) (node (node (node (node (node (lf 1138823) (lf 138554706460786) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 1522279351851835410) (lf 1024107)) (node (lf 3422724115) (lf 133603213598867) (lf 123709622493337) (lf 3506487)) (node (lf 101715094462613) (lf 4094124083) (lf 1612345848116297798) (lf 3539321)) (node (lf 87421510402190) (lf 15638012103) (lf 1695919) (lf 102266795671606))) (node (node (lf 11208417415) (lf 7315234859) (lf 14564368595) (lf 16980541660)) (node (lf 14161436819) (lf 1499191) (lf 14765605018) (lf 3162443)) (node (lf 17044376608787) (lf 35738221977629) (lf 13282196222757367775272) (lf 1884262)) (node (lf 123705863954585) (lf 15772278987) (lf 7852679219) (lf 128655343566906))) (node (node (lf 9597722763) (lf 97318524510375) (lf 119311441748119) (lf 3490073)) (node (lf 47830836371475) (lf 66524279136309) (lf 16980353229) (lf 3318163)) (node (lf 10671579283) (lf 12953452704) (lf 15906726059) (lf 131951596797976)) (node (lf 30239724216359) (lf 14027432077) (lf 68727597867061) (lf 126457662455886))) (node (node (lf 25840603750411) (lf 132504104607919) (lf 66526963769429) (lf 3309863)) (node (lf 118208171532435) (lf 106115288719513) (lf 1585320401054597152) (lf 3342697)) (node (lf 990879889489084556) (lf 118210990497927) (lf 130307900154029) (lf 138548935098396)) (node (lf 1384489) (lf 62128917192783) (lf 66527500640313) (lf 133055940280416)))) (node (node (node (lf 1105927) (lf 10994736881380184383498) (lf 16309215443) (lf 876603)) (node (lf 5570224147) (lf 3825639475) (lf 136904298930329) (lf 3375425)) (node (lf 101715094462601) (lf 3959840795) (lf 15638257891) (lf 3375485)) (node (lf 53328528793629) (lf 14027399305) (lf 1657386792527921200) (lf 123157516910646))) (node (node (lf 92919001325703) (lf 11879686315) (lf 14832836821) (lf 3187075)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 68725987057749) (lf 3457359)) (node (lf 32437673615371) (lf 68723839311901) (lf 136905372803241) (lf 2031736)) (node (lf 123708011454621) (lf 1679437) (lf 134706483716307) (lf 138550948364346))) (node (node (lf 11476787339) (lf 11745452175) (lf 972895731106496662) (lf 3440927)) (node (lf 47832447049751) (lf 31339772715033) (lf 123709890928797) (lf 3490145)) (node (lf 12550627475) (lf 1679561) (lf 15772442827) (lf 86871887822876)) (node (lf 10846928735012546469894) (lf 1504246261309063238) (lf 136905641320661) (lf 136353267253326))) (node (node (lf 43433863536647) (lf 1466419) (lf 66526963769369) (lf 3326251)) (node (lf 118209782210711) (lf 136901614297241) (lf 123709823844560) (lf 3457393)) (node (lf 18144022454287) (lf 1035945575865450695) (lf 1135039063399415980) (lf 113260301500446)) (node (lf 7046832169) (lf 123709085573321) (lf 1693419987324829752) (lf 131956831289446)))) (node (node (node (lf 2617434119) (lf 102816082649227) (lf 1089988771796639890) (lf 8389566525)) (node (lf 10403094675) (lf 7852204085) (lf 9150593986187708924056) (lf 3522881)) (node (lf 119309428072601) (lf 12550815898) (lf 15504007367) (lf 1294366)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 16175145169) (lf 133053121708086))) (node (node (lf 109962438312073) (lf 15906250925) (lf 14832803989) (lf 3293443)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 68725987057693) (lf 3342675)) (node (lf 102815008792731) (lf 1441187618913452080) (lf 1117024664621220008) (lf 100065759117336)) (node (lf 1008911880453079196) (lf 6241787981) (lf 134156727894226) (lf 126456722931776))) (node (node (lf 13624500363) (lf 62125695688749) (lf 1777753) (lf 3178789)) (node (lf 118207768879251) (lf 66524816023605) (lf 139103053717661) (lf 3309923)) (node (lf 33537051025429) (lf 1630279) (lf 1941613) (lf 113260167282716)) (node (lf 96218610196615) (lf 14027448523) (lf 139104933028053) (lf 128657222615126))) (node (node (lf 113811198697611) (lf 63225610002451) (lf 119311441764505) (lf 3506479)) (node (lf 7896026205551489900690) (lf 106115288604825) (lf 1013430876934635680) (lf 3309941)) (node (lf 1288047087694561294) (lf 1646665) (lf 1974503) (lf 128653464518686)) (node (lf 11342766217) (lf 1080978823360118984) (lf 136904835801273) (lf 131957099724906)))) (node (node (node (lf 13355786375) (lf 1053937981860438154) (lf 6241853525) (lf 14020088509751603462204)) (node (lf 12013723795) (lf 16443154611) (lf 14161633435) (lf 3227973)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 1908841) (lf 1572928)) (node (lf 88521357631641) (lf 13893214411) (lf 1085497268139327664) (lf 113262180548666))) (node (node (lf 5033287691) (lf 1360113478899417126) (lf 1540279456911474710) (lf 3482023)) (node (lf 30238650343447) (lf 100617260679318) (lf 16980386013) (lf 3490135)) (node (lf 102814874558603) (lf 106115288670369) (lf 7315742763) (lf 117657945423896)) (node (lf 1482921) (lf 14832738507) (lf 133605831098546) (lf 136352327729216))) (node (node (lf 112711552966797) (lf 62126769446957) (lf 66526963769431) (lf 3309861)) (node (lf 100615582834823) (lf 106115288719541) (lf 1585320401323098192) (lf 3457383)) (node (lf 121506572230805) (lf 12027736550504451858438) (lf 13429788191944845393964) (lf 128653330300956)) (node (lf 127005875364007) (lf 1712209) (lf 1117027414004367540) (lf 138552827412566))) (node (node (lf 927837190347636870) (lf 133603213615283) (lf 136903762043081) (lf 3326259)) (node (lf 1253401) (lf 7084382990303170461848) (lf 15705358563) (lf 3424633)) (node (lf 88521357582479) (lf 7047159881) (lf 1925327) (lf 138549069316126)) (node (lf 15637815465) (lf 1728595) (lf 1121530463204868280) (lf 133057014022256))))) (node (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 14430150867) (lf 1024059)) (node (lf 5570207763) (lf 837769598330101906) (lf 136903762026649) (lf 3522871)) (node (lf 119307280507029) (lf 4094124075) (lf 1612345848116297766) (lf 3187075)) (node (lf 1318945) (lf 13490512009) (lf 1080992568866095278) (lf 105565330604086))) (node (node (lf 13355901063) (lf 4094042157) (lf 14832804051) (lf 16980476124)) (node (lf 29139004497941) (lf 1396146674501828646) (lf 120960373571738) (lf 3342667)) (node (lf 17044376608779) (lf 68723839311925) (lf 136904835915977) (lf 1917034)) (node (lf 123708011454623) (lf 13893197963) (lf 64329148424243) (lf 131953878499386))) (node (node (lf 11476770955) (lf 11879702699) (lf 119311441649815) (lf 3522841)) (node (lf 47832446984211) (lf 35737953558569) (lf 14832738461) (lf 3375457)) (node (lf 102815008776331) (lf 106115221553312) (lf 130307900334283) (lf 133051108442136)) (node (lf 56628003282983) (lf 15906611405) (lf 13724918087124272185396) (lf 128656685744206))) (node (node (lf 43433863536651) (lf 132504104607917) (lf 53332287332377) (lf 3326247)) (node (lf 118209782145171) (lf 136902151184567) (lf 123709890961617) (lf 3244397)) (node (lf 990878240020267148) (lf 127008023109831) (lf 139104396091597) (lf 100066161770526)) (node (lf 3288670247) (lf 62128917192781) (lf 1693419988130267224) (lf 136354475212896)))) (node (node (node (lf 1543626759) (lf 102816082665643) (lf 14430134419) (lf 1702428836518248506)) (node (lf 3422773267) (lf 4094074931) (lf 136903761928345) (lf 3440961)) (node (lf 119307817394325) (lf 3959775259) (lf 128108608643271) (lf 3383707)) (node (lf 35736342749209) (lf 15638143177) (lf 1657386792527724592) (lf 126456051843126))) (node (node (lf 110511187370119) (lf 11611234445) (lf 16443449557) (lf 3195139)) (node (lf 117108525703317) (lf 101717107957927) (lf 53332555767837) (lf 3490127)) (node (lf 10404224881745549475850) (lf 95509714816837451367415836) (lf 136904835670185) (lf 2064508)) (node (lf 123708011454617) (lf 5436448843) (lf 134706483716275) (lf 113262583201856))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 118761685926038) (lf 3473695)) (node (lf 47832446984199) (lf 66524279136297) (lf 139103322218701) (lf 3514795)) (node (lf 12550627467) (lf 1745097) (lf 15772442795) (lf 100066027552796)) (node (lf 10847144907794660253702) (lf 1504246261309063182) (lf 136905641320629) (lf 138552290541646))) (node (node (lf 43433863667727) (lf 32439284441139) (lf 103972048137830297449857048) (lf 3359023)) (node (lf 118209782145159) (lf 106115288703129) (lf 123709823844512) (lf 3482023)) (node (lf 17044242358287) (lf 963883583378350214) (lf 1080994218401956012) (lf 117658348077086)) (node (lf 7046897705) (lf 132506252353741) (lf 136905641238745) (lf 133056342933606)))) (node (node (node (lf 4765048839) (lf 129205167055019) (lf 5973385299) (lf 8389501021)) (node (lf 12013707411) (lf 7852236853) (lf 14832787659) (lf 3547567)) (node (lf 6789122479188201341064) (lf 12550750362) (lf 15504007335) (lf 1425454)) (node (lf 53328528777241) (lf 1663051) (lf 16174948529) (lf 136351656640566))) (node (node (lf 1138699) (lf 1062946280693907596) (lf 1761367) (lf 3326211)) (node (lf 1237015) (lf 101167352135846) (lf 12839492372788570325020) (lf 3359063)) (node (lf 10671595675) (lf 1441187618913452064) (lf 1925227) (lf 102264782405656)) (node (lf 1008911880453062808) (lf 7315529805) (lf 134156727894194) (lf 128655746220096))) (node (node (lf 7453250302387237781643) (lf 35737416622121) (lf 53332287348821) (lf 3195173)) (node (lf 87421443301511) (lf 35737953443865) (lf 139103053652125) (lf 3342691)) (node (lf 51131384569883) (lf 47834058006599) (lf 68727060930667) (lf 117658213859356)) (node (lf 100616656707719) (lf 13893198023) (lf 139104933028021) (lf 131955757547606))) (node (node (lf 96217938911367) (lf 11289920815357093109778) (lf 123709622509769) (lf 3522863)) (node (lf 7896026202252887867526) (lf 136902151184553) (lf 1859683) (lf 3342709)) (node (lf 1288046537603203086) (lf 5973352521) (lf 1974479) (lf 131951999451166)) (node (lf 15637749927) (lf 1080987069898670284) (lf 136905574121688) (lf 133056611369066)))) (node (node (node (lf 10134610055) (lf 1417261) (lf 7852466261) (lf 139104664527069)) (node (lf 14161207443) (lf 12416622741) (lf 14765670602) (lf 3293509)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 66528037642343) (lf 1687630)) (node (lf 106113677910173) (lf 113813212455051) (lf 1990771) (lf 117660227125306))) (node (node (lf 2885902347) (lf 1360113478899417102) (lf 1540279456911376406) (lf 3514795)) (node (lf 47830836387863) (lf 1515577) (lf 15101304989) (lf 3539287)) (node (lf 10537361547) (lf 106115221553312) (lf 7181459499) (lf 123155503644696)) (node (lf 1482925) (lf 15906480331) (lf 2007157) (lf 138551351017536))) (node (node (lf 112160656171146) (lf 62126769446953) (lf 53332287348761) (lf 3326245)) (node (lf 118207768879239) (lf 101717107974297) (lf 12986944727638820388896) (lf 3506535)) (node (lf 720662262378037388) (lf 118211393167559) (lf 139104396091627) (lf 131951865233436)) (node (lf 127005875298439) (lf 53331750412365) (lf 1135041812513849524) (lf 126458870415456))) (node (node (lf 927837191354310794) (lf 102816619585683) (lf 119311441666201) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 16242229475) (lf 3449251)) (node (lf 87971601793174) (lf 7047028745) (lf 1925295) (lf 105564793733166)) (node (lf 12416524425) (lf 63227757764691) (lf 136904768684216) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c5c404c25b0e39 0x20361f283cc9017 0x2a407c38906a5 0x202c2c8481181be) (w 0x1b6638786d89027 0x1c3c32548158d1a 0x5c440bc68d0c97 0x206e37f86709033)) (q (w 0x147c3f3481d8db6 0x11b43a0481f8fbe 0x1a32411c51f1043 0x11b43a248258e1e) (w 0x1c02413c7ff0fc6 0x1c0636e85e90c7a 0x1c4234ac6410d29 0x1bfc326482988da))) (q (q (w 0x20843ef482b8db6 0x18fc34948218fe2 0xc52416c6510676 0x1bfc37e482f8246) (w 0xd4a419c68f1063 0x1c3c337483588fe 0x20e632586fa906f 0x1bf637e86ff0d91)) (q (w 0x20f62f5883b89ca 0x179a41fc19309c9 0x7c00548418a3e 0x192c3634843813a) (w 0x1bea423c175108b 0x1c3c36348498e1e 0x213636c86fa9097 0x213e2f588330675)))) (q (q (q (w 0x19ba428c63d0db9 0x212433f466f904a 0x21261d2849e904b 0x14d2380c7010a0d) (w 0x13c00548538716 0x215e1dd880e90ab 0xae242cc70f0dd5 0x1904329485b8506)) (q (w 0x1b9e37c86e68ca7 0x1a7242ec55d0cb2 0x15761a5855d0dce 0xcea373c1c90479) (w 0x1bbc327485f84b6 0x37c22848618ce6 0x204e28f881290c7 0x1642432c1930e45))) (q (q (w 0x1bac19d84e50bca 0x2a2f2c68d0d8e 0x3b40c24867850a 0x21ae16582a690d3) (w 0x1142436c2a10bc1 0x5ca437c3810712 0xa64143487190c2 0x21d6118862290e7)) (q (w 0x21de3d984bd0f7d 0x21e63aa83a50eb9 0x13bc278842510ad 0x17fa43dc4a50946) (w 0x172c2dc487d8902 0xce440b817490ff 0x220e17781c09103 0x60a442c48b09e5))))) (q (q (q (q (w 0x36c0bf488781b6 0x222e03d81809113 0x1b32446c0710015 0x2246349888f8d9e) (w 0x1bbc356489389c6 0x1bbe13483468d5b 0x1aba44ac3f109e5 0x225e33a86af8d9e)) (q (w 0x138a44cc63b0d01 0x4fc005489b908a 0x18e4350489d8276 0x228632f834b113f) (w 0x132c451c3ed06a5 0x229627784f3099e 0x2a451c4bb1145 0xfac27848a7881e))) (q (q (w 0x122c2428353099e 0x132c1a948a9914a 0x8d41a248ab899e 0xbd444148ad8c4e) (w 0x13141ce84a49107 0x11d623a8834915f 0x19ca41ac40d0895 0x1a4412086738c7a)) (q (w 0x22ce039800a9163 0x1dfe3d785850efd 0x2a45ac3eb06a5 0x19fa45bc1450292) (w 0x20cc2f548b98e1e 0x22f645c868c9177 0x18fc34248bf8556 0x230e32882ab1183)))) (q (q (q (w 0x193435cc6ff0d71 0x1ada463c43f118b 0x226432646b78e1e 0x164432086f29193) (w 0x194446082ac9197 0x19063208676919b 0xd4a467c2610689 0x11743cb48d1898a)) (q (w 0x1b1a469c78d0f16 0x18fc32848d58d6e 0x19460fb81c08c7f 0x1e343d982cb0fcd) (w 0x51c039818091af 0x236e13081c091b3 0x196c13b86330cf1 0x19e634c834a8c67))) (q (q (w 0x18e60dc86390cbd 0x60232fc3a70949 0x3440bf48dd80e2 0x17ea470c14311bf) (w 0x53c18b48e38b96 0x236e13188da91cb 0x239e1a0822d0625 0x17ec2ff85cf0ca1)) (q (w 0x23a644883388ca3 0x2a475c14b0309 0x103c22748ed842a 0x23c60a1800a91df) (w 0x1c40c248f3828e 0x21740dc48f5828e 0x23de1d3800a90bb 0x5fa47cc5cb0b6d)))))) (q (q (q (q (q (w 0x51400548fb828a 0x1c3e38786a891fb 0x24061e888ff8d8e 0x22ac1a983ef09d9) (w 0x17ec2ff85d50a56 0x241636d85089207 0x193a483c5cb0bed 0x18ec48249098d5a)) (q (w 0x1a0640d86808c77 0xd0a40dc2670689 0x242e1728905835e 0x127a486c8c702e9) (w 0xa043b4490f874e 0x1df430186070ef2 0xc8418f87649223 0x1e8c18f875a8643))) (q (q (w 0x1d7419687fa9227 0x245e28f8508922b 0x2d248cc82d02e9 0x57604a843502ba) (w 0x58248dc29b0169 0x21840ba491d898e 0x4a43ad491f8482 0xc4a490c7a30ee6)) (q (w 0x9fc15c492384f2 0x18f4376492581a6 0xd3c1a883fa924f 0x6ec0df82fe9253) (w 0xc5c05082889257 0x5040d9492d8626 0x24c60ce817e925f 0xeaa226c4070899)))) (q (q (q (w 0x24ce25184a9077a 0x9fc18a407b80f6 0x24de0f981e0926b 0x2a459c0791165) (w 0x24ee075893981ca 0x70249ec2990629 0x1a04121493f845a 0x250e383862a9283)) (q (w 0x25160dc80030caa 0x17aa105c2070416 0x10c405a494788da 0x1fe416587b69293) (w 0x8fc33783389297 0x18b43158002929b 0xaac41285ec8c57 0xb2416587488c5b))) (q (q (w 0x25460a584a2929f 0x17aa4a9c09b0015 0xb444a3495585a2 0x255e0e4850a928f) (w 0x1a0a4acc0790305 0xb2c19d495b8c7a 0x257e28f85ec92bb 0x1aa62c888590d51)) (q (w 0x188231ec63d0d21 0x18f437648598b7e 0x1bb62df86248c7b 0x78a4b0c2cb0ed5) (w 0x1dc005496383e2 0x234626088d092cb 0x103c2544967893e 0x27c0bf4969829a))))) (q (q (q (q (w 0x25b621785dc92d7 0xcdc4b7c8bd0551 0x25ce14e862492e3 0xc5a42cc55510b1) (w 0x12ac37649758932 0x1b764ad86dc92ef 0x105242cc4ab10b1 0xb8c1a0495b8852)) (q (w 0x25ee14e828892f3 0x189a2cdc59b0add 0x52c18d497d8aaa 0x26060e482a692ff) (w 0x17aa4c1c4330c4d 0x1c1c35249858b7e 0x261e0d3817e8d4b 0x13cc451c4b91145))) (q (q (w 0x96c394498989de 0x263640587289317 0x16da4c7c6b70dd5 0xb443de49918bc2) (w 0xd7c23883529327 0xdc24cac453089e 0x114c22789978706 0x266e051800a9333)) (q (w 0x267623b835f08a1 0x163a4cfc40d0951 0x1bfc36d45578aae 0x268614582b88db7) (w 0xd4a4d1c35f06a5 0xc8c3a949a58976 0x9401484528647 0x26a62168352934f)))) (q (q (q (w 0x26ae010802907b5 0xd4a4d6c39d06a5 0x1e1a4d7c47108ee 0x26c615f82d10576) (w 0x8f24d9c36908a5 0x12241a946818d02 0x26de0dd8300936b 0x13fe2a9857b09fd)) (q (w 0x17dc2ff82a10bbd 0x26ee25c89a49373 0xc6a4dec4630bd5 0x1b7415549bf84da) (w 0x80429849c18a12 0x22d24e1c5f70bf6 0x232c33b43ed87da 0x22d60f981e28cef))) (q (q (w 0x271615e88cb8572 0x6f40df826b0689 0xc4a18698938f 0x21cc1a146998696) (w 0x160c2bf84fc9287 0x9bc13989449393 0x272e02c815e84df 0xbfa4e6c9c90b6d)) (q (w 0x273e1a2834303f2 0x16da1f8c3f106a5 0xa0415e49d189ee 0x13cc1e084ee93a7) (w 0xd341a8849313ab 0x13c442b84ee93af 0x276e140831a93b3 0x13ba450c8a10371))))))) (q (q (q (q (q (q (w 0x18824eec4f10712 0x15dc38f49df885e 0x1a0634082ac93c3 0x13821b7c38306dd) (w 0x1b3c37848e991d2 0x27960f981c093c7 0x12924f3c40d089d 0x218a4f4c4c50742)) (q (w 0x10cc2da486388ea 0x27b620584a313d7 0x18924f7c45f09c1 0x8042fd49f1897a) (w 0xe0c22749f38bee 0x22f419d49f588a6 0x18ce31981b893ef 0x27e6305840d0ff9))) (q (q (w 0x27ee0b888c50879 0x27f607380ef0015 0x27fe25483bd0945 0x16f2500c0bf02e1) (w 0x14c1d54a038502 0x5d2502c4a3093e 0xcda503c2a91192 0x16c42ee4a09865a)) (q (w 0x22ec19b4a0b853a 0x28361fa84ec9177 0xc52507c351069e 0x23542724a118296) (w 0x6a41a14a13887e 0x122c2428352942b 0x120e24189b4942f 0xc4a1f7c3ef07e1)))) (q (q (q (w 0x211427243f1853a 0x5c250cc173136b 0x20ec2f64a1b8252 0x231a41dc51f08da) (w 0x287650080bf08be 0x602366c9e30d99 0x23fc1e649e3826e 0x230435e4a1f89ca)) (q (w 0xaa2510c2a91183 0xbdc0e04a239192 0x10f44628174944b 0x28a64da8170944f) (w 0x5c2515c3e50b15 0x28b606688c7918e 0x22ea517c21913b5 0xba415d4a31857e))) (q (q (w 0x1a841a54a3383ae 0x28d617181c08d43 0x138433fc84b0cfd 0x1af636786bc9097) (w 0x1a1a51bc21910cd 0x13c0c046878d2e 0x112c013844e9473 0x28ec1b8844a9477)) (q (w 0x28fe4228172947b 0x270a520c3e50b1d 0x11e42764a4388f2 0xae401281e2948b) (w 0x263c21d4a47856e 0x263e1f2835b0b16 0x13b2524c0cd02e1 0x1bd2525c3c70786))))) (q (q (q (q (w 0xd2c2e4869f0d8a 0x1b2435c843c949b 0x294617182b6949f 0x16da529c2990381) (w 0xd2a52ac5cf04f6 0x10a42fb469d8d3a 0x29662e5862094af 0x127a52dc1fd0a61)) (q (w 0x14c252ec3a10976 0xf41cd4a5f83ee 0x10fc46a84dc94c3 0x1a7e34f834a94c7) (w 0x1782532c3a1093d 0x299e2da85bd053a 0x199a534c9a70575 0x2752333c34b113e))) (q (q (w 0x8a42ae489f834e 0x29ae37e85e68453 0x1392536c4791479 0x121c2fd49019202) (w 0x29c6216849e94df 0xaa2539c14f0951 0xd441fa4a75819a 0x17b4419833694ef)) (q (w 0x29ee13381c094f3 0x5fa53ec1350629 0xd6c4064a7f813a 0x2a0e04e800a9503) (w 0x2832542c3670895 0x12c0c14a0d884e 0xb2419d4a8782fe 0x2a2e17385fa9513)))) (q (q (q (w 0x263204bc0971235 0x374519491b8662 0x26c616d89b0931b 0xa507c4cd141d) (w 0x18dc00146358c6a 0x18be31780028c6f 0x6e2001c6310005 0x195c0dc46318caa)) (q (w 0x195e32c81b88cab 0x6e232cc65b0371 0x1a6c1a541b98cba 0x183e385860e8697) (w 0x1912321c6ff0c85 0x1a5c32346458d9e 0x196e38386d28c8f 0x19a232ec7070cc1))) (q (q (w 0x1c2431746618e0e 0x195638486548c5f 0xa1a5c7090695 0x1be432b40038df2) (w 0x19a637c869c8caf 0x1aca32cc6e90cb1 0x1b1436046978d8a 0x18d636286348d37)) (q (w 0x19b234ec6c50d3d 0x1a2c33e466d8d16 0x18de34586368cfb 0x166a345c4291415) (w 0x64450e459b8786 0x118422c869c8d3f 0x1b061ee88128d67 0xcda362c3330bd1)))))) (q (q (q (q (q (w 0x7c07b46cf863e 0x1ba6028821c8da7 0x1be6003809f1389 0x70237fc0a30629) (w 0x18d433d470784d2 0x1c2e0d284928e13 0x6e2505c2670e0d 0x109c4f546b38d66)) (q (w 0x16dc21485bc93d7 0x28ce4848172943b 0x2a195c32b0c71 0x77c0054a8d828e) (w 0x6040228160951f 0x18dc36b4a918266 0x2a56026821c9527 0xcec419c8330bd9))) (q (q (w 0x274613689d0952f 0x2a6614180e30571 0x2a4fec9fd08a5 0x5142298a9b86d6) (w 0x2a7e0f882b6953b 0x48c550c3fd0945 0xc52551ca01087a 0xeec24f4aa58502)) (q (w 0x2a9e25d8a45081a 0x114a554c0bf13f5 0x118434c4aab86d6 0x2abe34a8336955b) (w 0x1892512c2f11449 0x2dc2284ab18852 0x2ad6060843c9567 0x2ade37d86ed0bd5)))) (q (q (q (w 0x148e32a86e30a45 0x2282371c0dd0015 0x295a55cc55b0ab2 0x18922caca050b2a) (w 0x48c2514a578baa 0x17543104abb9402 0xff41cb849e957b 0x2b060918a48957f)) (q (w 0x18f619d863d0b21 0x1be2561c2e304d5 0xb9450a46f9814a 0x2b1e0118452958b) (w 0xd72564c19911d1 0x36c227435d8026 0x135426b83529597 0x277e21689de959b))) (q (q (w 0x1142567c19b066d 0x1a5c36a4ad181b6 0xf3c1ae83cc95a7 0x17b414a85c886bb) (w 0x174420485b4852b 0xa5614a85e695ab 0x18da56bc5d30b6d 0xf441e6803d001e)) (q (w 0x23420286b515b3 0xeaa046c43b087e 0x9ec0e046b5877e 0x2b7604f800a95b7) (w 0x12da56fc13b0015 0xf3225bc6690d86 0x2aaa334c3d114c2 0xee411446c381de))))) (q (q (q (q (w 0x8a628f858b0b22 0x1382372c6390dc9 0x299a530c3371122 0x4fc4cf4ae193d6) (w 0x53c1d484a495c7 0x2b9e04b811c95cb 0x612574c397079d 0x3344b84aeb80fa)) (q (w 0x18942d8831495db 0x293e52784e095df 0x2b22578c1410629 0xdac2284ac9863e) (w 0x226e44d817095e7 0x86457ac13d062d 0x37c06a800a95ef 0x1294051841495f3))) (q (q (w 0x12ec1d08a5d15f7 0x28415c4afd86a2 0x2c061f784f095ff 0x10ea581c35b0875) (w 0x29437f4b0587fa 0x2c1e10983168dff 0x2c26580847109dd 0x28c585c3ab0949)) (q (w 0x2c3650284150012 0x2d2587c281056d 0x24e08f81210126 0x2b72588c6390ded) (w 0x130c1a94b1381ae 0x3ac57944c3898e 0x19e63528678962b 0xd9422846a58cd2)))) (q (q (q (w 0x2c661738340962f 0xa2a58dc5670c41 0x2c7615e82bb0532 0x110258fc0e903be) (w 0xd4a590c403018a 0x2bca591c47d08e6 0x115c26e4b2581de 0x121c1a94b27895a)) (q (w 0xbe41a34487891e 0x10b41e0880e9653 0x2cae2ef85fa901f 0x70257dcafb093d) (w 0xbe42ff4b2d85f6 0x2cc609d84a2965f 0x2cce2eb82e10bf1 0x189259ac5630c4d))) (q (q (w 0x5340054b378bae 0x2cee2b086269673 0x2a59ec6370d4d 0x9fc15e4935926a) (w 0x2d0613c8314967f 0x12c0054b438382 0x2d1e17585fe968b 0x175c0e04b498a52)) (q (w 0x14c40de85de9697 0x2d3e29781c0969b 0x7025a8c27f0015 0x2d560ec8b5384f2) (w 0x16f25abc9f30381 0x234452c4b598826 0xf1c1df849e96b7 0x2d7e2628a5896bb)))))))) (q (q (q (q (q (q (q (w 0x2d862068b5d1645 0x16e25b1c3c106a5 0x2d7a5b2c5cf04fa 0xe6a5afcb2316c2) (w 0xd242008b61967a 0x23421d803d001e 0x1c3c35b880d07a2 0xf9426e8a630d8e)) (q (w 0x298e2b48622901b 0x23441a9856714b1 0xa045234a598816 0x2da632d863096cf) (w 0x270a5b5c39d15f5 0x188a5b6c34f0baa 0x10a44244b6f8ac6 0x117c55a4b718866))) (q (q (w 0x2dce52b8352956b 0x2af64688abd06a5 0xd4a2fec2bf0bf9 0x1a2c3144b759676) (w 0x25a64b4800a96ef 0x18e237ec6fd09c1 0xaa25bcc25d04be 0x3340ba45a78b4e)) (q (w 0x2df60a7800a96f7 0xb9c1a14b7f829a 0x2e0e1de89a89703 0x113a5c2c14f145d) (w 0x16d25c3c41101ce 0x2e2e2048b898b9a 0x1bd25c6c5d10c49 0x1b342724b8f8d3a)))) (q (q (q (w 0x2cc25c9c58b1723 0x29ac2724b318826 0x2e562b3862694d7 0x15ba5cbc3c306a5) (w 0x11d45684b9986a2 0x2e6e433831495a3 0x112a5cec0e302fd 0x2dd25cfc40d06be)) (q (w 0x175c2fd4b759156 0x13c424488aa9743 0x2f45034ba389e6 0x2e9e2e98624974b) (w 0x10525d4c5691449 0xfac2414bab814a 0x2ebe17b85fe975b 0x177a5d8c2350c45))) (q (q (w 0x2ed62fc8bb3885e 0x2ede0de81bf04d5 0x2ae25dcc0d90305 0x13e22e1c5c50b86) (w 0xc5a29cc5a10a72 0x104c25445c5842a 0x12d44744bbb874a 0xb6c3cb4bbd865a)) (q (w 0x2f0610b831a977f 0x29825e1c6070f09 0x8fa530c46d05b6 0x4b431b4bc58cde) (w 0x95c3184bc78256 0x268c2284bc984a6 0x134426683529347 0x94c12b81b89797))))) (q (q (q (q (w 0x2f3e0a584a8979b 0x16d25e8c141062d 0xc5a5e9c42f084a 0x235441f4bd5842e) (w 0x269621689a4907f 0x2f5e25280a3093d 0x1382486c0bf1219 0x27742494bd98956)) (q (w 0x2f7613e831297b7 0xf3a588cb110b91 0x2e3c14a4bdf91fe 0x2e3e17a8346852b) (w 0xc525f0c2ef0685 0x147c54b4be3850a 0x21342844a9784b6 0x173c2db484d8bda))) (q (q (w 0x2841894be584fa 0x1b1c2704be7862e 0x9dc30385c897d3 0x19ee148867b0dea) (w 0xf841e683b30b15 0x1b6437586df0d5e 0xf3646884a28767 0x1bd64dc8b4d1385)) (q (w 0x8fa4dcc953089d 0x19dc1204b4d8c82 0x3940a281848cef 0x22fe45f833a97d7) (w 0x12a4252842716c5 0x16d414e828696c7 0x8c40e04bed8b7a 0x2fc608a81b697df)))) (q (q (q (w 0x16f247dc0e511f5 0xa742de4bf3881a 0x25125fac40d0b6a 0xa1c2de4bf78446) (w 0x22fa5fcc40d17ea 0x2a4c27c48bf8592 0x2fee072817e9527 0xd4a5fec8990559)) (q (w 0x7cc4d04bff86c6 0x268658e81e3037a 0x72e0e581c71289 0x8f41568205137d) (w 0x19863308630937f 0x2a22600c29d0c45 0x19bc11e4a8984b6 0x300e13383408cdf))) (q (q (w 0x30161c7838508a1 0x301e34688b9054d 0x265a604c54d14e1 0x265e229844f0046) (w 0xe8425283c70aa5 0x303612d894c9817 0x1c6a607c8af06a5 0x27c0c24c118642)) (q (w 0x13242524c13828a 0x109c2524c15826e 0xe9c60bca73082a 0x1400480f69833) (w 0x307611a856e9837 0xaec15b80e91505 0x30862138414983f 0xf32611c1c90fbd)))))) (q (q (q (q (q (w 0x2ac61a784c11562 0xdca612c56b0c4d 0xe0c1b94c27870a 0x30ae2b086229853) (w 0x188c2a289750c49 0xd4c1c785f910e6 0x16dc2da80a51856 0x7024bacbd30b96)) (q (w 0x17ec4f9829916de 0x25d62e585b712ea 0x1c7c615c06f0e29 0x1ecc1968c0c985b) (w 0x1c7a606c7e90eb2 0xaa617c59107ca 0x123423c80f506da 0x1bac61787231863))) (q (q (w 0x1fc405823f106e 0x297c28e85b7014a 0x14c41018717185a 0x1f5a619c5b5071e) (w 0xab40668c35933e 0x72412186711132 0x30cc3c987770fda 0x16dc1368717185a)) (q (w 0x14241ad8c349867 0x8f261ac6710db6 0x1fb40e48c351236 0x30d63e487930f72) (w 0x35c25284bb0921 0x30de1c7835301d6 0x129425d84c71819 0x8fc41b86eb185e)))) (q (q (q (w 0xd4c28e8c351016 0x61c0c28063071e 0x1c5c5e98c3702fe 0xd041d0857d1866) (w 0x85c10c8311146e 0xd4c2fa8975040a 0x6f414381fd17a6 0x16d4052838f0a62)) (q (w 0xf945c94a378b6e 0x3036611878c9727 0x2f7e1f28bdf09c9 0x2f4c1c78c0b06a5) (w 0x96c06688809817 0x1d643d987d1065a 0x1f8c3b8878d0fd2 0x96c066891e9847))) (q (q (w 0x1f143d787c10392 0x30be5c9876d0f12 0x1f5c619c35b1219 0x1f243bb87ed0e8a) (w 0x30de066843c986b 0x30dc3d88a890e79 0x193432586b90d1a 0x72445f4c3982e6)) (q (w 0x1dcc39980c104b6 0x30e661c876f0ed6 0x1d9c3c78c330e69 0x30d461c87890f16) (w 0x1234618cc3100c6 0x5040058717036a 0x103424c8ae50296 0x6f4143845507fa))))) (q (q (q (q (w 0x15fc2db85b5014a 0x1ca261ac1230afa 0x1c5c6168c23185e 0x5042a984f10aaa) (w 0x25d41d084990296 0x30d42be857f08aa 0x2940de82870682 0x28dc60585f50b6e)) (q (w 0x14c452f820303fa 0xe3c2da8bd306a6 0x30be2da840d0a3a 0x1dcc3b6898f0ee1) (w 0x1ca438e88650ede 0x52c2a984f10aaa 0x61c1d0840d0932 0x147422a83fd185e))) (q (q (w 0xa1c60583410afa 0x7f42db80a5037a 0xd4c51b85f50a62 0x263e2da8bd3071e) (w 0x28de1d084bb0949 0x70417b81ff1861 0x61c00585530aca 0x2b9409183110296)) (q (w 0x26941d08a3709e2 0x15fc49b87170906 0xff4244857d091a 0x17e4439829908aa) (w 0x10342db80a5131e 0x84c2a94c0b8b6a 0x124417d81c10aca 0xd4c14c834d0742)))) (q (q (q (w 0x1c622b2c0a510e6 0x18c01580b70552 0x1aec34386ad07a6 0x11541ad843b0d7e) (w 0x6043b74c2f857e 0x1394031806f030e 0x1a14356888f079e 0x7241f282a70d06)) (q (w 0x1e2c3c187d70fa2 0x1e0e15f8455185e 0x30be0608a211569 0x1f4c3ef878f0e82) (w 0xa9c4608ab49863 0x1e243e0873b0392 0x30c43c187c30f02 0xe94005857f126e))) (q (q (w 0x9b41cb849d0752 0x1e0605282bf07fa 0x15f43e18c2f0e75 0x1c5a3c1c7890f82) (w 0x12c435249379302 0x1e641f2880d164e 0x1b1c49b87930f1a 0x1aec35b86870d5a)) (q (w 0x11541ad843b0d7e 0x12940a5876e9303 0x137427284ab0322 0x24dc1f28685111e) (w 0x1cf43c587d70fa2 0x15f461887831302 0x123c1c887810afe 0x302c2b283750706))))))) (q (q (q (q (q (q (w 0x25d42cf8537081a 0x2f4c22a83fd04da 0x263c2fc8873057e 0x1e062db85b5014a) (w 0x1d5249bc9270b19 0x26063ce876d0252 0x1e9c3bb81290ebd 0x2ad625a84e0931f)) (q (w 0x154c0de8311050d 0xe841e1853116c6 0x2942b283f30bf2 0x6fc10d45658712) (w 0x154c0288311050e 0x120c42b83c3094a 0x294206856509ce 0x15f45e985b70b6a))) (q (q (w 0x86e2bd87810afe 0x86a2b2c0bd1231 0x219438e421b8ae6 0x1e4c5bd87d68f03) (w 0x1a4432589270b1a 0x281a605c33b0d1a 0x10342da4c2f819a 0x30e61f283ce986b)) (q (w 0x704109849d062d 0x30ee05288730532 0x30f63c98c2f0eed 0xf9461fc25b0f5d) (w 0x1d32620c58b0b1a 0x5cc3be876b1412 0x310437986950ca6 0x6643a64c41987a)))) (q (q (q (w 0x302a621c7810ed6 0x1f5c3d8876f04b6 0x308a605cc431882 0x302e60587710f02) (w 0x1e343e88c2f0ee1 0x30f661e87d69847 0x5cc1e8835b0edd 0x1bcc37586530e1e)) (q (w 0x308c61e83e51456 0xd1461881870f06 0x1c5c15f8c0b05f2 0x5042768717185a) (w 0xc5c09184990296 0x30ec2a98555046a 0x15ec4e1838b186a 0x84c2b9857f0afa))) (q (q (w 0x21cc14c851d0382 0x86c2fd89f30bee 0x2941fe826d12ea 0x1aaa10dc5b70b6a) (w 0xd6c540863b8c76 0x1ebc037876a8f07 0x308e03b81829817 0x51446f4c3181ae)) (q (w 0x259603889649877 0x702446c88d0301 0x23b418b4c3d841e 0x31060a3831691db) (w 0x310e31184330bb9 0x31162db8a1d10d9 0x311e06881430309 0x2b2e56581150305))))) (q (q (q (q (w 0x12a2624c6fd0bd5 0xd6c3d84c4b814a 0x310c59a4c4d8f6a 0x1b642834c438ac6) (w 0x314647f84e4989f 0x4624c1c9830bb9 0x15e42b74c53805e 0x1894311821d078e)) (q (w 0x15e410e4c5590ea 0x10cc31382310ade 0xaf262bcc5506a2 0xf240304c598142) (w 0xf2614c831280c3 0x1e822edc9830bb5 0x364565498391e6 0x316e10787169597))) (q (q (w 0x14ca62ec2dd0381 0x17cc2da4533980a 0x160c4cc4c05889e 0x31860988bfa98bf) (w 0x2fea631c4111331 0x1dc0c24bfb8286 0x2faa633c0eb18cb 0x319c005840f00f6)) (q (w 0x1ee10b82150296 0x6125f5c14b062d 0xa2418a4c698046 0x2bae5418aea98d7) (w 0x31aa634c0eb18d1 0xb8c62e4c6b927a 0x1cbc2e0872a98bb 0x31b611886268b83)))) (q (q (q (w 0x604637c04d062d 0x15d427e4c71828e 0x2f4c5334c738ae6 0x604421831498eb) (w 0x31de0fc893e9087 0x1e2263cc5cb0c45 0xd6c3c74c7b86b6 0x210e638884298fb)) (q (w 0xb408f8949022d 0xf1c2b7494981ae 0x1894311821718e3 0x32060fd811698ff) (w 0x24ca641c8f30301 0x18924b5c00912d6 0x3c2638c62318e2 0x189a642c44f1476))) (q (q (w 0xe3c52f4c8791a2 0x17fa644c5f90bf6 0x177c217834f14be 0xd341fc4c8b9912) (w 0xf9427143f787ee 0x323628f858c87f3 0x542647c55f0c4d 0x175c3114c9180a6)) (q (w 0x325617b83409927 0x189264bc3ef09d9 0x157c3114c999156 0x32760ad81b29937) (w 0x14d264fc1410945 0x17d41008535871e 0x17d61d4800a8403 0x189a650c8970481)))))) (q (q (q (q (q (w 0x149c1a94ca38956 0x1da4303877c994b 0x11742ff877a994f 0x16042984ca988aa) (w 0x118c39b4cab8aee 0x118c39a4cad8f56 0xb9c2ff4caf8f2e 0x1174231873e9963)) (q (w 0x1d2422f87e69967 0x11b439e4cb39966 0x31645ce47d18fa2 0x2941454c5981c6) (w 0x32de14e85b1196b 0x1f6a53bc34f14ed 0x1f023e8ccb30fa2 0x28f265cc73b08be))) (q (q (w 0xd0265dc44b070a 0x2741454cbd84c2 0x70265fc2bb056e 0x285c44a41d383a6) (w 0xe142ff4895869a 0x8545414cc18896 0x128a661c315062e 0x185c2c74cc58956)) (q (w 0x1c3c36386eb09ba 0x332630b84dc998f 0xe6c106866d0d4d 0x190411f86070086) (w 0x15642ad8cc90da2 0x19e41cd45598b1e 0x2c9c26e80430962 0x1bc4320888f047e)))) (q (q (q (w 0xf441ab85590de6 0x10e1f28cc7079e 0x1c522acc2f90685 0x85c1f8455b90ca) (w 0x1e4c1f287888cdb 0x1bc625f887a8cf3 0x482432c9af09e5 0x1bc3c44b27815a)) (q (w 0x33261f284e4998f 0x166a4d2c4771349 0x156c38e459b846a 0x332e0d48be08ab7) (w 0x19ea2acc1a90ab1 0x6fc621467b8b4a 0x330623e8cc0999b 0x2ef258fc007163d))) (q (q (w 0x6f44a44bbd8332 0x25ae0a2896a9293 0x2025c6c4c11719 0x3e203fc07f000a) (w 0x317a040c0f5000e 0x131459d40f58b0a 0x2526003894881f3 0x15ba530c19b14c1)) (q (w 0x24ac1a04c5f8462 0x1fa40c68764999f 0x264650e899099a3 0x542563c01f158d) (w 0xd02669c005000e 0x120c5454cd585ba 0x33661ad850899af 0x336e145800703c5))))) (q (q (q (q (w 0x33763e7835b0fe5 0x2e7266fc01f0575 0x2bfc5ce4ce18262 0x25940c14aff81c6) (w 0x5fc5a2818299c7 0x13c44d484f2968b 0x69c3914ce593ae 0xd3c1a88a0c99cf)) (q (w 0x33a606c817e941b 0x1492675c19f0685 0x147c40145258dca 0x10a422746e58fde) (w 0x33be04d80f099db 0x2c62678c1390015 0x26c18a4cf384ce 0x33de374831499eb))) (q (q (w 0x189a67cc1bf1246 0x282c1a04cfb897a 0x33fe134897899fb 0x3112680c0e10571) (w 0x76427e4d038502 0x176c5314d059322 0x7c45874d078ad2 0x17c11b4d0996ce)) (q (w 0x93c157831280bf 0x343649181c09a17 0xd02687c4290bbd 0x1a22122c923048a) (w 0x98c1a046598cb2 0x32bc3c542f785ee 0x1bd621986f48d13 0xc52657c51f0bd1)))) (q (q (q (w 0x28ea625c14d1896 0x49431b4d11881a 0x5042524d13824e 0x345e49385909a2b) (w 0xc4a68cc3a914e5 0x8b462e4d1b8502 0x2c3c01282b89a3b 0x2d4c15c4d1f8502)) (q (w 0x702690c02503ae 0xa842db4d2391ce 0x176e2ed86229a4b 0x349e34584990c49) (w 0x113c22983831351 0x84c68d8ccc9a53 0x176c5cc85dc9a57 0x34b61508b9998e2))) (q (q (w 0x17ea697cb5d0add 0xd0a698c5d5085a 0x6cc1a14d33993a 0x337e0108cde9a6b) (w 0x34de1c583890bfd 0x34e623c848d01e5 0x34ee14082790bbd 0x176a69eccdf0015)) (q (w 0xae269fcb99046a 0xff46624d4181ce 0xae45aa82ba998b 0x350e28f850696ab) (w 0x14b45dacbb51961 0x351e07782ba9a8b 0x2326a4c35b0ed9 0x2ecc2ff408d86b6))))))))) (q (q (q (q (q (q (q (q (w 0x6bc1a34d4b8bf2 0x118c060862c9a9b 0x10a451d462d85a2 0x8725d9cbb30bbe) (w 0x353e11885830a8a 0x35460288055133d 0x1e226a9c6ff0b71 0xd026aac7c50392)) (q (w 0x20741204d5784d2 0x35660e48724903b 0x18243d44d5b8e32 0x17e26aec7270c1a) (w 0x2d2c1a086230b32 0x16661a082671aae 0x18025a5c5cb0bf1 0x183438d4d57890e))) (q (q (w 0x35861ad869e9abf 0x32625d4cba90b31 0x13ca2f8c5f10a56 0x16722cbc33d0b2e) (w 0x189c2cb834509d6 0x16642f886230be6 0x175430f8c968b2f 0x165c2b384830bee)) (q (w 0x16622b3c5990be2 0xbe40d94597944a 0x165c2cc881b0ace 0x29449945678992) (w 0x52c108831518d6 0x15cc2bb856717d6 0x165c63c859905ce 0x18243d245679752)))) (q (q (q (w 0x182c3f745978c16 0x33405e873c8be3 0x32662b98d5c8e7b 0x159e2b38ba918f2) (w 0x189a4e0c1c91381 0x1c422b3cba90ace 0x2fc3cf4ba9832e 0x1e2a6b1c7370ed2)) (q (w 0x1cf639e8735017e 0x247a3c5c1910e45 0x225c1e74d658392 0x7243f84897847e) (w 0x34a42514d678f2e 0x20d26b4c40d13fe 0x20d26b5c385071e 0x32ea6b6c3810712))) (q (q (w 0x143c04e800b074e 0x27ac68888350b72 0x35ac1a98b830866 0x128c4ff8d69133e) (w 0x1bc4234d6f881a 0x1bc1e94d7187f2 0xaaa6bac35b1ae7 0xec5fb4d77819a)) (q (w 0x141a6bcc241047a 0x27422d0c5e90b42 0x17a443585070b7e 0x274641888990db6) (w 0x346a6bdc27d15ad 0x1b742834d7d8426 0x35fe00f817e8dbb 0xab26c0c25b0671))))) (q (q (q (q (w 0xb9c15b4d8384e6 0x2ebe2948bae9b0b 0x247a6c3c06f0f85 0x19f437b4d8980de) (w 0x262c40587b88cfb 0x2d4c12282b69b17 0xd0465e82630382 0x363e1088d1a9b1b)) (q (w 0x16e2596c2f31659 0x25bc5444d918502 0x2742274d938592 0x365e21784929b2b) (w 0x36664e4854f0439 0x22126cdc35b07a1 0x6fc4db4885834a 0x36760d38180936f))) (q (q (w 0xcaa6cfc4ad0d39 0x210c0bf4327864e 0x210e5bc86f68657 0x1a826d0c03b0419) (w 0x902256c4b1095a 0x367a6d0c23d1b42 0x27b41a94d9f8962 0x7be0f7852493db)) (q (w 0x8f411f801103a1 0x4e609c83148a4b 0x149246fc13111bd 0x2a292c6310cba) (w 0x864472465d95ee 0x15761dc855c95ef 0x28fe2718123147d 0x17ea32fc65f0015)))) (q (q (q (w 0x4a43ab4da3891a 0x12fc0d6887a9b4b 0xd4425d8b6a9b4f 0x173c17885fa96d7) (w 0x36ae1f58a169b53 0x57a019c3930065 0xf0c50b43938466 0x36be1f684ec9b5b)) (q (w 0x18926d8c60d0fa9 0xbbc4824db38b96 0x2e3e0d18b8e920b 0xd0a41dc3e51075) (w 0x9642e14db585e2 0x36de24184f28b87 0x133626684d107da 0x13c427984d10905))) (q (q (w 0x36e600f807c89a3 0x90227dc4fb12e9 0x19431a4dbb84a2 0x1cf43b74dbd80d2) (w 0x13bc6d686269b7f 0x368a6d6c4bd09e2 0x140428d4dc185f2 0x218411f4dc38af6)) (q (w 0x371e62282b89b8b 0x322e644829d1915 0x2a6e4c2a10c45 0xe3c52d4dcb81a6) (w 0x17ea52dc8e31696 0x2ccc2eb8531071e 0x373e13d8ad69b9b 0x17a42f6841f0b91)))))) (q (q (q (q (q (w 0x374650b84ec883f 0x32325acc28316b1 0x2bea362c51f0d8a 0xcda6e9c5d50a86) (w 0xb2c3a74dd58596 0x1c2638482769baf 0x2bd2423c84709c9 0x8b418b4af5842a)) (q (w 0x376e301872a9bb3 0xe0018649025d 0xedc30e86030b8d 0x2f3431c869d0dee) (w 0x4be12982c70582 0x5d42e3c8610485 0x192611883168c3b 0x1fea34ec219062d))) (q (q (w 0x85c38b46f78c12 0x23e047870890c3 0x2fa2384c0cd0e31 0x288c5244be988aa) (w 0x19641974a23819a 0x19661608bcc865f 0x255a5e6c32d0ea9 0x16cc10d4ddd86b6)) (q (w 0x14bc2ff45b38b62 0x284a6f0c3531bbf 0xd5e1ab845b07c6 0x1cb26f1ca490e31) (w 0xf943944de588ba 0x37641a04de78e3e 0x37a646d87169bb3 0x1c9a6f5c6050fc1)))) (q (q (q (w 0x9f43954ded8c0a 0x19fe33f82a89bdf 0x34ea6f8c6050f31 0x3044b84df38866) (w 0xe3c2484df58592 0x10b62fd85f9085a 0x1c646fbc2c90e21 0x331e66387669bf3)) (q (w 0x2efe4a78bbf0e69 0x264e4a789930e71 0x1cca6fdc0c10e21 0x37f621b873d0182) (w 0x2fc6ffc06f02e9 0x380e471872a9c03 0x1b1a5abc5cb16ad 0x25dc2704c4f989e))) (q (q (w 0xa4404749778bd6 0x16fc2558c489c0b 0x18243e54e078c4e 0x33dc1894e098f8e) (w 0x382e165871899ef 0x152c10e4e0d8e5a 0x1a2c32484a700aa 0x50431283150c4e)) (q (w 0x1ad2324cbd10992 0xd4a35ac0550a96 0x96c5204e0f969e 0x1fbc30487ea9483) (w 0x1de430487749c23 0x290436683f89c27 0xfe43668a2a9c2b 0x385e0b987149457))))) (q (q (q (q (w 0x38663af832d1001 0x386e1fc889110bd 0x138a70ec6030fb1 0x2cd40e04e1f8956) (w 0x1c6c303872e9c43 0x207640e85089c47 0x32860e48ca11b35 0x1c4a712cdb30e55)) (q (w 0x76465f4e27863e 0x38ae30387ce9c53 0xcec0e182bf0575 0x22f46bb4e2d8482) (w 0x38c60c9833b1c5f 0x184e30d86131175 0x291a30dcd1f0015 0x217c70c4e3396a6))) (q (q (w 0x376c3974e35866e 0x200430387a69bb7 0x38e6715879c9c6f 0x38ee1a9852b0bfd) (w 0xaea71ec6070e35 0x1bc71541f583ea 0x38fe2bd87c49c57 0x2f6232cc659066d)) (q (w 0x9fc09c4e41911e 0xa3c04741398016 0x25064a082ac9c87 0x1c5a69dcd3b0bf5) (w 0x6643894e45985a 0x39260a18a8e9c8f 0x13f2725c0dd1b95 0x173c2fd4a8f951e)))) (q (q (q (w 0x1adc0464e4d85e6 0x72466c4e4f8e1e 0x200430287f499b3 0xb2c22e85ec9ca3) (w 0x196e32d8bc89ca7 0x1f325e4cdd70ec5 0x189a6ebc7890596 0x6643aa4e558992)) (q (w 0x393c20c843a9caf 0x20342c886eb0d6e 0xd6c22e83e50a3e 0x7d60fa811e901b) (w 0xab26f0cb6d1bc1 0x173c2fc4e5984da 0x396672c83128b9f 0x17e21ffc3ff0d31))) (q (q (w 0x6343a946998b5e 0x1db46cd87729cb7 0x397e5bd87149cbb 0x1f52383c7071731) (w 0x1f92730c7d90c12 0x1c82731c7e10c12 0x180c37b4e65819a 0x1fdc30288048def)) (q (w 0x4a40b946f78dee 0x1c9a733c18d0fef 0x29ec1a24e698c12 0x1d740378e6694f7) (w 0x399e3d287c70eea 0x1f1a6afcd5f0e4d 0x1fe2735c79d0c1a 0x1da2736c7ab0c1a))))))) (q (q (q (q (q (q (w 0x1c4a737c7750c1a 0x6fc6384e71831a 0x5cc72e876e9ce7 0x1b4436386530e1e) (w 0x385e3298e169cbb 0x1cbc30286070f49 0x39d630687268f4b 0x39de30686050f59)) (q (w 0x1e42668ccd10ef9 0x1c5273cc7850c1a 0x155c3c84e7b9ce2 0x18143be4e7d8e5e) (w 0x2b9c6804e7f8eea 0x1bc3b44ae781c2 0x12d46b84e818f3a 0x1f5c3ee87570f82))) (q (q (w 0x3843b780b701c2 0x3a0e22e87cc8eaf 0x13923bcc60b0ef1 0x63450d4e839d06) (w 0x182c30388049437 0x1eb430187a8900b 0x4a438947a9900a 0x1e7a742c71b100b)) (q (w 0x7c41a04da59b4a 0x31c2744c2bb1d0f 0xaea745c1bf0ba6 0x181c3cf4e8d8216) (w 0x10b43124e8f8fba 0x1d140cd87b89d23 0x64c0c887389d27 0x64c0cd87329d2b)))) (q (q (q (w 0x3a660c887109d2f 0x6360c8818d0e61 0x26d274dc60d0f39 0x3a7670089b587ca) (w 0x1e9a74fc60d0e6d 0x147c71f4ea18c1a 0x1b1c4f784af052a 0xfa41f3860b1062)) (q (w 0x286c514864d0c96 0x1d543e689810f8e 0x286e05f8e9d0f3a 0x1bc1f281291431) (w 0x1cc43a2873b0e6e 0x38fe1ad87ec9433 0x3a8e0378e9d121a 0xf94752ce5d09c9))) (q (q (w 0x3a6c50d4ea780de 0x11b43e64a1b8f92 0x8ec2844e9b8e76 0x3aae23687aa9d53) (w 0x201a5d4cba90e25 0x1cda756c74b08da 0x12d43b14eab9d56 0x1d5425a87ce8ec7)) (q (w 0x3a6674c87149d5f 0x3ac63a5845f0fb9 0x90a3b1c763100d 0x2c3c5da4eb3861e) (w 0xb8c0de81f103fa 0x3a6c1f288269d6b 0x3ade26d84e109c6 0x1d02377c2e30ddd))))) (q (q (q (q (w 0x79c0e84eb988be 0x59421a80b283a3 0x2dc6b84ebb82be 0x295652a81c09d7b) (w 0x2434400857519b9 0x6443e7806f1d3a 0x39dc2be87fa9d7f 0x1fee71e877d1d7e)) (q (w 0x39de6168de7108d 0x6443e58e9d0ff9 0x166473b4ec188be 0x238c1c78caa8b33) (w 0x14bc2484cab9696 0x3b0e5a588e317a6 0x2d9c473851714a9 0x29561738281161e))) (q (q (w 0x3cc762c09b1549 0x3b1e1408d1f0572 0x36ca764c45f0ff5 0x1e9a765c5cb085a) (w 0x3b36305879d1d3a 0x117c0c885991d91 0x1fea2ccc2e7017e 0x1664173845f1956)) (q (w 0x32ae2be8d5c8ff7 0x1fd22ccc5990ff6 0x15d473b47fb9d42 0x3a8605f845f0322) (w 0x39dc767cc030381 0x8e47508a4704f6 0x3b4605f845f0322 0x189c4de84ab0df9)))) (q (q (q (w 0x70453185690b7e 0x1bf622f85731cda 0x3a8e22f81911d45 0x3a8c50d84c91c41) (w 0xb7475086fd0b0e 0x64411c8ed1057e 0x3b24308859908be 0x8d472a81b28dfb)) (q (w 0x2a8a50dc3430682 0x1c1437d86530d6e 0x2fc31285bf137a 0x263c28f89209547) (w 0x194c4188a010bda 0x132427086d10d92 0x286c15f8aa30956 0x3f426d8e6d0382))) (q (q (w 0x13f46e7845f0322 0x1bf42be85770b02 0x341a2ccc5991d92 0x15cc73b46fd837e) (w 0x2fc22f81911aba 0x16662cc8cab0b32 0x15d45b38c731a05 0xb746be81c0931f)) (q (w 0x2a8e11c857b16ce 0x2a8c3e38e9d1ca1 0x117c0c88ebf0c0a 0x274a551c239131e) (w 0x160427e4d07803e 0x15f467c8e219322 0x166452a82811546 0x180c7604aa38472)))))) (q (q (q (q (q (w 0x1fbc0378c329d3b 0x3a742ba86030f96 0x30ce22f81911d7e 0x30cc74ec57d0ded) (w 0x31b2551caa31867 0x280c2708d990956 0x2aa432583fd0d8e 0xc5409180511402)) (q (w 0x117c0c882811a36 0x50416e8d3498db 0x1bf45a983150382 0x64473b4d358ace) (w 0x31b469a80bf08be 0x136c07e85991546 0x2c6450d826a9d43 0x286c7194ea385ce))) (q (q (w 0x3b465e881b29d7f 0x34fc2b58c5f068a 0x3afc16e85db1732 0x3f469a857d1d46) (w 0x8e4750858109b6 0x16662cc8aa318da 0xb7467c8d33191d 0x1bf45a983150382)) (q (w 0x104c0794aa38ace 0x294415c85bd03ae 0x18343f5441385c6 0x24341ad8d338f46) (w 0x15cc2ba8e6b00de 0x2fc22f81911cee 0x132469786269a6b 0xd0c6388cb70366)))) (q (q (q (w 0x13f42098ea18376 0x34d42be85810aee 0xb8c21b80fd09b6 0x3b02209cec90b32) (w 0x6446ae85731d9a 0x104e2098cab08be 0xb8c21b80fd1d8d 0x30ce61984130b32)) (q (w 0x327c18a8ab11755 0x2eae0d981410992 0x104c6198c6d0686 0x136c21b859905c6) (w 0x9ec767441381fa 0x127a2ccc575148e 0x136c2548c33993a 0x2c0778a6898db))) (q (q (w 0x10341a18c6d0752 0x15ec52382830e42 0x114c014899894d3 0x211475b4c6d8576) (w 0x127c09184ab02e2 0x327628b85bc908b 0x143434c4d359b0a 0x32c428888348d33)) (q (w 0x146628c84529d47 0x111c28d4ebf8576 0x30d475185ef0566 0x34d62068d350d32) (w 0x12a264ecc9d056d 0x115473b4845908a 0xd8c28a89ec9d47 0xe8c0298ea3106a))))) (q (q (q (q (w 0x34d464e8a83108a 0x27b63618ebf016e 0x8e42c38e8f081a 0x5c40378980993b) (w 0x10cc24f4ea382ea 0x31142dc854d10da 0x2f4c2a6849e9d83 0x334c1b284950986)) (q (w 0x35a4229844f1332 0x10342bd8ec10562 0xd442198a049d83 0x29a464e443390da) (w 0x3f40c884130b32 0x136c76045998472 0x29c424a486d85ce 0x113c005836300a6))) (q (q (w 0xac43618d6908a6 0x16d42dc84fd0506 0x3a3c206886d0866 0x3f426d859905ce) (w 0x397427145998826 0x12a424f81230956 0x21b620987208d87 0xdc43258be91069)) (q (w 0x48c2558cc102e2 0x17d44cf849f108a 0x31b405b80ef01ce 0xb8c534c40d0af6) (w 0x8e44f6858694e3 0x21b4538840d05c6 0x64407e859919fe 0x1034619899e8b33)))) (q (q (q (w 0xd0c6608b8b135a 0xf5c24f486d881a 0x10345e989eb106a 0x299c173886c87af) (w 0x10342c084fd07ae 0x166439084db0afa 0x14c21ebc41301fa 0xb9c54585f908fa)) (q (w 0x32c4288844a8b33 0xe4e19e839290db 0x31b40fb8cb70bf1 0x29424d6c2b90576) (w 0x3b1a4f6c1bd1a0a 0x15f42bd8b6714e2 0x29c66be8c5d0ae6 0x1f043eb87d11991))) (q (q (w 0x2c32580ef0d8e 0xc54091809b02e2 0x29544c781c11b1e 0x29c467c84db016e) (w 0x145c27e498f8502 0xae44e982e71a06 0x38844c74a8b8502 0x29c467c8a8b14aa)) (q (w 0x1034763498f8502 0x29440ec84fd1406 0xa04538898f05c6 0x64407e823907ae) (w 0x15cc2cc43d78826 0x180c39745998af6 0x295670e87dc931f 0x29c63d58607100d)))))))) (q (q (q (q (q (q (q (w 0x2e2e40086030ff9 0x1f3a5f4c06f17bd 0x1ea2619c7cb0c06 0xa44d04c9d87ae) (w 0x38a2682c6f9163a 0x33cc7194e1d837a 0x15cc37b4e2185ce 0x211a747c3d71c53)) (q (w 0x1f04423c06f07ca 0x9e467c4ec18fae 0x3b3605b8e769d93 0xd02769ce8f0322) (w 0x139436886411b76 0xaec0e18c2d1bce 0x2bcc100851a9b77 0xabc108800b06d6))) (q (q (w 0x80618a831704fe 0x1b4432981730246 0x14046168de709ca 0x36ec16e81c114aa) (w 0xf5c64e857b1da6 0x160474781910826 0x161c0918b06855f 0x1394368865302e6)) (q (w 0x7045c5806f07ca 0x6446dd82dd1866 0x3a3c1578c9d07ae 0x2caa157ced30472) (w 0x2ed4298834f071e 0x2bce1738a4704f2 0xabe1eb8e9d055d 0x2cae17181bd1a89)))) (q (q (q (w 0x30ce05b85811ced 0xb8c7448cff1d99 0xf5c74e8191055e 0x351630187dc855f) (w 0x177c214886d0e41 0xb9c2fd82391d92 0x12922efc4550af6 0x193c44e86ad15d2)) (q (w 0x35c40ba84ab0ec6 0x229a436c3e500de 0x3adc25a8003006e 0x1c3c32986c702e6) (w 0x11441aa83d10d62 0x2dc05c80bb089e 0x2c9403783e510da 0x3ab43e887ff1d36))) (q (q (w 0x64407e84db0bbe 0x115464e830307ae 0x3a3c20982af08da 0xd9e1b384508007) (w 0x200a001c5810005 0x2bcc2efcead0c06 0x3f411c8e8f0006 0xabc2368c9d07ae)) (q (w 0x21b675a83408007 0x11b400185df05c6 0x3f41eb8c9d055e 0xabe6d8879e8007) (w 0x3b3c15883d797e6 0x177e6398dcf0ae6 0x99c2ce886f190d 0x70429988a78ad2))))) (q (q (q (q (w 0x298a574c5670fb6 0x70415f85691c0e 0x229c0e04c9d9d9e 0x159c2998c731b9e) (w 0x327457445338aea 0x31cc6e785750bbe 0x229e2068c6c8bbf 0x189a2efccff0bbd)) (q (w 0x8742b48ae98932 0x280c189831500a2 0x8e463985df0502 0x159c39645df8ae6) (w 0xc2ef8c98993b 0x2a8a6d8c1910826 0x8e42ef8db119fe 0x104c0c880fd09b6))) (q (q (w 0x11b464e45df8006 0xaea2efc0030bbe 0x2d2c2898ecb1a6a 0x9ec50d81c09547) (w 0x30cc15d81d90572 0x74411f4d3589b6 0x18d432086650486 0x2fa427283990da2)) (q (w 0x2ec104806f07ca 0x1e7c3ea87c10172 0x2ee0c887d71d82 0xe0c28a8ad50929) (w 0x10340e8c44f08a6 0x2ec26d82e70413 0x15ec2c08d351866 0x64407e82a50a06)))) (q (q (q (w 0x2ee00185df0826 0x7021ccca690b0d 0x15f45f98a1b1d42 0x29a65d88c708fab) (w 0x13f46e787d5055d 0x1f5626d8ecd0afa 0x10345f9854d1089 0x30ce2a086269763)) (q (w 0x8e42c38bb11d81 0x2ec605b819101fa 0x2ec42be84fd07ad 0x3f43ea82e70562) (w 0xc2ef84130322 0x3a1c0e043d78176 0x9ec15d84db1436 0x27e43d34bb18572))) (q (q (w 0xc07e8bb093f3 0xe0c24a4bb187ae 0x322269ac44f08a6 0x20ec3ed4db18b96) (w 0x381e3e987d70f82 0x7041c188d11669 0xe0e206844f08a6 0xb741eb82390b0e)) (q (w 0xb9c703800305c6 0x177c05d8bb1057e 0x34d2703c1910826 0x3a3e56a8e89881a) (w 0x381c2be84fd055e 0x2ec1eb8bb105ce 0xc20980fd09b6 0x136c5518e6c8177)))))) (q (q (q (q (q (w 0xb9c73643d78af6 0x3f42bd83d71763 0xe643e843d788da 0x136c11c88e30733) (w 0x158c6514e0788aa 0x209c74d81c11ae2 0x381c16e82e705c6 0x2dc26d82390b0e)) (q (w 0xadc7438a469947 0x11544718e6c9c0f 0x328c2be8bb10afa 0x238c45387d09763) (w 0x1f42651c45509b6 0xb7417382e30706 0x136c11c85871946 0x1154471872c8707))) (q (q (w 0xb9c4f387d09947 0x11b41eb8bb11946 0x3f426d80bb08aa 0x2ee2ef80030322) (w 0x35721ebc60b0f3d 0x2ec6ae4bb18af6 0x10a45024ca38af6 0x189431385dd0ad6)) (q (w 0xf5e1eb87d88853 0x291c2cc829d0515 0x3b344d68c6d0df2 0x166611c85870472) (w 0x1b924d6c9730515 0x9042c68e810c16 0x1b2c4fc8641124e 0x94427085550da2)))) (q (q (q (w 0x26b466a84ab0c46 0x70c37c8cb70516 0x3b3415c82bb18da 0x35722ccc5990472) (w 0xb9c17181c11886 0x1b961eb859905ba 0x78c52380070515 0x17ec2eb8cbf03ee)) (q (w 0x182c40149ad9962 0xb9c4d648039d56 0x1b9422a846d1006 0x104c0c880fd0472) (w 0x328c05d85df0006 0x25b467685dc8dcb 0x2ec65586e49007 0x2c37f8d348177))) (q (q (w 0x1bc4e987c103be 0x194c0b88173016e 0x31e425584e10da2 0x15ec6a78c570c4e) (w 0xc54028812309b6 0x186a372cd1b0502 0x280c0e086f905c6 0x161c6be854f1b9e)) (q (w 0x346c140831500a2 0x2e1c592800a8c37 0x1b9463c84550fa2 0x136c11c861b1a9e) (w 0xc54028819101fa 0x2ba2372cd1b0502 0x87450186f98462 0x1b942be858109fa))))) (q (q (q (q (w 0xa0468d831500a2 0x2ec2ef84130472 0x286c5aa46e58006 0x26b626d82e71d9a) (w 0x27e64018d290c49 0xc5c1588d271cc2 0xd042b582310626 0x2ba669f8b990bb6)) (q (w 0x8e42bd8ec9135a 0xc5c0ad8626935b 0x2d4c0d9822d046a 0x32c42898d85164b) (w 0x310e58c8b81175e 0xc5c1588d27089d 0x1f441a082310626 0x310c69f8b990bb6))) (q (q (w 0x15ec76489ad08aa 0x36ea4d6c4db0472 0x315e1738c439d9a 0x161c6668c5d1885) (w 0x310e4d68c570472 0x6cc59a815b160d 0x32c40fe8a4716a6 0x315e1738b191702)) (q (w 0x35c400584ab15c9 0x1f4405b80ef01ce 0x7c45a94ca389b6 0x32de1a082b90576) (w 0x209c6668ca318ba 0x11542c38c571d36 0x136c11c89ad1886 0x177c209819101fa)))) (q (q (q (w 0x209e37280030176 0x2c641738b25148d 0x2b3464f49ad9702 0x6cc658847d088a) (w 0x160426d89ad03fa 0x32da4d6cb191702 0xb9c39089ad1436 0x15f47648ae909b6)) (q (w 0x3f42ef86e50472 0xc41380bb0826 0xb9c55140038e2a 0x104e5958e208177) (w 0x177e6be84fd1a05 0x346c50186f90629 0xc38846e58502 0x9c223836e8df3))) (q (q (w 0x209e2bd87a486df 0x2c624d6c23504d5 0x3a140b94a1b976e 0xa405289a095d3) (w 0x3404228844f0576 0xa40f149a181c2 0x291c66d8cbe964b 0x315e17287109887)) (q (w 0x2b160018ac50e21 0x15cc64fc60d0e85 0x336e30587469947 0x328e0018ca30e6d) (w 0x1f5427e84371d85 0x286429882bb0afa 0x2ec22a838f1912 0x136c5a588e30b96))))))) (q (q (q (q (q (q (w 0xc399818d1c46 0x286205dcca3158a 0x8e42bd857d0732 0x2b14399818d09b6) (w 0x327c05d80031946 0x1cdc66d80030e6e 0x12ac75e40bb8006 0x1cec50c86270706)) (q (w 0x6342bd857d0ac6 0x328c3a28ac50e66 0x2ec16e82e30382 0x1cdc64f8e230006) (w 0xc39b8cdb0006 0x36c47468b288177 0x63617288e314b6 0x63429388d11b65))) (q (q (w 0x1cb40c6c2e51696 0xe0e71180bb193a 0x357a1ccc45d18a1 0x103475f47d58ae6) (w 0x26d250cc2e501c2 0x1fd473387c708ba 0x286438d860d055e 0x2ec562857b0b02)) (q (w 0x3a923fac7d50706 0x26d64c08de7185a 0x1b4472e86411d65 0xaec0e18de709ca) (w 0x26d40378e77016e 0x1f5405d82e5158a 0x249c11449b58fea 0x39740b983f90c9e)))) (q (q (q (w 0x1f043e983e500de 0x11a422e8da50fae 0x2b1430889b508ca 0x14dc3fa87d50706) (w 0x229a114ce230afa 0x366a232c2e501c2 0x1e8c3cf83e50732 0x8a43d3879d1d02)) (q (w 0xe0c05d857d08ca 0x1c6c73a87f50faa 0x189a114cac51ce2 0x8a45d84383935a) (w 0x11961f28d9a8733 0x1ff43f787cb00de 0x1e74740846488d3 0x11a430587a70f46))) (q (q (w 0x194c6168ae888d3 0x1ac423483d68feb 0x8a464e83990fea 0x16621ebce23158a) (w 0xf5c2ccc9a108aa 0x327417282390afa 0x388c1cc80bb0452 0x16621ebc2291aba)) (q (w 0x15cc1cc80bb05ca 0x388c2be82390452 0x4a422e8ea68177 0x1ff43b087d90f96) (w 0x314423445998c16 0x1e743cf83e508ba 0x15f405d85990f4e 0xf5c2b98399158a))))) (q (q (q (q (w 0x39c41148d5d0452 0x348a05dc715158a 0x764140857b1d92 0x363c0e04229961e) (w 0xf5e2bd86f68733 0x2ec37c82e50452 0x2e1400544698472 0x42c65889ed0b33)) (q (w 0x249415c81f7068e 0x2c3c68f8b671a12 0xb9423482390502 0x2bca3b0c0bb0df2) (w 0xb9411c841310da 0x1be43b0872d0176 0x145c4c8476188d2 0x15ec1408b0f1d92))) (q (q (w 0xe661cc800a8f97 0xa042bd89ed19f2 0x2b946108d188fb3 0x117473b47f58dee) (w 0x2dc2be85730eae 0xa045b382b913da 0x11a43b085e30472 0x2ec37c82e5142a)) (q (w 0x1d5e438823e88d3 0xcfa234c4691bb5 0x342473887fd8352 0xb9468f89250fb2) (w 0x178c37c84691bb6 0x11a611c80bb0ec2 0x342428b8ad71a45 0x1d861a08281161e)))) (q (q (q (w 0x189c18b84ab147d 0x26b46f38c2d045a 0x8e42ba858104d6 0x11a41a181870682) (w 0x300c71947d98176 0x26ac69b8c8690db 0x53c37182bb03c6 0xc5c24d84ff0b0e)) (q (w 0x8b431385db04fe 0x2edc13589ad11ce 0x8e43b087d910da 0x2ec23486f90682) (w 0x34fc0858bae8ec3 0x6f41a1857b16aa 0x7c458782690376 0x349c36147d98682))) (q (q (w 0x15f418b8de7185a 0x176c69f85450a86 0xadc070810b1962 0x6f41a18187196e) (w 0x7c458781fd0376 0x1d8413486f90fb2 0x315c23480bb0682 0x32da001c7150006)) (q (w 0xb941a18cb10216 0x11a607688a68177 0x1b0e3a2845f0fad 0x307a37cca1b1769) (w 0x34f23b0c00b03be 0x5246b447d995fe 0x34d46048bd290e3 0x3162453c40d1a22)))))) (q (q (q (q (q (w 0x16720f1c00703c6 0x12441a68d370ae2 0x3614684852d0ca2 0x3641738e2119e6) (w 0x2a2c4c88a1d01da 0x15d42b98ec918e6 0x1cc0c244918502 0x268611c8d8a8ae3)) (q (w 0x1bf24d5c2a51bf9 0x27467a49b58ace 0x286e2b38b2a9433 0x18923fac0090fe9) (w 0x10945064a3f8996 0x2b161428d52941b 0xc5a574c2e71769 0xb2c0974b298936))) (q (q (w 0x2cae0cf89e2825f 0x28fa3fac7f50f51 0xb741224a3f8ba2 0x2d9e3fa800a848b) (w 0x38a25dac04f182d 0x136c0018e230922 0x5e418a44918472 0x2a2a5e9c2810572)) (q (w 0x31746be831502f2 0x2a5e9c28117a6 0x1bda604c5f5182e 0x31460018e2317a6) (w 0x2f4c07480e31811 0x1f2071c0031c46 0x38c0c28cdf0fea 0x8e40018bd30afa)))) (q (q (q (w 0x2c2a071cc511c46 0x24cc20a842706a2 0x388c0a580e29813 0x170441e40e38006) (w 0x31442be8de70e5a 0x68c3e882bf030e 0x12445e980e305ce 0x38e26d80031c46)) (q (w 0x2e7400f8bb50015 0x38c0a5818102fe 0xd1a2e0c0031c46 0x8e42e082291a12) (w 0xd12114c0e31c46 0x20f662e8d1b045a 0x388c07182290b82 0x337c637800a81c7))) (q (q (w 0x21a407682b904fe 0x1e42c342298296 0x13413f82010016 0x3b418b8315152a) (w 0x8e4280820190d2 0x52c58345c18296 0xb8c16e85c10382 0x124471180030452)) (q (w 0x392418a422981c6 0x31741738d8f0bbe 0x8a414089d30572 0xc71180e301da) (w 0x1c1c2a285da81c7 0xc5c18a822d04f2 0x8d4383422981c6 0x32da248cec90bb6))))) (q (q (q (q (w 0x8a40bc84911a56 0x38c1a080030472 0x307c02a84a88453 0x7c40fe85f912b6) (w 0xc546ec81c104fe 0x2edc0a58341062e 0x8e41a082290ace 0x2faa114c00301c6)) (q (w 0xb7417385db17de 0x38c001822905c6 0xb7469581c08453 0xd145c0849105c6) (w 0x38c11c82290686 0x12465db8d3e8453 0x170638d860b0e55 0x2edc66a42298452))) (q (q (w 0x17e61408a108bbf 0x2c1e00182291abe 0x20325dac5eb0e59 0x147c6cd835b1d52) (w 0x1c8439487250e3e 0x1c3c36c872d1bce 0x15cc6f384e50d8e 0x2c1c29b857b0afa)) (q (w 0x61c2cf84db0fa2 0x203600182290346 0x68c40682e71d95 0x38c114800309b6) (w 0x2f4e116821c901b 0x307e3e882e50685 0x702628c2dd0685 0x2ed262bc81b0dde)))) (q (q (q (w 0x16fc26e86c91062 0x9ac59a8b6f0956 0xd0c15f82e3068a 0x15cc60f857d1bce) (w 0x136c071880d160e 0x2a8c52d4b078472 0xb9c2b38347031a 0x136c114880d160e)) (q (w 0x1264694418d81c6 0x18941a083c70402 0x200c24885db0a02 0x35742fc85df01da) (w 0x8e400180e3031a 0x3b427e8e8e8403 0x80426d80030346 0x3b410480e3031a))) (q (q (w 0x80426d80030346 0x32da100c0e3031a 0x17046958209946a 0x8e400180ed0bbe) (w 0x8a6071818d0402 0x124620688a71331 0x8042be857b0452 0x68c0c680ed09b6)) (q (w 0x14cc37e42018006 0x15cc76482090376 0xae465a8c6c8413 0x164c6004229946a) (w 0x8a416e8cd50572 0x3a3c1048577136a 0x15cc0d184db09fa 0x63400180ed0402)))))))))) (q (q (q (q (q (w 0x8042ba823901c6 0x32dc0a58dd88403 0xf64229420981da 0x284052886915d6) (w 0x82414580070012 0x177c07682e70572 0x2a8c6d842298ace 0xb9c2b382bb0452)) (q (w 0x136c11c81a30402 0xc0c680ed01c6 0xd1411a8ac28403 0x8a662885db0686) (w 0x5fc0c1804b0fb1 0x1034563428b81da 0x60c025800b0a67 0x78a2fcc0ed02fe))) (q (q (w 0x8a42fc841103a2 0xa2c17282e301da 0xb8c62881c083a3 0xb9c0e8881b0516) (w 0x38c0c682010516 0xe11c84db0006 0xc39140e399ce 0x7462318710831b)) (q (w 0x1cb2100cd490ee5 0x10cc6c841d183a2 0xc5409189fb07fa 0x264427e85810f96) (w 0x8a63d28ec90502 0xa2e6be8c5d1d8d 0x10ce3d1835b0f39 0x10fc66e86070516)))) (q (q (q (w 0x30b40ba864d0d72 0x8e4114857b0afa 0x1d0c1458d628453 0x2fc3a586050c0e) (w 0x1f666f6872e8f97 0x181c40384630e95 0x8a43ec828b195a 0x6340d787150f96)) (q (w 0x1c840c380e31bb6 0xa2e07187148453 0x2fbc118870712f1 0x2812383c5db062e) (w 0x292c276849f07aa 0x5344f8896d12b6 0x3b2438385db097a 0x3574114818d0472))) (q (q (w 0x13b45b88a768f97 0x12f44f8896d0bba 0x8e42b985df0bbb 0x1f2e0c682290f96) (w 0x1cda401c60b0e35 0x229e3a3880d8c16 0x8744bcc23119f5 0xa0468d831500a2)) (q (w 0x29de7428aa8936b 0x3242551ce9f0e85 0x16f4251849f0506 0x29de2318a769587) (w 0x2c050809b0579 0x334c02984fd0a2e 0xff4251849f1586 0x39b425e8aa314ee))))) (q (q (q (q (w 0x2b1e11c89b50e42 0x12f424f854d1585 0xd6c3e64b0787fa 0x29dc22087f116e3) (w 0x3a8c32686b9160e 0x186c3908711017e 0x2b1c2b9857b0afa 0x1f2c0c681ad035e)) (q (w 0x38c0c382390516 0x37cc27640bf8452 0x15f42418cd707ea 0x14bc6c286f715fa) (w 0x104c37c8af303ee 0x63405f82e70472 0x3ca071c3d70f52 0x87413f8cb7000a))) (q (q (w 0x8a618b83151bb2 0x12f45b58c1d0c4d 0xd0411c85870517 0x27c46e986268827) (w 0x38c2b38413097a 0x104e05f82e7031a 0x256c37ccb5d0c4d 0x8145f384bd161a)) (q (w 0x30b42ea87150eae 0x16041288a690246 0x61c11c83410452 0x6340d3890b05ce) (w 0x2fc209857b0ace 0x104c2bd8d5d01c6 0x388c1738ec681c7 0x6340d380bf1216)))) (q (q (q (w 0x13a46d9422981c6 0xb9c071822911c6 0x1d8205fc18d017e 0xfd467240e395fe) (w 0x12e41f7422993ae 0x13c442b8afa87df 0x1f2e50b84f28827 0x215e38881890e25)) (q (w 0x275e27784851601 0x29de0de81fd15d1 0x3432563c0bf0685 0x176c69f856317de) (w 0x2c0630587a095d3 0x25b431247e58fca 0xc3f284bd09de 0x2b1c171834515d2))) (w 0x315c6ed80bf18a2 0x2fc5c080bf18a2 0xfcb 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,106115153797167),(25,128104380047494),(33,20771479608897131179524977966769889294),(47,71334150421573848387518602),(48,130303671771274),(61,968376735967305887),(63,113261375897743),(64,963870386419859607),(70,6937411062853300203674309803769935),(71,34456525915544701768908806),(73,534854176828936409132123234440),(75,116560246309013),(93,75264192429558412059443353),(95,963876435411607599),(113,8523224525001301680266),(122,968389380350853254),(124,16980467917),(151,4237311744192104740624806865147942091033550895),(156,842273746169446534),(174,121508115734677),(198,123158255820847),(220,222104838832168),(229,31131758528153741401669642),(232,136349643120727),(233,824257699600760999),(241,69519986919890860119416979),(247,36271648864101102483046444),(250,65288783485260751829147798),(256,8486430102296889712670),(260,7932969249239876427935),(261,32340684347767820887670790),(269,9187577560622870315190),(276,614090803336724210853124243608),(290,7121285486199667286183),(311,17833685210871661313736710),(325,626470808745980225566837170353),(330,7626493056676983223126425174900808),(343,128657223270486),(379,136902151102633),(400,1134992872366907451),(401,7084252354570109820987),(403,1842040971433844776),(405,102815075917978),(407,37478951172067865624117276),(421,216059672625224),(427,3579060206902842753046),(430,827042477460455760500823244872),(435,1040450275608486038),(439,119310837670039),(449,9335133486165760786600),(457,58337496888945382551404692),(460,73449143448129988866490502),(473,13245271208861257801798),(484,102816753819818),(486,139102315413658),(491,16913416423),(502,123709286916303),(503,132506252452049),(504,134702725243050),(507,131956429430990),(508,12987016787981905813536),(511,284752506234715910802440798214),(521,73148314112429463764107424),(527,931043344219167655751412285492),(532,626472622208496621056121274541),(534,75264635291046463315312792),(537,8486430117690052501562),(550,972895731307823254),(562,100949475365906288218857486),(564,73450730012249810688991391),(570,119311441690777),(577,136904298930380),(579,136903761952921),(584,5030639291597585373510417557684374),(598,1837537373954220104),(603,4575211411229903487004),(609,14832697501),(614,9187491980133442781341),(616,1121520016233332893),(637,9335174031210683621558),(639,1090000867967975594),(652,1040449725516800150),(657,33853797224871843798024232),(658,6125540256393235927987932551790632),(665,133605092352135),(666,1117024664621359272),(668,194621410746467),(683,13577366650333239574576),(684,136902150955161),(685,123158188507169),(686,37480722275694266527842348),(690,160949132097932079029763121166),(691,139104932995265),(696,932332544376094859),(714,5050916749138479476598237398941900),(715,15704998003),(716,8966176068551893467270),(717,130307833077937),(720,931039112868091513011654033446),(723,93696068076206599713513494),(729,9187573052623585460403),(736,1982650),(737,309521584144435491191459815471),(738,102816082509963),(739,1292558934397468686),(743,1121529913448792245),(749,1139547061408858292),(750,76473708765688922229186740),(751,1080970025723404462),(754,1020099166546597742856454406176),(760,133056342835259),(762,129206240559238),(764,8966085994358779404434),(766,1121530463204868153),(775,1837536825339363386),(777,37783396393906147640672288),(781,5132051341127000919071551087108270),(782,14206428078128464511811598),(789,213856219643910),(790,4464580488031405129753),(791,216055242899462),(792,213308745809960),(793,34456525915544702910005266),(794,222652312666118),(795,224851335921670),(796,224853617901608),(797,1508763056686546982),(798,34155991687204313848217632),(799,3514655),(800,3547439),(801,3449113),(802,3514649),(803,3547417),(804,1139547057717362845),(805,3383583),(808,9187573042176412975271),(809,3547423),(810,216057524879400),(811,218256548134952),(812,1000352268206503408252211290144),(813,1598813605334491183),(814,1058448727306551430),(815,990905727810945158),(816,164380478373928),(819,162183602864200),(820,100957481266335730660638790),(822,1103511113872875695),(823,1445681871819456550),(825,3481903),(827,34155991687194967395319822),(828,8855364996965891448886),(829,1819518576525467666),(830,3055923),(831,1589801458478759958),(832,16624574910307145563291670),(835,3547447),(836,9150548930945954291766),(837,136355885244595),(842,3547457),(843,3318099),(844,9187573050425635963059),(845,3318105),(846,129205166882955),(847,3579060201952221806617),(848,224306009833544),(850,826975985876267147094949167174),(852,1508768004556062768),(854,3481935),(855,3514703),(857,36573289955642605348159528),(858,130305953980587),(859,3383639),(860,3449175),(862,3514711),(864,111228887008355488753393767),(865,8855401009271242760281),(866,7627097171416228316220263823319101),(870,3023201),(871,11806208973589243494429),(873,7896026202252887867535),(876,3383655),(877,3449191),(878,1400676665629884454),(881,824242854582960266),(882,9335147000263848943789),(883,11142297321521979711530),(884,1053937981860438171),(886,16980344949),(887,1085473625350676640),(888,123705796829338),(890,5111783788315420822729688700616904),(891,16913416426),(892,139102986584269),(894,1139547061408899245),(895,14161502355),(896,36574286156398625823326246),(899,5132063721132004198084110382956698),(900,100061396852759),(901,614086269569752754112901161119),(903,3383631),(926,963870386016215063),(939,14508844018487257410519054),(944,8523224525001234464906),(945,9298275991627162722397),(956,133051510644766),(959,105558351282222),(960,123158187483167),(961,279805884750272098667825020966),(965,123147517157401),(978,16913350842),(980,16913416378),(997,1013424279059169433),(1000,1117015867252736089),(1002,1974458),(1004,2064618),(1010,1089988770521341999),(1018,138554707198091),(1019,10551803340134145040398),(1021,131957100331120),(1022,869295894964707481),(1025,1523827),(1026,85765866643483),(1028,105560699969583),(1029,105564794134577),(1030,102264782872600),(1031,14832836817),(1032,968358042658816138),(1033,111228259737963051740880976),(1034,2941249),(1035,2629919),(1036,1445673074652561430),(1037,132504104575136),(1038,31435871654537908059422734),(1039,9150621011627119288416),(1040,9150621011629736509529),(1041,69518842983037269615321177),(1042,3088695),(1043,16913326266),(1044,83571004678233),(1045,2941215),(1046,1292568830941724704),(1047,12550815771),(1048,3449209),(1049,1445722007819452472),(1050,133605160050886),(1051,3383599),(1052,3088671),(1053,299615645461932311582263738393),(1054,8965986917367678427296),(1055,12654903332112488210463),(1056,13872496542763753201752),(1057,1679904787778666545),(1058,41210936167634352093658841319609720854),(1059,279803768576604364068803043350),(1060,129207381934287),(1061,1400672816600907808),(1062,36573843430029008950460454),(1063,36574286084320138245832736),(1064,3481959),(1065,1117024664621293736),(1066,111610229284998),(1067,85772107784223),(1068,139096073543773),(1069,1094475876802936979),(1070,37480722275684918531293224),(1071,11806425149669892284448),(1072,129205167022126),(1073,968386083359498375),(1074,1013428127618662560),(1075,1094477525801844870),(1076,968374535870169230),(1077,11437526296992653131814),(1078,596756619291466620428480790696),(1079,118211527385238),(1080,1094492917622554763),(1081,837771247731761298),(1082,139104596893867),(1083,995401079087431744),(1084,914316493377355804),(1085,123709823385754),(1086,1121523864993988761),(1087,1139547611231568050),(1088,19647258394216945615552526),(1089,106115288629401),(1090,1013424278857834649),(1091,968361891486441614),(1092,968361891486449817),(1093,932341340871843994),(1094,6457081089160232714374),(1095,3514721),(1096,2892097),(1097,1445708812874547232),(1098,1085491218744606873),(1099,24181431311148993462222862),(1100,3449143),(1101,29319845686869884500394006),(1102,10537361542),(1103,1013428677173059743),(1104,3099395317540793450536),(1105,123709890896079),(1106,1139534415280070816),(1107,133053390454808),(1108,1139534414675706009),(1109,139103322218696),(1110,1139531664957218976),(1111,139102114128026),(1112,1445681871819423758),(1113,113810124980367),(1114,1035929630799093894),(1115,10671579270),(1116,3383607),(1117,36574286084320138514333728),(1118,2629943),(1119,19647073926779507122053142),(1120,2810167),(1121,1292563883072208918),(1122,2810143),(1123,26599578080260235488083990),(1124,2547999),(1125,69519986937908557633470598),(1126,1292563332980850710),(1127,106114617548960),(1128,16980353224),(1129,9150593984536427307062),(1130,2892119),(1131,9150593972441799458873),(1132,932347937941610635),(1133,106114953126063),(1134,788217906391629963),(1135,720663362091032723),(1136,842261101920067731),(1137,1139547611231617208),(1138,12550750347),(1139,869297544769192109),(1140,29319845722916825407553568),(1141,102815008735374),(1142,842269347921674374),(1143,118761685434515),(1144,842260551895695494),(1145,102815008776326),(1146,842269348257251467),(1147,113813077770374),(1148,1139547611231699122),(1149,118208238706835),(1150,87421577412742),(1151,2892111),(1152,29319698112943135964528654),(1153,9335174030110500782264),(1154,123708011618457),(1155,1139547611231748312),(1156,2744607),(1157,123708011634841),(1158,26599578080260235488075790),(1159,120960373612683),(1160,1135007723425087518),(1161,8486340029205837258813),(1162,9298212941231439749181),(1163,13208413754460270542886),(1164,19647110820264355939139598),(1165,131953072807985),(1166,7563885732483294199948),(1167,14508844000472858901004302),(1168,8486340030308973068315),(1169,102816619602090),(1170,842274297670213779),(1171,3481969),(1172,131956429463761),(1173,1116994424628682904),(1174,1089973926376145066),(1175,8264983606673487913112),(1176,716158662750707862),(1177,1053957775351300234),(1178,842273745968119942),(1179,1914091971288039472),(1180,968361341193633926),(1181,118208171532426),(1182,102816753819802),(1183,98967926169768),(1184,16624574905800796888285198),(1185,7121280982050149761170),(1186,1918659564040838266886),(1187,13872496542762679066649),(1188,55616823422433217888854151),(1189,9150639008432972570679),(1190,19647258394225192691040270),(1191,1116976274834137143),(1192,120960373448863),(1193,85222285721734),(1194,13872496542762075086873),(1195,13208332681418425950255),(1196,932333094467453063),(1197,1103514963975757970),(1198,11806461178466844147744),(1199,13872496541113814548536),(1200,7084261359569871495198),(1201,1035925232752582790),(1202,96217938935951),(1203,139102315430088),(1204,968384983109550214),(1205,1053955573241077907),(1206,1117027414004408500),(1207,1445686270402904086),(1208,19647258430258388293386262),(1209,139102986346675),(1210,9335174031210683580598),(1211,931037304349329544275680493600),(1212,139103321825451),(1213,1103514961828012178),(1214,16980344941),(1215,102816283967647),(1216,7600896314770914394139),(1217,8264857502583775559738),(1218,1693488158186602552),(1219,1013416029702013078),(1220,123709555335328),(1221,131945757810735),(1222,100616656593031),(1223,2064499),(1224,9298276039463032750258),(1225,1116998270905163831),(1226,8302003222551797006486),(1227,8486470663288824971407),(1228,8486470663288824971398),(1229,116008879734918),(1230,1013428127551529110),(1231,133605092835482),(1232,131954280636463),(1233,7969961830324536705174),(1234,123709890961623),(1235,118211594215559),(1236,121510599164104),(1237,711652309847171095),(1238,1080994214576505000),(1239,123709622509772),(1240,7084297404314104045593),(1241,968389382498336903),(1242,76473524262211138555928750),(1243,1116998273120706712),(1244,7969961829221534875782),(1245,15101305032),(1246,13872496542762007986201),(1247,6288294749438710112992674367979542),(1248,31435871654542306642878486),(1249,9187577558973267247304),(1250,8486326530506415587462),(1251,1080970025589129376),(1252,1859759),(1253,6383294111765882896523),(1254,134156727500975),(1255,9150454355355659141272),(1256,8539496118570289373311757392994342),(1257,1094477526070509718),(1258,123709555318944),(1259,1085491220019675289),(1260,1013430876666159264),(1261,1094477526070542490),(1262,123709823721632),(1263,139104060383445),(1264,1974350),(1265,87971601817742),(1266,101716906573991),(1267,133605160050838),(1268,139103993176218),(1269,133605831188693),(1270,623996742166819333808791634089),(1271,12986944727638752886809),(1272,16980541665),(1273,136905573990569),(1274,118211594494102),(1275,1400655221998616608),(1276,626472622208411047165508878486),(1277,26599578134303431016529942),(1278,968389381894627466),(1279,14094540954),(1280,10551929440923711389721),(1281,1094498968359362743),(1282,1053963273178300620),(1283,16926990841650492131688462),(1284,11806479192865420607517),(1285,132504104632497),(1286,1080987619922960590),(1287,8855450584058294812829),(1288,12550815903),(1289,29319698144468883111936022),(1290,106115221397657),(1291,123709622419609),(1292,12550594707),(1293,9187568552321285021865),(1294,133605831123122),(1295,29319698112943136233275424),(1296,1544765462205054998),(1297,26296202859679909463449626),(1298,136902151184556),(1299,26599578134303431016497166),(1300,29319698112917294823981078),(1301,34156139369260889183739936),(1302,26599578080272879938953242),(1303,8966176068551893532811),(1304,55917283791708376690819104),(1305,1508723469435748366),(1306,869296445190471852),(1307,129207717437594),(1308,914318695958003851),(1309,118761685926023),(1310,8486475169637500305608),(1311,139104530211029),(1312,111225344855148633803726895),(1313,75264635363109005894017224),(1314,1121520017039089872),(1315,8486331036855090659496),(1316,10551929453568162258970),(1317,130307229155533),(1318,37481017459623294560436276),(1319,29319845722928921511723030),(1320,869295345343209638),(1321,101716839465128),(1322,138554707198038),(1323,139104932823253),(1324,9335174031211086110920),(1325,76473745663680668939780273),(1326,129207717478605),(1327,1080992019110232231),(1328,4464548965583463874585),(1329,139104597450925),(1330,129207381934285),(1331,9298276039463033012434),(1332,1139544862251368625),(1333,36574286156395326617550880),(1334,75264118786712700272099528),(1335,1121530461929537689),(1336,138555109621880),(1337,115462278439051),(1338,11437373169657520209951),(1339,76171514204247570341306537),(1340,36573843362462369485094944),(1341,1085473625149341856),(1342,102816283877533),(1343,806232304901111955),(1344,100949475365906288218857546),(1345,98416425255046),(1346,1040450275608510671),(1347,87971601760395),(1348,96718234826095207838384153),(1349,76171292807289889076207766),(1350,842260551895761030),(1351,8634098644228005576842),(1352,8117288055794293702795),(1353,4206335084793312657414),(1354,1053937981860438159),(1355,299615645461891771489036132384),(1356,1094475876803010707),(1357,1040449724778430602),(1358,69823399128539873271791754),(1359,828762948696940713),(1360,14765211731),(1361,128655343943704),(1362,133603213631642),(1363,1121529912979284173),(1364,26599578134303431016529945),(1365,1040449725516660871),(1366,299608391316660265001536274438),(1367,1950094376806318112),(1368,16980287642),(1369,118761685827607),(1370,12987070831177165439005),(1371,15201256648396795215928),(1372,37783101318056363772248104),(1373,86446313615642170845552665),(1374,1139547610761756872),(1375,14764630091),(1376,10552235715936553009183),(1377,601707171519016290770159386780),(1378,134156727574675),(1380,29319845722916825340444701),(1381,64987511270063823201181838),(1382,139103053611165),(1383,11806353092076122865689),(1384,968386083359547545),(1385,2908499),(1386,1139544311555875029),(1387,1139544311555596466),(1388,123624987840968476690931730),(1389,1094475326778867880),(1390,116008611299462),(1391,86322065784966),(1392,9298276039463033086162),(1393,1094492920508293259),(1394,129207381745803),(1395,534855084556336815274632355976),(1396,5132063721132225531989197908746408),(1397,62266284428245547189616774),(1398,215421214094086426220741001247),(1399,9335146996966924705946),(1400,12550815901),(1401,41875732786451682312077987517155360936),(1402,102816082534539),(1403,15772115083),(1404,118207768879242),(1405,1089992070465749194),(1406,1090000317541171405),(1407,828762947488833683),(1408,123157785501792),(1409,12618036865563303231567),(1410,1540347076943732806),(1412,1085491220020125856),(1413,8634067131677480796298),(1414,73148646153821141134328012),(1415,1094477526137757862),(1416,37481017459623292949594152),(1417,950346942818476170),(1418,1040450275608092807),(1419,972895730502123655),(1420,136902151168176),(1421,1139544862318362829),(1422,8929061901822569136274),(1423,8929264565456209174663),(1424,12618090908207934595091),(1425,136903762043084),(1426,1035937327380496551),(1427,65288783476248604570755208),(1428,121509659500714),(1429,106113543676046),(1430,136901614207129),(1431,1121523865061171353),(1432,133605428011155),(1433,1139547610493149365),(1434,139103993299117),(1435,139104932823221),(1436,102814740201606),(1437,139103993299149),(1438,181970382438406),(1439,842273746773524627),(1440,102816619602074),(1441,842273747176325274),(1442,720663361621213318),(1443,1121523865061089449),(1444,1121523315305275561),(1445,1139547611231748280),(1446,1950085030084952078),(1447,1121524413810245804),(1448,842273747645841542),(1449,842273747646120104),(1450,8523238036351483216022),(1451,9335174031209408135340),(1452,133605830877331),(1453,1139547611231781064),(1454,15906521293),(1455,1139547611231625431),(1456,3911052058430999183366),(1457,114912522731674),(1458,1121529911972421813),(1459,1135040161366818950),(1460,195166803951656),(1461,1089994819244777677),(1462,9335174029561080512725),(1463,139104597401773),(1464,9150512868060786516039),(1465,1139547609688015048),(1466,1139539913442230472),(1467,9335169523761758757043),(1468,1842034374364004401),(1469,10551929453568162258958),(1470,102814740267142),(1471,12550627462),(1472,136902151168160),(1473,121510599155912),(1474,1094503914618151051),(1475,1094493471136735379),(1476,1121529913046376658),(1477,138554707411056),(1478,16980533461),(1479,869291496448450713),(1480,1661881594719895584),(1481,34156139369260888915304480),(1482,139104395952333),(1483,130306356682952),(1484,76473708765688922161709228),(1485,1094477524124123270),(1486,824246703410593939),(1487,1094493471136932041),(1488,1139547609419415733),(1489,1139547610023592096),(1490,16926990841650492131713038),(1491,139104530170037),(1492,85772108308513),(1493,626470808155594322321306009752),(1494,1121520016837714127),(1495,1121523315305357481),(1496,16242237626),(1497,9298262528113656627335),(1499,131953543487662),(1500,824246703410585742),(1501,1094503915960090771),(1502,4612122915974116933661),(1503,1116992773347090489),(1504,1058448728716075162),(1505,102266796220470),(1506,1445681871819456526),(1507,1842004685268148230),(1508,9150404801458388541468),(1509,123709890822301),(1510,7600761188634916823101),(1511,115462278439071),(1512,12550750365),(1513,1053939631262097546),(1514,129205167055002),(1515,14765605011),(1516,1585388571379564576),(1517,614086269680446730454357508248),(1518,133603213615274),(1519,34155733468823776722681870),(1520,106115020095641),(1521,133603213394067),(1522,1121529913046163637),(1523,12550750355),(1524,279803768576604378913216659487),(1525,12550750367),(1526,8966135548799832473746),(1527,130304208887976),(1528,8265118731706551247004),(1529,133605831139506),(1530,133605831139509),(1531,18438037404183536125165574),(1532,8966135551548611543186),(1533,968376734960574611),(1534,1896045683048497174),(1535,1040449725651321031),(1537,132504104665261),(1538,75264598406562216347639958),(1539,1445686270402904102),(1540,73148646126795141430788234),(1541,7600923336362504347663),(1542,8486511180284925698087),(1543,1139527267850453146),(1544,1135009371148263485),(1545,116009148244110),(1546,139101778206877),(1547,73147908202978552159813771),(1548,73147908225496550296666251),(1549,963870386017198219),(1552,1089992620221554834),(1553,788217906391597191),(1554,139102986543277),(1555,1049465171377447046),(1556,1035947225669755014),(1557,86866720579599),(1558,113260301246479),(1559,26296202859679909463449614),(1560,788217906391621767),(1561,139103993356508),(1562,134156727894231),(1563,12617969311018801094687),(1564,12322934001327489499150),(1565,87971601784979),(1566,842272098110234792),(1567,7600923311624432263215),(1568,102815747006603),(1569,599232499111769452597506064552),(1570,9298276039463032791218),(1571,842260551761551502),(1572,36574286124867380446691360),(1573,13557522579),(1574,8486466149785069477952),(1575,1589827849979445286),(1576,106115154485408),(1577,65289410570967669760229511),(1578,1139544861848199306),(1580,824250002012627091),(1581,102815948431406),(1582,106115288719532),(1583,1080994218401956011),(1584,968361891486474387),(1585,73450730012249808406995078),(1586,788217356300238983),(1587,968370137823658119),(1588,968383331963191431),(1589,8929066406522781909138),(1590,69521167673662056447795350),(1591,102814673133707),(1592,1139544862251368620),(1593,1974499),(1594,9298276039463033053394),(1595,101716906614955),(1596,139104933011692),(1597,7600878270131204579382),(1598,8486321976872633163830),(1599,76473561182699992212930731),(1600,55617118610871343442477204),(1601,842261101919977606),(1602,65289927304997658451706002),(1603,16980476104),(1604,9187577558973266985127),(1605,623997044361407791257462661287),(1606,13577348635934797389872),(1607,139104396075228),(1608,7490215850328657715346),(1609,139104932954293),(1610,136902151110825),(1611,1085491220020134100),(1612,16242319546),(1613,139104597450987),(1616,255041945181199821217651351566),(1618,1121524415823773900),(1619,138550948642846),(1620,70124486651089690659840030),(1621,16242041018),(1623,13872496542763753201720),(1624,1121523865061171383),(1625,1117015863091470423),(1627,7121285486749557293206),(1628,7896134288640320413774),(1629,8597218685024632193230),(1630,106115221545133),(1631,8929061902373466046630),(1632,1121514518809747640),(1633,842269347921715334),(1634,10335526995),(1635,7600878300365559554063),(1636,12987016787981637378080),(1637,106115020071065),(1638,1139547061408850093),(1639,9150454355355390812312),(1640,9298167906338033598497),(1641,837756402579759239),(1642,106115154485424),(1644,108202698242195238399959087),(1646,9298194954321929101383),(1647,101167351849095),(1648,824246703410618515),(1649,788217906391597202),(1651,106113677910112),(1652,824246703410593945),(1653,106115221414045),(1655,6715326496793754263686),(1656,842259452384067718),(1657,1121528811319910573),(1658,102816283811987),(1659,1053945129088696492),(1661,16980476129),(1662,132504104665268),(1663,132504104657065),(1665,76171477315281164759933111),(1666,599232500034174211926862971030),(1667,8965959893569615552647),(1668,73450729886136926427553966),(1669,56524108186546687029100686),(1671,1135041812513841332),(1672,133605160050823),(1673,1841989291971141638),(1674,120959836577949),(1675,1914091971019407408),(1676,129206710657163),(1677,133603213631658),(1678,869296445190447275),(1679,1094477526137757831),(1680,6899911046515666509959),(1682,1094498966681591986),(1683,1139547059328016539),(1684,995413729243398294),(1686,626472622319213125292392915116),(1687,1080994218402005164),(1688,1139547609755197624),(1689,128658297012326),(1690,74961665925842512922214550),(1691,136903225057464),(1692,75263934283211826116313222),(1693,623997043402050974995499638963),(1695,76473708765688922161709233),(1696,968375087236792467),(1697,13208413754460270772262),(1698,138552827338838),(1699,968375087236694151),(1701,9298280542513306992820),(1702,1013416031379914905),(1703,130307631440010),(1704,133605092581515),(1706,8486430115490425069607),(1707,9187577554573475643545),(1708,126447528566823),(1709,126456051392551),(1710,16242262202),(1711,1917114),(1712,31133418915283601272815641),(1714,255032272593907155633241767950),(1715,9150620988537844391975),(1716,133605092442262),(1717,133606300901577),(1718,133605092892873),(1719,133606300901530),(1720,279803768724178316658479456278),(1721,12322780866295170981919),(1722,100949106358957323512569887),(1723,11437373169657520111647),(1724,6125438744705404038538038238920710),(1725,1139544311555645621),(1726,1094503914618151085),(1727,720663361889624199),(1728,11806425149670160719904),(1729,11437247068317056942099),(1730,1121502422369714342),(1731,8265069139324829949967),(1732,23878056036510077672480790),(1734,869297544769233071),(1735,1094477526070567051),(1737,279794095952431733781381193750),(1738,972895731106341011),(1739,9150688561780017922200),(1740,124806113878154),(1741,12322888959833724805134),(1742,1013416029702013070),(1743,1824026575072108616),(1744,747805852612901954708832616486),(1745,1121530462734844057),(1747,123708011421850),(1748,1121529912375124149),(1749,1013429227197423769),(1750,139103321718937),(1751,1013430876934668495),(1752,76473745663680668939780263),(1753,139104933011676),(1754,136902151151776),(1755,1121520016233693344),(1756,927837190884548746),(1758,1823983689688825871),(1759,7896026205551489368087),(1760,1121530462734917785),(1761,1089998668676251814),(1762,1292559484488859662),(1763,76171477315281164491440278),(1764,139104060121269),(1765,824242854582894726),(1766,626472924366146514227314466984),(1768,1013430876397731993),(1769,626472924550668027300486545622),(1770,11806461178467179749408),(1771,9150512902143969075257),(1773,2064626),(1774,108202661326189092844003375),(1775,1121515067961442473),(1776,626472924366146531820909822121),(1777,10552357313124948500506),(1778,136345952133207),(1779,131955220553809),(1780,106114953125934),(1781,128657893859424),(1783,102816485367922),(1784,138550679789622),(1785,9298262516566905512115),(1786,26296534923593984359268377),(1787,83567246254135),(1788,100065759207481),(1789,83568722632727),(1791,10551893420373096783894),(1792,86441406191725022686732313),(1793,1139547609419415666),(1794,35365286342613526883942406),(1795,8486371569801828384942),(1796,133056612122702),(1797,100063678832697),(1798,136351656190009),(1799,9187528003982458257580),(1800,133056612319334),(1801,133056611729438),(1802,279807093454708262015361998880),(1803,1950145502217715726),(1804,9298239962829606625341),(1805,279803768724178326555694850080),(1806,8929264565456276480169),(1807,1585388571379499040),(1809,2064570),(1810,139104932823154),(1811,85766269542459),(1812,16913416433),(1813,9298086787111599726607),(1814,6491118844266153468700924303376398),(1815,11843201539279130247199),(1816,240186664156269352916145717279),(1818,792357796324418850233786949664),(1819,138554572750960),(1820,138552291049550),(1821,9187564034979037544632),(1822,1523837),(1823,8855473044873370263623),(1824,1932165742687092768),(1825,34456636623030741790441478),(1826,113261375897615),(1827,85768417058849),(1829,100615582834826),(1830,1121529912375025817),(1831,1022572930636008767783925579855),(1832,138554573144176),(1833,113643491624268673533354039),(1834,16980476061),(1835,7600761173241754034209),(1836,11437823592292419944470),(1837,7084252339176946802719),(1839,10552249226735435120654),(1840,133056612188246),(1841,133056612270176),(1842,117651435413527),(1844,1917043),(1845,128656686399566),(1846,136355146842232),(1847,128655343992862),(1849,1139544862251368629),(1850,1916987),(1852,128655344189494),(1853,86871888371745),(1854,911200039874571547719789625392),(1855,138554169868318),(1856,7600896314764337471503),(1857,871584748658219275904130596896),(1860,74962366942651359933169814),(1861,1139544312495554741),(1864,76473745668175471400386712),(1865,8855301930079440609313),(1866,864774697848676383),(1867,711652310518341665),(1868,86871619936289),(1869,9150512885652569923662),(1879,9298086840441269624910),(1880,9298122867041077305433),(1883,871584749913088801011032358944),(1884,8486186877131357364311),(1885,54407565547911714012545164),(1890,1094477526070386835),(1892,1053945129424298158),(1896,8264983611621491589272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573951,get4 s2573951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c7118d1d1a35 0x1f963f280bf068a 0x2b1e3f0860d0f41 0x2c1e05f82e30685) (w 0x7045dac4bd1159 0xc6288b070e46 0xfd205fc0bf0fca 0x12f427847e581f2)) (q (w 0x30062c18716960f 0x2fc60ec57f0e2d 0x2fac7684c1f8dee 0x182c3d54c57841e) (w 0x1e7c22e87a0993b 0x327e2bf86f68f3f 0x328e3e984630e81 0x1c8a656c5790e2d))) (q (q (w 0x2fc38b4cb59cf6 0x26441228b0e99af 0xa0438b89c91a06 0x33962bf87a499b7) (w 0x1f72676c45d0e45 0x1c5a67cc7e908ba 0x2fc66d8d0199ca 0x180c4004c1f983e)) (q (w 0x3436301880699b7 0xa0427e8ec91321 0x347c6a085989a3b 0xa0468e8d7d18ba) (w 0x74a2cccc1f1bb6 0xd545594c5d84f2 0x92c49189909567 0x1bdc6818281161e)))) (q (q (q (w 0x16662cc857f09fa 0x38f268ec2810ded 0x162a2ccc72f0b32 0x147c2f485910b86) (w 0x348e2048a3c8b87 0x34ae23b8d6d09e5 0x103452e89af1479 0x35061eb85989a7b)) (q (w 0xe626a4c2e31c39 0x27b476480ef01ce 0x15ec14085831516 0x27b6206849e8733) (w 0x16646a08399104d 0x63438b4399983e 0x10345708ac28b33 0xac469389f89517))) (q (q (w 0xd042b58bef0626 0x2e642ed8d3f0376 0x6ca4fccec90e0e 0x39c2ef85dd0cba) (w 0x82465b80e101de 0x335c4fc8ccd067a 0x335451a42098732 0x27e466682090682)) (q (w 0x2ba2104c39919ae 0xd14628834305c6 0x872104c3990412 0x15f427e85dd8dca) (w 0x346c30d831500a2 0x8261cc82090502 0x1bf40e082dd10d9 0x1442ee45df99fe))))) (q (q (q (q (w 0xa0468d84fd062a 0xe6410485df0ae6 0x34fc12389228413 0x2fbc0bd8d0a848f) (w 0x335417185db0e0e 0x5e415a45dd8682 0x34fc5a98315048a 0x177419e826104c6)) (q (w 0x17743718baa8bbb 0xad404d8923042a 0x34fc18a833d048a 0x824131826116a6) (w 0x1be458645dd8732 0x256c2ee828b097a 0x9142ec82b50136 0x34fc5348b53062a))) (q (q (w 0x82419e826104c6 0x12f421442458732 0xb8c0e0858518ae 0x9141a08cd505ca) (w 0x265a122c2090732 0xc4c68582b11a4e 0xb8c2ed870717de 0x1614123834119aa)) (q (w 0x314469f42478afe 0x15fc1238245068a 0x702122c3990412 0x2b5c125820f14a2) (w 0x15fc1408d1b09fa 0xe641048579048a 0x1f82122c5c10413 0x12f456142478c1a)))) (q (q (q (w 0x91456384fd0517 0x82438b83990006 0xcf654f8a46856b 0x69c19e85b10569) (w 0xd045348ac7035a 0x91410487170006 0x69c74442b58732 0x10a627e8ad501da)) (q (w 0x13f4145c40d0515 0xb942148ac7035a 0x1c5c05f8003056a 0xad61cc82450412) (w 0x6b44f885af0515 0xd0419e8469031a 0x2fc15a857d0732 0x63612282090e2e))) (q (q (w 0x194c0ba80b70921 0x2dbc2df85e90e0a 0x1dc40e0881f00de 0x10a63f187e70f86) (w 0x11a625e8c330515 0xb8c6738429035a 0x63415f82dd05ca 0x2fc00182b50afa)) (q (w 0xe6412282090e2e 0x78c2fc418d830e 0x11dc45584f083c7 0x2b1c56a88a507da) (w 0x2fc00184fd0b0e 0x63412282090e2e 0x6341a142b58732 0x177642b87148bb3)))))) (q (q (q (q (q (w 0x1dc4214878b0e7d 0x1c5c23480be8853 0x11a4269838288d3 0x314400183450852) (w 0xb9415f82b50afa 0x6342ec82e303c6 0x82438b80bf048a 0x15fc6af418d8732)) (q (w 0x1da20c6c18d0412 0x182c3d341e38ef2 0xad61f28a12848b 0x1e843ce82e386b6) (w 0x1f1c17187e085cb 0x1eaa171c2e50c1a 0x98c1a342e58f3e 0xa5641882948707))) (q (q (w 0xc0c68573158d 0x29ea214c2090e2e 0x3262234c6ef18a2 0x13f40d381ad0516) (w 0x6341cc80bf0ae6 0x11a421482090e2e 0x6360c68579031a 0xd141a1883d1a7d)) (q (w 0x27e466b420998a2 0xe640c6857b136a 0x2ec40c644298b32 0x14c4fe44698852) (w 0xa2c251849f0a2a 0x11a4145c40d097a 0x6b42148717017e 0x16641cc818d034e)))) (q (q (q (w 0x104428c8c588853 0x2fc14580ed0bf2 0x15ec21482090e2e 0xe642348599031a) (w 0xd142cd8626817f 0x2fc104c4d309e2 0x6342bd85990852 0x15d40c685830732)) (q (w 0xea442240bf831a 0x10bc69a418d881a 0x2e1c14180e70b72 0x39c477428b8822) (w 0x10a616d8a968733 0x11a674a8e970ed5 0x2d9c13f814d0629 0x166e0a18b9c8a33))) (q (q (w 0x320a28cc5190f51 0x166c234818712ca 0xfc22cdc18708d2 0x340c4c88b0f0496) (w 0x92e14089c9139a 0x28bc27e8b411321 0x232c4e945d98502 0x51c2ec45df8502)) (q (w 0x177c762800b01e6 0x146671185190496 0x17e657f88b518b1 0x186e13f80e71389) (w 0x19760058af70ded 0x1972372c6030e8d 0x1bdc2bf85190c36 0x2c0a785d88ddf))))) (q (q (q (q (w 0x136c377828b0bb3 0xc8453046ef8a32 0x12ac3b487330ed6 0x267c24f8845027e) (w 0x12441d480b701da 0x1034145857d0016 0x1ea405f84db0f4a 0x2d12145c6ef0a32)) (q (w 0x61c23485f901da 0x339428c80bf0516 0x364671428b8dde 0x22d459f4321830e) (w 0x1974069c0d3124a 0xc82248cc9f0516 0x176228cc18711c2 0xa2c248824b01a6))) (q (q (w 0x2fc38e40d39c46 0x4e657a81388517 0x124618b82111685 0x1c9454b82db0e21) (w 0x5d22ecc28b0e2e 0xf9403785e50c96 0x155431445e584b6 0x1bbe1af8c0e8cbb)) (q (w 0xcaa2ecc8290bb1 0x11a439886fd826a 0x17640c381990336 0x24d2383c28b017e) (w 0x1de606c818518de 0x38241f2835b143d 0xe5c1d483a71cc2 0x3845528009182e)))) (q (q (q (w 0x30643e248298e0e 0x2a9441487730bca 0x1de438b80b701c2 0x1de6004828b0e0e) (w 0x8f42528e410ce9 0x70c18b820500aa 0x1de424882e90576 0x1c1c38b828b04b6)) (q (w 0x2ce40a78779926a 0xe9c3e047798ef2 0x2a943b78c170bca 0x2405b80e101b2) (w 0x1dbe63781848bcb 0x2344174803115cd 0x129420384c90922 0x2402a8c1714e6))) (q (q (w 0xba40da81f49053 0x1dbc4148bd10922 0x136c05f85e50bbe 0x1c1c14580d30e2e) (w 0x24d43bc845d08aa 0xa0470941f596fe 0xc5c18a89350432 0x64c0c3870719d2)) (q (w 0x1d322f2c28b03ea 0x1d32383c147027a 0x179438388f119e2 0xa2c0fa81990326) (w 0x19bc19c41f58e52 0x132456487128bcb 0x1c7c1d384a50956 0x12ac527466f8e36))))))) (q (q (q (q (q (q (w 0x1c1e25484a507fa 0x34cc22e84db05c5 0x117438383a9074e 0x2dc2ec80e10e42) (w 0x244c19c45d983ea 0x1a5449388130f6a 0x12ac27186d10d96 0x202c6f38c15094a)) (q (w 0x2fc0c28073009e 0x1de65c885908edf 0x96c3bc83e50cdd 0x1034682466f8a3e) (w 0x1c84405c44f08a2 0x1c5c337845508ba 0x132448988e88cdf 0x2fa43e248298956))) (q (q (w 0x12941cb83a7107b 0x17c242bc25b1052 0x1174390844f081a 0x1e8c3b9885708aa) (w 0x17643b7871d0cde 0x7d438b80d3017e 0x156c67487108bb3 0x61c26d871d0336)) (q (w 0x156a2ecc0bf0bb2 0x2a642e045f1973a 0x2eec551466f8016 0x1dbe005873b114e) (w 0x2c38f885b1955 0xb6c1f2876f1b96 0x96c54b8779057e 0x2a3b7c7170a3e)))) (q (q (q (w 0x115422e87210732 0x17640fa87250ede 0x17c4005428b8516 0x1764145818709b6) (w 0x65c39c428b817e 0x4cc0c1875301b2 0x1daa0cbc04b030e 0x15f439343999cb6)) (q (w 0xf9438d871f0c1a 0x1c7412d851f0ef2 0x176605f871703ea 0x15f40b9806f0f89) (w 0x244c19c868d0c96 0x48c2ec8d330ee6 0x1c7409f814904b6 0xa2c05f871703ea))) (q (q (w 0x10345cf89668bb3 0x1ccc4538aa3031a 0x1c8440580b701c2 0x176422a845d08da) (w 0x7d414580530292 0x113c390418d81a6 0x13f22ecc45508ba 0x32ac2de85f18afa)) (q (w 0x12bc14a868e8edf 0x182c18f8ac90672 0x28c3b7879d0eaa 0x2b7c28f81510142) (w 0xf941f383e90cde 0x147c54b8779057e 0x20f20a8c25b0c22 0x2f5c4248773072e))))) (q (q (q (q (w 0x34cc41480a3028a 0x1c5c12d81510016 0x254c4cd85d882a3 0xa2c38e818d02a2) (w 0x54605f80d303ea 0x63609980d90e61 0x60a0fac13f0e99 0x7d60fa804b031a)) (q (w 0x1d3214ac5f90015 0x7d414a800b0276 0x61c0cc81930336 0x2fc145871d02a2) (w 0xb8c69941518e52 0x1c8438383a9074e 0x2dc06c87d11986 0x136c038818510d2))) (q (q (w 0x210c20f407182a2 0x17a419b833b052e 0x2c7415d859f057e 0x7d628f89170386) (w 0x1e6c306857f0f6d 0xea41d382e28517 0x39ba14ac4db0e0e 0x14e464643e78afe)) (q (w 0x1b5c0e6825d0a0e 0xb6416a86310cc6 0x17b4315862f0c6e 0x1b6449388311082) (w 0x147c36386cb0d92 0xea41d38e6a883f 0x13841f284ab094a 0x31420f453989ca)))) (q (q (q (w 0x14e401b82950196 0x17e62bf8aa2852b 0x10346ae89e908e9 0x7d41aa845108a6) (w 0xa5439085f901c2 0xa9428f85ed05b6 0x1a5400482390c22 0x20c436386d90da2)) (q (w 0x34ca0fac5390d92 0xf9c0fa82958afe 0x15fc6ae41f58516 0x17e407085d9081a) (w 0x7d422e846d0e42 0x34c05f80710b8a 0x10242dc407182a2 0x7d60a7828a81a7))) (q (q (w 0xb8e2c2857f05c5 0x107c27283e51cd5 0xb8c73780cb018a 0x8e426d85850afe) (w 0x2112065c2a50e42 0x103407a80b701c2 0x16142bf8e6f1aba 0x5440a7814900a6)) (q (w 0x117406540f580e2 0x7d40a480f50e42 0x1c40a78037017e 0x1c40a7829502a2) (w 0x18243dd407182a2 0x18243a340cb8f6e 0x2d646ae40f58e86 0x24d42bf81f589fa)))))) (q (q (q (q (q (w 0xa5603881510016 0x70c15f84f70e01 0xaf415c85bd0b7e 0xb8e28f85c10b72) (w 0x16e415c85bf1461 0x182c09d87ef1226 0x176417187b50f46 0x28404d80a3029a)) (q (w 0x2fc03882950016 0x6640c9874c80e3 0x146409c82958732 0x132425141398b36) (w 0x6640cd873085c7 0x2419081970266 0xe6667882948643 0x23f220fcb9d1119))) (q (q (w 0xc860c3841f0642 0x4e4145819307cd 0x54405f80710642 0x33a2038c72d0e52) (w 0x2460b4139833a 0x5465f5893500aa 0x1eba145c5c51269 0x39a43954321989a)) (q (w 0x107e038857307cf 0x146620f8aa51abd 0x10ce66e86070865 0x146603885730a31) (w 0x14e63df84b50ea5 0x28e05080a30b79 0x127a2cdcb7d0a31 0x10ec27083fd0956)))) (q (q (q (w 0x193432586b90d8e 0x524737806f02e6 0xd6c005812300a6 0x1c42bb8d331cd6) (w 0x1c5c390845d0a32 0x5c4737459b8b36 0x171627086d10ca6 0x3842e2846d1545)) (q (w 0x12ac2628d29016e 0x14c09f849f1516 0x103445b8a030016 0x13f405181230b36) (w 0x1c42bc8519083e 0x107c2b98070883f 0x329c7158e80883f 0x166e0cd87108a33))) (q (q (w 0x61c0bf871d01b2 0x107c26d80bf0ab6 0x6640cd818c8b8b 0x61c02581970306) (w 0xa5409e8398831b 0xe66723871c832f 0x156c0c6800b0262 0x107c26d80bf0b8a)) (q (w 0xffe20183fe831b 0x120a201c1a10305 0x22bc5b9441f873a 0x8260d682088b8b) (w 0x15c22eccd031a3d 0x85418d45718292 0x34e2e880d28637 0xfac1f684091329))))) (q (q (q (q (w 0x10261d1849e87d7 0x17e61a883bf15f5 0xdc2070c0e10361 0x96c45841b1870a) (w 0x1024502437190be 0x182612d858c8813 0x26bc315c3c30c4d 0x18c620383ec8c5f)) (q (w 0x128a337c39d135d 0x26ac6df47019372 0x1dbe51f83ec8e8f 0xcaa37ac6f51385) (w 0x11c45ba432b8296 0x1fbe231873a8f77 0x612405c1950e25 0x35c4ac48299836))) (q (q (w 0x210e24b84ec907b 0x2a422c0c10e41 0x2ffc41a4849907a 0x216e0d384ee90af) (w 0x112a434cbcb09dd 0x1e40c243818702 0x2d2446c0eb10db 0x229e08c811f053e)) (q (w 0x1e1a405c80b0e21 0x35943c348b19326 0x22d63b58c0b0f6a 0x232e011801f08a1) (w 0x1dc2470c18b0e25 0x1e2e74c873f0f16 0x1dd43f081930f6d 0x1ce40c4876a8eeb)))) (q (q (q (w 0x63c39841898ea6 0x23be1788cea8ea7 0x1e2a2cdc59b0e45 0x143c2da48f185f2) (w 0x2f46b8450f8bee 0x6b426848fd8322 0x1d4e0c5875289a3 0x233c0e082f50705)) (q (w 0x218a1c1c1a91996 0x62c3b8436586ca 0x218e14a87b30eb2 0x248e3b683e50eed) (w 0x1c72492c0ef162d 0x96c19a49358b36 0x2566133859c866b 0x264e1438873164d))) (q (q (w 0xcea4cace570f5d 0x15a44ac499b977e 0x26ae1f28e9292b3 0x1d4c39981950e99) (w 0x2f343e741898312 0x26e6405871c936b 0x30f24fcc2050ead 0x365464249fd84fa)) (q (w 0xc5c4fe8314945f 0x28c605e8dfe93fb 0x1c4251ac88f07f1 0x294638c8a4f817a) (w 0x27423fec2f50ff9 0x7243c949d18596 0x230c6ff4a7b8fda 0x36c4cb81829187)))))))) (q (q (q (q (q (q (q (w 0x2a2e05e88c2932f 0x313a4cac9950f85 0x7245454a9989ee 0x31c45348cce953f) (w 0x271e4e389ce9587 0x346a564c1f914b5 0x1c5256fcaa500a2 0x1d1c3b348e191c2)) (q (w 0x7244a0473d8e7a 0x2b86037890c8e8f 0xe52573c8c50881 0x1cd2574c0230032) (w 0x30ba57ac733185e 0xd442ca4aff985a 0x15cc2bb8c9709da 0x348450c80f28b2b))) (q (q (w 0x286c5a982b91b0a 0x24b250dc2e719e6 0xd02587c34105e2 0x2896587820f144a) (w 0x1a82559cab307a1 0xec4233c46708d6 0x205e40b817288d7 0x30e2587c06f07a1)) (q (w 0x37140ba4b179212 0x2c9e0f4823c963b 0xfc00a81e917ed 0x5cc120823f0112) (w 0xa4c329864102ea 0x5401f863683d3 0x5cc120823f0112 0x1bc32588371bfe)))) (q (q (q (w 0x22647f84e2802b 0xce2292cb270a49 0x7a634a833b03d2 0x2e407f808302e1) (w 0x1a543208e2c8107 0x23fe65880be8173 0x2c9e277815d0231 0x26f259ccafd0ded)) (q (w 0xb6c32688310dda 0xa6c08780b28ddb 0x11c0b381650862 0x4f40048317062a) (w 0x43e1f289008167 0x1b2c493865d1481 0x9da0b3c3e509ca 0x360213bc5c90cfa))) (q (q (w 0x68c0bf429b865a 0x193444c8d768b93 0x19f60a584a48cbb 0xf6a480c4931495) (w 0x13ae27589bd8936 0x24b2525c2df0571 0x341054b3f8792 0x1ce406087869683)) (q (w 0x22c65df88b09687 0x27ea586c4bd1619 0x2d7425283fd0246 0x32ec2fb4b45877e) (w 0x28ce51983ce96b3 0x1ab42208abf07a5 0x334326864f0d72 0x1b3c3ac4b6796f6))))) (q (q (q (q (w 0x22fa5c3c7b30f42 0x1eba5c8c0bd031e 0x63c5004b9d9bae 0x2e7e1d284a89403) (w 0x2eae44a8bcb13ad 0x386a5d8c2f51429 0x10d405a4bbb857e 0x1a3432c8880816b)) (q (w 0x20a232cc1750c96 0x173a414c21d152a 0x1bc5e245cf85e2 0x26fa54ac25b10be) (w 0x238a4dfc6410d0e 0x130452b4bbf890e 0x2f16052828894af 0x8b411a8c79167d))) (q (q (w 0x18942ea83ec9797 0x175c6384bcd89da 0x15543624bd7837e 0xfc431146c58b7e) (w 0x7b60f6852287e3 0x1ba2291c1ab1755 0x37241e4893d0abe 0x2eae24c85b88dd3)) (q (w 0x2fa618a84990b79 0x9f40df857319ed 0x1e5c4af878e97ef 0xd1463b834297ff) (w 0x19a456c86a6981f 0x393c21d83490802 0x1b1c306870f0d6e 0x1eea1a4c35b09ca)))) (q (q (q (w 0x3244251440188ee 0x206419b47bb893e 0x1eac165879a9033 0x305674a87b295b3) (w 0x8f260bca750ee1 0x5d438a4c1984b6 0xb443964c1f8ca6 0xb746c64c338e22)) (q (w 0xfee1c483fa987b 0x31363ab83091299 0xc1c18788170671 0x96c40bc06f189a) (w 0x11d41d08966989f 0x53437f893298a3 0x2c6414446ff8012 0x315e18b831517a6))) (q (q (w 0x105404f80990239 0xc424382fb10fa 0xc6297834f069a 0x277204cc3b5096d) (w 0x7a436842fb8342 0x21f6037825b07f2 0x13c22b2c2c90ac9 0x21aa62cc4d30356)) (q (w 0x303a4fbc2cb13ee 0x2e92637c3430532 0x26a263bc2c9031e 0x46e08b811b0722) (w 0x27e24d4c0c11b25 0x27e618a83130246 0x27e21cdc3e10735 0x122c5ba43e184b6)))))) (q (q (q (q (q (w 0x8646204485890a 0x175c2b08d5693f3 0x1682620c2f31926 0x2dea2d0c6e10e0a) (w 0x3ca641c0cd15ce 0x1c8a648c4791b46 0xe3c69d4c999bce 0xa046a58531069e)) (q (w 0x24bc5c0453184f2 0x9e413f828118ae 0x1dc40c78c14925f 0x2b82234c4690e7e) (w 0x3ac43ee874b19ba 0x2b861e587e90efa 0x17ea60acdf30859 0x315e6878415084a))) (q (q (w 0x249c4d08de70b21 0x1bdc5c5864f0afa 0x2dc001891102e2 0x352c28e80e90f16) (w 0x9e462b84a30246 0x3bc60a828104fe 0x38a41588b5101ba 0x35847044c158502)) (q (w 0x384c7088e6101ea 0x15d42b98c090246 0xb4c4504c9f8aee 0x87c4d0833b05ae) (w 0x10641da86270ade 0xf6c4f7839d0956 0xd641ee868d0d8e 0x1a7c5548a290c96)))) (q (q (q (w 0xb5e22f80cb02e2 0x19404882930395 0x10f4474833b047a 0x190435b89a1183e) (w 0x1b44363821f0d2a 0x2ca42708205043a 0x48c25184a90956 0x3d4065845f05ae)) (q (w 0x8e42c38e111cc2 0x1882048ca57082a 0x128c252895b0a86 0xc5c2a884a88197) (w 0x32e0658d31082a 0x187c0e5c49b09fd 0x374c312423d885a 0x32c188823d0c4e))) (q (q (w 0x2dcc2fc86268197 0x140428d852711a2 0x8f40488e12847b 0x305464f80cb125e) (w 0x2dc13f82810f16 0x3741588cdf0566 0x3a411c802701de 0x1b943a5409196a2)) (q (w 0x24604887228197 0x38241ad869f1cc5 0x48c7088e6101ea 0x16142c18c091c26) (w 0x3bc06e827f0502 0x24407487170afe 0x150c2b7409196a2 0x189c24f83bf046a))))) (q (q (q (q (w 0x8f6158834081eb 0x286c53b83d70a61 0x2d4406e80ef01d2 0xb5e11e82b10502) (w 0x27c425e895b01e9 0x24450d827f05ae 0x374077828101d2 0x2e8a07ac23d16a2)) (q (w 0x2db211ec8a5175a 0x120a16bc3ed175a 0xb5c25e84ed16d6 0x30945b942d78b0e) (w 0x14a429381c11156 0x133c37c43d79b86 0x2c321a8c351082a 0x16141a8848316da))) (q (q (w 0xa0468e83d705ae 0x3bc159827904fe 0xb5e5a88091004e 0xd4c69b84bd09d9) (w 0x2cea1a8c48316da 0x2ce41a8c351099e 0x2d4407782d70af6 0xf5e15880910502)) (q (w 0xe5c3d78c0b1465 0x128c24f825b0246 0x9fc62b87171716 0xf741a98a0f0312) (w 0x14c429786f509da 0x15ec2be83511a96 0x3bc07a82d70afe 0xa0413c80e901ba)))) (q (q (q (w 0xac404883d70906 0x96c3b5449b96a2 0x15fc38b849b0eee 0x2d4407480f505ae) (w 0x295455d80ca8937 0x164437986531222 0x13b41ee849b0e52 0xd4c50786f50312)) (q (w 0x147429783d70906 0xd446a58c570a62 0xa0416b857b0afa 0x3bc06e827904fe) (w 0x3a407a82b10122 0x15cc68e40f596a2 0x22ac5ca42d781ea 0xb5c48184890906))) (q (q (w 0x246158809101ea 0x239207ac14f0921 0xf9a16bcb1d040a 0x3ca1a8c5730502) (w 0x1f8a079cb23090e 0x51c0a843d78d86 0x244002828101da 0x140a7828a82a3)) (q (w 0x24a145c7170122 0x12342ea85ff0406 0x24e0c381891b46 0x3aec0838ddf1599) (w 0x2ca244c15f02ca 0x370c2c340b389ae 0x189431385ef0ac2 0x14079836f098a))))))) (q (q (q (q (q (q (w 0x7045a4858686df 0xa2c11c82790ad6 0x317c472449b86a2 0xa2c11c836f0936) (w 0xacc048835102a2 0x383a24dc28104fe 0x189c24d8b350ac2 0xdbc2fd85d50bfe)) (q (w 0x544145823904f2 0x9fc159809106a2 0x24224dc2b10502 0x14bc468450191ca) (w 0x126c28083110922 0x9fc140836f0bfe 0x8e415880910566 0x1bdc1a8828b02a2))) (q (q (w 0xa2e0488af70502 0xdbe3dc8e190671 0x126e400825b0f7d 0x17ea280cc3f0f91) (w 0x24246b945f99922 0x1bc3b9469f9bfe 0x34e46f984ee8d87 0x9fc2ad85f98bf2)) (q (w 0x2440c38151000a 0x24c43146e58562 0x11c0e086e50912 0x9e413f83110422) (w 0x61c1a181510122 0x8f443140478562 0x24e0c38317027a 0x14158827f0bf1)))) (q (q (q (w 0x24c2ad81510122 0x5440488343008e 0x11e0c382b10516 0xd040fe85810a61) (w 0xa2c1a882811a96 0x6ca049c2790562 0x32c405d80f30166 0x1407a81bb03fa)) (q (w 0x2f32059c3430682 0x24c0598d39097a 0x544048800504fe 0x1242049c2b10516) (w 0x34dc2978385137a 0x197a059c5ff11a2 0xac40598005029e 0x2ce13f80910516))) (q (q (w 0x321a05dc44706e5 0xe7c05d83db0786 0x160405980f3069a 0x2440a8828b000a) (w 0xb5c70940b384fe 0x1d438b89a10afa 0x2dc14080b300c6 0x11c14583510122)) (q (w 0x3472023c1510126 0x11e023828b0afa 0x1d6175852d1a95 0x1d415d8b551915) (w 0x9e414081c105d6 0x19240d94075808e 0x24e61e81d28123 0x1fa2059ca190015))))) (q (q (q (q (w 0x292a05dc7e10c0a 0xd6c08740f384f6 0x1e8c30387f2827b 0x7c45648cbe82a3) (w 0x7be1bc81ee83a7 0x117c108c0c1087d 0x9ee40783da847b 0xaec15c8cbd18b9)) (q (w 0x189c66f84ea8517 0xc5c5798963164a 0xd040dd8b810b02 0x15fc73542b185ce) (w 0x7d469c42d78b0a 0x7dc47f8723034e 0x16044b18a47068e 0xc05f82e70afa))) (q (q (w 0x9615980250e2e 0x15f43d285cb14d1 0xb9c58c8bb7197e 0x36c2012c025017e) (w 0x7d61738d5d0b02 0xaea0fbc1ad1701 0x1e94173802503ea 0xb5c38f857d017e)) (q (w 0x7d60d38d38804b 0xb9c65e8bd70381 0x18fc3fb87128567 0x9216bc2410cea) (w 0xcf2012c71f0aee 0x9e416e8ec90af6 0xbdc15942dd99aa 0x398a159c57f017e)))) (q (q (q (w 0x1f0c2c0857d1a12 0x2fc00182e71632 0xace1598717004a 0x381c6848a770a61) (w 0x37aa17bc2e71632 0x1c5c00187e90afa 0xacc38b80030f86 0xdce04982b686a3)) (q (w 0xb9c1a88cbd00ea 0xace01282b3017e 0x32f4145804706e5 0x9405f828b85ce) (w 0xdce02382ba86a3 0x1c7a1bcc2e71b0a 0xd0411a822d0562 0xb9c1a88047196e))) (q (q (w 0x9405f83790566 0x1c7c2be8cf68563 0xb9c1a882b111ce 0x7d2158c025017e) (w 0x239c15c865119ea 0xde415882811a3e 0xacc05f82e71702 0x18143e34025804a)) (q (w 0x15dc2b981f58f9e 0x9605f80250ace 0xa6014802713a5 0x27ea158c0211a0d) (w 0x18143db42b387fa 0x145c2ef43518f7e 0xaf455280a31392 0xe7e14080071432)))))) (q (q (q (q (q (w 0x145c27e854f1a35 0x2ef2223c281057a 0x1c44397871308be 0x268439087230e3a) (w 0x12461ed83ed0913 0x17641f682ed0911 0x50424e862707b6 0xa045018a1d0932)) (q (w 0x161c20682b10052 0x70468d8d7d17de 0xaf40f98aa503be 0xae42db82a11406) (w 0x2df4244c7170502 0x2a941cf89e1004a 0x76c5bf439f888e 0xa0415e8aa5073e))) (q (q (w 0x3bc24e8490873f 0xa0450e80290562 0x1f32014c4fd1406 0x2804175824b0dda) (w 0x1f045f482a10382 0x27343bf876d0e76 0x8e410785851392 0x48c68d8281004a)) (q (w 0x3bc06e8d1f154a 0xe7c56f80b301d2 0x15145f486268497 0xbac67b8d991322) (w 0x2b7c14081bd0376 0x366469242b19a36 0xa2180c9b70602 0xa606e85810282)))) (q (q (q (w 0x96c0c7882d1401 0x1ebc3b6873b0f82 0x8c463c80290f92 0xc0417081c11afa) (w 0xafc12587170562 0x347c06e80ef01d2 0x2b7c68d81230166 0xa044f0839f154a)) (q (w 0x6fc4964029804a 0xac622e88408497 0x217a180c06f07c1 0x11742704447980e) (w 0x13ae22e84e48923 0xada28bc06f03d1 0x101c1e642b786e6 0xd6c5824373869e))) (q (q (w 0x14c61ad8b668a5b 0x17661a98b231249 0x177e0eb82eb056d 0x2c1c217862f0825) (w 0x2b7c059441389de 0xf9c68f82b90167 0x192668d83e68bf3 0x1cba328c2e7017d)) (q (w 0x272410e465f8c0a 0xf9c00281bf15ae 0x1c8455487108dcb 0x124c27687d10e2a) (w 0x6242b7834d0786 0xff424c81410c4e 0x280c50e8579017e 0xf9c002821d1392))))) (q (q (q (q (w 0x1f6409180e901ba 0x26da376c64901de 0x3742fc86ed0ca2 0x177c5f78c788ddb) (w 0xf9c3ec86e50dda 0x2cc1f38aa50c92 0x1654570464987ce 0x17cc176839f0912)) (q (w 0x16dc6e38bf30932 0x62c38b84fd1406 0x39fc3df81db03be 0x52c32887650016) (w 0x18140a0814f029a 0x2a944e985f90e4e 0x189a0c5c3e70c92 0x35ec24c8d1b17de))) (q (q (w 0x53c0a68a8f1406 0x19244e981f3154a 0x62e0c585f907ce 0xe7e3cd860d0f6d) (w 0x13ba123c24705c9 0x91a172c1a5097a 0x91e2f1872108ba 0x218a244c52711a1)) (q (w 0x62c6af459585c6 0x1d44306875c8317 0x61c58387228bf3 0xc540a58cb48c93) (w 0x192426d8af10ca3 0x238438e46499abe 0x189c2e88b968dcb 0x194425e89dd13e2)))) (q (q (q (w 0x19240c383e715e2 0x16d2324c7d91abe 0x15e45fb46518b96 0x186e003861a8ddb) (w 0x102237ac19d11bd 0xd341b24409921e 0x15960c7856486cb 0x21f2374c1bf0dd1)) (q (w 0xf1c5a246f78326 0xb5e2ee82d6878f 0x632097c333025d 0xb846e6418d8bc6) (w 0x139e273862e8eff 0x13f2317c47b1a21 0x10345f9845306d6 0x29240b88721016e))) (q (q (w 0x34423fbc64907ce 0x11544c2487d8902 0x22862068d110b72 0x3812452cdf10f21) (w 0x35dc53a85eb0022 0x35c63240118072 0x1fe4302880691bf 0x108c042827691c3)) (q (w 0x255407f82a90522 0x191c23180c105a2 0x1adc37d86bf0d0e 0xa4622e870684ef) (w 0x357a211c1371261 0x147c31648ff9422 0x39ca484c1c91207 0x303c67b85d304ca))))))))) (q (q (q (q (q (q (q (q (w 0x357c1898345045a 0x1892487c7d907ce 0x3122488c3151756 0xe54468492f88ba) (w 0x6bc08a811307ee 0x160428685151256 0x62c1a0858319ee 0x31cc27e85cb121e)) (q (w 0x44e3ec83e71222 0x189a08ac8db17a5 0x13f408a81131a9e 0x174c189831500a2) (w 0x44e3ec83e71222 0x7fc1b680810055 0x15bc1a0834d1106 0x161446d824d03aa))) (q (q (w 0x2fbc6a78cf70af2 0x28c313800b0462 0x23fc0c5811317d2 0x174c189831500a2) (w 0xf9c3ec84371222 0x53c18d41139abe 0x33441789fa822b 0x189424c831483ab)) (q (w 0xf9c3ec8d5f0b96 0x21fc396431b8e5a 0xc6e1f3831b0fb2 0x1dc21cacb1702e9) (w 0x143625584bd125e 0x1f642e886f906a5 0x1c6237cc3e70b72 0x243e16588db8316)))) (q (q (q (w 0x7b2498c9610ecd 0x17ac19b837d051e 0x96c418868d0bd2 0x30bc326864b04a6) (w 0x3340378dff1232 0xc543298ac092c3 0xd3450249638e0a 0x7b237cc3cb0df2)) (q (w 0x145c37b82d504a6 0x20c45bd85e70f0e 0x1bc36886c90ca6 0x235c498845d0922) (w 0x25843d941ed8bc6 0x7b4286892f0f1a 0x12f41ba85830e2e 0x140c37c84ab11a2))) (q (q (w 0x16e42df85bd09fa 0x1f64324818b07ce 0x7b618d811311fe 0x7b424c83151abd) (w 0x89c14b86b28a1b 0x1bc48c8961066e 0x192c34688c3038a 0x2dea113c0cd1bfe)) (q (w 0x20bc52440118022 0x89c33381ce8bcf 0xd6c0f38353075a 0x35dc220833b002e) (w 0x192c44c86b90d1a 0x116406685e70c9a 0x192438e81d508c2 0xff418d8d5f0226))))) (q (q (q (q (w 0x1c641f381ed0816 0x48c25240178316 0x194c08a8a490756 0x110403786bf0e2e) (w 0xf2c6af86491906 0xd3428681ed07fa 0x5e46d80cd002e 0x160c0e188c30e2d)) (q (w 0x33428e87250a36 0x17a208ac35b06aa 0x16b400b811512c6 0x19241f386250b7e) (w 0x7b418d8d5f0fb2 0x23fc38a88db0a1a 0x1c740c5831b1c16 0x1dbc27640178226))) (q (q (w 0x44e089871c822b 0x115408a8ced0635 0x5c38f83e70fb2 0x17ac41c8a48802f) (w 0x16e425185bf0246 0x19241f381d507fa 0x1c6400b831b1abe 0xc6c0c58e0b0316)) (q (w 0x1a1c00840178226 0x30dc4fd86bf0ca6 0x17ac2df85b907fa 0xc0c32483e70b3e) (w 0x236c16580cd1abe 0x390a008c31b0226 0x29d421f80390026 0x1adc19b8b7b1492)))) (q (q (q (w 0x1bec34a86530d0e 0xf9c2cf80110e0a 0x3346af83030c92 0xc6c08988db0596) (w 0x1f6425e831b19da 0x4647f8715002e 0x4e2df840d0b71 0x1c8437d80178bd6)) (q (w 0x2fca089c3e70022 0x73c28181d589fa 0x18cc33182a70476 0x44390859f0caa) (w 0x7541f341cf87ce 0x1c5c2c180110e42 0x30c06481cf04ae 0x192c45c817102e6))) (q (q (w 0xcec19283290226 0x5a089c649066e 0x1c84089868f1062 0x35a200bc3e70022) (w 0x1fdc0b880b716fe 0xc7c00988ba8227 0xf9c00887210c92 0x53c0a68a9a8027)) (q (w 0x5c405b8d6908a6 0x16fc2f587050ca6 0x10345f985b909fa 0x192400980170f0a) (w 0xf9c0c580110e42 0x259c1d18952802f 0x13f41b18857079a 0x2fcc6888835089e)))))) (q (q (q (q (q (w 0x1c843ec80d3081a 0x1154069c3e70022 0x284438a4017802e 0x21c454e8d68839f) (w 0x21431941d5881a 0xaa455181e701fe 0x75405b80db0556 0xcec0e78e791cde)) (q (w 0xca434a86470d0e 0x17ac45d8705064a 0x13f422a85bf0026 0x10345f980d30b72) (w 0x4439086490b3e 0x243c00b83e70316 0x52417185f88027 0x3ac072800b1422))) (q (q (w 0x10345f984fd03aa 0xf9c00887210fb2 0x216204800a802f 0x17e43fb84c91662) (w 0x10343ec8e791cde 0xf9c0c580110e42 0x1d34089874e839f 0x1c1432981cf15e2)) (q (w 0x16e422a85bf0bd6 0x1c84324840d01a6 0x243c1f3818b0022 0x303a009c013002e) (w 0x239a00bcccb0352 0x303c229810b1256 0x160c189851519ee 0x174c5f984fd01a6)))) (q (q (q (w 0x44390840d0b72 0x44e3ec83e70316 0x20c457c88b11141 0x1fdc1b5864d08a6) (w 0x1dac0a7814d0016 0x13f42068a11062a 0xf9c008872117e6 0x62c2f181130f0e)) (q (w 0x4e18d8d5f0026 0x3fc3d98155066d 0x1cfc34a86470226 0x31243828ac70eb2) (w 0x21fc18d86490bd6 0x35a405b845505c6 0x1f6425184bd0956 0x4c09189ff08ea))) (q (q (w 0x10342dc85bf01a6 0x44e1f380110e42 0xc5473c82d11545 0xc6c4ff84750226) (w 0x4c091840d01a6 0xf9c0c580110e42 0x34e0d684ee8027 0x44e0a581a710f5)) (q (w 0x6f405f82e703a5 0x14a45a58d4882ab 0x5560aa80bf05ce 0x31e20c5cb19017d) (w 0x32f465f8341135a 0xde417381bf0376 0x160c3bf41cf817e 0x352a0e9c0bf037a))))) (q (q (q (q (w 0x2c28981c11b1e 0x941e586ff1d92 0xadc0ee81df03b2 0x388c2bd80bf05ce) (w 0x2fc14582f683ab 0x310a0eac1d51c46 0x5543bf81c1197a 0x76605f82e714b6)) (q (w 0x175c0e0823519f5 0x76415b8c8903e2 0x2fc0ea82e70316 0x13a428985fe83b3) (w 0x7c40ee89ad0c4e 0x2fc17382b71702 0x78a0ecc1d903aa 0x30b416b89ad18f2))) (q (q (w 0x242c1e581a70e36 0x55412880bf03ee 0x940ec871703aa 0x2fc17381c30686) (w 0x78c0e7826a83c7 0x73e0ea81d902aa 0x74e65e81d30381 0xb9c0ec8155039e)) (q (w 0x2fc58c81d5017e 0x74a0eac599039f 0x62c0aa80bf05ce 0x23920aac1cf0b32) (w 0x7c412482dd127e 0x62c05f82e7056e 0x2f9c0ef800b02aa 0x7c412482dd127e)))) (q (q (q (w 0x62c05f82e7056e 0x72c2c341d382aa 0x346c11a862703a6 0xb7449f81c1062e) (w 0x55415b81f10492 0xb9c01283cb0316 0xc6804025817e 0xe0e78723004a)) (q (w 0xadc0ea8cbd0125 0xe05f82e70006 0x2fc17385750679 0x9a456d40258006) (w 0x366a049c00304ce 0x920aac35b0c76 0x1ea2012c00304ca 0x99c012809300ea))) (q (q (w 0x2c6400180bf0ace 0x17342874003817e 0x1cdc16d87aa804b 0x24e0d488ce80eb) (w 0x16f205fc5df0381 0x23a0c5c411050a 0x23e15682ab051a 0x1e120e5c9310ef5)) (q (w 0xb2c3ff41cf95b2 0x1ee20e9c7930f72 0x1ed43de87391076 0x1c8a0eac7b30f5e) (w 0x361c3b841d99872 0x1f3474d842883c7 0x79e3e287c90e76 0x1f220f6c1e90d61))))))) (q (q (q (q (q (q (w 0x20ea0fbc77700de 0xb2c4b8422785a2 0x9262c287168477 0x21ac16588b9156d) (w 0x129461084a88517 0xb5e6658cb4851b 0x230422042dd8f16 0x38fc3e442e7855a)) (q (w 0x1e3c066877285ef 0x1e1430587948637 0x1e8c29685b4863f 0x15dc2ba8c730f3a) (w 0x1b1c34a86b70d9e 0x66c4f785f90da2 0x2b1c55182af0992 0x15cc247847d073e))) (q (q (w 0x12f448382bf08aa 0x17045a585cb0ace 0x1e62157c52b0956 0x121c597433d9786) (w 0xabe1578e2286f3 0xabe15788d11c45 0x1c5a1d1ca5310fd 0x2d0c2c6857f04b6)) (q (w 0x1bac21d844107ae 0x141436f86d90d7a 0x66451543ad86b6 0x1fb43da87df0eb6) (w 0x1c7c4ba84f7075a 0x7046d482e105e6 0xe8c390857d07fa 0x27cc28e8d6b0a4e)))) (q (q (q (w 0x17042e5890711c6 0x1cec060870685e7 0xeb64ca87c30f12 0xf3627089ab09b9) (w 0x1ecc39f8195170d 0x1a5436383cd0eb2 0x1d020cac6bf0d6e 0x2c0c21e878f0182)) (q (w 0x12641d68195079b 0x2ccc1d183fd092e 0x12ac2e081bd0b9e 0x65615f84bd055e) (w 0x704175854112e9 0x15f4390842d032a 0x15ec247847d071e 0x12ac2b182f308aa))) (q (q (w 0x23442e085cb055e 0x31e46af84bd0aaa 0x1c8a0cac4c90b82 0xe6439142af89c2) (w 0x1d2c303873685e7 0x6560ca8e22871f 0x1eba1ccc41708dd 0x2b8a1d1c7b907ca)) (q (w 0xea438043ad8752 0xf5e4f6840d1476 0x105e3a886070ec9 0x388a1d8c3b10d49) (w 0x6562e081951b66 0x10ec61b8c7b0635 0x118621d8201087a 0xf943e28c8d0f99))))) (q (q (q (q (w 0x2354581446f8b1e 0x6744f145059992 0x13941f184ac833b 0x31c4a243e389c2) (w 0x1c82167c2cf019e 0x12b622a845d1a22 0xc5a286c1410de1 0x1aa46cd450f849a)) (q (w 0x3344e045138a3e 0x328438f451586b6 0x2ffa293c7190e4a 0x25743fc45298d12) (w 0x3292296c7b70f22 0x1caa265c4cf0996 0xa7c08c454198f2 0x172c4f94599823e))) (q (q (w 0x170613680128b5b 0x1c622e7c2f71459 0xc4e745df8006 0x12f459a83e68bcf) (w 0x17a44bc8d1a8bd3 0x14d442984f28bd3 0x61c19582948a6b 0x18ee0c78710852b)) (q (w 0x318a324c2a10c49 0x9f46074655800e 0x360a331c315062e 0x169c21e4667818e) (w 0xb922d3c6b71172 0x9f400942e5942e 0x288c3b8427d87ce 0x2c6c58546898f1a)))) (q (q (q (w 0x1041d78b608d4b 0xbcc4f1855a8083 0x2b2464a43af830e 0x10b2354cbdd0382) (w 0x172c5df88e30906 0xce1018032885b 0x1c740c785230e21 0x4dc6bf89e2831f)) (q (w 0x1fcc196875a8407 0x13345d684ee8d67 0x1fc427587de899b 0x10a439f46f98fa6) (w 0xcec12882368853 0x4c1408d5e846f 0x96c3bc470187ce 0x1d462be87008e6f))) (q (q (w 0xb6c231883310bd 0x1de62be8d5e8edf 0x26ba3cacc751475 0x224466447a994ba) (w 0x36ac27747f790be 0x36c2e4482f89e2 0xd3c2398d228b93 0xe061c08a3c88e7)) (q (w 0x2c8c1a980250895 0x20ce75c87de804b 0x33a241cc1a119c1 0x18b43f3483b834a) (w 0x1012316c78d0e7e 0x219234bc67b0d2e 0x2e921f7cb0907de 0xf9a429c2d104da)))))) (q (q (q (q (q (w 0x36d46074871973e 0x22544dd89d690ff 0x22562648d149123 0x22861ad845d087d) (w 0xe5c2558089079d 0x127a044c4a90946 0x192c1cb86c71c3e 0x22409181731466)) (q (w 0xede1db885c9177 0x237242ec6b50c4d 0xb4415541338266 0x84623182109183) (w 0xae246ac1af105d 0x10e41e842ed85da 0x76c0ee818c8873 0x7760d787ca83b7))) (q (q (w 0x211a3e5c4bd0949 0xc56148db88be 0x36cc265890691bb 0x238e6b689ba8997) (w 0x1caa472c4d309dd 0x13240b248e792ea 0x242e5f9872a91ff 0x2402487cd2d18e1)) (q (w 0x1c62480c56f069a 0x9b457a8715174a 0x934287831302f6 0x5ee0c3872100c6) (w 0xac2b7834d06d9 0x28c5f4800b0c4e 0x32bc651424d8622 0x1bec21f872d0e52)))) (q (q (q (w 0x29d434288b90d7a 0xc39e87210e32 0x219c01583550e2a 0x204126831504da) (w 0x16fc4418003057e 0x7fc0f98c710b96 0xdb61a08d7b0382 0x24ca126c24d0309)) (q (w 0x9340bc83150d16 0x5ec127821506da 0x7042e581f303fe 0xd0415f888318e2) (w 0x15e42c2857f068a 0xc2c189c91af6 0x36cc24c865082f7 0x12642d8862483e7))) (q (q (w 0x189c2b58a0483ff 0x187c262805e849b 0x7fc2da814f049a 0xc4c0f9892b0352) (w 0x27240bd820f062e 0xd141a080030b0a 0x174c63f405f8afe 0x98c13081c117ba)) (q (w 0x31c202fc05f04ca 0x4a0bdc2650afe 0x7040bd829d0cda 0x15e4487417b84c6) (w 0xd045128b3f042e 0x5ee02f800302f6 0x17c0bd820f0495 0x84c1f3405f8006))))) (q (q (q (q (w 0x333a0bdc0030496 0xc43a822d0b96 0xd145e589ce841f 0x85e0df80030686) (w 0x189c6d989ad199d 0x12f4125c1bb0006 0x2ed2126c17b00be 0x24ac6014265835e)) (q (w 0xc132824d0ace 0x68c0a58662849b 0x209453a426582f6 0x1c8c22e87190bd6) (w 0x9b42df872d0e2a 0xbe411a83130c46 0xd0c1a28c0f057e 0xc12681bf0e42))) (q (q (w 0x288c38c436d84ca 0x24bc391450f8e2a 0x8c611886270956 0x1c84287826d0626) (w 0xdb40c38265049a 0xc5a2b5c003057e 0x1c842b581230462 0xafc1b68187049a)) (q (w 0xc5c091850e8463 0x16fc488887504da 0xc0bd87210462 0xafc1b6818704ca) (w 0x1c8a118c2f90e5a 0x192c363872d0922 0x12ac38a80031bc6 0xc5c3138c790246)))) (q (q (q (w 0x8c41a0822d046a 0x1c84132836d030e 0x6ca118c24d02f6 0x92c11ac15b17d6) (w 0x85c126805f1806 0x5ec118820f062e 0xbfc11a8db28497 0x93418b81bb037e)) (q (w 0x8c410782170496 0x1aa20bdc00302f6 0x31c427d89750a92 0x5ec00185cb18f2) (w 0x13240d9420f8ace 0xc4968c0f097a 0x8c62eb8217841e 0x6f414c89ad0681))) (q (q (w 0x188c02f8217046b 0x2c210bc5670462 0xa8a058c435012a 0x13a40d9424b85e2) (w 0x32540fc81fd0c02 0x56c058824b0382 0x85c18a831310fe 0x2f3a058c17b0462)) (q (w 0xc4968bc50a96 0x8d42b38c710c46 0x56e2b386231422 0x2410e8b9f15d5) (w 0x25ec5e28311000e 0x56c2eb892d1422 0x5ec02f80030162 0x152c57d40b1841e)))))))) (q (q (q (q (q (q (q (w 0x1754313805f19ee 0x83c001892d0c4a 0x56e0bd80b1166e 0x7e638880c10e31) (w 0x2410e854b094d 0x56c4bd8bc50622 0x18943138b37125a 0x17c001820f0162)) (q (w 0xc4e340b182f6 0x356c481872482b7 0xc39487110e5a 0x17c39087170e32) (w 0x396210bc0030162 0x187432682051132 0x30b2118c1c902ea 0x177c39282310aee))) (q (q (w 0x17c38b8187042e 0x1c5400181a70e7a 0x1ba44e74235834e 0xc10b82350686) (w 0x31c211ac0b100be 0xa846e483c90a8a 0xc1a189cf0dd2 0x92e058817b00be)) (q (w 0x1f7c3f1851f0c59 0xbda126c7e7181a 0x30cc1554265908e 0x1d1406087928547) (w 0xc0fc872085ff 0xdb611a872283f3 0x10fc35f86870545 0x1f32151c1c906b6)))) (q (q (q (w 0x1f321e4c2d10aee 0x223c37d857712ee 0xf2415586851172 0x1c5c0c381c90546) (w 0x8d405887d1042e 0xdb40fc805f0e42 0x1c6438887250496 0xa7463841f98006)) (q (w 0x7e210bccf71732 0x240467d42358aea 0x5ec63882170ba2 0x15ec02f82350162) (w 0x15ec414421783f2 0x17c38a814b17d6 0x7e60fc800302f6 0x85c0fc816b0121))) (q (q (w 0x24612580b100be 0x7c40f0857504d5 0x5ec44183410006 0x149a058c09100be) (w 0x15ec2be8c99185a 0x7863908d2f0e2e 0x19343c68c0d17f9 0x26f41ee81711136)) (q (w 0x48c05b80fb003e 0x138460641f18956 0x192c33986c70482 0x26f403181730c9e) (w 0x7c408e8455101e 0x146c2a985870e2a 0x12ac0ae8b290b5e 0x1c5c0f086270c46))))) (q (q (q (q (w 0x48c0d1818704a2 0x9ac0fd81fd0162 0xc4c0ff826d17ce 0x17c5db8003125a) (w 0x220c1a181af0682 0x28b2058c09102f6 0x1c5439187191bca 0xd541a181870006)) (q (w 0x1c84496820f0162 0x48c0d181af0006 0xd0402f8343176e 0x2c60bd80911106) (w 0x1d5c3688ca909bd 0x30b43918b4d0956 0x15142be86271932 0x2c4102805117a6))) (q (q (w 0x1c5c390826b03fa 0x61c1a0825100be 0x220c1a181a3035e 0x146091809102f6) (w 0x70467b831107e1 0x14413485730b26 0x17c0bd88830682 0x356c34040518122)) (q (w 0x33458e8c2d0b02 0x1c5c38a80030e32 0x9b418b820504a2 0x61c0d18051062a) (w 0x24444183410686 0x146390805f02f6 0xa1c05080a50945 0x17e00984bd12e6)))) (q (q (q (w 0x7146bb81eb0481 0x193c339864d1132 0x367460d8db88123 0x288a058c003130e) (w 0x12f4251417b857e 0x16ac2de872a838b 0x9ba0f0c3fd09ee 0x2c8c6f041eb84aa)) (q (w 0x7e65918ba083e3 0x1c009886707cd 0x195439541fb8012 0x1d0c302874a83ff) (w 0x85e30287ea841f 0x8d60fa835b19ba 0x1c52125c59b0e71 0x15840fc42698c76))) (q (q (w 0xbc45eb8c9300a2 0x9be206872a84d7 0x1caa151c5d30e55 0x16d439542f18b6e) (w 0xf262dc872a86db 0x1caa1f3c5bb0e55 0x16bc39543f190ce 0xa262cf8288881b)) (q (w 0x1caa253c5cb0e55 0x167c20a440b8816 0x1046208872a882b 0x1caa26fc5b10e55) (w 0x173439542818502 0xa16142872a89d3 0x1caa141c2830e55 0x167c4ad44fb933e)))))) (q (q (q (q (q (w 0x15162cf896c8a1f 0x1caa2a9ca670e55 0x28fc395456b93a6 0x160e553872a8adf) (w 0x1caa2c9cad50e55 0x20d4395459b93d6 0x16be2cf8b1e8b57 0x2bea2d8cb5f0e55)) (q (w 0x296439545b58b3e 0x16e6577872a8b6f 0x1caa2ddc59f15f9 0x2fe439545bd971a) (w 0x17365fa872a8b97 0x1caa10dc21b0e55 0x301439545d197ca 0x17565f1872a8ba7))) (q (q (w 0x33322ebc59f18d5 0x311439546018b3e 0x18b647c872a8c3f 0x1caa31dc9910e55) (w 0x30d439546559a22 0x1a0668f872a8cdb 0x176a354c59f1765 0x2d9439545db8b3e)) (q (w 0x1d0e5f6872a8dd3 0x1caa3f5cd510e55 0x35f4395482996b6 0x219e6b7872a906b) (w 0x1caa43acd6d0e55 0x2b14395487f9ad2 0x13fe2cf84fe9137 0x322a47ccd6b0e55)))) (q (q (q (w 0x34f439549018b3e 0x243e695872a9207 0x1caa3fac59f0fe9 0xfac39546998d32) (w 0x28e051872a87d7 0x1caa488c9ed0e55 0x215c395493193fa 0x254e4e8872a90af)) (q (w 0x1caa2d9c5b30e55 0x276c395495b9736 0x24b62cf892c92bb 0x1caa328c6510e55) (w 0x167c4bd4907920e 0x1bb6376872a92c3 0x1caa018c59f0061 0x45439540298052))) (q (q (w 0x258e552872a822b 0x104a059c0b30e55 0x21f439544138b3e 0x32e2cf80ca90fb) (w 0xa324b6cb890e55 0x2d5c395428d8b3e 0xf5e1eb872a92eb 0x1caa4bbcba70e55)) (q (w 0x167c18f46638cc6 0x16b62d6872a863f 0x1caa256c4ad0e55 0x62c39543ad875a) (w 0x10b6216872a8317 0x1caa4bccbdd0e55 0x18bc3954025804a 0x25ee5c2872a8c5f))))) (q (q (q (q (w 0x2f124c8c9e70e55 0x1e54395499f8b3e 0x167e2cf88708f2b 0x1caa239c4730e55) (w 0x132c39545338a66 0x21c6471872a8997 0x1caa0f9c1f30e55 0x393439548e39d16)) (q (w 0x3ce079872a9357 0x1b9a395ce0d0e39 0x4c417949ad844a 0x26de0a58c668263) (w 0x125422183910055 0x1ec18b43919a6a 0x110e2ea88ec80f7 0x1ec0a189b71519))) (q (q (w 0x50e137893280f7 0x163224ac8cd02ed 0x1dfa0f7c58f03de 0xf9450f41bd837a) (w 0x1dfe07c8e688bab 0x16d2476c25b0a2d 0x1c5a2dac49f084a 0x26de005807780ee)) (q (w 0x26f60d381a51161 0xf161a983c502c9 0x13c41e2843102c5 0x68409b84bf05f6) (w 0x11c42b983f2878b 0xeec502835307ae 0xfce488887504de 0x2442218c1370de1)))) (q (q (q (w 0x68421849c78742 0x6b426684d08863 0x189c2b08a16899b 0x6b40698209139e) (w 0x18ac62c420989a6 0x18ae1d08d1489a3 0x96429081c70ced 0x1486395892e838f)) (q (w 0x22e41368beb182d 0x8dc3468011158e 0x148415287b311ae 0x188c2df872d054a) (w 0x24fc11982f30ae6 0x15a40dd81bf04ce 0x8ce25e84c90956 0xafc2df892f158d))) (q (q (w 0x206c60181870c46 0x8de390856900a2 0x223c2ce83dd09b9 0x21ac42686850a3a) (w 0x14fc3db42678596 0x377416780670486 0x1a1c36c82c5055a 0x1b44363892f0c82)) (q (w 0xa5431184910b7e 0x441368267073e 0x15cc26484ab043e 0x15e438b81c908ba) (w 0x298a10fc35b0ad2 0x2654133c92f0b7e 0x6641334295973a 0x87c3ad87b50596))))))) (q (q (q (q (w 0x1cb411b8723052a 0x8cc2b985770aea 0x132425582a50e42 0x25bc4cd4199897a) (w 0x22d40058365129e 0xc5c1798beb029e 0x1d0c38b8251127e 0x16742bb857904da)) (q (w 0x15d405b809d12b2 0x34a447c88751216 0x2344639819904de 0x15a40dd81bf054a) (w 0x189c26284bd0992 0x6662b485410ad2 0x66410fc5731cd1 0x8ce03d80508333))) (q (q (w 0x1c8a11bc2dd0ab5 0x132425e82679752 0xb160c38342852b 0x180473442cf85e6) (w 0xbd417c82ef0382 0x12f414a82f3059e 0xb760e28594859f 0x360412d89370d21)) (q (w 0x393c20d8b0285df 0x21fa1cfc6b707ca 0x148648580a3013a 0x17cc2a2453f8b96) (w 0xb601681168a8b 0x1f0a08bccb90f85 0xc8c3df4569879e 0x89410643239822)))) (q (q (q (w 0x162e1ee858a8af3 0x165637281dd0bb9 0x1c722cec09f1165 0x12fc41745cb84d2) (w 0x206e48d83388cef 0xfb4417ce690815 0x125c1ce8dd090eb 0x15f4040887507b6)) (q (w 0x27c07d801f004e 0x6fc14448758ea2 0x23e618b8315043a 0x1e6a49bccf9100d) (w 0xd0a191c3231822 0x109c0b1493f820a 0xde4439861e929f 0xe2c1c481210cc6))) (q (w 0x130c26484c707b6 0x253c20a8163092e 0x5044a1801286f3 0xebc65a893f06f2) (w 0x13f443a801b0102 0x3ec00f80270afa 0x61c3a88581013e 0x37)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1581239),(8,15704932439),(9,1917106),(10,124836680667673518697349151),(11,106114348982425),(13,7896156836879121178657),(18,75264155635162102235725938),(20,102816619053134),(22,55616823422429918951276679),(24,9187428918740993122419),(25,15637487750),(32,3911074576429740081158),(33,20771479608897131179524977966769889294),(35,1121499123834839191),(40,139102583791803),(47,1139539363686203574),(48,130303671771274),(56,9150666050926625734753),(58,9150422813657874776121),(59,87420772081710),(61,118210050777247),(63,113261375897743),(64,963870386419859607),(65,708186330525489717430808944659),(66,1053963273177809030),(68,63474287563835883835883534),(70,6937411062853300203674309803769935),(71,6287829244992428595538186706436102),(72,86743637538542289527496718),(73,869290946961055897),(75,116560246309013),(76,4575211411230239031324),(81,124255217016946),(88,557137702810698355130053640344),(89,842273745766760562),(90,995394484165582994),(92,1072111387911702669827462397966),(93,138554170409056),(95,9187320822455069933703),(101,138548666589208),(105,1013430876934512797),(112,64986847178257875707592855),(113,8523224525001301680266),(121,824258247879999602),(122,102816619495563),(124,16980467917),(135,34155733468823776454246414),(137,1013430875390959775),(138,9335065932173967745138),(139,8265105228602035347534),(141,66800678634040638034854036),(151,517249968773450285720801619279105248075823),(152,8265006123571911745569),(153,788217906391654539),(156,824246153520562329),(158,279805582297415733729370046478),(161,8634044613675988369522),(168,138553901662310),(170,31435871731116696058249230),(173,9150666030585056854168),(174,121508115734677),(179,42041784819369028507202486142413168672),(189,55916029138370894235951130),(196,864778000343957537),(197,1017931725836279922),(198,1035928528602734689),(199,8892344059007814869023),(202,2039994),(203,58035339135439730027274273),(204,139104395567159),(206,87421711753358),(216,1049465170840576134),(220,222104838832168),(222,9335174029561080242357),(226,139103322128538),(227,4169428075403597389838),(229,9150449851754554531870),(231,9150449853955188408377),(232,136349643120727),(233,9150666030035837517881),(234,41210936217157393979016444960349552672),(236,12323433909682220646414),(237,824254950284402785),(238,1013424279059439769),(240,97863179329587),(241,8265069173412978876431),(243,41210936217151951820151936521968410656),(244,130868618266211813188427790),(245,2292058378761886241077369967296518),(246,101249935685653398408126478),(247,7464223873909382567510261274902572),(248,626472924366146531271154008233),(249,1139547610090266738),(250,138554170261582),(251,8855364983772758269967),(252,9335174015815440072885),(253,15705006227),(255,8486470661086043594866),(256,8486430102296889712670),(257,87971601817735),(260,76473708689101886483497117),(261,32340684347767820887670790),(263,138554169819160),(264,12618117929805699014681),(267,128658296512614),(269,9187577556224219463794),(271,1974387),(275,299615645461932311582196629529),(276,614090803336724210853124243608),(280,463020706561940834398324834318),(281,1139516821147607199),(282,9298212981920081043527),(283,123157450309665),(285,36572404390318332344270870),(286,12618009843414642122777),(290,131953878524016),(291,8634085150472828559449),(292,1695790),(293,1008911879848075288),(294,5030631862445970836595770831593519),(306,2676402517830830543467554402369686920184979478),(307,123155772538913),(308,86871619674145),(309,9335174029558597247157),(311,14430134386),(315,6957173539756478022558477596229657),(317,8154438275511772299406),(318,15705006261),(320,102816619585650),(321,100617327632498),(322,102816350888050),(324,819754100241612915),(325,626464155262989642046305091622),(326,963881381267652723),(328,61056436032702362929070102),(330,139103053217825),(333,96718677764131256539545629),(337,139104664068210),(343,1585390220311461920),(344,113643491678320666228826199),(345,63774084003459423694700566),(346,279803768576640410460558196758),(347,1121499123901980838),(354,12953518113),(359,1139532212229529633),(363,8265010639266368397345),(366,9334998362782501650465),(369,139102315061402),(370,1139534414474371225),(371,26297162157928486757777430),(374,1121496924475826326),(375,34156139369243294849949728),(376,134155586650226),(377,123158188490785),(379,8855473096552094556231),(381,1013430875927601309),(383,8855256894083166822423),(384,463043376061025054576750100511),(397,8486322015906839584791),(399,102266796138550),(400,8486466157489234174016),(401,1135012671697158205),(403,1842040971433844776),(405,12550668447),(407,37478951172067865624117276),(410,11806425149670160793647),(414,138550948839478),(420,18943588268311194510422012578471608343),(421,216059672625224),(424,138554170146880),(427,3579060206902842753046),(430,827042477460455760500823244872),(434,118210990121095),(435,1040450275608486038),(438,134155586912370),(439,792357796324581029851909455904),(440,34154552733070276633559054),(441,139102651064474),(448,8486475169637500330190),(449,106114617417881),(455,138550948593688),(456,41210611666414574669019477041283711111),(457,58337496888945382551404692),(458,279803768244540444497489870862),(460,103972048137830297382748184),(461,99740549559793661296336906),(463,8376924878735887951176224853385295),(465,8855365002463449587776),(470,1058464120469282930),(471,123158188376097),(472,6774587279018611141592577993146438),(473,13245271208861257801798),(475,37480722275687667310362664),(482,123709622050973),(483,71636418373601597629653014),(484,134154512908402),(486,846820506821127387566534443087),(491,1058466873208397938),(496,463043376060961994285355622414),(497,123323420671523352985853984),(499,1099002567986659442),(501,8302003222002040750194),(502,123709286916303),(503,1085491219684491424),(504,842271545871089778),(505,990910129548935282),(507,131956429430990),(508,12987016787981905813536),(509,1080987070435565772),(511,34759827421229969580310534),(512,1139539913442271447),(513,1013397337870090382),(516,128657626120331),(517,14295916658),(518,134705409581170),(520,118211661160562),(521,9335156006915562274931),(522,963886882650996851),(523,138550948626460),(527,1121520016837697739),(529,87421711753366),(532,37221467107853044957138850601087918112),(534,76473745564587181741637746),(536,15100797085),(537,9298194954326089850951),(540,100948589850123809736286222),(545,842269347921576050),(547,279794095989347741577211330592),(550,972895731307823254),(560,846820507706706249576388157522),(562,100949475365906288218857486),(563,1837521980254421017),(564,1008911880251703329),(565,15052980064444113051673),(567,911198830801286066893874798640),(569,9187514494833447780466),(570,119311441690777),(577,136904298930380),(578,1139539913442271385),(579,136903761952921),(580,1139547610560651485),(584,12987052816778924843040),(586,16624574865262352122691598),(589,9298239982621621100591),(595,139104933027954),(598,608052477799702617),(603,4575211411229903487004),(609,14832697501),(613,9335174024612942643314),(614,1121520016166494365),(616,9335065932173229138073),(623,134704335839346),(627,1139534415347245265),(628,136905641074802),(629,12987052816778589241376),(637,118211057238130),(639,1062978718233084019),(640,8855365002462174257199),(642,279805582297415733729571758112),(646,123707608793245),(647,1103499570611110003),(649,299615645461887276137289482254),(650,257522661221303457866307723295),(651,130869134851607621483626527),(652,9298086856938037305359),(656,124259243548786),(657,132506251927705),(658,6125540257300004097690147737665578),(659,569514684465991779837639254030),(660,7626800098753644282063944331755574),(662,792356587177400500631468638240),(664,544724750335511681091605094414),(665,118207097659506),(666,9150666052578712027296),(668,9298023790046486437952),(671,1017931725769457778),(672,139104932954226),(674,1103501218133999731),(681,9298276030116244635762),(683,13577366650333239574576),(684,136902150955161),(685,123158188507169),(686,37480722275694266527842348),(690,2398324453952106733582),(691,139104932995265),(692,100953571006960863132860430),(693,842273746773524594),(695,139103322153074),(696,113810125013131),(700,10994750418568285085706),(705,1121520016703463538),(709,1657439569421631592),(713,1139534964968824946),(714,8301971694052581802017),(715,15704998003),(716,7969808679346279465096),(717,124259646742642),(718,950373331500195983),(719,115462613713011),(720,130568453148416927244681254),(723,1022573837773095336522956595222),(725,118761685827698),(726,1139547609419292786),(727,8523233532200489115763),(728,1139547609486778482),(729,9187537010630480781426),(730,990911229396074611),(731,9335174030109561127026),(732,9335043409226081976434),(733,1058469621853167731),(734,16980287602),(736,1916979),(737,62481180038146773838011431084240601135),(738,9335174018564420599962),(739,1292558934397468686),(740,968380033428308121),(741,105563720712225),(742,124259243827314),(743,39881505337821465426856402930716893210),(744,1121520564580032626),(745,75263971167721363864731762),(746,34155733468823776722993184),(747,6899915549564329934963),(748,9187446939189165613191),(749,1139547061005746291),(750,86871888822305),(751,1581110),(754,19647258394225192691089440),(755,1116998822540869784),(756,1139534413333717165),(760,15436898511),(762,129206240559238),(764,128655343976476),(766,1121530463204868153),(768,1139547060938580083),(772,13577312604388730609711),(775,1837536825339363386),(777,37783396393906147640672288),(781,8486470650642897944723),(782,14206428078128464511811598),(789,1058466872469971101),(790,1139547610090455154),(791,1013428123927109746),(792,1013428127820030159),(793,34456525915544702910005266),(794,222652312666118),(795,224851335921670),(796,224853617901608),(797,9298276030114096889970),(798,34155991687204313848217632),(799,3514655),(800,3547439),(801,3449113),(802,3514649),(803,3547417),(804,139102986379445),(805,3383583),(808,1139547610090717298),(809,3547423),(810,118761685311602),(811,218256548134952),(812,8194254430216298598464748829982734),(813,1598813605334491183),(814,10588822942266880737311),(815,2064491),(816,164380478373928),(817,869297543158382706),(819,11437373171306787553299),(820,100957481266335730660638790),(822,134155586953330),(823,1013429227600077003),(825,3481903),(827,1013423726350540953),(828,8855364996965891448886),(829,1819518576525467666),(830,120959836577951),(831,1589801458478759958),(832,842274297670066290),(835,3547447),(836,4543710409148386094868209466605594),(837,136355885244595),(842,3547457),(843,4317051569790614134802),(844,9187519005028198539378),(845,3318105),(846,129205166882955),(847,23879015370789649801011222),(848,224306009833544),(850,626471413245783518279527252106),(852,9298262513267900473459),(854,3481935),(855,3514703),(857,9298194926832661831741),(858,130305953980587),(859,3383639),(860,3449175),(862,3514711),(864,111228887008355488753393767),(865,8486213898727913283599),(866,7627097208897392872371151748735037),(870,3023201),(871,11806208973589243494429),(873,7896026202252887867535),(876,3383655),(877,3449191),(878,1400676665629884454),(881,824242854582960266),(882,105563720744993),(883,11142297321521979711530),(884,1121511768487010418),(886,132503701987442),(887,9335020891779043483802),(888,123705796829338),(890,87421711753363),(891,34155733486838174628306975),(892,871584749544235018415329902624),(894,102815075917981),(895,128656686407827),(896,1917111),(899,61056435924611024069853206),(900,100061396852759),(901,614086269569752754112901161119),(903,3383631),(917,136352328237113),(923,279805884528870633537433624608),(926,963870386419859479),(929,8338874179505261527154),(931,31131869222130632009891854),(936,1695927),(937,702645109115854879),(939,14508844018487257410519054),(944,8523224525001234464906),(945,9298275991627162722397),(951,299615645498780756036223762457),(954,8634085138376321482785),(956,1695930),(959,16980222067),(960,123158187483167),(961,279805884750272098667825020966),(965,123155906756641),(970,76171477238713925323776114),(975,8265105217604838694970),(978,16913350842),(980,1058469622054576338),(989,8117513250619136376978),(997,139103322063002),(1000,1117015867252736089),(1002,1974458),(1004,2064618),(1010,9335133494414245740744),(1013,118208976740466),(1015,7600743172038122463310),(1018,138552827535475),(1019,279803768576604373966018437152),(1021,131957100331120),(1022,869291496448434329),(1025,1523827),(1026,85765866643483),(1028,105560699969583),(1029,85772108046369),(1030,102264782872600),(1031,14832836817),(1032,968358042658816138),(1033,111228259737963051740880976),(1034,2941249),(1035,23878683279857277890461727),(1036,19647258430245742634549270),(1037,11806997166746556137504),(1038,31435871654537908059422734),(1039,9150621011627119288416),(1040,9150621011629736509529),(1041,69518842983037269615321177),(1042,3088695),(1043,16913326266),(1044,1139547610761724018),(1045,2941215),(1046,1292568830941724704),(1047,15705219283),(1048,3449209),(1049,8486511163792654278743),(1050,1058448729051603058),(1051,3383599),(1052,1013410532143898771),(1053,1013410532143874201),(1054,932333094467477639),(1055,12654903332112488210463),(1056,13872496542763753201752),(1057,1013428677575835851),(1058,117651435364375),(1059,279803768576604364068803043350),(1060,7637672709877576908938),(1061,1400672816600907808),(1062,36573843430029008950460454),(1063,36574286084320138245832736),(1064,3481959),(1065,54103894787536067051593742),(1066,111610229284998),(1067,8523368657785053610098),(1068,139096073543773),(1069,1013430876934512799),(1070,1139531665829879979),(1071,11806425149669892284448),(1072,129205167022126),(1073,1008911880251736097),(1074,1013428127618662560),(1075,128107534303346),(1076,1013428676837245085),(1077,11437526296992653131814),(1078,932332544376094855),(1079,118211527385238),(1080,1013431426623348850),(1082,8301998719501925073047),(1083,995401079087431744),(1084,914316493377355804),(1085,123709823385754),(1086,1121514514984001650),(1087,118207835979890),(1088,19647258394216945615552526),(1089,106115288629401),(1090,1013424278857834649),(1091,968361891486441614),(1092,968361891486449817),(1093,932341340871843994),(1094,968387730009702535),(1095,3514721),(1096,132506251952281),(1097,1445708812874547232),(1098,139101778436253),(1099,24181431311148993462222862),(1100,3449143),(1101,134152969150578),(1102,10537361542),(1103,1013428677173059743),(1104,103367622153040725921095702),(1105,123709890896079),(1106,138554170064950),(1107,534854175943384603354314457224),(1108,1139534414675706009),(1109,139103322218696),(1110,1139531664957218976),(1111,139102114128026),(1112,1116998272919207993),(1113,113810124980367),(1114,38219483530618670629929661365341126678),(1115,10671579270),(1116,3383607),(1117,63472184558449734371762190),(1118,2629943),(1119,19647073926779507122053142),(1120,11437526291493953937430),(1121,195611453197918226425913270294),(1122,2810143),(1123,26599578080260235488083990),(1124,2547999),(1125,118761685377159),(1126,1292563332980850710),(1127,106114617548960),(1128,16980353224),(1129,9150593984536427307062),(1130,1013430876330533017),(1131,9150593972441799458873),(1132,932347937941610635),(1133,2292152471877311495547977237471254),(1134,76473708774696121416556696),(1135,788217356300263559),(1136,138555110015096),(1137,1139542662825025650),(1138,1139534415279685789),(1139,9335174026812032729202),(1140,29319845722916825407553568),(1141,102815008735374),(1142,130870389293264374365159455),(1143,1121502422235340957),(1144,9187487461139176210465),(1145,102815008776326),(1146,842269348257251467),(1147,113813077770374),(1148,579412462383023506404341268595),(1149,118208238706835),(1150,279803768724178321057532600345),(1151,1139498677192310924),(1152,623997044287575753677247668339),(1153,71032878418061497892143218),(1154,123708011618457),(1155,1139547610493419634),(1156,36574175471421784959868953),(1157,124259243802738),(1158,26599578080260235488075790),(1159,1013428127148540018),(1160,120960709116018),(1161,8486340029205837258813),(1162,9298212941231439749181),(1163,13208413754460270542886),(1164,19647110820264355939139598),(1165,131953072807985),(1166,7563885732483294199948),(1167,14508844000472858901004302),(1168,8486340030308973068315),(1169,8855364983771751915550),(1170,972895730502393991),(1171,3481969),(1172,131956429463761),(1173,1116994424628682904),(1174,842273197957398643),(1175,36574286124867380379582496),(1176,842269348861263986),(1177,1053957775351300234),(1178,123158188458017),(1179,9298276029016866521177),(1180,968361341193633926),(1181,118208171532426),(1182,102816753819802),(1184,16624574905800796888285198),(1185,7121280982050149761170),(1186,1918659564040838266886),(1187,13872496542762679066649),(1188,55616823422433217888854151),(1189,9150639008432972570679),(1190,19647258394225192691040270),(1192,120960373448863),(1193,1042382087290659613793833115686),(1194,13872496542762075086873),(1195,13208332681418425950255),(1197,842257801975742578),(1198,842273747041992818),(1199,13872496541113814548536),(1200,1103481976277581939),(1201,102816619380850),(1202,96217938935951),(1203,139102315430088),(1204,968384983109550214),(1205,1053955573241077907),(1206,1121520566325100658),(1207,1445686270402904086),(1208,19647258430258388293386262),(1209,139102986346675),(1210,9335174016363585175666),(1211,139102986346610),(1212,102816485294194),(1213,1058448729051324530),(1214,16980344941),(1215,102816283967647),(1216,7600896314770914394139),(1217,8264857502583775559738),(1218,1693488158186602552),(1219,1013416029702013078),(1220,123709555335328),(1221,131945757810735),(1222,100616656593031),(1223,2064499),(1224,118761685434482),(1225,4381461043096104420541146531512456),(1227,69521167673662054836986009),(1228,8486470663288824971398),(1229,96723215973969593341706272),(1230,1013428127551529110),(1231,950359589014364275),(1232,131954280636463),(1233,7969961830324536705174),(1234,123709890961623),(1235,118211594215559),(1236,279800745413397015364444094489),(1237,1121515066619011186),(1238,91277921235013572783104045),(1239,123709622509772),(1240,7084297404314104045593),(1241,968389382498336903),(1242,9298086840439994327101),(1243,716152614698434606),(1244,105563586494497),(1245,15101305032),(1246,9150598470542459920441),(1247,1072112596985051201050039861270),(1248,31435871654542306642878486),(1249,9187577558973267247304),(1250,8486326530506415587462),(1251,1058466873141207154),(1252,1859759),(1253,6383294111765882896523),(1258,123709555318944),(1260,1013430876666159264),(1262,123709823721632),(1263,139104060383445),(1265,87971601817742),(1266,101716906573991),(1268,139103993176218),(1271,12986944727638752886809),(1272,16980541665),(1273,136905573990569),(1274,118211594494102),(1275,36572404367797585294180384),(1276,129205166923915),(1277,26599578134303431016529942),(1279,14094540954),(1282,1053963273178300620),(1283,16926990841650492131688462),(1284,11806479192865420607517),(1285,132504104632497),(1286,1080987619922960590),(1288,12550815903),(1289,29319698144468883111936022),(1290,106115221397657),(1291,123709622419609),(1292,12550594707),(1296,1544765462205054998),(1297,26296202859679909463449626),(1299,26599578134303431016497166),(1302,26599578080272879938953242),(1303,65289927304997659861041304),(1304,86441110935733452277014553),(1306,15827815375333176762400),(1307,129207717437594),(1308,914318695958003851),(1312,111225344855148633803726895),(1313,75264635363109005894017224),(1314,1121520017039089872),(1316,10551929453568162258970),(1318,37481017459623294560436276),(1319,83566574952471),(1320,100065758928919),(1326,129207717478605),(1327,1080992019110232231),(1328,4464548965583463874585),(1330,129207381934285),(1333,36574286156395326617550880),(1334,75264118786712700272099528),(1335,1121530461929537689),(1336,138555109621880),(1337,115462278439051),(1338,11437373169657520209951),(1340,36573843362462369485094944),(1341,8855473083357954695207),(1342,102816283877533),(1343,806232304901111955),(1344,100949475365906288218857546),(1345,98416425255046),(1346,1040450275608510671),(1347,87971601760395),(1348,96718234826095207838384153),(1349,195611453197918226425913270297),(1352,8117288055794293702795),(1353,4206335084793312657414),(1354,279798327561762288056119066655),(1355,299615645461891771489036132384),(1356,1589895470011703334),(1359,255039526444008785631066185753),(1360,14765211731),(1361,128655343943704),(1365,1040449725516660871),(1366,299608391316660265001536274438),(1367,1950094376806318112),(1368,16980287642),(1369,100953275899579284265820174),(1370,12987070831177165439005),(1372,37783101318056363772248104),(1374,1139547610761756872),(1375,14764630091),(1379,128657894359136),(1381,64987511270063823201181838),(1383,11806353092076122865689),(1384,968386083359547545),(1385,2908499),(1390,116008611299462),(1394,129207381745803),(1395,1292580927314640918),(1396,8560262142083443318919),(1398,215421214094086426220741001247),(1400,12550815901),(1403,15772115083),(1404,118207768879242),(1407,4178567593700861147179912358264863),(1408,123157785501792),(1409,12618036865563303231567),(1411,139103322112160),(1412,1085491220020125856),(1415,12322785372643577421855),(1416,37481017459623292949594152),(1417,950346942818476170),(1418,1040450275608092807),(1422,14508844018487257410486286),(1424,12618090908207934595091),(1425,136903762043084),(1427,557138306314228841378277933192),(1428,121509659500714),(1429,106113543676046),(1430,136901614207129),(1431,1121523865061171353),(1434,139103993299117),(1435,139104932823221),(1438,181970382438406),(1440,40805194249438530522906642),(1443,1121523865061089449),(1447,1121524413810245804),(1448,842273747645841542),(1449,842273747646120104),(1452,75264635318065312367788238),(1454,15906521293),(1457,114912522731674),(1460,195166803951656),(1462,9335174029561080512725),(1463,139104597401773),(1464,9150512868060786516039),(1466,1139539913442230472),(1467,9335169523761758757043),(1468,1842034374364004401),(1469,10551929453568162258958),(1473,121510599155912),(1479,869291496448450713),(1480,2398324453952576544793),(1481,34156139369260888915304480),(1486,9150512907648506642489),(1487,129206710821018),(1490,16926990841650492131713038),(1492,85772108308513),(1495,1121523315305357481),(1496,106114214764697),(1499,131953543487662),(1500,824246703410585742),(1501,458071970269077539887304269856),(1502,4612122915974116933661),(1504,1058448728716075162),(1507,1842004685268148230),(1508,9150404801458388541468),(1511,115462278439071),(1512,12550750365),(1513,1053939631262097546),(1514,129205167055002),(1515,1139547611030438069),(1516,1585388571379564576),(1517,614086269680446730454357508248),(1519,34155733468823776722681870),(1520,106115020095641),(1525,12550750367),(1528,8265118731706551247004),(1533,968376734960574611),(1536,1892398),(1541,7600923336362504347663),(1542,8486511180284925698087),(1545,116009148244110),(1548,11142342363015744405542),(1549,963870386017198219),(1550,1925166),(1553,788217906391597191),(1555,1049465171377447046),(1556,1035947225669755014),(1557,86866720579599),(1558,113260301246479),(1559,26296202859679909463449614),(1560,788217906391621767),(1563,12617969311018801094687),(1564,12322934001327489499150),(1565,87971601784979),(1568,9335174026812435374233),(1571,842260551761551502),(1572,36574286124867380446691360),(1573,13557522579),(1574,160950038534037874867708354574),(1575,34155069282443334821085215),(1576,76473229037739269523308697),(1577,65289410570967669760229511),(1578,1139544861848199306),(1581,102815948431406),(1584,968361891486474387),(1588,968383331963191431),(1590,69521167673662056447795350),(1591,106114885968032),(1592,1139544862251368620),(1593,1974499),(1595,2398324455051618361358),(1598,8486321976872633163830),(1600,55617118610871343442477204),(1601,26297162157928485549760526),(1602,65289927304997658451706002),(1606,13577348635934797389872),(1607,139104396075228),(1609,139104932954293),(1611,1085491220020134100),(1612,131956429406289),(1613,139104597450987),(1614,136351925076083),(1616,255041945181199821217651351566),(1617,8486466127797655748697),(1618,1121524415823773900),(1622,1974318),(1623,13872496542763753201720),(1625,1117015863091470423),(1626,123155906789409),(1632,1121514518809747640),(1634,10335526995),(1635,7600878300365559554063),(1636,12987016787981637378080),(1640,9298167906338033598497),(1641,837756402579759239),(1644,108202698242195238399959087),(1645,138554572169328),(1646,9298194954321929101383),(1650,16912957615),(1653,106115221414045),(1655,6715326496793754263686),(1659,1053945129088696492),(1661,16980476129),(1662,132504104665268),(1670,138555109081203),(1673,1841989291971141638),(1674,120959836577949),(1675,1914091971019407408),(1676,129206710657163),(1680,6899911046515666509959),(1684,995413729243398294),(1689,128658297012326),(1690,74961665925842512922214550),(1691,136903225057464),(1697,13208413754460270772262),(1698,138552827338838),(1699,968375087236694151),(1702,1013416031379914905),(1706,8486430115490425069607),(1708,126447528566823),(1709,126456051392551),(1711,1917114),(1715,9150620988537844391975),(1720,279803768724178316658479456278),(1721,12322780866295170981919),(1722,100949106358957323512569887),(1724,6125438744705404038538038238920710),(1728,11806425149670160719904),(1732,23878056036510077672480790),(1737,279794095952431733781381193750),(1739,9150688561780017922200),(1741,12322888959833724805134),(1742,1013416029702013070),(1743,1824026575072108616),(1744,747805852612901954708832616486),(1745,1121530462734844057),(1747,123708011421850),(1750,139103321718937),(1751,1013430876934668495),(1755,1121520016233693344),(1758,1823983689688825871),(1760,1121530462734917785),(1770,11806461178467179749408),(1771,9150512902143969075257),(1774,108202661326189092844003375),(1778,136345952133207),(1779,131955220553809),(1780,106114953125934),(1783,102816485367922),(1786,26296534923593984359268377),(1787,83567246254135),(1788,100065759207481),(1789,83568722632727),(1791,10551893420373096783894),(1792,86441406191725022686732313),(1793,1139547609419415666),(1798,136351656190009),(1802,279807093454708262015361998880),(1803,1950145502217715726),(1805,279803768724178326555694850080),(1809,2064570),(1810,139104932823154),(1811,85766269542459),(1815,11843201539279130247199),(1816,240186664156269352916145717279),(1818,792357796324418850233786949664),(1819,138554572750960),(1820,138552291049550),(1821,9187564034979037544632),(1822,1523837),(1824,1932165742687092768),(1826,113261375897615),(1829,100615582834826),(1832,138554573144176),(1833,113643491624268673533354039),(1834,16980476061),(1839,10552249226735435120654),(1842,117651435413527),(1844,1917043),(1845,128656686399566),(1846,136355146842232),(1847,128655343992862),(1849,1139544862251368629),(1850,1916987),(1852,128655344189494),(1854,911200039874571547719789625392),(1855,138554169868318),(1857,871584748658219275904130596896),(1864,76473745668175471400386712),(1868,86871619936289),(1879,9298086840441269624910),(1880,9298122867041077305433),(1883,871584749913088801011032358944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a1bcc4df0025 0x1f640f986250d16 0x1f6230fc4fd0932 0xa1c009468b8992) (w 0x6d426c805111c6 0x2d8c252834d0d16 0xf5449484150c3e 0x1f621eac5810aee)) (q (w 0x187e00984df0c4a 0xf541ed84971cd2 0x3ec00f80270afa 0xf563a88875013e) (w 0x26fa345c4970c3d 0x357c368845d1ace 0x126438c84e30e0e 0x4c26f86250956))) (q (q (w 0xfec1c587d9120e 0xd4c34583db07ba 0x160439087230afa 0x15dc2c287171342) (w 0xde431043fb8816 0xf6c1e183c10fb2 0x15f473483fb073a 0x250c028872e86f3)) (q (w 0xde439380130c0a 0x21d400d83d50afa 0x3ec00f8027016e 0x10f200dc751013e) (w 0x39a41374379907e 0x6e2be801b0783 0x1c640348d5b011d 0xc0c01b85850e2e)))) (q (q (q (w 0xf0e42183da806f 0xfb21eac40707da 0x15f473443fb8816 0x13c21fdc3fb0d17) (w 0x3dc0d288851376 0x5f41ea483f813e 0x6c222844909e6 0x9dc3de417d87f6)) (q (w 0x181430687390f0e 0x1a544d0852d1336 0x276435f8d9d030e 0x10f424b849d082a) (w 0xf0c22a8425083e 0x16141ed87170aee 0x20fc03c802701ae 0xff405b817d0e42))) (q (q (w 0x15f41fd801b013e 0x105430f40798ea2 0x27c24b83a5105e 0x3ac04f88f682fb) (w 0x6a0bec17d0036 0x117c38343c39626 0x3ac3908ac71546 0x1e405b83c315ba)) (q (w 0xf0e2be817d0036 0x17dc3e887070499 0xf6c5b1880f0716 0x137c390802701ae) (w 0x23e418a826f12b6 0x1e404f80b70786 0x15dc2be801b094a 0x5f42c085850e2e))))) (q (q (q (q (w 0x379438340278ea2 0x137c2fd87230e42 0xa34508810b0212 0x1e404f80b701ee) (w 0x1d440be801b0302 0x15f41e08027000a 0x6541488e6c804f 0x9c1e08721158e)) (q (w 0x5f403c80b70afa 0x9e00d809f1166 0x4c3d28973050d 0x1d4404f857d00f3) (w 0x9c00d814b0932 0x42e2ce801a804f 0x52c03cc49900f1 0x6c04f810b0302))) (q (q (w 0x1d442be8027030e 0x5e00b83168037 0x9e1d3813f0951 0x2b42f089930791) (w 0x5940af84350206 0x9e00d8026813f 0x11d402d81a91239 0x3c407d8107027e)) (q (w 0x1c5a02dc003000a 0x43450a4103849e 0x41e001800501e2 0x41c09089cb1105) (w 0xc00280f10352 0xc5c3d2410780b6 0x1fc02b88ff0752 0xcfc1308059045a)))) (q (q (q (w 0x2cbc04f40578352 0x1fac18b82e30092 0x6a4001826f09f6 0xa24578880280b3) (w 0x2b40e081fd00b2 0xc0d48105067e 0x16c01380fb00ae 0x140788107020a)) (q (w 0x2044013c13f0006 0x16606088c080af 0x6fc1708d21056d 0x2a1400d836680b7) (w 0x14142d18a6a813f 0x3c65068414815b 0x2b61f2851f0159 0x3ee3f480510f65))) (q (q (w 0xfd205fc05b017d 0x22a426884f10a46 0x18a2082c4d313ba 0x5ca083c42f09aa) (w 0x12fc27a410b905a 0x13842d2867e821b 0xb4405e81911892 0x18c47588028243)) (q (w 0x57e3618d54827f 0x4fc0bec57d1859 0x4fe734857f0e2e 0x2c0a68bc11c89) (w 0x39a45418969074a 0x6a609f8939027e 0x12ac580846d0241 0x71418f8769101a)))))) (q (q (q (q (q (w 0x39c07280d50946 0x3274005840f0136 0x6a44c7860b032a 0x15fc72240e7827e) (w 0x39c2be80eb0243 0x200a073ce69027e 0x39e73480e715ee 0xf5a09fc3a509f5)) (q (w 0x4a0d4c26f0f52 0x2264154826d0af6 0x14c4b387a483fb 0x2841b5800b029e) (w 0x9bc43f89f508a6 0x2dc38340538026 0x93e03d8716845b 0xa4613685bf05e1))) (q (q (w 0x2f52170c45f09c9 0x5c2178ca490246 0x1f8a18fc2a91192 0xcfe25584bd0922) (w 0x7fa1b3c47b0ab5 0x28404d890b0be2 0x28641285ea8137 0x19da1b5c1c900b1)) (q (w 0x133c27843c18356 0xfb41fa43c390ca 0x13cc4ea8d3709d2 0x6bc24682f91b82) (w 0xfee06a844e87ab 0x151220fc14112b9 0x24013442f8542 0x65e4798196804f)))) (q (q (q (w 0x10a21ac0031285 0x63c37240438c0a 0x26744dd418f8ab6 0x3345738a48888b) (w 0xe9c25c84a48893 0x1df414d874c893b 0x356c17344cf8ed6 0x229400880cd04da)) (q (w 0x15c422287211cfe 0x12941fe801b097a 0xf6c1aa85810952 0x1d441d3849d07da) (w 0xfb62be85850e2e 0xf6a24ec57d0fb1 0x109c00d86ef10de 0x1c1a268c4a50952))) (q (q (w 0x229c39e824d1966 0x309c1c384d5920e 0x132425484271852 0xe1e1468721094a) (w 0xe241c6838b09a9 0x1c84146838707b6 0x132446881b509a2 0x12942c0801b084e)) (q (w 0x24002849d0952 0x161438b8751074e 0x12a20dac3ed075e 0xe9c0da85710036) (w 0x30a413d41b58aee 0x270c1c285f684f7 0x12441ee872d07b6 0xdc5bd438589c6))))) (q (q (q (q (w 0x3346af80379492 0x194c34387190e2a 0x4426f83850da2 0x9bc390827b0e46) (w 0x15dc2be80050d16 0x1d442c084a50956 0xe9c254801b0ae2 0x132400b87a484f7)) (q (w 0x15f413d878b196a 0x6c2b884a5036a 0xda13dc3a70952 0x1e9445286530d0e) (w 0x1cf422086bf1cfe 0x1654390828d06aa 0x12ec22283db03ba 0x9ec25e88a3097e))) (q (q (w 0x16041fe801b0ae2 0xe9c00484a9094a 0xde0da857d0ea2 0x23fc02683171c45) (w 0xdc0228073196a 0x10ac5ed41b5830e 0x12840b080d3099a 0xe9c33b84bf0b96)) (q (w 0x61c01b8073008a 0x12ec0ee4045836a 0x1b942ee88d51146 0xdc03981b5008a) (w 0x228c25d8594808b 0x18c42784161897e 0x1140da81610942 0xdc03983a7030e)))) (q (q (q (w 0xe9c34584fa808b 0x3346ad891e82c3 0x1c5438c89a100c6 0x1c5c02885770b02) (w 0x11401b80730b0a 0x357c0b087510e42 0x1d0a01bc57d0fb2 0x1d44004859700f2)) (q (w 0x15f427e8037029e 0x11613a82ac806f 0x128a01bc581006d 0x62c29f407384de) (w 0x5862f7836c80f3 0xa0434080b30571 0x62e25e8c8e8167 0x4d453e8c6f062d))) (q (q (w 0x10f466284e0836b 0x1a3434986b7111e 0x1f34168873a83bb 0x1e6c0c9876884eb) (w 0x9ee1f288ba8327 0x24321b6c0b70559 0x25da1c2c35b08be 0x1bcc2c84387897a)) (q (w 0x8dc0e0438983d2 0x80c42a84a8846f 0x23ec13781371656 0x3a640c38ba9074f) (w 0x5a40308628875f 0x24ac14f82a11522 0x61c14a8ceb0bce 0xebc74c898f0006))))))) (q (q (q (q (q (q (w 0x2bc40ca40619752 0x23bc63083a70512 0x18400181871752 0xf22030c4db0f16) (w 0x179a14fc2a10532 0x1c8a150cceb0c92 0xb3c4c7406180c2 0x216c2798871074f)) (q (w 0x11e40ad43af830e 0x8e40c38589075e 0x227c1f7415b80c2 0x56c3948b09134a) (w 0x34a0adc061030e 0x1840ad83c5097e 0x33942bf805e81a7 0x34c38b800300f6))) (q (q (w 0x12fc2ee406180c2 0x244203dc0610f16 0x26bc1dd84e7131e 0x1e2c03d84ef09e2) (w 0x2a030c18700c2 0x12fc2774027804e 0x21c4277407b88f6 0xe9c069c47b09e6)) (q (w 0x18423d84ef00f6 0x354013415b830e 0x1840ad82d6804f 0x220c01681c085af) (w 0x9c030402d81be 0x32d2013c15b196a 0x11341a943a7913a 0x11d408c802f003a)))) (q (q (q (w 0xe9c06f802d00ba 0x1840c3816302d2 0xb616b815b196a 0xbe23f80df18a5) (w 0x46c1a283931105 0x131c0178027074e 0x32d403081870986 0xd12016c02d02b6)) (q (w 0xb5c505802f830e 0x114400e803280bb 0xbe45978057023e 0xb405581870902) (w 0x760ad8cb500c2 0x9e03080df004d 0x181439384c3138d 0x32d41a98611131e))) (q (q (w 0x1bac2e187248067 0xf44355870f1062 0xd8c64c8c2d0e3e 0xd54019837506be) (w 0x7439680af08a2 0x1ca408882bf004e 0x704049871700ba 0x18401682c505ea)) (q (w 0x760ad8cb505ae 0x70400b815d1159 0x182c4c840179762 0x9c16b80170e36) (w 0x1cbc65a83430222 0xb40c3815b003a 0x1044229401780c2 0x221c41e83d90016))))) (q (q (q (q (w 0x14cc03e401d81b6 0x221c025801c804f 0x61c03080170b92 0x52c4e4853e803b) (w 0x12c001801d004e 0x1842e48187110e 0xbd4640401d802e 0x9e04a81c1171e)) (q (w 0x1724443804b1091 0x7046758948805b 0x9c016807d1106 0x1724443804b01b6) (w 0x135c694402d915a 0x17240168499059e 0x18400b8be101b6 0x2a016c01d030e))) (q (q (w 0xb44678c31004e 0x1724443804b01b6 0x61c030801717c2 0x9e4b28716802f) (w 0x72016c47b164d 0x108a00bc017131e 0x7600b82f301d6 0x3ac0bf8019005a)) (q (w 0x11ec00e402d830e 0x3ac0c3802d0b32 0x61c07581830032 0xb62bd8052803b) (w 0x263c73484011269 0x3ac00b8b15005a 0x10042774033803a 0x61c4c7829500a7)))) (q (q (q (w 0x747348017126a 0xfd41dd891080af 0xfac4388b0910de 0x7449a805701d6) (w 0x154a02ec187002e 0x6a423c847109fa 0xf0c4c8826f134a 0xcc02b893500ba)) (q (w 0x5c0c380eb003a 0xce00b855a803b 0x5c0c384f30ab5 0x5c2e54057803a) (w 0x1e82030c01d00bb 0x5c1b340938326 0x5c2e58057003a 0x11ec4344057803a))) (q (q (w 0x61c2e5855b0dca 0x15c1c6801d002e 0x61c03d806080af 0x1ec05a84ee80f7) (w 0x37c23d85990232 0x15c003818700c2 0x7600b801d0ab6 0x103c09d82dd0e5d)) (q (w 0x22da02bc01710c6 0x22244054061803a 0x1ee00b871d030e 0x2c25f8a390949) (w 0x23ec00e806100f6 0x27d41a94061830e 0x25600b871c80f7 0x7fa057c01b0895)))))) (q (q (q (q (q (w 0x18402e40b581aa 0x21fa02ec017126a 0x17406d801d116e 0x12fc1eb40619006) (w 0x61c37288e50f4a 0x17423d8061002e 0x1dd41d6800a80bb 0x24c303860d00ae)) (q (w 0x18440186e500ba 0x1b9202bc01d002e 0x5c0c38269020a 0x21c200bc0950066) (w 0x11ec27784f3131e 0x254019818704d2 0xc5c02b4017802e 0x61c0a38181009a))) (q (q (w 0x740058057002e 0x15c00b818717f6 0x7616482aa802f 0xce21a814514fd) (w 0x124202bc0df1365 0xafc4c2405d8956 0x24e05b802c80c3 0x2c8c012834f10ad)) (q (w 0xdfc1da8a4c812b 0x25542f680a9014e 0x40427284e1156a 0x191444786fb01fe) (w 0x9b415486851172 0x11b416880131cd2 0x38942448906814f 0xab413681e08153)))) (q (q (q (w 0x1c5a06ac1c91bba 0xd2450941059bfe 0x298430a892e8223 0x1d6208cc2db0c26) (w 0x288411e411b8992 0x67c0da411f84da 0x8044918a128277 0x56e5ea8716828f)) (q (w 0x2a8a082c2f10209 0x25b20aec20f00a2 0x129c74841698816 0x115c22d83b08327) (w 0x2a041ad83f907ca 0x7863958336836b 0x1f320ffc6b708c1 0x20a2134c3f90922))) (q (q (w 0xa5624784870ac2 0x2dea162c14d12c5 0x5ac0c742d78cba 0xb761658a22831f) (w 0xbc61ef84b109c5 0x18e417cc46707c5 0x205a169c2f105a6 0x1ffa1a4c7171236)) (q (w 0x5d21b1c49104d2 0x21fc39040c98192 0x12ec4d2885686cf 0x15ec6af43758972) (w 0x12f4209862486ff 0xe4e3378910871b 0x172a04fc09f06ea 0x8ac1db43a78782))))) (q (q (q (q (w 0xb641998c8d0b22 0x1d04115c51f05aa 0x162a199c2db0e8a 0x115431084ed0aaa) (w 0x249c65785ed0b7e 0xcdc34786911062 0x21dc31343ad8a3e 0x1b1431243af8f7e)) (q (w 0x15cc27e43b18c4e 0xb8c3ac43b78a7e 0x12f408d43c1838a 0x76e0ed82ba8237) (w 0x284a15dc0ef0319 0x11741f2810f02de 0xf0e26f8624821f 0x21fa1e2c5731cd9))) (q (q (w 0x5bc0ee43d98576 0xf7e0918339129a 0x24cc26484df0d49 0x142b9875d0026) (w 0x4a43068123031a 0x323c6af43e38ea2 0x4a41e283e30236 0x313c60e43c58e5e)) (q (w 0x39b43e687ff07c7 0xd6c08743eb8ea2 0x5ac49089810ebe 0xf940b7837887db) (w 0xb640e6416f97be 0x214419b8d750a16 0x1aec27c86950d5a 0x2c0c36b86650d7e)))) (q (q (q (w 0x1fb417b8bc70c6a 0x5be095812d02de 0xb6c0ed80dd0e75 0x9741ef40dd857e) (w 0xb6406e81b90e2e 0x147c31a8a7905aa 0xe5c0b787c90f8a 0x132417184a507fa)) (q (w 0x12b4006872107da 0x4a4091818d07b2 0x376152812b025a 0x5be3f683e31a65) (w 0x2a8a0dcc57f0ff5 0x27641d681ab05b6 0xd240dc857f158e 0x5be08d871302de))) (q (q (w 0x1c5c3b781ab0e75 0x1f0c2bf851f0de2 0x39ac3e487c50eaa 0x102c252872102de) (w 0x3741e0811b04de 0x4a4306812307d6 0x3763a8830f0612 0x20043d283e31c71)) (q (w 0xdfc3a883c501ba 0xd9a06ec71b1006 0x25c408dc0b7019a 0x6ae5e4874f02df) (w 0x201c19e82cb02dd 0x1c2411d871882df 0x132403987210e5a 0xc2406e81ab02de)))))))) (q (q (q (q (q (q (q (w 0x48c38d8129061a 0xc1418f40dd9006 0x12f40d4416f9032 0x151c083807a8353) (w 0x23444b387bb0742 0x26444fa809b09fa 0x26e137853f10fe 0x41e5c9853b0ba9)) (q (w 0x6ae62683070671 0x6e630685730e4d 0x15fc38b891b0355 0x4840b9864b0d1a) (w 0x1c9c38d816b0ea2 0x37438d860d0faa 0x2b1c06688a08243 0x15cc02f8d331cf2))) (q (q (w 0x193435c83b70e42 0x39920d5c80306fe 0x15cc27e8e790a7e 0xdfc39681ab02e2) (w 0x6ae09080dd1006 0x39b40e6c57d0f99 0x39e413682dc83b7 0xedc39085730026)) (q (w 0x6ac1bf880303b6 0x1f9a0d5c12101ba 0x1e9a0edc7ff04f6 0x2dc0b787a104f6) (w 0x5ac0ed82cb0136 0xf5a04dc71904de 0x33241fc84550956 0x26c0378c1c83b7)))) (q (q (q (w 0x38340b7409b8352 0x37409087ab0f2e 0x228466487ec8477 0x235c0b7425d88ba) (w 0x78216ac7a10f1a 0x7863c787930762 0x1e9c307828f16f1 0x37540b78a230676)) (q (w 0xb5425e81e10596 0x1a34363823b04ba 0x192c41886b9124e 0x1c240b8864d0c9e) (w 0x3741bf809b0e42 0x14dc0d588030242 0x27d4628873a8137 0x5bc05b80bd1322))) (q (q (w 0x1c642be82cb0f3a 0x1c240b741ab84de 0x15f43c4879d173a 0x26c0e681ab0e42) (w 0x26e401812101ba 0x9b41658a230e41 0x39b40098e790a7e 0x1a5436741ab89fa)) (q (w 0x131c27084170da2 0x1fa41d089110956 0x264422a847b08ea 0x33405e87210e96) (w 0x1e64165816f016e 0x6ac04d87ad100e 0x200c1bf80dd0242 0x366c02083d28137))))) (q (q (q (q (w 0x26e71e809a8083 0x1c7206ec4751345 0x27d4481409b8136 0x1e0404d412184de) (w 0x22a41d3875282df 0x1f920d5c18702d6 0x357c7118b0713ba 0x63c37284bf030e)) (q (w 0x63e04d816b02de 0x5bc0c781ab1c45 0x65404dc71d0136 0xb1c12f833a82df) (w 0x1ae03580c8831f 0x1b443298ab302e9 0x2a2064c6c70e1e 0x11f442b41ab8b62))) (q (q (w 0x2d620e6c34d069e 0x78613784a70b62 0x25202fc05f0f49 0x1c8204ac26f0b06) (w 0x8ee05b80cd005a 0x262212fc3830e21 0x13a4537428f835e 0xb660d7889085ab)) (q (w 0x8da16dc7ef0f99 0x61c1a3826304c2 0x98626482ce846f 0x98e27889dd07e9) (w 0x5b4186830f1281 0x5b600b8721019a 0x12540bb830b0b8d 0xb3e2bf8e7482ef)))) (q (q (q (w 0x1f120f5c25903d5 0x1b9a12cc13f03b6 0x48c08d41eb83d6 0x1fb4363825885bb) (w 0x9660ba87470c96 0x1bc28c84c910f1 0x1cc27d813f04b2 0x97209fc53702d6)) (q (w 0x1fc43e286b90d8e 0x2dec3a3864d0c96 0xab428f86dc84b3 0x1f146aa87cd1526) (w 0x964037806903ee 0x4fc390857d02d6 0xc340948123032a 0x4b4095830f05ba))) (q (q (w 0x78a094c5370c16 0x4a43ef87470afa 0x5ac186830f05ba 0x39543a541298c16) (w 0x2444532854708ea 0x2662095c26f0986 0x27d40958cd30afa 0x46c29f826f1322)) (q (w 0x2f41bf816b0006 0x182c0668721016e 0x3552095ce750c0e 0x1f12096ca7b03b6) (w 0x1940fb830b03d6 0x5dc156806f00d2 0x182c0b5812d027f 0x193c339864d1132)))))) (q (q (q (q (q (w 0x15f40b8864b0d8e 0x359c12e8d54825b 0x1ae444c816b027e 0x1b1c32786730c9a) (w 0x1c842be81710c96 0x4b60ca8717025a 0x1a403282731525 0x207c0bb82ad0a0e)) (q (w 0x182c3ef87e3181a 0x193444c86db025a 0xc094812b02e2 0xb3c38b8e750a6e) (w 0xc38c819506fe 0x5ac12f8cb48253 0x4b6094812b8322 0x4b438b8d5b02d9))) (q (q (w 0x4a4001871906fe 0x4ac391412d8e46 0x356c0be81768257 0x1c84066837f02d6) (w 0x4b40018719002e 0x4a473a812b0e2e 0x4ae0b5817c8253 0x54428c81c902ed)) (q (w 0x6e4094412d82d6 0x1a404741298e36 0x37201cc0390392 0xd4c1af8475015e) (w 0x5c401c8174811f 0xa3a057c6530d0e 0x334527872108f6 0x37600187190252)))) (q (q (q (w 0x2dc38481210e41 0x4a41bf800301ba 0x182c0d48e2281bb 0x82209fc1290e36) (w 0x28b4219816d870e 0x369c277812308aa 0xdfc00181ad097e 0x182c4028129032a)) (q (w 0x11541598a5c82eb 0x1cba0c8c4ef04c6 0x181c0d78191097a 0x4fc39081750252) (w 0x1c6c30580dd0afa 0x6b62a383e68323 0x1f3413a82db12bd 0x231a0dcc7c90f8a))) (q (q (w 0x6e4392835b03a2 0x6440b8864d1062 0xdfc09f872102ea 0x1c6c30580dd032a) (w 0x37600187190afa 0x37209fc00302d9 0x4b438d40dd8ae6 0x3346d3813f0246)) (q (w 0x65400187190e42 0xdfc06e80170afa 0x2482096c1291006 0x4fe186830f0e8e) (w 0x1c6c09f8d5b02ed 0x15fc38b8c2d025a 0x3341bf816b0afa 0x37438c80170e42))))) (q (q (q (q (w 0x17c09440dd8006 0x1c5406ec00301ba 0x15f401980128253 0xa32096c1290067) (w 0x4fe00481490752 0x14fa0b5c40f07f5 0x179a0b6c1db1532 0x131469482a301b6)) (q (w 0x153421a89110792 0xc29f826f11f6 0x11741cf82b082eb 0xaa4043869682ef) (w 0xb44043c41b01fe 0x1d041e680c112aa 0x2a1c0a4822c8323 0x33ac4a4800b0bea))) (q (q (w 0xd0a0e8cc3b05ea 0x7440e08b6f00c2 0x5dc0c8845d17c2 0x191c34386b71062) (w 0x332436886c70d92 0x442030c45d0006 0x1e9c3f682f71932 0x5d4390845d00c2)) (q (w 0x4b440181290e3e 0x9bc4cb40618e5a 0x29ac1cf86c682ef 0x5dc390845d09d6) (w 0xf9428f8227071e 0x1845388e3702a2 0x4a4401812d0e3e 0x15cc2bd81950e46)))) (q (q (q (w 0x37606e8e6e80c3 0x3744b584350025 0xc38c8061025a 0x3042d3894680c3) (w 0x18e206ec73b04ea 0x5e44fa412d8586 0x9bc2a684a912ce 0xd6c08841518a7e)) (q (w 0x30404389468223 0xf343a087f105a2 0x1adc41881b90222 0x1b1c36486470d0e) (w 0x1c843e884e50da2 0x68c001871b02a2 0x15f403081291932 0x388c2bd81951006))) (q (q (w 0x15cc043cd5f0e46 0x5de06080a682a3 0x2a8c053853f1089 0x159c7348e6d0bf2) (w 0x54427e80870006 0x184094819f0346 0x21c2ba81510f4a 0x12f402940618e46)) (q (w 0x16d2029c129034e 0x13bc20986210a86 0x4a40d38053097a 0x4a40d3817480a7) (w 0x6b424f408780a6 0xd4c6cb89df084a 0x51407c8287142e 0xe1c27789dd10f6))))))) (q (q (q (q (q (q (w 0x21c0d38003097a 0x602029c12900a6 0x8e403e408780c6 0x51611c821c80fb) (w 0x161a0a8c2150e2d 0x8e440941758472 0x64611c86c082f3 0x2eda03fc23900fd)) (q (w 0x8e44e2419f8472 0x6e611c861a835b 0x1c5a0e8c8f50e2d 0x222c38b41eb9262) (w 0x85611c8bd28413 0x1c5a10ec8df0e2d 0x8e405841338266 0x8b611c8cf68163))) (q (q (w 0x1c5a11cc2391035 0x8cc38b42598886 0x97e61187168467 0x1c8211bc2370e2d) (w 0x23c411b4263802e 0x99c26482a0846f 0x9446504267830e 0x35c0c1802f00c6)) (q (w 0x30ec131871f0016 0x9442934183830e 0x5240c0802f00c6 0x98c0c380030306) (w 0x4a40308c9904ce 0x388c3928c1d0afa 0x1bd4005402f8ae6 0xbe0ca802e8307)))) (q (q (q (w 0x99e4b584350021 0x4a403081870065 0x184131818704ce 0x15ec01780338252) (w 0x1b4c0c0402f8066 0xce00b818702fe 0xbe001802f0e31 0x17c0ca8e2300a6)) (q (w 0x1c52017c02f0006 0x2c0a029c02f0136 0x1374131808d0832 0x1c3c35b888f1992) (w 0x147c2f686fb0e06 0x186017871c80bf 0x1e6c42f89530d1d 0x147c01782a5039e))) (q (q (w 0x5fa046c1c90f56 0x44204dc0d10262 0x5b43d880d188ba 0xe8c3d7851f0392) (w 0x1e6c3da87b30f72 0x111a094c2a5005e 0x72404686e70616 0x217c346883704b6)) (q (w 0xf940ed86f8811b 0x1a4c447808d0f8a 0x30742be880310be 0x200c09482cb0e52) (w 0x1f8a098cc1d0afa 0xb2c09887df011a 0x30742be88030252 0x19a43338b3c811b))))) (q (q (q (q (w 0x1b7c1d986870d5e 0x245c01e806d0dc2 0x147c0e4878302aa 0x1ee41d187af0642) (w 0xbc3cd87b50f66 0xcd4182886a807b 0xd6c34a86870f3a 0x724729884d0e0a)) (q (w 0x1ca422e82cb0a3e 0x5c131803d0e4a 0x14dc2be8c1d011a 0xecc22c8aac80db) (w 0x213406380cf00ce 0xd6c4e0881d19b2 0x30343e1881f04b6 0xb2c03687df0fc6))) (q (q (w 0x23400b8263007a 0x30742be8537054a 0x101201ec5730e5a 0x13e4063841b15a6) (w 0x377421f843b0bd6 0x22e442886bd0df6 0x1b92036c6830d0a 0x350a046c18711ca)) (q (w 0xec04587a71526 0x904155830b001e 0x20dc0e486e713ee 0xcec34686d91172) (w 0x1a542d0400f8596 0xee122851f10be 0x72401d898b001d 0x1c9403082cb0a6e)))) (q (q (q (w 0x388c01e818b183a 0xb946cb8624801f 0x12f427789dd01f2 0x3c01dc017030e) (w 0x1cb4711803d00a6 0xf62558e24801f 0x22e046848d0b95 0x38ea007c195001d)) (q (w 0xa32046c48705aa 0x4bc27140f9874a 0x3e2bd800e8253 0x1b1c38681290671) (w 0xa442f541298d1a 0x1b243438831054e 0x26c49a412f8da2 0x171204dc187004e))) (q (q (w 0x2ac20a413191a2 0x132417181630856 0x12ac2aa8e148157 0x357a0aace250a82) (w 0x134c17d400f801e 0x5c0c3880b0452 0x81c12986e682c7 0x62e007871882db)) (q (w 0x1f8c3ef87d10851 0x8a6007833c839f 0x9ea0b7c16f0e29 0xbc0b7424584de) (w 0x99e60e8d5e82df 0xafc139c7f703cd 0x14cc6368acb08aa 0x1c4076826f1322)))))) (q (q (q (q (q (w 0x5bc401818b00c2 0x23a213ac77904ce 0x13f453283230956 0x174c03d8455026e) (w 0x9bc4c8887f18da 0x11cc076802f03c2 0x9d4030825b0ef2 0x99c401816f0316)) (q (w 0x8a40aa88d284eb 0x1e2433c878f0222 0x3c01787870f0a 0x1c8413388030ef2) (w 0x3443de415584ea 0x1e6c3d783a30f6a 0x1cda068c779005e 0x1f1422e851f1932))) (q (q (w 0x147c39b42298f9a 0xa1e3d5879f0f46 0x4461f28de50221 0x244c21186070665) (w 0x1fdc34a89271b02 0x117430686d10d96 0xa1c08887f10df2 0x3a4068822907ca)) (q (w 0x1de4133880300e2 0x5bc0aa82750e42 0x3b401640d1832a 0x200c0b7818b0223) (w 0x15ec73c415581a2 0x39aa114c0d1001e 0x61213ac57b0ef2 0x2e43b080630292)))) (q (q (q (w 0x1fdc14186d1057e 0x39b4123801109d6 0x96c39088030af6 0x8a413a83e502de) (w 0x99c068815500c2 0xc7418385248293 0x1a543208d810526 0x1fdc66480750da2)) (q (w 0x9d40a480d91966 0x140c0b7800f0452 0x96c0aa872101a2 0x1ca40ca826700c2) (w 0x3a420140758e46 0x20e409980270016 0x3a412f40d18342 0x9bc1c08a448267))) (q (q (w 0x4840ba414988f2 0x13c03e40ed81da 0x4dc4f18203094a 0x1c42090c1a1097e) (w 0x1cba0aac51f0ede 0x5541ee81a5160e 0x1a44493872d02f2 0x389c6c04155805e)) (q (w 0x181c0b7807502aa 0x18438d872504ce 0x200c09080ed0e42 0x1d4133816f0316) (w 0x3b60ca87290ef2 0x20ec5dc804b01c5 0x15ec2cb40e3834a 0x5be2bd80ec82ab))))) (q (q (q (q (w 0xeec4ec870b09d9 0x137c502849f069a 0x15bc25e81110c4a 0x5540b787a50026) (w 0x62c3bc807500a6 0x144a03ac19501da 0x2ee4031809b1012 0x24d439687251932)) (q (w 0x61c3bc802f0e3e 0x3c03a871904c6 0x61c1c6409b80a6 0x2a076c0750fb2) (w 0x36441d8a870146 0x3b406880611016 0x61c0998c1d09fa 0x1d4029800f0e32))) (q (q (w 0xec03a40a38136 0x5d4029809b1c46 0x4e201dc7790146 0xbc1798935026e) (w 0x14c00780750e32 0x22ac2068624805f 0x2c9c29a848b0a36 0x6415e857b0f4a)) (q (w 0xb7c2d781df0046 0x38c025807d05d2 0x61c06c883b1772 0xec0178c010ef2) (w 0x1d4007871900a6 0x1840b18826801f 0x14c01d802f001e 0x3e39480750ef2)))) (q (q (q (w 0x8e6ba8a810ee1 0x1822007c195001d 0xbc417c402f8a3a 0x12e08c872e8077) (w 0x1382007c7d5001d 0xc0c007403d807a 0xb8c35a8b7680a7 0x50444a8af10992)) (q (w 0x2f440074061801e 0x26e18b800e80eb 0x3a051c279001d 0x84c00740d19bde) (w 0x38e10c800e81b3 0x3a076c861001d 0x53c007411187e2 0x4de0a6800e8267))) (q (q (w 0x3a09cc141001d 0xc4400741418296 0x4d609a800e8297 0x3a0a6c313001d) (w 0xc54007414f8632 0x58e029820c82ab 0x3a0b7c281001d 0x544007417998b6)) (q (w 0x62e142800e82a3 0x3a0cac27f001d 0x2b9400741a18ad6 0x80e2dc800e83bf) (w 0x3a106ca73001d 0x2fac00742138ba2 0x8a602989828433 0x3a123cc47001d))))))))) (q (q (q (q (q (q (q (q (w 0x24f4007425f8bae 0x9d65a9800e84cf 0x3a13ccd19001d 0x2864007427f9a42) (w 0xa0e625800e8503 0x3a142c0531b41 0x20d400742878dd2 0xa4644d800e851f)) (q (w 0x3a149c053065d 0x6e400742a19652 0x7460e8800e8373 0x3a0f5c1eb001d) (w 0x256c007413b8276 0xa9668a800e8547 0x3a159c92d001d 0x2544007415b82b6))) (q (q (w 0xb3e33e800e857b 0x3a16ac32b001d 0x1bb400742db8dfe 0xb8e34e800e85bb) (w 0x3a172c9f9001d 0xa400742e9979e 0xbc6578800e8053 0x3a15bc2b7001d)) (q (w 0x258c0074047808e 0xbe6029863285eb 0x3a17dca7d001d 0x44c00743039422) (w 0xc161f0800e8227 0x3a13bc05304ed 0x17a400743018602 0x9f613e800e860f)))) (q (q (q (w 0x3a184c663001d 0x25e4007430b8a1a 0xc3e4bd800e861b 0x3a028c051001d) (w 0x9ac00741fb83f6 0xc4637e800e84d7 0x3a189c97f001d 0x1a040074197832e)) (q (w 0x8b6116800e862b 0x15e2118c231001d 0x964007431780a6 0x93e127800e84b3) (w 0x3a18cc8d9001d 0x8cc007431d8c56 0x16e02d800e8467 0x3a18fcb51001d))) (q (q (w 0x2fc00740fb81f6 0xc8e20f800e817f 0x3a195c8eb001d 0xb14007432f912a) (w 0x2ce059800e858b 0x3a082c105001d 0x14c01c400f81ea 0x14e02980ae8073)) (q (w 0x2be19784c910b9 0x39a207ac1230135 0xb2c3df432f983a 0x52c0a143338c0a) (w 0x7fc36343359216 0x326439684eb08ba 0x24cc26f8c7083ff 0x9240bc80130296))))) (q (q (q (q (w 0xcf660e832f02a2 0x8d422e810f1459 0x2ec0fa8e7f11c2 0x1c8419e88a51ca2) (w 0xcbc0a88249066a 0x31c2087cc1d09fa 0x137c4f9433d894e 0x52c509893308aa)) (q (w 0x4c11a83e5019a 0x394405d81f51cfe 0x84c0e0833d114a 0x92419a8721021e) (w 0x307427e817902a2 0x1e54005410f865e 0xd0203cc26f00f2 0x32bc15f8b9d1bd2))) (q (q (w 0x40a0a8c7c50f9a 0x4cc0888533134e 0x40e137809b1bd2 0x1b1c37d8cc902a1) (w 0x259c1df862682a3 0x1ee4fa807b11a2 0x2dc06f88b10551 0x11540a888b900f6)) (q (w 0x1c6413681110caa 0x16fc0f0859304de 0x54608184fd0cda 0xcd6002813304b1) (w 0x1ca419a81510e45 0x9f4124810f065e 0x11220a8cc1d0026 0x1fc41ad8a81157e)))) (q (q (q (w 0x1b1c134825d0956 0x74c5ce86b90d5a 0x288c326864f0c96 0x41a12ec0cd1492) (w 0x1e44469851f06b6 0x1e4c3cb878f0f12 0x117402f41078e42 0x1dcc3bd89230396)) (q (w 0x97202fc7770eda 0x9b4083805f01ea 0x1a2212ec7210026 0x9b412e88d701ea) (w 0x389207ac7210026 0x3d4328809b0932 0x307427e815100a2 0x3d6124810f065e))) (q (q (w 0x1e42f0859b0811 0x43e2e6866d04de 0x3d660e80f50fb1 0x5c02880610dc9) (w 0x54460e87d882a3 0x33420a8c0f50492 0x5c02880750c0a 0x30740a8855b0e4e)) (q (w 0x8dc2ad415181ea 0x307438080f502a2 0x5460768e6881eb 0x4a07accad01e9) (w 0x3322076c0ed0296 0x7444db414b836a 0x9a0dac0b70656 0x8de0c0802792d6)))))) (q (q (q (q (q (w 0x8a212ec2770421 0x5040ad4197832e 0x39a412c415b81ea 0x8a60ad80f50282) (w 0x6dc134c0af00e9 0x1dc0c0821d0466 0x117c15a42338282 0x8d40fa820f1ca2)) (q (w 0xcac65680b70466 0x56c1148077043a 0x50412787210492 0x9a10ec72301ea) (w 0x504104818102b6 0x9e10e818701ea 0x129207ac1510135 0x128a0a8c4bd10ba))) (q (q (w 0x9620adc4b90816 0x12f4101420981ea 0x82400287d91266 0x9c07a8249183a) (w 0x80e4828de881eb 0x82614482990681 0x3d210ec72b1445 0x40c48540ed81da)) (q (w 0x5ec4524103861a 0x18ec13683411cfe 0x144390830d0246 0x13f407a80ed0206) (w 0xc346f4832f183a 0x2812081c0ed065e 0x12f43138911077e 0x28120bdc26f021e)))) (q (q (q (w 0x27c431384df16ba 0x2292114c013097a 0x252a10ec721043a 0x9b410e42338666) (w 0x40c1148123029a 0x307427e817b01da 0x9c07a832f0492 0x92460e82291cfe)) (q (w 0x1b92076c027065e 0x61c18440f58272 0x61c37880268207 0x3b419781030dca) (w 0xd1410185dc8207 0x40c0768139030e 0x3b408180f5004e 0x9bc6608a6c81db))) (q (q (w 0x5ee25389f08207 0x21c46db8109145d 0x9bc43f890b0206 0x40e0a484790b06) (w 0xcbc60e817b0fb1 0x8da076c02701da 0x137c4f841098282 0x3045104149838a)) (q (w 0x229411a820f0422 0x4c136814911c2 0x9c08481a5137a 0x3074124824f0e42) (w 0x5260768141065e 0x422101c5290f25 0x30740768027034a 0x11544f981ea8423))))) (q (q (q (q (w 0x1dc19580b7087a 0x24cc08883fd09be 0x74203bc24f0e42 0xeba0e8c24f1836) (w 0xb242b687b70c0a 0x26c34382a902f2 0x229410786bf036a 0x4c0bd826d00ee)) (q (w 0x4240d38e6903f6 0x136c10881d1195a 0x3074013814901da 0x9e07681410492) (w 0x9a03bc1330015 0xada013cc1d0e02 0x1ac4a240ed9202 0x9e600802680d7))) (q (q (w 0xb5a084ce2f066d 0x16441b741498596 0x193c32589270d1a 0x6d62bd8e6882f3) (w 0x85462a842f0681 0x2422789990afa 0xa244cf809d000e 0x263c013815500a2)) (q (w 0x1ad42ed41d18136 0xa244cf8283173e 0x320c3c341eb82aa 0x1c8460583210ed6) (w 0x7ae0f58e688423 0x306411f86e702bd 0x7ac4c7415f84b6 0xb2c6ac837083d7)))) (q (q (q (w 0x7ac1594215804e 0x88c330828483d7 0x1c8459681f0843b 0x187405e80cd0e72) (w 0x3640e0868b1816 0x39a44f481eb040a 0x1e1c3da81c90ed6 0x8de04d802703a2)) (q (w 0x7c4390812b16f5 0x18fc346885f057e 0x27a43738675106e 0x1aa124c02704b6) (w 0xb041948125024e 0x1d6c31f894d0eae 0x2bc33a806f152a 0x924345815f0f8a))) (q (q (w 0x81406c81c103ca 0x8dc12d8e6903d6 0x1ae38c809b004e 0xd541e8839b1ae5) (w 0xfc00a84510d4e 0x2464085868d016e 0x8a00ac25b10be 0x714254876d072e)) (q (w 0x7c40188721173e 0x2a241a982bf0e66 0x1abc3468ab110be 0x1b9c0e08675106e) (w 0x27a40f5820501b2 0x1dcc11b825b1cd2 0x8e013806b0ece 0x1a342d486d912ad))))))) (q (q (q (q (q (q (w 0xc60e4885f088e 0xfe1128661062d 0x8e39480230135 0x1ae13882c1054d) (w 0x11a2011c023131d 0x61c04588630156 0x8c301872f002e 0x8e10f81d103d6)) (q (w 0x18243a0851d1881 0x8b414e8e728117 0x30c0224127837e 0x326c14e8154808b) (w 0x1594379808a8187 0x324c3da855503d2 0x22e3f6802704d6 0x9c133819f0681))) (q (q (w 0x57c10a87b482bf 0x7463f6808b0fe2 0x9c037857d0f89 0x79406181d083cb) (w 0x99c1a041d18ee6 0x1fb412d87b503cb 0x1fcc0e882510ae6 0x30c4c741d1804e)) (q (w 0x55c37b40c39cd2 0x54405788d71792 0x1ffc2be809b1bae 0xce415f82cb03f2) (w 0x1c840b9871d0676 0x20dc066863f0d1a 0x90448f815f0cea 0x9c0e4898f13d2)))) (q (q (q (w 0x9c734812b1cd2 0x32342aa8622815f 0x9ac0aa877b053a 0x1554017412b8eee) (w 0x72c3998c931882 0x4ac3b583711512 0x90441b868d0dd6 0xbe3bb80270392)) (q (w 0x12ac25e8e150ee1 0x72c6498b370aaa 0x1db4100876b0062 0x39c2be872100a2) (w 0x2bc3bb877d005e 0x180c0e880270186 0x2682017c0231cd2 0x87c013825103ca))) (q (q (w 0xbe38c802f0046 0x25cc313854b029d 0x8c4c78261094a 0x1102011ce69005e) (w 0x8240a6402f81aa 0x9041218251040a 0x5cc32786731ab2 0x48c013805101ce)) (q (w 0x1146bc4031826e 0x360412d818f00d6 0x1a40fb8c0b1aaa 0x2684120404580de) (w 0x22c3f8406b8392 0xc0412d82150512 0x9c3f687c50f6a 0x15cc018857d026e))))) (q (q (q (q (w 0x3772045c023131e 0x90424a85010b52 0x15f4013808b0392 0x3344c785730062) (w 0x193c339864d0db6 0x11401181231492 0x192c44c86730d1a 0x9c524864d0c9e)) (q (w 0x15cc018857d0246 0x22a022c023131e 0x5cc327867300d6 0x15cc022872101ce) (w 0x8c09180270062 0x3602018c715131e 0x96c0c78c19043a 0x1abc447814a808b))) (q (q (w 0x39a4018871880d7 0x22e42f87288063 0xc6734857b0061 0x23f4423846b0729) (w 0x118c16880a0815f 0x115c094405980b2 0x12ac152874e8143 0x30e41fc84b5072e)) (q (w 0x77a061c6d10d62 0x35600583f90956 0x27ea030c06100e9 0xffc6898637018a) (w 0x12cc25783e90d42 0x31622e836309d6 0x352094c13305c5 0x2c8c20380c90bb2)))) (q (q (q (w 0x1ecc1d1877f1176 0xc3dc87af1816 0xc4013857b0372 0x2c5a3800e8193) (w 0x2db422885d90362 0x1dfc1828b23008e 0x9c0dc80e70e52 0x263c018857b0192)) (q (w 0xafc13f89b0801f 0xd4c1b281d50e72 0x63415d827b080e 0xc3d787bd0f66) (w 0xdcc03f8390808f 0x42c54a8123002a 0x2e46a386b1057e 0x2c07781d7131a))) (q (q (w 0x56013825b0372 0x544c681e70f85 0x1dfc023830504ea 0x2c07385370c02) (w 0x3c01381b90252 0x263c394857b0062 0xadc2978a5e801f 0x70200ac2eb168e)) (q (w 0x11e400a81bd060e 0x24943548a42808f 0x4a4005847900b6 0x11e01381b9008e) (w 0x101c5ba80e110dd 0x12f427684ef0702 0x11c00180610802 0x263c2bd8031001e)))))) (q (q (q (q (q (w 0x2cd415084fe801f 0x2a023c0d90ac6 0x6b401880bf0502 0x4a402380bf063e) (w 0x11e2bd8031004e 0x1bc28b86b108c9 0x1efc24d87e90fba 0x11c3f988010f9e)) (q (w 0xc400180270c06 0x2b2023c00f0af6 0x1ef43d987b108ba 0x16e3da87b90f5e) (w 0x59a05cc1cf0fcd 0x9ec28784150982 0x263403787d10172 0x28c0ca831f0382))) (q (q (w 0x9c09486010602 0x11bc42c82b08147 0x1b44379870509c2 0x1b3406240b988ba) (w 0x7a46c080650456 0x3454b80b90d2a 0x1f043aa807108ba 0x28c3e287c30f9a)) (q (w 0x184429b802704b6 0x1ca4001805b00c2 0x11c007857b0062 0x24dc05687e880b7) (w 0x34346a287f30f9e 0x11c02d860319b6 0x702023c57b001e 0x6f42dd8483002a)))) (q (q (q (w 0x15ec0078031060e 0x1040854015808e 0x1afc00682bf1642 0x145c18f80ed0d62) (w 0x126c66e806f0602 0x1fd43f987cf0f7e 0xc3018cdb1a8a 0x14dc0188015004e)) (q (w 0x13b200ac57b001e 0x366c1cb83dd0b6a 0x64427640419aea 0x1bac7008739090a) (w 0x104358870f0ca6 0x1ebc60587bd0f62 0xc400180270f6a 0x25f4304405b897a))) (q (q (w 0x1f4c28f81e90de6 0x102038c25b0fb6 0x1bc038872503da 0x1c6013825b097a) (w 0x13b461683dd0711 0x147c3b7873b090a 0x1c43e287cd0f82 0x15ec013805b04b6)) (q (w 0x11c25e8015001e 0x1ac44c581e8802b 0x1ee43eb87ed0082 0x12f400a81f70f92) (w 0x15ec01380310006 0x1c544c78047001e 0xc9c19b400f9cd2 0xec129825705a6))))) (q (q (q (q (w 0x3a00ac68d0d8e 0x2314450400f843e 0x1d44007403b9bfe 0x4e4055400f8062) (w 0x36b418581888063 0x3c00b818700a2 0x218c01884688083 0x3c00b81870082)) (q (w 0x32d42ac878a8063 0xbc463780748083 0x5c028898e808f 0x3d4007405b801e) (w 0x3e02d81b50046 0x3c0018031131d 0x5fc00f807c801f 0x31a403e40238302))) (q (q (w 0x9c06d8ad1030a 0x4a401181b70e42 0x39a40a0826913d2 0x612018c00f004e) (w 0x16e013807d1506 0x3552038c45f1425 0x17943498c0d146a 0x6da051c25b1b02)) (q (w 0x1f400582fb048e 0x9c007802300b6 0x6145a78ae880b7 0x35c2438c93157a) (w 0x27a414681b70d6a 0x1c04d80d904d2 0x9c171802300b6 0xc421b8e69001e)))) (q (q (q (w 0xc6007814107ee 0x26c14481bf0289 0x3940c240ab82aa 0xb8c013807d0016) (w 0xc44c740ad801e 0x3ac406082b48063 0x1f3c3f48cdd0f32 0x336c39086030196)) (q (w 0x29605281548173 0x1cc2018c68b0061 0xb243a587450536 0x6c2cf40bf9c6a) (w 0xb8c00540c590da 0x61c18882f28193 0x2c1718e688197 0x16e004805a81ab))) (q (q (w 0x1f343c4883101b9 0x266c3fb868d0d1e 0x36e12d8cb31162 0x26004807d048d) (w 0x47202dc05b01a9 0x6dc23a809704be 0x27a41b981550032 0x263c0c2817f00c2)) (q (w 0x39a4003800f01d6 0x18c44b871e8033 0x36c06b8c99030a 0xe5c391871d04b6) (w 0x9c00c8721051a 0x1c04d82050062 0x66394800f00b6 0xdc00580a50b3d)))))))) (q (q (q (q (q (q (w 0x3c00c80c50032 0x55200cc00f0282 0x647348129063e 0x351c0308bf080b7) (w 0x86010898f1196 0x13943e6845d0f81 0x25e35886d1079e 0x190411f82050431)) (q (w 0x1ac404b8568814b 0x841468397014a 0x18c0bf886d000e 0x32644d080e9030a) (w 0x9c02d80e910da 0x50400c8031001e 0x61c16a4019801e 0x6600780190043))) (q (q (w 0x766aa801d0e75 0x6673485730031 0xdc018ca8302a9 0x25e1ad802e80b7) (w 0x7c17981831269 0x61c18c817f0302 0xc02880b8818b 0x2b42bd85730032)) (q (w 0x3c01380c90012 0x67c14440b99cd2 0xc0aa825f0682 0x6405c8027000e) (w 0x5544b0862281ab 0x3544c780030abe 0x6400180270156 0x50405c8007000a)))) (q (q (q (w 0x16734857d001e 0x3c01382e30045 0x667348005030e 0x7c00c83190061) (w 0x61c007817f0302 0x160078141000a 0x263a00cc07d1825 0x9c0648019038a)) (q (w 0x3c056813f000a 0x356c15540198afa 0x1f605f87188063 0x263a00cc0191cd1) (w 0x3c04d888d02a2 0x712055c019000a 0x143c0e240ad81e2 0x2b42af84bd0c42))) (q (q (w 0x1400c80070156 0x6400380f9131e 0x3c0a08e690156 0x152424c814e800b) (w 0xbf431180d1050e 0x129c70185ad1c4a 0x2a7c3da400791ce 0x1ce43b587870f5e)) (q (w 0x5cc09182f4801f 0xa4013806f000a 0xb243c44019800a 0x7f43c940ab8e76) (w 0x37fc48c864d04b6 0x76a056c02700de 0x36243258c0d0d8e 0x2e600280271bfe))))) (q (q (q (q (w 0x22fc15588b90029 0xbe40008162802b 0x226432b82ad0cd6 0x22d4326861d0442) (w 0x293c1618a310392 0x302c3da800f059a 0x1dac3c387af0e72 0x230a000c027000a)) (q (w 0x9c52887191ab6 0x37e438a857b0e3e 0x172c29b857b0002 0x3e00280b28003) (w 0x1a3400782bf0115 0x3e01380190c96 0x1c5200cc0671525 0x3e2b9871d001e))) (q (q (w 0x364a000c5cb0002 0x140d5408b8b82 0x1bc2e08c768167 0x438e87190e3e) (w 0x2fe38a8711004e 0x605f80010e01 0x9bc43f82791275 0x9b41b640bf8282)) (q (w 0x3260a0890b10fe 0x71206ac00502f5 0xbd206dc14104de 0x38600280dd8282) (w 0x2072c4ab059d 0xc4a073c005017e 0x153c0a084a90b66 0x92a074c8e70a9a)))) (q (q (q (w 0xc0c00040eb8336 0x364c63e8a1281db 0x9c38883e508be 0x364c3c640ef8e42) (w 0x27401980ef0e7e 0x9c38e80ed04da 0x27605b80010282 0x1ca200ac2c90029)) (q (w 0x10e4664409d813a 0x1ac439083e501de 0x61c12d80a50da2 0x26a43c640ed804e) (w 0x55413680ed0e7e 0xcac0318721004e 0x3b60a0817f030e 0xbfc53d80151001))) (q (q (w 0x3b43c987e30e8a 0x9c04e817f030e 0x40a087210e3a 0x66c0ee8a88802b) (w 0x1e2408b87c90182 0x15ec00a87c30e76 0x1c8438e80270282 0x1400080e701d2)) (q (w 0x15744d68796802b 0x208420e837d1046 0xf943fb846f0c7a 0x1a3441b825b1d6e) (w 0x1a4c4478691124e 0x207c4a9409d90be 0x1e3460687df0fce 0x2fa074c005004e)))))) (q (q (q (q (q (w 0x9743ff40ed800a 0x2743c9874505ee 0x9c126800503ce 0x1d1408c87fe813b) (w 0x934075809d04e6 0x39c39087d10af6 0x1c7429b80151162 0x17f470d4015804e)) (q (w 0xd4c2558b8309d2 0x734039886713fe 0x9c0a0826f09f6 0x1c8c3948017000a) (w 0x155a04ec0010e3a 0x2a2434889271bce 0x1cec3c487cf0f8e 0x54059809d0f86))) (q (q (w 0x1c74394825b002e 0x15410c409d804e 0x39e0a084fb0286 0x54013809d02e9) (w 0x3ae060808a813b 0x31c2077c73f0f1a 0x2f5c0c982fd0376 0x5404e8005094e)) (q (w 0xb244938e7c81e3 0x117c17087f70d96 0x7d410783e504b6 0x24d40788e510176) (w 0x1c84013871d002a 0xe5c167409d813a 0xdf41a586a306ba 0x18f425583b9083a)))) (q (q (q (w 0xf9470d8a411992 0x1a34387825b086e 0x1a444938693111e 0x22a078c01710be) (w 0x1cfc3c680938126 0x3d60138017000a 0x3c439d80930f11 0x1c74000850301ea)) (q (w 0x2744588015004e 0x24e0028729002e 0x1c6406481c901e1 0x24c27e80e903ce) (w 0x217c346868f1172 0x400280170e52 0x22c400a80270e3a 0x3ac3c44093813a))) (q (q (w 0x32607787f70e76 0x1ffc03080a70ebd 0x1f8c3a282ff1ca2 0x24d43e880c90f26) (w 0x27445880930e42 0x5638e8027002a 0x24e002857301cd 0xf3435b86c70079)) (q (w 0xbf41fe85ad08aa 0xf639081930ca2 0x3040088235023d 0xf4452820f0592) (w 0x24d439082dd18e6 0x15d438e80930ae6 0xf60008015000a 0xdec0ac84210131))))) (q (w 0x13842728acf0c0a 0x223c346810101fe 0x7434288b90c8a 0x2ac3e381170182) (w 0x9c01e873b0f12 0x24c2b989350e42 0x400a85750e3a 0x3b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,113262583857304),(1,1581239),(2,115),(3,626472924181616027493414928498),(4,7600774714831592800303),(7,1058451477830549536),(8,15704932439),(9,1917106),(10,8855446074959699820696),(11,1761313),(12,282282369144097627154914861062),(13,14161666199),(14,75263897340202776574230625),(16,1302561),(17,7600779221730224848943),(18,75264155635162102235725938),(19,46),(20,12281856078),(22,127008022642802),(23,59489890163013391590610494728813535254),(24,93700237342093589631852566),(25,6715330999843625779233),(27,1695883),(28,6287829258592844106737360927113231),(29,2454426607009606124568040807063574),(31,4021867618219371855882),(32,1121519465470869537),(33,2535581004225035443403865492676622),(34,53175245398903425531660500433637785632),(35,12953321629),(37,623958353384939715981673234457),(40,16980295873),(41,1072090532207275337998464704534),(43,968389382498361479),(44,4464634531226933575705),(45,113809789476998),(46,12987503189936136970272),(47,337599989490908801403079166941699171344414),(48,139104865599645),(53,1062186709772434056857831202848),(54,3467930593980750763120406401560156361378422831),(56,29319661219450038192906262),(57,120960708722802),(58,1392797),(59,10403070086),(60,76171477238713923444752498),(61,1139528917453521046),(62,6490995067490598861687359445262368),(63,113260302032943),(64,963870386419859607),(65,708186330525489717430808944659),(66,1053963273177809030),(67,87971601793039),(68,63474287563835883835883534),(69,579390092938286535329393614870),(70,9187564028380088311922),(71,968390482010407065),(72,86743637538542289527496718),(73,132505581240479),(74,1121523315909517426),(75,7261949482789720653150694150627350),(77,1392794),(79,1040455223410810994),(80,37635061089890504600316758836061493682816290250784),(81,313097000129772386712838828977912675647520),(82,1950146053047443470),(84,1139547610426310770),(86,4868350288183590418228381514719254),(87,555359600128001377013815404586001651384334),(88,557137702810698346883380871215),(89,139104932913367),(90,8486470661086244921458),(92,319903644754353092432079116358282887028758),(93,138554170409056),(95,129207045972082),(97,8762451596734922765575694093385742),(98,8265073695708532654113),(101,123158188515361),(104,12148170866),(105,1013428124397019250),(106,16980582625),(108,15772000427),(109,1139534415212568690),(110,12282224754),(112,1499295),(113,15771984011),(114,13557293149),(115,1053960524130410610),(118,15772344479),(121,824258247879999602),(125,1008923972597448768),(129,41376886882631254195701503049010987122),(130,708172730073229160141054795798),(131,337599989572097870612158911638599652261920),(132,215421214094086426219935694879),(134,1013428677374115997),(135,76171477274748769992622194),(136,98415552807026),(137,123709823656095),(138,9335065932173967745138),(139,8265105228602035347534),(141,693617018469081111),(144,1013423176527618095),(147,1139542662825025583),(150,15089693387712696221721),(151,874053976508912225204654497830),(152,1139547608815567002),(153,1269899),(154,10671595675),(156,1286299),(157,12953313437),(158,279805582297415733729370046478),(160,1302683),(162,1053936882281431087),(163,39881505337835368405827885684811350038),(164,299607786041963093164753674254),(167,11946770586),(170,1458330),(173,123709353574514),(174,1053959973502124056),(176,9187528011679912312946),(180,136904366006386),(181,118761685459091),(182,91277847448042775972798509),(183,12282388594),(186,1080992568866095151),(187,579392511970661504891276730393),(188,5821675550570462672552187071430688),(190,129203219849231),(197,12013690994),(199,11806425149669825126432),(203,8265006123571911639073),(204,139104395567159),(206,87421711753358),(208,100616455241842),(212,1139539913442254962),(226,139103322128538),(227,4169428075403597389838),(230,1121523315238314098),(233,9150666030035837517881),(236,12323433909682220646414),(240,9335174024062515658866),(241,8265069173412978876431),(244,130868618266211813188427790),(247,7464223873909382567510261274902572),(249,1139547610090266738),(250,138554170261582),(251,8855364983772758269967),(253,1917075),(255,337599989490953371475733809273451131322400),(256,8486430102296889712670),(257,7626800101776549271042559341690934),(261,32340684347767820887670790),(262,14094516363),(263,138554169819160),(264,38219645824560844143699809809333608480),(265,136904365744242),(267,128658296512614),(268,1392799),(269,9187577556224219463794),(275,299615645461932311582196629529),(276,1139539363686367346),(280,31131869208611586052374542),(281,76171477274730071985692727),(284,11806997106822836772896),(285,1040394189776609303),(286,12618009843414642122777),(290,532348675447973588393173180430),(294,5030631862445970836595770831593519),(302,307045703955067151167474892825),(305,704545),(306,2676402517830830543467554402369686920184979478),(311,14430134386),(315,849264348114804446112893894681),(316,15772303499),(317,63472774930821286742712334),(325,626464155262989642046305091622),(327,129204898603122),(328,16375767154),(329,4575067278447493840924),(330,9335174026811428511858),(333,96718677764131256539545629),(335,115461137539186),(337,84671657459826),(338,14765605021),(343,1585390220311461920),(350,14765670559),(354,12282126450),(359,14765605023),(362,1310879),(363,26296202859673312393682958),(364,132506252222617),(365,15705161875),(366,16174719090),(370,15771885707),(371,26297162157928486757777430),(372,14094516383),(374,1121496924475826326),(375,34156139369243294849949728),(376,1458333),(377,123158188490785),(379,8855473096552094556231),(385,1458335),(391,129204898324594),(393,11946770591),(394,101167351783538),(397,8486322015906839584791),(398,129207381893277),(400,8486466157489234174016),(401,100616723734642),(405,10671538318),(415,871586261070430856250487660576),(424,138554170146880),(427,3579060206902842753046),(437,93696215596118192817561625),(442,1040455223813529714),(448,8486475169637500330190),(450,255044967754003262176997089294),(457,8302025744398761451634),(460,103972048137830297382748184),(481,1139531666165227634),(483,71636418373601597629653014),(490,9187559536325937012850),(505,990910129548935282),(534,76473745564587181741637746),(536,15100797085),(547,279794095989347741577211330592),(570,119311441690777),(577,136904298930380),(579,136903761952921),(584,12987052816778924843040),(590,2064591),(595,139104933027954),(603,4575211411229903487004),(613,9335174024612942643314),(615,6490995052982603582574829605486622),(623,134704335839346),(628,136905641074802),(629,12987052816778589241376),(637,118211057238130),(650,257522661221303457866307723295),(656,124259243548786),(657,132506251927705),(659,569514684465991779837639254030),(664,544724750335511681091605094414),(665,118207097659506),(668,9298023790046486437952),(672,139104932954226),(684,136902150955161),(685,123158188507169),(691,139104932995265),(705,1121520016703463538),(713,1139534964968824946),(725,118761685827698),(726,1139547609419292786),(731,9335174030109561127026),(734,16980287602),(741,105563720712225),(743,39881505337821465426856402930716893210),(750,86871888822305),(751,1581110),(755,1116998822540869784),(777,37783396393906147640672288),(782,14206428078128464511811598),(790,1139547610090455154),(791,1013428123927109746),(799,3514655),(801,3449113),(805,3383583),(808,1139547610090717298),(809,3547423),(810,118761685311602),(812,8194254430216298598464748829982734),(813,1598813605334491183),(815,2064491),(822,134155586953330),(825,3481903),(829,1819518576525467666),(835,3547447),(842,3547457),(844,9187519005028198539378),(845,3318105),(847,23879015370789649801011222),(848,224306009833544),(857,9298194926832661831741),(859,3383639),(860,3449175),(862,3514711),(877,3449191),(881,824242854582960266),(882,105563720744993),(883,11142297321521979711530),(891,34155733486838174628306975),(896,1917111),(899,61056435924611024069853206),(917,136352328237113),(926,963870386419859479),(945,9298275991627162722397),(997,139103322063002),(1000,1117015867252736089),(1004,2064618),(1013,118208976740466),(1022,869291496448434329),(1031,14832836817),(1034,2941249),(1038,31435871654537908059422734),(1039,9150621011627119288416),(1042,3088695),(1045,2941215),(1048,3449209),(1049,8486511163792654278743),(1054,932333094467477639),(1056,13872496542763753201752),(1059,279803768576604364068803043350),(1061,1400672816600907808),(1063,36574286084320138245832736),(1065,54103894787536067051593742),(1071,11806425149669892284448),(1078,932332544376094855),(1086,1121514514984001650),(1087,118207835979890),(1088,19647258394216945615552526),(1094,968387730009702535),(1095,3514721),(1097,1445708812874547232),(1100,3449143),(1102,10537361542),(1106,138554170064950),(1111,139102114128026),(1112,1116998272919207993),(1116,3383607),(1118,2629943),(1121,195611453197918226425913270294),(1124,2547999),(1126,1292563332980850710),(1129,9150593984536427307062),(1131,9150593972441799458873),(1133,2292152471877311495547977237471254),(1134,76473708774696121416556696),(1136,138555110015096),(1142,130870389293264374365159455),(1153,71032878418061497892143218),(1155,1139547610493419634),(1156,36574175471421784959868953),(1157,124259243802738),(1158,26599578080260235488075790),(1159,1013428127148540018),(1160,120960709116018),(1162,9298212941231439749181),(1164,19647110820264355939139598),(1167,14508844000472858901004302),(1169,8855364983771751915550),(1175,36574286124867380379582496),(1178,123158188458017),(1189,9150639008432972570679),(1194,13872496542762075086873),(1195,13208332681418425950255),(1203,139102315430088),(1207,1445686270402904086),(1210,9335174016363585175666),(1219,1013416029702013078),(1222,100616656593031),(1224,118761685434482),(1229,96723215973969593341706272),(1232,131954280636463),(1237,1121515066619011186),(1241,968389382498336903),(1242,9298086840439994327101),(1244,105563586494497),(1245,15101305032),(1266,101716906573991),(1271,12986944727638752886809),(1275,36572404367797585294180384),(1279,14094540954),(1283,16926990841650492131688462),(1284,11806479192865420607517),(1291,123709622419609),(1297,26296202859679909463449626),(1299,26599578134303431016497166),(1303,65289927304997659861041304),(1307,129207717437594),(1316,10551929453568162258970),(1319,83566574952471),(1330,129207381934285),(1338,11437373169657520209951),(1341,8855473083357954695207),(1349,195611453197918226425913270297),(1353,4206335084793312657414),(1360,14765211731),(1365,1040449725516660871),(1367,1950094376806318112),(1370,12987070831177165439005),(1372,37783101318056363772248104),(1398,215421214094086426220741001247),(1404,118207768879242),(1407,4178567593700861147179912358264863),(1415,12322785372643577421855),(1416,37481017459623292949594152),(1422,14508844018487257410486286),(1425,136903762043084),(1440,40805194249438530522906642),(1460,195166803951656),(1464,9150512868060786516039),(1469,10551929453568162258958),(1480,2398324453952576544793),(1486,9150512907648506642489),(1490,16926990841650492131713038),(1495,1121523315305357481),(1501,458071970269077539887304269856),(1502,4612122915974116933661),(1515,1139547611030438069),(1516,1585388571379564576),(1541,7600923336362504347663),(1542,8486511180284925698087),(1548,11142342363015744405542),(1549,963870386017198219),(1557,86866720579599),(1558,113260301246479),(1559,26296202859679909463449614),(1563,12617969311018801094687),(1593,1974499),(1601,26297162157928485549760526),(1602,65289927304997658451706002),(1611,1085491220020134100),(1612,131956429406289),(1616,255041945181199821217651351566),(1617,8486466127797655748697),(1618,1121524415823773900),(1626,123155906789409),(1634,10335526995),(1635,7600878300365559554063),(1644,108202698242195238399959087),(1655,6715326496793754263686),(1661,16980476129),(1662,132504104665268),(1673,1841989291971141638),(1675,1914091971019407408),(1690,74961665925842512922214550),(1702,1013416031379914905),(1706,8486430115490425069607),(1709,126456051392551),(1715,9150620988537844391975),(1720,279803768724178316658479456278),(1724,6125438744705404038538038238920710),(1728,11806425149670160719904),(1732,23878056036510077672480790),(1737,279794095952431733781381193750),(1742,1013416029702013070),(1743,1824026575072108616),(1745,1121530462734844057),(1751,1013430876934668495),(1758,1823983689688825871),(1774,108202661326189092844003375),(1786,26296534923593984359268377),(1787,83567246254135),(1789,83568722632727),(1791,10551893420373096783894),(1792,86441406191725022686732313),(1803,1950145502217715726),(1810,139104932823154),(1816,240186664156269352916145717279),(1824,1932165742687092768),(1829,100615582834826),(1832,138554573144176),(1839,10552249226735435120654),(1857,871584748658219275904130596896),(1879,9298086840441269624910),(1880,9298122867041077305433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x110405d83fd0ca1 0xd6c15586850d7a 0x30343ef80c10592 0x7439f87c30f1a) (w 0x15d463980930e42 0x400280270ae6 0x200ec0150e3a 0x5201ec0150126)) (q (w 0xd6c03640938ae6 0x1f0c3f387df06d6 0x26600280270e7e 0x2ec470804b041d) (w 0x1540a2404b8fa2 0x9c06087070432 0x12ac42540558282 0x1d040e4828b054e))) (q (q (w 0x9b401380550e92 0xd6c12e40558022 0x1cfc3e187e70fbe 0x664308800500aa) (w 0x24d42ba87d10e42 0x74458803d0126 0x12c000871d002a 0x24d400e87210e3a)) (q (w 0x5638c803d0126 0x37dc00ec031004d 0x1a3445c87191bf6 0x120c390800700fa) (w 0x28dc21880bf1372 0x15ec38e80270282 0x40028573002a 0x266c45e801c800f)))) (q (q (q (w 0x22c438e89a11bf6 0x1405f8721004e 0x15cc00080070af6 0x1e38c80010042) (w 0x37d400ec65f1229 0x39c3908021841e 0x1c7406a815504da 0x50400382db0066)) (q (w 0x5400280010862 0xf0c00840318e32 0x36c25e81c50e42 0x5040038015000a) (w 0xdd4039403d8002 0x9b4008404b800a 0xcc38e803d0042 0xb6c0a081210e42))) (q (q (w 0x540138001000e 0x15401e88a480ab 0x2dc045403d800e 0x1c4438c872910fe) (w 0xcc38e8005007a 0x504013800705b6 0x13c195403d8002 0x124c1a683ab1836)) (q (w 0x36c25e87cb192e 0x156002814102b6 0x44452826d0041 0x13f402a810f0e42) (w 0xc401e85750862 0x140a082db0066 0x1c00a871d0002 0x1c0708000800f))))) (q (q (q (q (w 0x1ef2003c57d0003 0x1e1c3dc87b51212 0x36f433d40118e72 0x10f420d89190106) (w 0x328c42787730e82 0xaa41558d670392 0x1adc41886430406 0x1a34347864b1172)) (q (w 0x4439e825b10be 0x200ac7211162 0x129c33640218b02 0x14003802109fa) (w 0x11b438285ec8063 0x1ef405e80530a3e 0x1ce43c387b30f6a 0xa445880270ed6))) (q (q (w 0xf600280010796 0x22e469a80b70551 0x1a34136871904de 0x9c01e885f0026) (w 0x41e580291162 0xe4c517403d800a 0xf4009826f097a 0x8427e85930062)) (q (w 0x41e580290e52 0x42bb8005000e 0x115438387228063 0x10b424b82fd0b5a) (w 0x7cc4578625097a 0x1c845eb84a70ca2 0x8400384fd0e7a 0x1400083cb0052)))) (q (q (q (w 0xa5c588403d8062 0x94c12b8c370836 0x424231827700b2 0x1d143ff8a7b1722) (w 0x4400a87770f26 0x9c010803d1162 0xa401887210c22 0x4600280010796)) (q (w 0x4400ac5770001 0xa2c368805c8023 0x462e580108063 0xf6013808b1ca1) (w 0x17ec2ff84e91949 0xf41074055800a 0x244202cc719007b 0x14cc1ce83db101e))) (q (q (w 0x32140888b2306d2 0xa413785211216 0x17601b80050796 0x1cf402c801106a1) (w 0xa400384fd00ba 0x4400280010796 0x16600085770042 0x4400384fd021d)) (q (w 0xf2c01480590042 0xf202cc0050002 0x1cf400388a50aee 0xa438e801100b2) (w 0x4600280010796 0x4201ec9b30015 0x21b400540118b96 0x6c02cc141006e)))))) (q (q (q (q (q (w 0x13f425386510522 0x364c7284073800a 0x2dc03ec8a5041e 0xa8c0aa886d04da) (w 0xf2c0148141006e 0x1cc0028577004e 0x4401080070e3a 0x223408840738002)) (q (w 0x140098141006e 0x1f44720824c8107 0xaa40e282bd0d0a 0x50402c80b70036) (w 0x1c8400981fb04da 0x22c400880270106 0xf2c014802100e6 0x5400380050002))) (q (q (w 0x41e580290e32 0x15dc03e4015800a 0x43c13687210182 0x1cc013820f0026) (w 0x1400083cb0052 0x1c27e80150e3a 0xf2c01487190042 0xca00ac0050002)) (q (w 0xa400381fb0282 0x4400280010796 0x62c0194001802a 0xd0a003c1410606) (w 0x9ea008c5e7053e 0x1f143ef801580de 0x4200dc0270ee6 0x784030826f0366)))) (q (q (q (w 0x4002857b00a2 0x40d480508023 0x6ca008c011000a 0x49c010c5e700c2) (w 0x15d402880b3004e 0x82014c0110002 0x1400082dd0ace 0x44013802902ea)) (q (w 0x8400282288043 0x153429040118022 0x19546428cef09f6 0x9bc00080031322) (w 0x1b441574021800a 0x9c00280bd00a6 0x299425587150e22 0x6c01084551646))) (q (q (w 0x15cc394857b04de 0x9540964029800a 0x2e454580af038e 0x2f401383e500de) (w 0xc01487188067 0xcc3e640298002 0x1b84283851f103e 0x72400280bd00a6)) (q (w 0x1e427b8711004e 0xc13782790036 0x15cc394857b0022 0xce01480050002) (w 0x1dcc3bd82270ee1 0x15ec01987330eda 0x1c6401485730e52 0x8f2014c0010006))))) (q (q (q (q (w 0x193435c845f04ca 0x25c3ef40339c02 0x226435c86db0066 0x1c7c0138e010c9a) (w 0x12ac29840338e42 0x1d0439f806f1ae2 0x9c019873b0e8a 0x248c03840338e42)) (q (w 0x18639982010ee2 0x1cd43c783850f19 0x1840198cc70f12 0x1cf439080270ae6) (w 0x15ec00080030052 0x240c23b80208053 0x86014857b000a 0x1c94014c097004d))) (q (q (w 0x193444c86b90db6 0xa2019c0271c02 0x1d0444c86b90db6 0x1c7c08280330c9a) (w 0xc010873d0e42 0x1c6438a80010af6 0x2ea010c0010006 0x15d40088729048a)) (q (w 0x84013806f000a 0x394446d80ba8067 0x4401380330e42 0xce05e85750042) (w 0x212030c0050129 0x12ec28880350056 0x1542ff84df069a 0x40028baf0bf6)))) (q (q (q (w 0xff40b0851a8057 0x11544868a2706aa 0x70c34c807f0056 0x9b45d282ad057e) (w 0x1c84040801303f6 0x193444c803300c2 0xc013806f1bfe 0x2f400280010042)) (q (w 0x1c5438c87110e3e 0x33f2015c0010006 0x9bc3368c850be6 0x5d429082dd0006) (w 0x13f401380050002 0xd610b87f28067 0x1b6c01987210052 0x37fc32688990d72))) (q (q (w 0x840088027149e 0x8400881f50056 0x1c5400080030e32 0x4c429820e8057) (w 0x1c64013806f11c2 0xc01580210022 0x8400881f50002 0x862c080118e2a)) (q (w 0x1442be84fd00b9 0x2094154402b8002 0x1c12019c2d112aa 0xcc3a0884100a6) (w 0x2dc13680270e5a 0x13f42c9826f00f6 0x4c002800100a2 0x1ccc019877a80bb))))))) (q (q (q (q (q (q (w 0x321405b845500ba 0x4c137826d00f6 0x13f429085930e52 0x23742df800300a2) (w 0x15f42bb80210056 0x1c640008011000a 0x281a010c0010006 0x17ec1ed82bf00c6)) (q (w 0xae13684df092e 0x442be80210fb1 0x9bc4ff80248023 0x1cba010c005039a) (w 0x504302802100a2 0x4008857b0e4e 0x1405f80108043 0xc4c26f82bc804b))) (q (q (w 0x15440b4821b09b2 0x20ca019c54d0742 0x1c1c220811706b6 0x138c36386b71bf6) (w 0x12ac1fe8c990e46 0x50401982cf05d2 0x15cc2be80110276 0xc3908051000a)) (q (w 0xce01080250002 0x1402ec08301cd 0x10f466289ee80c3 0xab434286bd111e) (w 0x3ac401a80c10392 0x144390815d01f6 0x504136860500c2 0x8401980130e4e)))) (q (q (q (w 0x40088331004e 0xb44036836a8043 0x9c757876306b6 0x2dc421f4033800a) (w 0x1b1c34386b706d6 0x1c9401989ef0da2 0x14dc09d80270182 0x439080510af6)) (q (w 0x4401080250fa2 0xb4404c40338e22 0x14dc019873f0fce 0x943e887210af6) (w 0x1d92012c57d0042 0x57407d88e102ee 0x181419880510e42 0x84012805d0e4e))) (q (q (w 0x400280110276 0x2fc0a080b08043 0x400280270afa 0x7c48780f6804b) (w 0x44c4c38d9d1376 0x69c01281fb0282 0x1400880030042 0x4600085df0002)) (q (w 0x440c380470bb9 0x14003401f8002 0x7c00880010006 0x25d42b185408003) (w 0xa5400080051356 0x2be2003c001000a 0x1204137899104f2 0x255a008c0050002))))) (q (q (q (q (w 0x8043bb84cf102a 0x247a00fc0cd0636 0x30340f187e304b6 0x35c2010c7710f66) (w 0x3552012c7af0a72 0xce718891900de 0x1fb45bd882b12ad 0x11e3bb81f705ee)) (q (w 0x96c3aa8bbd0f9d 0x360202ec025108e 0x5e434683e5136a 0xbba030c25b0c96) (w 0x37fc3e789b51572 0xb042ff851d00c2 0x115c01982bf058e 0x9402e825b08b6))) (q (q (w 0x248c25a8892804b 0x943be874d099e 0x13e4160865a804b 0x29ec02382d7123e) (w 0x943bb87b903ee 0x9601380050042 0x2a4c12d80671941 0x1dc43bb876d1246)) (q (w 0x31c067801f0ed6 0x1401380cd0636 0x51c02e85ce803f 0x121c1d087070246) (w 0x7c010802508aa 0x1c8429b8001004e 0x7e2bd80070022 0x1e4c3c484b50ded)))) (q (q (q (w 0x1e1c3a7878d0f32 0x1c013801f0ece 0x8441fe827a803f 0x960138c0b0f5e) (w 0x4141f28d170c9d 0x186401f80a280bb 0x194379858d0c2e 0x1f143e7891f00a6)) (q (w 0x17fc28e805d1aaa 0xcc15f82c70582 0x14dc013802504b6 0x15ec3908007000a) (w 0x17603586de807f 0x1b542ff8d9f1775 0x377466c84f90a3a 0x1dcc3b6835700ba))) (q (q (w 0x8401f876b0efa 0x1c8401380050a6e 0xfe2bd80070022 0x17465080191bb9) (w 0x1dc43b6892304b6 0xc6c06380cf0ed6 0x14dc002803f019a 0x44390857b004e)) (q (w 0x8841608b688033 0x18746c488c309f2 0x11c0668b7b0122 0x1ee40fb87c914f6) (w 0xfe01380050eee 0xfa023c4c70639 0x4439085370032 0x7c02384870af6)))))) (q (q (q (q (q (w 0x23b406140198002 0x1e643c98cc70f12 0x643b387870f1a 0x662be8007004e) (w 0xbb418782c50dc5 0x7e002800102de 0xba030c2790015 0x193435f86e11132)) (q (w 0x1ed41908b7b00a6 0x140138c0b0f5e 0x284504402f819a 0x1d6c35984b5156a) (w 0x1a3436380290fe6 0x192c44c86b90db6 0x9c1ab81050c9a 0x1c842bb871f019a))) (q (q (w 0x230c38f40658022 0x11c04682bf1ab6 0x15dc0008005004e 0x19e0088721019a) (w 0x2c3c34d83770731 0x1ac435f8c83087e 0xcb4029835b0cb2 0x1fa43ef81e30f86)) (q (w 0xbc03380650eb2 0x3f40028027019a 0x1c842bb85e30002 0x6400387150022) (w 0x7c38c857b003e 0x457c89908033 0x7e002826f04f2 0x133c0b984e103c5)))) (q (q (q (w 0x1b7c34a8653111e 0x114c1aa89570dc2 0x1e400584f701be 0x27fc4b384ab0246) (w 0x11fc1d0804714ca 0x6c00f845508ea 0x9bc39480b504f2 0x9c00c8001000a)) (q (w 0x359c6c4402f8af6 0x96c0198b9d0596 0x9c0668021004a 0x17c3b840218e42) (w 0xbc390803f0042 0x642bd8537000a 0x1ed200cc57d0e32 0x863d787bd0076))) (q (q (w 0x2aba00cc5730031 0x138449786d10c2a 0xa3c0e040258c26 0x2c18a898d05be) (w 0x1400c830f058a 0xe452440198002 0x9c32588b9005f 0x2992019c0cd000a)) (q (w 0x9bc00f8475098a 0xa6a01cc001000a 0x9201dc4b51126 0x18fc017402588ba) (w 0x9c33886751132 0x247a017c0cd000a 0x15cc01389a102fa 0x9c06687250392))))) (q (q (q (q (w 0x4439087190af6 0x37fc4648028807f 0x33402986e10d7e 0x182014c005004e) (w 0x18bc23d826f02d6 0x1cb202fc001000a 0x30b439281c90292 0x1c842be8719004e)) (q (w 0x642bd871d00be 0xb2c6b34019807e 0x17e48c891f007f 0x3e00780190e29) (w 0x392c00040198ab6 0xae407989e480c3 0x38c06c80610342 0x4002816f0646))) (q (q (w 0x2684650872480c3 0xf742bd871f1856 0xa9450b83a5021a 0x61c01384bf008e) (w 0x64291871904c6 0x3c372800100c2 0x121c2628e24801f 0x6600080050152)) (q (w 0xae483838b0055 0x19444ba848f0b6d 0x1410980010332 0x5600a8026808f) (w 0x88c29e86f303dd 0x220458e81e90582 0x18612d80cd185e 0x1f62032c96f0675)))) (q (q (q (w 0x5d401340198032 0x18941b0802a80cf 0xdc0988111091e 0x19c00284a70002) (w 0x18b432881f30236 0x1362015c4fd000a 0x2c042820d077a 0x5a4000887d04de)) (q (w 0xa4a033c1fb000a 0x81c3028a49024a 0x11431f8d811af2 0xbc342868d0dce) (w 0x247c15680690066 0xb040338721019a 0x72412d8447058e 0x4c01a8e5104da))) (q (q (w 0x64015802709fa 0x23c34f81f480d3 0x13ec4ff8355072e 0x4240826f0b56) (w 0x1427e8169004e 0x81c302829280d7 0x1a3437380451b02 0xb1c1608033005e)) (q (w 0x72412d8447123e 0x4c01a8e5104da 0x1ac3908033804e 0x1a40a981390236) (w 0xae00c80050056 0x444022c7eb0135 0x21f44858067113a 0x19e00284fd0002)))))))) (q (q (q (q (q (q (w 0x15dc01a802903e9 0xac02380670e42 0x3c38e801909fa 0x123c29589068057) (w 0x400286510b6e 0x1c540158718808f 0x44401b8b9c8057 0x2dc06f801500ca)) (q (w 0x1ca4016826f04b6 0x9b40008005004e 0x2e740378060802b 0x96c032894b0596) (w 0xb6066801304da 0xb43e481d30159 0xb606680270a06 0x4c00a87210b02))) (q (q (w 0x96c11d8064802b 0x9b400a87e311ae 0x1c7400280270026 0x5638c800f0056) (w 0xb2c136825b00c9 0x18647080131ca2 0x52033cb9d15fd 0x8cc47040158aea)) (q (w 0x1ae4668dfe80d3 0x1ac036c0b700f5 0x9b4002826f004e 0xdc57c803c80e3) (w 0x1ed40e480710f5e 0x141378001004e 0x1ac01f8a06807b 0x30b4503403f80de)))) (q (q (q (w 0x9b4013803f173a 0x3c27e80051216 0x142c9826f00da 0x242c01e800f09fa) (w 0x13f400285930a42 0xf600a800f0056 0xf401b80570221 0x4002826f1216)) (q (w 0xf6007801509fa 0x1a8431f8d131491 0xd641da8685096e 0x13ac156800d0832) (w 0x2c61b843f0922 0xdc35f86d104da 0x724029801303f6 0x1ef43da802108ba))) (q (q (w 0x33400280270f66 0x14c22e80308043 0x1f146aa87cd0f86 0x9c009826d007e) (w 0x82a018c0cd000a 0x29246c08293024a 0x18fc346816d1832 0xb0434288b9005e)) (q (w 0x111c156805f058e 0x1fe43ff8d6704b6 0x9b406680270fe2 0xcfc550402f8026) (w 0x96c35e888f186e 0x288c03286850246 0xbc165845d14ea 0x9b40668611004e))))) (q (q (q (q (w 0x44400685770026 0x1c8c01b80050026 0xf439080210062 0x18440158015001e) (w 0x94397400d8e32 0xd4447080bb00d2 0x340878721114a 0x5400784fd000a)) (q (w 0x1c02006c7150056 0x156c0068015801e 0x1424684ca801b 0xfcc27640218002) (w 0x4002847b013e 0xb438c402b897a 0xac39085810aea 0x1c740068021001e))) (q (q (w 0x36bc1c084ec8043 0x4002847b04de 0xb60028e248057 0x115450b83c719f5) (w 0x33401f8067022a 0x4009826d004e 0x16f401587210e3a 0xb40108005001e)) (q (w 0x8638c800d097a 0x12ec24f83bb09d9 0xafc6d1805509be 0x3342ba89a100ca) (w 0x9c24680950e42 0xae002826d0002 0x14025862f00ed 0x72016c1fb0002)))) (q (q (q (w 0x33457680610a46 0xac034802d0e42 0x9b40068001004e 0x841a888a50026) (w 0x4cc081401d801e 0x160c43e808f0016 0x13f40b481fb0002 0x4945a0402b800a)) (q (w 0x1c9c11c818f064a 0x268400586e702e2 0x18fc3468e510066 0x22e42bb80370ce6) (w 0xab40fa86830d0a 0xac39080cd0052 0x4c13681fb001a 0x7401a81c906a2))) (q (q (w 0x9c0078021114a 0xfc2bb81f48053 0x111c3908e51019a 0x7240148069021e) (w 0xd4400e84fd006a 0x140138021114a 0x1c54007801304da 0x1241178144803b)) (q (w 0xa9401381650136 0x1b940c384bf0272 0x54007800d003a 0x138c1cb80e4801b) (w 0x29435886d103b2 0x35c436400f84b6 0x662bd8018802b 0x1f840ec853b0b1d)))))) (q (q (q (q (q (w 0x29400786b10de6 0x2dc032401d84b6 0x18c19587190e56 0x96c009826d003a) (w 0x9c64c871f003b 0x3400c857b0e3a 0x35c02d40198e52 0x40a0801900b2)) (q (w 0x15d42bd81fb001a 0xdc00a82a28033 0x5600080050282 0x61c062883d032d) (w 0x3406580188043 0x1c00a81748033 0x1e00c800d004e 0x2a014c0ed0019))) (q (q (w 0x2601380010012 0x29400786d11d05 0x2406b832b00c6 0x34000802705ca) (w 0x1c8c38e8c991342 0x9c00380290e42 0x27da004c57d0e52 0x41c00e87cd1aaa)) (q (w 0x39c13687230e52 0x1464c871d0026 0x244d08019001a 0x3400a8027000e) (w 0x6740318526800f 0x9c01d80010e26 0xa4390872f0e46 0x1c7401389a1001a)))) (q (q (q (w 0x1ca400c80071932 0x1e00387d90afa 0x32646508135010d 0x1c944d082f30e3e) (w 0x61c13187190042 0x340008027000e 0x262b980078032 0x2427e80470fb1)) (q (w 0x39a007c019000e 0x560068009000a 0x11740978bd90515 0x1c8c396872b1ab6) (w 0x1c7427e80050e32 0x6400780150e42 0x24009826d004e 0x1cbc01287208027))) (q (q (w 0xd4407388a500d2 0x3c00988e10176 0x15dc00680050012 0xff41744007800e) (w 0x1340a7826d05ce 0x6041ad80b7009e 0x72438f817f0046 0x98c38c8021026a)) (q (w 0x1c39282f3030e 0x3400080270032 0x260d282d4800f 0x37400680070002) (w 0x112003c005001a 0x1c02880050266 0x2c06f8aaa801b 0x416d826f001a))))) (q (q (q (q (w 0x1c02880050af6 0x1c01c8050801f 0x1ec06f81108027 0x4137800d1216) (w 0x1c02880050b26 0x3c009800d89fa 0x15f42c0800c801f 0x3e3ec800d801e)) (q (w 0x17428440138af6 0x1ddc10081c90a3e 0x1dc43b687730ef6 0xc00980270ece) (w 0x12d42714015800e 0x397c32586c70e26 0x1c8c38c8019985a 0x443978c990e42))) (q (q (w 0x42ac80410ae6 0x9c00680070006 0x385c37089568023 0x27fc229812306aa) (w 0x2c23a84f701be 0x9e400d801f00f2 0x1c6413780b50e52 0x340008005002e)) (q (w 0x4c0088027185a 0x1f12005c0070006 0x4e41fe82310112 0x30b400c80cd03fe) (w 0xc01387231932 0x4f200bc013000e 0x1e243c9878f11a6 0x343978015002e)))) (q (q (q (w 0x1c8c0088537185a 0xc013800b0e42 0x1ff200ac013000e 0x34406c81c104a2) (w 0x117417880750086 0x1cb465a87290e3e 0x1c8439180150e5e 0x3400080050016)) (q (w 0x1c0088027185a 0xb52005c00f0ae6 0x2c00080070346 0x36006849c8017) (w 0x9446a6400b8016 0xd6c28a881d057e 0xf54396871f0a3e 0x6bc069872105b2))) (q (w 0x1c00080050016 0x9c61680270392 0xb6439480030e32 0x2c00080130e4a) (w 0x240068715000e 0x10016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h8 h59 h61 h72 h94 h95 h109 h111 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2573951 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4164,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1011 82),Z2068,(R Z3123 u128 128)⟩,⟨(R Z351 u72 72),Z1274,Z2259,Z3575⟩,⟨Z590,Z1446,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3862⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1826 98),(R u127 (R u119 Z2849 119) 127),Z4022⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1077 18),(R u34 Z2135 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),(R (R u109 Z2324 109) u111 111),Z3641⟩,⟨Z617,Z1504,Z2654,(R (R Z3907 u8 8) u72 72)⟩,⟨Z807,(R u109 Z1886 109),(R u61 Z2917 61),Z4056⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1154 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3339⟩,⟨Z522,Z1395,(R u109 Z2361 109),Z3730⟩,⟨(R u109 Z654 109),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u119 Z2727 119),Z3934⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),Z2966,Z4103⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1210,Z2231,Z3498⟩,⟨Z548,Z1424,(R (R Z2458 u47 47) u64 64),Z3792⟩,⟨Z719,Z1779,Z2787,Z3958⟩,⟨(R Z965 u81 81),Z2014,(R Z3017 u114 114),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1038,Z2093,(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u1 Z417 1),(R Z1285 u81 81),Z2266,Z3602⟩,⟨Z597,(R u61 Z1457 61),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z778,(R u98 Z1836 98),Z2859,Z4038⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1089 18),(R u98 Z2151 98),(R (R Z3228 u94 94) u125 125)⟩,⟨Z472,(R (R Z1364 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3680⟩,⟨Z621,Z1514,Z2682,(R (R Z3914 u8 8) u72 72)⟩,⟨Z815,(R u109 Z1898 109),(R u61 Z2930 61),Z4062⟩⟩,⟨⟨(R u65 Z227 65),(R u119 Z1162 119),Z2211,Z3445⟩,⟨Z529,Z1400,(R u109 Z2365 109),Z3760⟩,⟨(R u109 Z659 109),(R u34 Z1723 34),Z2733,Z3938⟩,⟨Z935,(R u98 Z1950 98),(R Z2990 u50 50),Z4110⟩⟩,⟨⟨Z317,Z1226,Z2240,Z3517⟩,⟨Z555,Z1428,Z2474,Z3823⟩,⟨(R Z723 u94 94),Z1790,Z2794,Z3965⟩,⟨(R u18 Z972 18),Z2028,(R (R Z3093 u59 59) u64 64),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1057,Z2106,Z3177⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),Z2271,Z3617⟩,⟨Z607,Z1490,(R u119 Z2626 119),(R (R Z3895 u8 8) u72 72)⟩,⟨Z784,(R u98 Z1840 98),(R (R Z2884 u55 55) u64 64),Z4045⟩⟩,⟨⟨Z187,(R u82 Z1109 82),(R u98 Z2158 98),Z3321⟩,⟨(R Z507 u66 66),Z1370,Z2343,Z3688⟩,⟨Z645,Z1606,(R Z2696 u114 114),Z3918⟩,⟨(R Z824 u72 72),(R u34 Z1910 34),Z2948,Z4068⟩⟩,⟨⟨(R u65 Z237 65),Z1182,(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨Z539,Z1404,Z2370,Z3764⟩,⟨Z665,(R u98 Z1739 98),(R u119 Z2742 119),Z3945⟩,⟨(R Z941 u17 17),(R (R Z1983 u47 47) u55 55),Z2997,Z4115⟩⟩,⟨⟨Z340,Z1239,Z2250,Z3539⟩,⟨Z559,Z1433,(R (R Z2485 u111 111) u128 128),Z3831⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1795 u97 97),(R Z2804 u114 114),Z3972⟩,⟨(R u82 Z997 82),Z2054,Z3112,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1069,(R u34 Z2122 34),(R u61 Z3186 61)⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),(R u109 Z2309 109),Z3632⟩,⟨Z613,(R (R Z1498 u94 94) u125 125),(R u119 Z2639 119),(R (R Z3901 u8 8) u72 72)⟩,⟨Z793,Z1868,Z2898,Z4049⟩⟩,⟨⟨(R u1 Z205 1),Z1129,Z2179,Z3328⟩,⟨Z513,(R (R Z1390 u95 95) u123 123),(R u109 Z2356 109),Z3719⟩,⟨Z650,(R (R Z1630 u31 31) u64 64),(R u61 Z2705 61),Z3925⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z4075⟩⟩,⟨⟨Z281,Z1189,Z2226,Z3491⟩,⟨Z544,Z1412,Z2381,Z3784⟩,⟨Z690,Z1754,Z2767,Z3952⟩,⟨Z952,(R u119 Z2003 119),Z3010,Z4121⟩⟩,⟨⟨Z344,Z1262,Z2255,Z3559⟩,⟨Z563,Z1439,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3854⟩,⟨Z751,(R u34 Z1811 34),(R u127 (R u119 Z2841 119) 127),Z3978⟩,⟨(R u82 Z1007 82),(R Z2062 u72 72),(R (R Z3119 u123 123) u128 128),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4165,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1012 82),Z2080,(R u63 (R u61 Z3125 61) 63)⟩,⟨(R u1 Z411 1),Z1277,Z2261,Z3577⟩,⟨Z593,Z1447,Z2594,Z3863⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1827 98),(R u127 (R u119 Z2850 119) 127),Z4023⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1081 18),(R u34 Z2137 34),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R Z1337 u94 94),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3644⟩,⟨Z618,Z1510,(R Z2670 u50 50),(R (R Z3909 u8 8) u72 72)⟩,⟨Z809,(R u109 Z1887 109),(R u61 Z2918 61),Z4059⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1155 u31 31) u55 55),Z2198,Z3434⟩,⟨Z524,Z1397,(R u109 Z2362 109),Z3745⟩,⟨Z656,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u119 Z2729 119),Z3935⟩,⟨Z917,(R u98 Z1943 98),Z2977,Z4105⟩⟩,⟨⟨Z300,Z1213,Z2233,Z3500⟩,⟨Z550,Z1425,(R (R Z2459 u47 47) u64 64),Z3794⟩,⟨(R Z720 u94 94),Z1780,Z2788,Z3959⟩,⟨(R Z966 u81 81),Z2016,Z3071,Z4137⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1039,(R u109 Z2096 109),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u1 Z420 1),(R Z1286 u81 81),Z2267,Z3613⟩,⟨Z598,(R u61 Z1465 61),(R (R Z2620 u55 55) u59 59),Z3872⟩,⟨Z780,(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),Z4039⟩⟩,⟨⟨Z139,(R u18 Z1094 18),(R u98 Z2152 98),Z3317⟩,⟨Z486,(R (R Z1366 u31 31) u59 59),Z2329,Z3683⟩,⟨Z630,Z1515,Z2690,(R (R Z3915 u8 8) u72 72)⟩,⟨Z816,(R Z1901 u97 97),Z2932,Z4063⟩⟩,⟨⟨(R u65 Z231 65),(R u119 Z1168 119),(R (R Z2217 u111 111) u123 123),Z3460⟩,⟨Z530,Z1401,Z2367,Z3761⟩,⟨(R u109 Z660 109),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2736,Z3939⟩,⟨Z936,Z1958,Z2992,Z4111⟩⟩,⟨⟨Z318,(R Z1231 u72 72),Z2241,Z3521⟩,⟨Z556,Z1429,Z2476,Z3826⟩,⟨Z724,Z1792,Z2799,Z3966⟩,⟨(R u18 Z981 18),Z2039,(R (R Z3094 u59 59) u64 64),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1058,(R u109 Z2109 109),(R u61 Z3183 61)⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2273,Z3618⟩,⟨Z608,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u119 Z2627 119),(R (R Z3896 u8 8) u72 72)⟩,⟨Z787,(R u98 Z1841 98),(R u119 Z2889 119),Z4046⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u82 Z1114 82),(R u98 Z2160 98),Z3324⟩,⟨(R Z509 u66 66),Z1381,Z2344,Z3704⟩,⟨Z646,Z1617,(R Z2697 u114 114),Z3919⟩,⟨(R Z825 u72 72),(R u34 Z1911 34),Z2958,Z4070⟩⟩,⟨⟨(R u65 Z238 65),Z1184,(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨Z541,Z1406,Z2371,Z3765⟩,⟨Z671,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2751 u125 125),Z3946⟩,⟨Z948,(R (R Z1984 u47 47) u55 55),Z2998,Z4118⟩⟩,⟨⟨Z341,Z1247,Z2252,Z3540⟩,⟨Z560,Z1436,(R (R Z2486 u111 111) u128 128),Z3832⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1796 u97 97),(R u127 (R u119 Z2834 119) 127),Z3975⟩,⟨(R u82 Z998 82),Z2058,Z3113,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1070 u81 81),(R u34 Z2125 34),(R u61 Z3187 61)⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R u109 Z2311 109),Z3633⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),(R Z2644 u123 123),(R (R Z3902 u8 8) u72 72)⟩,⟨Z796,(R (R Z1877 u33 33) u45 45),Z2901,Z4050⟩⟩,⟨⟨(R u1 Z206 1),Z1135,(R (R Z2191 u47 47) u59 59),Z3333⟩,⟨Z517,(R (R Z1392 u95 95) u123 123),(R u109 Z2357 109),Z3721⟩,⟨(R u109 Z651 109),(R (R Z1631 u31 31) u64 64),(R u61 Z2708 61),Z3928⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R Z2963 u125 125),Z4076⟩⟩,⟨⟨Z282,Z1191,Z2228,Z3493⟩,⟨Z545,Z1413,Z2435,Z3787⟩,⟨Z701,Z1763,Z2768,Z3955⟩,⟨Z960,(R Z2006 u111 111),(R Z3013 u114 114),Z4122⟩⟩,⟨⟨Z346,Z1265,Z2256,Z3560⟩,⟨Z564,Z1440,Z2525,Z3858⟩,⟨Z752,(R u34 Z1812 34),(R u127 (R u119 Z2843 119) 127),Z3979⟩,⟨(R u82 Z1008 82),(R Z2063 u72 72),(R (R Z3120 u123 123) u128 128),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4166,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R (R Z2089 u33 33) u45 45),(R u63 (R u61 Z3126 61) 63)⟩,⟨(R u1 Z414 1),Z1280,Z2262,Z3578⟩,⟨Z594,(R u61 Z1454 61),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1828 98),(R u127 (R u119 Z2852 119) 127),Z4034⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1083 18),(R u98 Z2145 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1341,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3661⟩,⟨Z619,Z1512,(R Z2671 u50 50),(R (R Z3912 u8 8) u72 72)⟩,⟨Z810,(R u109 Z1892 109),(R u61 Z2919 61),Z4060⟩⟩,⟨⟨(R u65 Z221 65),Z1156,Z2200,Z3437⟩,⟨Z525,Z1398,(R u109 Z2363 109),Z3756⟩,⟨(R u109 Z657 109),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u119 Z2730 119),Z3936⟩,⟨Z922,(R u98 Z1944 98),Z2978,Z4108⟩⟩,⟨⟨Z314,Z1217,Z2235,Z3505⟩,⟨Z551,Z1426,(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨(R Z721 u94 94),Z1781,Z2789,Z3960⟩,⟨Z970,Z2019,Z3091,Z4138⟩⟩⟩,⟨⟨⟨Z88,(R Z1048 u17 17),(R u109 Z2102 109),(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),Z2268,Z3614⟩,⟨Z599,(R u61 Z1466 61),(R u119 Z2621 119),Z3873⟩,⟨Z781,(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64),Z4041⟩⟩,⟨⟨Z175,(R u82 Z1103 82),(R u98 Z2154 98),Z3318⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),Z2341,Z3684⟩,⟨Z632,Z1516,Z2691,(R (R Z3916 u8 8) u72 72)⟩,⟨Z819,Z1905,Z2946,Z4064⟩⟩,⟨⟨(R u65 Z232 65),(R u119 Z1171 119),(R Z2218 u111 111),Z3463⟩,⟨Z531,Z1402,Z2368,Z3762⟩,⟨(R u109 Z663 109),(R u98 Z1735 98),(R u119 Z2738 119),Z3940⟩,⟨(R Z938 u17 17),(R (R Z1979 u47 47) u55 55),Z2994,Z4112⟩⟩,⟨⟨Z319,Z1235,Z2242,Z3525⟩,⟨Z557,Z1430,(R (R Z2482 u111 111) u128 128),Z3829⟩,⟨Z726,(R Z1793 u97 97),(R Z2801 u114 114),Z3969⟩,⟨(R u18 Z983 18),Z2042,(R (R Z3096 u59 59) u64 64),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1063,(R Z2114 u97 97),(R u61 Z3184 61)⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),Z2275,Z3619⟩,⟨Z610,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u119 Z2632 119),(R (R Z3897 u8 8) u72 72)⟩,⟨Z789,Z1850,(R u119 Z2891 119),Z4047⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R u82 Z1115 82),(R u98 Z2161 98),Z3325⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),Z2345,Z3706⟩,⟨Z647,(R (R Z1628 u31 31) u64 64),(R Z2699 u114 114),Z3923⟩,⟨(R Z827 u72 72),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z4073⟩⟩,⟨⟨(R u65 Z239 65),Z1186,Z2223,Z3488⟩,⟨Z542,Z1407,Z2374,Z3773⟩,⟨Z677,Z1746,Z2753,Z3949⟩,⟨Z949,(R u119 Z1987 119),Z3003,Z4119⟩⟩,⟨⟨Z342,Z1251,Z2253,Z3542⟩,⟨Z561,Z1437,(R Z2487 u128 128),Z3848⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,(R u127 (R u119 Z2837 119) 127),Z3976⟩,⟨(R u82 Z999 82),(R Z2060 u72 72),Z3117,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1072 u81 81),(R u34 Z2128 34),(R Z3203 u64 64)⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u109 Z2320 109),Z3635⟩,⟨Z615,Z1502,Z2647,(R (R Z3903 u8 8) u72 72)⟩,⟨Z804,(R u109 Z1880 109),(R Z2911 u128 128),Z4053⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1151 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3335⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),(R u109 Z2358 109),Z3722⟩,⟨Z652,Z1649,(R u61 Z2709 61),Z3929⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z4077⟩⟩,⟨⟨Z293,Z1197,Z2229,Z3495⟩,⟨Z546,Z1421,(R (R Z2456 u47 47) u64 64),Z3789⟩,⟨Z704,(R Z1770 u33 33),(R Z2778 u50 50),Z3956⟩,⟨Z961,Z2011,(R Z3015 u114 114),Z4123⟩⟩,⟨⟨(R Z349 u72 72),Z1268,Z2257,Z3561⟩,⟨Z565,Z1441,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3860⟩,⟨Z755,(R u34 Z1813 34),(R u127 (R u119 Z2846 119) 127),Z3980⟩,⟨(R u82 Z1009 82),Z2064,(R Z3121 u123 123),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u109 Z2091 109),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u1 Z415 1),(R Z1282 u81 81),Z2265,Z3579⟩,⟨Z595,(R u61 Z1456 61),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z777,(R u98 Z1829 98),(R u119 Z2855 119),Z4035⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1087 18),(R u98 Z2148 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z471,(R (R Z1363 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3670⟩,⟨Z620,Z1513,Z2681,(R (R Z3913 u8 8) u72 72)⟩,⟨Z813,(R u109 Z1893 109),Z2922,Z4061⟩⟩,⟨⟨(R u65 Z226 65),(R u119 Z1159 119),Z2205,Z3439⟩,⟨Z528,Z1399,(R u109 Z2364 109),Z3758⟩,⟨Z658,(R (R Z1657 u95 95) u128 128),Z2732,Z3937⟩,⟨Z924,(R u98 Z1948 98),(R Z2989 u50 50),Z4109⟩⟩,⟨⟨Z316,Z1223,Z2236,Z3506⟩,⟨Z554,Z1427,Z2472,Z3813⟩,⟨(R Z722 u94 94),Z1789,Z2793,Z3964⟩,⟨(R u18 Z971 18),Z2025,(R (R Z3092 u59 59) u64 64),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1051,(R u109 Z2103 109),(R u61 (R Z3149 u45 45) 61)⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),Z2269,Z3616⟩,⟨Z604,(R u61 Z1467 61),Z2623,Z3881⟩,⟨Z783,(R u98 Z1839 98),(R (R Z2883 u55 55) u64 64),Z4044⟩⟩,⟨⟨Z176,(R u82 Z1108 82),(R u98 Z2157 98),Z3319⟩,⟨Z498,Z1369,Z2342,Z3686⟩,⟨(R Z643 u45 45),Z1525,Z2693,(R (R Z3917 u8 8) u72 72)⟩,⟨Z822,(R u34 Z1906 34),Z2947,Z4067⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨Z532,Z1403,Z2369,Z3763⟩,⟨(R u109 Z664 109),(R u98 Z1736 98),(R u119 Z2739 119),Z3944⟩,⟨(R Z940 u17 17),(R (R Z1982 u47 47) u55 55),Z2995,Z4113⟩⟩,⟨⟨Z320,Z1236,Z2249,Z3536⟩,⟨Z558,Z1432,(R (R Z2484 u111 111) u128 128),Z3830⟩,⟨Z735,(R Z1794 u97 97),(R Z2802 u114 114),Z3970⟩,⟨(R u18 Z985 18),Z2051,Z3111,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1064,(R u34 Z2119 34),(R u61 Z3185 61)⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),(R u109 Z2307 109),Z3620⟩,⟨Z612,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u119 Z2633 119),(R (R Z3900 u8 8) u72 72)⟩,⟨Z790,Z1852,(R u119 Z2895 119),Z4048⟩⟩,⟨⟨Z194,(R Z1126 u94 94),Z2170,Z3327⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R Z2354 u45 45),Z3716⟩,⟨(R u109 Z648 109),(R (R Z1629 u31 31) u64 64),Z2700,Z3924⟩,⟨(R Z829 u72 72),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4074⟩⟩,⟨⟨Z244,Z1187,Z2224,Z3489⟩,⟨Z543,Z1411,Z2375,Z3774⟩,⟨Z681,Z1751,Z2755,Z3950⟩,⟨Z951,(R u119 Z1996 119),Z3004,Z4120⟩⟩,⟨⟨Z343,(R Z1260 u17 17),Z2254,Z3543⟩,⟨Z562,Z1438,Z2488,Z3849⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1810 34),(R u127 (R u119 Z2840 119) 127),Z3977⟩,⟨(R u82 Z1000 82),(R Z2061 u72 72),(R (R Z3118 u123 123) u128 128),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1076,(R u34 Z2131 34),Z3220⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3639⟩,⟨Z616,Z1503,Z2652,(R (R Z3906 u8 8) u72 72)⟩,⟨Z806,Z1882,Z2912,Z4054⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1153 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3337⟩,⟨Z519,Z1394,(R u109 Z2359 109),Z3724⟩,⟨(R u109 Z653 109),(R (R Z1653 u94 94) u95 95),(R u61 Z2718 61),Z3931⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z2965,Z4078⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1200,Z2230,Z3496⟩,⟨Z547,Z1423,(R Z2457 u47 47),Z3791⟩,⟨(R Z718 u94 94),Z1777,Z2781,Z3957⟩,⟨Z963,Z2013,(R Z3016 u114 114),Z4135⟩⟩,⟨⟨(R Z350 u72 72),Z1273,Z2258,Z3572⟩,⟨Z588,Z1444,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3861⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1815 34),(R u127 (R u119 Z2847 119) 127),Z4019⟩,⟨(R u82 Z1010 82),Z2067,(R (R Z3122 u123 123) u128 128),Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
