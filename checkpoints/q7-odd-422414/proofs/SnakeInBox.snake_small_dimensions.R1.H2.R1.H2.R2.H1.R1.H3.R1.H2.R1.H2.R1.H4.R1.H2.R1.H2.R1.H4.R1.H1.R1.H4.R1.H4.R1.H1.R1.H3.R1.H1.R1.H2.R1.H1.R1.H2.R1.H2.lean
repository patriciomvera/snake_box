import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1313607 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1531963) (lf 65427989127239) (lf 3473789)) (node (lf 6420178585566483398790) (lf 58829979639883) (lf 65428794531923) (lf 113260301500446)) (node (lf 50031738707987) (lf 8855378520966094717072) (lf 1056863) (lf 16107044931)) (node (lf 11745419399) (lf 121510733439179) (lf 3342663) (lf 11745419399))) (node (node (lf 13355835527) (lf 4228243487) (lf 66527500755017) (lf 13087408144)) (node (lf 12013723795) (lf 7315628109) (lf 2007157) (lf 14631067738)) (node (lf 8043618172539877081226) (lf 5704933397) (lf 3260675) (lf 15369715802)) (node (lf 129204361715851) (lf 123709890978005) (lf 3539291) (lf 129204361715851))) (node (node (lf 9597722763) (lf 1745101) (lf 1925227) (lf 10201096216)) (node (lf 10268893331) (lf 114912858300615) (lf 2039929) (lf 13087653934)) (node (lf 87421510402190) (lf 14497235142) (lf 3473695) (lf 15705350250)) (node (lf 1384593) (lf 53332555800657) (lf 3309929) (lf 1384593))) (node (node (lf 43432789794827) (lf 15503777927) (lf 7315742765) (lf 13087506460)) (node (lf 84628054252200188107210772) (lf 53331750363153) (lf 136905574121688) (lf 15369453626)) (node (lf 811043) (lf 15101272217) (lf 3326259) (lf 136355683172466)) (node (lf 3825639475) (lf 133606435250403) (lf 3391859) (lf 3825639475)))) (node (node (node (lf 1597575) (lf 1414164371814629402) (lf 13208400238163494748198) (lf 3383707)) (node (lf 14026940559) (lf 120410416455883) (lf 65428660052019) (lf 15369224222)) (node (lf 87421711769739) (lf 63228026183699) (lf 778303) (lf 16643981379)) (node (lf 7046766631) (lf 14832853147) (lf 3408207) (lf 7046766631))) (node (node (lf 13745036271623) (lf 811075) (lf 108807456308923179341512744) (lf 15369109520)) (node (lf 14161436819) (lf 15906480331) (lf 8121131093) (lf 15435874339)) (node (lf 10537361557) (lf 16443416787) (lf 3482023) (lf 133055537627226)) (node (lf 25841409253391) (lf 121510733389981) (lf 3440993) (lf 25841409253391))) (node (node (lf 11476885643) (lf 1630279) (lf 1630362445917470762) (lf 123155503644696)) (node (lf 10268893319) (lf 114363102478478) (lf 66528440295513) (lf 11677769774)) (node (lf 87421510402190) (lf 1777753) (lf 3227941) (lf 16242221170)) (node (lf 1466419) (lf 106390194929471084095471648) (lf 3457387) (lf 1466419))) (node (node (lf 87420906365067) (lf 5973352521) (lf 132507057873101) (lf 15369207836)) (node (lf 972861642219094152) (lf 114912858316945) (lf 1990875) (lf 133053390143546)) (node (lf 1859747) (lf 136904298930389) (lf 3473723) (lf 1859747)) (node (lf 12148170901) (lf 1876069) (lf 3342709) (lf 12148170901)))) (node (node (node (lf 1335443) (lf 12550824091) (lf 127558852821158) (lf 3506559)) (node (lf 3422740499) (lf 129206375243915) (lf 16443662563) (lf 133051511095326)) (node (lf 120407060603019) (lf 16309199059) (lf 1056865) (lf 13825253454)) (node (lf 11342766217) (lf 1810525) (lf 3162451) (lf 11342766217))) (node (node (lf 900812294652559497) (lf 1859779) (lf 136904835915977) (lf 133050571571216)) (node (lf 46732801187861) (lf 8707854109071898132620) (lf 136905641320629) (lf 16107044899)) (node (lf 18144022454287) (lf 14564368533) (lf 3457297) (lf 126458870415456)) (node (lf 11142112669538808283150) (lf 6510338139) (lf 3539297) (lf 11142112669538808283150))) (node (node (lf 85771571798154) (lf 12027736542807803314182) (lf 15772442827) (lf 128653061865496)) (node (lf 1237139) (lf 53331750412365) (lf 113643749955258445950943320) (lf 131953073193006)) (node (lf 18144022437905) (lf 53332287234073) (lf 3359023) (lf 131956831289446)) (node (lf 12550840499) (lf 123709823844560) (lf 3375473) (lf 12550840499))) (node (node (lf 113810124972175) (lf 15638012103) (lf 13577380161132188991568) (lf 133051376877596)) (node (lf 32437673631771) (lf 132506252353743) (lf 1794235) (lf 15033172035)) (node (lf 1876137) (lf 136903761928345) (lf 3547567) (lf 1876137)) (node (lf 12013854871) (lf 958565) (lf 3449251) (lf 12013854871)))) (node (node (node (lf 4764852231) (lf 1482909) (lf 1908841) (lf 86871082516496)) (node (lf 10134659219) (lf 8634058123378647646346) (lf 16309313747) (lf 12482723875)) (node (lf 120407194820747) (lf 16309182611) (lf 3162371) (lf 131955220676686)) (node (lf 32438747504683) (lf 6241869853) (lf 3359067) (lf 32438747504683))) (node (node (lf 5033287691) (lf 1679555) (lf 9150666052579048063144) (lf 10200834072)) (node (lf 1237015) (lf 12322848423588720623686) (lf 1117027413064843444) (lf 16643981347)) (node (lf 86441664369572614550798350) (lf 14564352199) (lf 3490077) (lf 136354475212896)) (node (lf 96218677297294) (lf 6376087583) (lf 3424615) (lf 96218677297294))) (node (node (lf 25840603766799) (lf 13490512007) (lf 7584194667) (lf 86871887822876)) (node (lf 1237127) (lf 62127843434513) (lf 136905641238745) (lf 13087752250)) (node (lf 53328528777241) (lf 16711885013) (lf 3522863) (lf 133056611369066)) (node (lf 16308986035) (lf 1859683) (lf 3482023) (lf 16308986035))) (node (node (lf 113811198697611) (lf 15638143177) (lf 16175145169) (lf 95668115193886)) (node (lf 32437673615379) (lf 123709085556881) (lf 208915800162412) (lf 15435874371)) (node (lf 56628003282983) (lf 12765570287955625001034) (lf 3260741) (lf 56628003282983)) (node (lf 1360022) (lf 2007269) (lf 3375485) (lf 1360022))))) (node (node (node (node (lf 1138823) (lf 34638576050203) (lf 13208400238713586335814) (lf 3506557)) (node (lf 7600842263877932630150) (lf 99739700883462732043010058) (lf 65428794531891) (lf 119857371365406)) (node (lf 50031738707979) (lf 8855446076609772716176) (lf 1056831) (lf 16107724912)) (node (lf 15503581351) (lf 14832853203) (lf 3162443) (lf 15503581351))) (node (node (lf 11208417415) (lf 581699) (lf 66527500754985) (lf 113259361976336)) (node (lf 14161207443) (lf 7315496973) (lf 8121131123) (lf 15033172003)) (node (lf 1286173) (lf 7852433429) (lf 3293443) (lf 126458467762266)) (node (lf 1053944578863022218) (lf 123709890977997) (lf 3318163) (lf 1053944578863022218))) (node (node (lf 10403029131) (lf 1876173) (lf 59930565173323) (lf 13087473688)) (node (lf 87421443301511) (lf 113813078204559) (lf 66528440393833) (lf 113261375242286)) (node (lf 10671571094) (lf 14497235094) (lf 3490079) (lf 16107044965)) (node (lf 1974441) (lf 53332555735073) (lf 3359083) (lf 1974441))) (node (node (lf 25840603750407) (lf 8486430125394151096454) (lf 7584194637) (lf 113260167282716)) (node (lf 84628054252200188107210760) (lf 62128917192721) (lf 16712007896) (lf 126456320278586)) (node (lf 1368227) (lf 16711885001) (lf 3359035) (lf 1368227)) (node (lf 7852171315) (lf 8634112179769926238370) (lf 3424627) (lf 7852171315)))) (node (node (node (lf 1204363) (lf 1414164371814563866) (lf 128108608643239) (lf 3408255)) (node (lf 936828446616682632) (lf 129206509478091) (lf 13651122103080490647634) (lf 126454441230366)) (node (lf 102815008792731) (lf 12470404363979179180050) (lf 1720445434319323198) (lf 16644595832)) (node (lf 7046897705) (lf 14698569931) (lf 3457359) (lf 7046897705))) (node (node (lf 40133852274697) (lf 1630403) (lf 108807751488355205353373736) (lf 126453501706256)) (node (lf 1220629) (lf 14832771277) (lf 8121131061) (lf 15436374118)) (node (lf 14832345237) (lf 14295916693) (lf 3514795) (lf 136354072559706)) (node (lf 1360121175480811558) (lf 123709890928797) (lf 3473761) (lf 1360121175480811558))) (node (node (lf 13624369291) (lf 56630151028807) (lf 1630362445917274154) (lf 10201374744)) (node (lf 1253527) (lf 114363102445710) (lf 66528440295481) (lf 15369355310)) (node (lf 18144022470681) (lf 66526963769429) (lf 3309861) (lf 16643981413)) (node (lf 63225878454323) (lf 106390194929471083827036192) (lf 3539307) (lf 63225878454323))) (node (node (lf 113809185431691) (lf 7047094345) (lf 130307833233612) (lf 126454307012636)) (node (lf 118757524684936) (lf 123709085573321) (lf 1990843) (lf 136351925076026)) (node (lf 10773348927599370633250) (lf 136903762026649) (lf 3506491) (lf 10773348927599370633250)) (node (lf 16443154611) (lf 827491) (lf 3252619) (lf 16443154611)))) (node (node (node (lf 1597587) (lf 1532085) (lf 1044962122311188646) (lf 3539327)) (node (lf 3422773267) (lf 129207314800843) (lf 16443662547) (lf 136350046027806)) (node (lf 102815008776339) (lf 14295916691) (lf 8658034801) (lf 15369617486)) (node (lf 15637749927) (lf 6510321755) (lf 3277139) (lf 15637749927))) (node (node (lf 1138699) (lf 696393) (lf 136904835915945) (lf 136349106503696)) (node (lf 117108525703317) (lf 1695823) (lf 134706483601589) (lf 16107462768)) (node (lf 17044242358287) (lf 16443482325) (lf 3522841) (lf 128657893703776)) (node (lf 11745452199) (lf 6510338127) (lf 3309923) (lf 11745452199))) (node (node (lf 112159850864778) (lf 13893181639) (lf 15772442795) (lf 131951596797976)) (node (lf 10671546503) (lf 53331750412361) (lf 113643749955258445950943288) (lf 133052584837166)) (node (lf 53328528793625) (lf 66526963769369) (lf 3408175) (lf 133056342933606)) (node (lf 12148170899) (lf 15101296856) (lf 3408241) (lf 12148170899))) (node (node (lf 113811198713999) (lf 13490512009) (lf 1657395039200706664) (lf 136349911810076)) (node (lf 50029859676187) (lf 123709085573265) (lf 133056612221114) (lf 15033983072)) (node (lf 1876149) (lf 9150593986187708924056) (lf 3178821) (lf 1876149)) (node (lf 11946737814) (lf 1876195) (lf 3473785) (lf 11946737814)))) (node (node (node (lf 11208302727) (lf 12483723420) (lf 66528037642343) (lf 10939924496)) (node (lf 10403094675) (lf 1679437) (lf 16309313715) (lf 12483584058)) (node (lf 120409073901723) (lf 8929206032956583854226) (lf 3187075) (lf 133054732320846)) (node (lf 58827831877675) (lf 6510321749) (lf 3391835) (lf 58827831877675))) (node (node (lf 2885902347) (lf 1679561) (lf 8855486620552901755048) (lf 10939990040)) (node (lf 17044108140563) (lf 12322848423588720623630) (lf 8121147507) (lf 16644333688)) (node (lf 86441664369572614550765582) (lf 14564352151) (lf 3522845) (lf 15435874405)) (node (lf 1433769) (lf 6375989279) (lf 3457383) (lf 1433769))) (node (node (lf 43432789811215) (lf 15503843527) (lf 62129722712141) (lf 10940022812)) (node (lf 1253401) (lf 62128917192781) (lf 136905574121688) (lf 113262180548666)) (node (lf 53328528777233) (lf 14564368537) (lf 3162419) (lf 136355146301546)) (node (lf 16308920467) (lf 63229100089443) (lf 3506545) (lf 16308920467))) (node (node (lf 113810124955783) (lf 14564270217) (lf 132506990739664) (lf 102265185058846)) (node (lf 50029859659795) (lf 132506252353737) (lf 208915800162396) (lf 15436636262)) (node (lf 11745435815) (lf 12765570287955625000986) (lf 3293509) (lf 11745435815)) (node (lf 11946737814) (lf 1892455) (lf 3391869) (lf 11946737814))))) (node (node (node (node (lf 1204359) (lf 32439015923739) (lf 13208400238713586335782) (lf 3539325)) (node (lf 10035389081661512728584) (lf 99740291179273090748661770) (lf 64329148555347) (lf 123155906297886)) (node (lf 85232590957988797898440714) (lf 1728595) (lf 974943) (lf 16241279043)) (node (lf 15503515783) (lf 121510733439131) (lf 3244363) (lf 15503515783))) (node (node (lf 13355901063) (lf 614467) (lf 66528037642313) (lf 119856431841296)) (node (lf 12013756563) (lf 14027432139) (lf 7852679253) (lf 15033720928)) (node (lf 10478164982626875818004) (lf 14564368595) (lf 3326211) (lf 128657491050586)) (node (lf 1433647) (lf 123709890977949) (lf 3375457) (lf 1433647))) (node (node (lf 10403045515) (lf 1876181) (lf 59930564976683) (lf 113259898847256)) (node (lf 10671562903) (lf 114363102478534) (lf 66528440393817) (lf 119858445107246)) (node (lf 10671571086) (lf 14497136790) (lf 3522847) (lf 16108003440)) (node (lf 1974417) (lf 106390194929471084095537232) (lf 3391851) (lf 1974417))) (node (node (lf 43433863536647) (lf 5973286983) (lf 7584194605) (lf 119857237147676)) (node (lf 84122707067016) (lf 123709085573325) (lf 136905574121688) (lf 128655343566906)) (node (lf 1400995) (lf 14564270233) (lf 3391803) (lf 1400995)) (node (lf 7852171285) (lf 8929260084949279064226) (lf 3473779) (lf 7852171285)))) (node (node (node (lf 1335435) (lf 11584834533905444192282) (lf 128108608413863) (lf 3441023)) (node (lf 1543675923) (lf 113813212455051) (lf 13651122103080490647602) (lf 128653464518686)) (node (lf 120407194837147) (lf 12470512450370236071954) (lf 1056889) (lf 119860592590926)) (node (lf 10920940896786378440712) (lf 14698569883) (lf 3490127) (lf 10920940896786378440712))) (node (node (lf 900812294115631238) (lf 1663171) (lf 136905372803303) (lf 128652524994576)) (node (lf 15944596496403) (lf 14027432077) (lf 112434528969722038816768052) (lf 15704342563)) (node (lf 990878240020267148) (lf 14832836821) (lf 3547567) (lf 15033213024)) (node (lf 1360121175480811534) (lf 123709890863261) (lf 3490145) (lf 1360121175480811534))) (node (node (lf 13624500363) (lf 56630151012359) (lf 1630361895557480490) (lf 15369175064)) (node (lf 10671546515) (lf 113813011087502) (lf 66528306077785) (lf 126455514972206)) (node (lf 18144022470673) (lf 53332287332377) (lf 3326245) (lf 16644874360)) (node (lf 63225878437907) (lf 106390194929469984315408416) (lf 3260781) (lf 63225878437907))) (node (node (lf 87420906365063) (lf 14027399367) (lf 1974385) (lf 128653330300956)) (node (lf 118757524668552) (lf 132505178595529) (lf 1925339) (lf 13826023502)) (node (lf 1482915) (lf 136904298930377) (lf 3522875) (lf 1482915)) (node (lf 1482901) (lf 860261) (lf 3375481) (lf 1482901)))) (node (node (node (lf 873787397950750854) (lf 1532061) (lf 127558852591782) (lf 83572547584016)) (node (lf 5570256915) (lf 120410416439435) (lf 16443662515) (lf 11677319203)) (node (lf 120407194820755) (lf 16309248211) (lf 8658034785) (lf 126457662455886)) (node (lf 1384585) (lf 53332555816989) (lf 3293523) (lf 1384585))) (node (node (lf 1006739467) (lf 11953940565911115726914) (lf 136905372803273) (lf 85772107743256)) (node (lf 954862087250813074) (lf 44535523139655) (lf 136905641074869) (lf 16241279011)) (node (lf 86440483642843358226989070) (lf 14832803989) (lf 3244315) (lf 131956428636256)) (node (lf 11745452175) (lf 6510338079) (lf 3359079) (lf 11745452175))) (node (node (lf 1171471) (lf 127007486189767) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 10671546503) (lf 62128917192783) (lf 113643749955258445950812216) (lf 136351119769646)) (node (lf 53328528793617) (lf 66526426767385) (lf 3457327) (lf 136354877866086)) (node (lf 16308936883) (lf 15101296848) (lf 3441009) (lf 16308936883))) (node (node (lf 96217938911371) (lf 14564335817) (lf 1657395039200706640) (lf 10603487262)) (node (lf 50029725442067) (lf 132505178595473) (lf 7852630109) (lf 1876035)) (node (lf 125356406538402) (lf 1794139) (lf 3195205) (lf 125356406538402)) (node (lf 1458342) (lf 1908965) (lf 3187075) (lf 1458342)))) (node (node (node (lf 10134610055) (lf 4228341807) (lf 62129454243913) (lf 95667175669776)) (node (lf 12013707411) (lf 5436448843) (lf 16309182643) (lf 1597603)) (node (lf 120409073868947) (lf 1744981) (lf 3195139) (lf 136353267253326)) (node (lf 58827831894059) (lf 6510321741) (lf 3473755) (lf 58827831894059))) (node (node (lf 5033385995) (lf 1745097) (lf 9150634525732254580904) (lf 95667712540696)) (node (lf 17044108140551) (lf 12322848423588720590862) (lf 8121147495) (lf 102266258800686)) (node (lf 86441664369572064459407374) (lf 14564253847) (lf 3359007) (lf 15436914790)) (node (lf 1433745) (lf 1843297) (lf 3539303) (lf 1433745))) (node (node (lf 43433863553039) (lf 13893165191) (lf 62129722712109) (lf 95667980976156)) (node (lf 13745439023113) (lf 62127843418129) (lf 16712106216) (lf 119859250413626)) (node (lf 53328528744465) (lf 15101272265) (lf 3277107) (lf 133057014022256)) (node (lf 8929061900174174208146) (lf 106993846205060452603936802) (lf 3539313) (lf 8929061900174174208146))) (node (node (lf 113811198697607) (lf 8560262142083443769480) (lf 1990771) (lf 10603749406)) (node (lf 32437673615371) (lf 123709085524113) (lf 208915800096860) (lf 15704342595)) (node (lf 11342766215) (lf 12765570287955624935450) (lf 3342661) (lf 11342766215)) (node (lf 66524279119897) (lf 65427989127267) (lf 3416479) (lf 66524279119897))))) (node (node (node (node (lf 1335431) (lf 1414164371814629418) (lf 13208400238713586106406) (lf 3359103)) (node (lf 9731956873) (lf 99740291233316286277107722) (lf 64329148424243) (lf 10604027934)) (node (lf 87421711769747) (lf 63228026200147) (lf 974911) (lf 16241942642)) (node (lf 8486285992611741450374) (lf 14832853195) (lf 3359055) (lf 8486285992611741450374))) (node (node (lf 13356032135) (lf 680003) (lf 66528037642281) (lf 123154966773776)) (node (lf 14161240211) (lf 14832738507) (lf 7852679221) (lf 1876003)) (node (lf 10478164982626875817996) (lf 14832804051) (lf 3350935) (lf 131956025983066)) (node (lf 34637770743847) (lf 121510733455517) (lf 3408225) (lf 34637770743847))) (node (node (lf 13624270987) (lf 1026937276964864194) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 10671562903) (lf 936862535504150670) (lf 66528440393785) (lf 123156980039726)) (node (lf 10671538318) (lf 14094483606) (lf 3178789) (lf 16241279077)) (node (lf 131953073651856) (lf 106390194929471084095537184) (lf 3441003) (lf 131953073651856))) (node (node (lf 43433863667727) (lf 7047028807) (lf 110016382146554406048989228) (lf 123155772080156)) (node (lf 118757524684948) (lf 132505178595533) (lf 1990891) (lf 131953878499386)) (node (lf 1466531) (lf 16711884953) (lf 3440955) (lf 1466531)) (node (lf 1482931) (lf 8929278099347788546210) (lf 3539315) (lf 1482931)))) (node (node (node (lf 1597579) (lf 1532083) (lf 127558852821190) (lf 3473791)) (node (lf 3422724115) (lf 120410282221707) (lf 13651122102529593851954) (lf 131951999451166)) (node (lf 120407060603027) (lf 14698586323) (lf 1056881) (lf 123159127523406)) (node (lf 1384615) (lf 990912328639266970) (lf 3539279) (lf 1384615))) (node (node (lf 900812294652502150) (lf 1728707) (lf 132506789404873) (lf 131951059927056)) (node (lf 46731190542357) (lf 15906611405) (lf 136905641320661) (lf 15704809578)) (node (lf 1302559) (lf 16443449557) (lf 3383707) (lf 15369764960)) (node (lf 1360121175480778766) (lf 995415378645057692) (lf 3514795) (lf 1360121175480778766))) (node (node (lf 1155085) (lf 12027628456416746422278) (lf 15906726091) (lf 126454038577176)) (node (lf 10671546515) (lf 1712209) (lf 66528306077753) (lf 128654538260526)) (node (lf 53328528793629) (lf 66526963769417) (lf 3375401) (lf 128658296356966)) (node (lf 11289920812058490978322) (lf 123709890961617) (lf 3285391) (lf 11289920812058490978322))) (node (node (lf 113809185431687) (lf 14564270279) (lf 62129722695761) (lf 131951865233436)) (node (lf 1269787) (lf 114912858284177) (lf 1925307) (lf 14631329882)) (node (lf 1482921) (lf 136904298930329) (lf 3350935) (lf 1482921)) (node (lf 2007221) (lf 893029) (lf 3424633) (lf 2007221)))) (node (node (node (lf 1543626759) (lf 12550840477) (lf 127008761233574) (lf 85771570872336)) (node (lf 5570453523) (lf 129206509461643) (lf 134706483585203) (lf 11678277678)) (node (lf 102815008776331) (lf 14698569875) (lf 8657969249) (lf 128656685744206)) (node (lf 1908905) (lf 6241869909) (lf 3342675) (lf 1908905))) (node (node (lf 1812062219) (lf 1646787) (lf 136905372803241) (lf 86871619387416)) (node (lf 954862087519248530) (lf 43435743043599) (lf 1103514964915290292) (lf 16241680498)) (node (lf 86441664369572614550798358) (lf 9003002018649834406036) (lf 3391773) (lf 133055940280416)) (node (lf 11745419407) (lf 6376087631) (lf 3408231) (lf 11745419407))) (node (node (lf 17043571204103) (lf 15503794375) (lf 1941613) (lf 136349643374616)) (node (lf 1302679) (lf 53331750412305) (lf 113643749955258445145505848) (lf 12482797626)) (node (lf 18143888220177) (lf 15101272277) (lf 3506479) (lf 131957099724906)) (node (lf 12550824083) (lf 15101264080) (lf 3457393) (lf 12550824083))) (node (node (lf 113810124955787) (lf 15638077641) (lf 1657395039200673872) (lf 10940039198)) (node (lf 50031738724379) (lf 132506252353741) (lf 1711438234930479196) (lf 1876163)) (node (lf 1368103) (lf 50033349713947) (lf 3227973) (lf 1368103)) (node (lf 1458326) (lf 1941733) (lf 3219847) (lf 1458326)))) (node (node (node (lf 11208351879) (lf 4228341791) (lf 62129454243881) (lf 102264245534736)) (node (lf 10403111059) (lf 5436448781) (lf 1099011914909499570) (lf 13825761358)) (node (lf 8043618171440365453450) (lf 5973385299) (lf 3227907) (lf 123159932829786)) (node (lf 58827831861259) (lf 6510321693) (lf 3490139) (lf 58827831861259))) (node (node (lf 5033517067) (lf 1876169) (lf 9150666052578913616040) (lf 102264782405656)) (node (lf 10268893331) (lf 12322848423038629232654) (lf 7986896999) (lf 11677491246)) (node (lf 87421577519247) (lf 14161600663) (lf 3408159) (lf 15704342629)) (node (lf 1974447) (lf 53332690018385) (lf 3211625) (lf 1974447))) (node (node (lf 25840603750411) (lf 127007486173319) (lf 7315742797) (lf 102265050841116)) (node (lf 31337759301641) (lf 62128917192777) (lf 16712106200) (lf 123157785346106)) (node (lf 417827) (lf 16711950553) (lf 3309875) (lf 136355548954736)) (node (lf 1482805) (lf 106994141352965631956762658) (lf 3359091) (lf 1482805))) (node (node (lf 113811198828687) (lf 1663051) (lf 65428794531939) (lf 13087522846)) (node (lf 50031738740763) (lf 132506252353681) (lf 1056887) (lf 15705071722)) (node (lf 15503532199) (lf 12765570287405265141786) (lf 3211591) (lf 15503532199)) (node (lf 66524279021593) (lf 57731273482311) (lf 3441021) (lf 66524279021593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae23b1c3150681 0x91a3b2c2d50766 0x12f4201476784ea 0x1dae30485b48ed3) (w 0x1ce23b6c6090a79 0x193a3b7c7310836 0xd4c329477186a6 0xb223b9c75f0e6a)) (q (w 0x1cc23bac07305d2 0x17ba3b8c7550ee2 0x17c42ea47778be2 0x9d41b945ef8bde) (w 0xf861f0840e8ef3 0x15423bdc365048d 0x12f426845518c12 0x1db42d2477d8836))) (q (q (w 0x142a3c0c13b0eff 0x16923c1c52f0c0e 0x182430347858c12 0x1e2628585a50f0f) (w 0x1dac2f6478b8796 0x12f420d877d0806 0x158e30485628f1b 0xb8c315478f8b4a)) (q (w 0x14a42dd47918ea2 0x17b23c9c4090b77 0x1e5628587878f0e 0xb2a3cbc193087d) (w 0xa943b34799803a 0x17423cec2cb0f37 0x1e86303879f8c12 0x15123d1c50b08ee)))) (q (q (q (w 0x15442e847a58a5a 0x1846308850a8f4f 0x1514285852d0c25 0x15542ec85408a8b) (w 0x1eae05c81f68f53 0x1eb6171815d0795 0xb323d7c0ff0271 0xed4341479d8f3a)) (q (w 0xee434247b18762 0x6b23d8c7b10e3e 0x19e433d87b3833a 0x151c2fa855a8f6b) (w 0x5222adc16b039e 0xa3416247b781ae 0xd123ddc2e70f73 0x61a3dec26d04ea))) (q (q (w 0x16d23dfc02704ae 0xb9c12345b58f3e 0x1f0e13682630f83 0x1f162fd85fd0b4d) (w 0x50a3e3c2f107ad 0x17e23e4c679018e 0x16bc2d6452f8a5e 0x162e2ec858a8f97)) (q (w 0xfe43a6836f09c9 0xbec1eb47cd87ea 0x16362d7858c8f9f 0x16623e8c77f0791) (w 0x14ac2b545998c12 0x1f562fe85648fa7 0x1f4c2cf47d78a7e 0x1bbc35080148fa7))))) (q (q (q (q (w 0x1bbe2cc85f88d43 0x1f6635286f30029 0x1a6e36c869b0029 0x153411a85270af9) (w 0x153612d82c48a4f 0x1dea306c60d0a15 0x1dc386477b86b6 0x14a42aa47db8d42)) (q (w 0x1f6403b870e8aab 0x1f7e17282468fbb 0x177229ec79f0a79 0x3923f0c4770a5a) (w 0x14b42ac47e3818a 0x17ea3f3c1af0fcb 0x14ac2a147e98bfa 0x1fb60c981748fd7))) (q (q (w 0x1fbe29585ad0791 0x155a3f8c1bb02e9 0x14ae2a181af0a56 0x1fb22a1c5730469) (w 0x137c27183f90962 0x15442d247ed82c6 0x1fd618b83428fe7 0x1fde0b1816703f5)) (q (w 0x1fe6115822f068d 0x161a3fdc7c50799 0x18242c3452f8a5e 0xaf43fec5a50b0f) (w 0x20062fe859a8fff 0x1502401c25b0595 0x143439c48058b16 0x1cbc0ba48078a22)))) (q (q (q (w 0x65c0ba48098d4a 0x202e26f84e303de 0x20360b1816703e9 0x13041b787cd1016) (w 0xcd409580b686df 0x11c040412b83da 0x91a19ac2cb058a 0xf54162822d054e)) (q (w 0x203e0f381f48f9b 0x4aa408c2e50f99 0x3b407583d30132 0x19e410f86bc81db) (w 0x88410e867a8257 0x203c3f8412b8256 0x2da406c80d0306 0xcc40f6809b0252))) (q (q (w 0x3143f180ed0286 0x1b0c1dd86788137 0x4a60c1841481db 0x105a198c1830371) (w 0x1caa3f1c22b0462 0x101a409c6930772 0x1a2c34788158836 0x1a4c1dd871c902f)) (q (w 0x205c2da84769033 0x205e345868f0836 0x206e34b86c10029 0x1fde3fc87f70029) (w 0x1a7e376869f0029 0x207639883b50d15 0x207e34883db0d19 0xed439b83db0e65)))))) (q (q (q (q (q (w 0x7a405b4821903e 0x1a241da872e816f 0x1a941da867683d3 0x1a4c25e88168d4b) (w 0x6bc3d4813a8e5f 0xc4c1a148178442 0x58c0c3435b86b6 0x7ac24a81dc830f)) (q (w 0x1a2c078866a9047 0x151409d48258dc6 0xfd41fc84dc8a8b 0x20a61528302904f) (w 0x1c7a294c5290bad 0xc0a2ebc6670732 0x170a181c23d0482 0x20b62f6882b8c12))) (q (q (w 0x11ca417c19d0415 0x17c42f148318f4e 0x170e3cf85c28bc7 0x17e22efc6090bbd) (w 0x20ce223879f9056 0x112a41ac5df0ba1 0x522e1c4750b86 0x11aa41bc0d5019e)) (q (w 0xedc38f483987ee 0x17d428c483b8e1e 0x20fe2518692907b 0x1022420c5fd0bc1) (w 0x17f42db484382ee 0x9ec01645e18bc2 0x146c28c800084f7 0x146e1a983cc8a33)))) (q (q (q (w 0xb2a422c7e90ba5 0x6040dc4847804a 0x154e2fe85529093 0x67436a45658aca) (w 0xecc386484b8dd6 0x91a41dc83b0762 0x14b42b6484d85da 0x14041cf84fa8a5b)) (q (w 0x5a41f983e48adb 0x213e2b185f887cb 0x11da428c45709f1 0x1a02429c50105c6) (w 0x1a1242ac3b3076a 0x215642a870f0776 0x192242bc7b10526 0x6b242cc637076a))) (q (q (w 0x142428086c71062 0x1f641da867e9063 0x1a3a352c6a5002a 0x17d42a3485b837e) (w 0x19e22a3c16b0b22 0x1a3242ec6c7076a 0x172242fc733076a 0x21862b485c98bb2)) (q (w 0x1712431c19d0895 0xecc34f48658bfa 0x218422448678fb2 0x14b410348618416) (w 0x1e9e3d381ac90d3 0x6b42a9c5530b89 0x1f6a2e2c509089a 0xacc03d87dd0762))))) (q (q (q (q (w 0x115c23d47db9076 0x16462fa85908fbb 0x17d42c1486b8ae6 0x8d414185730b07) (w 0x21b617883d08beb 0x21be03d807f1035 0x7da438c45909f9 0xd5c12348738392)) (q (w 0x21d61a3834304a6 0x21de1ae82530689 0xc9c1e882c10689 0x21dc43a8247064a) (w 0x21ee22c847490f3 0xb322dcc5f10b71 0xe8c12345f184b6 0x8c013834690fb))) (q (q (w 0x2206196824690ff 0x220e15587bd0686 0xb12442c07f0591 0x65c21e488784a6) (w 0xd74123443d88f6 0x9741a3488986ae 0xa9413682469117 0x91a152c3d1068a)) (q (w 0x7240fd488d86da 0x22464448344911f 0x2182449c327048d 0xb041a048618a12) (w 0x106425084da912b 0x226620c84e2912f 0x6e244dc19709c5 0x20cc27e41a18342)))) (q (q (q (w 0xbac3ef48338a02 0x6743d3847485d7 0x1fc16647a788b2 0x227617882c48fbf) (w 0x156244fc0d70ff1 0x2940fb45598fc2 0x228606681430fc3 0x18ee321863b0029)) (q (w 0x228e38983b70e41 0x1a40e0802f0115 0x441e8572805f 0xac014808b846a) (w 0x38407180af015a 0xc9c1e9402982ae 0x1a7a057c3430057 0x91a070c6a1076e))) (q (q (w 0x35c0a140e385f6 0x20f603481448ae7 0xf4a452c19d10c1 0x50a453c3d70556) (w 0x22ae08a88a9819a 0xf4a293c52702d5 0x13f2456c3d504ea 0x22be28084590732)) (q (w 0x1b1a1f1c3f307c5 0xf2a458c6c30766 0x16bc2ed48b385c6 0x22de3bf83c6916b) (w 0x1fc445cc1d303ed 0x22ee2fe853e8fe3 0xf5245ec18303e9 0x1e1c26a48bf85f2))))))) (q (q (q (q (q (q (w 0x12ec25187878a16 0x230e3c483c69183 0x142c1bc88010c15 0x11ae157846a918b) (w 0x231e2268205091d 0xcde19f833d066d 0xb5415d87fd0789 0x232e22c84469193)) (q (w 0x233607f821f026d 0xdf446688bb0b35 0xda4446459b81fe 0x38e17b80e2911b) (w 0x22ee14080f306f9 0xc6a467c46b08f5 0xf2a468c4ed09ce 0x3c409b477f8efe))) (q (q (w 0x53431a48d3843e 0x96c1a348d58c2a 0x23661c9837c91af 0x236e165801f0669) (w 0x237602580450591 0x11c22d6c8b50b59 0x51245ac41d05be 0x1ff415c48df821a)) (q (w 0x42432e47fd8796 0x23860a981590cf2 0x61a471c353078d 0x54c31e48e5831e) (w 0x23a6305850a91cf 0x182a475c3931185 0x142c2fdc5fb0bfa 0x15f411a460b89ee)))) (q (q (q (w 0x23b602a813a8afb 0x1e1630387850789 0x16d623885b50805 0x23be28585fb09f9) (w 0x11c2478c52d0c25 0x106c479c77d0bde 0x23de06c834291eb 0x23e616480210589)) (q (w 0x222c12e801d0599 0x142c2fd84f891f7 0x11c42d683c48bf7 0x23fe17888f891fb) (w 0xd02480c17f0821 0x19e2481c8f704c6 0xd241a0490580e2 0x24261af84de920f))) (q (q (w 0x1df2485c35f07a1 0x8c0c347958f2a 0x4aa486c1f503ee 0x10cc480490f83b2) (w 0x244619484de9203 0x1da23d0c7a10a15 0x71430e47698836 0x8d248ac1551227)) (q (w 0x211427b45778aee 0x1324262891788e2 0x103c3cb84169233 0x246e21684da8f2f) (w 0x19e248ec0d1068d 0x20dc06088e791ce 0x20de3608697002a 0x202a48fc0ff0419))))) (q (q (q (q (w 0x18242d283c50692 0x1a5c1c9850b0c0e 0x64c21d46078d96 0x13ea34bc4e30c13) (w 0x16c33c480b8942 0xd1c06583729243 0x15ec11a49238682 0x248e12489228af7)) (q (w 0x100c20481890855 0x24961af89028857 0x8d23c2c7850a15 0x1ffc1e5486b90d6) (w 0x167e2d7859e8fff 0x1b42478c8f10a15 0x1e5636684bd0f2a 0x51a493c2f10879))) (q (q (w 0xd5c4814929818a 0x822458c6c11162 0xcb41eb48f191e2 0x96c1a0492b87aa) (w 0x24be00f81fa925b 0x4e2498c1770809 0x92415e493380b6 0xf9611883e4926b)) (q (w 0xf8a04ec09d016d 0x59c0ee40b782d2 0xf8e1fc84b683bb 0xc6a1f3c16907cd) (w 0x5940d1431b845e 0x98e11582628347 0xa6225bc3f90971 0x8b43cd4299845a)))) (q (q (q (w 0x10e61fa84388973 0x10fa21dc3f50875 0x59c411443f87ea 0x1f6e3ed87b08f37) (w 0x2342411c07710dd 0x58c3df486f845e 0x1df6289877c8f7f 0x9421f6c3ed0851)) (q (w 0x89414342518446 0xa161128284850f 0x12b2141c2250505 0x57c0e743f187e2) (w 0x10a61f78466839f 0xc32185c2270615 0x88c127430d844e 0xf7e0b083de849f))) (q (q (w 0xd6a0b0c16107b9 0xee4466435b8182 0x119e1d888d887bb 0x1f0a256c5170f59) (w 0x144c3c647ad8456 0x1f0e28b88b28f1b 0x220a0afc15f0ab5 0x443f8455b8ff2)) (q (w 0x220e28b88c88fe3 0x21d23dac12b0f69 0xecc3fe48758ff2 0x22ce1d888ea8ffb) (w 0x1a2a464c51711f9 0x8ec408472f8e5e 0x21e63fc88789023 0x2466c15107b9)))))) (q (q (q (q (q (w 0x149400045238a46 0x147628e80008a4b 0x228fc51f0001 0x15240b540018a42) (w 0x5ae2a5816a8a43 0x8d20c6c54f0319 0x15e411a45498aea 0x152e309850a846b)) (q (w 0x14da285c60f0a15 0x176429845378bfa 0x14e62d785388a63 0x14ea299c5710a65) (w 0x17dc28e453b8ae2 0x15262fb85488a3b 0x148228fc5eb0a3d 0x17ac2bb45218bd6))) (q (q (w 0x15c62e785cc8a9f 0x8d2000c5cf0001 0x168c2ca42358b9e 0x148e2d185228aeb) (w 0x15822bbc5a30af5 0x15bc29245618ade 0x58e0b180148a4b 0x520b6c16d0029)) (q (w 0x59400a416982d2 0x59e0b3801482cb 0x522b7c6770029 0x1adc00a45798d56) (w 0x165635980148af7 0x522d1c65b0029 0x1abc00a45af8d76 0x5630d80148b9b)))) (q (q (q (w 0x5d2003c00702e9 0x440ba400d801a 0x5d634e81748023 0x5821efc22907bd) (w 0xfac1ef41618452 0x5861f581608453 0xf9a1efc231016d 0x8c40b443e787e6)) (q (w 0x5d637b817482d3 0x15e21f5c67f0add 0x1c1c2bd456f8df6 0x15ee38185948af3) (w 0x16ba2cac6610b45 0x1bfc2e645a38e16 0x5631080148b5f 0x220a2e6c21d105d))) (q (q (w 0xee42cd45cf8766 0x176628888b28b37 0x24622f5c2431021 0x137c36a45f78a26) (w 0x183e12482c48bfb 0x106c309c45908e1 0x7e230dc4e70d9e 0x20e421e4621803e)) (q (w 0x198607b82088cb7 0x243a33bc36909bd 0x115c493469d81ae 0x17e445784fd0da2) (w 0x8243ea856311d2 0xe441d5865d01ee 0x1b3436a84bd0d96 0x72427386cf07a6))))) (q (q (q (q (w 0xd0c481869d09be 0x1b14365824706ae 0x2dc27586bd093e 0x1b52355c4e70d82) (w 0x91c355850d0cee 0x19e233bc6c10d96 0xccc1e946ab81ae 0x1b2c1238677065e)) (q (w 0xc9401546778d82 0x1b0436582470cee 0x84131402b89d2 0x1a740a383471046) (w 0x2dc24f890f03b6 0x4aa33bc4e70d82 0x28c05384eb0286 0x114497881a8d5f))) (q (q (w 0x127409581470286 0x19dc357833b09d6 0x59a33bc02b114e 0x1b42357c00d000e) (w 0x186e16782f70c36 0x198432e83ad07aa 0x142c47485290faa 0x29441146b3897a)) (q (w 0x1f3419e81470286 0xee4361867905ca 0x90436586b3076e 0x13ac35e88a70392) (w 0xac36080b7093e 0x1b3433b84e70d8a 0xdec07b865c8d67 0x186c1ea8391075a)))) (q (q (q (w 0x142c30885290b3e 0x186e18286d5097a 0xce419f82a70549 0xb9441182cb0592) (w 0xee436183190cf2 0x13ac35e861b076e 0x1b2c36086d50d66 0x1b1401582410d9a)) (q (w 0x7da152c9090cee 0x17f230dc0a30152 0x1b541af82a50a1a 0xaa152c2a50a1a) (w 0x7bc25b4677914e 0xae152802b0482 0x73c18685750abd 0x7d406988e4854b))) (q (q (w 0xe4427d44b783ee 0xac1af86768abf 0x19de3d084748057 0x86a359c33b03ed) (w 0x1aee1ea86b7875a 0x1bde17b850f0da1 0x4e2015c4e90055 0x11c14c46fb900a)) (q (w 0x204616582c50533 0xedc417c92d0d85 0x22be41c847a9107 0x1b4446585c90a15) (w 0xb3c1eb48b38d9e 0x162c1a082490572 0x197407b837d0b3a 0xe4419683ab064e)))))))) (q (q (q (q (q (q (q (w 0xdf2468c2810d7a 0xe6407b84fd0dde 0x21942e9847491b3 0x23f6124879691d7) (w 0x1aaa48cc4af1235 0x6140b1492787ba 0x50c0fd8045020e 0x104096492f828e)) (q (w 0x5a249bc109028a 0x126c49780d3019a 0x24e61ab83d2925f 0x139c36786c311a2) (w 0x13ac36086cb048e 0x11d2468c4e90d8a 0x180429483d7059e 0x1b3c368845909fa))) (q (q (w 0x24b249dc3910f8e 0x24ec1e9493d8622 0x91c27388d106ae 0x20ba468c6c10d96) (w 0x234418883b706ae 0x91c01584e90d8a 0x22ea417c6c10d96 0xf6446548d18732)) (q (w 0x2640f680b49277 0x7e204cc143025a 0x24ea49fc0d3030a 0x211427c493b8b92) (w 0xa042a686c29283 0x1c40d494384fe 0x251e00689458022 0x16c16c86fb0575)))) (q (q (q (w 0x25260ed81f68df7 0x1141ba83ad023e 0x20bc06b8143028e 0x1e5a4a5c4eb0256) (w 0x14010811f125e 0x22fc17b82e50106 0x50c022894b07aa 0x1b0409580d7028e)) (q (w 0xdd4417802b0d96 0x1164477492f89d6 0xaa4a5c6cf0da2 0xaac27386cf1286) (w 0x5dc0c6494d905e 0x24406e81fb02be 0x55c01481250172 0x23a426383610c7a))) (q (q (w 0x67c0e484ab0c3a 0x8242af8419038a 0x14b42fc88cf0416 0x166436885330a76) (w 0x118422c85a11002 0x1b2c4a688d906fa 0x11f434a86bf0d92 0x1b5427386cf0536)) (q (w 0x3dc1558391125e 0x13ac35e83ad0cba 0x24641788a70692 0x1e5a06ec1510df5) (w 0x4241ec80830042 0x35c0a380991196 0x3720c6c45911d6 0x18f40c6867901fe))))) (q (q (q (q (w 0x236432e88a706c2 0x1b4436184590502 0xab417b82e50c3a 0xac36582cf05f2) (w 0x139c367882f0482 0x24449784eb0d7a 0x14b4439820881bb 0x24406e83d4831b)) (q (w 0x3760b7821a8123 0x20bc048835f114d 0x118621688ce8123 0x206a263c4590ced) (w 0xd1c2d0c0d101b2 0x1bee06583428cef 0x1b12439c18f03e9 0x24604888d989d2))) (q (q (w 0x33c475c319068d 0xb9412d82cb1046 0xedc1dc86c30cf2 0x9841a3492f8d8a) (w 0x244274892e929b 0x2462048c02b105e 0x143436886d506d2 0x1b2c36082470a1e)) (q (w 0x1b52417c0910056 0x143c368850d08c2 0x1bdc01584e70d96 0x1bdc1ea8091105e) (w 0x4da015c091105e 0x16da048c6110fd6 0x1aac43a46f78fd2 0x1bbe377837a8d57)))) (q (q (q (w 0xa0427b852f0571 0x220c362452f88b2 0x220e2948476905f 0x1b3420d84fb0c02) (w 0x14ba48cc6d10946 0x1b0436783e711fa 0x1b4c36a84a30d96 0x1bbc27d452f8da2)) (q (w 0x35c09546ef81ee 0x13ec2fc878311fb 0x1b0c29784ef125f 0xb3c48c892d0686) (w 0x1b5425184bb0722 0x253e1eb802b0da6 0xee441786ab1161 0x1b14193832d129e))) (q (q (w 0x1b0436582470742 0x11ae235843c8d57 0xc9c19687c71205 0x1aac36086cb048e) (w 0x128c25d892e929f 0x25463f484fa925f 0xe4416782b90b12 0x13bc36783d70502)) (q (w 0xd0c3618249125e 0xe444a7892d0682 0xe843628327065a 0xac36986d50946) (w 0x162636086cb048e 0x11ac411844f0591 0x19e417880cf087a 0xee441788b110ea)))))) (q (q (q (q (q (w 0xc9c19686ab0b12 0x1b2c12383a10d8a 0xcb419984df0d82 0x113e36086cb048e) (w 0x13ec330848706f5 0x17e43ea880108d7 0x121e07b878311d2 0x34c2c4c0cd1035)) (q (w 0x20be09b86788d57 0x206a3d5c1c90f55 0x1b40a348b1808e 0x1df441688ca929f) (w 0x240a416c4a307b6 0x37c0424953861e 0x37e04f881a810b 0x206a4aac34311ee))) (q (q (w 0xcfc06a82cd0096 0x255e4118145028e 0x24be2778399125d 0x2512227c44f07a5) (w 0x251636581c30432 0x25662cc85f909f5 0x118e23284630a4d 0x71a267c4cf08ed)) (q (w 0x133c26b495b82fe 0x17b426885d10bda 0x46408a881a899f 0x91c1ab844e92bb) (w 0x137a227c6c10d96 0x1e84238495f8942 0x198442784fa8f43 0x12261cc84890902)))) (q (q (q (w 0x138a4b0c3050685 0x3dc2354963885a 0xe641bd446b8732 0x229c227496581e6) (w 0x25a610a812a92cf 0x1f8408f496b825e 0x4ac0a18147008a 0x197436284ef125e)) (q (w 0xe444ac496d875a 0x19e4077857292b3 0xa044ac88bb06fa 0xeb432e896d0d9e) (w 0x1b14361844f0722 0x1b5401586d30946 0xaf412483469177 0x51c3778055060a))) (q (q (w 0x24bc2c386bd0256 0x13ec29785f909de 0x128c36183991232 0x71a297c6d50da6) (w 0x25ac33c809b032a 0x246601083468ddf 0xc6c47e881b028e 0x264083810b0212)) (q (w 0x14bc32e86ef12d2 0xb3c17c82ad05ee 0x90401588bb07aa 0x11ea156c6c5089e) (w 0x2544474452f8832 0x22ee25184bb0ddf 0x1194293492f8722 0x109427d84f9072e))))) (q (q (q (q (w 0x133c3f481ff03fa 0x1b4447487831182 0x24bc1ea82cf05ee 0x1b2425183610c7a) (w 0x113c14d86950d7e 0xac36986d50976 0x259c36282ad0692 0x944119830c855b)) (q (w 0x25429285810b2e 0xde41be8019006e 0x1b2c4a343978eca 0x165e435830c899f) (w 0x942435c2811189 0xb543c242518032 0x62e0c583ec8f0b 0x244a1f6c78709a2))) (q (q (w 0x23161e2878785ae 0x19e2497c0c70685 0xaec1e4892f0262 0x16343e5830506fa) (w 0x23a4308886b1002 0x1f2c46241318502 0xae42bf8250918b 0xd3c1e085490576)) (q (w 0x25662138476928f 0x13da4b4c4a30ddd 0xe4c45d496b88b2 0xc141a0496d8daa) (w 0x28c18d496f8492 0x13ea4b8c3450682 0x10bc20749738946 0xc1437d497584ae)))) (q (q (q (w 0xdea4bbc48b0df7 0x1b3a4bcc0ef060a 0xd24098897b89ce 0xd4c31e896d0da6) (w 0x25f636882d50daa 0x25f42fb845912f5 0xb544b686d30daa 0x164c18645f78da2)) (q (w 0xdf411a867901f6 0xc1440082d1125e 0xa0443588e90262 0xc3207dc6bf0d92) (w 0x3ec4bd4131812a 0x1b4c1a5834f0692 0x1b541a9863d12da 0xc342ba85b281f7))) (q (q (w 0xde422380950452 0x17e42cc882b08ce 0x4c41bc497d89ee 0x94415c413188ce) (w 0x162c3c382518576 0x15fc2c981310b3a 0x25f422f8549046a 0x1b3c14086bf0d92)) (q (w 0x3ec25e84c509ce 0x25b4369834b069e 0x173a07dc5f70daa 0x139c3678281072e) (w 0x12f42d285870b32 0x1afc16a8785078a 0x25b436986d50d2a 0x2314308413181f6))))))) (q (q (q (q (q (q (w 0x8d609886d101f6 0x15fc186823304a1 0x254000851d0b26 0xdf41bc80370032) (w 0x161c2cc82b90576 0x1e1c000c3c50b4a 0x12f427386cf0502 0x3ec09886d1046a)) (q (w 0x1b4c36a86950d7e 0x32c1a2401992da 0x661c98018806f 0xfb207dc4e90da5) (w 0x15242df860d0eee 0x13440c584d48263 0x8ce10c84ce8317 0x62e2a485bf0315))) (q (q (w 0x11d211ac4ed0d9d 0x12340f0816b08ca 0x10942bb85b302c2 0x128c460895909a2) (w 0x14a430687770bc6 0x25c18541618a16 0x206a0b5c48d0916 0x86400641e18222)) (q (w 0x94636589450386 0xa1a185c39f0cba 0xf6c15e82b90072 0x16443c3816b07fe) (w 0x10842a785430b0a 0x1afc36484a309a2 0x163430687770bc6 0x1b441cd839d0c22)))) (q (q (q (w 0x1b2416982d50262 0x128c1cd839d0d7e 0x1df443d81608263 0x128c098830b0da2) (w 0xe741cd84e90da6 0x1b5434a86bf0d92 0x18343bb80190d8a 0x239a098c50b0a52)) (q (w 0x35641b80d50192 0x3ea0b0c0d91299 0x1b5409882878976 0x206a098c0190d8a) (w 0x110c27c430b862e 0x13b436783db128e 0xe741a586bf0d92 0x16340b586c50946))) (q (q (w 0x23a430885e30fd2 0x128c2a185910c1a 0xd3c35f86c9073a 0x6436a81310696) (w 0x1b5427486d30976 0x3ea098c0190d8a 0x4c436a86ef0946 0xf1a07dc0190d8a)) (q (w 0x3ea098c4fb0f8a 0x6436286d5050e 0x100c12480368033 0xa1e019851881f7) (w 0x25aa1a5c4ed0d89 0x7ac26743978946 0x3a604e80e887db 0xffe20b82710821))))) (q (q (q (q (w 0x110e05c87a5026d 0xd12232c52f0805 0x964123451d84c2 0x164e3e881368a5f) (w 0xd4c31e8349006d 0x324060881a8b7f 0x32607183d48183 0x116427c45cf8482)) (q (w 0x32649c80c88bef 0x1bbe11e826d12e1 0xab43c3c35d0f9d 0x8f412b89708fa3) (w 0x8ec21788ae906f 0x231605c8960885f 0x1b1c36586c10191 0xe8c3e848e78032))) (q (q (w 0x1b1c159844f11ce 0x6436387870032 0x13e422c82348f0f 0x23a43f486d10946) (w 0x1e1c36986d50976 0x1b1c15982ad046b 0x1bbc1eb42ad8032 0x1b1c156835d046a)) (q (w 0x106c3d142358032 0x248415d42ad897a 0xde42ce858b01ae 0x1b341f086cf0502) (w 0xc1418a86c5055a 0x9b43de861d0682 0x1b44167827705fa 0xf4c3e783d70722)))) (q (q (q (w 0x8d4015835d0daa 0x7d200cc0190d8e 0x23141bd423583b2 0xea41d38246855b) (w 0x1bbe0ad89128753 0x25723c3c27109c5 0x1f3e1c287a382c2 0x1a43e8c15d0c39)) (q (w 0x1f240a280d50c7a 0x1842462c6790286 0x4340a147ef8fde 0x248627a844691cf) (w 0x103c013895d0ae5 0xf9c00c842d0822 0x1f1427e49398d82 0x25361cf83c9128f))) (q (q (w 0x35c4a688e70cb9 0x24e436882d508b2 0x1622473c6cf0d8e 0x50c0a2801d00d2) (w 0x24e616b861d0b13 0xb5416b89130da1 0xe3c195809892b3 0x9fc02089370f92)) (q (w 0x15400e82bb0106 0xacc0a181450b12 0xe7c32e8679021a 0x162c3e589590792) (w 0x1b3425f850b0c22 0x1b1c36286d311ce 0x231204cc34b0cf2 0x239e32e87c9821a)))))) (q (q (q (q (q (w 0x19e416a86d10dde 0x23141c687a292d7 0x1f2433c47a38cf2 0xe7c377894a8f93) (w 0x1b3425f87c90cba 0x1b1436980990f46 0xd1204cc34b0d8e 0x72406981fb004e)) (q (w 0x1e8e23086d08ddf 0x1f2636582cf05aa 0x16ac4b6c52910f5 0x156a4bec3910792) (w 0x23124bfc4610706 0x25fc368897d0f9e 0x6436587c901ae 0x8223e7c6cf0cf2))) (q (q (w 0x46c4ae86bd0dde 0x24e41a486ef81de 0x23a43ea83c91186 0x24e625f86110f96) (w 0xf141a486ef1189 0x1f543e5893912d6 0x1b3425f88e90c22 0x2641c886790f9e)) (q (w 0x1b1436386d30696 0xd1402a89348133 0xd6412346ef8292 0x10c420747cf86c6) (w 0x147606c851c926b 0xaae19682ab0ecd 0x11ea3b3c43509c5 0x10c4271493988d2)))) (q (q (q (w 0x1b040a7865d0752 0xf8c26f495d8d96 0xc2e185834092d7 0x6426f84a109f1) (w 0xb5423a85d30fd2 0x260620681f892ff 0x260e06584e3068a 0x1b424c2c1530c7a)) (q (w 0x116400c896312fe 0x25fe00c89630da2 0x7da0f0c10f03c1 0xcf448084dd07da) (w 0x25fc00c842d081e 0xfb636786c107ce 0x261e0a983670c79 0x7841c749898032))) (q (q (w 0xce413087fd04fe 0x106432e840f0492 0x16ac2948471129a 0xb5422c89890796) (w 0x25fc1a483ed0da2 0x78636786c107ce 0x24404980610a31 0xadc46340618a8a)) (q (w 0x178c1ed85450122 0x12fc47488650c1a 0x35414385428127 0x12940e6829b0126) (w 0x2e4245848f048e 0xd041a28305061e 0x100c124824d0496 0x1d9c35e84e30832))))) (q (q (q (q (w 0x1b2436586c109e2 0xf6c00c86950d7e 0x12fc30685e30b72 0x1b4c36381e10d9a) (w 0xb5443d40938d9e 0x12fc3c185d10da2 0x24840b541cd8d9e 0x17042c8842b056a)) (q (w 0xb441cd85770a86 0xf6c1e588c305a6 0x178c2dc87830b4a 0x12fc47488650c1a) (w 0x11b40498349122a 0x1b240f086cd039a 0x1b4c00c84c10d7e 0x1b3c04c86c70d8a))) (q (q (w 0x25f436840938696 0x643e4896312ba 0x2e403041e18d9e 0x150c124824d068a) (w 0x106414d82d30806 0x138c12383c9094a 0xc9c0a7848b091e 0xea4481865d060a)) (q (w 0x16942dc85e30ece 0xf6c0e687830c1a 0x1b040f086cd097e 0x1a5435f86c90d96) (w 0x1b3c36980190566 0x25f43d140618722 0x1f241b3863d02a6 0x1b2c15586cf0032)))) (q (q (q (w 0x261c46141cd8d82 0xd240e686cd097e 0xe44369801900c2 0x1b1c362834b0126) (w 0x10cc27140618132 0x26613b84e28127 0xf5a0e6c3d300c1 0x7341d1844f0132)) (q (w 0x73600c80610d8a 0x78630685e30915 0x18400c835f0399 0xd0c4bc86ee80c3) (w 0xab409b41cd81ae 0xd041248764850f 0x11c2156c30506ee 0x16ac29484f7112e))) (q (q (w 0xf8a15ac5a70fd2 0xc144aa42b783de 0x2314077810906f6 0x16942cf865d0792) (w 0xe4c3c18611090e 0x16640e642d18cf2 0x11440d41cd8b0e 0xf244628147014e)) (q (w 0x35c1a181cd0b4a 0x1841c986790a3a 0x1e942cc8286839b 0x26141e485b10b4a) (w 0x1b4416a81cd01fe 0x1841c9801912c6 0x73627786bd0d8e 0xc141bd80ef0b11))))))))) (q (q (q (q (q (q (q (q (w 0x1b4430e87671206 0x19e416882d505ae 0x167c00c82b30d82 0x1b3436984bf0c22) (w 0x240a143c0610726 0xb5418286d10ece 0xa1c07f860706f6 0x1b3425f86110b3e)) (q (w 0xe4c27786bd039a 0x18400c82b30d82 0x113a0e6c6c70da6 0x259a143c23d0482) (w 0x1841ba897104e2 0xb4600c828709c6 0x5bc1f141cd839a 0x121448b43778876))) (q (q (w 0x1b4445982d508b2 0x1841c9886b0502 0x22a1f6c6cf0da6 0x934125803b08be) (w 0xf6c201844d088e 0x119c1f6842d0d9a 0xc242cf85b910ca 0x184430688e9060e)) (q (w 0x1a5435f86c910d6 0x1b3c14086d30032 0xee20c80610726 0x11fc126c82b1195) (w 0x116423889170ba2 0x1b3421686d105aa 0x6420c803b097e 0xe4c36782810da6)))) (q (q (q (w 0x138c00c403b80c2 0x734363803b07db 0xdf415683788077 0xee168803a839b) (w 0x18f42ec815d1225 0x643c286d106ce 0x1841c9803b0692 0x2e406b882e855b)) (q (w 0x10ae4c0834685a3 0xf14219c8830b55 0x120624084fa88ff 0x169c2cc87e906f2) (w 0x1b4c1c983c50b4a 0x15cc33c44858692 0x12041bd80ef01fe 0x1fa42d285990da6))) (q (q (w 0x1841c983c50b4e 0x249a240c03b0692 0x120435e44878172 0x121414086cf09de) (w 0x18401d82ad12b2 0x38c49c40618d8e 0x12062f1860c855b 0x6401d835f00c1)) (q (w 0x137a030c4e70077 0x116446444858962 0x133a2bbc2d50a33 0x1aca2c4c49f03aa) (w 0x22c4c589093a 0x11f434a86bf12b2 0x9342d240018076 0xb542bb83c507fa))))) (q (q (q (q (w 0x133c2588588849b 0x1b4400c803b0386 0xd241c98001049a 0x41fd80b70502) (w 0xd2436782810d82 0x636380610726 0x17442c385990399 0xa0416a845908e2)) (q (w 0x124c26f40b78726 0x10d415986c11206 0xec05b86d1085a 0xfb420c86cf0032) (w 0x236403086c70002 0x3bc46240018076 0x17642cf815308ce 0x139c36782810c22))) (q (q (w 0xec00c83670c7a 0x1861a480010d8e 0x236205bc2d50c25 0x1f72030c03b00c2) (w 0x17e41e284f7059e 0x12843c183930b4a 0x1e14368842d1236 0xe4c03080010032)) (q (w 0x2dc4bd41cd8d8e 0x1e0c36885d1049b 0xec00c8419085a 0xae21f6c6c70002) (w 0x2542cb82d304ca 0x21ac22f8467063e 0x13dc27386cf0502 0x16342cf84db0942)))) (q (q (q (w 0x1b243c186110bf2 0x6401d847d0d7e 0x1b1c1c980610002 0x240a04ac3ed039a) (w 0x736367886b060a 0x1744363824d0da1 0xec20c80010f06 0x10d427381cc849b)) (q (w 0xec15986c1049a 0x1b1c1c980610032 0x1842718001012a 0x601d88d90032) (w 0xac13b836d07ad 0x18600c803b0002 0x4015836d09c5 0x603080190076))) (q (q (w 0xb1436882cf08fd 0x1f3c12d842d0516 0x1b2c36084bf0d9a 0x1b0c20c83490da6) (w 0x54c48240198002 0xd9c145863d0592 0xee36586c10f9e 0x18f2030c27f0c1d)) (q (w 0xb3c1b3803b0fa2 0x17643c185a5078a 0x436183490032 0x25603881448033) (w 0x3bc07f81cd8cf2 0x99613f82c4849b 0x206a00cc0190695 0x61446b81f70152)))))) (q (q (q (q (q (w 0x96c3dc84170b42 0x1972169c4bf0d9a 0x56433c88c50216 0x13cc16985d902a6) (w 0x1b1436083e70da6 0xb4e0cb843a8217 0x42e000810b0d85 0xb3c17385190da1)) (q (w 0x1f3c1b3863d0216 0x436186cb0d82 0x6436784190692 0x56447386788217) (w 0xb3c28c43ed82a6 0x1b34216854d0da2 0x18f41f688c3097e 0x1b043e783670512))) (q (q (w 0xd2400086c30d96 0x64367810b0832 0x1f4200cc6d30d8e 0x1b3425f85d90076) (w 0x1f3c14583490a9a 0xd9c31e86c10d96 0x96c4ad84148077 0x16943c184bf0d9a)) (q (w 0xb3c17382e9078a 0x1b2c36087cf0076 0x1b4c00086c30692 0x96c207403b8696) (w 0x1c406a81468217 0x19e4462861d11c2 0x176422fc15302ba 0x18f408586cd097e)))) (q (q (q (w 0x4361834906ce 0xfb425f88c288cf 0xd9c085863d0d9a 0x11fe1a480010d86) (w 0x197430e810d0129 0x54c0ac815d0cf2 0x119c23f86c4812b 0x1b4c360803b07ce)) (q (w 0xfe01f85f48077 0xea233c15d0c79 0x25c200cc6c70032 0xee496825b1222) (w 0x11fe36984bf0d9a 0x1e0c2fc880b09bd 0x1b341ed84028a33 0x15de162854d0492))) (q (q (w 0x162612e87990689 0x641ba847f0a31 0xda23fc0010d86 0x160c142403784b6) (w 0x257c27b42858a86 0x1543c083c88a33 0xb1416683ed059e 0x35c14a863d0cf2)) (q (w 0xd1440d80b90196 0x24b412d851d062e 0x436184bf0d9a 0xd2e23f834a8b3f) (w 0x10b436884590a31 0x167c3c185f909c6 0x1b4c363834b0d9e 0xd2e23f86c50032))))) (q (q (q (q (w 0x100c14a82490615 0x22642c483db0aee 0x25da185c6d30d9e 0x3ec20c84db0942) (w 0x3ee1e483ed0c7a 0x178c07d82cf0615 0x1e0c30685a50b72 0x1b0c27686cf07b6)) (q (w 0x1b4c362859f0002 0xb8c0ad83c881f7 0x14660e481f48617 0x11fc1a580fb0d99) (w 0xb2a00cc0190d8e 0x96c2a685891162 0xd2e2d6847481f7 0x96c07d80a30689))) (q (q (w 0x22ec36940fb925a 0x167e06a834488ff 0x6600c847f0da9 0x11fe11e825312e1) (w 0x206c18780d111ad 0xa2414a801f048e 0x3ec2a682cb04f2 0x168612d86cb0d82)) (q (w 0x3542e0c305068d 0xb2c13f804706f2 0x1dec2cf40d5858a 0x1b041628289052a) (w 0xfb61f6863d0d96 0x622a4c5490afd 0x61c0fc457f89ce 0x17d622c89468b3f)))) (q (q (q (w 0x12c426746078d9e 0xd9c27184df032e 0x4361845f0c7a 0x15fc30383c70daa) (w 0x184e36880190d8e 0x1e5a377c2a71101 0x3541b2859d1276 0xb3c31e80fb1286)) (q (w 0x17d41e383c508be 0x436186cb04b6 0x252a06ac4c10da2 0x1b3c06a86cd097a) (w 0x1b1c27484e70d8a 0x181a06ac6130032 0x1fb40fc436589ce 0x167622f863d0196))) (q (q (w 0x1664168896106f5 0x13f430285f90f4a 0xf24171861d049a 0x1af400086c30b3a) (w 0x116427486c509d6 0x1b441b284e70d9e 0xb12126c6d50692 0x3441a142d184e2)) (q (w 0x1b1a2cec31906cb 0x93606a8019049a 0x181e25e80370d99 0x18f4303857f1295) (w 0x4361834906a6 0x35612686c701aa 0x1534126c2a908f5 0x19da2bfc2e7085a))))))) (q (q (q (q (q (q (w 0x1ebc33c46078f72 0xa34164805500ee 0xcf44a4881a8c27 0x1b2c3e7860704ba) (w 0x9941bc46078d82 0x184c30383050672 0x1b2c3e784e90d8a 0x166427586bd0d82)) (q (w 0xf1c2d885a50f4a 0x1f3c31e82e708be 0x1b0c36586c106ce 0x202c26e42658002) (w 0x6413286c68c0f 0x1dc4a2426581aa 0x19de14582c48c27 0x137a3b2c2e71099))) (q (q (w 0x10d445744af895e 0x1eba3c2c24705da 0x187433c8155116e 0x1b1402a806b00ee) (w 0x206c14684e90592 0x12bc3c282e70b12 0x167427586bd09ce 0x99436386cb0d82)) (q (w 0x4361801901aa 0x1e66176888684cb 0x13f404b84450419 0xf2418f82690b2e) (w 0x1fa42d2837b06fa 0x14fc3b687d51002 0x19e40aa80ff0f5e 0x15403580770c3a)))) (q (q (q (w 0xa6c27482c90d8a 0x206c35e8785051a 0x1b2c2ce84eb095e 0x1b0423e86bf0d92) (w 0x162436a84e70d9e 0x111600086c30692 0x111417384af0f09 0x1b0c36586c109ce)) (q (w 0x9941a486d50002 0x35436a80190d8e 0x206c00f841684cb 0x30446b83190932) (w 0x1b0412d879d0f76 0x23ba060c2410d96 0x1b3421e84bd08ae 0x8ec12083730182))) (q (q (w 0x436180d50d96 0x30600c82650982 0x96c2a682990595 0xc6625e87828533) (w 0x169414c84458d9a 0x1dec31e845f078e 0x1b0427484e70182 0x1b0c00c86c70d96)) (q (w 0x3061a482650002 0x1b14222848711ad 0x1b0c27584e90d7a 0xc443d2845f0002) (w 0x91c2d885a50c7a 0xb9c17683c50ef6 0x1b2c36080c1059e 0x1b0c06a80190d8e))))) (q (q (q (q (w 0x3061a482650002 0x24b407d83110ec9 0x13f207dc6cb0d82 0xf24167843d08ae) (w 0x255a14cc4c10d96 0x19e4462892f014e 0x111622f863d122a 0x8ec22fc2531021)) (q (w 0x11141e48299059e 0x139c3c185a50bf2 0x3ec36684bd09d2 0x20e207dc0010d86) (w 0x2e40fc42998552 0x93612688ae888b 0xb3214cc2990879 0x30407d448784fe))) (q (q (w 0x99406a80190d8e 0x30615388928033 0xb3c23885ad0795 0x42c20b84190b42) (w 0x22d401f40d584b6 0x22cc43285290892 0x12fc1ed88e90a16 0x116400086bf0d92)) (q (w 0x23b201fc6cf0da2 0x2e42ee82cd0f4a 0xd041a284710716 0x35420c83490782) (w 0x64363825b0216 0x4e206ac0010d86 0x67c07e844b0072 0xfc06a86cc8073)))) (q (q (q (w 0xe741cd86d108b2 0xe4c36284ed0d9e 0x42a06ac6c70032 0x1b5436680fb885a) (w 0x22ba132c4bb097e 0x92414484030832 0xe3a153c2cb0592 0x11221e0c3470586)) (q (w 0x122c24784f5040a 0x2e407783c1060a 0xa9c02a85450272 0xb3c07d86cd07b6) (w 0x16e43d285a50796 0x152c3c188651082 0x1af41c888e90c1a 0x35413286cf09e2))) (q (q (w 0xe4c36284ed07ce 0x1b4c36086c70032 0x111a102c0010d86 0x160c1ed80390506) (w 0x11ec2a1818b08ae 0xf2c20c826b059e 0x1ddc3d285a509a2 0x18342a5878310ca)) (q (w 0x1b54251846d11d2 0xe6c35f86c9040a 0x1b3c27886bd073a 0x13b41f380d504ca) (w 0x1b1c00c83930d8a 0x436186d30d82 0xc3c44a838e8073 0x3bc15382e70f0a)))))) (q (q (q (q (q (w 0x16e42a2809100aa 0x10642bb418b8c1a 0xe2c12e84e30f5a 0x2e41a18345061e) (w 0x1b342dc83db0316 0x1b3c36580fb0c1a 0x1b0427683e704ca 0x62e00086c30da6)) (q (w 0x5aa102c25b0b7d 0x81436683db0902 0x128c1a785430b22 0xe41a4818b0daa) (w 0xe4435f86c904ca 0x4361839d0736 0x13b41f380d50d9e 0x1b1c00c83930d8a))) (q (q (w 0xf0201cc6d30d82 0x51441180cf062e 0x43618391021a 0xe4c36280390cf2) (w 0x1b1c00c839f0cba 0x1b1c1c986c509d2 0xc9418d40398032 0xd14051892c819f)) (q (w 0x27c46b40d584b6 0x9e43cb418b814e 0x95449a4205881e 0x1b541b3803684ab) (w 0x106408540378976 0x11643c185d108e2 0xdc36783c30da2 0x1b4c36084ed07ce)))) (q (q (q (w 0x1b1401c80950c7a 0x1b0c36380190726 0x96c1f640378002 0x24540e6805284cb) (w 0xa2412380b3025a 0x1b2c360838f052a 0xe2029c0950c7a 0x641c986c504ca)) (q (w 0x25600086c30d8e 0x50c02980a31045 0x55433c810d028a 0x25417a82ed0c3a) (w 0x197401c8391006e 0x641c986c5073e 0xde00086c30d8e 0x14e48a86130cf1))) (q (q (w 0x18740aa88df0cf1 0x16e402982a705ea 0x12fc01f83db0c1a 0x13b436780370d9a) (w 0xe7c32e839d0736 0x641c986c50072 0x1b4c00086c30d8e 0x641c988d8806f)) (q (w 0x1e5200cc0370d8e 0xbac1ea40378946 0x1b0c00c82870073 0xfe36086cb0002) (w 0xf5a029c1071151 0xbac01f83ad1112 0x43618019050e 0xda01fc6c10d96))))) (q (q (q (q (w 0xd7c12d86d5087a 0x1b0c00c828705d6 0xd2436086cb0002 0xebc11d85eb055e) (w 0xa1c17583d707aa 0x1b2c00086c30032 0x82a01bc03f0d82 0xe1c16240958fa6)) (q (w 0xbac1d1844f04de 0x43618019050e 0xf5401b86c10d96 0x1b0c00c828705d6) (w 0x2ce36086cb0002 0x94c16283810681 0x4361828705d6 0xe8c22786c10d96))) (q (q (w 0xa1c17583d10032 0x436186c10d96 0xde01b80b30032 0xa1c17583af07a9) (w 0x1b0436580010d86 0x1b4c015823b007e 0x1b4c2748019006e 0x94c1a04001806e)) (q (w 0xde28886c68033 0x4286835f0da9 0xfe000803707ae 0x428786d108f2) (w 0x1b541b484e28167 0x38c05980010a1a 0x1b0428786d1007e 0x600080370d96)))) (q (q (q (w 0x105a01bc52d0415 0x7da01fc25b11b6 0x10b420740b383ba 0x79c47e81f6820f) (w 0x65c2678213025b 0x140c30341cd8002 0x9ae19783e284cb 0x243c0fa42a789ba)) (q (w 0xb8c1a587c285db 0xd3e0f784dc8697 0x7d40fc80cd03b9 0x9921f6c12b073b) (w 0x56c1e385a70fd2 0x187410a865d073e 0x133c0c781c107da 0x41a783490a06))) (q (q (w 0xfb61cf813084cb 0x4c61cf815b0261 0x63c0fa869d03f1 0x41a78265099e) (w 0xe720e6c1cd0d8e 0x86409584cf031e 0x1c44944265842a 0x4ac361839d8c7a)) (q (w 0xf1c10982d502b2 0x7043e584cf078a 0x4c427d861d0c06 0x128c132865d073e) (w 0x139c00085030da6 0x119c1a542658692 0x7040fc861d018a 0x86409584cf031e)))))))) (q (q (q (q (q (q (q (w 0x113e0008503042a 0x51c12f88dd01bd 0x19e403882cb028a 0x53c36686c30c3a) (w 0x106c16782d505c6 0x1f2c2398475078e 0x13f430086030a52 0x1164227865d073e)) (q (w 0x428182650d9e 0x1b4436a86c70692 0x12a423140df839a 0x24a431e41cd8956) (w 0x18740ff839c84bf 0xb7c17184630d86 0x11dc23984d705aa 0x140c34a86bf0d92))) (q (q (w 0x135a132c4270a0e 0x141c281842703fe 0x128c17686d2873b 0x65c0c784e50daa) (w 0x40958213099e 0x109423b42ed8942 0x732212c50305be 0x12ac254842504ca)) (q (w 0x128417684df0daa 0x1fa43bb84fb09fa 0x16ac2d385a90a52 0x140c34a86bf0d92) (w 0x56412f42658002 0x864095865d00e2 0x18740e084cf0426 0xf1416a82e30d86)))) (q (q (q (w 0x42818265078e 0x2d4195838e80e3 0x7440d8937008e 0x4340a188a9018a) (w 0x85410c812b11be 0xe4c1cf86c50cba 0x12842fe410d8722 0x1fa423b84fb099a)) (q (w 0xf242d585a70a52 0x7040a7861d05c6 0x84c10a84cf0cba 0x1c428186790256) (w 0x133a12fc001021a 0x99626f81ef1136 0x51c0ca8087038d 0xd4c31e80c701d6))) (q (q (w 0x1c412f82650daa 0x1c63688001021a 0x1b1a043c20f03e9 0x58a038c0df00e2) (w 0x1492051c0230146 0x1e0a063c0f901fa 0x1e416640df897e 0x3f6196887c81f3)) (q (w 0x2232086c1a30371 0xf520d1c369055a 0xabc21e425f85e6 0xab607b85cc84cb) (w 0xbb607983b90271 0x2174212c1770371 0x1a941c688fa884f 0x62c12d82cd008a))))) (q (q (q (q (w 0x832227c7b110aa 0x56c32c420d911e 0x177c447848e88cf 0x1a92240c5050ba2) (w 0x20b440e44af81b2 0xd243e786930f2e 0x215413f82c10682 0x7a4123830f0d1e)) (q (w 0x13a41f3869110be 0x133633f87b109da 0x20fc22788f51039 0xaac3e7838f0d26) (w 0x1ec40f485010692 0x1a4a26bc2cf0cfe 0x16d420c841b09c6 0x24b4124881d1042))) (q (q (w 0x116426684d70682 0x13b4274885f0d22 0xbd4123868f061e 0x140416782e905de) (w 0x1ec442a81e90a0a 0x27c35244cd8cfe 0xb24199806b071e 0x23dc42a87b109be)) (q (w 0xefc2da409f8686 0x14041ed883f0f1a 0xefe349841b0a0a 0x11641df84e90d21) (w 0x135c276885e89af 0x153440e86850f62 0x92434784cd10aa 0x91c2668341013e)))) (q (q (q (w 0x135a04fc67f03d2 0x1f3c276885f0c1e 0x153440e8685013e 0x19fc34784cd10aa) (w 0x229204fc1e90f62 0x3bc33d882108b2 0xe3c27884e910be 0x153440e87b109da)) (q (w 0x1e7c22444d790aa 0x208422c819d10e2 0x13b4274867b10be 0x13963d8850109e2) (w 0x15de2e6884f10e1 0x217426b839109c9 0x153440e809f0eea 0x221c42a84cd0d1e))) (q (q (w 0xb2204fc4cd10aa 0x135e266885500d6 0x164612e806f058d 0x100c2de87e50359) (w 0x217c4108419033a 0x13c427688cf0cf6 0x141428484e9071e 0x154124854d103a)) (q (w 0x1ec442a82c50592 0x16ec232459d83d2 0x1734452856908ae 0x13b4274885f1042) (w 0x19ec232c7b10a0a 0x21742ce80ef023a 0xb14164824900e6 0x20743d88317013e)))))) (q (q (q (q (q (w 0x1ce26688550a9a 0x164403984d70d49 0xb2a039c4cd10aa 0xd92037c25d00de) (w 0x94c123829906b2 0x19fc0f482cb04b6 0x1a9418b88570512 0x1cc14a84cd00de)) (q (w 0x247204fc7b110aa 0x1a9418b809f0586 0x1cc14a84cd00de 0x6ba04fc8550f62) (w 0x344257411d82ee 0xd0a257c3470587 0xefc1ac84d78586 0x91c18b84e90d22))) (q (q (w 0x974129881d0d4a 0x19fc0f4824904b6 0x1ec414a82890d0a 0x27c347845910aa) (w 0x27e039885710be 0x12ba2c8c2c30689 0x215403786a5062e 0x1cc14a809f0f62)) (q (w 0x1be3d88855099a 0xb341558045071d 0x12bc039c295058a 0x1ec442a81e9013f) (w 0x1a3a257c3410cfe 0xb3c17383cd0bea 0xb8c3fd8870899b 0x13c22b82b08b43)))) (q (q (q (w 0x14ec3f4812709fa 0x13e28085b10b4e 0x1482028c0510561 0x100c2a780b10312) (w 0x1dac2c281250812 0x18142fc82830a76 0x218427e819f0336 0xb8402884571066)) (q (w 0xa6c266804f079a 0x19f433a82b30a0a 0x19640ad839f0d0e 0x210a027c5010c32) (w 0x15b42fc81fb0ed6 0x196402787cf107e 0x43c33d86911042 0x13c427480ef014a))) (q (q (w 0xdd40f48505071e 0x1bc342867f0f62 0x974352824910be 0x12bc19e834910aa) (w 0x56c2d0885a809f 0xea416486590102 0xcf402783910ab6 0x1ec40f485010692)) (q (w 0x1bc30c86850cfe 0x12bc12e825310be 0x20fa027c4d710aa 0x1fa42b684a109be) (w 0x146c42c40518b6e 0x233c06587cb059e 0x106c2b6868f0c06 0x10642718693107e))))) (q (q (q (q (w 0x140419e80510806 0x56c1c882490a0a 0x215412983a90cb2 0x1a1433f81e90f62) (w 0x2084348806f0c32 0x1a3c2ce885c8103 0xd2416485a100f2 0x13a404083430ab6)) (q (w 0xe44027885f0a02 0x94c1d4865902b6 0x7a43d88855095e 0x1bc30c86850cfe) (w 0xcda040c7b10712 0x4942b680ab0942 0x158c3d685390bf2 0x13942e6868f0ad6))) (q (q (w 0x10240bb81b910ba 0x7a4282833d00a2 0x215412e824907f6 0x13c433d84e90d22) (w 0x1bc30c815b0f62 0x15b2028c685073e 0x169c3e787e9107e 0xd0c1a483cd099a)) (q (w 0xb3c0ad839f00a2 0x11434888210cb2 0x3bc08888dd0092 0x13c040838f09d2) (w 0x1ec442a81e90a02 0x1bc30c86850cfe 0x135a027c4af10be 0xa541fd82990f9e)))) (q (q (q (w 0x7a43d888550512 0x10643e784e280a3 0xb8c22c85b5077e 0x1a4441080510d1e) (w 0x13c14482c109d2 0x1404257824904a6 0x1ec442a81e90a0a 0x1bc30c86850cfe)) (q (w 0xddc26f404f90be 0x20d4238405189c6 0x1a4c41f841b0916 0x223a040c5050a02) (w 0x1014055c48f02ee 0x11c42e8876b0bbe 0x149a058c5050a02 0x66c0c4c4a7094a))) (q (q (w 0x20ac2ef84490916 0x1f435242e18a0a 0x174443d433780f2 0x2c420f841d05c2) (w 0x91c14d80510676 0x19d433f81e90a02 0xc3c1fd86870cfa 0x116404084f10cf6)) (q (w 0x1bc30c82e310be 0x1a44410868f0d0a 0x13c18287b1062a 0xd8c04c82c485c3) (w 0x116404082e104a6 0x1a1442a868f05c6 0xc1442f806f0c32 0xe2c18a88210d22))))))) (q (q (q (q (w 0x1ed2040c04f0f62 0x112204cc5cb0fca 0xac40ce809908ae 0x1a9403c804110ba) (w 0xb9c16488f900aa 0x19ec0408799048e 0x7a427883830716 0xc5c42f867f10aa)) (q (w 0x13c18a8821061e 0x1f9408e404f8f62 0x26627687b08103 0x13e3d884ed009d) (w 0xa0c0f185210b09 0x123c0bc845b08ba 0x6ac224844d0916 0x17443f2882b0bbe))) (q (q (w 0x47628285090bba 0x5e649680730585 0x1f3c12389750409 0x7a442b828907ce) (w 0x13c345825b0cfe 0x1ec4187831510aa 0xd04051834485c3 0xe2616188d686ef)) (q (w 0xf9c20b837705c2 0x13c345825b0cfe 0x21543d8829510ae 0xb8418a838885c3) (w 0x13c34587b1052a 0xc5c1c742e190aa 0xddc00f82ab0d4a 0x153433f87b103d2)))) (q (q (q (w 0x113c42a825b059a 0xaae027868b05c2 0xe2620b84ed07cd 0x215412d867f0556) (w 0x1ec4027868b09d2 0x13a433f83888557 0x13c345825b0f62 0x214c347438990aa)) (q (w 0x154412385d10f76 0x103c0d8841904ee 0x19ec42f83e7033a 0x7a428484f109da) (w 0x153403786190cfe 0x1ec434284e900aa 0xb34155807910ba 0x13c345825b05c2))) (w 0x1be1c4817710aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(12,118761350357193),(20,3122240455364105195389349438561857214248787978),(21,1094498417932353582),(23,515043508500448168123758108806),(27,1950092727471652890),(28,8412728728488221728962),(29,9187568546825404874959),(31,69823804947928685181386896),(39,1008893184862576670),(40,75264561576132710451806408),(41,10671595667),(48,114363101438023),(55,1008922875367514142),(56,1080987067548942382),(57,564566854609590104025751634059),(64,1950150452033478670),(66,673463561990712115465021431822),(67,1532070),(69,2028448957264014187361744988487686),(72,316948316837003108563388940310),(73,136904701575337),(74,1562783159517790234),(76,129207649943647),(77,123705729687688),(78,116560246309013),(79,37887541681904649533208984386371043423),(81,950366185211486346),(85,111831172869063296051462183),(87,123709555384470),(88,24925357677878686272057365404725166160),(89,1089973376485867666),(91,111225898279994342463250511),(96,8412710709141305884866),(99,123615100291544634567647238),(100,1085492869623152834),(103,1089990971155439762),(106,127008090218643),(110,12483633308),(111,15237587128865224638526),(112,8043708237934213775455),(113,8892357587952331268290),(116,65289816484907333759189128),(118,927837191353917486),(124,932356186829086859),(125,1121528813870399695),(126,68917073748282960992862402),(131,1121528813870399686),(133,127558852821199),(134,8633913992245169733770),(142,2262049481857506542231319802473738346257910112372262191114),(148,127558852591791),(149,102266259619903),(150,102266729513023),(152,38689906309194081013833745),(175,34458075442046894512341010),(176,15503868039),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,916177787656892921771339759700),(182,873797843311214726),(186,13087703208),(188,314458794576629042773960440926698799816799),(195,1035923583082487942),(196,2373326680062230796825448426045474),(197,127007485812883),(198,1950141106184740890),(208,1058442130840731787),(209,616566986015765833424005963970),(230,2454461274167221145002836253540386),(231,1378164161628233746),(238,1089973376486105234),(240,316948317648898574874971881534),(244,125909115060319),(258,74962256293719262833090758),(262,94906801834354894711373850),(276,194621209362531),(281,95668787191854),(282,16308986022),(294,1085496168627699915),(295,1468216364308684806),(296,132502829375534),(298,1121523315976560841),(303,123709823770769),(305,1035941177416278150),(306,614091105752709613889171071176),(309,134706416525492),(317,977373487780929670),(321,12175256455500821782538),(322,2150183031385254387290908018622474),(323,1013427025824710702),(332,614091105900292577526392905928),(338,4206235996807699521554),(339,1121529363693248692),(341,1008893187211386910),(342,11585037213481465929757),(346,874060931337319447469392363600),(347,16443654356),(353,1008893188084154463),(360,1049453076279804105),(361,131957033582792),(373,8412728724089973891266),(374,86441553689108172293513230),(385,1080987070167130256),(389,871548477452536443168008413201),(390,1522279351851835410),(396,15237587132163759521854),(397,1089990970819895442),(408,127005338452110),(410,62871780463815627174445190),(411,67707483638682555545411679),(421,316946806196395084416431685649),(423,16712007861),(429,14295441555),(434,14497235091),(439,16711950489),(443,972886384183664778),(459,114852675774871425656905820),(462,113643491664796120766554137),(468,8412710713539151020189),(480,66499000698578620929720463),(494,10551947470165694996502),(495,15705358563),(496,1094503917638443206),(497,134706416484532),(498,16242229475),(499,133056612294850),(501,711649014735487006),(502,38689906309194081013858333),(504,13724918087124272185396),(511,127008761258150),(530,96218677100583),(531,67706118503051107856924711),(532,13429734148749316948012),(533,128108608503958),(535,1085496168560591049),(537,1589841044790116432),(540,1117024664621465768),(541,1080992019110232232),(542,74962293209726508034818248),(543,1117024664621220008),(545,130871791313366320427556890),(546,1359895),(559,8634058125577939419337),(560,75264524655623515829674192),(561,2292182186367447838471540521107490),(562,40047537147802621358452283721304629274),(563,5829873742162616893457),(565,63145348290971401981518527232611934237),(575,1089990971088298185),(576,111529531854085185539399762),(578,136905506881717),(579,113812742193227),(580,316948619843351895745304682525),(598,106389641527148872540037137),(603,126455783997599),(604,1026940026280878283),(611,38689980168235117118619710),(615,98967724818478),(645,1909596618668884030),(652,1359923),(654,15503917191),(655,14647012050793696149510),(656,14647165183078376472610),(657,14942159955973048975366),(658,15089733908562725388294),(660,3481969),(661,1292567181070221326),(662,3547451),(663,8412670172896100368519),(664,3481873),(665,3547417),(667,3416349),(668,3514653),(669,3547421),(670,3023135),(673,14315123807345938333762),(674,316948316837003108563388907534),(675,12507342870528068485154),(676,12064621030353373036610),(677,1945625415687847998),(678,127007553347786),(681,2973999),(682,3481903),(684,1364661063421591632),(687,208922041385076),(688,3350835),(689,3383611),(690,2580783),(695,1035908187906162790),(696,3285357),(697,1302682),(698,3318099),(699,38689795673764533572591642),(700,1089951383434608754),(701,1080944184179867760),(702,15052993570294320398402),(703,1121528813870244045),(705,3187019),(707,3383631),(708,118761216139399),(709,3481935),(710,3514703),(712,8265114231403646632031),(713,21269615559050743809752956564605714454),(714,702641815480746012),(715,282280555201983913344918634514),(716,3383643),(717,27808651491856696322809878),(719,1035923583082348678),(721,1116972981198831736),(727,1053922586415644778),(730,2596440617272824533274312479211590),(732,3449191),(733,3481959),(736,13288783955),(737,38689795678276380946677802),(738,32342381664412427180392462),(740,3481963),(742,1414189110826229786),(743,8892357587952868106434),(747,1008926173768187997),(748,4353868500592994271264),(751,3383667),(752,3039591),(753,3449203),(757,1013426478284120262),(759,3088753),(760,127007486197902),(763,1711438234930520171),(765,4722897971404597870654),(772,8855486620552901755047),(773,38689980181746465756643390),(774,1891582220159402046),(776,1927611017178366014),(781,1728659),(784,10067501191),(797,684627416971264024),(813,614091105900292577526392914120),(816,11584965139944509423645),(827,1058460275534569670),(843,75264487744119319828168871),(845,837749804301860922),(847,927821796849270862),(848,981864992377716826),(850,8264852994036614611039),(853,783713756471443502),(855,8412589094907325776018),(857,14564352178),(859,1013431425952071860),(861,1013424279126491316),(887,8412710712439840768194),(891,3121511),(893,14496768083),(919,5030631862443535623144077128941598),(945,133605361385670),(946,8892357580805304344770),(947,136905372664009),(948,13208413754460270772294),(949,3383655),(950,3383583),(951,9150621011627119288416),(952,9150621011629736509529),(953,9150666047626010296409),(955,3449209),(956,9150593986187708997784),(958,13872496542763753201752),(959,86745150360733359738060832),(960,106691171848117653227094030),(961,1860057022767808574),(963,136903694819527),(964,1589841045125578814),(965,316948316947827718983336312864),(966,36574286196931022469922886),(967,2892091),(968,8855473062466563088465),(969,15680263944040574664742),(971,74962256293719262832951494),(972,132505044336841),(973,134702658117778),(974,68916778559838786648817806),(976,316948317538186588533857845310),(978,3547423),(979,316946806159425017481215205390),(980,2482463),(981,417815),(983,708130115585585138057680773134),(984,123159933337695),(985,11142315339769518088206),(987,10671571086),(988,936862535705477259),(990,14027399318),(991,905332938186752167),(992,72846193301957053192405186),(993,106389641527148872540094481),(994,3121505),(995,132506252411087),(997,3514721),(998,68917073707744516361486534),(999,1121521666105114818),(1002,3416379),(1003,2580767),(1004,1008886590141939808),(1005,1008926173097484383),(1007,932356186829086879),(1008,10403102867),(1009,15503745190),(1010,3547439),(1011,1950092726666313742),(1012,3416445),(1013,3514655),(1015,316948316947827721182359568416),(1016,125356070846611),(1017,2892079),(1018,120411019985043),(1019,82473171107974),(1020,1597590),(1023,2596388618048038926270742678208526),(1024,3416411),(1025,127007553347726),(1026,2744607),(1027,16644833409),(1028,123157383282784),(1030,15504015535),(1031,1482918),(1033,1117012564959494239),(1034,108203325499062034197168166),(1035,28411490926041094410125326),(1036,1117005967889727583),(1037,783706608773414958),(1038,1035951070201561183),(1039,8929278060856559296542),(1040,73148646171804746002489439),(1042,8486340030308973068315),(1043,2040037),(1044,8855446076609705607312),(1045,3383659),(1046,36574249303445074409619530),(1048,4543690588507784856560188812247054),(1050,3039601),(1051,1089998118048170185),(1053,123159933730911),(1054,87421510361227),(1055,1116979576859156510),(1056,3416435),(1058,3121521),(1059,936862532081139847),(1060,96218677100679),(1061,9150422825756194070571),(1064,208923115126900),(1066,123159128031327),(1068,1008893188150911000),(1069,96217871548446),(1070,1008901984646586414),(1071,1053965468711075935),(1072,32644945174231755805507610),(1073,13355929156954310008879),(1074,3416427),(1075,8265069166818728394847),(1076,1950092727471718442),(1078,1085491220020134095),(1079,129206845071506),(1080,1711438234729144412),(1081,1458345),(1082,8412728722990328021142),(1083,123708951306390),(1084,8412728721340859244694),(1085,1657395039200698448),(1087,14094229639),(1090,936862535503962271),(1092,1026944424662892738),(1093,115462613680263),(1094,9187505493132019597506),(1096,8412728719691189076118),(1101,16711876777),(1102,1085491219147604166),(1103,1597599),(1104,1302675),(1105,125908712800351),(1106,32644945174231755805548570),(1107,15101264077),(1108,10671571091),(1109,14698143891),(1110,15101296841),(1111,1085496168627699916),(1115,86745150360733360006561824),(1116,12147933331),(1118,15503605935),(1119,123709823754385),(1120,38690090857699611402289208),(1121,316948316947827721182896439328),(1125,1630365194696540234),(1126,86441553675596823252877329),(1127,8892384613399460028624),(1128,104576031423285595509874717),(1129,86441664356061815668711446),(1130,5756068777307792465944),(1131,127007687565462),(1133,62871780463815627778539664),(1134,114363102093451),(1137,871548477747684348347361263641),(1138,126455515504774),(1140,1873567821649920062),(1141,133603951558803),(1144,38689980082641982837899290),(1145,2596448045819939095722619451408464),(1147,14497235079),(1150,102266259562559),(1151,1085491219147604103),(1152,136904701657257),(1153,8486475166888452751554),(1155,14094483545),(1156,16712106209),(1157,136904298954960),(1158,126455783997608),(1160,136903694917843),(1164,115458788417671),(1167,94904034426425421198606367),(1169,9150593983438795636807),(1170,75264118786709951224545474),(1173,15101239504),(1174,127008090243279),(1176,13208620922791976034402),(1177,708130115142863265445177409553),(1179,990879339733221515),(1182,1094501717541298383),(1183,15503450247),(1184,202868486209644),(1190,38689611161288901124161565),(1191,87421241925767),(1192,229256765276252),(1193,69521315274640093655662786),(1197,1080990915840237712),(1199,16711876725),(1201,136905372786904),(1202,12765570287405264789533),(1204,38690090871221955559391294),(1205,1121529362619465908),(1206,1914100217960816720),(1207,14496194631),(1208,1089990971088339142),(1209,1711438235266080860),(1210,132506655146185),(1217,136904701575321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1313607,get4 s1313607 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1313607 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc18780731259 0x13c345825b0556 0x1ec442a81e90cfe 0x1bcc12d8178809f) (w 0x7a43d8804f076a 0x2152037c85511ae 0x7a41a087b1013e 0x27e02783b50de6)) (q (w 0x4d20bcc4e90f61 0x1ddc02c84d5010a 0x159c31385310fd6 0xb3c17a85690ad6) (w 0x199c232814b0b9a 0x142428080ef021e 0x1b7c42c88550a0a 0x13c1da87b109e2))) (q (q (w 0xaae1608298810b 0xe3c04287f110b9 0x128c3c687350556 0xd243e7832d0e72) (w 0x92437981e90686 0x217c120873704a6 0x1bc40e81791042 0x27c12e86a506b6)) (q (w 0x13c1da87b110aa 0xaae2f0848c810b 0x1822042c2c30109 0xe3c46e81f508f2) (w 0x140424681c90abe 0x94c04282950e6e 0xed40f487b110aa 0x16dc3f48841009e)))) (q (q (q (w 0x5e441084190806 0x2074282809f0492 0xd64271895f00de 0xe3c1d3866685c3) (w 0x18021adc0ef01e2 0x140422c84f912da 0x173421384088713 0x18142fc852d0ed6)) (q (w 0x108c2a343a78a0a 0x100c0b5819b0396 0x1dac2ef820b0412 0x157c30285f90a5a) (w 0xdd428285090a02 0xed4351872d0f62 0x5ae251831d009e 0xa0c0ce80590b89))) (q (q (w 0x150c0dc858310ba 0x100c204842102ee 0xdd442a82b30a0a 0xed439686f10f62) (w 0x6fc42e41cb809e 0x72c2de852d0b9a 0xe9c27d84f90542 0xe2439a82f50c4e)) (q (w 0x11402488dd059e 0x1ce4251816b071e 0x13c436f835b05c2 0x20840428033052a) (w 0x20743d8850110be 0x215404f824900de 0x13c1da81790e6e 0x1263d884ed063a))))) (q (q (q (q (w 0x158c1c885f910e1 0x7240528209071e 0x1a940fb85090a02 0x217c12e82c900f2) (w 0xa2427886df09da 0x27c1298049048e 0x21543d886f303d2 0x622042c04f076a)) (q (w 0x16d41c4841f083a 0x21840cd8085059e 0x1cb437885050a02 0xa6c39b82490d46) (w 0x13c436f881d1042 0x91c276885f08b2 0x7a404f82530092 0x5e402783b50de6))) (q (q (w 0x21642a87b100de 0xe3c088810f0d49 0x91c144825d0752 0x7a404f82530092) (w 0x215402783b50de6 0x1bdc27c416b8f62 0x1ce43b784a30806 0x2174042833d00a2)) (q (w 0x140439a8459114a 0x217c39b82490a0a 0x20740bc84ed1042 0x5ac33380f100de) (w 0x94c02484f10dbe 0xed43d88855013e 0x2941c74085809e 0x10640bb88cf03f6)))) (q (q (q (w 0x16f20c4c4030812 0x1a941618189031a 0xb24232885d00f2 0x199c078808505ce) (w 0x208427886df02d6 0x124123828909da 0x92412e825302f2 0x7a42828509013e)) (q (w 0xed437987b110aa 0x126037881d009e 0x11ca037c17703f1 0x6ba042c5010a52) (w 0x1424280809f8ab2 0x5ac03c885c82d7 0x1a9414482c5059e 0x10640bb801f0f9e))) (q (q (w 0x1542078417040a 0x1bcc42a81e90f3a 0xc3c18b804f076a 0x11b402483390f62) (w 0x7a419b879c82d7 0x13c1da86f310aa 0xce43d8830f062e 0x67408e41798092)) (q (w 0x13c416786df10f6 0x14040198295058a 0x1cb41ba88550566 0xce439b83050d46) (w 0x208442f817910ba 0x1bcc1f3816b103a 0x12418a804f076a 0x21ea08ec0990f62)))))) (q (q (q (q (q (w 0x1cdc18285010902 0x2074410885f0676 0xc5437983e702d6 0xed404c87b10092) (w 0xe2c162416b809e 0x1a9400f816b059e 0xce418b8855023a 0x7a43ce87b10092)) (q (w 0x13c1da86f310aa 0x12419c87b1061e 0x1ec41c58048823b 0xb143cc87c082d7) (w 0xce408e873502d6 0xed4379885503d2 0x1ec4024830f009e 0x13c43d386de823b))) (q (q (w 0x1e404c885d10be 0xb3402a801d0d4a 0xc5c2848501068a 0xb3c08e87b10092) (w 0xed442a82e70e6a 0x1164058416b809e 0xc3c18280510ede 0x1ec402483150e6e)) (q (w 0x207402783b50e6a 0x207404c885f1042 0xb9c0b5825b067e 0x47418a8855059e) (w 0x1ec4024830f048e 0x13c1da86f303d2 0x178c05581b08163 0x11242e585c70fca)))) (q (q (q (w 0x13c422b86df033a 0x2174158885f1042 0x15403c80410132 0xb24352833f103a) (w 0x2c42c482c50a9a 0x7a42828509048e 0xc5c18286f310aa 0x12418a8737061e)) (q (w 0x47402783b50f62 0x11640ce88308083 0x138c08586df0ede 0x217442f83e709e2) (w 0x9dc35280790132 0xb1439a8055003a 0x94c3cc8345059a 0xed437988550082))) (q (q (w 0x12418a8317009e 0x1642020c11d0f62 0xa2414a824704a6 0x21540f4811d0082) (w 0x1ec4024830f0de6 0x1241c1804f076a 0x33c1a240418f62 0x13e05081668093)) (q (w 0x98a04cc0a503f5 0xd1c1a180a584de 0x219a058c3170157 0x20ec0208119022a) (w 0x4760c181f8819f 0x6e20b5c1810219 0x1f7a0b2c16502c6 0x5220bcc22b045a))))) (q (q (q (q (w 0x1f843ed41898fc2 0x10406b81470286 0x72e2b2820a831b 0xd120f4c19d0e65) (w 0xa6e12e888b064a 0x13c427681e90dbd 0xa862b9804083d3 0xa84067813f0c41)) (q (w 0x4fe2a9844a819f 0x102067c0cf0081 0x96c20b42a181ae 0x1ec03b87f68563) (w 0x22ac1508041019e 0x102067c041031a 0x512067c0cf028e 0x35c067418d8232))) (q (q (w 0x35c0a340418082 0x61c0b780b2819f 0xf6c24540b383f2 0xb0e12980508543) (w 0x1d32170c94108e5 0x152412742e7904e 0x1f940d542238446 0xfd4085873c85eb)) (q (w 0xce43ce433787e6 0x9c41a2435b864a 0x1740d7438984f2 0xd0c01080a4874f) (w 0x188405940a5868e 0xc4c19683428753 0x8ec3de845e877f 0x100e069804e879b)))) (q (q (q (w 0x6ac10381770a31 0x7d220ec7e50a5a 0x6aa201c1f90806 0xa82210c41102ee) (w 0x127c27942a18a0a 0x3d405681248847 0x3d61ed848c815b 0x109e02e80670c31)) (q (w 0x109c34080590c45 0x112e0768000884f 0x11da227c35f0081 0x19c2a2445b85b2) (w 0x1a04078866288bb 0xb5415d445f8db6 0x9d413b84e088cb 0x1296434854a8903))) (q (q (w 0x15e2253c1bd0c61 0x12be3a4800d000e 0x12ba266c1bb000d 0x6ec35744d58376) (w 0x34003869a89af 0xc6a270c0110dc2 0xfaa1c2c385064e 0x443448007001a)) (q (w 0x92420b44e58d12 0xb5c17187188a33 0x2960b080a48a37 0x149e33983530c69) (w 0x14c639583530c8d 0x142428182d70ffd 0x151e14082b88a87 0x7ea089c1131151))))))) (q (q (q (q (q (q (w 0xc4c12345498302 0x1a403687f68627 0x124052406d81ae 0x46c3fb807b0042) (w 0xe7c332407b822e 0x128c38d40a58726 0x153e2518758822f 0x1ca22a8c4a30c61)) (q (w 0x229c1d745538946 0xcb41d7455987a6 0x156e0dd8174865b 0x170a2afc34907ad) (w 0x1596281828105b2 0xf5c2ac823d0601 0x8ec11e83ae8ab3 0x29605285d68477))) (q (q (w 0x91a2b3c23b1159 0xf9217ec2f905fa 0x18222b6c45509ce 0x15ce26e84df04f2) (w 0xf8c197823d0d2d 0xb541e445838ae6 0x167620d84728b23 0x8f411b80e3085d)) (q (w 0x10be07183d0846f 0x1a322d0c28106f9 0x11643d045a989de 0x67422445ad8a1e) (w 0x16f61c986828b6f 0x1a0c2dfc4ed0d19 0x17160b181f48b87 0x1e4c28545c782ce)))) (q (q (q (w 0x9dc21f45d787b6 0x51c0db81f88bc3 0x5dc40745e381ae 0x6fc406872f09ca) (w 0x137c1a082490d12 0x1a241238333064e 0x87c28185e30cfe 0xf5c16783d3114e)) (q (w 0xe0c1a043278692 0x139410c823b0beb 0xc9c13685e30692 0x87c1a483d707a6) (w 0x440b184028477 0x13342728175001a 0x9b641384df03de 0x18da193c5e30d25))) (q (q (w 0xc9c2f1868506a6 0x87c1a4823b04da 0x264454423b8376 0x2a40ee4099819a) (w 0x1822136c1eb092e 0xc9e1e8842f04ee 0x125e08a811902c5 0x7da2fec1eb03e9)) (q (w 0x181e1a1860384da 0xfaa307c18103f1 0x184e1a188f701a2 0x18760c080d903f1) (w 0x184e309831707d6 0xa3e1d1828f071d 0x13402383311249 0xe841e8838f0582))))) (q (q (q (q (w 0xd041478271048e 0xe0c193428f89c6 0xc3c13681f50306 0x1a2433f8613051e) (w 0x240a147c4e309be 0x1012193c34104e2 0x2840ee43318dee 0xdfa309c1f903ea)) (q (w 0x161c2cc82b912de 0x35c3de42b98a12 0xa1c45383d7048e 0x188636586c10692) (w 0x1b5426f80d70c0d 0x18f431086c706a6 0x8041a4823b0256 0x133a11dc21d0a06))) (q (q (w 0x39c07581ed032a 0x8742f18349018a 0x32c07346078476 0xd240dd84e503da) (w 0x181c095821f0476 0x864272423b8402 0x18860e184e48c0f 0xbfe17882ff084d)) (q (w 0xd02043c0870c25 0x5e434f463d8f0e 0x9cc016465d82c6 0x3ae1a280eb004e) (w 0x9ce3be83190bd9 0x17e2be805f0a49 0x28a18cc23107cd 0x29c1c240a3845e)))) (q (q (q (w 0xf9e1fa8608870b 0x302292c22d0ddd 0x143c43d40c1845e 0x182600886ae8afb) (w 0x21c2343c50d12e5 0x30c4a746958a1e 0x152606c85488187 0x24ca34bc3b912c9)) (q (w 0xedc468469d8776 0x1a961dc87ae8d47 0x1642038c04100e1 0xd8c31e45918a2e) (w 0x17ae12085ea8c7b 0x2da113c2270b2d 0x89414240b78a2e 0xa162878576844b))) (q (q (w 0x15ca1adc22f06b5 0x144c1394573904e 0xbe001802e84e7 0x12222bbc50d1181) (w 0xfbc231448989fe 0xd2e28b834a88c7 0x732098c5110261 0x3c03941cd87de)) (q (w 0xad628782b480e7 0x18221f7c21d0839 0x87c352441d82ea 0x18261b1847e8b2f) (w 0x1642232c3b308c9 0x144c1cb43b38766 0x1646288894c872f 0x1e9a2ebc4bf0bad)))))) (q (q (q (q (q (w 0x1b8427046a58a1e 0x1abe00e891889c3 0x1afe30b82d70cc5 0x137a360c4e90d05) (w 0x33445c46c3911a 0x1b260f381f68d8f 0x21c0ee8005030d 0xd12378c1e70ddf)) (q (w 0x740fc46f784c6 0x7d40c183e68e5b 0x7bc0f384dd0902 0x142428183ec8903) (w 0x1dd60c1857287db 0x1dee006817502c5 0x10fa3c2c77503f1 0x421ffc41107fe))) (q (q (w 0x20fc348443f8d8e 0x1e1e27686828d8f 0x1c2014c0330051 0x5fc1194793843a) (w 0x9bc27484150ace 0xae16783d70056 0x103c279826f01f9 0x24fc40d800f0632)) (q (w 0xb3c1eb83d50056 0x1a54300852908ea 0x140c36586cf08b2 0x874100812b1142) (w 0x804096821a8057 0x133c0c78086825b 0xac273812d0432 0x63c309402b843a)))) (q (q (q (w 0x1372119c16f010f 0x24dc35546cb885a 0xac0fc80b50722 0x6540cb818f0136) (w 0x4b410c88a1099e 0xa1c100812b0da2 0x94410e85030f26 0x12da015c21d025a)) (q (w 0x74c0f9409b83ce 0x4b6445859e816b 0x8040c788fd03f1 0x4ac015809b099e) (w 0x100a015c201043a 0x51c02580d30cba 0x6040b1404b828a 0x10fc025409b8806))) (q (q (w 0x5e403f86290376 0xac0de86190c46 0x18643118885043e 0x87c17182d5037a) (w 0xaa025c2cf0056 0xb64387407f8bc6 0x5ac1f541458c4e 0x5ae16482950526)) (q (w 0x5e603e807907d5 0x211a0cac6891019 0xa3443c421d80fa 0x6dc0c083eb0592) (w 0x94634481f90fe2 0xf4419981f10845 0xcf41ef82470372 0x13419f825304b6))))) (q (q (q (q (w 0x5ac0078297051a 0x5e41f582cb0592 0x1a0412880d1043a 0x1a140de861905b2) (w 0xb3c025807f0d12 0x12e015821f0402 0x138c02684250e5d 0x96c19e83eb0876)) (q (w 0x87c28180d104a6 0xac0dd804b08da 0x87416582c90492 0x74c0fa404d8056) (w 0x139402681b702f2 0x13610f802b0376 0x7da0b5c6070cb1 0x1cba0dcc4dd03d6))) (q (q (w 0x7dc0bb81eb0ae6 0x12c236850303f2 0x87c0dd84e5023a 0x13416582490056) (w 0x6dc05a8178843b 0x6ec272804d043a 0x5aa026c21f0056 0x142428183c5072a)) (q (w 0x87c01581bb0476 0x5e6406868a816b 0x1a340d9829108a9 0x1f3c22c83e503ea) (w 0x137427184b103d6 0x4a4345841b0d26 0x14a422b84770832 0x12b40ae85ab0696)))) (q (q (q (w 0x32c1f58637001e 0x142428180d901a2 0x1864344804b0476 0xac0dd84e5037a) (w 0x13743494129843e 0x207a10ec4190836 0x1f2c20280b50f0e 0x11dc2e885db0ed6)) (q (w 0x7ac0bb821d016b 0x7dc0fc868b03aa 0x12c2838503023a 0x87c01581bb09ca) (w 0x6840ea831884a3 0x1a2c0c1841103ea 0x106427186930836 0x150c294805508ee))) (q (q (w 0xcf4256815d0b56 0x4a41f586370492 0x94406c80d10196 0x12c11d85090a06) (w 0x6ec27281bd0c32 0xaa0d0c21f0056 0x8720cac21f032a 0x13940ca868b03de)) (q (w 0x87610f802b0376 0x5dc36381d503e9 0x6ec2728507080e 0xdfa128c21f0056) (w 0xc1414085650406 0x127c341868d039a 0xe741ec84e909ce 0x32c0bb8637080a)))))))) (q (q (q (q (q (q (q (w 0x141c0ea81f703ea 0x186433a867d0a12 0x12842cc84e5037a 0xac0dd82510496) (w 0x17543bb86930efa 0x11dc2e8876b0476 0x1a0410e85030096 0x1df4363821f009a)) (q (w 0x17543bb823b0d26 0x87c281821d08ee 0xe1414741cd8096 0x12d431e827112e2) (w 0x138c26f84850876 0xfec0e6890b06be 0x6ec272846d0402 0x1a040d086850056))) (q (q (w 0x1a240bc821f009a 0xae2026c21f0056 0x1a0414085650406 0x12c19d831105d6) (w 0x1340de86190d12 0x87c341822f0056 0x139c346845903ee 0x10141ec849f09d2)) (q (w 0x1a440ea81f502ee 0x1ddc26884a1107e 0x11dc2e885d50ed6 0x140c0ca868b0836) (w 0x1394025823b0a0e 0x87c349802b0376 0x1cbc124812882f3 0x7d4094c1770306)))) (q (q (q (w 0x11b428181d503ee 0xac0dd84e50096 0x65610f81790d0a 0x11b401585030251) (w 0x1394407821f0096 0xac0bc86850376 0x106c05a4129843e 0x4740fc868b02ee)) (q (w 0x12c28385030252 0x5e410f86850d26 0x11b424081950056 0x87c01581bb09ca) (w 0x440b2404b809a 0x6ec0ba84cd001a 0x34008856e809b 0x168a05ac1bb099a))) (q (q (w 0x1d34003800d0022 0x59622c834a8253 0x12c0158075028d 0x26c0db818880eb) (w 0x6ec025817503f2 0x35c03a86c90056 0x12cc24f404b8096 0x12c03f885a80eb)) (q (w 0x133a015c21f0056 0xc62025c6210442 0x84c095407f89de 0x32c0fb409b837e) (w 0x6fc0e1804a82f3 0xcc427c404b8136 0x141c281845907b6 0x1d3425187488137))))) (q (q (q (q (w 0x168c25184ae8313 0x624003800d0022 0x340088168832b 0xffa0d0c3f3000e) (w 0x74420e41cd8306 0x87600881628407 0x1c6a10fc175001a 0x1d7211dc63105b2)) (q (w 0xe64395424b8946 0x20d423942518ce6 0x140c1ed841b091a 0xccc02842718a0e) (w 0x10ec13b82d0850f 0xa3e20d84d2851b 0x1a5215cc31511ed 0xc2a168c5a70fd2))) (q (q (w 0x1392185c5090a06 0xcee0e083318426 0xc2c30c802b0cf6 0xac33d85a905a2) (w 0x12c347430b8d0a 0x21142be430b8616 0xac10a867a86ff 0x135a185c30b0cb2)) (q (w 0xd24271438583a2 0x108e2788682873b 0xcc601583310cf5 0x138a212c01f0e59) (w 0x108a13ac27704ea 0x1a1418582778726 0xf8a185c02b0cf6 0xc2a21fc1d903a2)))) (q (q (q (w 0xaac202430b86be 0xcc4185889a8557 0xcc622c82708617 0x5fc345841b0135) (w 0x12c109868f09ca 0x128c0bb802b0cf6 0x83c0fa868d0d22 0xac33d84ef09d6)) (q (w 0x7da04dc30b0d26 0x5fc101430b81a2 0x25a2240c1f703f2 0x106c202448d8a1a) (w 0x1f1434344ad903e 0xa9c27144b3878e 0x1232269c437054f 0x4431d448d8976))) (q (q (w 0x1934003864d001a 0x3400385ae89cb 0x1a7a2a1c7410022 0x1c4c008800d000e) (w 0x401586bc8acb 0x168e07886648b3f 0x1eca2d4c1390b2e 0x4fe015819d027e)) (q (w 0x342e2c0070b89 0x10740ba85e38022 0x107400885c48c9b 0x5d426082e7001a) (w 0x1c3c140871e8b8b 0x168e07f85a28cbb 0x56e0ad81590c29 0x196228ac5150f15)))))) (q (q (q (q (q (w 0x1a02355c0f701fe 0x189a35ec3b70772 0x165a363c15102a6 0x6b601581ad0f52) (w 0x15ba396c00d0029 0x1cf40068011000e 0x12be00884ae8e5f 0x6b23c3c6f11219)) (q (w 0xbd42a541ad80b2 0x1e4e0ce83ee85eb 0x6b60ce81550359 0x1e561d980670f01) (w 0x142e015850f0a15 0x205a3cfc02b11e1 0x88404d47a180ce 0xfc42b085e88f47))) (q (q (w 0x136a0f1c1e3039e 0x16da1f8c3f907ea 0xb6426343f988b2 0x2541be44db8a1e) (w 0x3fc02c8138812b 0xf0e1e186948ac3 0xf222f4c5c90891 0x42441e47a78726)) (q (w 0x28e14a80a28f53 0x142a3d6c2950591 0x152a2f4c4590bd2 0xbcc1eb4037806e) (w 0x1ec60f7821a8f5f 0xac10587d70279 0x1eee294850a8f6b 0x1e9e28782e30f4d)))) (q (q (q (w 0x23400b82690115 0x13ec14f80350646 0x4e409b83c70792 0x1f2c2fc8127024a) (w 0x15ac2b185390fd6 0xac078839f0412 0x164a00bc511076a 0xed401580ff0726)) (q (w 0x6c13d40358a22 0x6e0f680e701ca 0x1292046c39309f5 0x2232072c02b033a) (w 0x7b61ea83d7075a 0x17a2103c19d040d 0x7ac2c1427b87b6 0x3bc106429f8ae6))) (q (q (w 0x6ac02a81770282 0x14b40ce802b0f66 0x1643d941418fca 0x83614088628357) (w 0x11ca191c17b0c25 0x5dc22243ad87fa 0x1eca1dac1b10276 0x7ca0e5c19d0396)) (q (w 0x6e0f3816f0036 0xac1c988b70ac1 0x6fc48641f38a22 0x128c33843fd885a) (w 0x12963c083ca888b 0x41628f85350209 0x18ba28fc8010d2d 0x146e28d862305aa))))) (q (q (q (q (w 0x1cd229ac05b0a89 0xb5c38645398a1e 0x158e1e383cb0726 0x1b2c271832f087d) (w 0x18c02f432f885a 0xbb4184831f053a 0x9a43d2837b06fa 0x1fbc2a588c31002)) (q (w 0x17e079839511d2 0x1d2c35c86730ec2 0x12ec2a542698e12 0xc7e3a484ae8613) (w 0xe5616a84330765 0x1c9a21fc3930c49 0x7e2257c66f01e6 0x15142a580b90102))) (q (q (w 0x1e7e0e4879e8103 0x24323e0c17f0c25 0x4439647c58406 0x14090472d800e) (w 0x43c34f41218006 0x212c3ad410f8222 0x1f2625d871a8223 0x15ba3e8c1d502f1)) (q (w 0x1c623e9c00f0026 0x16523edc71708b2 0x1f7600680070022 0x3400380110af5) (w 0x1fb61c987248fbf 0x14623f8c4b109b9 0x67448f451982ee 0x1ff603387168ff7)))) (q (q (q (w 0x1b9434685610c59 0x1a042b086228fff 0x19c0a785a88c47 0x1b7438686830cca) (w 0x1b9c14786ea9017 0x55430b428f8dc6 0xab43954811829e 0x206e375875b0ce6)) (q (w 0x1a4c40ec0f10b99 0x202a410c6eb0ce6 0x6743ab480b85da 0x17435248238dce) (w 0x20be3878627028a 0x3a606580e902f1 0x20c62d8819d10d1 0x1862419c16f038d))) (q (q (w 0x1e82233c81108ce 0x1c5c346866d029e 0x1b6c033867a906b 0x19ec352868e9073) (w 0x210e1cf87949077 0x197a422c14f11a5 0x211e2d4880b9016 0x199a425c39f0765)) (q (w 0x5dc20a484d829a 0x1ffc392484f8832 0x16de1ed85b68fff 0x7ca429c0b91089) (w 0xc840f141f382aa 0x1a5c23584fb011e 0x20043f481250cc2 0xbb429f85370faa))))))) (q (q (q (q (q (q (w 0x202047c059029a 0x1c350414d80b2 0x18d20f1c011001a 0x1962190c153029e) (w 0x566190863702b2 0x1c723efc7450fbd 0x211a42ac64506a6 0x1c840f148478f46)) (q (w 0x215e1a986ea83c7 0xb5c31983530c29 0x21661e383c910aa 0x56c31a815d0c2d) (w 0x19ec41c880a82b7 0x215e42b863e9017 0x198a42dc39f0ce5 0xe4c42c485d873e))) (q (q (w 0x21860e287de90bf 0x212e31a884b0ca5 0x63c0cb8235054d 0xb543b9423582de) (w 0xef41e383c910aa 0x5540ae863690c7 0x18640a9861482bb 0x174312486782ba)) (q (w 0x203c30948698e1a 0xe4c45b83dc90d7 0x21ee173841c90e3 0x134420c885108f5) (w 0x182c23784d090a3 0x78a237c60d0eee 0x21c4386460b8432 0x146c25248718db6)))) (q (q (q (w 0x1c9a252c7a3084e 0xe4c21f87ed02ca 0x117422f809082cb 0x7bc153487d8f46) (w 0x2aa365c6cb085a 0x22060fc8347004e 0x4ec09b806708bd 0x16417186a49107)) (q (w 0x1cc0b48204910b 0x235c12d892d01a2 0xe4c3ca407382c2 0x13841c9859a910f) (w 0xd4298488f83c6 0xa04447489390ae 0x223e0f185650a86 0x158a44ac27f0b35))) (q (q (w 0x216442f843f0a62 0x1694471881a90bf 0x29429f876d0faa 0x1e0442f481b877a) (w 0x21c23c0c7a3084e 0x5dc42fc7a110aa 0x225e0fb81f50172 0x124c24e86b309bd)) (q (w 0x1374205849e8927 0xd0426c840e8817 0xcf420684e2893f 0x7d42058491093e) (w 0x105a205c49303ee 0x137421581f1067a 0x102c24d849509be 0x36c44b440b8926))))) (q (q (q (q (w 0x7141ff442b82a6 0x36c05c81f10f02 0x91420e41f182a6 0xd0c12b849186e6) (w 0x126c24e81f1068e 0xef4205842b03aa 0x223a0f8c4e901b6 0x75443d442b82a6)) (q (w 0x10ac05c8880893f 0x69448681d5093a 0x7c60f884e709d2 0x2e420581c10f01) (w 0x1372215c17f03f2 0x7e4440819304da 0x70c25244d983ee 0x18f413183410692))) (q (q (w 0x136405c80d90926 0x2202249c42b0382 0x1e0405c81f7093a 0x7c421584930382) (w 0x7c6274815301b6 0x25c1a68351044d 0x16943fd837b078e 0x1db414e87d51002)) (q (w 0xf742cd80350a7e 0x25e07f839302a6 0xf1a113c1d50839 0x1fec316416582ca) (w 0x4ec02c86250c3e 0x5942d887a50a5a 0x102c113890c86f7 0x25a113c1a5104e)))) (q (q (q (w 0x78c2a184e107d2 0x21142934097883a 0x68408543dd90ae 0x187a215c21908f2) (w 0x1641668625112a 0x29440d813b00aa 0x24b2249c153077a 0xc0c08587790932)) (q (w 0x236c249842b0bc2 0x69448681f504b6 0x1e8c27480db077a 0x25a181c1f109ce) (w 0x11f4181809783aa 0x13a43d1822709ce 0x8643bd43038172 0x1b9401a87248857))) (q (q (w 0x20ac3cb83d91196 0x169413f82cf05de 0x12bc1e382cd0596 0x4ec09b83dd00aa) (w 0x71421580a51036 0x7d41fd825b066e 0x36c1de81a5121a 0x34406c80b902a6)) (q (w 0x139c1138303012e 0x1e8c27481f108fa 0x12f43af40978172 0x89e1e587c30f22) (w 0x14c43b987a70c65 0xbbe06d83bd06a6 0x222a181c49d11ad 0x7e41818187093a)))))) (q (q (q (q (q (w 0x8141a243dd83ee 0x69404b83dc8927 0x12643cb409783e2 0x235c12d8337079a) (w 0x5920f8c4e707f6 0x1e8c3ff416585de 0xd2424a84de85df 0x21cc0e481c306f6)) (q (w 0x187a1e6c0b909ce 0x4dc02c862501fe 0x16c43d283dd8276 0x2e41e681c302ca) (w 0x139c27481530f46 0x7e20b2c0970382 0x25c0b283cd831e 0x34406c8168812f))) (q (q (w 0x25e275809682cb 0x1a8434f88870af5 0xb7c1a682248933 0x166c438803505b6) (w 0x1b6c38687110e32 0x120c046422582a6 0x19bc29f80170fd2 0x1b9c38086b10e86)) (q (w 0x1e5442387270eba 0x29443e822500ce 0x10ac0a987a3077a 0x1e8c36584990066) (w 0x236413809702a6 0x15fc27182310f9d 0x153207dc42d01f6 0x1a841168035059e)))) (q (q (q (w 0x71a0b1c69b02c6 0x58c14b85f100d6 0x13b4185808d01f6 0x7d441381530882) (w 0x138a046c1a5121a 0x8962168107067a 0xa12118c1a5038d 0x1b6c38c885d08be)) (q (w 0x19b2220c8350f42 0x12be38b87571086 0xc2c112842b0881 0x5dc0d2890d104e) (w 0x2e40fa80230632 0xe7c07882848883 0x15ec2d7859509b3 0x1ac2f8457f8d36))) (q (q (w 0x10ac2bf82950b2b 0x11041858225038e 0x8c046831909e6 0x54c0d281f5121a) (w 0x23641380b9012e 0x284220c1e703b9 0x23604b808d0aff 0x1dfa2cdc1c50f01)) (q (w 0x154167813b1126 0x58c14b85f10a9a 0x24340bb84ed10be 0x36406881a503ea) (w 0x36c0a980b9011a 0x12fc22e41638f46 0x12ec25e87528d37 0x1c4621388168d67))))) (q (q (q (q (w 0x1d6a3a1c7a31105 0x71438847739042 0xcd2388c0b902a6 0x69412d810b08f2) (w 0xcd601180970632 0x11e60bb8711038a 0x12ec42e82d50eb9 0x16943b988630796)) (q (w 0x1d0c29f876d0faa 0x12ec22e471190fa 0x117617387130e92 0x14fc1a987d51041) (w 0x10ac25787430e22 0x36c3d180d108ba 0x25c04680b902a6 0xe2c2a644af8046))) (q (q (w 0xcdc10283410bc2 0x12bc279825b0216 0x7d448683fb08f2 0x58c18c808d034a) (w 0xc64158408d812e 0x1e4425e863282c7 0x169430883cb044e 0x1d82113c76d0fd6)) (q (w 0x12fc13d4479897e 0x25c2bf808c84f7 0x1304364887a811b 0x6e415344af83ee) (w 0xd1419287648aff 0x235c12d833711b6 0x19ca388c7f907f6 0x1c2435c874b002e)))) (q (q (q (w 0x7cc31947658dd6 0x1c9a3b9c6eb0e56 0xb8c02c86e70b2e 0x10fe1e383cb087e) (w 0x10fc2d286b30f05 0x7e2113c2270ee6 0x1efc248443f811a 0x77405483470686)) (q (w 0xef40d286c903ee 0x36c04b808d095e 0xcdc249408d887e 0x28c2a6443f84b6) (w 0x1e5c2f0892d106e 0x96c19b810b040a 0x1d7a051c3ff07f6 0x1d543ad811104f6))) (q (q (w 0x10fa13dc6eb0ec2 0x9c05943ff87f6 0x10fe1a2861b03f2 0x232248c16f0f81) (w 0x11642db44938386 0x18b431786310c3e 0x1f0c41181b08b6f 0x1f9443285b700b2)) (q (w 0x152c47487910f96 0x9ec35985150c22 0x7042c1822709da 0x124c0b881530f46) (w 0x184c0bb81a50922 0x9ee046809702de 0x2e4059861b0685 0x18cc25f80590a8a))))))))) (q (q (q (q (q (q (q (q (w 0x64c27187710ec2 0x5bc0d2861302fa 0x1e8c0e083490922 0xef4046827b06a6) (w 0x23604b815301b6 0x5f6197822503ed 0xde405c82490b81 0x161c2cc813b057e)) (q (w 0xf1c2d885a50f4a 0x1c741c9828100ce 0x166a13dc75b0e56 0x25c18c817d0172) (w 0x23427784f101b6 0x83c0fb432f82a6 0xcbe046832f0927 0x25c277833502c5))) (q (q (w 0xcbc0e28493011a 0x209c3e24163811a 0x1d8434d871c865f 0x1acc2ec43358eaa) (w 0x24340e8812903c6 0x11e43aa4493865e 0x13c424944798d66 0x54c3d181a502c6)) (q (w 0x1c32249c08d012e 0x4dc033866301e6 0xf1c2d887a50276 0x7d421584f1014a) (w 0x2e406c80d10406 0x4de41387a3077a 0x24b22cdc8270901 0x8b43e782471222)))) (q (q (q (w 0x15416582cd05d2 0xf1c2d887a50276 0x3440e3842b014a 0x13c412d82b101b2) (w 0x166c05c813704aa 0x69441384ef0632 0x1d7209bc7a3077a 0x230c25d871b0f2a)) (q (w 0x10ac278827b014a 0xef422e820303ea 0x1e8c05c80d901a2 0x13bc2498153026e) (w 0x1e2a12ac097011a 0x1d243a282d50976 0x7dc10182e70e26 0x23412a827b8f46))) (q (q (w 0x9562498153012e 0x28a207c3f5081d 0xffa22ec4ef0632 0x95422e84ef0632) (w 0x23404b8153026e 0x9e44b542558926 0x744153843b047a 0x1df439e459b921a)) (q (w 0x1f7c0948203032a 0x15443be45b783a2 0x154631987910c5e 0x17b42cd85b71219) (w 0x6942cd84790f06 0x25c3d1849304aa 0x5bc2694255811a 0x134e3e4871c8927))))) (q (q (q (q (w 0xc6415881c10949 0x5fc24084ef0172 0x7042a844a582e2 0x1e2c05c854500b2) (w 0xf3423c87830bda 0x70c3d184a5046a 0x54c04b808d04aa 0xa7401e808a84ab)) (q (w 0xd1412482bf057a 0x2e405d80bd0272 0x54c42a833500ce 0x36c1a8834d0692) (w 0xd4c3a586b90e12 0x9a410b8128807b 0xcbc23c84f10a62 0x36c3d181a502c6))) (q (q (w 0xd4c046809702a6 0x14a422d408b84aa 0x12d4206897082c7 0x209c101800d03ea) (w 0x34424c84df09c6 0x1e8c05c84f10a3a 0x85e41384810692 0x1e541c984f10a61)) (q (w 0xcc18b87f684d3 0xe7c1c981050a62 0x1e942d2813910c6 0x92415e858f0b0e) (w 0x2ec05e8343068a 0x19c16a82690172 0x1ae43af88550a3a 0x36c3d182170e12)))) (q (q (q (w 0x234100809702a6 0x22c12a83530692 0x24b419489708067 0x2f627880bb84b6) (w 0x96c1a2410589be 0x25c019810508ba 0x22c12a8349011a 0x11d416d82228067)) (q (w 0x116422481a90812 0x13bc3ad410587b6 0x151403181050353 0x17443af874b0172) (w 0x16e447488650f06 0x6a2031c2b30c1a 0x7dc0e4848f07b6 0xf40318343060a))) (q (q (w 0x23a43f5858d1082 0x1dc43b084790c22 0x22c019859b007b 0x36c3d183bd034a) (w 0xd24046809702a6 0x9541a98351069a 0xac2031c1c30067 0x2e4134871d00fe)) (q (w 0x5fc04984810ebe 0xf203fc1710692 0xcc031807f046a 0xd241a6835106a6) (w 0xef404b808d04aa 0xce0a980db0f46 0x44433980f10415 0x1c10e403d8dd6)))))) (q (q (q (q (q (w 0x1c42006c00d02ea 0xdca031c2b1038a 0x1fe1a1834704de 0x1b02045c22d0f39) (w 0x1764341408d8bb2 0x24340ea8620812f 0x102c082c1c3034a 0x1fcc2b141538066)) (q (w 0x13b430c8427035e 0x105418c81c502ee 0x138c2bf833d044a 0x18620d4c7a3085a) (w 0x1e2c16b8201838a 0x6a434584bf042f 0x1a043d181530d22 0x248c15f41538066))) (q (q (w 0x148c1868065063a 0x8a44ba85b30aea 0x40c080830507b2 0x20ac2d08379089a) (w 0xf1c2d285870b32 0x13a434185bd0502 0x19d433e83bd07f6 0x232032c19d08fa)) (q (w 0x1a34032868b097a 0x1a4c33d87a309ce 0x196019868102a6 0x19434884bb042d) (w 0x1a043d181530d26 0x15f434740658066 0x40620c82a6811b 0x13b4341846b02d5)))) (q (q (q (w 0x1a4425f868b0922 0x1e8c046868d09ce 0x1a0434782d50cf6 0x166429487e90066) (w 0x16942d585a70a5a 0xf2c3c581038b62 0x1e8c032868f05aa 0x181a032c0330d02)) (q (w 0x186401981538382 0x36c032815902ba 0x9b448140658066 0x10dc21a842d121a) (w 0x20ec2df85bc82d7 0xb543d18427072a 0x1fba0d4c6810d1e 0xb543d183b30206))) (q (q (w 0x138c26f816b0d1e 0x1941a483530d26 0xcc34081a50cfe 0x19640a981a88207) (w 0x5ac20c8103073e 0xd4c34984e309be 0x69433f80650692 0x54c30c40658066)) (q (w 0x5ae0ac815d0207 0x19601980db00ca 0x4140d4c4930f0d 0xcc34481a501f6) (w 0xb8c081410580ca 0x14a4156808d0cb2 0xf1c2d885ab0a5a 0x13a434686830b7a))))) (q (q (q (q (w 0x170a046c68f09ce 0x16643f4869508d6 0x16c42d285a70a5a 0x54c32c839f078e) (w 0x23434884910462 0x414347867b0f46 0xd2c30c408d8066 0x20c41e341038d1e)) (q (w 0x243432c81c9073e 0x116408181c102a6 0x1a3c33d87a3034a 0x4160468033020a) (w 0x1a4434184bf0bb1 0x41434684e709da 0xcc3d1808d0d16 0x9b41b2879a811b))) (q (q (w 0x138c07d8437121a 0xba40e340fb89be 0xc3c1c582470a9a 0x10c420580bb125a) (w 0x3ec26f84e30126 0x1a443d386c0820b 0x17442ed80df0f96 0x1e8c30c82e308ee)) (q (w 0x3ec34784e30832 0x2341a481050d16 0x1a2433f806502d6 0x85e01981a501b6) (w 0x243421d826d0c79 0x3ec08282170382 0x2341a484e309be 0x1a2406d81a502d6)))) (q (q (q (w 0x23603280330cfe 0x196407dc1c30c0d 0xf1c2d8852d055a 0x13a434686830b7a) (w 0x1a4c1a9867b09ce 0x25a082c033011a 0x12ec1a987a309da 0x1454167803e812f)) (q (w 0x1a4425d80970632 0xd4c3d181a5020a 0x194019808d0d26 0x20fc428403f838a) (w 0x17b42fc84e90d22 0x17643c182cf0d06 0xfc34584bd0a2a 0x23434983530f46))) (q (q (w 0x574100403f8066 0xfe01980db007e 0x1ca04bc2d1078d 0x25c2de8073862a) (w 0x1a3c34484e70d1a 0x17e423184f8820b 0x7fc0fe82df0736 0x15dc28a88c30f06)) (q (w 0x19d433e883f0976 0x16720aec69306a6 0x230c3c184f50ba2 0x41434584bd04e6) (w 0xd4c3d1815d0d22 0xf12082c68f0d26 0x57630887cb08de 0x23401f816b0209))))))) (q (q (q (q (q (q (w 0xfe01980db00ca 0x1a0c34984bb0bb1 0x25a032c4f102fa 0x40c0a98659073e) (w 0x1e8c032868f08b2 0x1a3427583190d22 0x196019803f09de 0x236250827709ed)) (q (w 0x14a405b80bd0d01 0x1a3c22c808d0c02 0x138c26f8419085a 0x1941a483530d26) (w 0xfc27584ef0d1a 0x8540ac40658066 0xfc06d8065011b 0x25e2ec842280cb))) (q (q (w 0x166a05ec493065d 0x1a4c27180bd032e 0x25a081c34906a6 0x1a2c25f8103011a) (w 0x694275869100ca 0xcc01f80db0f46 0xfe10c84e48067 0x194432984d90c6a)) (q (w 0x8643ef40658c7e 0x36e10c8542811b 0x16c40fb87a510a5 0xe7c00b83c70392) (w 0x1ab439f80db0cda 0x1932081c6e50dfa 0x1f4410d41058432 0x5ae24a84dc82a7)))) (q (q (q (w 0x566272821902b1 0x3fc1e3878f0415 0x13a4323417d8726 0x19440ce817d03fb) (w 0x139c01987a30c7e 0x13840ce817c8403 0x202a0bec2190c16 0x5e40e48303040e)) (q (w 0x16c43d2852d0196 0xef40be80a5078e 0x139c10081030f46 0x13a41bd410389d2) (w 0x2e40e481c30382 0x40c0bf81f903ea 0x562081c4e70f46 0x1cb20acc6150382))) (q (q (w 0x55440886290432 0x18141e1857c82fb 0x13840ce83ef0bba 0x71410c80db011a) (w 0x32c0fc420182fa 0x54c100817f040f 0xcc081815502b2 0x72400b410389ce)) (q (w 0x12bc22185b082a7 0x7cc07f8159078e 0x1e8c31f86470726 0x22c16641598066) (w 0x103409d874300aa 0x13743d280b906d6 0x203c2d881f709be 0x86c1e381e703de))))) (q (q (q (q (w 0x1e8c1de8105014a 0x12442768159104e 0x79c0bc408b8206 0x53c08287dd03e7) (w 0x124441381590116 0x1852045c4ed0206 0xe4c2594159838a 0x80610c860b063e)) (q (w 0x7e43888427108d 0x1e941ee80b9042f 0x80405283c70b62 0x1e8c1de81a50ee6) (w 0x40c276808b0922 0x40c24881c502fa 0x128c1c9815c843b 0x194c32a86470976))) (q (q (w 0x80409442238cae 0x7cc10d42018432 0xcc111820103e7 0x12ec0ae42238f46) (w 0x654094831f0726 0x57610c808d0c16 0x294339848d0ce1 0x874111814f02ba)) (q (w 0x1e8c1de84ed0116 0x15fa045c1030922 0x41c21684e3067a 0x134420c8420820f) (w 0x1e0c2a585ed0fca 0x41c32b84a30976 0x18fc32a8651033a 0xbd20aec3190f46)))) (q (q (q (w 0x5dc10ec19d0976 0x13842a1831f0252 0x19c2111c2190c26 0x1ad43a386e902a6) (w 0x54e25d81790e0a 0x185c33681ab0cbd 0x152c46187e5073e 0x120c09841ab82a6)) (q (w 0x216c33987651186 0x7140d587610c66 0x1b2c11184670446 0xcc3d1815d038a) (w 0x4c604581030922 0x7cc0aec8270209 0xcc045813100ca 0x7ca0d5c1030922))) (q (q (w 0x4c403281ab0446 0x40c248808b0066 0x2fc45c408b8f46 0x5e40e487648207) (w 0x12ec2fd413182a6 0x6b40ac415388b2 0x6ae31f86510c8e 0x32c0bc849d0685)) (q (w 0xcc27384e90356 0x14fa0d5c08b0692 0xe4c0aa856112a2 0x195c32384a302b2) (w 0x8963d1863f0caa 0x184c075c0cb01d5 0x85a114c3490432 0x69430887eb0196)))))) (q (q (q (q (q (w 0x124411484670f46 0x3c40474217838a 0x1bac31986730e56 0x119c0988216811f) (w 0x13b411281c50452 0x22c1a489630066 0xed2098c1ab0922 0x5660ac815500b2)) (q (w 0x18442a587eb0fca 0x195c328819d0976 0xcc3d1863f0caa 0x6ac045834912c6) (w 0xc3c07442178262 0x14744ba8343005a 0x1f542e6402d8196 0xb2118c53f044b))) (q (q (w 0x13cc10b81c50446 0x6ac24881310632 0x22c1a487a312c6 0x153414b863a805b) (w 0x124401f413181aa 0x4c20d5c03309ce 0x1e542c98645059e 0x7d40fb81850172)) (q (w 0xe7c07880170392 0x194c0d583210c6a 0x192c31c86410c7e 0x22c1a480330f46) (w 0xe4c2464131805a 0x13b4305831f0252 0x139c248815d0432 0xcac04e41ab83e6)))) (q (q (q (w 0x32c0bc834301ce 0x1e8c0d58130813b 0x137c0ae87b081cf 0x24e04583490126) (w 0x194c32888850c29 0x5fc07541318c7e 0xd2409880cb03f2 0x4c40e080648263)) (q (w 0xcc045802d01ce 0x131427c40658f46 0xfbc22c86050a96 0x13843ef8129033a) (w 0x27410c81c10a86 0xcc3d1813100ca 0x39c016808b0692 0x139c0d4402d8126))) (q (q (w 0xa9c0cb815c80cb 0x160c309408b8432 0x139c4198093904e 0x19601681a500ca) (w 0x86c073c1e71219 0x1940e081050263 0x19601681a5104e 0x1fac2cb84ed0c8d)) (q (w 0x55402c84bd0c22 0x18fc32b86150c9e 0x802082c0330f46 0x5560e1817d0452) (w 0x7e401380a90165 0x32c0bc83450686 0x29446180b38692 0x13b423c815508ce))))) (q (q (q (q (w 0x1e8c1de81a509ce 0x5560168065020a 0x4b6065812d1101 0x7e4188819101d1) (w 0x71a074c0cb0686 0x89a043c219010e 0x1e8c043846709da 0x694016815500ca)) (q (w 0x69427380b309ce 0x1960168065020a 0x18d400b87ab1089 0x190431c864b0642) (w 0xfe0e0803e810f 0x1e1a082c6ef1219 0xb40d284e70382 0x6b40fe406580ca))) (q (q (w 0x194328863f0c2a 0xfe019803f0066 0x18d404380f10461 0x1f940ac8652810f) (w 0x18442a585e90fd6 0xfc32a84bf07b6 0x1944327819d010e 0x19401987a30c7e)) (q (w 0x12f4072403f805a 0x1074043c4e10e7a 0x36e0e480db0252 0x18b431784590b39) (w 0x24340ea80da82ab 0x81a06dc1a502ba 0x150a06dc0db031e 0x75443d841d010e)))) (q (q (q (w 0x21e0d2890d0392 0xfc032802d01b5 0x4b413684de807f 0x21ea06dc90d06ce) (w 0x19a2096c1d50982 0xfa435386f5002e 0x7540e4841d09c2 0xfc23381a5121a)) (q (w 0x5e01f80dd005a 0xb400b81c1010d 0x92c07a401780ca 0x153a01fc75d0eae) (w 0x22c11140f588b2 0x1d3c25185f682b3 0x5620aec7510ea6 0x5c03287a30466))) (q (q (w 0x69406e878680cb 0x5e0328017005a 0x18642ee82e30af9 0x18840e083ef0d1e) (w 0x1a340ce82190c0e 0xb600b867b09ce 0x1a04065830302f1 0x1a0c35580950502)) (q (w 0xe7c273868d09d2 0x1a340ce802d0cb2 0xcc31b87a309ce 0x181a032c0170cf6) (w 0x3760328491002e 0x1a4a0acc3671305 0x19641cf8159091a 0x1e8c032869101ba)))))))) (q (q (q (q (q (q (w 0x19600b80330c6e 0x6941b380e901b5 0x5e206dc0330c6e 0x1a4c25e80e50392) (w 0x18dc273868d01b6 0xb4345867b0066 0x9ca016c01700ca 0x20fc07d868f0166)) (q (w 0x18dc0d2808b0d26 0x1e8c01686910066 0x22e00b80650d16 0x119c0e281c10875) (w 0x13741a48371078e 0x13ec34984a109be 0x22c32c839f091a 0x1a4406f85a50bf2))) (q (q (w 0x18dc032868b005a 0x5e01987a3002e 0x8d413d402d842a 0x1e5415a80b90692) (w 0x1e8c322884b05aa 0xc64083865308b2 0x5c277865109d6 0xcc0168635073e)) (q (w 0x4dc1a4803a805b 0x41c01684f11202 0x5c27584ef0632 0x2f411a859a805b) (w 0x195c01684eb00cb 0xb600b8033034a 0xb9c045c0cb0901 0x5a016c02d002e)))) (q (q (q (w 0x69403240b389d6 0x13c43954065802e 0x11e43b0867300be 0x19438486b90e96) (w 0x5c3d182150166 0x8d43ee402d805a 0x17e10a88270426 0x53c02f82150ce5)) (q (w 0x1952016c017005a 0x18d41cf84eb091a 0xb400b87a3042a 0x65c208402d8066) (w 0x83c0bc405f82fe 0x1f72016c017005a 0x1a2404540658cd2 0x7841a486fa8117))) (q (q (w 0x12fc40f883f012e 0x13bc045868b017a 0x13ac34887a3034a 0xb400b80330c6e) (w 0x1a4c0ac868a8117 0xb8c3f784bb097e 0x19641cf808b0d1e 0x1a443d1821508ce)) (q (w 0x5c019863709d6 0x5c19d802d0c32 0x91403f4017805a 0x7dc0ea849d083a) (w 0x70c205802d81ae 0x12da019c017077a 0x5c01981a5025a 0x70c00b83bd005a))))) (q (q (q (q (w 0xce06b81f6805b 0x1fe029821903ba 0x22e21680d70afd 0x25e11682970b8d) (w 0x21a430f86610c2d 0x1f9429681af00ba 0x56c42c84d30b62 0x7dc0e483bd014a)) (q (w 0x21ba059c1f902ee 0x235c1a283250152 0x2cc3c440a984b6 0x35c0fb80a910b2) (w 0x13b403f80a502b6 0xef400b802d0116 0x215c25183ec8153 0xac32f86e90dd6))) (q (q (w 0x1fc0ad808b0152 0x110203fc02d002e 0x22e0d280830016 0x235c0f3831703b9) (w 0x1fe424b81490116 0x24fc06b81f703f2 0xb403f801709e6 0x1e2c1cf86be80ff)) (q (w 0x70c378408b9186 0x2a600b81a5096e 0x22c42c839f0a4d 0x22e3c185a502b6) (w 0xb603f802d0151 0x5fc0fa849b00bd 0x35c0fc405f838e 0xb400b81c7031e)))) (q (q (q (w 0x12440e3402d834a 0x42421285c680ff 0x35c3fc8143028e 0x7040ba40a980a6) (w 0x1a40c640b38432 0x171c0c2840280d3 0x36e069894e817b 0x36c3d480b30b8d)) (q (w 0x128c13940b380a6 0x5c059802c81b7 0x86c06b86c8805b 0x33a016c017005a) (w 0x10943fb406d80da 0x2a400d821a8167 0x22843fb401b818a 0x50c0a380450153))) (q (q (w 0xb4062801b0186 0x834331401b802e 0x7ea016c6650cda 0x62c3fb40c3893a) (w 0x262041c0450106 0x47a06ec005030e 0x11ac39540e5808a 0x3a637586730ec2)) (q (w 0x35c0a18083028d 0x3ee0e088608107 0x82a083c02b0411 0x8fc11b411f8056) (w 0x4de01587b2825b 0x151a05ac73d0169 0xac2444149876e 0x37e01580de829f)))))) (q (q (q (q (q (w 0xff20acc3bb0f41 0x144c2ce415b886e 0x62e1d887a682fb 0x1a920c6c02b0395) (w 0xac2d441918056 0x2560158094834b 0x1bc20d4c2210ac1 0xac01b41ab841e)) (q (w 0x6b6015846a806f 0xa7a0e5c8270b05 0xac41741dd904e 0x7ce04d883a83c3) (w 0x6a201fc4bd007d 0x143c26341a98772 0x50c03d814683fb 0xfc3a8407b8226))) (q (q (w 0x1dc0b3403f8ebe 0x1abc01080488227 0x35c03d801a8093 0x5e00d84eb002e) (w 0x1ee16588290599 0x51c02288a10165 0x1c7a059c0d70286 0x152c29682ad09d2)) (q (w 0x13b407442018056 0x19ec156868281d3 0x1012103c4eb09d2 0x69e1ed8449034e) (w 0x1e0a104c4e90149 0x17443b5882b034e 0x2f20d3c45902fa 0x6b438f40bd9142)))) (q (q (q (w 0x8361cc848c8417 0x197a107c52902f9 0x150a10bc6dd0732 0xea40a3422389da) (w 0x8a60a88616844f 0x1ce439b80a50919 0x8c610c8128814b 0x18da119c0ff0319)) (q (w 0x52c337423791aa 0x84c09442458d1e 0x95611886728497 0x8a611b814b0451) (w 0xf5417f81370445 0x178a111c4e1074a 0x84c11a817510f6 0xa9a0bac8270982))) (q (q (w 0x10aa11ac16f032e 0x86c30980070022 0x7bc0ad84dc800f 0x1fac0d2415b83ce) (w 0x11640be42378c22 0x9de16c819084d3 0x1df213dc0f70509 0x1cf214bc17d0bde)) (q (w 0x6243a487450662 0x80c3a081c90406 0x1cd406d8730853b 0x9a405a40db8e6e) (w 0xad61aa8462853f 0xb462cf8213099d 0x13f427c83990889 0x203216bc4f90aa6))))) (q (q (q (q (w 0x7360dd81cd07e6 0x119c313884d0d09 0x11644a0817c85b7 0x1f7c05a84ef0a86) (w 0xb4216fc2130376 0x1a3a174c1c3037e 0x1ec0a242f5919a 0xb3c171824904fa)) (q (w 0x1ee20d8477080e 0x9f627e84e904a1 0x6ec10c829f0a85 0xc0e0dd8230853f) (w 0x69a046c1bb0119 0x1cc439c87330ede 0x69e23c87370e6a 0x1e8c319814d0d25))) (q (q (w 0x1a3c0a6862e861b 0x24c40fa414d8f46 0xc5e2e881c90ed6 0x9ca0a6c0fb0299) (w 0x11dc07a82cf0abe 0x194a07ac41b02fa 0x1e8c07a8245848a 0xc7407a814c863b)) (q (w 0x17e42e8821302ba 0xc3207ac7a30f06 0x19cc34981c10296 0x2cc07a86570496) (w 0x3d600b81a708f2 0x106c22c84a305c1 0x1b5436686d30d9e 0x85407a414d8da2)))) (q (q (q (w 0x3d627584ef029a 0xb7a0d3c20f0c01 0x84c0dd824b032a 0x9a43ef40f581ea) (w 0x83e0dd80b50a86 0xb7e34784ad0d15 0xb860fa81d70709 0xa7207ac4eb01e9)) (q (w 0x5c06d81d9031e 0xd8412581d9029a 0x8540c7809d0692 0x3d40bc80cb03f2) (w 0x106c1ed82aa81b7 0x1f7c0ca82030e7a 0x5ec0948543063e 0x5dc0e881c901b6))) (w 0x76423c80cb03f2 0x36e27780f502f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(3,1089996466632949928),(6,125356406538407),(8,125356406538387),(10,657604719695413264),(11,70375254507567),(12,118761350357193),(13,837739905945419823),(20,3122293541407430269144091266337316039026720785),(21,516155),(22,7342811698354348181614135569932316),(23,62871522033746114272919691),(25,1458335),(26,29319808793396580555415574),(27,4722897959306681204762),(28,8412728728488221728962),(29,9187568546825404874959),(30,6369290704535133481699118665941023),(31,916150591401302634678472015922),(32,1835103),(36,8929205998867360899207),(37,16174530623),(38,125356406595726),(39,873796744135131270),(40,75264561576132710451806408),(41,10671595667),(47,1094506666349936784),(48,114363101438023),(49,72846304045470788506337430),(50,98967322066972),(52,120407194738827),(54,10671505553),(55,1228839),(56,131956429144110),(57,74962367014717751138410703),(58,8966135550450710519986),(61,18481982222203423588517872025482840581025348182851846773456913),(63,8929305122592068583568),(64,316948316837003116809793298446),(65,1040427182105690246),(66,1914091971288039519),(67,601709589739482305212346777647),(69,41210246431993981055548172537971851326),(70,131953140670576),(71,2765589161749467642353454202124881192840192031),(72,316948316837003108563388940310),(73,9187568551774012260532),(74,28413151371721600143802394),(75,1058459725509836934),(76,11141374099),(77,10603716638),(78,14496792729),(79,316946806048744553038152515598),(81,614091408353112912568249548951),(82,614091407762758516924031418430),(84,87421241868422),(85,1035943376841785478),(86,85837127803393394184757267),(87,123709555384470),(88,8486488675484553076870),(89,159),(90,126455918223462),(91,13577312603838975057999),(93,9039994594235728462031),(94,127006613430410),(96,1026942225236975816),(97,133604824105110),(99,123615100291544634567647238),(100,1085492869623152834),(103,1302670),(106,127008090218643),(109,9150666050926894121054),(110,1035923583082422419),(111,15237587128865224638523),(112,8043708237934213775455),(113,8892357587952331268290),(114,8043618171440365453455),(115,126455985324200),(116,4237612590693866447098883676917280141474512958),(117,972869889697194128),(118,927837191353917486),(124,932356186829086859),(125,12080783472),(126,68917073748282960992862402),(128,136905439477865),(129,12147957907),(130,8929260061856380600488),(131,172627285393434),(133,127558852821199),(134,8633913992245169733770),(135,8080601732130087682126),(136,9150639005139001606187),(137,62569069307989413369864326),(139,1089984367642452046),(142,15503581334),(143,172627285327898),(144,981886983952621703),(148,136351522816120),(149,102266259619903),(150,1085496168560730313),(152,1035930180554915996),(155,1360145915297783822),(159,3984978645767281827854),(160,15975596522643776823343),(162,8265069165717538734161),(164,12322906976431257542726),(167,4390843053533370474525),(169,316949224343263294094062633022),(170,911196413096941575295514501136),(172,2914797253721464234006),(173,16712081589),(174,940907578724466818134221725798),(175,34458075442046894512341010),(176,15503868039),(177,15680308985534809235473),(178,15234949258),(179,873796743799586950),(180,124804368777350),(181,136905507012787),(182,873797843311214726),(186,2039995),(188,1458329),(190,1657391190910009447),(195,1035923583082487942),(196,136355684065397),(197,12987016787981838319633),(198,481917598875992078),(200,4169446089802912227342),(202,1117025760575815797),(208,15235186856),(209,616566986015765833424005963970),(210,708167594684214036332414230542),(211,1715937986065825895),(212,86441553675605619815735313),(213,1089997565674766504),(214,7708172398800219968447085843800093),(220,136904768397462),(229,9187568551774012211367),(230,136355549864111),(231,1378164161628233746),(238,9187568551774012203175),(240,554659402592731775373863772207),(241,119858848399450),(244,1008926719497068587),(246,9187505493131415535773),(248,74962367014717750467223702),(249,594267439737247668644169891854),(254,4353940566983528022078),(256,40379843948666354930399714594211094557),(257,125356876390568),(258,74962256293719262833090758),(259,94909642668995781207506973),(260,133605696438365),(261,517286693199875440651236909881136198934557),(262,4464630031478013018141),(263,111230030895670033380663417),(267,981886983817895994),(270,2596448045517486216816590162616358),(271,1026919682362630278),(273,50183245458734267484735448187525111855),(274,1878059872445390874),(275,73148498426724170337534098),(276,5829873772406635765791),(280,136350717419640),(281,3948013091778682150926),(282,16712089769),(283,36224627257985444034218001570703073294),(285,8929151952371149840465),(290,8855148809893817745441),(293,136351992578168),(294,1085496168627699915),(295,1468216364308684806),(296,1117012564825276509),(298,136350717116444),(303,123709823770769),(305,1035941177416278150),(306,614091105752709613889171071176),(308,1657391190910001255),(309,134706416525492),(310,134704335896755),(312,2454458798891753094050231674724402),(313,36574286196931022201487422),(314,16711819465),(315,34156102363161857339039758),(317,34156102421726245486452765),(318,114857103542910811483603052),(321,12175256455500821782538),(322,4169446096399981994010),(323,616568195199875894981376540872),(326,8855486620551492485288),(327,62478746433753490595119764931848126520),(331,4464634545524142039128),(332,614091105900292577526392905928),(333,117111881121927),(335,111229809516696512242851953),(336,111829918476951087208980562),(338,4206235996807699521554),(339,136905439903924),(342,11585037213481465929757),(344,127008761307302),(346,20106865618429895479477583801879904281),(347,16443654356),(348,133605361385607),(353,616567288431679164021198151879),(360,95668786675758),(361,131957033582792),(363,114856882069391936284729452),(365,1008893188419747873),(367,59487861748781018520331858116547493918),(368,1026927380219158694),(371,1876088),(372,16174006318),(373,8412728724089973891266),(374,86441553689108172293513230),(375,47524647472956074956047890093449797664),(378,5801363405619937079091232149520401),(382,8412728724089973784721),(383,8892344068353730928655),(385,136351187181688),(388,15938563406965527789630),(389,1458323),(393,8412665669296540106899),(395,13614228608335196471347),(396,16242262243),(397,1089990970819895442),(399,133052987932786),(401,1089973376486072489),(403,8597218685024296616130),(406,995415378980602012),(411,15369625702),(423,16712007861),(429,1026940026213752974),(439,16711950489),(443,972886384183664778),(447,209464549269584),(452,15638012054),(459,14020070494803673833564),(462,16712007769),(467,11142189238979146334225),(468,73148498426724169733521551),(470,111225898307019239030841443),(479,121510330286227),(480,66499000698578620929720463),(494,47524322875161557932398246693529968662),(495,15705358563),(496,1094503917638443206),(497,134706416484532),(498,16242229475),(499,1080992019110232231),(501,711649014735487006),(504,16711983320),(508,13355951674954057474095),(511,9150666051479267827862),(513,106663769268362),(519,127008962789574),(526,125356406628520),(530,1171591),(531,927828394320977935),(532,13429734148749316948012),(533,8412471994168711987334),(535,72846193360509896266252482),(537,1589841044790116432),(540,1117024664621465768),(541,1080992019110232232),(542,74962293209726508034818248),(543,73148498561852501935898774),(549,927837191353647150),(551,16711884895),(557,13577380161131920351249),(559,7600896314770914394139),(560,75264524655623515829674192),(562,12322934001327489499150),(572,136355684073591),(575,1089990971088298185),(576,127008895361174),(578,136905506881717),(579,113812742193227),(582,544998783139414078),(584,133056410632361),(591,133602676637816),(595,133052651946000),(604,1026940026280878283),(614,125356406595719),(617,1117025762320244814),(618,1089970077615407218),(619,8412589094907325833362),(621,35667481124729061489754129),(624,102266662355002),(645,1909591120775200827),(652,127008760193063),(653,1080977169931051089),(654,15503917191),(655,1878051077895741469),(656,14647165183078376472610),(658,1026942225639629000),(660,3481969),(661,1292567181070221326),(662,3547451),(663,8412670172896100368519),(665,3547417),(666,2596440611529356789758327236247569),(667,3416349),(668,131956428775520),(669,3547421),(670,3023135),(673,128654941421674),(674,316948316837003108563388907534),(676,11946811527),(677,1945625415687847998),(678,127007553347786),(682,3481903),(684,594279228978089161762922528912),(685,13087703215),(690,113261778632782),(691,123709689503900),(694,1062978720112394410),(695,1035908187906162790),(696,3285357),(697,1121530463741853863),(700,1089951383434608754),(701,1080944184179867760),(702,202317723689040),(707,3383631),(708,118761216139399),(709,3481935),(710,3514703),(712,3984933620767533563933),(714,1040445326933237899),(716,3383643),(719,102266259095598),(721,981870484633411611),(726,35667481124734560054673470),(727,1053922586415644778),(730,2596440617272824533274312479211590),(732,3449191),(733,3481959),(734,981871586695684126),(735,120407127310366),(738,16711581864),(739,106662426919046),(740,3481963),(742,1414189110826229786),(743,8892357587952868106434),(747,316947410622438425180156444710),(751,3383667),(756,35667481124731261519618090),(757,123708951339206),(760,127007486197902),(762,121510733480134),(766,16443154598),(769,134704335896726),(771,92369581219870),(772,1121529362753642697),(773,119858043002970),(774,1891582220159402046),(775,11745280135),(776,1927611017178366014),(777,133053390684326),(781,1728659),(782,1433735),(785,389317258583422336307220360116642202902560),(813,614091105900292577526392914120),(814,8265123242997524987979),(827,1058460275534569670),(835,208915330392156),(843,1558295504352436253),(846,86441110967250403264249873),(847,927821796849270862),(848,981864992377716826),(849,12765628834200219279389),(853,711654509138894875),(855,14094033031),(859,1013431425952071860),(861,1013424279126491316),(862,113260301639771),(865,9187577552375861838018),(867,1008885483583037465),(868,1482902),(891,8486475164689026433158),(919,126455918166118),(929,47524079486250547640262190856686264342),(945,133605361385670),(947,136905372664009),(948,13208413754460270772294),(949,3383655),(950,3383583),(954,1121530463741403303),(955,3449209),(958,13872496542763753201752),(961,1860057022767808574),(962,1121530463741403286),(965,316948316947827718983336312864),(966,36574286196931022469922886),(969,238051448545327),(971,74962256293719262832951494),(972,132505044336841),(974,68916778559838786648817806),(975,6604510904017817657370),(977,10603716655),(978,3547423),(980,87421711687819),(982,986402681496125579),(983,123709555335313),(986,28411933665912711857487886),(987,10671571086),(988,936862535705477259),(989,1661893141269823547),(990,14027399318),(995,132506252411087),(998,68917073707744516361486534),(999,1121521666105114818),(1000,16308936857),(1001,126456924520550),(1002,3416379),(1003,2580767),(1004,1008886590141939808),(1005,1080992567254687822),(1007,131953476305008),(1008,10403102867),(1009,15503745190),(1010,3547439),(1011,1950092726666313742),(1012,3416445),(1013,3514655),(1014,1053962166686457949),(1015,316948316947827721182359568416),(1016,136905507012789),(1018,120411019985043),(1019,82473171107974),(1020,1597590),(1022,8634004026296579121167),(1024,3416411),(1025,127007553347726),(1026,2744607),(1027,16644833409),(1028,123157383282784),(1030,15504015535),(1031,1482918),(1033,1117012564959494239),(1034,108203325499062034197168166),(1035,28411490926041094410125326),(1036,1117005967889727583),(1038,11585037195888474447901),(1042,8486340030308973068315),(1043,2040037),(1046,36574249303445074409619530),(1049,131953543463056),(1052,7600896314764337471503),(1054,87421510361227),(1056,3416435),(1060,96218677100679),(1063,127006881423399),(1075,711652313672720417),(1077,16241868966),(1078,1085491220020134095),(1081,1458345),(1082,8412728722990328021142),(1083,123708951306390),(1084,8412728721340859244694),(1085,98968060362872),(1086,280423578098762286547066738301097442795542),(1087,14094229639),(1092,1026944424662892738),(1093,115462613680263),(1094,9187505493132019597506),(1096,8412728719691189076118),(1101,16711876777),(1102,1085491219147604166),(1103,1597599),(1105,125908712800351),(1107,15101264077),(1110,15101296841),(1111,1085496168627699916),(1118,15503605935),(1119,123709823754385),(1126,86441553675596823252877329),(1127,8892384613399460028624),(1138,126455515504774),(1140,1873567821649920062),(1141,133603951558803),(1145,2596448045819939095722619451408464),(1147,14497235079),(1151,1085491219147604103),(1155,14094483545),(1156,16712106209),(1157,136904298954960),(1158,126455783997608),(1160,136903694917843),(1170,75264118786709951224545474),(1173,15101239504),(1174,127008090243279),(1182,1094501717541298383),(1183,15503450247),(1193,69521315274640093655662786),(1197,1080990915840237712),(1201,136905372786904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1313607 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d6309818f0209 0x39e07a816f01cd 0x13843ef87bb041d 0xc5c0be41058376) (w 0xf6c20d845904e2 0x1b9c37286e30946 0x93a0a6c02b0dd2 0x31c20282670b02)) (q (w 0xf6c2eb853500ae 0x1d5c3a8862f0dce 0x18342dc875d0e02 0x16ba02bc0910a8a) (w 0x11643ed82cf0f5a 0x106c0be845b08ee 0x1ac412280568123 0x13cc05c82df0122))) (q (q (w 0xc2c0bb81b702aa 0x203c0ae854903ee 0x16e405981e70432 0x1e0c30685d10bf2) (w 0x6f423c8105029a 0xa0a02bc0db01ce 0x1484279858506ea 0xb740cd819f083e)) (q (w 0x17442e48473088e 0x7f426d81df0bd2 0x37c015850b08b2 0x1d6c094863307b6) (w 0x1d2c3af87550dd6 0x6f402b87610d72 0x36c07384790376 0xfc048815480af)))) (q (q (q (w 0x17442fc884102ba 0x534081878311d2 0x7240de8479020a 0x13cc0db818102f2) (w 0x39c02b80cb03f2 0x79c094403f81b6 0x6ec02b8179007e 0x4aa01fc0db01ce)) (q (w 0x36c08280578166 0xdf424386da8123 0x197c10b80f30d46 0x101c12482190dba) (w 0x5f42e885990ed6 0x5dc22c841b036e 0x13a40fa80330136 0x1b9401f809103aa))) (q (q (w 0xce06d80570056 0xf5c1ea86b71111 0x1bfc3a08477059e 0x21a048c0170e66) (w 0x106c134809102de 0x1a32043c7830ba2 0x194405c80d7119a 0x1f440aa81f70e4a)) (q (w 0x4140de81d509d2 0x21c00082690dca 0x152c3c187a50ba2 0xce01f80db0066) (w 0x2e406b88cd0d15 0x18ac0fb87230c9e 0x6f40ea84e90fa2 0xac3c98001016a))))) (q (q (q (q (w 0x1d3c015854b0f4a 0xfc06d80330dc6 0x21e26184f88067 0x13f41cc84e90e45) (w 0x31e3c9859e8123 0x2443358219016a 0x1b8c04384730bba 0xa2043c459097a)) (q (w 0x193c16e856f0172 0x18ac2a481f70616 0x2d40de81d50fa2 0x1be435487930002) (w 0x31a014c5330e76 0x132c014866b053e 0x14a4239857d0992 0x141c04386050c02))) (q (q (w 0x12f43a784590dc6 0xa601f80db0066 0x194c05c80d705e9 0x1f4431781f70e4e) (w 0x4140de81d509d2 0x31c3a884bd0dce 0xac2a587a50eae 0xa43a884bd0dce)) (q (w 0x31a014c03f01b6 0x1bac015854b0606 0xac3c185f904fa 0x1d7c3ad84590dd6) (w 0x195c0ab80ac8067 0x18cc0af82510e56 0x77c27487d10336 0x47c08381bd083e)))) (q (q (q (w 0x3c401e84730436 0x1d2c23e80b30d26 0x14b429d86730056 0x9f430085290c0a) (w 0x1bac3af875b08b2 0x17741d683f8807b 0xc0c2cf87930b96 0x21e3af84590dd6)) (q (w 0x15402c80cf0d25 0xcc043803c8123 0xfc01487550eb6 0x10cc0c5402981b6) (w 0x1b740de861f05c6 0x106c00d859f09da 0x15b40da82c88037 0x162406880968067))) (q (q (w 0xcc145888910f2 0x11dc22d82cf0db6 0xad2019c6d90dc2 0xa3c3be830703fe) (w 0x17542cc87770d2e 0x1b5c22b80330ba2 0x1b8c20d84a30d32 0xce27686dd0dce)) (q (w 0x77c01981a709ed 0x1b8c37381bb09c2 0x13b436f82170946 0x6f40a5861f0036) (w 0x79c0bc890d0c7e 0x19ec435818f0436 0x1b9c371865f0166 0x36c23c80290dd2)))))) (q (q (q (q (q (w 0x1cdc10586668037 0xf618083d68067 0xa4401988890ab1 0x8b404b816d0116) (w 0x200416b845708aa 0x1e0c474852d0bf2 0x13b40b9802b0a96 0x24342a481bd0366)) (q (w 0x86c0f381790616 0xf94014886b031e 0x139c00d80db08f2 0xe44246401b8052) (w 0xfe0b783228067 0xe4401883d300f5 0x18a407585290b76 0xd24285848d047e))) (q (q (w 0x10e40158273009a 0x138418f81950e5e 0x6f40dd8177036e 0x11e4435821901ea) (w 0x3d2018c0db0036 0x36c046807b8432 0xa4273801b0062 0x14b407480288037)) (q (w 0x20043c185f90a96 0x1bac015847911d2 0x1ea018c01b01b6 0x6c06d80310606) (w 0x28a00dc02909ce 0x42c15883ff0326 0x3c410482848053 0x199c36f86850e66)))) (q (q (q (w 0x1a0416c81f28063 0x1ee213868d0c32 0x9ea043c0f1020d 0x1a3432c86830732) (w 0x13c4052408b8cf6 0xf2046c7a3002e 0x104c12b833d114e 0x5c40bf81970902)) (q (w 0x6540a9403d838e 0xf40e0831f0a86 0x84c05987a3011a 0x6c27783190052) (w 0xb440e0803c811b 0x3ec01e40a380e2 0x5c04682130e6a 0x13bc18c80290146))) (q (q (w 0x874348408d8036 0x202051c67b0d1a 0x18fc41c84bb0296 0x134a05ac6e90cbe) (w 0x6ba063c87d02b2 0x32e3f287930ffa 0x33e32a814b0ce1 0x31c065854b0976)) (q (w 0xc6401480a3016a 0x16540b240a38b3e 0x1a0a04bc029012e 0x36e3488659041a) (w 0x19c33181ad0e19 0x14b42fc8801035e 0x152c3c188e90fca 0x2d406380cf0976))))) (q (q (q (q (w 0x28c276809701b6 0x1b240bc830b0172 0x86c0bb818503ce 0x1fc2cf805710d6) (w 0x23600d80b3011a 0x20c036811509e5 0x25e49f80d70286 0x2ba051c0670319)) (q (w 0xbe43fc82fd1112 0x22e045868e815f 0x97c3d785eb0659 0xc60188734816b) (w 0x56205ac25b0169 0x31e31f86db0296 0x56429f82250e2d 0x191206dc0f10e86))) (q (q (w 0x36c0a586510146 0x19ba051c0c701e2 0x32c2e5802d08b2 0x22c051865f0cda) (w 0x5dc05c8031016a 0x203c41981f709d2 0x15c10d81d50fa2 0x167c00b84e70166)) (q (w 0x6c046802d89d6 0x854018c01b039a 0x50c08487f680af 0x14e49f80d700a6) (w 0x1c4c18480670fcd 0xc7c00381770052 0x124410c886b0342 0x124402987a30c0e)))) (q (q (q (w 0x15c2cf80310036 0x14e03d868e800f 0x22e36f81e10e65 0x23630582330a85) (w 0x7d202fc05f0035 0x34410c842b083a 0xcdc03981f101b2 0x232051c1c107f6)) (q (w 0x13842b2806709d2 0x70430380a30432 0x1c27380b300be 0xc400d80570b3e) (w 0x1c0e6801a800f 0xf40e0824a800f 0xc627783190052 0xe4405c80af07a9))) (q (q (w 0x95407882850f6a 0x1c7403382770c66 0x1d6c08880290d26 0x1d7c3a68319012e) (w 0xc437584910daa 0x1ce4018807e807b 0x1c00d86d5002e 0x14fc0a7851e80af)) (q (w 0x3fc0158139046e 0x2361b0809c80bf 0x19c02f814b0cae 0x1d8433980b50e3a) (w 0x2cc349872b0dd6 0x1c00d80170e72 0xf427680570462 0x1ce400d80310922))))))) (q (q (q (q (q (q (w 0xc600386d5002e 0xb3c13f854d0e39 0x2440c8813f04ee 0xb4018403d88b2) (w 0x18cc0e082310036 0x13ac3ad86eb007a 0x6c36a803109ce 0x6c0e680070ebe)) (q (w 0x1a4401980c8800f 0x1d6200dc6890cfe 0xb633886e9103a 0x1c0e181ab1219) (w 0xce0e1824a8063 0x15417f8803084d 0x15e12d889c807b 0x7a401b405f84fe))) (q (q (w 0x12ec07886df014a 0x1b7c34287370cce 0xa92048c59f002e 0x1a5c27d84a90956) (w 0x13b43948399015a 0x20043f4802d010e 0x4e429f85370faa 0x19c4374869101e2)) (q (w 0x12c246402d8caa 0x19427881e30732 0x1960e18213063e 0x202048c04b0121) (w 0xf4114802d0976 0x12c032801b011a 0x2cc0328091038a 0x7da00dc0070062)))) (q (q (q (w 0x1fac09e80b90f3e 0xb607f84bb0c22 0x78a032c1c50079 0x152c01687e50446) (w 0x5c40486070096 0x19425d821909c2 0x85410c831f1012 0x2cc0e180170036)) (q (w 0x91a00dc0070062 0x13b41d083a3025a 0x2060e2808e805b 0x32401683910066) (w 0x5c39c874d0e16 0x6c3498231000e 0x70c059804b0002 0x80200dc0070062))) (q (q (w 0x1cc43338733097a 0xc62cf80170dbe 0x12f40ce86ab006d 0x19ec345868d0d06) (w 0x187c02c82ec8067 0x6a2047c6dd0cbe 0x18ac39185cd0fae 0x12f43a786e3104a)) (q (w 0x37427480e48123 0x25e06b8143028e 0x23c0d281330b99 0x1fac29682ef07ba) (w 0x8a404886110a96 0xc404681c50066 0x25c274804b0b3e 0x1c27584e70386))))) (q (q (q (q (w 0x94404040318036 0x12c27480310d26 0x6c275859f012e 0x502018c0070386) (w 0xce015854b01ae 0xde0ce80ff006d 0x181c01b84e903c5 0x150c39784bd0066)) (q (w 0xc410c84e10252 0x139c275859f0386 0x188a018c0070036 0x1fac13f828100ae) (w 0x1aac1cc856b012a 0x1a34341819d040e 0x1b6a019c67b0cb2 0x2004351837d00be))) (q (q (w 0x1b9404780f30a7e 0xde36e82170cbe 0x73c21485710ab9 0x13ec0cc82a303ca) (w 0x49c09280ad09fa 0x19440438399023e 0x1c9202bc1370cda 0x15542d180570b9a)) (q (w 0x150429b87d50fd2 0xde01b81a50a7e 0x15e2a08555026d 0x71431382db0351) (w 0x1c7c156856b0fd6 0x1b7c34286670e66 0xca02fc59f002e 0x196431b861902ae)))) (q (q (q (w 0xcc11480368067 0x17c04681c5007a 0x167c273847d08da 0x1732019c04b09d2) (w 0x146415f403781fe 0x15a42aa858b0362 0x18c2b28281006e 0x3fc02b813d0172)) (q (w 0x20240f1819d00ca 0x138430381a10a86 0x2cc02580330432 0x70c274859f002e) (w 0x6c273803109d6 0x1e00381bf000e 0xc2a00dc8731219 0x60c170403183ae))) (q (q (w 0xde0ed830a8067 0x1fda01ec0d10fe9 0x1bda02bc11501ae 0x2ac18d823d064a) (w 0x15e08c805680bf 0x13b40fc801d0219 0x1472031c00309e2 0x18a032c04106be)) (q (w 0x1411340638302 0xd7c1c683428103 0x482046c04101b2 0x8440fd408f828e) (w 0xd140138021011e 0x10404680d906be 0xe8c2178050811b 0xfc41878259048e)))))) (q (q (q (q (q (w 0x1941a182b9068a 0x10400480d906be 0x1a0c1dd870c80cb 0x843db808f8d7a) (w 0x3641af834504ba 0x196020808d00ca 0xa5a046c11b0285 0xea4163409188b2)) (q (w 0x2142f940958512 0x62420d877d08b2 0x1d3439e87410e8a 0x2161a480411112) (w 0x1404282e50129 0x10427480650012 0x21606c825d068a 0x2140c0807d0219))) (q (q (w 0xeec389407d8006 0xc3c29740858d12 0x10444488f7068a 0xeec38a40958012) (w 0x45c04840978d16 0x14c1dd87170e32 0x2460208349117e 0x364048843f11ed)) (q (w 0x3b404b80651032 0x21404a83a30c1e 0x13a406c804100fa 0x1a3c1dd871880cb) (w 0x196278806480fb 0xea443f838d0f6d 0x187406c800503f2 0x196274806509e2)))) (q (q (q (w 0x364445838b11fd 0xe8c2e740918082 0x2404280d9012a 0x2603280910082) (w 0x2427480d90101 0x364004808d00c6 0xc5418c84168013 0x240c2816104c2)) (q (w 0xee4345400989da 0x30c44540638e46 0x7c1ad406581b2 0x9741a2888b00ca) (w 0x14445831b01b2 0x364004808f0536 0x1a241dc872080cb 0x19600480650103))) (q (q (w 0x51c00f80c30d5d 0x122046c06501b2 0x240468147000a 0x1a7a002c06501b2) (w 0x1a82004c3eb0776 0x1a3a024c3eb0772 0x19e2032c7270772 0xb12046c6c50772)) (q (w 0xd5c19e809185d6 0x11c16540958082 0xc4419f8090813b 0xcfc007809d0082) (w 0x3c020831105d6 0xcf43dc88888123 0x20402083d7001e 0x23c00280d10092))))) (q (q (q (q (w 0x75403a409d81ae 0xf4c1d5821a80eb 0xb94175888900ea 0x139c1ef8091013a) (w 0x124007808109d6 0x10406880d7011e 0x10203ac4e9000a 0xc4443a40918d76)) (q (w 0x7da04ec2e505d6 0x75404840a3893a 0x13ac051887503ee 0x1d43fc8081013a) (w 0x51a048c4e90082 0xdc3fb809d80ee 0x24603a80050122 0x1d404880a30155))) (q (q (w 0xc4c43a4075800a 0x241a048c8770026 0xa842688249060a 0x1dac2ef87770ed2) (w 0x141428085f90bfe 0x1a32051c41b07b6 0xe5a052c7250772 0x1d040c4874d0146)) (q (w 0x1c6a056c7450e92 0xeec38b40af8776 0x2bc34840b58d1a 0x30e4a98050815f) (w 0x1a42063c35d08fd 0x1fda065c7290772 0xe3c06dc0450fc2 0xb2404a82c50672)))) (q (q (q (w 0x1402088890512 0x20b4030878c81bb 0x1d243a0818907b6 0x8ac11682c480c3) (w 0x184072c0dd01bf 0x23ca073c34909da 0x14043a0818908b2 0x14f423840e98836)) (q (w 0x54402a80ef026a 0xe3c00a80b908b2 0x1bfc33f8643059a 0x8ac00780130ff2) (w 0x3a417584b9045e 0x106c07382cf05e6 0x13b400285090a02 0x1041ab83610692))) (q (q (w 0x1d343858038802b 0x560208357002a 0x8ac07e80610e99 0x541c383cf058a) (w 0x1041ae834909da 0xce406d83c0802b 0x4c2bd4061812a 0xbac07240db801e)) (q (w 0x543a280db01fa 0x1041ae8357000a 0x37c39e80dc802b 0x1cf43e980fd05d6) (w 0x1041ab835d002a 0xd0200ac075000a 0x91a06dc22f0456 0xe0c1a08253015a)))))))) (q (q (q (q (q (q (q (w 0x1041c883a30742 0x1041e980db09da 0x572056c01500ea 0x14041e882cf06fe) (w 0x1d44276874f0082 0xe0c00c824681bb 0x1cf406e83a30742 0x5406d80ad0eaa)) (q (w 0x13e200ac0750082 0x206425184590146 0x25c03e80b5015e 0x13b403a8501002a) (w 0x6625a8092802b 0xfc406d82eb1212 0x1d4020835f1216 0xd0204bc01509e2))) (q (q (w 0xe841c1835f0586 0x5403a8041012e 0x28e06d80c2812f 0x138c1e88383064d) (w 0x113c06d80a304ea 0x1d40208015012e 0x20401c808e802b 0x12201cc04106ae)) (q (w 0x2052024c00f0026 0x12401c406f80de 0x10400a83d3000a 0x9243b5806e8073) (w 0x13442f580950bda 0x14041a488890a4a 0x128c20d80410a0a 0x14024803907ae)))) (q (q (q (w 0x2040658041018e 0x54031808f00ca 0x1fa4343406f80ea 0x1bc16784770ba6) (w 0x140420d80390722 0x1d4065806500c6 0x640284039802a 0x1d404780c71212)) (q (w 0x10401c881306be 0x4042da4019802a 0x13bc05283db08b2 0xd0416782490032) (w 0xccc19484b51216 0x204c1af890900a2 0x19406580c70072 0x140400a8063011e))) (q (q (w 0x5603a80410a0a 0x6606b80570285 0x15e00a8039800a 0x5406b80050151) (w 0x18e00a80d7013a 0x2ac02f80a70285 0x5402b806301ae 0x93200ac00500ea)) (q (w 0x196a02bc29907ea 0xb22031c8af07ea 0x8e41d1889d00c2 0xd7403180570486) (w 0x104178800506be 0x91a02bc4ed002a 0xe1c457879907ea 0x21b406d83a30742))))) (q (q (q (q (w 0x10417884ed00ae 0xabc1ea4057802a 0xd7c178835d087a 0x20400a80411112) (w 0x1f1c00280570092 0x102030c0150082 0xfdc23d406387aa 0xdc279406f87ea)) (q (w 0x7dc03b81670062 0x10f423482a90592 0x15c002835f1112 0x35c43b82f100de) (w 0x54030889f0082 0x7dc30d81128063 0x21b41a180c10592 0x227c43b806f0062))) (q (q (w 0x14178806101ae 0x2c2018c041002a 0xc9c467403781a2 0xe8c44484ed0706) (w 0xdc004800f00c6 0x540028085011e 0x6402bc0310082 0xf5c0204061800a)) (q (w 0xd74132888880eb 0x228c031807506be 0x5402b889f00c2 0x254a02bc0310082) (w 0x2400780e31112 0x14042808f006e 0x15c17b82fb0062 0x228a01bc041002a)))) (q (q (q (w 0xd144448143071a 0xdc06b889f0156 0x15c17d82f704c6 0x1402080150062) (w 0xc62078204802b 0x3541bb81690561 0x594475403784b6 0x1e5a02bc31902d2)) (q (w 0x149433b80570192 0xdc1af835d1112 0x96c165822d008e 0x1402083370a9a) (w 0x1b6a02bc01507f6 0x1ec1dd845f031a 0x18621380b500fa 0x2600780130011))) (q (q (w 0xc5419c83190f2d 0x91c12b85f4801f 0xe8c1d088890027 0x104042800900c6) (w 0x6402b8015000a 0x2cc0474019800a 0x38200cc0570032 0x50c0a380a7008a)) (q (w 0xe8444483d280af 0xbdc04282fb048e 0xbc404780050012 0x43a031c0190082) (w 0x23c02980610776 0x14c08e844a80a7 0x12e417e833d071e 0xd7c1ab800f0062)))))) (q (q (q (q (q (w 0x13b418c88ad07a6 0x54020850909e2 0x23c04280630032 0x23c27480050012) (w 0xe8c1d08012801f 0x23c004800f079e 0x540028041010a 0xc3c17540098032)) (q (w 0xa41af892d01b6 0x6402084ed0632 0x541fd833700c6 0x137c014400f8012) (w 0x6bc42784768027 0x179c2f287e50a52 0xb3c00a85090a02 0x1b0c40940298032))) (q (q (w 0x234014848b0946 0x11442f880f900aa 0xc1400983d90632 0x222449680bb006e) (w 0x3c03280490196 0x14282833704b6 0xb9400a806307f6 0x3e02080190012)) (q (w 0x104039835f0ec5 0xfec19b800f00c6 0x4e004801504b6 0x12417588891279) (w 0xfec00283370026 0x6400482e5002a 0xe4004c00f0082 0x60c04c80e0801f)))) (q (q (q (w 0x50c0a38083008a 0x14020835705fa 0x2444f80d70032 0x15a009c8a3002a) (w 0x4c1a18009000a 0x1600480d7001e 0xb9419b825b1121 0x10406b889f000a)) (q (w 0x2400c801507f6 0x261c082c6800b 0x9da007c28709bd 0x241a0401380ba) (w 0x8400e83448013 0x662868006802b 0x86286850f0ebd 0x1c62014c005000e))) (q (q (w 0x201c00340318a1e 0x192436386848073 0x14003404190ce 0xe2024c50d000f) (w 0x6438e4039800a 0x144429c4019800a 0x156002813a80a7 0x4f202bc0050795)) (q (w 0x141e44061800a 0x19600282ba80c7 0x1512039c0050579 0x1440b4075800a) (w 0x1ee002859080ef 0x1e2a000c0050001 0x142d6407d800a 0x20e00287ee8103))))) (q (q (q (q (w 0xba200bc005002d 0x141684085800a 0x7600e8848800b 0x152046c60309bd) (w 0xddc158408f80b6 0xa2414987cf0632 0xa5412d87070e92 0xde00a8036812b)) (q (w 0x68c17b846107a9 0x1c1c3a48963111a 0x24444924097885a 0x1c1c3a482f101c6) (w 0xf5c04b835f0ece 0x1824028409786be 0x242c01e80d1077e 0x25c03582f30af2))) (q (q (w 0x138a04cc35f002a 0x8f41f1409d85a6 0xd7c26f8833013a 0x18241208050813b) (w 0x15e401e80d10122 0x1d2404c809d00f2 0x561af8015012e 0x11c2a6891105d5)) (q (w 0x1d2400a892d006e 0xea00ac35f0e0e 0x541af85f1012a 0x138c0cb828c806f) (w 0x242419483410582 0x25c383874905d6 0x182201dc03706be 0x242c00782530012)))) (q (q (q (w 0x5401b803b06be 0x2e40474009812e 0x562fe84de801f 0x15420c81630a81) (w 0x7ac02d815109ba 0x184c0fa80b9094e 0x1d240198183023a 0xce28384ff0e0e)) (q (w 0x1b2405c80cf02b1 0x1b4c10c880f02ee 0x1d741b786550066 0x1a44004871b012e) (w 0xee0e0831e806f 0x7e201ec17500fd 0x17740bb87a5001e 0x404033845b013e))) (q (q (w 0xec318823b02a2 0x195401986d3006e 0x1d7428384ff06de 0x2438d8691012e) (w 0xca415b84de801f 0x138c193835f09be 0x3c1af80090e0e 0x98c01381f88013)) (q (w 0x1ef4484832905d6 0xd0c1a287070e92 0xf5c1af800901ae 0x11405e400f86be) (w 0x243838143028e 0xbe40174027801e 0x10c0f785670d86 0x1ea441e803b00d2))))))) (q (q (q (q (q (q (w 0x3142bc880d007a 0x1d2401380d3019a 0x3c00480970e0e 0xc7a004c4ff000e) (w 0x2032007c1f703d6 0x13fc00b80010e92 0x9e28380090e6e 0x10ec26e81ef063d)) (q (w 0x9e236802706c6 0x5c00080d109a9 0x141c004873709fe 0x7e40bd800e805f) (w 0x1cdc27f80170002 0x137c01785070012 0x9a007c4df03de 0x5c000800f0376))) (q (q (w 0x141c004873709fe 0x3c27f8006801f 0x3c0df875c801f 0x141c27f80170002) (w 0x10ea004c0090e6e 0x201434e400f8712 0xb8c031402780ca 0xce16a8056805f)) (q (w 0x9a01bc50d0d25 0x9bc292402780b6 0x8201dc2c90596 0xf63a2870303da) (w 0x1c6428d8281004d 0x1dd2021c62f0eae 0x11e049804583de 0x14639380ff0dcd)))) (q (q (q (w 0x21c07887d700c1 0x2625f800880af 0x1da032c2790875 0x209c101405980b2) (w 0x1a3a034c1d9046a 0x1de3468681016e 0x4bc313804100b1 0x1e606f86ec80b3)) (q (w 0x1fe2818069000d 0x12043c0b30135 0xa9c0e581930306 0x140c2758213000e) (w 0x21c097804b0442 0x135a002c07f03ea 0x1b640fa80a1101e 0x14095802b0dc2))) (q (q (w 0x1a03fc087025e 0x12c0958503008a 0xac03f817b09c2 0x21c09780050256) (w 0x7ac0bd84e080ff 0x1c3c281f903ee 0x12c03f80050256 0xac2818087025e)) (q (w 0x1c0c18046800b 0x12c4026404790d6 0x127c0fa8775036e 0x209c26081bb008e) (w 0x8b41664047800e 0x63c10f404b8456 0x1fe0118007104e 0x137420683590f39))))) (q (q (q (q (w 0x7bc025882709be 0x1fc0b78187000e 0x8c472404b8046 0x3440b6407f92b6) (w 0x1ac011808901be 0x87a025c04b00fe 0x1fc025806b8382 0x12e00388270046)) (q (w 0x13040e0849f10d5 0x21e003807f83ea 0x71c435819702d5 0x1c02581f5010e) (w 0x13040c7887a8097 0x1c0fb81f903ce 0x24ac3e6404b8096 0x79c43d408785e6))) (q (q (w 0x184a044c4c10382 0xd7c44d409189ce 0x12c38781c7012b 0x140238001002e) (w 0x7bc4844097800e 0x25c0e085650133 0x400b804b0e1e 0x60028007008e)) (q (w 0xdb41a7840d010d 0x6f43d7806b0036 0x7d40fb8023104e 0x224000803100a6) (w 0xf200dc0010042 0xc4287870305d6 0x14c44d821b06d2 0x840b8816f0002)))) (q (q (q (w 0x8400040238002 0x71c022880e8063 0xc4011801b0fbe 0x7d413c83e68037) (w 0x8e0ea84850fe2 0x6000850f0035 0x13040fa880f10f5 0xc628681288037)) (q (w 0x1a01ec01b101e 0x3200dc03d0036 0x11ea006c15b104e 0xebc3e682af081a) (w 0x87c01682190ace 0xf5401d801f11ca 0xbc403787c71256 0x1e40068007100e))) (q (q (w 0x34003880705e2 0x40e180010036 0x70c0ad8564801b 0x6fc00680010032) (w 0x5d401440018002 0x1a40fa400d8002 0x6e0ba80008033 0x70c00fc50d0495)) (q (w 0x6c0068001000e 0x3628b802e8003 0x1fa00dc5170065 0xac02b402d82ea) (w 0xe40968130805f 0x13c400380210386 0x1243a6870b048e 0xe41d183a50742)))))) (q (q (q (q (q (w 0x13b40038021037e 0x1d3438580c88067 0xe400380210066 0x1caa019c0070a1a) (w 0x143431940398a1a 0xf60e280208077 0x4042805d0075 0x860038021007a)) (q (w 0x19ca01dc50d0dd5 0xe601c80f70a1a 0x5dc01ec52b00c1 0x8440781f70172) (w 0xc40f38503010a 0x70c00f803b0072 0xda00fc033000e 0x7e003801f0166))) (q (q (w 0x7c10c8031000d 0x1714003c0290386 0x14c04c821a803f 0x86003812302ea) (w 0x14a014c50f0cdd 0x86400f8007012a 0x7a010c0210052 0x1c04a80070132)) (q (w 0x105c229810c8053 0xe9c313401d803a 0x243424f81dc8063 0xce0c780070982) (w 0x7d40fc80d9009d 0x1c400b86f30066 0x189a019c0290042 0x139c3998013005a)))) (q (q (q (w 0xbc33382190c26 0x1b7c05c868500ce 0x640fc84030392 0x1cd4003800103ea) (w 0x8403880170de6 0x74c00840138052 0x4600384c105ce 0x52c333821900d5)) (q (w 0x56400384c105ce 0x334324868500b2 0x440fb80b9017e 0x5dc0bf81850fb2) (w 0x1c400b80330026 0x4601480210002 0x13c21280250039 0x22f408e80190fc6))) (q (q (w 0x1372009c0070306 0xfc0f5801500ca 0x7d400880130126 0x133200ac0070032) (w 0x5401184c105ce 0x7600380110026 0x8c00e855b0b8d 0x7d40fc80a1002a)) (q (w 0x560088013000e 0x7a00ec45900f5 0x540bd80070046 0x72a011c0110026) (w 0x4c2b9802303de 0x460088015000e 0x7e4055826d0ae5 0x415980d703ee))))) (q (q (q (q (w 0x4e0088003000e 0x1d405c800f0371 0x1c049800902de 0x3fc013400f8042) (w 0xac159871f0cba 0x3c273873309d2 0x514342805b0056 0x1cd431386df0e62)) (q (w 0x4c00082b30052 0x7410c866a802b 0x1c2748093001e 0xac00a82b30a36) (w 0x3a00ec00100b6 0x743a7802389d2 0x13b4000805b0056 0x1c8c05c8034803b))) (q (q (w 0x4159800f00be 0xac008800b0006 0x415980150a36 0xd2404680aa804b) (w 0x1694047801b0172 0xacc2c785870f4a 0x1e12013c0070002 0xacc0fb80ab04da)) (q (w 0x4400180070002 0x138c20c80b6805f 0x6c00683490fda 0x15043b685290b4a) (w 0x139c01780b900aa 0x1c4003801d004a 0xa40108015002e 0x36000805b0056)))) (q (q (q (w 0x1c9c02884e70085 0xac00a82b3004a 0x8c006800100b6 0x402d800d0ea2) (w 0x10641ce400d8056 0x6e003808100fa 0x6c00ec4e90011 0x4159851b0c5a)) (q (w 0x18ac3178021002a 0x2e4017402389da 0x340118625006a 0x1c400082b30a36) (w 0xa40108015002e 0x10040a4400d8056 0x14a427380770d1a 0x16942d580090b0e))) (q (q (w 0x16f434180630106 0x2601080010566 0x16fa00ec01d0d15 0x1a2c004801d0036) (w 0x84015800d0d1e 0xacc00a851b0026 0xa0436e40098002 0x139c27484650dca)) (q (w 0x44001800f004e 0x16c37186e7002a 0x2433d80010c3e 0x1c0ba80050026) (w 0x260ba8006800b 0x12006c1ef0099 0xb4003400f837a 0x1400788e5002b))))))))) (q (q (q (q (w 0x32002c0110006 0xb9c2b988e5036e 0x102006c0030982 0x7c44d801306ce) (w 0x5d4006802d101e 0x440148007000a 0x20cc048808a800b 0x1c00c80010566)) (q (w 0x1c400b80150e6a 0xb9c40680290042 0x3600280070982 0x92441983e104d5) (w 0x106403984dd09c6 0x1742ab809f0b1a 0x189c0a2808b0062 0x40bb80070566))) (q (q (w 0x5c36f802b0e6a 0x14006818300e2 0xf2007c0290042 0x4e015806701e2) (w 0x2e4009806d0d09 0x5fc21586670d92 0xb9c008800b0006 0x5c36f800f0982)) (q (w 0x140c180710042 0x4014800d02ee 0x5fc215821b000e 0xb9c008800b0006) (w 0x1400680070982 0x56c00f40018012 0x80070386 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h62 h80 h91 h92 h96 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s1313607 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1447,Z2602,Z3877⟩,⟨Z347,Z1866,Z2915,Z3969⟩,⟨Z637,Z2060,(R u63 Z3235 63),Z4095⟩,⟨(R u91 Z960 91),Z2307,Z3651,(R u91 Z960 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u63 Z1573 63),Z2655,Z3905⟩,⟨(R u65 Z446 65),(R u34 Z1922 34),Z2965,Z3998⟩,⟨Z670,(R u34 Z2126 34),Z3323,Z4126⟩,⟨Z1065,Z2356,Z3741,Z1065⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1739 98),Z2700,Z3926⟩,⟨(R u107 Z542 107),Z1985,Z3071,Z4021⟩,⟨(R (R Z771 u80 80) u95 95),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3464,Z4144⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2446,Z3799,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨Z315,(R u107 Z1792 107),(R u62 Z2762 62),Z3948⟩,⟨Z588,Z2029,(R (R Z3121 u92 92) u123 123),Z4058⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2256 107),Z3561,Z4165⟩,⟨(R u18 Z1290 18),Z2525,Z3835,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1470 u30 30) u61 61),(R Z2620 u55 55),Z3881⟩,⟨(R u88 Z389 88),Z1880,Z2928,Z3974⟩,⟨Z646,Z2083,(R u63 Z3246 63),Z4099⟩,⟨(R u18 Z974 18),(R u125 Z2312 125),Z3682,(R u18 Z974 18)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1669 1) 34),Z2670,Z3911⟩,⟨(R u65 Z452 65),(R u98 Z1937 98),(R u62 Z2977 62),Z4005⟩,⟨(R u94 Z703 94),(R u98 Z2151 98),Z3335,Z4130⟩,⟨Z1141,Z2364,Z3760,Z1141⟩⟩,⟨⟨(R u65 Z237 65),Z1746,(R (R Z2722 u55 55) u61 61),Z3931⟩,⟨(R u107 Z547 107),(R (R Z2008 u111 111) u119 119),Z3079,Z4026⟩,⟨(R (R Z776 u95 95) u111 111),Z2223,Z3491,Z4148⟩,⟨Z1235,Z2459,Z3806,Z1235⟩⟩,⟨⟨Z328,(R u34 Z1810 34),Z2782,Z3954⟩,⟨(R Z615 u92 92),Z2041,(R u127 (R u125 Z3162 125) 127),Z4062⟩,⟨(R u82 (R u65 Z866 65) 82),Z2261,Z3594,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1322 82),Z2541,Z3849,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u125 Z1492 125),(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨(R u1 Z420 1),Z1888,(R u125 Z2943 125),Z3978⟩,⟨Z653,(R u107 Z2093 107),(R u63 (R u62 Z3267 62) 63),Z4106⟩,⟨(R u82 Z999 82),Z2329,Z3697,(R u82 Z999 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u98 (R u65 Z1695 65) 98),Z2681,Z3915⟩,⟨Z478,Z1955,Z2995,Z4009⟩,⟨Z726,(R u98 Z2158 98),Z3395,Z4135⟩,⟨(R Z1155 u55 55),(R u63 Z2385 63),Z3764,(R Z1155 u55 55)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R Z1770 u43 43),(R u125 Z2743 125),Z3935⟩,⟨(R u107 (R u91 Z554 91) 107),Z2013,Z3092,Z4030⟩,⟨Z782,Z2241,Z3536,Z4154⟩,⟨(R u91 Z1262 91),(R (R Z2482 u111 111) u128 128),Z3826,(R u91 Z1262 91)⟩⟩,⟨⟨Z335,(R u98 Z1828 98),(R Z2880 u55 55),Z3958⟩,⟨Z621,Z2045,(R u127 (R u125 Z3166 125) 127),Z4085⟩,⟨(R u82 Z909 82),Z2269,Z3620,(R u82 Z909 82)⟩,⟨(R u91 Z1381 91),(R u34 (R u18 Z2561 18) 34),Z3861,(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u94 Z1538 94) 96),Z2647,Z3897⟩,⟨(R u65 Z434 65),Z1903,(R u125 Z2955 125),Z3985⟩,⟨Z659,(R u107 Z2106 107),Z3317,Z4110⟩,⟨Z1025,(R u62 Z2339 62),Z3733,Z1025⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1731 98),Z2695,Z3920⟩,⟨Z512,(R Z1979 u55 55),(R Z3017 u126 126),Z4013⟩,⟨Z748,(R u107 Z2198 107),Z3456,Z4139⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2398 63),Z3787,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R u107 Z1781 107),(R u62 Z2755 62),Z3940⟩,⟨(R u107 (R u91 Z558 91) 107),Z2021,Z3111,Z4052⟩,⟨Z790,(R u107 Z2252 107),Z3543,Z4159⟩,⟨(R u91 Z1274 91),Z2488,Z3830,(R u91 Z1274 91)⟩⟩,⟨⟨Z342,(R u98 Z1839 98),(R u88 Z2904 88),Z3963⟩,⟨Z630,Z2052,(R u62 (R (R Z3199 u30 30) u61 61) 62),Z4091⟩,⟨Z924,(R Z2297 u61 61),Z3637,Z924⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3873,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1461,(R Z2615 u55 55),Z3878⟩,⟨Z349,Z1874,Z2916,Z3971⟩,⟨Z638,Z2063,(R u63 Z3236 63),Z4096⟩,⟨(R u91 Z961 91),(R u125 Z2308 125),Z3661,(R u91 Z961 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1663 1) 34),Z2656,Z3906⟩,⟨(R u65 Z447 65),(R u34 Z1924 34),(R u62 Z2966 62),Z3999⟩,⟨Z671,(R u34 Z2137 34),Z3325,Z4127⟩,⟨(R Z1074 u86 86),Z2357,Z3756,(R Z1074 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1740 98),Z2706,Z3927⟩,⟨Z543,Z1997,Z3073,Z4022⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3465,Z4145⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2450,Z3801,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨Z317,Z1795,(R u62 Z2767 62),Z3949⟩,⟨Z590,Z2031,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4059⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2257 107),Z3589,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1297 18),Z2537,Z3837,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1471 u30 30) u61 61),Z2624,Z3882⟩,⟨(R Z401 u80 80),Z1881,(R Z2933 u61 61),Z3975⟩,⟨Z647,(R Z2086 u43 43),(R u63 (R (R Z3247 u55 55) u61 61) 63),Z4100⟩,⟨(R u18 Z985 18),(R u125 Z2319 125),Z3684,(R u18 Z985 18)⟩⟩,⟨⟨Z159,(R u98 (R u65 Z1689 65) 98),Z2673,Z3912⟩,⟨Z459,(R u98 Z1942 98),(R u62 Z2978 62),Z4006⟩,⟨(R u94 Z716 94),(R u98 Z2152 98),Z3337,Z4131⟩,⟨(R (R Z1151 u24 24) u55 55),Z2368,Z3761,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1752,(R (R Z2724 u55 55) u61 61),Z3932⟩,⟨(R u107 (R u91 Z548 91) 107),(R (R Z2009 u111 111) u119 119),Z3080,Z4027⟩,⟨Z778,Z2235,Z3495,Z4149⟩,⟨Z1242,Z2460,Z3809,Z1242⟩⟩,⟨⟨Z330,(R u34 Z1811 34),(R (R Z2804 u86 86) u126 126),Z3955⟩,⟨(R (R Z616 u80 80) u92 92),Z2042,(R u127 (R u125 Z3163 125) 127),Z4063⟩,⟨(R u18 (R Z900 u2 2) 18),Z2265,Z3595,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3854,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u94 Z1527 94) 96),(R Z2644 u123 123),Z3886⟩,⟨(R u1 Z423 1),Z1892,(R u125 Z2944 125),Z3979⟩,⟨Z656,(R u107 Z2094 107),(R u63 Z3269 63),Z4107⟩,⟨(R u82 Z1000 82),(R u62 Z2332 62),Z3703,(R u82 Z1000 82)⟩⟩,⟨⟨Z194,(R u34 Z1720 34),Z2682,Z3916⟩,⟨Z498,Z1958,Z3001,Z4010⟩,⟨Z735,(R u98 Z2160 98),Z3439,Z4136⟩,⟨(R u88 Z1156 88),(R u63 Z2390 63),Z3773,(R u88 Z1156 88)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u107 Z1777 107),(R u125 Z2744 125),Z3936⟩,⟨(R u91 Z555 91),Z2016,Z3093,Z4031⟩,⟨Z784,Z2242,Z3538,Z4155⟩,⟨(R u91 Z1264 91),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3827,(R u91 Z1264 91)⟩⟩,⟨⟨Z336,(R u98 Z1829 98),(R (R Z2881 u24 24) u55 55),Z3959⟩,⟨Z622,Z2046,(R (R u125 Z3175 125) u126 126),Z4086⟩,⟨(R u82 Z914 82),Z2275,Z3632,(R u82 Z914 82)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R u98 (R u82 Z2577 82) 98),Z3862,(R (R (R u91 Z1388 91) u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u94 (R Z1551 u86 86) 94) u126 126),Z2652,Z3899⟩,⟨(R u65 Z437 65),Z1905,(R u125 Z2956 125),Z3986⟩,⟨Z660,Z2115,Z3318,Z4111⟩,⟨Z1032,(R u62 Z2341 62),Z3735,Z1032⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1735 98),Z2696,Z3921⟩,⟨Z513,(R Z1982 u55 55),(R u63 Z3019 63),Z4014⟩,⟨Z749,(R u107 Z2200 107),Z3458,Z4141⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u63 Z2402 63),Z3789,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨Z309,(R u107 Z1789 107),Z2756,Z3942⟩,⟨Z565,Z2025,(R (R Z3118 u123 123) u128 128),Z4053⟩,⟨Z792,(R u107 Z2253 107),Z3553,Z4160⟩,⟨(R u91 Z1277 91),Z2499,Z3831,(R u91 Z1277 91)⟩⟩,⟨⟨Z344,(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z3965⟩,⟨Z631,Z2054,(R u62 (R (R Z3200 u30 30) u61 61) 62),Z4092⟩,⟨(R u91 Z948 91),(R Z2299 u61 61),Z3639,(R u91 Z948 91)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2594,Z3874,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1464,(R Z2616 u55 55),Z3879⟩,⟨(R Z378 u24 24),Z1875,Z2920,Z3972⟩,⟨Z643,Z2064,(R u63 Z3242 63),Z4097⟩,⟨(R u91 Z963 91),Z2309,Z3665,(R u91 Z963 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1666 1) 34),Z2664,Z3908⟩,⟨(R u65 Z449 65),(R u98 Z1932 98),(R u62 Z2971 62),Z4000⟩,⟨(R Z694 u30 30),(R u98 Z2145 98),Z3327,Z4128⟩,⟨Z1129,Z2359,Z3758,Z1129⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1742 98),Z2710,Z3928⟩,⟨(R u91 Z544 91),(R (R Z2005 u111 111) u119 119),Z3074,Z4024⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3467,Z4146⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2456,Z3803,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨Z319,(R u34 Z1801 34),(R u62 Z2768 62),Z3951⟩,⟨(R (R Z612 u80 80) u92 92),Z2039,(R (R Z3123 u92 92) u128 128),Z4060⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2258 107),Z3591,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1308 18),Z2538,Z3839,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1473 u61 61),Z2630,Z3883⟩,⟨(R u1 Z408 1),Z1882,(R Z2934 u61 61),Z3976⟩,⟨Z648,(R Z2088 u43 43),(R u63 (R u62 Z3265 62) 63),Z4104⟩,⟨(R Z995 u24 24),(R u125 Z2321 125),Z3686,(R Z995 u24 24)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 (R u65 Z1692 65) 98),Z2678,Z3913⟩,⟨Z460,(R u98 Z1944 98),Z2989,Z4007⟩,⟨(R Z719 u80 80),(R u98 Z2154 98),Z3339,Z4133⟩,⟨(R (R Z1153 u24 24) u55 55),Z2370,Z3762,(R (R Z1153 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1765,(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨(R u91 Z550 91),(R (R Z2010 u111 111) u119 119),Z3085,Z4028⟩,⟨Z779,Z2236,Z3496,Z4150⟩,⟨Z1254,Z2461,Z3814,Z1254⟩⟩,⟨⟨Z331,(R u98 Z1826 98),Z2859,Z3956⟩,⟨(R (R Z617 u80 80) u92 92),Z2043,(R u127 (R u125 Z3164 125) 127),Z4080⟩,⟨(R u82 Z903 82),Z2266,Z3596,(R u82 Z903 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R u34 (R u18 Z2557 18) 34),Z3858,(R u94 (R u82 Z1331 82) 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 (R u94 Z1529 94) 96),(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R u1 Z424 1),Z1893,(R u125 Z2945 125),Z3981⟩,⟨Z657,(R u107 Z2102 107),(R u63 Z3270 63),Z4108⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2333,Z3704,(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨(R u1 Z195 1),(R u34 (R Z1729 u2 2) 34),Z2690,Z3918⟩,⟨(R Z509 u66 66),Z1959,Z3007,Z4011⟩,⟨Z745,(R u98 Z2161 98),Z3445,Z4137⟩,⟨(R u88 Z1158 88),(R u63 Z2392 63),Z3784,(R u88 Z1158 88)⟩⟩,⟨⟨Z300,Z1778,(R Z2749 u119 119),Z3937⟩,⟨(R u107 Z556 107),Z2019,Z3094,Z4032⟩,⟨Z786,Z2243,Z3540,Z4156⟩,⟨(R u91 Z1265 91),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3828,(R u91 Z1265 91)⟩⟩,⟨⟨Z340,(R u98 Z1836 98),(R (R Z2883 u24 24) u55 55),Z3961⟩,⟨Z625,Z2047,(R u62 Z3194 62),Z4088⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2276,Z3633,(R (R u82 (R Z916 u66 66) 82) u86 86)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3866,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1568 63),Z2653,Z3900⟩,⟨(R u65 Z440 65),(R u34 Z1906 34),(R u125 Z2957 125),Z3992⟩,⟨Z663,Z2117,Z3319,Z4112⟩,⟨Z1038,(R u62 Z2343 62),Z3738,Z1038⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1736 98),Z2697,Z3922⟩,⟨Z517,(R Z1983 u55 55),(R u63 Z3023 63),Z4018⟩,⟨Z750,(R u107 Z2205 107),Z3460,Z4142⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2435,Z3792,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨Z310,(R u107 Z1790 107),Z2757,Z3943⟩,⟨Z567,Z2027,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4055⟩,⟨Z795,(R u107 Z2254 107),Z3559,Z4162⟩,⟨Z1286,Z2511,Z3832,Z1286⟩⟩,⟨⟨Z345,Z1850,Z2912,Z3967⟩,⟨Z632,Z2055,(R u62 (R (R Z3201 u30 30) u61 61) 62),Z4093⟩,⟨(R u91 Z951 91),(R Z2300 u61 61),Z3641,(R u91 Z951 91)⟩,⟨Z1410,Z2596,Z3875,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1469 u30 30) u61 61),(R Z2619 u55 55),Z3880⟩,⟨(R u88 Z385 88),Z1877,Z2922,Z3973⟩,⟨Z645,Z2070,(R u63 Z3243 63),Z4098⟩,⟨Z966,(R u125 Z2310 125),Z3680,Z966⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1668 1) 34),Z2665,Z3909⟩,⟨(R u65 Z450 65),(R u98 Z1936 98),(R u62 Z2972 62),Z4002⟩,⟨(R Z695 u30 30),(R u98 Z2148 98),Z3328,Z4129⟩,⟨Z1140,Z2362,Z3759,Z1140⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R Z1745 u66 66) 98),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨(R u107 Z545 107),(R Z2006 u111 111),Z3075,Z4025⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3488,Z4147⟩,⟨(R u88 (R Z1231 u86 86) 88),Z2458,Z3805,(R u88 (R Z1231 u86 86) 88)⟩⟩,⟨⟨Z320,(R u34 Z1802 34),Z2776,Z3952⟩,⟨(R (R Z614 u80 80) u92 92),Z2040,(R u127 (R u125 Z3161 125) 127),Z4061⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2259 107),Z3593,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2539,Z3841,(R u94 (R u82 Z1319 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u125 (R u94 Z1480 94) 125),(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨(R u1 Z414 1),Z1887,(R Z2938 u61 61),Z3977⟩,⟨Z651,(R u107 Z2091 107),(R u63 (R u62 Z3266 62) 63),Z4105⟩,⟨(R u88 (R u82 Z997 82) 88),(R Z2324 u111 111),Z3688,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 (R u65 Z1694 65) 98),Z2679,Z3914⟩,⟨Z472,(R u98 Z1948 98),Z2994,Z4008⟩,⟨Z724,(R u98 Z2157 98),Z3341,Z4134⟩,⟨(R (R Z1154 u24 24) u55 55),(R Z2380 u126 126),Z3763,(R (R Z1154 u24 24) u55 55)⟩⟩,⟨⟨Z247,(R Z1768 u43 43),(R u125 Z2734 125),Z3934⟩,⟨(R u107 Z551 107),Z2011,Z3086,Z4029⟩,⟨Z781,Z2240,Z3508,Z4153⟩,⟨(R Z1259 u27 27),Z2472,Z3823,(R Z1259 u27 27)⟩⟩,⟨⟨Z333,(R u98 Z1827 98),Z2871,Z3957⟩,⟨Z618,Z2044,(R u127 (R u125 Z3165 125) 127),Z4084⟩,⟨(R u82 Z907 82),Z2268,Z3613,(R u82 Z907 82)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R u34 (R u18 Z2560 18) 34),Z3860,(R u94 (R u82 Z1332 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u94 Z1532 94),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u1 Z426 1),Z1894,Z2948,Z3982⟩,⟨Z658,(R u107 Z2103 107),(R u63 Z3272 63),Z4109⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u62 Z2335 62),Z3706,(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1730 98),Z2691,Z3919⟩,⟨(R Z510 u66 66),Z1971,(R Z3016 u126 126),Z4012⟩,⟨Z747,Z2166,Z3452,Z4138⟩,⟨(R u88 Z1161 88),(R u63 Z2396 63),Z3786,(R u88 Z1161 88)⟩⟩,⟨⟨Z305,(R u107 Z1780 107),Z2753,Z3938⟩,⟨(R u107 (R u91 Z557 91) 107),Z2020,Z3096,Z4051⟩,⟨Z788,(R u107 Z2250 107),Z3542,Z4158⟩,⟨(R u91 Z1273 91),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3829,(R u91 Z1273 91)⟩⟩,⟨⟨Z341,(R u98 Z1837 98),(R (R Z2884 u24 24) u55 55),Z3962⟩,⟨Z628,Z2051,(R u62 (R Z3198 u61 61) 62),Z4090⟩,⟨Z917,Z2294,Z3635,Z917⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3868,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z1569 63),Z2654,Z3902⟩,⟨(R u65 Z443 65),(R u34 Z1918 34),(R Z2962 u123 123),Z3994⟩,⟨Z669,(R u34 Z2119 34),Z3321,Z4124⟩,⟨Z1043,(R u62 Z2345 62),Z3739,Z1043⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1737 98),Z2699,Z3924⟩,⟨(R u91 Z541 91),(R Z1984 u55 55),(R u63 Z3029 63),Z4020⟩,⟨Z761,(R u107 Z2211 107),Z3462,Z4143⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2440,Z3794,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨Z314,Z1791,(R u62 Z2761 62),Z3945⟩,⟨Z573,Z2028,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4056⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2255 107),Z3560,Z4163⟩,⟨Z1288,Z2512,Z3833,Z1288⟩⟩,⟨⟨Z346,Z1852,Z2914,Z3968⟩,⟨Z634,Z2057,(R u63 Z3233 63),Z4094⟩,⟨(R u91 Z952 91),(R Z2302 u61 61),Z3644,(R u91 Z952 91)⟩,⟨Z1414,Z2597,Z3876,Z1414⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
