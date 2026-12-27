import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2575442 : Store4 := (node (node (node (node (node (lf 155659) (lf 1417379) (lf 8781650092016033906830) (lf 3440927)) (node (lf 25840603766799) (lf 97318524510375) (lf 15101272277) (lf 3482023)) (node (lf 87421443301511) (lf 100617327796375) (lf 1612345848116068390) (lf 10940039198)) (node (lf 1288047087694594070) (lf 1728707) (lf 7852679219) (lf 123158187999296))) (node (node (lf 10134560903) (lf 127005338427527) (lf 132506252353741) (lf 3522863)) (node (lf 96217938911367) (lf 132503030849709) (lf 51133398212635) (lf 10939924496)) (node (lf 101715631349911) (lf 106115288719541) (lf 132506789404841) (lf 12483584058)) (node (lf 53328528793625) (lf 13893165191) (lf 1693419988130267224) (lf 1597564))) (node (node (lf 110512261111943) (lf 15637881001) (lf 1089987672217763986) (lf 3260741)) (node (lf 6493974569610265067656) (lf 1466419) (lf 121510263619740) (lf 85772107743256)) (node (lf 17044376608779) (lf 7084382990303170461848) (lf 1071986469458493610) (lf 13087653934)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 942187) (lf 1015898))) (node (node (lf 11476787339) (lf 1417261) (lf 14967054487) (lf 3490145)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 1013431976714764448) (lf 10469269532)) (node (lf 837756402579759242) (lf 1581121) (lf 16040943847) (lf 136351656640566)) (node (lf 123708011454617) (lf 15906611405) (lf 3227907) (lf 15704490090)))) (node (node (node (lf 1335431) (lf 1482925) (lf 62128917192783) (lf 3178789)) (node (lf 43433863667727) (lf 1071953480082866318) (lf 16711950553) (lf 3375481)) (node (lf 12282175639) (lf 100617260679318) (lf 128108608413863) (lf 13087522846)) (node (lf 122606352326811) (lf 1679555) (lf 133605898215603) (lf 136352327729216))) (node (node (lf 11208351879) (lf 8486285992611741450374) (lf 123709085524113) (lf 3506487)) (node (lf 7600842263877932630150) (lf 106114751783057) (lf 1810525) (lf 105562780467216)) (node (lf 101715094446217) (lf 106115288719513) (lf 136905372803241) (lf 13825064995)) (node (lf 18143888220177) (lf 5973286983) (lf 136905641238745) (lf 126457662455886))) (node (node (lf 900812294115631238) (lf 90068884532266470469812234) (lf 14832804051) (lf 3342663)) (node (lf 7674638256168252850312) (lf 102816485367955) (lf 1827023) (lf 102264782405656)) (node (lf 50029859659787) (lf 1531963) (lf 68727060930667) (lf 136351119769646)) (node (lf 123705863954585) (lf 113813212455051) (lf 876603) (lf 133055940280416))) (node (node (lf 13624500363) (lf 11879686315) (lf 14966907031) (lf 3309923)) (node (lf 954862087250813074) (lf 12148170901) (lf 1859683) (lf 105563585773596)) (node (lf 88521223397525) (lf 1441187618644951072) (lf 16040911023) (lf 113262180548666)) (node (lf 8265006124671624773776) (lf 44535523139655) (lf 3350935) (lf 136355683172466)))) (node (node (node (lf 1597579) (lf 100617059377319) (lf 62128917192721) (lf 3326245)) (node (lf 87420906365063) (lf 35737416622125) (lf 16711884953) (lf 3187075)) (node (lf 100615985488007) (lf 35737953558569) (lf 1044962122311188646) (lf 126454441230366)) (node (lf 999886538786652302) (lf 1745101) (lf 133605831098546) (lf 737347))) (node (node (lf 13356032135) (lf 3825541159) (lf 8265082710607389065360) (lf 3375425)) (node (lf 1187857) (lf 132503030833297) (lf 53332555767837) (lf 9664413712)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 1080992019110232232) (lf 15033720928)) (node (lf 53328528777233) (lf 14564270279) (lf 136905574121688) (lf 13825441870))) (node (node (lf 2885902347) (lf 129205167038635) (lf 16443449557) (lf 3539279)) (node (lf 10403094675) (lf 133603213631667) (lf 53332555800657) (lf 10201284632)) (node (lf 87421711769739) (lf 12550815898) (lf 130307900154029) (lf 12214362166)) (node (lf 88521223381137) (lf 6241755211) (lf 8389501021) (lf 1015909))) (node (node (lf 95118293049483) (lf 15906250925) (lf 118761350283414) (lf 3506535)) (node (lf 30238650343447) (lf 31339772698647) (lf 1089997568896155810) (lf 10469720092)) (node (lf 720662262378037388) (lf 12953518240) (lf 1657386792527921200) (lf 128655343566906)) (node (lf 417827) (lf 1504245711217672206) (lf 3547567) (lf 417827)))) (node (node (node (lf 4764803079) (lf 127005875314855) (lf 123709085573321) (lf 3359023)) (node (lf 113810124972175) (lf 62125695688721) (lf 136904298930377) (lf 83572547584016)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 66528037642343) (lf 10604216350)) (node (lf 35736342749213) (lf 13893181639) (lf 134706416484532) (lf 16107044931))) (node (node (lf 92918464454791) (lf 12416589993) (lf 1728595) (lf 3522881)) (node (lf 97316510998665) (lf 132504104607889) (lf 123709890863261) (lf 128652524994576)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 130307900334251) (lf 16644333688)) (node (lf 53330676293657) (lf 15638077641) (lf 1024115) (lf 15704342618))) (node (node (lf 10403029131) (lf 129204361715851) (lf 14967054547) (lf 3318163)) (node (lf 14161207443) (lf 8929043885775664726162) (lf 1585320401054597152) (lf 131951596797976)) (node (lf 102815008776339) (lf 68723839311925) (lf 16175194347) (lf 123157516910646)) (node (lf 123705863938193) (lf 13758980237) (lf 1949918) (lf 15436054630))) (node (node (lf 112711552966797) (lf 1360113478899417126) (lf 66526963769429) (lf 3285391)) (node (lf 10256632912558071889926) (lf 1396146674501730326) (lf 893029) (lf 131951865233436)) (node (lf 990878240020267148) (lf 614467) (lf 1085498367919587504) (lf 12483264570)) (node (lf 1466531) (lf 8191291231262545068174) (lf 3211543) (lf 1466531))))) (node (node (node (node (lf 9518817198302440800262) (lf 1482915) (lf 1712209) (lf 3473695)) (node (lf 43432789811215) (lf 131403384971431) (lf 16711885013) (lf 3506545)) (node (lf 100615985504407) (lf 101167352135846) (lf 1612345298024710182) (lf 100066161770526)) (node (lf 1288047087694594062) (lf 1859779) (lf 134706483716307) (lf 12885729344))) (node (node (lf 11208302727) (lf 127005875298439) (lf 123709085556881) (lf 3277107)) (node (lf 113810124955783) (lf 106114751783081) (lf 6241869851) (lf 95667175669776)) (node (lf 101715094462601) (lf 101717107974297) (lf 136904835915977) (lf 12885426211)) (node (lf 35736342749201) (lf 15503777927) (lf 1693419988130267192) (lf 13825163342))) (node (node (lf 110511187435657) (lf 15637749897) (lf 1744981) (lf 3293509)) (node (lf 7674566190327676371080) (lf 92487031319405306755432466) (lf 1843423) (lf 86871619387416)) (node (lf 32437673631771) (lf 9150449853405433594024) (lf 1062978719843958954) (lf 11677679662)) (node (lf 123705863954589) (lf 1663051) (lf 942171) (lf 126458870415456))) (node (node (lf 13624270987) (lf 3288703019) (lf 14564253847) (lf 3514795)) (node (lf 86321931657363) (lf 4094107701) (lf 1013431976714698912) (lf 10940022812)) (node (lf 837755303000948874) (lf 35738222010417) (lf 16040943823) (lf 12214829110)) (node (lf 123708011454609) (lf 14832738445) (lf 3285391) (lf 133057014022256)))) (node (node (node (lf 1597575) (lf 98967590600866) (lf 53331750412305) (lf 3227941)) (node (lf 87420906365067) (lf 1071953480082833550) (lf 15101272217) (lf 3424633)) (node (lf 100615985488019) (lf 1515577) (lf 131407143526567) (lf 113260301500446)) (node (lf 999887088878043286) (lf 1745091) (lf 134156727894226) (lf 12885917760))) (node (node (lf 13355835527) (lf 8486322021408760414342) (lf 132505178546321) (lf 3522871)) (node (lf 7600842271574581174410) (lf 132504104607919) (lf 68725987057755) (lf 9664225296)) (node (lf 119309428007061) (lf 136902151184567) (lf 132506789159081) (lf 13825761358)) (node (lf 35736342732825) (lf 7047028807) (lf 136905641238713) (lf 128656685744206))) (node (node (lf 900812294652502150) (lf 102816082665643) (lf 16443416787) (lf 3359055)) (node (lf 7674638256168252833928) (lf 133603213615283) (lf 1826975) (lf 105563317338136)) (node (lf 50031738740763) (lf 102816351084699) (lf 68727060930605) (lf 11677958190)) (node (lf 106113677910161) (lf 129206375243915) (lf 745531) (lf 136354475212896))) (node (node (lf 7453250302387237781643) (lf 11611234445) (lf 122060287918278) (lf 3342691)) (node (lf 954862087519248530) (lf 16443154611) (lf 106994141370980030466244642) (lf 10469531676)) (node (lf 121506840682651) (lf 106115288670369) (lf 16040714415) (lf 12482986042)) (node (lf 8265006124671624741008) (lf 1504246261309063238) (lf 3449251) (lf 16241361010)))) (node (node (node (lf 1335443) (lf 96218610196615) (lf 123709085573325) (lf 3162411)) (node (lf 96216999387271) (lf 35737416622121) (lf 136904298930389) (lf 3219847)) (node (lf 10671546503) (lf 35737953558553) (lf 1071984270166769830) (lf 128653464518686)) (node (lf 1318945) (lf 116561924391106) (lf 2007157) (lf 1597530))) (node (node (lf 7305658333200028598407) (lf 11879653543) (lf 8855378520966094717072) (lf 3440961)) (node (lf 82209907429036952849072136) (lf 106114751733905) (lf 53332555702301) (lf 123154966773776)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 1117020816129196200) (lf 15436374118)) (node (lf 53330676293661) (lf 15638012103) (lf 136905574121656) (lf 15033172058))) (node (node (lf 5033385995) (lf 129204227498123) (lf 16443482325) (lf 3277145)) (node (lf 12013707411) (lf 133602945163411) (lf 1585320401323098192) (lf 123155503644696)) (node (lf 102815008792731) (lf 12550750362) (lf 132507057627309) (lf 13087719478)) (node (lf 106113677893785) (lf 14027432139) (lf 8389500989) (lf 128658296356966))) (node (node (lf 112710479093899) (lf 15906218125) (lf 122060287819926) (lf 3539303)) (node (lf 30238247673863) (lf 11437233557518980268054) (lf 1089999767919411362) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 12953452704) (lf 1657386792527724592) (lf 131953878499386)) (node (lf 811043) (lf 131405666967751) (lf 3383707) (lf 811043)))) (node (node (node (lf 2617434119) (lf 127004935774343) (lf 114912858284177) (lf 3440943)) (node (lf 113811198713999) (lf 62126769446929) (lf 123709622395033) (lf 85771570872336)) (node (lf 1253401) (lf 35737953542169) (lf 108807751488355205353373736) (lf 11678277678)) (node (lf 53328528793629) (lf 15503794375) (lf 136355885252788) (lf 16107724912))) (node (node (lf 110510650499207) (lf 11879653513) (lf 16309199059) (lf 3547567)) (node (lf 114909770817677) (lf 7084346957107568115856) (lf 123160135106764) (lf 131951059927056)) (node (lf 7969822190145161560200) (lf 136902151184553) (lf 131407411962027) (lf 1015843)) (node (lf 53330676293649) (lf 14027399305) (lf 1024107) (lf 16107044954))) (node (node (lf 11476770955) (lf 129205167022219) (lf 14564352199) (lf 3375457)) (node (lf 12013756563) (lf 8929061900174174208146) (lf 123710025179297) (lf 136349643374616)) (node (lf 102815008776331) (lf 68723839311917) (lf 16175194343) (lf 126456051843126)) (node (lf 123708011454621) (lf 14832771277) (lf 3162371) (lf 131957099724906))) (node (node (lf 918828891648401546) (lf 1360113478899417102) (lf 66526963769417) (lf 3375473)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 958565) (lf 133051376877596)) (node (lf 990879889489035404) (lf 811075) (lf 1085498367919390896) (lf 13087801408)) (node (lf 1859747) (lf 8781587041621250719886) (lf 3244315) (lf 1859747))))) (node (node (node (node (lf 1138823) (lf 1417385) (lf 53331750412365) (lf 3490079)) (node (lf 43433863553039) (lf 792729753094504590) (lf 14564368537) (lf 3539313)) (node (lf 10671562903) (lf 101167352135830) (lf 128108608643271) (lf 102265185058846)) (node (lf 1288047087694561294) (lf 11953940565911115726914) (lf 134706483716275) (lf 126456722931776))) (node (node (lf 13355786375) (lf 6715398561535624495238) (lf 132505178579089) (lf 3359031)) (node (lf 6420178585566483398790) (lf 97318524493969) (lf 6107521051) (lf 100065222246416)) (node (lf 119309428007063) (lf 136901614297269) (lf 136904835915945) (lf 12886237248)) (node (lf 53328528793617) (lf 8486430125394151096454) (lf 1693419988130136120) (lf 123159127523406))) (node (node (lf 110512261177481) (lf 8560118009301034123400) (lf 6241853525) (lf 3342661)) (node (lf 7674638247921714299016) (lf 102816619602099) (lf 15101321423) (lf 10939990040)) (node (lf 50029859676187) (lf 9150418326558640242840) (lf 1071985919098699946) (lf 123156980039726)) (node (lf 88521357598865) (lf 58829979639883) (lf 942139) (lf 128657893703776))) (node (node (lf 11476885643) (lf 4094009387) (lf 14967005383) (lf 3539297)) (node (lf 99516339658901) (lf 7852236853) (lf 1013431976446263456) (lf 100066027552796)) (node (lf 837756402512576650) (lf 1441187618913452064) (lf 16040943791) (lf 105565599039546)) (node (lf 8264866511433774596240) (lf 15906480269) (lf 3293443) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 1368103) (lf 62127843434513) (lf 3260709)) (node (lf 96216999387275) (lf 1071952929991475342) (lf 16711885001) (lf 3449251)) (node (lf 10671546515) (lf 35737953558581) (lf 1071984270166999238) (lf 10603937822)) (node (lf 999887088878043278) (lf 1679561) (lf 134156727894194) (lf 13825065027))) (node (node (lf 11208417415) (lf 8486322024707295297670) (lf 132506252353681) (lf 3277117)) (node (lf 7600842271574581174406) (lf 106114751766673) (lf 53332555816989) (lf 13087408144)) (node (lf 101715631349897) (lf 101717107875993) (lf 1117024664621465800) (lf 737315)) (node (lf 53328528777241) (lf 5973286921) (lf 136905641107641) (lf 131955220676686))) (node (node (lf 900812294652559497) (lf 129204361732267) (lf 14295916693) (lf 3457359)) (node (lf 1812127763) (lf 133602810945683) (lf 14966972575) (lf 13087473688)) (node (lf 85232590957988797898440714) (lf 102816283967642) (lf 132507057873101) (lf 102266795671606)) (node (lf 123705863954577) (lf 129206509461643) (lf 8389566573) (lf 15033401440))) (node (node (lf 86321394720907) (lf 15906218155) (lf 999917878626533526) (lf 3359079)) (node (lf 1237015) (lf 12416622741) (lf 133606435250403) (lf 13087506460)) (node (lf 121506572230805) (lf 106115221553312) (lf 8855513644349823500462) (lf 123157785346106)) (node (lf 319523) (lf 1504246261309063182) (lf 3482023) (lf 16644014200)))) (node (node (node (lf 1597587) (lf 127005338443943) (lf 132505178595533) (lf 3244331)) (node (lf 113809185431687) (lf 35737416622097) (lf 123709622493337) (lf 3416479)) (node (lf 12282224791) (lf 66524816023607) (lf 1071983720075411622) (lf 131951999451166)) (node (lf 18144022470681) (lf 1630279) (lf 136905641320661) (lf 15033983072))) (node (node (lf 9740205152083657170950) (lf 12416524455) (lf 8855446076609906933904) (lf 3473729)) (node (lf 97316511015049) (lf 132504104607913) (lf 68725987057693) (lf 9664503824)) (node (lf 7969822190145161576596) (lf 136902151184565) (lf 1925227) (lf 16107044899)) (node (lf 35736342700049) (lf 13490512009) (lf 136905573990584) (lf 827482))) (node (node (lf 5033517067) (lf 102816082649227) (lf 14832803989) (lf 3359067)) (node (lf 10403111059) (lf 133603213598867) (lf 1585320401323098144) (lf 126454038577176)) (node (lf 102814874558611) (lf 102816283967642) (lf 130307833036972) (lf 113261912113206)) (node (lf 123705863938201) (lf 14832738507) (lf 8389369917) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 1062946280693907596) (lf 122059885166742) (lf 3309929)) (node (lf 30238650327059) (lf 1396146674501828646) (lf 827491) (lf 10469810204)) (node (lf 990879889489084564) (lf 106115221553312) (lf 1657386792259289136) (lf 133053390143546)) (node (lf 1368227) (lf 131405532684431) (lf 3260681) (lf 1368227)))) (node (node (node (lf 4764917767) (lf 100617059360903) (lf 132506252353743) (lf 3457327)) (node (lf 96217938911371) (lf 106114751783085) (lf 9150593986187708924056) (lf 86871082516496)) (node (lf 101715094462613) (lf 35737953443865) (lf 136905372803303) (lf 12214255651)) (node (lf 18144022437905) (lf 13490512007) (lf 2039929) (lf 16644595832))) (node (node (lf 92919001325703) (lf 15637815465) (lf 14295916691) (lf 3178821)) (node (lf 97317584773257) (lf 8855301943827497320616) (lf 123160135106716) (lf 136349106503696)) (node (lf 1269787) (lf 136902151184537) (lf 1071986469458690250) (lf 1335420)) (node (lf 88521357631641) (lf 15638143177) (lf 1024091) (lf 16241279066))) (node (node (lf 13624254603) (lf 6862972516324592599178) (lf 14564352151) (lf 3440993)) (node (lf 14161240211) (lf 1482805) (lf 123709890961569) (lf 10201563160)) (node (lf 711654513434574986) (lf 68723839311901) (lf 16175194319) (lf 128655075131446)) (node (lf 106113677861009) (lf 15906513101) (lf 3187075) (lf 133056611369066))) (node (node (lf 918828892453707914) (lf 1360113478899384334) (lf 66526963769369) (lf 3441009)) (node (lf 100615582834835) (lf 101717107957927) (lf 1612345848116297798) (lf 136349911810076)) (node (lf 1302559) (lf 1630403) (lf 1085498367650955440) (lf 113262583201856)) (node (lf 10773348927599370633250) (lf 8781650092566125297806) (lf 3359007) (lf 10773348927599370633250))))) (node (node (node (node (lf 1204359) (lf 1482921) (lf 53331750412361) (lf 3522847)) (node (lf 43433863536651) (lf 1071953480082866342) (lf 15101272265) (lf 3252619)) (node (lf 10268893319) (lf 101167352037526) (lf 131407277777063) (lf 105563719991326)) (node (lf 88521357615247) (lf 1646787) (lf 134706483585203) (lf 131954281152576))) (node (node (lf 10134610055) (lf 8486322024707362447522) (lf 132506252353737) (lf 3424567)) (node (lf 7600770206283894702214) (lf 132503030849705) (lf 12765561280206010400794) (lf 102264245534736)) (node (lf 101715631349909) (lf 106115288719529) (lf 136905372803273) (lf 1597603)) (node (lf 53330676293663) (lf 5436416071) (lf 1693419987324829752) (lf 13825253454))) (node (node (lf 756688309946753158) (lf 1400875) (lf 14564368595) (lf 3211591)) (node (lf 7674638256168252850316) (lf 133602945179827) (lf 15101321375) (lf 100065759117336)) (node (lf 50029859659795) (lf 9150449853405299277976) (lf 1941613) (lf 131953073193006)) (node (lf 106113677910169) (lf 129206509478091) (lf 876635) (lf 131956428636256))) (node (node (lf 13624369291) (lf 7315234859) (lf 14967005335) (lf 3162467)) (node (lf 117108525703317) (lf 12416622771) (lf 1013430876934635680) (lf 102265050841116)) (node (lf 1286173) (lf 1441187618913386528) (lf 16040911055) (lf 13087752250)) (node (lf 8265006124671624773784) (lf 1695823) (lf 3326211) (lf 16107143280)))) (node (node (node (lf 1335435) (lf 56628540203047) (lf 53331750395921) (lf 3309861)) (node (lf 113809185431691) (lf 1450033) (lf 14564270233) (lf 3539321)) (node (lf 12282159251) (lf 31339772813337) (lf 1071984270166999206) (lf 123155906297886)) (node (lf 999887088878010510) (lf 1745097) (lf 134156727763122) (lf 13826023502))) (node (node (lf 13355901063) (lf 1384489) (lf 8855446076609906966728) (lf 3350935)) (node (lf 7600842271574514024582) (lf 132504104607917) (lf 68725718605853) (lf 113259361976336)) (node (lf 119309428072601) (lf 136901614297257) (lf 1117024664621465768) (lf 1335386)) (node (lf 35736342732817) (lf 14027399367) (lf 136904835801273) (lf 136353267253326))) (node (node (lf 2885804043) (lf 102815948431499) (lf 14832836821) (lf 3490127)) (node (lf 3422773267) (lf 102816619585683) (lf 1843297) (lf 113259898847256)) (node (lf 87421711769747) (lf 12550815914) (lf 132507057873069) (lf 105565330604086)) (node (lf 123708011454623) (lf 927853687049044106) (lf 8389566525) (lf 16107044965))) (node (node (lf 95117487743115) (lf 11879686285) (lf 122060287918230) (lf 3424615)) (node (lf 30238247673875) (lf 16443187381) (lf 1053968771877191842) (lf 113260167282716)) (node (lf 121506572181645) (lf 12953518256) (lf 1657386792527921232) (lf 126456320278586)) (node (lf 352291) (lf 1504246261309030414) (lf 3514795) (lf 352291)))) (node (node (node (lf 873787397950750854) (lf 100616656707719) (lf 114912858316945) (lf 3309867)) (node (lf 96217938927759) (lf 62126769446959) (lf 136903762026649) (lf 3383707)) (node (lf 12282159239) (lf 31339772715033) (lf 1908841) (lf 136350046027806)) (node (lf 18144022470673) (lf 12027736542807803314182) (lf 136905641320629) (lf 15436636262))) (node (node (lf 84122371432583) (lf 15637749927) (lf 8855446076609772716176) (lf 3506497)) (node (lf 114909770817679) (lf 132503030800529) (lf 123709890928797) (lf 126453501706256)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 59930564976683) (lf 16107462768)) (node (lf 53328528744465) (lf 14564335817) (lf 136904768684216) (lf 15435874394))) (node (node (lf 9597722763) (lf 129205167055019) (lf 16443416725) (lf 3391835)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 1585320401323032608) (lf 128653061865496)) (node (lf 102814874558603) (lf 35738221977629) (lf 131957301805228) (lf 12214550582)) (node (lf 106113677893777) (lf 15906480331) (lf 1958111) (lf 136354877866086))) (node (node (lf 112710479126669) (lf 1433647) (lf 1777753) (lf 3342697)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 860261) (lf 126454307012636)) (node (lf 990879889489084556) (lf 581699) (lf 1085498367919587536) (lf 136351925076026)) (node (lf 1400995) (lf 8781650092566125297862) (lf 3457297) (lf 1400995)))) (node (node (node (lf 9597689991) (lf 127005875364007) (lf 123709085573265) (lf 3506479)) (node (lf 113810124955787) (lf 97318524526737) (lf 6241869899) (lf 9663963152)) (node (lf 119307280507029) (lf 66524816023577) (lf 132506789404873) (lf 12215148598)) (node (lf 35736342749209) (lf 15503843527) (lf 66527500640313) (lf 1015875))) (node (node (lf 110511187370119) (lf 12416524425) (lf 16309182611) (lf 3195205)) (node (lf 114909770817673) (lf 8855234388183685070992) (lf 123160135041180) (lf 9664692240)) (node (lf 17044376608787) (lf 136901614182553) (lf 1071986469458690218) (lf 105564793733166)) (node (lf 88521357631633) (lf 15638012041) (lf 1024059) (lf 16643981402))) (node (node (lf 10403045515) (lf 8633859947400709554314) (lf 14967054535) (lf 3473761)) (node (lf 14161436819) (lf 4094074931) (lf 1013431976714764496) (lf 86871887822876)) (node (lf 837756402579759250) (lf 95509714816837451367415836) (lf 16175194287) (lf 131953610063926)) (node (lf 123705863905425) (lf 14027432077) (lf 3195139) (lf 136355146301546))) (node (node (lf 1171471) (lf 1360112928808026126) (lf 12691900403601361141784) (lf 3457393)) (node (lf 10268893331) (lf 101717107859607) (lf 1612345848116297766) (lf 10469998620)) (node (lf 10551681742394114621454) (lf 1663171) (lf 1990771) (lf 12885639232)) (node (lf 1384611) (lf 8781650092566125265038) (lf 3408159) (lf 1384611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d1635982990e89 0x1cfe14c829b0e7d 0x1cfc35182970d51 0x1cfe1db83928d47) (w 0x17f2336c6970cd9 0x1fc631887ef8d2e 0x19bc3f9c68d0c35 0x1f0c28c87ca8feb)) (q (w 0x1fe634b86308fef 0x1f943e3847d0db1 0x1ff620b83fc8ff7 0x17c431c409b8136) (w 0xda42f786368c73 0x4f41a847ff8c0a 0x200e346868a9003 0x13b428648058c66))) (q (q (w 0x20262478392900f 0x1a22405c6970c31 0x203e0c2880d8fde 0x1a2e345868d0cb9) (w 0x204e2d2881189b2 0x61440ac7ef0cb5 0x190c32c860e902f 0xc1240cc38503fa)) (q (w 0x2076184881b846a 0x1cfa3fcc7f90c31 0xffe1ff881f87a6 0x105e20b841b0725) (w 0x181a20dc0db0b21 0x83c13c48218be2 0x209612383529047 0x209e0c1827b027a)))) (q (q (q (w 0x17ce2f985fd0c32 0xda22fec80b0cf5 0x1a043014619852e 0x6dc26c48298c3a) (w 0x41c239482b8822 0x171c2e4876a905b 0x20be0a581828b93 0x1aca1ffc3ff0801)) (q (w 0x15d2418c1a70346 0x19ec1b484d90b3e 0x5a2cfc6310cb6 0x642419c1f905aa) (w 0xc5417a4835822a 0x20e6177859a906f 0x20ee1d783b708e5 0xebc1d284150725))) (q (q (w 0xa240318540882b 0x20f612682a10a9e 0x60a41fc8290305 0x18742f686031002) (w 0x68407881849083 0x211617382d69087 0x211e26381cf031d 0x612424c4910b6d)) (q (w 0x82a425c3670fe2 0x1074272484d8666 0x2146082818a909f 0x2142429c105031d) (w 0x198c33048558996 0x135c42cc63710af 0x1936340864c90b7 0x139242ec2b506e9))))) (q (q (q (q (w 0x198c327485f884e 0x189a430c61f0c9f 0x205426b45eb8bd6 0x19520bfc17f10c7) (w 0x1de232ac65b0d2e 0x1e4a432c76b0b7a 0x5a433c7a10b7a 0x55c397c7930e5e)) (q (w 0x5a3c9c76b02aa 0x5a434c73d0f42 0x5a392c77b0e4a 0x5a398c7310f2a) (w 0xfda390c7670e42 0xce44264767873e 0x20262428808909b 0x9f430ec5ed0c39))) (q (q (w 0x71c428486b8c6a 0x584006815e90a3 0x586209839282bf 0x18c4312c6970c49) (w 0x17bc314486d85f2 0x21c630282f910df 0x1a12439c5eb0c01 0xbea43ac5750be2)) (q (w 0x5a437c60510de 0x188238fc7530e3e 0xa741b945f18be2 0x21de2b485d88ea7) (w 0x82a2f7c5ef0c09 0xc543e54605846e 0x63243cc7590f02 0x188a43dc15b013e)))) (q (q (q (w 0xb0e30682c30bc6 0xd3a2f1c63d0709 0x188e42681f703f2 0x184239ec73d0415) (w 0xa322f4c1fd0bd2 0x3ec0c5461180be 0x130c2ec40fb82b2 0xdbc134834e909b)) (q (w 0x16dc2cb860490fb 0xd3a302c1f50b6a 0xd5243fc35100ca 0x202c32d488180c2) (w 0xd9a442c27d1107 0x7e4184488790b2 0x564397488983ea 0x95c143488b82b6))) (q (q (w 0xdf41c08474911b 0x224612b8540911f 0x14fa449c2ab06dd 0x21ac1b3489589da) (w 0x192e34b864a912f 0x135c1f786978cb6 0x195e34a86569133 0x1a563ec851d0fcd)) (q (w 0xfbc44dc64d0c05 0x189e3f98626913b 0x1ee23f9c2af06e5 0x17262e487710b96) (w 0x1dc61be83830a29 0xd4a3ffc7ff0309 0x18462eb82550c22 0x1c6e38d8741002d)))))) (q (q (q (q (q (w 0x1d064478889002d 0x34422a816d01d5 0x1e3c395801682db 0xba617480ea8e57) (w 0x222637981450f65 0x227e13e88290309 0x11ba20ac4150af9 0x8a221ec485087a)) (q (w 0xee4299422983ea 0xd3a450c57b0af2 0xb3c18248a3858a 0xef42be40fd81fa) (w 0x17b433f48a5876e 0x1f3425787b2914f 0xf742ab44af8de6 0x22ae14a83689153))) (q (q (w 0x16e02d80610181 0x22b608281bd0315 0x89a457c2390575 0x83c3db48b1846a) (w 0xb041a748b38eae 0xf0245bc247116b 0x189c17a48b98482 0x1a442ed48bb84fe)) (q (w 0x7f40018609117b 0x222c04886b0917f 0x230623e85a49117 0x230e13d87f906cd) (w 0x176e2ee85db0005 0x177618983150db5 0xdba113c1f5044d 0x83c13f48c5856a)))) (q (q (q (w 0x230618c88c0918f 0x63a278c1fb09e1 0x19c2a248c98146 0x44c39848cb80ca) (w 0x1840318544919b 0x233e18a836880c7 0x234620882990ae9 0x17b633f85ed0c69)) (q (w 0x11b233fc07f04f5 0x11b600a880901fe 0xbd2469c2330511 0x73c0c548d5841e) (w 0x236620e84de91af 0x1d1e3a382950d75 0x1d1a46dc277052e 0xc643c447478d46))) (q (q (w 0x19be346866e91bb 0x1002346c81b0451 0x1d9a40dc567073e 0x113c1c947678ace) (w 0x2386018847291bf 0x11ca471c3b108dd 0x8f429948e58902 0xe4a473c5770af6)) (q (w 0x11d2474c481090e 0x12641c948eb8742 0x23b610283468933 0x1662477c4490725) (w 0x23c62d885b705de 0x14c2479c5170b6d 0x23d62d885b50482 0x58247bc23d0b6d))))) (q (q (q (q (w 0x21d431041618832 0x21d634683088c43 0x1b1636686c5002d 0xfce27283f308d5) (w 0x81c10482bf06e5 0xacc02580c291f3 0x18f247dc08b018e 0x18f61c28003117a)) (q (w 0x22f62b4856509dd 0x1382038c07102e1 0x5a47ec46f0892 0x8e41a241ff83fe) (w 0xe4a47fc37306e2 0x22c0c64901884e 0x2416274858c9207 0x1382483c2d10611))) (q (q (w 0xd52484c4e507b6 0xedc270490b85a2 0x7340c6490d89c6 0x1141c9490f8116) (w 0x221e44384d4808b 0x12f625e8391097d 0x1a0a25fc41109b1 0xb441a846638cc6)) (q (w 0x20b6404882c8d07 0x3ea488c4530b15 0x16d2489c4c70392 0x11d248ac5b10482) (w 0xb0c0fe48e391c6 0xb8617085810587 0x22522c0c5cb0f75 0x205426a48958ac2)))) (q (q (q (w 0xb442c849178302 0x78c21184e29233 0x2476276858a9237 0xbdc439c8730309) (w 0x247e1ae836485ef 0x137c27081d90865 0x15e2490c391071e 0x74c1b84923856a)) (q (w 0x126c24a8392924b 0x249e28b857c8937 0x240224cc4930931 0xbac1a744218842) (w 0x205640a84d89203 0x20c20589298306 0x11f440885a69257 0x65c36048118a32))) (q (q (w 0x7c025492d8d32 0x11d2497c0cb018e 0xa32498c4c9073e 0x17c1fe48d391a6) (w 0x7140c7493380ce 0x19863318660926b 0x1d2a331c2d10b19 0x6023a5c7430b7a)) (q (w 0x10242b74937902a 0x242e12d890a9273 0x24ee10c85210a1d 0xdd249ec40709b1) (w 0x19141c2493f8566 0x250601b81308c8b 0x20ca4a1c5630bb1 0x18e448f494584b6))))))) (q (q (q (q (q (q (w 0x18ec31549478cca 0x11ac017846e8c57 0x25241d2846a9293 0x252e20485729293) (w 0x137a4a6c48911e9 0xb4114494f8912 0x254e181830512a3 0xc0c182820712a1)) (q (w 0x13f628c84fc92a3 0x16da4aac3270605 0x255e292850f046a 0x16c24acc5610bb1) (w 0x16b4182495b8a3a 0x257e230860492bb 0x14c24b0c0370185 0xb1c2c74963846e))) (q (q (w 0x42424e49658b2e 0xe124b3c46b08ea 0xbac2cd46438c86 0x24224b4c58b0b22) (w 0x10942bd496b839e 0x25be2ac85d892db 0x6124b8c4891291 0x181e31d80ed0c0e)) (q (w 0x20c1f6869709ad 0xfb231dc40b034a 0x25d626b8973893e 0x239a24bc4970b69) (w 0x12044a448e78ab2 0x251e4a384d492ef 0x14fc29e8069079d 0x25ee0a9835092f3)))) (q (q (q (w 0x253a46cc4c511b1 0xe7c235494f8986 0x17c0c7497d8992 0x60a4bfc5d70316) (w 0xe541f749818106 0x261618983689307 0x261e182802d0605 0x2276041889d0305)) (q (w 0x13c24c4c32b0b69 0x34c17444f18706 0xba60fd84ee81a7 0x89216dc1f905b5) (w 0x7d4116422583ea 0x13be0fd84f2845b 0x110216cc1f905b1 0x7dc12e44418702))) (q (q (w 0x97e0fb825e84bb 0x8aa1e7c37f079d 0xdf41d2422b83ea 0xb5e0fc82d6874b) (w 0x2112279c37f103d 0x13243b3481f83f2 0x1d1e1b087468ecf 0x22f2422c1f51161)) (q (w 0x131c4b548b183f6 0xe5e1bb8396917b 0x146a124c1ef0491 0x7cc275451b89ee) (w 0x10f607f843c89d7 0x26a475c4c911d5 0x131c487409b8ad6 0x20f62af883c8ad7))))) (q (q (q (q (w 0xb82487c4b71241 0xdf420a42e189f6 0x17962f28002882b 0xa2f3c5e70005) (w 0x178400145df8bbe 0x178630481fc8007 0x7f2304c60b03f9 0x183c0fe460b8c1a)) (q (w 0x183631f838483fb 0x17da1c2c6410709 0x1a4433345f78d02 0x184e34886128c1f) (w 0x18322efc6930bbd 0x1a1c001460d8d26 0x182634386088007 0x182a2fac6790be9))) (q (q (w 0x19e41c2460b8cf2 0x179632c85e4870b 0x179a31fc6590c85 0x7d400b45e78c5e) (w 0x80e101801683eb 0x5a0fdc1fb002d 0x7e400b41f783ee 0x806100801683f3)) (q (w 0x5a317c701002d 0x1cdc00b46418e66 0x196637180168c87 0x5a333c739002d) (w 0x2410540178d42 0x3e007820a8013 0x82a009c0130415 0xdec275420b8e4e)))) (q (q (q (w 0xe0c174437b89ea 0x7ee1c181fa85d3 0x1902275c7090c5d 0x1e6c32144f58f2e) (w 0x190637686588c5f 0x5a321c79d0ccd 0x7c417040178d5a 0x19660d2892a85c3)) (q (w 0x199e007800903f1 0x97a33cc3e10af5 0x36443a468180ca 0x5741a84687800e) (w 0x1a4e06e83508d23 0x2442350c5ed0ae5 0x112c2c846e38892 0x226c0c147018b1a))) (q (q (w 0x1762399c3f10e4f 0xd6c2f447378ab6 0x44408581fa86b7 0x108c0ec84e28bd3) (w 0x1a841b347398972 0x24462b385d88d43 0x20161b488050b4d 0x3c00980090e35)) (q (w 0x24ae12389009243 0x2412393c72707d9 0x42c18249058582 0x8cc181496b85a6) (w 0x26362a3853c9317 0x15144c7c26d0aad 0x264e26184e09323 0x7d24cac0ed08e5)))))) (q (q (q (q (q (w 0x2440c749978052 0x266e0e488529333 0x250a4cec48109c1 0x17b42ba499f898a) (w 0xcac2db45ed86d2 0x1a1e06f86869343 0x17624d1c4c309c5 0x41423749a58996)) (q (w 0x90c09c49a78996 0x26ae22c85d89353 0x11cc23580d90881 0x26be1758350935b) (w 0x14324d8c2b906e5 0xee42bc49b38736 0x158440349b58af6 0x26de15c857c900f))) (q (q (w 0x162a4dcc4ed0a79 0x11ca4ddc4510876 0xe6c23549bd8212 0x14541d9850e937f) (w 0x166c41c89509383 0x26e41ea897892a3 0xe74239497989da 0x96c0ab83529387)) (q (w 0x271e21084e2938b 0x155a349c0df0d25 0x27262a2853d04a2 0x271a4e5c25106a5) (w 0xc0a4cec4c3133a 0xf844c749cd85a2 0xdba4c7c53d0a8a 0xc411249cf8656)))) (q (q (q (w 0xe4a4e8c50f0a1a 0x120c1c949d38a4e 0x148c4d949d5891a 0x256c22988f09367) (w 0xf6c39f48f18a3a 0x23bc4a4473f889e 0x275e2a6857692b7 0x8924ecc33d0b6d)) (q (w 0x1444016823505fe 0x36c16c42ff88e6 0x2632288c34f06a6 0xb141a8498d8786) (w 0x277622f850c93b7 0x16324ebc42113ad 0x100c2bd495d92ba 0x27464ab89d093bf))) (q (q (w 0x6024d5c9ab0b15 0x11644b749e181e2 0x165c165858e93c7 0x279e168895293cb) (w 0x27a604c81bf0319 0x15ea4f5c54d0725 0x27424f6c54f0562 0x16c24e8c5b70662)) (q (w 0x1a2c26a49ef8772 0x27c609e81828d17 0x237a4f9c32b06e1 0xf341fe48df87aa) (w 0x10fc087846e93eb 0x10ec2ca858a93ef 0xb44346890693f3 0x1ff61e387fc8d1b))))) (q (q (q (q (w 0x11ba4fdc3c707ed 0xb342c749fd887e 0x23be1ea88ee859b 0x175c276851d13a1) (w 0x15bc33084d893a3 0x27fe26485d88adf 0x12fc500c6610ae9 0x3fc0994a038822)) (q (w 0x281e085818a940b 0xbda504c8e909c9 0xf842bb4a0b81e2 0x11442cc4a0d8726) (w 0x63a508c5b3141f 0x4ac0bd4a138206 0x285e2b189fe942b 0x7d2479c8f30ae9))) (q (q (w 0x64206cc02d01b2 0xe842394a198226 0x1d762e3875c9437 0x251a50ec5bd0ead) (w 0xc7c3b04947896a 0x288612b8354943f 0xffa511c4ed0a89 0x23ac1d08473088e)) (q (w 0x23ae12d8354888f 0x2062512c7f904f5 0xa4c2f0481988f2 0x5242f24a278522) (w 0x195425345e5828e 0x12dc1c9465589ae 0xa4c0fe4a298972 0x24c14541fd8522)))) (q (q (q (w 0x28b612b83529457 0x1262517c48102c1 0x143a249c49313ae 0x70c0c649d7842a) (w 0xd3a518c4c702a6 0xf5c1e74a338596 0xfb251ac5450a7e 0xce41ba4a378d2e)) (q (w 0xdc251dc2b31473 0xab41b94a3d8666 0x290616a8350947f 0x201614b85191009) (w 0x290e0bb80d102f5 0x32c12183bf125d 0x291611b822a925f 0x26464dc84ed1321))) (q (q (w 0x26e616585970b19 0xd3a523c1cb06e9 0x60a524c35301b6 0xb443e44a4b828a) (w 0x1f262df85b90eda 0xc4c43c84910da5 0x293e0d886de949b 0x11ca528c66f09fd)) (q (w 0x7e206cc46b01b2 0x2282529c0d7004e 0x9ea52ac2050542 0x188413e4a578be2) (w 0x21b643683688c43 0xb5a52cc0d703f1 0x296e2c8858b05d6 0x106a52ec3310609)))))))) (q (q (q (q (q (q (q (w 0xec41d2441b887e 0x298623a846f14bf 0x22fa531c8030b45 0xc4c436426584ca) (w 0x145411b822490db 0x6e436842258a1a 0x299628c87be917f 0x1452526ca4d0eb1)) (q (w 0x83c13e4a678746 0x29ae086818a94d3 0x4e2536c10d0d89 0x14c42d94a6f804a) (w 0x178630985e094e3 0xff41cc83db086d 0xa5c4c243998802 0x10de3fc82788803))) (q (q (w 0x184e1de83b308e5 0x11d4237802b14bd 0x261610787c28ff3 0x1ee2493c403124d) (w 0x22944f54a5f8a82 0x29ce293857693d7 0xf5e29f83d70a89 0x29d604280890d39)) (q (w 0x29d438580810d5d 0x122424881e694eb 0x29d406280c900ee 0x16f43c54a7780fe) (w 0x1eca53dc77f14f3 0x29fe3e68a7d8b7a 0x202c33d85750812 0x2a0653d829704f6)))) (q (q (q (w 0x2a0e3d885bd0f45 0x145c2448a819502 0x14c4121823d14ee 0xe044dd83bd0726) (w 0x10243574a778b16 0x15d2542c5750822 0x1e943598a87881a 0x29de53b874a9513)) (q (w 0x1f9c545c5bd0f75 0x1b4a53bca77151b 0x12443ac87810802 0x18c433d8a850912) (w 0x2a34351827b1016 0x644048807f0a2e 0x1d2c089818b0326 0x26ac2eb856314ee))) (q (q (w 0x95c1a5894506de 0x8f41c085af048e 0xef4298820705ae 0x26ae2c6858b01be) (w 0x2a3453f84090add 0x16f43bf456f9506 0x26164c2875894ef 0x28de2048a3709b1)) (q (w 0xd4c16b4a8f94fe 0x37c29882071523 0x2a4e2c583bd0b1a 0x293407882970ffd) (w 0x1c3c3ac86d30f02 0x151c2a183c3146e 0x1d2c5418a8d0ade 0x61e23b807f030e))))) (q (q (q (q (w 0x7fc0ad89c503cd 0x117422d81870066 0xb5c1c084890922 0x16342c580df040e) (w 0x61e1eb85630aca 0xf641e5817b02b9 0x15bc2a3854307aa 0x15ba1e5c3d70ac6)) (q (w 0x2a3c1e185430a8e 0x63c03f8a83151a 0x124422e80e90796 0x145c23b81870912) (w 0x158c2eb824312c6 0x37c1038a9306de 0x16bc298823d0b1a 0xef41c989ab07ae))) (q (q (w 0x61e2c583811376 0xf2e3db85bd0fb1 0x1a142f8827d041e 0x28de50e87628adf) (w 0x2a145444a4d8ade 0x1aec0dd87c69513 0x29ec3a38a4d1512 0x32a526c07f0122)) (q (w 0x2934055815d00ee 0x29360c9805f03f2 0x1c54381856f1511 0x29ec53a87471062) (w 0x117452680c9031e 0x162c06f83810912 0x15be0c9874b0b1a 0x1e0438381a50d51)))) (q (q (q (w 0x145c2b78186949b 0xdbc2b185d70486 0x16bc298823d1526 0xe4c4d583d70aca) (w 0x162c1c089bb077a 0x15be46a874a830f 0x1c340c5888b031d 0x64c368882b0342)) (q (w 0x20ae0a9818a8b5f 0x1b7437f81a10e32 0x64c2d784ab095a 0x2a3420484d309b2) (w 0x16be2de87b089a7 0x215c53f84d31505 0x134e23b856f0c52 0xb9c4e5833b0ccd))) (q (q (w 0x26ae2de876291ab 0x159451b84d30795 0x117422c85d91286 0xc2c40f84890922) (w 0x37c16081870b66 0x25620c3c58d0b16 0x162a544c58b08b2 0x3c43ff4a8f88b2)) (q (w 0x1b5414b81b91527 0x2443e187d50e22 0xcc269878500fe 0xc2c4228a3711aa) (w 0x1b5624484910582 0x1b643c3831309a5 0x1fc540875f0faa 0x258c11e803306de)))))) (q (q (q (q (q (w 0xe436a85b30a2e 0x25141a582510cce 0x37c1c082c11372 0x12442ec85650b1a) (w 0x10d42c5845b08ba 0xf741e98543048e 0x2a3c4a18489085e 0x10d65448187076e)) (q (w 0xb5c40f820714e1 0x134c21a874a89a7 0xedc54785d90aca 0x162c06f8a89030e) (w 0x61e2c589e30b1a 0x10d62ac854f0a7d 0x64c06588311499 0x1e043518a8489a7))) (q (q (w 0x1d1c3ff46d58f0e 0x61430188a70daa 0x16f438644d389a6 0x19c1e746d58e32) (w 0x17641a984c90e8f 0x207c12883d70a8a 0x24542da82e70cce 0x162c1c080df030e)) (q (w 0x29d426948d58b1a 0x46402f833d018a 0x1d2c076830b0402 0x1d7c49c875889a7) (w 0x180c45382f70eaa 0x5ec53a81930306 0x9c0ae80e9018a 0x1d2c2698005105a)))) (q (q (q (w 0x12ec09e80ed0616 0x5ac26044d38daa 0x134a4dcc4df09ca 0x7e2269c2e70582) (w 0x26e4269815b0226 0x9d440f854706a6 0xe342b185650a2e 0xee41df83b3071e)) (q (w 0x10d42b088f50c26 0xb9c333881f04a2 0xe0406f89150b6a 0x61c2d8858d0b16) (w 0xd4a269c8d50bae 0x94413885430e8e 0x150c02e83ce8c27 0x158c30984d304e6))) (q (q (w 0x23542b088f5071a 0x199c40f8251086a 0x37c48a85b505ce 0x61c2c6858b0702) (w 0x134e20483ec830f 0x184e03f80c514e9 0x1d1e3be80890e0d 0x207e151829d0ccd)) (q (w 0x1c8600780090e41 0xa2414285690455 0x235626580fa850b 0xa24143805f132d) (w 0x1c860098720932f 0x265a464c4cd1191 0x92c4dcc3531492 0x2400784ea93c7))))) (q (q (q (q (w 0xa844cb4a718026 0x157c52a4a818abe 0x1634380883894ab 0x2a1605087249073) (w 0x1552544c55f050d 0xf762bc857d07ba 0x16922aac09d1509 0x56c39245a58d16)) (q (w 0xbf41a14a8582b2 0x281a547c23505ce 0x132c2394a958996 0x143e276850e952f) (w 0x266254cc0dd0b1d 0xfc0994a9b838a 0x2a762b285d8807f 0x1eb254fc2e7069d))) (q (q (w 0x1bfa550c40b0822 0x1cc2551c4ab095a 0x2a963b6815b02b2 0x2a9e26381c9031d) (w 0x1632554c54f1141 0x11f43684aab9162 0x10842be4aad8f7e 0x2ac60a78a6a955f)) (q (w 0x12e427183df02f5 0x2ad621f8a609567 0x29ae265815914d5 0x28404b809d002d) (w 0x27610e8308812f 0x1d0255bc5651469 0x454265808b0122 0x2aee2b085129573)))) (q (q (q (w 0x2a8c37884b50f81 0x6340308352896b 0x156c1744abd82b6 0x24242604abf8ab2) (w 0xb9c1a64ac189c2 0x63452983509587 0x3241ef807c94a7 0x2af452943df8182)) (q (w 0x2b1611d813094a7 0x130255bc257156d 0x12ba563c38d071e 0x2b1c48644af896a) (w 0x2b2619d8374921b 0x28aa54cca991481 0x10a41c94a2b8426 0xb41454acb8846))) (q (q (w 0xc0c52c85d7004e 0x93421a4a59860e 0x16d41de8962959b 0x100c27249638b66) (w 0x10c2567c5750326 0x1941a84ad18722 0x135a569c2eb1202 0x14642b84ad58812)) (q (w 0x2b662c284f095af 0xfbc1d680190069 0x6620580b309b2 0xd628e855b0af1) (w 0x2ce38685c70e25 0xc1a1d6c42109bd 0x10ac1c94adb88c2 0x25c6261897095bb))))))) (q (q (q (q (q (q (w 0x11044d680070749 0x2b7e255870c935b 0xe4a570c5bd0e31 0x164228fc54d0a3e) (w 0x148c1c94ae3887e 0xfe42eb83fa95cb 0xfee195830287f3 0xbac2c380df05b5)) (q (w 0xcac4c4830508de 0x2b9e175830285b7 0xdba574c3bf0189 0x1841434aeb853a) (w 0x2bbe1dd804895db 0x2bc61198109060d 0x2bce01e81070271 0x29c2576caed0515))) (q (q (w 0x27aa57ac2b5055e 0x16dc1ee85b308a2 0x56c0ac874093d7 0x278257bc115106a) (w 0xcf41b849e1832a 0x2bee1da804895f3 0x20c434e81bb0e1d 0x2bf612b89009063)) (q (w 0x138a57fc05d00f9 0x2b2c15f4a2f945e 0x2243aa4b018842 0x13be1c184ee9607) (w 0x2242458c3831161 0x132c41a48918aca 0x206e264881a906b 0x237a418c8311499)))) (q (q (q (w 0xe0447748df86fe 0x29360e98af891df 0x27ea4cdc4cb1335 0x13344f449fb8ac6) (w 0x199e009866693d3 0x27254dc1011535 0x13241f9409d822e 0x20b6005882c87e7)) (q (w 0x2562249c5590925 0x1447d49d193a2 0x111e005844691f7 0x2ae05580050159) (w 0x14f429f8069079d 0x2b6105866680d3 0x2642333c2d51531 0x132c57b49918ac2))) (q (q (w 0x23ee0e588fa9533 0x111a4bcc56112f1 0x66c37f44478992 0x166c2c64af78f9a) (w 0x102c35f4af98e02 0xf4c1e74b058f62 0xc9c1908920960f 0x53e0a78a069243)) (q (w 0x7da584c1ad0dd1 0x131c46b4b0b821e 0x2c3646f84e291af 0x2c3e3ec85190fd9) (w 0x1432588c1c106e1 0x14742d944ef89de 0x1acc20687a49627 0x14fc1eb8556962b))))) (q (q (q (q (w 0x3c0098642962f 0x1a2c2d34b198012 0x2c6e06a815c8d17 0x12a58ec55f0bb1) (w 0xabc4e74b1f877e 0x2c8e22e89189643 0x3541a84b25957e 0x1a063408350964f)) (q (w 0xc12594c2091146 0xb4441c4b2b8212 0x2be410c82e8965b 0x2cc616889cd165f) (w 0x2732599c4b911d1 0x7ea59ac9e70466 0x2cde004800f0026 0x7d259cc2c50159))) (q (q (w 0x82c0078b3b8026 0x182e305862c967b 0xcec316c2a306dd 0xd4c033815c967f) (w 0xe244e44b419492 0x21324e4c38306fe 0x4fc2f34b438aca 0xacc59c4b458282)) (q (w 0x45c1834b47855a 0x2d2e168834e9693 0xc125a6c10f0609 0x2d3e16889cd005a) (w 0xb410b8b390609 0xe9406e847096a3 0x2c00884ea96a7 0xee41db85b696ab)))) (q (q (q (w 0xb44162859896af 0x2d6e1678b4c96b3 0x14fa5aec5650a89 0x1a725afcb1704e2) (w 0x146427f4b618532 0x284650889a096c7 0x158c3894b658a52 0x16cc50785b68e27)) (q (w 0xc941978b36941f 0x2da61a085b496cf 0x1b125b5c11314d9 0x1b125b6c10b0222) (w 0x2dbe004800f0026 0x2dc61968211060d 0x2dce009800903ed 0xcac1938b3715f1))) (q (q (w 0x2dde26487a296eb 0x4c00780090e55 0x1ea4107875496f3 0x2df63fa827c96f7) (w 0x20bc0a1c1430de1 0xc0c3ab482f8306 0x50a5bfc20d041e 0xdf423541438296)) (q (w 0x243984b818702 0x1ea5c1c00f0026 0x1ee0bd817500b2 0x2e160ce81a10d65) (w 0x63a5c3c00f002d 0x220c13d4b89822a 0x2e2e107889e9107 0x1dbc38280f10102)))))) (q (q (q (q (q (w 0xfb2382c6c90d4e 0x1f5a430c27b10c2 0x205a3ebc761041e 0x2e3656a88178112) (w 0x24125c7c1cb06e5 0x168c41b84ff0b26 0x241640185eb0cde 0x9e25c8c2511695)) (q (w 0x9c0c54b93848e 0x2e5e14b8366972b 0x7da5ccc3e50aad 0x227a5cdc0ff020e) (w 0x16fc3e64b9d8112 0xa5404087fe973f 0x236c35187869743 0x236e00682d68d47))) (q (q (w 0x31c061823b0579 0x2e8e1548372857b 0xbf61a782fd050d 0xe0c1c0838b12d1) (w 0x2e9e1278b4a974b 0x23b25d4c2d10b1d 0xd641ad48ed8412 0x294e529818a86b7)) (q (w 0x9e413e804f0491 0x24f623d893c9757 0x27a25d6c2c906a1 0x96414449e982a6) (w 0x24e44c684d2975f 0x5460a88902931b 0xf1e2a683c70a81 0x2ec6262841f09c9)))) (q (q (q (w 0x139427084b71595 0x2ed639c849b1767 0x8aa5dbc29b150d 0xccc492422b8466) (w 0x1fbc32d8ad49773 0x2ef610682869777 0x2efe2cb83350b69 0x126a2edc0f70bb5)) (q (w 0x11e432244138826 0x2f060148a448937 0x2b2a557c527155d 0x125627084e3092a) (w 0x204251cc1c71471 0xeac28d4bc38812 0xe4a1d5c4ff0a06 0x146e2bd88a507c2))) (q (q (w 0x176a178c2f10309 0xdec27f45db81ea 0x213e262884e914b 0x12625e2c33506e1) (w 0x126627184e50972 0x15ea16bc0df05ad 0x113c28d4bc78ab2 0x2f26414827a8a37)) (q (w 0x2f2e13482710a81 0x15ec2be855313a5 0x274e2128adc8aa7 0x2bb452c4add8aa6) (w 0x2f36120857894b3 0x61410680ed060d 0x12560ef8494979f 0x254a4f5c9eb0af1))))) (q (q (q (q (w 0x2f46195851d0556 0x1ec414a808504f5 0xc541b24bd38f16 0x1ee25eac78b0ec6) (w 0x1ef25ebc5bb0b7a 0x12ac3df4bd98b72 0xa544674bdb8fda 0x3c0fa8308919f)) (q (w 0x2ce410580130012 0x2f7e135817897bb 0xe00185fb0299 0x5360c2882904fd) (w 0x60a2fdc26d06a5 0x2f7c1a947f18fe2 0xd7e305835e9053 0x16d409b859501a5))) (q (q (w 0x2f7e2a885408c17 0x27aa5f0c5bd17b1 0x16240c34be38a52 0xac456e4be58b0e) (w 0x2fa61288bde97cf 0x1225f1c2b517c5 0x102435d4beb877e 0xd4a550caa10d5e)) (q (w 0x3a5f6c36f04d2 0x170c3f54ad395a6 0x245a5f7cbe10f82 0x103c31e4bf1828a) (w 0x2fce0b58350881f 0x1364255840b0f45 0xa7c1444bf589aa 0x2d5c5744bf78496)))) (q (q (q (w 0x2c0e581870295d3 0x1b1e2ee8a1f0d8d 0x17762ee88dd0d95 0x61246ec72d0005) (w 0x3c5b94a1f8112 0x245459b4b738416 0x4c007815c97f3 0x170c2e387dc97f7)) (q (w 0x2fc62568bf08fbb 0x103a5fec5c70f89 0x135c0a4847908f6 0x1fbc42b818309aa) (w 0x18c431b80f701ea 0x103e04088cf1742 0x15e2340c681069d 0x2ffe2eb8529056e))) (q (q (w 0x175c59b8b730a7d 0x1e8c2e387aa9803 0x220e44184d68f57 0x300e14a80851185) (w 0x252a602c52b0af9 0x7d4181494b852e 0x3026004800f180f 0x2dfa605c5af16ed)) (q (w 0x9fc1f684d7093e 0x1fbc30e864d0cb6 0x2ce05981830c06 0x1f4c25583c50ca9) (w 0x302c05987d90f6e 0x14c42a9840314fe 0x1454123826904a2 0x16642c38583069e))))))))) (q (q (q (q (q (q (q (q (w 0x9423884390896 0xefc024800b0046 0x81410485d7026e 0x12442da884914ea) (w 0x12ac205817e8167 0x1cc427580170e56 0x3b408388690f26 0x55c0aa81690166)) (q (w 0xd240c981e914ea 0x14c2059c189027a 0x4402180bd15ba 0xb640ae860b0b2a) (w 0x8242eb834f1492 0x16d40e88189040a 0x11c457483a482ff 0x5740038693015e))) (q (q (w 0x5fc032826904d6 0x212424881d10312 0x252c3308ad4815f 0x2241e2873282ff) (w 0xf163dd87150fb6 0xf1456a86611271 0x9d41ca85470f56 0x161c03780bd08e2)) (q (w 0x292416c815d0c16 0x4f41048193069e 0x12442da81d10312 0x2fba05ec8490a2e) (w 0x1a4c23885050b22 0x2f41a5806502ba 0x7440c480af0a3a 0x2be3a588490922)))) (q (q (q (w 0x2f62048a0115a9 0x2243c3835d1095 0x2f43f387150df2 0x14c43d58ae9051e) (w 0x16541128be70a2e 0x1d2c2eb82d90b0a 0xf162da82050412 0x44037805f10fe)) (q (w 0x41c07f846902ba 0x6240c980af01da 0x2be424849103a2 0x2d0416c85850a89) (w 0x9442eb834f1492 0x62610481d10312 0x2bc16ccbfd0f65 0x12bc24885b50312))) (q (q (w 0x13243a580b303a2 0x1f9c25587ba815f 0x19ec26b85750167 0x9ec30f880b10ae) (w 0x6263a58aa10d46 0x112e35f84ab0d61 0xa545e984ab0efd 0x196c13d84d70896)) (q (w 0x1416328864b0be2 0x14145cd898308e1 0xe441c485990b0e 0x149c2bd84030862) (w 0x29d42eb87ab0312 0x145c248874b048e 0x124442485b514fe 0x9a4127826d04a2))))) (q (q (q (q (w 0x64c0de835306a2 0x141605782090992 0x14142ccc4cb03d1 0x182e14b80bc8a0b) (w 0x115c0694655951a 0x4dc30386648cc3 0x64c20180bf09ae 0x1e1c5dd8a4a8c0f)) (q (w 0x1c1c3bf87470dd2 0x22430346558caa 0x3fc23483c516aa 0x4dc03480ed020e) (w 0x2fc05d80b7084a 0xac428e857b15b2 0x64c2eb8c0b0caa 0x212428b81c50e96))) (q (q (w 0x74424885b50cc2 0x17ec0e884af14fe 0x1324057850506a2 0xda40c18706815f) (w 0x135c33286391042 0x1d2c53a8aa10d46 0x19142218552817f 0x101c202835b0016)) (q (w 0x1ad435f80170806 0xa3c14986ab0d3e 0xda4455836509ae 0xf162eb86310cb6) (w 0x1a74205885b1155 0xf161e287ef0306 0x1aa40c1840b10c5 0x55405f83c50e0e)))) (q (q (q (w 0x1d2c53a813d02ae 0x2a843518882817f 0xf6c21843c58e96 0x5e41e289b50af6) (w 0xd4c123826904d6 0x29d42eb80bf0bf6 0x2b7c38c40bf8e96 0xf443c18384878b)) (q (w 0x11fc1f688ab0ca6 0xea4222864d0c62 0x196430187ef06ee 0xe162058183113a) (w 0xe141e8c13d1051 0x2fc254844b078a 0x1d2c53a859d1816 0x64c08d81bd14fe))) (q (q (w 0x2bc093830b0992 0x22436a40bf8b32 0x1be41ae87e6824f 0x31402f815c870b) (w 0x9b41398a49080f 0xa3c20183850af6 0xd9430c836909ae 0x110e2eb86310cb6)) (q (w 0x110c3f781830da9 0x110e0938a7b027a 0x135c1c2828f13bd 0x196c1b2861906d2) (w 0x1eea282c5d70c62 0x18622a9c6f9028a 0x1aa303cad510b2 0xe0406f81f9049e)))))) (q (q (q (q (q (w 0xf0c1ca84710066 0x2ec05b83ed07de 0xd42bd82270806 0x17ec10285d70562) (w 0x1ae2a98182806b 0x192c30380350e2a 0x17ec09385050fde 0x1d2c605844306a2)) (q (w 0x2b543c340b78326 0x1fbc326865b006a 0x1d1c3748a4b0c06 0xd4405b87070efe) (w 0x64c2578c0b0886 0x1fc448f40358e96 0x1e9437988890112 0xd43e6870f0f02))) (q (q (w 0x4b405f81d1038a 0x2bc185812f0242 0xd63a584c90326 0x102c057c5bd0d61) (w 0x196c26b8b05016f 0x2dc26b40bb8fde 0x16f446e40bf8cb6 0xfbc1bc8053003a)) (q (w 0x2fc32580b707da 0x2a34294873d019a 0x6140c185170c16 0x4f44d7874b0176) (w 0x59c1a480bb0306 0x1d2c6058a750daa 0x642fa8652803b 0x193432d847f045e)))) (q (q (q (w 0x11141d480ad0bee 0x22741a786030fde 0x64c09e81830cb2 0x46c48083530816) (w 0x4f44d74019852a 0x14a42f78b730306 0x91c13d81890c3e 0x112c1e282950032)) (q (w 0x16d453a859d003a 0x212460585170922 0x29ec3a58193037a 0x765b9834e8033) (w 0x6419b833f015a 0x9f200cc0350992 0x17c441088ab05e2 0x29fa05dc2950c72))) (q (q (w 0x11c200cc5990032 0x3fc5a940bf874a 0xd42093c15d000e 0x49c4d7812d815a) (w 0x14a4293851d15a6 0x21242da85170caa 0x2fec09641278922 0x49c19b833f025b)) (q (w 0x71453f84af1816 0x64c01a801903a2 0x103a00cc74b0992 0x1abc2558035862a) (w 0x1ebc3c687290f4e 0x1ec438587550efa 0x2ba093c4cb16ee 0x2dc26b86650176))))) (q (q (q (q (w 0xd435f40af943a 0x1cec3f687c10ec6 0x1b54057879f0fa2 0x15446e403594ea) (w 0x1fbc1f68c030306 0x19442ea80f501ee 0x233c05d8ba10c62 0x1efc3ab8791062a)) (q (w 0x25ca02ac40b0956 0x1d8c05d80af8ca2 0xf1420580550f82 0x49c53d80350896) (w 0x59c53f84cb14ea 0xd60c984cb03d2 0x50407b84050c79 0x60c0c284d7027e))) (q (q (w 0x11e423d87ef10ae 0x251c48f86310c6e 0x1cb43c886f1062a 0x2242de87bf0f6a) (w 0x101440c4055943a 0xa4414980b786ae 0x2f5449e84d709aa 0x1fbc318865b06d2)) (q (w 0x1d8c37f83151496 0x1f4439d87ed0f82 0x1b5404480550f3e 0x1562578c0b14f6) (w 0xd40e881c514fe 0x13241a481930032 0x128c0c140198e96 0x18c201ac0af1042)))) (q (q (q (w 0x126a05dc3690be6 0x135c26a8b45080a 0x1fbc42b8183127a 0x1912093c6310c6e) (w 0x135209fc4b30962 0xd9449e84d7016e 0x18c432d82910526 0x12b418a87ef0176)) (q (w 0x1cd43e787e50306 0x1d7c3cc85530f76 0x292a05bc0890df2 0x13dc3da85a3101a) (w 0x189c41b418989f6 0x7bc0f681bd84fe 0x151c29b8a5e83db 0x252c56a83c30942))) (q (q (w 0x229c42b818309a6 0x18dc12387ef0c96 0xd9c46186310c6a 0xbc604485d7052e) (w 0x135420284790bc5 0x52425185db09ae 0x1bac37a86e10de2 0x4fc0934357927a)) (q (w 0x50439687910bce 0x3dc1ab81891496 0x60c0c2893d019a 0x18c431b87ef10ae) (w 0x11c2093c31506ca 0x2fba09fc5090882 0x83413f414185a2 0x241c42082470313))))))) (q (q (q (q (q (q (w 0x1afa1abc2d11696 0x1ac21bcc6b10b7a 0x4241ab440f8b8e 0x2be05784d686af) (w 0x16f43df44418cca 0x2fba222c7ed0887 0x1b54044835786ae 0x1bea23fc4cb1816)) (q (w 0x64c23f449b8b86 0x6600c874b0992 0xaea23fcb7d0a01 0x16fc3e042bb847a) (w 0x172c35844b18b96 0x13ee5cf876c8967 0x64280c4b110c9 0x1d942e5877e8033))) (q (q (w 0xe0c1be850c8a0b 0x11dc26888f28a13 0x1ef229bc68509a3 0x154e3ee87b90b82) (w 0x572127c24f06a5 0xe122ccc005000e 0x5c22e0c3650c32 0x1f522edc35304d6)) (q (w 0x83c12285250a52 0x173c2d245e3841a 0x20ca2e7c3630baa 0x2e1a2f9c351138a) (w 0x15da2fac0090026 0xaee2eb857b0576 0x30222fbc0e50261 0x7e4603463d815a)))) (q (q (q (w 0x194e2648c0a8c8b 0xdec1078b7d0755 0x274433586770f6e 0x5fc18887bb06b6) (w 0x69c2e985d50176 0x2f842dc874b0112 0x16ec3dc872d0f6a 0x29a43db46558b7a)) (q (w 0x1eec31889d11016 0x1ee432a82f106ce 0x16f42dd8be10eae 0xbc63a58089034e) (w 0x195619f85291091 0x69c20480350c15 0x292c1af40358112 0x1cf430f82610bde))) (q (q (w 0x83c294859704fa 0x1cec3e887e717de 0xd43b183110d2a 0xb8c42485b50a2e) (w 0xd240d380bb0616 0x3e201ac0890922 0x19242fc8397041e 0xea41bb85e70bbe)) (q (w 0x129400d888707e2 0x9f40a481470946 0x1fbc405864b0306 0x230c425863103de) (w 0xbc43e0803506ce 0x22424881a70236 0xe9c1cb40358e96 0x9fc1f883ed041e))))) (q (q (q (q (w 0x2374324824700a6 0xd241ae835b06a6 0x4f43c8872d0f6a 0x6140c180f501ee) (w 0x17c4410864f01eb 0xdec1d586730ce2 0x2241ad866b0cee 0x3e6107872d0f6a)) (q (w 0x289c28b860f1149 0xd94185830d1092 0x18043f7866f0c62 0xcfc57941ef841e) (w 0x96c165872f16e6 0xd4c1a88a4104a2 0x7bc0c1813d0922 0x1ee44e887b701f2))) (q (q (w 0x69c2dc85bb17c2 0x1ed414980890922 0xa5c3dd87570e5a 0x1d2c00c8653006a) (w 0x22dc13f40f98f82 0x180c2f5861d05ea 0x91c45d42618c02 0x4f41af835305be)) (q (w 0x83c13081831496 0x2fbc3f089d10fb2 0x1d2c3b1873b0fa2 0xd8c2e385bd0692) (w 0xa440448491034e 0x9fa178c74b0526 0xdec12483ab0fea 0x179433486170cea)))) (q (q (q (w 0x6140c180f70292 0x27443ec820f03de 0x1f443cf8bef0fc2 0xa5c24887630e76) (w 0x16f43a582930522 0x1f9c17885c30b8e 0xd414b80f90b7a 0x194c0448349034e)) (q (w 0x4fc11440358e96 0x8dc01182d108ae 0x21242da8139026a 0xcc4183830501fa) (w 0x6424880350212 0x69c05d4019888a 0xd618a80890047 0x17c4410864b01e9))) (q (q (w 0x101426b86650cb6 0x7f423d84790c7e 0x69c1ac85d50b9e 0x1e4439687b50112) (w 0x1d5c3e080350526 0xd600c874b0ca6 0x145c30684790b4d 0x10143db85130c8e)) (q (w 0x8341078395072e 0x14c13f83f107da 0x33407b800300a2 0x215c0c18185127a) (w 0x1fbc405864b1006 0x59c31886330c6e 0xc5401a812706ca 0x1ed439687910eae)))))) (q (q (q (q (q (w 0x2241a481a70bae 0xe3a580190ca6 0xd62f88821104d 0x69c05d83151355) (w 0x143a029c74b0112 0x83c2d187d50a2e 0x18041308803041a 0x13b453340bb8bae)) (q (w 0x83410787d501eb 0x2904123862f037a 0x2ec0c1813d06a6 0xd7c4e282e505be) (w 0x1cd43ed87e302ce 0x69c2eb80b70f9e 0x2de044859d0692 0x200c22089270b45))) (q (q (w 0x2ee2eb86011042 0x1f6429083a31575 0x2dcc0de820d041e 0xd4c2f9824704a2) (w 0xb7c05d8183027a 0x2e941af82dd05ca 0x2fbc3e887e102ce 0x13240d3817d00aa)) (q (w 0x16f4044859d0692 0x171c2e180b70b8e 0xa4414983630b7a 0xc029828f052e) (w 0x14e00c874b0ca6 0x14c02ac1f103d9 0x1d2c00c86530112 0xe5a029c0031356)))) (q (q (q (w 0x185c3248249118e 0x51c0a485e50bce 0x8c148805506ee 0x24f425280f707e2) (w 0x192c42b8183030a 0x18c431b87ef1016 0x69c18a83650b8e 0x14c4d580890692)) (q (w 0x1d2c00c86530006 0x2240d383568007 0xe32980030e96 0x6619182c71655) (w 0x7da001c0030a01 0x8e1a7887f130e 0x1cc2029c5d713d9 0x16d202ac15702aa))) (q (q (w 0xc53f40b796b2 0x2ee2eb8a348007 0x3de0d981bb0d35 0x3e6174822303f5) (w 0xc07ec4cb0da9 0x49e2cb85b48007 0x15344b6413f866e 0x171c3f041478bae)) (q (w 0x2ea0a4cbd70f82 0x59e5b9800f166e 0x4c32041bd899a 0x18ba0f6c00f0012) (w 0x7be00780090026 0x7f62c582d70b19 0x29ea130c5971625 0xb0417d40038006))))) (q (q (q (q (w 0xf5a16bc34f0527 0x16142d942dd928a 0xb960cd86e885bf 0x2dca178c1570e49) (w 0xc3611e82f584d2 0x1a72188c5171091 0x218c52543378816 0x69434d433f895a)) (q (w 0x171c3df43578336 0x103c35c43598fbe 0xd7e5b0871486b7 0x17c4410827d0306) (w 0xdde0ee837286c7 0xe5e23384590269 0x11c21d3caf70e31 0x4c31e43a988ee))) (q (q (w 0x82415f43ab8416 0x293c34e43f1840e 0x71c1b8440586ae 0x1eb414c86ae881f) (w 0x11e62df87b08883 0x1faa23dc409067d 0x1dd22e2c5c50b7e 0x16e62e287790b72)) (q (w 0xdca2e2c1dd1361 0x74c1b945cf838e 0x2d0451188a08bbf 0x4b4128854f0a22) (w 0xcf419c83330bae 0x173e2e785df06de 0x6f60e38a3d0379 0x17bc26b8183066d)))) (q (q (q (w 0x9ec52b861f0cca 0xd3c1a88247027a 0x29d45f78c0b0596 0x64c09684af14fe) (w 0x6f4147892506e2 0x17142e782b5055e 0xc3a581490a02 0x2cdc5b980ba866f)) (q (w 0xccc09689c50b8b 0xad415781bd066e 0x140400181490b9e 0x9445a08bca837b) (w 0xdbc0ee82bf066f 0x175c492840f06e2 0x6f428080030292 0x171619985c48b9f))) (q (q (w 0x2c3c28c85bd0f6d 0x19ec13e85750fae 0x19443258a8d0be2 0x2a8460583eb87d6) (w 0x2c541f545e594ea 0xe542f287a50f8e 0x41c0bd81290066 0xf3c0fc884507aa)) (q (w 0x2ac53a83c306fe 0x554288834f112a 0x9bc13882ad1796 0xa3c2e289cb04a2) (w 0x175c0e989c50bbe 0x173c19e83330996 0x5243a58501037a 0x132c09641298006)))))))) (q (q (q (q (q (q (q (w 0x226460543eb8666 0x11c41ca8a7f1542 0x64c0ee812114ea 0x151440483730b12) (w 0x27242578be91796 0xccc28885d71682 0x4a41f58251069e 0x1d2c0a485cf0996)) (q (w 0x4860de85010006 0x1992094c1dd1475 0x1b5425784d7006a 0x2a1a01aca751542) (w 0xe5445385130fee 0x2c54525889d0c06 0x1bcc35987b31112 0xd43d2870f0f8e))) (q (q (w 0x29d449285d71092 0xdbc14783710326 0x4a41b7823d0466 0x6f409083390996) (w 0xd6001874b0a02 0x4b2090c1970de5 0x175c59582c5066e 0x1404492840f06de)) (q (w 0xc01a83290292 0xca4578836e837b 0xe0018035037a 0x57201ac23306dd) (w 0xa0dec35110fe 0x68436540038992 0x6e43614329834e 0x27744ab4337834e)))) (q (q (q (w 0xc8458c43eb8bae 0xdcc1b882ad0566 0x24397451183ae 0x2dba2e2c013001e) (w 0x6940d08699055a 0x21fc58d83048b9f 0xdc40f28b4706a2 0x66c36045df86de)) (q (w 0x6b436f45e58342 0x1eba2f2c5e50d86 0x11ea2fcc6cf08fa 0x5ac3f9447b8112) (w 0x18360eb8a3e8c17 0x183e39085cb0b89 0x17c44108bcf04f9 0x1af423e86988c2f))) (q (q (w 0x135426b85f90816 0x18fe28c8a028c7b 0x144c38b871108fa 0x175c23084690b6e) (w 0xab45c74469860e 0x29c4306869c8a27 0x12ac306873c8c8f 0x136426a840b0896)) (q (w 0x1b7423e87ec8c93 0x144423e8b6e8cc3 0x144619583210c1a 0x19a62e2860d0d61) (w 0x136426a84ab1609 0x2f4417583aa8ce3 0x19d64c489a1055e 0xf143f386170a6d))))) (q (q (q (q (w 0x19d455084d70956 0xa3c53a867108ee 0x19de30b870c8a6f 0x1a4e5bb840b0d61) (w 0x134423b86750f75 0x1a4c34284d909ae 0x134653a828f0cee 0x135422584bf0165)) (q (w 0x11dc33a8aac8167 0x2ab225fc69309b2 0xc25f80b309a2 0x177a059c4cf04ee) (w 0xc05984bf83ae 0xdc428084cf04ee 0x12ac33040b386de 0x19c429b84d18c7a))) (q (q (w 0x12fc26782770006 0x133c13b80030166 0x13241b783710a02 0x12fe34984d88167) (w 0x19a229bc2b903dd 0xab429b46698162 0x12fc33484b48a6f 0x9dc0018aad09aa)) (q (w 0x2cc1958321099e 0x13462688670897f 0x2a8c25586490f61 0x2c7c203464989aa) (w 0x9b413985991492 0x26dc2bd812d0bf6 0x135c3fd85370806 0x14442fc8aa315aa)))) (q (q (q (w 0x175c25f84d10c92 0x140426782770006 0x1324059832b0642 0x75c00185de8167) (w 0x295a203c27706e2 0x2bd225fc8a3048e 0x7e2288c28f0c2e 0x55c384820d1692)) (q (w 0x2fb430b827d059e 0x12fc28882bf10fa 0xc2038a7503ca 0xa3c1b885f104ee) (w 0x79626784c906de 0xafe09e81830e19 0xd441688bd90f81 0x199441082bf080f))) (q (q (w 0x2f7225fc5010166 0x1446538818501da 0xd444e582d10fb9 0x4f40c18ae08a6f) (w 0x208425f85110a6e 0x2cc33281e50642 0x144225fca750a02 0x18343238b790112)) (q (w 0x19940f283211042 0x12fc05885010166 0x60c0448b768163 0x2084203813d0e1a) (w 0x79628080b30cca 0x4f41a882d10935 0x16ba203c1831496 0x79457084070112)))))) (q (q (q (q (q (w 0x2cc33288210162 0x2092058c4c90a02 0x17c4410827b057e 0xc55684d90cca) (w 0x1c52059c4cf04ee 0x185c361869d08d2 0x2a8405984d10cca 0x133c13b800314ea)) (q (w 0x8f44e68a110992 0xa3c15982b50466 0x2c4103832706de 0xab434e40b18a02) (w 0x173c3618a71036e 0xdc41b98321064e 0x9dc00180b10326 0x75c56440b1899e))) (q (q (w 0x75c1ba40b38566 0x1ec40448a4a83cb 0x16f433042bf8dfe 0x1fea234caad080f) (w 0x135426b85f90812 0x6dc361449b899e 0x68434c44bf834a 0x1ac225fc4bf0d3a)) (q (w 0x9f2288c7a3010a 0x1eec35885110532 0x29ec26580b08a6f 0x5dc22a80e88163) (w 0xabc55045af82e2 0xab41b645cf855a 0x75c4d845df83ae 0x185e01389068bf7)))) (q (q (q (w 0x191e1fd850b0b21 0xfec22e85071341 0x2fd2283c32b060a 0x134422587c1155a) (w 0x2b45ba44d18c7a 0x52c3e0463d8642 0xf6c25d414b8ef2 0x81c59789548c93)) (q (w 0x19c61908b748cd3 0x19c44ac8b3506dd 0x191a33ac2d11722 0xb4419589530a0e) (w 0x45c0fd45078bb2 0x2e9c1a880d50c8f 0x2ca42838af9166e 0xba2283c2d10cea))) (q (q (w 0x241c1958b2d0a16 0x141c33bc2d1060a 0x191a283c6750bb2 0x2c8c4d04647821e) (w 0x8dc598830505d2 0x141c19389550432 0x140416886751652 0x141e1b080b104ee)) (q (w 0x2ca233ac96f0aa5 0x81c5b24693858a 0x25642a94695864e 0x141e2838bee8d3f) (w 0x2cea355c96f0b91 0x1abe007820b0012 0x1bf223cc4790ed1 0x1ebc3f287bf08f6))))) (q (q (q (q (w 0x1ad62c0877288f7 0x11bc23a83b10939 0xc0c01a89528763 0x206c1bf83fe806b) (w 0x5d21cfc39f0ace 0x14841ee43ff83ae 0xd5c5dc85f487bb 0x5143b54357834a)) (q (w 0x14744d045678dce 0xfc61f889ce8d73 0x11bc09a844d01a5 0x2342370c1091656) (w 0x19ec2ba46eb8a32 0x1bee0ee83708deb 0x2be2390c19306e1 0x27342ec86930a16))) (q (q (w 0x2cda394c95905a2 0x2ca40fa8af9174e 0x25644e68ba50cd2 0x20fc13d473385a2) (w 0xdb60e9836c8e6b 0x58a3b2c25b0c89 0x4444cc4163800a 0x1db655c8b888ed3)) (q (w 0x18f23bac5cb0de1 0xc9c1958ba50402 0x31c1dd804a8c7b 0x9cc5cc404b8182) (w 0x1a8e13b86a2818f 0x2db23c6c10516d5 0x156c49d47998206 0x93e0ab824e8f4f)))) (q (q (q (w 0xf1a3dcc5630ff9 0x14941f543c78ac6 0x5460df815087d7 0x2f420dfc0d7164d) (w 0x175c52c45258a52 0xe7e264839e8f7b 0x2aba3b6c4cb0ed9 0x7445da47cf871e)) (q (w 0x1f6e0d18ba08fa7 0x214a3eec32b1421 0x1f860e387df8996 0x2fc23e7c3870f9d) (w 0x66c19f47e38336 0x1fae056834e867f 0x1d923f8c38f15a1 0x242c33447659392))) (q (q (w 0x1ccc32289e702b6 0x25ac5a782d1174a 0x1fd61368b728e67 0x1ac43df86eb0f75) (w 0x12cc35346eb8f6e 0x1c2c2a487128967 0x1a741af8a870ae2 0x124c35c435f8e32)) (q (w 0x15261c0858a8927 0x7e2353c1510e61 0xd4c1a78a4902ae 0x1ac40ce86d08e27) (w 0x67434d47fb8e1a 0x203649686c28ffb 0x206638c81950dfd 0x1ff640681950ff9))))))) (q (q (q (q (q (q (w 0x1f76103823d0fb9 0x223240dc7291669 0x26e2412c2110aca 0x209e2b282571392) (w 0x101435981210e1d 0x14fe2b2853e8243 0x2cb42af866912a5 0x25bc17485d905a2)) (q (w 0x20de0ca86f29053 0x1c5c388851906bd 0x1a4c57c435f8e2a 0xde241fc2d105d2) (w 0x227c425ca8d0532 0x29d41b1868506be 0x64c2838a7f03c6 0x3b4485813d0e96))) (q (q (w 0xc140fa820d06ea 0x273440d8733169a 0x250c5c88671169e 0x17641688ba5107e) (w 0xe2c4b3435f97de 0xe544ca473386fa 0xa0c4518af89037 0x2cb42ec82d1139a)) (q (w 0xd7c54e82e90aa6 0x1a7e34f835f8a02 0x2be459b8ba70c79 0x1a4c3948117021e) (w 0xb442b486770cd2 0x25642e489590bb2 0x23f21afc35f0d3e 0x108c4478acb11d2)))) (q (q (q (w 0x18f64df83928847 0xd7a334c13d06a5 0x20a42e446778cea 0x1cdc1af867712de) (w 0x262c4a9435f86be 0x1b7c0d4869c8cef 0x1a7234fc7fd101a 0x18fe38b870f0c7e)) (q (w 0xd3a394c2a306e9 0x2dca140c3030502 0xe0439947378496 0x2ce41404387870e) (w 0x1cce1698b4c8503 0x2c5a3fec08d175d 0x11441d8480d83ee 0x27dc169810f0b1e))) (q (q (w 0xc7c40243b1887e 0x1c9431786c5100b 0xcdc383462f89ea 0x1b40f348298652) (w 0x1aa2064c0c9018a 0x56450341b7836e 0x15540dd8096907f 0x2a140dc86c4812f)) (q (w 0x64c04b818d02b6 0x64c414883f1052 0x27341418900812f 0x22c45558b2d15f2) (w 0x2be22aacba505a2 0xb4448582e913b6 0x1c92429c15b107f 0x42c42987990372))))) (q (q (q (q (w 0x25e41480970d1a 0x42e167810f10e9 0x199441081810da9 0x4f40ab84b509aa) (w 0x1d2c234862f107e 0xec443a80ed022a 0x176416880970aaa 0x14041af84cf17de)) (q (w 0x3ee0e280fa812f 0x19121d8c1090e81 0x18be5d281fb165a 0x17642aa81090d19) (w 0x25e280809717de 0xbc22aac2551695 0x1c1c0cd86e902aa 0x171c36b42f1950a))) (q (q (w 0x1b5e0a98a528b8f 0xd4c1a882cf03ed 0x56c0ab86de859f 0x5640a986408e83) (w 0x10de21b83668f33 0x23c1e6856307f9 0x6de0db86ca87fb 0x74607181d10261)) (q (w 0x2d72172c2e50e0d 0x19c2aa855309e2 0xec4362455580ca 0x80c08d83468763) (w 0xe1c1d8864503fe 0xb3e00a82ce870f 0xec62a982571491 0xec448c88b10bb1)))) (q (q (q (w 0x69c36f43b181ba 0x1c42172c2e50366 0x13aa429c785034e 0xbc40aa8859834e) (w 0x2164392485b85ca 0x10e02180c290b3 0x1fa23fec5650ff9 0x172c2e187771216)) (q (w 0x1efa2e1c7bf06b2 0xb3c3f4c7770b96 0xb3e04b85c30c86 0x170e0ac815b0c85) (w 0x55c3a4894308f5 0x42a1acc3590aaa 0x1c5c1ac86430762 0x1fa404b82cf0b86))) (q (q (w 0x54432142cf812e 0x1bf435e8717029e 0x64c0d981bb034e 0xd7c04b8789059e) (w 0x42e0858386812f 0x157c1538211050d 0xa1e2a78a54829f 0x19d434186ab012d)) (q (w 0x25bc0a442cf812e 0xec61da83a486b3 0xf0223dc83f0c5d 0x42a022c52b008a) (w 0x133c1af88cb153a 0x13c42a980970ab2 0x2d2a278c5b9059e 0x3741c3855380ca)))))) (q (q (q (q (q (w 0xb3c267835f1232 0xb3e2e482e909e2 0xb3e167896f012d 0xe1e0dd81b90d31) (w 0xbc40ad81b30f31 0xb940ab885a85e3 0x155637184ba89e3 0x3dc37481b10d51)) (q (w 0xa3411c873681ef 0x16544a6428b8516 0xb4e1698ae2851b 0xfda226c44d0265) (w 0xd1a1bfc37d06fe 0x7e432283090206 0xd1e10181ff03ea 0xfde30c829710d5))) (q (q (w 0x220204fc09f13e9 0x16e654c82d102b6 0x223a2e1c29b0bd9 0x18be00580150232) (w 0x1224243879d0725 0x19162448b808c87 0x1b8c4b488ef131d 0x1aae0d786988ceb)) (q (w 0x1a6a39bc1131331 0x27f23a4c1ab036a 0x1aac3604799821a 0x1e76100880c8d57) (w 0x1e72080c1011191 0x8ec023479d83f6 0x5a023c57d0782 0x73c27047e9836a)))) (q (q (q (w 0x114c4be894c901b 0x11aa41fc4890892 0x56c2b5485b875e 0x220612d81f690eb) (w 0x4cc09c82ed01d5 0x1aae3a486aa9107 0x1d3a2eec5dd0e9d 0x1c1c3a387851716)) (q (w 0xac0138472910f 0x68c0cc869a911b 0x11cc44683a49133 0x192241ac115106a) (w 0x2e1438746498fe2 0x1dfa25fc4bf0da6 0x67c369489d834e 0x227438648a18f02))) (q (q (w 0x1b2c0ca8706913b 0x67c36048a58dd2 0x22ee45f877e916f 0x1dea45fc0831085) (w 0x70c42f48c3833e 0x1b8c26048c79452 0x233e4bc84ed07c2 0x23461c6838f0975)) (q (w 0xe1c36981b50d65 0x23760dc8730870f 0x1552479c89d0f65 0x15564bc84ed07c2) (w 0x218e20588631301 0x239a33cc3db0cf1 0x19e247ec3db07c2 0x2cda480c3d51796))))) (q (q (q (q (w 0xad4157836b024e 0x15641f086790a7a 0x1c06b80be824f 0x20d40b183a4817f) (w 0x58e08a8473158e 0x13921b5c4e909f9 0x70c26184298852 0x12e457285b089fb)) (q (w 0x27bc24c4835896e 0x247e265894d0386 0x2e32493c3311655 0x1262496c1a101e2) (w 0x16c456383b903b6 0x2b221dcc4c3129a 0x258247bc33b11ee 0x15a44d9493b911a))) (q (q (w 0x10a217fc5b705fe 0x66445b493d83b2 0x1e8c20487ba916f 0x1ca619c8728928f) (w 0x74c5dc8753166e 0x254e1ce882c9297 0x1e0437981990e1d 0x21c40c042e585ca)) (q (w 0x255e0718a0492ab 0x258638584090e29 0xdaa4b3c1171385 0x6dc3c0436b87d2) (w 0x3c40a641b7870e 0x11cc016822487d3 0x1584276839b1382 0x10a60f18428805b)))) (q (q (q (w 0x17f637585fd0a6d 0x2552375c92d0da1 0x2e8c25f496b81e2 0xc375496d8326) (w 0x141c16c46eb8e96 0x25e60eb8ba292e7 0x19124bec2b31591 0xe2c5d284bb0986)) (q (w 0xb444a8438b8712 0x21d434c46458cc6 0x21d60d581af0d8a 0x19043a0856b0e91) (w 0x1d060be88750d82 0x1d2636181ab0dbd 0x44c0c780910d55 0x1aae53584c30e82))) (q (q (w 0x1d0645288b70e91 0x130c47e88e912b5 0x130c22489768e93 0x241c470868c90eb) (w 0x17b245bc115114b 0x1b741bc831f081a 0x23860c981c9039a 0x150c253836b0ae9)) (q (w 0x91c32b866f114e 0x1cd42ff86010c06 0x1b540a28089057e 0x1f64587829711c2) (w 0x1ec437f87ed0f16 0x252421c85bd151a 0x130c254819309ba 0x1404448874b0e92)))))))))) (q (q (q (q (w 0x21d426083e107aa 0x2b1c25e8149119e 0xdae2618ac0857f 0x12f44678875057e) (w 0x1b7221cc149158e 0x2b0423b848b100a 0x2a343f6878b0fb2 0x1d2c3a484c30b7a)) (q (w 0xf841ea85011122 0x52446788750982 0x129e15f8ac7097a 0xdac24586ab14f1) (w 0x1d04245843889bb 0x140415f84a709ba 0x2b1c0a488cf10ea 0x222c0c542bf897a))) (q (q (w 0x1c34368899b020a 0x130c0cc81ab035e 0x77c18f86d08873 0x2edc2e686b10b46) (w 0x18d440188a715ae 0x14640c98b970c66 0x1b8436841df852e 0xc2c18a831f0eae)) (q (w 0x17342d085a308ee 0x18d440188a715ae 0x77c21c8b970c66 0xf54448874b052e) (w 0x1eec260851907c2 0x233c3a488750f6e 0x1bc43bf835d0292 0x1e8c3e0876b0f7e)))) (q (q (w 0x130c56384b1057e 0x20e41b841df897a 0x15bc27f82c109d2 0x1a3c344862b0cda) (w 0x1d8c10783190b4e 0x1fb43ec8b0f0dba 0x11dc24585bd151a 0x130c1af81cf06d6)) (w 0x1d2428088910e96 0x13041ea83e103be 0x12f40a488cf10ea 0x2bf958e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123160269013145),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,133602945179801),(14,842272098311569576),(17,7158178974896976445586),(22,601709892007992852996823629998),(26,8486371569801828384942),(31,65289410570967669760229511),(33,62871558931738411075223692),(34,40047374898444427758836872034806734993),(35,40047821160975727666214591715507044486),(37,435805674616520401644369838214),(41,8892389112049942503569),(42,8264983604474263158880),(45,6494024117452704669832),(49,1071985919098216587),(52,8781713157805590560972),(53,86447051242224483244957710),(56,6383294111765882896523),(61,66498447125093785481150608),(75,74962256289212361784475745),(77,8191286726563405881489),(78,100617260753031),(79,71939757236698559762653323),(85,927837191354318991),(86,98968060395688),(87,1069686582993772866731728175118),(88,1004403328727646255),(89,1121502421430018193),(91,75263602219316446341030067),(93,8670987650768647307402),(94,34155991763780352463994912),(95,69521204567150204940607635),(99,16108069005),(100,37222603098597377640259602120770150536),(105,116560246309013),(108,8191327255111224582282),(122,8966189605742276034695),(123,864776900026572833),(124,8634098644228005576842),(125,8191196629278802469009),(126,1826846),(128,932333094467477639),(133,41210733378205472011446499862268428422),(144,1008893188419747873),(147,41377150591097325381933436711313350817),(148,106114214731921),(150,6899893026069574566044),(159,1121529912375025817),(160,12550856883),(161,85765866643483),(163,8892389112049741201553),(164,234),(165,102262903136283),(166,14206428078128464511811598),(167,1085468127255675049),(168,999886538987937931),(175,102265185861787),(176,1013426478418354370),(177,38219808120983128976112169268704149650),(179,8670974130622171545768),(182,121508115734677),(191,279807093454708262015361998880),(195,9187577560622870315190),(196,1360178899841269774),(219,1008911879848984609),(222,842270997457633426),(223,12550594707),(232,55616380669045303061651592),(239,74962366929135612041101468),(242,869295894964707473),(246,810742502202245148),(247,1080962878159519856),(250,873790146729820294),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(254,9003105606937009897652),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(261,107214464712872),(274,71939609680754869359984774),(275,1035927981531660455),(276,1035923583082487942),(277,1035927981732978822),(278,1035927981531652230),(292,10994736881380184383498),(295,102815948316811),(302,837765199746654346),(303,1053937981860438154),(304,9187573055923462537397),(306,16616688737389691836617105506075492358),(320,56524071293059089365827752),(322,55012618834602977764950150),(323,9150670557278186627245),(325,71937986182618902122774670),(326,75264598469620858474897608),(329,1396214294466838550),(349,596758433787095266784433242256),(350,4868293345967603203088656224075916),(351,614091709883478933838488633435),(353,2312442300355490579888528234397714),(358,1099011913835520147),(359,9150621010532305518689),(361,133605830877331),(363,11437823592292419944470),(364,15705309280),(365,75263823598263028034232470),(366,4929214864178786508055403566620806),(367,9187573050975391776947),(368,4316799350066922192914),(370,1008911880251736097),(372,15705358563),(376,58035339139943329654644769),(378,98967926169768),(379,16926990841650492131688462),(382,71937986182620551457398954),(383,616564265785070723021783244998),(390,128105185681579),(392,136901546942569),(404,864774697848676383),(411,711652310518341665),(415,3579078221848289452046),(419,614076899472173896322188918918),(427,477896845173195353846318374943),(428,1974494),(429,15704653840),(431,136354341593271),(433,8782877617357913024862267493269518),(437,1013428677642551452),(438,869295894964707481),(443,106114684493969),(444,1179664),(445,194621209395299),(447,1071978771065200835),(450,1080949679992610877),(451,1008889889078911009),(453,16309264579),(459,8228198217561643622548),(460,4868367632043137990955483775762574),(463,1040450825162973326),(466,1035941177416278150),(467,1008893188419584033),(468,115462009700441),(469,828762948831117480),(470,72846082666534655126831298),(472,1035941177348661382),(476,5050924178592472893720099909288129),(482,86867928915998),(483,1085496716705767594),(485,1884262),(487,113263389532298),(488,8117409660680814100507),(491,1071985919098724522),(494,72846562335929811732889769),(495,435806883542358030672054009992),(500,136187610749469958703415500814),(501,1121523315976691881),(504,75264487577461392254812304),(505,8818557095910674391200),(507,34154552733070276633559054),(508,936862535504150670),(509,1121502422369714342),(510,8670969628123867521163),(511,8117436673482283974801),(512,96718234826095207838384153),(514,711654512695975969),(515,1116976276981899353),(519,106115221414041),(521,8302012229201295851673),(522,596759038582145557614388707462),(523,954878033860771985),(525,133605830647955),(528,1085491219483205826),(529,8302034747196278227089),(532,8302034751047320739985),(538,1085496717980573866),(539,19647258394225192691089440),(542,122060086124691),(544,8855364976073895190575),(545,16644022392),(546,2031736),(547,1071970520835145863),(549,79171347521552),(550,65289853522512868277403784),(564,136349643186265),(566,8191300236812263563411),(572,13825949774),(573,614091710215434752724690944134),(575,31435871654537908059422734),(585,5050916749441153720920254195441847),(586,8302034753245873905809),(587,1121530461929537689),(588,75263934305757314929655965),(589,871584749913088801011032358944),(599,15033663581),(600,59),(601,12483428368),(602,10469777501),(606,15034196124),(607,1008893188151312417),(616,106394622638973023098249248),(617,12322934001327489499150),(629,711649014735487006),(631,8929296117045168758982),(632,58035339135439730027274273),(633,119311240405195),(634,1035908187906162790),(637,15033909344),(638,8302007721200400441489),(640,186),(642,12886425664),(643,106115153797167),(644,130857454854339),(647,8966189605742343676070),(648,927820694115704847),(649,106114483216529),(653,72846562277375322143342768),(655,72846525446946367144100034),(658,75264524651099022461124785),(667,91282754745880577390796838),(671,1062978719843737770),(676,134156727894211),(681,1094477526070419595),(682,73450914551758039910301890),(691,837755296490446875),(693,1013397337668722827),(704,16107044923),(716,86871888846983),(719,1020099166546597742856454406176),(722,36574286124867380446691360),(727,54407565547911714012545164),(732,8965959893569145757830),(736,96722920708922994317451296),(737,34155991687204313848086545),(738,98967590600794),(739,128653061742616),(740,1917114),(743,7600927850414807457873),(749,6899861494274374975636),(750,9150449851754151936057),(751,869295894763380881),(752,11031603344631304355874),(753,5050775606442694630595751628365863),(754,711654513232846881),(755,15089733908562725388294),(756,1022417731398590602),(757,3449143),(758,34155991687204313848217632),(759,3514655),(760,3547439),(761,73450914385104508437086342),(762,810742502202146832),(763,55617266144289887205113992),(764,9150512885652569923662),(765,132504104444049),(766,5030631862445306582642094474911782),(770,9187573042176412975271),(771,279803768724178326555694850080),(772,14647165183078376472610),(773,8892326045160135958683),(774,106114483200145),(775,102266662387880),(776,1004405532986228875),(777,515045322516393907422360887311),(779,8965959893569615552647),(780,11806425149669892284448),(782,3481903),(784,34155991687194967395319822),(785,869297544836251801),(786,3383607),(787,2548015),(789,3547447),(790,106115221545129),(791,999906331875066008),(796,3547457),(797,3579082724901046706193),(798,69823657410007643719303362),(799,41210611520316187947307356373102362654),(800,702641815480746012),(801,1013429227398725752),(802,614091710215610409055291891886),(803,124806851911818),(804,1008927826593300624),(805,3383631),(806,3481935),(807,3514703),(809,1826894),(810,136905372278937),(812,3579064710499651502097),(816,1116976278793887833),(817,1099011914909311159),(819,134156727574675),(820,12550750235),(822,3383655),(824,8965986916268032540844),(826,614091710584599346372012646600),(827,8486331036855090684078),(828,1085498366912733360),(831,1360165705768886314),(832,1053945129088696492),(833,133603213631642),(835,1035943925054292115),(837,36573843403009611417452576),(838,73450729886136376067539078),(840,6899884011172933025930),(841,1053945129424298158),(842,9187568552321285021865),(843,2892111),(847,711654513233231905),(848,34156139261156903793066016),(849,1080969473349263407),(851,554664238849610735929219137632),(853,557129540864162369318439886881),(855,98967590600871),(858,16107651184),(860,9187564043225643098295),(866,684627416971264024),(867,1116992773347090489),(874,1294366),(875,8191228169869826711709),(881,133605831188693),(885,37222907290156548168610317812663509023),(890,1855545175863590960),(893,106115221364881),(896,133605831123122),(898,38219077798237607464932362195090923552),(905,873801143456866438),(909,783706608773414958),(911,819735405792378934),(912,12953518113),(914,864771402066083904),(915,24181431311140196295327758),(916,869290946692645017),(917,927821796849270862),(919,80273610948698),(920,1008886590141939808),(921,133603012305043),(922,14508844018487257410519054),(923,999887088877969543),(924,1013431975707648145),(926,98967590600828),(927,121510599205058),(928,864778000343957537),(930,8264925050529462878257),(931,7600923336362504347663),(932,5030634339837428236496216123834562),(933,1425454),(937,106114617548960),(942,128655075008566),(946,4868367635366392556164171904991366),(947,127007553347786),(948,8191178615430451437703),(950,824246703410528401),(952,130857387450534),(954,10469466140),(966,87421308977176),(969,707150362641645626),(972,1094496769738530963),(974,72544330885509411087925382),(979,1085494518957400233),(981,15705161806),(988,8670969627573977489550),(990,67404772608979124358602918),(996,1008906933858443360),(999,9187564047074537840816),(1001,8302034738949739716753),(1003,9150620988537844391975),(1005,2398328957001978265617),(1006,9187568525932334817449),(1007,87971601784974),(1008,106113543643278),(1009,3579078226246335963158),(1012,44131105699797613446176793),(1013,842272097908900008),(1015,3383583),(1016,1008923428546789520),(1017,132504104575136),(1018,130304208887976),(1019,9150621011627119288416),(1020,8486502188486216564879),(1021,711652313672663073),(1022,1058442681200550027),(1023,19647110820264355939139598),(1024,12550815771),(1025,3449209),(1026,299615645461891771488432029721),(1027,1094503917638443206),(1028,119310703411353),(1029,3383599),(1030,8302034753247350628511),(1031,1697874653785276430),(1032,299615645461932312132019552281),(1033,36574286124865180886564896),(1034,1292586425275514912),(1035,13023757126250176700438),(1036,711654511353274393),(1037,122060286779415),(1038,100617260703894),(1039,58640023505268317957251218),(1040,3547423),(1041,11142297321521979711530),(1042,8670811988390934077609),(1043,1080993115735982255),(1044,864778000075071521),(1045,8191196629828961018006),(1046,999911280751091847),(1047,10552240204141474078734),(1048,1008911880251637793),(1049,8965991420966902775942),(1050,616567892562525062759924121757),(1051,8264843959342521901081),(1052,1117026313418776754),(1053,122059818082454),(1054,1085496714558021771),(1055,75264487721597473199349960),(1056,11179569179656989171726),(1057,10551974489564368805902),(1058,1035929631336022183),(1059,1013416029701980302),(1060,136904768422041),(1061,131951059410991),(1062,1949921),(1063,1085491219751624864),(1064,999905230819901593),(1065,8486367051903113371681),(1066,87971601793177),(1067,3514721),(1068,58034269170230913495998497),(1069,999917878626623689),(1070,1085473625417785504),(1071,8892344075504450085024),(1072,24181431311148993462222862),(1073,29319845682366284873023505),(1074,1523770),(1075,195),(1076,80273610948732),(1077,1445681871819423758),(1078,19647073926779507122053142),(1079,1292563332980850710),(1080,1292563883072208918),(1081,1400637078378823694),(1082,69521536658086976307134658),(1083,15503966383),(1084,9150593972441799458873),(1085,8191286716664982528139),(1086,869297544769192109),(1087,12550815883),(1088,8670843515787013144710),(1089,534854175943384603354314457224),(1090,1589797059895279630),(1091,38219483530618670629929661365341126678),(1092,1008892084880662555),(1094,122060287369351),(1095,14899765398),(1096,1062978718233223343),(1097,132504104665263),(1098,1094504467595583658),(1099,19647258394225192422604814),(1100,702640711069343775),(1101,2744607),(1102,864777996384026657),(1103,14508844000472858901004302),(1104,8265006119719660691487),(1105,102816619602090),(1106,601708380518649903841692467350),(1107,3481969),(1108,131957301846188),(1109,11806208971939372072977),(1110,999886538988011673),(1111,7084382987553988771984),(1112,16040878255),(1113,1035927975893524519),(1114,12550750259),(1115,601708380518649903841692467359),(1116,65289669010057027776749704),(1117,864774697849143329),(1118,1013428677173059743),(1119,86441775126610894857117713),(1120,13872496542762679066649),(1121,878307482668359705),(1122,132504104665257),(1123,596755109204256398397421117597),(1124,932333094467453063),(1125,1071985919098314891),(1126,8264857500385557954656),(1127,73450914551756389636128924),(1128,15034196169),(1129,1071952929991499918),(1130,842261101920067731),(1131,1013416029702013078),(1132,1085491220020134095),(1133,837769598330101899),(1134,67705232969259177191153689),(1135,121510599155912),(1137,122059885191318),(1138,1013431976244854934),(1139,74962293209729256948105416),(1140,123709622419650),(1141,1058448728715903115),(1142,1116998273120706712),(1143,121510196502728),(1144,9187568552323835470040),(1145,1008911880251195425),(1146,9187577558973267247304),(1147,1121515067424448672),(1148,8855306449626147848336),(1149,515043509754858294182025461899),(1150,74962293205222907937661128),(1151,9150454355355659141272),(1152,8892402629446767059117),(1153,8191075032088930558091),(1154,8539496118570289373311757392994342),(1155,1094477526070509718),(1156,1013431976446238880),(1157,8966176068551893532811),(1158,1013431975439237276),(1159,72543851211628798608523421),(1160,15503966415),(1161,1013412731167121555),(1162,136905573990569),(1163,29319845722898681519357974),(1164,1094498968359362743),(1165,8302034753246612430993),(1166,1099011915513651410),(1167,5050924178592472893717349653536925),(1168,7121276478999942758446),(1169,8892402629997260972201),(1170,106115221397657),(1171,136901480038553),(1172,29319698112917294823981070),(1173,134702725242923),(1174,279803768724178321057532600345),(1175,70427603630808318149271692),(1176,127007687565462),(1177,8781650092566124912779),(1178,8191070525190499868814),(1179,29319698112917294823981078),(1180,13577312604388730871887),(1181,549710667111534226756569497735),(1182,8302034751047320445073),(1183,869295894494970001),(1184,55616491349509745386070151),(1185,15772401871),(1186,73450914385104509913620614),(1187,1080977166776877137),(1188,69521425955102886645530818),(1189,1022423230030520473),(1190,9187577558973267321032),(1191,136904298954960),(1192,74962440756647601322213550),(1193,999911280952418439),(1194,16926990787607296603275286),(1195,7969714102104837218440),(1196,15772475614),(1198,75264598406563314047271062),(1199,75264598393034372485013655),(1200,8855364983771751915550),(1201,9187577558973266985127),(1202,1121529911972389045),(1203,999917878022430855),(1204,1117026313418997970),(1205,16926990787607296603275289),(1206,8265010635967833505825),(1207,16175161566),(1208,75264118786709951224545474),(1209,1053965471060516911),(1210,871610736541923756916582121486),(1212,106114617417873),(1213,102816283877533),(1214,1121502421430042769),(1215,1076448282543308939),(1216,10551893412126692425745),(1218,8486511180284925698087),(1219,101167352135815),(1222,61151262720244241241677378726547546126),(1224,8966198612941531087050),(1225,123709823844512),(1227,71938244396500788295458962),(1229,123705729687694),(1230,1085491220019953824),(1231,15772426447),(1232,1121523865061171383),(1233,123709823778976),(1234,1949855),(1235,118761349963929),(1236,70427898814747242860322966),(1237,12214558774),(1238,599232500440079157037668876488),(1240,132504104468625),(1241,1121527164602958025),(1244,8781523980229606236330),(1245,133605831155925),(1246,999917877821104281),(1250,129205166907531),(1251,72846082666534654858248352),(1252,1080994768224805051),(1253,129205167038618),(1254,1094477526137757862),(1255,136902151168176),(1257,1085484072456175761),(1258,136903761952962),(1259,8781695141208057569449),(1260,1121523865061171353),(1264,10551785325185745502233),(1265,8781523980229606236333),(1266,1121529911972421813),(1268,932347937874485393),(1269,616566986126446279171813802156),(1271,1121530462131069129),(1272,1288114707726852110),(1273,136902151168160),(1275,1094496769738727571),(1276,136905506963669),(1277,8670969628123868012742),(1279,1949903),(1280,1589832797848731696),(1284,8302034746649475563680),(1285,16926990841650492131713038),(1286,596759038582105025218346549442),(1287,1121529363692978356),(1289,8191178615430451503246),(1290,66498926798986497085350028),(1291,1925327),(1292,999886538786586759),(1293,999917878424813703),(1294,12214837302),(1295,10551893420373096783894),(1296,1058448728716075162),(1298,1445681871819456526),(1300,1013431425616593053),(1301,8781442908838773792903),(1302,129205167055002),(1303,68010268698602847044386976),(1304,1013412731167154318),(1305,133603213615274),(1307,1490998),(1308,869291496448450713),(1309,869287647553724561),(1310,106115020095641),(1311,106114483224721),(1313,990879889489027212),(1314,1049465169229701254),(1315,869295894964723857),(1317,10551947455322220896270),(1318,136902150955161),(1320,1896072624640639014),(1325,8966135548799832473746),(1326,1121496924475826326),(1328,8486502188486216564870),(1329,1896081971361939512),(1330,1116954837042126938),(1332,11142297321521979711502),(1333,102815075917971),(1334,5866749245605387747352),(1335,65289336892081614470955143),(1336,810742502202261534),(1337,9187564047075276095689),(1338,927828394320977935),(1339,12885925952),(1341,1572928),(1342,15033409632),(1343,1835104),(1344,72844938756707061037490322),(1345,1687630),(1347,13577312602188029493265),(1348,1085464278964977830),(1349,16107151472),(1350,1966192),(1351,1116998273120755879),(1352,6715425589180903932050),(1353,160949132097932079029763121166),(1354,824246703410593939),(1355,118760544657558),(1357,999886538719502471),(1358,15772401839),(1359,102816753819818),(1360,1080977169931051089),(1362,8264857502583775559738),(1363,1013397337601654926),(1364,614091106047889049211570069672),(1366,1116976276981891161),(1368,999887088878067859),(1369,8302034744997255028884),(1370,73450730043775005798588550),(1371,8670987641421523443850),(1374,999901932352168075),(1375,16175194339),(1376,8302034751048058667164),(1377,842274847291949210),(1378,55617118610871343442477204),(1379,14832705692),(1380,1121502421899878560),(1381,1013426478418247825),(1382,1085496717980590253),(1383,911191879182720413592772280353),(1386,12987016787981905813536),(1388,134705611301043),(1389,1004422026264764582),(1395,1103483076057931942),(1397,106115221545133),(1398,1071953480082833547),(1399,941344690761965702),(1404,1117026313418735794),(1405,896308694488260742),(1406,1103511113872875695),(1407,918845935957803149),(1408,557137098458473517507625189544),(1409,7600878300365559554063),(1410,927820696397815889),(1411,114912791191690),(1412,7084252339176946802713),(1413,7158160953349493571718),(1414,68010268685087100091564192),(1415,1117019159747502185),(1416,106115221414045),(1418,8265069165717538734161),(1419,8855509141299683229866),(1422,16175055023),(1424,1121528811319910573),(1426,73451135948711870871298199),(1430,9150679559526753444023),(1433,1013431426757443741),(1434,73450729886136926427553966),(1435,124806650757288),(1436,842273747646120104),(1438,810742502202335366),(1439,136902151102633),(1440,914333540103209116),(1441,15772426415),(1445,133603213631658),(1447,1094477526137757831),(1448,6899911046515666509959),(1451,136903225057464),(1452,1103498469489172659),(1453,102816686727315),(1455,8855509141299683270826),(1457,13208413754460270772262),(1459,1121521114201645228),(1460,616567892008974100318041473176),(1463,810742502202212376),(1464,824254950418882710),(1465,98967590625448),(1469,8486430115490425069607),(1472,14899937475),(1473,1008905284121591904),(1478,279803768724178316658479456278),(1479,106114684543121),(1480,1094503914618151085),(1481,1360181098931675174),(1482,8191075032088930541703),(1485,873792346222944394),(1486,23878056036510077672480790),(1489,106114617442449),(1490,16644989123),(1492,1099011913835569335),(1493,747805852612901954708832616486),(1494,102816485163155),(1496,1013428677307007121),(1497,68010268680575800996765841),(1500,106115020071065),(1502,1071953480082866215),(1503,1121529912375124149),(1504,1049465169229701263),(1505,299615645461932311582263738393),(1506,136902151151776),(1507,1085497268340654256),(1508,1292559484488859662),(1509,1071985917487882413),(1510,8892402629994106716329),(1517,136347495702621),(1518,6899906541266771706006),(1519,8781708637711677890730),(1521,616566986126275141836217876649),(1522,9187573052623585460403),(1524,8781708637711678005421),(1525,1049431081818857606),(1527,242),(1529,995398333932773533),(1531,8781492448434943303822),(1532,9187577551825501847724),(1535,9187564045974891733137),(1536,8707921671310967931048),(1537,23878683284360327426474001),(1538,8892402614602017669289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575442,get4 s2575442 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575442 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1a21cc14513c1 0xde442583630d0a 0x129e546819303c6 0x1b740ca831912d5) (w 0x83c2538ac10916 0x2c3c3b18089028a 0x1ec437f87ed0fb2 0xafc2de8a8d0daa)) (q (w 0xf8428088910e96 0xd7c43a84c107aa 0x12f42618ac70e92 0xafe0a488cf03be) (w 0x3b43978091108d 0x18ac29b82f911f6 0xc642d3868f0be2 0xdac23b848b0da2))) (q (q (w 0x1eec28c81cf14d6 0x1bd21b5c7b7041e 0x1ac4405840d0532 0x129e3dd87a30a6e) (w 0xc64078880f0b4d 0x11dc24586d1032a 0x22425381e31582 0x1d2c107836b0e1a)) (q (w 0x1eec3ab88910a32 0x1dac3df86f10f6e 0xf8c1ea82bf0f46 0x13041af83db07c2) (w 0x524467874910ea 0x130c56384b103be 0x130c1ac41df897a 0x1a921acc4bd057f)))) (q (q (q (w 0x10dc1b5c6b7041e 0x58a21bc35d1806 0x58e25e84c3116e 0x1e8c37884370efd) (w 0x21aa21bc6a30b7a 0x1afc1078401010a 0x1f643f387630dba 0x58c21b87b10f16)) (q (w 0x64c0e481cd0d46 0x1a420b1c4bd0e96 0x58c21bc86504b6 0xfa20b1c2470962) (w 0x1b6438a875f0bc6 0x58c45e843689bb 0x160c29e85430aca 0xf841ac88f50b0e))) (q (q (w 0x10fc47784c11582 0x524467897110ea 0x12f426181df0912 0x2b20b1c4b1158e) (w 0x2fcc1a982cb0496 0x8141ee41df82d6 0x45c48343598ab6 0x5540fb43dd8446)) (q (w 0x1965a5868300ca 0x1f6a21bc4cb1159 0x2572260c30b01da 0x54c21b445d88ba) (w 0x15be0e086d6886f 0x12240ed842109c9 0x5540fd45a18986 0x148c1cd82fe8b47))))) (q (q (q (q (w 0x20d431e85831452 0x130c25b84b90912 0xe8c110851485ff 0x7dc1a742218ad2) (w 0x168a1cdc83302aa 0x55c1cd452382ae 0x168e127800e8737 0x24622d3c0f1143d)) (q (w 0x15ba22ec2d108ba 0x54c50c45cd8996 0xdb619c836c8bc7 0x26e22ffcb430291) (w 0xf54448463d851e 0x19242be465787c2 0x84c0fa8a45011a 0x2b41538a890512))) (q (q (w 0x2b52143c565050e 0x18f405e466f834e 0x1f345878719034e 0x194c2de8a8d0f16) (w 0x207c4dc46898996 0xb2c16a82870d12 0x113c5d4858f1292 0x195c25d844908a6)) (q (w 0x15942ff88d10aaa 0x14040a484a904ae 0x19d4599802c8d13 0x1a3e261856109da) (w 0x1862348c3151209 0x1a44319867d159e 0x2c3c14b820f062a 0x1e2c3ec87630fda)))) (q (q (q (w 0x130c3a585bd151a 0x52434482bf0d1e 0x1c4a33ec1631666 0xd1441d89531736) (w 0xdc427288f90472 0x76c2148373138a 0x5245998a290cfa 0x12e426186890a02)) (q (w 0x11ea15fc2bf02c6 0x28a44fb89670a46 0xafc4ac86451666 0x5240b184c3096e) (w 0x252215fc6890a02 0x12ea23dc449089e 0x1554468847b11fa 0x282a291c149057e))) (q (q (w 0x1b7436383370112 0x1e2c3e687630e32 0x163c16086530b7a 0x23f425d844908a6) (w 0x1d2c29184cb0006 0xafc2aa88d10d12 0x14e447345238292 0x5ac0eb83530c92)) (q (w 0x1b8c2c782cb11fe 0xc25d844908a6 0x58c291896f11fa 0x155446886890a02) (w 0x178a0b5c149057e 0x16242a18945111a 0x10dc24e894906a2 0x19bc381452382a6)))))) (q (q (q (q (q (w 0x19263aa875f0eb2 0xa5c58781a70179 0x1ec43c587cd0e32 0xf5429185bd151a) (w 0x12a423d84bb07c2 0x1554468850102c6 0x1d2c15f816b0292 0x24b436e466f8d12)) (q (w 0x19f63e687630e32 0x1a3e32985bd151a 0x1d2c33784cb0006 0x5ac15f86890952) (w 0x1b5e53a827a8cdf 0x2f4370c1a506f1 0xdcc311828f055a 0x24b436e81d3124a))) (q (q (w 0x1f343b18719161e 0x12a42de8a8d0f62 0x52415f855502d6 0x140433785cd0e96) (w 0x2cda0b5c68902c6 0x241c24e82170032 0x96c0858647114a 0x2d2a085cbe90a82)) (q (w 0xf54085849d8a76 0x11ec25d864507c2 0x42e0a4855511a2 0x188e22484531751) (w 0x1cd4332849b0e1d 0x20c43518a7506c6 0xa434182bd027a 0x91c3468907041a)))) (q (q (q (w 0x23f45f4854108ce 0x132c0018bf30e96 0x58c254810b0bae 0xf8c1f083db11a2) (w 0x25445d484bb07aa 0xb440a485550c46 0x2e4433880228217 0x25445d4843f0216)) (q (w 0x15540b582d10c46 0x5242808689057e 0x7642a788ae82d7 0x217c53987cf0b6e) (w 0xaf62ac84210a4e 0x11ac12d858706a9 0x62c01383af0152 0x28c448f849909fa))) (q (q (w 0xbfc26181c302a6 0x260215fc4891452 0xfb41bc84a50346 0x1b721b1c4031596) (w 0x12640c981d50802 0x17bc327863106c6 0x22413e861f1016 0x1d8c38c8297041e)) (q (w 0x2a343d8878b0fb2 0x1d2c15e82bf0b7a 0xbfc25b84c30292 0x17fc0b184891452) (w 0xd3a1b1c16b0a02 0x9c4134854315b2 0x12641dc8b01079e 0x168447b89c506e6))))) (q (q (q (q (w 0x14042ff836303b6 0x12e425b84c30292 0x5ac244816305fe 0x259c032850084d3) (w 0x130c2448a2904d2 0x2e4a134c16b02c6 0x156433c8541051e 0x1d7a1b1c3d507c2)) (q (w 0x23d21dcc7d5041e 0x1c62235c9490b06 0x215c2f18ad5034e 0x9e4434861f111a) (w 0x10fc2a1824704b6 0xa5c3d8894908d6 0x6e4189860689fb 0x1b7424884fc8a4f))) (q (q (w 0x1f343b1820f0a4e 0x2a343d8878b0fb2 0x58c254896f0b7a 0x1d2c1ea83e102d6) (w 0x11ec25d85010cae 0x52413488d10aaa 0x2a3433e87b089fb 0x29344b7874b0b7a)) (q (w 0x13f454e85010b9a 0x5240b581630952 0x2a042ed44fd84d2 0x245416a81df166e) (w 0x114c37189e50b1e 0x12ec4ea844908aa 0x2da20efc2570cae 0x112422989e5122a)))) (q (q (q (w 0x161e165880088ab 0xaec2a08bff16e5 0x11645f483e113ca 0x175c46f89d50e7e) (w 0x83c078886c8577 0x1c6436e828f066e 0x1e2c3ec87cd0ec6 0x115425d85bd0cf2)) (q (w 0x77c001874b0576 0x132c28088d102c6 0x9a42aa84fd0bae 0x23d215dc14902d6) (w 0x234425d89d508a6 0x1d2c265868e8b43 0x168432b80030bb7 0x5ac25485010576))) (q (q (w 0x13f413481490aaa 0xad45e28b368577 0x19e429e8be9024e 0x272a093c3e107aa) (w 0x27945fc45e38c16 0x12ec22484530dc6 0xad46004127824e 0x116428d83e113ca)) (q (w 0x178c09389d50e7e 0x195c2ed41278bae 0x140452681270b42 0x58c25484fd0576) (w 0x524134855502d6 0x13f62ac89008577 0x13f429e8b671669 0xf541f085590cf2))))))) (q (q (q (q (q (q (w 0x22042a144fd8cae 0x229423589f7022e 0x11ac24e845c88d7 0xf541f088d10bb2) (w 0x188c25d84fd0cae 0x5ac13485550576 0x2d6c3b2445d8292 0x15045f48b67169e)) (q (w 0x13f422e85d70a7a 0x188c25d83e107aa 0x9a42aa816b0a02 0x1f6a0b5c2bb0292) (w 0x1c3436886b101e2 0x217c46381d503b2 0x24f425342699452 0x83c13487bb0a32))) (q (q (w 0x17fc01687430f6e 0x58c2618b331452 0x1d5c3bf83150292 0x2274303402d82d6) (w 0x23f429187430f76 0x12ec1f083d50cae 0x1e8c0b184a908f6 0x23443bf84b10ed6)) (q (w 0x5ac3d981490aaa 0xa1e12b828684d3 0xc0448a0b0da1 0xb2c16a82870e86) (w 0x1124229858f0582 0x1d5c3d188fd0976 0x2ef215dc55511a2 0x1d0c147869104ae)))) (q (q (q (w 0x2b5430385ed0cba 0xaec3dd84090a32 0x175c265870d113a 0x15543d987b704d2) (w 0x12a43bf8315005a 0x12c43b587a30292 0xb60b587bf0eae 0x1edc1078519094d)) (q (w 0x256421487430f76 0x2ccc51485ff12de 0x5ac0a481630986 0xce45dc85c484d3) (w 0x17f4368860d0df6 0x1d0c3dd820f125a 0x1edc3d18a9d12de 0x64c1858a0a8577))) (q (q (w 0xdcc1b786d10112 0xa1c15a836d0e86 0xb0416582d5015a 0x12ec22484530b1e) (w 0x1d5c3d188fd0bc6 0x2f2143c55511a2 0x252c4b68827051e 0x1eec33a85190dd6)) (q (w 0x1edc15d85d7050e 0x9a446885550f66 0x12a401685cd0e1a 0x1dac3d1814902c6) (w 0x5ac3df87570962 0x20ec26086b0805b 0x9a62618acb16ae 0x64c0ea84010da1))))) (q (q (q (q (w 0x202c31882690932 0x1c3414b808904fa 0xaf410782bf0f76 0x28a42ff87b70e86) (w 0x130c25b848905fe 0x1dac3d1814902c6 0x1dfc01687570962 0x145c528426982d6)) (q (w 0x14f42bb861b09d2 0xf841ed855906c6 0x174c44b428787aa 0x1c3444e808902fe) (w 0xa5c29386d1086e 0xa1c3dd42bb8efe 0x195c3a1820f0576 0xa143c76b0952))) (q (q (w 0x11ec2d0845503be 0x1edc14384bb13aa 0x9a446885550f66 0x1f043d1814902c6) (w 0x5ac3ab84b10ed6 0xa3c44f4269805a 0xdcc28887fb041e 0x76c3db84290e86)) (q (w 0x122417f8a290bfe 0x293436880f10986 0x17343868757005a 0x58c258876b04d2) (w 0x77c2d0428782d6 0x49c4b741df8cae 0x77c3a1892d0f76 0x1b4414385550f66)))) (q (q (q (w 0x9a42e68a4d0e1a 0x58c2548757005a 0x5ac3b587a30292 0x242c397402d8962) (w 0x28a44fb89670f26 0x49e3b584c31666 0x17c410686151755 0x19942a589cd0c12)) (q (w 0x5fc185831d0636 0x77e14b860715aa 0x22ec0ef84fd0f75 0x1dfc08589270da2) (w 0x1cb43da85350952 0x15543d982d10f82 0x12ec32b87430f46 0xb43118163024e))) (q (q (w 0x5ac0a484b10ed6 0x12ec32b87430a0e 0xb431181270f66 0x58c0a4816b0ed6) (w 0x130c4b7402d8962 0x69425288628217 0x21c450f41278c76 0x5ae576883282c7)) (q (w 0x10340efc0850c41 0x9a63c386a90d46 0x1a72143c0f102c5 0x24d215dc6df035e) (w 0x18f41b442bd820a 0xbfe28c80bc857f 0xc6e3e581a70e2d 0x23fa18ec20f050d)))))) (q (q (q (q (q (w 0x154c341436391f2 0xb61c5802c86db 0x26b215dc8990575 0xe2e016894908f6) (w 0x276184809d1615 0x2f7459c8a9f0609 0x10a61c1854887b7 0x2452229c7050e99)) (q (w 0x136c2da44558b2a 0x2a245e0828888bb 0x103e19e840e88d7 0xd0223dc81b07dd) (w 0x20fc0b0449985de 0x2b9c2da449d8832 0x146c27244a7864a 0x12de26184a9933a))) (q (q (w 0x12ee26481171435 0x2fe05f84c908dd 0x612260c89b09a5 0x146e04084fd9792) (w 0x148e50f84091029 0x14400d823104c9 0x60c13e827b019a 0xb8c41085f1030a)) (q (w 0x1464ea85b68037 0x336003868714c1 0x18e41b4801b06cd 0x13840b681328037) (w 0x56c475416d8916 0x159412b88d28463 0x70e0e1882a84cb 0x1452046c08d17ed)))) (q (q (q (w 0xcbc18242e38ad2 0x2c605887808a93 0x14221cdc39b0be5 0x17722a5c51d0ab6) (w 0x226c4c045538d8e 0xf4c03443ed87da 0xa844f145558a7a 0x67c43645a18abe)) (q (w 0x8443de45d381e2 0x95c15f45db865e 0x178e193862c8bbb 0x2bac2f1828106dd) (w 0x22ac2ee874a8503 0x54c5ca8a308bbb 0x156c2be45e3898e 0x109406545f38a42))) (q (q (w 0xa744dc442580ee 0x2240c145fd8496 0x16c424c85b68bff 0x18640448a248933) (w 0x9c4413460b852e 0x8b6014822c8c47 0x2b522e9c2970ba5 0x104426b463b8956)) (q (w 0x95c2b282be8823 0x18f64e9857c857f 0xb2c10485590d01 0xfb604183ec8c8b) (w 0xdc4327c23905e9 0x13b405d465786e6 0xc8c19681ee8cdf 0xca6194878083df))))) (q (q (q (q (w 0xa02338c29704f1 0x92c17e46758642 0x92e2eb8aeb053a 0xbf626480990579) (w 0x32a217c90f085d 0xe344a940398072 0x19f61898a928cf3 0x195a343c15306a5)) (q (w 0x17b2344c37105ce 0x91c39a468f8a32 0xd441a7813d0d8f 0x9423946df852e) (w 0x68455689168dc7 0x1bd618982f88dd7 0x2da37dc5611099 0x283c298838f077a))) (q (q (w 0x1b5a05bc2c505a2 0x22a42aa42c58d46 0x67c19446d78bae 0x1c16369870f0653) (w 0xf6457f470d9052 0x1e1c1c283668e27 0x1fbc45386310ae2 0xa5c3c543858c06)) (q (w 0xf1438745718fce 0x1cb658a87c6878b 0x30441847439542 0x232c1a947498326) (w 0x1d7e2eb825b0e9b 0x12e002806f0095 0xeaa037c2570a7d 0x272229fc6750422)))) (q (q (q (w 0x96c0df82030a96 0xeac11488a30d26 0x19d6195853f0bae 0x6fc39885070e35) (w 0xc144c3853f10fe 0x141c53f453f90fa 0xc0a3b2c74b0e37 0x7229fc1410a7e)) (q (w 0x7619383210496 0xc845c185071241 0x9444b9424b864e 0x50400e824b069e) (w 0x14fc00e874b0a7e 0x27fc016401d8282 0x74280424b8bae 0xc9e2df876a8643))) (q (q (w 0x227a29fc8110d91 0xdfc3c7479394ea 0x1db60e6876c86ff 0x1d2c352856917ed) (w 0x1a9603f80890106 0x72130c32504c1 0x250c2e4478f8986 0xd7c24482da8b93)) (q (w 0x17262e4847885b7 0x11040e787930e15 0x129a220c1930f4a 0x130c19044a78912) (w 0x1f7405b45c98b92 0xcac4e78035166a 0x741af8911006b 0x17243a585070f4a)))))))) (q (q (q (q (q (q (q (w 0x741af832b0502 0xcac14040b78b92 0x130c2e4835f0503 0x130c1af470b816e) (w 0x5041fd4793816e 0x1f3e0a085c88f6b 0x3b422089430d01 0x133c3e7887d060a)) (q (w 0xcac385874b0986 0x83405b89f303c6 0x2de2e487930f6a 0x18140a08b250609) (w 0x172405b8b210f6a 0x136c00e44418656 0xcac30284410bb2 0x2dc59087b513e6))) (q (q (w 0x224c349401d8b92 0x1a5459e867512de 0x5045a88305003a 0x172419587b51642) (w 0x17243c7835f016e 0x15744b787aa803b 0xbc48340b78bb2 0xa430b402f8062)) (q (w 0x7ec1c089188053 0x2d2c0df844183ee 0x22c4285868c89b7 0x6fc18486830836) (w 0x2cda0dfc2d1000e 0xba429d8a9f1722 0xc1411a85d90a16 0x2be22e4c2d10612)))) (q (q (q (w 0x2e442b684bb0b5a 0x8d42ec82230012 0xc142c682ef0612 0xdb40fa422385a2) (w 0x17640df80b70446 0x172448c83810612 0xa0c5a540b785a2 0x17641688309016e)) (q (w 0xdb408b84da816f 0x22436f40b7816e 0x88e044801a837f 0x1a3a141c1410605) (w 0xcbc14144bb862a 0xdb426d4217842e 0x1726420827e89b7 0x1ba438381970d51))) (q (q (w 0x120432141978576 0x120626587988577 0x1912287c5610a1d 0x46c19445618abe) (w 0x10d612884348653 0xaf204fc563013d 0x73c2f142bd8996 0x15a62b489d68bc7)) (q (w 0x16e206ccb8101b1 0x67c33e45b9800a 0x1be311806e8c0b 0x2522025c2050095) (w 0xcec5f146179702 0xa361c7828c8c47 0x11aa321c1930d55 0x37c05f446b8abe))))) (q (q (q (q (w 0x37e2618a08817f 0x112211c4c30845 0xe3c2174045871e 0xe2e5c0838a885f) (w 0x2ec22afc11b0dd5 0x13340e6818f08c6 0x26620f809907f2 0x73612b85650511)) (q (w 0xb3a04fc4cd013d 0x10d403742cf8b3a 0x10d6102862280df 0x11205fc0d7017d) (w 0x43c06640458856 0x35e1c8842e819b 0x22087c4c30715 0x6121c5c3390666))) (q (q (w 0x74c32b442b8982 0x76c270442f9772 0x130c190835e8983 0x15c2d7435f86be) (w 0xd7c19583aa8b5f 0x20c0c9806a8757 0x1c5400e81e30d76 0x27cc1af406b839e)) (q (w 0x78c37d835a8c47 0x21f41d5435b8c46 0x268422883f116b2 0xa0c10f82190b66) (w 0x1aa10cc35f0656 0x202c2f7867b150e 0x8340ed827d0c3e 0x29d410c851706b6)))) (q (q (q (w 0x1404141821f0e96 0x73c0f1835f0656 0x7600e83e70c46 0x72035c9cf06bd) (w 0xd200ec06b051e 0xd6280835f0502 0x5041a7401d803a 0xd7c3e483fa80d7)) (q (w 0x743a585070f9a 0x78c190887683c7 0x1d920f1c035003a 0x7401a81e3043e) (w 0x98423184ee803b 0x19dc292855b0d72 0xeac1af832b060a 0xd600e82af056a))) (q (q (w 0xc8438d8b1d0e95 0x152c24941e3803a 0xcac33b8525006a 0x7415581e306be) (w 0xd7c18084a6806b 0x78c15a82af0756 0xb6a10cc035003a 0xbac22e82190282)) (q (w 0xabc15a83ab006a 0x78c311835f0656 0x761af89cf003a 0xd62f288370da5) (w 0x2d7a0f1c06304c9 0x18c44a82850a3e 0x7e410f821504b2 0x1634110880705c6)))))) (q (q (q (q (q (w 0x13b421f84650876 0x86621485d7123a 0x15a20f1c1e3156d 0x96656681670a42) (w 0xa842bd8b070a81 0x9862a7824d107a 0x1a2140c75f156d 0x2d7c14442858aae)) (q (w 0xc342bb42a180c6 0xf5c2a685550af6 0x232c1a98a5a8557 0x9fc123866f001a) (w 0x2241f786510be2 0xe542f984030ca6 0x143c403820d0466 0x1d2c0b385210f4e))) (q (q (w 0x1a421d82590a9e 0x1b542eb83910992 0x1d7c28042598996 0x9644c883cf05b7) (w 0x2ea12cc3910992 0x1a42ab826d05b6 0x9b62eb83910992 0x1c04171c2d10a01)) (q (w 0x64c0ba874085d7 0x22417b8a368603 0x1b44078875685ef 0x1b740788762861b) (w 0xbdc190c30d0b7a 0xb041a583010daa 0x1d3405d432b8aa6 0x19842d2435b8bae)))) (q (q (q (w 0x16f425787cd0fda 0xbdc218830d07fe 0xc2c12086d50afa 0xad41b9836f0326) (w 0xb041ad834b0656 0x59c0f1874b0006 0x296c2eb80690a9e 0x2fc13682eb0ca6)) (q (w 0x130c26584c904b2 0x26ec1c8838f0496 0x115c2c989f90e02 0x1d8a12cc43b0b16) (w 0x1f343f686dd1182 0xc4145813684db 0x41c23880250056 0x184411589b88063))) (q (q (w 0x5ea115c2550bae 0x57e0b2815f00b2 0xa2e364831f0eed 0x20a2175c1d30ea5) (w 0x522195c19311fe 0x8640a4425984b2 0x25a42cd8465044a 0x86616882590bae)) (q (w 0x15a411e877102d5 0x175c16e416b842a 0x10a42d48470842b 0x175c1c0837d0a12) (w 0xe4c10a8148844b 0x46410c89b3044a 0xb4412c84cb0bae 0x1bc0a4421585aa))))) (q (q (q (q (w 0x85400183eb015a 0xe5c4b4406f8986 0x17f406981e9151e 0x442d18611011a) (w 0xc12c84cb0bae 0x20ca046c0ad0986 0x1bc10a808d174a 0x175c10a800302d6)) (q (w 0x1834194406f8986 0x10e450f86f3097e 0x23638786d301e2 0xc4c147836f0f01) (w 0x1874179827d0616 0x23430086030bd6 0x1d64369808901e2 0x23638787b30f4a))) (q (q (w 0x684160886f143d 0x1d40bc40d381e2 0x60453a86ef027a 0x18a42f788430872) (w 0x3c406987a30526 0x83412584cb0992 0x34e0d085d70a2a 0x9fc123866f0eb9)) (q (w 0x5ae3ab86030c3a 0x292c0c183d10dc9 0x1d543ab86a502d6 0x92c26481a101a6) (w 0x175c28a820d05a2 0x12fc4f8835281a7 0x60a0b5c07504d6 0x5e40bd813d0326)))) (q (q (q (w 0x292c360416b82d6 0x171a0b5c16b0bca 0x187413f82470cde 0x1b3c044816b0c06) (w 0x1412580d30da2 0x23416a825901d2 0x1454106821b015a 0xc3a585d70746)) (q (w 0xb04168806f0442 0x1b5426484cb0986 0x944337406f8996 0xd440a485d71196) (w 0x143428a82370d5e 0x175c037859108ca 0x5cc2f2406f8992 0x1bc280408d8326))) (q (q (w 0x114c1c2882e80df 0x1d243518a750daa 0x18c06480e902f2 0x2ec006875f1196) (w 0x9c43fa827306de 0x2d5c1df80690a8e 0x175c1028531071a 0x3263a580030a2e)) (q (w 0x22240a280bd0ddd 0x13f439a84dd061a 0xd601a86a314ea 0x1c4c03e83e50a79) (w 0x79c01a892f00b6 0x8f412182470a2e 0xc25780fd06de 0x175c58b86d70e96))))))) (q (q (q (q (q (q (w 0x16ac0648167047a 0x92c12c806f030e 0xd626484cb0986 0x16e0c98ac91051) (w 0x64c02d8ac90e09 0x192c453898c80b7 0x175c56a865b0cbe 0x29fc02d84dd0ca6)) (q (w 0x1a203ec4cb0986 0x31405ec077018e 0xc32062c07f14ea 0xa6428d87350946) (w 0x12ac2b840c78896 0x2cc2158861061a 0x22ca059c409018e 0x208413f81830942))) (q (q (w 0x151c49c86850be2 0x194c05983c30a7a 0x31426e807d078a 0x8f401a805b14fe) (w 0x1b5c0b382470486 0xc3a580c9162e 0x96412584c90bae 0x145c26584c300de)) (q (w 0x140201ac1870b56 0xd403ec4c90502 0xf941ec853c806b 0x193c5af40c58bae) (w 0x127c3bf40c78bae 0xf14257860b0166 0x29ea059ca8d14fe 0x194c54680b30c0e)))) (q (q (q (w 0x184c26584c314fe 0x8fc063833b00b6 0x1b5c26184cb0616 0xa140628b17048e) (w 0x2ce2eb84c9040a 0xb12063c8db04b9 0x135433285f10072 0xe602d836f03ce)) (q (w 0x199401985f10cfd 0x135414782330476 0x5e42578039011a 0xb544a2834b01d2) (w 0x118422f8591018e 0x2cc2db847708b2 0x91c1c480c514fe 0x81458b86d7050a))) (q (q (w 0x96412584c90bae 0x1f43a584c30006 0x1a5c56a40398996 0x11e202dc65309a6) (w 0x1402046c05b0112 0x13240b380b384a2 0x1ad404684fa818f 0xdcc25780fd0326)) (q (w 0x2754074849902f2 0x1d7c46583c300ba 0xf5c5af8011001a 0xe406380bb0a8a) (w 0xd403e80030e96 0x13242eb82590496 0x16f418640358986 0x2a34329826d171a))))) (q (q (q (q (w 0x12bc24d865d1006 0xcac06286d502f2 0xd2c0748a7f050a 0x2ec001874b04a2) (w 0x7f421f875f0502 0xd457c859b12d2 0x92c26584c90bae 0x2dca01ac4c304b2)) (q (w 0x7dc4a88251042e 0x272416886630176 0x132428085d70ebe 0xd4169806f04b2) (w 0x20bc2b38182806b 0xd603e80348073 0x5d40f580bd02f1 0x93415080ba811b))) (q (q (w 0xa040fe8b7102ce 0xc3205ec5d70006 0x2e340c1805b094a 0x208454686530112) (w 0x3f42f2849b0cca 0xd2c0bc8a7f095e 0x132c264825d05a2 0xb6c3a584c30496)) (q (w 0x59c1428915018a 0x11642c685d7162e 0x130c23380bd01d2 0x162c21f82590992) (w 0x16e01a859300fa 0x12c3f78a750071 0x170407e81e70c62 0x2c4185808d0602)))) (q (q (q (w 0x7f45af8307003a 0x232c03182530452 0x1bc2eb80050ebe 0x130c23380bd01d2) (w 0x162c21f82590992 0xd42c9807d0e96 0x16c10284cb0496 0xd406380ba806b)) (q (w 0xd6264805b040a 0x198c22082170b35 0x205c26b404b85a6 0x3b403d84af01fa) (w 0x7ac20180330ca6 0xf0442288290156 0xe742db8a7f008a 0x10d41c989d50082))) (q (q (w 0x92c003800b01d2 0x1d2c261800300de 0x2ec12e804b0996 0x153c0b3852904b2) (w 0xd42eb82ab00d2 0x6841f4405b8992 0x13ac362820f0112 0x1c7c39884f50e56)) (q (w 0x10fc16a859080c7 0xcc2f8818880fb 0x13440558a750cca 0x119c53f80450656) (w 0x25a4020839d08b2 0x18c005805b0726 0x974123804b00fa 0x59c03782590176)))))) (q (q (q (q (q (w 0x175c15580690a9e 0x1d2c26180030992 0x1402020c4cb006a 0x1402025c04104b6) (w 0x1042eb88cb1216 0x18e5488af880b7 0x219407e81430e4d 0x7ac1aa865302ea)) (q (w 0x100c031843517ca 0x11453a84bf008e 0x1d2c125845908ca 0x3407488cb0996) (w 0xe4c29584c30006 0x153c0b382590022 0xd426482ab00d2 0x175c02585450786))) (q (q (w 0x116020800500b6 0x16dc23882390829 0x464022896913aa 0x341c9852b00b6) (w 0xc02080050022 0x1bc12c84c30996 0xaac034854f02ce 0x10626480350bae)) (q (w 0x59c02081e30a01 0x132415580690a9e 0x29a01ac5d7006a 0x1cb2020c007001a) (w 0x1161b782ad0b9e 0x10201ac0350291 0xa9c144846b0c7a 0xe4c4e98c048083)))) (q (q (q (w 0x4245b840478bae 0x1e22025c4c30006 0x2ab449b405b8636 0xc7c4084063861a) (w 0x1b2c3a38a0a80d3 0x2f0c3c3406f8e9e 0x1df43c287890d96 0xcac450407d8f02)) (q (w 0x8aa046c32b0e1e 0x29e0ae85990022 0x2c607481eb02f5 0x194c1bc86590c7d) (w 0x130c2658a8d0796 0x1acc58a83ec8177 0x2f638787a50f8e 0xc4238816914dd))) (q (q (w 0x41c05e80bb08ee 0xf0c1e783910162 0xd0c127839b1062 0xa3c14f826f1796) (w 0x9844f185fd014e 0xe0c26184c90bae 0x132c16a8589166e 0xd4174813d0496)) (q (w 0x1fbc2ff403185a2 0x1f41b486310ca6 0x130c36a84c90aa6 0x1c9c329407d8996) (w 0x1f4022860d14ea 0x3a40bd81930daa 0x2d041c6839111ce 0xf0c0338b07079e))))) (q (q (q (q (w 0xa3c138826f1796 0x4f426584c90bae 0x2a32022c4c306a6 0x1b5403e806f052e) (w 0x2aa42a984cb0992 0xd14022836f011a 0xba401880030e96 0xb0459b84c30bae)) (q (w 0xd426582d105aa 0xc61a9813d0496 0xd401884ed0291 0x23d424880b08063) (w 0x19c1e7838d0722 0x5242768bcb014e 0x17f42d0829f04de 0x130c26485d713c6))) (q (q (w 0xb4416a8b370706 0x92c01a85850996 0x2c2022c03106a6 0x14c41ec8b4100a6) (w 0x120c2468bdf07a6 0xd042da85b313aa 0x14e26184cb0bae 0x15ec2a08059160d)) (q (w 0x1be157854f04ea 0x134230845f0065 0xe3430688f50156 0x19c1e78b4103f6) (w 0xc1a984cb0992 0xbdc36a40338986 0xecc23880ed0ca6 0x16c447a830b0326)))) (q (q (q (w 0x2f2c4ea836f06e6 0x14c037803317d2 0x13242eb84ed044e 0x16241608b370706) (w 0xc41a982d105aa 0x1143a584c30006 0x132c12580350b0a 0x9440a440318292)) (q (w 0xc601a8b370062 0x2cdc0188251069d 0x11442cd4031806a 0x140401881488067) (w 0x11630286d28063 0x13615285d71455 0x1402029c0ff03a1 0x1be01882a5104e))) (q (q (w 0x2f1c2be853908d5 0x20244ab407d8bae 0x29e2418454811b 0x354055ca210a01) (w 0x7fc21f80bf08e2 0x1324026838f074a 0x1bc1c18147008e 0xa943fe803509da)) (q (w 0xb5428040b18062 0x11c05884510b1e 0x7fc21f806f028e 0x1ff401a8383009a) (w 0x24a2023c031054a 0x4f4083802b0752 0xd3c516839b0b12 0x994026c2570706))))))))) (q (q (q (q (q (q (q (q (w 0x18143bc86ff0dba 0x20c14d85cb067e 0x16f43d887e70d7e 0x20c453f8031006a) (w 0x132426184cb008e 0x174442b841080df 0xa6c1b386a10c6e 0xd7402686f08163)) (q (w 0x1dac36882650162 0x20c14d85bf0c0a 0x1e8c3e087bb0d62 0x29ec53f8a3700de) (w 0x20c401a80310992 0x11c07e84c30996 0x209411c89cc809b 0x8f416f406f8422))) (q (q (w 0xe0c5b385db0606 0x1efa058c211040a 0x172c3db86d100d2 0x132c418803509da) (w 0x130c3a185810986 0x14fc3b940698992 0x1a43bb828b0ede 0x1bc27d80b10a0a)) (q (w 0x13243a1804d0096 0x20c401a84ed0062 0x12e26184cb008e 0x53c3de85391799) (w 0xa9c1c185d70422 0x2a2412b8500809b 0x3b443982fa80d3 0x2ac160858908e2)))) (q (q (q (w 0x265c03f83b7146e 0x153402082890862 0x15e420a86d50a72 0x1a410682370426) (w 0x132c41883830bae 0xa9c026807d0fe2 0xd427680310096 0x10626180470992)) (q (w 0x199431c85dd06f1 0x101c494404789a2 0x224334804b80c6 0x132c386874b0ca6) (w 0x1b5428084c30006 0x2614143404d8996 0x18e3d287590da6 0x15e436a8539009a))) (q (q (w 0x1c343a584c90bae 0xc2a984ed0996 0x298c3eb40698986 0xa4430080cf05c2) (w 0x13f450f82f7029a 0xc84044804b0112 0x1341a482471506 0x1b5453d80630a02)) (q (w 0x132c386874b0992 0x145c26180030aa6 0x13b4018822f00d2 0x1402025c041006a) (w 0x15e4026c5391696 0x273428040698bae 0x12c03482370482 0x1402025c0350062))))) (q (q (q (q (w 0x1a611c84ed166a 0x1b5453d83210ffd 0x29d403485530e1a 0x1324025828f056e) (w 0x130c00180350062 0x12e26580410e96 0x13cc09e86c70a81 0x1534280857706a2)) (q (w 0x16dc53a858513aa 0xa3c11c82b70b66 0xe0c26584c90bae 0xc40538529006a) (w 0x3b43ed837880d3 0x24541d7858308e2 0x274c2a689d50726 0x27ac2be85790616))) (q (q (w 0x175c36a8a7b00d2 0x1d2c01a82050706 0x130c02080030e1a 0xc405385290996) (w 0x13401a404b8096 0x15ec11e8576809b 0x22d417b40698bae 0x132c261870d0ca6)) (q (w 0xc8426586d50aa6 0x1d2c29486d50a02 0x132c26180410006 0x1a402680350a72) (w 0x1be018804b0806 0x18c20580470d51 0x14438685530daa 0x8e415b86530a02)))) (q (q (q (w 0x1534026806f0afa 0x175c025840300d2 0x13b401883830992 0x104001874b006a) (w 0x2a2a023c4cb0986 0x12e53d8571052e 0x2a2c35085d502fd 0x1d8c30286dc809b)) (q (w 0x116022875880a3 0x1814034c5bd0da1 0x6c332864880df 0x1d5c3a8871d0956) (w 0x11402684f900de 0x1b5453d804b00a2 0x1024546401b8e1a 0x1f1c14b80448097))) (q (q (w 0x6c025870f0f02 0x132c26184c90ca6 0x1b5404486528037 0x201200dc4cb0036) (w 0x1eb436787af0bf2 0x6c3a540458f52 0x11c26180410006 0x24544b18ada8037)) (q (w 0x15244af83028083 0xd45b380410b0a 0x1502020c031040a 0x1404485825b00ce) (w 0x163c2cd83910aae 0x8142eb84670c8e 0x11c00d80410062 0xc440e803509da)))))) (q (q (q (q (q (w 0x52400d82e30036 0xad41ac82e88037 0x10600d80350062 0x11a4190881709b1) (w 0x2a243a580631506 0x248c2be85390806 0x64c18582350482 0x130c264837306de)) (q (w 0x10d402084ed056a 0x175c01a83830062 0x10607e801b003a 0xc402083391189) (w 0xce431640418036 0x6c01884c30006 0x16dc11e836e808f 0x1fc421404b8676))) (q (q (w 0x1d2c41082a3039a 0x11dc26c85230cca 0xc343ab85010096 0x13636881a1003a) (w 0x1efc028c3191785 0x251c36881a1009a 0x1e8c3ab87b70f76 0x2cfc3a5404d803a)) (q (w 0x1fb402584770a46 0x1f6407881a100a2 0x1d8c3f386dd0f62 0x104264804d0b7a) (w 0xc400d801d008e 0x3f401a814909da 0x29fa00dc4c314fe 0x165c3f640318986)))) (q (q (q (w 0x1afc0eb86fe806b 0x52c07886590fc6 0x12444f286dd06e2 0x1d8c3d8847708b2) (w 0x2efc19a87190f82 0xc400d84cb0992 0x1f64107874a8083 0x4f4276825712aa)) (q (w 0xb2c1a8858d069e 0x3c42e587790292 0x1f0438c81a10632 0x1afc0ee8ba2808f) (w 0xc5dc84af024e 0x1d8c3d880470dba 0x1043f687190f82 0x6c26184cb0992))) (q (q (w 0x49c35f40418062 0x1f045dc81dd095e 0x2c140eb84ae808f 0x198418c88130b4a) (w 0xdc40c980470dba 0xd438c87630f62 0x1042c9859705de 0x6c26184cb0992)) (q (w 0x230436840358062 0x28dc32e88030b7a 0x24ac01c404189a2 0x19942f8882104f6) (w 0x1d2c25780890936 0x64c15481d70572 0xbbc1b7828f06e2 0x165c2c980410073))))) (q (q (q (q (w 0x2a0c17783710326 0x140457e81488083 0x13240208003008f 0x6c01a80310986) (w 0xcfa020c4cb0daa 0x1bf435e87430106 0xc5dc81dd1126 0x22fa025c7af06e2)) (q (w 0x134435e86651042 0x1ebc02586db0072 0x10438b87bf0ec2 0x165c17783710326) (w 0xc400d84c30992 0x161c28040398996 0x148c3dd40418abe 0x75c4bc89b10e96))) (q (q (w 0x11f42de8041095e 0x110c03481a101e2 0x22fc3584041943a 0x20842de87570da2) (w 0x10425f84d10cca 0x1402020c6d51506 0x1045df845913ca 0xc400d84c30992)) (q (w 0xc9a020c4cb006a 0x6f4280404b8596 0x12c2c7843f009b 0x12e00d8bb90996) (w 0x12a028c6670379 0xe402080350b7a 0x132c1658050806b 0x6c02385010036)))) (q (q (q (w 0x38201cc4c30006 0x10fc166404181fe 0x2244f840478036 0x208415f874b06a2) (w 0x135453d86650c72 0x140432984690596 0x132c17280310036 0xe401a855301fa)) (q (w 0x5245d284c3095e 0x140416581bc8063 0x6c0188597008e 0x26ac45940318996) (w 0x3d401cc3cb041e 0x180c30e827f041a 0x1c3436a80890306 0x95c10180030e96))) (q (q (w 0x4f40aa8867048e 0x194c43f8351069e 0x6c26185d70a02 0x52401884cb006a) (w 0xe00d85010596 0x2a0a018c15f02e9 0x1d2c36a85c90112 0xf6c0328247043a)) (q (w 0x1c3410482070992 0x132c261801d0032 0x119c184820d0702 0x140400d8003058e) (w 0x6c163843f009a 0x140200cc4cb0006 0xbbc5d287330046 0xb1c00c858f12ca))))))) (q (q (q (q (q (q (w 0x482001c01b0006 0x2c345d840199772 0x1334486841f0132 0x113c39f8a0c8037) (w 0x1e040d786b28047 0x2fba01ac0f70de6 0x10243be4047805a 0x1dd4373404b8f0e)) (q (w 0xdb412f8b4a809b 0x2b2c21680d680a3 0x1ce406f88e9083e 0x156c01188f080c7) (w 0x130c5c040678a3a 0x4e4176813280d3 0x1c540cc86f880df 0x1c0018ab480fb))) (q (q (w 0x10ec242846e8107 0x6cc36540998006 0x1bca053c6c10da6 0xc4b740ab8356) (w 0x2ee0018bee8163 0x1c5205ec24317d5 0x2fe3c386bb0346 0x3163ec835d0ded)) (q (w 0x14bc29983bd109d 0x3264fd8148818f 0x524058c0b117dd 0x34e50b8148819f) (w 0x35636885bd0db9 0x35e261842309c9 0x38639281990c81 0x3a6271841309c1)))) (q (q (q (w 0x3d6201894f0e85 0x109c07bc43b0c2d 0x3f600184890842 0xc1c7848301ed) (w 0x3de42d86168007 0x49e0e0807902f5 0x135a0a1c4cb1561 0x76403141459402)) (q (w 0x51e11d837480c7 0x10420a5c42f0699 0x25620a7c299110a 0xbb40b8415d8176) (w 0x13140f080e882bf 0x37e20c80de81d3 0x15940b3c0bb0bb1 0x5ae2d7818c82d3))) (q (q (w 0x137c1d6843b01ed 0x5220b9c4c311b2 0x12045f741798aca 0x1b4c265833682ff) (w 0x1cdc0a186c48303 0xd84053818102a2 0x64c1c386d3066e 0x60600e8362814f)) (q (w 0x180412385eb05ad 0x61e1078185029a 0x1a4087802d00cd 0x132c3fc819080cf) (w 0x62607880d4821f 0x2fba0c8c91b11d1 0x20c5f7419995f2 0x130c01684948107))))) (q (q (q (q (w 0x130c5c0848b1762 0x1d040cb81930916 0x29c365402d85ca 0x6f61ab8a70814f) (w 0x70634e819f0d31 0x7040da81a30d85 0xdac0428b7a8383 0x7462c78bee839b)) (q (w 0x2fba0f1c83317dd 0x10fc5f741e78b06 0x7ae2ca8bee83d3 0x2fba0fec96917dd) (w 0x1c045f74205920e 0x82641c8bee840f 0x2fba108cb2d17dd 0x198c5f74213969e))) (q (q (w 0x85e52d8bee842b 0x2fba10ccb9117dd 0x16e45f7421b851a 0x88620d8bee843b) (w 0x2fba112c3dd17dd 0x1a445f7406580ca 0x8a65f28bee844f 0x2fba115cbbf17dd)) (q (w 0x2dc5f7422f8ac2 0x8ce2bf8bee816f 0x2fba11bc68317dd 0xa45f7423b89b6) (w 0xbe0178bee8053 0x2fba028c05117dd 0x3f45f7423d9466 0x26604c8bee81fb)))) (q (q (q (w 0x2fba001c00317dd 0xb45f7417382e6 0x4fe09f8bee805b 0x13820bcc1791349) (w 0x73c2448241808e 0x87c04e424b8996 0x5960b28176813b 0x18a10fc7370d4d)) (q (w 0x1064023424d8986 0x93e27084e51452 0x1302129c1d91765 0x37a12cc1db145e) (w 0x76c12c8a290972 0x76e023899281bf 0x141427d81bb0965 0x6be0d780168377))) (q (q (w 0x2c00888590f29 0x23600a808c84b3 0x96e15880750195 0x9761998339001d) (w 0x98639881a5002d 0x3a132c72914e1 0xdcc1b8823905da 0x54439b87248473)) (q (w 0x2332135c4cb0286 0x6e4055426d821a 0x2ac58487808157 0x122c4d340ab814e) (w 0x9c6265873684df 0x1afc58281b109ad 0xf409841b18f9a 0x9ce0bc874a807b)))))) (q (q (q (q (q (w 0x9220e1c4c70385 0x2164398428184ce 0x23c20b83f8850b 0xa26272870c850f) (w 0x13aa145c5190c41 0x10c1c9428d84c2 0x23c14383c900ba 0x11240b04043882e)) (q (w 0xe040f080e909ca 0x23e266887a80bb 0xc2074c5630291 0x74c0ab8031808e) (w 0x1cc0e98170850f 0x47c14380111012 0x34c00e80050232 0x464091892480e7))) (q (q (w 0x97208fc01d000a 0x74c08f813b00e2 0x1cc00e80050232 0x1c408e892480e3) (w 0x1c600e80050232 0x74c492811d0061 0x464069807102ae 0x2172018c01d000a)) (q (w 0x2e0410040718672 0xae42124073820e 0x28a44e3411983ae 0x4761c48391071a) (w 0x74c1758bb904c9 0x1e7c2de8790823f 0x81428581668247 0x74e023894e8277)))) (q (q (q (w 0x21a20ebcacb129d 0x1c1a086c113021a 0x70436586a9033a 0x1c2446186cc8383) (w 0x96600a825884bb 0x1bfc26784b50361 0xde40c8880c8363 0x6ac0d487cd0f16)) (q (w 0x1e8437f8819035a 0x434045837884cb 0x1e2c0c5818d036a 0x64c3d0856f02a6) (w 0x18c1bc408b8a02 0x18e0d0819d0f9a 0x11c132808b0e32 0x18c40c410d8f42))) (q (q (w 0xde2031c7a10e32 0x9940d484bd0036 0x434031808b0dfe 0x5740a4401b8326) (w 0x2ec0f4846e8117 0xff2086c0ff0922 0x8fc09a4265882e 0x38c24581d512ae)) (q (w 0x1060f4804083ab 0x88a11fc1230bcd 0x44c46b41238246 0xc600680308447) (w 0x13c2143c4c71019 0x130c06f429185e2 0xa4e20e849c81bf 0x3f214dc01d068d))))) (q (q (q (q (w 0x340b540fd883a 0x1cf41c585f6801b 0x1dc06082b3055a 0x69c35f878b006e) (w 0x64c3e683a7034a 0x122c48440c18e32 0x21a433c83930182 0x1b7404c81930f42)) (q (w 0x5ea060c0bb00c6 0xba40fe416b81c6 0x5ac02389310f72 0xe9c0d286bf00ee) (w 0xe4c24584910f9a 0x3040f488e308de 0x26438c81930f42 0x30605d80630dba))) (q (q (w 0x19cc12385f104fd 0x13a417485030a82 0x1f643a5820f03fa 0xf8449883f50136) (w 0x5ac3b1804707aa 0x1afc3c58077003a 0x1f341d381a5034e 0xe4c1ca848b0922)) (q (w 0x7a4471847508de 0x26438c81930f42 0x1fc05d80630dba 0xa3c50a81e48137) (w 0x1f64587820f0c42 0x1f9c204814902ba 0x1d2c3d880470ec6 0x1dc04a801d0232)))) (q (q (q (w 0x69c35f878b0126 0x12443e683a7034a 0x223400f88090916 0x30403f809b10d2) (w 0x1e8405d80630dba 0x19204dc7190326 0x192060c7a10426 0x1cf412882e9044a)) (q (w 0xcc4191832d0332 0xb436e806b0182 0x5040be87a1033e 0x1de2032c01d0f16) (w 0x14ec0b340c18276 0x4663bc8211153e 0x8d408c82190e79 0x30208cc779040a))) (q (q (w 0xba400e88ed0212 0x272060c7790422 0x5043d0834f04aa 0x844060805105d2) (w 0x2c43f340518ef2 0x50406987b1037e 0x1de4028801d0f16 0x1d2c12b834e813b)) (q (w 0x1443bc8141013a 0x8c42f48118813b 0x844028809d0e32 0xc12028c7790282) (w 0x2760a082130476 0x52205bc0bb016d 0xc94197873d0432 0x1461a4809d00a2)))))))) (q (q (q (q (q (q (w 0x44436e8aa70f99 0x21a40d581b30052 0x54c0ad81590dfe 0x1440328719046e) (w 0x1f32028c01d0f16 0x223442b84890362 0x9f4310861f161e 0x1fc3d88299081a)) (q (w 0x1963ec820f0d7e 0x1b62060c1690e95 0x69c0cf87c70fa6 0x1c543cd807d017e) (w 0x1a241a9407d8f0e 0x6f205fc15312f6 0x64c3f98bb900e2 0x1cba038c4cf097e))) (q (q (w 0x7dc3d081098b7a 0xa7c14e88308223 0x10141ab811e8233 0x1ca41b982a90232) (w 0xdc03741198326 0x68436a411f820e 0x5ae55f81988277 0x14042de80bf0de1)) (q (w 0x6b40c980bb0036 0x87a00dc0d50276 0x3205fc1430176 0x634136805702be) (w 0x15e58880bb0316 0x15c00d815309f5 0x1cc202bc01b0326 0xd245358aa51206)))) (q (q (q (w 0x13ec09dc2710176 0x15c37981a90d66 0x15e00d80d50326 0x9c45358111069d) (w 0xacc17380ac82bf 0x144c0af8b8f06e2 0x1402056c1930a02 0x2b42b5815b82b6)) (q (w 0x1d9c06340ad80ae 0x122401188df056a 0x15744ce84a9090e 0x8e05d841d109e) (w 0x35425981a90099 0x6a4376404d815a 0xe0410b40c78d5a 0x64c0a1801d0706))) (q (q (w 0x23a408e81808287 0x47613b80bb0912 0x37c08e80470981 0x64c05d804d0286) (w 0x602026c0ad00ae 0x2b413b859d0326 0x50e023899c823b 0x57e0c98011011e)) (q (w 0x2ec11180a90319 0x10742ae837e82fb 0x8e05d83e70046 0x5f40a980c70285) (w 0x35408e815f0046 0x15c02680ad04ee 0x6a435e40238326 0x19c21940c78dfa))))) (q (q (q (q (w 0x22f42728293158e 0x2ec0638489050e 0x64c02b80ad01aa 0x2b0c00640678046) (w 0x37c1b880a900c2 0x19c51881530bc6 0x9dc02b81930176 0x1a2006c04d015a)) (q (w 0x8c00683890576 0x2e8a006c27300ae 0x67435640238326 0x11c03d404d8e12) (w 0x17d402bc2ed1566 0x6741b983710546 0x37c0c987530176 0x8c34f80d5009a))) (q (q (w 0x15c5384061801a 0x2ec1b983710546 0x13403080df0ea6 0x3540c980230d3e) (w 0x5a416c4023801a 0xdca011c01b0046 0x18bc126404d8326 0x5c202bc01d0176)) (q (w 0x1cc2030c06d0472 0x2e0c02a8061175a 0xbe2033c2ad0566 0x1f0c4c288230c4e) (w 0x8f4123825f02ba 0x1f2c18c8067000a 0x3c4147801d178a 0x1d2c02b8b830e1e)))) (q (q (q (w 0x13ec15682b301aa 0x28dc0c9804d00ae 0x8c006801b003a 0x2ec0c884e08037) (w 0x18c2de86f08047 0x2ec00d86d5032a 0x1fea00dc00d01aa 0x3400d80630b7a)) (q (w 0x27fa006c0bb01aa 0x1384023805d07e6 0x3400dc0bb0916 0x2ee410540578326) (w 0x223c5c081250bbe 0x2e04092893f0176 0x7fa02ec0bb111e 0x32031c1070062))) (q (q (w 0x32033c1931476 0xbd43f5406986ee 0x41c4a0407b855a 0x80c0ab8060815b) (w 0x1ec19980e5015a 0xab4033819300ba 0x52a030c00d00d2 0x1840aa80130592)) (q (w 0x1a41568067001a 0x1ee4174822080c3 0x290c0b88047073e 0x4d405a80b91012) (w 0x2ec21e80ff00a6 0x116c10b405381ca 0xe7c02187b905d2 0x202424280bb008e)))))) (q (q (q (q (w 0x4d4098817b016a 0x14c101803100da 0x7419980e5015a 0x3402e80610c1e) (w 0x1a415680670326 0x29c40cd8b828087 0x1134237405383da 0x14a02ec0bb1106)) (q (w 0x340c98129147e 0x1c82021c04300ae 0x3402180538666 0x3402b80190087) (w 0x5413087088033 0x2200ac00b0022 0xf6083838b007a 0x3407f80310519))) (q (q (w 0x18602b80430242 0x1e440486e30265 0x19e05d8107007a 0x1a619c81470261) (w 0x1e40468afb08d9 0xa3406e80690026 0x5ec02c806700c2 0x340c980bb02ea)) (q (w 0x15c02180150242 0xce40a340598032 0x123c083803e80cf 0x123c1da8472807f) (w 0x19c02440698176 0x10c006819300d2 0x24cc052404980c2 0x1c45c140678732)))) (q (w 0x13ea034c121055e 0x20241f1817100aa 0x48402c80150266 0x340c980610092) (w 0x2ac0570086 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136904634441934),(4,98967590600839),(6,12953255969),(7,98967590600843),(9,98967590600851),(10,1008913529519079457),(11,657604719695413264),(12,106115020079137),(13,123708011446425),(14,1581239),(17,8302025731752900952209),(20,102816619290759),(22,105563720744993),(23,109413957820551),(24,869281600038428811),(25,136355885293748),(26,1008911880117420065),(28,126456051392551),(30,58337312398979500224970887),(31,905311496300560519),(32,801725406336155795),(33,106113476468769),(34,41210936217151951820151936521968410656),(35,1810638),(36,869281598696112161),(37,8855365002463449587776),(38,12953452577),(40,12550856828),(41,106115020038177),(42,7121154862565865291809),(43,15101075489),(44,990898031498002465),(45,9150593972440189042721),(46,65287897919939227067498632),(48,869281599635636257),(49,480379072149235104495424430226),(50,313096667822709076972884748447910046654511),(51,21925178653572060238180577952601734617391300739206),(52,4888615369954964844036339111428129),(53,12550856874),(55,7969808679346279465096),(57,67103352761258620031746186),(62,8855437060061581410337),(65,126457662849171),(69,231),(71,932347937941610635),(75,74962256289212361784475745),(76,14295441558),(77,711651213758660641),(78,12550865079),(79,1058460275534192779),(83,1008911879848075288),(85,1008911880117485601),(87,1069686582993772866731728175118),(88,1974507),(89,15772000427),(91,12550856782),(93,223),(94,128102769434758),(95,8264862008383970091104),(96,1925166),(98,1035913683047817277),(100,999913480378753222),(102,8486502186285650002067),(103,241),(105,207),(106,1245208),(107,1013428674152808593),(108,999917877820973194),(112,58034195383254618657267743),(116,1958095),(122,9187559533578030284881),(123,8486502191785020367054),(124,8634098644228005576842),(125,8191196629278802469009),(126,9187564042676491395266),(128,932333094467477639),(132,80273610948733),(133,16175161569),(134,16711360659),(135,8486448143088510779542),(136,94018043199622),(140,67706967129848492147351585),(143,7969808679346279424135),(144,1008893188419747873),(145,8782530970267713599941270992846879),(147,66498484113164672034906260),(148,106114214731921),(150,6899893026069574566044),(157,8264983606123799126112),(159,136903694655641),(160,12550856883),(162,34155991763780352531103776),(164,234),(166,14206428078128464511811598),(167,279803768724034196522601160718),(168,999886538987937931),(173,10671579275),(174,1925351),(176,1013426478418354370),(177,195611453197918226425913270294),(178,544749838239849159861881372810),(179,238),(181,1117025214779523250),(182,557140119702958263322039992456),(185,8892366595152122937538),(188,1433759),(191,14496817299),(195,463020706561940834398324834318),(196,83566574952471),(203,864778000343892001),(204,136354609922226),(215,44131105699797613446176797),(219,1008911879848984609),(221,1008911882130685985),(224,864778000075456545),(225,1013412731167154326),(230,69520835506133846053937167),(232,16376283314),(233,136904298856654),(234,8301796027828255506579),(235,9187491979584022790289),(237,123709555327136),(239,279805883901640785041268457489),(241,873801144060690566),(242,869295894964707473),(243,16443531475),(244,1728659),(245,16712114389),(247,8855270421928506237040),(250,873790146729820294),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(258,102816619479190),(259,15168348338),(260,136354609963186),(264,1117016964952694967),(265,102816686727303),(266,134155586724023),(268,129205167120557),(269,1121528264047468757),(270,102816619421835),(275,127243907094936548807204902),(276,1121525513992978611),(277,136903694753973),(278,1035927981531652239),(279,132507191697589),(280,1058448728715944075),(281,115),(283,12550856858),(285,102816619356294),(287,1841990940500246534),(288,1013431976446247072),(292,10994736881380184383498),(293,1121520016099385503),(294,123708078530705),(295,8302034751046850707613),(297,8302034751046850683025),(300,1008913531800895521),(301,72845455256526777952116872),(302,878307491057958945),(306,71032583211605124531232907),(308,594269252609454745176567570470),(309,7084270387666558787648),(311,123709152288921),(312,87971601719431),(320,10994750418568285085706),(321,102816686727334),(322,67706930159792552986853409),(324,549710667111678345793808564257),(325,299615645461855733345564278798),(326,67705675727151245697269793),(328,7084391982655930638369),(333,74960558977053760920043654),(350,87421443252366),(353,2312442300355490579888528234397714),(359,8486502173637977514081),(370,1008911880251736097),(373,869290946961055897),(382,113810125037713),(383,299615645461932318730632953888),(390,819738701105192983),(392,136901546942569),(398,255039526444008785631066185753),(400,100065758928919),(437,8486322008206566809616),(444,1179664),(445,194621209395299),(453,869296444452053127),(472,1035941177348661382),(476,8855473083357954695207),(482,123155906273310),(483,1085496716705767594),(485,1884262),(495,435806883542358030672054009992),(507,34154552733070276633559054),(512,96718234826095207838384153),(519,136902150971545),(528,1085491219483205826),(539,102815008792729),(542,122060086124691),(546,2031736),(547,1071970520835145863),(573,100953497265011768407810062),(575,31435871654537908059422734),(587,1121530461929537689),(589,871584749913088801011032358944),(599,15033663581),(600,59),(601,12483428368),(603,72846562295384771910828192),(605,299615645461855742691950067744),(629,711649014735487006),(640,186),(642,12886425664),(648,927820694115704847),(649,106114483216529),(659,279803768724178326555627741209),(667,91282754745880577390796838),(681,1116998272919207993),(719,1020099166546597742856454406176),(723,86441110935733452277014553),(736,96722920708922994317451296),(737,34155991687204313848086545),(738,98967590600794),(742,873804443132616861),(745,34154552728566677006180377),(752,11031603344631304355874),(757,3449143),(758,34155991687204313848217632),(760,3547439),(765,132504104444049),(771,279803768724178326555694850080),(772,14647165183078376472610),(780,11806425149669892284448),(782,3481903),(784,34155991687194967395319822),(786,3383607),(789,3547447),(796,3547457),(797,106390084321065885076414496),(800,702641815480746012),(801,68008977151764571309482017),(805,3383631),(806,3481935),(810,136905372278937),(822,3383655),(824,11142342363015744405542),(828,122059280818311),(835,102815747006621),(837,36573843403009611417452576),(849,1080969473349263407),(874,1294366),(880,79171347030047),(890,11437274089914821189654),(902,1008911880251703329),(914,864771402066083904),(919,80273610948698),(926,98967590600828),(927,121510599205058),(928,864778000343957537),(929,1080987069696835665),(930,8264925050529462878257),(931,7600923336362504347663),(933,1425454),(948,8191178615430451437703),(950,1013410532143808657),(966,87421308977176),(974,72544330885509411087925382),(1003,9150620988537844391975),(1005,2398328957001978265617),(1007,87971601784974),(1008,106113543643278),(1012,44131105699797613446176793),(1015,3383583),(1017,132504104575136),(1019,9150621011627119288416),(1023,19647110820264355939139598),(1028,119310703411353),(1029,3383599),(1040,3547423),(1041,11142297321521979711530),(1046,999911280751091847),(1048,1008911880251637793),(1060,136904768422041),(1064,999905230819901593),(1065,8486367051903113371681),(1066,87971601793177),(1067,3514721),(1075,195),(1076,80273610948732),(1078,19647073926779507122053142),(1084,9150593972441799458873),(1089,534854175943384603354314457224),(1091,38219483530618670629929661365341126678),(1094,122060287369351),(1095,14899765398),(1099,19647258394225192422604814),(1107,3481969),(1113,1035927975893524519),(1116,65289669010057027776749704),(1124,932333094467453063),(1130,842261101920067731),(1134,67705232969259177191153689),(1135,121510599155912),(1138,1013431976244854934),(1145,1008911880251195425),(1161,1013412731167121555),(1170,106115221397657),(1171,136901480038553),(1180,13577312604388730871887),(1181,549710667111534226756569497735),(1190,9187577558973267321032),(1191,136904298954960),(1195,7969714102104837218440),(1196,15772475614),(1200,8855364983771751915550),(1210,871610736541923756916582121486),(1214,1121502421430042769),(1215,1076448282543308939),(1218,8486511180284925698087),(1229,123705729687694),(1231,15772426447),(1233,123709823778976),(1236,70427898814747242860322966),(1237,12214558774),(1246,999917877821104281),(1250,129205166907531),(1260,1121523865061171353),(1268,932347937874485393),(1271,1121530462131069129),(1289,8191178615430451503246),(1291,1925327),(1295,10551893420373096783894),(1300,1013431425616593053),(1307,1490998),(1308,869291496448450713),(1310,106115020095641),(1311,106114483224721),(1315,869295894964723857),(1318,136902150955161),(1326,1121496924475826326),(1330,1116954837042126938),(1332,11142297321521979711502),(1333,102815075917971),(1334,5866749245605387747352),(1338,927828394320977935),(1339,12885925952),(1341,1572928),(1342,15033409632),(1343,1835104),(1345,1687630),(1350,1966192),(1354,824246703410593939),(1355,118760544657558),(1357,999886538719502471),(1374,999901932352168075),(1375,16175194339),(1378,55617118610871343442477204),(1381,1013426478418247825),(1386,12987016787981905813536),(1399,941344690761965702),(1409,7600878300365559554063),(1411,114912791191690),(1415,1117019159747502185),(1435,124806650757288),(1457,13208413754460270772262),(1463,810742502202212376),(1469,8486430115490425069607),(1472,14899937475),(1486,23878056036510077672480790),(1505,299615645461932311582263738393),(1506,136902151151776),(1517,136347495702621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575442 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11c05d80e900cd 0x13403480550232 0x1cfc46f83e302e2 0x4cc19c848f1012) (w 0x64c03080490262 0x10c00a8121001a 0x12602c801900ae 0x1cfc05d83a10191)) (q (w 0x2ec1d084731012 0x5402c8047020e 0x3402480570086 0x15615a80688093) (w 0x3e004800f0519 0x10c00c80550099 0x69438c404d80ae 0x26a202ac7cd0d7e))) (q (q (w 0x12444ec833d00c6 0x11cc01280bc80b3 0x1ca031c0bb0272 0x16400780630062) (w 0x2ec248833d13b2 0x38c00c80150326 0x10c090800d0092 0x182018c057002b)) (q (w 0x48202cc00d020e 0x3402b8043124a 0x10c37086d480c3 0x1fdc4c2847e80c7) (w 0x1f1405d89590f86 0x1d2c3a280810b76 0x1c3c00e803105d6 0x11cc1ca87c70d66)))) (q (q (q (w 0x38c19c800f00c6 0x10c090804d0032 0x124030812b00ae 0x15402c80bb001a) (w 0x2b12007c0570086 0x3440098a390672 0x7fc2de85c48027 0x4e02f801310d2)) (q (w 0x1f7c447827110a2 0x6628980bb020a 0xc60fd81f90331 0x1882021c8b30a6d) (w 0xf2c01c85bd14ca 0x49c14c895900ca 0x4ac1bc8149151a 0x743f9874306e2))) (q (q (w 0xac416801b00fe 0x4144648019008e 0x223424880a10e96 0x3aa00cc0bb0fbe) (w 0x6401e838b124a 0x660828099000e 0x223c42880130fbd 0x3c00c80bb020a)) (q (w 0x64c00e8a37001a 0x124401981d08027 0x8040f480db02fe 0x7451b80190026) (w 0x21440c987df00be 0x340078105111e 0x14c006400f8176 0x2ec0b6400d801e))))) (q (q (q (q (w 0xd421b81ba801f 0x3c009c00d0122 0x2ec089818b003e 0x122c009400f8326) (w 0x44c0c9800f00de 0x64c05d818f003e 0x190c53d400f8226 0x9c40c581b702a6)) (q (w 0x44c00681930176 0x64c1384013801e 0x12cc0da85048033 0x3400780d50026) (w 0xe7445c400f8032 0x1dc03a83930012 0x223406140138016 0x64c05d893a8033))) (q (q (w 0x139c33c8a28803f 0x64c05d801f1062 0x7e007800b001a 0x139c514803b0031) (w 0x2ec00f870d0382 0x3c005800d0326 0x64c05d82888033 0xfa00fc00f001a)) (q (w 0x2c2738a2902de 0x4cc07380128057 0x20c401b811f0272 0x6400f81070056) (w 0x4e007800d0326 0x65c083803700b9 0x340c980130e82 0x1f0a009c00f000e)))) (q (q (q (w 0x3940bd401990a6 0x32c12d82b70012 0x202403b8193006e 0x122c41882e50016) (w 0x7e006800f0026 0x1c002802902c9 0xb9403b81930186 0x89c30d402b9062)) (q (w 0x14641078a7b04fa 0x22c00c403380fe 0x1f40158a370066 0x16c05d8047003e) (w 0x1d2c065828f0922 0xdc06180950126 0x2c40480770326 0x122c006883105ca))) (q (q (w 0x702009c00f0026 0x1c3400cc741049a 0x3c005800d0026 0x122c51484e08027) (w 0x2ec0e08831032e 0x3c005800d0326 0x2b2a00fc0130776 0x7c01b870d11ca)) (q (w 0x3405d80250042 0x7e009800f0016 0x3c005800d0031 0x39c0b082408043) (w 0x4cc009800b0176 0x64c010848b020e 0x41c245805d003e 0x7c00381930042)))))) (q (q (q (q (q (w 0x26c2de88f2800f 0x1c3868107000a 0x29b2003c00d001e 0x1ab4447826f036a) (w 0x2ec1c080110ef6 0x35a005c007001a 0x3e082848b0326 0x2bba009c0110499)) (q (w 0x64c07f895703aa 0x1c9200fc48b000e 0x8627580170346 0x62012c0bb1379) (w 0x3fc041402b84ba 0x1b402381768067 0x64c05d815704ca 0x38c020403b8a02))) (q (q (w 0x1c14281e302aa 0x964172870d0a02 0x96401d403d801a 0x34172803d1062) (w 0xec07381708077 0x14040ab870d0326 0x20c4172803d00da 0x139201dc149001a)) (q (w 0x2e040c9843d1596 0x38201ec48b0176 0x2e0401e84eb04a6 0x122c003800d0176) (w 0x7c272403d8076 0x122c01e81970042 0x1c00681930176 0xec006802b0076)))) (q (q (q (w 0xec08d8018803f 0x66006801f0022 0xb401d8013003d 0x122c1274013801a) (w 0x35400981970176 0x7c008803b0032 0x2af2008c00d0326 0x140400881930176)) (q (w 0x6d44cd8b6e8027 0x2a410181ff0402 0x1c940bc800b002e 0x64c280801114d6) (w 0x42005c007001a 0x1a1c321400f801e 0x1c94088800b001e 0x29ac003800d0026))) (q (q (w 0x2e28080110326 0x70c4f487e90f19 0x29ac005808f0e4a 0x340c985010022) (w 0x3c0d74013800e 0x1c9400986430c82 0x1c006800b011e 0x64c280801114d6)) (q (w 0x4ec148818a8017 0x2ec0558035020a 0x44003800d0326 0x9aa003c00b0a02) (w 0x29c0db80bf0372 0x440058007086e 0x1e0c9800d0a02 0x19aa005c2030061))))) (q (q (q (q (w 0x24e2006c37b047e 0x18ca007c4f709f2 0x11ec0c24011844e 0x196c32586651042) (w 0x7ac24b40138176 0x360f9800c802f 0x1eea00cc0fd03a5 0x7e3db87bf16c6)) (q (w 0x1bdc042829914d1 0x8637786f90d36 0x362015c0bb1059 0x2ec54d402d8176) (w 0xd605d81508063 0xb3a01dc0bb0ed1 0x2ec04b403d8176 0x10605d80fa807f))) (q (q (w 0x332024c0bb0cf1 0x2ec07b404d8176 0x15605d8a1280a7 0x77a02bc0bb10a1) (w 0x9dc2b640598532 0x17613b874480b7 0x8b2026c2770099 0x170c359406184ee)) (q (w 0x10b435b40638e86 0x1e5c1478295096e 0xae1d0802a80cb 0x19e0518113088d) (w 0x1a610d804703ad 0x29c01d803511b9 0x140201ac193036e 0x54c280403b83c6)))) (q (q (q (w 0x1be0ac850080db 0x1402038c34f0a01 0x12c4124407386a2 0x1e60a0850080eb) (w 0x140203dc8d50a01 0x814280407d9226 0x2364e285008103 0x1402048c2110a01)) (q (w 0x1ac2804093842a 0x256141850080d7 0x140204bc2190a01 0x10dc28040418082) (w 0x2862e685008137 0x1402051c12d0a01 0x8bc28040a58462 0x2a605b8500814f))) (q (q (w 0x1402056c2370a01 0x12c416140b58476 0xa60148500816f 0x1402017c02f0a01) (w 0x84c28040b9843a 0x2f60c385008177 0x140205fc4b10501 0x144280408f811e)) (q (w 0x27604e850080a3 0x2aa060c0c10291 0x90c2984035806a 0x31e4f7894c8187) (w 0x2fe13385e1017d 0x29ea02dc05b02cd 0x64c54a8855006a 0x2dec37a86ce806b))))))) (q (q (q (q (q (q (w 0x32e0e582708193 0x1d3c3be831d0f09 0x2dec2e940cd8e0e 0x33436540d18b4e) (w 0x2c0c04480c8819b 0xa5c31887ff0c4a 0xc2c04e40c98c32 0x60c09e80ac81af)) (q (w 0x36605480c10112 0x36e36783130ea9 0x376044803907ed 0x37436780d10ea9) (w 0x1b5430c86310fde 0x1c34060815d019a 0xe45ce40d1951a 0xc4c4d540dd8182))) (q (q (w 0xa5c06e80d5061a 0x36e06d8a8d0182 0x36c36183130e05 0x1c340ae80d114f6) (w 0x403a40d18162 0x182417d8615016e 0x18040a682630bd6 0xc3c2d3820f110e)) (q (w 0x1e1406683170312 0x1d3c3be86cb0e8e 0x8cc38387230f06 0x76403240018182) (w 0x83c1b58559018a 0xd9451b81630772 0x1f6c3ff87ef0c62 0xc840448a1f0192)))) (q (q (q (w 0x3440008a830182 0x19636a853502ba 0x19451b831301a9 0x1c29a815d0002) (w 0x2a3431d877e8003 0x3643f7865b0162 0x14405487070f02 0x2d2032c70d0002)) (q (w 0x9fc1068081022e 0x180c30e806b048e 0x304054808901b2 0x2a341e2860680d7) (w 0x1c3c05480c10162 0x1c34032806b01ae 0x29dc02840658002 0x1864546406b8002))) (q (q (w 0x1fbc318809d0616 0x1ac36a80c101b2 0x1c00080650216 0x83404a40018292) (w 0xa5c30c827d0616 0x253c0b540658182 0x29c10380470842 0x1ae03c8167157e)) (q (w 0x1fbc30e863100c9 0x30406c80890c06 0x21b451b40658152 0x1c076803901aa) (w 0x149c51b4075852e 0x1b425780d514fe 0x43c1148072812b 0x1d404a800102ba))))) (q (q (q (q (w 0x5745468a7b0182 0x89a03aca830002 0x26143e187cb0fee 0x2f6a04ac0c10eb2) (w 0x35424d80451786 0x215c0ae80950796 0x2a3430c86330c6e 0x154c0608a7b000e)) (q (w 0x22c02d404580ea 0x11606780450182 0x91c33881cd04f5 0x2942a38b070a86) (w 0x229c11481e70ae6 0x18d406380531016 0xa5c4a780f50c62 0x2a3403480470802))) (q (q (w 0x57453d80d50912 0x406080450162 0x2c3a022ca37000e 0x3400f84ff0b7a) (w 0xfdc07780f3009e 0xe41e5886d04f2 0x1864318880b0cda 0x57429a8a8d052e)) (q (w 0x35405882330182 0x1c022855314f6 0x29f2006c149146e 0x1b418584af0c0e) (w 0x45454680ad060a 0x14405480790182 0x7e0068a7b0002 0x7c055806d0069)))) (q (q (q (w 0xb200fc00d0002 0xbc04982090b5a 0xc1403781f501f2 0x2e408a80730102) (w 0x4058802d80f2 0x144200fc00d003e 0x83418583f70b7a 0x13404083050eda)) (q (w 0x1e40608115151a 0x4016805102ba 0x600f800d14f6 0x3600f806b0019) (w 0x285c00680070001 0x22405e40018292 0x3040ae83cb1506 0x28dc06a86d501e2))) (q (q (w 0x34c0a48001003a 0xa645238378801b 0x21c05f401f851e 0x7c2b9827d1046) (w 0x7c41858317061e 0x229c17d82f9001e 0x199432f85f10c56 0x53a007c40915aa)) (q (w 0x42439e401f810a 0x32c4be897f178a 0x7c1bc81cb0a26 0x29fc00780ed0106) (w 0x2a0c06a8039095e 0x740608a8d0796 0x14d4045800d0142 0x405881670ac6)))))) (q (q (q (q (q (w 0x11f4345400f8292 0x12bc53f85190632 0x2a341e5844501aa 0x57400080a10162) (w 0x3e0a4800d001e 0xb60008a170495 0x14641bc840300b1 0x2a3422280231346)) (q (w 0xf2c01c80471506 0x74060899f0162 0xb4000815d039e 0x36006800f0292) (w 0x100c0bf809f0f39 0x740068a36801f 0x30a000c0070002 0x4c057400d877e))) (q (q (w 0x1ec404484090246 0xa5c3e8873b0f82 0x2b542ea88968047 0x22420480130072) (w 0x3040118a83052e 0x2a3453d80010922 0x34c0ae86d514fe 0xf2c28c80108027)) (q (w 0x111418a86190072 0x2a3451b8a7b0182 0x2008c01302ba 0x25d2009c079124e) (w 0x1943c0877f0096 0x2a4060808907ce 0x1fbc32d86030c9a 0x2ec01e402381b2)))) (q (q (q (w 0x43f287c703de 0x2ec18585ec805b 0x258414b803f0a32 0x1c1c38787110e2e) (w 0x4c0ae802d0046 0x4405483e7012e 0x25c59b40118182 0x27419683230122)) (q (w 0x1cba009c0130002 0xf1c2a0802b079a 0x42e280b30a9e 0xf3443440238ab2) (w 0x153c1e385410056 0x8c2de873d0166 0x4fc32a8559021a 0x42011c0010922))) (q (q (w 0xc2c18840118162 0x22407a83f70c42 0x45418069008e 0x34c0608a8d052e) (w 0x574060803902ba 0x57401180188057 0x660088a7b0056 0x8e3c3851904d1)) (q (w 0x2a0c18a808907ed 0x5cc5468039088a 0x4060848b008e 0x29ec00c801102ba) (w 0x4c36a8a17146e 0x8a008c149000e 0x1e143c4877d041e 0x1fdc03140138e9e))))) (q (q (q (q (w 0x12b400f401990f2 0x1ebc37e87bf0d7a 0x2b543d4401f8fae 0x18dc28c84ad10ae) (w 0xc5430c85ed0042 0xbfa010c59f1016 0x1d54372875b095a 0x167c40580430042)) (q (w 0x26c5468019003e 0x1d0c35180110002 0x4e060808b0026 0x6600882fd0001) (w 0xc54b83b11105 0x714082809b0922 0xe00080410062 0xc2b1808f0f39))) (q (q (w 0x40e280310082 0xc2c42440038022 0x199428b86390b82 0x26c06084d7028a) (w 0x12bc53f80010022 0x1a8c00880010136 0x29ec060808b0006 0x22c0018743003f)) (q (w 0x19c0074003951a 0x440008491003e 0xe54680030ac6 0x111451b84090975) (w 0xa5c53f8a830796 0x30400c8a8d14f6 0x285c00180130116 0x52405880070292)))) (q (q (q (w 0x424581da8007 0x400880030392 0xec0fb8070801f 0x1f40078101011e) (w 0x400880030392 0x15409780248007 0x1bc14d8029005e 0x2b41828a5d02b6)) (q (w 0x4400180790206 0xef429640038002 0x18401382450272 0xc00e80010182) (w 0x3c0f283de801f 0xdc1c580090566 0x400181dd000a 0x2f1451f80a2800b))) (q (q (w 0xc0ee8a4d12fa 0x28f405140098002 0xc0ee8129147e 0x154413a400f8002) (w 0x39400282ad0166 0x2641c9807702f6 0x23400581070092 0x7740198047001e)) (q (w 0xc0ae80090002 0x142fd800e800b 0x135c02e40058006 0x1fbc453865b0aea) (w 0x4dc07681850c06 0x8ac0758517001a 0x12440198a8d1092 0x5c52687430182)))))))) (q (q (q (w 0x1b540018001067a 0x45268015095e 0x260608a750006 0xde401c814f1519) (w 0xc00e84af14fe 0xa64145400d8182 0x3041bc83cb0072 0x2a342228003003a)) (q (w 0x14004874314ea 0x52405880c102ba 0x17c207800a800b 0x71c03d82bd00ae) (w 0x1400180010062 0x1fc045800c8013 0x1405080010fc2 0x33c00380090006))) (w 0x78400d400581a6 0x219c0018001000a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h55 h61 h94 h95 h107 h109 h114 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575442 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z902 82),Z2010,Z3463⟩,⟨Z308,Z1156,(R u107 Z2250 107),Z3830⟩,⟨Z543,Z1381,(R (R Z2619 u55 55) u59 59),Z3962⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),(R u61 Z2919 61),Z4070⟩⟩,⟨⟨(R u65 Z116 65),Z962,Z2051,Z3543⟩,⟨Z343,Z1212,Z2285,Z3899⟩,⟨Z597,Z1421,Z2680,Z3986⟩,⟨Z784,(R u107 Z1790 107),(R (R Z3092 u59 59) u64 64),(R Z4102 u126 126)⟩⟩,⟨⟨Z177,(R u82 Z1011 82),(R Z2115 u109 109),Z3637⟩,⟨Z400,Z1235,(R (R Z2380 u109 109) u126 126),Z3918⟩,⟨Z620,Z1441,(R Z2750 u125 125),Z4021⟩,⟨Z806,Z1850,(R u63 (R u61 Z3135 61) 63),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z1076,(R u107 Z2203 107),Z3762⟩,⟨Z455,(R u18 Z1297 18),(R Z2484 u128 128),Z3941⟩,⟨(R Z668 u109 109),Z1606,(R u127 Z2843 127),Z4048⟩,⟨Z822,(R u98 Z1948 98),Z3321,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z910 82),Z2019,Z3488⟩,⟨Z320,(R Z1179 u95 95),(R u107 Z2255 107),Z3858⟩,⟨(R u107 Z548 107),(R (R Z1393 u95 95) u123 123),Z2630,Z3968⟩,⟨Z754,(R u98 Z1731 98),Z2958,Z4077⟩⟩,⟨⟨(R u65 Z126 65),Z966,Z2055,Z3578⟩,⟨Z349,Z1216,Z2329,Z3903⟩,⟨Z605,Z1426,Z2691,Z3993⟩,⟨Z788,(R u34 Z1801 34),Z3111,Z4108⟩⟩,⟨⟨(R Z190 u66 66),Z1048,(R u98 Z2148 98),Z3651⟩,⟨Z404,Z1267,(R u127 (R u107 Z2425 107) 127),Z3924⟩,⟨Z633,Z1447,Z2755,Z4032⟩,⟨Z810,Z1882,(R u63 (R u61 Z3139 61) 63),Z4138⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1103 82),(R u107 Z2214 107),Z3773⟩,⟨(R Z509 u66 66),(R u82 Z1322 82),Z2488,Z3946⟩,⟨Z698,(R (R Z1631 u31 31) u64 64),(R u127 Z2850 127),Z4053⟩,⟨Z827,Z1959,Z3328,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z948,Z2031,Z3496⟩,⟨Z331,Z1184,(R u107 Z2259 107),Z3866⟩,⟨Z555,Z1399,(R Z2644 u123 123),Z3975⟩,⟨(R Z776 u95 95),(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z972 18),Z2059,Z3614⟩,⟨Z353,Z1224,Z2342,(R Z3908 u109 109)⟩,⟨Z612,Z1430,(R Z2696 u114 114),Z4000⟩,⟨Z792,(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),(R Z4113 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),Z1058,(R u98 Z2157 98),Z3688⟩,⟨(R u65 Z437 65),Z1274,Z2446,(R Z3930 u109 109)⟩,⟨Z646,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2789,Z4036⟩,⟨Z814,(R u34 Z1910 34),(R u61 Z3185 61),(R Z4151 u126 126)⟩⟩,⟨⟨Z281,(R u82 Z1115 82),(R (R u107 Z2220 107) u123 123),Z3791⟩,⟨Z518,Z1349,(R Z2538 u114 114),(R Z3951 u109 109)⟩,⟨(R Z718 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z4060⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1984 u47 47) u55 55),Z3339,(R u18 (R u1 Z838 1) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z952,Z2042,Z3536⟩,⟨Z335,Z1192,Z2266,Z3895⟩,⟨Z559,Z1404,Z2652,(R Z3980 u126 126)⟩,⟨Z780,(R u107 Z1777 107),(R (R Z3016 u114 114) u126 126),Z4095⟩⟩,⟨⟨Z173,(R u82 Z1007 82),Z2064,Z3619⟩,⟨Z391,Z1228,Z2370,Z3913⟩,⟨Z616,Z1437,Z2733,Z4014⟩,⟨Z796,(R u98 Z1837 98),(R u63 (R u61 Z3125 61) 63),(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),Z1065,(R u107 Z2197 107),Z3756⟩,⟨(R u65 Z447 65),Z1285,(R (R Z2460 u47 47) u64 64),Z3936⟩,⟨Z656,Z1513,(R u127 Z2834 127),Z4041⟩,⟨Z818,(R u98 Z1938 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4157 u126 126)⟩⟩,⟨⟨Z293,(R (R Z1151 u31 31) u55 55),Z2235,Z3823⟩,⟨(R Z536 u43 43),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3957⟩,⟨(R Z722 u94 94),(R u34 (R u1 Z1666 1) 34),(R Z2907 u128 128),(R Z4064 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2006,Z3424,(R u82 (R u65 Z864 65) 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z903 82),Z2011,Z3464⟩,⟨Z309,Z1168,(R u107 Z2252 107),Z3831⟩,⟨Z544,(R (R Z1389 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3964⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2946,Z4071⟩⟩,⟨⟨(R u65 Z117 65),Z963,Z2052,Z3559⟩,⟨Z344,Z1213,(R u61 Z2286 61),Z3900⟩,⟨Z599,Z1423,Z2681,Z3987⟩,⟨Z785,(R u107 Z1792 107),(R (R Z3093 u59 59) u64 64),(R Z4104 u109 109)⟩⟩,⟨⟨Z185,(R u82 Z1012 82),Z2117,Z3639⟩,⟨Z401,Z1260,(R u127 (R u107 Z2414 107) 127),Z3919⟩,⟨Z621,Z1442,(R Z2751 u125 125),(R Z4024 u109 109)⟩,⟨Z807,Z1852,(R u63 (R u61 Z3136 61) 63),Z4135⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1077 18),(R u107 Z2205 107),Z3763⟩,⟨Z486,(R u18 Z1299 18),(R Z2485 u128 128),Z3942⟩,⟨(R Z669 u109 109),Z1617,(R u127 Z2846 127),(R Z4049 u126 126)⟩,⟨Z823,(R u98 Z1949 98),Z3324,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u82 (R Z916 u66 66) 82) u114 114),Z2020,Z3491⟩,⟨Z328,(R Z1180 u95 95),(R u107 Z2256 107),Z3860⟩,⟨Z550,Z1394,Z2633,Z3969⟩,⟨(R Z773 u95 95),(R u98 Z1732 98),(R (R Z2959 u123 123) u125 125),(R Z4078 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z967,Z2056,Z3579⟩,⟨Z350,Z1217,Z2332,Z3904⟩,⟨Z607,Z1427,Z2692,Z3994⟩,⟨Z789,(R u34 Z1802 34),Z3112,Z4109⟩⟩,⟨⟨(R Z191 u66 66),Z1051,(R u98 Z2151 98),Z3680⟩,⟨Z405,Z1268,(R u127 (R u107 Z2427 107) 127),Z3925⟩,⟨Z634,Z1490,Z2768,(R Z4033 u126 126)⟩,⟨Z811,Z1888,(R u63 (R u61 Z3140 61) 63),Z4139⟩⟩,⟨⟨Z244,(R u82 Z1108 82),(R (R u107 Z2217 107) u123 123),Z3774⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),Z2513,Z3947⟩,⟨Z701,Z1649,(R u127 Z2852 127),(R Z4055 u109 109)⟩,⟨Z828,(R (R Z1979 u47 47) u55 55),Z3333,(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z949,Z2039,Z3517⟩,⟨Z332,Z1187,Z2261,Z3868⟩,⟨(R u107 Z556 107),Z1400,(R Z2645 u123 123),Z3976⟩,⟨Z777,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2965,(R Z4084 u109 109)⟩⟩,⟨⟨Z139,(R u82 Z997 82),Z2060,Z3616⟩,⟨Z378,Z1225,Z2344,Z3909⟩,⟨Z613,Z1432,(R Z2697 u114 114),Z4006⟩,⟨Z793,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),(R Z4124 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),Z1059,(R u98 Z2160 98),Z3729⟩,⟨(R u65 Z440 65),Z1277,(R (R Z2456 u47 47) u64 64),Z3931⟩,⟨Z647,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2795,Z4037⟩,⟨Z815,(R u98 Z1932 98),(R u61 Z3186 61),Z4153⟩⟩,⟨⟨Z282,(R u82 Z1121 82),(R (R u107 Z2221 107) u123 123),Z3792⟩,⟨Z520,(R Z1362 u31 31),(R Z2539 u114 114),Z3952⟩,⟨Z719,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z4061⟩,⟨(R u18 (R u1 Z840 1) 18),Z1990,Z3341,(R u18 (R u1 Z840 1) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z953,Z2044,Z3539⟩,⟨Z336,Z1202,Z2267,Z3896⟩,⟨Z565,Z1406,Z2673,Z3982⟩,⟨Z781,(R u107 Z1780 107),(R (R Z3017 u114 114) u126 126),Z4096⟩⟩,⟨⟨Z174,(R u82 Z1008 82),(R u107 Z2093 107),Z3620⟩,⟨Z394,Z1229,(R (R Z2376 u109 109) u126 126),Z3914⟩,⟨Z617,Z1438,Z2739,(R Z4015 u126 126)⟩,⟨Z797,(R u98 Z1838 98),(R u63 (R u61 Z3126 61) 63),(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),Z1069,(R u107 Z2198 107),Z3758⟩,⟨(R u65 Z449 65),Z1286,Z2468,Z3938⟩,⟨Z658,Z1515,(R u127 Z2837 127),Z4044⟩,⟨Z819,(R u98 Z1942 98),Z3317,Z4158⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1153 u31 31) u55 55),Z2240,Z3826⟩,⟨Z539,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3958⟩,⟨(R Z723 u94 94),(R u34 (R u1 Z1669 1) 34),(R Z2909 u128 128),Z4066⟩,⟨(R u82 (R u65 Z866 65) 82),Z2007,Z3445,(R u82 (R u65 Z866 65) 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z906 82),Z2013,Z3465⟩,⟨Z310,(R Z1176 u95 95),(R u107 Z2253 107),Z3832⟩,⟨(R u107 Z545 107),(R (R Z1390 u95 95) u123 123),Z2623,Z3965⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2947,Z4073⟩⟩,⟨⟨(R u65 Z118 65),Z964,Z2053,Z3572⟩,⟨Z347,Z1214,(R u61 Z2296 61),Z3901⟩,⟨Z601,Z1424,Z2682,Z3988⟩,⟨Z786,Z1795,(R (R Z3094 u59 59) u64 64),Z4105⟩⟩,⟨⟨Z186,Z1021,(R u34 Z2128 34),Z3641⟩,⟨Z402,Z1262,(R u127 Z2416 127),Z3921⟩,⟨Z622,Z1444,(R Z2752 u125 125),Z4025⟩,⟨Z808,Z1866,(R u63 (R u61 Z3137 61) 63),Z4136⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1081 18),(R u107 Z2207 107),Z3764⟩,⟨Z497,(R u18 Z1306 18),(R Z2486 u128 128),Z3944⟩,⟨(R Z670 u109 109),(R (R Z1629 u31 31) u64 64),(R u127 Z2847 127),Z4050⟩,⟨Z825,(R u98 Z1950 98),Z3325,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z917,Z2021,Z3493⟩,⟨Z329,(R Z1181 u95 95),(R u107 Z2257 107),Z3861⟩,⟨(R u107 Z551 107),Z1395,(R Z2641 u123 123),(R Z3971 u109 109)⟩,⟨(R Z774 u95 95),(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4079⟩⟩,⟨⟨(R u65 Z128 65),Z969,Z2057,Z3602⟩,⟨Z351,Z1222,Z2333,Z3905⟩,⟨Z608,Z1428,(R Z2694 u114 114),(R Z3997 u109 109)⟩,⟨Z790,(R u34 Z1814 34),Z3113,Z4110⟩⟩,⟨⟨(R Z193 u66 66),Z1053,(R u98 Z2152 98),Z3684⟩,⟨(R u1 Z417 1),Z1271,(R u127 Z2428 127),Z3927⟩,⟨Z643,(R (R Z1494 u94 94) u95 95),Z2782,Z4034⟩,⟨Z812,Z1894,(R u61 Z3182 61),(R Z4140 u126 126)⟩⟩,⟨⟨Z275,(R u82 Z1109 82),(R u107 Z2218 107),Z3784⟩,⟨Z512,(R u82 Z1328 82),Z2525,Z3948⟩,⟨Z704,(R (R Z1653 u94 94) u95 95),Z2855,Z4056⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1982 u47 47) u55 55),Z3335,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z950,Z2040,Z3521⟩,⟨Z333,Z1190,Z2262,Z3875⟩,⟨(R u107 Z557 107),Z1401,(R Z2646 u123 123),Z3977⟩,⟨Z778,Z1746,Z2994,Z4086⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z998 82),Z2062,Z3617⟩,⟨Z385,Z1226,Z2345,Z3910⟩,⟨Z614,Z1433,Z2700,Z4009⟩,⟨Z794,(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),Z1063,(R u98 Z2161 98),Z3733⟩,⟨(R u65 Z443 65),Z1280,(R (R Z2458 u47 47) u64 64),Z3934⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R (R Z2804 u114 114) u126 126),Z4038⟩,⟨Z816,(R u98 Z1936 98),(R u61 Z3187 61),Z4154⟩⟩,⟨⟨Z287,(R Z1126 u94 94),(R (R u107 Z2222 107) u123 123),Z3799⟩,⟨Z524,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3953⟩,⟨(R Z720 u94 94),(R (R Z1657 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z4062⟩,⟨(R u82 (R u65 Z859 65) 82),Z2003,Z3355,(R u82 (R u65 Z859 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z960,Z2045,Z3540⟩,⟨Z340,Z1210,Z2275,Z3897⟩,⟨Z594,Z1411,Z2678,Z3983⟩,⟨Z782,(R u107 Z1781 107),Z3071,Z4100⟩⟩,⟨⟨Z175,(R u82 Z1009 82),(R u107 Z2094 107),Z3632⟩,⟨Z396,Z1230,(R (R Z2378 u109 109) u126 126),Z3916⟩,⟨Z618,Z1439,(R Z2747 u125 125),(R Z4016 u126 126)⟩,⟨Z804,(R u98 Z1839 98),(R u63 (R u61 Z3127 61) 63),(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1070,(R u107 Z2200 107),Z3760⟩,⟨(R u65 Z450 65),Z1288,Z2474,(R Z3939 u126 126)⟩,⟨(R Z666 u109 109),Z1516,(R u127 Z2840 127),Z4045⟩,⟨Z820,(R u98 Z1943 98),Z3318,Z4159⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1154 u31 31) u55 55),Z2242,Z3828⟩,⟨Z541,Z1369,(R (R Z2615 u55 55) u59 59),Z3959⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),(R Z2910 u128 128),Z4067⟩,⟨(R u18 (R Z900 u2 2) 18),Z2008,Z3460,(R u18 (R Z900 u2 2) 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z907 82),Z2016,Z3467⟩,⟨Z316,(R Z1177 u95 95),(R u107 Z2254 107),Z3854⟩,⟨(R u107 Z547 107),(R (R Z1392 u95 95) u123 123),Z2627,Z3966⟩,⟨Z752,(R u98 Z1730 98),Z2948,Z4075⟩⟩,⟨⟨(R u65 Z125 65),Z965,Z2054,Z3575⟩,⟨Z348,Z1215,(R Z2298 u47 47),Z3902⟩,⟨Z603,Z1425,Z2690,Z3992⟩,⟨Z787,(R u34 Z1800 34),(R (R Z3096 u59 59) u64 64),Z4106⟩⟩,⟨⟨(R Z188 u66 66),Z1023,(R u98 Z2145 98),Z3644⟩,⟨Z403,Z1265,(R u127 Z2418 127),Z3923⟩,⟨Z631,Z1446,Z2753,Z4030⟩,⟨Z809,Z1881,(R u63 (R u61 Z3138 61) 63),Z4137⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1083 18),(R u107 Z2209 107),Z3765⟩,⟨Z498,(R u82 Z1316 82),(R Z2487 u128 128),Z3945⟩,⟨Z671,(R (R Z1630 u31 31) u64 64),(R u127 Z2849 127),Z4052⟩,⟨Z826,Z1958,Z3327,(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z935,Z2026,Z3495⟩,⟨Z330,Z1182,(R u107 Z2258 107),Z3864⟩,⟨(R u107 Z554 107),Z1397,(R Z2642 u123 123),Z3972⟩,⟨(R Z775 u95 95),(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4080⟩⟩,⟨⟨(R u65 Z129 65),Z970,Z2058,Z3613⟩,⟨Z352,Z1223,Z2339,Z3906⟩,⟨Z610,Z1429,(R Z2695 u114 114),(R Z3998 u109 109)⟩,⟨Z791,(R u98 Z1826 98),Z3117,Z4112⟩⟩,⟨⟨(R u1 Z206 1),Z1057,(R u98 Z2154 98),Z3686⟩,⟨(R u1 Z423 1),Z1273,Z2435,Z3928⟩,⟨Z645,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2783,Z4035⟩,⟨Z813,(R Z1900 u109 109),(R u61 Z3184 61),Z4145⟩⟩,⟨⟨Z276,(R u82 Z1114 82),(R (R u107 Z2219 107) u123 123),Z3787⟩,⟨Z515,(R u82 Z1329 82),(R Z2537 u114 114),Z3949⟩,⟨Z715,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4059⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1983 u47 47) u55 55),Z3337,(R u18 (R u1 Z836 1) 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z951,Z2041,Z3524⟩,⟨Z334,Z1191,Z2265,Z3881⟩,⟨(R u107 Z558 107),Z1402,Z2647,Z3979⟩,⟨Z779,(R Z1770 u43 43),Z2995,Z4092⟩⟩,⟨⟨Z172,(R u82 Z1000 82),Z2063,Z3618⟩,⟨Z388,Z1227,Z2368,Z3912⟩,⟨Z615,Z1436,Z2710,Z4010⟩,⟨Z795,(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),Z1064,(R u98 Z2163 98),Z3735⟩,⟨(R u65 Z446 65),Z1282,(R (R Z2459 u47 47) u64 64),Z3935⟩,⟨Z652,Z1512,(R (R Z2805 u114 114) u126 126),(R Z4040 u109 109)⟩,⟨Z817,(R u98 Z1937 98),(R u127 Z3260 127),Z4156⟩⟩,⟨⟨Z288,Z1129,Z2223,Z3800⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1663 1) 34),(R Z2906 u128 128),Z4063⟩,⟨(R u82 (R u65 Z862 65) 82),Z2005,Z3395,(R u82 (R u65 Z862 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z961,Z2046,Z3542⟩,⟨Z341,Z1211,(R u61 Z2284 61),Z3898⟩,⟨Z595,Z1413,Z2679,Z3984⟩,⟨Z783,(R u107 Z1789 107),Z3091,(R Z4101 u126 126)⟩⟩,⟨⟨Z176,(R u82 Z1010 82),(R u107 Z2106 107),Z3633⟩,⟨Z397,Z1231,(R (R Z2379 u109 109) u126 126),(R Z3917 u126 126)⟩,⟨Z619,Z1440,(R Z2748 u125 125),Z4019⟩,⟨Z805,(R u98 Z1841 98),(R u63 (R u61 Z3128 61) 63),(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1072,(R u107 Z2201 107),Z3761⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),(R Z2482 u128 128),Z3940⟩,⟨(R Z667 u109 109),Z1525,(R u127 Z2841 127),Z4046⟩,⟨Z821,(R u98 Z1944 98),Z3319,Z4160⟩⟩,⟨⟨Z300,(R (R Z1155 u31 31) u55 55),(R Z2247 u43 43),Z3829⟩,⟨(R u107 Z542 107),Z1375,(R (R Z2616 u55 55) u59 59),(R Z3960 u126 126)⟩,⟨(R Z746 u47 47),(R u98 (R u65 Z1692 65) 98),Z2912,(R Z4069 u109 109)⟩,⟨(R u82 Z901 82),Z2009,Z3462,(R u82 Z901 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
