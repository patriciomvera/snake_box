import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2400306 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 66526963769431) (lf 123155772080156)) (node (lf 113811198697611) (lf 136901614297257) (lf 123709823844560) (lf 15033172026)) (node (lf 119307280507029) (lf 1876173) (lf 132506990543024) (lf 1876082)) (node (lf 1876141) (lf 53331750412305) (lf 3178821) (lf 1876141))) (node (node (lf 11208351879) (lf 132503030800529) (lf 123709622493337) (lf 14362001443)) (node (lf 936845489248256140) (lf 279255615845777434) (lf 127558517047462) (lf 136352327729216)) (node (lf 10537361547) (lf 14027399367) (lf 7986896951) (lf 10537361547)) (node (lf 11879653543) (lf 132505178579089) (lf 3219847) (lf 11879653543))) (node (node (lf 9597722763) (lf 12416622741) (lf 1810525) (lf 11677491246)) (node (lf 86321931657363) (lf 4362592303) (lf 15906660555) (lf 1015875)) (node (lf 990895282651824268) (lf 13893197963) (lf 576529479565541436) (lf 990895282651824268)) (node (lf 11611234443) (lf 963886882651390098) (lf 9664610320) (lf 11611234443))) (node (node (lf 112711552868493) (lf 100617260679318) (lf 6510338135) (lf 113261912113206)) (node (lf 10268893319) (lf 581699) (lf 7584211023) (lf 136353804124246)) (node (lf 53330676293657) (lf 4058707078566841499718) (lf 8658067521) (lf 53330676293657)) (node (lf 61026184060967) (lf 4353854988144777773126) (lf 10201374744) (lf 61026184060967)))) (node (node (node (lf 1597575) (lf 132503030849709) (lf 66526963769417) (lf 136349911810076)) (node (lf 13892968591) (lf 136901614280857) (lf 860261) (lf 933946)) (node (lf 119309428007061) (lf 47834058006599) (lf 531488535422451794) (lf 1876092)) (node (lf 30239724216359) (lf 53331750363153) (lf 3162443) (lf 30239724216359))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 136904298930329) (lf 15033720928)) (node (lf 10134659219) (lf 68723570860085) (lf 66528037642313) (lf 14362001475)) (node (lf 3394471143134332141580) (lf 14564335817) (lf 4722911483303528562776) (lf 3394471143134332141580)) (node (lf 12416589993) (lf 132506252353681) (lf 95667175669776) (lf 12416589993))) (node (node (lf 11476787339) (lf 1499191) (lf 68725718605853) (lf 11677679662)) (node (lf 99516339658901) (lf 1581121) (lf 1859787) (lf 123159127523406)) (node (lf 1261718) (lf 14027432139) (lf 1056863) (lf 1261718)) (node (lf 3020251149) (lf 14564368595) (lf 10200834072) (lf 3020251149))) (node (node (lf 43433863553039) (lf 35737953558553) (lf 6376054863) (lf 12214640694)) (node (lf 118209782161559) (lf 1630403) (lf 1974385) (lf 1876058)) (node (lf 1368227) (lf 114912858300559) (lf 8657969249) (lf 1368227)) (node (lf 97318524477583) (lf 4353854987594686316566) (lf 136349643374616) (lf 97318524477583)))) (node (node (node (lf 1335443) (lf 106114751783057) (lf 119311441764505) (lf 12214255651)) (node (lf 114908697059469) (lf 136901614182553) (lf 1941733) (lf 13087801408)) (node (lf 972878684850667668) (lf 113812943986823) (lf 2007157) (lf 16643981426)) (node (lf 12282306727) (lf 114912858316945) (lf 3195235) (lf 12282306727))) (node (node (lf 40133852274697) (lf 100617462112403) (lf 9150593986187843240088) (lf 1335410)) (node (lf 12013723795) (lf 106115557138589) (lf 16175145161) (lf 15033172035)) (node (lf 121508719730843) (lf 14564270217) (lf 136904835801273) (lf 121508719730843)) (node (lf 15637881001) (lf 8855446076609906933904) (lf 9664225296) (lf 15637881001))) (node (node (lf 13624500363) (lf 4353710855362368028694) (lf 123709890928797) (lf 131953073193006)) (node (lf 954862087519248530) (lf 4722659250934043246624) (lf 1941613) (lf 136353267253326)) (node (lf 18143888220177) (lf 14832771277) (lf 974911) (lf 18143888220177)) (node (lf 11611234445) (lf 14832836821) (lf 10201022488) (lf 11611234445))) (node (node (lf 9731956871) (lf 66524279021593) (lf 4722803383716721393696) (lf 136351656640566)) (node (lf 12282159239) (lf 11953940565911115726914) (lf 4722875450107657584688) (lf 1015898)) (node (lf 10773348927599370633250) (lf 936862535504150670) (lf 3187075) (lf 10773348927599370633250)) (node (lf 96768768688270) (lf 118761685926086) (lf 100066027552796) (lf 96768768688270)))) (node (node (node (lf 10134560903) (lf 132504104607917) (lf 136903762043081) (lf 12886237248)) (node (lf 114910844559501) (lf 9150449853405299277976) (lf 15637995687) (lf 123158187999296)) (node (lf 50031738724379) (lf 13893165191) (lf 8121147507) (lf 50031738724379)) (node (lf 12282290311) (lf 123709085573265) (lf 3244397) (lf 12282290311))) (node (node (lf 900812294652502150) (lf 12685058227) (lf 423388948615282762) (lf 1335420)) (node (lf 14161436819) (lf 105565801250972) (lf 136905372803273) (lf 16107724912)) (node (lf 990878240020267148) (lf 50033081278475) (lf 136904768684216) (lf 990878240020267148)) (node (lf 32438747488267) (lf 63228026200147) (lf 9664413712) (lf 32438747488267))) (node (node (lf 112709673787531) (lf 828762948696850582) (lf 123160135106716) (lf 12214288438)) (node (lf 47832446984199) (lf 12953551032) (lf 13429734148748914294828) (lf 14362124374)) (node (lf 53328528777233) (lf 14832738445) (lf 576525630872207422) (lf 53328528777233)) (node (lf 12684992653) (lf 14832803989) (lf 113259898847256) (lf 12684992653))) (node (node (lf 13892722831) (lf 106115288719529) (lf 123709823844560) (lf 1597498)) (node (lf 7896026202252887867526) (lf 1679561) (lf 132506789224625) (lf 136354475212896)) (node (lf 1417385) (lf 1712209) (lf 3309861) (lf 1417385)) (node (lf 35737416622125) (lf 118211594469526) (lf 13087506460) (lf 35737416622125))))) (node (node (node (node (lf 1138823) (lf 62126769446929) (lf 53332287348761) (lf 15369207836)) (node (lf 11745222791) (lf 136901614297241) (lf 1859683) (lf 827450)) (node (lf 101715094462601) (lf 1876181) (lf 132506722107568) (lf 16643981413)) (node (lf 1876149) (lf 62127843434513) (lf 3195205) (lf 1876149))) (node (node (lf 13355835527) (lf 132504104607889) (lf 136903762026649) (lf 14362632278)) (node (lf 936845489248256136) (lf 1548349) (lf 15570878630) (lf 12885917760)) (node (lf 85772310036618) (lf 14564270279) (lf 7986667575) (lf 85772310036618)) (node (lf 12416524455) (lf 132506252353737) (lf 83572547584016) (lf 12416524455))) (node (node (lf 10403029131) (lf 16443187381) (lf 68725987057755) (lf 13087653934)) (node (lf 117108257235091) (lf 4228341815) (lf 15906660523) (lf 1597564)) (node (lf 10403111055) (lf 927853687049044106) (lf 576529479028670524) (lf 10403111055)) (node (lf 11745452171) (lf 116562394103954) (lf 136349106503696) (lf 11745452171))) (node (node (lf 918828891648401546) (lf 1515577) (lf 6510338127) (lf 117659958689846)) (node (lf 12282175639) (lf 614467) (lf 7584210991) (lf 14362312790)) (node (lf 53330676293649) (lf 4058707078566841499662) (lf 8658034801) (lf 53330676293649)) (node (lf 61026049810471) (lf 3468384250458863616022) (lf 15369175064) (lf 61026049810471)))) (node (node (node (lf 1204363) (lf 106114751783081) (lf 66526963769369) (lf 10469998620)) (node (lf 7600842263877932630150) (lf 106115288604825) (lf 893029) (lf 16643981370)) (node (lf 119309428007049) (lf 47834057990151) (lf 531488535422451762) (lf 16107061360)) (node (lf 30239724199943) (lf 62128917192721) (lf 3342667) (lf 30239724199943))) (node (node (lf 7305658333200028598407) (lf 8855301943827363070096) (lf 136903761928345) (lf 1876131)) (node (lf 10403094675) (lf 68723570860077) (lf 66528037642281) (lf 14362894422)) (node (lf 103914386186389) (lf 15638077641) (lf 4722911483303528562744) (lf 103914386186389)) (node (lf 11879653513) (lf 8265082710607389065360) (lf 100065222246416) (lf 11879653513))) (node (node (lf 13624270987) (lf 34638441930775) (lf 68725987057749) (lf 123156980039726)) (node (lf 117108525703317) (lf 4722659250934311747632) (lf 1859755) (lf 15369617486)) (node (lf 1261710) (lf 14832738507) (lf 1056831) (lf 1261710)) (node (lf 7315365933) (lf 14832804051) (lf 10939990040) (lf 7315365933))) (node (node (lf 9731956875) (lf 66524816023607) (lf 1843297) (lf 15369420854)) (node (lf 12282159251) (lf 1663171) (lf 62129856946257) (lf 16107044954)) (node (lf 1400995) (lf 114912858267791) (lf 8657969217) (lf 1400995)) (node (lf 96218744414351) (lf 119311441748119) (lf 10201563160) (lf 96218744414351)))) (node (node (node (lf 1597587) (lf 132504104607919) (lf 123709622509769) (lf 12215148598)) (node (lf 97316511015049) (lf 7084382990303170461848) (lf 2007269) (lf 113262583201856)) (node (lf 972878684850667656) (lf 14430052551) (lf 68727597867123) (lf 1015922)) (node (lf 100617059360903) (lf 123709085573321) (lf 3309923) (lf 100617059360903))) (node (node (lf 84122371432583) (lf 98968060313746) (lf 9150562459341049888920) (lf 16643981347)) (node (lf 14161207443) (lf 106115557073053) (lf 16175145129) (lf 15033983072)) (node (lf 121508719730837) (lf 15638012041) (lf 136905574121688) (lf 121508719730837)) (node (lf 15637749897) (lf 8855446076609772716176) (lf 13087408144) (lf 15637749897))) (node (node (lf 42333143965709) (lf 4353710854812276670486) (lf 123709890863261) (lf 11677876270)) (node (lf 1237015) (lf 106115557171377) (lf 68727060930637) (lf 13825441870)) (node (lf 35736342732825) (lf 15906513101) (lf 909407) (lf 35736342732825)) (node (lf 12685025453) (lf 16443449557) (lf 105563317338136) (lf 12685025453))) (node (node (lf 96216999387271) (lf 106115288719541) (lf 4722803383716721328160) (lf 12214829110)) (node (lf 14429642887) (lf 1646787) (lf 132507057856721) (lf 15369764960)) (node (lf 1384611) (lf 114363102478478) (lf 3293443) (lf 1384611)) (node (lf 96768768655502) (lf 972895731106496662) (lf 10469457948) (lf 96768768655502)))) (node (node (node (lf 11208302727) (lf 132503030833297) (lf 119311441666201) (lf 1335363)) (node (lf 114910844559497) (lf 279256166205636650) (lf 15235342503) (lf 15369502784)) (node (lf 50031738707987) (lf 14430036103) (lf 8121147479) (lf 50031738707987)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 3211631) (lf 6715398561535624495238))) (node (node (lf 1138699) (lf 12148170901) (lf 423388948615282714) (lf 100067235512366)) (node (lf 15944596496403) (lf 103915929829532) (lf 136905372803241) (lf 1597554)) (node (lf 990895282651873428) (lf 12175202411205714526218) (lf 1121530463204868280) (lf 990895282651873428)) (node (lf 10994466657705893576714) (lf 63228026216531) (lf 123154966773776) (lf 10994466657705893576714))) (node (node (lf 112710479093899) (lf 101167352135846) (lf 123160135041180) (lf 105565330604086)) (node (lf 10268893331) (lf 12953551024) (lf 16175177933) (lf 15369683030)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 8658067577) (lf 53330676293661)) (node (lf 15906349229) (lf 16443416725) (lf 117657945423896) (lf 15906349229))) (node (node (lf 113811198713999) (lf 106115288719513) (lf 15101296856) (lf 13825065018)) (node (lf 1253401) (lf 1745097) (lf 132506990739664) (lf 15033401440)) (node (lf 1482921) (lf 53331750412365) (lf 3326245) (lf 1482921)) (node (lf 35737416622121) (lf 1777753) (lf 113260167282716) (lf 35737416622121))))) (node (node (node (node (lf 1204359) (lf 106114751783085) (lf 66526426882073) (lf 131951865233436)) (node (lf 13892706439) (lf 106115288703129) (lf 1594329250314862626) (lf 1876026)) (node (lf 119307280507017) (lf 1026937276964864194) (lf 1085497268139327664) (lf 16644874360)) (node (lf 1026919682631073954) (lf 53331750395921) (lf 3227973) (lf 1026919682631073954))) (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 136904298930377) (lf 737315)) (node (lf 936845489248239752) (lf 35738222026781) (lf 15168225446) (lf 13825065027)) (node (lf 1286173) (lf 15638012103) (lf 2039929) (lf 1286173)) (node (lf 11342766217) (lf 123709085524113) (lf 85771570872336) (lf 11342766217))) (node (node (lf 13624254603) (lf 12685058197) (lf 53332555816989) (lf 113261375242286)) (node (lf 99516339626131) (lf 4228341807) (lf 1941707) (lf 117661569302606)) (node (lf 10335993998) (lf 1679437) (lf 1056887) (lf 10335993998)) (node (lf 783720904639398026) (lf 117661905731730) (lf 9664692240) (lf 783720904639398026))) (node (node (lf 918828892453707914) (lf 35737953558581) (lf 6376087639) (lf 12214550582)) (node (lf 14429659287) (lf 680003) (lf 7449731119) (lf 15033172058)) (node (lf 352291) (lf 4058707078566841466894) (lf 8658034785) (lf 352291)) (node (lf 4058562945784431820814) (lf 4353854988144777773078) (lf 131951596797976) (lf 4058562945784431820814)))) (node (node (node (lf 1335435) (lf 97318524493969) (lf 123709622509781) (lf 11677319203)) (node (lf 1187857) (lf 136902151184553) (lf 1876195) (lf 1015866)) (node (lf 828746454143238280) (lf 118211393167559) (lf 531488535422320690) (lf 136355548954736)) (node (lf 100617059377319) (lf 123709085573325) (lf 3318163) (lf 100617059377319))) (node (node (lf 13745036271623) (lf 1466419) (lf 9150593986187843240136) (lf 16107044899)) (node (lf 12013707411) (lf 68723570860061) (lf 13282160193960214593576) (lf 737347)) (node (lf 121506572230805) (lf 14027399305) (lf 4722911483303528431672) (lf 121506572230805)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 9664151568) (lf 15637815465))) (node (node (lf 11476885643) (lf 4353710855362368127014) (lf 68725987057741) (lf 11677769774)) (node (lf 117110136348821) (lf 4722659250934311747616) (lf 1663147) (lf 131955220676686)) (node (lf 1228942) (lf 15906480331) (lf 974959) (lf 1228942)) (node (lf 11879686315) (lf 16443416787) (lf 95667712540696) (lf 11879686315))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 53332555800657) (lf 131953610063926)) (node (lf 14429642899) (lf 1728707) (lf 62129856716849) (lf 933978)) (node (lf 1466531) (lf 113813078204559) (lf 8657838145) (lf 1466531)) (node (lf 792729753094504590) (lf 119311441649815) (lf 10940022812) (lf 792729753094504590)))) (node (node (node (lf 873787397950750854) (lf 132503030849681) (lf 136904298930391) (lf 475171)) (node (lf 114908697059465) (lf 9150449853405433594024) (lf 15638225095) (lf 117660629778496)) (node (lf 972878684850651272) (lf 14430101703) (lf 136905641074869) (lf 16644014200)) (node (lf 12282355879) (lf 132505178595529) (lf 3342691) (lf 12282355879))) (node (node (lf 92919001391241) (lf 1482805) (lf 9150593986187843141784) (lf 16644333688)) (node (lf 12013756563) (lf 105565801316524) (lf 16712016073) (lf 1876163)) (node (lf 121508719730829) (lf 1663051) (lf 136905574121656) (lf 121508719730829)) (node (lf 1400875) (lf 1728595) (lf 113259361976336) (lf 1400875))) (node (node (lf 86321394720907) (lf 101717107859607) (lf 123160135106764) (lf 136351119769646)) (node (lf 47830433718291) (lf 106115490054320) (lf 68727060930605) (lf 14362034262)) (node (lf 53328528777241) (lf 14027432077) (lf 909375) (lf 53328528777241)) (node (lf 11879686285) (lf 14564368533) (lf 10201096216) (lf 11879686285))) (node (node (lf 113809185431687) (lf 101717107974297) (lf 4722803383716452892704) (lf 12885426234)) (node (lf 14429905047) (lf 1679555) (lf 132507057856689) (lf 131956428636256)) (node (lf 1417379) (lf 114363102445710) (lf 3350935) (lf 1417379)) (node (lf 96218677297294) (lf 118761685926038) (lf 105563585773596) (lf 96218677297294)))) (node (node (node (lf 13355786375) (lf 106114751733905) (lf 136903762043033) (lf 1597603)) (node (lf 792713258540826760) (lf 279256166205636634) (lf 15571108038) (lf 131954281152576)) (node (lf 50031738707979) (lf 7896134315035445444742) (lf 8121147447) (lf 50031738707979)) (node (lf 1384489) (lf 132506252353741) (lf 3252619) (lf 1384489))) (node (node (lf 2885787659) (lf 16443154611) (lf 423388948615217178) (lf 11677417518)) (node (lf 29139004497941) (lf 4362592315) (lf 9150666052578913616040) (lf 16643981379)) (node (lf 990895282651873420) (lf 13893214411) (lf 576529479565672540) (lf 990895282651873420)) (node (lf 96218878664843) (lf 50033618214931) (lf 15369109520) (lf 96218878664843))) (node (node (lf 95118293082253) (lf 101167352135830) (lf 121510263619740) (lf 12214362166)) (node (lf 100615582834835) (lf 12953518256) (lf 16175177901) (lf 131955757547606)) (node (lf 35736342700049) (lf 1695823) (lf 8658067569) (lf 35736342700049)) (node (lf 1433647) (lf 1761367) (lf 10201284632) (lf 1433647))) (node (node (lf 11745222795) (lf 136902151184567) (lf 15101296848) (lf 14362001466)) (node (lf 3246879176145877778452) (lf 1876169) (lf 132506990739632) (lf 16107044965)) (node (lf 1876137) (lf 53331750412361) (lf 3326251) (lf 1876137)) (node (lf 35737416622097) (lf 53332287348821) (lf 117658213859356) (lf 35737416622097))))) (node (node (node (node (lf 1335431) (lf 97318524526737) (lf 66526963769429) (lf 10469916700)) (node (lf 113811198697607) (lf 136902151184565) (lf 827491) (lf 16107044922)) (node (lf 119309428007063) (lf 1630279) (lf 65428794531891) (lf 1015909)) (node (lf 1368103) (lf 62127843418129) (lf 3342661) (lf 1368103))) (node (node (lf 13355901063) (lf 8855301943827497320616) (lf 123709622395033) (lf 1335386)) (node (lf 1204243) (lf 68723839311931) (lf 1908841) (lf 13826023502)) (node (lf 33537319477275) (lf 13490512009) (lf 66528440393785) (lf 33537319477275)) (node (lf 15637749927) (lf 132505178546321) (lf 10939924496) (lf 15637749927))) (node (node (lf 10403045515) (lf 16443220149) (lf 51133398294557) (lf 117659421818926)) (node (lf 117108525670547) (lf 4228309039) (lf 1941675) (lf 13825163342)) (node (lf 10335993998) (lf 7315497035) (lf 1056879) (lf 10335993998)) (node (lf 1417261) (lf 1744981) (lf 85772107743256) (lf 1417261))) (node (node (lf 1171471) (lf 35737953558569) (lf 6376087631) (lf 123157516910646)) (node (lf 100615582834823) (lf 811075) (lf 1648379043718479918) (lf 827482)) (node (lf 811043) (lf 4058707078016750108686) (lf 8658034753) (lf 811043)) (node (lf 97318524510351) (lf 4353854988144777674774) (lf 10201481240) (lf 97318524510351)))) (node (node (node (lf 1597579) (lf 132503030849705) (lf 136903762043093) (lf 11678277678)) (node (lf 97316511015053) (lf 136902151184537) (lf 1908965) (lf 12885450816)) (node (lf 972861642219094152) (lf 13893181639) (lf 531487984525656114) (lf 16107143280)) (node (lf 11745435815) (lf 132505178595533) (lf 3162467) (lf 11745435815))) (node (node (lf 22541666230281) (lf 63225878470707) (lf 8265118743802991411352) (lf 16107462768)) (node (lf 10403111059) (lf 68723839311901) (lf 16712081641) (lf 1597530)) (node (lf 103914386186381) (lf 15638143177) (lf 4722911483302723125304) (lf 103914386186381)) (node (lf 12416524425) (lf 8855446076609906966672) (lf 105562780467216) (lf 12416524425))) (node (node (lf 13624369291) (lf 4353710855362368126998) (lf 68725987057693) (lf 15369355310)) (node (lf 954862087250813074) (lf 4722659250934311682080) (lf 129757540335786) (lf 13825359950)) (node (lf 10335993998) (lf 13758980237) (lf 974943) (lf 10335993998)) (node (lf 12684992683) (lf 14295916693) (lf 100065759117336) (lf 12684992683))) (node (node (lf 113809185431691) (lf 66524816023577) (lf 4722803383716721393744) (lf 12214747190)) (node (lf 118209782145171) (lf 1859779) (lf 4722875450107926020144) (lf 16643981402)) (node (lf 1859747) (lf 114363102478534) (lf 3162371) (lf 1859747)) (node (lf 96768768688294) (lf 118211661586583) (lf 95667980976156) (lf 96768768688294)))) (node (node (node (lf 9597689991) (lf 106114751766673) (lf 123709622509721) (lf 1335354)) (node (lf 114910844559503) (lf 9150418326558640242840) (lf 15638225063) (lf 12885639232)) (node (lf 1269787) (lf 118211393151111) (lf 134705476960436) (lf 1269787)) (node (lf 11745419399) (lf 132506252353743) (lf 3211625) (lf 11745419399))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 9150593986187708924056) (lf 1015843)) (node (lf 14161240211) (lf 105565801316508) (lf 16712016041) (lf 16107044931)) (node (lf 846763051944411276) (lf 50033081294923) (lf 136905573990584) (lf 846763051944411276)) (node (lf 32438747504683) (lf 50033618231379) (lf 117657408552976) (lf 32438747504683))) (node (node (lf 95117487743115) (lf 100617327796375) (lf 1008927826794610844) (lf 11677958190)) (node (lf 47832447000599) (lf 106115490054320) (lf 62129722466349) (lf 123159664394326)) (node (lf 35736342732817) (lf 15906611405) (lf 778303) (lf 35736342732817)) (node (lf 15906250925) (lf 16443482325) (lf 13087473688) (lf 15906250925))) (node (node (lf 11745239183) (lf 136901614297269) (lf 123709890961617) (lf 548922)) (node (lf 118209782145159) (lf 1745091) (lf 132507057660081) (lf 15033319520)) (node (lf 1482915) (lf 113813011087502) (lf 3178789) (lf 1482915)) (node (lf 1450033) (lf 118761685827734) (lf 10469531676) (lf 1450033)))) (node (node (node (lf 10134610055) (lf 132504104607913) (lf 136904298930389) (lf 13825761358)) (node (lf 936828446616682632) (lf 279256166205571098) (lf 15571108006) (lf 12885835840)) (node (lf 10537361555) (lf 1646665) (lf 7986896983) (lf 10537361555)) (node (lf 7046897705) (lf 123709085556881) (lf 3187075) (lf 7046897705))) (node (node (lf 5033385995) (lf 12685090997) (lf 423388398255423514) (lf 105564793733166)) (node (lf 46731190542357) (lf 4362592311) (lf 1941731) (lf 16644595832)) (node (lf 8117414155484147122316) (lf 113813212455051) (lf 576529479565672508) (lf 8117414155484147122316)) (node (lf 11745468587) (lf 118211795902611) (lf 131951059927056) (lf 11745468587))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 6510338139) (lf 13087719478)) (node (lf 118207768879251) (lf 1597507) (lf 1080994217999302828) (lf 14362230870)) (node (lf 53328528744465) (lf 61028331806795) (lf 8658067553) (lf 53328528744465)) (node (lf 61026184060971) (lf 52232641470487) (lf 123155503644696) (lf 61026184060971))) (node (node (lf 13892706443) (lf 101717107875993) (lf 15101264080) (lf 737338)) (node (lf 3246879176145877778440) (lf 1745101) (lf 1085497268139327664) (lf 16108003440)) (node (lf 1482925) (lf 62128917192783) (lf 3350935) (lf 1482925)) (node (lf 62126769446959) (lf 53332287348809) (lf 10469720092) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5e2dd82010c95 0x1c6610082030c7d 0x1c642d481ff0b5d 0x138423183608e33) (w 0xca4182436186fe 0xddc19083728e37 0x1c7e0fe82d08e3b 0x1ec390c39106e5)) (q (w 0x9a410182d08e47 0x1c9e20d83048e4b 0x12f2394c26304b9 0x7c1ba472b834e) (w 0x1cbe1a4871a8e5b 0x58c23a473186ea 0x1cd619f83048e67 0x181239bc1ff05a1))) (q (q (w 0x52a39cc6eb088a 0xa94302473b823e 0x1cfe131852c8e7b 0x14a23a0c0e10299) (w 0x57c23a4743894e 0xafc32c47458716 0x118436a4747857a 0x1194372474988be)) (q (w 0x191a3a4c7490dae 0x19c23a5c6550a36 0x198a3a6c51b0a46 0x1d363a686e10a3a) (w 0x18f2398c73106ed 0x11d23a7c2c1057a 0xc542db47518802 0x1d5607a814e8ea7)))) (q (q (q (w 0x13f23abc2a70595 0xe23acc50306a6 0xca41fb475b8036 0xa9c166475d8642) (w 0x1d860ca849e8ebf 0x4523b1c2850309 0x109c23f47658852 0x1da61cb847e8ecf)) (q (w 0x5223b5c0e50299 0x1dbe323876d81ca 0x52407180e50cc5 0x39404486c48ee3) (w 0x52a3b9c1490296 0x188c00a47758112 0x22433047778d56 0x1f400a47798c76))) (q (q (w 0x1dee31d865f0c26 0x1df6072841b021d 0x14ea3bfc2bd059d 0x124c382828f0852) (w 0x87c16e453b891e 0x1e0e1d1847e8f03 0x523c2c5610df5 0x1b8a313c6af0c4e)) (q (w 0x523c3c6f108ca 0x523c4c6390d86 0x5230cc6910c32 0x52314c6290d66) (w 0x4843c5c6790c2e 0x74c15d478d823e 0x1e4616c82dd0f1f 0x15ec17885750b0d))))) (q (q (q (q (w 0x1e4e18a836e8b0f 0x1d8a3cac1d705b5 0x104439347638516 0x192404486c68e4f) (w 0x119c23486d48f2f 0x189c03f86c68f33 0x18a403f86c88f37 0x1b24044864a8f3b)) (q (w 0x1e861c683048f3f 0x1e8e33184650cc9 0x1e9636d84650dd1 0xc14315c62b0029) (w 0x197c30980148f4f 0x9ec071810c8c27 0x1eae0de81f08f53 0x1b823d6c20505b5))) (q (q (w 0x1ebe34a866304d6 0x19c23d8c19504c1 0x1ece33386630802 0x52a3dac28304b9) (w 0x8140c247b780fe 0x1c2431c86570f73 0x1ef604481f08f77 0x1d8c16382050c79)) (q (w 0x185e30b86850cb2 0x1d8e3dd820b0cad 0x188e36d86230309 0x6123ddc58105e1) (w 0x1c3a31cc7090c72 0x1d323b1c76309c6 0x1a4a3dfc4170852 0x15ea3e0c69d09c2)))) (q (q (q (w 0x52a2bac1710aea 0x36c0a4457b80fa 0x1ee610587b88f87 0x19123e2c07f0c31) (w 0x9823e3c07f00fa 0x53a3e4c16902da 0x1f1434947cb80fa 0xba417683f88f8b)) (q (w 0x1f3e044814e8f9b 0x1f4635085190d3d 0x1f4e32d851d0d41 0x1f5634a851f0d3d) (w 0x17623ebc21305ad 0x11ca3ecc5cd0112 0x156c35047db88c2 0x12bc38747dd8ac2))) (q (q (w 0x1d9614787648fbf 0x1f8636983970e1d 0x1f8e32b82130e1d 0x1be23f2c4af0db9) (w 0x128a3f3c55f0ab6 0x19423f4c18f0966 0x6b40c247eb895e 0x74c29b8539048e)) (q (w 0xdcc1a5847c8fdb 0xb6a3f7c089071a 0x15742f247f18432 0x5b412d47f38bd6) (w 0x14ec3f687f582d2 0xb6416e85250852 0x4cc068453b84f6 0xc12099c24507b2)))))) (q (q (q (q (q (w 0x11f41b782eb0696 0x1fde11c825a8fdb 0x4ca3fcc38d0fd9 0x44c23d87fb8152) (w 0x1fdc3dc47fd822a 0x3423dcc7f5032a 0x9143fac0ab0256 0x1ea43fe814907aa)) (q (w 0x1fde13d82d901c6 0x7d23fec1950945 0xa9430547ff832a 0xa943444801854e) (w 0x139434948038c0e 0x1292403c63f100b 0x52404c2e905de 0x52405c60f0c86))) (q (q (w 0x3423e4c7cd0f92 0x34605583d9025a 0x187e353861f0029 0x1044406c3bf07e9) (w 0x123c2498534901f 0xca419785029023 0x191c20086549027 0x1bec22486e4902b)) (q (w 0xd4c26f48178c02 0xbfc1d948198922 0x144c296481b85f6 0x207e18c8374903b) (w 0x20860bc817f052d 0xa72411c4050a59 0x5fc14a4825845e 0x14091482782f2)))) (q (q (q (w 0x20ae0d482249053 0xfce17482ed07e5 0x142a416c40b0a59 0x117c3cd482f845e) (w 0x20ce08f81489063 0x5241ac23f0575 0x94a41bc0f301da 0x119c3724839845e)) (q (w 0x167c2b7483b8d92 0x20fe253852a907b 0x155c28683df049d 0x2106049810c87bf) (w 0x1502421c331006d 0x15bc0004845855a 0x9b4416456f8ae2 0x20b601383748ae3))) (q (q (w 0x942423c26d04a1 0x7dc167484984d2 0x21360c382509097 0x17a2427c1f705a1) (w 0x1b1a428c26904d6 0x20ee41d845f08c6 0x1502429c26d0a59 0xe541824855889e)) (q (w 0x2166042814c90af 0x9321efc51307bd 0x9ac35f485b845e 0x8bc287485d8d22) (w 0x134024814a90bf 0x218e117824e90c3 0x7c2432c0d304a1 0x7c2433c1cf03a6))))) (q (q (q (q (w 0x87404e48698342 0xe561ca837490d7 0x1e72436c4b109f5 0x20ec1ae80851062) (w 0x16262cf85889063 0x202a437c5130da5 0x292438c0850112 0x7f42df48738662)) (q (w 0x7740ff88758ca2 0x21d638c887490ef 0x1a8243cc4a70a65 0x34c129487b84da) (w 0x104c19e830490fb 0xc541fc487f881a 0x220e18a83769103 0x11ea442c2ad0be9))) (q (q (w 0xc541f84887881a 0x9401483f89113 0x22361e883049117 0x223e1a8875d07ea) (w 0x1f12448c08906e5 0xc123e2c693010a 0xfe2449c40d0826 0x10941824895862e)) (q (w 0x22662898508912f 0x14f244dc1790531 0x227e27d889d89a2 0xc12450c89307ed) (w 0x90c28b48a38796 0x522452c5330a72 0x22a613088a7816a 0x93a455c22f0a19)))) (q (q (q (w 0xd041bb48ad84c6 0x22c60d68538915f 0x1e82459c1c303e9 0x1e41b847a18726) (w 0x76c3ca48b58732 0x2241bb47959032 0x22e61cb836e916f 0x202424e81a70335)) (q (w 0xba430e87cd01ea 0x1aac45b800905de 0x22ee17486af08ca 0x22f631384650eed) (w 0x172e2eb85cb0029 0x1ba245dc2eb1175 0xb6a45fc6cb08ce 0x27a460c2dd047e))) (q (q (w 0x1ac050821d0072 0x441e85809187 0xc4016858185e2 0x3f407f80bf0176) (w 0x119c37740bf82a2 0xf2c23d483d8da2 0x52463c3f5118b 0x119c30f417382e6)) (q (w 0x232e05b88c98c4e 0xb6c16c81a9052d 0x233e1d18304919b 0x234629984931149) (w 0x1982469c06b0295 0x177246ac66508ce 0x11ea46bc5d908ce 0x10cc46cc47f06a2))))))) (q (q (q (q (q (q (w 0x1b1246dc2f905fe 0x23763cc86c708ca 0x53246fc20103c9 0x238e0a588e1815e) (w 0xb622c3c58702e1 0x11ea472c2dd03a6 0x8a2473c47d0652 0x19fa474c8e5035a)) (q (w 0x17f2475c67d08ca 0x1922476c6d50232 0x1772477c64708ca 0x1baa478c5db08ca) (w 0x1a8a479c6dd08ca 0xc7247ac55f0ada 0xbfc22d48f78646 0xe2c23a445988b2))) (q (q (w 0x23e603f814c88b7 0x14da47dc2a50efd 0xfd247ec5330362 0x15c247fc3f90646) (w 0x8c412e45718a3a 0x240e1cf847c9203 0x1562482c5190ab1 0x242622f89078abe)) (q (w 0x9c6017827101fd 0x1602485c3bb0875 0x128a19cc3370672 0xfd22c0c32b0642) (w 0x159c166490d882a 0x199c1d485aa921f 0x1562488c16102ba 0x87c27e49138ad6)))) (q (q (q (w 0x741938038922b 0x140a193c1af003b 0x10841824917895e 0x107c44b4919884e) (w 0x233e1ce88ce912f 0x29405080170071 0x21a643481f49237 0x2476027804706e5)) (q (w 0xda48fc4e50ab1 0x1e41ba4921835e 0x249603c814c9247 0x11c2493c06b0289) (w 0x19242f78929888a 0x55409085ee9257 0x644259849e925b 0x24c62218470925f))) (q (q (w 0x14f2499c38108e9 0x113c23849358886 0x24e6081809c926f 0x11ba49dc37908e5) (w 0x1084088493d8886 0xf5c23d40c38186 0xab408c829c927f 0xfc401383f49283)) (q (w 0x25161bc846e9287 0xdda4a3c40510a5 0x98c16e4949804e 0x25360d882dc9297) (w 0x253e014802704bd 0x10e24a8c3fb08dd 0x6a412f4953866a 0x255e1bf846e92ab))))) (q (q (q (q (w 0x14e24acc0b304b9 0x256e25b849f0346 0xbc24aec191093d 0xa418e45858b0a) (w 0x12924afc49d093e 0x1cac25249618632 0x12bc299472b893a 0x190c307883692c7)) (q (w 0x259e221864892cb 0x53408f80710029 0x17bc2d48121106e 0x183c0ad81630ede) (w 0x1562307c3dd0c86 0x110c23948378ac2 0x25ae08c843c92d3 0xeca4b6c2c30c79))) (q (q (w 0x6d414d496f80f2 0x25ce0ac847092e3 0x25d623e83d108fd 0x15624bbc4af09f5) (w 0x11c0a649798aba 0x23124bec14912f7 0x2dc0a448c58792 0x2606137890e92ff)) (q (w 0xb424c1c30706c9 0x9f429b498584d2 0x6960d2875a930f 0x66a119c16d0465) (w 0xbb41e0419b82d2 0x145e24985168783 0xf0a18ec2e90639 0x5ac0e243c385da)))) (q (q (q (w 0xd0e1758342838b 0x1cba1e2c2ed0789 0x123c25e472f85d6 0x137e24884de897b) (w 0x21c23adc2c910e9 0xba447b487180fe 0x5960b281ba90eb 0xcea0ddc4890959)) (q (w 0x122c26c433b85c6 0x59e0b384848917 0x203a242c27b0cb1 0x15942b840df81be) (w 0x136603e88b2895b 0x1d5a2b8c5690e89 0x9ec30b4745857a 0x1d5e2b4845a8c2f))) (q (q (w 0x223a3dcc2d30f71 0x146c1ef480f8f9a 0x223e290850a87bf 0xf9a47bc2c304a5) (w 0xb8c19c498988c2 0x262e2b684708673 0x10ea498c45f1261 0xbe43fc498d88be)) (q (w 0x263e29185588ff3 0x5c2000c5730001 0x15e40b845738aee 0xbc62c182f082e3) (w 0x163a273c59b09cd 0x16842c845778b3e 0xbc62d082f08af3 0x22c1c59d0b09)))))) (q (q (q (q (q (w 0x15fc2be40018b1a 0x5a60b480148afb 0x520bbc1770029 0x5ac00a416f82de) (w 0x5b60b6801482d7 0x520bac1750029 0x18c400a457f8c36 0x163631780148b0b)) (q (w 0x522c7c5ed0029 0x169c00a45918c6a 0x1e0038184802b 0x612006c00d0309) (w 0x18740c240118022 0x121c1738166830b 0x121e35a862a82cf 0x15fa0b7c2ef02dd))) (q (q (w 0x1ad40c2457f85be 0x161635d8584830b 0x163a2c6c6b90b19 0x1afc2c8458f8bf2) (w 0x562d980148b23 0x24c22cdc5610e89 0xc043fc459d8abe 0x1686232890a8b3f)) (q (w 0x18ea2d3c30706dd 0x17b6161863f04fa 0xb0c30dc0f50c75 0x34003816c8c3b) (w 0x18be1ab85008c57 0xf92318c2a70efd 0x2224322463581ae 0x52c02081388e8b)))) (q (q (q (w 0x3ac0b747f98242 0xacc16d490b81e2 0xc1c241872a9263 0x264e05983c09323) (w 0x4f40548245019d 0x240a4cac1490272 0xabc167499788a6 0x213e42785009333)) (q (w 0x202a4cdc51d0ab1 0x26760068011000e 0xb6c14582850432 0x14b24cfc64f05b2) (w 0x45c21f49a184de 0x2696075825c9347 0x140a394c22d0e51 0x202a425c4af1096))) (q (q (w 0x1d12077c0ef01ee 0x1d1632488ef08ce 0x193c143828d1339 0x252e0fb894a934f) (w 0x26a62a082ad0c79 0x144c22885ef0882 0xc1432b86530caa 0x18f24d5c6430c9e)) (q (w 0x1d3c2f6461d8c3a 0x46421d45ed8c7a 0x11041dd863d135b 0x192422886470bde) (w 0x190c32783050ca6 0x1564290861a935f 0x222432284e10bda 0xfd429b86530ca2))))) (q (q (q (q (w 0x26ac1e589af12c6 0x193c18283d107ae 0xd041b9461b8c86 0xf2c3a2861a9357) (w 0x190c327830507a2 0x112415785408c37 0x3ac40547458a26 0x13842ac49af81e2)) (q (w 0x26ce30d847a9363 0xce24dac02102d1 0x202a4dbc30b0612 0x1c40a649b98096) (w 0x26f613182d09377 0x23ba4dfc5191361 0x26a24e0c47b081a 0x21124d4c5130892))) (q (q (w 0x35419c49c38892 0x5324e2c30b0612 0x268c0a449c781a6 0xc2406980d50672) (w 0x19341f083e50616 0x191c1dd85190c1a 0xfec32a83c70c8a 0x26cc20684210b9a)) (q (w 0x194c321864f060a 0x1354269858681ab 0xf844c8850889a7 0xfec32a85190a26) (w 0x26cc20686470776 0x194c321864f060a 0x186c23e80d5072e 0xb640e9822881ab)))) (q (q (q (w 0x34c0a444d585ba 0x195a4c8c1170c1b 0x241432a40d581aa 0x272e0ae82d09393) (w 0x243a06ac0d50c91 0xc124e6c26f054e 0x186c321864f1382 0x26c432840d581aa)) (q (w 0x35420f89b29383 0x26ce321864f060a 0x11ea4e7c51f0ab1 0x23644d949d1883e) (w 0x275613d82d893a7 0x275e0a481010271 0x17bc4d4c9a90ca5 0x195432489b308a6))) (q (q (w 0x26a64d4865493b3 0xb740e981ab0451 0x276e3fb827b05b2 0x1d3c161863f0c76) (w 0x8c1fc49dd8c7a 0x1874405814d13bf 0x265408f81210786 0x26a42f789dd11b6)) (q (w 0x11f41cf8355073a 0x19244d982ff13b2 0x1d0c27d49a98cae 0x241427086510e87) (w 0xfec28c835706a2 0x26fc32849d98a26 0x19144ec847d073a 0x1d0a4ecc6531366)))))))) (q (q (q (q (q (q (q (w 0x2776289851909b6 0x26a432b89d90ca9 0x193c4ce49a993a6 0x255e4ab8650933b) (w 0x156421c835f08dd 0x26fe4df865493b3 0x27620cfc19f0375 0x3941fa41bb8776)) (q (w 0x278610d899c93b3 0x14f24f1c1610b99 0x2cc1e149e58a26 0xc4c4f3c3f707e2) (w 0x183c4cf863e93d3 0x15040e5848a8c1f 0xa8c30741cb8a7a 0x10ea245c5130a82))) (q (q (w 0x11ca307c117076a 0x16640e5448b8916 0x1904326837b0b06 0x194432b85130916) (w 0x20542038409137e 0x101e32a840b0b9a 0x10e2204c22305b5 0x72c2cc85830772)) (q (w 0x144c1af837d06f6 0x1904326865708de 0x101c4e489bf0caa 0x72c22186568397) (w 0x140419584fc8397 0xdf607283f686f7 0x1dfa1dcc2230a05 0x72c329440783ee)))) (q (q (q (w 0x14a40cf852c8397 0x19220cfc2f10b2e 0xc9424f41cb8396 0xdfc23a448b894a) (w 0x165e13182cc8b07 0x9722ccc31b07ed 0xfec4ee499f816a 0x26cc32a839d13a6)) (q (w 0x1d2c4e081cb0c96 0x2726467847c937f 0x190c4df82fb1382 0x192c3a586570c9e) (w 0xcbc44f49bf8396 0x193c32188cf08fe 0x156427086510a26 0x1104229861b08a2))) (q (q (w 0x19244e185ef137e 0x144c3a581cb0c96 0x18f432a86570ca6 0x44c3fd81148c37) (w 0x221c4e447fb85b2 0xbec19089e6910f 0x26a42098782913f 0x26fe17d89e89353)) (q (w 0x192c30d835d1351 0x194c28c89c10396 0x59c28441cb8caa 0x186e22784728a13) (w 0xb724d4c1170539 0x24ec42549e98446 0x24ee07985989097 0x11ca4f5c0f307ed))))) (q (q (q (q (w 0x57c2d449ed86fe 0x52c4b285cd00d6 0x1dbe32381490ede 0x66a16bc27d05ad) (w 0x27be24f849d0052 0x98412f82370465 0x3c44f9c19913e3 0xc4c20c83f693eb)) (q (w 0xfd4076880a93ef 0x19c4c149f99286 0x1cba4fdc14f07ee 0x27841d5472f8792) (w 0x278627e84fb0352 0x27f620c840f0609 0x16624ffc04d0389 0xff42374a0181ee))) (q (q (w 0xc8c4af43fd8896 0x108c1824a03893a 0xa3c16e442b8856 0x281e1eb88a4940b) (w 0x1c6a504c4af12c6 0x229238dc3d106a2 0x13ea25cc2fb0972 0xa3c29c4a0b89b6)) (q (w 0xbec19588a4941b 0xa4426e899c941f 0x229429c851513c2 0x194425789630972) (w 0x28461ae864f09c2 0x284e17f84af1149 0x193c2708a110ca2 0x100c2e681cb0ab2)))) (q (q (q (w 0x147c32b84430376 0x284632586530c92 0x3d41fa860f13f5 0x285612385168c1f) (w 0x12fc26e895b1339 0x14e428a82ff13c2 0x193c2578963114a 0x1484307863a93c3)) (q (w 0x192422186530ab2 0x1944270837f0c8e 0x284432389bf13c2 0x192c32b81cb06ba) (w 0x278614085388c1f 0x26ca4f1c9e30c7d 0x183c32784b91426 0xbfc4d94a118396))) (q (q (w 0x28444e04a1385f6 0x1faa508c6530a3e 0xc944e947eb89c2 0x284c32788a513ce) (w 0x183c0e58a110c8e 0x16a41d083b8864b 0x16740b0815f0c7e 0x12bc4fe841d0b9a)) (q (w 0x26c40dd86510c8e 0x194c0e5864f0c86 0x1924221832507f6 0xfec25789568c1f) (w 0xc940e586490886 0x5841fd898a92af 0x10742e683b90c7e 0xdfc1c086510b52)))))) (q (q (q (q (q (w 0x191c4ab846f06f2 0x1924221860f0a3e 0x72c19283fb0ca6 0x15621dcc64b0cae) (w 0x1054323851f0fd6 0x194c19281cb0772 0x255e4678a0a8c1f 0x193c44b8a131382)) (q (w 0x1054323851f0c86 0x194c19281cb0772 0x256c4f741cb8c1e 0xee6153884a864b) (w 0x278a307c1d50281 0x256e4ce89a70512 0x1e4a2d3c3350b4d 0x1e40a549c1867a))) (q (q (w 0xf842d3843893a7 0xc124f1c3fb0b4f 0xc5424e4a1189b6 0x1e44b2814c942f) (w 0x57c3b785a9125a 0x24b61dd83e08edf 0x173423883dd0edd 0x72c322841d0edf)) (q (w 0x278a4b2c3fb0c96 0x191c28f83bb128a 0x192c0e5864512ca 0x259632483fb0ca6) (w 0xdbc1bb806f1035 0xf3407789630682 0x222418a89e707ee 0x147c29086470c76)))) (q (q (q (w 0x3b440640ef8ca6 0xc341828871101b 0x193c321836f06e6 0x10e41da89f893c7) (w 0x72c4f1864493f3 0x286628a853693c7 0x278c19a834113f1 0x27060e586451382)) (q (w 0x1cb618b872d07ed 0x278e03a806f1015 0x254e4f1895306ed 0xf341df89631036) (w 0x222418a83b513ce 0x25940e586451382 0x1eec2c4833a9383 0xc1c30683e88b13))) (q (q (w 0x16a2306c11706de 0x18fc09b816300ba 0x17bc147895b0196 0xa8c093853711fa) (w 0x14f42a183050a22 0x193c3218657141e 0xcd43064127822e 0xeec32284390876)) (q (w 0xd1c093460d8396 0x173401f8589068a 0xffc20184390876 0x195c1fe847308de) (w 0xeec32586410c9a 0x194c30683790ca6 0x191407789c10c8e 0x18d201fc9650396))))) (q (q (q (q (w 0xfc32440ef8806 0x1cb44dc8374807f 0x1dba093c3150f26 0x190c3c9833d0e4e) (w 0xfec0e586450c9e 0xff61dd85a6868f 0x192c1fd83470c8e 0x191401f86550a32)) (q (w 0xfda1ffc6530396 0x222418a81270166 0x191c40a83fc824f 0x146432583ff024e) (w 0x72c322803f0caa 0xde44a841278ca6 0x206c1df895287ff 0x222418a83b513ce))) (q (q (w 0x205423745898c92 0x49c1bc83ff0b12 0xfc32581cb0c8a 0x25141a341278c92) (w 0x15e4284434787f6 0x195c289855909ce 0x22241da85190396 0x194c0e58645068e)) (q (w 0xc344f3434789d2 0xd1c32a430d85f6 0xeec4a285a6868f 0x49c1a38647102a) (w 0x195428c864b0c92 0x72c3228653007e 0x49e2898540807f 0x14f21a3c2fb08ad)))) (q (q (q (w 0xffe289846f09d6 0xb6222bc27d05b1 0xd2c44644eb851e 0x162619e87208a13) (w 0x12bc3c9834d09f5 0xcf41b7434d871e 0xe3e1c788568c1b 0x52a31ac1a90a05)) (q (w 0x12cc48a464d809e 0x1dbe116850e8e43 0xda3ddc4af142d 0xc641bb48578126) (w 0x192c4b38656911b 0xf241e1403f807e 0xfdc0598888928b 0x2bc4404951862a))) (q (q (w 0xcbc3954953816e 0xa4429c495b893a 0x6840cd4291896e 0x26e61a9830492cb) (w 0xdf24e0c3bb07c9 0x47c0a3437d8e4e 0x27e640e865293c7 0xfc50987a108f9)) (q (w 0x190c32781cb0c8a 0x287607581489437 0x194c429c51310a5 0x21c408f8a1d0c76) (w 0x173432a83fb0cae 0x225c449874b1232 0x26cc23f832306ea 0x284c3d08a1b08a6))))))) (q (q (q (q (q (q (w 0x193c0e58645007e 0xc1c45c474b8c86 0x72c18a864490e3 0xeec28f85a69437) (w 0x11742cf8a1b0c8e 0x1e8423f847d07f6 0x72c322803f1426 0x192422486430c9e)) (q (w 0x194c3a585ef0cae 0x72e1eb8304807f 0x169e325855f0cad 0x19442ad84af0ca9) (w 0x286e01f874b8aba 0x287e44b841f12ad 0x140c10c89a70a72 0x169c32786431436))) (q (q (w 0x156c32a855d0ca2 0x195c01f85610c7e 0x286e08c85a0934f 0x1d2e01f874b0cad) (w 0x195420f893f0a65 0x233c3a5803f0ab6 0x195c2ae8651134e 0xfc2d3864f0c86)) (q (w 0xc141ab84fa807f 0x203c069824e8b4f 0x11f41ab89768e97 0x8bc47b480f912e) (w 0x269e257849c927f 0x14e2510c38d112d 0xf5c50a4a23851a 0x133a512c53705b2)))) (q (q (q (w 0x52c26f804f009a 0x202c217806b05fe 0x66430e80eb01c6 0x18ec12d825d092e) (w 0x135411c863d0586 0xb640d681d3133a 0xfc298832f05ba 0x12f40d6894c9017)) (q (w 0x145a405c80b065e 0x289e29a894d87a6 0x8ca514c2470a69 0x28ae12d825f01d6) (w 0x28b631e82c30c76 0x25ce2f7844f12e5 0x28b64ce81a11459 0xfc51482dd03a6))) (q (q (w 0xfc2f6880b05b2 0x74c1588a2c9017 0x28be071814c945b 0x21542f74a318c76) (w 0x152c3298513145a 0xb6416e82a3007e 0x2072516c6550c96 0xfec40ec5510a96)) (q (w 0x28ce329803f04c6 0x267416182790c75 0x28d611f82b30c7a 0x194c51bc54b024d) (w 0x19545198a2c9473 0x12f2405c6571016 0x18a516c32f035a 0x28c42e64a33869e))))) (q (q (q (q (w 0x17bc161807902aa 0x8744ce82b10c7a 0xdfc1c586450b52 0x74c2a5847108de) (w 0x28c601f82d905ba 0x14dc12388b11339 0x22c616c82dd03a6 0x5340d5809309a9)) (q (w 0x102c2e680e50226 0x28c44588655102a 0x202c32882dd12ce 0x18ea405c6570c96) (w 0x2674139881592da 0x11bc1c585a9042e 0xfc2a582db0352 0x26740ec80a09163))) (q (q (w 0x1734322828b00f2 0x5541bc837f0b52 0x17bc238846f02b2 0x22c4169823f146a) (w 0x19444b3803f0a96 0x173413d88148c8b 0x19142f686550816 0x192c32b880b007e)) (q (w 0x9405981688c8b 0x205627286609017 0x184a458c4431315 0x28c60238967823e) (w 0x1de251ac5710b9d 0x19c251dc4e109c6 0x3942e74a3d84de 0x2906026816a947f)))) (q (q (q (w 0x28fa521c40b0b39 0x11ac33887b30816 0x2916137859a947f 0x1982523c21103e5) (w 0x110c3324a4986ea 0x12a425584d29497 0x12ae09089668953 0x134e201846108e9)) (q (w 0x15ca4b3c1ff059d 0xc120fcc1f903f6 0x1c8a0fdc45308a2 0x343094723867a) (w 0x2922526c66b0022 0x2272524c4e11476 0x225c33884fb0a26 0xbe42a3866b0cbe))) (q (q (w 0x138433686730cde 0x16aa44ec32f0652 0x204c10a846f0702 0x18ec2a9854707f6) (w 0x19b444e866709ca 0x584499489d89c2 0x84c10a865b0b56 0x10942e786671026)) (q (w 0xfec335865f0856 0x19b417c85530a8e 0x293e272863b09c2 0x151c226844b033d) (w 0x173a0cfc4e10a9a 0x67c33384271342 0x19a432e82130cb6 0xc7c2a6854707f6)))))) (q (q (q (q (q (w 0x144c44e84e50c76 0x19b43398a4f0ce2 0x19b4281866f09c2 0x67e194832f09c2) (w 0xc7e01081e912c9 0xc7c225c4c10941 0x19841b7850309f6 0x113451d866c889b)) (q (w 0xca40cf86610e62 0x197c17d832f0646 0x1c526419f8cd6 0x12bc50589fc889b) (w 0x19ac32f81bb0cc6 0x15342aa854707f6 0xff4330489d8aa6 0x24d24b2c4430376))) (q (q (w 0x199a49ac5130a8e 0x19cc1e8893508fa 0x197c26884db060a 0x24d6337819f0cd6) (w 0x1d0e49a85130e85 0x19bc2a6854707f6 0x183433049358ce6 0x10543338443113a)) (q (w 0x197c49a867113fa 0x2276339866f0cd6 0x15342aa854712c9 0x255a49ac6730aa6) (w 0x259620f8897095e 0x19ac32f89350cce 0x2274331866f07f6 0x22743a18670913b)))) (q (q (q (w 0x15342a383fb0ce6 0x19b23a1c6650cde 0x7ca3a1c7431492 0x151c49e489d80e6) (w 0x19941bc89358aa6 0x1384336839d0cce 0x268633983fb0e86 0x15342a383fb0e7d)) (q (w 0x19c428982dd0ce2 0x282e25f84fc8e7f 0x110c0dd4a49893a 0x246439386670cc6) (w 0x151c1fd866b0cbe 0x6ee2a9854d0aaa 0x138433682130e7d 0x273239fc4e50c76))) (q (q (w 0x19c439f865b1222 0x173c270866d0aaa 0x292410a83aa8e7f 0x6ec39f84af083e) (w 0x19cc32c866f0cca 0x1384336835d0e86 0x268418284e50c76 0x244632f866b033e)) (q (w 0x196a4d0c21503e1 0x24f433949cd8e66 0x154c2a383fb127b 0x19941cb866706f2) (w 0x292648886610e86 0x18c2527c1fd0c61 0x108c32d85cf02c2 0x7c439581f70422))))) (q (q (q (q (w 0x133426486730cb2 0x67c2a3846b0766 0x138c31d83770e86 0x19b451d873105fe) (w 0x198432f866b1492 0xeec4d147439222 0x199c44986630296 0xcd4332866f0e86)) (q (w 0x28ec398837705fe 0x19ac32f8a490cda 0x1d0e48886610aa6 0x24462a985471279) (w 0x7c249ec4e30c75 0x3b430949a38412 0xdda51dc3f901e6 0xf241e04a498102))) (q (q (w 0x294e151829e94a3 0xc5452ac92d0cc5 0xc1c2a9854d07f6 0x295e332866f0e86) (w 0xe8410989cd0b55 0x136c4bb84fd06f2 0x18ec2a9854707f6 0x12bc50f866709ca)) (q (w 0x295c33084e10cda 0x7ca4e6c65f0cd6 0x296e1d58a59842a 0x296c4bb84c303e9) (w 0xc744af80230052 0x12bc50f89cd13fa 0x1d0c0cf866b0cbe 0x139431d84e10cda)))) (q (q (q (w 0x1cca4e6ca570cc2 0x85432d85ab0702 0xfec28187338426 0x138433685530a8e) (w 0x295c33084e50c76 0x29760c7849e94b7 0x19bc33281bb0e7d 0x198433989cd0cb2)) (q (w 0x19ba0ddca5b14ae 0x21d432c87270e7e 0x18ec3a181f300e6 0x19ac33989cd09ca) (w 0xeac52b86610cbe 0x18ec0cf873308d6 0xfec2a3855309ca 0x19b40dd87430932))) (q (q (w 0x1ce52b866109c2 0x67e0f784c70a01 0x6ec399849900e6 0x1d0c2a9854707f6) (w 0x139431d84e10cda 0x1402039ca570cc2 0x1ccc270866d09b6 0x139431d85530a8e)) (q (w 0x19920ddc4e10cda 0x1cc0dd83791222 0x1ce1fd8a570cc2 0x151c1fd839d13b9) (w 0x1cc33389cd0ce2 0x19bc33984e10cda 0x29520ddca570cc2 0x19bc33281bb1126))))))))) (q (q (q (q (q (q (q (q (w 0x15341fd866b0cbe 0x199c3a183070aa6 0x2241ba407380e6 0x1cce1e489928377) (w 0x10c621882fb0869 0x11f221ac66b0899 0xa2c16e444d8732 0xacc1588a4c8e7f)) (q (w 0x244614282d88e87 0x85c49849938562 0x273616285589263 0xac416c49dd89c6) (w 0x2840d5801c949b 0xac421a4a55813e 0xccc48d4a578566 0x7ba52dc0a50366))) (q (q (w 0x147c4e04a5f831e 0x4ec0ec80629383 0xe0c2d54a618272 0x24743094a638cda) (w 0xa2c21a4a65815e 0x61c0f24a67850a 0x281e503853294d3 0x29ae1f8880b07ed)) (q (w 0x13c2536c84d0949 0x29c62518a6f894e 0x29ce2a9855703c9 0xfda53ac2690599) (w 0xc5c44a8a77928a 0x29ee079862894f3 0xfda058c0b102d9 0x22dc397c3750e5e)))) (q (q (q (w 0x52a44ac317112a 0xc5445b4a7d8242 0x80c3184a7f809e 0x2a0e0ca825e9503) (w 0x7d2542c5130959 0x22da543c16b02d2 0x2252544c2e905d6 0x53244ac08901e6)) (q (w 0x15244c24a8b8112 0x155c4244a8d8aae 0x70c0f848498a9e 0x22be03f88ae951f) (w 0x2a4607980ed0c4d 0x5340a489531061 0x20ec18a88af1522 0x69c0cd4a918e92))) (q (q (w 0x16e20d3c49d094a 0x7fc0fe86eb0736 0x3b44a981489527 0x2a5e079814c952b) (w 0x22bc54a88310c52 0x117c3a4883b062a 0x55c47d47499522 0x20ee0338a729063)) (q (w 0x7f437a839b0b75 0x120c42f48fb83fe 0x97c139823294e7 0x3b40a44a9184c2) (w 0x2a6e19784a29533 0x2a762ed80ed0b95 0x69a54fc3150949 0x20943764aa1862a))))) (q (q (q (q (w 0x2a960ff877e9547 0x2612553c8110e09 0x123c50b498583fe 0x1cbc4404aa9891a) (w 0x892397c3151106 0x1a40f24aab8736 0x2abe1318536955b 0x2ac601080230949)) (q (w 0x2ace07880eb0eed 0x2ad6001800b01f1 0x2c255bc22f07bd 0x2ae612f825b01e2) (w 0x127a1cac3110729 0x5745464abb895e 0x2af622887a0951b 0x3843134abf88fe))) (q (q (w 0x1e8423f4ac181b6 0x1abc3a481110196 0x114c23e4ac39582 0x2b0c21089190f42) (w 0x2662561c6af0e92 0x1bc456185ff02ae 0x155c2a48a8d0bba 0x266623288dd0f4a)) (q (w 0x2a3603c8ac10299 0x2a3447880d71091 0x119446e89990b72 0xdd40d9801c9093) (w 0x1e454685030146 0x7fc54985b911e6 0x237442481f703fa 0x2bc45e41b388ca)))) (q (q (q (w 0x52c1ba80271093 0x23a24ccc8dd029a 0x23a616e853512ee 0x155c4cc806703c9) (w 0x2a4e16e81f70aa6 0x1bbc47880d7108d 0x153c2ab8a211232 0xe3423286af0f4a)) (q (w 0xaea423c8dd0e92 0x74c423847b08a2 0x1abc3d082dd05b2 0x23743a487a508ca) (w 0xe5c1cc84d502f6 0x1d240d986971526 0x6ce0ee846511ba 0xc640a588490299))) (q (q (w 0x152453888dd06d6 0x16e410083790aa6 0xe5c47984650732 0x6cc0c388dd0e92) (w 0x30e56080c28367 0x9b4377841f08fd 0x30e3a480c311e2 0x225c1ab8a1511d1)) (q (w 0x11fc23e82d900f2 0x9b434b86ef1332 0x1abc3d2874904d2 0x5ec01b484791ba) (w 0x74c05582bb021a 0x1a5c16c82dd0292 0x10a421386ef04d6 0x522424c749000a)))))) (q (q (q (q (q (w 0x2a3442481110156 0x211c2ee8ac11586 0x30e46e87a50186 0x1bb2423c085103d) (w 0x10a447586ef156e 0x211c45e81dd0186 0x1d240d986f111ba 0x218c376484988ca)) (q (w 0x23ac431c54f0aae 0x30c42488f101ae 0x237442388bd03ba 0x2a6a061c1b308ca) (w 0x30c23f4849861e 0xb3a061c7490366 0x229c12e41b383fa 0x940a648e981d6))) (q (q (w 0x189c549c085151b 0x30c3328ab911d2 0x30e23286af11ba 0x1e9400380111179) (w 0x48c042814a9537 0x3ac45e4ab78c4e 0x76c54d4ac381e2 0x1bb428986f09537)) (q (w 0x9840c3883a958b 0x1e643cd8149016a 0x2b0c0a6808508ca 0x2a6c280483b91ba) (w 0x23cc13982db072e 0x7dc0fe82010d2e 0x1d2413081a31076 0x1e6c0a480b50186)))) (q (q (q (w 0x1e42dc80850f32 0x119446e8ac3029a 0x1bb411788ea9077 0xd6452a83709537) (w 0x26621b8c8970696 0x23743a480790732 0x1bb41ef86f09333 0x1bbc1efc4651536)) (q (w 0x1abc3d182631442 0x23743a487a508ca 0x1bbc5378532958f 0x2b1c23d83d707be) (w 0xe5c3d088f30402 0x1e942a9854906f2 0x1d243d182630d5e 0x218a537c8dd08ca))) (q (q (w 0x1bbc21488f101ae 0x11943a483df11d6 0x16e4537847f04c6 0x30c23287491332) (w 0x2842061c83b0f46 0x20ee28083df9026 0x1d2423d8a2108f9 0x15bc26b857290c7)) (q (w 0xb405e80bb09de 0x2fc07f80fd070e 0x21e2016c5530a92 0xde43d084f107ae) (w 0x1014377886308fe 0x1d242a9854907f6 0x237423286af0f4a 0x1ab431286e7005a))))) (q (q (q (q (w 0x30c03f89c70076 0x8040a8846511ba 0x28841eb8536805b 0xcfc44b40bb8f42) (w 0x218c05d847f06e6 0x237403f87a50e92 0x74c0bd82ba8177 0x1a5c16c82dd09aa)) (q (w 0x98c05d86ef04de 0x119435784e9005a 0x23409280c303ba 0xf441918734805b) (w 0xdd423f847d06e6 0x20c205dc749072e 0x23cc10088eb0a92 0x1abc061807f0176))) (q (q (w 0xcfe3d288dd08ca 0x9f4377840504e1 0xcfc34b84d508ca 0xb40ce814d156a) (w 0x23cc0ee808d02a2 0x3ec3d286af0176 0x2374061807f138e 0x295445a402d88ca)) (q (w 0x10c01685b90732 0x1d2407d814b009e 0x2374061807f08ca 0x23ac1568aa2805b) (w 0x52c07181170f46 0x1fc3788557029a 0x119401685dd11ba 0x29f42ff402d8186)))) (q (q (q (w 0x2374061807f005a 0x2a6c47b402d88ca 0x1e8c0fa88eb030e 0x153c56080e3009a) (w 0x1e5c0a5814d01a6 0x119401688ef0f32 0x1343ff8ab48177 0x502061c14b029a)) (q (w 0x114423d83d514a6 0x6fc4758ab700c6 0x189c01281f5036a 0x45c2ab80bb0186) (w 0x23bc0a6814b015e 0xe643cc802d0f2e 0x119435787a1071a 0x2ee46e87490f4a))) (q (q (w 0xdd448e80270c4d 0x5340a580af0176 0xb43cc84650f2e 0x1674363402d91ba) (w 0xe0c27840bb8da6 0x9c62ce8696833b 0x3ba19fc5690b05 0x148c36a40ef8a46)) (q (w 0x15ac38743878cca 0x1704108869e89af 0x3400385848adf 0x81400345738e02) (w 0x81431545838416 0x1a1400846258416 0x34003878a8dcf 0x1e5e37387358d0a))))))) (q (q (q (q (q (q (w 0x9ec3ccc4350586 0x189a3d1c2850516 0x1e2a43cc00d000e 0x1f43bd89998586) (w 0x7740a4814b01c2 0x2846041814c938f 0x26643094a5381c2 0x19fc16186649333)) (q (w 0x25b6163896c94df 0x152c33785131385 0x121433885f10ce6 0xb6c13d82b3051e) (w 0x11240938688890b 0xb0c346868b0be6 0x152c1598a6f090a 0xb6c151828f04f6))) (q (q (w 0x5ac0b481ee890b 0x2a6e0c2800d000e 0x1992242c4850f45 0x11c4da47a3888a) (w 0x26324dac1f103de 0x81431d4aa38776 0x9ec16182c514ce 0x2a6a242c4850c2e)) (q (w 0xeec28646178022 0x2a6e1e583c28a1b 0x1c00680110c31 0x20c30c4ab78d36) (w 0x2b1e2278a369583 0x2b2603e808302ed 0x2b02563c2ad158d 0x20c0b54ac180fa)))) (q (q (q (w 0x8240f781f3037a 0x18fc16286749597 0x19d2567c195159b 0x2b3c568c65b0586) (w 0x2b4e1c08472959f 0x287256ac48b0639 0x12145664ad7816a 0x2b6e567826095b3)) (q (w 0x2d433a82c30cb6 0x2b640a4814d1582 0x38c5684ad9890a 0x7ba242c48515b2) (w 0x7d256cc1a90346 0x11143244add837e 0x36c3bd814a95bf 0xb040a480e301c2))) (q (q (w 0x1212570c485057e 0xe2c3664ae38e8e 0x11143054ae58702 0x28bc5714ae78886) (w 0x2bae05a87b095d3 0x1e2c5708ae301c6 0xaf4574808300fa 0x1d3c2424ae1890a)) (q (w 0x840a6448595c2 0x2b8e19e889095c3 0x2ba632582c50d01 0x22a576c0f50299) (w 0x24a433f4aef832a 0x24a62ab854b0be6 0x152c49482c51255 0x5542e649298aae))))) (q (q (q (q (w 0x5542f9492b8bde 0x24a449582c50ba2 0x184052492987f6 0x224c578c217073e) (w 0x352373c6850dce 0x1b9c162899d15e2 0x9f4139892915d2 0xc8c08f87cd0a96)) (q (w 0x2bbc242832707ea 0x2bb40d18881032a 0x2dc1fc80b504c2 0x2b3a06ac0f50f92) (w 0x9840ca80d50e9e 0x35607a87c9016a 0x1b9e377840b0bb9 0x35607a897b01a9))) (q (q (w 0x140a3a7c74f1599 0x152c4994929919e 0x6fc0f749338aae 0x3d406a814892f7) (w 0x64c11b826081ab 0x2b36242874f0532 0x1d3c567c08303e5 0x2ba613c81a90346)) (q (w 0x2ba456680051521 0x3d457080f501aa 0x28443a74a9181aa 0x3d406a8a9104fa) (w 0x2a463a38ad081ab 0x2b46041807d1331 0x10d2570c0d5029a 0x2b8239ac7350586)))) (q (q (q (w 0x7b40de899901e6 0xa345688735040a 0x2b8606a8a91050e 0x4421a82c30d09) (w 0x2ba4102897a95d3 0x2a44143828d15c2 0xfec4994ae181aa 0x1054333893387ea)) (q (w 0x2dc2f883f502a2 0x1de42d581491462 0x1407681f100ee 0x7c2578c2c303ba) (w 0x12142e78af115a2 0xa341618435040a 0x6fc06a8a91050e 0xa1c14682c3086a))) (q (q (w 0x1a02578c0d51522 0x5441fa8933082a 0xacc0a485f3016e 0x19ec2d680ed15d2) (w 0x22403b8ad105b6 0x1eaa499ca91063e 0x9439a8999040a 0x1744499814d01da)) (q (w 0xa342428ae115e2 0x1cd606a8a91050e 0x25b42f682c50cb1 0x2fa39ac0d50e6a) (w 0x19ac1fd8893068a 0x184432f86690cba 0x26fc1d640bf81a6 0x17c405f88d908fe)))))) (q (q (q (q (q (w 0x102c2b840bf8b56 0x155c44180bf0cce 0x8442d5866d0ce2 0x13402781f10426) (w 0x3cc25589990076 0x98c0a6814b01da 0x1cd424285cf1522 0xb0c06a82c50c76)) (q (w 0xe0c4c18a3a8077 0x8fc16d82130cda 0x19c54885570aaa 0x52405b877900fa) (w 0x16ac041877b01da 0xb1431d803b00ee 0xb6a05fc0d50586 0x2fc14b820b0576))) (q (q (w 0x1dec07681491462 0x2084548803b0106 0xb1431d8735090a 0x1a2201dc2c301aa) (w 0x35432c868d150a 0xec2e887350d16 0x144c34440bf890a 0x1a2c13185510a5a)) (q (w 0x1a342a587350076 0x26fc18243458076 0x13c427784a9078e 0x8d411f82db03ee) (w 0x19dc33c85550a96 0x185630a86830d0a 0xaec56881311531 0x82c0d182db03e6)))) (q (q (q (w 0x11fc1bc8615052e 0x1214410847b11b2 0x19644b687350d16 0xec34680d51522) (w 0x1a0e08f8a988c2b 0xb6c0f982bb15a2 0x208414b820b0346 0x19644b684850e6a)) (q (w 0x1cd606a8a910076 0x24ce1e588890759 0xb6c10986150d0d 0x19644b68735047e) (w 0x354548834507f6 0xee01d80bf0d02 0x114c23e83550281 0x1dc03e8014817f))) (q (q (w 0x3d43e443458106 0xa1c14680068c2b 0x1ac03887c88e6b 0x113c3784a3181ea) (w 0x1b3a51dcae70bfe 0x144c2e0486f90de 0x144c3764a998b8a 0x2076205881c95c3)) (q (w 0x1172573c3fb0a59 0x214a574c47b11b2 0x214e20285510a96 0x274051835500c9) (w 0x15542a584f095e3 0x25a61c5896895e7 0x4dc09d835900c5 0xbe417d845c95eb))))) (q (q (q (q (w 0x205e51d881695ef 0xb7257ccaf711cd 0x65c0f94afb851a 0xe7c1d2830495fb) (w 0x7c01281f295ff 0x2c0e27184f09603 0xebe1d782f90761 0x13f21d8c2ff0755)) (q (w 0x119c4824b05895e 0x2c261dd89ac960f 0xc12585c28d0a69 0xf5c5744b0d874e) (w 0x1d244584b0f88f6 0xcbc25e48b188d6 0xc12298c5310362 0x161a588c4db0962))) (q (q (w 0xdca017c031005e 0xae2018c39900f6 0x1c5203dc2b702fe 0xade3f386fb0aca) (w 0xae647a87850d31 0x4422c3c27d04b5 0x10142e84785890a 0x10142e747e78d16)) (q (w 0x150433948f58ce2 0x10d410282db0546 0x14cc14682870a22 0x11042a5832b0a72) (w 0xeb2589c47f08f6 0x12bc58ac08900ee 0x10d410282db10ce 0x23f42998537050e)))) (q (q (q (w 0x11ec589830507ae 0x197c33588d908fe 0x6b40e9843491fb 0x14e416c82dd048e) (w 0x100c331803b0a6e 0x196c1fd88fd0cce 0xb0c162863b057a 0x2c5e19584bc9627)) (q (w 0xc1258cc3cb1111 0x84452b8af71266 0xb6416e820b0426 0xec46c847f08f6) (w 0x23d420586630cce 0x18ec2e78b130ce2 0xfec32d866b0cbe 0x23d616182c5057a))) (q (q (w 0x53412f81e905b9 0x287206ac0f501aa 0x1ddc559893395d6 0x2bae06a808300fa) (w 0x7b616e825503d9 0x7b410982110759 0x30c5594b13809a 0x2bae06a8aeb029a)) (q (w 0x2c6e54480c3150d 0x2c6c58981310245 0x5340a580eb01e2 0xfec23d88d908fe) (w 0x172c20285908263 0x24ce07589329627 0x84c16e827d1626 0x1f40448077075a)))))))) (q (q (q (q (q (q (q (w 0x236423f81310106 0x3c4589413187f6 0x224061814d01d6 0x84c108827d075a) (w 0x2bac09882db05b2 0x236423f88f501aa 0x6f40f6413187f6 0xb641588af683db)) (q (w 0x9f429c4aeb84e6 0x188c0088b129637 0x74c5758583001a 0x2bae17e82d905ba) (w 0x20c07881930055 0x287408f8af88057 0x53410281ec963b 0x1dda0f6c07d001a))) (q (q (w 0xac58e81ed1626 0x35458d8aeb04e6 0xbf41958321065a 0xfec23f847b0262) (w 0x5a455c402b91ea 0x61400680110263 0xb7412381d30b06 0x9f4408853705b2)) (q (w 0x1bcc2008aa683db 0x100420285de95d7 0x17a420186f89627 0x3543704b139626) (w 0x1b5c20585da963b 0x2c4c58e80d5163f 0x23d41fd802b03da 0x7b613c82dc8057)))) (q (q (q (w 0xae47a802b0416 0x22a258ec4d90c31 0x3c458e48a981d6 0x22a4560814d163b) (w 0xcac0e54b21832a 0x2c8e23f88d908f6 0x23d415e802b1641 0x8f405c82328057)) (q (w 0x2c9626c8ab89643 0x2c9e17d82ff0759 0x229650388a508f2 0x2c7e5898b1f0dc1) (w 0x1b12594c4451359 0x96a595c5d90806 0x2c8412e4b2d847a 0x1f243bb4b2187ea))) (q (q (w 0x179c20186f6965f 0x2cce0ed86169663 0x1d72024c04903dd 0x1954202864701ea) (w 0x11fc182832b1636 0x190c1fd8a1311b2 0x3d45904b358c9e 0x195432385ed130e)) (q (w 0x2cd4325840b0806 0x23d4015874f0b9a 0xae162854b07f6 0x74c12281ab1339) (w 0x1e1408982d905ba 0xfec3a7863b01c6 0xbcc01b45ed890a 0x2b403e807702d2))))) (q (q (q (q (w 0x12143c28113029a 0x97c12e818d0326 0x12141fd8a9101c6 0x188c57586248227) (w 0x97411d80ad030a 0xfec07180d50f0a 0x121416e82050416 0x1e1429b8a3e815b)) (q (w 0x199c21a8245048e 0x82c16c83fb015a 0x44c24282dd040a 0xac16182c50bda) (w 0x3561968036815b 0xb743fd820b0422 0x5240558ac08227 0x2a44071814d0f0a))) (q (q (w 0x11fc089847a8bdb 0x44e2428a530bda 0x1fdc182832d08fd 0x193c31d8a1311b2) (w 0x2b4089874f0c86 0xb1415e854b07f6 0x7ca015c02b0586 0x24643c140498092)) (q (w 0xf4c1ef40ad85f2 0x2a1a1efc5390a6a 0x15f42c545ed81da 0x87c10c84348afb) (w 0x85c10e84348b17 0x11f420687a08c4b 0x1e16449847e8c87 0x23d64678aff0451)))) (q (q (q (w 0x2c86152815b059d 0x2cd606d80e10c25 0x160c03182b10281 0xb1431d81f315ba) (w 0xb259bc66b1522 0xbb4405402d87ba 0x1cce1f587329017 0x28ca54dc0b71535)) (q (w 0x13943f54045808a 0x28ce07a8ab28fd7 0x1422533c27b14cd 0x38c59a450985d6) (w 0x2cd62b086309567 0x49a315c0110c55 0x11944e041278ab6 0x2cee07089ba9673))) (q (q (w 0x227a59ec1bf1345 0xbf425c489f8652 0x24b628f892c8973 0x27b2322c7490c89) (w 0x124458849ed8ad2 0x676270819c9623 0x27d22cfc2ff0b3d 0x15ac54049f5800a)) (q (w 0x261615f89849503 0x251a591c48f1645 0xc46149478a46 0x2cfe2ad89049187) (w 0x26c23a2c55b0e89 0x15842a049b18ad2 0x13c62ae84f09683 0x11ca5a1c465087d)))))) (q (q (q (q (q (w 0x12242544b4588be 0x12a62af88548913 0xf8242ac2bd0ab1 0x159423a446988d2) (w 0x2d261608736968f 0xffa577c02115dd 0x159c42743ff8aa6 0x29b628e8a6c909f)) (q (w 0x11c21dcc2bd0771 0x6143154b4b88be 0x3be23080ee8c57 0xc32496c4651259) (w 0x118c4f6430d8832 0xcfe231833e93db 0x2612527c561149d 0x118c4d849858ad6))) (q (q (w 0x186e2af861a88c7 0x2152318c56d0c61 0x15ac5a448558ac2 0xffe2a383fe9363) (w 0xee21fec46507f9 0x15b442543b98ada 0x212e00f89de88cb 0x2d024efc19313e1)) (q (w 0x7a45384b49855e 0x29c62aa854b03ee 0xb7416c820b0e85 0x5642e785f1090a) (w 0x155c2a5847502be 0x16ac0418a910056 0xb0c162863b00ee 0x121401280f88e87)))) (q (q (q (w 0xb7401d82dd03e6 0x2d360a6814b015e 0x56430d4b4f9522 0xb6452b85f10ce6) (w 0x8442d58557090a 0xb0c162863b0416 0x16ac3368a351522 0xac2ab82110426)) (q (w 0xb0c162863b1522 0x2d460e781f0946b 0x18ec5488a351699 0x199c3a182c3058a) (w 0x29c433647438586 0xb0c162863b0426 0x155c1b283071522 0x47c57a4a358aaa))) (q (q (w 0x31600582b1018a 0x238c0338a3511c5 0xa1c51482d8946b 0x198c20a88fc94e3) (w 0x198c59c866e91fb 0xac255866501e6 0x534069814b0586 0x2d3655a812295eb)) (q (w 0x5340a582d90076 0x18ec5688af51522 0x2d325a9c2c3058a 0x28dc3374b5587ba) (w 0xa8c33886650892 0x2bd42f88b530ce6 0xb1431d8a3515a2 0x2d5447e4a378586))))) (q (q (q (q (w 0x5340a58af5146e 0x18ec5488a3515a2 0x28d61618743058a 0xb641ee82b11699) (w 0x82c3cc828711fa 0xb0c162863b040a 0x2a44471814b029a 0x3342288b3691fb)) (q (w 0x941ba87a10246 0x3e455a88db060e 0x155c2a883dd07ce 0x1e64108866b0056) (w 0x18ec54482050416 0x238c0a582c3058a 0x23f4548814d01a6 0x3cc53f8998819b))) (q (q (w 0x52c47180cd0cc6 0x28d43308779029a 0x1d0c16182c50c76 0x19844db843c819b) (w 0x22bc1db83bd0892 0x271c1838665022e 0x2acc06d83e507ce 0x17c4086867301a6)) (q (w 0xdc15882450cc6 0x294c16c8417084e 0x1e6406684850226 0x154410882050416) (w 0x2a4415e802b0aae 0x19a430882c50c76 0xce2066c7430586 0xf945378113876e)))) (q (q (q (w 0x1844015855101a6 0x29c18583090cd2 0x19c1b2836315a2 0x2d3c3bc85550aae) (w 0x33416e803b0cc6 0xb0c162863b1522 0x44c22389ac876f 0x47c2f886650672)) (q (w 0xc2c05383b70292 0x198c1b283630612 0xec033877915a2 0x155406682dd169e) (w 0xb1431d8a910aae 0x29e16186690c22 0x20a2066c1191545 0x13340fa41138006))) (q (q (w 0xc2e1bc83730613 0xce6108821314c5 0xc2c33083b7969e 0xb0c162863b1522) (w 0xedc053430b814e 0xb0c54882c50c76 0x534532814a876f 0xedc33083750052)) (q (w 0x29c1bc82c30616 0x140c0d88b328617 0xb7416d88c10a02 0xce42d583830cda) (w 0xde4185877900ee 0x2a4431d866b014e 0x2672053c2c3058a 0x140424781db0c2e))))))) (q (q (q (q (q (q (w 0x230413c82c38a06 0x29c16282dd05b6 0x14bc32a430b86f2 0x15442a5826304fa) (w 0x1b4c1c085c48673 0x16941c085fa876f 0x9e41398616877b 0x14be44b8986888f)) (q (w 0x19a600780130c31 0x67a3a1c2ad024d 0x654185874f06f2 0x67e185874f014e) (w 0x1862185c0eb1201 0x7cc0f881930386 0x131c27e47799582 0x6fc11b8ab70362))) (q (q (w 0xaf40f78ab904c2 0x3ac00580130e9e 0x13340f84829814e 0x26de1a4834291fb) (w 0x29c3a781951051 0x271e0ca81f29053 0xaf43a788290ef1 0x8e412e4829814e)) (q (w 0x9e4139899c946b 0x12144958474946f 0xac2ab854b05ba 0x192c1628829033e) (w 0xb6c1598a36833f 0x11744e4492b85ba 0x13f2531c00f11b6 0x20a2532c48f0922)))) (q (q (q (w 0x9f416e4a6f9182 0x73c0ca81ee94ff 0x185c0ca897a9547 0x7b453280a714de) (w 0x26ca537c829014e 0x9f416188db0746 0x2304242803b04f2 0xb142a582dd05b6)) (q (w 0x67c5378829014e 0x29c1628a6f1256 0x7c12f419f9052 0x20a608f8a1c8587) (w 0x29c56080eb0f61 0x29a495c2bd0e9e 0x2bd63a78a6f832a 0x28ac14081bf156d))) (q (q (w 0x24ac053823103de 0x2bd415e874f1582 0x29fc3a780a7138e 0x1114066492b814e) (w 0x192c32986470c92 0x5a2066c2c50bde 0x5b24e3c00d030a 0x7c40c9804d0cd2)) (q (w 0x2b6c05a8ac103e6 0x29fe15e80a70e9e 0x26d256dc1550be9 0x19a430c8af5809a) (w 0x29c53f80f101d6 0x1de2334c2bd0e9e 0xaf43a780a701d6 0x29fe334814f0ef3))))) (q (q (q (q (w 0xa640d889830ff9 0x97c1308485046e 0x19c05385570aaa 0x29fc03b85af0706) (w 0x19a43bc87cf0d26 0x24ac0cf82bd0d3a 0x29c3a781950e9e 0x127c24584bc8cd3)) (q (w 0x12f6075816a8917 0x111e2238083090d 0x7bc33481cf05b5 0x1de445484468ef3) (w 0x1240f98669014e 0x28ac11c82d4888f 0x19a4053844704b6 0x1de6284847c888f))) (q (q (w 0x29f2185c30b0021 0x1dc0a6498380fa 0x29c0ca844694ff 0xf2c1d68478888f) (w 0x522599c2fb05fe 0x19143344b3781c6 0x67e22382c5033e 0x26cc47384411471)) (q (w 0x121401d82a311b6 0x152c0cf82dd05b6 0x24ac22386550cd2 0xb142238657058a) (w 0x18fc2358644833f 0x13a4223c2c5057a 0xac2a889f88cd3 0x29c13e865504c6)))) (q (q (q (w 0xb1415e863f0a96 0x67c0e982d90cae 0x24ae16282bd0c7e 0xeec12e861d0c8d) (w 0x17bc15d89ad0472 0xaf431f8a370aae 0x19524d6c2c5014e 0x194c50a8535024e)) (q (w 0xb64151854b1426 0xaf431f8a370cae 0x28aa32bc2c5014e 0xbd447a817b0342) (w 0x110423e88e71366 0x284c4958a370cae 0x67c2a586690c96 0xb1432782bd0c7e))) (q (q (w 0x298a334c4a7014e 0x97430e89af01c6 0x91c11c82b10a6a 0x193c2a58a1305b2) (w 0x26740538a37094e 0x19a43288219043e 0xb140cf82bd0c7e 0x1f8c15889728c3b)) (q (w 0xac2ab854b05b2 0x29c51b82230b52 0x194410c821f133a 0x67c15e863f0cd2) (w 0x16a6162861d0c96 0xb6230ec0431185 0xaf431f819f0f1e 0xac19c4651858a)))))) (q (q (q (q (w 0xb1415e863f014e 0x97c24c85348057 0x2b1c07a83f90caa 0x26341da8653019a) (w 0x29c56f86490232 0x192c15684a90a22 0x14d2066c2c50bde 0x3343f14339895e)) (q (w 0x67c325844709d2 0x33616282bd0c7e 0x110432989ad0c91 0x26bc00788f508fa) (w 0x29c16c823904ba 0x193c2a58a13033e 0x334328817b02fe 0xac16282bd0c7e))) (q (q (w 0x111c32540cd8b52 0x1fe44d74447858a 0x195c12f80cf0882 0x6ac0d681a10fee) (w 0x23a416c81d3133a 0x334053819f149a 0x111c50982bd0c7e 0x16a401582c50a96)) (q (w 0x28dc526899c8057 0x3340158219043e 0xaf431f819f014e 0x2141ca402b858a) (w 0x67c0fb8af2819b 0xe562208126858b 0x111e55c819302d1 0x16a605380f11599)))) (q (q (q (w 0x192607580f1150d 0x192e0448a89029a 0x53447180f10029 0xd140f488a88c9f) (w 0x22a430f464f8c9e 0x1946041808903d2 0x53447180f10c3d 0x193c1c186510c96)) (q (w 0x192e015819f014e 0x53407580f10c31 0xaf4325821100ee 0x192e015819f014e) (w 0x193e0a5804d0ffd 0xac325807d014e 0x16ec1c186c88c97 0x19561dd8b428ca3))) (q (q (w 0x50232bc23104b5 0x8f412e40c98192 0x4454346698a6a 0x6142c1800d1257) (w 0xb124b9c2050416 0x9cc00842c58c96 0x3400885908c97 0x9f44c6c705000e)) (w 0x26760d4820504e6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,109412682498185),(21,11677458491),(22,778327),(23,16617053857904990317674203731435069449),(24,1013423729169260689),(29,14429921343),(31,95663820357678),(34,111611974123661),(36,96768768655499),(57,119309226336310),(61,12886450332),(83,12214329403),(86,8892357587951592947865),(88,873796744135131270),(93,927794855458488352),(95,1013422628717961364),(97,963866537726427275),(98,7121258458552978268304),(100,8117414168678488023180),(102,132505044328583),(104,121508115734677),(106,941344690761965702),(111,118211795427475),(119,436896998114123801),(137,10470252679),(147,563016481593065532),(152,7158165463545855164550),(153,121508719665298),(178,1342097980676988938),(179,2900067),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,873793445264703622),(187,873797843311214726),(194,107214464712872),(205,819750800968704134),(206,4722875446807444717585),(207,11811676219),(210,109962371203209),(211,1017922379652120710),(217,38688024583653881232490513),(221,114363102445743),(226,95669055742090),(229,9039931538342447481026),(246,106115154444457),(252,117269494144196338226946082),(253,8412728729037172129949),(281,12081062034),(312,7084112727590109184032),(328,136903694557337),(347,16644833409),(348,15033958529),(353,828762947891355783),(354,62129386807355),(363,1121502422705299632),(376,14499591248083033849922),(388,111612175630478),(389,8412544060559849750675),(390,136903627759817),(398,963883583378350214),(399,100067437764751),(402,9187523508080217604270),(403,109413823348873),(412,136905574195384),(413,1486230763086635018),(415,508960090113040416),(417,113263389532298),(418,96217066496016),(419,1008927826257715356),(422,1121528812796502221),(432,508960089509019718),(440,338959125015223975622789342952977677295758),(445,132506990485680),(446,8412683683694915371161),(451,117659958960218),(455,8892357580805304344770),(458,995364245246730300),(471,1080987069898670224),(472,8265100726655300206736),(475,927820696397815889),(476,5050916716190712443551775180939296),(478,7600761199081552486428),(480,117661972979858),(481,14228807826),(482,14363025554),(495,616566986089552809716763525296),(505,118761685803158),(510,515045622607832817354071015511),(511,309521584070648515997811310680),(515,6530723898583639613472),(516,132504104698001),(533,9187505488733100589209),(536,1117015867454570648),(538,819754099772031030),(547,7158165463547801387146),(549,1067480668660351142),(550,123709823770769),(555,136902151209143),(556,15034196124),(557,38689795628729638756548625),(561,531486884946894910),(562,5050916707728121016762885837652000),(564,4353827965996922167366),(578,12416393279),(579,125903880405126),(580,2535600816102142132265419658395682),(581,1117024664151195814),(596,563013731605774365),(597,819741454247182390),(598,544999333096251417),(604,136905372664009),(606,7158160953349493571718),(617,4722803379867624931353),(618,8855306451275415355536),(619,131950053392449),(620,11745411211),(623,131957301805228),(627,1765472634030112814),(629,136902151209113),(632,4612194985665400274992),(644,1026942225639629000),(646,4353954082180255375410),(651,16443408564),(663,616567892451844588970341572791),(664,131957033476281),(669,1121520015226888345),(695,797233348962942992),(696,4169401061505165893649),(697,810742502202163314),(698,15089887040847405711394),(699,3187043),(700,3219811),(701,11745312907),(702,2711851),(703,80273610948675),(704,14027399334),(705,8412584591307564245127),(706,80273610948722),(707,1121502422369714342),(708,113813211979918),(709,8892199938323725557814),(710,1080944184179867760),(711,702641815480746012),(712,1116972981198831736),(715,6825871803763126665248),(716,118761685434503),(717,562985691509096496),(718,563003285842886688),(719,123708951339206),(720,517964540790104090),(723,596757225045801650684908077250),(724,74960485199089612400091195),(741,684627416971264024),(758,64986920929199874894807174),(774,114363102503110),(775,8117414166480538542228),(777,819735405792378934),(778,968374534997622918),(779,8412526042313250930856),(780,864771402066083904),(781,4612122919273658318877),(782,62871522186870151340761227),(783,927821796849270862),(785,963869287847886934),(786,7121262966551994310710),(787,80273610948698),(788,1008886590141939808),(789,1026919683100868776),(791,1085489020191482032),(792,4612122903329330561056),(794,1085495067505270953),(796,98967590600828),(801,68917073743778261719703746),(802,1080987068824666158),(804,7158160955548516860042),(805,68915892994512862766760083),(806,13624262795),(807,100617059156107),(808,8265069165717538734161),(810,517963990765748250),(811,828762948898177171),(820,9187523484988258820246),(833,14429692051),(883,1116976276981891161),(907,8264925050529462878257),(908,864786795631353905),(909,1026942225639678146),(910,113813011112078),(911,38688024583651682209234961),(912,132506990420137),(913,113813212225681),(914,316946804609817446646217383953),(915,8412692696941886718105),(916,100615380738099),(917,9150666049830000328902),(918,972895730972352647),(919,1026938926433222798),(920,68916778559838786648817806),(921,14564352151),(922,9187505475537685807239),(923,38689795484596856347287584),(924,1080949679992873053),(925,10537296014),(926,8855139778499468304443),(927,106114684625049),(928,10268819591),(929,4612231017210392829981),(930,4612231017210325770269),(931,12214345791),(932,1835103),(933,37887480824770202606435961454060822578),(934,136353804632183),(935,12886327359),(936,38690090776634818042658848),(937,932354533937037328),(938,118209782169742),(939,4169401061505165950993),(940,132506722082992),(941,1080959577744744497),(942,118211527385238),(943,38690238206454625577926688),(944,127558516924591),(945,8855306449076593066095),(946,9187491964736656015496),(947,123709018415257),(948,132506252411087),(949,14429659278),(950,14429667481),(951,806209212203679826),(952,84672663699510),(953,788214607453536334),(954,13892968602),(955,963850593868234838),(956,8412728726838685819080),(957,6715272446999947296814),(958,968384431072116872),(959,4722659249834732945440),(960,132504104665257),(961,132506252411081),(962,8412728725739174199490),(963,14362312799),(964,80273610948732),(965,80273610948666),(966,86322065752122),(967,103915929870492),(968,106115221586076),(969,118211460325578),(970,131957301846209),(971,98967590600762),(972,819754099772031039),(973,657604169670803534),(974,8264798949191549976654),(975,1008884938055467054),(976,8412728724089973891266),(977,819708464736944157),(978,15369683039),(979,64080595611984007657504902),(980,869295343665315976),(981,792729753295634571),(982,106115489980589),(983,9150548936445525671993),(984,100617260753046),(985,9150593984536427307062),(986,1121496924475826326),(987,13892796555),(988,8412584596255769239727),(989,1121528813534765263),(990,113811266068650),(991,1013429225385042039),(992,1080977173152391232),(993,10336018579),(994,864771402401169472),(995,78624410157102),(996,7932924192900087103622),(997,96217603424395),(998,14430003350),(999,113811198787734),(1000,136352327721024),(1001,1116998272918937664),(1002,117660630048832),(1003,1085473625686343855),(1004,684625763676569624),(1005,4722803382616874156064),(1006,136352327803005),(1007,136904835039344),(1008,1013424823445880910),(1009,869292043183980590),(1010,1121524414682103894),(1011,1116976276444995642),(1012,132504440135849),(1013,1121524411997741135),(1014,68917073707744516361486534),(1015,123708951339183),(1016,132504104698029),(1017,131951596937240),(1018,954867036932235413),(1019,1013416031312617608),(1020,120956816359563),(1021,8154433764214355206280),(1022,127556637876399),(1023,100617059385486),(1024,85766269542459),(1025,85769557909565),(1026,927847083804196911),(1027,927847088032440384),(1028,1597606),(1029,116009685147786),(1030,118761685950611),(1031,75264524628598618792263874),(1032,16711983288),(1033,132505715417264),(1034,927841586245976111),(1035,15033663581),(1036,131957301846188),(1037,1080987070167130256),(1038,37783396492990287110930457),(1039,114363101986951),(1040,1116994424628682904),(1041,38690090871222504845148185),(1042,4243030393119402549274),(1043,1116998273120780461),(1044,12282208403),(1045,7084382987553988771984),(1046,936862532081139847),(1047,4353954082180724908087),(1048,4722659249284238778385),(1049,10537320595),(1050,103916265373852),(1051,4612217503662865915966),(1052,35667554709024130031992854),(1053,72846193324476700663759024),(1054,136353267253343),(1055,8596759265629327753272),(1056,55617118538808251510825103),(1057,977373487780929670),(1058,4722929496600915435549),(1059,13960339591),(1060,119310904795302),(1061,118211594018951),(1062,6161743979463638966294),(1063,596758433233301061579059953696),(1064,1116976274834137143),(1065,37783396492984789552783385),(1066,4612217503662865915963),(1067,7379494858986439647366),(1068,13892763783),(1069,35667554709024130099240998),(1070,1116999922856960055),(1071,4353949569234174959671),(1072,1400971),(1073,9187505490382569357407),(1074,5571448169104933314598),(1075,103915594293390),(1076,96218677321870),(1077,7121204400513036157064),(1078,132506990543049),(1079,113257818792014),(1080,1085491219147604039),(1081,8006823787225169404044),(1082,977398780709625990),(1083,1080943079768596527),(1084,8412526040113757700186),(1085,9150449786876590481433),(1086,5571448169104866164774),(1087,68917073730266362789060802),(1088,118211594543254),(1089,118211393175694),(1090,7084252354570109820987),(1091,8892357587952868188354),(1092,118761685926095),(1093,118211594215559),(1094,113813010628743),(1095,522480785270693938),(1096,114363102478511),(1097,8412728726839155589314),(1098,1026938926433427591),(1099,9187505493132019597506),(1100,4612231018861204095058),(1101,9150449853405299318936),(1102,792729752825897095),(1103,14430118089),(1104,68917073721253115616313494),(1105,8412710709141372993730),(1106,616566683673612449276073984144),(1107,12013715603),(1108,12282282131),(1109,4353954082179651166263),(1110,6825826766117115674646),(1111,13893157003),(1112,4612122917624928018464),(1113,96218408665227),(1114,1013423729169449105),(1115,113813011087535),(1116,1085491219147604166),(1117,13893132383),(1118,963850593868234847),(1119,15369617503),(1120,12953493680),(1121,62871522186868501603516555),(1122,15101239507),(1123,1013428677844312214),(1124,927821796849270879),(1125,7785453825850082377823),(1126,9150454358654328406168),(1127,8892357587952331268290),(1128,136904768684244),(1129,10335953035),(1130,113261912252470),(1131,113259898986520),(1132,15101264077),(1133,1117016417008984216),(1134,14362984543),(1135,34156212967058508257304590),(1136,10403078286),(1137,1204366),(1138,12953518253),(1139,15101296841),(1140,12349530259),(1141,14362075194),(1142,963856087936098331),(1143,117659421892654),(1144,117657945497624),(1145,131955757547615),(1146,4624946526731039330177480918401192),(1147,4353697344013394558998),(1148,13892763787),(1149,67707557569739948162424879),(1150,111612242813070),(1151,118211594494102),(1152,828762948898046099),(1153,123709823754385),(1154,4722911481653858385982),(1155,4612217503663067480126),(1156,4612217503663067455550),(1157,124806851911818),(1158,1121520016703504534),(1159,4464404833902378024992),(1160,106115490029721),(1161,4353940568632795340862),(1162,1085497268139204777),(1163,136905372598448),(1164,8412728726838417309849),(1165,62871522110316104501043340),(1166,114363102093451),(1167,4722897959308023545903),(1168,900821639964467334),(1169,114363102445713),(1170,13892763793),(1171,84672462856331),(1172,72846340947976033335263408),(1173,4624869764775942602002249773301894),(1174,517963990832963654),(1175,132506319249577),(1176,106114483200145),(1177,12282355859),(1178,4612185971318447603792),(1179,38690238350587407785787421),(1180,55919313100224310939861132),(1181,14497276039),(1182,819750797277257782),(1183,4353949547791886106646),(1184,4612095880082298912797),(1185,118761685926023),(1186,14564352146),(1187,4722911482202070376473),(1188,932356183674699911),(1189,12952477745),(1190,16443449524),(1191,109413756493959),(1192,118761685901459),(1193,118211392790675),(1194,824256049930616982),(1195,72846340947976033335353538),(1196,950360688727310483),(1197,9150666049830000468166),(1198,127558516924585),(1199,8560307181378587918530),(1200,124258706833543),(1201,136905574195416),(1202,9187564041576979833026),(1203,38689795484596856615723040),(1204,316950433158321369041252646929),(1205,3468402267055859392541),(1206,11677458487),(1207,72543814259588907627249807),(1208,770149625167831090),(1209,8412584591307564245134),(1210,15101239504),(1211,136905372827856),(1212,4612217505313207337022),(1213,96768768712870),(1214,1228939),(1215,14161199251),(1216,4464404833902377828377),(1217,11745337483),(1218,4169256924873861890073),(1219,1121530462130938039),(1220,4353868498943659786262),(1221,3579091739248066830368),(1222,1116991675178483832),(1223,4722861930511541452855),(1224,221207),(1225,106115020071065),(1226,8117522241875204046988),(1227,123708816728209),(1228,819735405792378943),(1229,4722911478904005312567),(1230,7121276479000144109688),(1231,828762947153215635),(1232,1085463728873414798),(1233,1085463729074946190),(1234,101167352135827),(1235,136905372745926),(1236,698092031129903154),(1237,114363101986955),(1240,508942495779250208),(1242,7158129430352400441490),(1243,114912791191690),(1244,8744783628215627874498),(1245,10067517575),(1246,6825871803763126566944),(1247,14497276105),(1248,4243174525351855054870),(1249,4722929496600848326685),(1250,16617195862012337906097615151594414103),(1251,68915413320611904489668742),(1252,8892357587952868163778),(1253,38688024583651682276286481),(1254,4722897968105123176495),(1255,4722884457306241294398),(1256,136904298954965),(1257,13892796561),(1258,106115490046105),(1259,8117544759873340907660),(1260,118761685926041),(1261,72543851081006264855240848),(1262,4722897969754390618159),(1263,824254949143756935),(1264,1121523865061089449),(1265,86321730314382),(1266,4722929499351238410332),(1267,118761685942470),(1268,132504104665233),(1269,118761685827719),(1270,508960090381475872),(1271,1044959370579132584),(1272,100616455241874),(1273,100615381467271),(1274,1499271),(1275,136903627710614),(1277,534855082416361340200658010191),(1278,9187505488733838868674),(1279,95669055742107),(1280,118761685704839),(1281,8560307183028392280258),(1282,136902151110809),(1283,1121523865866707160),(1284,1121528813669032152),(1285,132506722263216),(1286,1121523865061171353),(1287,1121521666038046921),(1288,11745280135),(1291,127558517186767),(1292,1121515068766748853),(1293,4243165518152532975645),(1294,12282183827),(1295,75264524646614667106132162),(1296,75264044999737504878420162),(1297,1121523865061171369),(1298,1121517817747218616),(1299,1121523865128206516),(1300,1121523863249158325),(1301,101167352152230),(1302,1117024664621359281),(1303,12282175630),(1304,968374534997680271),(1305,100615448510550),(1306,851281496925184150),(1309,10469777501),(1310,9150404751430072582169),(1311,9150404798711757217846),(1312,873792346357121158),(1313,4612231007314720849945),(1314,4612230989720387452953),(1315,869290946491195534),(1316,932356186829086859),(1317,819723858168487990),(1318,106115221594269),(1319,4611978784841914384401),(1320,119311374639250),(1321,11745304711),(1322,7674741834561635860620),(1323,7121294492848293650486),(1324,1085463728604979342),(1325,8597119583838369095820),(1326,127558516859049),(1327,96768768688297),(1328,66498447057536491931697290),(1330,16175112368),(1331,869296444452053046),(1332,6161707950666083065870),(1333,7969961822627082592394),(1334,68311614263849380884176918),(1335,96218475126843),(1336,136904768495797),(1337,8375353297447588159543),(1338,38688024583653881769361433),(1339,968389931650171026),(1340,968387729405657223),(1341,8265109701964690702432),(1342,10537255051),(1343,11745280145),(1344,4612194960923368357905),(1345,101167352111254),(1346,4612231017210728341529),(1347,7158124910807975280774),(1348,13893132463),(1349,13892968598),(1350,11208343687),(1351,96768768458891),(1352,12886392895),(1353,13892903047),(1354,14430101651),(1355,14429569159),(1356,79172958330896),(1357,14832787611),(1358,5608490317826732245016),(1359,124259244040358),(1360,8338896709048270700678),(1361,851280946699559085),(1362,38689795484595757036986400),(1363,15369437304),(1364,15369691343),(1365,596750272947444991838423187624),(1366,33248374904215516744040465),(1367,136905573990457),(1368,15167774855),(1369,84122774093878),(1370,963870386017198219),(1371,864790096045736000),(1372,873799495061913738),(1373,136905372745894),(1374,68917073748277462763585693),(1375,68917073748281311054282909),(1376,864787345521631296),(1377,963870935705796703),(1378,8121131098),(1380,873797845257437327),(1381,8892204438074592379026),(1383,96768768655495),(1384,819751349247926335),(1385,38689205319407381053177873),(1386,8338892204900028301446),(1387,12282388627),(1388,101716571013289),(1389,7084252339176946802713),(1390,96218878623886),(1392,68727597867098),(1393,114363102503087),(1394,1080977166776803345),(1395,8006463455270622101560),(1396,123709555376284),(1397,1031447472318914647),(1398,14429905038),(1399,7600882808919029833866),(1400,53199082445646305766228104),(1402,7158129430351393734795),(1403,14832705692),(1404,15101141148),(1405,136902151110825),(1406,96768768458887),(1407,8412728724089973784721),(1408,96768768532615),(1409,4722875446807511826479),(1410,136905372827824),(1411,38690090857708407696777278),(1412,34760085716187645504610333),(1413,1121530463204679849),(1414,72846193301957052991029393),(1415,134705275666588),(1416,1085497817962283202),(1417,1117015863091470423),(1418,8855378519866314449039),(1419,1117024664621293736),(1420,995414279334830287),(1421,1121523865061171383),(1422,58035191638054382471364672),(1423,1117015867252736089),(1424,38689205188786497842970653),(1425,1103510016911671490),(1426,873799495061987494),(1427,1080981022584717456),(1428,3579091738697908314141),(1429,7896134288640320413774),(1430,1103483076057931942),(1431,6752183951195412414550),(1432,1008889887065841751),(1433,72543851184605551442641040),(1434,562985691509030944),(1435,12282183833),(1436,517963990832963606),(1437,10268844167),(1438,132502896615566),(1439,4612231017211601076286),(1440,563013731270271036),(1442,4722803382617142591520),(1443,4464548966684519170080),(1444,563013731270271005),(1445,4722803382617142657056),(1448,851277098341736590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400306,get4 s2400306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7344d6cac10ffd 0x29c13b8ab70056 0x26be15e819f0352 0x26ba4d9cad50949) (w 0x1a840ca80a71152 0x67c05382bd133a 0x3ac4cf499d8056 0x6544048b24933f)) (q (w 0x26764ce802b014e 0x243bb8a330f99 0x27e612382d8935f 0x98424f848d0c55) (w 0x29c16284a7032a 0x67c015820b040a 0x97c0f4814c858b 0x67c05382c504e6))) (q (q (w 0x2a0c05342c58056 0x8dc3d84a138056 0x12140d48299142b 0x67c05382c51426) (w 0xb164ce85250056 0x2c724c4c3071311 0xac05382c501d6 0x29c0158195057a)) (q (w 0x28de537802a9427 0x28e636f85130dc5 0x28dc24584d902dd 0x3ac0788a130416) (w 0x13a44ce8525058a 0xb16015819f014e 0x160a4cec19509b1 0x1bfc2c6844704e6)))) (q (q (q (w 0x192c55c44478426 0x82c37f899d088e 0x6544048213040a 0x16a40758176888f) (w 0x2ae411b827704c2 0x83c1048ab7014e 0x67c01582c50d3a 0x202422384d9057a)) (q (w 0xac0cf80a7032a 0x34c0a7402b858a 0x67e22186a2814f 0x1f5a15ec27305b1) (w 0x112409342c58546 0x16a62298892888f 0x1c1438085130e11 0x1e2428985728c97))) (q (q (w 0x1c00680110b22 0x440b7464b8c96 0x1f5e2468007001a 0x34509c01102d1) (w 0xf3428b4a37830a 0x1c3c289870a94c7 0x182422486ee94df 0x181c22486ec958f)) (q (w 0x2b562898670959b 0x11c2446c0871119 0x101459c4adf963e 0xb0e01082c295e7) (w 0xcae19583290a71 0x96a58ec19303e9 0x289c58d4b25832a 0x2d361058a5e9687))))) (q (q (q (q (w 0x2d3e29a894d0a71 0x1fea5a9c28d096e 0x2d5616e847b0356 0x1f5a5abc0f51505) (w 0x2c2e29a8b0b050e 0x2d6613b82810fad 0x23c25adc02b0ba1 0x1e8438d83cb1112)) (q (w 0x2d763a485d70bc6 0x1fc44989510b95 0xc543c983750696 0x211c3a485d70bc6) (w 0x11fa478c8f116ba 0x144c5a44b5d882a 0x23c647888d69693 0x2d7e1ee80f31539))) (q (q (w 0x2d8607580f10b95 0x1f6627184e10fb1 0x178c00680110b95 0x5aa5b1c5e3000e) (w 0x187a5b2c011000e 0x1b2c008800d000e 0xa7e015829e96cf 0xfc31ec02b0c79)) (q (w 0xac163865896d3 0x2db625789ee96d7 0x2ce25b7ca650c2d 0x2dce06b8b718806) (w 0x228e00488a31285 0x93a5bac0690d9d 0x1562127c22f0a42 0x1c3144b778aca)))) (q (q (q (w 0x525bcc00d0022 0x168a5bdc58f02b2 0x18a5bec15902aa 0x2dfe0a0813b0086) (w 0x2e06015852110b5 0x5242dc02b10b5 0x1bcc5bc4b83801a 0x15943a4846e96f3)) (q (w 0x15ca5c2c46b0816 0x1d242ac4b878022 0x2e2e1cd85029713 0xa725c6c02b12f1) (w 0x12dc5114b8f8056 0x22ae1dd88aa9723 0x2e4e29085230dbd 0x10a429b8b230a71))) (q (q (w 0xcb404a8036972b 0x524055810f012b 0x14ca5cbc0db029a 0xb2a5ccc493091e) (w 0x89a5cdc59b09ae 0x84416d4b9d8352 0x2e860248ab8973f 0xb6a4d0c0771341)) (q (w 0x5fc44d4ba3842e 0x21418883749137 0x58c59a43118f42 0x2e9e0908776974b) (w 0x2e9c0a54ba994a6 0x2eb622186d49757 0x1f0a4b0c19712c1 0x98c1654baf823e)))))) (q (q (q (q (q (w 0x1b7c51c882e9763 0x2ed613189b09767 0x2e3203ac075103d 0x1dc0a5481f8e92) (w 0x2ee604081f0976f 0x1dda5ddcab11365 0x4844694bbd9676 0x150429382cc977f)) (q (w 0x2f060fb8b348a4f 0xb325e1c4290a6d 0xa9c2b08bc58056 0x2f261d48500978f) (w 0x11fa5e5c02b0ab1 0x114457f4bcd8732 0x2f4623f8bcf88f6 0xb325e9c9971232))) (q (q (w 0x45c3b94bd58ac2 0x17f214ec02b053a 0x5740ab85db175e 0x20c03e85b70eee) (w 0x36c4f14bd780ee 0x2f6646e855893c7 0x17f25edc26b178d 0x5740ab85db1752)) (q (w 0x2f5c0a6814b015e 0x1b74270829c9753 0xac36a844308ca 0x2e5436b8749054e) (w 0x2e543a488550d56 0x98c3d782690bb6 0x2e4c34a86ab178e 0xa7633186df045e)))) (q (q (q (w 0xa745eb89a90295 0x1a5415386df045e 0xa7633e86630056 0x188a42ac2b30c45) (w 0xb6c16e82b30516 0x9045bf49a99326 0x2f7e0c381ee97bb 0xb6c4608afb10a9)) (q (w 0xac4b881f097c3 0x2156158885492e3 0x20d412681cf17bd 0x93616d82dd04c6) (w 0x52c47180c30245 0x1362061c8dd0112 0x36c09188f7030e 0x264c3b9814d01a6))) (q (q (w 0x1dce36280890cfa 0x7d24b4c55d12d1 0x9c01284a50996 0x1dcc471814d01f2) (w 0x1b7427086c50112 0x82c10286230426 0x1b7c1178b93053a 0x2e223b9c67d0cc6)) (q (w 0x34c47b4bdf8aba 0x23b45c748f7830e 0x19f44c985fd055a 0xc1418888dc97c7) (w 0x2dfc07c84510ab2 0x90456488db029a 0x215452680c5050e 0x2f9631186ab0db6))))) (q (q (q (q (w 0x2f7c5f280c31719 0x188c108802b17c6 0x1b742ae820b040a 0x8bc5c9829d0426) (w 0x1dcc33e86630dbe 0x1dce1568b8e8187 0x188c14b81db1609 0x26a41264bdf8dba)) (q (w 0x1b7c117854d0056 0xc8418e49a98cfa 0x140c26184a117c7 0x68c56c81b10e42) (w 0x1b1427086dd17be 0xa8c4b880890106 0xb6c16e88c11352 0x19f433186df045e))) (q (q (w 0x2f624b8c0c3053a 0x1b843a680890ab6 0x21540d1828d03e6 0x93416d82dd0056) (w 0x25c436f8b93045e 0x19f4331802b0186 0x2bfc23f40c3853a 0xa761c68918849b)) (q (w 0x101e36b856d080d 0xcce199832d0a05 0x444086801b1085 0xb3a00dc23f048a) (w 0xac36b89718ada 0x2c862b68b209353 0x20924e8c9d11391 0x108457f48258056)))) (q (q (q (w 0x1b8a5ecc47b08fa 0x7fc59a40c38186 0x1b745d683b897bf 0xac2cb4bad89c6) (w 0x2f9e153856117cb 0x1f941efc3df1609 0x2fa635586db0dba 0x287c4bb84bf0649)) (q (w 0x1b743f286c5072e 0x1aac36d84e309ca 0x47c5d343258c8e 0x176c2db89d31676) (w 0x56c0b081630bfa 0x1b8c1538bd4974f 0x1dda5eac67d0056 0x1e41b9834113c6))) (q (q (w 0x176c2db839b00ea 0x56c0b081630bfa 0x139436e86c517aa 0x156436b864709c6) (w 0x30c015874d0f5e 0x1b8c33e86950ac2 0x2e9c5d64bd58e92 0x2e9e32384e50d8a)) (q (w 0x20de01588370dc5 0x2eb626d83a112ed 0x1b8c5d38b93106d 0x1d2436b8bd50cc6) (w 0x20de34a80c30cfa 0xea44ba883b08fd 0x7fc0fe86dd0b6e 0x20ee35586db03ee))))))) (q (q (q (q (q (q (w 0x1a5441b86470b36 0x1ebc33e80c30dc6 0x204c1ab83048f5f 0x2e542ed4ba78a02) (w 0x2f562cd826304d2 0xd6452dca5b0a09 0x11f444b842906ae 0x1b742db83a908fe)) (q (w 0x1b6c0fb81ff03fa 0x20dc3d78bd50d56 0x191c33186ab0d2a 0x1ebe33e86e30186) (w 0x7860f0854d10b5 0x209214dc02b0535 0x12b42ed4837855a 0x7c03f877701b6))) (q (q (w 0x216a256c1490296 0x78c42dc2d904c6 0x45c41282a10546 0xac27286c5095a) (w 0x28e436f822f0dae 0xac3a685590dc2 0x19f406186470cc6 0x1b5c2af87490f5e)) (q (w 0xa1c16c41e38dc6 0x86442a8623095b 0x2e325eacbe1043e 0x2f5436e8be189c6) (w 0x20943a48b9311da 0x138c40f48ed8dbe 0xab42fe8bd50dba 0x19f40f18b9311da)))) (q (q (q (w 0x1b8c06186470cc6 0x252c12841e38f5e 0x52403380d303ca 0x225c23f42518296) (w 0x114422987a1103f 0x11fc229889691db 0xe5423e494b88fa 0x139436e86c5072e)) (q (w 0x156437186df09c6 0x1b8c2ad8b930056 0x154c08b8250872b 0x2e4c0158395171e) (w 0x1b52128c6df045e 0x59c44743958236 0x6e41ca80010b26 0x8bc31086a90536))) (q (q (w 0x9440c586df104a 0x6e63708a390cc6 0x1b7c5c982a310b5 0x2e4c0b38bb284a3) (w 0x9440c485750b2a 0x1b840dc82ab0552 0x198c37186210db2 0x23b44a085fc8313)) (q (w 0x1b545e588dd10c6 0x8bc01586ab0db6 0x1b7c5c98189064a 0x19f437187af03c6) (w 0x6e606186470cc6 0x287c128ca0708f5 0x157436e87e50553 0x1b8c35586db0372))))) (q (q (q (q (w 0x78c33e86470312 0x21b2061c0c30f5e 0xea423e41898b02 0x78e1e88ba68373) (w 0x140a155c2190db9 0x13945e54325872e 0x15d61478bc2872b 0x49a2c9c2a31049)) (q (w 0x1b8436f86d50886 0x19f437182a70dae 0x18861d08b0c8b2b 0xa9c36b856d17c9) (w 0x101a331c67d0dc6 0x101e33e86e3054e 0x26a236cc4dd1609 0x1ebe33e86e3054e))) (q (q (w 0x2e823f2c05d0141 0x1ebc0fb885b832a 0x191c06186ab0cc6 0x101e20386948f5f) (w 0x1654203866317d1 0x1b5c2b68aa50d2a 0x1ebc33e86e3054e 0x23a45de44078d2a)) (q (w 0x16dc14180e312fa 0x101c0b081630bb6 0x1b5c34a80c30b2a 0x165628c86de880f) (w 0x140a331c1b112b9 0x96a1d3c4b1074e 0x216a3d7c239047e 0x2cd416681f704c6)))) (q (q (q (w 0x1aac15385610056 0x30c34a867d0dc6 0xa9c14f488f8c8e 0x158441d82ce91db) (w 0x19f415384070056 0x20ee44786e30d2a 0x28aa447c04b0685 0x225c23d495d831a)) (q (w 0x2a9623e839f1353 0x176a586c1270dbd 0x16dc2108ba182ba 0x1b6c0dc847b1392) (w 0xa9c5864ba78d56 0x2822586c6950cfa 0x1aac36d84af143e 0x1a5441d8407174e))) (q (q (w 0x1144467894a9767 0x2c345d986e0977b 0x20ec2038ba70882 0x17f25d3c6950dc6) (w 0x28cc2ed812102a6 0x16dc0a6814b17b2 0x1aac36d8ba917ae 0x4844fa87769753)) (q (w 0x176c2fe87711052 0x20ec124815d02ae 0x176a5d9c0c30d2a 0x2ecc2db8bd9148a) (w 0x19f435586db0dc2 0x291634a84070dc6 0x2a942148ba10b6d 0x291423d86ab0db6)))))) (q (q (q (q (q (w 0x7fc34a84071076 0x1a540618ba90c8e 0x2e9c36e883b080e 0x29162208b0c8c8f) (w 0x252a586c2831729 0x16dc2fe845115fe 0x2c342ed815d02a6 0x1b825d0c6ab0db6)) (q (w 0x30c3238ba1148a 0x1b8c41d84070d2a 0x416082809e880f 0x962323c3a50ecd) (w 0x6e11c817b0036 0x9e442a8ba30c45 0x966061840704e6 0xb6416e821d10a9))) (q (q (w 0x182a12cc40704b2 0x1a8a41dc6070a26 0x9ac2f8427184e2 0x1b441c087da948b) (w 0x1c423edc4710802 0x1bba5d0c51b0a3e 0x19925d3c7150886 0x34c59c4ba98b3a)) (q (w 0x2f562598b8a9767 0x21a25ebc08715f9 0x110c2a04be58102 0x2fae2888b4097d3) (w 0x2fb60ed81d31609 0x1b225f7c08703e9 0x10042e14bf189ca 0x1d423edc7db08e2)))) (q (q (q (w 0x1d421dec609077a 0xef42278715076e 0x12bc33643bd8fb6 0x16d41bf85be8ea3) (w 0x1ad44af47db95ca 0x2b9624682fd091e 0x174a5f9c55d0de9 0xe043634bf58806)) (q (w 0x2fde23884750886 0x173a5fcc20703e1 0x174a51ec851147a 0x14e243dc85110f6) (w 0x345b24bfb895e 0x6844f74b65830a 0x1cde135873697fb 0x1b325c3c701170d))) (q (q (w 0x96a5ffc4e509c6 0x3006003800d02d2 0x16e25a2c4431689 0xeaa601c5c50886) (w 0x15342864c0586a2 0x1b1c08c85fa8a1b 0x30260c88a2a980f 0x302e17782e90939)) (q (w 0x16723f2c21b0fc9 0x445c14c0d8802 0xe6c3f24b83800e 0x30063158c008fcb) (w 0x69a607c5190d9d 0x3046177800905d2 0x1cda609c3fb1671 0x8845ea47378ace))))) (q (q (q (q (w 0x12262448b028443 0x16925eac0e10c3d 0x1b8260ac15b02c6 0x43a2cacba10b2a) (w 0x5125d0c3d107b2 0x4e20a2c0e100e2 0x91c29b4c178e36 0x291652286089833)) (q (w 0x163a60dc44513d9 0x307600680070022 0x249a60fc2c1059d 0x32c0a049278242) (w 0x308626d89768197 0x3400380110b19 0x30960ad85fa9847 0x8bc613c3bb0a1d))) (q (q (w 0x608e80009853 0x208ec30b1801 0x1f4c2ac40018236 0xc2e59c86968237) (w 0x30823e9c4450be9 0x108c2158c01871e 0x108e14184af0a72 0x2d92610c1db09f9)) (q (w 0x14842c24c2b839a 0x10d4003800d0022 0x15a42af870e985b 0x4760c2811c985f) (w 0x8a2618c5950ab1 0x2da2619c17b02fe 0xab414f4c3596d6 0x30e6271858c986f)))) (q (q (q (w 0x308a43cc01110f1 0x102c3684c238dfe 0x1ba443c4c3b8bb2 0x30f6205868a90f3) (w 0xe042e1840b0b45 0x30fe23884731876 0x31062ed815f0b6d 0x16925c1c5bd1705)) (q (w 0x2df65be85c702be 0x310e2f5840b0e29 0x182261ecc3d0ba1 0x110c1db4c45889e) (w 0x310a623c47508e2 0x1b8a621cc3f0886 0x308a624c5eb0806 0x1c52625c2170446))) (q (q (w 0x310c6234c45988a 0x311e28d86229887 0x2bea626c817024d 0x205c56f4c4f843a) (w 0x1e0613c878095bf 0x31462ec81550bf5 0x57c2ee84430bd5 0x2cfc5c34c539806)) (q (w 0x1b7428d870c98ab 0x17940aa860498af 0x316e3d78a2a98b3 0x1b8c3708a390a81) (w 0x4f41ec80ce8a83 0x2a9c3154a39826e 0x317e10b82d498bb 0x318615982b110f1)))))))) (q (q (q (q (q (q (q (w 0x2fda631c44313d9 0x310c60186f10dce 0xacc62f46e7987e 0xb6415889c697ef) (w 0xcc41fb49c797ee 0x2632193c039064e 0x170a5fbc63918aa 0x19a45a14c038a32)) (q (w 0xe042e04c4384fa 0x12c2674c558d9e 0x137427e8497013a 0x299400680570382) (w 0xefc1fc41c18446 0x13f41d08499060a 0x5a400884dd0a02 0x6641d383270382))) (q (q (w 0x88c53287cd04e6 0x1c3c59f870a8383 0x1b3c59f86d2864f 0x256c4df872a874f) (w 0x2cba4adc3151552 0x302262fc9f10332 0xe9c3684c0982f6 0xc9e193870c874f)) (q (w 0xc9a632c2791811 0x1c32193c3a706fe 0x303c36843a78a32 0x319e18a83f6981f) (w 0x340c280071425 0xfe419184369427 0xbac398443787ea 0x2cfa398c3151106)))) (q (q (q (w 0x5a42c34c6989c6 0x61431580070022 0x31ae4c982b3001a 0x31b630481270c0d) (w 0x31ae4088c6b05b1 0x17942f38c690bd1 0x3744804c698bd6 0x122624484ee9203)) (q (w 0x1222277c4af1635 0x6b4502448989c6 0x2c6e4c98b4318d6 0x2b7a60ec6031839) (w 0x2702635cb7d08d6 0x4c442a800d15d6 0x15cc0c280d301ea 0x8cc1598c6104ba))) (q (q (w 0x11ac4148a4d05b2 0x21b425f89a68ae7 0x3d4217832b0646 0x12bc19c8c4307a6) (w 0xd04098432b89de 0xcac56f43d385d6 0x2e41e14adf88d6 0xc5444083f70792)) (q (w 0x2b7c07a825d187e 0x31942b9881716fa 0xcae235832b13ea 0x1b722b9cbcb0f2d) (w 0x181256fc5e50806 0x1eda575c5a50716 0x100c33e4c3f8242 0x24dc5754c618ba2))))) (q (q (q (q (w 0x116c387493788ea 0x71222dc9370b8a 0x302426a486190c2 0xcae19581dd126f) (w 0x53409082c30261 0x2df422d4aeb8292 0x3d43e68aea88b7 0x66455c4aeb9052)) (q (w 0x1ac3264c098262 0x31be07889ba8c9b 0x161457589cf04b1 0x31bc5df878b0056) (w 0x2efc2c684e31052 0xcac63789e91052 0x137c32684ce98e3 0x10bc17b82ff0262))) (q (q (w 0x14d407a84b5092e 0x1ebc1238a350a6e 0x85c11182bb10c2 0x23a4637845705ba) (w 0x1644227812698e7 0x31d62c287890b1e 0x11c40aa8c6d0c15 0x11ac40b8b1f18d2)) (q (w 0x17cc223867e98d3 0x1a34344868b18db 0x28d407a8c690056 0xa8c10b82230576) (w 0x31c463982d905ba 0xcae0ee846b0656 0x1e242c782ad18e9 0x28c45764a358f16)))) (q (q (q (w 0x31642318c5095db 0x10b40884c6988e2 0x8cc11d82f305ee 0x974161813115d6) (w 0x38c0a4814d008e 0x1e3a11dcb1b1052 0x8ec16c82dd0036 0x8b43b9401b81c6)) (q (w 0x9743c587890b1e 0x534023811711d2 0x6c59d823b0292 0x8ee235832b01c6) (w 0xcae159860f05b5 0xb6a216c07f0e5d 0x1f22307c2191842 0x1dce023808b12a6))) (q (q (w 0x274050832d0071 0x9540b7848a8f1f 0xac59f4aeb81d6 0x16142c8878b0f12) (w 0x1a2440e868a9637 0x207601585d10d1a 0x5a2610c2b30fe1 0x12945b3825511f2)) (q (w 0x24b459f830709ca 0x27d458f862310f2 0x26345c381851052 0x1e5c01587d70c72) (w 0x31ce090814898e3 0x31c41ee80f518be 0x9ec13988291842 0x31aa638c27904fa)))))) (q (q (q (q (q (w 0x31ae11d827b04fa 0x3d40a487730299 0x11ac6388c6a8ee7 0x7744fa87730476) (w 0x2c6e61c8b1a98d7 0xacc3cb802b17ed 0x10403f8a3917fe 0x20a458d81210296)) (q (w 0x2c7c635845b1873 0x11ac0ee89f50ee6 0x9e413e827b04e6 0x20240ba445b8476) (w 0x2ea635c0eb04aa 0x2c7c61884e518a2 0x70445440bb88d6 0x207405d8aed0383))) (q (q (w 0x1e3c035807918d6 0x11ac638883503b2 0x9e413e827b04c6 0x88c2048c6f0476) (w 0x31bc61c40bb88b6 0x205c03c8c689863 0x30c440e80eb029a 0x9cc13c845b0176)) (q (w 0x9ec2358b1f04c6 0x31a611d827d0b2a 0x85c62584e317ed 0x1ac0a580430f1e) (w 0x20746378c69146a 0x9e422d80bb1862 0x98c13d827d04e6 0xc9c2374a358476)))) (q (q (q (w 0x254c1fa8bff07f6 0x2bb40a48817016e 0x30c440e8a3501ea 0x9f413c845b0176) (w 0x8ec131827304f6 0x1a436840bb88d6 0x2dd42e0423b8b86 0x25600b8094864f)) (q (w 0x2d8222dc0e516bd 0x874625446f81c6 0xa8601582a0903b 0x26ba4a0c02b1281) (w 0x117c5944953801e 0x255e1808956935f 0x312334c2770cd1 0xbcc05640c582fe))) (q (q (w 0x208e28d8822815b 0x2d5251ac17b16a5 0x117c4b44b298516 0x1c7e160871e92d3) (w 0x2cca507c2fd141d 0xac5cd4b338792 0x2d560028b9696a7 0x31aa39bc2c70e6d)) (q (w 0x15942964b5f81e2 0x2d8616082ca8acb 0x27025bac55b0a55 0x9f45a1445f88be) (w 0xff628f83fc9383 0x149a188c2fb0621 0x11841de45278a8a 0xf7e53283de877b))))) (q (q (q (q (w 0x30d2230c55b0911 0x4c4a944898aae 0x255e17a895692a7 0x93a056c2fd0159) (w 0x157c5f4424f8056 0xca61948a0e9687 0x30a2455c5231155 0xac5904a0f8a46)) (q (w 0x78e53281e29643 0xec2293c5510a4d 0x3c425e43b185f6 0x212c0118a76897b) (w 0x16b40af85d09097 0x2e6e623898c972f 0x1f220f6c21d03d9 0x53402388e90586))) (q (q (w 0x1a025f4c0f50292 0x270c2ee4c299796 0x30d613188229863 0x302200dc27b0035) (w 0x16545c44c0991d2 0x1a0401586f509c6 0x2efc3144b898176 0x270c3008829188f)) (q (w 0x312e63786810dca 0x293437289c30c01 0xb6416e81d316f2 0x1a043c086fb0a26) (w 0x6c2ef8c350176 0x1bec2898c4b1712 0x2ec37c86d70dee 0x10ce4ba84328037)))) (q (q (q (w 0x30d61d68b8988fe 0x2bcc3784c4b91b6 0x31ae0938c698bd6 0x1a243898b8d0e15) (w 0x31d65e5868c98e3 0x216263bc1230295 0x2f2c3444c7981e2 0x2be403f8c3498f7)) (q (w 0x52c0a48a3916be 0xb6c0ea827311b6 0x1f9c61885c696bf 0x1f9e289852d080a) (w 0x27743454c3198d2 0x5340698c310e1a 0x98c0908c31808e 0x19f258dc9f51636))) (q (q (w 0x2d7c58d86dd13ba 0xb6c11489db0b2a 0x77400d893704f2 0x1c345f0868a9637) (w 0xac0f247e78fce 0x1d8e0fb868d0ec6 0x17f45afc2ad088d 0x1f9c370867d0daa)) (q (w 0x238c0c380670ec6 0xb6c58d88a91052 0x9cc13189db0b2a 0x1d8e00d81dd126e) (w 0x1f5c62582b315f1 0x954575848b00fe 0x9cc13c814b0292 0x2bae634871484ab))))))) (q (q (q (q (q (q (w 0x2c6e61c8c310245 0x21545f0c4470bf9 0x30c637186e10daa 0x138c0f24c358546) (w 0x1a3438782010056 0x61c3f380670b8a 0x2c6c454882911c6 0x16543b18255186a)) (q (w 0x9e413189f513b6 0x6c0ee893704e6 0x1a244ee870a84ab 0x188a12ac59504aa) (w 0x2d8c325898d1046 0x53404982dc8c97 0x24e071827b0fee 0x30223b1c1190c15))) (q (q (w 0x208e15d8185177e 0x276e33f84490be5 0x2c6e63589dd9796 0x1bbc5638b090d15) (w 0x2bac58d8609158f 0x2ffc63882a3186a 0x9745c480d30732 0x208c526823915f2)) (q (w 0x95404981ed0b2a 0x6c16c82dd03a6 0x15ce2ca85729047 0xb6c5d1881d09c6) (w 0x24c43f38c7495d7 0x2bac61a85950ae6 0x7b4411826304e6 0x1f9e00d82550126)))) (q (q (q (w 0x308c03c81d90f1d 0x31ea584c4e317fe 0x2bac1698b090fce 0x7b4049882304e6) (w 0x6c2ca825518de 0x5c049803684ab 0x38c05687f7029a 0x86432540938f02)) (q (w 0xb6416d826304e6 0x6c12a80930f02 0x1f9e023808a8c97 0xc8c00681690941) (w 0x2e2417e8311065e 0x13945b38769072e 0x1e5c414802b120a 0x1f5c0c2898d0576))) (q (q (w 0xb740e980930f02 0x208e4ee81268623 0x208c346802b1209 0x182456387149047) (w 0x2774151882293bb 0x2bae161814c958f 0x1b1c43789c30bf5 0x1b443698b098cf6)) (q (w 0x2b1e2ca8ac709ca 0x1b8c3708be10da9 0x2be45c48397158e 0xa8c0498311149a) (w 0xc4600d82550c96 0x2e241cb83950d9d 0x1a245c38a4d15f2 0x165416e81d30622))))) (q (q (q (q (w 0x6c12a80930f02 0x208c4ee43118c96 0xa8c2ca85731842 0x1f8458486d0872b) (w 0x13a457c8b89072e 0xe5c40984328ae7 0x15cc6108b670ed2 0xa8c618839509ca)) (q (w 0xe5c48f86ce872b 0xac6108af91712 0xb4c1ca8689170e 0x24c3c0859504e6) (w 0xc44325801b04aa 0x1bdc62686fa8037 0x246423f42558df2 0x11ec21089c88623))) (q (q (w 0x147c2718c28872b 0x2ec36b86f70dea 0x5ec0d689c08867 0x1c00889c68ae7) (w 0x230a325c2bb1456 0x204e2978aff00b2 0x14ec40886790f16 0x208e13e8537083e)) (q (w 0x204435588131465 0x9f429b841f0a76 0x23a4411802b139e 0x12d412e81990866) (w 0x8e412385350f5e 0x20440e984d50c96 0x9f416e857308ae 0x234a409c01b03ba)))) (q (q (q (w 0x1aec2c28aff0c3a 0x2ffc1e988b49047 0x107c47488231026 0x14dc0cc8499096a) (w 0x192c12387af0a6a 0x774219853b09aa 0x15cc22b81d31022 0xf4e00d827d05ba)) (q (w 0x10ce13e82470671 0xf4c21984af1381 0x52200dc01b08ae 0x246a1e9c14d0fce) (w 0x26ca325c47f10e6 0x65424547e782d2 0x19f420086809027 0x654404885a9047))) (q (q (w 0xcce199803690e7 0x150c29f84491075 0xaf241dc53f15c2 0x204c24687d70f72) (w 0xaea15ec2050416 0xaf446082db1546 0x11fc06a8114923f 0x6c15e8b6881ab)) (q (w 0x65426581ee857b 0xaf416e82791026 0x2dba15ec01b16d2 0x1e045b482131182) (w 0xb6c5518b689027 0x6c15e88130432 0x1bec20086e28037 0x1eb615987ac857b)))))) (q (q (q (q (q (w 0x16b24e0cbe90035 0x5ec4ae496992d2 0x1a04156825492bb 0x142a12ac6fb0c02) (w 0x224c46349c78a26 0x231e1cf87cd15fe 0x2e8c46381d91235 0x2be45fb8181042e)) (q (w 0x1dcc03c8bff04aa 0x9cc4fa80f5029a 0x270401d827904f6 0x95600d8b690176) (w 0x95248dcb5f10f1 0x4845974255923e 0x27d407a88290292 0x95612a801b07ba))) (q (q (w 0x247e13c820b10b5 0x29324e0c9f50ee5 0x70462f49cf84e6 0x53413d80471382) (w 0xf7407a8be90292 0x9ec16e41c198ca 0x9540e0801a9383 0x9cc0df86168037)) (q (w 0x7bc404891f10b6 0x6c1098a65032a 0x10045bc401b84aa 0x1bd20e0c623131a) (w 0x95638686dd0802 0xb72411c8230d15 0x1b4547491f8416 0x7c40e8878e93bb)))) (q (q (q (w 0x2a8e0af85ae951f 0x2b1e56081630689 0x1742570c2a71685 0x27c2584c67502c2) (w 0x2a1a58dc2610172 0x1e40a74b2f9512 0x1be03789aa96df 0x101a551caa30ba5)) (q (w 0x2f861fd840107ea 0x2fde09080e30b8d 0x13b623a84ed05a1 0x15623e9c7d30d2d) (w 0x210c08644ed89da 0x2f7c38a48438222 0x30c603e87549853 0x149e22182a70a4d))) (q (q (w 0x7ba61ac59d0d19 0x25620c6c20f031a 0xe3c1b749598172 0x2d062278b409873) (w 0x168a1b4c3690685 0x43a626c16302c2 0xe6c0374c5f8156 0x31960ad858e80df)) (q (w 0x30542fa81590b5d 0xb343948b8e98d3 0x237456188588e53 0x3dc0a64ac38006) (w 0x1453c4c6b9586 0x212e002884a94f3 0x2b1643784671589 0x212c6354c718a5a))))) (q (q (q (q (w 0x163a561cac301ee 0x2245974c6b82ae 0x31d60258374965f 0x1eae4b987ab0019) (w 0x2e6209fc0cf027d 0xbac1b74c7b882a 0xba41f84c7d85d2 0x38c14c4c7f85da)) (q (w 0x5a40b6813104c2 0xeb2640c17702e6 0x2d7c3c34c838652 0x123c24884fa990b) (w 0x19ec233867e990f 0x1bc423386d29913 0x323623f87489917 0x320417982e90e55))) (q (q (w 0x26aa647c16f090e 0x2bdc5c449ab80fe 0x22f4604882904f6 0x1aac56184071356) (w 0x22f6016874908fa 0x1fc604827d080d 0x22f4212850906e6 0x1aac3d2847f08fa)) (q (w 0x22f646e8749005a 0x2544535816f153d 0x18344494951862a 0xdd4175804b12a2) (w 0x1d245548793062a 0x1d22535c8bd1586 0x7344304c9188fa 0x126c577864b099e)))) (q (q (q (w 0x1f244548191032a 0x14241ab835907f2 0x104c4498a9b008e 0x11fc0a4814d082e) (w 0x3d445f8ac30e92 0x22f41ee8a6b12a6 0x11c46441cd9922 0x1f260a4814d016e)) (q (w 0x22f62fd84670bfd 0x11c0ca88a91191 0x2bfc0a4814d0ee6 0x7345618749081a) (w 0x22fc1ee895301ea 0xfd456187c894d7 0x22823e4c0f514d6 0x1f241c68aa9062a))) (q (q (w 0x1d241ee80f512a6 0x228646e87c9839a 0x1fe42fe8c8511d5 0x11ec1ea86df0daa) (w 0x1b841c68393060a 0x7343a486ab10c6 0x1f2401687a51142 0x19c46f88ee8dab)) (q (w 0x22a40a68187032a 0x155c36a87771466 0xe642db8ac30aa6 0xe5c3e488f3005a) (w 0x154e0e687491142 0x101c15689870a81 0x11dc220854911d6 0x11442fe878707ae))))))))) (q (q (q (q (q (q (q (q (w 0xe4c35583050aa6 0x734450838d0f4a 0x73601687c90e92 0x21fa2a0caed0ee5) (w 0xd044a8455385d6 0x1cb639687930dab 0x104c38286bf0609 0xabc60f4787882a)) (q (w 0x3c00988c88f4b 0x55c2d147c98012 0x228607989ba90ff 0x31c2464c1cd11a9) (w 0x9b41fd854f0a92 0x1d2420b88f1107a 0x23266468c911192 0x52246fc0e514fd))) (q (q (w 0x10142ec48eb9536 0x232646488dc91df 0x23c60a9815d0b49 0x1e4a43fc87f0b8d) (w 0x2aa43a488c90aa6 0x30a2a9c8c9191a 0x154c464c02d039a 0x23ce07088588aa7)) (q (w 0x26ee0b481730915 0x29ae423816f108e 0x119e36784670dd9 0x14ca561c15d0029) (w 0x2f40174aef97d6 0x27aa017c0fd01fe 0xa4c40840bd862e 0xdba07ec18302fa)))) (q (q (q (w 0x12bc50140ff8982 0x11fc20a88c8862f 0x1d222a9c7490aa6 0x7ec23d48c988f6) (w 0x280e03f858c93d7 0x5325f5c4151631 0x20d2638c8e301f2 0x321616e82db1042)) (q (w 0x323637f86b90609 0x9b4648c0d7049d 0xab409384669927 0x22f66458441117a) (w 0x322445e889f03f5 0x237445f87c9107a 0x1d2a45ec5530e92 0x2c8c1828aaf0796))) (q (q (w 0x119c503889f045e 0x22fc3e488d51912 0x7342a7855711ba 0x154c1a8874908ee) (w 0x2b9c4644467917a 0x152441e826d158a 0x235446b84670a9e 0x105423d4549839a)) (q (w 0x1d2446e85490a9f 0x2c643d0446788ce 0x73401680c31176 0x154c3a4847708ce) (w 0x29f405787a68a93 0x279c1b5814b029a 0x2f42a4830315d2 0x1d241c9838d08ee))))) (q (q (q (q (w 0xb406188bb0aa6 0x220a05ec467039a 0x12344ad454980fe 0x22ec05e847b1126) (w 0x1d242338397071a 0x73401680c30aa6 0x19cc278866c817b 0x1e845f5886289e3)) (q (w 0x2f420a88bb1732 0x119c0e6802d0186 0x232a05ec5530e92 0x11c20b89d91096) (w 0x23740728149029a 0xfda233c0bd0e92 0x105c072876b06d6 0x119c3a480bd0aa6))) (q (q (w 0xb601681cd0186 0xb2a05ec8f110fd 0x54c2f941cd9002 0xb44cd44678ba2) (w 0x155e01685588aa7 0x1c3a2acc87b0cb5 0x1bc23a4c5630ab6 0x7c1fb474b8ec6)) (q (w 0x157438647638046 0xb408d47c98ab6 0x1d7e015875e8237 0x25aa41ec2b10959) (w 0xb45c64863805a 0x11c6016847090f7 0x7ea43fc26d14d9 0xb45e547838f06)))) (q (q (q (w 0x16d40fe86309177 0xbe417d8454917b 0x23260168ad2917f 0x31342ef815d0b75) (w 0x23560b086289197 0x2bea46bcbc10a01 0xd4431748dd843e 0x295c20485aa8c5f)) (q (w 0x21e625d887892d7 0x2782483c02d120d 0xe9423f499b8976 0x2abe0e7886093c3) (w 0x2b162ae85610d39 0x1c52540ca810b71 0x20a45764ad38e92 0x2c661058afa95cf))) (q (q (w 0x1f5c48fc28b123d 0x10ea5c6c9930f5a 0x123c4f7443b805a 0x27a5e5c48d02fa) (w 0x165c5414c4d80d6 0x2f161528bc49913 0x16e21a3c2f9068d 0x56c2ff4c8b82ae)) (q (w 0x2a8c34c4c958d2e 0x30943494aa39196 0x1cf639e869c984b 0x325e2fd84630c09) (w 0x1f7438a85670d45 0x259e16089668fbb 0x16623e4c7c915a5 0xb43734ad39602)))))) (q (q (q (q (q (w 0x22760cb889c8dcf 0x11fa21cc02d0871 0x2efc2e54c99882e 0xc6c0cb84a49937) (w 0x11ce01684728637 0x135e56284d70d45 0x2b166178bf30df5 0x2c0a5bbc02d16ed)) (q (w 0x30943644bf386f2 0x18140ad86f4984b 0x23ae47583f4985f 0x1c42437c86f0da1) (w 0x19c264ec51d0a42 0x327e64e866f0a32 0x32860fd85a9137d 0x11d21f0c02d07c1))) (q (q (w 0xb42b84475805a 0x10f6016843c8ae3 0xfa21f3c02d07cd 0xb41f243e9805a) (w 0x10fe016843e87cb 0xd8a1f1c02d07c5 0xb41b24363805a 0xd9e016836686cb)) (q (w 0x1d5a4c5c02d1315 0xb459f4757805a 0x263e016898e967f 0xee2482c02d1209) (w 0xb44fd43b9805a 0x186e016861a93f7 0xfa232c02d08c9 0xb44e6403f805a)))) (q (q (q (w 0x2d1e0168b46939b 0x25e25b4c02d16d1 0xb44894979805a 0x2ee01680ba9227) (w 0x6a409c02d1025 0xb4276401b805a 0x13b600f8b1c805b 0x11fa58ec55f0e25)) (q (w 0x203e35d8701101e 0x3084651c83d170d 0x12ec5114ca591ba 0x28661438a189447) (w 0x288c50c8bed170d 0x1c0440788cf083e 0x1c4c2b0869f0d76 0x28643f88b86994f))) (q (q (w 0x1c04467841f1446 0x158434f8ca70d76 0xf923f8c80f0e26 0x35c1f2480f8a8a) (w 0x1c242b0869a87cb 0x1b0c2b08690994f 0x32ae22488629953 0x225c50c860f0c2d)) (q (w 0x302c28183531252 0x29942578a35160a 0xa341438616995b 0x308c2ae8638995f) (w 0x32c614682871847 0x140c3ac889f0755 0x32b62578213195a 0x20f428888450c0d))))) (q (q (q (q (w 0x2c1410c8c2d1616 0x23742a28701097e 0x9243448713095e 0x26846564845993a) (w 0x84c58284c70f76 0x92442288dd16da 0x212a263cb93193a 0x132425247bb803e)) (q (w 0x2e4c18a8a79004a 0x1c0419e89fc908b 0x29e65c98c9d0d76 0x29e442286bb0da9) (w 0x2e4c2a488459726 0x29e63b189508a93 0xe4438585710b81 0x27f437b8c390bce))) (q (q (w 0xfec20a840f083a 0xc5464e86bb0e02 0x15c65c988450f26 0x220c2b8854914f1) (w 0x15265c986bb108a 0x298a2b8c30706c9 0x21164b18bfb0486 0x1612656c4430dd9)) (q (w 0x5340a480b7008e 0x24ec07289d91967 0x32d664e8b93083a 0x14dc5a9c26316a5) (w 0x1c046504cb783fe 0x1d7c3444cb98d76 0x32ee12182928ebf 0x53407980ed0b09)))) (q (q (q (w 0x32b42394cbd94fa 0x1bb460d8606997f 0x3cc0768585177e 0x15143924c1b829a) (w 0x153c37b47258aa2 0x2e4c22086ed088a 0x1ac04e454f993a 0x30b42c28057042e)) (q (w 0x231c01c8a1901da 0x2e444df8305075a 0x105446c847f1276 0x152412486bb0e02) (w 0x330664e8b93196a 0x1b3c66089ed0ded 0x153e2a784e90a92 0x330437b84431191))) (q (q (w 0x30b449885c10dda 0x15143808713146a 0x13a42a486cf0492 0x32742a78607107a) (w 0x7dc021878e8a9f 0x1614168806b11a6 0x231c50380ed096e 0x1514380847f08f6)) (q (w 0x153c34f82690aa2 0x105449d8cb50bce 0x1702464cb93193a 0x153c34f88c90e4a) (w 0x306a464ccb50bce 0x15444c2803f00ee 0x232437b87250b82 0x179c5c9854f0d3e))))))) (q (q (q (q (q (q (w 0x153e2a486cf196a 0x181c20a8cb908f5 0x1c960b081530dee 0x1c9434f84e91981) (w 0x2e4c65a85e70a9e 0x24c461648c9993a 0x1704303883d189e 0x232437b815f02aa)) (q (w 0x1c042a787250d3e 0x32d42f38249193a 0x110c263454f9726 0x153c38587130dda) (w 0x110c1dc8688898f 0x58464e854f0e16 0x32d42f384c70d3e 0x221a263c6ed0e26))) (q (q (w 0x131c37b84151412 0x32745c9854f0e16 0x1702263c6bb0e02 0x2c140fb821b1396) (w 0xa0c5c385e709ba 0x266c34f82630486 0x1514277853912c6 0x12bc263866f0aa2)) (q (w 0x12bc35d8701143e 0x153e5f587a089df 0x98c0fb885b007d 0x1c961678967059a) (w 0x2e1a464cb350e25 0x7b422b82dd03a6 0x9f449b498584fa 0x272e0ae871e926f)))) (q (q (q (w 0x1a22128c70104a1 0x181c34f82af196e 0x194c0fd89870e26 0x1c0453f847b1646) (w 0x19bc277870b0d76 0x179a25ac4b5098e 0x98c14182d102ba 0x131c33785510a8a)) (q (w 0xc9c0f24b938406 0x97c54181870ca6 0x15342a882031726 0xc9e2e084c70cde) (w 0xc9c34f8b23130d 0x1c2c35d8251096a 0x946263866f09de 0x97c541819907a5))) (q (q (w 0x131c33784ef0a62 0x11c604432784a2 0x9f40a484b5829a 0xc9c3348a269647) (w 0x26f412884c70cde 0x15142e0820302ba 0x179c277870b0aa2 0x2c8c34f82510852)) (q (w 0xc9e35d84c70cde 0x7fc38981530f49 0x29fc4cb86530c0e 0x179c591869f064e) (w 0x1c041288429112e 0x131c33785450d76 0x194a128c4ef0e16 0x54c40187ff12ce))))) (q (q (q (q (w 0x234c0358607009a 0x13bc3858545177e 0x179c07880eb0b0a 0xc9e263866f01c6) (w 0x80c3898b350d11 0x17040ae84ef0e16 0x94407185e7064e 0x230a3d2c4c70cde)) (q (w 0x26f657c852f073e 0x234c4c28043048e 0xb743dc8937177e 0x1e9434f827d08ae) (w 0x3c407580e30b0a 0x13bc35d870104a2 0x2472128c4c70cde 0x1fc49b814b0732))) (q (q (w 0x115c16e8c090f72 0x1e9635d870104fa 0x1a7c03c83270299 0x19bc27782510f4a) (w 0x32dc3294327898e 0x288434487ff161e 0x29f448e804d1006 0x52c07880eb0b0a)) (q (w 0x1c2c35d8701029a 0x13bc12887a50d3e 0x307a48ec4c70cde 0x20a42f388f11006) (w 0x194c60485850506 0x2474044807f010a 0x170410185450d76 0x9443d2869f064e)))) (q (q (q (w 0x13bc38584c70cde 0xc9e505849e84a3 0x13be20b88eb08f5 0x2fa23d2c8a915d9) (w 0x6c34f85511762 0x1654263866f0a8a 0x12cc30b48eb84a2 0x984193889b046e)) (q (w 0xfc0ca8b5709de 0x1c0410181fd0e16 0x151400d869f0aa2 0x1654263866f01ea) (w 0x1c2a277c1f704a2 0x7fc20684991252 0x32cc32983f507f2 0x17046378a7f0f4a))) (q (q (w 0x1aec38081f709de 0x3d42a2801b0d3e 0x9442ca84c70cde 0x2bb4414880289df) (w 0x22a40ca87728f4b 0x212c2c24773800a 0x5340a480470ee6 0x13bc47587a501ea)) (q (w 0x16542a2801b0d3e 0x946263866f04a2 0x11fa277c71f0ca5 0xa0c5fd47a583c6) (w 0x115a425c5951662 0x1aec380885b0f72 0x1bdc2a280bb007e 0x1a7c13e855104a2)))))) (q (q (q (q (q (w 0x1a7a42dc4c70cde 0x131c33785450036 0xfb429c485b90b6 0x131c541866e87db) (w 0x3c44ce858491d7 0x131c33788eb01d6 0x98c2a2875e91d7 0x23ac14185e702c2)) (q (w 0x94437b84c70cde 0x25723afc71310b6 0x3d4337491d8352 0x58c1684985898e) (w 0x8dc5c382070b82 0x98c4c282610352 0x15140f781f711d6 0x216c12886f70aa2))) (q (q (w 0x19bc3af81950b2a 0x132c33148eb898e 0x65412f88eb130b 0x2e1a4cec4c70cde) (w 0x8dc475899d037e 0x19bc0ca825f04c2 0x1d7c2ca80f5098e 0xce2130c4c70cde)) (q (w 0x11d23afc277165a 0x38c2f348eb86f2 0x1bdc263866f02c2 0x1c4a4cec85b04a2) (w 0x1bdc4c58a0b995a 0x94436f8b3110b6 0x19bc07a80e3133a 0x32fc389499d898e)))) (q (q (q (w 0x19bc42586de944f 0x212e1fd8251098e 0x2c3e49d8cb307e9 0x212e1fd899d1096) (w 0x2c8e4bb81d7122d 0x266c3348b8711d6 0x94437b8545095e 0x212c263866f133a)) (q (w 0x266c58785949337 0x7dc464499b933a 0x1c0425789fd0eb2 0x1d664cd885b0d76) (w 0x94437b85270dd9 0x1a243ac871110b6 0x86c36c45278e26 0x21d42518191170e))) (q (q (w 0x165425784c70cde 0x2e2c10d8b868eb3 0x165425787590442 0x253441583388eb3) (w 0x1d6447589171646 0x1654257866913ea 0x1514425899b0a4e 0x94437b84c70cde)) (q (w 0x2674130885b0592 0x1a2415387128a4f 0x216c2a2896710b6 0x98432985270e16) (w 0x47c59d858484c3 0x181c2e08927166e 0x5840ad81630bce 0x1bdc42d899d04c2))))) (q (q (q (q (w 0x946263866f04a2 0x9860a4811f0b09 0x1612263c9271676 0x155a293c07100d6) (w 0x131c2e0475989c6 0x179c0ad860702c6 0x9442ab44c782c2 0x216e27285569097)) (q (w 0x2efc2c248758d9e 0x170426380db01c2 0x56c0b185e70c0e 0x28d45c344c782c2) (w 0x20f416c81d311d7 0x2ddc388828f140a 0x1394071848904a2 0x57c32986cf0bce))) (q (q (w 0x29f42e0807d00fe 0x266e263869f177e 0x267607080db0b09 0x1b3c03a83791709) (w 0x328a587c25108c6 0x2c3c3888c4f1746 0xac2f384090e16 0x21ac5c34b0f8d12)) (q (w 0x21ae15982b1025e 0x52c00c8a0b161e 0x131c34f85270b0a 0x26742f3815f0b82) (w 0x241c3894a0b9336 0x1394163890784a2 0x274c36780770ca6 0x3ac057866f0296)))) (q (q (q (w 0x179c0af85c11416 0x27a24cdc99b133a 0x194a49cc2231272 0x1c440f88b7709c6) (w 0x1d62505c251140a 0x282c10886530ad2 0x1a2401589390e16 0x1ac0a5804d0086)) (q (w 0x5642f385c1133a 0x9444cd860702aa 0x2e1a49cc4c70d3e 0xa145c3421d843a) (w 0x24e40a4499b8516 0x43c38d80a49417 0x1b3c2728906961f 0x20c042802b0ca6))) (q (q (w 0x11c08f85850d12 0xadc2ab4b2d829a 0x11ac1288217140a 0x2e16015865309ca) (w 0x266c4f484630e15 0x1b3c344802b170a 0x5642e08a7f00f2 0x282c0a68b2d0c0e)) (q (w 0x24e4263869f04a2 0x47c293814c898f 0x17043038a0b8292 0x131c2f3815f02aa) (w 0x87416e44c79272 0x4da10ec931149a 0x292047c08f05a6 0x24e61d481b9026a)))))))) (q (q (q (q (q (q (q (w 0x24e4385887b0d11 0x23045c38713035e 0x2a4272808f05b6 0x1e429386530d9e) (w 0x24c4128814300ee 0x158c2ab408f843a 0x1c2c32984e3035f 0x21ac3888409173e)) (q (w 0x1a2400c87350056 0x23c0a588e30b0a 0x2efc4988a0b043a 0x131c37b82510e02) (w 0x26604c8140811f 0x87612888bb0d11 0x252c38884e90e92 0x131c37b87010d76))) (q (q (w 0xfc0dd86ce8a4f 0x149c2aa84e309c2 0x1c0423e81fb0646 0x149e26386f70d76) (w 0x2dfc58082b112e5 0x238c0a683d501f2 0xe343d0801b197a 0x1b3c3d68a210112)) (q (w 0x155427184e1007e 0x23c26386f70a8e 0x1c0435d85270e36 0x6be0d787108aab) (w 0x23aa2aac55504a2 0x47c06780bf0566 0x225c20f8355132a 0x1c6c26386f7107a)))) (q (q (q (w 0x149e38086bb0a4e 0x155439ac02b0d11 0x13944c745278a4e 0x2b3c01f45558056) (w 0xb7433781a30aaa 0x161410f87810ab6 0x47c0158b870e26 0x1b3c53086890562)) (q (w 0xf541cb87f916fe 0x272423e86df11b6 0x308435d8701110e 0x149c3858ca50e22) (w 0x155604784c70dee 0x21d23a4c21f03c5 0xb1c2ad886b84a2 0x3344578584858f))) (q (q (w 0x23041098653058e 0x19bc3a48b87018a 0x1c4c191855b0036 0x1c442aa847703f6) (w 0x149c3858ca51842 0x131c37b86bb0e02 0x1574425408f811e 0x1cd436784e10e26)) (q (w 0x7ec3c183930e16 0x1c04047847b08fe 0x23e26386f70d76 0x1b3c066c4e10439) (w 0x149e2ae8712858f 0x6c3988ab514d5 0xdc427486bb0e02 0x1134471814d12ea))))) (q (q (q (q (w 0xb1c03c8399179a 0x1bdc35d87010a4e 0x181c0a885c1098e 0x192a1b8c5e7011e) (w 0x11fc3a48b8703b2 0xea40dc84091182 0x17041b8870b0446 0x179c047860702a2)) (q (w 0x23e26386f70d76 0xdc03f899d0219 0x91443588f306e6 0x266c5c3865305b2) (w 0x88c10c821f0426 0x1c4c2ad87350a02 0x2464284871106ae 0x1c0423f847d0852))) (q (q (w 0x131c37b80ad0d76 0x38406a4371811e 0x1f44d145278222 0x155443586528aab) (w 0x2540874731933a 0xb6c0e78731029a 0x266c38882190ab6 0x2ca439a8527051e)) (q (w 0x108423d83d90e26 0xdc41d488cf072e 0x131c37b86bb0e02 0xa3c0d74371811e) (w 0x121412883710e16 0x13842ab41af811e 0x121412886cf0e63 0x23c14787110ac6)))) (q (q (q (w 0x317a3a4c3710e16 0x23cc1c685851232 0x1aec38080950e92 0x5340a48047011e) (w 0x1d260bc84c70dee 0x138401f88910d9d 0x11f428481af09c6 0x1bdc380847f0ece)) (q (w 0x12141b8870b098e 0x43a0d7c749011e 0x1eaa068c47b01a2 0x138c270803f0f8e) (w 0x26742ab817902fe 0xa3c3888563035e 0x23c1288701090a 0x6be47283710e16))) (q (q (w 0x246408084530ff1 0x8a46198b290576 0xdda080c8d30af6 0x1b3c26781f50936) (w 0x138c27084d1007e 0x1bb422485570a86 0x13c090804d0c0e 0x1aec3808101008e)) (q (w 0x1cd415182dd04a2 0x1bdc0d7899b05b2 0xdc43858563098e 0x1c44047899d0e26) (w 0x4cc04d85268203 0x11ec23f8b290ff6 0xb7406d81010852 0x23c0d7899b05b2)))))) (q (q (q (q (q (w 0x1fea080c4c70dee 0x11ec23f8b29012a 0x43400b88568453 0x4321b8cb87048a) (w 0xdc40bd81ab0fea 0x52411484270842 0xb7416c8101029a 0x131c37b81af1336)) (q (w 0x21ec389408f811e 0x22ea080c68904a2 0x6be12886890ac2 0x23c114c69f0e26) (w 0xe4c367837189c2 0x7ec056870b0ece 0x1aec38081570c0e 0x23c34f84c70dee))) (q (q (w 0x4145e645278b82 0x52c0a6899d0086 0xdc436780790732 0x41629384c70dee) (w 0x19bc59b80e30969 0x10a4388826304d6 0x41438583a908fe 0x1a7c35d84c70dee)) (q (w 0x194a1b8c527011e 0x14040fb821516c2 0x2464157835706e2 0xea45e9847f0c0e) (w 0x158429381050e16 0x1bdc35d87010e26 0x416047869f098e 0x2f621b8c00b15e9)))) (q (q (q (w 0x131c37b86bb0e02 0xd544eb44b5820a 0x12d42e081570c0e 0x11ec35d87011232) (w 0x1a7c26386f7020a 0x131c37b847d011e 0x2ffc2ab4527820a 0x1c441ce838d0ace)) (q (w 0x11f423d84291232 0x1bdc12886bb0e02 0x1a240158105098e 0x4842c28a530ca6) (w 0x55c3038527023e 0x23c34f84b50b82 0x2bc5808584820b 0x5742e08a7f176e))) (q (q (w 0x1a7c0fb81050bce 0x78c3c1438d811e 0x7fc38583a90372 0x1c040fb838d0ca6) (w 0x170426386f70d76 0x179c0a9860702ba 0xe36047869f020a 0x6be04781af0d3d)) (q (w 0x6bc27289230d9d 0x7ec57f89e10646 0x1bdc35d870108a2 0x181c0ae85c1098e) (w 0x1a7c08285e702a6 0x138c0d744b5811e 0x1bdc25a81b90e16 0x179c0ae85c1098e))))) (q (q (q (q (w 0x1c4c047869f020a 0x9a42cd8712835f 0x29fc32486890cde 0xe340d7803f00ee) (w 0x5742e087350d76 0x23c34f81050bce 0x6bc02a8c4c835f 0x2f440fd84770662)) (q (w 0x5742e081530c0e 0x23c34f81050bce 0x1c0435d84c70dee 0x1540908138871b) (w 0x2bfc1ea81af096b 0x181c5e8838d08fa 0x179c0ae81530b82 0x1bdc047869f020a))) (q (q (w 0x23e35d8701098e 0xe2082c2c11225 0x1e451741af8662 0xe3629d801a8663) (w 0x262a1b4c34906d1 0x138c08244c7888a 0x149e2018470820b 0x2065f7808102d9)) (q (w 0x18622a1c38306c9 0x101418540f781ee 0x158606b8af28617 0x18622b3c379168d) (w 0x19d22cdc0f301da 0x76405247498056 0x11242d047ab83a6 0x12bc50f89628f8f)))) (q (q (q (w 0x212e0bd894c8feb 0x135c6538ca912c9 0xd0a435c2b90fba 0x45c15048db8696) (w 0x244e0f2803e91d7 0x135c4358a090fb9 0x1c49544d7994e 0x24ae59e87dd801a)) (q (w 0xae443584d708f5 0x135e1c789768573 0x21ae32d8b730ba5 0x302a498c22f0d0d) (w 0x35c32d4939895e 0x28f42ac494d8ba6 0x259615288248ab3 0x203e1dd83fb101d))) (q (q (w 0xa824ebcaff08f9 0x31fc35542a1845e 0x12bc605895e93c3 0x28f615c85569417) (w 0x29ae00280f113e1 0x257e4af83210939 0x592567c1bf16c9 0x1b4a0b2c33b0afa)) (q (w 0x6fc5fc433b8aba 0x2bd6579868a8afb 0x30a596c74d0aad 0x6a4e0c4071382) (w 0xb7413e86e10ab6 0x101c06182230dc6 0x176c10889c0967b 0x30c05d8155007e))))))) (q (q (q (q (q (w 0x9642fe867d0056 0x2cf436e86e30aba 0x234c02189bc8cfb 0x23a43c88777048e) (w 0xe34637845704fa 0x157433e86d70036 0x1aac06182590dc6 0x101c59e86dd0db6)) (q (w 0x17f44f18baa84b3 0x1b5c62085b702b2 0x2cdc061467d84b2 0x19f43bb8047137b) (w 0x16dc0ac85fd175e 0x19f612c86d71882 0x30c3d4812b13a9 0x3840a4814d002e))) (q (q (w 0x310434a85fd0cfa 0x16dc36b816302b2 0x1fdc061467d84b2 0x3840a68017080e) (w 0x158c15547a98cfa 0xaae370801b0c46 0xb6c16c845704f2 0x57434a80c3139e)) (q (w 0x1ea42ed81510bfa 0xb0a4e0c2590b6e 0x5344e0885504f2 0x1a542fe80c31466) (w 0x1ea42ed815d02a2 0x1ea612c85b70006 0x11dc4e0cb271329 0x1fc00d894b0a72)))) (q (q (q (w 0x157453e80470082 0x17f441486e30eee 0x1aac3fb85db02a2 0x19f412c85b70db6) (w 0x6ac3c086dd0f52 0x6b613c82dd035a 0x24c29d87c90719 0x21542fe81510bb6)) (q (w 0x19f412c85b7035a 0x9e413982aa8127 0x24c16d82d908ae 0x7ec1ca40938186) (w 0x24c20341ad815a 0x28cc13d8aea8127 0x47c20380c30eee 0x305a12cc9bd0242))) (q (q (w 0x12cc28140918122 0xe3606081388557 0xc722dbc23f1451 0x32ec29c467d8046) (w 0x1dc0f945338a66 0x1284190867c8db7 0x12cc0c782ab03e6 0x19f613685648943)) (q (w 0x19623bbc26b121d 0x6a461547a98056 0x20c23fbc2db05b2 0x111443148558406) (w 0x218e1648a3c888b 0x2a5a4dec1e308f9 0xc8c28449d58106 0x28a61b983750647))))) (w 0xdd423e832308fd 0x32386e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,122407096840672632358789126),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,136352395354240),(14,109412682498185),(21,516155),(22,2596440617272418632826203694104608),(23,9135366580454382876364234625415968725275754283025),(24,1013423729169260689),(29,14429921343),(31,11677450286),(34,111611974123661),(36,96768768655499),(55,132505043869835),(57,119309226336310),(58,114363102011527),(61,12886450332),(64,512565815771121345115649622159),(71,933921),(72,4624926718783162830414067023356047),(73,14362001441),(74,114910240563337),(76,66498631664601462463430801),(83,10335928343),(86,132506252288153),(88,873796744135131270),(93,869295341987176495),(94,702645114417717281),(95,1013422628717961364),(97,14362787926),(98,869294244422115472),(100,8117414168678488023180),(101,8117526762517462982796),(102,70376395513935),(104,68010047157495888950247560),(106,557138306461838821665126088838),(111,118211795427475),(119,436896998114123801),(123,64986847178252377344000064),(126,1121522214183026840),(127,1067477920216899782),(128,7651336302),(130,64878769872943),(137,10470252679),(141,74960485185556821607710782),(142,8412544060560386654376),(147,563016481593065532),(152,7158165463545855164550),(153,121508719665298),(159,4462655056206179551408873255616652),(162,84672664182919),(178,23576857725379736531984394),(179,2900067),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,873793445264703622),(187,873797843311214726),(194,107214464712872),(196,132506990485670),(198,1085468127255675049),(205,819750800968704134),(206,4722875446807444717585),(207,864744461010952256),(210,109962371203209),(211,1017922379652120710),(214,8892357587951122882713),(215,977373488317800582),(217,38688024583653881232490513),(220,132506252443793),(221,114363102445743),(224,74961665921321318558793817),(226,95669055742090),(229,9039931538342447481026),(230,47152829624221472058179632),(240,34760712756848120325087279),(241,8892326058356624605360),(246,106115154387089),(252,117269494144196338226946082),(253,8412728729037172129949),(270,8590868590),(272,132505044066449),(276,12885835886),(281,12081062034),(285,9150512881256066572303),(294,8412728726289198366865),(295,517946396499173398),(296,974962),(298,9150666047630171045977),(300,117658281517142),(304,707147614131372146),(312,864744460675186720),(328,136903694557337),(333,32989308665898),(334,68917073730263064254103705),(335,32989308600346),(336,517946396431958042),(340,9187564043776204480706),(341,132505111232681),(347,16644833409),(348,1572993),(350,1008923972597653593),(353,101167351849095),(354,1085473625417834557),(355,113258288529521),(363,1121502422705299632),(376,14499591248083033849922),(388,111612175630478),(389,58032903971529828295974934),(390,136903627759817),(392,8412728721890614984857),(395,75264524619587021289668802),(397,124259243778183),(398,963883583378350214),(399,100067437764751),(401,1026944424058937486),(402,1085495068646301872),(403,132506721845414),(404,16711819465),(405,990898032504709268),(408,113811735650449),(409,8892123369431062618246),(412,136905574195384),(413,113258355630158),(415,508960090113040416),(417,113263389532298),(418,96217066496016),(419,123160135016604),(422,1121528812796502221),(432,508960089509019718),(433,495439944778072078),(434,495439944778039310),(435,495439394686681102),(436,114912589373578),(440,873795096478441611),(445,132506990485680),(446,8412683683694915371161),(451,117659958960218),(454,8117274542246364078220),(455,8892357580805304344770),(458,8892357587952868016281),(467,1117024656970113136),(471,1080987069898670224),(472,1008923428546789520),(475,927820696397815889),(476,616566981956874076480680189984),(478,614080524921291509471438888992),(480,117661972979858),(481,14228807826),(482,14363025554),(489,927837190817448070),(495,9187564043773922443440),(496,531473140380483654),(497,396364601467912214),(498,4353827965996921970713),(499,531473140380385302),(500,531472590289027094),(502,9187523502031762817175),(505,118761685803158),(510,62871780089971773629202519),(511,309521584070648515997811310680),(515,14362869846),(516,132504104698001),(529,75264524628588721643905177),(533,9187505488733100589209),(534,1026938926433222795),(536,1117015867454570648),(537,9187564022333110149301),(538,819754099772031030),(539,74961665925842512922214550),(540,50583642456138),(541,50583642456090),(542,50583642390554),(543,50033282596890),(546,436899196600541213),(547,4612231017210325729309),(549,1067480668660351142),(550,123709823770769),(555,136902151209143),(556,15034196124),(557,118207634554904),(559,4243188036150737166358),(560,20771641885501191638727450233615540258),(561,531486884946894910),(562,616566980923833875511200153632),(563,702645109116059681),(564,4353827965996922167366),(567,100615448510488),(568,576514084792107040),(569,576514084792041504),(570,576514084523606048),(578,12416393279),(579,125903880405126),(580,12215238719),(581,1117024664151195814),(592,72846119523986306260918441),(596,563013731605774365),(597,819741454247182390),(598,136902151209141),(602,990878239617589387),(604,136905372664009),(606,873798944500670602),(611,3579078226248617689117),(617,4722803379867624931353),(618,8855306451275415355536),(619,75264524664629064743116994),(620,11745411211),(623,131957301805228),(627,1765472634030112814),(629,136902151209113),(630,824254950485975175),(631,52592996033165334151430161),(632,72542264287173719743709232),(644,1026942225639629000),(646,4280162600086766542898),(651,16443408564),(659,4722803382616873762841),(663,616567892451844588970341572791),(664,131957033476281),(665,75264192533143952200892568),(669,1121520015226888345),(672,968374536876736646),(673,4169459600052776476686),(676,113807440363575),(679,616563056637867657661196656834),(681,576527280139386935),(682,1085463729074946187),(683,70376663924798),(684,1116998272919207993),(688,4464630029828477083673),(690,4464643554371925901368),(691,941318849084194848),(695,797233348962942992),(696,896276804355612686),(697,1121502422369706153),(698,1121530462734917785),(699,3187043),(700,3219811),(701,11745312907),(702,96218878451854),(703,80273610948675),(704,14027399334),(705,8412584591307564245127),(706,80273610948722),(707,1121502422369714342),(708,113813211979918),(709,8892199938323725557814),(710,1080944184179867760),(711,702641815480746012),(712,1116972981198831736),(713,851243555451494426),(714,16644751479),(715,6825871803763126665248),(716,118761685434503),(717,968379483135492160),(718,563003285842886688),(719,123708951339206),(720,517964540790104090),(723,596757225045801650684908077250),(724,68917073748281861346967709),(731,136904768463029),(741,684627416971264024),(758,64986920929199874894807174),(774,114363102503110),(775,132506721984685),(777,819735405792378934),(778,968374534997622918),(779,8412526042313250930856),(780,864771402066083904),(781,563003285104230429),(782,62871522186870151340761227),(783,927821796849270862),(784,8892357580805304238225),(785,963869287847886934),(786,7121262966551994310710),(787,80273610948698),(788,1008886590141939808),(789,1026919683100868776),(791,132505983885488),(792,4612122903329330561056),(794,1085495067505270953),(796,98967590600828),(798,11677458478),(801,68917073743778261719703746),(802,1080987068824666158),(803,123708548259985),(804,7158160955548516860042),(805,68009751991583457846370444),(806,13624287371),(807,100617059156107),(808,8265069165717538734161),(810,517963990765748250),(811,828762948898177171),(817,124257230577833),(820,1121523862846480534),(830,36574359997414816983998489),(833,14429692051),(874,7969961827575489118342),(876,136905372336301),(877,96768768655505),(883,74961001559291693955293216),(907,8264925050529462878257),(908,864786795631353905),(909,1026942225639678146),(910,113813011112078),(911,4722659247634904252433),(912,132506990420137),(913,113813212225681),(914,480376048321850341311430230048),(915,8412692696941886718105),(916,3712052378168065885318698760405018),(917,9150666049830000328902),(918,972895730972352706),(919,1026938926433222798),(920,576525631073411134),(921,14564352151),(922,933951),(923,4464621008333423632416),(924,1080949679992873053),(925,10537296014),(926,8855301932278463569979),(927,106114684625049),(928,10268819591),(929,4612231017210392829981),(930,4612231017210325770269),(931,12214345791),(932,12885426239),(933,85770228949019),(934,136353804632183),(935,12886327359),(936,1121524412534620214),(937,932354533937037328),(938,118209782169742),(939,508960090112655377),(940,576525631073271855),(941,1080959577744744497),(942,118211527385238),(943,1121528810648805542),(944,127558516924591),(945,118761685377159),(946,9187491964736656015496),(947,123709018415257),(948,132506252411087),(949,14429659278),(950,14429667481),(951,806209212203679826),(952,84672663699510),(953,118209782112400),(954,13892968602),(955,4464404833902378016800),(956,8412728726838685819080),(957,6715272446999947296814),(958,968384431072116872),(959,4722659249834732945440),(960,132504104657065),(961,72846193360510446021918877),(962,8412728725739174199490),(963,8302012232500166361208),(964,80273610948732),(965,80273610948666),(966,86322065752122),(967,53198934853679317580349574),(968,106115221586076),(969,118211460325578),(970,131957301846209),(971,98967590600762),(972,819754099772031039),(973,657604169670803534),(974,8264798949191549976654),(975,1008884938055467054),(976,8412728724089973891266),(977,819708464736944157),(978,8892344074954157342896),(979,64080595611984007657504902),(980,12214329398),(981,936852637952909448),(982,106114617548957),(983,103916131229862),(984,100617260753046),(985,9150593984536427307062),(986,1121496924475826326),(987,13892796555),(988,8412584596255769239727),(989,14429577351),(990,113811266068650),(991,1013429225385042039),(992,1080977173152391232),(993,10336018579),(994,864771402401169472),(995,4612203982418153283610),(996,16644964481),(997,96217603424395),(998,14430003350),(999,113811198787734),(1000,136352327721024),(1001,864776896872423488),(1002,117660630048832),(1003,124806650757288),(1004,684625766025912344),(1005,1080977169931051089),(1006,68915929865478614002499726),(1007,136904835039344),(1008,1013424823445880910),(1009,869292043183980590),(1010,8892262983769162653838),(1011,68312204942538281724231814),(1012,132504440135849),(1013,1121524411997741135),(1014,68917073707744516361486534),(1015,123708951339183),(1016,1121528813466951794),(1017,131951596937240),(1018,9187577559522888917186),(1019,1026926830530494635),(1020,120956816359563),(1021,8154433764214355206280),(1022,127556637876399),(1023,100617059385486),(1024,85766269542459),(1025,85769557909565),(1026,927847083804196911),(1027,927847088032440384),(1028,1597606),(1029,116009685147786),(1030,118761685950611),(1031,8006467955569902411798),(1032,16711983288),(1033,1085473625350701102),(1034,927841586245976111),(1035,15033663581),(1036,131957301846188),(1037,1080987070167130256),(1038,869293696008462448),(1039,9187505493131415617730),(1040,1116994424628682904),(1041,1117015867252219962),(1042,517946946456313882),(1043,1116998273120780461),(1044,12282208403),(1045,7084382987553988771984),(1046,936862532081139847),(1047,4353954082180724908087),(1048,4722659249284238778385),(1049,10537320595),(1050,103916265373852),(1051,4612203964823819755546),(1052,35667554709024130031992854),(1053,5755960680477281321020),(1054,136902151151773),(1055,8596759265629327753272),(1056,55617118538808251510825103),(1057,55616786497414924738887814),(1058,136905372664019),(1059,13960339591),(1060,119310904795302),(1061,16443449513),(1062,6161743979463638966294),(1063,596758433233301061579059953696),(1064,1116976274834137143),(1065,37783396492984789552783385),(1066,4722875425365625643025),(1067,7379494858986439647366),(1068,13892763783),(1069,576525628791570479),(1070,1116999922856960055),(1071,4353949569234174959671),(1072,11678351531),(1073,64878568546366),(1074,5571448169104933314598),(1075,103915594293390),(1076,96218677321870),(1077,475423986818706656885985697856),(1078,132506990543049),(1079,136353267228750),(1080,1085491219147604039),(1081,101167352119471),(1082,7600635083999475646511),(1083,1080943079768596527),(1084,9187564044322738634842),(1085,563014832191553595),(1086,5571448169104866164774),(1087,68311614263849380816822294),(1088,118211594543254),(1089,118211393175694),(1090,7084252354570109820987),(1091,8892357587952868188354),(1092,118761685926095),(1093,118211594215559),(1094,113813010899079),(1095,113263389532303),(1096,114363102478511),(1097,8412728726839155589314),(1098,1026938926433427591),(1099,9187505493132019597506),(1100,4612231018861204095058),(1101,1116998273120706712),(1102,96768768483463),(1103,14430118089),(1104,14429593735),(1105,68916926151810173283926151),(1106,616566683673612449276073984144),(1107,12013715603),(1108,12282282131),(1109,4280162589091381600311),(1110,6825826766117115674646),(1111,13893157003),(1112,4612122917624928018464),(1113,96218408665227),(1114,1013423729169449105),(1115,113813011087535),(1116,1085491219147604166),(1117,70376663924795),(1118,4178532942866069179476275097886752),(1119,15034196169),(1120,12953493680),(1121,62871522186868501603516555),(1122,15101239507),(1123,8412728725739240865937),(1124,513446095607955488),(1125,1008889889078911009),(1126,9150454358654328406168),(1127,8892357587952331268290),(1128,136904768684244),(1129,10335953035),(1130,67705232969259177191153689),(1131,72846488431801645016768544),(1132,15101264077),(1133,121509860958346),(1134,136905372475561),(1135,118209245290641),(1136,10403078286),(1137,1204366),(1138,12953518253),(1139,15101296841),(1140,12349530259),(1141,85216110985258),(1142,562985691508981786),(1143,7600743172038122463310),(1144,702640711069343769),(1145,13892788359),(1146,4624946526731039330177480918401192),(1147,6161892629037869097010),(1148,13892763787),(1149,67707557569739948162424879),(1150,111612242813070),(1151,118211594494102),(1152,828762948898070675),(1153,123709823754385),(1154,576527280475324478),(1155,62679545552958),(1156,4612217503663067455550),(1157,124806851911818),(1158,1121520016703504534),(1159,4464404833902378024992),(1160,106115490029721),(1161,6419962367698016714766),(1162,1085497268139204777),(1163,136905372598448),(1164,8412728726838417309849),(1165,445710404151649353266199224349),(1166,100617193644201),(1167,106114617516185),(1168,900821639964467334),(1169,114363102445713),(1170,13892763793),(1171,86321730297995),(1172,72846340947976033335263408),(1173,72846193220876314833387662),(1174,517963990832963654),(1175,132506319249577),(1176,1080927140004159539),(1177,12282355859),(1178,4612185971318447603792),(1179,9187559518733080051856),(1180,16712081603),(1181,14497276039),(1182,819750797277257782),(1183,4353949547791886106646),(1184,562999985160208413),(1185,118761685926023),(1186,14564352146),(1187,4722911482202070376473),(1188,932356183674699911),(1189,9187505493131415535773),(1190,7084369463005371957271),(1191,109413756493959),(1192,7969961827574884679814),(1193,13087727702),(1194,824256049930616982),(1195,1085495068646342861),(1196,116010826260627),(1197,1117024664151580879),(1198,101167352111273),(1199,8560307181378789294274),(1200,124258706907271),(1201,136905574195416),(1202,4243043903368260198426),(1203,4722875425365692899360),(1204,43525941701105167991521312),(1205,72844901894741361357668368),(1206,11677458487),(1207,72543814259588907627249807),(1208,3578961118364319481888),(1209,8412584591307564245134),(1210,15101239504),(1211,136905372827856),(1212,563014832191553598),(1213,96768768712870),(1214,1228939),(1215,14161199251),(1216,4464404833902377828377),(1217,11745337483),(1218,101717107892393),(1219,1121530462130938039),(1220,7342335619424651501590),(1221,436899747295928352),(1222,1116991675178483832),(1223,576521231281930295),(1224,221207),(1225,106115020071065),(1226,8117522241875204046988),(1227,123708816728209),(1228,819735405792378943),(1229,869296444452053106),(1230,84122774093938),(1231,101167351947411),(1232,132502896590993),(1233,1085463729074946190),(1234,101167352135827),(1235,136905372745926),(1236,9187505493132220924098),(1237,13960339595),(1238,7084373979254953754688),(1239,436899197137412125),(1240,508942495779250208),(1241,1017931177355690118),(1242,7158129430352400441490),(1243,114912791191690),(1244,8744783628215627874498),(1245,74962256271182567629209734),(1246,8892344072755134087344),(1247,14497276105),(1248,4868323061667661309640852731199628),(1249,4722929496600848326685),(1250,16617195862012337906097615151594414103),(1251,4612231018861204095026),(1252,8892357587952868163778),(1253,4722659247634904195089),(1254,576525630871920687),(1255,106115154485405),(1256,9187564041576979857602),(1257,13892796561),(1258,14429839495),(1259,8412728728488221622417),(1260,118761685926041),(1261,85770296336442),(1262,96768768483467),(1263,824254949143756935),(1264,14497112150),(1265,86321931640974),(1266,4722929499351238410332),(1267,118761685942470),(1268,132504104665233),(1269,8412728726288393060509),(1270,508960090381475872),(1271,1044959370579132584),(1272,100616455241874),(1273,100615381467271),(1274,1499271),(1275,136903627710614),(1276,134703127920821),(1277,65289927052778483911098447),(1278,9187505488733838868674),(1279,95669055742107),(1280,118761685704839),(1281,8855369480777396961392),(1282,136902151110809),(1283,1121523865866707160),(1284,1121528813669032152),(1285,9187564040476729917640),(1286,1121523865061171353),(1287,4243192539750297198647),(1288,11745280135),(1289,1026919682631073959),(1290,833266548525621398),(1291,127558517186767),(1292,1121515068766822581),(1293,4243165518152532975645),(1294,12282183827),(1295,75264524646614667106132162),(1296,75264044999737504878420162),(1297,1121528812863496361),(1298,1121517817747218616),(1299,576523430976421920),(1300,8412710712440176369806),(1301,101167352152230),(1302,1117024664621359281),(1303,12282175630),(1304,968374534997680271),(1306,16711688361),(1307,8412526040113757872262),(1308,56826155056903920744022156),(1309,10469777501),(1311,9150404798711757217846),(1312,873792346357121158),(1313,4612231007314720849945),(1314,9150404801458388541468),(1315,869290946491195534),(1316,932356186829086859),(1317,819723858168487990),(1318,106115221594269),(1319,4611978784841914384401),(1320,119311374639250),(1321,11745304711),(1322,7674741834561635860620),(1323,7121294492848293650486),(1324,1085463728604979342),(1325,72846488431829688402452620),(1326,127558516859049),(1327,96768768688297),(1328,66498447057536491931697290),(1329,16443400372),(1330,16175112368),(1331,869296444452053046),(1332,6161707950666083065870),(1333,12282282119),(1334,68311614263849380884176918),(1335,131949516464240),(1336,136904768495797),(1337,8375353297447588159543),(1338,38688024583653881769361433),(1339,968389931650171026),(1340,7969961827574884720778),(1341,8265109701964690702432),(1342,10537255051),(1343,11745280145),(1344,43525941701101317956001824),(1345,101167352111254),(1346,4612231017210728341529),(1347,7158124910807975280774),(1348,13893132463),(1349,13892968598),(1350,11208343687),(1351,435807790716392134604403884166),(1352,12886392895),(1353,13892903047),(1354,14430101651),(1355,14429569159),(1356,79172958330896),(1357,14832787611),(1358,5608490317826732245016),(1359,124259244040358),(1360,8338896709048270700678),(1361,1008911879848984609),(1362,9187505493132220842129),(1363,15369437304),(1364,15369691343),(1365,596750272947444991838423187624),(1366,33248374904215516744040465),(1367,12685000875),(1368,15167774855),(1369,84122774093878),(1370,963870386017198219),(1371,864790096045736000),(1372,873799495061913738),(1373,136905372745894),(1374,68917073748277462763585693),(1375,68917073748281311054282909),(1376,864787345521631296),(1377,44131105699797613446176793),(1378,16107962497),(1379,7084337934513203847201),(1380,873797845257437327),(1381,8892204438074592379026),(1382,85770296508509),(1383,1026919682832425128),(1384,819751349247926335),(1385,972895728824606855),(1386,9150404784419448447030),(1387,12282388627),(1388,101716571013289),(1389,7084252339176946802713),(1390,96218878623886),(1391,8855401009271242760281),(1392,4612208489316584267835),(1393,114363102503087),(1394,15369683150),(1395,118209782194321),(1396,123709555376284),(1398,118209782104209),(1399,75264192533107112520720444),(1400,53199082445646305766228104),(1401,4464630029828476837910),(1402,74957643977119360767696918),(1403,14832705692),(1404,15101141148),(1405,136902151110825),(1406,96768768458887),(1407,8412728724089973784721),(1408,96768768532615),(1409,4722875446807511826479),(1410,136905372827824),(1411,38690090857708407696777278),(1412,864774697848881185),(1413,9187577554575019221164),(1414,1121520015293997209),(1415,37887480772766443021092091777892057224),(1416,1085497817962283202),(1417,1117015863091470423),(1418,8855378519866314449039),(1419,1117024664621293736),(1420,136902151102633),(1421,116010759012502),(1422,8657977441),(1423,1117015867252736089),(1424,436884901942657053),(1425,136905372598445),(1426,101167352135855),(1427,1080981022584717456),(1428,1013428676367556761),(1429,7896134288640320413774),(1430,9150548930944343851070),(1431,932341339932147846),(1432,1008889887065841751),(1433,8855450582408893153424),(1434,562985691509030944),(1435,12282183833),(1436,517963990832963606),(1437,10268844167),(1439,563016481593212990),(1440,4612208489314839396381),(1441,563013731606028348),(1442,4722929486155488034848),(1444,4612231017210392879133),(1445,4722803382617142657056),(1446,106114617524393),(1447,136904768422068),(1448,851277098341736590),(1449,8855270357049803235376),(1450,972892429752672403),(1451,118209849516207),(1452,1121521114201645228),(1453,10201063448),(1454,136904298914000),(1455,4612231017210325721117),(1457,810742502202212376),(1458,1026919682631098536),(1459,927840490828922958),(1460,1425454),(1461,12214329391),(1462,9187564040474582171816),(1463,113809789468817),(1464,4243188036150669549590),(1465,4243188036150669795353),(1466,4612231018861271253048),(1467,545000433480638526),(1468,1008905284121591904),(1469,47153494062834282639663137),(1470,702645114417979425),(1471,66498447197157976588845200),(1472,517946396499173414),(1473,810742502202146832),(1475,98967590600818),(1476,9150598488137800417432),(1477,1085495067438088337),(1478,1022423230030520473),(1479,32989308665882),(1480,136903694753961),(1482,1121520015294005401),(1483,684626314707550241),(1484,16711983320),(1485,9150548929847785488503),(1486,8855301948225745174700),(1487,106115489980561),(1488,995412625906122888),(1489,106115489964177),(1490,4612122903329330561041),(1491,136347495702621),(1492,6715177846115918069792),(1494,136905372573841),(1495,10537345171),(1497,680106771759169623),(1498,833228057832972320),(1499,11745312913),(1500,932341891634380939),(1501,1017931177355690127),(1502,75264524628598619060584605),(1503,10537279627),(1504,797205857883873312),(1505,1121530462734844057),(1506,4722659249284775673885),(1507,562985691509096480),(1508,1085497267669303441),(1509,15369420974),(1510,123709555335313),(1511,68917073725759463754014865),(1512,8412728726287990104209),(1514,7600747692134249873486),(1515,113811266068615),(1516,8412728728487013326993),(1517,4612230989720387510304),(1518,544755279439176704206725947536),(1519,4612194960923368480800),(1520,7748497284557959864409),(1521,963885233048445062),(1522,932341341543014539),(1523,833234654902837280),(1526,136905372442797),(1527,932341341542989959),(1528,1008919573678522415),(1529,7711315545692282683439),(1530,7084234324780115484736),(1531,6752206471942394576920),(1533,136905372663992),(1534,8560307163784455504039),(1535,131955220668463),(1536,75264524628591471295570114),(1537,1116971880411979792),(1538,8265136755452319170704),(1539,927827290380263451),(1540,106664977424522),(1541,1900739),(1542,4612231007314721300512),(1543,136353267245134),(1544,13087719598),(1545,977344347165614102),(1546,702640713217089569),(1548,1121515067156136117),(1550,810742502202245148),(1551,4722659249833994739744),(1552,132504104575133),(1553,1080962878159519873),(1554,8265069192108703334433),(1555,4353949569234779168818),(1556,74957828543627195104747552),(1557,1026919682966642856),(1559,8855446047466539458593),(1560,968374536943911051),(1561,1080963428250927248),(1562,436899197540057120),(1563,562982391833141274),(1564,72846193301955953345216706),(1565,9150512885652569923662),(1566,1116976276981882938),(1567,13892821131),(1569,1121523863517585558),(1570,1116978477548707933),(1571,8264848490437457002592),(1572,963853891463290969),(1573,614090803336724210853124178064),(1575,136902151053457),(1576,7600761203479598972961),(1577,684626314707836961),(1578,927820695726727249),(1579,1117024663345487984),(1580,8855139800492855271457),(1581,103916198355110),(1582,6789212565475876470904),(1584,963853889651286074),(1585,4612194978517702271008),(1586,47153494035810483368894497),(1587,118761685901462),(1588,864776900026572833),(1589,47153494035810481221148689),(1590,5755947167478972907578),(1591,12282110087),(1592,963870386017124486),(1593,10537320587),(1594,936862535571259531),(1595,85771706024074),(1596,13893034119),(1597,136904567431383),(1598,13960339651),(1599,14497276099),(1600,74960559017599351705911430),(1601,9187559527530716823696),(1602,9150454355355390673048),(1603,16175112400),(1604,453138950417657039242930913312),(1605,648567828726947869),(1606,1080980472493310064),(1607,74962256118054132984660102),(1608,4243142982560129671193),(1609,4464630027627574779929),(1610,864776896872398881),(1611,72543149938062538383540252),(1612,123709488234649),(1613,5792962266562240233496),(1615,16644489335),(1616,8412728729038178762909),(1621,562999986166915101),(1622,68727127941213),(1623,75264044855604722401665196),(1624,9187559518733214253185),(1631,4722929495501739524128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc35c894b0f91 0x239647282b89467 0x1ffa51ec42508fd 0x1b41154ab19562) (w 0x2f32036c04903ea 0x9ac33a4aeb9452 0x5cc1134b3d8d16 0x148445d422782ea)) (q (w 0x297e1078a5e968f 0x11c25b0c25110b5 0x10ac5fd4b858802 0x9a413585e70e22) (w 0xb3435d870104c6 0x1c2c3f887109727 0xb3a3f8c55d0ab6 0x87c5c348039006))) (q (q (w 0x12c1b44bab8432 0xda65f983748097 0x78a5d8c3fb067d 0x8243154bd38e36) (w 0x2fae20185a297d3 0x155c5f9c51f04a1 0x7ec4cb89a897f3 0xb0616087489353)) (q (w 0x1bd260bc2b90aae 0x105429b4c1b95be 0x1f6c32886f4985b 0x1f6e27186f48ca3) (w 0x15e00180570f1d 0x1b2436b84e517f1 0x31361098a649883 0x19fa62fc21105b9)))) (q (q (q (w 0x25a6343868d12d2 0x149413e8aa70239 0x1b2c3538304823b 0x1a9a64ec3a50732) (w 0x2e641264ca398fa 0x32963d0894a849b 0x19fa653c9390d71 0x111c3444ca98056)) (q (w 0xa8c2db868b0d1a 0x1d24142802b05b2 0x126444180f9057e 0x1342f9897303ea) (w 0x9c5438a7d06e2 0x9243ba814d015e 0x22454482bf0e92 0xac3428ca9116e))) (q (q (w 0xd04549878a9953 0x943c54a938056 0xac3ba814d009e 0xac45ee4cb38112) (w 0xcf43ba8123149a 0x81465981f500a2 0x844044868512e6 0x14601582bf0e92)) (q (w 0x238604488e10ee9 0x10f433f405180a2 0x1442208775022e 0x7ca028c02b066a) (w 0x238404480511526 0x25b4015867b1952 0xb0c023878a80a3 0x53413e899f0056))))) (q (q (q (q (w 0x22d2161c54b0036 0x10cc2db8c330932 0x48402787910f5e 0x115c16e867b0f16) (w 0x267c16180f10d02 0x152c00d827d0056 0x19ec3db878a8587 0xb0c01580f101d6)) (q (w 0x152c05d82c30292 0x1443d442c38582 0xb0e31e82c300a3 0x224544864f0c91) (w 0x144044814d0c7b 0x146015867b0586 0x1ebc22b42c38aae 0x22d662d84568c9f))) (q (q (w 0x6c4b6c27d032a 0xba417583769527 0xddc1a4837497bb 0x28dc0e984569867) (w 0x6c13e88110342 0x6c13e82dd004a 0x6c13e84d49953 0x12641b44cb382f6)) (q (w 0x23042db81f7094e 0x11321b4c01b08ae 0xda437a839915d6 0x9f44088ca91966) (w 0xda601f80bb0036 0x2bae13e819109a9 0x7b416e81d3146d 0xda403c8aea9953)))) (q (q (q (w 0x9f445a43698036 0xda61b4801b116b 0x684575c1d318b9 0x115c11c852505ba) (w 0x6c13e825d04be 0x25d43f6425f86d2 0x8e457543698732 0x149422b82dd03da)) (q (w 0x2a4c49b4aeb84fa 0x2fe436249378036 0x2d9c1238987082a 0x115c16e81ed03a6) (w 0x97c5ff86c9126e 0x9f4549803f0176 0x1b3212fc0510036 0x12641b4433b8676))) (q (q (w 0x2f3465484250b6e 0x974012881108ae 0xcec562858704fa 0x97c3e48aeb04be) (w 0x1ae43d08a3286d3 0x15743618ca4884b 0x1e4420f833b084a 0x5ec12f8ac51722)) (q (w 0x97c3e4827902fa 0x97e3e4825e84f3 0x97c13e896d09a9 0x317212fc36904f2) (w 0x9f42c3864f11ca 0x1ebc16c42798a4a 0x156c31c433b84e6 0x86419d8369931a)))))) (q (q (q (q (q (w 0x328c3b4847d03c6 0x97c13c82b7072e 0xb7410c8c5c83c7 0x149413e85870676) (w 0x78e12f81e30036 0x8f613e823d0671 0x20441c789ab0261 0xce428a80eb04fa)) (q (w 0x8f412e8025194e 0x28da11ec27d09d2 0x9e612e802517da 0xb5c13c8bed18b9) (w 0x9e613e88110a4a 0x204413c82191425 0x13ea11ec23d04fa 0x11743f683570932))) (q (q (w 0x8451b89cf15f2 0x1da44ba847d1452 0xadc10c8397190e 0xdba13cc23d0036) (w 0xc942808499098a 0x6c15b839704f2 0x78e12f81e3047a 0x6a11ec7f10e25)) (q (w 0x1e040f14279856e 0x156c36841e384be 0x2d9a212c01b05af 0x115c16e84330432) (w 0x1b4c212827d0f02 0xb720f1c1e304be 0x11bc42c425f8426 0x109600185af02be)))) (q (q (q (w 0x15222c3c4010ac9 0xbfc4ab45498a42 0x1b1620687868c9f 0x32723c3c3931479) (w 0x9d448047f1873e 0x24de5fb846e9203 0xdc24abc56b12cd 0x32c415c4371801e)) (q (w 0x6f60de855492cf 0x1fd22a1c4e10a85 0x29945e945559272 0x15e0bc80568feb) (w 0x108a4b6cb99140d 0x31fc39644239272 0x28ce28f8556940f 0x1f724afcc0b12bd))) (q (q (w 0x146c5bb47dd830a 0x218e0158862946f 0x1c921f3c51f07cd 0x83c250456b8ad6) (w 0x1c962ad883a8943 0x2a3a016c56d0059 0xae408d483b82f2 0x73601581cc8237)) (q (w 0x3222394c02b0e51 0x5440174a3d8056 0xe6403c8372805f 0x2a4e24b84ce951f) (w 0x2bae16482b9059d 0x27924b3c9670f91 0x24e418b49e58ab6 0x20ee103883a862f))))) (q (q (q (q (w 0xf7a08dc7490235 0x1ef401f43df895e 0x1c744dc837296ef 0x26e608c86008e3b) (w 0xb6c139821906d1 0x1bc2139c7c905b2 0x170a5e9c6ef0ab6 0xda25fbc5c50ab6)) (q (w 0x102405088c103b2 0x1f240f683a90446 0x1a45fb41ed84f2 0x19c0f681e31026) (w 0x73c4d1803e98bb 0x31745fb827300d2 0x7b42a581e30f02 0xb6a139c7c900ce))) (q (q (w 0x6a4d1c20510ce 0x1ac032427384e6 0x192c0f6813506b2 0xea43c081b90036) (w 0xb7413d840904f2 0x76c52d41358446 0x9ec09a81ed83b2 0xea4111840905ba)) (q (w 0x76c280413584f2 0x1a32325c21905b6 0x1b8252dc68b0ab6 0x133c24a83f10b42) (w 0x182408c843d066a 0xfc42d086e298bb 0x10f419a84cf092a 0x8f462e855b0e96)))) (q (q (q (w 0x110452d8bd3039e 0x117423b860f0796 0x3084325801b073a 0x86416d81db04f2) (w 0x17ac017860a88ef 0x182231bc6370e0e 0x18cc38185e9005e 0xb8c19b86370ab6)) (q (w 0x1d2c2ad8608805f 0x78a19bcbd30232 0x192c1bc827306c6 0xba1b1c01b0a8e) (w 0xf1c11e892d138a 0x17a436288cf0dc2 0x156c35f86330e06 0x9ec13181c70302))) (q (q (w 0x192c1ce817f0f22 0x11ec1fd813517ee 0xd8c610827908ee 0x18de0f1801b17a6) (w 0xbc06988a913e1 0x133c1e3860f092e 0xcd431b86c3119e 0x11dc23d83fb06c6)) (q (w 0x78c00d8bf717a6 0x98c0e38181026a 0x30840bf879104f6 0x86416d81db039e) (w 0x29a2017c2790c96 0xda4460833b03ee 0x1e04139801b0a96 0x78c017881309ca))))))) (q (q (q (q (q (q (w 0x4d627088ba805f 0x6e01787c90035 0x1ee419d8a69007d 0x115c16e879103ee) (w 0x6c13e8525154e 0xbe092854b0a8e 0x129208ec11d0035 0xd644eb41c78996)) (q (w 0x23d40d28273813e 0x654197841f09aa 0x91c2db89870a5e 0x1e4429d817b0676) (w 0xb7447286fb0d86 0x9f42928aa708ae 0x19c2ae85690036 0x16fa017c125005e))) (q (q (w 0x151c0f2427980d2 0x19c139427b8a96 0xfc26a88f504f6 0x654012841f035e) (w 0x61c12e89870a5e 0x5ec19d8239048e 0x7dc56287910a76 0x1ae422b82dd11ca)) (q (w 0x14945538125005e 0xbe2a5801b04fa 0x6be305855d0c09 0x23940d0811d139e) (w 0xbc00d827d05ba 0x6bc4e78a2a8473 0x6c13e8239005e 0x302447a861c805f)))) (q (q (q (w 0x19c5fc86ab0296 0x14ec0178525154e 0x105419781e30fd6 0xcec0ca84d5083e) (w 0x47412389870b6e 0x115c13e82dd03a6 0x1fac5b481e50036 0xcec0c385b7032a)) (q (w 0x7dc22b81d3023a 0x78c00d827d05ba 0x225c1ac88c2835f 0x19e44eb8c0911ea) (w 0x14ec2928aa70056 0x261c20f85b7065e 0xb740e9811d048e 0x6bc00d845704fa))) (q (q (w 0x47419d819509aa 0x115c13e82dd03a6 0x9f416e85730036 0x129c0ce41af8036) (w 0x71e0e384ec833b 0x8e62dd87171559 0x1acc00d827d1571 0x6bc01786450176)) (q (w 0x1b5c5f9887a84e7 0x310c340849907f2 0x1bd40f184e504ae 0xbc32280bb0df6) (w 0x6c13e8959035e 0x9cc0cc8629134a 0x6c13e86450176 0x71a0ccc1af005e))))) (q (q (q (q (w 0x2a0c40480b1004e 0x6c13e8195164a 0x22ec34041998332 0x95e45a801a838f) (w 0x78c27281870471 0x2ec340802b0dea 0xbc12b81950c8a 0x2bb46204239835e)) (q (w 0x664005802b06ba 0xbc05d86810472 0x6bc12b81950c8a 0x10cc08e402f83c6) (w 0x115c46e82dd03a6 0x6e017801b04fa 0x1772017c93907bd 0x11cc2018c490886))) (q (q (w 0x1a0205dc3dd08ea 0x654252411d9612 0x1744137868a8333 0x6860d08954835f) (w 0x78e22189ed0d25 0x1b4a11ccb3d0cb1 0xfec2ce42578886 0x17cc157868c84e7)) (q (w 0x95c363427b9002 0x9f61078be884af 0x2c40e1808103e9 0x2a0c592819501ba) (w 0x1f1453e86188103 0x2f3206ec35d1052 0x2be41cc8a8f0ef2 0xcbe0af8474855f)))) (q (q (q (w 0x22bc30c80250611 0x2240a688e1116e 0x1a7c2a4893e8613 0x186426c8675030e) (w 0x18f432d8309004e 0x2240a680d311c2 0x1e1c0e584788613 0xe5c3278555143e)) (q (w 0x109406e41cb895e 0x1a642d781590bea 0x143c11687b081bb 0x206c1e0433b8906) (w 0xf7e566871286c7 0x169a212c42b1419 0x30a219c3d10e36 0x16ea203c4070036))) (q (q (w 0x31a4300869902ae 0x38400b814c88af 0x1b60e1806c88ef 0x13564a583a51351) (w 0x265c3c28893179d 0x14be117894089db 0xf2c3d08c750f25 0x282229dc3151112)) (q (w 0x140a2a4c4af0866 0xa0c5e14555907e 0x17ec15286928ad3 0xaae10f82aa8ae7) (w 0x169e2ee82690d2d 0x1ff230ec893137d 0x18de271803f062a 0x19165828353122d)))))) (q (q (q (q (q (w 0x14f2355c2ff1801 0x56c2e9453d8abe 0x180236bc5c70bbe 0x7ec23e46e182a6) (w 0x294c06d8a408dc7 0x1c1e53f8bb71342 0x186238bc4e5167d 0x29223bcc149023e)) (q (w 0x254418a87818682 0x144c117850c8f0f 0x159e20085668f27 0x4f23dcc08315f9) (w 0x2c02a80cf048a 0x4f61c0832e819f 0xcbe00d8c790c31 0xf823e2c3c9021d))) (q (q (w 0x1eac15a47eb8802 0x1bd45ef86fa9003 0x144ef48138d02 0x206c26689489037) (w 0x21e043819317de 0x1f120c9c01f1059 0x231c23f47c5879e 0x139460b482d9732)) (q (w 0x138c0ca803e907f 0x231e0b08936916b 0x2a0a47ac51912f1 0x49c305493781d2) (w 0x127c0d8848a9293 0x13843c385fa8917 0x3c42c749558bf2 0x138c59f497981d6)))) (q (q (q (w 0x39e073881a930f 0x7ba40dc8f50c11 0x21c2658955145a 0x138c2f788b50c6e) (w 0x13842fd84e912b6 0x17c441785f2810f 0x14644ad8483010e 0x13a427085fb0c12)) (q (w 0x17f43c985fe810f 0x8b431e87b08c6f 0x138c2f785130a1a 0x17c42ff84e10bf6) (w 0x21c2fe85f30c6e 0x21e30485131036 0xa7623e829d08f5 0x9422f7c0790e5d))) (q (q (w 0x47c2c845fd8a42 0x57c00a46378242 0x206e07680f308b6 0x20be50987d71575) (w 0x14e245acc330609 0x220231ac4bb0c6a 0x17b40a648f581da 0x22d22f6c077177e)) (q (w 0x15a45ac3151552 0xacc008405780d6 0x27d44d942b38562 0xec5ab4955832a) (w 0x1ec411b8c2a932f 0x8c013866303e6 0x265c4d9894f1562 0x6540cc8761091e))))) (q (q (q (q (w 0x253e3a7805106ba 0x154420383bb0675 0x6544cb84d91216 0x2a4439a894f0e9e) (w 0x15ec041878a8677 0x3c4508474f8296 0xcec00d84889217 0x152c0aa85268913)) (q (w 0x16b40ac8470929f 0x1214244854b18be 0xac221894f0ba2 0x30643c849978676) (w 0x265c1fd882305b2 0xac4a785d1090a 0x494221846b0676 0xa8c254494f87ba))) (q (q (w 0x1a2c289803b05b2 0x1d5a254c02b0d12 0x16b429b815907f6 0x84c10882470d0e) (w 0x12a416e82d90f22 0x494244833b0056 0x6c4a780c30076 0x92c59c44a98676)) (q (w 0x1a2c41185130a5a 0x30c23585510a96 0xac19d801b0cb2 0x28d43d687968497) (w 0xac344824b107a 0xac2f9833b0912 0x3cc4cc424b8952 0x1d3c5688121029a)))) (q (q (q (w 0x12a412585f30d06 0x122419d801b0056 0x244401d8ab48497 0x1a2a254c01b05b2) (w 0x6c07c84470eca 0x48457c80370be6 0xa8c10881c310d2 0x25cc0a684a9048a)) (q (w 0x52c471878b06e2 0xac12586850d02 0x1a2a223c4890676 0x91c2238127185a) (w 0x25cc25482a3106a 0x1e2c090837113b6 0x268c471814d0d0a 0xac34086890296))) (q (q (w 0x111e19d84890496 0x30c41e8af50ba1 0x2a5c2c1811314a6 0x6c34484471602) (w 0x534069814b0d0a 0x111e19d802b0912 0x121406188530ba1 0x6c34486590076)) (q (w 0x31b2242c33b0056 0xb6410582a30566 0x1a14345848505ba 0x111c00d8ad10d12) (w 0xace19d84890056 0xb64123819d0a69 0x8143438797050e 0x16b40fb82130416)))))))) (q (q (q (q (q (q (q (w 0xd0c267419d80ee 0xd0e298849711b2 0x2fb41a18c131149 0x76c0df80d703de) (w 0xec65785d10186 0x67416e82db140a 0x1dc03e86890566 0x1a1432c8681088e)) (q (w 0xd742a5802b0496 0x122419d801b00a2 0x125458884ce8077 0x21243f685090866) (w 0xe5c4ba847d0ed2 0x21b4225836e833b 0x672125c4b1061e 0x1da423e8a29063e))) (q (q (w 0xace35d8701072e 0x22845df86830b09 0xcee398870a863f 0xd0e0cb808303e9) (w 0xdbe041807d0b09 0x872223c735120d 0x1fda225c65309c6 0x10a45944485895a)) (q (w 0x2c7411e86f68913 0x12a608b814a847b 0x192c43082b31379 0x1c2c36783970ed2) (w 0x6c35d84e309ca 0x94411e85570ca6 0x44c1e942b38e6a 0x2d821e9c0d30292)))) (q (q (q (w 0x145458544ad8e6a 0x2c1426b82191756 0x28d42578b6d097e 0x135e00d86bb0e02) (w 0x1c2c26b8b850e21 0x1c4c221821d09c6 0x1bdc11e86ed0ca6 0xace367808f0566)) (q (w 0x23d226bc085152d 0x1fc53c85850792 0x2a8426488831872 0x138c385831509ae) (w 0x1b3c15986df043a 0x6c32986bb0e02 0x8f4329885b047a 0x194a159c73504a2))) (q (q (w 0x138c43d44ad895a 0xacc15c844a8a63 0x14d622187128897 0x12b615982b90959) (w 0x1b7a2a8c2b30451 0x11ac1fd8b31140e 0x12b4367839b08e2 0x9443ac870b0a6a)) (q (w 0x58415c86530e6a 0x1bb4159869f0bce 0x2fec4258224895b 0x1c4448b8b230672) (w 0xacc34f826304de 0xae41bc871f044b 0xacc34f85e702c2 0x112c38584ad0b82))))) (q (q (q (q (w 0x58415c8a270ca6 0x112e159869f0bce 0x17040ae82b909dd 0x894159869f0bce) (w 0x112c37b85e7072e 0x1c2c2718228844b 0x21d41598653044a 0x194c15c873504a2)) (q (w 0x1cd416842258566 0xacc34f808f0572 0x12b64de87688453 0x1aec277c7a508f9) (w 0x8a40fb844b0dee 0x89422586f70752 0x8a44d8870a8453 0xacc34f808f0ca6))) (q (q (w 0x193454788748453 0x19bc4748c6f0b0a 0x894114826304d2 0xae4329873504a2) (w 0x1a7c2f3844b0dee 0x267413042258566 0x89459d8bbf0453 0x1a7c1538688844b)) (q (w 0xb3e16782618566 0x1b3c1cd85c103fa 0x1cd427184e50e16 0x1a7c04782b90ca6) (w 0x112e2a887130566 0x1a7c0478735059d 0x1702167c2b30572 0x194c39a82250366)))) (q (q (q (w 0xacc34f808f0572 0xcd41b941b384c2 0x13943678cab00f2 0x7f42e086890aae) (w 0x6cc30386ed059e 0xae4329873504a2 0x1c4c22582b30d3e 0x294c4c182288367)) (q (w 0x85438542258366 0x1c442b182c68453 0xace266837684c3 0x7d400f802704c2) (w 0x1612167c1b3003e 0xb3e0d982cf09b2 0xdbc13083411105 0xb3c012858501f2))) (q (q (w 0x2cd434f42cf8366 0x87611e821c8897 0x6cc39a859710e5 0x154608c86ec8a6b) (w 0x72401e805302c9 0xf6094829f087a 0x6ca029c2cf0299 0x28a423f41298112)) (q (w 0x7ec1c9808902cb 0x90413080bf16fe 0x82c3858b87050e 0x2e7c30382050426) (w 0xa8c15682db05b2 0x6cc35d8701053e 0xb3e1cb83228393 0x724191c8ed0d3d)))))) (q (q (q (q (q (w 0xb6c109833a8393 0x23b434f829f0546 0x6cc39a82510d9e 0x8f465f4251847a) (w 0x84c2b7870b0716 0xb240e486f70366 0x94609482508677 0x1eb421ec8c1170d)) (q (w 0x6cc12881f3031e 0x30dc30342518676 0x946389832304a2 0x7260da81c90d11) (w 0xc8e59184af12bd 0x894598831f0dbd 0x23c5e38688863f 0x8a22c1c26b0677))) (q (q (w 0xd740d98c5506fe 0x75c27b88188453 0x22dc448849b099e 0xcd422286ec8b2f) (w 0x6cc04481f50b2e 0x84c590869e888b 0x111436784e10e16 0x11160fb84470366)) (q (w 0x14a2e0c08f1191 0x25cc41e870b018a 0x1a7c00d82130422 0x6cc38080890b82) (w 0x1114303822503ee 0x11160478251036a 0x1c2c10988c90d3d 0x11142e0c6cf09c2)))) (q (q (q (w 0x7dc223808f0366 0x45c3ba81b2888b 0x11d2325c689088a 0x2cc432586cf0452) (w 0x23c06d80ed0dbe 0x1702114cb1d08d6 0x23c0d982290f9e 0x111408b81f7088e)) (q (w 0xdbc0a542298d12 0x1a2422281170452 0x2f5c2c242298366 0x6cc3de81c3023e) (w 0x111611481b30eea 0x181c2c2c55104a1 0x6d40478689088a 0x111611481b30f7a))) (q (q (w 0x12bc3888a430dd9 0x31522e0c713011e 0x23c2388473063e 0x11146568b1d08d6) (w 0x130c250431f8e26 0x1c4c15385348c97 0x2c74047801b0d3e 0x9a45e245358452)) (q (w 0x181c2f38b1d011e 0x14d629a866f063e 0x7bc2c2c1b50b09 0x181c114808f0366) (w 0x183c21e431f863e 0x1a7c18f818f0b82 0x179c11481b30a6a 0x111c36784e10e16))))) (q (q (q (q (w 0x2a2a18fc689088a 0x6cc1148371133a 0xf7c239443d863e 0x267453f843d18aa) (w 0x2c7404781b306e2 0x10f618f82250452 0x6cc0f887c306dd 0x181c114808f0b0a)) (q (w 0x10f4344831f044a 0x6d41288688844b 0x8a604781b303e2 0x9bc33789370bcd) (w 0x94613181b304d6 0x944388841517f5 0xb4411286f704c6 0x1cd410982b90d3e))) (q (q (w 0x7dc36f808f0366 0x7dc047844a84a3 0x18740fd8b7e863f 0xac416c8241017e) (w 0xc7c102820b170e 0x6cc35d870109da 0x2fe36f82250dee 0xeb429d88a312a1)) (q (w 0xdbe449878508f6 0xdbc16383150b3d 0x1bdc35d87010422 0x1c2c36f81b3044a) (w 0x2fc57c831f04a2 0x8f438982250dee 0x221c36f40bf8d12 0x89437b87010d76)))) (q (q (q (w 0x133c268872484a3 0x8a40f7804b0936 0x464156847f0392 0xf2c30383f10d12) (w 0x26fc182871103f6 0x18bc3fa8a090dda 0x1bdc35d870104a2 0x2fc36f81b3044a)) (q (w 0x1e1c36742518e26 0x94438586bb09c2 0x6cc05f86df15a6 0x944080870a817f) (w 0x1e8430640bf817e 0x13843678101862a 0x2fc449840d043a 0x1c0436f82510e16))) (q (q (w 0x2fe11286f70d76 0x87636787a115c5 0x1c0410e823d0199 0x1bdc17f81b30d76) (w 0x98c19d40cd844a 0xca418283d70a6e 0x1c0444b847b08fe 0x1c4c11286f70d76)) (q (w 0x9460258a92843b 0x8140df89a303de 0x28943ca8287170e 0x2e4423d847f12da) (w 0x1c0444b821d0d3e 0x6cc11286f70d76 0x2c5210ec70b019a 0x11fc5c387ad15f2))))))) (q (q (q (q (q (q (w 0x89437b81b31182 0x2b64265848a858f 0xdac1d6431f8346 0x7a410885810946) (w 0x2c5c38580cd058e 0x1bdc23f81b3063e 0x1c2a0f4c21d044a 0x238402942c784c2)) (q (w 0x7a44d1899b058e 0x6c10e870b0366 0x7a6044826080a7 0x2c9c163c35d0079) (w 0xac43038ae90232 0x81410582a3170e 0xb7416c8c5f0ade 0x11ec23f844100a6))) (q (q (w 0x1a240d9808f03ba 0x14e11286f70592 0x2be408c82c71895 0x2e1c158860707be) (w 0x15bc102820b0546 0x77416e82d918be 0x2464164808f0366 0x89437b86bb0e02)) (q (w 0xf7c156803c858f 0x23c0d981dd0c0e 0x59201ec35d0e26 0xf45bf871b0252) (w 0x89437b86bb0e02 0x9042b7821104c2 0x2b645c388c1047e 0xb2438981b30392)))) (q (q (q (w 0xf7434482c71042 0x14c48c821d017e 0x1aec38580cd0e02 0xf600d82250dee) (w 0x6cc01e81e90951 0xf6376821d0e16 0x23c39a86bb0ad5 0x14c2c1866e80a7)) (q (w 0x1c4c01e869f054e 0x1c2c10e87110d12 0x6b453a85e6807b 0x1aec380866f00f6) (w 0x89437b808f0e6a 0x1a7c15c82a3007a 0x6b45f6889a80a7 0x316c3d7807b056a))) (q (q (w 0x1aec3808053032a 0x89437b803d0366 0x1c84192864a80a7 0x2e1c16e8ad90966) (w 0x2fc1ee8c210562 0x14c10982250dee 0x1ee15d803d0366 0x1402025c04b099d)) (q (w 0x219c0f784fd04a2 0x230403d81bf09ba 0xf40d980530426 0xe5c44784ce80a7) (w 0x13f42808497073a 0x1ec26d8b9280f7 0x7bc0f881950cde 0xab411e808f0e6a))))) (q (q (q (q (w 0x1a7c30386890e26 0x89437b803d05b6 0x72205fc1b300a6 0x1bdc38980bf0aa2) (w 0x2fe3038689044a 0x84c15c88030d3d 0x6cc39a80bf03ee 0x112a05fc03d011e)) (q (w 0x1e0a066c1f70426 0x1ec0f741298fea 0x45c0df84dd0452 0xf541d4813b16fe) (w 0x272423e847b05fe 0x6cc35d87010252 0x14c11286f7007a 0x6cc38980cd017e))) (q (q (w 0xf601e8689011e 0x1ec4075801b1359 0x70c34884bc80a7 0x14e00d87b100a6) (w 0xc8427f85430d39 0x1dc183831d0b5e 0x130c0f987fd00ce 0x6840d88ad90d26)) (q (w 0x2d414c87cf0cc6 0x2c455c8c81046e 0x1a4429289f509b2 0x3ec00d8053032a) (w 0x4d40448692811f 0x2b740f7827d0d3a 0x28ac1408ab7037e 0x65434d82b90462)))) (q (q (q (w 0x1a843ea80530cea 0x1a4a05fc01b011e 0x1a74036832f026a 0x8cc0bd817f0ebe) (w 0xae404786a1017e 0x1f540298675032a 0x309c34b408f8036 0x9f4141848b0906)) (q (w 0x65434d82311456 0x18fc01e8053045a 0x120c4e340bf8036 0x1d7c4d986a10d46) (w 0x5fc13a806d0102 0x247405f823302da 0x14c11681950d22 0x39c3ea803d0d2a))) (q (q (w 0x6c31f808f0ba6 0x8dc13f8ace8103 0x174c040887303de 0x14c0ca869b011e) (w 0x2b22040c01b0c7e 0x1a6c348862b0462 0x8ca047c01b00a6 0x23c0bf82070ee6)) (q (w 0x23e48e80530ffe 0x30ac11880f713e1 0x1a6c48e808f0386 0x23e02981950036) (w 0x8dc0df89850c55 0x204047887303de 0x18fc0ca869b00a6 0x20627180538036)))))) (q (q (q (q (q (w 0x23e2ec84e10bc9 0x175c44981010bb1 0x14a205fc40d0bc6 0x14642f585130ab6) (w 0x10542f483fb007a 0x175c449864f094e 0x2cfc01e40cd8bc6 0x138420a85e901ef)) (q (w 0x17ac05f80cd0bca 0x33623d80bf96b6 0x279a080c3970e59 0x4d623c83f10796) (w 0x17320d0c4d113c9 0x1d142e9821310b6 0x6ce28c855b0076 0x17a40d981a10a01))) (q (q (w 0x171c2ee803d1412 0x110409a831303f6 0x17642f585e308f2 0x4062eb80bf0202) (w 0x171c09382ad0ba1 0x17a4443844108a2 0x4042f185d7119e 0x11ea080c5eb007a)) (q (w 0x2fc2f181011412 0x4d629085568203 0x6862d188550b8d 0x138401f87870bb1) (w 0xf20d9c5d709c6 0x171c15281c9904a 0x173c0a581170242 0x6820f4c5d10ba6)))) (q (q (q (w 0x7a43aa8aed0242 0x2c2e885d30572 0x27ea0d0c1010bca 0x4d401e41e981ea) (w 0xe0c0f481358b9e 0x1fc02385a30bb2 0xc0d981a100d6 0x2d6c08085e5017e)) (q (w 0x116c0a440038572 0x2dc1fa41a18006 0x116c0a641e98b96 0x1d8c0f4421d8006) (w 0xc22d81a1043a 0x29cc2e74003817e 0x250c500831b076a 0x68627181b3007e))) (q (q (w 0x6ce1a8889f0759 0x171c2ee852f0bd5 0xf406681b309da 0x6c2e785d70bc6) (w 0x11fc08085d10006 0x2fc23f40cd817e 0x7a42a7847a83d3 0x2fc2eb85e3019a)) (q (w 0xf40d088ba819b 0x158c2e88b5b017e 0x17a428e81010bca 0xc00d85cf019a) (w 0x40610a8b8a819b 0x1d42e5811f13a5 0x17942ec839b00de 0x1d62e684e309ca))))) (q (q (q (q (w 0x179427082b30bb1 0x94013821503ea 0x53405785cb1602 0x1d44c18bb700ee) (w 0x48408f816a80eb 0x7a608f85ca8343 0x2efc45086830b95 0x33e06784b4843b)) (q (w 0x89663788291935 0x173c10e898f0bb5 0x1d42b6822516b6 0x232c2ef82c90dae) (w 0x8962af85ea80eb 0x4d600d8b5b0269 0x138c2ec806f0bc9 0x8444da422989ca))) (q (q (w 0x13409a82290b9a 0x175c2e5806b0296 0x4d645085df044a 0x6c2e785fd1399) (w 0x17342ec84e5044a 0x17440a6807700f2 0x1d42e9813501da 0x35c33641358bbe)) (q (w 0x156c35f42258bca 0x5f41b442298d86 0xb5c36942318306 0x27845cc8548846f) (w 0x19cc2ae866c847b 0x1da2128c2b90036 0x157c31c426187f6 0x157435c429996f2)))) (q (q (q (w 0x156c2f442b38d86 0x2dcc37842b58bd6 0x199c2af8672858f 0x19c216bc2b90036) (w 0x17aa18fc6730ab6 0x6c18f43218aba 0x157c346431f8572 0xe5c25643258d02)) (q (w 0xdbe16d82b88677 0xba417588b90d4d 0xf562ae86ea8707 0x6c11280d70641) (w 0x31c2190c2510572 0x2ff424f43df8226 0x5f40c08c22887b 0x238c63b44458306))) (q (q (w 0x1a1c2ae868c888f 0xae400d8c108897 0x2f2c154447983ba 0x77415c801b095e) (w 0x12c3c742a988f2 0xfc40e781d9092a 0x228c10b83cb05b6 0xca44b381b3060a)) (q (w 0x28944b687950a9e 0x11ec46c847f1722 0x12e22282b9082a 0x151423d88ad1449) (w 0x94411782b90a96 0xf5437843f1807a 0xf5440783f087ab 0x112c02580c30642))))))))) (q (q (q (q (q (q (q (q (w 0xae400d803d0552 0xa5c472404b88f2 0xae400d82a986d2 0x1a416782368643) (w 0x88c5fb81e500ce 0x152c2a388c103ee 0x12c3e481830572 0x6741e9824e83cb)) (q (w 0x296c01e81fb10c2 0x9b411481dd0312 0x5fc02582b5063e 0x3244061419d8306) (w 0x8a415c801b110e 0x2f22167c31f04da 0xb3a1e9c2b90446 0x61c0c18a5b033a))) (q (q (w 0xf4c025803d056a 0xad61d484ee833b 0xb3e27984f509dd 0x12fc15c801b13dd) (w 0x7740ce82cf859e 0x67602581e50452 0x12c11481dd059d 0x1b8c4a08608859f)) (q (w 0x8bc46084f917a6 0xc7c0c182290572 0x12c452d804b0e2a 0x128a1f8c04b007a) (w 0x61c2a38365060e 0xe5c11d823706f2 0xf4c0f283f109f6 0x1f240ce804b059e)))) (q (q (q (w 0xae400d82a90096 0x6c4193419d8096 0x1f2410f82dd0346 0x12e0ce82b90096) (w 0x67611487c9072a 0x264c15183370391 0xae452d831f1222 0xae439083690096)) (q (w 0x164c1b741e58f92 0xdec0fd8337007a 0x8a40ce81e50432 0x1f2415c8a5b063e) (w 0x7960c08230833b 0x2ca427b88c106d1 0x79448c82b90622 0x8de10f873e8463))) (q (q (w 0x67426d84dd0461 0x1f24025822903ca 0x640998110833b 0x26c1968037000a) (w 0x2ca423d847f0ff6 0xa3c21484eb140a 0x6615c804b033a 0x12e50c84b90609)) (q (w 0x26e359855f0d85 0xa64099c2190db1 0x26c4fe8a230096 0x12e24980190572) (w 0x1b9204dc8ab0de1 0xc9404d855f1156 0x144400c82d7007a 0xae400d804b0186))))) (q (q (q (q (w 0xa3414382988097 0x644fc809b8572 0x67600c82990572 0x8c617f817f0a2d) (w 0x8c40ce84bb1229 0x12e15c804b09b6 0x12c00c809b0671 0x2b12025c2b90266)) (q (w 0x6415b804b0032 0x12e59c80c28033 0x1f2204dc1b50535 0x152c00c803f04be) (w 0x31c09c41338572 0x32140b581a10252 0x24a456c801b0106 0x18c0f981e50452))) (q (q (w 0x1240bc873f0c9e 0x6c428183a90346 0x6401f82130266 0xadc3e482b90a96) (w 0x84c46083208093 0x152c00c803f0f92 0x5a2031c0490572 0x6f45d081ef01b6)) (q (w 0x18bc22e8333039e 0xad40d68a5306d2 0xdbc4608063072a 0x8a40f282130092) (w 0x6401f82b70f92 0x2814024c2b90a96 0x294c06a40638572 0x308c21484eb048a)))) (q (q (q (w 0x82c1028211158a 0xfc14780630426 0x12415c854b0032 0x91c29b804880c7) (w 0xf2063c2b905b2 0x35c1fd81299672 0x12456284150186 0xf5412882b90036)) (q (w 0x8146118967018e 0x6401f82130416 0x52a063c2b90a96 0x31c3f9413387be) (w 0x152c00c803f0426 0xfa063c0630572 0x4e62a5801903e2 0x152c12885451099))) (q (q (w 0x98c069819d83de 0x152c00c803f05ba 0x35c0ce41bd8572 0x52405b890d0186) (w 0x20c03e8175037a 0xb7413189670272 0x2b1415987f304a2 0x152c00c803f0036)) (q (w 0x31c03180490572 0xb6c5f68cae80c7 0x299402482b905ba 0xfc03180c7818e) (w 0x30aa031c54b0032 0xfc16e820b1832 0x12415c854b0032 0x18c0e78967088a)))))) (q (q (q (q (q (w 0x12415c8445090a 0x31c01f413980c6 0x4e4063c54b0032 0x6c15881328273) (w 0x4e456284290572 0xb7415c419d8092 0x259c0e7836e837b 0x31e03180c7037a)) (q (w 0x2d940f3819d05b1 0x8144b380630416 0x4e45628415088a 0xfc06382130092) (w 0x6615c854b0032 0xc0c22e4049965a 0x18e157844d0602 0x216a063c0190aad))) (q (q (w 0x1d42e941398032 0xee01d868c833b 0x2dfa0dec019131d 0x90411f814106aa) (w 0x79e153882483cb 0x2d1a105c20912f5 0x9e436642298032 0x94600c88ba8463)) (q (w 0x198433684630ccd 0x28644f0824c84f3 0x22ea126c3dd082a 0xb0a14cc01917fe) (w 0x21bc2b242a98032 0xad600c85528567 0xb2a15bc01905a1 0x6423a42b98032)))) (q (q (q (w 0xb2e00c84708587 0x14aa167c0190a59 0x6429f42d18032 0xc7e00c847285af) (w 0x1dfa166c0190599 0x644e143218032 0xc9e00c8946864b 0x2d2a199c0191209)) (q (w 0x6441843378032 0xdbe00c89cc86d3 0x2c1a1bdc0191605 0x641de43958032) (w 0xf4e00c8c1e877b 0x1ca21eac0190dcd 0x6451e43df8032 0x73600c81cc87e3))) (q (q (w 0x272a222c0191465 0x645e2444b8032 0x118e00c84d2889b 0x2ea238c01917f1) (w 0x640e340bb8032 0x11ce00c8554838f 0x1d6223ac0191689 0x6429344798032)) (q (w 0x6600c813c890b 0x1a1a09ec7191225 0x204c34c448b8e7a 0x1e408f8456895b) (w 0x1cba258c14d0292 0x84c01744b58112 0x1bd427081c6805f 0x12ee40b82ca838f))))) (q (q (q (q (w 0x1d2225ecb330785 0x148406342bf857e 0xb4628982d089a7 0x17d2275ca91018d) (w 0x52408f803d0a5e 0x166c33a86a30d2e 0x13cc560814c89e7 0x25042fa44f38b36)) (q (w 0x1f2c09084f58d2e 0x8bc43e8675045e 0x61c33a85fd0d46 0x2a4401e84f309b2) (w 0x13de1bc831e89e7 0x73227cc0030dad 0x163c5db837103ee 0x13e40a988f104d2))) (q (q (w 0x3cc07280ed08ce 0x31fc53686c4839b 0x18a42f682e905ea 0x9a40ae8161002a) (w 0x7344c1845b02de 0x73606980ed01e6 0x18a411581ad0b95 0x5d40b989b502ba)) (q (w 0x6841a28ac7090e 0x20c03e80770d06 0x2dc63583448457 0x23c4001841707ea) (w 0x1f4041822b08ae 0x1f340a4814d00ee 0x329c35f41cd839a 0xbbc353887f09c2)))) (q (q (q (w 0xdc443287ca8457 0x148415f82b703ee 0x2e042334487830e 0x121c0a6898301ca) (w 0x1f4459818700fa 0x13e664f80c6890f 0x13ae1648c3109d5 0x13aa24bc49709b1)) (q (w 0x39413485e509c2 0x121c13485d90f96 0x13ae3e580e50592 0x34c07288390ba1) (w 0x61c0a68521057e 0x1f4243849f04d2 0x13427542bf8592 0x94c0c381f5153e))) (q (q (w 0x1f415f822f095e 0x9a42ac85cb0ba2 0x39407680d30636 0x148407a87470592) (w 0x121c127878a857f 0x3b4069831b057e 0x98c16242bf8592 0xac01d867e858b)) (q (w 0x1be44d786088077 0xc6e0b080748593 0x31a243c8a1188d 0x16aa275c7a900e6) (w 0xd1c00c84ab1142 0x55416543478cce 0x106c1a385ce89fb 0x173a1a3c3fb0826))))))) (q (q (q (q (q (q (w 0xfec220841d09fa 0x13fe199867089fb 0x17c4039866709fa 0x1ea420a84fe89fb) (w 0x642d5451d80e6 0x173c1fc87bb14aa 0x12ac1998671083a 0xd6428e866709fa)) (q (w 0xfec33087a9060a 0x19ac32f871b00e6 0xd1c54d83f507a2 0x6654d866107ea) (w 0x1ea400c84450185 0x134416b401980e6 0xfec3d182ca868f 0x173c20a866702aa))) (q (q (w 0x16aa27ec5f1083a 0x13aa28ec1511206 0x94227ec4fd193e 0x1d0a292c659193e) (w 0x1cc222444f889e 0x13f627e80c30f52 0x31a293c7bf018d 0x1efc27545298f52)) (q (w 0x14b61aa89948a57 0x107c27f4535860a 0x12a20fc7a900e6 0x128a025c0d301e6) (w 0xfc100837b094e 0x53404180210046 0x19b44eb85ab06f2 0x12c23e841f1392)))) (q (q (q (w 0x19ac32f86650956 0x14d41fd84fd0f52 0x19ac473847d083e 0x8629584fd0cbe) (w 0x8438d894b09fd 0x1ea4039865f0cd6 0x295c16d402189fa 0x8e0b0865b189e)) (q (w 0x12e0c7820d0db5 0x12aa100cbbf1565 0x149c2e7420d9676 0x1ea446c851d00e6) (w 0x24f4336437b8be2 0x107e16e89e90422 0x1e42808bff0c75 0x2e8c05081db00ee))) (q (q (w 0xa14533862500c2 0x27643a64061883e 0x1eac3c88a050216 0x173c0bf82171746) (w 0x17c40ac85ab02aa 0x299c42082dc89ff 0x53405b80ab09fe 0x2cec55986130292)) (q (w 0x5642d581550b9e 0x30a27fc5f10cce 0x1ac28ec76b17e6 0x16ac030852909fe) (w 0x199c0aa85cf02b2 0x147227fc5f106f6 0x281464f451d812e 0x5642d5851d0a57))))) (q (q (q (q (w 0x31c2f881550b9e 0x1884330866d09c2 0x5642d584ff0722 0x19ac17f837b0cce) (w 0xdee2f887a90cbe 0x85c533841f0a51 0x138c5bb86608723 0x205431d44ff89c2)) (q (w 0x13fc33689a10736 0xb6c53381cf018e 0xe463d4839105ba 0x40c280892504f1) (w 0xb6c53387ab03b6 0x40e1c887a905ba 0x85c533841f018d 0x14da081c7a90206))) (q (q (w 0x91c01e8c9f09fa 0x85c3128a6705b2 0x19ac5ec81030a56 0x1d3427541038cbe) (w 0x2a9423d89d7081a 0x554333865f0cd6 0x40e2f881030b9e 0x173c333891908f5)) (q (w 0x40c2d5815102b2 0xdec2f8865f0cd6 0x1d3210bc4590207 0x276427080c70aea) (w 0xea41e583d70cda 0x1ea41888919060a 0x1984335865f0c8e 0xb7408580a484f3)))) (q (q (q (w 0x23640308526814b 0x1ea4031827906a2 0xf2030c2170206 0x85c46c810b8042) (w 0xdee23880c284f3 0x184c1bd80ed1059 0x15c270844700e2 0xea421a86610cda)) (q (w 0x207c44b8afb0732 0x85c3d4865f0cd6 0x15e460827900c2 0x19cc1bdc1270079) (w 0xb6c15181030882 0x118202bc0570ce2 0x11741e3897506f2 0x40c339865d0c22))) (q (q (w 0x19b40fb8279042e 0x18ec31282350446 0x8d633880570422 0x207c12680970265) (w 0x9e402b8625046a 0x85c32f866b00c2 0xdc04a874080af 0xa3c23f87fb065a)) (q (w 0x11c2030c4890852 0x814336863b09c6 0x11c204bc7a90b16 0x30c3d4866d09fe) (w 0x13942384133809a 0x18ec09987690cc2 0xa14533809703e2 0x1c6c59480370ff6)))))) (q (q (q (q (q (w 0x30c3d4865f0cd6 0x2bdc02680e10ed6 0x5442e7814d1566 0x85c0a580570b56) (w 0x11fa04bc5f10206 0x25e10b80970216 0x11fc099c0730a4d 0x16ac0a885cf0f52)) (q (w 0x8d62f8821700ae 0x1fc3bd81390cc1 0x2e8455980db01c2 0x2ca404a87a915d2) (w 0x197c11a871b012e 0x173c030874d0cd6 0x85c02b85ab02a2 0x1dc2030c5f10206))) (q (q (w 0x1841ee80e501a2 0x2ca404a87fb050a 0x173c04b82350e36 0x19ac02b85ab02a2) (w 0x85c2f881030cbe 0x186270847080af 0x27641d480c30cda 0x1ea41e883cb12ea)) (q (w 0x197c157866117b2 0x16ac335815b0cce 0x196c0a985cf02ae 0x2ba204bc5f100ae) (w 0x199c3d480970266 0x196c0a985cf02b6 0x43202bc5f100ae 0x8340a540979566)))) (q (q (q (w 0x1c4309410380ae 0x4ce060807180d6 0x1ac04b420d8206 0x15c08181330206) (w 0x295c58781408267 0x19ac142828b0c4a 0x42408380570cbe 0x27c3108b9c842f)) (q (w 0x1a0c0384235813a 0x85c4138a7f046a 0x104420e872700be 0x41c02b865f0cd6) (w 0x8fc400424d8266 0x47c0a381370122 0x197c3358109020e 0x262048c13300ae))) (q (q (w 0x27c11a871b03a6 0x24453f8071013a 0x15c32f866b05fe 0x2460998109020e) (w 0x244024c42b0091 0x1cc3d4865f0cd6 0x17c0244091849a 0x1ea432f866b0122)) (q (w 0x126126807300ae 0x124533805d042d 0x15a024c13300ae 0x834087405d8402) (w 0x12602b804900ba 0x15c03884ab0f85 0xce08180490066 0x1cfc3fc81ab012d))))) (q (q (q (q (w 0x12602b82d914ae 0x15c024832b14cd 0x199c085847a8093 0x12402ec65b02c6) (w 0x30a024c0330b56 0xcb43be866100c2 0x7ec33687670726 0x196c0b18667035a)) (q (w 0x15c3d4865f0cd6 0x18602480330b56 0xcb43b280f70ce1 0x19b41d783ad09c2) (w 0xcc03086730f52 0x1c6330804906a2 0xcb408a8c2114cd 0x15c03881ad0756))) (q (q (w 0x197c38d80610066 0x1c602483510cd6 0x308421a858b0e7d 0xeca039c0571326) (w 0x2af40398351117e 0x15c32f866b00e2 0x1c603080490066 0x184a039c4530621)) (q (w 0x24647984ab0f6e 0x19c204bc057175e 0x4dc52b8a37146a 0x18ec3b8804109ca) (w 0x1ea44c1812114fa 0x1cc33380970cc2 0x15c024806100e2 0xf2030c66b0cbe)))) (q (q (q (w 0x53400b810f0032 0x18455986130292 0x15c0248baf012e 0x28dc2cc80c2802f) (w 0x424338847b0cce 0x13943d482d9051e 0x3043098a530c76 0x5c096812b0cc2)) (q (w 0x17402b8ab30292 0x16ac5598149025a 0x6602b80170066 0xce01e851f04a1) (w 0x260c31d84e50cb2 0x6402b81210ee2 0x5c06080910cc2 0xca44f5401780ae))) (q (q (w 0x19ac32f847f0033 0xdea024c0570216 0x57432d88cd0546 0x11ec33885ab0882) (w 0x197c335804917a2 0x5c2e780570ce6 0x292c09340498216 0x233433882a3007a)) (q (w 0x196c2d586250046 0x124333816102be 0x5c2e780570ce6 0x584460865a8047) (w 0x12601180170b9e 0x196c0ae8bd10b55 0x12433380211182 0x173c02b865f0cd6)))))))) (q (q (q (q (q (q (w 0x2f42024c023002e 0x5842d586670042 0x15c32f866b02ba 0x2cfa02ec0170b9e) (w 0xe8c330866d09c2 0x11ec23f81fb0726 0x19cc3d4865f0cd6 0xac416c82870ce2)) (q (w 0x8c02e865b00ae 0x261c31d40618042 0x16ac4b582110cda 0x19c4030866702be) (w 0x196c15882d9050e 0x19cc3d4804900ba 0x5ec00b85cf00ae 0xaa200bc03d0046))) (q (q (w 0x190c23d402386ba 0x114c1c987848093 0x13e2024c04903f6 0xe4c336866109c2) (w 0x11fc0fd8451119e 0x1ea432f866b08f6 0x8400c40578216 0x19ac02b894b007a)) (q (w 0x2afc23d40198cbe 0x1764a58a2100af 0x19d42f9815b0d01 0x2c141048b6c80c3) (w 0x26e4372407182f2 0x182408c86ee80e7 0x4444908ba08123 0x2e5c340409787b2)))) (q (q (q (w 0x2efc45086188133 0x206c314409d8d06 0x29ea060ca97029a 0x58437040f781da) (w 0x40c56d86988207 0x54c3014103833a 0x5442ee41078bc6 0x3072085c5b90bfe)) (q (w 0x16b2087cb8302b2 0x307208ac5f302b2 0x4b655b8b8302ae 0x1822099c479007d) (w 0xb0a0a3c5c302ae 0x2ea4339420186f2 0x199c00b83fb041b 0x5c5d440218042))) (q (q (w 0x191210bc6730cce 0x2b1c3144235842a 0x1a1a11fc07d0106 0x71c364424d89c2) (w 0x1b4c60686d0838f 0xa1e289832684f3 0xaa628f8a1b192d 0x2ce43788b3f0ddd)) (q (w 0x1c5c2f442af81ae 0xc9a188c5d90bd6 0xabc27286d110de 0xb3a10bc311042e) (w 0xa243cb42af8a26 0x10e41af89348623 0x1384302432b8776 0xd7e270866c865b))))) (q (q (q (q (w 0x18621bdcc650c31 0xe4600a862902c6 0xe4e34389af0c09 0x20ba1d7cbeb0b75) (w 0x8245fd89630486 0xbe40d243b3841e 0x20ec3c78af100ca 0x177a0d2c89d03e6)) (q (w 0xc5c25c43d1850e 0x6840d243d79416 0x12c44e89dd03e2 0x1a320d2c21100ee) (w 0x276c21d43d9850e 0x19fc34683bb0f1a 0x8220fca53022e 0xb6429b82a3104a))) (q (q (w 0x20dc3044435851e 0x10d621a86710e2a 0x117616c82470f21 0x1174142828f1319) (w 0x307221ac91f086a 0x117614286391236 0x35440b82a9038d 0x210c069851f1826)) (q (w 0x199206acb69123e 0x61c2cb80d5127e 0x48c26c81c3009e 0x91442180d3015e) (w 0x317c16c825f0f22 0x147c21a845d05ba 0x2da448f8a53022e 0x61459787e681ab)))) (q (q (q (w 0x264c5c68121175e 0x107c529891f01aa 0x3562038b690076 0x47c30c81e70f11) (w 0xaa608b81210956 0x107e13d88850d45 0x1a1221acbbf0f4d 0x1186063845d8056)) (q (w 0x57441484351705 0x5f417e8183020e 0x1ad418183010302 0x2b9463c82cd0bc6) (w 0x60c0c0845d156e 0x98c249856902fa 0xa9c38441079022 0x2adc342810705fb))) (q (q (w 0x41e0be81830302 0x11842718761007d 0xc0622e848f091a 0x1bfc27d839715c9) (w 0x2e6c248848f0602 0x5f40c18181020e 0x123c2468760820f 0x139455486ca8603)) (q (w 0xfa181c45d018e 0xc0622e83030602 0x1c14181c5190079 0x41e083830118f6) (w 0x3f607e84291731 0x2ada180c41713b1 0x11740c08183039a 0x123424789ef0cd6)))))) (q (q (q (q (w 0x2092214c17d020e 0x1dd4342811705fa 0x2adc214803d15ca 0x27bc33581810306) (w 0x5f4083848d091e 0x1a1417e87768853 0x19ac07e87050852 0x60c0be8ab7020e)) (q (w 0xfa07ec45d0302 0x2e942de410797fe 0x2adc53281f7042a 0x5f431c80fd0de6) (w 0xbf634281830302 0x13ec5328aab0d95 0x123c0c0817d09ca 0x117417e803f0922))) (q (q (w 0x146448486e885fb 0x3f4379845d0e0a 0x60c0c0817d0c72 0x204413182b881fb) (w 0x2adc153845d01fa 0x60c0c0817d0c72 0x1a1453281f7007a 0x100401640fd85fa)) (q (w 0x1d8433542b984d6 0x117409942fd8a42 0x1f3a099c0fd0dfe 0x250406986030552) (w 0x138437486cb04a6 0x1d84335822f08c2 0x12740c380290266 0x1174247848d093e)))) (q (q (q (w 0x18e434280fd0dfe 0xf40c1818102fa 0x14645a98aa68267 0x117401f81ff007a) (w 0x18e415380fd0dfe 0x6040c1817d156e 0xbf207ec1330d0a 0x3f401e848f091a)) (q (w 0x17f433540fd8266 0x2f2a099c0fd0036 0x3f2154c0fd0036 0x3543e742fd989a) (w 0x94c06980d70bc6 0x285c24f8623030e 0xbf437f84e10d96 0x123c24682a903ba))) (q (q (w 0x60c0c087990266 0x19ac01e822f02fa 0x31c34280fd0036 0x5f407e801b0f32) (w 0x3f609981830302 0x2baa099c4011311 0xaf438a417d8eb6 0x107c13d86748303)) (q (w 0x9ee26688b68307 0x1e82154c3ef115d 0xaf607e82ed118a 0xbf60598a5108fd) (w 0xaf417e83eb08fd 0x57b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,122407096840672632358789126),(1,1013428126544494616),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,12214255649),(12,123707273224246),(13,1581239),(14,109412682498185),(16,119309226369078),(17,13892501614),(21,516155),(22,292188005004818560955529494560),(23,1121528811319918767),(24,1013423729169260689),(25,7382687803),(29,63),(30,114),(31,11677450286),(34,111611974123661),(36,8412728725739107008669),(37,11745435793),(40,639039),(41,12281446446),(43,8412728726288862822557),(46,9187505493131348426909),(48,1008911880116715553),(49,123708950937745),(54,72542633514826559015665803),(55,132505043869835),(56,9187564045975093166253),(57,1008892084880891931),(58,1008889883777048600),(61,72846488508390883275890831),(64,100612898152512),(67,74959156763271189135605788),(71,1080977170468036632),(72,1116978477548396571),(73,14362001441),(74,114910240563337),(75,547234787217611050929297162374),(76,1008889889078853665),(77,94012271190066),(78,968379483538202688),(82,65591900428919791275876492),(83,10335928343),(86,132506252288153),(88,873796744135131270),(93,684600475513389088),(94,702645114417717281),(95,1013429227599626264),(96,67707778655975648854622241),(97,14362787926),(98,869294244422115472),(99,7919747134),(100,8117414168678488023180),(101,8117526762517462982796),(102,123709487775768),(103,66498742205441671552966795),(104,68010047157495888950247560),(106,529896674200328710703109005358),(110,67707483715257492971192353),(111,118211795427475),(115,100617059246215),(119,436896998114123801),(123,1008924524165546080),(126,229),(127,1067477920216899782),(128,1085495067438080145),(129,1008911880117485601),(130,64878769872943),(131,1080977171944431678),(133,702645114417922081),(135,54408008319310177917214753),(137,10470252679),(138,702640713217032225),(141,1116998272918863936),(142,1008911879848280097),(147,563016481593065532),(148,50033685356566),(150,58035080944080241179099169),(152,7158165463545855164550),(153,7342349141769009684502),(154,8265109702514378547224),(156,64876488146991),(158,475421568671910522393907740686),(159,4462655056206179551408873255616652),(162,84672664182919),(163,9150287701274698194977),(178,8412728729037709107342),(179,2900067),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,873793445264703622),(187,873797843311214726),(190,72541969292369486036828192),(192,1117015867252506713),(193,12886179901),(194,107214464712872),(196,132506990485670),(198,1085468127255675049),(201,114363102060679),(204,124258102993071),(205,819750800968704134),(206,1008911879848075288),(207,864744461010952256),(208,873792346491412614),(210,7158205991545059082385),(211,1017922379652120710),(214,8892357587951122882713),(215,1116976274834145337),(217,8855432569109761081488),(220,132506252443793),(221,114363102445743),(222,60478978506807),(224,74961665921321318558793817),(226,95669055742090),(227,1080987069696622688),(228,32989308706842),(229,9187564041576979751106),(230,64986847142176295687217185),(240,34760712756848120325087279),(241,510089329237113153976527224864),(242,66498631651092863611281552),(243,4612203968122623287322),(244,5792975780659187466264),(246,72845455328593169156866193),(252,117269494144196338226946082),(253,8412728729037172129949),(256,114905475383328),(261,132502896615590),(262,819708464401399840),(267,41210611639169917952890282688068960303),(270,968360241749172248),(272,132505044066449),(274,8855256894083166822423),(275,594269858843580798572375916678),(276,63229301055543),(277,510091145208377719796502044694),(280,8855364976076176875535),(281,12081062034),(282,1121528812125151377),(283,132504104542361),(284,1116998272918437945),(285,9150512881256066572303),(286,9187564037728085016662),(287,8265006132367400755233),(293,1085481873298759846),(294,131948845064250),(295,517946396499173398),(296,7919747131),(298,9150666047630171045977),(299,113256207982670),(300,117658281517142),(303,132504104665263),(304,132506252337241),(312,864744460675186720),(313,977349845126438944),(316,74961001311564574640160800),(317,113812742463659),(318,8892357563211104788655),(323,4612231017210057252889),(328,136903694557337),(332,1080977168185909295),(333,32989308665898),(334,8412728728487886078105),(335,32989308600346),(336,517946396431958042),(340,968389932254158987),(341,132505111371945),(343,4612231018861204013112),(345,614080523629902313678424358968),(346,66527835963447),(347,292768064398032928),(348,2454463750046856935354973307723808),(350,123709219790999),(351,68312241696391199113879607),(352,12885418031),(353,53332220182560),(354,1085473624812920889),(355,4575310497569269276697),(356,74961665660079549385949243),(357,53332488683552),(358,292768064666533920),(359,545000433883217976),(360,4612231018861204144184),(363,68727262249020),(376,14499591248083033849922),(384,123709488251033),(385,991351),(388,113812339810368),(389,58032903971529828295974934),(390,136903627759817),(392,9187311809207695777850),(395,9187564040476931309774),(397,1008889885924794401),(398,963883583378350214),(399,53332488618016),(400,292766965087731744),(401,9187564040476729917613),(402,563013731203112989),(403,544999332425162777),(404,16711819465),(405,2535585960216765017494091863875663),(406,1080949679925616668),(407,932345737978658880),(408,113811735650449),(409,66528171900990),(411,436899747497443360),(412,136905574195384),(413,1085491219147538608),(415,508960090113040416),(417,11745443975),(418,96217066496016),(419,130300517449788),(422,1121528812796502221),(431,1080963973576777782),(432,508960089509019718),(433,72543814282109105122459792),(434,495439944778039310),(435,495439394686681102),(436,292766414593564689),(439,64878568497199),(440,96768768565387),(445,58034195383254618657792033),(446,8412683683694915371161),(449,132506252238926),(451,117659958960218),(454,8117274542246364078220),(455,8892357580805304344770),(456,67706930105748257946779681),(457,8855139778501616033874),(458,4464630040274106179646),(467,1117024656970113136),(471,8264825971336050040848),(472,1008923428546789520),(473,9187564041576375525551),(475,927820696397815889),(476,616566981956874076480680189984),(478,74961001577306090384318496),(480,117661972979858),(481,14228807826),(482,14363025554),(488,554643081393226736274107981879),(489,292766964349526048),(490,9150512885655724105760),(491,1121528813534757070),(492,4464630027627507671065),(495,55313890563358362695893018),(496,531473140380483654),(497,396364601467912214),(498,4353827965996921970713),(499,517962341498273814),(500,531472590289027094),(502,9187523502031762817175),(504,55314813283370765346365472),(505,118761685803158),(510,62871780089971773629202519),(511,309521584070648515997811310680),(515,1753174),(516,132504104698001),(529,9187564041575771594905),(530,75264192587193745604616345),(533,9187505488733100589209),(534,1026938926433222795),(536,1117015867454570648),(537,72846340947973834647601346),(539,74961665925842512922214550),(540,50583642456138),(541,50583642456090),(542,1044959370579157166),(543,50033282596890),(546,63229301284926),(547,10470146186),(549,292764765258981393),(550,292766415130460189),(551,4612231017210728374301),(555,1008911880117420065),(556,15034196124),(557,118207634554904),(559,4243188036150737166358),(561,436896997979717657),(562,616566980923833875511200153632),(563,702645109116059681),(564,4353827965996922167366),(567,100615448510488),(568,7382687806),(569,72845455270016133740003384),(570,563003285842821152),(571,10268778631),(572,64878769848367),(578,436899747228549145),(579,8265109705263225643104),(581,1080969474155085885),(587,128108339781771),(592,8892348574705359642793),(596,1163291),(598,8855446067256674869280),(600,8265073695707928616993),(602,1026938926433427606),(604,136905372664009),(605,1008892084948238368),(606,8855450581309045489808),(611,3579078226248617689117),(617,63229301080119),(618,9187505493130475708561),(619,14430101639),(620,11745411211),(623,131957301805228),(627,1765472634030112814),(630,8412728725738234290321),(631,1085491219214647472),(632,72542264287173719743709232),(633,7932964742890865033271),(634,7084252354570109804594),(635,114905475416096),(636,136351656558654),(638,977381185167450166),(644,1026942225639629000),(646,4280162600086766542898),(651,16443408564),(658,136351656558646),(660,100063477874742),(662,66498742439656890058358936),(663,4612203982416274448413),(664,563014832191135791),(665,75264192533143952200892568),(670,563013732344275036),(672,968374536876736646),(676,9187564041576711258306),(684,1116998272919207993),(688,4464630029828477083673),(690,4464643554371925901368),(691,941318849084186656),(693,58639654268582988851150880),(696,896276804355612686),(697,7600923335263932358715),(699,3187043),(700,3219811),(701,11745312907),(702,96218878451854),(703,80273610948675),(704,14027399334),(707,4464643554371925893176),(708,113813211979918),(710,1080944184179867760),(712,1116972981198831736),(713,851243555451494426),(714,16644751479),(715,7637861870959007711399),(717,968379483135492160),(718,563003285842886688),(720,517964540790104090),(723,864774697379110967),(724,68917073748281861346967709),(731,136904768463029),(741,684627416971264024),(759,1026938926433222801),(766,974903),(774,114363102503110),(775,132506721984685),(777,819735405792378934),(778,968374534997622918),(779,8412526042313250930856),(780,864771402066083904),(781,563003285104230429),(783,927821796849270862),(784,8892357580805304238225),(787,80273610948698),(788,1008886590141939808),(789,1026919683100868776),(791,132505983885488),(792,4612122903329330561056),(794,1121528812863619241),(795,1116979029653635192),(796,98967590600828),(798,113811735830679),(802,136905372573872),(804,7158160955548516860042),(806,13624287371),(808,1080987069696835665),(810,517963990765748250),(811,828762948898177171),(820,1121523862846480534),(830,36574359997414816983998489),(833,14429692051),(853,9187564041575771775170),(866,1013429227600052344),(874,7969961827575489118342),(876,136905372336301),(881,8412728721890346549405),(899,1085474174569488529),(910,71637267482341324170477710),(912,132506990420137),(913,113813212225681),(917,9150666049830000328902),(921,14564352151),(923,4464621008333423632416),(924,1080949679992873053),(925,10537296014),(926,8855301932278463569979),(929,4612231017210392829981),(933,85770228949019),(936,1121524412534620214),(937,932354533937037328),(938,118209782169742),(942,118211527385238),(943,1121528810648805542),(944,127558516924591),(948,132506252411087),(949,14429659278),(950,14429667481),(951,806209212203679826),(954,13892968602),(955,4464404833902378016800),(956,7084256871918599192640),(960,113812742463627),(962,8412728725739174199490),(964,80273610948732),(965,80273610948666),(966,86322065752122),(969,309521584070639497802768932919),(972,819754099772031039),(973,657604169670803534),(974,8264798949191549976654),(975,1008884938055467054),(976,8412728724089973891266),(982,106114617548957),(984,100617260753046),(985,9150593984536427307062),(986,1121496924475826326),(988,11812593799),(989,14429577351),(990,113811266068650),(992,1080977173152391232),(993,10336018579),(994,959382729375531144),(995,4612203982418153283610),(997,96217603424395),(998,14430003350),(999,113811198787734),(1000,136352327721024),(1001,864776896872423488),(1003,124806650757288),(1004,684625766025912344),(1005,1080987063321100335),(1006,8412526041763293757582),(1007,136904835039344),(1008,1013424823445880910),(1009,869292043183980590),(1010,8892262983769162653838),(1012,132504440135849),(1013,4464643543925894299718),(1014,68917073707744516361486534),(1015,123708951339183),(1016,1013426478417846350),(1019,1026926830530494635),(1023,100617059385486),(1026,927847083804196911),(1027,927847088032440384),(1028,1597606),(1029,116009685147786),(1030,118761685950611),(1035,15033663581),(1036,131957301846188),(1037,7932780074412939157537),(1038,869293696008462448),(1041,1117015867252219962),(1042,517946946456313882),(1044,12282208403),(1045,7084382987553988771984),(1046,9187491977385200500881),(1047,9187564041573959565480),(1049,10537320595),(1050,103916265373852),(1053,6457139632106493821062),(1054,136902151151773),(1055,105561035759663),(1056,55617118538808251510825103),(1057,55616786497414924738887814),(1058,136905372664019),(1059,13960339591),(1063,596758433233301061579059953696),(1064,1116976274834137143),(1067,7379494858986439647366),(1068,13892763783),(1070,1116999922856960055),(1071,4353949569234174959671),(1072,11678351531),(1073,64878568546363),(1077,475423986818706656885985697856),(1079,136353267228750),(1080,1085491219147604039),(1083,1080943079768596527),(1084,9187564044322738634842),(1088,118211594543254),(1089,118211393175694),(1091,8892357587952868188354),(1092,118761685926095),(1093,118211594215559),(1094,113813010899079),(1096,114363102478511),(1097,8412728726839155589314),(1098,1026938926433427591),(1099,9187505493132019597506),(1100,4612231018861204095058),(1101,1116998273120706712),(1102,96768768483463),(1103,14430118089),(1104,14429593735),(1107,12013715603),(1108,12282282131),(1109,4280162589091381600311),(1111,13893157003),(1112,4612122917624928018464),(1113,96218408665227),(1114,7933054828628986577038),(1115,113813011087535),(1118,4178532942866069179476275097886752),(1119,15034196169),(1120,12953493680),(1121,62871522186868501603516555),(1123,55314075418129009113047068),(1127,8892357587952331268290),(1128,136904768684244),(1129,10335953035),(1130,67705232969259177191153689),(1131,72846488431801645016768544),(1132,15101264077),(1133,121509860958346),(1134,136905372475561),(1135,118209245290641),(1136,13892968595),(1139,15101296841),(1140,12349530259),(1141,85216110985258),(1143,7600743172038122463310),(1145,13892788359),(1147,6161892629037869097010),(1148,13892763787),(1149,67707557569739948162424879),(1150,111612242813070),(1151,118211594494102),(1152,100617461899411),(1156,4612217503663067455550),(1157,12282355847),(1158,1121520016703504534),(1159,4464404833902378024992),(1163,136905372598448),(1164,8412728726838417309849),(1167,106114617516185),(1168,900821639964467334),(1169,114363102445713),(1170,13892763793),(1171,86321730297995),(1173,72846193220876314833387662),(1174,517963990832963654),(1175,132506319249577),(1176,1080927140004159539),(1177,12282355859),(1180,16712081603),(1181,14497276039),(1184,562999985160208413),(1186,14564352146),(1188,5755929149780385038364),(1189,9187505493131415535773),(1190,7084369463005371957271),(1193,13087727702),(1194,1017931177355829423),(1195,508942496047685664),(1196,116010826260627),(1197,1117024664151580879),(1198,101167352111273),(1199,1044959372726902990),(1200,124258706907271),(1201,136905574195416),(1202,4243043903368260198426),(1204,1080943081916153888),(1206,136904768725208),(1207,72543814259588907627249807),(1208,3578961118364319481888),(1209,8412584591307564245134),(1210,15101239504),(1211,136905372827856),(1212,824244503850336284),(1214,1228939),(1215,14161199251),(1216,4464404833902377828377),(1217,11745337483),(1220,7342335619424651501590),(1221,436899747295928352),(1222,1116991675178483832),(1224,221207),(1225,106115020071065),(1226,8117522241875204046988),(1231,101167351947411),(1232,132502896590993),(1233,106114617548942),(1235,136905372745926),(1237,13960339595),(1239,436899197137412125),(1241,1017931177355690118),(1243,114912791191690),(1245,74962256271182567629209734),(1247,14497276105),(1248,4868323061667661309640852731199628),(1252,8892357587952868163778),(1256,9187564041576979857602),(1257,13892796561),(1258,14429839495),(1260,118761685926041),(1261,85770296336442),(1262,96768768483467),(1265,86321931640974),(1267,118761685942470),(1268,132504104665233),(1272,100616455241874),(1273,100615381467271),(1274,1499271),(1275,136903627710614),(1277,65289927052778483911098447),(1278,9187505488733838868674),(1279,95669055742107),(1281,8855369480777396961392),(1282,136902151110809),(1284,1121528813669032152),(1287,4243192539750297198647),(1288,11745280135),(1289,1026919682631073959),(1290,833266548525621398),(1294,12282183827),(1295,75264524646614667106132162),(1301,101167352152230),(1303,12282175630),(1304,968374534997680271),(1306,16711688361),(1308,56826155056903920744022156),(1309,10469777501),(1311,9150404798711757217846),(1314,9150404801458388541468),(1315,869290946491195534),(1318,106115221594269),(1319,4611978784841914384401),(1321,11745304711),(1324,1085463728604979342),(1326,127558516859049),(1327,132502896591017),(1328,66498447057536491931697290),(1329,16443400372),(1333,12282282119),(1335,131949516464240),(1336,136904768495797),(1339,968389931650171026),(1342,10537255051),(1343,11745280145),(1344,43525941701101317956001824),(1345,101167352111254),(1346,4612231017210728341529),(1347,7158124910807975280774),(1348,13893132463),(1350,11208343687),(1351,123708951314577),(1354,14430101651),(1355,14429569159),(1356,79172958330896),(1357,14832787611),(1358,5608490317826732245016),(1359,124259244040358),(1360,8338896709048270700678),(1361,1008911879848984609),(1367,12685000875),(1370,963870386017198219),(1372,873799495061913738),(1373,136905372745894),(1377,44131105699797613446176793),(1381,8892204438074592379026),(1386,9150404784419448447030),(1387,12282388627),(1391,8855401009271242760281),(1392,4612208489316584267835),(1395,118209782194321),(1397,292768064666468384),(1398,118209782104209),(1399,75264192533107112520720444),(1401,4464630029828476837910),(1403,14832705692),(1404,15101141148),(1405,136902151110825),(1407,8412728724089973784721),(1410,136905372827824),(1413,9187577554575019221164),(1414,1121520015293997209),(1417,1117015863091470423),(1420,136902151102633),(1421,116010759012502),(1423,1117015867252736089),(1425,136905372598445),(1427,1080981022584717456),(1429,7896134288640320413774),(1431,932341339932147846),(1434,562985691509030944),(1435,12282183833),(1437,10268844167),(1439,563016481593212990),(1440,4612208489314839396381),(1441,563013731606028348),(1444,4612231017210392879133),(1446,106114617524393),(1447,136904768422068),(1448,851277098341736590),(1450,972892429752672403),(1452,1121521114201645228),(1454,136904298914000),(1455,4612231017210325721117),(1457,810742502202212376),(1458,1026919682631098536),(1459,927840490828922958),(1460,1425454),(1461,12214329391),(1462,9187564040474582171816),(1463,113809789468817),(1464,4243188036150669549590),(1466,4612231018861271253048),(1469,47153494062834282639663137),(1470,702645114417979425),(1473,810742502202146832),(1476,9150598488137800417432),(1477,1085495067438088337),(1479,32989308665882),(1482,1121520015294005401),(1487,106115489980561),(1489,106115489964177),(1491,136347495702621),(1494,136905372573841),(1495,10537345171),(1496,977343248056573984),(1497,680106771759169623),(1498,833228057832972320),(1499,11745312913),(1500,932341891634380939),(1501,1017931177355690127),(1502,75264524628598619060584605),(1503,10537279627),(1504,797205857883873312),(1507,562985691509096480),(1514,7600747692134249873486),(1517,4612230989720387510304),(1518,13893132430),(1519,4612194960923368480800),(1520,7748497284557959864409),(1521,963885233048445062),(1522,932341341543014539),(1523,833234654902837280),(1526,136905372442797),(1527,932341341542989959),(1528,1008919573678522415),(1529,974935),(1530,7084234324780115484736),(1533,136905372663992),(1535,131955220668463),(1537,1116971880411979792),(1538,8265136755452319170704),(1539,927827290380263451),(1540,106664977424522),(1541,1900739),(1542,4612231007314721300512),(1543,136353267245134),(1544,13087719598),(1545,977344347165614102),(1546,702640713217089569),(1547,105561036013615),(1549,8855446079355061403737),(1552,132504104575133),(1554,8265069192108703334433),(1556,74957828543627195104747552),(1557,1026919682966642856),(1559,8855446047466539458593),(1562,436899197540057120),(1565,9150512885652569923662),(1566,1116976276981882938),(1567,13892821131),(1570,1116978477548707933),(1572,963853891463290969),(1576,7600761203479598972961),(1577,684626314707836961),(1579,1117024663345487984),(1580,8855139800492855271457),(1583,106115221545105),(1584,963853889651286074),(1585,4612194978517702271008),(1587,118761685901462),(1591,12282110087),(1592,963870386017124486),(1593,10537320587),(1596,13893034119),(1598,13960339651),(1599,14497276099),(1600,74960559017599351705911430),(1601,9187559527530716823696),(1602,9150454355355390673048),(1605,648567828726947869),(1606,1080980472493310064),(1607,74962256118054132984660102),(1608,4243142982560129671193),(1609,4464630027627574779929),(1610,864776896872398881),(1612,123709488234649),(1615,16644489335),(1616,8412728729038178762909),(1617,13960241230),(1623,75264044855604722401665196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1baa17ec0f5080d 0x2bac4ab88fb0726 0x1a8a20fc35d00a2 0x1b92214c6990c36) (w 0x10a42fa40bb8176 0xfc1da8183083e 0x40c1bc835d00a2 0x38c00d82bd177e)) (q (w 0x2c4c1f1441f8c7a 0x2cc20f83628853 0xb0a1b1c0f5057a 0xcbc314840302c2) (w 0x3c415e80b308de 0xde41b1841f85fa 0x28a21ac9ab06c7 0x5403c8375003a))) (q (q (w 0x1634113841f0716 0xd8c21a862902e6 0xaf405982ed0c7a 0x7607880e30036) (w 0xf8a051c26304b5 0x100c1da80d3060e 0x52113c46f05fa 0xfc11389230896)) (q (w 0x28c1ae8051165e 0x11bc19782ed0162 0x80405980f11016 0x11bc197840302c2) (w 0x2c7a028c2fd0166 0xb0c1e483cd12c6 0x58c1768379071e 0xb0a051c9ab01fa)))) (q (q (q (w 0xde41cd8aa3075e 0xf344b184288163 0x1ccc1e08307044f 0xed406980b106ea) (w 0x38c00d82bd0166 0x1fc00e82fd01ea 0xaf405140b180a2 0x3d4028801d01c6)) (q (w 0x67c24240518162 0x2a8c2e9801b0d2e 0xaf4058808d00a2 0x14617e80e30036) (w 0xdcc1c783c9044d 0xbf41da82ed01a6 0x38c1ae879d003a 0x2cc15e80f100a2))) (q (q (w 0xd04314401d81fa 0xaf407880b300a2 0x18a44578307003a 0xaf405980f100a2) (w 0x14605983c4803b 0x14407983eb0da9 0x7c0d340a385da 0x30a058c01d06ee)) (q (w 0x34c18383ef07d2 0x89e00e819f876a 0x110c03f84f706e5 0x148c33386730c26) (w 0x9c0618227070e 0x7415e80b307de 0x1fc0b742278146 0x2cc0588377003e))))) (q (q (q (q (w 0x7e0518227116e 0x5bc5978aa10789 0x142051c01d0166 0x2ad2028c0a301e6) (w 0x28e028801d0552 0x148c028819f115d 0x5c05180e50186 0x13b200ec01d003e)) (q (w 0x1eb430b401f81fa 0x110c29e405181fa 0x2dac10b40a389a2 0xe52058cb1f16d2) (w 0x14041098b6909ca 0x133c19e834916ce 0x1c4c6803d0c4e 0x3400887990fae))) (q (q (w 0x136c390801b16ca 0x792006cc2101fa 0x18bc28082d50742 0xb62059c2b102fe) (w 0xac40bf835103ca 0x2c4061419f8446 0x1254058c60d13ce 0x10c02281c5099e)) (q (w 0xa14120813b0282 0xac417f801b149a 0xf40cf84fb0446 0x34059817f0426) (w 0x2c2022c4db11b2 0x27fc26740b185fe 0x90409b80b1092a 0xac40bf801b050a)))) (q (q (q (w 0x1141ac834b05b2 0x84c01e819f09f6 0x236400682b10166 0x12bc468400d89b6) (w 0xc12006c2ff001a 0x3f43f6404581fa 0x2ce07e87a08163 0x1caa09bc0fd1125)) (q (w 0x3f4467419f81fa 0x85e07e889683cb 0x42113c0fd1231 0x3f4003401181fa) (w 0x90607e8a08800f 0x221a12dc0fd13f9 0x3f44e442a981fa 0xaf607e842a8563))) (q (q (w 0xdf217ec0fd143d 0x3f444a430581fa 0xd2e07e862a865f 0xe3a1acc0fd15fd) (w 0x3f4284436381fa 0xe1e07e861686fb 0x252a1c5c0fd12e5 0x3f4211438f81fa)) (q (w 0xe8607e842c872b 0x7ea1d7c0fd0b51 0x3f449541fb81fa 0xf1607e86208783) (w 0x32ba1e6c0fd0fb9 0x3f40d643e381fa 0xfa607e8784835b 0x30aa1f5c0fd0fed)))))) (q (q (q (q (q (w 0x3f450943ef81fa 0x108e07e871c883f 0x10ca212c0fd0849 0x3f40e5442981fa) (w 0x10ae07e84d48397 0x1aaa13ec0fd04f9 0x3f40b2442d81fa 0x10ce07e854882cb)) (q (w 0x1b8a21ac0fd105d 0x3f42f7445d81fa 0xa7607e829c88c3 0x3282237c0fd13a1) (w 0x3f45de448581fa 0x123607e84b48913 0x15a024c0fd0091 0x3f402e405781fa))) (q (q (w 0x3f607e83b280bb 0xbfc17c81fb0561 0xb9c44c42b185ea 0x319a1d9c6c105ca) (w 0x96c00ec889003a 0x1421a6c34d091f 0x146109891f1326 0x84c01786d907c5)) (q (w 0xb94173885e805f 0x124633b803d0a42 0x124e17282e10fd5 0x10fa24fc4150039) (w 0x10fe17282e30952 0xf82254c2a50641 0x124a1f0c2e505c2 0x83c0f944938a36)))) (q (q (q (w 0xb8c17083668957 0x222c0148a76896b 0x48408f89f10afe 0x524248865d01ea) (w 0xa6248865d01ea 0x2ae45ac84930d79 0x6544aa820b09b2 0x138427286b70c82)) (q (w 0x124432e82df06ba 0x31e42bf44938d52 0x124432e8829187e 0x1ac401484930d4a) (w 0x1aa428f80228927 0x11a226ac03d0052 0x1aa428f82e505c2 0x1354352803d0052))) (q (q (w 0x38c3b787b488d3 0x100420186bd0baa 0x197417282e708d2 0xa4354851f0922) (w 0xa63588493007a 0xf8601e851f07c1 0x143a1b0c3610d6d 0xb9e01e82e505ce)) (q (w 0x175407187b5045a 0xf8420084030d7a 0x124432e803d0a3e 0x19a4453823287c3) (w 0x124432e80f5095e 0xb8c17086a506c2 0x146435e83e10d52 0xf4358822d05ce))))) (q (q (q (q (w 0xe8405c857e845b 0x3d41168c791102 0x197435883e10d52 0x113433b40b98922) (w 0x3d405c825d04c6 0x17dc0ad83e10d52 0x197400d868f0052 0x1aa2014c6b10922)) (q (w 0x19c0a680f508e2 0x197400d82c1096a 0xb0423840b98922 0x8b6248865d0036) (w 0x7420a83330d79 0x2e4352822d0d52 0x6c1608029007a 0x16c205cc4910cba))) (q (q (w 0x17dc0ab80f5105a 0xb7c20a847b090a 0x124432e801b0d1e 0x2e4320422d8052) (w 0x1104473845c8173 0x1b045af84390bee 0xf417282e30d5a 0xb7c0e586bd072e)) (q (w 0x1adc35280290cee 0x190405c84e309ca 0x1af428c83b28053 0x8c4aa40b9807a) (w 0x124432e86a90a3e 0x15aa011c029007a 0x1a3c16f8023045a 0x124432e802b0036)))) (q (q (q (w 0xa4044843e8047 0x8e01184e10d4a 0xd9a015c0890051 0x19c01586a509c2) (w 0xb8401184cb0ffe 0xa4248865d05c6 0x1d7c5ac8b4e8047 0x1adc55d820b095e)) (q (w 0x1b0415386ad0046 0x19dc05c801b0d1e 0xa4248865d032a 0xc3c19e80448047) (w 0x63c255402985d2 0x31bc5df86188057 0xa045a740b99052 0x1454022422d896e))) (q (q (w 0x3cc07687888583 0x1a440b185b285bf 0xec06342e18d66 0x245c1d888d085c7) (w 0xb9e32b8a2a85cb 0xfa199c2110d39 0xec23843618f62 0xe86537870c86cf)) (q (w 0xd8601d8bff06c1 0x7ea0bec7cf02f9 0x250438743b3884e 0x109e328831e87c3) (w 0x1ce40ad8be10595 0x1c3400d869d0c0a 0x1a741ef86868597 0x45c08f801b0916))))))) (q (q (q (q (q (q (w 0x1e41b082508873 0x315c21c81570b7e 0x1a7430286870602 0xb2c37a814d0036) (w 0x2dc08f80b50f6a 0xf205ac0db0f86 0x1c3c34386eb0a5e 0x19b43e1811f0c0a)) (q (w 0x3bc33640b5816a 0xeec05a85e51052 0x3be375803d0dba 0x1bac0098c1300ad) (w 0x2d408f8a1d044a 0xa1c38742cb807a 0x14b221cc5e50dba 0xe3c5938c8306a2))) (q (q (w 0x4c16584390e1a 0x1bd408f8a1d0cda 0x2d401e86dd01de 0x2edc4e9810681df) (w 0x3be01d811f01de 0x2a3c49189750051 0x41e01f8bff0732 0x41a165c03b176e)) (q (w 0xec16580af14fe 0x41c1c986f4820f 0x1bac01e86dd0776 0x5f434e410781de) (w 0x22a0bec03b0036 0x1a1c245817d07e2 0x6c075869d029e 0x16fc0a8800b000a)))) (q (q (q (w 0x41c30280b50bca 0x9a4226400581de 0x98c2c982d882fb 0x4640be869d049e) (w 0x1a1c33685bf02a2 0x18140838005044a 0x179401e86dd01de 0x1c3a002c6eb016a)) (q (w 0x181400281170f8e 0xf437586dd01de 0x2564131844a800b 0x2242df803f1102) (w 0x1a7405a85e500f2 0xec00d800501da 0xfe00280ed029a 0x3b401f8ad706c1))) (q (q (w 0xab4387403f800a 0x5243028117104a 0x1a1c076803d0d06 0x1601f866d000a) (w 0xfe2fe803b018e 0xfe01f88290cd9 0x1a74245815307bd 0x2d42f2801b01d6)) (q (w 0x1bac01f86050232 0x2d62fe82e2807f 0x1a1c002803f0cda 0x31e01d8776807f) (w 0x15e02b83b30539 0xada077c03b0379 0xec57541078076 0x6f601d82cc82fb))))) (q (q (q (q (w 0x243a129c03b04a5 0xec484429d8076 0xb2e01d8b3e856f 0xbc2166c03b109d) (w 0xec23242f18046 0x6011800086c3 0x1112011c03b0059 0xec2b5402d8076)) (q (w 0x10e601d89708767 0x11e215ac03b0569 0xec043443f8076 0x111601d8980810f) (w 0x4f209cc03b0271 0xec27c413d8076 0x73601d81cc8897 0x134a15cc03b0571))) (q (q (w 0xec11544658076 0x8ae235831a8077 0x161a05cc01b0171 0x6c638431b8a36) (w 0x11c6244846e88d3 0x320223cc01b17c1 0x146c17144898036 0xae628d82b88917)) (q (w 0x13ca248c01b191d 0x6c64244938492 0x12d627082e28957 0x12de00e89451101) (w 0x9de334827707d9 0x4421f6c367080d 0xf241e787c51242 0x134e0ca875e8793)))) (q (q (q (w 0x1c3a26ac2630379 0x24b437844eb89c2 0x13b618383fb007a 0x258c31a85150c71) (w 0x1b0c187804509da 0x3fc24e430f9646 0x1c3c3ef8977061e 0x5960b2847c81ff)) (q (w 0x1ffa187c35d0fc2 0x1a3224ec04d00fa 0xf4339852104a2 0xda42e2449d893a) (w 0x1c3c3f182150d46 0x165c369849d09c2 0x77426c837103ee 0x182c346804f009a))) (q (q (w 0x58c16143698242 0xb92046c08d076e 0x1b4a161c4af01fa 0x9b42ec42e58272) (w 0x23041c3426d8da2 0x1c842618a5c876f 0x230414b81b1169a 0x13945b4821305ba)) (q (w 0x140c0d88296893b 0x6c610982dd1182 0x13b603b80890b69 0x238461f8a8d165d) (w 0x2e0a27bc4ed0b6a 0x63c1098c211182 0x2df427b84e10b7e 0x57c07d846b1546)))))) (q (q (q (q (q (w 0x22740d0814a89ef 0x1dc0f888c10d22 0x63c0df838689f3 0x1dc0b081f109f2) (w 0x85419944f989ee 0x17d40d2814a8667 0x138419984f90bf2 0x1dc0b0815501f6)) (q (w 0xf8c14b415589ee 0x20ec16e88c10346 0x1dc00d8211032e 0x69618486928347) (w 0x3ec27b81550346 0x13840d2415582c2 0x1dc0f982110666 0x9ee013827a8347))) (q (q (w 0x238461f8b2f029a 0x57c27685b503ea 0x5840aa81a316fa 0x1a0c5f1433381f6) (w 0xe1c04183450fd2 0x84c0d888c103e6 0x13842df820b005e 0x2df400d833306ba)) (q (w 0x11ac0aa81a31546 0x5560b0815f01f6 0x1344369886f05ad 0x3ec14b87210442) (w 0xa3421a41a38036 0x27a446082a30346 0x68e1118c210812 0x1bac0618adf0251)))) (q (q (q (w 0x24942c680d301e6 0x68c366803f187e 0x2da427184e501f6 0x7b403241298036) (w 0x102403785890142 0x316403c839b0446 0x139407d812918a2 0x1960aa8b6909c6)) (q (w 0x1bc423873b0c31 0x40c34e80790736 0x58407d8065100e 0x11ac0aa8b6909c6) (w 0x206c5b880c280cb 0x57c0a685b901a6 0x11ac5518c3f0036 0xc9a094c0fb16fa))) (q (q (w 0x87c57d85c31532 0x1a0c06280c31706 0xf40948085002a 0x6c00b8c3f1842) (w 0x2a8c5be85b50b7e 0x2da427284e300ca 0x11ac07d815f02aa 0x17743c9809880cb)) (q (w 0x87c57d85e90bd6 0x30840618011007a 0x172c2f28683018a 0x6c00b806508d6) (w 0x1642062c4e3187e 0x263207dca050f26 0x3ec10f84350f26 0x30843c586270f12))))) (q (q (q (q (w 0x138c2c6803d1326 0x6c0b78aa104b2 0x3145b48c3f175e 0x3165b4801b002e) (w 0xf408b8c530b41 0x3cc0a585dd0186 0x314479808510b2 0x2fba062c01b00ca)) (q (w 0x534597802504f6 0x30fc062808911c2 0x30844608b62804b 0x2da42f2802b0426) (w 0x3162ec84e509c2 0x63c0df8993070d 0xe2a079c1f303e2 0x532079c0f31326))) (q (q (w 0x2da42728a7d17aa 0x31606280f313c6 0x3ce30f84e10b19 0x1f404180fb975e) (w 0x8dc5b3412980a2 0x2ffc0aacc211326 0x4a60948b6909ca 0x13945b4802f0939)) (q (w 0x4a43ec85d90bca 0x6c0328025018a 0x4a65af85b8804b 0x16942e185c5007a) (w 0x182c168803c82bf 0x4540af81590c12 0xa3c087860f094e 0x8dc2a68263050a)))) (q (q (q (w 0x22ba0afc02516fa 0x3945bd80c30266 0x210c30480d301b6 0x2df42fd88f30672) (w 0xf409485c28267 0x4cc0ac85c50672 0x43c1238245022a 0xb645b4821909ca)) (q (w 0x8dc0af825f05ba 0x945be801b0a9a 0x22cc2cb8370821f 0x1dd45bd804f009a) (w 0x16d427688f311c2 0x16fc27184e116d2 0x136087802516fa 0x1dac094c9a301a9))) (q (q (w 0x17ec0448775007a 0x181427184e116d2 0x2df4087804d02b2 0x2da2012c01b004a) (w 0x1a7427184e1034a 0x23cc4708b2e809b 0x2ebc00a410f987e 0x4ce22b898314a6)) (q (w 0x23cc00a80db0961 0xf20acc457187e 0x16d20afc483141e 0x4cc5b484e502b2) (w 0x11ac0128065033a 0x56625886188267 0x260c0c7ca530ef1 0x5620d1c457100e)))))))) (q (q (q (q (q (q (q (w 0x5660d188f911e6 0x186461f8983100d 0x58c0ac80e101b6 0x940ce84570266) (w 0x201a070c06508d6 0x4ce348804d0e0e 0x17ea0acc0db14fd 0x5645b484e51066)) (q (w 0x45c5db41a381b6 0x197c33c803d0542 0x296454381b5032a 0x13945b480771342) (w 0x2efc2fd41a58c3e 0x3c3838b6909ca 0x2cec0ce81a3034a 0x1940ce813302b6))) (q (q (w 0x30920d1c0e108d6 0x3ca0d2cc2f09c2 0x5640d28a531306 0x4cc0d18bff16d2) (w 0x11ac032819d01c2 0x56603c8a7c8267 0xcd40d1c6550079 0xddc08b80930dd6)) (q (w 0x163418c8145060a 0x2da4271803f02b2 0x1e42c48bdd021e 0x19342cb89dc828b) (w 0xf340bb84d90386 0x23842be804b14a6 0x51461784e316d2 0x11ac032819d009a)))) (q (q (q (w 0x4cc070807917ba 0x2dbc08b81a2828b 0x1bc64a837b01b6 0x211c2358065033a) (w 0x24c03c8373066a 0x5141cd8923062a 0xf20acc13301c2 0x5cc21a81c1125a)) (q (w 0x1f944f181770c4e 0xc1c18a809302b2 0x1bc1cd88471246 0x4cc03c8bdd028a) (w 0x11ac032819d01c2 0x1004221832a8267 0x94c47580a6828b 0x8bc29081b5030e))) (q (q (w 0x29c17484a4814f 0x184c01e816b02de 0x7ac40440a78f16 0x69c124816b014e) (w 0x5ac174816f0492 0x56659b8a38814f 0x5240ac811912f1 0x1864153829f022e)) (q (w 0x73c31387890036 0x6640e2817f03a2 0x5bc0da80a70cbe 0x29e3c5816b05d2) (w 0x16320acc3830d71 0x4e430f416b887e 0x61646081848347 0x69643784e10741))))) (q (q (q (q (w 0x29a0e0c9310cd9 0x146417141c58026 0x191412d8962839f 0x1b1c27086ea83a3) (w 0x1c3c27086d283d7 0x110c275825683db 0xcb42fd41f183d6 0x87e50a8a828433)) (q (w 0x1742110c2a70539 0x91e3458c3d0cfa 0x6a458280a30ce5 0x258c5fd85330a22) (w 0xb8a051c66d0ea2 0x6c00b85fd00ca 0x97e05a801684b3 0x4d45be427b8036))) (q (q (w 0x9405a413588d6 0x5c12c8135043a 0x3342ef41358036 0x9663418486843b) (w 0x30fc07b88590c51 0x1eec060428d8d06 0x96434181210c52 0x139413d40c1826a)) (q (w 0x52407b898316d2 0x4d414686c90182 0x180415681c88183 0x5c37d868100e6) (w 0x30609a80c10036 0x88c07bcbff05c5 0x2dc48685fd0956 0x111c09180790286)))) (q (q (q (w 0x1394114803c8287 0xbac547861f0393 0x50c341801f0f1a 0x2284060801b002e) (w 0x187c27280b48287 0x5240a580ed00f2 0x228400d80170286 0xea45ff80b48287)) (q (w 0x2a3c0218af91186 0x50c3268bbf11a6 0x10e060801b002e 0x50e2d681510be5) (w 0xa362da8753115d 0xa340a888830bf5 0x11c09083dd09ca 0x6c00b80b5009e))) (q (q (w 0xa360218135043a 0xa8620683af1329 0xaa40a884850bf5 0x9ec2728bff0b6a) (w 0x3c146814b00fe 0x10c0608135043a 0xa3630683e884f7 0xb461cb82ad862a)) (q (w 0xb5e2fc85fb0c0a 0x187c18cc7bb152d 0x564024868309ca 0xa32195c4e509c6) (w 0x16d42df8753072e 0x56419582d702a2 0x5661ee84e509c6 0xa362df81510c09)))))) (q (q (q (q (q (w 0xab4059840d0039 0xf416586c28167 0x30417a8c7f0d8a 0x9ec0ac80b4855b) (w 0x4d410e801b002e 0x182a021c0430182 0x170a0acc5c502a2 0xab213dc60902a2)) (q (w 0x2a243e680d30076 0x87400d801705d2 0xee0218b69026a 0xab60b780a7099d) (w 0x11741a9834913aa 0x260c3418413026e 0x275407982e285af 0xf422881e50a42))) (q (q (w 0x260c16b847b08fe 0x6ca16bc6830092 0x8f61ee8329047a 0x84c1468743010d) (w 0x56411e827b0956 0xec16b8143007a 0x10c5b4801b002e 0x110423f8135043a)) (q (w 0x8f600e80c108f6 0xf40858b5f010d 0x6c40ac828d0217 0xb5c20a827b0286) (w 0x4d410e801b002e 0x10c5b4803b047a 0x42c0a141b18182 0x10540ac828d04f6)))) (q (q (q (w 0x5c09a821d05ae 0xe740218b690036 0xec11e81370362 0x2d4441a410b8182) (w 0x2e7c1088077003e 0x2da401d810b18be 0x181201dc0c10086 0x942021c60b010e)) (q (w 0x6ac16a408789c6 0x5a060c28b021a 0x4ac421410b856a 0x11dc42b413585b2) (w 0x914088810d0836 0x3943b588c105b2 0x50e01d828502f6 0x2ebc05582bb0181))) (q (q (w 0x11c072817902e6 0x2102060c76d0ed6 0x30415d81350256 0xb740e9876b0f9a) (w 0x3063b680e505b2 0x4ae1b6836b06b5 0x22c05283c501ed 0x45434040a596d2)) (q (w 0x4ac05288df104a 0xa8c16981db03b2 0x148408b876b008e 0x50c060828b0022) (w 0xfd400d8017007a 0x1f3406f804507f2 0xc0422c80e511fe 0xec5d7876d016e))))) (q (q (q (q (w 0x814095808a814b 0xb6c5d181d703aa 0xfe40228459014a 0x2dc06f830111fe) (w 0x1dac0238baf0022 0x50c060828b0eda 0x29601d80e50f9a 0xc0402481ad0979)) (q (w 0x7e07287cd003e 0xb2c1ff881d0049 0x10ec1da83f507f6 0x189c00f86290886) (w 0x1e2408b82db0246 0x50c060828f0b22 0x1dac02380a5007a 0x7e01d80e50eda))) (q (q (w 0x961808b430c51 0xadc5b484e50c3d 0xf243148a7f00f2 0x2a6c1e1847b05f6) (w 0x3943138025128a 0xa8c012c513008e 0x2943c48591003e 0x1dac02380c1051e)) (q (w 0xf4290803b0eda 0x7e0a1801b002e 0x1daa024caaf07d5 0x7e01d801f0f76) (w 0xee1fb894507f1 0x2f42d781510be9 0x7d40d483ee814b 0x56c30440c183e6)))) (q (q (q (w 0x2da409c85190fa2 0x107461280e514fe 0x48c05b807913b2 0xf400f810308ae) (w 0x7c08180e5029a 0x4ae28c825081bf 0x139420e86f9007a 0x1dac03c8c2513b2)) (q (w 0x18409180b701be 0x39422b8a7f16d2 0x309206fc01f0206 0x115c53f8b690392) (w 0x5c00f810301ca 0x18406f8b3716de 0x7c08180e508ae 0x37c035814c81bf))) (q (q (w 0x7c08180e508ae 0x166a09ac25901bf 0x50e00f80e50456 0x14844ec83bf0345) (w 0x29fc01e841116d2 0x50c57380170632 0x276115809c82a3 0x4d406f801f02a2)) (q (w 0x50a0a8c0df177e 0x4d406f8159977e 0x118209ac15108c2 0x6ac01c415182b2) (w 0x33a01cc09f0142 0xd4401c409f8242 0x15404f8455117e 0xc64072814300d6))))))) (q (q (q (q (q (q (w 0x37c00f809c80ab 0x27e08f838c813b 0xc6430f84e504bd 0x27c5738a7f16d2) (w 0x17e0a8892700be 0x236c1ab86830559 0x249c18c809d00be 0x37c09a815100aa)) (q (w 0xc14189804480bf 0x1a0c30c822b0f9a 0x1544938319003e 0x96402f80df026a) (w 0x1a0c1c8405581be 0x394639801f0632 0x37c02a801f1546 0x11ec44f81fa80ab))) (q (q (w 0x57454e405f826e 0x1a442d987cd0602 0x7c1ee82ed001e 0xf2c022409d8632) (w 0x27e07283010eba 0x27c067c0a50199 0x4dc23d801f00be 0x57433a409f813a)) (q (w 0x16c15040df8b5a 0x186202dc4170242 0x105c05f805b1586 0x7c22986830902) (w 0x29405f405b8632 0x33a05fc01f082e 0x2fc23f40cf803e 0x2fc02d83e8817f)))) (q (q (q (w 0x254068405b813a 0x116c20b876d0ed6 0x5dc0b9815d0006 0xc6400f8619002a) (w 0x2702001c683013a 0x27a00ac76d0552 0x29f4020801508a6 0x16c0018121187e)) (q (w 0x2dc1804003813a 0x1dac0a480470246 0x15400180cf01ca 0x2bb40bb82948007) (w 0x1f141df8111006a 0x7c1ac89d9079e 0x105c1f9882d0632 0x5620b847f01ca))) (q (q (w 0x3cc01ac9a116d1 0x16e30f80a709ca 0x17d435087430d45 0x252430440958cea) (w 0xebc0c1809502a6 0x7c009847d0882 0xb2c3c4409d882a 0xf404e859100b6)) (q (w 0x33418c847f082a 0xd3c01c409d802a 0xbac18c8413026e 0x27403c8a8f08fe) (w 0x20642674015802a 0x20340b780a702ea 0x31fc1d4831906b2 0x1384576810a813b))))) (q (q (q (q (w 0x1b143f88c8d0026 0x26dc04e840d026e 0xe641d4839f074a 0x560018055002a) (w 0x5c00f81cd09e5 0x97a00fc00b15da 0xc00a800b15da 0x5400f8b6917fe)) (q (w 0x7e02a80030752 0x104c09b80590071 0x3c18c8c9908fe 0xe6400f403980d6) (w 0x15400180150072 0x5624a84ce8007 0x3ca00fc21516d1 0xb8c01cc4e1007e))) (q (q (w 0xac402f83e880ab 0x5bc5978aa080b3 0x17f4309405f9142 0x2efc02f805b05c6) (w 0x16e57388a10d06 0x262202fc0e105c5 0x23845b4406b81a6 0xdd418383e6813b)) (q (w 0xc6a04fc37908da 0x144c2b240bf8a26 0x33e1048b68819b 0xb8a068cbe717f5) (w 0x117c33f410b8b2a 0x297c21a41118d02 0x4de15383b2826b 0x50e3eb841f1775)))) (q (q (q (w 0x4020a8c2b90dd5 0x208c61a4101895e 0x1c4d941598cfe 0x19ec19286d2800f) (w 0x56e36385fb10de 0x1a02060c0c11505 0x3bc049417b82b2 0x68e1f88b6881df)) (q (w 0x3060ca821f0181 0x11e20d4c6c30359 0x2d22074c0e91636 0x9bc5e341ab93b6) (w 0x19845ed86d28363 0x726349867b0da2 0x3a636880e91875 0x73634088230b39))) (q (q (w 0x235a0e9c169153d 0x75e28982a7068e 0x76633d84b50d0d 0x208a0f9c1eb05c5) (w 0x101a0fdc3fb003a 0xfec2008205803a 0xa61e380288413 0x7ec11c80230d01)) (q (w 0x87643788aa842b 0x1a4a115c4e30915 0x204171423d896a 0x9662708250848b) (w 0x176212fca4f0da5 0x9bc173813101ce 0x3a420340e784c6 0x1b2074c6d10802)))))) (q (q (q (q (q (w 0x39c515895d02fe 0x654074802304c6 0x8e60786d10d9a 0x1a4a073c51b0271) (w 0x75c36940e98272 0xa160c180c684f7 0x1a72145c35f0cc1 0x6645b4423d847a)) (q (w 0x85610a86868333 0xa360ca82e70261 0x1c3214acbdb0df5 0x45c0f342a1887e) (w 0x6a60d485ea8553 0x96c161882b17f5 0x2c8c48b897709b6 0x3f441542ad9272))) (q (q (w 0xc8c18b891717f6 0x1a32158c4af12be 0x196215bc67f08ea 0x106412042cb88ca) (w 0x298c1fa42d38866 0x74632281d104b6 0x12e216ac4b90089 0xa044ae42d78832)) (q (w 0x8406886728503 0xad615a868a81a3 0xb6619285071281 0x22d20e9c16f03a5) (w 0xb9e5ee801d081e 0xbb636484e10de9 0x19ea17dc8ef0da1 0x1445b4424d849a)))) (q (q (q (w 0x1bc428986ee8603 0x2a1437843058a16 0x67a189c6ef0bba 0x67e17782f305d2) (w 0xc5e37d8b5f0c01 0xd32191cb5f0ce5 0xc077432b9272 0x1bac1f0860481df)) (q (w 0x1c3427086d08667 0x49c1628564868f 0x4e609c867a824f 0x18a2162c2130955) (w 0xd264798c3f175e 0xd364ad84c91105 0x3e41a184cb12c1 0x77400d834d01aa))) (q (q (w 0x5344d188e10eea 0x70c2cb40d58112 0x20f409184d90682 0x35451a83cd1182) (w 0x1dd404488e11346 0x135c457858c81ab 0x30fc2c640f9862a 0x250456f860511e6)) (q (w 0x70422180f9066e 0x1bd438786870dd6 0x3545b484e3000a 0xeda07cc03d0036) (w 0x22410989a30056 0x22bc54a81d28057 0x3453041d3862a 0x274c0a484310152))))) (q (q (q (q (w 0x30fc3c4811f175e 0x60419b84411476 0x14541b1400d8de2 0x183c58580ff0c72) (w 0x28d42578b6d085a 0x74c274801b001a 0x16446068626801b 0x34c22f83128153)) (q (w 0x47c5d78149163e 0x47e2038c3f0152 0x19fc377844f0bfd 0x250460686088303) (w 0x47c0c081cd045e 0xb0421a411f880e 0x183c58584bf0312 0x12bc5b6842d0336))) (q (q (w 0x320c0c01b146a 0x360e98407023e 0xa1c30083490bbd 0x1b9437d86f916be) (w 0x101c0c0800d0d02 0x3e4015803d03a6 0x2ea006c5fd05c6 0xde408b83350caa)) (q (w 0x64c203814b06ee 0x23cc42c8085004e 0x3601e800d09ae 0x9e010851f0409) (w 0xf205dc0f905c5 0x6c05d80f9804e 0x10b421285ce8177 0xcdc3d98403095e)))) (q (q (q (w 0x199433386730886 0x8400e84070176 0x3601e801b001a 0x126024817f10c1) (w 0x31205dc077148d 0x52c328812308c6 0x3cc0cb80830176 0x1b42062cbff16d2)) (q (w 0x138402186d316be 0x136208fc03f0d06 0x606079897d11ee 0x138436989410bf5) (w 0x60401f86830313 0x9345ff822f16d2 0x148418c846503d6 0x25045d785fa8303))) (q (q (w 0x138436983371656 0x1f40944193807e 0x3144be8ab50af6 0x7c41178b690326) (w 0x11940f5824d17fe 0x3400d8181080e 0x316290800d038e 0x8bc2908a0f0609)) (q (w 0x2da410983868253 0x5d40bb861f09ca 0xfec25d417382e6 0x3b40a480b707ea) (w 0xaca05bc1730d06 0x14843688c3b04da 0x2da44c182c482e7 0x25f4072817309ca))))))))) (q (q (q (q (q (q (q (q (w 0x3142328319016e 0x84c3dc40b7801a 0x5d613c86c682e7 0xa5c02887070779) (w 0x230409484830942 0x13945b4821305ba 0x2dc203815902ea 0x314006801b08ca)) (q (w 0x183c5388434816f 0x101a0acc8dd095e 0x177c31483270d06 0x2da40b980511306) (w 0x2d7c232860109ca 0x1b2437d86f90a26 0x56405b86810dca 0x14601e800d018a))) (q (q (w 0x19843398c630cc9 0x14400d86670cda 0x6c29440b7801a 0x8dc5aa8024818b) (w 0x11cc2e78149029a 0xa8c203840b147e 0xb6c0a2812704c6 0x5cc3388ad505ba)) (q (w 0x13945b481590426 0x110c0108661018a 0x327a012c01b0cca 0x6c333802502b2) (w 0x3405b8673007a 0x2f72006c01b00a2 0xbd41798c7d12de 0x9407980b4804b)))) (q (q (q (w 0x340098009001e 0x1fa4460841e80a3 0x137460888090426 0xba4177801b099e) (w 0x2400780a705d6 0x146028800d0026 0xb9a053c3fb0039 0x22445b440b7861a)) (q (w 0x49e16385ea818b 0x5162f58c930e29 0x2da2053c0a7163d 0x6cc23d41758422) (w 0x11a20bbc41516ba 0x10a089c14b0226 0xc9c5af85e500ae 0x1c3453786eb0e1e))) (q (q (w 0x2da405a84e30d0e 0xf4059840701aa 0x52e0b789ba80af 0x2da20c0c1dd0335) (w 0x6fc5b441938386 0x65e0cb8b688337 0x22a041c08316d1 0x7bc5b4408b83ba)) (q (w 0x6fe1078b688367 0x2da20e1c21316d1 0x6545b441cd83ea 0x1f603e8b68832b) (w 0x2da203bc07716d1 0x81c5b440898112 0x7be0ee882a83a7 0x2da20fac8b716d1))))) (q (q (q (q (w 0x1fa45b4420589b2 0x83e3918b68840f 0x2da2108c32f16d1 0x7740d34213950e) (w 0x9b65448b68834f 0x2da213cca5316d1 0xd145b442b39596 0xc60188b688583)) (q (w 0x2da2163c64916d1 0x29fc5b441bb8376 0xc163b08b6885e7 0x2da2186cbe516d1) (w 0x1eb45b4431397de 0x6360c68b688633 0x2da2197c1dd0a81 0x1f2c5b4433591fa))) (q (q (w 0xd364ee8b68868b 0x2da21a7c89d16d1 0x2edc5b443518782 0xd5e1e68b6886a7) (w 0x2da21acc7bd16d1 0x1ec45b4435b8eea 0xdae46f8b6886bf 0x2da21b6cbb916d1)) (q (w 0xc245b443719346 0x1b60368b688613 0x2da213ec27d16d1 0x29645b443758e0e) (w 0xe1e4c18b6886f7 0x2da21c5c1dd0879 0x82c5b4438d8b2e 0x4f60ee813c8417)))) (q (q (q (w 0x2da207ec0fd16d1 0x25845b44399891a 0xafe15f8b68873b 0x2da2025c04b16d1) (w 0x1e045b44235846a 0xe8624b8b68873f 0x2da21d2c49316d1 0x27545b443438686)) (q (w 0xece4998b68875f 0x2da21dacb2f16d1 0xbc5b4423f847e 0xda61b48b68805f) (w 0x2da2161c2c316d1 0x4045b443b789a6 0x63e0c78b688203 0x2da21deca1116d1))) (q (q (w 0x1fbc5b4421f843e 0xf064858b68877f 0x2da2087c10f16d1 0xb145b44135826a) (w 0xae0158b68858b 0x3042024c1dd0091 0xa045b441dd83ba 0x2ee05d8b688503)) (q (w 0x2da2060c0c116d1 0x22345b4428d851a 0x8e0118b688787 0x2da206ac0d516d1) (w 0x2c645b4417382e6 0x2400781c4878b 0x24e0018092838b 0xaea077c0ef00a1)))))) (q (q (q (q (q (w 0x28428081db025e 0xe6c11184091182 0x107a050c07913a6 0x1dc05d88c106e2) (w 0x1e2a025c04b02ea 0x45413c8baf070e 0x3ca04cc6810132 0x2ebc13c810f0602)) (q (w 0xc9c30085df070e 0x1bec28986e516be 0x24c07780e10df2 0x1440258099007a) (w 0x24c291805e8133 0xbc06a81c70096 0x14404985230132 0x50c1ab402f807a))) (q (q (w 0x17e1e2883d0632 0x9540708bb31249 0xc5ff86eb0dea 0x138c01e80510126) (w 0x38204cc02f01de 0x2ee340867b0142 0x19405081550bb1 0xd241e8411581c2)) (q (w 0x45437c86fb0d92 0x1b1a08ac0510126 0x1b92050c0a1043a 0x384097c6f9062e) (w 0x26405d81150142 0x14404980ef09ca 0x163204cc03d005e 0x179430281211676)))) (q (q (q (w 0x384032894113a6 0x1bd400281c10e1e 0x138c5ff86eb0d0e 0xf404c815901de) (w 0x1601780510036 0x32003c7d7000d 0x6c00280170cbe 0x361478b94800b)) (q (w 0x93427180d50079 0x812017c0b50d0e 0xebc079897d11ee 0x2ffc117854d023e) (w 0x1434061405183d6 0x15c0d281eb00a2 0x8bc05a80050036 0xe42fd4051805e))) (q (q (w 0x44c4a0808300fa 0x7b40f5817700be 0xe600280d50096 0x174025c9410c09) (w 0x138c5ff870f0dd6 0x14006803d0072 0xbc01e822f00a2 0x136c00a400d816a)) (q (w 0x89c214837d0162 0x25d423e8769015a 0x92c5c44015872e 0xaac0248181002a) (w 0x2cc1cb802b108e 0x1ea015c0050036 0xd44105819b09ba 0xb740d68237106a))))) (q (q (q (q (w 0x140e188c105b6 0x16418e8206805f 0xe8c01782c5052e 0x5cc16e88c109de) (w 0xac002801b0386 0x30c19385d8805f 0x2d7c2fd805902aa 0x1b4443786d30d8e)) (q (w 0xac01784e50cf6 0x1400680b50036 0x90423d402b807a 0xac017c4af05fa) (w 0x612006c005001a 0x67c0e182070632 0x1abc5af85f9034e 0xbbc00d803d0d86))) (q (q (w 0xae35f82e90012 0x269c0d380d501e5 0x4c33c802b007a 0xbbc00482e9001e) (w 0x3600d80b5001a 0x17c432c87430ce5 0xf427e847b0882 0x1400d800d0032)) (q (w 0xae006801b0ce2 0x19b406a80270a61 0xac339803d02b2 0x9e006801b0cb2) (w 0x9c14582d904a1 0x196401e86650ce6 0xac0ac80190be2 0x16002801b001a)))) (q (q (q (w 0x5c2006c2d90cc9 0x8fc10940018002 0x9e22686088037 0x6a015c005182d) (w 0xdd413c8c15175e 0x182a01cc16100ea 0xb82024c26b089a 0xe601c81c5006a)) (q (w 0xdd43148baf08ad 0x1c52028c6b304f2 0x36c30c4057978e 0x30a02fc279031e) (w 0x1a4402c81ad129a 0x1d61348c9080cb 0x9e42d6878d06a5 0x19d408e806102c6))) (q (q (w 0xdca030c0050d02 0x145443c407b8982 0x177415e85370a72 0x26615e82d505ee) (w 0x174463080d70221 0x28634082490186 0x49c08789af0c15 0x2c637d86f10776)) (q (w 0x2ee2fa810f10d5 0x169a058c0b10d19 0x2f1c13182690132 0x167204cc26d0d2e) (w 0xe0c0e540d598c2 0x9a40de40db86ba 0x1410a867481c3 0xe64076821281df))))))) (q (q (q (q (q (q (w 0xc541cf80890422 0x253404f84628223 0xcdc3e9810f0ba6 0x1a8434c86970802) (w 0x1bba04fc0890492 0x1822089c6e502a2 0xeec1c989af0572 0x44e12480c30226)) (q (w 0x44c300807312c9 0x15645e380b080e7 0x30c04f8073021e 0x1412485fd01de) (w 0x1cc0cf811080e7 0x17e1c3805e80e7 0x27e34e82590d25 0x762077c6830295))) (q (q (w 0x4462fe807304a2 0xd1c1358bc703d9 0x1cc0ec809f0222 0x3ba039c0050bfa) (w 0x27e0cf83af070e 0x7ac1a38b5f03d9 0x76404f804305c6 0x1cc2fe819f0166)) (q (w 0x43c1ec85d080e7 0x17cc0d5868c813f 0x17f4171824d013e 0x19d434580730186) (w 0x94204fc0050492 0x1334189404d809a 0x2741da83c3032e 0xe1c13c80fa81df)))) (q (q (q (w 0xbec1f285d881f7 0x17941128af28223 0xeec07d811109c2 0xe1c077834703d6) (w 0x122088c2510492 0x9e0888027178e 0x43c52289410e29 0x214413586ef068e)) (q (w 0x8bc0268251004e 0x30c00285fd013e 0xdb2013c24900e6 0x13c0c98205071a) (w 0xbb2024c35b01de 0x93415a404d8266 0xc9c047404f8092 0x1ce1a380fb034a))) (q (q (w 0xd4c55a80af0245 0x27e00180bd05e6 0x6940f683250085 0x13c05a807303d6) (w 0x9e01380930092 0x91c3b682790f19 0x30a027c6810bfa 0x1a2c340804f0636)) (q (w 0x13e00282490472 0x13c0c18b410be5 0x1a2c33a868d0a26 0x30a027c0050d02) (w 0x9241d286a3017e 0x1cc02f855880e7 0x1a8a02fc6a10492 0x1a6402f85f5089e))))) (q (q (q (q (w 0x17e02780050d42 0xebc34182a90f11 0xb7a039c3870eda 0xf541cc8315073e) (w 0x16c14a807317b6 0x9e45d7878880e7 0x9ac1108145070e 0xa1412480730186)) (q (w 0x1ce02f804f000a 0x9e431b87c30b21 0x15e02b8851070e 0x3140dd802905e1) (w 0xe041c486d109ce 0x170c18f8379070a 0x31145e3885106ea 0x1c0c37c80570e2a))) (q (q (w 0x13c02f825100e6 0xa601384e90bfa 0x92434c81330235 0xd4c1a781a0809f) (w 0x144551801f006a 0xe61c3804f0072 0x13e22b83750205 0x9c00280290072)) (q (w 0x174414380c28053 0x9240d680590d1a 0xe63458029004e 0x8e401c81830539) (w 0x924002868b0cea 0x19418585d280a3 0x158437840578d42 0x2644127405f8352)))) (q (q (q (w 0x17a2032c05f03ce 0x30c02b806500ea 0x9240d680590ab2 0x1a8c5af869680cb) (w 0x60c06380738bea 0x9c014805100ca 0x250437740af800a 0x19405786090e2a)) (q (w 0x9c0028051045e 0x55c2d640518052 0xe423385f306ea 0x14401380050cea) (w 0x1cc0d680568073 0x15e04982490d42 0x35c0a483bd03d1 0x1564127838701a6))) (q (q (w 0x1712032c249035a 0x17fa057c60b02ae 0x1e4c12840bf9916 0xdd40a380af017e) (w 0xe402b8065013e 0x92401480510126 0x9e01380050bfa 0x302c28984a716e9)) (q (w 0x9c42e86bf0d86 0x1a1a013c0050bfa 0x9c34586750e6e 0x21c34e4029800a) (w 0xa400280270bfa 0x41c0f082288073 0xa4028c02704d6 0x9c2fe82a10072)))))) (q (q (q (q (q (w 0x17f421f86868053 0x4cc3ed4039804e 0x29bc28686ea80af 0xe4117825109c6) (w 0xa404980270bfa 0xa601385fd0542 0x2d4402820904e1 0x1435080270d32)) (q (w 0x17d40d685d28073 0x144c34b8b5f064e 0x2cc06180658d46 0x1a8401c8465100a) (w 0x9c00282490cea 0x92422540398052 0x7ec066868c810f 0x1a2c11c86810cf6))) (q (q (w 0x140e4409f800a 0x1bba05fc4e50492 0x1b4400e83fb1162 0x7e459a401d89ca) (w 0x59c09440c58aee 0x30c5e38265018a 0x1c0c37c8715003a 0x92404f80510c66)) (q (w 0x21c27280390bfa 0x89c3b4401d804e 0xa1c16685d109b6 0x2cc1cb80c30d1a) (w 0x21c27282490cf6 0x9ac014801d004e 0x1d2c41240518072 0x75c002805f0306)))) (q (q (q (w 0x2fc05983970186 0xa4013824900a2 0x14600e80870072 0x25042f481ad0c11) (w 0x30c377871500ea 0x1a2c368822f0166 0x21c272801d00a2 0xa401382490072)) (q (w 0x1a0409982e2803b 0x62c1294039800a 0x57c372405181b2 0x1bec3c986e4810f) (w 0xe405a80930266 0xe6002801d0bfa 0x2d401c81330df1 0xaba01cc01d000a))) (q (q (w 0x19ec3b4868d07f6 0x1a2c11c82b509ca 0x9c00285fd0492 0x2ba04fc0290072) (w 0x1b4c187805f00f2 0x1b1a02fc09309d2 0x144c28682cf04c2 0x17f4032826b00be)) (q (w 0x17e272822f0126 0x1bbc1fd844107f9 0x1b441cb876908fa 0x27c05a84e500be) (w 0xa400e80930072 0x9c0ee8027000a 0x200ec03d0492 0x14414d8b8f036e))))) (q (q (q (q (w 0x65e3826704ca 0x1433a815f0d2d 0xca400f83aa804f 0x133a014c977160a) (w 0xd041cf806d0936 0x133a01cc193061a 0x14617782eb038a 0xe7402fc09d0769)) (q (w 0x1426f80390992 0x1b609386fa80cb 0x1426f803900bd 0xb2a02fc0650786) (w 0xafc1a24065849a 0x11440680f30742 0x27e12d89bf15de 0x23c07d832d180d))) (q (q (w 0xd0c04f80c300ea 0x209414d8117036a 0x1f040f882a71282 0x11940f582ed03da) (w 0x9240028065045e 0x17c26f8051003a 0x17e4b4868080a3 0x1a5a04fc3fb0401)) (q (w 0x2ec34c40af9502 0x26e04d84ce816b 0x26c265849b0399 0x2bc4a080b5054e) (w 0xe405883b5007e 0x7d405b84230186 0x1402f822f0112 0xbd417f801d0492)))) (q (q (q (w 0x14419e83c3041e 0x2a8c08784568073 0x1410780390137 0x14840f9403980a2) (w 0xdac070808e80a3 0x7b40f882a7084e 0x2be1d2846505da 0x1d404780fb0431)) (q (w 0x14423281ed1282 0x8bc05780c3047a 0x1484124800500ca 0x194026846480cb) (w 0x119201cc0050072 0x2026c68709c6 0x6153822f0a42 0x30c05b80851405))) (q (q (w 0xfc38786eb0002 0x138c31686fd0d3a 0x924002804d08ca 0x138c016404d803a) (w 0x13402b8464810b 0x15e07b804d800a 0x15c01c40af8a42 0xa4418840398a42)) (q (w 0x10b405082bd17f6 0x7401c89390656 0x15e40b38a0e80af 0x2c404c846509ce) (w 0xd74274800500ae 0xcac0618939085a 0x26c1248039003a 0x7401c80050202)))))))) (q (q (q (q (q (q (w 0x258c1ed813a8133 0x24e4169825b008a 0x9cc468404585ae 0xa8c257804505fe) (w 0x1422183610306 0x1141d7878c808b 0x1a0422183610306 0x11600286750d1a)) (q (w 0x16741ba83fb0585 0x1a3433f80450142 0x7401c89390d02 0x110c1dc40458132) (w 0xfec07e8b048137 0x1a5c1eb859d097e 0x28634c86a3074a 0xb0c1fa834d05bd))) (q (q (w 0x171205ac0fd108a 0xfec12d8235011a 0x23637d8939016a 0x2d6061815f07ad) (w 0x11412486f1011a 0x7401c80990142 0x27c161408d800a 0x32204fc05b055a)) (q (w 0x4d41aa80bf8b6e 0x132c2ee89770052 0x30c1eb8075097e 0x26c2208817013e) (w 0x27e25782490772 0x3161b5841d0585 0xa9c06280e10bbd 0x23404f86e5016a)))) (q (q (q (w 0x92400280450142 0x11604c801d0072 0xd5455180bf08ad 0xd409a8329180a) (w 0x12fc26589770052 0x264022800307ae 0x7401c84af000a 0xa4414484348053)) (q (w 0x11649c82bd17f6 0x23634c886b0d2d 0x17742f085c90001 0x114036808d00ea) (w 0xcac21680570186 0xe449c8249000a 0xfd2000c029003a 0x15e20e80e5108a))) (q (q (w 0x4014852105c9 0x1b2412b83b880db 0x3a409c82e309ca 0x74002800100da) (w 0x601480390a42 0x1e41c5807b12ed 0x1145518b8b0736 0x1b62578939085a)) (q (w 0x58c0228bad0b59 0x1160028681023a 0x21c03dc13308c9 0x1b41eb8027008a) (w 0xa400080030126 0x7412480050072 0xa600283a48003 0xa406189410175))))) (q (q (q (q (w 0x1a643518697045e 0xa612480050cea 0x66c02f81d306b1 0x22405b40398002) (w 0x2f041ac4045803a 0xe402280c30162 0x4124819b0052 0xadc3404029809a)) (q (w 0x740148b2306f2 0x57c37840398002 0x30c01c8027166a 0x1b64195807103ee) (w 0x74124802909ba 0x2bc03240298002 0x262c5f840398052 0x504013881705c6))) (q (q (w 0xa4c20e81090186 0x234428b83fb0672 0x86c0ea84330762 0x2fb41948071019e) (w 0x12bc59184dd0db2 0x1401480391272 0x5fc290801d0492 0x8f2013c00102f2)) (q (w 0x8a2014c521000a 0xe1c10940398266 0x18043cf8343013a 0x1acc37d86e51282) (w 0x66c030822f0072 0xd740138001000a 0x2a8c06584568073 0xd8c1cd81d50866)))) (q (q (q (w 0x2c8c36c8bed0652 0x1401c81dd009a 0x9c000801d0492 0x1403d81c68073) (w 0x11601c80270a42 0x145c46881090671 0x2a8c22b83b10282 0xca410d81d50866)) (q (w 0x12bc59186d917da 0x9c01c80451272 0x74002800102fe 0x9a45ca85d08003) (w 0x1433a867904c6 0x19d402e8183037a 0x7400080050cf2 0xc601885c4804f))) (q (q (w 0xc201cc4f50d45 0x5f40fb8203066a 0x25042e340318e1e 0x2f1c1318b950bba) (w 0x60c01c803100ea 0x8bc136808900ba 0x127c0618005004e 0xc6124801d0002)) (q (w 0x1a7201cc1050d0d 0x4141994045810a 0x9c117805d008a 0x1484002803103ba) (w 0x74000849f0186 0x11418440278492 0x81424c896c8063 0x85c091847b073e)))))) (q (q (q (q (q (w 0xefc04e835b00ba 0x55c2df404584da 0x17427180630c0a 0xc402281dd08ca) (w 0x127c0618005004e 0x36c124801d0002 0xa4013c001003a 0x9c29081d88053)) (q (w 0x3c02a86a68063 0x11601385210012 0x1d446c84150185 0x10ac0478329075a) (w 0x13612480fb071e 0x134025822f0311 0x8bc028822903da 0xa4022803101ee))) (q (q (w 0x9c00e80010a42 0x9c49c802e804f 0x601e801d0002 0x13ba00ec0df0ba1) (w 0x1762013c3a9003e 0x2aea014c5b502ba 0xb9a017c16f02d2 0x1f1a018c48f05f2)) (q (w 0x26c33240458232 0xe5c0b2404b8ce6 0x18a45df8600809b 0x3ac25840519546) (w 0x196a02acc790c52 0x17e0008005020a 0x433680f90092 0x196122869c80c3)))) (q (q (q (w 0x832036c061000a 0x199c00086710412 0x1413840718002 0x25fc25b40758412) (w 0x122203dc0f51102 0x205c2b389ab1052 0x101c4fa86f1066e 0x21e038820900f6)) (q (w 0x98c2ff8c3f1811 0x21c2278221181a 0x1d403d817b080e 0x2a4361407580e2) (w 0x27d403a800f0026 0x1d6038807b080e 0x21e51788290f39 0xa9c04384450bbd))) (q (q (w 0x1d434c812f0df6 0x1ec0bd89f5000a 0x2cda03ac35d00e2 0xcdc05382c90c6e) (w 0x1bbc37c8ba70776 0x1ec203817b00ea 0x1c601e807113ea 0x8402f87690cd9)) (q (w 0x19bc00080710092 0x8ac343405f8002 0x1a74040848a80eb 0x1fc517407b800a) (w 0x20601f858d0bca 0x1ec082870f0362 0x67c059840700ea 0x17c4fa80710092))))) (q (q (q (q (w 0x5413f83ee80eb 0xe0c4808c090676 0x561cb89ab06ba 0x1433a81af0539) (w 0x17745af85c6810f 0x21c449640898bd6 0xb340eb84c50de2 0x1cc044826f080a)) (q (w 0x544148183010e 0xb444d584070912 0x27d403a83970706 0x17c038835d000a) (w 0x2443e3405f807a 0x26ac2c888290c12 0xf41cb89f50dde 0x1c542038bdf0e1a))) (q (q (w 0x1a2c03880490166 0x19c435f80050d42 0xc0c02fc00100be 0x1c4059859480e7) (w 0x17e03986bf00be 0x1e405c8a2f0205 0x30fc0a5407181ba 0x40a039cc791052)) (q (w 0x328a03ac4570662 0xe4424884890736 0xd7403a8829187e 0x10fc040408798f2) (w 0x24c024807b02a6 0x10c001859518f2 0x5c0cf8073007a 0x1c32021c00100be)))) (q (w 0x24c0248043010a 0x7ba021c05f007a 0x122460480151136 0x13419d89ab00f2) (w 0xd7402183970706 0x5c0438c790092 0x56002805f0002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,55),(1,1761313),(2,193),(3,7896134304038517014694),(6,55010737014475636372586525),(8,98967590600851),(10,2031823),(11,12214255649),(12,123707273224246),(13,554655777586308998395140096033),(14,864774701002997793),(15,132503030603822),(16,119309226369078),(17,337599989004101260354532846389144353882144),(18,131956429414595),(19,1085491218274721838),(20,7600743184681767804961),(21,7919747119),(22,7718420567),(23,9187564022879979913350),(24,1121514518608363662),(25,7382687803),(26,132502560841774),(28,1080928786117509167),(29,118210788769938),(30,114),(31,16107331696),(34,4612203982418153529373),(36,1695790),(37,616566984059802886039759405088),(39,72846045646930320950673441),(40,554655171647659662982215114780),(41,12281446446),(42,67707483715257492568801313),(43,136905372655769),(44,1085491219684409501),(45,14429692049),(46,1121520016166502557),(48,16107823286),(49,123708950937745),(50,1080969475967074368),(53,7342484249757830807639),(54,131955287834688),(55,132505043869835),(56,8265073695710142529569),(58,8265073695710143283233),(59,9731956782),(62,9597706286),(65,9597673518),(69,7600707155339020124207),(73,704545),(74,9150449837458017976384),(75,547234787217611050929297162374),(77,616566981956874075930924376096),(81,5050854839441391860795375176343606),(82,7084252369418885275673),(86,132506252288153),(92,100615851221056),(94,702645114417717281),(96,100615381434414),(103,132503030833198),(104,616566984059883950833052074016),(106,64683139722584354393112608),(109,136905372737743),(115,66526292598831),(116,927847084273958959),(121,8855364977177434046575),(123,131955220725807),(127,75263307048902610673074263),(129,1008911880117485601),(130,64878769872943),(133,16644751470),(149,66528171900987),(150,58035080944080241179099169),(152,7158165463545855164550),(155,58639654322652572859981856),(158,58033752512762662923583502),(159,4462655056206179551408873255616652),(165,9150666031132933439622),(173,136353267548238),(181,8855094756801476739119),(182,873796743799586950),(183,124804368777350),(187,9187559536327413842064),(192,819747502366441519),(193,12886179901),(198,1085468126920122414),(202,12282290222),(204,124258102992942),(205,11611234350),(206,1008911879848075288),(207,16644964547),(208,873792346491412614),(209,55313890563358362696007712),(214,1085491218274820249),(217,96768433111086),(220,132506252443793),(223,132503030800430),(231,8121114734),(232,75264524570034778722926742),(241,510089329237113153976527224864),(242,1085491219483205826),(246,131955220775023),(256,114905475383328),(258,11141210158),(259,132504440086574),(261,132502762340398),(265,7157994304219489812526),(271,100617461874734),(278,136901480054953),(280,8855364976076176875535),(281,12081062034),(285,9150512881256066572303),(288,136905372704984),(294,131955220668474),(303,62262557694995315713900561),(315,9187523502031762809013),(317,4888575759800539630541728268116000),(318,1085466478256726062),(320,136901479964718),(325,1080977172481302582),(326,7158165463545318260782),(328,136903694557337),(332,1080977168185909295),(335,32989308600346),(344,75264524619585371485241488),(345,8892204436974610825262),(352,80273945772048),(355,7158160942353773314094),(364,4612222010011070980125),(369,966766),(374,1080987069696565344),(377,10067517486),(382,9187564043776003088578),(386,127558516924462),(398,963883583378350214),(400,292766965087731744),(401,55010589422495454047158301),(404,16711819465),(405,136905372655823),(407,968374534997590063),(411,436899747497443360),(415,508960090113040416),(421,98968060395688),(423,96766755135534),(425,10335952942),(431,100617260548142),(434,495439944778039310),(435,901207),(436,85221480300590),(439,64878568497199),(442,1085474173093027886),(445,1085458779393343534),(451,10537230382),(456,67706930105748257946779681),(458,1121528812259434649),(467,1117024656970113136),(472,1008923428546789520),(473,12282126382),(475,1121528810648805422),(476,616566981956874076480680189984),(480,12282028078),(489,292766964349526048),(495,55313890563358362695893018),(502,1753198),(515,1753174),(532,8892375600152152965314),(533,1121520015293784209),(534,1121528812259614914),(538,1121528810447405224),(539,74961665925842512922214550),(540,436884902009765920),(543,7919771695),(555,1008911880117420065),(560,118211392749713),(567,1121528813467697346),(568,1121528813467484317),(580,9150458859502760444038),(591,136904298913999),(596,292766414593589277),(598,8855446067256674869280),(606,8855450581309045489808),(611,3579078226248617689117),(618,101709188136992),(631,1085491219214647472),(632,72542264287173719743709232),(658,136351656558646),(696,896276804355612686),(697,7600923335263932358715),(704,14027399334),(710,1080944184179867760),(712,1116972981198831736),(714,16644751479),(741,684627416971264024),(778,968374534997622918),(780,864771402066083904),(783,927821796849270862),(787,80273610948698),(788,1008886590141939808),(792,4612122903329330561056),(808,1080987069696835665),(820,1121523862846480534),(926,8855301932278463569979),(938,118209782169742),(973,657604169670803534),(1000,136352327721024),(1003,124806650757288),(1026,927847083804196911),(1035,15033663581),(1044,12282208403),(1046,9187491977385200500881),(1055,105561035759663),(1073,64878568546363),(1083,1080943079768596527),(1088,118211594543254),(1089,118211393175694),(1108,12282282131),(1118,4178532942866069179476275097886752),(1123,55314075418129009113047068),(1128,136904768684244),(1130,67705232969259177191153689),(1140,12349530259),(1158,1121520016703504534),(1170,13892763793),(1175,132506319249577),(1180,16712081603),(1181,14497276039),(1193,13087727702),(1201,136905574195416),(1206,136904768725208),(1211,136905372827856),(1231,101167351947411),(1257,13892796561),(1272,100616455241874),(1273,100615381467271),(1274,1499271),(1275,136903627710614),(1277,65289927052778483911098447),(1303,12282175630),(1304,968374534997680271),(1319,4611978784841914384401),(1333,12282282119),(1361,1008911879848984609),(1386,9150404784419448447030),(1392,4612208489316584267835),(1395,118209782194321),(1398,118209782104209),(1399,75264192533107112520720444),(1403,14832705692),(1414,1121520015293997209),(1421,116010759012502),(1425,136905372598445),(1434,562985691509030944),(1435,12282183833),(1447,136904768422068),(1454,136904298914000),(1496,977343248056573984),(1498,833228057832972320),(1501,1017931177355690127),(1503,10537279627),(1519,4612194960923368480800),(1523,833234654902837280),(1526,136905372442797),(1529,974935),(1530,7084234324780115484736),(1533,136905372663992),(1535,131955220668463),(1537,1116971880411979792),(1538,8265136755452319170704),(1539,927827290380263451),(1540,106664977424522),(1543,136353267245134),(1549,8855446079355061403737),(1556,74957828543627195104747552),(1567,13892821131),(1572,963853891463290969),(1591,12282110087),(1596,13893034119),(1615,16644489335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400306 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x101c28f80390091 0xd9c0494039893e 0x13631886728087 0x110c19b8a2f1835) (w 0x220c21f86eb0e1e 0x31e40b5834100fe 0x140308049095a 0x17c21f803e80bf)) (q (w 0x61c09e405f8092 0xec0338b1b007e 0x3d401884611102 0x153428f8407062a) (w 0x94024800500be 0x9601e801500c2 0x1432d804b0029 0x433380010cb2))) (q (q (w 0xcac0124031804a 0xe545fa404b802a 0x110c0258407066e 0xc400286a30d2e) (w 0x52025c015004a 0x35433f405f8656 0x80407f40618d1a 0x53a033c4e91892)) (q (w 0xd04090837700d6 0x20a41ae879b0c4e 0x26c40b85dd0806 0x10b403080670772) (w 0x31e40258939072a 0xf402f84070a3e 0x12e00a80250062 0x18a40378a4f0b75)))) (q (q (q (w 0x19a45f38b4e80bf 0x1bec257805f01d6 0x1402586810d32 0xc463c80250092) (w 0x24e40174025802a 0x101c28f806c805f 0xc600a8025093e 0xc400a80390049)) (q (w 0x1bac02286048073 0xc402481050e1e 0x127c203851f0072 0x1b0a022c015004a) (w 0x17435c804b97be 0x940248039008a 0xc601e8031002a 0xc400a80db0049))) (q (q (w 0x249446389d2804b 0x20a461f839100aa 0x31e403a8071024a 0x18c58680bc8063) (w 0x10fc35c403980ba 0xf428f80650072 0x5c02480310126 0x9400a80050002)) (q (w 0x9400b803101b6 0x560008005002a 0x400280530cb5 0x41458524804b) (w 0xcfc0114031802a 0x27c41fa803f07f6 0x3d44a981951636 0x42c00a800507ba))))) (q (q (q (q (w 0x8a01cc0250062 0x1401c84e1033e 0x8e0188025002a 0x65410289f50b19) (w 0xc40118039807e 0x101c02d85f08047 0x80c28f82d90b56 0x19cc332863105c6)) (q (w 0x19b414580010cb2 0xc601280150002 0x7dc33d86310da5 0x66c1fd81b3067e) (w 0x87c58d834b07ea 0x9400a819506be 0xc407a80230502 0x7b435381368047))) (q (q (w 0x147c171824d09c2 0x9400a8023080e 0x6544f840238062 0x8142c6404581ea) (w 0xc401180388093 0x199c1d980448047 0x8c17683ed0002 0x13432c4023802a)) (q (w 0x1432d866d03fe 0x8a018c0010046 0x18c438a4039887e 0x14643e881ff0d16) (w 0xe601180050072 0x13600a80f70045 0x1a5c002801503c5 0x97202ac0050d46)))) (q (q (q (w 0x126413b8233176a 0x17607a89f10076 0x1433d85730641 0x2ed44cf405f802a) (w 0x1845d889fa80c3 0x174414805f06fe 0x7fc07a801517fe 0xc4011803900aa)) (q (w 0x101c28f804c8073 0x45c1ef40398072 0x28c457387550e7a 0x3d401f869d10ee) (w 0x19441188364809b 0xf4a02ac6cd17fe 0x13402a8ae70e7a 0x8c07a803b060e))) (q (q (w 0xfc34380050d3a 0xc60188039002a 0xc400a8bff07d9 0x1a41b240318046) (w 0x1b245ff86510b76 0x13625486008073 0x2b9c01d83070071 0x1a0407a804d1052)) (q (w 0x7fc0008667002a 0xc437a80050d32 0x8c5ff83ed0046 0x1f40b64023802a) (w 0xc6060835f0106 0x1222011c0230079 0xe641483870782 0x54000828b05c5)))))) (q (q (q (q (q (w 0x814454814a809b 0x2eea02ac19514d6 0xe1c022821302de 0x65453580151052) (w 0x15cc07581a2808b 0xf0410280450c3e 0x14171824d09c2 0x1340298195002a)) (q (w 0xc4078804880bb 0x1340ca805d007e 0x327a024c01501ee 0x1f42026c04900aa) (w 0x1a2a02ac049000a 0x15401e85191852 0xf2026c049009a 0x136024804d074e))) (q (q (w 0xda42f8800d0cb1 0x10ac07a80ed0246 0x101c00082f306a6 0x101c00a81770a3e) (w 0x8c02680490a3e 0x196c0ff84f0801b 0xde44b680f5094e 0x145ae847b105a)) (q (w 0x101c20a854d0002 0x8c02680490a3e 0x147c2038177001a 0x8c0268049002a) (w 0x2fcc203400d807a 0x19b401f804915da 0x243202ac001001a 0x147c25e840701ea)))) (q (q (q (w 0xfc02a803d002a 0x124026800d0cda 0x662006c0230002 0x1a4433c86b90096) (w 0x3417782e90cbe 0x1222006c001000a 0xb1a011c829177e 0xbcc0ca8077040a)) (q (w 0xfc5ff8042807f 0x54000800d002e 0x2f40718030807f 0x65402980391152) (w 0x2ffc01680928063 0x400b8031002a 0xb601e803f001a 0x28bc47480470261))) (q (q (w 0x142018c283166e 0x49441480b902c2 0x31bc018819d0206 0x4841418c088087) (w 0x10c22b8aa3166e 0x10e0008017000a 0x11200ec0050039 0x74049851f0532)) (q (w 0xb4021803f161a 0x540068001002e 0x2942e9401d807a 0xfc586801d017a) (w 0x5c002802d0086 0xca00ec001001a 0x4c00a800f01e6 0x3404986790012))))) (q (q (q (q (w 0x82c3eb400d803a 0xc141db81950502 0x40688658803b 0x12bc00e8025001a) (w 0x6841a9401d801a 0x17c420584c6805b 0x199c33886650b9e 0xd3c016837b032a)) (q (w 0xd403b8375003e 0x7e012800d0002 0x19943398ad515c1 0xb600086590cce) (w 0xec42c084370639 0x9fc49784c30a0a 0x9f40c682070966 0x87c1af8b1b0022))) (q (q (w 0x814146848901d6 0x27d400680150416 0x9400f802d032a 0x198464f883e8023) (w 0x4400a8001000a 0x20143e8836e803f 0xb600a80050cea 0x1824019c2d90e29)) (q (w 0x146401ac68b0dde 0xa7c0ef8438807f 0x139433d8c070ae6 0x14016803f05c6) (w 0x27d40118011002a 0x1394095402d803e 0xb434086c90df2 0xea016c011002a)))) (q (q (q (w 0x3d41c088290ae2 0x303c601803f0476 0x5417185190b2a 0x7e016801f0022) (w 0x139433d88bd0da5 0x54002801f100a 0x1bea00fc02d0022 0x1a642dd81fd166a)) (q (w 0x44016801f0d02 0x2e404a4011800a 0x840dc8441000a 0x400683a908fe) (w 0x14640118034803f 0xea423f802118de 0x1b42016c001001a 0xb8c272867b04f6))) (q (q (w 0x9c1d4801f005a 0x7e0068011002a 0x794210809708f5 0xb607180ad09de) (w 0x4400680590215 0x18240198862806b 0x1a2c35086ef006a 0x62019c005039e)) (q (w 0x4600880010072 0x196433283230be1 0x135414640198002 0x27d400282050306) (w 0x4400c8025032a 0x81407585908033 0xa941e081950346 0x64304868b0ce2))))))) (q (q (q (q (q (w 0x4600080250022 0x139433d825f0b69 0x7c0198011100a 0x172a008c015000a) (w 0x186416081ad02ba 0x20a41c382130036 0x5c1e0800d000a 0x1402740198002)) (q (w 0x43200dc019001a 0x4b401b80ab04ea 0x1f406781bf0246 0x2cdc0568a2f005a) (w 0x6c01380bd01c6 0x141e08019004a 0x40088017001a 0x165400280e88033))) (q (q (w 0x4400c80150006 0x31bc5df88d48037 0x122200fcaa3033a 0x4008801713e6) (w 0x7c0718b370242 0x4400b8829000a 0xaa00fc01b0002 0x139401440258b2a)) (q (w 0xc4fa8023004a 0x340d6801b002a 0x40088017003e 0x13940ad401b8032) (w 0xb8c00d8019002a 0x4600880030b2a 0x3423880430039 0x15c18e40198022)))) (q (q (q (w 0x60459184a30b02 0x12bc00a8291086a 0x845fd89630486 0x199200dc00d0002) (w 0x13a4002801b0146 0x4423886670032 0x6e0008021001a 0x4010893b080d)) (q (w 0x1984272801b06ce 0x6600c80150002 0x2fb41d88c05027d 0x19a402084351646) (w 0x12bc4fb8191029e 0x3d430a89f10242 0x54414800d00b6 0xec421788d08037))) (q (q (w 0xac425f89770652 0x6c257802f177e 0x3423880050062 0x5400c88290022) (w 0x7200cc01913ea 0xaca00bc001002e 0xedc00180071152 0x5c140801d032a)) (q (w 0xe008800d002a 0x17c415284d517f5 0x1432d86590042 0x22a003c00d0002) (w 0x54197814d0016 0xbf4577400b81ea 0x1b1c04d84490d92 0x19ec2fd85730da6))))) (q (q (q (w 0x14171880509ca 0x6400184af002a 0x10d2002c00d0022 0x19a40e8822d0436) (w 0x1428f840701ea 0x64003800d095e 0x147c203800b0022 0x4400389f5000a)) (q (w 0x10a2001c0030032 0x10c237824115ee 0x4400c84af0006 0x1afa001c03d001a) (w 0x101c49c819901ce 0x24177800d0c2a 0x197c009800f05d2 0x5400186a70002))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h111 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u117 (R u115 Z2843 115) 117) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400306 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,Z2229,Z3952⟩,⟨Z342,Z1429,(R (R Z2487 u80 80) u128 128),(R Z4056 u93 93)⟩,⟨Z595,(R u98 Z1740 98),(R (R Z2909 u119 119) u128 128),(R Z4148 u121 121)⟩,⟨(R u82 Z912 82),Z2020,Z3632,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1227,Z2262,Z3995⟩,⟨(R Z403 u80 80),(R (R Z1473 u61 61) u157 157),(R (R u115 Z2643 115) u119 119),Z4077⟩,⟨(R u79 Z646 79),(R u98 Z1826 98),(R u63 Z3031 63),(R u79 Z646 79)⟩,⟨(R u82 Z997 82),Z2053,Z3868,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1328 82),Z2329,Z4020⟩,⟨Z486,(R u63 Z1562 63),(R u117 Z2732 117),(R Z4101 u126 126)⟩,⟨(R Z723 u80 80),(R u117 Z1894 117),(R (R Z3200 u61 61) u190 190),(R Z723 u80 80)⟩,⟨(R u117 Z1059 117),(R Z2112 u109 109),(R Z3915 u121 121),(R u117 Z1059 117)⟩⟩,⟨⟨Z289,(R (R Z1393 u95 95) u123 123),(R u63 Z2388 63),Z4038⟩,⟨(R u79 Z543 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z2814 63),Z4122⟩,⟨Z796,(R Z1979 u167 167),(R u63 Z3268 63),Z796⟩,⟨Z1136,(R Z2191 u171 171),Z3932,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1212,Z2240,Z3959⟩,⟨(R u79 Z346 79),Z1436,(R u34 (R u18 Z2557 18) 34),(R (R Z4062 u93 93) u121 121)⟩,⟨Z607,Z1751,(R (R Z2933 u61 61) u185 185),(R Z4152 u126 126)⟩,⟨Z922,Z2029,Z3661,Z922⟩⟩,⟨⟨(R u65 Z130 65),Z1231,Z2268,Z4000⟩,⟨(R u65 Z434 65),Z1507,Z2664,Z4081⟩,⟨(R Z695 u142 142),(R u98 Z1836 98),(R Z3092 u188 188),(R Z695 u142 142)⟩,⟨(R u82 Z1007 82),Z2057,Z3900,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,Z2339,(R Z4024 u109 109)⟩,⟨Z497,Z1606,(R u125 (R u117 Z2743 117) 125),Z4105⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1932 98),(R u63 Z3235 63),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1082 18),(R u98 Z2145 98),Z3920,(R u18 Z1082 18)⟩⟩,⟨⟨Z310,Z1400,(R u63 Z2399 63),Z4042⟩,⟨Z548,(R u98 (R u65 Z1689 65) 98),Z2859,(R Z4126 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,(R u63 Z3272 63),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1161,(R Z2196 u171 171),Z3938,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1216,Z2253,Z3983⟩,⟨Z383,Z1440,(R u98 (R u82 Z2586 82) 98),Z4066⟩,⟨(R Z614 u80 80),Z1779,Z2965,(R Z4165 u121 121)⟩,⟨(R u115 Z952 115),Z2041,Z3767,(R u115 Z952 115)⟩⟩,⟨⟨Z159,Z1264,Z2272,(R Z4012 u121 121)⟩,⟨(R u65 Z446 65),Z1538,(R u115 Z2679 115),Z4085⟩,⟨Z707,(R u98 Z1840 98),Z3117,Z707⟩,⟨(R u82 Z1011 82),Z2062,Z3904,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1366 u155 155),Z2368,Z4030⟩,⟨(R Z510 u66 66),(R Z1631 u160 160),Z2753,Z4112⟩,⟨Z788,(R u98 Z1942 98),(R u63 Z3243 63),Z788⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),(R Z3924 u93 93),(R u82 Z1108 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1414,(R Z2458 u176 176),Z4048⟩,⟨(R u79 Z555 79),(R u34 (R Z1729 u2 2) 34),(R Z2884 u184 184),(R (R Z4132 u109 109) u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2006 u111 111),Z3318,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3944,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1223,Z2257,Z3988⟩,⟨Z395,Z1446,(R u115 Z2630 115),Z4070⟩,⟨Z628,(R u115 Z1791 115),(R u63 Z3019 63),Z628⟩,⟨(R u115 Z963 115),Z2046,Z3813,(R u115 Z963 115)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1319 82),(R (R Z2297 u61 61) u173 173),(R Z4016 u126 126)⟩,⟨(R u65 Z452 65),(R (R Z1550 u93 93) u126 126),Z2690,Z4096⟩,⟨(R Z719 u80 80),Z1867,(R (R Z3122 u123 123) u128 128),(R Z719 u80 80)⟩,⟨Z1037,Z2070,(R Z3908 u109 109),Z1037⟩⟩,⟨⟨Z277,(R Z1388 u95 95),(R (R Z2378 u109 109) u126 126),(R Z4034 u93 93)⟩,⟨Z532,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2776 u53 53),Z4116⟩,⟨Z792,(R u98 Z1949 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z792⟩,⟨(R u82 Z1119 82),(R u98 Z2161 98),Z3928,(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1425,(R (R Z2482 u111 111) u128 128),(R Z4052 u93 93)⟩,⟨Z562,(R u98 Z1735 98),Z2904,Z4139⟩,⟨(R u82 Z906 82),Z2011,Z3495,(R u82 Z906 82)⟩,⟨Z1184,(R (R Z2222 u111 111) u123 123),Z3948,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1202,Z2230,Z3954⟩,⟨(R u79 Z343 79),Z1430,Z2488,(R Z4057 u93 93)⟩,⟨Z599,(R u98 Z1742 98),(R (R Z2910 u119 119) u128 128),Z4149⟩,⟨(R u82 Z914 82),Z2021,Z3633,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1228,Z2265,Z3996⟩,⟨(R Z404 u80 80),Z1500,(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z4078 u126 126)⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z1827 98),(R u63 Z3037 63),(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z998 82),Z2054,Z3895,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1329 82),Z2332,Z4021⟩,⟨Z489,(R u63 Z1566 63),(R u117 Z2733 117),(R Z4102 u126 126)⟩,⟨(R u79 Z761 79),(R Z1900 u109 109),(R (R Z3201 u61 61) u190 190),(R u79 Z761 79)⟩,⟨(R u117 Z1065 117),(R (R Z2115 u109 109) u121 121),Z3916,(R u117 Z1065 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1394,(R u63 Z2390 63),Z4039⟩,⟨(R u79 Z544 79),(R u34 (R u1 Z1666 1) 34),(R u63 Z2815 63),(R Z4123 u126 126)⟩,⟨Z797,(R Z1982 u167 167),(R u63 Z3269 63),Z797⟩,⟨Z1142,(R Z2192 u171 171),Z3933,Z1142⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1213,Z2242,(R Z3960 u126 126)⟩,⟨Z349,Z1437,(R u34 (R u18 Z2560 18) 34),(R Z4063 u93 93)⟩,⟨Z611,Z1764,(R (R Z2934 u61 61) u185 185),(R Z4162 u121 121)⟩,⟨Z934,Z2031,Z3670,Z934⟩⟩,⟨⟨Z139,Z1234,Z2269,Z4004⟩,⟨(R u65 Z437 65),Z1509,Z2665,Z4082⟩,⟨Z703,(R u98 Z1837 98),(R Z3093 u188 188),Z703⟩,⟨(R u82 Z1008 82),Z2059,Z3901,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1347,Z2341,Z4025⟩,⟨Z498,(R Z1628 u160 160),(R u125 (R u117 Z2744 117) 125),Z4107⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1936 98),(R u63 Z3236 63),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3921,(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z328 79),Z1401,Z2435,Z4043⟩,⟨(R u79 Z550 79),(R u98 (R u65 Z1692 65) 98),Z2862,(R Z4129 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1991,(R u63 Z3273 63),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1167,Z2200,(R Z3939 u126 126),Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1217,Z2254,Z3984⟩,⟨Z385,Z1441,(R u98 (R u82 Z2587 82) 98),Z4067⟩,⟨(R Z616 u80 80),(R u115 Z1780 115),Z2966,(R (R Z4166 u121 121) u126 126)⟩,⟨Z960,Z2042,Z3773,Z960⟩⟩,⟨⟨Z172,(R (R Z1286 u93 93) u121 121),Z2273,Z4013⟩,⟨(R u65 Z447 65),Z1540,(R u115 Z2680 115),Z4086⟩,⟨Z716,(R u98 Z1841 98),(R (R Z3118 u123 123) u128 128),Z716⟩,⟨(R u82 Z1012 82),Z2063,Z3905,(R u82 Z1012 82)⟩⟩,⟨⟨Z262,(R Z1367 u155 155),Z2370,(R Z4031 u121 121)⟩,⟨Z512,Z1643,Z2767,(R Z4113 u126 126)⟩,⟨Z789,(R u98 Z1943 98),(R u63 Z3244 63),Z789⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3925,(R u82 Z1113 82)⟩⟩,⟨⟨Z332,Z1421,(R Z2459 u176 176),(R Z4049 u126 126)⟩,⟨(R u79 Z556 79),(R u98 Z1730 98),Z2897,Z4134⟩,⟨(R u82 Z901 82),(R (R Z2008 u111 111) u119 119),Z3325,(R u82 Z901 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),(R Z3945 u93 93),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1224,Z2258,Z3991⟩,⟨Z398,(R (R Z1469 u61 61) u157 157),(R u115 Z2636 115),Z4072⟩,⟨Z637,(R u115 Z1792 115),(R u63 Z3024 63),Z637⟩,⟨Z964,Z2047,Z3820,Z964⟩⟩,⟨⟨Z194,(R u82 Z1322 82),(R (R Z2299 u61 61) u173 173),Z4017⟩,⟨Z460,(R (R Z1551 u93 93) u126 126),Z2691,(R Z4098 u121 121)⟩,⟨(R Z720 u80 80),(R Z1875 u53 53),(R Z3123 u128 128),(R Z720 u80 80)⟩,⟨(R Z1046 u53 53),Z2076,Z3909,(R Z1046 u53 53)⟩⟩,⟨⟨Z282,(R (R Z1389 u95 95) u123 123),(R (R Z2379 u109 109) u126 126),Z4035⟩,⟨(R u79 Z539 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u117 Z2782 117),Z4117⟩,⟨Z793,Z1955,(R u63 Z3265 63),Z793⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3929,(R u82 Z1120 82)⟩⟩,⟨⟨Z336,Z1426,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4053 u93 93)⟩,⟨Z565,(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),(R Z4140 u126 126)⟩,⟨(R u82 Z907 82),Z2013,Z3496,(R u82 Z907 82)⟩,⟨Z1187,Z2223,Z3949,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1210,Z2233,Z3957⟩,⟨(R u79 Z344 79),Z1432,(R (R Z2511 u51 51) u53 53),(R Z4058 u93 93)⟩,⟨Z600,(R u98 (R Z1745 u66 66) 98),(R Z2911 u128 128),Z4150⟩,⟨(R u82 (R Z916 u66 66) 82),Z2026,Z3635,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1229,Z2266,(R Z3997 u109 109)⟩,⟨(R Z405 u80 80),Z1503,(R (R (R u115 Z2646 115) u119 119) u123 123),Z4079⟩,⟨Z671,(R u98 Z1828 98),Z3071,Z671⟩,⟨(R u82 Z999 82),Z2055,Z3896,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1331 82),Z2333,Z4022⟩,⟨Z491,(R u63 Z1568 63),(R u125 (R u117 Z2734 117) 125),Z4103⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1905,(R u63 Z3233 63),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R Z1070 u93 93),(R (R Z2116 u109 109) u121 121),(R Z3917 u126 126),(R Z1070 u93 93)⟩⟩,⟨⟨(R Z298 u66 66),Z1395,(R u63 Z2394 63),(R Z4040 u109 109)⟩,⟨(R u79 Z545 79),(R u34 (R u1 Z1668 1) 34),(R u63 Z2826 63),(R Z4124 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u167 167),(R u63 Z3270 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1154 u151 151),(R Z2193 u171 171),Z3936,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1214,Z2250,Z3981⟩,⟨Z353,Z1438,(R u98 (R u82 Z2577 82) 98),(R (R Z4064 u93 93) u126 126)⟩,⟨(R Z612 u80 80),Z1777,(R (R Z2935 u61 61) u185 185),Z4163⟩,⟨Z948,Z2039,Z3756,Z948⟩⟩,⟨⟨Z146,Z1235,Z2270,Z4009⟩,⟨(R u65 Z440 65),Z1510,(R Z2670 u51 51),(R Z4083 u109 109)⟩,⟨Z704,(R u98 Z1838 98),(R Z3094 u188 188),Z704⟩,⟨(R u82 Z1009 82),Z2060,(R Z3902 u93 93),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1363 u155 155),Z2343,Z4026⟩,⟨Z504,(R Z1629 u160 160),(R u125 (R u117 Z2746 117) 125),Z4110⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1937 98),(R u63 Z3241 63),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3922,(R u82 Z1103 82)⟩⟩,⟨⟨Z329,Z1404,Z2446,Z4046⟩,⟨(R u79 Z551 79),(R u98 (R u65 Z1694 65) 98),Z2869,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,(R u63 Z3274 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1176 u95 95),Z2205,Z3942,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1218,Z2255,(R Z3985 u93 93)⟩,⟨Z386,Z1442,(R u115 Z2623 115),Z4068⟩,⟨(R Z617 u80 80),(R u115 Z1789 115),Z3007,(R Z4167 u126 126)⟩,⟨(R u115 Z961 115),Z2043,Z3774,(R u115 Z961 115)⟩⟩,⟨⟨Z184,Z1288,Z2274,Z4014⟩,⟨(R u65 Z449 65),(R (R Z1548 u93 93) u126 126),(R u115 Z2681 115),Z4090⟩,⟨Z717,Z1852,(R (R Z3119 u123 123) u128 128),Z717⟩,⟨Z1023,Z2064,Z3906,Z1023⟩⟩,⟨⟨Z275,Z1375,(R (R Z2376 u109 109) u126 126),Z4032⟩,⟨Z516,(R (R Z1653 u80 80) u95 95),Z2768,(R Z4114 u109 109)⟩,⟨Z790,(R u98 Z1944 98),(R u63 Z3245 63),Z790⟩,⟨(R u82 Z1114 82),(R u98 Z2158 98),Z3926,(R u82 Z1114 82)⟩⟩,⟨⟨Z333,Z1423,(R Z2460 u176 176),(R Z4050 u93 93)⟩,⟨(R u79 Z557 79),(R u98 Z1731 98),Z2898,Z4137⟩,⟨(R u82 Z902 82),(R (R Z2009 u111 111) u119 119),Z3328,(R u82 Z902 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3946,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1225,Z2259,Z3992⟩,⟨(R Z400 u80 80),(R (R Z1470 u61 61) u157 157),(R (R (R u115 Z2641 115) u119 119) u123 123),Z4075⟩,⟨Z638,Z1794,(R u63 Z3025 63),Z638⟩,⟨Z970,Z2051,Z3854,Z970⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1323 82),(R (R Z2300 u61 61) u173 173),(R Z4018 u93 93)⟩,⟨Z471,(R u63 Z1557 63),Z2699,Z4099⟩,⟨(R Z721 u80 80),(R u117 Z1881 117),(R (R Z3198 u61 61) u190 190),(R Z721 u80 80)⟩,⟨Z1052,Z2077,Z3911,Z1052⟩⟩,⟨⟨Z287,(R (R Z1390 u95 95) u123 123),(R (R Z2380 u109 109) u126 126),Z4036⟩,⟨Z541,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u117 Z2783 117),Z4120⟩,⟨Z794,Z1958,(R u63 Z3266 63),Z794⟩,⟨Z1129,Z2170,(R Z3930 u109 109),Z1129⟩⟩,⟨⟨(R u79 Z340 79),Z1427,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4054 u93 93)⟩,⟨(R Z588 u140 140),(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),Z4145⟩,⟨(R u82 Z909 82),Z2016,Z3525,(R u82 Z909 82)⟩,⟨Z1190,Z2224,Z3950,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1211,Z2235,(R Z3958 u121 121)⟩,⟨Z345,Z1433,(R u34 (R u18 Z2551 18) 34),(R Z4061 u93 93)⟩,⟨Z601,Z1746,Z2916,(R Z4151 u126 126)⟩,⟨Z917,Z2027,Z3641,Z917⟩⟩,⟨⟨(R u65 Z129 65),Z1230,Z2267,(R Z3998 u109 109)⟩,⟨Z406,Z1504,Z2647,Z4080⟩,⟨Z674,(R u98 Z1829 98),Z3075,Z674⟩,⟨(R u82 Z1000 82),Z2056,Z3899,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),Z2336,Z4023⟩,⟨Z492,(R u63 Z1571 63),(R u125 (R u117 Z2735 117) 125),(R Z4104 u109 109)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1911 34),(R u63 Z3234 63),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1076,Z2117,Z3918,Z1076⟩⟩,⟨⟨Z300,Z1399,(R u63 Z2396 63),Z4041⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),(R (R Z2829 u51 51) u53 53),(R Z4125 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u167 167),(R u63 Z3271 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1158,(R Z2195 u171 171),(R Z3937 u121 121),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1215,Z2252,Z3982⟩,⟨Z382,Z1439,(R u98 (R u82 Z2583 82) 98),Z4065⟩,⟨(R Z613 u80 80),(R u115 Z1778 115),(R (R Z2938 u61 61) u185 185),(R Z4164 u126 126)⟩,⟨(R u115 Z950 115),Z2040,Z3765,(R u115 Z950 115)⟩⟩,⟨⟨Z158,Z1248,Z2271,Z4010⟩,⟨(R u65 Z443 65),Z1516,(R u115 Z2678 115),(R Z4084 u109 109)⟩,⟨Z705,(R u98 Z1839 98),(R Z3096 u188 188),Z705⟩,⟨(R u82 Z1010 82),Z2061,Z3903,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1364 u155 155),Z2345,Z4027⟩,⟨(R Z509 u66 66),(R Z1630 u160 160),(R (R u117 Z2749 117) u119 119),(R Z4111 u121 121)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1938 98),(R u63 Z3242 63),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3923,(R u82 Z1107 82)⟩⟩,⟨⟨Z330,Z1413,(R Z2456 u176 176),(R Z4047 u121 121)⟩,⟨Z554,(R u98 (R u65 Z1695 65) 98),(R Z2883 u184 184),(R Z4131 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),Z3317,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2211,Z3943,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1222,Z2256,(R Z3986 u93 93)⟩,⟨Z389,Z1444,(R u115 Z2624 115),(R Z4069 u109 109)⟩,⟨Z618,Z1790,(R (R Z3016 u121 121) u126 126),Z618⟩,⟨(R u115 Z962 115),Z2045,Z3794,(R u115 Z962 115)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),Z2275,(R Z4015 u126 126)⟩,⟨(R u65 Z450 65),(R (R Z1549 u93 93) u126 126),(R u115 Z2682 115),Z4095⟩,⟨(R Z718 u80 80),Z1854,(R (R Z3120 u123 123) u128 128),(R Z718 u80 80)⟩,⟨Z1025,Z2065,Z3907,Z1025⟩⟩,⟨⟨Z276,Z1381,(R Z2377 u109 109),(R Z4033 u126 126)⟩,⟨Z522,(R (R Z1654 u95 95) u128 128),Z2769,Z4115⟩,⟨Z791,(R u98 Z1948 98),(R u63 Z3246 63),Z791⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3927,(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1424,Z2472,(R Z4051 u93 93)⟩,⟨Z558,(R u98 Z1732 98),Z2901,(R Z4138 u121 121)⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),Z3488,(R u82 Z903 82)⟩,⟨Z1182,(R (R Z2221 u111 111) u123 123),Z3947,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1226,Z2261,Z3994⟩,⟨(R Z401 u80 80),(R (R Z1471 u61 61) u157 157),(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z4076 u121 121)⟩,⟨(R u79 Z645 79),Z1799,(R u63 Z3030 63),(R u79 Z645 79)⟩,⟨(R u18 Z985 18),Z2052,Z3866,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1325 82),(R (R Z2302 u61 61) u173 173),Z4019⟩,⟨Z472,(R u63 Z1560 63),(R u125 (R u117 Z2731 117) 125),Z4100⟩,⟨Z722,Z1882,(R (R Z3199 u61 61) u190 190),Z722⟩,⟨(R u117 Z1053 117),Z2094,Z3914,(R u117 Z1053 117)⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),(R u63 Z2385 63),Z4037⟩,⟨Z542,Z1659,(R Z2805 u126 126),(R Z4121 u121 121)⟩,⟨Z795,Z1961,(R u63 Z3267 63),Z795⟩,⟨Z1133,Z2183,Z3931,Z1133⟩⟩,⟨⟨(R u79 Z341 79),Z1428,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z4055 u93 93) u109 109)⟩,⟨(R Z590 u140 140),(R u98 Z1739 98),(R Z2908 u119 119),Z4146⟩,⟨(R u82 Z910 82),Z2019,Z3613,(R u82 Z910 82)⟩,⟨Z1191,Z2228,(R Z3951 u109 109),Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
