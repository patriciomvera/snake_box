import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15637881001) (lf 7583965201) (lf 3326211)) (node (lf 113811198697611) (lf 132503030849681) (lf 4501428942933745877066) (lf 131951865233436)) (node (lf 118208171532423) (lf 12416524441) (lf 1062978719843958954) (lf 12482986042)) (node (lf 423355409148067854) (lf 811075) (lf 139104664576213) (lf 423355409148067854))) (node (node (lf 13356032135) (lf 129204361715851) (lf 133604958691475) (lf 3178861)) (node (lf 114910844559503) (lf 63225878470707) (lf 778327) (lf 138549069316126)) (node (lf 101715094446217) (lf 35738222026805) (lf 139104127393965) (lf 835651)) (node (lf 35736342732825) (lf 14564270279) (lf 16376463544) (lf 35736342732825))) (node (node (lf 11476787339) (lf 15906218125) (lf 14832803989) (lf 9664413712)) (node (lf 10403094675) (lf 12685058227) (lf 15705333922) (lf 16107462768)) (node (lf 50031738740763) (lf 139100906021021) (lf 4722875450107926216784) (lf 835674)) (node (lf 864779649745649816) (lf 113263389532298) (lf 68727731888189) (lf 864779649745649816))) (node (node (lf 17043571204107) (lf 792729753094504590) (lf 118211594469526) (lf 10201382936)) (node (lf 954862087519248530) (lf 531454995955236886) (lf 132506789159081) (lf 12482723894)) (node (lf 121508719763613) (lf 1532063) (lf 4501537042520553046066) (lf 138554706460786)) (node (lf 1417385) (lf 4058707078566841499718) (lf 1056863) (lf 1417385)))) (node (node (node (lf 1204363) (lf 58827026571307) (lf 114912858284177) (lf 3227941)) (node (lf 6420178585566483398790) (lf 106114751733905) (lf 1810525) (lf 95668115193886)) (node (lf 963857191877664902) (lf 67623924883483) (lf 1941613) (lf 133053390143546)) (node (lf 10671579279) (lf 1745101) (lf 16443416757) (lf 10671579279))) (node (node (lf 92919001391241) (lf 8633859947400709554314) (lf 133055135768722) (lf 3187075)) (node (lf 114910844690577) (lf 102816485367955) (lf 6376087631) (lf 1335350)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 7584211051) (lf 128656685744206)) (node (lf 4362346525) (lf 15638077641) (lf 134155989614776) (lf 4362346525))) (node (node (lf 13624500363) (lf 61026184060971) (lf 65426915254295) (lf 133050571571216)) (node (lf 12013723795) (lf 16443187381) (lf 65427989127207) (lf 102266258800686)) (node (lf 102814874558603) (lf 139101174472877) (lf 132507057856721) (lf 16912449626)) (node (lf 319523) (lf 14832738507) (lf 139104664527069) (lf 319523))) (node (node (lf 25840603750411) (lf 62125695688721) (lf 5973286937) (lf 138548666662936)) (node (lf 30238650343447) (lf 35737953558569) (lf 61030211084363) (lf 14362001462)) (node (lf 6936696433977169445004) (lf 576496490458316848) (lf 134706483585203) (lf 6936696433977169445004)) (node (lf 56628003282983) (lf 114912858300615) (lf 974959) (lf 56628003282983)))) (node (node (node (lf 2617368583) (lf 58827831861259) (lf 1080978823360118984) (lf 3309875)) (node (lf 79724190736521) (lf 7084346957107568115856) (lf 8389369885) (lf 10603749406)) (node (lf 48932092911641) (lf 549471593488007194) (lf 132507057873101) (lf 12885639232)) (node (lf 18144022470681) (lf 56630151012359) (lf 7986896951) (lf 18144022470681))) (node (node (lf 1138699) (lf 11879686315) (lf 14564368595) (lf 86871082516496)) (node (lf 7674638256168252850316) (lf 837768498751226002) (lf 6375989279) (lf 13825761358)) (node (lf 7969822190145161560200) (lf 68723839311901) (lf 7449960551) (lf 14362034262)) (node (lf 4362346513) (lf 8560262142083443769480) (lf 8389615675) (lf 4362346513))) (node (node (lf 95118293049483) (lf 495422350444281894) (lf 4353854987594686316566) (lf 10939990040)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 4353927054535982596134) (lf 117659421818926)) (node (lf 837755303000948874) (lf 7084401006900703232156) (lf 132506990739664) (lf 16107044966)) (node (lf 1368227) (lf 15906513101) (lf 139104597410012) (lf 1368227))) (node (node (lf 96216999387275) (lf 62126769446929) (lf 14564384969) (lf 10469425180)) (node (lf 30238650327047) (lf 35737953443865) (lf 4501501009324950503466) (lf 15704342582)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 134156727763122) (lf 8117414155484147122316)) (node (lf 92370185240710) (lf 936862535504150670) (lf 1056893) (lf 92370185240710)))) (node (node (node (lf 10134610055) (lf 102815948431499) (lf 63228026216531) (lf 3293509)) (node (lf 97316511015049) (lf 8855301943827497287824) (lf 121510263619740) (lf 10604036126)) (node (lf 101715631349911) (lf 12550824107) (lf 130307900154029) (lf 133053792796736)) (node (lf 2214846489) (lf 118211393151111) (lf 16443580633) (lf 2214846489))) (node (node (lf 10403029131) (lf 11879686285) (lf 14832836821) (lf 102264245534736)) (node (lf 3422740499) (lf 1089973376418857106) (lf 576512435524599840) (lf 1335386)) (node (lf 50029859676187) (lf 103916399665309) (lf 7449927727) (lf 131955757547606)) (node (lf 88521223381137) (lf 113813212455051) (lf 8255266907) (lf 88521223381137))) (node (node (lf 112711552966797) (lf 11879702699) (lf 118761685926086) (lf 105563317338136)) (node (lf 99516339658901) (lf 65424633258007) (lf 1908841) (lf 128654538260526)) (node (lf 103914386186389) (lf 1581243) (lf 1085497268139327664) (lf 133056611369066)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 1139544861982818492) (lf 10773348927599370633250))) (node (node (lf 96217938927759) (lf 97318524493969) (lf 14564270233) (lf 117658213859356)) (node (lf 87421443301511) (lf 12416622745) (lf 130307900137643) (lf 105565599039546)) (node (lf 3468132018089646800910) (lf 869298094524989600) (lf 13724904574675183108148) (lf 3468132018089646800910)) (node (lf 12416589993) (lf 1712209) (lf 1056833) (lf 12416589993))))) (node (node (node (node (lf 1138823) (lf 15637749897) (lf 132505178595533) (lf 3350935)) (node (lf 113810124955783) (lf 106114751766673) (lf 4501428942933745877018) (lf 133051376877596)) (node (lf 711652314142883974) (lf 864792845361676440) (lf 129758144315562) (lf 12483084346)) (node (lf 10805829783) (lf 11953940565911115726914) (lf 139104664576181) (lf 10805829783))) (node (node (lf 7305658333200028598407) (lf 129205167022219) (lf 133605092909203) (lf 3342701)) (node (lf 97316510998665) (lf 63225610002451) (lf 778319) (lf 11677319203)) (node (lf 119307280490633) (lf 35738222026797) (lf 1080994218401956012) (lf 117661569302606)) (node (lf 2214830105) (lf 15638012103) (lf 16376332472) (lf 2214830105))) (node (node (lf 13624270987) (lf 8707709976289488486540) (lf 16443416725) (lf 9664512016)) (node (lf 12013707411) (lf 16443154611) (lf 16242204834) (lf 16241680498)) (node (lf 87421711769747) (lf 106115557138589) (lf 4722875450107926216752) (lf 15704342618)) (node (lf 864779649745649808) (lf 128656552321162) (lf 4722929499901061333084) (lf 864779649745649808))) (node (node (lf 25840603766799) (lf 1450033) (lf 1777753) (lf 128653061865496)) (node (lf 1237015) (lf 1515577) (lf 15638012073) (lf 12885426230)) (node (lf 103914386137229) (lf 1433759) (lf 4501537041969656250418) (lf 103914386137229)) (node (lf 1482921) (lf 4058707078566841499662) (lf 1007735) (lf 1482921)))) (node (node (node (lf 1335435) (lf 58827831877675) (lf 132505178595473) (lf 3309861)) (node (lf 7600842271574581174410) (lf 132504104607913) (lf 8389369947) (lf 10603642910)) (node (lf 963857191810515078) (lf 549472143847866410) (lf 68727060930667) (lf 138550948364346)) (node (lf 10671546511) (lf 14228750536) (lf 1135041812513849524) (lf 10671546511))) (node (node (lf 110511187435657) (lf 8633913990596238000266) (lf 133055269986450) (lf 3219847)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 6376087583) (lf 12483584058)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 7584211047) (lf 131955220676686)) (node (lf 35736342700049) (lf 15638143177) (lf 8389615731) (lf 35736342700049))) (node (node (lf 7453250302387237781643) (lf 61026184060943) (lf 4353854988144777773126) (lf 138548129792016)) (node (lf 14161207443) (lf 12685058197) (lf 65427854876711) (lf 105564793733166)) (node (lf 711654513434574986) (lf 139101174472861) (lf 132507057856689) (lf 15704342629)) (node (lf 352291) (lf 15906480331) (lf 139104664527037) (lf 352291))) (node (node (lf 25840603750407) (lf 35737416605713) (lf 12691760790363645214744) (lf 86871887822876)) (node (lf 47830836387863) (lf 35737953558553) (lf 59930565173323) (lf 737334)) (node (lf 8117288054694580748428) (lf 576496490458316832) (lf 133605898215603) (lf 8117288054694580748428)) (node (lf 56628540153895) (lf 114912858300559) (lf 909407) (lf 56628540153895)))) (node (node (node (lf 9597689991) (lf 90068884478223274941366282) (lf 941365585509941392) (lf 3211577)) (node (lf 97316511015053) (lf 8855301943827497320616) (lf 139103053717661) (lf 113260301500446)) (node (lf 84122774184073) (lf 12685107379) (lf 132507057873069) (lf 12885737536)) (node (lf 35736342749213) (lf 118211393167559) (lf 7986798679) (lf 35736342749213))) (node (node (lf 1812062219) (lf 12684992683) (lf 14832804051) (lf 10939924496)) (node (lf 7674638256168252850312) (lf 1089973376486105250) (lf 576512435524665424) (lf 14362001443)) (node (lf 1269787) (lf 106115557187757) (lf 7449960527) (lf 14362124374)) (node (lf 88521357631641) (lf 1663051) (lf 8255332459) (lf 88521357631641))) (node (node (lf 112710479093899) (lf 495422350444281870) (lf 119311441748167) (lf 95667712540696)) (node (lf 7748434236364146507923) (lf 65424767508519) (lf 4058752127208773959718) (lf 11677679662)) (node (lf 837756402512576650) (lf 9298023808194401697964) (lf 132506990739632) (lf 16241279078)) (node (lf 1400995) (lf 14027432077) (lf 139104597409980) (lf 1400995))) (node (node (lf 113809185431691) (lf 106114751783085) (lf 119311441666201) (lf 102265050841116)) (node (lf 47832447049751) (lf 11511025036863824265240) (lf 4501501008774590709802) (lf 16107044918)) (node (lf 8117414157133615890572) (lf 12953526449) (lf 1099011914909499570) (lf 8117414157133615890572)) (node (lf 95668720124038) (lf 114363102478478) (lf 8658067521) (lf 95668720124038)))) (node (node (node (lf 13355835527) (lf 129205167038635) (lf 63228026183699) (lf 3342661)) (node (lf 114908697059465) (lf 1466419) (lf 138553297895580) (lf 128653464518686)) (node (lf 101715094462601) (lf 12550758555) (lf 139104396091597) (lf 138551351017536)) (node (lf 35736342749201) (lf 113263121064070) (lf 16443580601) (lf 35736342749201))) (node (node (lf 11476770955) (lf 15906250925) (lf 16443449557) (lf 105562780467216)) (node (lf 5570224147) (lf 3825639475) (lf 576512435256164384) (lf 1335398)) (node (lf 50031738724379) (lf 139100906021045) (lf 7449731119) (lf 133055269191766)) (node (lf 106113677893785) (lf 129206375243915) (lf 8255266875) (lf 106113677893785))) (node (node (lf 918828891648401546) (lf 97318524510351) (lf 118761685926038) (lf 113259898847256)) (node (lf 117108525703317) (lf 531455546046693414) (lf 62129454243881) (lf 131953073193006)) (node (lf 121506572230805) (lf 1581231) (lf 1990771) (lf 138554169589866)) (node (lf 1384611) (lf 8707854109071898132620) (lf 1056891) (lf 1384611))) (node (node (lf 113810124972175) (lf 132503030849705) (lf 977398781112287384) (lf 10469720092)) (node (lf 118208171548823) (lf 106115288604825) (lf 129207851638955) (lf 12482797626)) (node (lf 423355959239458838) (lf 581699) (lf 16980549875) (lf 423355959239458838)) (node (lf 11879653513) (lf 7583965263) (lf 3162371) (lf 11879653513))))) (node (node (node (node (lf 1204359) (lf 8560118009301034123400) (lf 114912858316945) (lf 3178789)) (node (lf 113811198697607) (lf 132504104607917) (lf 4501428942933745811482) (lf 138548935098396)) (node (lf 963857191877664914) (lf 1531963) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 10805829775) (lf 1679561) (lf 16980549845) (lf 10805829775))) (node (node (lf 84122371432583) (lf 6862972516324592599178) (lf 133055269994707) (lf 3309941)) (node (lf 114910844559501) (lf 63225878437907) (lf 778271) (lf 11678277678)) (node (lf 119309428007061) (lf 35738222026781) (lf 1135037413930401964) (lf 13825163342)) (node (lf 35736342732817) (lf 13490512009) (lf 134155989614776) (lf 35736342732817))) (node (node (lf 11476885643) (lf 1433647) (lf 9003002018649834406036) (lf 128652524994576)) (node (lf 14161191059) (lf 12685090997) (lf 893029) (lf 16912769148)) (node (lf 87421711769739) (lf 139101174472885) (lf 4722875450107926020144) (lf 16107044954)) (node (lf 864779649745617040) (lf 1679437) (lf 4722929499901061201980) (lf 864779649745617040))) (node (node (lf 43432789811215) (lf 35737416622097) (lf 5973401625) (lf 131951596797976)) (node (lf 17044108140563) (lf 35737953558581) (lf 131957033337000) (lf 548918)) (node (lf 121506572181645) (lf 105565599940766) (lf 134706483716307) (lf 121506572181645)) (node (lf 1482925) (lf 4058707078566841466894) (lf 1007727) (lf 1482925)))) (node (node (node (lf 1335443) (lf 58827831894059) (lf 132505178579089) (lf 3326245)) (node (lf 7600842271574581174406) (lf 132503030800529) (lf 6241869853) (lf 102265185058846)) (node (lf 1253401) (lf 549472143847866394) (lf 110016824881924623227781164) (lf 113262583201856)) (node (lf 720663361889681550) (lf 1630279) (lf 7986896999) (lf 720663361889681550))) (node (node (lf 900812294115631238) (lf 1417261) (lf 5973385299) (lf 83572547584016)) (node (lf 7674566190327676371080) (lf 133602810945683) (lf 6376054863) (lf 12885426211)) (node (lf 7969822186296669536392) (lf 35738221912093) (lf 7584211023) (lf 133054732320846)) (node (lf 2214797329) (lf 14564270217) (lf 8389615723) (lf 2214797329))) (node (node (lf 86321394720907) (lf 61026049777679) (lf 4353854988144777773078) (lf 85772107743256)) (node (lf 12013756563) (lf 16443220149) (lf 61029808136231) (lf 11677491246)) (node (lf 837756402579759250) (lf 139100905971869) (lf 132507057660081) (lf 16107044965)) (node (lf 417827) (lf 13758980237) (lf 139104664395965) (lf 417827))) (node (node (lf 43433863667727) (lf 35737416572945) (lf 14564384981) (lf 10940022812)) (node (lf 47832447000599) (lf 31339772715033) (lf 4501501009324950700106) (lf 827446)) (node (lf 8117414157133615939732) (lf 576496490458251296) (lf 134156727894226) (lf 8117414157133615939732)) (node (lf 56628540203047) (lf 114912858267791) (lf 576527830432464990) (lf 56628540203047)))) (node (node (node (lf 10134560903) (lf 102816082665643) (lf 1080978823225868432) (lf 3350935)) (node (lf 114908697059469) (lf 8855234388183685070992) (lf 139103053652125) (lf 117658348077086)) (node (lf 101715094462613) (lf 12685107371) (lf 139104127639757) (lf 128655746220096)) (node (lf 2214846493) (lf 113812943986823) (lf 7986798647) (lf 2214846493))) (node (node (lf 2885804043) (lf 15906218155) (lf 16443416787) (lf 95667175669776)) (node (lf 7674638256168252833928) (lf 1089970077883973778) (lf 423388948413939744) (lf 14362632278)) (node (lf 17044376608787) (lf 106115557187741) (lf 7449960495) (lf 14362132566)) (node (lf 88521357631633) (lf 58829979639883) (lf 8255332443) (lf 88521357631633))) (node (node (lf 95118293082253) (lf 495422350444249102) (lf 119311441748119) (lf 10200989720)) (node (lf 86321931657363) (lf 65424767508503) (lf 4353927054535982366758) (lf 11677769774)) (node (lf 121506840682651) (lf 9298010295745849426076) (lf 132506990543024) (lf 16912449638)) (node (lf 1466531) (lf 15906611405) (lf 139104597278908) (lf 1466531))) (node (node (lf 87420906365063) (lf 97318524526737) (lf 14564384921) (lf 105563585773596)) (node (lf 87421443301523) (lf 106115288703129) (lf 130307900334283) (lf 16241279030)) (node (lf 1302559) (lf 12953526433) (lf 133605831098546) (lf 1302559)) (node (lf 12416524455) (lf 114363102445710) (lf 1056881) (lf 12416524455)))) (node (node (node (lf 11208417415) (lf 102816082649227) (lf 133605092925651) (lf 3211609)) (node (lf 97317584773263) (lf 32439284441139) (lf 138553297830044) (lf 131951999451166)) (node (lf 119307280507017) (lf 846779546229620890) (lf 139104396091565) (lf 14362001475)) (node (lf 2214846481) (lf 117661167575174) (lf 16443449529) (lf 2214846481))) (node (node (lf 13624254603) (lf 12684992653) (lf 14564368533) (lf 113259361976336)) (node (lf 3422773267) (lf 7852236853) (lf 1859683) (lf 15704809578)) (node (lf 50029859659795) (lf 103916399599773) (lf 1974385) (lf 138552827412566)) (node (lf 106113677893777) (lf 129206509461643) (lf 8255135803) (lf 106113677893777))) (node (node (lf 918828892453707914) (lf 11879702671) (lf 972895731106496662) (lf 117657945423896)) (node (lf 117110136348821) (lf 531455546046693398) (lf 16175145161) (lf 133052584837166)) (node (lf 103914386186381) (lf 1581215) (lf 64329148424243) (lf 133057014022256)) (node (lf 1417379) (lf 1695823) (lf 1056887) (lf 1417379))) (node (node (lf 113811198713999) (lf 106114751783057) (lf 67626206978123) (lf 10469818396)) (node (lf 118207768879239) (lf 12953526441) (lf 129758144512202) (lf 113262180548666)) (node (lf 423355959239458830) (lf 614467) (lf 16443662549) (lf 423355959239458830)) (node (lf 15637815465) (lf 5436465169) (lf 3187075) (lf 15637815465))))) (node (node (node (node (lf 1335431) (lf 1400875) (lf 132505178595529) (lf 3195173)) (node (lf 113811198828687) (lf 132503030833297) (lf 4501428942383386017818) (lf 10940039198)) (node (lf 963853893275631750) (lf 67623924949019) (lf 129207784521898) (lf 131953878499386)) (node (lf 10671579287) (lf 1745097) (lf 16980549813) (lf 10671579287))) (node (node (lf 92919001325703) (lf 8633913991695816810658) (lf 117661972979858) (lf 3252619)) (node (lf 114910844559497) (lf 92487031319405306755432466) (lf 6376087639) (lf 442403)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 1135039063399170220) (lf 13825261646)) (node (lf 2214830097) (lf 14564335817) (lf 15571026104) (lf 2214830097))) (node (node (lf 13624369291) (lf 26941189349391) (lf 1761367) (lf 131951059927056)) (node (lf 10403111059) (lf 12416622741) (lf 958565) (lf 11677384750)) (node (lf 102814874558611) (lf 106115557073053) (lf 4722875450107657584688) (lf 16241279066)) (node (lf 864779649611399312) (lf 14027432139) (lf 4722929499900524331068) (lf 864779649611399312))) (node (node (lf 43433863553039) (lf 62126769446959) (lf 5973385241) (lf 133051108442136)) (node (lf 17044108140551) (lf 31339772813337) (lf 1925227) (lf 13825065014)) (node (lf 121508719730829) (lf 1581121) (lf 134706483716275) (lf 121508719730829)) (node (lf 98967590600866) (lf 4058707078016750108686) (lf 1007711) (lf 98967590600866)))) (node (node (node (lf 89070240874630) (lf 58827026554891) (lf 132505178546321) (lf 3244331)) (node (lf 7600842271574514024582) (lf 132504104607889) (lf 68725718605853) (lf 105563719991326)) (node (lf 48932092846103) (lf 549472143847800858) (lf 139104396091627) (lf 117660629778496)) (node (lf 1318945) (lf 56630687948871) (lf 7986896983) (lf 1318945))) (node (node (lf 900812294652502150) (lf 3288703019) (lf 7852466261) (lf 85771570872336)) (node (lf 7674638247921714299016) (lf 133603213598867) (lf 6376054815) (lf 12886237248)) (node (lf 7969822190145161576584) (lf 68723839311917) (lf 7584210991) (lf 138552290541646)) (node (lf 4362346521) (lf 15638012041) (lf 8389615707) (lf 4362346521))) (node (node (lf 112709673787531) (lf 216198623455920142) (lf 4353854988144777674774) (lf 86871619387416)) (node (lf 14161240211) (lf 16443154581) (lf 4353927054535982596166) (lf 113261375242286)) (node (lf 837756402579759242) (lf 139100905906333) (lf 132506789224625) (lf 15704342630)) (node (lf 811043) (lf 14832771277) (lf 139104127525053) (lf 811043))) (node (node (lf 87420906365067) (lf 62126769446953) (lf 119311441764505) (lf 95667980976156)) (node (lf 30238650327059) (lf 35737953542169) (lf 4501501009324950700074) (lf 835638)) (node (lf 8117414157133615939724) (lf 576496490189815840) (lf 134156727894194) (lf 8117414157133615939724)) (node (lf 56628003266567) (lf 114363102478534) (lf 8658067569) (lf 56628003266567)))) (node (node (node (lf 13355786375) (lf 129204361732267) (lf 1728595) (lf 3195205)) (node (lf 88520417992841) (lf 8855301943827497320592) (lf 138553297895628) (lf 10603937822)) (node (lf 119307280507029) (lf 103916399648939) (lf 139104127639725) (lf 131954281152576)) (node (lf 35736342749209) (lf 118210990497927) (lf 7986667575) (lf 35736342749209))) (node (node (lf 9597722763) (lf 12685025453) (lf 14295916693) (lf 9664118800)) (node (lf 1204243) (lf 8929061900174174208146) (lf 576512435524665376) (lf 737315)) (node (lf 32437673631771) (lf 139101174472891) (lf 7449927759) (lf 128657222615126)) (node (lf 88521357598865) (lf 129206509478091) (lf 8255332411) (lf 88521357598865))) (node (node (lf 112710479126669) (lf 495421800352890894) (lf 118211661586583) (lf 102264782405656)) (node (lf 117108257235091) (lf 65424633258023) (lf 4353927053985891008550) (lf 11677777966)) (node (lf 86322065875085) (lf 9298023808193998979228) (lf 132506722107568) (lf 131957099724906)) (node (lf 1859747) (lf 14832738445) (lf 139104060407996) (lf 1859747))) (node (node (lf 113809185431687) (lf 132503030849709) (lf 14564368537) (lf 113260167282716)) (node (lf 118207768879251) (lf 12953526453) (lf 130307900334251) (lf 16912449590)) (node (lf 17044242358287) (lf 12953460897) (lf 2007157) (lf 17044242358287)) (node (lf 15637749927) (lf 113813011087502) (lf 8657969217) (lf 15637749927)))) (node (node (node (lf 13355901063) (lf 129205167055019) (lf 118211795902611) (lf 3318163)) (node (lf 114909770817679) (lf 63225610018867) (lf 778331) (lf 133051511095326)) (node (lf 119309428007063) (lf 1548349) (lf 132507057627309) (lf 737347)) (node (lf 4362346527) (lf 14027399367) (lf 16376463576) (lf 4362346527))) (node (node (lf 10403045515) (lf 15906349229) (lf 16443482325) (lf 117657408552976)) (node (lf 10134659219) (lf 12416622771) (lf 63229100089443) (lf 16107044899)) (node (lf 50029859659787) (lf 139100906021037) (lf 62129856946225) (lf 827482)) (node (lf 106113677861009) (lf 128656686547147) (lf 2072701) (lf 106113677861009))) (node (node (lf 1171471) (lf 11745452175) (lf 118761685827734) (lf 10201284632)) (node (lf 954862087250813074) (lf 531455546046595094) (lf 16175145129) (lf 138550143057966)) (node (lf 121506572230797) (lf 1532079) (lf 67627683438643) (lf 138554572243056)) (node (lf 1482915) (lf 61028331806795) (lf 1056879) (lf 1482915))) (node (node (lf 113810124955787) (lf 132504104607919) (lf 67626206978075) (lf 128653330300956)) (node (lf 118208171532435) (lf 12953526425) (lf 129758144512170) (lf 117660227125306)) (node (lf 423355959239426062) (lf 680003) (lf 16443662517) (lf 423355959239426062)) (node (lf 12416524425) (lf 5436416017) (lf 3293443) (lf 12416524425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8e13482710d95 0x1d8c31a82670c75 0x1d9625183e08ec7 0x1d9e295852d0e4d) (w 0x14bc36b807d0c85 0x73c26847698a56 0xe9c1c541cf8392 0xfdc1cf83f28ed7)) (q (w 0x1d4429786d68edb 0x14ac29c86da8edf 0x9941b7476f8ede 0x1dce0f684d68ee3) (w 0x2223bac14102f5 0x10141f947778082 0x1dee239838a8ef3 0x1df60cf84a50975))) (q (q (w 0x1dfe3a081410e05 0x190a3c0c5bd0bd9 0x17b23c1c7510802 0x641fa47858a56) (w 0x1e261e3876a8f0f 0x10241c5478b87ea 0xee41c5478d880a 0x1e461c6844a8f1f)) (q (w 0x13f23c9c1ed04a1 0x99c1b747958aca 0x67c07987748f2f 0xc9434047998942) (w 0x1e763c683ee8f37 0x1c023cfc0fd08bd 0x1d423d0c5b90b76 0x1cc23d1c5290a62)))) (q (q (q (w 0x5f23d2c49f0942 0x1ea60cf87a78282 0x1a5a3c5c78b07ed 0x94a3d5c49f094a) (w 0xabc00747ad841a 0xc9c1b447af83aa 0x1ece13382508f63 0x1ed61cf83a708bd)) (q (w 0xe7c1cd84030715 0x1ee6074817e8f6f 0xafc15847bb8332 0x8cc11a85d28f7b) (w 0x1f06193836a8f7f 0x15423e1c5f1033e 0x11d42d347c58a1e 0x1f262bd85708f8f))) (q (q (w 0x1f2e1ae835b0d11 0x1b9a3e6c6b5001d 0x1a3a3e7c6c7010e 0x17e432c47d18bf2) (w 0x5e625281788fa7 0x1c2a3eac4a70d2d 0x1be23ebc7010b5e 0x17e438847d98bf2)) (q (w 0x1ae635c800e8fb7 0x1f7638081470292 0x3a3efc6c5001d 0x1aac00746af8d5e) (w 0x1dee237877a8d57 0x1f8636980870e49 0x1f8e35c807f0e49 0x5323f2c4a10da1))))) (q (q (q (q (w 0x1d220a6c14f0012 0xa6c186414f893e 0x1a2c2cb86948fcf 0x1aa6354800e8fd3) (w 0x79a3f5c4750b45 0x1b140f346b58d6a 0x1c5c296870c8d8b 0x764301860c8fdb)) (q (w 0x18362bd85a28c07 0x140a3f7c3610dc1 0x15ec2b747f1843e 0x1fd625084b88fe7) (w 0x1d7a3fbc39307e9 0x167a3fcc6df04fe 0x146c2aa47fb8af6 0x1ffe07b812c8ffb))) (q (q (w 0xfd41f780430111 0x1c142de87429003 0x12c434447a18f42 0x1f5434a48038d9e) (w 0x12bc25587308fab 0x14dc34947d58faa 0xc9434248058d32 0x14ec3864807864e)) (q (w 0x1a9400748098d96 0x11040ad80e09017 0x14dc39a480d8182 0x1ac4007480f8e46) (w 0x1a7c25f869a8d63 0x12541a781709023 0x1edc28f85509027 0x107c22d48158716)))) (q (q (q (w 0x1d5a40cc46f102f 0x155a40dc5310a56 0x1b6a40ec3a70756 0x1b6240fc7570a6a) (w 0x207e40f852f0a52 0x2086119823f0a05 0x1052411c3d10a4d 0xc3a412c3870712)) (q (w 0x1dc2413c329041a 0xa8418648298bc2 0xec02080aa9057 0x20be2848552905b) (w 0x1902418c1f90521 0x1c443f0807b1052 0x1f86251849f0e4a 0x20ce37581ed0e81))) (q (q (w 0x158241ac50b0b85 0x8041d848378542 0x40407f800e9073 0x20f615082e09077) (w 0x17ea41fc20d04ad 0x76400086050c52 0x826104820f0c53 0x49a107c0e905bd)) (q (w 0x17ec00048418132 0xe7c1ce45fb8bfa 0x210e28585c68bfb 0xc2a422c01f07e9) (w 0xbac16f48478542 0xfdc2fe83f29093 0x212e131836c8bfb 0xdaa426c29b05b9)))))) (q (q (q (q (q (w 0x128c392484f863e 0x7b416f4851893e 0x2156203838a90a7 0x130a42bc1ed04ad) (w 0x14242e344c383ae 0x104021850690b3 0x217628784fe90b7 0xb6a42fc32506d5)) (q (w 0x143c2e848618542 0x219602f825290c7 0xb72433c1ed04a9 0xa8416e486981d2) (w 0x175c16685d090d7 0x21be25f877290db 0x3a438c54d0a45 0xdb2439c0f901ea))) (q (q (w 0x127c3f14875863e 0x1f8e42883dd0106 0x1d0243bc49f0e01 0x127c3a14879893e) (w 0x20c043880a90f7 0xe941d1820490fb 0x1b6c132864690ff 0x220e12282671103)) (q (w 0x117a440c7631101 0x142c2a248858726 0x222601f83f2910f 0x19d2445c3930715) (w 0x10e41c5488d8652 0xf3c3da845b111f 0x224e1c983ee9123 0xe6c44ac3a108b5)))) (q (q (q (w 0x226624f8710912f 0xd4244dc43b0715 0xe64230489d846e 0x22861d0838a913f) (w 0x162a451c4330715 0x22962cf85a70592 0xfca453c2c106a1 0x78414b48a9830a)) (q (w 0x19c12942978532 0x22ae0f684d08533 0x136426a48ad89b2 0x22be15f830289ab) (w 0x167c2d1820109c9 0x17ac2f085469163 0x1946328800e9167 0x22d6028834702d1))) (q (q (w 0xe2a0edc1db001d 0x9a412a48b78752 0x22ee2bb85c49173 0xb8245ec43b0ba1) (w 0x17841b748bf83da 0x1b1c17586529183 0x173416683569187 0x17c42fc871a86af)) (q (w 0x126c1c4849c918b 0x127620084ba8937 0x1fc0c6804707ed 0x1e7e3bd879e918f) (w 0xdb2464c43f0ad9 0x176c1b548cb864a 0x176c23284b6919b 0x11c42cf48cf8bce))))) (q (q (q (q (w 0x8042d148d189c6 0x225423048d38b3e 0x23560318636912b 0x175436f48d78d8e) (w 0x236e2de874491b3 0x5ea46ec3150ba5 0x3ac0bd45e78bce 0xc9c18648df895e)) (q (w 0x238e2f885ec91c3 0x106424148e5893e 0xf5429248e78b7a 0x23ae145855291d3) (w 0x23b600b83a5005d 0x50424248ef83fe 0xed409c848491e3 0x8ec47448f38b72))) (q (q (w 0x13ca474c5570aa2 0x1940be48f5876a 0x23e609b817a91ef 0x2d40588013005d) (w 0x16bc24584848027 0x2226023888891f7 0xb247ec53b0bd9 0x145427e48ff83fe)) (q (w 0x1ec1fa4901876e 0x24161fd85409207 0x194c483c0ed089d 0x242e1fe83e29213) (w 0x144c0f3490d80ca 0x242623b8908921f 0x5ea488c48d096d 0x16bc36f491381e6)))) (q (q (q (w 0x245e026804a922b 0x12ea48cc48b096d 0x664329491b87fa 0x247e24585c2923b) (w 0x1b5c490c5370bd9 0x1a243ba86c89247 0x1b7c1a0866e924b 0x2364493c48b091a)) (q (w 0x247c36f48d98916 0x160448a85770b02 0x236624488d8922b 0x186c1c14929896e) (w 0x24ae2d885ec8c37 0x2492496c025024d 0x249634484ab0332 0xaac469890f1161))) (q (q (w 0x168a497c6a5121f 0x32448789318f7a 0x15f4236857108b6 0x15dc284891e921f) (w 0x24ce2c086df0b5e 0xc9c49ac1af06d5 0x24e63e586ca926f 0x24a2487c6a5121d)) (q (w 0x3b434489250332 0xb8c49b86ca924b 0x152436f85a106ba 0x1ec36484150a1e) (w 0x11dc329892506c2 0x24962be838908c6 0x22c4494c5490b3d 0x1b1c2be86d1124a))))))) (q (q (q (q (q (q (w 0x24961ce83ef07ee 0x1b7c49dc48b0965 0x24fe0ce84b6927b 0x24924a0c19d0975) (w 0x243e369890f0fca 0x17b2492c46d08b1 0x251636f89438b5e 0x1b224a3c4631161)) (q (w 0x194c23b892f0f02 0x1b1c1c78593120e 0x1b5c29b84a90afa 0x2512483c57d128e) (w 0x12a429b89070a1e 0x15f42b886d70b26 0x24be2548920920f 0x1b424a2c2230f5d))) (q (q (w 0x1b3c1cd8925120e 0x3a483c6d3121e 0x116c1cd80c9077a 0x24cc2b6490f88b2) (w 0x2484367492589ea 0x249649286d29267 0x241a4a4c76f0bd9 0xe3c1f04907924a)) (q (w 0x252e09d830c924b 0x1654363494d8652 0x116a4a8c943129f 0x1b5a4a9c459003e) (w 0x12da4a8c49f12a2 0x164c2f64955835e 0x254436949578da2 0x25660a088e092a3)))) (q (q (q (w 0x256e1f9801b07dd 0xfda4aec3f90965 0x15f4494495f8032 0x256c1fc893b08c6) (w 0x17ac3b785370d9e 0x1b4c48386d712a2 0x2586236895292a3 0x164c28789091161)) (q (w 0xfdc1c689098dae 0xe244ad841500ee 0xe3c48449638a1e 0x1b5c36389630d9e) (w 0x241c2c089610da2 0x1f942878581128e 0x241c4a886df12c2 0x13d448a856c920f))) (q (q (w 0x241e28486d3120e 0x1b7a484c5f50db5 0x241c484850f0be2 0x254c1cd8458920f) (w 0x1b6c2f785ec922b 0x1b5c36385950ede 0x18d403d8688928f 0xfbc4ad839c92a3)) (q (w 0x251e2d7894692c3 0x16542f64963893e 0x1b7c288896292cb 0x241e483838b0a2a) (w 0x12ca4b1c3fb0a89 0x2514112496788c6 0x241c36949458082 0x25a60a08482920f))))) (q (q (q (q (w 0x127c28a89470dbd 0x10c421a88b0928f 0x241c4a3838b12d7 0x24162fa8904928f) (w 0x24a44b0892f0d9d 0x143c36f85af0be2 0x24be36b86d10b26 0x24ba4b6c38f0895)) (q (w 0xe2c20e8431086a 0x24be48389470a22 0x12024a3c96b120d 0x251c1c5496b893e) (w 0x122c24049478796 0x251c28786df0b5e 0x105c24f892f0766 0x1202483c6d3120e))) (q (q (w 0xfec259492f8766 0x1b1a4b7c6cf128f 0x50418749718b2e 0x24ee24f893a92e7) (w 0x24ea4bac1af0975 0x15ec2e8497787f6 0xfe41e7893d12f3 0x140c24f804107e6)) (q (w 0x1dbc4a1493d876e 0x8924bec49f12f7 0x1b7c2bd88dd0f7e 0x24f4363859512fa) (w 0xedc28186d70d4a 0x247648e8688927b 0x1a94007883b01ee 0x6740d889389077)))) (q (q (q (w 0x250e24f894292fb 0x250c36f857b1161 0x24f423186c70b2a 0x24f63b786d7120e) (w 0x118c36d89770d9d 0x68c25b4977922a 0x25e424484950cde 0x194c4bb86df12ff)) (q (w 0x24f448a846308ea 0x1b4c1c58907093e 0x25de074817a927b 0x128436b859312f5) (w 0x94056497b8da2 0x25ee4bd86d29303 0x25ea4c1c3b712c1 0x25ee36d85f5127a))) (q (q (w 0x118c4b087e512dd 0x22c424483c9079e 0x25ec36f857b12f2 0x1b6c2fa893d0716) (w 0x18641c1493d920e 0x25be24586d28c33 0x79c4a2857f0ae1 0x15442aa84df0462)) (q (w 0x100c28183f312b6 0x66425b4945876e 0x6640d7893892f7 0x194c4c2c4b71273) (w 0x2626231898788ea 0x17c436784a9122a 0x16bc2f889570916 0x1b3c25486d70a6e)))))) (q (q (q (q (q (w 0x241c1c5893d128a 0x6c44a849458d4a 0x137c0f34951833e 0xf3c16088210aa2) (w 0x25e42b885d30792 0x1a944a286df0af6 0x24f649e838b120e 0x1b4a4a2c463096d)) (q (w 0x88c498493d927a 0x324487800f0a06 0x1a94236845b12a6 0x1b7c2458984921f) (w 0x10e423b89790ca6 0x15f448488b108c6 0x1b2c14786349213 0x4a2498c19f033a))) (q (q (w 0x21cc06d839d002e 0x194c33783f508ee 0x1b2c0d781a912a2 0x63c49886890f96) (w 0xdbc36546a58d4a 0x118c2d182e306e6 0x98c1de86a51232 0x24242be855512c2)) (q (w 0x168a352c9070fca 0x25f425c487388ee 0x24c61fc840b0c6a 0x241c3f289090d4a) (w 0x164c2d789330916 0x1a963f286d70da2 0x19bc36485bd1295 0x174c249831f0626)))) (q (q (q (w 0x1f9614d857d12f2 0x1f9436f85f10d49 0x3cc16e46a5920e 0x241c48786a48fcb) (w 0x1b4c49e857d0ae2 0x23c62de88f08d4b 0x1b4a484c38f099d 0x36c222490f893e)) (q (w 0x24ce103830a888b 0x13fc27e80490781 0x255e2be856c927b 0x13024c5c2eb06dd) (w 0x75415b44c183ae 0x7ce0e881f2856f 0x89215ac1d50569 0x74c113422583a6))) (q (q (w 0x8ae0e9822a844f 0x7c2114c1d30451 0x75415c41d183a2 0xace0ea82b283e3) (w 0x1d9a158c1d50561 0x7543de42b98ed2 0x1ef61b388808ed3 0x21f23f1c7e30f55)) (q (w 0x72c109487d80fe 0x1df62fc877c8427 0xa9a263c4c70af1 0x131428642a7839a) (w 0x15e625287ba8a1b 0x204a3ddc0f71031 0x12ac3ba481380b2 0x206624f88fa8eeb))))) (q (q (q (q (w 0x1ea224ec5f50939 0x16c441347a9894a 0x22062d788e4904f 0x8223f0c7e10f55) (w 0x128422742098396 0x23ee2d7848091cb 0x23824c6c5f9096d 0x12c447b48e18b62)) (q (w 0x246624f891891ef 0x120a4c7c4a502f5 0x17fc0004991893e 0x630080008bff) (w 0x762300c60503b1 0x18240ec46058c0e 0x76630581d88c0f 0x18121c1c6170705))) (q (q (w 0x18ac1c146058c56 0x181e31386068707 0x18622ffc61f0bfd 0x185400046098c3e) (w 0x77e0ef800e8003 0x3a0ebc1d7001d 0x75400741d383a6 0x7760ee800e83ab)) (q (w 0x3a305c687001d 0x1b0c00746158d76 0x1866360800e8c2f 0x3a30fc66d001d) (w 0x18cc00746278d7a 0x1e00381e6801f 0x79a005c00b03cd 0xf44438400d801a)))) (q (q (q (w 0x18ae2f987b083cf 0x23c2319c4af1225 0x14bc3d9466d8956 0x1aee0ce88f68d0f) (w 0x239a35ec5f11231 0x10440546c1894e 0xe341f746c387e6 0x14c41da89248f63)) (q (w 0x21c629885ec8f67 0x239e005800703a9 0x1552478c5b90bd9 0x3442b7491387aa) (w 0xc9c1b64925884e 0x26560a0830c9327 0x1132308c5ff0c21 0x10cc464499781da))) (q (q (w 0x15bc21a85749193 0x266e29988f09333 0xf0a4cec5330bd9 0x267e1fa83ef0086) (w 0x15442ab823b0a49 0x207c47886d89343 0x26764ce86d89347 0x15d24d2c0cb084d)) (q (w 0x10411449a7897a 0x34003880a9353 0x105c2b849ab8016 0x5424d7c29b135b) (w 0x105c4d349b1800a 0x4e446f49a78536 0x26ce079817e91bf 0x17b24dac5bb0bd9)))))))) (q (q (q (q (q (q (q (w 0x14b42f649b78b6a 0xbdc17e89aa9373 0x26f609d84829377 0xfd24dfc5311211) (w 0x27060218003073a 0x15024e1c9610786 0xd042ea45418a12 0x271e11a8526938b)) (q (w 0x1b1a4e4c50f1279 0x10644b649cb81da 0x273625f84ec92db 0x17b24e7c2e306dd) (w 0xed41f049d18b6e 0xb144d543e18a66 0x2756075817e93a7 0x18ca4ebc58d0bd9))) (q (q (w 0x105c22d49d98266 0x277616685d693b7 0x37a4efc5b50901 0x27860b9816f0182) (w 0x13f24f1c01b08c1 0x6a44c649e58792 0x122449385d693cf 0x12041ef84b2924f)) (q (w 0xed44e643df8bda 0xf7e20c83de93d3 0xe2a4f5c0fb08b5 0x12024f6c493092a) (w 0x107422249ef882e 0x80c09744458b02 0x180e301862293e3 0x194a311c4391179)))) (q (q (q (w 0x32c21448bd835e 0x12e24f9c45f08b2 0x12f42b049f5831e 0x27e620b848293ef) (w 0x27ee1d1839f0aa1 0x27f62aa83a90aa5 0x7624ffc0fb08bd 0x212c2a94a01865e)) (q (w 0x160420e856c9097 0x28161a1800a9407 0x2472503c3cd0159 0x20ee41d810101fa) (w 0x171248ec28f06f1 0x67c1b54a09864e 0x283611982249417 0x12ea507c2c30561))) (q (q (w 0xb8c1b54a1187f6 0x28561fc85509427 0xad250bc5e30895 0x27ec22c4a198582) (w 0xe9c1d587c49437 0x286e2878a1b143b 0x202a50fc2ab0add 0x27ca510c0fd01ee)) (q (w 0x276a511c387073e 0x130c49e4a2581c6 0x382514c50f144f 0x28ae0978131017e) (w 0x1fd2512ca250905 0xf544e347f587f2 0x84a4e3c4fd0a0e 0x12e2109c6070c1e))))) (q (q (q (q (w 0x1634490460787f6 0x1644363460f8dae 0x28b628d85d09243 0x13f2517c13302f9) (w 0x13741c54a318a22 0x11c4236838a9467 0x11e423b838a946b 0x10e41e7876a946f)) (q (w 0xe1c26e88a49473 0x28f60fc89aa9477 0x175a51fc2ff0b4d 0x1752520c517067e) (w 0x1b72521c5870676 0x28940bd49b7936e 0x2916166858a944b 0x145c523c34f0bad))) (q (q (w 0x154c0fc85a69493 0x26aa525c50f09be 0x22f43654a4d8b0e 0x293e1188290917b) (w 0x162a528c5370dad 0x26aa529c4e503c6 0x1b2a52ac34d069e 0x248436e4a57931a)) (q (w 0x1234524866e9243 0x16344b64a498912 0x1b4c2da860e92db 0x253c36b460f8dba) (w 0x15541438634929f 0x263252cc3f907fa 0x25c43684a5b835e 0x175452a866e94bb)))) (q (q (q (w 0x206252fc489091a 0x6a43654a618282 0x29544d5866f0692 0x38c4c74a63858a) (w 0x253c2d7892294cb 0x248e4a7892294cf 0x194a533ca670da5 0x105c35284791396)) (q (w 0x15fc15585709397 0x299e53386de94d3 0x11d428a897f0ca5 0x183c5338463146a) (w 0x29ae4a785ec92ff 0x118c50b89cb11c9 0x253c36b838f1246 0x248e4bf86d10c1e))) (q (q (w 0x1b64299894f11e1 0x22f2491c6d31246 0x22f64d589bb05f2 0x15442ab85131479) (w 0x174c1a0849892ff 0x15044e5c57b12f2 0x1b244588385070e 0x167c26c86d30b7a)) (q (w 0xfec2f6853d0af6 0x183c4918a51129e 0x14742e9454194ce 0x28f645e8a63142f) (w 0x274a4cec94f1339 0x294628785d314b2 0x29661c5851b12f1 0x1b6436985b91339)))))) (q (q (q (q (q (w 0x1b6c51e84b914a2 0x15ec2d188d30a82 0x1506307892314ce 0x25e42ea823f13a5) (w 0x234c2d185410912 0x183c4918a670af6 0x183e492856c8a83 0x1ec2491c18f06dd)) (q (w 0x28c43b747b18766 0x1202492c3b70986 0x118c3d8c44b0f62 0x274e0fe84e4933b) (w 0x294636c85310dad 0x112a533c5110715 0xe844b0444b8832 0x28e42e84a6d87de))) (q (q (w 0x10644ae899c94df 0x16d44c486d10b1e 0x118c36e85410d9e 0xedc1c549898da6) (w 0x29c623c8477133b 0x1a2443e80ff102d 0xe4c02f838b0f4e 0x89240bc3ef07e6)) (q (w 0xd64020887d846a 0x130c365850709fa 0x133a4a8c3f312a2 0x1eec4054a73897e) (w 0x15e428386530446 0xe4c02f84c30716 0x29d61f783f312b6 0x205e2a088170d9d)))) (q (q (q (w 0x1a2253bc5890b45 0x1b241b086c714ea 0x29444928951102e 0x205e4db85410d9e) (w 0x15742ff8a010b89 0x4fc00881eb053e 0x15e416f82dd0902 0x230c05b85b5144a)) (q (w 0x38c51081030ca6 0x1b3436a845b12a6 0x1b3c1de83b30d46 0xd8434486c70a82) (w 0x117a008c3590d96 0x1b2205bc3990f0e 0x1a2441d866d0022 0x202c20f845b01fe))) (q (q (w 0x1dbc51d838b016e 0x205c1d983bd0dae 0x1b3c4db8a51124a 0x4636f86dd0a82) (w 0xe2c0f5c5851161 0x130c27e85150a1e 0x7aa14fc3ef0726 0x237411241eb870e)) (q (w 0x13fc1c582310b0a 0x1f14287855509ba 0xa7c1de84c30ede 0x444db8a51124a) (w 0xfda008c5410d9e 0x10d41c5429f80e6 0x15e649089b68abb 0x1a8e03b80731015))))) (q (q (q (q (w 0x1dbc2a089310d9d 0x15e44c489210022 0x15e62c2838a8023 0x298c36ac5170ba5) (w 0x11944c24787917a 0x28ec4978960902f 0x10642da85410d9e 0x1b444db876f0dba)) (q (w 0x8942c388dc9077 0x155411883bd1356 0x143c52584ff09fa 0x130c2a086cf1076) (w 0x1dbc49889b70ede 0x1b3c4908011136e 0x26dc52889890a82 0x11944cb40119242))) (q (q (w 0x230e2d988709077 0x2522008c0110da5 0x21c436c48dd8b6a 0x24be20c87b0924b) (w 0x27ca3c8c79107dd 0xfca4a4c3870726 0xedc51849518082 0x262606b80d2930b)) (q (w 0x26aa4cbc8710dad 0x12624dbc349068a 0xd2c2ea4a01870e 0x28964db85d49443) (w 0x29aa518c3930d49 0x16bc3694a518ede 0x131a528c6df14a2 0x1e1a263c6090c4a)))) (q (q (q (w 0x1e42304c5a311a6 0xe2c2cb8417076e 0x11e423b86d10d4a 0x194c363860908ea) (w 0x12dc259893907f2 0x18262bd85410d9e 0x174c35182410159 0x22f453183af0846)) (q (w 0x167c46988b10ada 0x18d423a84c10b46 0x24e41fc84010ca6 0x1b3c25b84b3031e) (w 0x18242bd86db0a82 0x223a312c01114a2 0x18244d147878792 0x182636986c70b2e))) (q (q (w 0x1b423c8c8f10da5 0x4452886250c12 0xaf421784c68c13 0x131e1d183ee857b) (w 0x202c312c3bd07e5 0x10744ab48bd8d46 0x171c15e85c292af 0x268e5188458857b)) (q (w 0x10241fa83951179 0x287c4d548bd8d46 0x1b244e5851709ea 0xfbc36985ed0b7a) (w 0x253c1c283a30752 0x1b3c3b781eb1162 0x15ec2cf88d30a82 0x1824231801114a2))))))) (q (q (q (q (q (q (w 0x207c3c886d88c13 0x1de2304c94f0c12 0x1a8c1c58779876e 0xf2c2a84791917a) (w 0x287e1db83ee917b 0xfe43298a7114d9 0x28c636884b3102e 0xf2c2a885990c1d)) (q (w 0x11e4205838b14da 0x25f4329863508ee 0x28c426084b71272 0x261e4c385410d9e) (w 0x4242ac40310a9 0x26824c3c609130e 0x28c61c5840709ba 0x140c20180b70d85))) (q (q (w 0x108c20e89070716 0x101c44946c39346 0x18d44be84b69127 0x268c20e84230f22) (w 0x1e46211845a8c6b 0x18d436c85ad10e1 0x1b3c00886d7129e 0x18d64c386df0a82)) (q (w 0x25fa438c3851305 0x253e2cf85a70afe 0x1b4c2d787b10da1 0x253c26e86a5082e) (w 0x1ec62a086cf12ba 0x25f636c85ad132d 0x1b7c36889710f62 0x182400889870c6a)))) (q (q (q (w 0x13741de86c28c6b 0x108c05b894f1016 0x268c20e88551346 0x1b3c231897d0d87) (w 0x1b7c36385950a82 0xecc47d47b18dae 0x1a944b084170da6 0x1504367894f09ba)) (q (w 0x1b444b886df12fa 0x18d449884630f62 0x18242a086cf0022 0x174c1b88a568c6b) (w 0x100c28d89390aaa 0x118c23a8a350ca6 0x21c4260860e8f63 0x188c1c5480b8712))) (q (q (w 0x194a498c50f143a 0x155a40bc479102e 0x13042b6493983f2 0x202c498838b0862) (w 0x205c4ae857b0f62 0x15ec23187b10da2 0x1a923d8c5410d9e 0x2322405c8630866)) (q (w 0xe2c4bc880b0982 0x167c26e84031252 0x28f425b480b8af6 0x1ec42bd85a311a6) (w 0x155411b85d2902f 0xafc28d89ab129f 0x1304501856f0716 0x137446985a30d86))))) (q (q (q (q (w 0x1b0e405857b0b3e 0xbe44d5851d129d 0x1b0c36884650ca6 0x168c469880b102e) (w 0x4431a857b0f62 0x462a086cf0c12 0xac2304c0f30ee9 0x22f44d046358582)) (q (w 0x1ec628789fc8d87 0x1b7a405c3c91145 0x10a240bc01112de 0xef411248bd8862) (w 0x292449384fd09fe 0x237449289278a1e 0x1b742da86d70986 0x4440b86d31242))) (q (q (w 0x297a46ec5410d9e 0xe2a490ca49149a 0x2344483492587a2 0x29742bd89791242) (w 0x2362483c6d30912 0x442de86c90af6 0x1f12364c81711ba 0x295435284e1080e)) (q (w 0x143c43185d70aca 0x12343378489124e 0x1dbc48385ec8cdf 0x2374369866f0d92) (w 0x15043678011102e 0xf441e583ee8cdf 0x2344469838b08a6 0x15ec4bc8a5f0ada)))) (q (q (q (w 0x12242c986d11406 0x1b5c26085310bda 0x205c46e85410d9e 0x19bc36c85b90022) (w 0xe541fa40118da6 0x19be20c844c8a83 0x632352c77b13fd 0xbfc1bc46c98286)) (q (w 0xe4c21184588daf 0x205e1a181688db3 0x23661c980b71001 0x116246ec55b1475) (w 0x28744cf49078726 0x12d2490c3850742 0x161c2d149278912 0x137c2cc8a2492bb))) (q (q (w 0x26dc2c385d492df 0x155c28e828b1356 0x174a4b7c96f0aa2 0x16641c589b707aa) (w 0x25c621c83ab09be 0x172428e89bb0b41 0x1b2c4b789710aa2 0x1b7c2fa86db0bf2)) (q (w 0x146c2bc496f8be2 0x137c4db85d70baa 0x161c2d4457989ba 0x147414589bb1356) (w 0x29324b8c5510aae 0x26dc2aa85d3050a 0x14744dd85a292fb 0x137c2bc897d0b92)))))) (q (q (q (q (q (w 0x17e4365896f12e2 0x17c436f85f50db6 0x175c47589b692df 0x26ec21d85a092e3) (w 0x25c428d851d0716 0x1b2c1d38a390af2 0x1b7c2fa86db0bf2 0xe2a4b8c96f0be2)) (q (w 0x26dc1e785d3087e 0xea42a484df0af2 0x25f62c385d28af3 0x23ac14289b71356) (w 0x26ec2d348eb8aa6 0x25c42bc88eb0a3a 0x1b6c2fc86cb12de 0x15e62f886df0bea))) (q (q (w 0x167a365c5870b41 0x4ec36046db9472 0x1b7e1ba85a68d83 0x42475c5990ba1) (w 0x10644ef40118af2 0xe2c1ea85508af3 0x146c475855092df 0x25c617e85a691d7)) (q (w 0x25fe2d0843b0b15 0x1aa24c1c5b90de1 0x81c12949878286 0x268624e86f2932f) (w 0x1f3a4d1c50b0de1 0x12e24dbc52d0a5e 0xfd437349bb891a 0x2876218878a93ff)))) (q (q (q (w 0x289644f839908be 0x261a443c529110d 0x16b44214987828a 0x28f603682529087) (w 0x17fa524c26706d9 0x279a526c13d027e 0x10343fe4a51891a 0x27462c689d094ab)) (q (w 0x23b447782030b4d 0x3400586a894af 0x14b44db89fe94bb 0x18dc0d7891a936f) (w 0x207413f82810dc6 0x177c2318a370caa 0x14b437983850bd6 0x1baa48dc53b0d8e))) (q (q (w 0x14c437749ff8916 0xeac3e28a5f8de2 0x67424e4a63874e 0x1f3c03e868b0c6e) (w 0x14bc36386e70bd6 0x298c37986e707ea 0xe8423189ff0dee 0x18da24ec91b074e)) (q (w 0x1f3c03e868b127e 0x17ac2ef84630f16 0x246c37383a1070e 0x1bbc29c86c7093a) (w 0x1f3e1c4899e893b 0xe2c1e5825d0aa9 0x12741f783f50f9e 0x14a437985350d8e))))) (q (q (q (q (w 0x1f3e37885330dce 0x218a48dc00714b9 0x24c42cc84c313ca 0x1b1a49fc7c50a1e) (w 0x130c29c84ff04b2 0x1b9a4ffc5550dde 0x1ba424583df125e 0x1bdc4ff8511146a)) (q (w 0x17942ef8463127e 0x1bd43e785eb0bd2 0x10c42b643df8dd6 0x13d42aa492f8876) (w 0x10ec218856d04ba 0xfbc1fa83b70716 0x1b9c3e783df093a 0x1bbc29c86c70a6e))) (q (q (w 0x1b840cd87a687bf 0x17ac1ad835f0dc6 0x1f431b805f0dd6 0x14b4373852f0d8e) (w 0x1b9c1fa89b70d16 0xf7e1ef86f30a5a 0x1aea3e7c3630d15 0x1df437146bb8282)) (q (w 0x1b8c3be868a927f 0x14ec363835b06c6 0x26de1ef83f908c6 0x6c44ffc2651325) (w 0x1b8437186f714bb 0xd841ae88630d8e 0x18dc1c5843b06c6 0x12742ef840b0806)))) (q (q (q (w 0x26dc37383df1472 0x14bc1b186c694c7 0x18da531ca630de6 0x24fa535c40b1282) (w 0x1bcc29786c706b6 0x298c34583f908c6 0x298c3458a6b07be 0x177c23189b70dce)) (q (w 0x24fe1ef83f90bd6 0x17ac2ef84631281 0x1bcc205863707f2 0x14cc37383df0a52) (w 0x1b1c3e7893f0de2 0xf7e49f86f10a6a 0x109a49fc08107ed 0xb042ea49418862))) (q (q (w 0xe34231844a936f 0x1ba42f585e907be 0x140c12c855487bf 0x1bcc36384030a22) (w 0xedc377852b0a72 0x1bd41ef86ea8897 0x25621efc44b146a 0x1a2c37186e10536)) (q (w 0xd8c1ad835f0ae2 0xe2c218843b0bca 0x1b1c49886f7093a 0x1bbc29585390de6) (w 0x297c22586eb07be 0x1b9c29b86ee87bf 0x15521efc3df0897 0x21c1fa449d8a22))))))))) (q (q (q (q (q (q (q (q (w 0x269621889a494c7 0x5b2535c3c70785 0x17b2538c341028e 0x7ec4764a758bf2) (w 0x246a53cc0ad0162 0x5ca53dc3470686 0x4a060c16f0182 0x29f605a8203075e)) (q (w 0x29fe11b823b0bad 0xe2a0e8c1f703a1 0x15fc2b741f78756 0x8dc2aa4a818556) (w 0x19be2c7866e9507 0x5ac0b6823d00b5 0x2a1e1da8484950b 0x2a2606388890d51))) (q (q (w 0x2a2e17a82fb1235 0x2a3609c84ab02f9 0x13ba547c1a70cd5 0x1dc1fa4a91841a) (w 0x294c4584a938732 0xb0c15a48a5914a 0x2a561e3841294a7 0x75254bc8bd08bd)) (q (w 0x283c2b64a998192 0x29ac1fa4a9b8aea 0x2a761d0839a94d7 0x1eaa44bc89708c1) (w 0x3fc35c4a9f86c6 0x102c3204aa18202 0x2a8e13382650e8a 0x1a9432f81af1315)))) (q (q (q (w 0xfdc1fa83c71546 0xbac23a865e954b 0x117c32081b11052 0x1784552818b00f6) (w 0x20a6375835d1132 0x19041f983cd14f1 0x28d41b782651546 0x197c0d782eb0fc2)) (q (w 0xd7444c85e108ea 0x1ae2552c8290dd6 0xf452b838b0f76 0x155405880b30796) (w 0x2a8c3a2864107e6 0x2304131826704ca 0xe4c1cc88990fc2 0x3840a2818c8fc3))) (q (q (w 0x31416787e30d72 0x3ec4f5812b086a 0xb8c17585a30cbe 0xe641ae88990dd6) (w 0x2a7c3698aa51052 0x1f8e3d588510f4a 0x63406781450d71 0x19ec03d80fb13d6)) (q (w 0x6bc0d486410cbe 0x1f8c3f04aa38362 0x20a41cc8aa51546 0x21443d5835d1132) (w 0x1f8654f86d30f4a 0x232a3f1c1af0cbd 0x10c422f41a5834a 0x1f82414c399113e))))) (q (q (q (q (w 0xf5429347e1893e 0x141c43e84fc9197 0x197407f865090fb 0x2a961c684d69547) (w 0x7a60f781e90c51 0x12620f7c4bd09ad 0x18a62ea85d307aa 0x2a9e2d384d90a85)) (q (w 0x1eac1ae88c11131 0x22ca460c7e1031e 0x262a459c5a709b2 0xf3c20a4aa984ce) (w 0x2ab624f86ea9557 0x197a557c49f0c81 0x17845544ab1893e 0xd7444c87e1031e))) (q (q (w 0x11d44594ab38f56 0x2abc460840105c6 0x99c5598ab1036e 0xd7444c8aad0fc2) (w 0x22ce54f890f0f56 0x1e2a460ca9f121d 0x1d12487c43108a6 0x98c1284a9f893e)) (q (w 0xf2c43d8555041a 0xe2c3db83f3076e 0x22cc54f85eb0f6f 0x7b41b08877144a) (w 0x11844608aad10f2 0x21ee3d5890f112a 0xc7c19385d5029d 0x21ee236887a829f)))) (q (q (q (w 0x21dc1ae814f1131 0x2ac20a7c7ab06c2 0x9941758aaf036e 0x63c2f0836d06d6) (w 0xd7444c88c10fc2 0x10d4219814f0f56 0x116c22f83930f6e 0x21dc43c81ed10f6)) (q (w 0x2ab42f58361144a 0x22cc54f88c10f56 0x178625f84d0829f 0x1eac3f08183029d) (w 0x17ae442838a829f 0x1ede1d583a308bd 0x29120a7c14f10a1 0x83418548518b9a))) (q (q (w 0x116c00d8a9c90ef 0x99c129487988c2 0x1eac0c2814e90f7 0x24083414f8fc2) (w 0x53c3d241858006 0x1e96132836c829f 0xe723d5c81d14cd 0xee41f947e18746)) (q (w 0x22661d0839c910b 0x1542459c4bf0ac1 0x145c47348c189ba 0x1da415f831909fe) (w 0x183a522c5a311a6 0x168254ec57b146a 0x29120fbc76903ee 0x15bc2b680d1153a)))))) (q (q (q (q (q (w 0xc5c1584a458af6 0x174c1e482c10a0a 0x174a282c5150ba2 0xafc4738517067e) (w 0x2a762d188d30ed2 0x141454e892f1489 0x15ec2b7856d01a2 0x7e42ab85268a0b)) (q (w 0xeac2d0830303c2 0x141c51b838b0f12 0xc64540835909fe 0x15b4068850503ee) (w 0x141a0fbc92f0ade 0x24aa522c4ff0796 0x14442724a9d8bde 0xc6415881e3070a))) (q (q (w 0x139254fc0d1148a 0xf1c11282590aaa 0x168454f84fd0776 0xac43b481e303ca) (w 0x7dc1c28a450632 0x7de2b7856d01a2 0xc66033806d0c61 0xc6434980630c79)) (q (w 0x200e40180108633 0x1c4254fc06d02fd 0x17d45084aad8d7a 0x1a3c0ce863a9423) (w 0x20ee2cb883a955f 0x13fa482c52d1209 0x165c3984ab18a26 0x2ac44584ab38dd6)))) (q (q (q (w 0xafc47387690436 0x3440fb88d30b46 0x2aba55ac56f0ada 0x2ade0c780b5033e) (w 0x5fa55cc5f70ebd 0x220255dc14f156e 0x1a8434c86970b2a 0xc6455d8abd8d16)) (q (w 0x2d40a788d90022 0x1dbc18180e30232 0xd841af83590f6e 0xe1c30783a9075e) (w 0x13fc120823b156a 0x1da410d8ab10a0a 0x234c2d182bf11ce 0x15b406881f70b3e))) (q (q (w 0xea42d241f78ade 0x1b434745a5874e 0x1c30b48d98e1a 0x1c3554ab58016) (w 0x182a55dc00d0016 0x2afe00680070016 0x1c005800d0d5d 0x155c1e885249583)) (q (w 0xff425c4ac38aa6 0x1c4c1c7870e958b 0x2b262198426958f 0x2642565c51709fd) (w 0x10043954acd882e 0x143c2a94acf87fa 0x225e211889695a3 0x172569c57b0ba5))))) (q (q (q (q (w 0x2b5605580b307a6 0x26b2291c3d50a45 0x119447249ad8aee 0x2b6625e84ee95af) (w 0x148e2e985230ba9 0x2b6e22d89530205 0xf441d485490821 0x9ec13b8abe8823)) (q (w 0x27b41e7849895bb 0x144c2814adf887e 0x2b8e10b8ab095c3 0x104a2a3c52f0a8d) (w 0x7e42a94ae58712 0xb2415f856e95cf 0xa1c1468abe95d3 0x2bb6015812895d7))) (q (q (w 0x2bbe34f85b50d2d 0x218a578c5f906dd 0x175a4eec50f13ba 0x2a0a56fc5d315be) (w 0x17e425c4a838a3a 0xfe4142868f0362 0x27f42078631029e 0x2bce28e85d70912)) (q (w 0x1474579823713f9 0x17e40d489ba95e7 0x19ac347814f0d2e 0x2bcc56f834f0692) (w 0x26f24ddc51d07f2 0xcec2e949bd8b7a 0x29d43474af38b0e 0x1a7c17b858d15eb)))) (q (q (q (w 0x14c40a78a810b46 0x10e434c84c10d36 0x1a5c34d85b90932 0x161c2ab84dd13da) (w 0x2bcc2878a4307aa 0x1b6e2a486da95ef 0x1a3a57cc14f14b5 0xbdc57dc64f14b6)) (q (w 0x167c2d08463146e 0x152c2448587029e 0x2bcc1ea86db15ee 0x2b9a36dc5871486) (w 0x137c46985a70b92 0xbf41808afa95ef 0x2bee231814f0912 0x154257ec5f90975))) (q (q (w 0x28e457d85a10b92 0xdaa57bc4df15ee 0x17e449a4afb8bf2 0xc7c347864f126b) (w 0x175417182fd0602 0x1a6257fc4df0b42 0x17b416f844f099a 0x1a5432782eb01da)) (q (w 0x1a6c51a8a370b66 0x53c231850f0a36 0x113e34585f90d3e 0xd0433581a91095) (w 0x17e422785d7063e 0x13364088560889f 0x2bfc2bd84df089d 0x1644345444f95ee))))))) (q (q (q (q (q (q (w 0x113c1ac868e8ac3 0x2bfc2bd869f0ac2 0x20142f6444f95ee 0x53c2fc855710aa) (w 0x1a3c34585b30b22 0x161417e81f90d3e 0x234c2d3869b0af6 0x2afc26f844f1496)) (q (w 0xa84266444f8db6 0x15dc525868b0d32 0x1a342bd869f0b6e 0x15ec34f8561089e) (w 0x161c2cf44cd91a6 0x27b442f866a8ac3 0x193c2fc81af0baa 0xb1417b82f90d1e))) (q (q (w 0x1b6e26e858705c6 0x168a425c50f0ba5 0x2afc2c385610db6 0x1336227868d099a) (w 0x2bd22b0ca510d1d 0x1a542c985d5068a 0x53c2e8851b146a 0x218c34d85310b76)) (q (w 0x158236dc6990b32 0xe2c28d85d3068a 0x27b421c86970cd6 0x166455f814f0db6) (w 0x113c34684df09ba 0x2be22b0c4cd08c6 0xbdc347848908c6 0x161c2d082f90c9e)))) (q (q (q (w 0x1b6c57b8abe8db7 0x262a36dc561099a 0x24d4347485f8bf2 0x193c2d082e305fa) (w 0x174418f851b146e 0x20445484af58baa 0x2b7434c86890a62 0x15ec2a885570a12)) (q (w 0x1f1434d85bb15ea 0x6c457e46898d1a 0x1a3c1fc8463029e 0x1a24575828b0c62) (w 0x25d62fc89749023 0x25d434782fd0b41 0xe2c327814f0b0a 0x20442a9851b146e))) (q (q (w 0x1a241d383f908c6 0x1584266844f157e 0xb142d0444f8db6 0x1b6c22785870baa) (w 0x6bc467444f8ac2 0x1586207838a899b 0xe6a344c58d099d 0x1b6e21489f3000a)) (q (w 0x1a5a408ca351281 0x34415849758916 0x26ee4dd855495bb 0x1a82575c04702a5) (w 0x176257ac68d0b62 0xada57bc9ed069e 0xade161856901a2 0x24522b4c3b50eb5))))) (q (q (q (q (w 0x2afa57cc4590746 0x16a57ec3470686 0x175c01c8aff87b2 0x2afa580c16d02e6) (w 0x1a62581c28b050a 0x2c1e3458b058b2a 0x116c2b680c9141d 0x283e4cc892f083a)) (q (w 0x2c2617e82f7157d 0x1eaa52ec5f114b9 0x169c56185a10876 0x2b0e26f8ac28f57) (w 0x18c24bbc19112ed 0x1baa585c19f0362 0x2c3629785ed0b7a 0x28c587ca370261))) (q (q (w 0x29c5444b1180ae 0x2a260958131002a 0x54c1f980c71081 0x28e44448a370792) (w 0x2c440b481731512 0x21061ac835d06f2 0x2c34544c5930ddd 0x1b1c14786f30bea)) (q (w 0x2c361ac86e106b6 0x6744938a2f02d9 0x28be1e68a6c924f 0x28bc0b9878714d9) (w 0x118c49383fd0dce 0x53c51b847508f2 0xa2c142891a924f 0x249c06c89a1145f)))) (q (q (q (w 0x2c3446b8637033a 0x1a2c1b8835b06ee 0x11d4374846306ba 0x6544884927829e) (w 0x1b9c1e683f29223 0x17c03688d7015a 0x14542eb49a18d8e 0x65409b817c9623)) (q (w 0x118c48886ea9627 0x146c4be8a2e9223 0x17c42fa86f70de6 0x53c49386711222) (w 0xd743458371146e 0xa2447683f49223 0x1b446b89a10dce 0xd6c363837700be))) (q (q (w 0x1baa476c35d0d16 0xfec37349278f4e 0x66449349a18de6 0x1b841ae868b11da) (w 0x2c56488865506b2 0x66451a89d50dd1 0x1a2c4888655162a 0x13942d0491186ba)) (q (w 0xfd41d0838b0876 0x235c373828f0512 0xdcc488805f00da 0xd74345835b0d8e) (w 0x6740be4911962a 0x5bc58681330c6e 0xddc1e98b130ce2 0x1b841ae868b06e2)))))) (q (q (q (q (q (w 0x2c363748a3906b2 0x1954075819902fd 0x24443748b0d146e 0x2c361ae868b029e) (w 0x5cc4c781370ce1 0x195421e80eb0332 0x2942028a370716 0x2c3403688d70dce)) (q (w 0x1b1c1b883770dd2 0x28e41ac86e106b6 0x1a2c0a78911074e 0x10143734b0d86ba) (w 0x235e363806d11ae 0x175c37b85f10975 0x28d432a83d10332 0xfe451c8b0d08ea))) (q (q (w 0xdc4231814f1222 0x151a488c35d0d16 0x1b1c1fc8b0d8bea 0xd6c131854f0de6) (w 0xdcc48885a709b2 0x18dc20085469627 0x1bcc2fa86c704c6 0x15fc4e886f48a8f)) (q (w 0x14bc1ac86e11236 0x1bcc2fa835b0d8e 0xa0c2a34b158dde 0x168c1ad8b150a8f) (w 0xdcc2d381fd09b2 0xe2a58ac911029e 0x28bc26e8b178b12 0x24442d385a3162a)))) (q (q (q (w 0x16c44eb4b1586e6 0x1bdc37a85390be2 0x28bc2c3857f0dde 0x23e433849d78d8e) (w 0x1b9c095884101c6 0xdc4493806d11da 0xa541678b150d8e 0x53c4eb81fd03ca)) (q (w 0x168c2d383771626 0xd6437083731222 0x23b61ad835d0d16 0x1b9c099806d0301) (w 0x4ac420816901c6 0x664338865500ae 0xb3c14a88ed032a 0x7f458a837103ca))) (q (q (w 0x169c1bb814f13ae 0x1b841b989110b46 0x1b1c1ae868b06b2 0x151c48d437786b6) (w 0x7f40a789d706ee 0x24442d185a709b2 0xd64370835b06e6 0xa0c144891a86ef)) (q (w 0x210609b830c8a8f 0x4c2476c5b10652 0x1b4373491181b2 0x275e29a85ec924f) (w 0x1eb2517c19d0d15 0xf4444d47ad8a6a 0xe9c51c8adf0baa 0x28dc17c89109137))))) (q (q (q (q (w 0xb140c381689627 0x2c5606c89110252 0x2c6607a80f90d51 0x2c6e1c2838908f5) (w 0x26920f3c23b03cd 0x10fc42849a588aa 0x1a8e03e86a290a3 0x264a557cb0b155d)) (q (w 0x17bc44349938be6 0x239e00688e6910f 0x210a460c4071181 0x129c33748438bde) (w 0x85e10b8ae08cdf 0x1112479c4a911e5 0x12a43d9444588de 0x25362d7894c8f67))) (q (q (w 0x1e9a511c3a71445 0x12a44b644ab8956 0x237e0c888de8f4f 0x42490c3a71241) (w 0x12bc4d9496d829e 0x12962528a749367 0x2a42303c5f50c0d 0x17c449b4a918b76)) (q (w 0x2ade0ba8ab6926f 0x2c52561c1e11585 0x17d44dc4b0b8366 0x2c562f985c49373) (w 0x7a258ec49f0971 0x12bc4ea41c98392 0x12be2f78aa683d3 0x22e04580030119)))) (q (q (q (w 0x23608280050211 0x20ea082c4930889 0x11c44a441098942 0x12862518606888b) (w 0x2942303c5351521 0x128c508483b893e 0x27562f989fe9293 0x26e24ffc5f71551)) (q (w 0x12a44cd44a38946 0x26e61c28a289337 0x15e2461c58d1185 0x17dc3cb44a7894e) (w 0x1e5e02383c28af3 0x278a508c1950d09 0xc4d849e38032 0x74601081d09363))) (q (q (w 0x192a514c3b309d9 0xf02528c72f07fa 0x13642684a91878e 0x2aa602485fc954f) (w 0x89258fc1a30ce9 0x2c8627f84fd0092 0x182a591c2cd0b41 0x149a592c0850102)) (q (w 0x17f2593c4ff148a 0x26ea594c003077a 0x31c0a549bb8a3a 0x2cb606381029657) (w 0x172597c3af005d 0x340eb405d87b2 0x162a598c0070016 0x10fc4524b33886a)))))))) (q (q (q (q (q (q (q (w 0x13941d484c6914b 0x2cd62478842898f 0x259bc48b1085 0xcc4421400181ce) (w 0x232e46585029673 0x1a7259dc8bb0b45 0xe844474b3d8942 0x168a59fc45b08c2)) (q (w 0x169a5a0c5850872 0x15c25a1c3a9074e 0x26b42e249f993f2 0x14ac34c44838906) (w 0x2d1618185a2935b 0x2a8e22381011545 0x1c005800d0ca1 0x2c0038626968f))) (q (q (w 0x1c0e94b49801a 0x1c3584b4b801a 0x1b9a5a6c00d0016 0x154a5a7c72703da) (w 0x155a5a8c5a10b96 0x137c5a9c5a71136 0x2b7c2aa4b558516 0x2d5e2c2838b0a36)) (q (w 0x175428d8b410715 0x2d4c26e8b570ba6 0x174c2a585a096a7 0x14e429a874e96af) (w 0x2d6e09b867a96b3 0x26fe2c684bf137d 0x181a5abcb5716a5 0x22cc30a4607897e)))) (q (q (q (w 0x16cc1bb85910542 0x21745a483590d56 0x2c0038ab503a6 0x15ec2c38b31001a) (w 0xa145aa8b570aee 0x16dc43b48b396a6 0xd6c4d54b538542 0x21745a48b531357)) (q (w 0x74c19b8abb063e 0x2cc447387f3156a 0xd24006800b000e 0xd2448d88b3068a) (w 0x9525a9c8b3068a 0x15ec2d04b5580c6 0x83429a84f096af 0x16dc41544f18b76))) (q (q (w 0x2d6e0a08b5a9057 0x2d4c14584df16a1 0x166c2e948b39166 0x2d4e1b9855296a3) (w 0x26aa5aec3b50cd9 0x22cc17e82f70a3a 0x181c1ac8aba96bf 0x1fcc30b8b5f0c2a)) (q (w 0x239c00680071692 0x143c28e8b310016 0x22cc17e82f70a12 0x16540f6886096bf) (w 0x2ad41ac8abb10c3 0xb8c0ea86150fe6 0xbdc17e8b311236 0xbf417b80071166))))) (q (q (q (q (w 0xbdc17e800b1166 0xbf417b800d1166 0xbf417b89ab1166 0x119433749ab9166) (w 0x228c4a94b6181da 0x154c2cd8a169147 0xd24459c2851166 0x1c124d5cb5f1356)) (q (w 0x1d4a5afc5b70b66 0x3a432e4b638b2a 0x164416e4b6581e6 0x123435c4b678542) (w 0x2c00680070c3e 0x69c0d1862c96d3 0x5b401c805a96d7 0x5043354b6d82e6))) (q (q (w 0x4e43394b6f8276 0x195407586e896e3 0x1c30a4b6596ca 0x2ad25b9c00b001a) (w 0x18c3d64ab5801a 0x2dde0a785ec96eb 0xb7a5bcc40b0aad 0x4dc4bb4b7b81e6)) (q (w 0x2b2e10d8aca92ef 0x2df6175819706d5 0x74a5bfc3d90a4d 0x40a5c0c0f701fa) (w 0x2e0e004800305f2 0x9525c2c5871189 0x125a5c3c53b00da 0x2e260b6816900ae)))) (q (q (q (w 0x1cea5c5c06302fd 0x1c5a5c6c5910b2e 0x1d3a441c8830ec6 0x9543d686f103da) (w 0x18ac55c8368971f 0x14ec29a872886d3 0x2e460fc82929573 0x2c405681fb0525)) (q (w 0xbe41808b4c9727 0x2e5e064845a972b 0x2e661c7853707c9 0x2c25cdc5bd0909) (w 0x5f25cec2410476 0x12aa5cfc14100c6 0x18c34a4ba180be 0x2e9613386d09747))) (q (q (w 0x5a25d3c1470f99 0x165439a4ba9809a 0xc9c2d889729757 0x2eb6131899292e7) (w 0x1cc2315c2630c55 0x25ce387820712e6 0x2ebe19385f306d5 0x2ec63748b7d0cb9)) (q (w 0x25ce37f89730d29 0x140a417c4d9105d 0x2ed62888bb3876e 0x168c2d3857d1465) (w 0xbac32e8bb5146e 0x203c39c87c305c6 0x2dda407c7350a56 0x203c5dbc5f30b62)))))) (q (q (q (q (q (w 0x1c3c37487370d2a 0x1cc2407c6e91756 0xc9c2d88bb9932a 0x1ba4387873b0542) (w 0xfca407c80f0d2a 0x14c439a4bbb84ba 0x1cd42ca8bb6977b 0x2ede5de870f0dd2)) (q (w 0x203a5dfc3b509d9 0x203e37f8973176e 0x25ce2ba8999084d 0x19e2407c363101d) (w 0xbdc2d14bb79082 0xca459a4bc18afe 0x203e1ad880e966b 0xdaa5e1c0f10bf5))) (q (q (w 0x1dd43984bc585aa 0xd341a786b4978f 0x2f2e06a810a9793 0x17525e6c5f906d9) (w 0x2ef439b4bcf8af6 0x2c441c54bbd8a1e 0x2f4e01580b297a3 0x2f56387831f15f5)) (q (w 0x28dc5ebc5150981 0x15ec3f985a312f2 0x2b325eacbd505c6 0x15c4566c5bd0282) (w 0x2f5424485cd0e62 0x17245694bd58d2a 0x1f542de814113f2 0x2f545e784890e62)))) (q (q (q (w 0x203c39e86950dfe 0x27e65b28bc68fab 0x1f5634a86ff0faa 0x17b25e3c52b0e69) (w 0x2f5639d85b7171a 0x1cec15085b71771 0x1ce25dcc6ff0dd2 0x175c5de8bc7978e)) (q (w 0x203c39e8bb9063e 0x17e45ea86e8977b 0x2f660a786ff0e1e 0x137c5edca370b4d) (w 0x2f525eec3010a36 0x1bfc0a78bbd0bf2 0x1f5434a870f0dd2 0x2f7428e86b4977b))) (q (q (w 0x16dc420869497ab 0xc94374873b0542 0x2f545e348418e1e 0x15ec4bc85d5069a) (w 0x2edc407873d1772 0xa6c34a86ff0bca 0x2f5c2b64bb7977a 0xac446980d1146e)) (q (w 0x25e42ea834d1792 0x2edc39e8bd90af6 0x229a5dbc80f177a 0x15ec4bc85d5047e) (w 0x1cf45db86791082 0x210637f880f177a 0x5c42ec81b915fd 0x30c0f282c302da))))) (q (q (q (q (w 0x7c41598009019a 0x6e41208afe83e3 0x334061816d02e2 0x159c15b8a9b0012) (w 0x19e40f885d50bae 0x2ef4420831f064a 0x1c3c407873d0dfe 0xa843ea873a83e3)) (q (w 0x159e37486ff0536 0xbac5d885dd05b9 0x1974374869516ca 0x1cec5c6886a8fab) (w 0xc7c5e7873c9083 0x159c0f8870f0faa 0x2d941758841101e 0x1ba437f81f10cba))) (q (q (w 0x26520f8c6950e1e 0x1f5634a87310b7a 0x3c42fd80350621 0x16f40bd817d01de) (w 0xba430080358282 0x1ba435987330e3a 0x103c5e940f18e1e 0x9bc31f87390372)) (q (w 0xd402f860104da 0x1acc399871d02fa 0x3c41b782630282 0x19e44f687310bf2) (w 0x1f5419183250642 0x53c34a870f0dd2 0x1bfc2b381f113f2 0x67c34a880f0e7a)))) (q (q (q (w 0xd61b1870f0d2a 0x2742078c5bb0e6d 0x2aac1f941f18a62 0xd6c01a426f8eda) (w 0xc461338992806b 0xb5e12882d70615 0x159e19385f31425 0x1cd2278c3b509e1)) (q (w 0x203e36887d58a72 0xb5e19385b105ad 0x155440e83d50715 0x229e1478b789083) (w 0x1bfa407c035101d 0x2eac39e85f11256 0x203e407814f0dd2 0x282a495c0ef1785))) (q (q (w 0x165453a49958bf2 0x16f439849d18a72 0x1c3c0a789d113f3 0x17e45bb49d18dd2) (w 0x1b444e886fe9417 0x146c1c549d1806a 0x2aae2c2885494eb 0x17fa4e8c9d10e69)) (q (w 0x2d5a034c06b00d2 0x17d42f64aff954e 0x53c40789ab0e72 0x1ba429c859513a2) (w 0x27e439a80350da2 0x143c2aa40358dfe 0x27465b28694901f 0x120a420c4391081))))))) (q (q (q (q (q (q (w 0x1f9c2d8848b0282 0x11aa4fcc5b10282 0x140a1c1c3830c3a 0x28ca235c2310476) (w 0x18762aa85570a3e 0x18742b0c40d0ac1 0xa3414386b4971b 0x2ec602a80b09757)) (q (w 0x2ede16482c50ba5 0x18345ab83ab13a5 0x2f3c1d589ec93a7 0x14325dcc60d16ae) (w 0x161c29146038c06 0x2f0e03684aa977b 0x13c2514ca2914d9 0x47405644f18a12))) (q (q (w 0x1eae3d58552978f 0x1e8e3d1881b0e9d 0x206e2d685af0e85 0x1d1a556caad0e35) (w 0x18441534bc98b56 0xce419e891a854f 0x2f4e35e86ea8c23 0x1bca241c5af0905)) (q (w 0xa9a5eac91b09be 0x1a7205ec1cd017a 0x11240bd41cd935a 0x146428142a7896e) (w 0x14662d78bc88893 0x2c523b9c38f0ee5 0x165c3f249ad8aee 0x2c5603689b28fcb)))) (q (q (q (w 0x1d12224c21b0891 0xebc0164bc98a52 0x18f41fd864697af 0x16d43b04acf959e) (w 0x1c9a28cc5190e92 0x2f7629d8bd98a72 0x1bda5efc06b1499 0x165c5444be18b5a)) (q (w 0x17b447e8bd89513 0x2f6617588cc91fb 0x168421c83ab08f5 0x137c3b74be38b46) (w 0x137c146855697cb 0x25243794be78816 0x249e493868a97d3 0x111c5b280ed0c9d))) (q (q (w 0x2fb65e986f697d7 0x2d2a5f7c21b1561 0xbe42d14b4b8016 0x1b8a5f9c58717e3) (w 0x14545d94bf58c66 0x16d42dc87589767 0x2fe64ce84fc97ef 0x17b25fdc53910cd)) (q (w 0x16cc39642a7854e 0x99c4b14bfd8e52 0x2ffe2a2874492c7 0xa62600c4891289) (w 0x14bc395429984ca 0x13842ab4c038a76 0x1df61fc877c89c3 0x301638680670c75))))) (q (q (q (q (w 0x1a6a603c36b1581 0x122c58e4c099336 0x192c2458640963b 0x25d64ba86a09817) (w 0x303634081390e89 0x11722fdc5fb0c41 0x16ac39d445d8736 0x20c641885a68c43)) (q (w 0xa9a607c5f90e1d 0x1bda153c1410b7a 0x1a3a52ec63714ba 0x19da608c7110c12) (w 0x1d22609c7250276 0x92c4c94c158b62 0x305e2de85ed0956 0x306639880f30dd5))) (q (q (w 0x2ec22f3c47f0bcd 0x179c25b4bb1850e 0x306e0cf8af08bcf 0x30762fc824b06dd) (w 0x2fdc3a185b30e8d 0x2e9e0a48ba697ef 0x2aa60fc05502dd 0x1df405a4c218052)) (q (w 0xc00281529847 0x309e2058bb0984b 0x1b82614cb170b45 0x15c0b54c2b8282) (w 0x30be1a78c1e985b 0x5b2618c0d9024d 0x3052619c0d9069a 0xb4c5c34c158b7a)))) (q (q (q (w 0x145c1a78ad285a7 0x305e2f98c16986b 0x292261bc04d0159 0xa40934c398bee) (w 0x6a40d8862e9877 0x30fe2bf85a2987b 0x16e43ad4c4185f2 0x1d1240dc81b0e92)) (q (w 0x1dca621c7570b72 0x16bc3a247738b2e 0x28e40b54c458ebe 0x312619c86b4988f) (w 0x2a2439a85950dd1 0x1c006861e9897 0x3430c4c4d8016 0x19da627c00b000e))) (q (q (w 0x5143134c518352 0x3156068876898a7 0x2aa62bc56d0ade 0x14545fc4c598476) (w 0xcfc4734bf98716 0x31762bf85a098b7 0x19d241bc4bd106d 0x12344794c5f832a)) (q (w 0x20661d9881891e7 0x7f4630c2311695 0x342c8861698c7 0x319648d80070016) (w 0x319e2c8858d0ddd 0x2d8e6338b630de9 0x1d62634c1950ce5 0x31ae5af87090b76)))))) (q (q (q (q (q (w 0x1d5a479c8f30ce1 0x18ba636c75b1356 0x148a637c195033a 0x1d02638c1e5068a) (w 0x25ca639c74f0b72 0x16c4382497391ce 0x29c05183da98eb 0x16ec2d6870a98ef)) (q (w 0x17d42f8875e98f3 0x284650886a098f7 0x31f6383820d0ead 0x1a8263fc81b0bd9) (w 0x18c2640c69b0b5a 0x1f5a547cc6f151e 0x30562f687d7982a 0x31be34685bd0d2d))) (q (q (w 0x320e2db85b10ec1 0x320c38585ab0e11 0x320e2d786408b57 0x192a642c5af0e81) (w 0x6745cf4c839906 0x321e0ce8774973f 0x1c5a644cbe30ba9 0x1c22645c665035e)) (q (w 0x1962646c5b50b7a 0x1d1a647c19f0332 0x323664687010b6e 0x32460cf81af0c9d) (w 0x324e32f85bd0cad 0x325632a85950cc1 0x325e32f85b50ccd 0x326637585bd0dc1)))) (q (q (q (w 0x3ac2f684650bcd 0x34598897281d7 0x2c00386b88bcf 0x6543264973801a) (w 0x68c3354c9b8332 0x7a264dcc9b0c9e 0x16e454341e980da 0x19340d6862e950f)) (q (w 0x119439e462f96d6 0xa3c6274b6b8cd2 0x12843a24c9d8506 0x6740d6864e993f) (w 0x18c40cc862c9943 0x119433046319942 0x196c0d186769943 0x19940d186809947))) (q (q (w 0x5bc22080de994b 0xa0c1bc4ca782d2 0xd0c55a4ca9837a 0x31d663c8c749957) (w 0x32b61a3834312e5 0x11ea657c8e70fe5 0x2d5c306892f09c6 0x32ce2878b209963)) (q (w 0x31d663c8c750eb5 0x12a63cc401110d 0xd1c6544cb58792 0x32de0cc87749953) (w 0x32e638581410e91 0x117a65dc3cf092d 0x23be01788ef075a 0x18c32081410c71))))) (q (q (q (q (w 0x28120bdc17f02f6 0xff43244a05868e 0x8343ad43fd8e5a 0xef414f4cbd8e16) (w 0x32fe250875c853f 0x330619a81bd06f1 0x1bfa661c2230a0d 0xd2436a40f181e2)) (q (w 0x1bf42de87248dab 0x236e46d8706998b 0xde2663c1bd02d9 0x772664c1bb140a) (w 0x1dd433d4ccb9112 0x6ec1bc4ccd91f2 0x119439c4ccf866a 0x119437f4cd18cca))) (q (q (w 0xf243cb46ff8cae 0x2cbe1018b2e8f2f 0x2dfa02ec24100b9 0x21c5924b7f8482) (w 0x220e1228882810f 0x3272551c0fb1545 0x12b45cc4b258512 0xf8625483e0895b)) (q (w 0x1dca5bdc59716f5 0x16ec43b47738a6e 0x275e2dd89d690ef 0xb5a5ccc49f173d) (w 0x14ec4b142d78bd2 0xa6629d829892c7 0x2e2a5cfc19b0f49 0x13143014b8b8336)))) (q (q (q (w 0x180e29d8252898b 0x20fa258c4b1153d 0x127c4fc483f8a6a 0x12a62548a86893f) (w 0x2e3a4b1c5f712c5 0xa1c5c649f996b2 0x127e2f8849e950f 0x2a5a54fc38715c9)) (q (w 0x2d2a54bc9e30036 0x19c4854ae5846a 0x2e3e31c86fd171b 0x195a64ec4d90ab1) (w 0x1902669c6630b76 0x22e266ac6390b7a 0x64447c48b980c6 0x33661a1837899af))) (q (q (w 0x336e33e813b0e81 0x1d9c3a885370e55 0x1d4a66ec5ed0ecf 0x1d5266fc7590a62) (w 0x1cba670c75b0a62 0x14c43814ce38a6e 0x14c43a14ce58e0a 0x96c1f94ce78e82)) (q (w 0x26bc4de425b8a06 0x14cc393430d861a 0x338e6718754935f 0x33a638185bd0e81) (w 0x1b5459888e70add 0x1c1c295870299d7 0x12a609d84a899db 0x23e634c88f90cf9)))))))))) (q (q (q (q (q (q (w 0x2c9a677c28906f1 0xfec2564b2783a6 0x323c648868e895b 0x2bc02681c099e3) (w 0x6b431d4cf38166 0x1be40d7865699eb 0x1864295861499ef 0x33ee21f857099f3)) (q (w 0x2ea267ec5b90e21 0x16d43924cff8372 0x1cc3124d018e5a 0x341667a86589a07) (w 0x341e35585bd0d71 0x342606a81b9024d 0x30bc0b6834d0019 0x354014802b13da))) (q (q (w 0x317e62f868e9a17 0x5a2686c41d0ae1 0x16f43884d0f8372 0x67c3354d118df2) (w 0x1a4a62fcc5f0352 0x1a62689c70d033e 0x182a68ac713033e 0x344268bc6af033e)) (q (w 0xac0564d19833e 0x132626482549a37 0x1c5268ec1b90161 0x254268fc7130a62) (w 0x14c431349518092 0x8cc6594d218c2a 0x14dc37e4d2390ba 0xb0c4db4d258e06)))) (q (q (q (w 0x26de563870c8587 0x1cf24d7c9af0e9d 0x21541f746218c42 0x14c429b8728958f) (w 0x14c434d49af935e 0xfc2fe4d278d32 0x181c38c45fd808e 0x34a638a87130df2)) (q (w 0x18b2695c3eb0781 0x31ba696c1b1035e 0x102c6814d199a32 0x34c60d4861e9a5f) (w 0x30f433a81a70c75 0x30f6193849e834f 0x34ce281846b0449 0x144148429113d))) (q (q (w 0x227e0028a969053 0xfd22c0c5811a19 0x10dc0944a978086 0x34d610f82909a1b) (w 0x189269bc3a30735 0x9a4433462580fe 0x34e60748b6684d3 0x22c24e8cbeb13a1)) (q (w 0x254411248a5914a 0x34ee03f818c97d7 0x19923c8c0ff0f21 0x116a0d5c6470356) (w 0x7745934d3d8306 0x34fe1b08034964f 0x167a593c1d7164d 0x22bc2b749ad935a))))) (q (q (q (q (w 0x34d26a0c5a311a6 0x13fc2a881fd0462 0xf0c1fb4d358aaa 0x35161b087069a87) (w 0x140a6a3c2eb0f81 0xb1c0704b7f96fe 0x19c26a4c129025e 0x209e37b86f1104e)) (q (w 0x1b8a6a5c20d0c05 0x219e46c871310ce 0x6e00d801908bd 0x1c4438a8b350e35) (w 0x333259ac7170cea 0x23dc3254ccd829e 0x1a5c60486929a9b 0x25a60a789689813))) (q (q (w 0x1b8c6a7c5950e25 0x354e4b287409aa3 0x266a54fca9f1975 0xb5c2f6499b8b2a) (w 0x1ca45ba863c9977 0x67c38a4b758d26 0x355e0cf87109aab 0x18f2604cb071811)) (q (w 0x1c4231ec70d0362 0x1a5a6acc6410362 0x355434d4d579aae 0x357633686a09ab7) (w 0x1eb26afc5950e05 0x64c33d47ad84ce 0x6443474d618d2e 0x19320c8c6750cb2)))) (q (q (q (w 0x53c54e464d832e 0x32540d78d50953b 0x1f8e3f187109ac7 0x359638a81af0cc5) (w 0x12da6b3cd630bd9 0x16544a14d69829e 0x190410682989ad7 0x35b607487748533)) (q (w 0x228c5ce806f03b9 0x14962aa83d50a4a 0x1b9c2f685950e4d 0x4455c87d71adf) (w 0x35c60a7830506c6 0x35ce1c28387092d 0x35026b8c8c51ae1 0x1f5c24484c11176))) (q (q (w 0x6cc1938305118a 0xa643a14d758936 0x155427886448533 0xa644c9826304ca) (w 0x269c2404299953e 0xed4106887709e6 0xb045d44481829e 0x15c40eb81870562)) (q (w 0x110421f88c908b6 0xf3c24b88a30866 0x1e446b9849b0a4a 0x35c414c8bad030f) (w 0x35d418283630022 0x16543a74299829e 0x17b424084418de2 0x35c446287d70912)))))) (q (q (w 0xc141b180111572 0x32ea278c14f064e 0x61c279c14f04c6 0x1d0c6ac820d0dd6) (w 0x1f5c14c818f09e2 0xd8c0088ab9118a 0x2b1214cc14f060a 0x130457444f1829e)) (w 0xa1c560857f0b46 0x126c0da8187051a 0x30f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1012654900665982928595003260938),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,11677712430),(9,515043509127709532471063355532),(13,118761685377159),(26,14362820694),(46,130302598029450),(52,122406174417886809864421391),(67,932341339932188702),(69,927837191354318991),(70,117658348617879),(91,972895730972352647),(94,282270278373146871828672757766),(96,8117414157133615882380),(117,2596440616365613601173681052311577),(120,1053959973032124502),(130,9335146994218279608473),(132,47834259185689),(166,102265185861787),(167,95),(188,144132232251097102),(189,56220363697737690618519574),(194,117657945956491),(195,2810224689523245672122619355940525145863626816),(200,7084261378817700397089),(210,4722659249284238778385),(211,105563586428961),(213,8855121781696299016225),(228,2089335797133173826439968242941962),(230,131951999442974),(231,531485236149411875),(232,15637995687),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,130307833077937),(244,3210089279036695240729),(245,139104328810709),(247,8375353294700218466342),(248,4722884455657577889851),(249,11678310534),(251,134156727967970),(260,2170465435547780508135207559380998),(263,4353683833213707083801),(265,2150183021712667094620374800023562),(267,1085496716369977517),(274,837765199746654346),(275,1053944579064430763),(276,1053937981860438154),(277,1053944578930204810),(301,71335294263840300300902575),(308,34156213151710491629985806),(311,8855432564711244300430),(331,1080969475564880016),(332,23021360656574428546028497764381317850575120375867),(335,1058459725174284427),(339,2596420804489207969654472941240351),(344,102266662445202),(345,133053390684339),(346,133052988022930),(347,134704335896755),(348,78622665596944),(350,174245343525690887222909672204452575641666),(353,139102986346675),(361,35968457975834282608156703),(363,309520977762821076142776508458),(390,40546382799059404216483635499561623578),(392,4612194960923368480800),(396,927828394320977935),(427,9039899997201130422428),(436,76171181365643983679062064),(443,12953460790),(449,247614909629780805311978291224),(495,14563532854),(496,481935193277063238),(510,1089984369185931345),(520,130307765969102),(544,15704449130),(546,133055337062601),(548,1058458625931436205),(549,13825335350),(551,1139543208419901470),(558,65289927305010855409795206),(565,129206173704365),(576,40377775098317615946313993392287604783),(577,4929066279031579845472555744329754),(589,16913244316),(590,1085496716772876464),(591,8965680619808069476383),(592,62128581632032),(593,67078129066063),(594,549504033107746847),(595,517964540790104138),(596,3948017612972643278877),(597,409860003831472142),(598,508963388580814862),(599,65288783224021183760269360),(600,355810211233259542),(608,1917155),(609,1982691),(610,307042983687456028022492430370),(611,1080992017566744744),(612,35969601890166022993207310),(614,553993337540452377),(618,8596714223584733085734),(624,1085481872895901865),(632,576511335140163601),(633,29411765864692417219230774002641657898),(642,139104530292962),(646,13429788193594314162220),(652,16913416315),(657,9335151511563211866284),(672,936862535436583047),(675,869293696008462390),(686,134704336044232),(688,132505379938449),(691,833234654902837280),(692,9298212923638247186507),(700,508942495779250208),(704,1139544310817661106),(722,134154445988024),(725,138554706968699),(752,35667554925223303713710118),(755,1094492369276207272),(757,7969961830324536705174),(765,13466420430076284846086),(766,963884130113773702),(767,14942159955973048975366),(768,14315123789751604543522),(769,355810761995796494),(770,14499591230488700059682),(771,4243237584543737667631),(772,3357699267022003896351),(773,711649014735487006),(774,139104530137272),(775,1099011914909532372),(776,851283145185796150),(778,80273610948710),(779,1089951383434608754),(780,1080944184179867760),(781,15052993570294320398402),(782,1085484072388919469),(783,702641815480746012),(784,1135040161366630486),(785,139104060383445),(786,1058460275534192779),(787,1053922586415644778),(788,1139544860371943580),(789,797205857883873336),(791,85772108693537),(792,86871620321313),(793,391843406298734618),(794,103916332540050),(798,927847086018904097),(806,5756068733877083168796),(808,684627416971264024),(822,414381198463688735),(823,517963990832963606),(835,508942495175229478),(836,4243246590093725286470),(849,932325396946477102),(850,968386083359547545),(852,80273610948662),(853,837749804301860922),(855,864771402066083904),(856,927821796849270862),(858,963869287847886934),(860,80273610948698),(861,409871000759689233),(862,68725584363552),(864,4243165518152532975645),(865,9298244509318241714379),(866,1135006073687965820),(868,5903674262249538740366),(869,139103791677621),(874,1139544861915488429),(875,869298093987987609),(876,8966090515553747280019),(877,73147982048515389874880712),(879,127557845917857),(895,963872585039945786),(945,864786795631353905),(946,495439944778072134),(947,16107815023),(948,102266997989522),(949,119311240405196),(950,113813011112078),(951,16107552879),(952,4722659247634904252433),(953,3800470679781707800623),(954,409860003831472150),(955,6420237140058287759494),(956,1058459725644046478),(957,119311441690777),(958,114904871215135),(959,102261426741275),(960,4722897968105123438651),(961,131951059845201),(962,4722915986902954598494),(963,121510599155912),(964,119311240405195),(965,977397681265098894),(966,116562259992721),(967,954876934080757899),(968,1094493471136538771),(969,4058747597217511890986),(970,9039999100585275711690),(971,128657693171867),(972,3357699270320807403551),(973,8855139778499468304443),(974,954876934013632657),(975,968386083359498375),(976,15704998011),(977,16108044399),(978,4722659249833927507985),(979,4243215057748501389391),(980,409863304178294798),(981,9298244508215508598956),(982,4169446081556575019022),(983,1094477525801844870),(984,1139543212648112304),(985,3948067152569081397327),(986,118211527385238),(987,128107534688406),(988,3468235601431167705102),(989,118211795427475),(990,1080959577744744497),(991,139104596893867),(992,4722929468561154310176),(993,562985691509096479),(994,1139543212648366288),(995,127557778735257),(996,139104530088114),(997,12952387614),(998,963850593868234838),(999,11744493598),(1000,105563720523806),(1001,105563317870616),(1002,117655193960495),(1003,16912957563),(1004,105565599572026),(1005,12885958746),(1006,707150362641645626),(1007,1134987379708313724),(1008,128107467563142),(1009,105563317551137),(1010,391843957598208031),(1011,806211407535628314),(1012,117658348347422),(1013,134154848501913),(1014,1080977173152391232),(1015,10670784566),(1016,1062978718233223343),(1017,139104530219186),(1018,941322697039339552),(1019,968388282987126926),(1020,9298028305192797995054),(1021,139104530268376),(1022,1139543210836205744),(1023,65289927187888124550340744),(1024,62871780463815627174445190),(1025,113261375897646),(1026,113260301770782),(1027,1134992872366907451),(1028,927847088032440384),(1029,121510196502728),(1030,121508115734677),(1031,1139543212648169648),(1032,119311173255314),(1033,9334975834338937225364),(1034,72846340875904694529400966),(1035,58337349238422802915295372),(1036,111608819572762),(1037,16913350779),(1038,132505715417264),(1039,131957100232815),(1040,129206173802669),(1041,1135039063399211180),(1042,131955691233424),(1043,76170960414542115163725850),(1044,1089989321216409735),(1045,517946946456313882),(1046,6494024117452704669832),(1047,132502963200105),(1048,70125667395876781571801232),(1049,6040182823),(1050,38690238463189494776291420),(1051,68611041800172726217302071),(1052,65289669010057027776749704),(1053,50033685176349),(1054,4353949547791886106646),(1055,481917598876090382),(1056,1085489020795486384),(1057,563012083009683516),(1058,936862532081139847),(1059,4501523500931586908202),(1060,4353724365610353369110),(1061,1139544862318485692),(1062,806209208243904534),(1063,851250702679736352),(1064,134706416558269),(1065,4353895502947090292758),(1066,132505379938511),(1067,4058747597217444741134),(1068,8744333220418295660604),(1069,129207784038539),(1070,1139543212648317098),(1071,292764215570333721),(1072,4243215040154167599151),(1073,1139544862318485724),(1074,644075223075119146),(1075,62266763971506925524615215),(1076,4353683833214512390169),(1077,4353949547791953354774),(1078,139104060407989),(1079,292188609947429303470743019567),(1080,1058463574136578253),(1081,134154714284185),(1082,851250702679670816),(1083,481918149437308975),(1084,968389382431228047),(1085,4169459592354651783182),(1086,8670987639222433071242),(1087,7416487435123968778406),(1088,68727396483163),(1089,1080969473349263407),(1090,936862535705018507),(1091,563012083009585200),(1092,114363102093451),(1093,968390482010407111),(1094,7084252354570109820987),(1095,121510599164104),(1096,995413729243439254),(1097,1085485721589465289),(1098,118211594494102),(1099,8966086007002491936902),(1100,119311374540934),(1101,139102785249468),(1102,7084401006900703273116),(1103,1089989317391147143),(1104,119311240364231),(1106,9298249016215665836232),(1107,1085495067438227601),(1108,936862535503847583),(1109,35667370430758769427669039),(1110,70424282919606135317520431),(1111,864792845294567576),(1112,134156526485704),(1113,9335137998562555035821),(1114,58337054090517623562469515),(1115,128107333427404),(1116,4169459582458443063313),(1117,9039481125597648486460),(1118,133055471313042),(1119,4353895502396998934550),(1120,132506990534857),(1121,576523981403512926),(1122,16913006721),(1123,7637843847213575487627),(1124,133605831188693),(1125,76171182131344440615600298),(1126,553978492321464352),(1127,553993337540182041),(1128,134154848641193),(1129,16376332457),(1130,648548036309671951),(1131,7711662356395339276303),(1132,7600923336362504347663),(1133,131953878589552),(1134,1135039611745673331),(1135,409875396927135769),(1136,562985691509047322),(1137,563017031550353502),(1138,531473140380385302),(1139,98968060395688),(1140,9298244509318241820880),(1141,9335137989768072790221),(1142,562982392370028573),(1143,64986588856281901023961222),(1144,4722897968105995878491),(1145,5755866086190589853727),(1146,36876296263881448235851818),(1147,355801964828901393),(1148,47758325718347692778979350),(1149,4612109407376003186762),(1150,7600635086198767599663),(1151,900821639964467334),(1152,1139539913509298381),(1153,936862535235395729),(1154,62129655578703),(1155,972895731106570441),(1156,35667370430758769427931215),(1157,4058707078016749674510),(1158,4058707078016749789201),(1159,977399330801049742),(1160,65288783476248604570755208),(1161,1085489020191482032),(1162,972895731106562248),(1163,61057026490673648194666635),(1164,576529477887787040),(1165,98967590600758),(1166,8892199941622528737425),(1167,4722929499901061333083),(1168,1139543211440201929),(1169,725149913113362480),(1170,130306356682952),(1171,927828388281180175),(1172,1099010816136118481),(1173,117570471175457090184601610),(1174,55616491349509745386070151),(1175,133605831155925),(1176,1139543212648243404),(1177,770182610516664370),(1178,35738154893337),(1179,562985691509096473),(1180,1085495067505270953),(1181,576529477887787088),(1182,1062978719843991756),(1183,932356186829086859),(1184,119311374639250),(1185,576529479699906651),(1186,977351494192562208),(1187,4722875441310759321679),(1188,62128313196576),(1189,4501415414540529975325),(1190,562999985160208413),(1191,9335151512113102061741),(1192,114363102224523),(1193,118761685926023),(1194,4722789871818059030553),(1195,133605831139541),(1196,37783433278374451018612767),(1197,114363102478471),(1198,139102717935797),(1199,932356186828890247),(1200,963884683359764680),(1201,508966136822898735),(1202,4722915982504236924983),(1203,977351494192562256),(1204,4501419935184131153951),(1205,549489738181656650),(1206,1425454),(1207,8892375600151817486536),(1208,127557845917865),(1209,98967590600794),(1210,138549069062174),(1211,3468253628474060939289),(1212,139104530301148),(1213,4722789871818058752025),(1214,139104060145845),(1215,9298249011817350627508),(1216,62870046267194771252543623),(1217,128651115585590),(1218,1085496717980852429),(1219,716158662817660982),(1220,64383048328715367900954771),(1221,4722659247085215547417),(1222,423388948413816864),(1223,17594266632214),(1224,549489738181656602),(1225,562985691509030944),(1226,35738154893343),(1227,770176012641493006),(1228,133605831123122),(1229,4722848424660730241079),(1230,1058462474557808840),(1231,1053956675907190982),(1232,131955220422710),(1233,1053911039865626678),(1234,14564352151),(1236,1053937981860438159),(1237,16980517057),(1238,70125667094105364464410684),(1239,15705161839),(1240,102265051635847),(1241,391843406298734606),(1242,4722897968105995878459),(1243,963883582840430656),(1244,9335142504913780195529),(1245,9335137965575863779358),(1246,3468402267056396263453),(1247,4243233079294843084879),(1248,7896143326083259367563),(1249,8634040111179429937352),(1250,1139544860908806301),(1251,9298240006267967611082),(1252,9335137998015013961932),(1253,9335147005763084976315),(1254,36876480744838482845556810),(1255,833236304170188832),(1256,963857191876878359),(1257,1139544312495145137),(1258,4611978784841914384401),(1259,4722897966455855734831),(1260,698105774689484831),(1261,118761685434451),(1262,1139543212648267957),(1263,4243174525901812154442),(1264,544757697290793403921059741836),(1265,118211594018951),(1266,1062978719844114637),(1267,423388948413816861),(1268,302092130261716851470801526863),(1269,972895731106177177),(1270,139103053611165),(1271,7785075489943191248970),(1272,70427898814747242860322966),(1273,1089989871509602502),(1274,725149915059814480),(1275,8375371313497647243314),(1276,1053874751619325966),(1277,132506990485703),(1278,132506990485680),(1279,4169256924873861890073),(1280,121509726724252),(1281,1139544311555875029),(1282,869298643206905995),(1283,62871706699349633019265160),(1284,38690238463189493366661179),(1285,67078129041473),(1286,851282595832750218),(1287,1094498968695120058),(1288,1134993977985957921),(1289,833236304170287136),(1290,132506990739537),(1291,1139544862318100653),(1292,133053592002706),(1293,9335137998014275797193),(1294,977397131509285006),(1295,1058460275534569670),(1296,1139544860908855453),(1297,133055337078985),(1298,968387729405624455),(1299,1090000867968008396),(1300,4401812785201006746261078120685666),(1301,534854176828936409132123234440),(1302,1139544862318362829),(1303,86865042743313),(1304,9298244509316899528908),(1305,132506789249228),(1306,14564384972),(1307,14564294809),(1308,14832836817),(1309,1135040163179331785),(1310,4058639506978097152031),(1311,127557845917849),(1312,1139539913106481325),(1313,139102986395829),(1314,129207784546474),(1315,1139540462862180509),(1316,4722875425365692899360),(1317,1139543212648235177),(1318,122407096840658888262115334),(1319,7084346957107501006992),(1320,1135020365459718225),(1321,134706416214162),(1322,1139543210634641553),(1323,118760611709065),(1324,9335147008512400982216),(1325,423388948413816857),(1326,9297807567234043133999),(1327,15704383542),(1328,562999986166915103),(1329,936862535235526815),(1330,83015275634714),(1331,1085497818096500936),(1332,133604757168309),(1333,8634008583232654786698),(1334,977398780843909322),(1335,1139544861982793937),(1336,76472675500278829288685715),(1337,35667554925223303713710150),(1338,1139543212782420168),(1339,118761551495349),(1340,62871485144761566481203340),(1341,869298643206905910),(1342,70427603630808318149271692),(1343,139102986313901),(1344,133605830910133),(1345,1139543210836074669),(1346,544755278406032920444406988938),(1347,132505379643537),(1348,974935),(1349,869296444452053046),(1350,409845160357371918),(1351,86871888756769),(1352,114912791191690),(1353,968388282986668167),(1354,941365585442832528),(1355,936862535571259531),(1356,98416425255046),(1357,1094498968359354514),(1358,563014832191553595),(1360,968361341193633882),(1361,968361341193633816),(1362,7342335626572483805222),(1363,8596714223584733315110),(1364,7896138802688328556678),(1365,1139545412074086607),(1366,1135012665119735840),(1367,105563720646689),(1368,1085496717980573866),(1369,14362271834),(1370,1089970077414260850),(1371,62871226962395530910769183),(1372,128656685785135),(1373,837768498281513018),(1374,138549069201438),(1375,810742502202261534),(1376,864790096045736000),(1377,1135039612953428137),(1379,1085484072322023622),(1380,121510397894802),(1381,1139539913509134509),(1382,950310105017442335),(1383,131955220938833),(1384,1139543212648366256),(1385,139104530301116),(1386,435806883542358030672054009992),(1387,531472589483352086),(1388,8375371309099063795754),(1389,7969961829221736317074),(1390,116010960453811),(1391,1139540462124204220),(1392,1085496716369961130),(1393,1085496717980590253),(1394,130304208887976),(1395,1085497268139139241),(1396,133605830893749),(1397,914332989542064274),(1398,65289410570967669760229521),(1399,133051511169054),(1400,35737886392352),(1401,139104060137653),(1402,1135009371282956318),(1403,9335151509361906786461),(1404,1049457474863251662),(1405,35738154893344),(1406,7121294485151041167390),(1407,626471108910877312182517514278),(1408,626464157735231702525732356240),(1409,8892199937224012447774),(1410,86869404999710),(1411,10604175390),(1412,869296444452093982),(1413,65288672696703320975310984),(1414,508963937866612783),(1415,7527100332376132321416),(1416,1139539913106628796),(1417,7527086821577518686344),(1418,3210089283435748392991),(1419,134703866249397),(1420,716156463526002742),(1421,119311374590104),(1422,576529477887721504),(1423,864776894657339417),(1424,8707921672960638042284),(1425,127556033904821),(1426,869293696008462448),(1427,9298240006262598221958),(1428,1058463574068936843),(1429,711654513434615946),(1430,711653963477475462),(1431,128103306305670),(1432,124806650757288),(1433,1135041812513841332),(1434,76171182126824894981734459),(1435,563012083009675324),(1436,4612194984015327404061),(1437,65288783237538580517322812),(1438,8855148774704546054174),(1439,995413729243398294),(1440,139103053717688),(1441,14027399352),(1442,9002983991054970454168),(1443,810742502202212376),(1444,1053941280395296874),(1445,98967590625448),(1446,927840490828922958),(1447,113254932537383),(1448,1139540463734718649),(1449,1085497268139204793),(1450,4058499894839288782865),(1451,139104530268344),(1452,15704383535),(1453,85765866643483),(1454,3948017612972643278879),(1455,128655343706227),(1456,517963990765592601),(1457,1982583),(1458,117657944973335),(1459,517946396499173398),(1460,810742502202245213),(1461,1135024764043100249),(1462,544755279439118145865691332752),(1463,711654509138894875),(1464,6862891406993494630427),(1465,98967590600806),(1466,579418203895087810578760466479),(1467,70376932425838),(1468,1085495067438088337),(1469,391843957598109727),(1470,4722659249834464370713),(1471,9298240006266356580493),(1472,968367938397724810),(1473,833265447470293131),(1474,134703060787329),(1475,355810761995763743),(1476,623985859804967667872587481233),(1477,3468280645673778593809),(1478,4058707078016749920273),(1479,510087516549346494384437674031),(1480,8855301948225745174700),(1481,4868293345967603203088656224075916),(1482,927843239607869518),(1483,972895731106341011),(1484,409860004838105105),(1485,3468402267055859392538),(1486,8744693534779314937998),(1487,4722659249833927499793),(1488,644064778452729887),(1489,7895918079570966880271),(1490,7895990152011029422129),(1491,7896048723000072126550),(1493,8892294512816187121750),(1494,797205857883873312),(1495,562985691509096480),(1496,72845455256526777952116878),(1497,1139539912234213546),(1498,1085496716705767594),(1499,139104060121269),(1500,1139544309005484189),(1501,936862535503978671),(1502,9335133493863080435884),(1503,36876296268389996135407695),(1504,133605159870645),(1505,3357663238224448061471),(1506,38690016845524641283047447),(1507,537328847096122237376208683148),(1508,131948845293658),(1509,64683361227659217336443014),(1510,35738154827808),(1511,139104530170044),(1512,9335110968169972957372),(1513,68725382758432),(1514,1049437680767467574),(1515,1049431081818857606),(1516,4538191809097368862745),(1517,127557040537753),(1518,13825335343),(1519,1002758937318736161087940681743),(1520,138546720366646),(1521,1098999819476074648),(1522,128104782962799),(1523,132505044066449),(1524,1080912294382583840),(1525,7674777882052298899627),(1526,138544371122208),(1527,1085496717980688557),(1528,134154915586201),(1529,139102717911193),(1530,7083941572658568880154),(1531,16242262139),(1532,9335110971468507898056),(1533,463901001410535438),(1534,1089999766509543502),(1535,72540272038815958806691888),(1536,995414823251197984),(1537,131955220668463),(1538,7600923328665922953231),(1539,475423383093905320340380647456),(1540,1053955573106606110),(1541,138548129538064),(1542,1080949679992332315),(1543,117660630130774),(1544,58034268904477848517402656),(1545,927827290380263451),(1546,9297996753056968851550),(1547,2535593382718844513869897874538527),(1548,117653784223767),(1549,35737886392351),(1550,4095469949128779497487),(1551,66497856833787026402918545),(1552,53198971783200660266270860),(1553,435803256211424802027778613279),(1554,102265185853575),(1555,72845418363038630533013646),(1556,972889683121340597),(1557,837719562094108699),(1558,66498483964537087903039633),(1559,76472675437228434505547921),(1560,55617266144289887205113992),(1561,76472675473257231524511897),(1562,1139544312159510685),(1563,62870046285209169762017416),(1564,508942496047685664),(1565,55616823422429918951276689),(1566,8965680619808405020703),(1567,133605159796917),(1568,133605159772313),(1569,131957099815024),(1570,138554572234864),(1571,65591937173778705698422924),(1572,64684505060910222651138134),(1573,1753207),(1574,810742502202245148),(1575,1080962878159519856),(1576,927827290380312609),(1577,70728027219221609805037674),(1578,116010960494771),(1579,1099011914909302969),(1580,71635238106271946609098888),(1581,9334903784443024400552),(1582,133606233538741),(1583,105563720744993),(1584,98967926169768),(1585,128105185681579),(1586,1089970077414260855),(1587,974963),(1588,837755296490463263),(1589,133056611958907),(1590,1053948423999193194),(1591,102265185591326),(1592,9335151511563211907253),(1593,15704481894),(1594,138554170097787),(1595,71334740848004539675189385),(1596,563012083009323025),(1597,16913399937),(1598,8855491099955487432747),(1599,9298212925839082635358),(1600,1135035759562022942),(1601,138548129783824),(1602,8389615718),(1603,409860003764289553),(1604,9335151497266473664664),(1605,1080969473886650401),(1606,16241868923),(1607,105563317084191),(1608,86871619674145),(1609,102264782938136),(1610,10201522200),(1611,133051108515864),(1612,12483256374),(1613,86871888822305),(1614,1085497266528452713),(1615,1080914494144241696),(1616,83569729544279),(1617,927827295346475041),(1618,1080949682677350433),(1619,465519862336850895076083253388),(1620,869295894763380881),(1621,73147133381172415805235314),(1622,869298643206905946),(1623,9335147000263379091624),(1624,76473524226176294021570712),(1625,76473450479738993033724076),(1626,66800715464475091397607563),(1627,409860003764314134),(1628,1135009369000501275),(1630,9298212957725321977899),(1631,8929305058264329347104),(1632,7121285486749087408273),(1633,1058470170803527819),(1634,113262180917326),(1635,66498041368780108440174737),(1636,58337459990950886725853323),(1637,7674777874904198037638),(1638,702593979610554390),(1639,7121285486749087408281),(1640,1080981568514555993),(1641,1053944577587634200),(1642,102264246067216),(1643,3468253615279787155478),(1644,7121271974300937879709),(1645,85768752554011),(1646,8855364967280755523678),(1647,133056611369071),(1648,138554169589871),(1649,138552290541679),(1650,128655343607866),(1651,15704383578),(1652,12483256422),(1653,76473561196237180582133928),(1654,131953878491194),(1655,7121289990348245041297),(1656,105563720712225),(1657,4219216619733198953004432920502408),(1658,864770297587572761),(1659,864793393237540897),(1660,1080944184179867759),(1661,1094496219781808306),(1662,105561371533376),(1663,56825306493165181198278795),(1664,133054732394574),(1665,1058460275534078091),(1666,864774701003046945),(1667,837749804301860987),(1668,55616380669045303061651592),(1669,626446022704158281875865084041),(1670,65289853522512868277403784),(1671,56825306493165181198278796),(1672,105565599522880),(1673,927847086958428193),(1674,105563720302625),(1675,7084261373319203307553),(1676,864793393640726561),(1677,62871558931738411075223692),(1678,62870636581023926715531404),(1679,128655746261056),(1680,1053922586415644783),(1681,76473450479738993235148974),(1682,113262180819002),(1683,128653464559646),(1684,73148646027704951424679983),(1685,941364485930737802),(1686,83572547919905),(1687,1085496716705276043),(1688,5756041752418271633441),(1689,71335294236807155986841738),(1690,596758434229898198144056254608),(1691,128106930692230),(1692,4243016880121228550169),(1693,7637672709877644050571),(1694,972895731106193567),(1695,14362599510),(1696,9003105606939023245464),(1697,8634008583782410600586),(1698,131952066560058),(1699,38690238206452976041852953),(1700,534854175943384603354314457224),(1701,3947959048583220944910),(1702,76167639856504653008330778),(1703,105561102745655),(1704,12885876800),(1705,4722915982503632912439),(1706,1053947873034772511),(1707,105563720204321),(1709,1053947876525031457),(1710,76168156365345867661131835),(1711,102262567813175),(1712,711654509071835169),(1713,105563317788705),(1714,1053947876122378273),(1715,58034047728228437985050657),(1716,70374918914080),(1717,4722929493303119011895),(1718,3357573164031870754841),(1719,7600635086198230728782),(1720,76170960639795221102182459),(1721,16913244361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea292c14f1719 0x1c541da8525030e 0x4455c82990e22 0x53c6b8830506c6) (w 0xf545d68554830f 0x24542198497079e 0xbe46b342999ae6 0x11ac27985a317aa)) (q (w 0x15445ee8565040e 0xf2427e85030aaa 0x10cc24b83cf07aa 0x1f5c1b18011122a) (w 0x23146b9853d060a 0x61e0a78299030e 0x202437189650e25 0x231418287d706c6))) (q (q (w 0x61e1ae8187029e 0xa6637b89650ea9 0x1f5c1b180110a76 0x23140c3872f060a) (w 0x30220c3c35d029e 0x354c37544f392d2 0x200c1068a3c8a4b 0x1f9e3f385709147)) (q (w 0xc143eb848910b1 0x1f5c5838b7690b3 0x1f9a4d3c8c5060a 0xf3c24b8433087e) (w 0xc143eb8bad0aaa 0x269c42c8141064e 0x1f9e19388c5030e 0x1f9c0cf8187134d)))) (q (q (q (w 0x21665e188028fcf 0x2ddc4d3c5950dc5 0x1c4c46283050fae 0xc1460a47e78fce) (w 0xb8c59d4a3d829e 0xa1c4b94995932a 0xf3c4894a9f851a 0x1c4419389949227)) (q (w 0x1f5c24487e70d2e 0x1f9e4628187060a 0x265638685370e25 0x2b1639285370e81) (w 0x1f9c4028995187a 0x27bc22d47e7830e 0x2c0c5848c3e93df 0x125c4898b03850a))) (q (q (w 0x1f9c0c384c11192 0x2cee1ad80109613 0xa3c13f8b751005 0x1912401c91304c6) (w 0x98c147827f1146 0x50440188f71226 0x190c2ca837684ff 0x125c4898943051e)) (q (w 0x200e0ce84c11192 0x9fa451c59516e5 0x130446484971006 0x17c43f381871612) (w 0x125c219891484ff 0x61c6b98b031226 0x11ac48948038fce 0x35ac3734b038792))))) (q (q (q (q (w 0xd6c42c4b098e4e 0x168c1ea879490b3 0x10cc40582ff092e 0x21640cc8915192a) (w 0x1f5c4018b0916ee 0x1f9c0c38d73060a 0x117213fc5f104fe 0x2cea22ec0050192)) (q (w 0x244a3cac14f17ba 0x137c4b94803851e 0x2c262ca86ea90b3 0x53c18287d70a49) (w 0x16540a788e28a4b 0x9fc2f8852491c7 0x1bda13fc7e70f2a 0x14dc51e85258b2a))) (q (q (w 0x9fc39788c50eaa 0x117622e87688f2b 0x1f9e0a08d4d0e5d 0x10fc2b8845d0b45) (w 0x6743f3445d8866 0x117424b88030c96 0x9fc3a486a10f2a 0x61e1828d73030e)) (q (w 0xac213fca9d0e2d 0x1bc31347958846 0xc143eb8cdc8fcf 0x1a0251ec14f030e) (w 0x1b9a254c7570952 0x354259dc7270b2a 0x3243b44b75864e 0x22c424488ba971b)))) (q (q (q (w 0x35cc0c383050fae 0x1c5a45dca3d16ea 0x61c45d85ef0be6 0x3a465b48bb86ba) (w 0x15bc17b8794947b 0x1bca5bac5a30ada 0x13ca5d4c7510b2a 0x245420b856509fa)) (q (w 0x165431b44f39162 0xf541e484f2975b 0x22ec6b9845d0716 0x61c18287d70912) (w 0x6c4c044f38be2 0x26060a789f49177 0x15944e388350e85 0x17bc3eb8489122a))) (q (q (w 0x22c42bb84f30e8a 0x117424b83c9030e 0xa6222ec3051ae6 0xc143eb8c7b029e) (w 0x1cbc0c3875f0a5a 0x64c326418788ba 0x296c25186648327 0x23144a14299829e)) (q (w 0x13ce112850288bb 0x193638689550cb5 0x29f241ac14f118a 0x9942ac8645036a) (w 0x198c0d7899304c6 0x1172240c3270902 0x442408713134e 0x1f5c41a89af06c6)))))) (q (q (q (q (q (w 0x263222ec14f060a 0x118c24482991ac6 0x35a214cc14f08ea 0x117414c827f1ac6) (w 0xf5c1ea83cf0936 0x26bc4628439092e 0x61c2318475106a 0x9fe24483050fae)) (q (w 0x9fc32f89550e21 0x11d446284630912 0x12da13fc14f030e 0x1224231829999e2) (w 0x11d4462827f029e 0x53c326427f830e 0x53c64a85ec88bb 0x118c2448d69035e))) (q (q (w 0x964008448188ea 0x1d9c29d85031082 0x118c5564559829e 0x53c6b3464d830e) (w 0x11742ac84810c9a 0x1f5c23188c508ea 0xf541e4827f0912 0x61c21c8497079e)) (q (w 0x25ec349427f860a 0x17c423184890cb6 0x18c425b445d829e 0x12060a784891006) (w 0x199434e8a3d0de5 0x12040a785f1128e 0x118c244835d08ba 0x11d42f88439092e)))) (q (q (q (w 0xd744bd869688bb 0x17c423a845d0cbe 0x9fc0c384630912 0x16545bb427f829e) (w 0x1206584874088bb 0x231423a89550cd1 0x9fc23184890e36 0x35722acc14f030e)) (q (w 0x1d6c1da848906ba 0x2dda326c72f0e92 0x1d6e39785370a4a 0x98c3fc8067132d) (w 0x200c420864b0a06 0x28e43ad8c7b0bea 0x1cbc29b83d50f0e 0x125c2ac864d0eaa))) (q (q (w 0x61c21c827f1ae6 0x1a4a033c3050fae 0x19d20c3c7250eea 0xe5c3cf427f937a) (w 0x1c440d4867a8ab3 0x2a6c06485748c9b 0x3dc094475b88b6 0x53c3c047f981aa)) (q (w 0x20d61c28a008f03 0x25a24a3cc9f0e49 0x34b468249558b7a 0x15bc211876892f7) (w 0x183418284c115f2 0x265e033857b0b3e 0x202c162882106a1 0x15ec18288350c52))))) (q (q (q (q (w 0x2cea4d3c4330c1a 0x1c5a4decba90942 0x34424e3c5f50bf2 0x26f44e385ed06de) (w 0x25ec0a78767060a 0x5140b4804d1106 0xc0c0eb834d058e 0x40400881830a0a)) (q (w 0x108c17183630d4a 0x2cf40c34183829e 0x61e4a380e30eea 0xbe42828c351661) (w 0x1edc0c1818719e2 0x12544f684dd0746 0x12244cb8af9134e 0x15ec2cf88d30c1a))) (q (q (w 0x3a44c7418380ce 0x2cc436a84c0830f 0x18344698b7505ee 0x19c18281830af6) (w 0x17b6628870c8307 0x1c5a4a3c1a90d01 0x324425b479b8f36 0xd4411b8840932f)) (q (w 0xc1426087f30582 0xf3c033857b0c52 0x269e0c184390932 0x12cc2f683fb1915) (w 0x26f60a789c7096e 0x60c23a8463134e 0x328c25b49a78912 0x4ec18649f5829e)))) (q (q (q (w 0x12cc1fd8ca49403 0x27d60a789f5096e 0x27d42fa84a90e55 0x118c24489a71356) (w 0x12a60c1806708ea 0x19ec0d187db096d 0x11d432f848908c6 0x128a25bc14f0306)) (q (w 0x269c4d587450902 0x1e8403384a90e4a 0x11c403389ed060a 0x263413f44a98306) (w 0x1bc022818d031e 0x113c12c8291044a 0x15c420b89a512d2 0x140c4108b310582))) (q (q (w 0x1f1440784df09fa 0x16f42bd8463060a 0xc3433b427f829e 0xc360a785bd1826) (w 0x25a60a785bd1401 0x11d4231827f1379 0x269e2ca867084ff 0x25a433e86810946)) (q (w 0x9fc4d585bd061a 0x12dc186c31f0af6 0x12641e783d50792 0x12a42bd84390c52) (w 0x12de0c1848900ce 0x68c25b89ab193d 0xc34392865f0cf6 0x18a41e783d50792))))))) (q (q (q (q (q (q (w 0x15ec21c84890932 0x12a40c1847500ce 0x19c0c1847113da 0x193c0d0866a80cf) (w 0x94a0c1c1910326 0x53c3c241919106 0x1d242f987108327 0x142c2f785c28343)) (q (w 0x1c4c42b86e28347 0x2e5c56d430d91b2 0x12de1af87008953 0x2432335c43319f5) (w 0x53c0be4785829e 0x215e0a789ee82fb 0x1c2c2f98d5f16ed 0x206c03386f90dc2))) (q (q (w 0x35ba486c361135e 0x25a60a788c5135e 0x27be0a789af18fd 0x25ac20b89451229) (w 0x27bc0a78441076a 0x1224462881b12d2 0x266c37149459ae6 0x3454604819f1aaa)) (q (w 0x243446289451a26 0x68422e86ea921b 0x206c4d7890d0e82 0x125c4018b8e8343) (w 0x1c140088533076a 0x1cba22ec14f0dfa 0xd6422e48038be2 0x19c1ad84c11192)))) (q (q (q (w 0xd64380445d8342 0x6860d0806708ba 0x27fa22ec2290639 0x1cac373865b035e) (w 0x53c25c49458e1a 0x25a617d8cce8973 0x1c142f7899b0dc1 0x1c0c38587070dfa)) (q (w 0x27d60a78d6e93df 0x19c4f783591219 0x19c25b890d8342 0x2fec0368696896f) (w 0x1c4413386eb06c2 0x1d0403387010e4a 0x1d1425b86d306b2 0x19c0d0890d0e02))) (q (q (w 0xf541e487f08343 0x10cc21c8914896f 0x1fc60a788fc8da7 0x349438189650dc1) (w 0x53c46280670fae 0xb1c4918b8891fb 0x23145ee830d05c6 0x118c23a8996921b)) (q (w 0x2314186890d0b46 0x2d2c2bf814f17ba 0x81c18a831b149e 0x140c131836109be) (w 0x122448985510892 0x441e483d5079e 0xc360a78497096e 0xc6e3a881ed0de5))))) (q (q (q (q (w 0x12de48a85651161 0x12dc23184750531 0x2314244836109fa 0xf5424d830d029e) (w 0x1b4c24b88fd0792 0x1b820d0c1a11ae6 0x1f5c692870311c6 0x6841ac80670e16)) (q (w 0x29a44698b448343 0x1c1a14cc433087e 0x266c381430d8942 0x6a4600449b8e0a) (w 0x126a25bc14f0ce6 0x1b8437e87010fb2 0x17d424d48e380ce 0x68447189ab0e0e))) (q (q (w 0x19c37086fd0e02 0x238e08a81688937 0xb8c287884f15a5 0x12dc0d4860d1162) (w 0x1be42bd88350ce6 0x33dc18644b78fb2 0x18342cf82f909ba 0x30d451a88d11662)) (q (w 0x122425b849513da 0x22c2186c5050af6 0x15ec244883512ce 0x26ac38383fb0bea) (w 0xbdc67544b7829e 0x27b41a588d11772 0x126c2bd830d096e 0xc360d080670dfa)))) (q (q (q (w 0x1ee224dc06d02f9 0x53c47844b7829e 0x213e07484b08f73 0x197a478c19f0d15) (w 0x1baa47ec6630b72 0x7e44e9490d9306 0xa6621c82989247 0x18a426083130fe5)) (q (w 0x6842bd830d0532 0x1fcc62d86288533 0x15ec18684c10da6 0x32ba4b2c8350342) (w 0xbe44b249679662 0xa6423a860d11a6 0x154214cc1a10af6 0x11d44de896589be))) (q (q (w 0xf3c59888d308c6 0x12642e7833b067e 0x122441a86d30c52 0xa64282857b061a) (w 0xa6618683590342 0x4640ea814902d1 0xabc3db8559022a 0x130412087f31a82)) (q (w 0x167c26e8bb90a46 0x9062bd8341146a 0x219c2bc81790d39 0x38c55788830632) (w 0x5540af87b714fa 0x4418e83610266 0xd7c15582f91722 0x141428b84f71662)))))) (q (q (q (q (q (w 0x2ee417188d10482 0x167c26e87670822 0x27b42bd8495146a 0x272c1ac814f0682) (w 0xc3414c84950926 0x53c0bf40118342 0x5e60a784ba82ab 0x12120bfc14f0301)) (q (w 0x53c25a4181829e 0x9060a784b28343 0x113214cc14f08a1 0x53c243430d829e) (w 0xf8e0a783e28823 0xf9a1f2c14f07c9 0x53c47d43e7829e 0x11460a7898c889b))) (q (q (w 0x230a242c14f13bd 0x53c4da4487829e 0x12d60a789e68967 0x25da25dc14f1735) (w 0x53c4eb4523829e 0x7c60a781f090cf 0xa9a241c14f0905 0x53c5c542a7829e)) (q (w 0x23460a78c169187 0x242a075c14f01d5 0x53c0bd48fb829e 0x242e0a78cd682f7) (w 0x10420a7c14f11f1 0x26ac3b048f98266 0x25de2fa85f10eba 0x17424c1c35d0d3d)))) (q (q (q (w 0x265e2c2898d9252 0x29da4b8c4df12e1 0x4dc0be499b85ee 0xbf44bf8970826f) (w 0x25fe4d581e309be 0x26d65b289d10d15 0x2392186c4170619 0xa1430e49bd936a)) (q (w 0x144c23585549397 0x168c457857093a3 0x1d92457c57d0866 0x5524e9c5df0766) (w 0x1f9434949d781c6 0x1bba4efc7230dce 0x279e39a86990fca 0xca633e83290e05))) (q (q (w 0xf8a4f7c9130715 0xe3c4724a018766 0x279a51ec5dd11cb 0x279e37787030542) (w 0xe741e1800915b5 0x2dc2527c3f507e6 0x25b252dc98f0eea 0x18c0aa4a7786b6)) (q (w 0x18fa556c96d14fb 0xb4c2bc463f9746 0x8541214b0984ce 0x90e1b1896c842b) (w 0x122425c4b3d84ce 0x2d96026816a968b 0x29225b8c35f12d9 0xb8c1b44b75863e))))) (q (q (q (q (w 0x186a1b4c2670b46 0xdba233c46708d2 0xb2418144698bba 0x2e2e0cc81548c37) (w 0xf8a5c7c35d0e31 0x4cc4c74b97876a 0x2e8e02f81549737 0x30a25e1c07307e9)) (q (w 0xecc2264c01946a 0x168c26e855c889b 0x1b41f2455d8b4e 0xe2c2c48ab487cb) (w 0x304e1fc84b89813 0x13ba60ac7b709c9 0x155a60bc5e30bd2 0x32345bb4c2989ba))) (q (q (w 0x14ec1b08b63187b 0xd8c36e807b0e5a 0x207640e8128987f 0x17e40a18c3f0319) (w 0x6a434181b10c92 0x30fe0cf869f031e 0x314603a806f0c2d 0x56c0948a390159)) (q (w 0xfe4120415f82be 0x90431580b28483 0x4a4093846305c6 0x2b2120c7090bf2) (w 0x36c0ab862b8ac2 0x906245824098b7 0x57455a82c90ba9 0x2cc5d880ad051a)))) (q (q (q (w 0x5740f380aa8593 0x103444d86231262 0x9043b082c90ac2 0x57c62d8129024e) (w 0x79e2978b7682bf 0x32340af82418eba 0x51430b8747004a 0x1b7461f8c51031a)) (q (w 0x17e45b1836106c6 0x6a434181b10c92 0x67c34f81af0cce 0x2d8c5bb415f831e) (w 0x1d7429785f90593 0x36c31546238dba 0x14ec5bb462b8226 0xfcc62dc72d187f))) (q (q (w 0x2b4015838b0792 0x31fe2fc8b630ac2 0x322e056811b0b45 0x10e4645840b18b5) (w 0x5ac0b4885118fe 0x1b7464686230c56 0x1340a2836106c6 0x3d407c8c510c2e)) (q (w 0x199c341864902be 0x6bc0d481b10d3e 0x63c5b185f9033e 0x188e2fa81e682bf) (w 0x57c5c74c5196c6 0x316e1ad8718971f 0x2ac65482891569 0x31fe089811501b2)))))))) (q (q (q (q (q (q (q (w 0x1c641478c510eb9 0xa408d8cc898a3 0x316c36e8c510156 0x13401f8149191a) (w 0x314632486670e32 0x1cb262dc2f51569 0xd640a94c8b8946 0x316e17d8c5a993f)) (q (w 0x1c640638c51193d 0x24ec3a34c518d06 0x2cc1fc813108c6 0x2ad43b085f10052) (w 0xde41a181630696 0x322a64fc05518b6 0x2d8c1ac8c8d07ea 0x331c21c838b0742))) (q (q (w 0x2ad406c83431222 0xa2405280a30eba 0x15c62d8c9f051e 0x308264fc68300aa) (w 0xd1c1a18ab50512 0x1a0c64f8c7f02d2 0x5ac51c81309843 0x1d1c0a0817e98ff)) (q (w 0x17c0718cc10e12 0x36440b4c9f98b6 0x327c0498289156a 0xd1c4718ca8902f) (w 0x3144610881700aa 0x65433386490d06 0x2e3c34f8199033a 0x205e0af8719031e)))) (q (q (q (w 0x322a5c7c2ff1951 0x16ac1c5875d080a 0x2d41a583a70ac2 0x25a40148379025e) (w 0x36c06c8ab50512 0x25a65c78c5b16c6 0x49c0b480291955 0x25a65c78c5b12d2)) (q (w 0x3640b18cef1569 0x336455a4c2198b6 0x308409380290146 0x1a0c5c78c5b12d2) (w 0x1a7c0ce81950c92 0x57c38c818f06ba 0x28c0934969902e 0x30860ae815706f2))) (q (q (w 0x31460948a390169 0x2ad264fc05f02fd 0x316c1a181591876 0x14641f98c8a9877) (w 0x264053878713da 0x49c09581730056 0xa243ae8ab501b2 0x308461d8379051e)) (q (w 0x19243418b8f18b6 0x63c5b1819d032a 0x25a440b815f0e32 0x205e0af87191306) (w 0x205c33381991305 0x5ca0afc15f0e32 0x1cc61b4817814a 0x5ac09180b492d3))))) (q (q (q (q (w 0x17dc0f3412380ae 0x5aa4c1c75d03cf 0x32325c7c04d028a 0x308628c843b138a) (w 0x323261bc3610d3d 0x28dc3334c3b86c2 0x57c5b1874701d6 0x30ec34f85e50bb6)) (q (w 0x32341a08bf71622 0x323262dc5190e76 0x28d41e585d70682 0x28d262dc51918b6) (w 0x2c543964c8b9622 0x322c39d83ef0dea 0x2c441c583a70742 0x2fdc0af835f0dba))) (q (q (w 0x30ec34f85190682 0x2c566468c2118b6 0x34aa610cbf716ed 0x102c5134c5b878e) (w 0x1d74287880f081a 0x98c13282670c92 0x1a0a513cbf70a32 0x2b7c2468c8b8682)) (q (w 0x328e1fc840f0972 0x86c652c4c309fd 0x2fdc28c8517191a 0x35a42fa875c9957) (w 0x1d4a657c4631262 0x1c64133825103da 0x94629783590dea 0x1d7265bc50f1181)))) (q (q (q (w 0x81c36e8cb704a2 0xf9a128c21f13da 0x29ac1fb43e780be 0x123e247848294d7) (w 0x32de08080ff0d5d 0x131265dc5b516ed 0x25aa173c2e705da 0x2edc2d142ed8912)) (q (w 0x8dc11e80b4898b 0x14362fd850c847b 0xf022fdc3b3094d 0xf402e4cc18792) (w 0x70a02ec3f3015e 0x231424a83c91152 0x4b406280e09153 0x3860e389eb01f6))) (q (q (w 0x204c663c0c508b5 0x204e0a1800d01fe 0x38440984291a79 0x17e456040e1918a) (w 0x77406a87fe9027 0x71402c83db0772 0x2dc45480e10386 0x332a02ccb851026)) (q (w 0x38624a816f0182 0x29fa0e1c42915b5 0x2404483f30792 0x231413b80b70386) (w 0x218417386068387 0x19641b086e30fb2 0x1ab438987150e32 0x8b41e2853d0b7e)))))) (q (q (q (q (q (w 0x17e426188c510ba 0x8e40708a2b0386 0x8c44b680591506 0xe2c016881304ee) (w 0x137c2a58b85016e 0x169c2d1885509ba 0x204a02cc8c50c1a 0x38628e859f170a)) (q (w 0x70e46288c109ba 0xe2c28d8bb71025 0x16446281f90386 0x146c2a8859b129e) (w 0x23140fc81c30716 0x29d202cc05910aa 0x1642ab855509ba 0x1664e388c510aa))) (q (q (w 0x116454183e91041 0x2edc21985d31026 0x168c469850f10c6 0xb9e4e388c50b0a) (w 0xc0c13089eb06c9 0x10cc22c83ed03a2 0x8dc19f8a830b3e 0x168c16288130466)) (q (w 0x23144e3858511a6 0x1c6443086e287db 0xfb42e846078e26 0x234c16288130a3a) (w 0x1644e385850b46 0x17e430343ed918a 0x161421985d48c0f 0x2d9c37146ad918a)))) (q (q (q (w 0x293a3ffc5f90e32 0x204c5c18bf30112 0x285c1af854906c2 0x23143ff87d90ba6) (w 0x168c171859f11a6 0x1ab422d895301c6 0xb9c2608a0307da 0xe1c1c489c70b0a)) (q (w 0x2eea02cc8c500b2 0x231451683650792 0xa42173c305138e 0x166417343ed9506) (w 0x28d442a85550aa2 0xb9e02c89c708da 0xf241f9805f13f1 0x25b41488a830bb2))) (q (q (w 0x98c2cc84df06c6 0x146c2aa855105ce 0x11b44628a3510aa 0x204a173c059138e) (w 0x231457985d3067e 0x2c0c12d82908d5b 0x1f641738863076e 0x15442cc84df0d5a)) (q (w 0x28d442a851b0aaa 0x164462846d138e 0x21542c2859e80b3 0xd7c11442e78a9e) (w 0x1ffe11889510456 0xa5a173c2e71189 0xb9e3ff82e704b2 0xb1446982331695))))) (q (q (q (q (w 0x1b0438c47ff8b46 0x2b4c3ec85f90cea 0x78428e82330d5a 0x1b0624488c50b0a) (w 0x8ac00180811551 0x137c3564227844e 0x2aa2454c55310c3 0x8a611489a90006)) (q (w 0x1b0411389291151 0x164607840713da 0xb9c42a85850fb6 0x1c4a360c9c7118a) (w 0x8cc2ec494f8bf2 0xd7c11449f98a3a 0x161436089f9044e 0x16446289c710aa))) (q (q (w 0x13741e18960844f 0x15542ab89510a36 0x168c1628b4a8453 0x89c11489c68d83) (w 0x89e02c88c505ce 0x8a618082f91695 0xb9e2e988d30d81 0x21c41c546c18f7e)) (q (w 0x1b024fcc8c110aa 0x143c02c89f90b0a 0x89e11388c5138e 0x1c52360c54f0b3d) (w 0xb8c3034a758bf2 0x2aa62fc8bf48c0f 0x2dbc55489bb089d 0x181c4b68363155e)))) (q (q (q (w 0x17444f68b411192 0x13043ed8059181e 0x23142c288a90fb2 0x100c1c585850d82) (w 0x1962303c407118a 0x181a360c6e316c2 0x100c1c585851252 0x19d2303c8c5080e)) (q (w 0x1f642fc85db1296 0x15c418f86ad0536 0x2b7c4f684331496 0x217428788630986) (w 0x1f6c1c585850c0e 0x89c46284070806 0x1ab626f89388c0f 0x155c28d84dd1385))) (q (q (w 0x204a454c80f0aaa 0x24e64628a83058a 0x252e454854b16a1 0x24e44a580e10aa1) (w 0x181c35688c500b2 0x26ee2fc8d2881c3 0x169a4e1c5f90dc5 0x2a0c4094aa98a96)) (q (w 0x2d0646285d710da 0x270442e83c30792 0x15444b084c309be 0x3843068aa91182) (w 0x16446286071152 0x169a070c9c7044e 0xbe42d442278d5a 0x17e438c4607970a))))))) (q (q (q (q (q (q (w 0x2d4635689389553 0x3844628921138d 0x2eee02c896116c3 0x2aa460785f90d81) (w 0x2eec2018a370fb6 0x13042b6805901c2 0x2154498843b0862 0x3844628bbb0806)) (q (w 0xfb42ec46c1938e 0x22a42a8859909be 0x16446284030a36 0x15342e843ed81c2) (w 0x1641e189c1118a 0x1e1c1f6838b0876 0x2eee07086c116c2 0x154c284856d1375))) (q (q (w 0xd3c00584df1776 0x23140b88341069a 0x1642fe803d0982 0x10c421d83c30006) (w 0x9141f6838b087a 0x3843608b610f0e 0x1a3c0c288c682e3 0x5c40e3867511be)) (q (w 0xf0c32c80031132 0x1c3c4e383ed146e 0x1b043c3871100b2 0x139c1228b6101c2) (w 0xedc49889c682e3 0x71e36080e1118a 0x23144e088eb0785 0x384360878700b2)))) (q (q (q (w 0xfb64e381c716c2 0x71446f816b0ce9 0x17f41b186590fa2 0x11dc1e18003007a) (w 0xfb43c48403087a 0x1c4402c870f138e 0x2d8407086c10f0e 0x71c38a817112da)) (q (w 0x28d451440598bf2 0x146c28485df0bb6 0x13043f98aa9097e 0x253c2878a750586) (w 0x23145a0851d1026 0x168c02c89c717ce 0x204c5c285d516a2 0x271c5f38b410a3a))) (q (q (w 0x271a070c8c500b2 0x167a0b8c0590816 0xa1c4098b850a96 0x2f9c46281711152) (w 0x21720e3c9c700b2 0xf2426183c3044a 0x2bcc4b0860d1382 0x204c0e388c1176e)) (q (w 0x231445482870502 0x271c5f3817101c2 0x2e1426241c780b2 0x23142aa82871026) (w 0x1644e38be702e2 0x2cac18e836487db 0x1f4039807b1352 0x152c15f805d08b6))))) (q (q (q (q (w 0x168c5f98a570866 0x204c4cf838b0b3e 0x146c28785cf0b92 0x70c4f683ed0a3a) (w 0x5c407088c5038e 0x17602c89c717ce 0x231428d89210715 0x5c4070805d0872)) (q (w 0x1ec1b241c3938e 0x2304579878707e6 0x2a1c14088130386 0x2f9c02e84391082) (w 0x38402c88c5138e 0x17e4386405982e2 0x1774267405d80b2 0x158a070c4bf0bbe))) (q (q (w 0x17742ed841b054a 0x844105850c82e3 0x177c2ed817111ea 0xdec1c881cf0b7e) (w 0x23142ef85dd01c2 0x12fc02e89c70a7a 0x146c2a884d909da 0x1e9c6078a35078a)) (q (w 0x23142ef85db097e 0x1741da89c708c6 0x28d40338a2c81c3 0x2aa42bd892f0c1e) (w 0x16446287db01c2 0x17e433a4067938e 0x29d4260806681c3 0x9fc4a04067929e)))) (q (q (q (w 0x89426185710012 0x13f43ed82c104b2 0x2c0c2e983510a06 0x166424484950792) (w 0x143c3e2880f11d6 0x231418280671262 0x2182033c9c700b2 0x5c64e385510b32)) (q (w 0x303c2ee83611379 0x28dc51a8c0f071e 0x19c3ec81710a36 0x271c23188c5129e) (w 0x31542b6406780ba 0x2efa0b8c8c50fe6 0x70e25f85df0bb6 0x71e02c85f91809))) (q (q (w 0x140c0e7cb9714e9 0x177c56f83150fb6 0x23142a683f900ba 0x19c1d38a95138e) (w 0x27dc659420b80b2 0x8dc2bb8d4b14ea 0x1f641508adf0ba2 0x17742ed89c30416)) (q (w 0x98c12283a700ba 0x271c2a689791552 0x82e0338a39118a 0xa3413fc2871025) (w 0x23142a6886d0416 0x82e0338a39138e 0x1742ef8b970fb5 0x10344988a7507f2)))))) (q (q (q (q (q (w 0xa9603389c7118a 0x17442cc8ad1039d 0xa9420983d10fb6 0x16446285df0416) (w 0x28e41fc805d138e 0x253a0e7c067074e 0x303c02e84630f4e 0x15b455487db08da)) (q (w 0x19c2b084310876 0x103449884c1138e 0x23140e781c70417 0x23120e3c067138e) (w 0x73e4e380670416 0x9dc13d886d1025 0x28b2105c9c7118a 0xf4410585530b32))) (q (q (w 0x71c4b681cf0826 0x271c0338a39074e 0x1b8a033c059118a 0x20aa0e3c65901da) (w 0xe3c3b241cf864a 0xbac5b342a58bbe 0x1c5443787128723 0xe344b685df0bba)) (q (w 0x24521f6c06708b2 0x1c3c37183ed1436 0x16446283630bf2 0x106420b89c700ce) (w 0x104e2c285a8881b 0x245450d85f907d9 0x1644e188c506c6 0x241e043ed80ce)))) (q (q (q (w 0x1da458185030837 0x143c43187bf06c2 0x15c426082bf11ce 0x1fec2bd856d09be) (w 0x1644628aa90c1a 0x105c20684c580ce 0x167a206c7db138e 0x27ec56f44cf80ce)) (q (w 0x27cc2e684e78aa2 0x1fec21984250b3e 0x20c2276c8c500ce 0x175c2c282370ac2) (w 0x82c46280670ba2 0x271c27685510aa6 0x109636d84248417 0x23144bc85d10b0a))) (q (q (w 0x82c26e806700b2 0x24e456944ed938e 0xe2c1e784250c1a 0x137426f84ed0866) (w 0x19c02c88c50416 0x5c4306420b938e 0x2aa20b8c067118a 0x10cc5218171139a)) (q (w 0x204c4a784c10b0a 0x176c26e84df0716 0xed44e388c50bbe 0x70c554442594ea) (w 0x253c46280670ff6 0x146c2878a75084a 0x231410585090a3a 0x2d020e1c7db138e))))) (q (q (q (q (w 0x27241e383c912ca 0x82e02c88c509fa 0xe3c11b8c9d0d11 0x175c4368c0f1026) (w 0x12fc46285df07da 0x156c261820b14ea 0x271c0e184c5129e 0xfb43d98c0e89db)) (q (w 0x1f6c27683f907db 0x130c1058a75129e 0x271c0e184c50ab6 0x253c1f687da89db) (w 0x156c261820b14ea 0x28544e381c3098a 0xbb44e384ed09be 0x176c1058a75076a))) (q (q (w 0x156c26187db081a 0x82e4e381c3098a 0x142428789e914e9 0x70c262894f0416) (w 0x23142ef85db0fb6 0x17e431d41c3938e 0x140c10b82e68417 0x85e2c289d30a1e)) (q (w 0xa9653a83b50549 0x15844a7838f042e 0x1f6c03388c507f2 0x26fc5544217938e) (w 0x13041c584330ada 0x136426e85c914ea 0x244c2aa880f129e 0xa0446282170aae)))) (q (q (q (w 0x29cc5544217938e 0x204c2c28a4302e2 0x29d4260838f0716 0x137426f851d0a36) (w 0x1554407894f09b2 0x23142ef85dd0aae 0xa944a74171938e 0xfe42b0858510c6)) (q (w 0x82c140821702e2 0x1f6c036806512da 0x70c4e388c50fa2 0x23144cb856082e3) (w 0x109210bc9c700ce 0x2be4284851d0a36 0x23142ab8555101e 0xa964e3806700b2))) (q (q (w 0x103c2b086d3042d 0x25b41058281054a 0x1f6c607806d00ca 0x70c4e380590fa2) (w 0x1474523405982e2 0x4bc00e8bca80cb 0xa43e382050262 0x5c626f828d0602)) (q (w 0xc043e984b71385 0x78422780590b4e 0x19c4e384df0386 0x5c4678420b918a) (w 0x271c0338aaf18be 0x5c6105818f0386 0x103c303827f0aad 0x19c46289ed09ba))))))))) (q (q (q (q (q (q (q (q (w 0x317c5578171138e 0x204a105c1c319e2 0x33c4105806517e6 0x271c03388c518be) (w 0x1f62105c1710386 0x1944098a430956 0x5c402c89c7118a 0x1f6c0e187d10416)) (q (w 0x1f6c09c80e0842f 0x16410b80e182fa 0x85e0e187d10416 0x1374070c9ed01c1) (w 0x1644e388c5099e 0x85c0e187d10416 0x82c02c80e084ff 0x231410b81c30fa2))) (q (q (w 0x27cc20c8c0e80b3 0x27ec23583b3090a 0x12243ed806715a2 0x204c10b85c90b0a) (w 0x15ec55481710b0e 0x16426e88c504fe 0x139c4f940e1938e 0x19c2428419181e)) (q (w 0x2aa42e685c90b0a 0x15ec4e3805909ba 0x29d41da88c504fe 0x1f6c10b848901c2) (w 0x1765bb805980ba 0x3484033c5b30b1a 0x1c5a48ab516e6 0x1ab42c3800d0016)))) (q (q (q (w 0x15442d3859f0a3a 0x2dda070c7fb0f8a 0x1fcc55a85b30b1a 0x239c5a48b731a42) (w 0x2cc4006800b000e 0x137c02c851d0a1e 0x19c55a417181c2 0x189c59888e70fe6)) (q (w 0x2d2c5b9885d1a42 0x2cc4006800b000e 0x70e07084df00cf 0x2d6402c8b631841) (w 0x130c42e827712da 0x2a0c2aa823115a6 0x5f20b8c1710386 0x31ac5bb41c380c6))) (q (q (w 0x2e0c595845c8417 0xd7c4548b3f06c2 0x143c2a586290866 0x290c57989ed0a36) (w 0xafc0f280e109ba 0x5c42c385a3058a 0x60c5d18a4e842f 0x2d645bb4183889e)) (q (w 0x60c13fc36312da 0x10cc4548b3f01c6 0x79402c85d513da 0x161c2d18b63058a) (w 0x137428d838b0a96 0x2fcc10b850f18d6 0x2dc5db80e102e2 0x161c2d182c51296))))) (q (q (q (q (w 0x18a20c1c0e102e2 0x60c5e788af13da 0x161c5f985a3058a 0x38426e84df02e2) (w 0x5c62c98b7681c3 0xfe455780590971 0x301a0c1c0e10816 0x296c3804217869e)) (q (w 0xb9e16285a2854b 0x1742152cccd0549 0x85c2448b690a3a 0x2abc469831f00b2) (w 0x168c20582c505c6 0x60c2448aab0baa 0x2b9c2d4418381c2 0xb9c033421789be))) (q (q (w 0x19e2e785cd042e 0x140c1f589810319 0x130415880cd171a 0x215421988c90ae2) (w 0x7942e780590c1a 0x1734033833f0466 0x31ac13f421787f2 0x85c2618b6310ba)) (q (w 0x164033833f0466 0x85e2878ade80cf 0x19c555892915bd 0x2aac4c64067880e) (w 0x9fa033c06704ff 0x3840c180670912 0x13f41e3893c80cf 0x2f7457186ce81c3)))) (q (q (q (w 0x16dc5bb427f935e 0x2c0c11985d685cf 0x2dda176c51d10ba 0xcfc158438f935e) (w 0x2fcc5ca80d1142e 0x15ec6a0856d0ade 0x27d21f6c0670c1a 0x1fd2206c05900ce)) (q (w 0x2bdc3918a830bda 0x137424480111662 0x15ec5698979176e 0x130c525860d0ff6) (w 0x10344d7850f00b2 0x3304431440f80ce 0x2b42212c50f09fa 0x161c5a684df04f6))) (q (q (w 0x9fc42e8221084a 0x26bc5ee86cf081e 0x340213fc067081a 0xcfc662440d8a0a) (w 0x18345698bb71662 0x143c20684c31496 0x2ff2206c27f00ce 0x9fc20684c107da)) (q (w 0x65c4c5427f80ce 0x103e642875487db 0x12e2212c40b0aa9 0x18fc0be445d8352) (w 0xd8434a44858d2a 0xd2262c19f006a 0x131438784cf86b2 0x139e4a18730898b)))))) (q (q (q (q (q (w 0x1c8a276cb910261 0x284c093450d987e 0x1ad40138a65098a 0xce40ac80590e1e) (w 0x131418f8335067a 0x152e5d381330d2a 0x34fc34a84c514c9 0x118c48c45638266)) (q (w 0x131402c8301025e 0x1cc42b18ba7004e 0x12145b845bf806a 0x2eac05a4485898a) (w 0x17c0be45f98e72 0x34fc0998695098a 0x34fc09984848bfb 0xe9c4924485806a))) (q (q (w 0x175c2fe8485015a 0x4bc06d815702b6 0x16fc39e8301024e 0x2e9c013856306b2) (w 0x121669f80350a96 0x3640ab8c590d69 0x14843b580b48b7f 0x3640ab86b50476)) (q (w 0x148453281268a43 0x4cc262843b0b3a 0x17f62448d688a43 0x9426285210baa) (w 0x14862318059174e 0x1484303c9190e79 0x1cc434a84c508c6 0xd42428d3f0a96)))) (q (q (q (w 0x16fc094452180b2 0x5f44c7805f01c6 0x4a22dfc133098a 0x2d405981570032) (w 0x2e9439c4627804a 0x1a5429085be8c77 0x2e9c01284851a7e 0x273c0974521806a)) (q (w 0x9409984c514ca 0x13144e745bf974e 0x181a33ac70f00b2 0x158c093815b0bae) (w 0x13142df84630cea 0x34fc2a587310d2a 0x16401a8ba7004a 0x18ea2dfc5210e1e))) (q (q (w 0x1ad405a82150ac2 0x9406d80d902ae 0x181a10ac263174e 0x158c093859d0ba6) (w 0x9439884c508c6 0x16fc10a8059174e 0x152c242870f0a42 0x4a22b1c0351a7e)) (q (w 0x16fc10a856314ca 0x1a54262870f0a42 0x121469f854b0266 0xd6401a8ba7004a) (w 0x14cc3c24215806a 0xcf46244485876a 0x152e0dc82148a43 0x4a22b1c095188d))))) (q (q (q (q (w 0x17c34a84c513ae 0x181e180812e8b7f 0xa42df80d50216 0x6430345bf8372) (w 0x16fe01481b90b7e 0x1ce45d58123146d 0x35a41fc83fb0912 0x78c0dc84c502f2)) (q (w 0x152c01a835900b2 0x1dc391812388c6 0x18ee02b8a368c0f 0xa40dc8c230b7e) (w 0x118c01a83590e1e 0x5aa33ac6950b7e 0x12240ed868981aa 0x48c3918d6912d2))) (q (q (w 0x181c33a80930142 0x6e426285bf08c6 0xd41ac80590052 0x18ec05641238a96) (w 0x6e4262817907f2 0xd41ac80590052 0x7e40fe85a70246 0x16fc3be80b28b7f)) (q (w 0xd6438780290372 0x16fe0918695006a 0xdac18f8b4502d9 0xb8c0fc80b307f2) (w 0xa40dc84c50262 0xd41ac870f00b2 0x16fc23181230a96 0xe2c1cf80228c0f)))) (q (q (q (w 0x2ac026805703b6 0x6e408a81f903ea 0x8e06a80db0052 0x2ac1028057116d) (w 0xe7e0fe85a683eb 0x4bc085801d03ea 0x48c01481b90046 0x35406d85bf08c6)) (q (w 0x7c1d840238c0e 0x15c09781db0716 0x2b40fc81fd009a 0x36c06a80230166) (w 0x48c2df84630c0e 0x8e69f80290372 0x1c8a091c35f0069 0x7d63c687390942))) (q (q (w 0xac05685bf8ac2 0x86402583c90716 0x36c06a84890f9a 0x131402a816902de) (w 0x85401a80230a42 0xf5c58946078372 0x1ad406c816902da 0x8c29081b9042a)) (q (w 0x34a33ac607006a 0x10fc21982d10236 0xaa433a802b0716 0x5a41eb804d0f9a) (w 0x181c35a80d902da 0x85401a80230a42 0x2c4c35a46078372 0xf5c303802500aa))))))) (q (q (q (q (q (q (w 0x6e410a816902da 0x19d601a80230a42 0x2b4315848903e9 0x36435a805502de) (w 0x1484262867501b6 0x6e410a80350046 0x16fa0fac607004a 0x1540b780ad0912)) (q (w 0x131406d80d90d6a 0xf5c51b45bf8372 0x16fc0b681690252 0x1484303802503ea) (w 0x6e410a80350046 0x1a5426289d683eb 0x8560fa805f1a7e 0xbd423180591ad1))) (q (q (w 0x24435a8129024e 0x5b40b4848900aa 0x8c29081b9098a 0x85610a81f5006a) (w 0x16fe1fc83fb0bf1 0x9403b87230972 0x131425c45f9898a 0x26401589ee8c0f)) (q (w 0x181c1fd85bf0e72 0x17e43e680730e46 0x5bc244835900b2 0x35406c86b500aa) (w 0x7d42a5821501b6 0xd40dc80230a42 0x1cdc2cb86f08047 0x8561628b2283eb)))) (q (q (q (w 0x29f416ac2d508d1 0x11a616984688a43 0x152e0f181e50525 0x31722dfc4010971) (w 0x186c2d345f985ee 0x312c5bb461b8b3e 0x19d63dc87308c57 0x12e2356c26707d9)) (q (w 0x1832360c4c5091a 0x13142bc46cf946e 0x7641968a488da7 0x263a196c5f500d2) (w 0xb94196813501de 0x8c33c86d305d2 0x1ccc38786ad0cba 0x1ba4262871d0d66))) (q (q (w 0x34fc34a863f0bea 0x8e01a83590da2 0x1ba4387826717f5 0x8c01a83590da2) (w 0x16d439840238e6a 0xd41af802281df 0x4d60f28bbc8047 0x1ad2196ca370b51)) (q (w 0x1ce428785d30b0e 0xd435a833b0046 0x1b44625850c8c7f 0xfe4303450d8246) (w 0x131458e87308c0f 0x101c10b873d07f2 0x18ac29a87370a1a 0x8c39c81230da2))))) (q (q (q (q (w 0x1cf42458606880f 0x1cc436086790682 0x3bc20383f9006a 0x7f431f40ef8e76) (w 0x217440787c50436 0x130c01187390c42 0x18aa203cb77006a 0x1cda286c73b0b66)) (q (w 0x3bc625850d080e 0x3be09186d10faa 0x162091c53516ed 0xd4077840786b2) (w 0xb8c26f8b5681df 0x143607780230e72 0x1ce419f851d15a5 0x16ce01a80ef0046))) (q (q (w 0x109a077c57b01dd 0x19d2303c433019e 0x14d426780591896 0x3bc2e9850f0e6e) (w 0xd7c36880230e72 0x14341b54023806a 0x8c18f833b0d6a 0x133c02c870f0b66)) (q (w 0x48a011c035098a 0x13a40c040ef8b5a 0x14e45bb41818b8e 0x13a629c8792899f) (w 0x312c01a840709cd 0x1cd429c80230e7a 0x8c1af86d08047 0xf241f74023806a)))) (q (q (q (w 0x1c642da871089cf 0xed429983e28a1b 0xfd41d087868b67 0xd7402c462187e6) (w 0x19764ed89908c7f 0x19d60a381490c31 0x19e63a281410e0d 0x2dda34ac05f17f5)) (q (w 0x17bc0c946b38b22 0x1036498840c8327 0x30f22f7c3a70829 0x1645b187530a56) (w 0x8d427c822a8d6b 0x172115c26112a2 0x133c3a9423596c6 0xc144d585ab16c6))) (q (q (w 0x1b064bb835b12da 0x1d4a368c51113f1 0xd7411a46d38a72 0x25b436983610b56) (w 0x31ac16445ab86c6 0x24c41768cb28db7 0x130c105836106c6 0x1b4c02c836116c6)) (q (w 0xd741b1896d0b56 0x12417683c08417 0x143c42e8cb309fa 0x1641b084c30db6) (w 0xf741b1896d0da6 0x16ac1ae820b04fe 0x2d8c1b1896d1306 0xd84646835d0e32)))))) (q (q (q (q (q (w 0x82e1b386b48093 0x12434f81410e8d 0xfd40e8822a85db 0x1f45bc842507e6) (w 0x48a0e8c40b0502 0x1032115c36700b2 0xf7411587590ef2 0x25b4468876106ce)) (q (w 0x1c24105875d03a2 0x2d8c0af80490d3e 0x12434f815f1742 0x282a115c7470e12) (w 0x141a140cb6319be 0x185c110c3bd0442 0x117c1c9838b0f76 0x130c51289850ef6))) (q (q (w 0x38c074873b0cce 0x1a7c0af898f0c66 0x18c36e86f50092 0x5f417680490d3e) (w 0x12434f815f05da 0x1d7411586490502 0x27b2176c7090416 0xc7c28785d71182)) (q (w 0x6941b687610d06 0x57c4b6826513aa 0x6961b380590e12 0x143c40783eb0a05) (w 0x28ec26f8c0887d7 0x28dc2d385a315c6 0x2df417186670986 0xfac3b083270f82)))) (q (q (q (w 0x97412f86f5176a 0x192414082ed034a 0x12434f815f0456 0x1d741b380590e12) (w 0x14dc3a940498416 0xd9c02c8b6316ee 0x902024c0490e5a 0x25dc1ad896d16c6)) (q (w 0x1c220d2c0490e32 0x69402487190d82 0x17941294049991a 0x82e0af849a834b) (w 0x122115c3c7140d 0x130c661424186b2 0x1d744b1872d077a 0x294c2e985090a1e))) (q (q (w 0x1c645fb8223063a 0x5241af86dd06b2 0x97e64680090682 0x1f12140c1b915d9) (w 0x1562176c80f03fa 0x16d44b943eb870a 0x11f41f14559956a 0xff42f285db0972)) (q (w 0x2ad21fec5b51a02 0xbb4407828715e6 0x32342ed83fd1946 0x143c680806d0b6a) (w 0x14321fec51917ee 0xff465f447d86b2 0x1b721fecd010b6a 0xd6464645ab86be))))) (q (q (q (q (w 0x57c4ff86f48d6b 0x25b236dcc970d83 0xd7c64646e98962 0x1a7e61d869e8e13) (w 0x1a0c1fc848d08b9 0x175c55a834105da 0x32342ed850f1482 0x11763a38bf70a32)) (q (w 0x142428785450eb9 0xb8c5ed86668e33 0x1bd42ed836f13fe 0x17942ed854309b2) (w 0x1d74284819f144e 0x329428c8bf70a1e 0x67c24683fd1766 0x1c244b6869f0e8e))) (q (q (w 0x1cea38ecbf70a32 0x294c05b831d13b2 0x67c1fe83410c2e 0x1464341825f0e8e) (w 0x325a391cc8d0dea 0x29c439d81b901d6 0x2a6406880c308b6 0x1c8c0028147063a)) (q (w 0x143c3ae84010c92 0x178c1fc85d70baa 0x97c646834117ee 0x1c244b68b150a32) (w 0x67c2f287470bb6 0x3ae38e86830d3e 0x14642f285db0e31 0x3ac25c471997ee)))) (q (q (q (w 0x3ae34f819f0bb6 0x25b451387190bad 0x1c7434183410e12 0xec2391cc8d0a32) (w 0x185c271802b072a 0x36406a838b156a 0x28c27643b181b6 0x5b40b986170c4e)) (q (w 0xd040dc83b114e2 0x340432486db0147 0x82c200825f162a 0x175c28a850f0eba) (w 0x25b41b38bf71482 0x14641a0869f0e12 0x1c8c105c3f9191a 0x1c74341874708fe))) (q (q (w 0x27443f40eb81d6 0xfbc1c58a2b03e6 0x28c2c2895b07e6 0x175c2ea851509f2) (w 0x199c18f82290052 0x2ad437a86ad06da 0x289c1b385191486 0x3ac10d822312da)) (q (w 0x1c245fb875d191a 0x118c34f819f0bb6 0x3404200864907f2 0x35a204ec75d07f6) (w 0x1a0a051c19f0bb6 0x28c23f848d0416 0x27634f8747013a 0x2fdc28c89dd08b9)))))))) (q (q (q (q (q (q (w 0x322c2eb409d813a 0x176c25c8719091a 0x289c3a38519191a 0x1a7c0cf870912da) (w 0x276646847d013a 0x1ad42868a270b55 0x176c25c40a3991a 0xfca075c09d0912)) (q (w 0x3ac1fc820b90ca 0x13e43ae89631a02 0x14642f285090a1e 0x81c4b680a317ee) (w 0x2b7c1e4820a8453 0xff412888350932 0x1d1c5fb8c8d0bca 0x81c4b680a30912))) (q (q (w 0x27428c85d3087e 0x8a6114820b8d3e 0x32341af86b50a1a 0x97e35a850c84a3) (w 0xc7c19b836d0a19 0x146405185db04a2 0x176c43a4251991a 0x11762448cae8763)) (q (w 0x117446985c91949 0x2fdc28c8bb3013a 0x2ad41fd8d0108bb 0xfe44078cab0eba) (w 0x12e4128851917ee 0x11fe04e84890bb6 0x199c2e48a370b45 0xdbc3608af305c6)))) (q (q (q (w 0xd7c4b680a30bb6 0x34045d98c8d013a 0x146423f80eb07f6 0x85a075c25117ee) (w 0x1d7410bc80f0f62 0x323423f833b01d6 0x323423e8bf70a32 0x28c1d8820a81d7)) (q (w 0x14645fb850f04be 0x1d1c03383fc8147 0x25b412f83670912 0x143c28183c91262) (w 0x30dc5fb8519013a 0x3292051cc8d0146 0xff2105c21b0a2e 0x274244874708ba))) (q (q (w 0x32ac149822912da 0x97c07583670146 0x16a2114cc8d186e 0xd041ab845108c6) (w 0x122428c8c8d0452 0xa4c0fe8b91013a 0x97c1b380a31956 0x57c646835f01d6)) (q (w 0xcec19f8558813b 0xb6a051c519191a 0x82c2ac40eb85d6 0x57e5fb8519191a) (w 0x1c244b68d570af1 0x2742da86b50a1a 0x804568874506c2 0x1464646815f03f2))))) (q (q (q (q (w 0xb8c04e85b517ee 0x15e43a2415f857e 0x94617588688453 0x176c2a184d90b41) (w 0x1d14133815f0bca 0x143404e85b51096 0x1424384896d0d6a 0x2fdc50c8a530ba6)) (q (w 0x25c095425f8a32 0x2ecc51b8097825a 0x3240618089011e 0x325c12f80050012) (w 0x14642f18aef04a2 0x1ad4286870917ee 0x16d4375815f0536 0x4b66468361013a))) (q (q (w 0x74c42580750321 0x25b428c85e514a6 0x81c35a805f0e12 0x4b418b8bf70446) (w 0x179443d4191991a 0x81c286805f12da 0x97e38486b5025a 0xbb44258aab01c1)) (q (w 0x97c3a2850f0986 0x14640c882a9001a 0x2fdc10d809d0b6a 0x646646812d062e) (w 0xbb412fc87b0e89 0x1ddc0148127013e 0xaa406480c3001a 0x25b428c85e5000a)))) (q (q (q (w 0x86c103815f0e12 0x325c5fb8c8d025a 0x1bac0c88aef04a2 0xa6c2f1809d0b6a) (w 0x27e02f86b50a1a 0x27c529884b04bd 0x17940968207062e 0x16d45fb8519191a)) (q (w 0x17c384896d013a 0x25b204fc6b50a1a 0x4b602f8709034a 0x1ad404e85b51aad) (w 0x227c60c815482bf 0x52c02f87dd0032 0x4b4103831d007e 0x16d46468305025b))) (q (q (w 0x99c577809f013a 0x1c244b686b50a1a 0x176c0af8b7502be 0x1ad4286870912da) (w 0x6960218c5a8323 0xbb40d284c309f9 0x14645fb850f0146 0x158442a808a8147)) (q (w 0x203c131812c8117 0x175c425843f0116 0x1c2464683050146 0x1d142878aef013e) (w 0x2fdc04e85b50322 0x5a2045c15f0a32 0x2bcc54f409f828e 0x323428784250147)))))) (q (q (w 0x22404e85b50a32 0x22c0028009011e 0x16d41148bf70e12 0x1434384896d013a) (w 0x11d404b412d8d6a 0x331a04bc0e31832 0x38c60c809708ea 0x12dc1718c9702aa)) (q (w 0x2bbc02f86eb025a 0x22c00280090112 0x355c384809d0b6a 0xd8435a809d0b6a) (w 0x143c5ff408b991a 0xf8c1d985030a12 0x2fdc28c85e50bb6 0x4bc09d0b6a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1012654900665982928595003260938),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,133605495595214),(9,515043509127709532471063355532),(13,118761685377159),(17,1753174),(26,14362820694),(36,16241868914),(44,1572993),(46,105561304514670),(50,1139543211641249949),(51,1139543211373093056),(52,122406174417886809864421391),(67,932341339932188702),(69,16241516667),(70,117658348617879),(75,73146284533656866250948622),(78,16241352818),(79,56826413324833400558870668),(81,76473450484221151580135514),(91,972895730972352647),(94,282270278373146871828672757766),(96,8117414157133615882380),(112,1062978719844016334),(117,4353724365611158781977),(119,576529479699882031),(120,1053959973032124502),(130,9335146994218279608473),(132,47834259185689),(145,576527830432440367),(154,1139542662825083061),(155,265729972281516046),(166,102265185861787),(167,5829873744913140809750),(170,17594266599438),(184,576527829895536727),(188,70374650413088),(189,6862837339606965542934),(190,17594266632206),(191,17044175241230),(192,2596457951153568316700270065582106),(193,9335137987568378314910),(194,117657945956491),(195,247715573772009497),(201,563017031550378087),(208,50583441113120),(209,4612235521361185693788),(211,105563586428961),(213,8855121781696299016225),(225,211686776753045521),(227,864774697177841687),(228,2089335797133173826439968242941962),(230,131951999442974),(231,4243043903368260198426),(232,1085481322133446801),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,549504033309073455),(244,3210089279036695240729),(245,139104328810709),(247,8375353294700218466342),(248,576523981403512891),(249,11678310534),(250,128657222721642),(251,134156727967970),(260,2170465435547780508135207559380998),(261,1139543762403811501),(263,4353683833213707083801),(265,2150183021712667094620374800023562),(266,15570804917),(267,1139543212648005808),(272,1058470171138973835),(274,837765199746654346),(275,1085495068042330281),(277,7564079388915934544008),(282,133053792862318),(286,7674696810111240904840),(288,16241926258),(289,1302574),(296,4353724365611158724633),(301,71335294263840300300902575),(308,34156213151710491629985806),(311,8855432564711244300430),(319,1139543211372970062),(320,65289410557456870878118033),(331,1080969475564880016),(332,531472590289027094),(335,1058459725174284427),(338,837755294745616406),(339,316945898911707537637843927071),(344,102266662445202),(345,133053390684339),(346,133052988022930),(347,134704335896755),(348,78622665596944),(350,174245343525690887222909672204452575641666),(353,139102986346675),(356,133049497895022),(361,35968457975834282608156703),(362,4390617853758443618327),(363,309520977762821076142776508458),(371,576525631207882811),(374,1139543212648169641),(390,950324398467506198),(392,4612194960923368480800),(396,927828394320977935),(397,131948911910951),(404,837755300987322429),(406,1099005866118938777),(436,5111771407402910891668947153149999),(443,12953460790),(449,247614909629780805311978291224),(455,1053955571093291126),(456,4243043903368260165654),(463,118759605280937),(495,14563532854),(496,481935193277063238),(497,495439944778072078),(498,4058644027621698297887),(499,644075225155715142),(501,118210990121095),(502,4722659247085215539225),(515,1532033),(518,9335137998013537452110),(519,16912441446),(520,549489187821797402),(521,1139538263570817208),(525,113263389532307),(530,1085497266461343889),(544,15704449130),(546,133055337062601),(548,1058458625931436205),(549,13825335350),(550,914299450007707730),(551,1139543208419901470),(552,50583440990240),(563,15052993573043099418649),(564,294653608033182348305372545055),(565,129206173704365),(576,974938),(577,601692661014597148005957599258),(578,481935193209561105),(579,70376462573671),(583,601692661014597147454121156634),(589,355810211233259546),(590,1085496716772876464),(591,8965680619808069476383),(592,62128581632032),(593,67078129066063),(594,549504033107746847),(595,517964540790104138),(596,7969961829223145652376),(597,409860003831472142),(598,508963388580814862),(599,65288783224021183760269360),(600,355810211233259542),(601,576525630872313915),(602,50583440990237),(603,247715573772001294),(604,70374918848544),(605,414381198463688730),(608,1917155),(609,1982691),(610,14362001441),(611,1080992017566744744),(612,35969601890166022993207310),(614,553993337540452377),(615,576527830432407599),(618,8596714223584733085734),(624,1085481872895901865),(627,995409880751382726),(628,463901001410535466),(632,576511335140163601),(633,71335294236807155785498762),(642,139104530292962),(646,133053792870464),(652,16913416315),(656,294649376423847289880915992593),(657,265742616665235481),(658,138546787573863),(672,936862535436583047),(675,869293696008462390),(677,1080969475833340078),(686,1085486271613731000),(688,132505379938449),(689,537329149327595157081480634511),(691,833234654902837280),(692,9298212923638247186507),(700,508942495779250208),(704,1139544310817661106),(722,134154445988024),(729,481935193277063182),(735,576522880884670481),(752,35667554925223303713710118),(755,1094492369276207272),(757,7969961830324536705174),(758,927847086824210465),(759,1080983221607956624),(764,133606233612469),(765,914293952449568855),(766,121504625524768),(767,14942159955973048975366),(768,14315123789751604543522),(769,355810761995796494),(770,14499591230488700059682),(771,121510397894811),(772,3357699267022003896351),(773,711649014735487006),(774,139104530137272),(775,1099011914909532372),(776,851283145185796150),(778,80273610948710),(780,1080944184179867760),(781,1044953873692033176),(782,1085484072388919469),(783,702641815480746012),(784,995414828620832910),(785,67078129066031),(786,1058460275534192779),(788,1139544860371943580),(789,117656335106158),(791,85772108693537),(792,86871620321313),(793,391843406298734618),(794,103916332540050),(797,977367441071022221),(798,927847086018904097),(799,1302657),(806,105563585986593),(808,684627416971264024),(814,65289927034748691030958106),(821,133605495578802),(822,414381198463688735),(823,517963990832963606),(826,8855279414832968810608),(828,1080966172666748955),(835,508942495175229478),(836,66496823744058005826723980),(842,644071375254192175),(849,932325396946477102),(850,968386083359547545),(852,80273610948662),(853,837749804301860922),(854,38689795484593007452479513),(855,864771402066083904),(856,927821796849270862),(857,576527830231138359),(858,16241926267),(860,80273610948698),(861,409871000759689233),(862,68725584363552),(865,9298244509318241714379),(866,1135006073687965820),(868,5903674262249538740366),(869,139103791677621),(871,1139544310079226009),(872,8892389107102408892621),(873,133048558280751),(874,1139544861915488429),(875,869298093987987609),(876,8966090515553747280019),(879,127557845917857),(884,783669768019501078),(895,963872585039945786),(900,16241778811),(941,8966135552100313743546),(945,864786795631353905),(947,16107815023),(948,102266997989522),(950,113813011112078),(951,16107552879),(952,4722659247634904252433),(953,3800470679781707800623),(954,409860003831472150),(955,6420237140058287759494),(956,1058459725644046478),(957,119311441690777),(959,102261426741275),(960,576525630872182843),(961,131951059845201),(963,121510599155912),(965,977397681265098894),(966,116562259992721),(967,954876934080757899),(968,1094493471136538771),(970,8966086009753687195827),(971,128657693171867),(972,3357699270320807403551),(973,8855301932278463569979),(974,954876934013632657),(975,968386083359498375),(976,15704998011),(977,16108044399),(978,4722659249833927507985),(980,409863304178294798),(981,9298244508215508598956),(982,4169446081556575019022),(983,1094477525801844870),(984,1139543212648112304),(986,118211527385238),(987,128107534688406),(989,118211795427475),(990,1080959577744744497),(991,139104596893867),(993,562985691509096479),(995,127557778735257),(996,139104530088114),(997,12952387614),(999,11744493598),(1003,16912957563),(1007,1134987379708313724),(1008,128107467563142),(1009,105563317551137),(1010,391843957598208031),(1011,70728027169676516144496746),(1012,117658348347422),(1013,134154848501913),(1014,1080977173152391232),(1015,10670784566),(1016,927811900170747951),(1017,139104530219186),(1019,968388282987126926),(1020,65289927079803932852248712),(1021,139104530268376),(1022,1139543210836205744),(1023,134154915651755),(1024,62871780463815627174445190),(1025,138552290582606),(1026,113260301770782),(1027,1134992872366907451),(1028,927847088032440384),(1029,121510196502728),(1030,121508115734677),(1031,1139543212648169648),(1032,119311173255314),(1034,72846340875904694529400966),(1035,544756790596415182150296567953),(1036,111608819572762),(1037,16913350779),(1038,596747853951963501626255376520),(1039,131957100232815),(1040,129206173802669),(1041,1135039063399211180),(1042,131955691233424),(1043,76170960414542115163725850),(1044,1089989321216409735),(1045,517946946456313882),(1046,6494024117452704669832),(1047,132502963200105),(1049,6040182823),(1050,14832705692),(1051,68611041800172726217302071),(1052,65289669010057027776749704),(1053,50033685176349),(1054,4353949547791886106646),(1055,481917598876090382),(1056,1085489020795486384),(1057,563012083009683516),(1058,936862532081139847),(1059,4501523500931586908202),(1060,4353724365610353369110),(1061,1139544862318485692),(1062,806209208243904534),(1063,2914833287466285522969),(1064,134706416558269),(1065,4353895502947090292758),(1066,132505379938511),(1067,65289927034748691030958154),(1068,1085495615381930074),(1069,129207784038539),(1070,1139543212648317098),(1071,292764215570333721),(1073,1139544862318485724),(1075,576525630670594095),(1076,4353683833214512390169),(1077,4353949547791953354774),(1080,1058463574136578253),(1081,134154714284185),(1083,481918149437308975),(1084,968389382431228047),(1086,8670987639222433071242),(1088,68727396483163),(1089,1080969473349263407),(1090,936862535705018507),(1091,563012083009585200),(1092,114363102093451),(1093,968390482010407111),(1094,7084252354570109820987),(1095,121510599164104),(1096,995413729243439254),(1097,1085485721589465289),(1098,118211594494102),(1099,8966086007002491936902),(1100,119311374540934),(1101,139102785249468),(1102,7084401006900703273116),(1104,119311240364231),(1105,810742502201942071),(1106,9298249016215665836232),(1107,1085495067438227601),(1109,35667370430758769427669039),(1110,70424282919606135317520431),(1112,134156526485704),(1113,9335137998562555035821),(1114,58337054090517623562469515),(1116,4169459582458443063313),(1117,534855084408654759800486330503),(1118,133055471313042),(1119,4353895502396998934550),(1120,132506990534857),(1121,292759816382890001),(1125,76171182131344440615600298),(1126,553978492321464352),(1127,553993337540182041),(1128,309520676490623888115099762719),(1129,16376332457),(1130,648548036309671951),(1131,7711662356395339276303),(1132,7600923336362504347663),(1133,131953878589552),(1134,1135039611745673331),(1136,562985691509047322),(1137,465521373494125413362618785932),(1138,4353895520541424082966),(1139,98968060395688),(1140,9298244509318241820880),(1142,562982392370028573),(1143,64986588856281901023961222),(1144,86865781112865),(1145,5755866086190589853727),(1147,355801964828901393),(1148,698125018559299658),(1149,495439394686246926),(1150,128653062004760),(1151,900821639964467334),(1152,1139539913509298381),(1153,936862535235395729),(1154,62129655578703),(1155,972895731106570441),(1156,35667370430758769427931215),(1157,265729422391451670),(1158,15704481846),(1159,977399330801049742),(1160,65288783476248604570755208),(1161,132505983885488),(1162,972895731106562248),(1163,61057026490673648194666635),(1164,576529477887787040),(1165,98967590600758),(1166,8892199941622528737425),(1167,4722929499901061333083),(1168,1139543211440201929),(1169,1139544312495087785),(1170,130306356682952),(1171,927828388281180175),(1173,117570471175457090184601610),(1174,55616491349509745386070151),(1176,1139543212648243404),(1177,770182610516664370),(1178,35738154893337),(1179,562985691509096473),(1181,576529477887787088),(1183,932356186829086859),(1184,119311374639250),(1186,8855365002467140550703),(1187,1080949679992610849),(1188,62128313196576),(1190,562999985160208413),(1192,114363102224523),(1193,118761685926023),(1194,414381199000559647),(1195,133605831139541),(1196,37783433278374451018612767),(1197,114363102478471),(1198,139102717935797),(1199,932356186828890247),(1200,963884683359764680),(1201,508966136822898735),(1202,132506990543017),(1203,1139544308468514984),(1204,62871780292669494613074056),(1205,549489738181656650),(1206,1425454),(1207,8892375600151817486536),(1208,132505648242857),(1209,98967590600794),(1210,138549069062174),(1212,139104530301148),(1213,105563317993505),(1214,139104060145845),(1215,133057081778345),(1218,1085496717980852429),(1219,716158662817660982),(1220,64383048328715367900954771),(1223,17594266632214),(1224,549489738181656602),(1225,562985691509030944),(1226,113262583472192),(1228,133605831123122),(1229,118761551569077),(1230,1058462474557808840),(1231,1053956675907190982),(1232,131955220422710),(1233,1053911039865626678),(1234,14564352151),(1235,85769893765148),(1237,16980517057),(1238,70125667094105364464410684),(1239,15705161839),(1240,102265051635847),(1241,391843406298734606),(1242,117658348617751),(1243,963883582840430656),(1244,9335142504913780195529),(1250,1139544860908806301),(1252,9335137998015013961932),(1253,1085484072389058733),(1256,1085496716772851885),(1262,1139543212648267957),(1263,7896134291937579958322),(1264,544757697290793403921059741836),(1265,118211594018951),(1266,1062978719844114637),(1267,7896044219947515953208),(1269,972895731106177177),(1270,139103053611165),(1272,70427898814747242860322966),(1273,1089989871509602502),(1275,8375371313497647243314),(1278,132506990485680),(1279,4169256924873861890073),(1280,914291202865094670),(1281,1139544311555875029),(1282,869298643206905995),(1284,38690238463189493366661179),(1285,67078129041473),(1286,851282595832750218),(1287,1094498968695120058),(1288,1134993977985957921),(1294,977397131509285006),(1295,1058460275534569670),(1296,1139544860908855453),(1297,133055337078985),(1298,968387729405624455),(1301,534854176828936409132123234440),(1302,1139544862318362829),(1303,86865042743313),(1304,9298244509316899528908),(1305,132506789249228),(1306,14564384972),(1307,14564294809),(1308,14832836817),(1309,1135040163179331785),(1310,4759723890163034218518),(1311,127557845917849),(1313,139102986395829),(1314,129207784546474),(1318,122407096840658888262115334),(1320,1135020365459718225),(1322,1139543210634641553),(1323,118760611709065),(1324,9335147008512400982216),(1326,9297807567234043133999),(1327,15704383542),(1328,562999986166915103),(1329,936862535235526815),(1330,83015275634714),(1331,1085497818096500936),(1332,133604757168309),(1333,1053956125546889354),(1334,977398780843909322),(1335,1139544861982793937),(1339,1581102),(1340,62871485144761566481203340),(1341,869298643206905910),(1342,211686776753012753),(1343,139102986313901),(1344,133605830910133),(1345,1139543210836074669),(1346,544755278406032920444406988938),(1347,132505379643537),(1348,974935),(1349,869296444452053046),(1350,409845160357371918),(1351,86871888756769),(1352,114912791191690),(1353,968388282986668167),(1355,936862535571259531),(1356,98416425255046),(1357,1094498968359354514),(1358,563014832191553595),(1360,968361341193633882),(1361,968361341193633816),(1362,7342335626572483805222),(1363,8596714223584733315110),(1366,783643929429065745),(1367,105563720646689),(1368,1085496717980573866),(1369,14362271834),(1371,62871226962395530910769183),(1372,128656685785135),(1373,837768498281513018),(1374,138549069201438),(1375,810742502202261534),(1376,864790096045736000),(1377,1135039612953428137),(1378,13825335386),(1379,1085484072322023622),(1380,121510397894802),(1381,1139539913509134509),(1382,950310105017442335),(1383,131955220938833),(1384,1139543212648366256),(1385,139104530301116),(1386,435806883542358030672054009992),(1387,531472589483352086),(1388,8375371309099063795754),(1389,7969961829221736317074),(1390,116010960453811),(1392,1085496716369961130),(1393,1085496717980590253),(1394,130304208887976),(1396,133605830893749),(1397,914332989542064274),(1399,133051511169054),(1400,35737886392352),(1401,139104060137653),(1402,1135009371282956318),(1404,1049457474863251662),(1405,35738154893344),(1406,7121294485151041167390),(1407,626471108910877312182517514278),(1408,626464157735231702525732356240),(1409,1085496717645291693),(1410,86869404999710),(1411,10604175390),(1412,294663884419202946561789394975),(1413,65288672696703320975310984),(1414,508963937866612783),(1415,7527100332376132321416),(1416,1139539913106628796),(1417,7527086821577518686344),(1419,134703866249397),(1420,716156463526002742),(1421,119311374590104),(1422,576529477887721504),(1423,864776894657339417),(1424,8707921672960638042284),(1426,869293696008462448),(1427,9298240006262598221958),(1428,1058463574068936843),(1430,711653963477475462),(1431,128103306305670),(1432,124806650757288),(1433,1135041812513841332),(1434,76171182126824894981734459),(1435,563012083009675324),(1436,4612194984015327404061),(1437,13825400910),(1438,87418758242353),(1441,14027399352),(1443,810742502202212376),(1444,1053941280395296874),(1447,113254932537383),(1449,1085497268139204793),(1450,4058499894839288782865),(1451,139104530268344),(1452,15704383535),(1453,85765866643483),(1454,3948017612972643278879),(1455,128655343706227),(1457,1982583),(1458,66496823744058005491163275),(1459,517946396499173398),(1461,1135024764043100249),(1462,544755279439118145865691332752),(1463,711654509138894875),(1464,1531950),(1465,98967590600806),(1467,70376932425838),(1469,391843957598109727),(1470,4722659249834464370713),(1471,9298240006266356580493),(1472,968367938397724810),(1475,355810761995763743),(1476,623985859804967667872587481233),(1477,17044108132366),(1478,102266997989527),(1479,66496823753066854013345931),(1480,8855301948225745174700),(1481,4868293345967603203088656224075916),(1483,4058765631409378418702),(1484,409860004838105105),(1485,85214298890262),(1486,8744693534779314937998),(1487,4722659249833927499793),(1489,78617229123606),(1492,16107102320),(1494,79172823998480),(1495,562985691509096480),(1496,72845455256526777952116878),(1497,1139539912234213546),(1498,1085496716705767594),(1499,139104060121269),(1500,1139544309005484189),(1504,133605159870645),(1505,936862535235281035),(1506,38690016845524641283047447),(1507,537328847096122237376208683148),(1508,131948845293658),(1510,35738154827808),(1511,139104530170044),(1512,9335110968169972957372),(1513,68725382758432),(1514,1049437680767467574),(1515,1049431081818857606),(1516,4538191809097368862745),(1518,13825335343),(1519,1002758937318736161087940681743),(1520,138546720366646),(1521,1098999819476074648),(1522,128104782962799),(1523,132505044066449),(1524,1080912294382583840),(1525,7674777882052298899627),(1526,138544371122208),(1527,1085496717980688557),(1528,134154915586201),(1529,139102717911193),(1531,16242262139),(1532,9335110971468507898056),(1533,463901001410535438),(1536,968386083493970101),(1537,131955220668463),(1541,138548129538064),(1542,1080949679992332315),(1544,58034268904477848517402656),(1545,114907555790880),(1546,1080992018103337110),(1547,535987736466440234),(1548,117653784223767),(1549,35737886392351),(1550,4095469949128779497487),(1551,66497856833787026402918545),(1554,102265185853575),(1555,72845418363038630533013646),(1556,132505111437488),(1557,837719562094108699),(1558,66498483964537087903039633),(1559,76472675437228434505547921),(1560,55617266144289887205113992),(1561,76472675473257231524511897),(1562,1139544312159510685),(1564,508942496047685664),(1565,16241647739),(1567,576527830432210991),(1568,133605159772313),(1569,131957099815024),(1570,138554572234864),(1573,1753207),(1574,810742502202245148),(1575,1080962878159519856),(1576,4482848325663525781442146834940040),(1577,70728027219221609805037674),(1579,1099011914909302969),(1583,105563720744993),(1584,98967926169768),(1585,128105185681579),(1586,1089970077414260855),(1587,974963),(1588,837755296490463263),(1590,1053948423999193194),(1591,102265185591326),(1592,9335151511563211907253),(1593,15704481894),(1594,138554170097787),(1595,71334740848004539675189385),(1596,563012083009323025),(1597,16913399937),(1598,8855491099955487432747),(1599,4239479217460481894408915371786376),(1600,1135035759562022942),(1601,138548129783824),(1603,409860003764289553),(1604,9335151497266473664664),(1606,16241868923),(1607,105563317084191),(1608,86871619674145),(1609,102264782938136),(1610,10201522200),(1611,133051108515864),(1612,12483256374),(1613,86871888822305),(1615,78617161973782),(1616,83569729544279),(1618,133056746578090),(1619,465519862336850895076083253388),(1620,869295894763380881),(1622,869298643206905946),(1624,76473524226176294021570712),(1625,76473450479738993033724076),(1626,66800715464475091397607563),(1627,7932964730244871307328),(1628,1135009369000501275),(1629,576525631207882843),(1630,9298212957725321977899),(1632,121509860958346),(1633,1058470170803527819),(1634,113262180917326),(1636,58337459990950886725853323),(1640,1080981568514555993),(1641,1053944577587634200),(1642,102264246067216),(1645,85768752554011),(1648,138554169589871),(1649,138552290541679),(1650,128655343607866),(1651,15704383578),(1652,12483256422),(1654,131953878491194),(1656,105563720712225),(1657,4219216619733198953004432920502408),(1658,864770297587572761),(1659,864793393237540897),(1660,1080944184179867759),(1662,105561371533376),(1663,56825306493165181198278795),(1664,133054732394574),(1665,1058460275534078091),(1667,837749804301860987),(1668,55616380669045303061651592),(1669,626446022704158281875865084041),(1670,65289853522512868277403784),(1671,56825306493165181198278796),(1672,105565599522880),(1673,927847086958428193),(1674,105563720302625),(1675,7084261373319203307553),(1676,864793393640726561),(1677,62871558931738411075223692),(1678,62870636581023926715531404),(1679,128655746261056),(1680,1053922586415644783),(1681,76473450479738993235148974),(1682,113262180819002),(1683,128653464559646),(1686,83572547919905),(1687,1085496716705276043),(1688,5756041752418271633441),(1689,71335294236807155986841738),(1690,596758434229898198144056254608),(1691,128106930692230),(1692,4243016880121228550169),(1693,7637672709877644050571),(1697,8634008583782410600586),(1698,131952066560058),(1699,38690238206452976041852953),(1700,534854175943384603354314457224),(1701,3947959048583220944910),(1703,105561102745655),(1704,12885876800),(1707,105563720204321),(1709,1053947876525031457),(1711,102262567813175),(1712,711654509071835169),(1713,105563317788705),(1714,1053947876122378273),(1716,70374918914080),(1718,3357573164031870754841),(1721,16913244361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d02096c0a9102d 0x25b404e85b509d2 0x2c420afc2070e12 0x226c51b8b9307ae) (w 0x2fdc4ff8c970b4e 0x1434045870912da 0x146461d86b51aae 0x64604e85b50e8a)) (q (w 0x16842c288a10b4d 0x25a0d2cbb307ea 0x1c244b6806d07f6 0x64204bcc3b15de) (w 0x25c68081a50152 0x14640af808b17ee 0x16d43a282971722 0x1c2414981fd013a))) (q (q (w 0x323410582630d6a 0x16d43758bf70a32 0x2c0c1c54097813a 0x304c17689b90522) (w 0x1c245fb85190bb6 0x34d2054c4890d6a 0x28c05488550986 0x143c2eb884b087e)) (q (w 0x14646468d57012e 0x16d435a8c3b17ee 0x35841b64097813a 0x98c04b831f0682) (w 0x30ec28c8c8d0bb6 0x2742da86b50a1a 0xa45aa8640812f 0x25ca051c301040a)))) (q (q (q (w 0x1a40ec822d0d96 0xb8417282e90546 0x1cc460c8b7b04aa 0x1cfc2f185e50f8e) (w 0x16d437586b70e3e 0x2b2c2da897305f2 0x161c28a832c8153 0x2a20afc2f915e6)) (q (w 0x1ab464b82670986 0x2bbc04b8ad10e8a 0x1c244b681ed1876 0x1bac35a850d0bb6) (w 0x14645fb809d0b6a 0x28dc20940a9991a 0x19041fa87790f1a 0x1dcc680825500c6))) (q (q (w 0x1cc460c82e10abe 0x325c05483010f8e 0x2b443a282670d5a 0x2fdc2f185e50bb6) (w 0x143461d8aef0116 0x25b40f680970d6a 0x2742da86eb0e12 0x3a4424408b8a32)) (q (w 0x157c26840a98bc6 0x7b42f185e505c2 0x306423a845e8323 0x2a464b819101c6) (w 0x30ec577808b09b2 0x25b40f686b50a1a 0x2742da86eb0e12 0x22e04e85b50e82))))) (q (q (q (q (w 0x130c07083e909f9 0x2fdc28c850f101e 0x7aa054c08b012e 0x6462618bf908ee) (w 0xe6c01084d50145 0x2fdc28c85e50322 0x99c045838d012e 0x25b40f686ad192e)) (q (w 0x30ec57785e30e12 0x14342ed80a90e8a 0x16d43a086eb0d6a 0x2b2c4b94021813a) (w 0x57c0f980a30323 0x32342f283a3072a 0x22c04b8bf70a32 0x176c3568c970986))) (q (q (w 0x1d040f68b871a02 0x2a43a282670dd6 0x1ad4286809d0b6a 0x30ec577870912da) (w 0x13940af81908117 0x2fdc28c8c8d0042 0x25b43568c970986 0x1d1461d8aef0e12)) (q (w 0x1ad428685db0152 0x22c04e85b50dd6 0x22e0df80b48043 0x2dda04bca391081) (w 0x17d434e409d8042 0x2a63b78b768147 0x57e34c81990cc1 0x2e7a0c8c4650c59)))) (q (q (q (w 0x1d5433e86430662 0x10a20d2c0590e26 0x80c51541f3886a 0x2abc0a48b64840b) (w 0xe3a105c18f18be 0x26ac401422998ea 0xa462f886a084bf 0xfd214bc48b054d)) (q (w 0x1e92151c3f7078e 0x137c2ab42a78bb6 0x19e51a806685cb 0x2c405780250381) (w 0x1be42dd8714815f 0xa2417d8378862f 0x355c2dc8d5a865b 0xdbe3d0836106af))) (q (q (w 0x15b21c7c7a106b2 0x26ac13f43958af6 0x97e12f805884ff 0xf92196c1bf0659) (w 0x6d45c743b18a76 0xfa62fa85be87cb 0x23ba1fec197096d 0x163c65d441383fe)) (q (w 0x72e0e5821288bb 0x22fa109c0d108b5 0x17dc356447d8b2a 0x10364d5840c88ff) (w 0x2dda153c19b054d 0x14f41b444d599f2 0x326064821286d3 0x84e17d82f5000d)))))) (q (q (q (q (q (w 0x1c52276cbe10de1 0xcec59844f999fa 0x13043f9450d867e 0x14f640d8bf70a33) (w 0x15662ea83d515a5 0xd7c374455f8716 0x16ae3c68a928b53 0xfca2dac05f1449)) (q (w 0x5fa2dcc76d124a 0xf1c1df45bf81c6 0x17de5c68570877f 0x197a30bc4650d79) (w 0x12e42328b6b0916 0x1542313c44702f2 0x1444070855518c6 0x16bc37b462d948a))) (q (q (w 0x197c07486ea8c93 0x1a0e2458b5c8ccf 0x54c0a6803902e5 0x1a7e5d68642829b) (w 0x32621180c90ae9 0x1ab638885af0e35 0x1ad621182af0ae9 0x1d2235bc03f02a5)) (q (w 0x31ec12f85f10ad2 0x1b06451891a8ad3 0x317a292c5250ea9 0x2722365c18f02de) (w 0x3a423e462d8c5a 0x1ba66af86e08db7 0x25e237ac9a70cf9 0x307a384cbcf047e)))) (q (q (q (w 0x1a6238cc1330372 0xbac49b471d97f6 0x35b432c47238c9e 0x3dc684472d8e22) (w 0x1cce0dc87f88e63 0x1caa39dc77b0ff1 0x1af239ec69d00da 0x3dc069473f88c6)) (q (w 0x19cc198870a81a7 0x19244194747900e 0x1a82207c40f03da 0x5b23a9c6970b5e) (w 0x7b4639414d829a 0x1d7628489628eb3 0x178c16d82e30c19 0x206c29e890d0536))) (q (q (w 0x1d645b842db8042 0xb6e3d0890d05b6 0x14f440d8313179d 0x1d6600887a10042) (w 0x15e4175847511f9 0xb6c48684f906de 0x1d663ac802086df 0x1d860108bcf1035)) (q (w 0x10e44f6857b0c51 0x310c3ac89210ec2 0xc4c1af896d06de 0x14f440d835905b6) (w 0x141a16dc0210f42 0x1c4a1b7c4fd15ca 0x1d523acc7170a56 0x1d963af87618a56))))) (q (q (q (q (w 0x7a23b5ca0d0a05 0x17c25b41e98332 0x334c26680f08edb 0x24c423c8471062e) (w 0x122401089ab0ff6 0x28fa078c4dd070a 0x3c43eb4317946e 0x13363c3846a81e3)) (q (w 0x1dce21c8a3912dd 0x2ed43bec25b17d5 0x26ac03387871472 0x25c42582370a1e) (w 0xf7413f857b0022 0x1f5c07880110f42 0x1da43e447858042 0x140c660880b0012))) (q (q (w 0x9fc30687ff07ba 0x1da62bd884b0a1e 0x15c411280091281 0x227428182c104b2) (w 0x25c11b89ed0f0e 0x1e84287884b0ed2 0x1f5c2bd89ab01e2 0x2bfa078c7850042)) (q (w 0x33a425e81ed05fa 0x141464c896d1662 0x178c2f2835b068a 0x85212cc0210f42) (w 0xd423b4c1e309ca 0x3c43b489ed04b2 0x22c423184b484b3 0x9643c2c6d51a22)))) (q (q (q (w 0x3c424485bd0cf6 0x842bd89ed0f42 0x842bd878484b3 0x12f445647858f42) (w 0x32644b68b5719d2 0x2aec1ad82fd0a0a 0x964339878506a2 0x12242f185e50ed2)) (q (w 0x844f687a101e2 0x18a421c81ea84b3 0x15ec07889ed04b2 0x242401a42598042) (w 0x13d42638011198a 0x178c2f28505097a 0x1e8467484d901e2 0x962078c8d30042))) (q (q (w 0xc044b34439906a 0x1fea3c2c47917e6 0x84569857b01e2 0x331407688e481e3) (w 0x183c27a83ef1932 0xe9c1d08471006a 0x1e1464980f108c6 0x2ee43d0851719d2)) (q (w 0x15ec2f18ad30872 0x3c612c83870042 0x344405a8d2d1199 0x7e41a8816102ce) (w 0xc7c010896705fa 0x5862e78bb705c6 0x10e623888cf0069 0x183e0c7823d0c5d))))))) (q (q (q (q (q (q (w 0x183c21c836b0cb1 0xeb40b0834f0692 0x12242ed8479074e 0x3c4171831f04b2) (w 0x259c1a7883482c3 0x15ec5db816111a6 0x3c42e782590042 0x5861d5860c81e3)) (q (w 0x8412c80f116ae 0x1c5c1fd870c81e3 0x3c607887d684b3 0x20d43678c350f09) (w 0x20845694439870a 0x9ec17245cf8a2e 0x183e288896485cb 0x192a317c57f03ed))) (q (q (w 0xe2a3c2c6390b62 0x6740e147898afa 0x940db81288f27 0x18be317836e8f4b) (w 0x179467488ab1931 0x6bc64947a78bc6 0x34445ec87b39a22 0xbf46498c990f73)) (q (w 0x234c51b8bcf063e 0x15ec4bc87a10a2a 0x1f063eb80f10042 0x32644b6835b0f71) (w 0x13645e7831f0f4e 0x32c45ab8c93097a 0x234c51b8a350f82 0x15ec4bc87a10a2a)))) (q (q (q (w 0x1e9e3eb80f10042 0xb1410a81610ed1 0x1e8428787a712ce 0x1f5c3848979179e) (w 0x26b2078c02101e2 0x224a0b0c3270b62 0x16c61c98855152e 0x27a3b4c35b19e1)) (q (w 0x15dc0d1409f81aa 0x1e861318bfa8347 0x13923d3c35f19c9 0x1c123dcc3a90a9e) (w 0x4a2294c7070a52 0x19ca163c12f058e 0x2d6c380813916de 0x1f162bd88d28f83))) (q (q (w 0x1c423e6c80916ed 0x1baa3e8c65f05d6 0x1f144b347d39856 0x1f661c9899c8fab) (w 0x9fc1fa83f303d6 0x1444b47db87ba 0x1b461c486d08fbb 0x1fd61c588551851)) (q (w 0x259a3fcc063026d 0x2f3c30687c5058a 0x66e0cd81c28fff 0x201e20e846f08b5) (w 0x83610682d716ed 0x1f3216bcc570b45 0x5c438947cd80b2 0x1c420b8c70f00b2))))) (q (q (q (q (w 0x2c42387c71b1102 0x14e426b48098682 0x1c243ff44d783da 0x265427c81708fff) (w 0x27944e4417187ba 0x1b3c5f144f98a1e 0x80c5eb46cf8af6 0x204e1de893e901f)) (q (w 0x205e03a80f90319 0x13406f82cb02dd 0x133c38948318012 0x10460a08410899f) (w 0x4a2267c059099d 0xcc433e48358862 0x14e444048418eaa 0x191c031869c9097))) (q (q (w 0x21960cf869c90c3 0x256a2acc57b0ab1 0x8f41a9486d8792 0x21b61e7886c847b) (w 0x2d0c2d184430715 0x211600c88448887 0x1d543a485390f01 0x1a64468874090df)) (q (w 0x20d621b883490eb 0x21ee32f85af0cd1 0x21fe1de89510a05 0x225e02c85f118d9) (w 0x157421a83b9158d 0x2544025489d88b2 0x1cc44483b9009e 0x19ee2de867a809f)))) (q (q (q (w 0x171a44fc40b1089 0xbca29fc5f10a7e 0x18142ff861301ce 0x238405c82bb03b2) (w 0x1b9435386ed0422 0x16ec187826b04da 0xdac193836d064e 0x2e64c785f3064e)) (q (w 0x12cc05c8bc5131d 0x63205cc3270be6 0x61a108c14500de 0x11d44f541878332) (w 0xbce2fb85a284d7 0x28e444888550afa 0x2ed43078c6086d7 0x15f42bf838b1226))) (q (q (w 0x834389436d85e6 0x9dc142896d0967 0x16542f185e90bba 0x2e342b945f384c6) (w 0x17cc48945f78b46 0x15f42bf838b16e6 0x130447484df0bee 0xe4c3aa836d0882)) (q (w 0xf7422c845b04fe 0xc142ca801106d6 0xdb62cb802316c6 0x25b434c8b990d3d) (w 0x754040807f00e6 0x1d542f98b73055a 0x110426083950ae6 0xc141b586210902)))))) (q (q (q (q (q (w 0x137c51a886d012e 0x2d8c00887730b32 0x165c01184710b2a 0x2c0c3be457386da) (w 0x25c1ea8573176a 0xdb42388a350f0e 0x8c008830506d6 0x2da1b5cb630b2e)) (q (w 0x1a621b6c86d146a 0xfcc03f857392aa 0xdb430a85b11016 0x105c211841d10aa) (w 0x1224240801106d6 0x16545b185970046 0x1a645cc896c86d7 0x1a7c240807f0102))) (q (q (w 0x100c1dc804f07e6 0xbcc22d436d8b2a 0xe2c179c41d0afa 0x28d41de88930bff) (w 0x15f42fb845a8c0b 0x18142608a31083a 0x8c1b68a3504fe 0xf741828b630b2e)) (q (w 0x2dc36c861486db 0x28d417988550716 0x155412d82248bef 0x2ed41db851113a2) (w 0xa2c259460f8806 0x98c12e800d12da 0xab42cc8557102a 0x108c06485750ada)))) (q (q (q (w 0xfbc4ad83f30c2a 0x100c2f185e90bba 0xdac1c48a590eaa 0x183c2608441070a) (w 0xc141b685950bee 0x3265b185970046 0x35a430a808302bd 0x1fac231890f0846)) (q (w 0x15fc57482d70ada 0x155424585f316e6 0x1b0c1e5848109be 0x29643aa85dd0192) (w 0xdac20183850712 0x17dc30784c10882 0x8c182836d0b2a 0x89a064cb630b2e))) (q (q (w 0x24d464a422789be 0x1c4c17182f9064e 0x2dcc2bf8bc10b46 0x2d8c3ff8755044e) (w 0x358a12ec59506d6 0x16540af828b86ba 0x296439f875486db 0x11c41b58b6308da)) (q (w 0x12042ca85970046 0x165c011847506da 0x272c6b1425d84ba 0x165c011847508da) (w 0x6c30a43cb84ba 0x190c33e8bb10422 0xd7438981b10352 0x16543c8828b01f6))))) (q (q (q (q (w 0x63c5b185970046 0x19f465486428967 0x34540ca819d05fe 0xf2c259869902be) (w 0x272a1e5c25d0b2a 0x2d8c51f8af9083a 0x12ce2cb802308ea 0x19f447682d9029d)) (q (w 0x34720a7c5950d32 0x190c02f828700aa 0x1a6439388f702fa 0x1d541e580c9029e) (w 0xdac5b1825d0e12 0x504240414f8b2a 0x53e2ca8699029e 0x5840c6801b1a6d))) (q (q (w 0x117c0998cdb0366 0x122c4c8847501f6 0x53c4f584170902 0x178c23a84b30e26) (w 0x1d542cb80230192 0x2d8c1b5825d0e12 0x17746a3414f8b2a 0xdac12e87090eaa)) (q (w 0x32541e5859516c6 0xd74389414f829e 0x53e2ca814f0367 0x19b422083b313a1) (w 0x122c0a7869916ba 0x97438487550902 0x324393836b16c6 0x107448a414f8b2a)))) (q (q (q (w 0x1c9a12ec38708da 0x9742b0869f0d76 0x165c0118b630192 0x6ca16cc595029e) (w 0x12e42ca81b38362 0x17743ff87550916 0x158434f83f906d6 0x8c5b180c904ba)) (q (w 0xb6434c814f0b2e 0xa2c0bc40c98b2a 0x1a64064846308ea 0x53c1fc85dd05b2) (w 0x12042cb80230b2a 0x53e24585728193 0x178c2ee8a090e25 0x15dc240848b0b2a))) (q (q (w 0x1d54240814f06ba 0x165c01180110ffe 0x12820a7cb630b2a 0x37c1f2869f035a) (w 0x1e444f58615192a 0x97439380c91752 0x1ffc3aa84810916 0x254c2bf85950022)) (q (w 0x165c011814f082e 0xc5c68a40df96c6 0x37c34c877502be 0x245457c80e3070a) (w 0x12040a7841708b6 0x37e2ca85970046 0x15dc06f83290b89 0x122c18285e30bba)))))))) (q (q (q (q (q (q (q (w 0x443ff87550902 0x16545b185970046 0xbfc1ae815e81bf 0xc9c1b4414f8b46) (w 0x1c4c68a836312da 0x37c0648ba9029e 0x8c00887ff0eaa 0x12842ca8b630b2e)) (q (w 0x2ea43ff87550916 0x165439384810192 0x165c0118b630022 0x118c49d848081bf) (w 0x1c9c0648ba907f6 0x53e2ca80df0bba 0x165c011847506d9 0x15bc10a8794835b))) (q (q (w 0x241426084d9072a 0x2f3c2bd85090a2a 0x28d40a7852512f2 0x8c393801101be) (w 0x2ea41828b630b2e 0x18d206fc5950192 0x15ec1ca856f0846 0x14542fe8978829f)) (q (w 0xc142ee814f0982 0x8c51a846316c6 0x11c4236855f0b2e 0x2d8c2bd85970046) (w 0x1dd40c586988517 0xea426080e30fb6 0x1fec45882d70f6e 0xc142cb80230516)))) (q (q (q (w 0x37c24085950192 0x57a145cb630af6 0x13043ed84390316 0x22c416b87b70752) (w 0xa2c0d687ff0ff6 0x32418285970046 0x2d8c2bd80df0b2a 0x2d8c24f86988517)) (q (w 0x1d5438983270902 0x2c9a16cc5950516 0x130426380b7077a 0x234c2cf86d90752) (w 0x165c01188b105ae 0x37c064830516c6 0x6b46b443178516 0x1774245831708c6))) (q (q (w 0x165414587550902 0x118c0d68918862f 0x15dc48f8480835b 0x16541458755062e) (w 0x1dda1b4c5dd0bc6 0x1c4c1ad86df1712 0xc3c18f83270652 0x5041f98503040e)) (q (w 0x1a6406380bf076e 0x1b643c8845b0716 0x21fc05b86150846 0xda4284850b0882) (w 0xc142cb80230bc6 0x37c24080c91752 0x15f42ca828b0eaa 0x13ca194cb63062e))))) (q (q (q (q (w 0xe2c27283b703c2 0xd6c05b86150db2 0x1424285844110fe 0x2ea418285970046) (w 0xa2c3aa80df0192 0xca45b1857d0b2a 0xb641b4c5c3062e 0xc5c2bb85e30bba)) (q (w 0xa2c3aa84810916 0x17741b442d98b2a 0x122c18b85770bc6 0x165414587550902) (w 0x17a459e84ae86d3 0x2dc30a436b9752 0xdac28584410c4a 0xb643c883690e26))) (q (q (w 0x2ea45b185970046 0xa2c3aa80df0192 0xc5c194859b0b2a 0x1a640ce84b885b3) (w 0x1e3434f83f90bba 0xc5c2be82d90916 0x1d5424080df16c6 0x12e2194c5950516)) (q (w 0xb6424583f90bba 0x165414587550902 0x1e3434f83290366 0x15f406f859505b2) (w 0x1d540d68b63062e 0x16542ee84810516 0x6b60da821081bf 0x320a7c14f179d)))) (q (q (q (w 0x1220d9c343068e 0x90411a404986be 0x8d636e86d30042 0x8d2120c1330385) (w 0x27b42ec40498092 0xd9c02c8b7c846b 0xb661c385b08517 0xc5e32985390cc1)) (q (w 0x122c25d432986c6 0xdae41883e486d3 0x5141f2843d1061 0x32441b087b286db) (w 0x156402443cb86ce 0xca464a8a0a8873 0x17fa194c3cb1922 0xe4c48143cb946a))) (q (q (w 0x12221ec78d0716 0x26ac33244a18a0a 0x12be2f886690bea 0x1bca24fc49f0091) (w 0x29f432044b38bea 0x131e17b82d08977 0x31f2279c5f50e89 0x14164b689ab0bea)) (q (w 0x32f22acc5f5112d 0x91402c85050be2 0x1b12282c05906b2 0x9a43aa455f8be2) (w 0x1d52134c0630ebe 0x17c432545738be2 0x12be25780588b37 0x1622d8c5f10ded)))))) (q (q (q (q (q (w 0xfd418c45c39356 0x2b642b645d980be 0x15ec56980d10a12 0x176c09a82b30562) (w 0x156402c83590bbe 0x17a62848ad88adb 0x141402c89ab0ad9 0x16c42ee88688adb)) (q (w 0xa6c17182ff095e 0x15b402c835d0522 0x1fac15b845a8be7 0x3cc257802308ea) (w 0x15cc23e80e301d2 0x16c41ac829b0be6 0x1641ae856d0522 0x109411f855e856f))) (q (q (w 0x200c2cd828f17ce 0x164148806d00c6 0xadc16080591356 0x17ce0f685728adb) (w 0x1c2a2fbc5b1107e 0x101c2fb85fd8be2 0x101e2ac856d0b86 0xacc06884c10729)) (q (w 0x16463d83370c6a 0xd7420340d18582 0x34602c82b701a2 0x13ba15bc8470091) (w 0x12425f85e1105e 0x14142ef85dd0bb6 0x101e2d881ed0ab2 0x18c401856907c5)))) (q (q (q (w 0x272c2cd83f910aa 0x2b0c2bf855f150e 0x1642ef856f1332 0x130431f829101a2) (w 0x17c434243e3880e 0xf8c13184e8880f 0xf8e2b985b10a0a 0xf8a25fc5750091)) (q (w 0x1c1a1f1c0591356 0x17d434044e98bea 0x15a62fa8c4e89df 0x21822b6c3450269) (w 0xa242b445758bea 0x1d422e1c0590506 0x15d40aa45e18bea 0x1641ae80a3037a))) (q (q (w 0x13ba2f8c18f07c6 0x28c07485f10a46 0x1641ac84e906ba 0x15d409b452387c6) (w 0x6ec0df813789de 0x28c0c78523095e 0x1641ac84e906ba 0x15d412944ef87c6)) (q (w 0x14142ef82630b86 0xf8c02c835d0ada 0xbfc69c84ae84a7 0x13bc129837905c6) (w 0x28c1ac84e90092 0x94e1f1805906ba 0x94c3f985e915a5 0x34428285df0bb6))))) (q (q (q (q (w 0xf8c25942538ab2 0x1a2a129c25309df 0x146415b452386ba 0x34428285db09d2) (w 0x94c19b831f07c6 0x31c2068c4ef00b2 0x34463d42538b06 0x177445f40d187c6)) (q (w 0xcde1ac8b20856f 0xde40fe8c611949 0x161c30685c90b9a 0x168c068805918f6) (w 0x157c5e084c287c7 0x14441e48b0309fa 0x26ac4b884dd0716 0x34402c843f07c6))) (q (q (w 0x130c19b43c98b46 0x130a1f1c1e51782 0x208455883c70f12 0xa142aa83790466) (w 0x26ac2d183e30abe 0x1644b8824501a2 0x157c4cd838a8467 0x137411985130a22)) (q (w 0x34402c89ab12e2 0x15a40fe83788467 0x34402c85170b96 0x8142b4443f98f6) (w 0x10fc2eb83490696 0x8cc63d85870b0a 0xbfc51f85a30792 0x2a3c0d0420580b2)))) (q (q (q (w 0xf5c438808b159e 0x17441a584891472 0x16640fe82030ba6 0x145423a846306ba) (w 0x31ec0688059146e 0x12433784f28343 0x15a40d08b570467 0x28c079846305fe)) (q (w 0x11d401184b306ba 0xde20d0cc7b00b2 0xf261a485d7099a 0xf240d0834512f9) (w 0x34463d8a370a2a 0x81423c805905fe 0x200c51e85728343 0x16c451b80f30da2))) (q (q (w 0x8c0d089ab0522 0xd74102846308ea 0x28a0d0c05901a2 0xd641ae84e9026e) (w 0x6840dd81bf031e 0x1fe4203413780b2 0x26ac14885fd0b36 0x63c0df81bb026e)) (q (w 0x1641ac835d0342 0x17f44858406826f 0xd7414880e906b2 0x12bc02c89ab0b62) (w 0x28ec1c541a1826e 0x6fe4d58bc11336 0x1b42cd840b04bd 0xdd40a6420580c6))))))) (q (q (q (q (q (q (w 0x15c42d18421086e 0xa84024866b0afa 0xe2c2b982b70536 0x144c0d089fd068e) (w 0x3440df855f050a 0x3a41ac85fd12e2 0x26ac2d8835d0522 0x68609b84af00b2)) (q (w 0x157c4e582051715 0x3a44b8824507c6 0x26ac2d8835d0522 0xe2409b84af00b2) (w 0x68606881a10a22 0x168c46982f70ad1 0x31ec06880590daa 0x15ec41e8048837f))) (q (q (w 0x3a42f081ed037e 0x12cc63d84e90146 0xd741ac85dd0342 0x68609b84af00b2) (w 0x12bc25986db0145 0x15ec02482a10bc2 0x31ec06885690daa 0x12cc1ae835909d2)) (q (w 0x223a0dfc13700b2 0x174c2ea83ab0a2a 0xbdc1a285870b42 0x21fc008425f80b2) (w 0x13f428184c3044a 0xeac51a87870a2a 0x28e40f085a117c6 0x12441b8336844b)))) (q (q (q (w 0x8942bb857b0b92 0x12cc27485dd0bb6 0x6fc17e81e1026e 0xd640d08c7b04be) (w 0x89602c80d1048a 0x17742ed89f7066d 0x13a415080d1048a 0xade02c84b306b2)) (q (w 0x145451a82330045 0x15dc2bd8049056e 0xd7405180e908c6 0x78409b84af0966) (w 0x68463d825f037e 0x1220f0c05901a2 0xa6c15082338f92 0xe2c0f6843105c2))) (q (q (w 0x17441d585150bc2 0xbf411281e10b42 0x28c074825f037e 0x17742598c7b09d2) (w 0x34402c835906ba 0x28e0d08137095e 0x12415088bf0ae5 0x3a42fe81bf8bba)) (q (w 0x26ac2d8835d0522 0xd640518137095e 0xbf42af41e180b2 0x89602c85f90b42) (w 0x15245368a3d1005 0x7dc2b984f5044a 0x144451a802303c2 0x3440d084630a26))))) (q (q (q (q (w 0x16c41ae829101d2 0x12bc02c80a31356 0x247431841e1826e 0x17745534225831e) (w 0x15cc0f684bd0bbe 0x26ac2d880d103ee 0x168212fc0590146 0x6fa15bc05916a6)) (q (w 0x17f40f082b704be 0xd7414880e906b2 0x16405189ab0b62 0x5520dfc137095e) (w 0x15441b88205044a 0xd7414880e90aa6 0x78625785b100b2 0xe842ec85f304a9))) (q (q (w 0xe2c131828f0a9a 0x78428985110f56 0x6fc2ce843b0b32 0x68405189ab0b62) (w 0x1642ef835d026e 0x28d44ae40a381a2 0x1640518a7681a3 0x2fda051cb7700b3)) (q (w 0x24002853d0f5e 0x6863ee8048826f 0x30fa0c0c0590301 0x16b433441bf80b2) (w 0x16b439441e18cc6 0xb944b642058e5e 0xa461ad8c8e84bf 0xade0768329038d)))) (q (q (q (w 0x3a19bc3290cb1 0x2e5a1a2c6af0362 0x16431543758a5a 0x1c603889168743) (w 0x1aca1d5c78d07e5 0x16417343c980b2 0xf5e2d7872e85cf 0x1221f1c0590fe1)) (q (w 0xab402442ab8556 0x101e2bf8048855b 0x12221dc56f0091 0x156c2c5443f8ae2) (w 0x12ce3d78048895f 0x122266c56b0091 0x156c15a44e98aca 0x10a62ad8428856b))) (q (q (w 0x35a20bcc05902f1 0x15ec02444ef80b2 0x107620e804889e7 0x10aa210c4210091) (w 0x108c024442b8ab6 0x13f602c85448847 0x150a282c0590b8d 0x16425c451980b2)) (q (w 0x150e02c85c48973 0x122159c55b0565 0xabc02445458afa 0x130e2ad84c2855f) (w 0x27ca2a4c9790091 0x280c024454d8ab6 0x41608280488ab3 0xaf22afc9570091)))))) (q (q (q (q (q (w 0x156c51142bd80b2 0x11162ad84448acb 0x1220fbc1f70091 0x156c42845699502) (w 0x15b602c87808ad7 0x122243c059090d 0x2b4c024456f8fe6 0x15ce50780488ae3)) (q (w 0x1222baca690091 0x16443345779536 0x7c602c81f08af7 0x1222becbcf0091) (w 0x120c024457f8c1a 0x1643b8448380b2 0x16162ad8c648b07 0x12226ac05909a9))) (q (q (w 0x156c41445818b02 0x13c602c84f08b17 0x122008c0110091 0x30d4024459b8eb6) (w 0x16b63c880488b43 0x1222d8c55b1149 0x156c4bf45c39246 0x117602c845c8b8b)) (q (w 0xfb22e3c5e70091 0xe5402443ed80b2 0x17263fd8048872b 0x2cca2eccbc10091) (w 0x17e402445db8ab6 0x3be02c80ee8bbb 0xb262ad80590591 0x189a14bc059052d)))) (q (q (q (w 0x16424745df80b2 0x156c45e448f8092 0x862ad80208bc3 0x8a22f3c55b17ed) (w 0x156c0f9422980b2 0x17a6384804883e7 0x1222e7c5cf0091 0x1f5402445f192ce)) (q (w 0x48e02c81228be7 0x1222fac7c50091 0x18bc02445f78d6a 0x53e0a780488bf3) (w 0x2c722fec05910dd 0x1b3c02445ff80b2 0x2a602c80a88c1b 0x122302c6050091))) (q (q (w 0xbcc02446138ffe 0x1896403804885e7 0x83216bc2d70091 0x974024420d80b2) (w 0x1642ad809c84bb 0x276335804880b3 0x1221e5c3cb0091 0x3104024425384a6)) (q (w 0x156e3cd87068093 0x33d2313cc030145 0x1634051462b835e 0x18fe4d780a28c5f) (w 0x1854329c5950145 0x9e413a800a8cd7 0x9e64ca80a284eb 0x28a336c3f90971))))) (q (q (q (q (w 0x14d44b646b39572 0x1aee06480a28d6b 0x121e38284870e05 0x5ba361cbc90e85) (w 0x28a367c0c102a6 0x122427746d38f46 0x1b6e0d783288db3 0x1b6c386825907c1)) (q (w 0x19fc0ca869a84b3 0x1b7640f80a287c3 0x1b6236fc46309dd 0x123437546d988c6) (w 0xd7437147098ce2 0x654291473f8d16 0x19c423184ef0eb7 0x12d437147718e12))) (q (q (w 0x1c2433884630ee2 0x1c261bb8378896b 0x67c32a86e305fe 0xa404547718332) (w 0xd0c53d85470efb 0x1954371863702ce 0x6640cf819d0ee2 0x28e434584b50db2)) (q (w 0xf7c23a83a082cf 0x110225ac35901e2 0x20b444083750a06 0x6437386a90dd6) (w 0xf443c683c711ae 0x22c055838b07f2 0x2f9405f816301b6 0x4bc09884e317aa)))) (q (q (q (w 0x1bdc01484b50b4e 0x32a41a5834314f6 0xd6c34581950ce2 0x63c17f837906ba) (w 0x6640d7873e8117 0x1d6c37140bf8caa 0x6c439f43758352 0x35435444b5833a)) (q (w 0x238a271c2110502 0xea42cf8b430b9a 0x2c64037804d015a 0x27b4015898709c6) (w 0x3e40ad828089c7 0x56e4f684e3102e 0x634056804d1631 0x27b423c815a89c7))) (q (q (w 0x1b8c1a5877082b7 0x56c2e6c68b11e2 0xdd433884b50c6e 0x17320adc18f017e) (w 0x1a2435445cd831e 0x2540378075130e 0x2e4408b839e812b 0xd8c617818d0526)) (q (w 0x36c2b0809506ba 0x29fc5c8812e822f 0x56458c83631136 0x36c2b08117028a) (w 0x7e4093411786ba 0xd341a78b191236 0x2ac08b817307ca 0x226c3d24117812a))))))))) (q (q (q (q (q (q (q (q (w 0x6344c3815702ba 0x25408b804d1632 0x49c2ce85d4812b 0x55c0ae8b190f4a) (w 0x2b4271804d130e 0x12b43774117812a 0x1dec2ab80230de6 0x4a40fc820100ae)) (q (w 0x354684891b02d6 0x261c3548c2f1866 0x1bc03a86e71632 0x25408b805f00f6) (w 0x30bc619891a812b 0x2540128029130e 0x2560ad818f0b9a 0x25408bc3750ce1))) (q (q (w 0xd740d786e2812b 0x1a2a0adc0950caa 0x25432a815b0332 0x2545178636812b) (w 0x6c4371415b86ba 0x25604a863702b6 0x1b8a0adc8810ded 0x49c58c88f106ee)) (q (w 0x23c4371415d831e 0x55c2a384e30403 0x2cc026815d01b2 0x57608b818f015a) (w 0x1aa4371881711e1 0x58c0ab80d506f2 0xa4e08b804d031e 0x2941e9818f161e)))) (q (q (q (w 0xdd61a18546814b 0x1b8c47883e51631 0x49c51c812d06ea 0x12b608b818f0262) (w 0x138e11b836106a5 0x5bc51c83cf0885 0x34ca2cec117031e 0x210c1c586f107a2)) (q (w 0xd8c097848b074e 0x51458c86eb1522 0xd8437083270b3a 0x1bcc37188f109c6) (w 0x3643c685610a8e 0x29405584ad01b6 0x25437b818f02ba 0x1d4354415d822e))) (q (q (w 0x22c37143a780de 0x28406a83a711e2 0x1aa2050c11702ba 0x12b601f80c70032) (w 0x2940508c7f024e 0x2860ae8117031e 0x63c05a83751a1d 0x24c04540a5822e)) (q (w 0x31c47886e3014a 0x640508b190d52 0x2960ae818f024e 0x13401f816702d5) (w 0x63c09880a500de 0x802052c15d022e 0xa4c05a41678a8e 0x28605280a1031e))))) (q (q (q (q (w 0x28408b80d902cd 0x57405280d5074e 0x31440b940a1822e 0xbd417d854714f6) (w 0x49408f8117031e 0x2b42b08b90814b 0xb1411e415d8156 0x50c0c68d0f0ac6)) (q (w 0x23c4092811f06c2 0x28408b8095031e 0x8dc096411f8dc6 0x2ac056815d1472) (w 0x47c4788363074e 0x49408b818f0712 0x18ec51b86e30142 0x154052411f822e))) (q (q (w 0x28408b811f1516 0x55c40b86a8814b 0x63c58c812901aa 0x23c408b804d014a) (w 0x45c02a8a8b0dc6 0x8dc1a9411f8142 0xd845858d0f025b 0x2c6403781450156)) (q (w 0x2540c7836711e2 0x45408f80a5022e 0x12b40b441678142 0xbec2a38a7b0156) (w 0x45408b818f05ea 0x8040b386e28403 0x268a0b3c11f0142 0x84454884fd08d6)))) (q (q (q (w 0x1b9c37988f10a5a 0xfe43c685611236 0x2ac056826303f2 0x47c05080950dee) (w 0x59c09480db058e 0x47e08b80a5031e 0x35408f83a711e1 0x2940c781670252)) (q (w 0xbfc37140a5822e 0x1bca050c0a1014a 0x20842aa86f10f5a 0x25c27240a5847e) (w 0x246c17c82150256 0x343c0b58cc1014a 0x3d406a86c70fde 0x1e4037807b130e))) (q (q (w 0x22c37188f1074e 0x940158117031e 0x26404d805f0052 0x2c203cc0a10122) (w 0x246c1c58237079e 0x18d421f82cd0a8a 0x22c2b585a28117 0x3d41f2804d1592)) (q (w 0x46c08980fb1632 0x23c44c3818d023a 0x63c53d86110dc6 0xa4012802b022e) (w 0x2c62045c0790142 0x261c0c6811319fe 0x2840128117031e 0x1a2a03cc08b00f2)))))) (q (q (q (q (q (w 0x1e4045818f0ee2 0x1e425a863680f3 0x1baa045c0bf00f3 0x1f3c363409182b6) (w 0x28629b80a28137 0x29611384dd0c35 0x2fe345808b02a9 0x14742b8833f0e05)) (q (w 0x32606485950b22 0x3c405141178146 0xf742cc827e823b 0x28a08fc9af0aa6) (w 0x6c466a416796b2 0x147445942019a22 0x85629c80a28423 0x8f637c81a90ce5))) (q (q (w 0x32426184f90c7d 0xd3c28e85710042 0xa4e13f83dd00ca 0x27b449888c10c7d) (w 0x8403284950526 0xd3c064851d0ae2 0x8461a4821080cb 0x28a149c46302f1)) (q (w 0x8408b437599ca 0x2b2c5ac8b70822f 0x2b8c3d343a78e06 0x45c1d3853912da) (w 0x29bc13f43a78986 0x9dc571811f0aaa 0x147429b853912da 0x19f40e78712823f)))) (q (q (q (w 0x844032811f19b6 0x45e08b83a70986 0x3c404b80a104fd 0x2a0c2b840a18bd2) (w 0x106c158411f8a3a 0xf74260809d0b9e 0xf3c13f82d70932 0x17a4279811f1472)) (q (w 0xc1408b806503ca 0x8dc050870280cb 0x14740328571067e 0x3452032c1170192) (w 0x21543fe40a186c6 0x198413f8477146e 0xd9c05040c985d6 0x146c20185548143))) (q (q (w 0x32606486ee822f 0x2dcc521836313cd 0x1940bc83f905ca 0x10c406483950dde) (w 0x45c04b8a350fea 0x26bc35a80a10982 0x1d3c299827f08c6 0x1c4c17586ee812f)) (q (w 0x28457887a31356 0x26ac389809704c6 0x2863a786b50f46 0x20ec33e834d0469) (w 0x11e451b851b0e82 0x2dcc2c380a10cc2 0x118c04b827b04ee 0x1e8c4d5827f0e26))))) (q (q (q (q (w 0x25e3a786b50a66 0x2abc4f6802b1625 0x2860c7849519e2 0x32614380550169) (w 0x324006828d09c1 0x27b42b0802b0142 0x124c0c78aaf19e2 0x26ac62f40a19356)) (q (w 0x4c2050c0a1022f 0x2a08fc213004a 0x187a0e7c2f505f6 0x6740074211832a) (w 0xa042398170846b 0x345c03b80191a26 0x2adc0598165009a 0x45c050818f0f62))) (q (q (w 0x67c5578cf10056 0xa345898ac080ef 0x32424a819f00ee 0x45c5578cf10056) (w 0x2abc1c58561031e 0x45c24a84931356 0xac064844e80ef 0x63c5578cf10ac2)) (q (w 0x124c24a80770716 0x28a03bc9ab022e 0x2c1c0e6835918de 0x14bc1e440a180ee) (w 0x66431186648193 0x2542c8802100ee 0x5d4678835b12da 0x193c1ae8336822f)))) (q (q (q (w 0x5c61ae807682cb 0x9ee3a28cd10cdd 0x9ec172c52f0f95 0x28c262809501da) (w 0x5942c7802102e2 0x19ba076c117098a 0xadc5b387d10222 0x59467b808b098a)) (q (w 0x33c2088c0ed022e 0x3b608880ed06c2 0x44601083630f99 0x2b453c83ad08b1) (w 0x2542c8811082cb 0x33c419b862b087a 0x3b607684950926 0x28608b835d0141))) (q (q (w 0x28419b81af01d9 0xcdc0d78b1e81db 0x28605080ed0223 0x322076c62712d9) (w 0x1a0453b80c98b6e 0xd6404a81950ce6 0x45e311896c812b 0x5c638981a90cf9)) (q (w 0x5e213dc3df0591 0x8413d42b787f2 0xe9e2b686ea84f7 0xf7e0458be90dcd) (w 0x1aba1f2c52d0de5 0x9c093441b9a62 0x11de3e88b66804f 0x11e63a3888d0e35))))))) (q (q (q (q (q (q (w 0x28a249c5310145 0x50441544ad8a56 0x2abc0398d16896b 0x138e0e680a289c3) (w 0xb6616c878f158d 0xfc227ec78d1785 0x185228ec0730f1a 0x14ce29c8b59077a)) (q (w 0x154e3a087750e05 0x5aa2b1c16712d9 0xfda2b5c03d008e 0x6e45b245879746) (w 0x166664080a28b1f 0x1be2134c2690c95 0x2a3a23cc4790e8e 0x9a437b459d950a))) (q (q (w 0x1d14295874084d3 0x21122e7c7750b9b 0xe241c3810b082a 0x9822f4c0cb084e) (w 0x167c16b854f09f6 0x741af884507ee 0x167200ec019003e 0x54c0bd8261831e)) (q (w 0x25b421384370712 0x8540d2459d9592 0x6945cd8a84834b 0x15741ac8119155e) (w 0x16744b684370712 0x10d45648863003a 0x10ac6258941084e 0x23408580030bd2)))) (q (q (q (w 0x12e200ec0e30196 0xd64557408d9816 0x25b403181550233 0x743eb8c8306be) (w 0x109c21a80e310c6 0x760658ac90bd2 0x6400f80031a85 0x1676425896c834b)) (q (w 0x984308c66d1089 0x1a842ce835f02a6 0x312c34c89750d2e 0x17a40d28863003a) (w 0xe24564810b0006 0x32c2138435086e 0x10d41c388b0803b 0x744a0889f084e))) (q (q (w 0x1f7a00ec0cb0216 0x165429988810be2 0x76c0ee81df0d46 0xfbc35486b90c2a) (w 0x1e342d58bc307ea 0x7420e84570196 0x9863eb80a2834b 0x19043a288331171)) (q (w 0x55455e459d8d2e 0xea417f85c9155e 0x1dbc1e8838b0b4a 0x216c16c850309d2) (w 0x2244008777077a 0x552044c05f083a 0x2240438081046a 0x115c22a80cb01c6))))) (q (q (q (q (w 0x17c00e80fd034a 0xc74120896c8113 0x172c2b686ab06be 0x2c9c27f843b0b2a) (w 0x3c11a861519f2 0x75c54c86a90d72 0xef442a860b03a6 0x3f404483f707ea)) (q (w 0x7420e84570196 0x122c3084089834a 0x2af42ce82690483 0x17243b7896d0c62) (w 0xe2c1d48855034a 0x107422b80190546 0x32c0448103016e 0x1492134c01d08aa))) (q (q (w 0x172413084810482 0xe2c1d481a50c62 0x107422b80190546 0xd7c00e8455016e) (w 0x32c044810304d2 0x16762e78cec89ff 0x9a41af84ff039a 0x40c31880b710aa)) (q (w 0x38c20e81a50112 0x22600e84550196 0x1a320d2c7c1131d 0x1a3c345864f0722) (w 0xd6c0e28a85034a 0x18c4071835f02a6 0x54e06581030006 0x192a0d2c9750c21)))) (q (q (q (w 0x69425d824114fa 0x2094431815312da 0x38c0818631016e 0x10dc1c480cb03e6) (w 0x115c044854d0866 0x2320a9c01d08aa 0x25b44008a7d07f2 0x6ec0b5408d86be)) (q (w 0x204c3ba86aa84d3 0x236046817b12da 0x23435c83bd0b0d 0xef433683ee811b) (w 0x23604689750c16 0xfdc01f803704d1 0x8d4305417b877a 0x2abc547817b04d3))) (q (q (w 0x17c0aa808682f7 0x218c41283f51002 0x54c07e817b011a 0x10dc06581f301c6) (w 0x115c044854d0866 0x1352043c01d08aa 0x141a046c02110c6 0x1f7c2458153889a)) (q (w 0x77c35c8585011a 0x2e040ed81d703ba 0x32c0f9841701fa 0x115c044854d0866) (w 0x2a2046c01d08aa 0xd7c08b417b86be 0x1d7c37b870b0b22 0x8407187750482)))))) (q (q (q (q (q (w 0xd6c23b8700822f 0x28c297896d06be 0x45c37587450b22 0x22401080e3034a) (w 0x40c0438a930816 0x7ac00e80cb011a 0x2340818a930816 0x115c044854d0196)) (q (w 0x45e043801d08aa 0x17541b8834b15a9 0x33c400a80190daa 0x345a00ac18f0206) (w 0x3f430582111442 0x66432b4015802a 0xb9444041a58d1a 0x164425a86a10d3a))) (q (q (w 0x66432f421199e2 0xc7c0a642418d2e 0x326c0c783050422 0x23e40b642118482) (w 0x90410881a5066a 0x63c21b80211936 0x641fb83b319e2 0x2340818a930816)) (q (w 0x7cc2198087002a 0x153408b808b0196 0x74044845508ae 0x115c043829f082e) (w 0x319c3694015803a 0x22669080a2810f 0x349c34586530d31 0x23600a801d05b6)))) (q (q (q (w 0x1dd46738a0b0e21 0x15ac62f411786ea 0x24fc1ad8117031e 0x23416d80e30ac6) (w 0x115c2a68433086e 0x5400e8c6708aa 0xb6c4af8088822f 0x15341c483c318ce)) (q (w 0x5400e845508ae 0x158a044c0cb022e 0xb6c633808906be 0x207a044c015003a) (w 0xd7c556411786be 0x13f408b80a30d3e 0x23400a82db01c6 0x115c044841d05b2))) (q (q (w 0x1dd42404117803a 0x1dd4294416d8dd2 0x45c0b641f38d86 0x28a0b6c0e3011a) (w 0xb6c20e82d903e6 0x54071811702da 0x7422b8089011a 0xf468d838a822f)) (q (w 0xf6039851d0772 0x540b6c2db0da5 0x115c044841d05b2 0x1e3401e41f3803a) (w 0x84606f86e8807b 0x22c01e811903e6 0xc0818117031e 0x22420e84570196))))) (q (q (q (q (w 0x3f43184117803a 0x17c5354119846a 0x215442241f382aa 0x38c08c81f2846b) (w 0x23400a84570196 0x10742d5801d022e 0x19aa044c01d0112 0x32c04486a91a42)) (q (w 0x7408b801505b6 0x25ec0c88178802b 0x3a00ec3f90816 0x240c4b680430b06) (w 0x28a007ca6307ea 0x16441b1896d0a66 0x115c0078855083a 0x3e00a80cb0202))) (q (q (w 0x74044c5830485 0x3c0118107108a 0x14f2007c0150196 0x38c00785e3109a) (w 0x102c0448636801f 0x115c354807f07ea 0x7600a80cb0202 0x41c23282b71089)) (q (w 0x3c32a801d0046 0x10c42ae400f8196 0x20c00f82350546 0x7600a80cb020e) (w 0x227435482eb0ca1 0x40422a84570b46 0x32c00782e3003a 0x347c440400f802a)))) (q (q (q (w 0x10742c8827f0e36 0x115c65b82d90e22 0x1b8c00a83dd08aa 0x424011401d801e) (w 0x3c32c86e3003a 0x218c2ef400f882e 0x109c422843507f2 0x32c01181071592)) (q (w 0x22043ef401d801e 0x25b442e85950a72 0x1aa40e981d70c2a 0x740808aa106c6) (w 0x54065800f077a 0x1aa44ff896c801f 0x186465b8aa306c6 0x7600a81010196))) (q (q (w 0x1d8c2e488870a49 0x319c1fc878d0752 0x10741c5836307ea 0x5b42208ba918ce) (w 0x7403f83bd0772 0x3c00a845508ae 0xfe430985de801f 0x7c1fa8a1d0856)) (q (w 0x8c0838ac90106 0x3e00a80cb001e 0x1aa400ec5950c29 0x541ae800e8113) (w 0x76c0ef85c6801f 0x32c1de842b03ba 0x5400780fb01f2 0xd8426082d6811b)))))))) (q (q (q (q (q (q (w 0x26942158427086a 0x32c00a800f01f6 0x341c051400f811a 0x115c14c8022811b) (w 0x41e20b80e3071a 0x14f463a82c30561 0x1fc33683f28213 0x184c37b86a90916)) (q (w 0x10ac0838ab30b2e 0x115c00f80231592 0x269400780150196 0x7c0c583f6803f) (w 0x1852007c015001e 0xd84046401f842a 0x32c1b1896d0a72 0x740658615002a))) (q (q (w 0x76007808b0196 0x25ec3d9840b0151 0x165c1b1835d06c2 0x40407c88450046) (w 0x3c0458015003a 0x202c21b856a803b 0x25ec0888409087a 0xfdc1fa82a306ba)) (q (w 0x3c0c7818508ae 0x23600a801d00fe 0x69c084840b0db9 0x15ac1ae836106c6) (w 0x1fc0c783f7077a 0x109c5648437020e 0x8c2cb801d0196 0x22c00a808d01f6)))) (q (q (q (w 0x41c1fa40cb801e 0x3ec01185970196 0x5400e807f011a 0x1492007c00f0116) (w 0x2ea4220869f18f2 0x760078906802b 0x59a046c00f08b1 0x8463384c310b6)) (q (w 0x13045da86048197 0xd6402080cb0b36 0x1c0c64386428197 0xbca07cc6990e82) (w 0x84164410786b2 0x45c29c80f8822f 0xfcc42a840b020e 0x32e4b683590196))) (q (q (w 0x3e61ad876f022d 0x1ba4240808b0ee9 0x41e1308b070422 0xec5bf41198696) (w 0x4661ac81188077 0x7940b982b10139 0x140c2dc882301b6 0xec01f8889008a)) (q (w 0xf541e7887e813b 0xec04e816f0796 0xee007859b0982 0xec4f6810517a1) (w 0xd642cd84c10232 0x38c065876f01f2 0x3c00e835b0376 0x76001810b0206))))) (q (q (q (q (w 0x14cc1ac81170b35 0xef4260835b12da 0xc085800f003a 0xc081810b08ea) (w 0xee1ad80ec803b 0xc08184750215 0xc0818a3f013b 0x10a400840cb8406)) (q (w 0x1341ad829481db 0x3324502816900a2 0x40c0dd811b0196 0x22d40e740cb8006) (w 0x40c0dd80cb0262 0x42065c09d0006 0x25b40b78c03022e 0x6ec1bc827300a2))) (q (q (w 0x14c65a816e81f3 0x4660fe8a3e822f 0x42c1bc80f90016 0x45404e801d0376) (w 0xc08180cb01b2 0x3e610880a28197 0x38c4b68c03020d 0x741ad83350696)) (q (w 0x220435040cb8196 0x80c51f41078d2e 0x28140ac81cf0262 0x1c720b6c1bb068e) (w 0x4641bc417982fe 0x4208cc1bb05f6 0x61608a814d00b2 0x5e20c5cc0314ed)))) (q (q (q (w 0x2fc0c2837904c6 0x4cc4b683190316 0x5b4085835b0376 0x32c0a480e3003a) (w 0x2fe0018103013a 0x32a405389110015 0x2aa053c1bb06f2 0xea08dc11b06e6)) (q (w 0xac0a689ed0fae 0x29c00580ad01b2 0x6ec05f811b1952 0x5b408c8039007e) (w 0x7404e80cb0292 0x1c2201dc0030206 0x2fe0dd80a78422 0x2fc00182ff0205))) (q (q (w 0x32c0a4816d0076 0xee0018103013a 0x28140dd8359014d 0x137c3e3409d85fe) (w 0x27405fc2fb014f 0x203c23a8910813b 0x14c0b940cb8006 0xb4488877b0ee6)) (q (w 0x1162029c0d90006 0x2db409883a501da 0x14c1c2838708e6 0xa1400580d90196) (w 0x28140dd8cc9051e 0x2b8455c818480a7 0x1440b48047008a 0x14c08a81cf06b2)))))) (q (q (q (q (q (w 0x25b404e80bf140a 0x6ec00e803b06b6 0x76001810b0206 0x3b201dc0fd03b9) (w 0x22c5f640518712 0x27629c869880a7 0xdf420840bf92da 0x1a4438f85bd06fe)) (q (w 0x32e1af83630df6 0x1b32076ca651121 0xe041bd80cb09ae 0xe2a065c7210b2a) (w 0x28b451a41038a8a 0x1b9208cc4f30c26 0x39400040cb8196 0x4408c40018196))) (q (q (w 0x5b62b085548237 0x213a0bcc1970961 0x15641c54185832e 0x95a0c5c51509ee) (w 0xc6c10385e50e7a 0x6441c9879c8323 0x6461c383671106 0xfac22d842303a5)) (q (w 0x65e1c2877b1702 0x108c23083930341 0x1a740c883ec839f 0xd6438b81cf01fe) (w 0x25b42fb84fb0de6 0x840cb8665043e 0xd6438b41918446 0x1a74332872b02f2)))) (q (q (q (w 0x3c3c58ada82f3 0x38c080801902f2 0x65c1c3821f12da 0x6440e983970042) (w 0x16d40aa41f38446 0x1a74074819902f2 0x74c0f981970cca 0x87c4b686f30322)) (q (w 0x5e61b082230042 0x5e418a818b0ae1 0x26220bcc021188a 0x102c549418b883e) (w 0x65e0d883e88323 0x1d520f9c1990d41 0x914054421f8a72 0x9060da86c8846b))) (q (q (w 0x263a130c3610d39 0x9ce065815517be 0x2772142c0f30cdd 0xecc1f3429989f2) (w 0xa8e6508734853f 0x18b215bc59309a1 0x8421142998532 0xb5e07b847508b6)) (q (w 0x4424c83cf009d 0xb963c68d0285b3 0x191c172873d1519 0x317c3408c0d0386) (w 0xd7c18e896d0682 0xd641b0869d0e8a 0x1cf41728860866b 0x317c1af896d151a))))) (q (q (q (w 0x1a7419a86750d02 0x1d140bc836106b2 0x108c20e8619188a 0xcd41198c44866b) (w 0x98c05743358042 0x140c54883cd179a 0x1c5c00182a70c8e 0x278c62285150d3a)) (q (w 0xd042e88c5f09d2 0x31140088515148a 0x3f41f586250716 0x1a7438b81850cca) (w 0xc741b08359063e 0x1bcc1af896d02f2 0x1992057c72b066a 0x2c444b6879f030a))) (w 0x1a740a5834106be 0xcd400280030de6 0xd8462283590e2e 0x61600880af0e56))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089589791725851959306),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,14161666199),(8,121510464962674),(9,515043509127709532471063355532),(10,9298240005712708034608),(13,118761685377159),(14,7121154867514808877195),(15,5387070839947233509423),(16,1007731),(17,1753174),(19,55616823422429918951276679),(26,14362820694),(29,7932879158553416450186),(30,64080706283422559432220811),(36,118759403757682),(39,936862535705043083),(40,8154429270511809306770),(41,16912154678),(44,7919788142),(46,105561304514670),(50,139104395567159),(51,9335137987018622599360),(52,122406174417886809864421391),(56,61057211016662830317445259),(59,1139543211708235809),(60,10268098593),(67,131957099806835),(68,80273610948727),(69,442401),(70,972895730905170071),(72,138546384846902),(74,76473413397061173592203295),(75,139103925297254),(77,3624255518),(78,86868868063262),(79,56826413324833400894414988),(80,1139532211961094177),(81,8188248174),(82,8892303535410215649432),(83,1085485720045691033),(84,131953073274998),(87,39881606772180817801971519993278251120),(91,972895730972352647),(92,2535573579606265603804769164673041),(94,282270278373146871828672757766),(95,95668115726366),(96,8117414157133615882380),(100,517976083514449967),(101,67),(104,1139528916916437173),(105,64987511238522682488291475),(111,7986438199),(112,1062978719844016334),(117,4353724365611158781977),(118,66801084579530779870355482),(119,68727396458543),(120,1523835),(124,102262769565751),(129,134703866249330),(130,9335020892325443477618),(131,1134993975435706398),(132,1053963271567196283),(136,105563586494497),(139,507612241893141447603477659787),(140,1139543211641593970),(141,1139543211305975922),(142,12483215470),(143,534848433988481306033139097735),(145,67078129016879),(150,9298023808194401697969),(154,1139542662825083061),(155,128655411011707),(166,544750443661998666759114227858),(167,9335070435773527834738),(169,71032730596361443035799634),(170,17594266599438),(173,1134971984666124342),(174,35228436569034580907816840072040382600),(175,86871619977249),(176,8560262096446395260987),(178,4361238062473167932601977978077324),(179,128651048697903),(182,1085497266796888209),(184,105563586084897),(188,72544220114969129670107248),(189,131953945690230),(190,17594266632206),(191,17044175241230),(192,309521886154502435021900972058),(193,9335137987568378314910),(194,39881606772180818207840435205674254448),(195,30238650351641),(197,64987621918987124745617555),(200,1085485721588998279),(201,563017031550378087),(203,62128581517329),(205,292759816382922769),(208,968387179649851506),(209,9039467613148895076444),(210,837756402310529057),(211,105563586428961),(213,8855121781696299016225),(214,716158662482206859),(217,869298643206906003),(223,67078128787503),(225,211686776753045521),(227,864774697177841687),(228,2089335797133173826439968242941962),(229,262473513392659557448776220682),(230,131951999442974),(231,968384430870782066),(232,1085481322133446801),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(240,1135035759159369752),(243,549504033309073455),(244,391856601444900889),(245,139104328810709),(247,8375353294700218466342),(248,63229100089403),(249,1134993975837728793),(250,128657222721642),(251,134156191023218),(256,864793392701202465),(258,1135035762783248462),(260,2170465435547780508135207559380998),(261,66498004470788910746787873),(262,2535603291075452371180973009010735),(263,4353683833213707083801),(264,12483223607),(265,869296444452053127),(266,67078128984111),(267,1139543212648005808),(271,138546787508271),(272,1058470171138973835),(274,72844901921771755282825249),(275,132505648365737),(276,1135035762783764598),(277,7564079388915934544008),(281,139102315233394),(282,131949583581231),(286,864793393505976353),(288,5866771763054372855950),(289,1302574),(296,4353724365611158724633),(297,9335133493863415980146),(300,594273485620927015631884697633),(301,71335294263840300300902575),(302,118211795861618),(303,132505111175214),(304,131953945608222),(308,5829828732011913723937),(309,118211594150041),(311,8855432564711244300430),(313,122407096755090495409217558),(314,810745251450986635),(316,927847084542836800),(317,14563565622),(319,139104395919438),(320,65289410557456870878118033),(322,4243161012903638130719),(325,292766964819157017),(328,96217468248095),(329,14563278880),(331,37782990556528776617132063),(332,1139543212648317134),(335,914309346820218950),(337,117657945555033),(338,837755294745616406),(341,102816485367922),(342,99517816004722),(343,102816350888050),(344,102266662445202),(345,102266662445171),(346,98968060182643),(347,4058752127208774098982),(348,78622665596944),(350,20771662170393929661873199387251376194),(353,139102986346675),(355,7969808679346279465096),(356,8188223598),(361,35968457975834282608156703),(362,4390617853758443618327),(363,118207768846459),(364,66801084588508849651146866),(365,15705235579),(370,1058462474557333643),(371,64878904459323),(374,1139543212648169641),(377,972895731307724914),(390,950324398467506198),(392,4612194960923368480800),(395,95667713073176),(396,927828394320977935),(397,131948911910951),(404,83567246057496),(406,869298093518168209),(410,594282251181827114106547560560),(411,105563317084184),(418,7084207329024163233825),(427,1053947876525170721),(436,562999986166915098),(437,4462655047742924050855373231497355),(438,544759207414955676838015410315),(439,1058470170803470504),(443,12953460790),(449,247614909629780805311978291224),(455,15704481825),(458,139103389237362),(463,118759605280937),(464,14362296430),(467,64878568497206),(469,954876934013198478),(472,360331405596942367),(479,128656887890123),(484,67077927714871),(485,968386083493986418),(491,1135020364050161742),(495,131955220480054),(496,1053929184693141537),(497,113257885909039),(498,131948845064246),(501,118210990121095),(502,292764215570325529),(510,292764214429425678),(515,16443154546),(518,1139543212648136782),(519,138546719875111),(521,7932933201199121899654),(525,7084252366119948566561),(526,118211795902578),(528,117112149532786),(529,118211661160562),(530,1085497266461343889),(540,139101979770994),(541,134155586650226),(542,7933054828629254725777),(543,134154512908402),(544,15704449130),(545,972892432168845461),(546,118211393167475),(548,1058458625931436205),(549,13825335350),(551,1139543208419901470),(552,50583440990240),(558,63229301317719),(563,15052993573043099418649),(564,294653608033182348305372545055),(565,129206173704365),(572,1135012671697158205),(574,463901001544753174),(575,4169256924873861881881),(576,974938),(577,53801811172330366824841242),(578,481935193209561105),(579,128655343640634),(583,53801811172329814988398618),(585,67078129016935),(589,355810211233259546),(590,1085496716772876464),(591,4612199478816714219551),(592,139103993348210),(593,67078129066063),(594,549504033107746847),(595,517964540790104138),(596,7969961829223145652376),(597,409860003831472142),(598,67078129066087),(599,1135041810500321395),(600,355810211233259542),(601,842271545871089778),(602,4243160997508596293663),(603,247715573772001294),(604,6174670880),(607,124258908258418),(608,1917155),(609,1859699),(610,14362001441),(611,9002880406064584867988),(612,35969601890166022993207310),(614,124808731189362),(615,864758206583799855),(624,62568995426430379329896481),(625,1080950780175761438),(627,995409880751382726),(630,138554169581622),(631,6174736416),(632,50582836740113),(633,16980549746),(642,563017030879117372),(646,1139535512979595432),(652,508967238281003056),(656,294649376423847289880915992593),(657,12952453150),(658,16912449655),(670,15704932475),(671,37783433377478933802876977),(672,936862535436583047),(673,563017031415988284),(674,16443416690),(675,869293696008462390),(676,139104060407922),(677,1080969475833340078),(681,837725607931666454),(684,1139534964968824946),(685,8855301948774091194429),(687,124259244089458),(688,132505379938449),(690,118211527385203),(691,833234654902837280),(692,124257364779122),(694,64878568759355),(695,139103388975218),(696,139104060145778),(697,1017931727581429874),(698,115461271756914),(699,1017928976990093426),(700,508942495779250208),(701,64878367170607),(702,139102986403954),(703,139102717935730),(704,1139528917520367730),(709,968387729405567091),(711,66496713050082214595928203),(716,9298212942331757051934),(718,8855274885936318767126),(720,1139539909952118898),(724,842216563175317526),(725,968390482009923719),(726,972895727683526770),(728,9298239998570714955891),(729,481935193277063182),(735,83015208484878),(737,1139542658999722098),(738,132504104542323),(739,963869287847886962),(740,139103791939698),(742,16107036762),(748,118760209293426),(749,1135041810433212531),(750,127556302315634),(752,119311172780147),(755,15704481907),(757,7969961830324536705174),(758,927847086824210465),(759,1080983221607956624),(760,1139509673315336306),(761,1139529465061539954),(762,139102717812850),(764,1058470170803372146),(765,914293952449568855),(766,1134975283737616431),(767,68725584298016),(768,14315123789751604543522),(769,355810761995796494),(771,121510397894811),(772,3357699267022003896351),(773,711649014735487006),(774,9335047914476117885042),(775,8892389103253648261258),(777,139102986633330),(778,80273610948710),(779,562999987039109145),(780,1080944184179867760),(781,1044953873692033176),(782,1085484072388919469),(784,995414828620832910),(785,67078129066031),(786,968391028141899890),(787,1080977168454828079),(788,1139544860371943580),(791,67077927714919),(792,86871620321313),(793,391843406298734618),(794,103916332540050),(798,927847086018904097),(804,138546720235574),(806,105563585986593),(809,67077592113207),(814,65289927034748691030958106),(819,83568923762711),(822,14026506272),(823,517963990832963606),(828,1080966172666748955),(829,85770161840156),(833,4612167953620597694495),(835,508942495175229478),(836,66496823744058005826723980),(842,644071375254192175),(847,9664651280),(850,968386083359547545),(852,80273610948662),(853,837749804301860922),(854,138551351009344),(855,864771402066083904),(856,927821796849270862),(857,1053955570690605103),(858,11677851755),(859,837756402512576655),(860,80273610948698),(861,1085434587788042295),(862,68725584363552),(864,98967590600823),(866,1135006073687965820),(869,66498004475292510776819745),(871,544750443661998666759114162314),(872,1085496717175546061),(873,131957099806838),(875,869298093987987609),(877,10201079841),(878,1080992565107310710),(879,14563377184),(884,12483223610),(890,10469957660),(895,963872585039945786),(900,869298094524858422),(903,1135012667133378624),(908,66497856833785376866967579),(913,47758178247961951613673502),(918,58034047439963423525568543),(920,64986551913254707258335368),(921,65289927066290934544212104),(925,64987289796530653948436616),(926,8855364983772758269967),(937,138549069307934),(940,131954281144384),(942,1067415239395909679),(944,138546787524719),(946,138554572243055),(947,16107815023),(948,96217871876129),(949,71335294236808805858263178),(950,644044985431482393),(951,16107552879),(954,409860003831472150),(956,1058459725644046478),(957,119311441690777),(958,62871263855899622390243468),(959,102261426741275),(961,131951059845201),(962,1135009370343432208),(966,116562259992721),(969,25840603840529),(971,128657693171867),(972,3357699270320807403551),(975,968386083359498375),(976,797193762584780814),(977,16108044399),(978,65287861012938631364616327),(980,409863304178294798),(985,864793393238073377),(986,118211527385238),(987,128107534688406),(988,128107131838632),(989,118211795427475),(990,1080959577744744497),(991,139104596893867),(993,562985691509096479),(995,127557778735257),(997,12952387614),(1001,102258205515803),(1004,8670938105125499658439),(1005,76473229033235669761777806),(1007,1134987379708313724),(1008,128107467563142),(1009,105563317551137),(1010,391843957598208031),(1011,70728027169676516144496746),(1012,117658348347422),(1013,134154848501913),(1014,1080977173152391232),(1018,1085484072322039984),(1019,968388282987126926),(1024,62871780463815627174445190),(1026,113260301770782),(1028,9335110968169503088797),(1030,121508115734677),(1031,128102769434758),(1032,119311173255314),(1036,111608819572762),(1037,16913350779),(1038,596747853951963501626255376520),(1039,131957100232815),(1043,76170960414542115163725850),(1045,517946946456313882),(1046,6494024117452704669832),(1049,6040182823),(1050,7859263322892843270280),(1052,65289669010057027776749704),(1056,1134992874849968189),(1057,563012083009683516),(1060,4353724365610353369110),(1061,563014831520309295),(1063,2914833287466285522969),(1065,4353895502947090292758),(1066,132505379938511),(1067,65289927034748691030958154),(1068,1085495615381930074),(1070,1139543212648317098),(1071,292764215570333721),(1074,1080950779504238625),(1077,4353949547791953354774),(1080,1058463574136578253),(1081,134154714284185),(1082,391226835699934128325366505504),(1083,481918149437308975),(1084,968389382431228047),(1085,138548666654744),(1086,8670987639222433071242),(1087,1062978718636040331),(1088,68727396483163),(1089,1080969473349263407),(1090,936862535705018507),(1091,563012083009585200),(1093,968390482010407111),(1098,118211594494102),(1100,119311374540934),(1101,139102785249468),(1107,1085495067438227601),(1112,134156526485704),(1117,534855084408654759800486330503),(1120,132506990534857),(1121,292759816382890001),(1125,76171182131344440615600298),(1127,553993337540182041),(1129,16376332457),(1130,648548036309671951),(1132,7600923336362504347663),(1133,131953878589552),(1134,1135039611745673331),(1139,98968060395688),(1145,5755866086190589853727),(1147,355801964828901393),(1149,495439394686246926),(1151,900821639964467334),(1152,1139539913509298381),(1158,15704481846),(1161,132505983885488),(1162,972895731106562248),(1165,98967590600758),(1171,927828388281180175),(1173,117570471175457090184601610),(1174,55616491349509745386070151),(1176,1139543212648243404),(1177,770182610516664370),(1184,119311374639250),(1186,8855365002467140550703),(1187,1080949679992610849),(1188,62128313196576),(1190,562999985160208413),(1193,118761685926023),(1196,37783433278374451018612767),(1197,114363102478471),(1200,963884683359764680),(1204,62871780292669494613074056),(1205,549489738181656650),(1206,1425454),(1209,98967590600794),(1210,138549069062174),(1213,105563317993505),(1218,1085496717980852429),(1223,17594266632214),(1224,549489738181656602),(1225,562985691509030944),(1226,113262583472192),(1231,1053956675907190982),(1232,131955220422710),(1237,16980517057),(1239,15705161839),(1240,102265051635847),(1241,391843406298734606),(1242,117658348617751),(1243,963883582840430656),(1250,1139544860908806301),(1263,7896134291937579958322),(1264,544757697290793403921059741836),(1269,972895731106177177),(1270,139103053611165),(1272,70427898814747242860322966),(1278,132506990485680),(1279,4169256924873861890073),(1280,914291202865094670),(1285,67078129041473),(1288,1134993977985957921),(1295,1058460275534569670),(1298,968387729405624455),(1301,534854176828936409132123234440),(1304,9298244509316899528908),(1305,132506789249228),(1306,14564384972),(1307,14564294809),(1308,14832836817),(1311,127557845917849),(1314,129207784546474),(1318,122407096840658888262115334),(1320,1135020365459718225),(1322,1139543210634641553),(1323,118760611709065),(1326,9297807567234043133999),(1327,15704383542),(1328,562999986166915103),(1331,1085497818096500936),(1334,977398780843909322),(1339,1581102),(1341,869298643206905910),(1343,139102986313901),(1347,132505379643537),(1348,974935),(1351,86871888756769),(1358,563014832191553595),(1362,7342335626572483805222),(1367,105563720646689),(1372,128656685785135),(1373,837768498281513018),(1374,138549069201438),(1375,810742502202261534),(1378,13825335386),(1380,121510397894802),(1382,950310105017442335),(1386,435806883542358030672054009992),(1387,531472589483352086),(1390,116010960453811),(1393,1085496717980590253),(1397,914332989542064274),(1400,35737886392352),(1401,139104060137653),(1402,1135009371282956318),(1405,35738154893344),(1406,7121294485151041167390),(1408,626464157735231702525732356240),(1410,86869404999710),(1411,10604175390),(1412,294663884419202946561789394975),(1414,508963937866612783),(1415,7527100332376132321416),(1417,7527086821577518686344),(1419,134703866249397),(1421,119311374590104),(1426,869293696008462448),(1428,1058463574068936843),(1430,711653963477475462),(1431,128103306305670),(1432,124806650757288),(1434,76171182126824894981734459),(1435,563012083009675324),(1436,4612194984015327404061),(1437,13825400910),(1443,810742502202212376),(1444,1053941280395296874),(1447,113254932537383),(1450,4058499894839288782865),(1452,15704383535),(1455,128655343706227),(1459,517946396499173398),(1464,1531950),(1465,98967590600806),(1480,8855301948225745174700),(1481,4868293345967603203088656224075916),(1484,409860004838105105),(1485,85214298890262),(1486,8744693534779314937998),(1492,16107102320),(1495,562985691509096480),(1496,72845455256526777952116878),(1497,1139539912234213546),(1498,1085496716705767594),(1507,537328847096122237376208683148),(1510,35738154827808),(1513,68725382758432),(1518,13825335343),(1523,132505044066449),(1527,1085496717980688557),(1528,134154915586201),(1533,463901001410535438),(1536,968386083493970101),(1537,131955220668463),(1544,58034268904477848517402656),(1546,1080992018103337110),(1547,535987736466440234),(1549,35737886392351),(1550,4095469949128779497487),(1554,102265185853575),(1555,72845418363038630533013646),(1558,66498483964537087903039633),(1560,55617266144289887205113992),(1564,508942496047685664),(1569,131957099815024),(1570,138554572234864),(1573,1753207),(1574,810742502202245148),(1575,1080962878159519856),(1576,4482848325663525781442146834940040),(1577,70728027219221609805037674),(1583,105563720744993),(1584,98967926169768),(1587,974963),(1588,837755296490463263),(1591,102265185591326),(1594,138554170097787),(1595,71334740848004539675189385),(1599,4239479217460481894408915371786376),(1600,1135035759562022942),(1601,138548129783824),(1604,9335151497266473664664),(1610,10201522200),(1612,12483256374),(1613,86871888822305),(1615,78617161973782),(1619,465519862336850895076083253388),(1620,869295894763380881),(1622,869298643206905946),(1625,76473450479738993033724076),(1627,7932964730244871307328),(1628,1135009369000501275),(1633,1058470170803527819),(1642,102264246067216),(1648,138554169589871),(1649,138552290541679),(1650,128655343607866),(1651,15704383578),(1652,12483256422),(1654,131953878491194),(1656,105563720712225),(1657,4219216619733198953004432920502408),(1659,864793393237540897),(1665,1058460275534078091),(1667,837749804301860987),(1668,55616380669045303061651592),(1669,626446022704158281875865084041),(1670,65289853522512868277403784),(1671,56825306493165181198278796),(1672,105565599522880),(1673,927847086958428193),(1674,105563720302625),(1675,7084261373319203307553),(1676,864793393640726561),(1679,128655746261056),(1681,76473450479738993235148974),(1682,113262180819002),(1683,128653464559646),(1687,1085496716705276043),(1689,71335294236807155986841738),(1692,4243016880121228550169),(1693,7637672709877644050571),(1698,131952066560058),(1700,534854175943384603354314457224),(1701,3947959048583220944910),(1703,105561102745655),(1704,12885876800),(1707,105563720204321),(1709,1053947876525031457),(1714,1053947876122378273),(1721,16913244361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c1b088090295 0x442c08185072e 0xcd40028003188a 0x6ac42f40af815e) (w 0x2ecc3de879f0cca 0x16041af83990b56 0xd6438b86f3066a 0x1e7c07586648297)) (q (w 0xe644b6831b1766 0xd6438b86f306be 0x1cc2f740eb8536 0x2a941fb83ef08b2) (w 0x12f4266896d0636 0x330c3a88bb306be 0xabc07581d5077a 0x31142f185e50296))) (q (q (w 0x3ae62181790042 0x3ac008857d1889 0x3ac05783130042 0x1ce2057cc430042) (w 0x65434e40eb8c66 0x219438b414b8d02 0x6160cf826082f3 0x6ae34e873d1365)) (q (w 0x34e2130c53b16e1 0x1ec0c642a785d6 0x11d42d641b7836e 0xd8c3b7431b8b22) (w 0x28c06f86f2866b 0x35143a285bd066a 0x16444358706866b 0x1a7439e817e86e3)))) (q (q (q (w 0x17640148c4e82ff 0x131a1b9c2ff0262 0x6cc62782ad080e 0xdd4144877c86eb) (w 0xdcc51b8057080a 0x3541ad896d02fe 0x191c34082ff1952 0x6740ca87170cca)) (q (w 0x3ac0c7819f0332 0x1a74379873901e6 0x2bc46d40eb866a 0x11d407b845a815f) (w 0x3ac21181870cca 0x3ae19a869d0de6 0x822069c42301a5 0x32c15e417f8196))) (q (q (w 0x8260658a4c830f 0x1a20e4c0cb0391 0x32c49540698196 0x2f606580bc857b) (w 0xe0a1b9c0cb08cd 0x2ea40bd40cb8196 0xdd65d480a882f7 0x1c5a057c0af02f5)) (q (w 0x20430c417b830a 0x6161af81d08103 0x19a00ec0090039 0x164409140679356) (w 0x20d447f812a83a3 0xfc21bdc431086e 0x22a1bec8991472 0x67457a437f8792))))) (q (q (q (q (w 0x84c61843818f0a 0x2ac14482830d8a 0x192c38d802500ae 0x63c508819d033e) (w 0x1f7c1f5838b0d42 0xe0e0f986690c4a 0xe46211847508b5 0xe0e0f986690706)) (q (w 0xe460f983910cd1 0x1f7c1d4c4750035 0x7cc33483830722 0x4ac16785da83e7) (w 0x11d417f845b0b46 0x67c0cc871b0cd2 0x6660f986a1031e 0x183a0f9c0210c5d))) (q (q (w 0xb3e201851110fe 0x197a1c1c4c91619 0x18621c8c66912b2 0x4ac09780d5004a) (w 0x3a41b843b98372 0x20ac38343c385d6 0xee432343d58cf2 0xaf423a803100c2)) (q (w 0x18cc4c7803501c6 0xba430086bf02fa 0x19e435f874d05c6 0xc8c19083c30cca) (w 0x1c1c1ea83670ab6 0xba61b986bc857b 0xc862e485f51829 0xc8e051853b14ed)))) (q (q (q (w 0xd9e08683630ed1 0x25b429c810d02bd 0x6bc389836706ba 0xd9e1b3896d0a72) (w 0xdce358852d0c31 0xee61ad835d017d 0x14e41dc819d0c85 0x2aba1dcc35b12da)) (q (w 0x14e432143c386c6 0xf0e1dc83c312da 0x1c4c1b1853912d9 0xee455783c30362) (w 0xf5607a82408787 0xf9e350819f0e35 0xfa602a834f02e5 0xdba1f7c301161d))) (q (q (w 0x20741c5436f9662 0x1ac207ac0f501aa 0x14dc0f943f1837e 0x1c440a086f883e7) (w 0x3f401282c687ef 0x1016634868c858f 0xbca204c3670145 0x37c05142f388da)) (q (w 0xab4203843e8823 0x3c420881a4855b 0xd741b3808b06b2 0x10462c88058834b) (w 0x105e179801113c1 0x1552064c0c90115 0x144c261842501c2 0x74433180c90cca)))))) (q (q (q (q (q (w 0xd64141896d0cae 0x386010808b0522 0x2d1c17b83430449 0xbf41bc42918b8a) (w 0x32432b42fd8512 0x19941ad896d06b2 0x193c31880e10522 0x89423884e481c3)) (q (w 0xbdc1a185dd0bb2 0x69464d80e103c6 0x195c24f8668844b 0xbf41ac831f0696) (w 0x197c0c78225168e 0x326c070864f0c62 0x16fc2094225834a 0x16ac05880b500be))) (q (q (w 0x50417984170f1a 0x1541418ca90cae 0x8940f28359068e 0x18c432f818f01c2) (w 0x3860d2864f1936 0x22a0d2c0c914ed 0x21ec05142258822 0x3861ae80e08523)) (q (w 0x28a208c3c90021 0x35cc009441386e6 0x4e20b89e10f1a 0x76a20bc2db0145) (w 0x4ba213c0fd003a 0xbec398842708ea 0x10a60c780e10052 0x2cc02b87b50715)))) (q (q (q (w 0x36c09081150156 0x32090c379029a 0x23a1f4c0d507d2 0x15c026838b0726) (w 0x6c35b845f02de 0x48406d8125022a 0xde417a83e9029a 0x1b1208ac34b06b6)) (q (w 0xde40b782f500aa 0xd0c1a386c4824b 0xfc07b819887d3 0x304090442b8d6e) (w 0xbd4362842b00aa 0x4541f48379024a 0x4560c780e10852 0x1b3c060803f0241))) (q (q (w 0xbd44b9805502de 0x4542458cad06f2 0x1224214818f01c2 0x63c36b80e0807f) (w 0x50425a8482822b 0x32b431a83e91576 0xd0c1a38afd0366 0xfc08a831f0696)) (q (w 0xfe1ac84290116 0x4aa08ac0fd1259 0x36407b812188ea 0x77c00e8120824b) (w 0xbd406c8115024a 0x122c56684be822b 0x17c44738b310d8a 0x2c9455f89730192))))) (q (q (q (q (w 0x3841ac81151576 0x25b41418429031e 0x2afa01fc03f04fa 0x116a08acc4d032a) (w 0x1b5a092cd491a1a 0xcb408a818f0506 0x2fa0d9c03f01c2 0x2bd407c80bf86b6)) (q (w 0x6cc04583490666 0xfa623a85f48697 0x4c42c080d70c69 0xfa41aa40d79456) (w 0xfc55f83590263 0xfa6070834b0366 0x101434e852f05cd 0x164401f83590f96))) (q (q (w 0x32ca214c08b07d2 0x1a6c214842b8986 0x1f2c1f485910af6 0xd641aa840506b6) (w 0x6cc01f808b0696 0xd6404a83548697 0x25601f81b30696 0x10ac29e81d107c1)) (q (w 0xd644b683550566 0xfc045809506b6 0xc8c33b40958366 0x16441a58425032a) (w 0xfc11f82830116 0x7460d980950042 0x65420281a50d01 0x254199834b007e)))) (q (q (q (w 0x2a7204ac1d10366 0x22c1ad82110ede 0xd2450881950d02 0x4c408a4195880a) (w 0x6cc01f80e1032a 0x4c61ac80950696 0x1584237841d1229 0x8fc21289fd0aaa)) (q (w 0x4c414780950366 0x1dec06b419581c2 0xd5401482fb14aa 0xa3c1ac8195022a) (w 0x63c0d980950262 0x1faa04ac03f01c2 0xa3c06bc379059a 0x38404a82f5031e))) (q (q (w 0xbd40c780d6822b 0x1faa06bc0e1012a 0x4c6070809505ea 0x52c09880c9080d) (w 0x35c13e896d022a 0xd6404a803f080a 0x67435d8638807f 0x25435d868c812b)) (q (w 0x1dc58040958116 0xd641dc80950702 0x3640f281e3052a 0xfc547834306f2) (w 0xd6c0c780e105ea 0x84c013800680ef 0x74134402781fa 0xfc54780e101ee))))))) (q (q (q (q (q (q (w 0x3261ac8c24812b 0x28a06bc2fb0241 0xe9422f41158786 0x35c016412188e6) (w 0xfc070818f0242 0xbfc093402d812a 0x38404a818f005a 0x8e40648168805b)) (q (w 0x63c03b8027068e 0x384016803f151e 0xb401383470dae 0xfc54780e1031e) (w 0x2c134402780ee 0x109c4f8402d800e 0x25623a8a3f05fe 0x4bc22f8017101d))) (q (q (w 0x32400e803a8193 0xbfc51f8095005a 0x35403b818f08ea 0xfc54780e1004e) (w 0x6fc31e401d86ba 0x17842304027803a 0x84402e402d88be 0x80431e853b0116)) (q (w 0x6c4321403b803a 0xec4b6403f8e26 0xea4512836106c6 0x11ac114403b8202) (w 0x574055822b14fe 0x20d440681570716 0xb1c3d2812f024a 0x634002801d13d6)))) (q (q (q (w 0xd8c01d802507d6 0x22c1b08211144a 0x1de0c781010752 0x25b45ee80f90115) (w 0x2cc1e980aa812b 0xf3c69981088193 0x35e002800307a2 0x35c05680571361)) (q (w 0x1dec11580c9012a 0x6341b0836300ee 0xea4512803b004a 0x28d201dc18f0202) (w 0x1ecc05140778872 0x22c108803b003a 0x1d45128bdd06c2 0x25ec1b1896d0202))) (q (q (w 0x20e201dc01d0076 0x1541c58007072e 0x63c45d409580ae 0x33c401d801d155e) (w 0x33c2070c03b003a 0x252084c03b003a 0xb1c097812901b6 0x42407e8aaf004a)) (q (w 0xec00e818f01c2 0x11d401d801d18be 0x25601d801d19e2 0x38601d801d155d) (w 0x74070802519e1 0x140c6ad40e18076 0xc2eb8199110e 0x98c1e8822b07f2))))) (q (q (q (q (w 0x7e4003823718c2 0xe2c06482c7025e 0x15840bc801b07d6 0x38407e812901b6) (w 0x2abc04a8c5f19e2 0x14401d818f003a 0x141f589530716 0x3f409480db0f1a)) (q (w 0x317c67880e1031e 0x25400e803b155e 0x7401d8cf108ea 0x5bc06c812c800f) (w 0x6fa00dc04d0b1e 0xc6c051403b8b22 0x74135811080a3 0x106a04ac151019e))) (q (q (w 0x22c2f6853b00a2 0x25b40038095036e 0x44407d81a706c6 0x14e40b84051803a) (w 0x25600e836312da 0xf6c5ce86bb1725 0x386056802b0716 0x251c33f8b370d09)) (q (w 0x152423c8b350352 0x15841c583d10a06 0x189416c80e10f6a 0x8f432680950792) (w 0xe4023808b06c6 0x144037818d008a 0x7408880fb034e 0x16441e54039831e)))) (q (q (q (w 0x32da022c389070e 0x11e00e80fb0db6 0x16444f5841f07e1 0xd8c312846f12da) (w 0x146023808b000e 0x1abc120841f10f1 0x7402380510db6 0xcda028c039000e)) (q (w 0x11607d80450812 0x22c00e8051035a 0x7402240518072 0x8544b640458116) (w 0xd8c30a8211012b 0x114070c1ad0482 0x22c003805100f6 0x1c07040458072))) (q (q (w 0x10f2028c07b0116 0x144023878d009e 0x2c40fd802e80a3 0x5141b5402f815a) (w 0x35cc1e7802e81c3 0x38400880a1092e 0x3ec023806f009a 0x1042023c007031e)) (q (w 0x38600e833706ce 0x145428d82591ac9 0xa7c1ed823f06a6 0xb2c0628461071a) (w 0x624070816f02d6 0xbc1b386af0e1a 0x63c3f183370db6 0x6b40458007003a)))))) (q (q (q (q (q (w 0xe140228051008e 0x1a22070c03900ae 0x20ac2f840fd8286 0x5cc099831f06a6) (w 0x74045818f02d6 0x117a084c0070d56 0xe1400384750736 0x1644359411180a2)) (q (w 0x11c08880e08243 0x38601c804500a2 0x63c35580fd19ed 0x1dac090896c8223) (w 0x104c0c780c106c6 0x14404580070b22 0x5642eb4121835a 0x83402f87df031a))) (q (q (w 0xd8c4b682671a96 0xdcc28081091692 0x77c0ee81db0c32 0x1abc0eb81d30d62) (w 0x22c003801d031e 0x2cdc38d4109835a 0x1b6c0618d650466 0x5ac18f876b0fc6)) (q (w 0x3f419a842306c6 0x48408481430182 0xf1c2b083d10222 0x63c02b80e1079e) (w 0x11c0d68007003a 0x30601c804500a2 0x5ac04985570c4d 0x25b421180c50b22)))) (q (q (q (w 0xd8c44a87b50f6e 0x63c12081430716 0xec35840938116 0x14ec07c403b800e) (w 0x24c358836312da 0x6b4028808b000e 0xe40228051008e 0x342c39d40938182)) (q (w 0xd8c4b6803b0286 0x24c00884970142 0x14402381ad0182 0x11401c808b031e) (w 0x1160a28d3a8077 0x25b400e8bfb007d 0x244c40780f4808f 0x98c44188550aae))) (q (q (w 0x6343dd805f008e 0x11404583450286 0x1c0c7836312da 0x11e00e897b01f6) (w 0xd8c4b6853b06fd 0x7402380110c7a 0x25b41088026808f 0x9e01d808b06c6)) (q (w 0x116c1c9837b0715 0x3ec003818f0d4a 0x155444140518ef6 0x1a541f9409384c6) (w 0xf641e9803f0126 0x1441a280fd079a 0xd8c022896d0116 0x25ec07d8047004e))))) (q (q (q (q (w 0x740c780390076 0xd340054027800e 0x11d46784039869e 0x11d4309403b803a) (w 0x344c29b8d14808b 0x844051801d004e 0x165403c40478116 0x1e6256817880a3)) (q (w 0x746788d1500a2 0x24e2a2843e80a3 0x102c02840a1883a 0x11c013801d155e) (w 0x14603e896c808f 0x116a03ec18512d9 0x124c6ad40c18846 0x344c0f98d148187))) (q (q (w 0x38607b81a0818b 0x9d402f8bfb12d9 0x44c05a80ad04c6 0x5e207ac04d01b2) (w 0x309c1f388b10346 0xa4015800b13da 0x1cc68189691ab6 0x2abc62f8cf1031e)) (q (w 0x3dc06040738912 0x1240398d170183 0x33c423a80070022 0xbe400640fd803a) (w 0x3543dd812b150e 0x1faa084c47501ee 0x13c518858905f2 0x42468b8d0300e6)))) (q (q (q (w 0x11144f685b117ce 0x11d45578c5f000e 0x3f400e818f19e2 0x344c29b8224809f) (w 0x7468a80fd009e 0x1ce00e80c4809f 0x116c1c580cf1859 0x31607b80d50f76)) (q (w 0x31468b8d030185 0x1c2c68073088a 0x11d468a8aaf18be 0x740c7804f19e2) (w 0xe2a039c027008e 0x2bac11d80db18ee 0x4b400d800b02e6 0x25a405880290056))) (q (q (w 0x63c68b84e1009a 0xae5578c5f19e2 0x30e07b81cf0189 0x163c09686b70161) (w 0x22a062c04d029a 0x6a067c18f01ea 0xe9405a80ad0d6e 0x314067845f0736)) (q (w 0x30c68b802b009a 0x13c03986130092 0x34545578c5f000e 0x63c0238cf108ea) (w 0x4ba00dc01d004e 0x9e01480b503f2 0xae00d801d0f65 0x11e03d87790879)))))))) (q (q (q (q (q (q (q (w 0x341c0d6867b0479 0x6a4100804701c2 0x7431282db1a22 0xac07d801b000e) (w 0x6c68c801b0042 0x440b7401b803a 0x63c0a482e5009a 0x354069402b8036)) (q (w 0x1c68b84b3028e 0x7462f8cf10036 0x2b40ae8442808f 0x9a027caaf031e) (w 0x149c68a856101ea 0x1dec02780430a06 0x82c045804d031e 0xa41a082e50022))) (q (q (w 0xac19e83390016 0x317c1af8aaf19e2 0x6c0238223003a 0x34543d080b4804f) (w 0x12c1e8805f009f 0x25b401383bb0a06 0x88c026818f06be 0x2c01481490116)) (q (w 0x11c015833d0672 0x2abc678801b18be 0x34bc4654027803a 0x5a4008833d077a) (w 0x9c06d81050416 0x524678818f0446 0x317c023804d0036 0x13a013c01d155e)))) (q (q (q (w 0x1c44b6808b031e 0xce4005802900be 0x138400886cb067a 0x52400480070096) (w 0x6c62f8047009a 0xae00e8aaf19e2 0x355c01583f90b65 0x344c02f80271ab6)) (q (w 0x24003804b09c2 0x2abc023804d0292 0xae00e8c5f0036 0x12e06c833902d1) (w 0xd044ba884307cd 0x180c365806d063e 0x36c3c68d130022 0xa340fc817b18fe))) (q (q (w 0xa441680ad04c6 0x874020896d0016 0x9c6ad82070432 0x524557804d0096) (w 0x746788c5f008e 0x31fa020c18f0036 0xefc0fc878d01b6 0x13e01480ad0156)) (q (w 0x4406d888b0079 0xcf40b78169022e 0xac021804f0016 0x134013804b0082) (w 0x6c0c780470292 0x745578c5f19e2 0xae15a831c804f 0x27c68b81490432))))) (q (q (q (q (w 0x63c0f28055067a 0x317c678801b000e 0x106013801d155e 0x63c00d804b0055) (w 0x104469800a8057 0x10e0138389095e 0x33c4014818f07dd 0xe4c01e4047955e)) (q (w 0x344c13080a2807b 0x11c06d838b007a 0xec04585910086 0x2abc01583410042) (w 0x12c0058009004e 0x746788c5f0292 0x2e020818f0036 0x179c29a837f004d))) (q (q (w 0x874111896d1ab6 0x9c00e801b0016 0x1cc40fc8c508017 0x12c0b5800d0052) (w 0x345c0a380f701aa 0x6c003818f0016 0x745578c5f19e2 0xaa40c5400b8082)) (q (w 0xa04014838b001a 0x1cec0a380f701aa 0x13402b8d170ef6 0x317c55780410016) (w 0x1c00e818f19e2 0x1e00d83610036 0x1aac68380df003d 0xd8c4b683610d52)))) (q (q (q (w 0x14e41b0811c8017 0x28a006c36312da 0xf8c4b6401b9a22 0x2c0808075144a) (w 0xd840068ce906c6 0x7628a8548801b 0x319c2318a3500a6 0x2b40fe87b8803f)) (q (w 0x122c02b80c902c2 0x5c1cb86f70796 0xd74371845f0c26 0x6d40808a250022) (w 0xda437b402780ea 0x1bc426083b5029e 0x2cec0088027003e 0xd8406f848118ce))) (q (q (w 0x4040c68133144a 0x2c0068075036a 0x252408c8706801b 0x117c23186bd0e16) (w 0x35c04a401f800e 0x15c11580c9015a 0x6d4374841d0716 0xe5c00b870300ea)) (q (w 0x9c0f78576804f 0x1c04008801f071a 0x1bf4374870303da 0x1d40808a2517ba) (w 0xf0200fc96d0dc2 0x5c243887d0456 0x3400f802d0986 0x2c03a8101144a)))))) (q (q (q (q (q (w 0x2e1b18361036a 0x25b40d08bdd00b1 0xd8c07f824100f6 0x319c211400d8016) (w 0x90403d800d10f2 0xba005c00b01fe 0x295c22c400d82ca 0xa342a7861a802f)) (q (w 0x3400b80ab003f 0x1bc02681ad01f6 0xdb200bc1b50006 0xe7a013c1b51472) (w 0x4b411b80391722 0x240da854b194e 0x6b407d804d028a 0xac52b80aa8057))) (q (q (w 0x340138459002e 0xd8c1ae8361036a 0x3ec026806f0006 0x186a006c00b035a) (w 0x5e59785a703fe 0x6d400b802b0155 0xc1b1835d06c2 0x115407d804d00de)) (q (w 0x9e00581ad001a 0x5c055801f0159 0x6d40068455004e 0x134037800306ba) (w 0xe00581ad01f6 0x1e341c585650021 0x7d40b3400b879e 0x1c1c7836312da)))) (q (q (q (w 0x31fa00bcd5b001b 0x7e06a8d09018e 0x6600c87e70215 0x158439484a30ead) (w 0x6409380db0f1a 0xe3c05580b5003e 0xa24014800703ea 0xd1c1a18b4905f6)) (q (w 0xfba00fc18f002e 0xa400f816300ae 0x63c1a183471692 0xa3c36e401f802e) (w 0x2d2417a837904fa 0x7d41c7818f00aa 0x5c00f832d000e 0x6600c8bc6804f))) (q (q (w 0x49c012809906f9 0x42a00cc7970032 0x32a408f812b18a6 0x6425187288053) (w 0x343c0b980291472 0x2d2414780d90eae 0xe3c0c78ca906f2 0x7c196800703ea)) (q (w 0x5c17f8027002e 0xb4433784068033 0x32a40958b4908c6 0x1a6c3a180f305fe) (w 0x343c0a180cd018e 0xcb4013801901aa 0x1c262818f003e 0x198a00bc0170de2))))) (q (q (q (q (w 0x7d41c780170812 0x7d41c78115000e 0x341f04017800e 0xd6c04a400d802e) (w 0x5e16d874f0882 0x1d0c1ac86090e09 0x1bc400b8737001a 0x1c0200bc35d0d36)) (q (w 0x21d42fe40198cde 0xbac60e8154803f 0xa61db8102804f 0x1c2a015c53f1799) (w 0xb63a486f70c12 0xbe379852b0ddd 0x28a01cc2770aa9 0xf5c392403b9036))) (q (q (w 0x106273899e807b 0x1b9a021c0850101 0x1734051404787ca 0x1e343fb838a8097) (w 0xfcc3ec83f4809b 0x14e193849e809f 0x17aa02cc49f0dd5 0x1c6312806f8ef6)) (q (w 0x18dc37387d311ed 0x116008804480e7 0x1d607186df10ad 0x155c28884dd0795) (w 0x28d430940818aaa 0x99c1c14085803a 0x26607882c8812b 0x3c404fc6e90145)))) (q (q (q (w 0x30e24080a28157 0x2142b680530a49 0x2ac07883a10022 0x31607880990186) (w 0x110459d86830a49 0x1304008814f0ada 0x30c07883a10156 0x2ae07880c50132)) (q (w 0x85a061c8dd0715 0x348c42e8cb30462 0x31e23888dc818b 0xbfc53d81bb0e11) (w 0x3362a288728193 0x5a006c6b50019 0x21e04380cf8b76 0x246c02a85730025))) (q (q (w 0x1c2406482f70a8e 0x18dc18f81bd05fa 0xd441387930a0a 0x1bdc14b848b0a16) (w 0x5c06787a30982 0x1f4c375896d010e 0x108c15840138de6 0xe9c62583950ade)) (q (w 0x1e8c260801304a6 0x33c3d180f9010e 0x1c62581228027 0x5c067896d0026) (w 0x1c1d0401386b6 0x21e63382e680ab 0x132064c76f01f1 0xd6c06440cf8ef2))))))) (q (q (q (q (q (q (w 0x21e3b780868193 0x1bac0ba89270955 0x18dc02f80ce81a7 0xbcc06981c302fa) (w 0xd6c043896d0fa6 0x1dbc1d080c90026 0x20cc12b408786b6 0x11f467440c982ee)) (q (w 0x16f418383090192 0x34e24d87248193 0x17c03180cf19a9 0x199c31280d302fa) (w 0x16dc07180f3006a 0x1dbc04380c90b7a 0x263c009835b12da 0xd6c3b7896d0192))) (q (q (w 0x4e0438c99010e 0x1c625835b0151 0x3e2009c0f10026 0x2a63e980878d6a) (w 0x3264b68b990c6d 0x249c205881907e5 0x1bdc06484ab00be 0x21c05489ab0dd6)) (q (w 0x5d400b835b12da 0x14e43bf40178026 0x844051896d010f 0x122c3bd865c8153) (w 0x26143a086610eaa 0xd407c8bdd0a72 0x25b407180f301d2 0x2a400984c3018a)))) (q (q (q (w 0x2a44c7801706b6 0x1c418b40c586b6 0xd407c8bdd059e 0x25b407180f301d2) (w 0x263c1ad80a880e3 0x5c062835b00e2 0x14e416440718026 0x3164b686ef0153)) (q (w 0x20442a856100e5 0x1c4062837705e6 0xe8400b801306b6 0x25b403886ef0a72) (w 0x1374533401786b6 0x21c02a801680e3 0xe72039c35b12da 0xfd405983a3004a))) (q (q (w 0x190c147840b114e 0x327c003818f02be 0x1cc02a8bdd0a72 0x5d40ce835b12da) (w 0x1c26280f30026 0x4e07880170116 0xb8416f82bb0179 0x5e01981ed00d6)) (q (w 0x29da019c013013d 0x4c38180330a72 0x1dec046806e8027 0x4a019c38b0726) (w 0x1e8c07c401381e2 0x4c1ae8c6e80ab 0x28c00980be80df 0x148c1ae806f0422))))) (q (q (q (q (w 0x122c27840138026 0x1ce44086ea80df 0x2062b78add0729 0xd92043c0f101f1) (w 0x9143b7408d848a 0x23e122808e813f 0x207a059c2451001 0x2b8c4b640bd848a)) (q (w 0x3161228b92817f 0x25b2064c25b12d9 0x9141ba40d38442 0xe601c896c81ab) (w 0x25b2006c2450019 0x1c26240438086 0x36603f8b2881af 0x4c3ac80130035))) (q (q (w 0x84411a401b8422 0x37e009827881b7 0x38600983f70c65 0x3d62d080490be5) (w 0x28d40f584450715 0x21207bc4c31202 0x3cc2a940f98022 0xdc207dc0f70046)) (q (w 0x3cc07d852b057a 0x3de3b380f70046 0x14ac32182b9019d 0x3c3da40cf832e) (w 0x3b41e7800b082a 0x33c0758043009e 0xbcc2e684890282 0x3dc3b38ced010a)))) (q (q (q (w 0x10e079859c8017 0x33e43883cf0039 0x73400580430045 0x3452005c01b010e) (w 0x4c005804380f2 0x72005c21101e2 0x1e607a8a37092a 0x1a3a005c2430015)) (q (w 0x2a070c01301c2 0x2e10880f1046a 0x1c2a075c1ed056d 0x1c0c078800b0326) (w 0x1d5207ac7070422 0x4c3ac800b175e 0x14ac3e1875e81ef 0x1d6407a800b01ee))) (q (q (w 0x3de04381cd0026 0x844025848b0055 0x1d840098759064e 0x1d640e680f7057a) (w 0x2c0788013010e 0x3c406d824301ea 0x35c22e8d568057 0x84400980428097)) (q (w 0x8d4121802b01e2 0x1732015c0f10422 0x7343b28327093e 0x2c07a801b010e) (w 0x84411a82430056 0x2404206400b81e2 0xb140b4401b87ba 0x1eec0e2805b0b46)))))) (q (q (q (q (q (w 0x1aac03e858901ba 0x2fc069838b1576 0x292015c013130a 0x28d41e588550066) (w 0x1e7a021c01305e6 0x1eec355805b8732 0xa94596802a814b 0x2dc355841f08b6)) (q (w 0x3a42ff83f904be 0x28d41c580a50cae 0x1a34385898501a6 0x21c38185390e02) (w 0x1552015c00b0036 0x144420183b70192 0x6c063802a814b 0x2582015c00b0986))) (q (q (w 0x237425c83f90bf6 0x1c0400c848b08c6 0x1a34015802301e6 0x2c261801b0e16) (w 0x1eec02d87de8033 0xac12886688057 0xae009871b0d42 0x141c1d98a610c15)) (q (w 0x1eec02d81d30d72 0x1cb415383908193 0x1c8c34740db8542 0x31c1c580c901b6) (w 0x31c1c5802b0036 0x6c07882110026 0x2c05280190542 0x18ca015c4c301a6)))) (q (q (q (w 0x54a064c6a11972 0x162442c40db9266 0x197c51b85a30b4e 0x182432f8a370186) (w 0x3cc1538b6705c6 0x37610381528187 0x25d434b841901b5 0x304419380bf0186)) (q (w 0x29401580230192 0x130c00d80f10026 0xae00c82a10016 0xac29c801f0e25) (w 0x21c10880130032 0x90c00584c30036 0xc2c12489928033 0x1c4c3aa82a1064e))) (q (q (w 0x6c00c85390e06 0x2c07880130986 0x28cc2d34019810e 0x1a8200dca37019a) (w 0xe200fc023005a 0xc0455d85130cda 0x2c51b80490036 0xac37f86bc8057)) (q (w 0x6a015c7010916 0xa2c32f402d8ace 0x1c4434b8327005a 0x10c07080228073) (w 0x193a05fc00b059e 0xb44da87750c2e 0x10c1218023017e 0xac01c800b059e))))) (q (q (q (q (w 0x10340098243003e 0x64167804307ba 0xa8c35e401f8016 0x1c0c3898741005a) (w 0x103400f821f0a72 0x21c00c82cf0086 0x661ee800b0026 0x7e03e8243155d)) (q (w 0x4c68a85390095 0x18540128b128057 0x21c461383d516e6 0x1ec38981710652) (w 0x14e41b3840b17ce 0x3640c780870786 0x4c005801f0056 0x7a015c019000e))) (q (q (w 0x1ec5d84039899e 0x63c01f81710816 0xfc29c80ea807f 0x7dc2cf84bd09b2) (w 0x144c460838b0a8a 0x28dc18082f90b8e 0x7c06b80070036 0xcdc0d78038800f)) (q (w 0xac167808d000e 0x8440098019003e 0x2aa003c00b01e2 0x4c37c868d1a4a) (w 0x2b144ac8ce28033 0xa8406f80a3100a 0xa6407882110032 0x90c003800b0986)))) (q (q (q (w 0x46c3cc80228033 0x7c0298ce2803f 0x26546928805158a 0x90c0038013010e) (w 0x1c1f1800b0032 0x155a003c0f10422 0x2e2b0816d00e2 0x1c3a00cca3717e1)) (q (w 0xa42fc401f8fda 0x14bc440402983ee 0x2d7c2c886d28057 0xe3422f4039800e) (w 0xb0409a403f88c6 0x1c025c56f0102 0x4c04640398072 0xc7c3ae857080a7))) (q (q (w 0x130401c40719872 0x1c43494039800e 0x15203dc68f0d3a 0xe6003803918ea) (w 0xb0c21c80d10c19 0x15bc04082bf0582 0x8c23a866280ab 0xa845b387e501d2)) (q (w 0x15429b827f19ca 0x1c26080970a62 0x90c22740818072 0x2d640328081011b) (w 0x232040c039000e 0x11d40118743050a 0x15404082eb0cc6 0x14dc298827f08c6))))))))) (q (q (q (q (q (q (q (q (w 0x130468f8b59012e 0xe403280070026 0x1843d44081810e 0x264c117826d0396) (w 0x25640a0829d061e 0x31d43a5864519ce 0x33940408ce1064e 0x26bc03e80131a3e)) (q (w 0xe4003808716b2 0x1dfc245818080c3 0x31d4030853119ce 0x33940408ce1064e) (w 0x4c00380871a3e 0x1c5ac824280c3 0x21c0308d27010e 0x26bc03e83c3000e))) (q (q (w 0xe4003808716b2 0x129201cc68b000f 0x1b8c345802f18ce 0x90c07880070026) (w 0x1c017811c80c3 0x20631087da805f 0x3b4043c00f0641 0x2143e980811472)) (q (w 0x1304345802f1896 0xbe003806100aa 0x2bc417182930afd 0x14431b82710802) (w 0x4c3718061005e 0x162017c0070de6 0x1bdc193868b00c2 0x4c37186e1005e)))) (q (q (q (w 0x1c0458243000e 0x116c20f86a8805f 0x1bac3ba80e30b16 0x374187405184f6) (w 0x1bac3e984190916 0xc9c0788051006a 0x34c37186e10dee 0x9ec46e838b0986)) (q (w 0x29400383dd081a 0x1c345802f0026 0xb44da8774806b 0x1b8c01a80430dd6) (w 0x29420686f70dc2 0xbc009868b07ba 0x1b82016c243000e 0x1c37786f103e2))) (q (q (w 0x1bdc3e980b8806b 0x1f431b803500aa 0x1b8400986e3005e 0x1c52f84c10de2) (w 0xb6003809b005a 0x24a017c0c71801 0x22c01640358842 0x85434c402d800e)) (q (w 0x1bcc297809880a3 0x186016800700b3 0x472029c0530059 0x17ca03ec02d013e) (w 0x21451a84990b42 0x23627a8a6c8103 0x10e424a87bf06a1 0x21417980811766))))) (q (q (q (q (w 0x305a040c4f30026 0x2642049c6870996 0x82403482730176 0x2b24309406980d6) (w 0x75421d406b9282 0x1b44206409783ae 0x4c371409b87ba 0xb9413740a5800e)) (q (w 0xab205cc3bd00fe 0x40451240bb8846 0x2ec35440838106 0xbcc04280810172) (w 0x2060298083000e 0x99c04089930ded 0x1c37086f31896 0x18403e80a5005a))) (q (q (w 0xc4402586f680fb 0x4c37186e10de6 0x1304030802d000e 0x312c10a404b80fa) (w 0x14e404c40618dde 0xb403ec0070dde 0x20416780428103 0x1c078802d00c2)) (q (w 0x9ec26080548087 0x15600383dd04fe 0x28451888551109 0x28c63388770536) (w 0xc9c378853500fe 0x118c5e9407f8dee 0x1fc35482c90b5a 0x1bdc37885350106)))) (q (q (q (w 0x1b84021805500c2 0xb400380130dc6 0x22c025805301e2 0x11c055402d800e) (w 0x1c00986e30d16 0x164021c243005a 0x1c437b4047800e 0x1c37086e71326)) (q (w 0x2941338047005a 0x22c00386f30086 0xb40554043800e 0xb4003844a808f) (w 0xe405280470097 0x1f4023c2430073 0x156025811c80a7 0x10c08d800314b9))) (q (q (w 0x4c37180530072 0x11c003802d0dc2 0xc62580548007 0x253414d848e8007) (w 0xb4625811b0dee 0x1b8c19280530086 0x4ec025811d0026 0xc33886e10dd6)) (q (w 0x1ac1ca4003800e 0x4e1828002800f 0xa016c3590005 0xcec00140398556) (w 0x11e10d80028087 0xa025c4b30005 0xd040014053863a 0x1665b8800280ab)))))) (q (q (q (q (q (w 0xa030c3610005 0xc54001407d8626 0x206157800280ff 0xa041c33f0005) (w 0x15a40014099867a 0x2ae5798002814b 0xa05cc5750005 0x143400140bb8892)) (q (w 0x30e5f78002817f 0xa063c9c50005 0x2bc00140c9826e 0xe2d48002815f) (w 0x1a009c013002d 0x5e01082db0192 0x206a064c7671579 0x3460518017802e))) (q (q (w 0x22c2069c20309c9 0x8d402c40d98a8a 0x36a06ecc6701b7 0x29a06fcc670042) (w 0x198401180a78602 0x12dc33040e181e6 0x3b610a86ee81d7 0x190a078c21500b1)) (q (w 0x1b4031872717ce 0x55407480e081eb 0x1640788b7301ea 0x130c06f80c318ce) (w 0x59c633805900a2 0x1640768c6700b2 0x2a402c405198ce 0x2a40168d148153)))) (q (q (q (w 0x14601080510153 0x8a061c8dd162d 0x122c253402f805e 0x1d0420583f30766) (w 0x93c02f80630c86 0xfb433082f9005e 0x130c4c2875500b2 0xbe44d9802e81bf)) (q (w 0x37c12683fd0cc2 0x130c02c8bdd130a 0x28c389869900a2 0xbe01680dd18ce) (w 0x1fd42c4801901d5 0x130c5ee824b130a 0xbc051805904c6 0x1a6406e805118ce))) (q (q (w 0x28dc0618018805f 0xfb412381548033 0x291400c866101d2 0x130c02c802f040e) (w 0x1c4c34c80dd00a2 0x143c0554019805a 0x85406e80510032 0x1640768c6700b2)) (q (w 0x319c02c816718ce 0x6601080a90042 0x162010c065089d 0x13dc029402f8c46) (w 0xec4071803e80a3 0xfe1fd84b11292 0x26dc32c81c715ad 0x124459c40a9888e))))) (q (q (q (q (w 0x2d3c424865a8157 0x6603080188187 0x170c23d83ad15a9 0x10c04180bf0be6) (w 0x174a021c4f30c52 0xd4021805500a2 0x16404b804b011e 0x6427984a101f2)) (q (w 0x33cc01b80b4806b 0x170c2fa81ff1136 0x8cc03e8c890606 0xd4004806b0172) (w 0x2600c84f301f2 0xb744ef80710de5 0xb8c27b80530536 0x70402a8c890ba6))) (q (q (w 0x26d4250805909e6 0x312c67880230152 0x26004801901f2 0x33c403d831902a9) (w 0x2201ac01900b2 0xd402c807b1736 0x6407c89b519e2 0xb740f486548013)) (q (w 0x13cc64482e3128a 0x8c4da805900f6 0x8cc14d8c4b19e2 0x3e4119807d0032) (w 0x24002806b0032 0x14a002c01901f2 0xe405c84f70c0e 0x184c05f83030ba6)))) (q (q (q (w 0x1284279857f0bea 0x1458d89308013 0x1600c80f90012 0x1a3c371884f0e19) (w 0xbac37340358cb2 0x15e401a40378cb6 0xe60578cf100b2 0x1b8c3898595003d)) (q (w 0x199c1758648803f 0xe0a021c00310f6 0x28c16986ef1342 0x99c5ee806d0086) (w 0x10e01b8059015e 0x14632782eb0d15 0x1401c801f0086 0x33c401a401f99e2))) (q (q (w 0x10e07482908073 0x10c37b88810ccd 0x18da029c0590962 0x16413182650016) (w 0x9740748af10017 0x642588053192a 0x83a029c05917ba 0x196c3738b4f1676)) (q (w 0x2f7455e805900a6 0xbac148405380b2 0x156001866702b6 0x122c277810f02a9) (w 0x1542928c950902 0xdc028805900da 0x33c45ee801f00a6 0x7e02c80050072))))))) (q (q (q (q (q (q (w 0x282c57d85c1119d 0x2f74258865b0e5e 0x214c34c405380b2 0x14e02c80530d16) (w 0x14c01b800300a1 0x7c01189b51896 0x1402c8cf10072 0x33c401a8058800b)) (q (w 0x46c03880ae803f 0x105a01ac0590032 0x81405140379572 0x16400280368073) (w 0xdc01a8b3a806f 0x28a01ac01f19e2 0x16425880e903c2 0x14427680a280a3))) (q (q (w 0xed403a84b080a3 0x110429284810916 0x14602c80510bc6 0xd40288b3b0071) (w 0x33c402c80051572 0xe64da8002806b 0x312c01c80c30dcd 0x33c402c8035136a)) (q (w 0x3bc3504035803e 0x2c1401b40398d36 0x1a7201bc0350d16 0x1fa44ff80390042) (w 0xd4327868b006e 0x1640028cf1003e 0xf8c02c400580c2 0x114c50f8810803f)))) (q (q (q (w 0x3c21183211472 0x12a201ac019010a 0xd4119807d00ee 0x8a01ac0050032) (w 0x118c62589b5061a 0x15c444d808c806f 0x2401b823300fa 0xd400280190942)) (q (w 0x15c403f8bb48013 0x26c00c850f00ce 0x1c4a004c0050012 0x1bd201ac6e30ca6) (w 0x1144244848d018e 0x118c01a81e70902 0xe5400782db0642 0x16405e800509e6))) (q (q (w 0x6400484c1015e 0xe542298040801f 0x156442a81830232 0x3c26080378032) (w 0x1aa007c009000a 0x13042b783950102 0x33c400780190012 0x3e35680348013)) (q (w 0x11fc14840358012 0x28201cc09100b2 0x28d4026841d0952 0x17c32180418ef2) (w 0x1642ca83fd1186 0x102026c019192a 0x230c0aa863700be 0x2352028c01900b2))))) (q (q (q (q (w 0x6402c805f0082 0xe402680508083 0x10c01586f680a3 0xae028866700b2) (w 0x15e4029c10f0d79 0x199c0158525192a 0x2bc002800900a2 0xae02c809f006a)) (q (w 0xac58387530c45 0xae02c8009015e 0x1a2a028cc4501a9 0x99c01c864f10be) (w 0x16404f8c4b00a2 0x16404f803880a3 0x1564ff80588073 0x764245806902a9))) (q (q (w 0x2f3417882ef065e 0x1a9c02c826715e2 0x5fc04940678dda 0x3942bc82f105de) (w 0x1bb4377806701ce 0x3254240850b00aa 0x16401c84410a4a 0x165431140399036)) (q (w 0x206c01c868b0d32 0xd402880af0056 0xae0048059013e 0x16438985390069) (w 0x127405087f4806b 0x102c69782630096 0x6464183ed0322 0xa4402c88c30146)))) (q (q (q (w 0x2a1c5b940398086 0xe601c803a8087 0x2942af8a871235 0xe4048403b8032) (w 0x3254074804c8073 0x2942af8042809b 0x1a7c5f3804d0982 0x1642ca80e91186)) (q (w 0x552021c019192a 0x11b425440418082 0x2bc2026c41d0142 0x134005804100a6) (w 0x10c2408c950a4a 0xac01a80090072 0xea005c019000a 0x4174403b97ce))) (q (q (w 0x70c37686a7027e 0xf1401d869f1186 0x10c00584c11462 0xe42928c950902) (w 0xd4015800900b2 0x2af400c8005009a 0x1db402740018012 0x2745ac86ef0cc2)) (q (w 0x13442a80010a72 0xac00c800500b2 0xe1c27a80288003 0x17c3fa855507e6) (w 0x26cc5f3840b04c6 0x230c43d8c8307da 0x1b4400c80591416 0x312c0118a0b1036)))))) (q (q (q (q (q (w 0x14e401386608017 0x41a005c0590016 0x1640058027813a 0x1bda005cc4b136a) (w 0xa637786eb1096 0xd40008c4b0016 0x2400280590056 0x162000c06119e2)) (q (w 0x1638d871501de 0xf2000c02d0001 0x15c2004c01f0962 0x17d42f980bf0a2e) (w 0x2e00080190092 0x34a015c38701b1 0x6ac02c4035875e 0x16446c89b28073))) (q (q (w 0xe07980028083 0x2a1c2b082271235 0x16400986328087 0x1c9c12a80f30032) (w 0x1041338003169e 0x8c02c8c030072 0x114402040039896 0x1ec24483df0046)) (q (w 0x11d451b80cf003a 0x164250800b08c6 0x1c3a009c0010032 0xf400f401d9a9e) (w 0x2cea00fc059007e 0x27c00e801f1612 0x25200ec0af00b2 0x24449386ef1342)))) (q (q (q (w 0x27c057801d0dc6 0x24200ec0c900b2 0x32400e8c4b0006 0xe0098059013e) (w 0x17c03183ab1905 0x103c02c825500b2 0x1c3c13380a300b2 0xedc0578059013e)) (q (w 0x22200ec0010066 0x21044ad887f0e66 0x2f341fc87830a12 0x122c13384b90a32) (w 0x14942ca84810e26 0x11d402c809f003a 0x401983b7015e 0x19c439986a8803f))) (q (q (w 0xcc44ad887f0c6e 0x2f341fc84010a12 0x122c13384b90a32 0x7c29284810dc6) (w 0x4c02c809f003a 0x1f1c01a84d9015e 0x12405d836f0602 0x11d40158033076e)) (q (w 0x7600080030032 0x743a98b0709c5 0x16bc078401d8026 0x1c4c38d8711003f) (w 0x169c2a087e08057 0x1e3451b838b07ea 0xb8c64180cd0ef2 0x95460d8b5500be))))) (q (q (q (q (w 0x42078c4504ce 0x28c00c8059013e 0x41c0158059013e 0x4c001801d1896) (w 0x1c6a001c059013e 0x28e41764013803e 0x15c42a4800b017e 0xc28780190942)) (q (w 0x3e5ee800e8017 0x140c64183b311f5 0x25cc0238513150e 0x280200ec05900da) (w 0x144c543850314a2 0x742d786c5008e 0x1645ee803d00da 0x11d4024825d014e))) (q (q (w 0x2f7405180190002 0x7602c800b0006 0x7401180f30011 0x2c01480590016) (w 0x2a1c34f400980b2 0x16541328b73003b 0x124053805908d2 0x640008c4b08ea)) (q (w 0x10c037869e803f 0x11d412e8049003e 0x312c24085251676 0x6402c800f0012) (w 0x26001800b0002 0x1c4c3888d510025 0x16c1de86b8801f 0x11c2898bb50a06)))) (q (q (q (w 0x1f7a009c00112e6 0x2ed4281805b077a 0x16bc36280470a26 0x12405382d70026) (w 0x4e00c800108ea 0x17200fc2870849 0x282009c0030026 0x16c01983bd0096)) (q (w 0x11c2898bb50a06 0x4c29c8b73006b 0x16423a80a70092 0x4e00180190002) (w 0x7c64180f10c85 0xbe446185c70a26 0x1b44079801b0602 0x402c80130046))) (q (q (w 0x64001800f0012 0x2c02c80290016 0x6401a80008027 0x11d405380490d82) (w 0x6400480131896 0x2af2001c0030002 0x2c02c8003013a 0x6406080008007)) (q (w 0x400c80788013 0x1c3a005c00318be 0x165c02c8d150a72 0x2c00180d70116) (w 0x2c0138003033e 0x35c02c808b0b2e 0x21c02240038006 0xe54040800708ea)))))))) (q (q (q (q (q (w 0x2e00080190ade 0x222002cd510009 0x2b41188025022e 0x17c09980c50162) (w 0x1640048155131e 0xb5402b80010372 0x210c019878d063e 0x2ac2458b3b0cfa)) (q (w 0x5429284690b2a 0x99c01784410902 0x423a80af0abe 0x1400b80590032) (w 0x36a002c4c10016 0x130400b80051896 0x11d44a040058006 0x15bc1ca85f30102))) (q (q (w 0x64052800100ca 0x2d6426080d08027 0x7200ac00300b2 0x16433e81390336) (w 0x5f438c869e8037 0x4459d806d090a 0x1204000801900b2 0x148434f40118132)) (q (w 0x215430e8a8704c6 0x16545b9801b0022 0x3c00a84410902 0x16400080a70abe) (w 0x140098019014a 0xaa007c0030982 0x4c0078c4b1416 0x13045ac8017000a)))) (q (q (q (w 0x1322002c00300b2 0x136c0ec80ef00d2 0x210c28c832b065e 0x99c37b848b0a16) (w 0x1bb435386f30016 0x1bbc02c85350dd6 0x1c01b8044801f 0x400c856f0102)) (q (w 0x14d403940078006 0x4e37b86f100b2 0x1bac373801111e5 0x72426940119896) (w 0x25ac195813d09d6 0x10bc21685431322 0x136435e80cb030e 0x1544018838d07fe))) (q (q (w 0x147c35480b30bfe 0x215405b8637078a 0x8b4008803b0066 0x24053855f1236) (w 0x4c6258a8908ea 0x3c00386f70916 0x14d426086ef014a 0x1b8c378890d0dd6)) (q (w 0x43402c80050dda 0x600c80030002 0x1600184c10015 0x1a740028c810c45) (w 0x1a642ca800300b2 0x140108598800b 0x27434586990b2a 0x600180590002))))) (q (w 0x28c000800306ad 0x165c0018059001a 0x18400080d70116 0x5a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h48 h91 h95 h97 h109 h112 h114 h115 h124 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1011 82),(R u48 Z2031 48),Z3327⟩,⟨Z342,Z1218,(R Z2297 u173 173),Z3957⟩,⟨Z556,(R u124 Z1440 124),(R Z2749 u119 119),(R Z4055 u109 109)⟩,⟨(R (R Z750 u31 31) u143 143),(R u34 (R u1 Z1669 1) 34),Z2997,(R (R Z750 u31 31) u143 143)⟩⟩,⟨⟨(R u65 Z130 65),Z1065,Z2100,Z3810⟩,⟨Z389,Z1248,(R u63 (R u48 Z2388 48) 63),Z3980⟩,⟨Z605,Z1501,Z2799,(R Z4091 u115 115)⟩,⟨Z789,(R u98 Z1827 98),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z789⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1121 82),(R u98 Z2161 98),(R Z3908 u109 109)⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),(R (R (R Z2537 u97 97) u114 114) u115 115),Z4010⟩,⟨Z634,Z1536,(R Z2880 u184 184),(R (R Z4127 u109 109) u115 115)⟩,⟨(R Z826 u112 112),(R (R Z1900 u97 97) u109 109),Z3187,(R Z826 u112 112)⟩⟩,⟨⟨Z302,(R Z1178 u119 119),(R (R Z2222 u111 111) u123 123),(R Z3934 u115 115)⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u155 155),Z2692,(R Z4034 u91 91)⟩,⟨Z713,(R u127 (R u95 Z1595 95) 127),(R Z2934 u185 185),Z4166⟩,⟨(R u82 Z906 82),(R Z1979 u167 167),(R u63 Z3235 63),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1027,Z2044,Z3491⟩,⟨Z347,Z1225,Z2329,Z3963⟩,⟨(R Z563 u91 91),Z1467,Z2753,Z4062⟩,⟨(R u95 Z764 95),(R u98 Z1739 98),(R u124 Z3007 124),(R u95 Z764 95)⟩⟩,⟨⟨Z184,Z1072,(R (R Z2115 u97 97) u109 109),Z3866⟩,⟨Z399,Z1267,(R u63 Z2396 63),(R Z3984 u91 91)⟩,⟨Z613,Z1510,(R u63 Z2808 63),Z4109⟩,⟨(R u48 Z793 48),(R u98 Z1837 98),(R (R u124 Z3123 124) u128 128),(R u48 Z793 48)⟩⟩,⟨⟨(R u65 Z239 65),Z1133,Z2180,Z3915⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),Z2603,Z4018⟩,⟨Z652,Z1541,Z2897,(R Z4132 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3220,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z314,Z1192,(R u48 Z2241 48),Z3939⟩,⟨Z518,Z1399,Z2703,(R Z4039 u91 91)⟩,⟨Z718,(R (R Z1628 u31 31) u160 160),Z2948,Z718⟩,⟨Z924,Z1985,(R u63 Z3241 63),Z924⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1043,(R Z2058 u112 112),Z3560⟩,⟨Z380,Z1229,(R u48 Z2345 48),Z3967⟩,⟨Z584,(R (R Z1473 u31 31) u157 157),Z2782,(R Z4069 u109 109)⟩,⟨Z778,Z1765,(R u63 Z3031 63),Z778⟩⟩,⟨⟨Z194,(R u82 Z1103 82),(R u98 Z2145 98),Z3897⟩,⟨Z403,(R Z1282 u91 91),(R u63 Z2402 63),Z3994⟩,⟨Z617,Z1516,(R u63 Z2817 63),(R Z4114 u109 109)⟩,⟨(R u48 Z797 48),Z1850,(R u63 Z3128 63),(R u48 Z797 48)⟩⟩,⟨⟨Z281,(R (R Z1151 u31 31) u151 151),(R Z2196 u171 171),Z3921⟩,⟨(R u65 Z452 65),Z1337,(R Z2616 u179 179),Z4023⟩,⟨(R Z669 u109 109),Z1547,(R (R Z2906 u119 119) u128 128),(R Z4154 u115 115)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R (R Z3224 u125 125) u128 128),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z329,Z1202,(R u124 Z2257 124),(R Z3944 u91 91)⟩,⟨Z529,Z1411,(R Z2724 u181 181),(R Z4045 u91 91)⟩,⟨Z722,(R u95 Z1634 95),(R (R Z2961 u123 123) u125 125),Z722⟩,⟨(R (R Z967 u91 91) u115 115),(R Z2006 u111 111),(R u63 (R u48 Z3267 48) 63),(R (R Z967 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1057,Z2076,Z3639⟩,⟨Z385,Z1233,(R (R Z2377 u109 109) u112 112),(R Z3975 u115 115)⟩,⟨Z597,(R u95 Z1484 95),Z2789,Z4076⟩,⟨(R u48 Z784 48),Z1790,(R u124 Z3111 124),(R u48 Z784 48)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1114 82),(R u98 Z2154 98),Z3902⟩,⟨(R u1 Z420 1),(R Z1287 u91 91),(R (R u48 Z2459 48) u176 176),(R Z3998 u109 109)⟩,⟨Z622,Z1532,(R u63 Z2824 63),Z4120⟩,⟨Z814,Z1882,(R u63 Z3138 63),Z814⟩⟩,⟨⟨Z293,(R u95 Z1157 95),(R (R Z2217 u111 111) u123 123),Z3925⟩,⟨Z497,Z1357,Z2647,Z4029⟩,⟨Z703,(R u127 (R u95 Z1583 95) 127),(R Z2911 u128 128),Z4159⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R Z3229 u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z334,Z1214,(R u124 Z2269 124),Z3950⟩,⟨Z543,(R u124 Z1436 124),Z2736,Z4050⟩,⟨(R Z746 u143 143),(R Z1658 u128 128),(R Z2989 u60 60),(R Z746 u143 143)⟩,⟨(R u82 Z1007 82),Z2011,(R u63 (R u48 Z3274 48) 63),(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1012 82),Z2040,Z3328⟩,⟨Z344,Z1222,(R Z2299 u173 173),Z3958⟩,⟨(R Z559 u91 91),(R Z1441 u91 91),(R (R Z2750 u119 119) u125 125),(R Z4059 u115 115)⟩,⟨(R u95 Z756 95),(R u34 (R Z1729 u2 2) 34),Z2998,(R u95 Z756 95)⟩⟩,⟨⟨Z139,Z1069,Z2106,Z3817⟩,⟨Z391,Z1251,(R u63 (R u48 Z2390 48) 63),Z3981⟩,⟨Z606,Z1502,(R Z2802 u114 114),Z4103⟩,⟨(R u48 Z790 48),(R u98 Z1828 98),(R (R u124 (R Z3120 u123 123) 124) u128 128),(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z233 65),Z1126,(R u98 Z2163 98),(R Z3912 u115 115)⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),(R (R (R Z2538 u97 97) u114 114) u115 115),Z4012⟩,⟨Z645,Z1538,(R Z2881 u184 184),(R Z4128 u109 109)⟩,⟨(R Z827 u112 112),(R (R Z1903 u97 97) u109 109),(R Z3198 u190 190),(R Z827 u112 112)⟩⟩,⟨⟨Z308,Z1182,Z2223,Z3935⟩,⟨Z512,Z1394,(R u124 Z2693 124),(R Z4035 u91 91)⟩,⟨Z714,(R u127 (R u95 Z1599 95) 127),(R Z2938 u185 185),Z714⟩,⟨(R u82 Z907 82),(R Z1982 u167 167),(R u63 Z3237 63),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1032,Z2047,Z3495⟩,⟨Z350,Z1226,(R u48 Z2332 48),(R Z3964 u91 91)⟩,⟨(R Z564 u91 91),(R (R Z1469 u31 31) u157 157),Z2755,Z4064⟩,⟨(R u95 Z767 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3016 u114 114),(R u95 Z767 95)⟩⟩,⟨⟨Z185,Z1074,(R (R Z2116 u97 97) u109 109),Z3868⟩,⟨Z400,Z1268,(R u63 Z2398 63),Z3986⟩,⟨Z614,Z1513,(R u63 Z2811 63),Z4110⟩,⟨Z794,(R u98 Z1839 98),(R u63 Z3125 63),Z794⟩⟩,⟨⟨Z244,Z1139,(R Z2191 u171 171),Z3917⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2609,Z4019⟩,⟨(R Z666 u109 109),Z1542,Z2898,Z4143⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3221,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z317,Z1196,(R Z2247 u60 60),Z3940⟩,⟨Z519,Z1400,Z2706,(R (R Z4040 u91 91) u109 109)⟩,⟨Z719,(R (R Z1629 u31 31) u160 160),Z2958,Z719⟩,⟨Z926,Z1988,(R u63 Z3244 63),Z926⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1046,(R Z2059 u112 112),Z3582⟩,⟨Z382,Z1230,Z2374,Z3969⟩,⟨Z593,(R u95 Z1474 95),Z2783,(R Z4073 u115 115)⟩,⟨Z780,Z1777,(R u63 Z3035 63),Z780⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1107 82),(R u98 Z2148 98),Z3899⟩,⟨Z404,(R Z1283 u91 91),(R (R u48 Z2456 48) u176 176),Z3995⟩,⟨Z618,Z1528,(R u63 Z2820 63),Z4116⟩,⟨Z804,Z1852,(R u63 Z3135 63),Z804⟩⟩,⟨⟨Z282,(R (R Z1153 u31 31) u151 151),Z2198,Z3922⟩,⟨Z455,Z1350,(R Z2617 u179 179),(R Z4024 u109 109)⟩,⟨(R Z670 u109 109),Z1548,(R (R Z2907 u119 119) u128 128),(R Z4155 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R (R Z3225 u125 125) u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z330,Z1210,Z2258,Z3945⟩,⟨Z531,(R Z1418 u60 60),(R Z2726 u181 181),(R Z4046 u91 91)⟩,⟨Z723,(R u95 Z1637 95),(R Z2962 u123 123),Z723⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z2008 u111 111) u119 119),(R u63 Z3268 63),(R (R Z969 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1058,Z2083,Z3641⟩,⟨Z386,Z1235,(R (R Z2378 u109 109) u112 112),Z3976⟩,⟨Z599,(R u95 Z1487 95),Z2793,Z4078⟩,⟨Z785,(R (R Z1795 u97 97) u115 115),(R u124 Z3112 124),Z785⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1115 82),(R u98 Z2157 98),Z3903⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),(R (R u48 Z2460 48) u176 176),(R Z4006 u115 115)⟩,⟨Z628,Z1533,(R u63 Z2826 63),Z4121⟩,⟨Z815,Z1888,(R u63 Z3139 63),Z815⟩⟩,⟨⟨(R Z296 u66 66),Z1158,(R (R Z2219 u111 111) u123 123),Z3928⟩,⟨Z498,(R (R Z1363 u31 31) u155 155),Z2654,Z4030⟩,⟨Z704,(R u127 (R u95 Z1588 95) 127),Z2912,Z4161⟩,⟨(R u82 Z901 82),Z1955,(R u63 Z3232 63),(R u82 Z901 82)⟩⟩,⟨⟨Z335,Z1215,(R Z2271 u112 112),(R Z3951 u109 109)⟩,⟨Z545,Z1437,Z2745,Z4051⟩,⟨(R (R Z747 u31 31) u143 143),(R u34 (R u1 Z1663 1) 34),(R u124 Z2992 124),(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1008 82),(R u48 Z2019 48),Z3317,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1021,Z2041,Z3488⟩,⟨Z345,Z1223,(R Z2300 u173 173),Z3960⟩,⟨(R Z561 u91 91),Z1447,(R Z2751 u125 125),Z4060⟩,⟨(R u95 Z758 95),(R u98 Z1735 98),(R u124 Z3003 124),(R u95 Z758 95)⟩⟩,⟨⟨Z172,Z1070,(R (R Z2111 u97 97) u109 109),Z3848⟩,⟨Z395,Z1254,(R u63 (R u48 Z2392 48) 63),Z3982⟩,⟨Z607,Z1503,(R Z2804 u114 114),(R Z4104 u109 109)⟩,⟨Z791,(R u98 Z1829 98),(R u124 (R Z3121 u123 123) 124),Z791⟩⟩,⟨⟨(R u65 Z237 65),Z1129,Z2166,Z3913⟩,⟨(R u65 Z441 65),(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z4016⟩,⟨Z646,Z1539,(R Z2883 u184 184),(R Z4129 u109 109)⟩,⟨(R Z828 u112 112),Z1905,(R Z3200 u190 190),(R Z828 u112 112)⟩⟩,⟨⟨Z309,Z1190,(R u48 Z2230 48),Z3936⟩,⟨Z513,Z1395,(R (R Z2696 u114 114) u115 115),(R Z4036 u91 91)⟩,⟨Z715,(R u95 (R Z1600 u91 91) 95),Z2946,Z715⟩,⟨(R u82 Z910 82),(R Z1983 u167 167),(R u63 Z3238 63),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1038,Z2053,Z3496⟩,⟨Z351,Z1227,(R u48 Z2333 48),Z3965⟩,⟨Z565,(R (R Z1470 u31 31) u157 157),Z2779,Z4067⟩,⟨(R Z772 u111 111),Z1746,(R u63 Z3029 63),(R Z772 u111 111)⟩⟩,⟨⟨(R Z190 u66 66),Z1076,(R u34 Z2119 34),Z3895⟩,⟨Z401,Z1271,(R u63 Z2399 63),Z3987⟩,⟨Z615,Z1514,(R u63 Z2814 63),Z4111⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),(R u63 Z3126 63),(R u48 Z795 48)⟩⟩,⟨⟨Z275,Z1148,(R Z2193 u171 171),Z3918⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2613,Z4020⟩,⟨(R Z667 u109 109),Z1545,Z2901,Z4145⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z3222,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z320,Z1199,(R u124 Z2252 124),Z3942⟩,⟨Z522,Z1402,(R Z2721 u181 181),(R Z4042 u91 91)⟩,⟨Z720,(R (R Z1630 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),Z720⟩,⟨Z935,Z1991,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z935⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1051,(R Z2063 u112 112),Z3613⟩,⟨Z383,Z1231,Z2375,Z3970⟩,⟨Z594,(R u95 Z1475 95),Z2787,Z4074⟩,⟨(R u48 Z781 48),Z1779,(R u63 Z3036 63),(R u48 Z781 48)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1109 82),(R u98 Z2151 98),Z3900⟩,⟨Z405,(R Z1285 u91 91),(R (R u48 Z2457 48) u176 176),Z3996⟩,⟨Z619,Z1529,(R u63 Z2821 63),(R Z4118 u115 115)⟩,⟨Z805,Z1866,(R u63 Z3136 63),Z805⟩⟩,⟨⟨Z287,(R (R Z1154 u31 31) u151 151),Z2200,(R Z3923 u91 91)⟩,⟨Z486,Z1351,(R Z2619 u179 179),Z4026⟩,⟨Z701,Z1551,(R (R Z2909 u119 119) u128 128),(R Z4157 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R (R Z3226 u125 125) u128 128),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z331,Z1211,(R u124 Z2259 124),Z3946⟩,⟨Z539,Z1432,Z2732,(R Z4047 u91 91)⟩,⟨Z724,(R u95 Z1638 95),(R (R Z2964 u123 123) u125 125),Z724⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u63 (R u48 Z3272 48) 63),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1063,Z2093,Z3726⟩,⟨Z387,Z1236,(R (R Z2379 u109 109) u112 112),Z3977⟩,⟨Z600,(R Z1498 u125 125),Z2794,Z4081⟩,⟨(R u48 Z786 48),(R (R Z1796 u97 97) u115 115),(R u124 Z3113 124),(R u48 Z786 48)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1119 82),(R u98 Z2158 98),Z3906⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),Z2488,Z4008⟩,⟨Z631,Z1534,Z2859,Z4123⟩,⟨Z817,Z1894,(R u63 Z3140 63),Z817⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1163 95),(R Z2220 u123 123),Z3929⟩,⟨Z504,(R (R Z1364 u31 31) u155 155),(R u124 Z2690 124),Z4031⟩,⟨Z705,(R u127 (R u95 Z1589 95) 127),Z2922,Z4162⟩,⟨(R u82 Z902 82),Z1958,(R u63 Z3233 63),(R u82 Z902 82)⟩⟩,⟨⟨Z336,Z1216,Z2284,(R Z3955 u115 115)⟩,⟨Z547,(R u124 Z1438 124),(R (R Z2747 u119 119) u125 125),Z4053⟩,⟨(R (R Z748 u31 31) u143 143),(R u34 (R u1 Z1666 1) 34),(R u124 Z2994 124),(R (R Z748 u31 31) u143 143)⟩,⟨(R u82 Z1009 82),(R u48 Z2020 48),Z3318,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1023,Z2043,Z3489⟩,⟨Z346,Z1224,(R Z2302 u173 173),Z3962⟩,⟨(R Z562 u91 91),Z1466,(R (R Z2752 u119 119) u125 125),Z4061⟩,⟨(R u95 Z762 95),(R u98 Z1736 98),(R u124 Z3004 124),(R u95 Z762 95)⟩⟩,⟨⟨Z175,Z1071,(R (R Z2112 u97 97) u109 109),Z3854⟩,⟨Z398,Z1260,(R u63 Z2394 63),(R Z3983 u91 91)⟩,⟨Z612,Z1504,(R Z2805 u114 114),(R Z4108 u115 115)⟩,⟨(R u48 Z792 48),(R u98 Z1836 98),(R (R u124 (R Z3122 u123 123) 124) u128 128),(R u48 Z792 48)⟩⟩,⟨⟨(R u65 Z238 65),Z1132,Z2170,Z3914⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),(R u34 (R u18 Z2561 18) 34),(R Z4017 u91 91)⟩,⟨Z650,Z1540,(R Z2884 u184 184),(R Z4130 u109 109)⟩,⟨(R Z829 u112 112),(R u98 Z1932 98),(R Z3201 u190 190),(R Z829 u112 112)⟩⟩,⟨⟨Z310,Z1191,(R u48 Z2236 48),Z3937⟩,⟨Z517,Z1397,Z2700,(R Z4038 u91 91)⟩,⟨Z717,Z1606,Z2947,Z717⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1984 u167 167),(R u63 Z3239 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1039,Z2056,Z3521⟩,⟨Z352,Z1228,Z2339,Z3966⟩,⟨Z575,(R (R Z1471 u31 31) u157 157),Z2781,Z4068⟩,⟨Z777,Z1763,(R u63 Z3030 63),Z777⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1077 18),(R u34 Z2131 34),Z3896⟩,⟨Z402,Z1280,(R u63 Z2401 63),Z3988⟩,⟨Z616,Z1515,(R u63 Z2815 63),Z4113⟩,⟨(R u48 Z796 48),(R u98 Z1841 98),(R u63 Z3127 63),(R u48 Z796 48)⟩⟩,⟨⟨Z277,(R (R Z1150 u31 31) u151 151),(R Z2195 u171 171),Z3919⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),(R Z2615 u179 179),Z4022⟩,⟨(R Z668 u109 109),Z1546,Z2904,(R Z4153 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z3223,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z328,Z1200,Z2253,Z3943⟩,⟨Z524,Z1406,(R Z2722 u181 181),(R (R Z4044 u91 91) u115 115)⟩,⟨Z721,(R (R Z1631 u31 31) u160 160),(R (R Z2960 u123 123) u125 125),Z721⟩,⟨Z936,(R (R Z2005 u111 111) u119 119),(R u63 Z3266 63),Z936⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1053,Z2064,Z3633⟩,⟨Z384,Z1232,(R (R Z2376 u109 109) u112 112),(R Z3971 u109 109)⟩,⟨Z595,Z1478,Z2788,Z4075⟩,⟨Z783,Z1781,(R u63 Z3037 63),Z783⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1113 82),(R u98 Z2152 98),(R Z3901 u91 91)⟩,⟨Z406,Z1286,(R (R u48 Z2458 48) u176 176),(R Z3997 u109 109)⟩,⟨Z621,Z1530,(R u63 Z2823 63),Z4119⟩,⟨Z808,Z1881,(R u63 Z3137 63),Z808⟩⟩,⟨⟨Z288,(R (R Z1155 u31 31) u151 151),Z2211,Z3924⟩,⟨Z489,Z1356,(R Z2620 u179 179),(R Z4028 u115 115)⟩,⟨Z702,Z1552,(R (R Z2910 u119 119) u128 128),Z4158⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),(R (R Z3227 u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z333,Z1212,(R u124 Z2265 124),Z3949⟩,⟨Z542,(R u124 Z1433 124),Z2733,(R Z4049 u91 91)⟩,⟨Z735,(R u95 Z1640 95),Z2965,Z735⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3273 63),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1064,Z2094,Z3756⟩,⟨Z388,Z1239,(R u63 (R u48 Z2385 48) 63),Z3978⟩,⟨Z601,Z1500,Z2795,(R Z4083 u109 109)⟩,⟨(R u48 Z787 48),(R u98 Z1826 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u48 Z787 48)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1120 82),(R u98 Z2160 98),Z3907⟩,⟨(R u65 Z434 65),(R u82 Z1316 82),Z2499,Z4009⟩,⟨Z633,Z1535,Z2863,(R Z4125 u109 109)⟩,⟨Z820,(R (R Z1899 u97 97) u109 109),Z3177,Z820⟩⟩,⟨⟨Z300,(R u95 Z1169 95),(R (R Z2221 u111 111) u123 123),(R Z3930 u109 109)⟩,⟨(R Z509 u66 66),(R (R Z1366 u31 31) u155 155),(R u124 Z2691 124),Z4033⟩,⟨Z706,(R u127 (R u95 Z1594 95) 127),Z2930,Z4164⟩,⟨(R u82 Z903 82),Z1961,(R u63 Z3234 63),(R u82 Z903 82)⟩⟩,⟨⟨Z341,Z1217,Z2286,Z3956⟩,⟨Z551,(R u124 Z1439 124),(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨(R (R Z749 u31 31) u143 143),(R u34 (R u1 Z1668 1) 34),(R u124 Z2995 124),(R (R Z749 u31 31) u143 143)⟩,⟨(R u82 Z1010 82),(R u48 Z2029 48),Z3325,(R u82 Z1010 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
