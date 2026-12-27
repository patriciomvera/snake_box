import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2568819 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126453501706256) (lf 90119) (lf 90119)) (lf 7315365933) (lf 15638012103) (lf 1695919)) (node (node (lf 43433863536651) (lf 113262583201856) (lf 43433863536651) (lf 43433863536651)) (lf 11289668611578937106450) (lf 132505178595473) (lf 136904835801273)) (node (lf 14429905047) (lf 94298575369917379513745432) (lf 8120901719) (lf 3522845)) (node (lf 10537345169) (lf 139100905906333) (lf 1585318752055656528) (lf 3440987))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 11142112670088899674126) (lf 120410282221707) (lf 1990771)) (node (node (lf 26939175837705) (lf 138552290541646) (lf 26939175837705) (lf 26939175837705)) (lf 4094074931) (lf 63228026183699) (lf 139104664527069)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 977398781112287384) (lf 3522863)) (node (lf 100617059377319) (lf 96718788228421268288241712) (lf 128108608643271) (lf 3359079))) (node (node (node (lf 900803498022609030) (lf 100067235512366) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416622097) (lf 15906480331) (lf 68727597867123)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 6241820755) (lf 8658067521)) (node (lf 14698111123) (lf 102816351084699) (lf 120410617757850) (lf 3277117)) (node (lf 11879653543) (lf 56630151028807) (lf 62129453998121) (lf 3391859))) (node (node (node (lf 11476885643) (lf 119858981978166) (lf 11476885643) (lf 11476885643)) (lf 106114751766673) (lf 13893165199) (lf 1135043461982863540)) (node (lf 47832447000599) (lf 100617260679318) (lf 12617996333166656897094) (lf 3449251)) (node (lf 10537361557) (lf 68723570810909) (lf 139103053766813) (lf 3424585)) (node (lf 1342104577746755594) (lf 963883583378350214) (lf 68727060930605) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 14027399305) (lf 62129722499121)) (node (node (lf 9731956871) (lf 1572928) (lf 9731956871) (lf 9731956871)) (lf 133602945179827) (lf 1080978823360118928) (lf 1121530463204868280)) (node (lf 48932092846103) (lf 136901614297269) (lf 5973385241) (lf 3260709)) (node (lf 105563586494608) (lf 9298010295745849426076) (lf 1585337443753328720) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 95667980976156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 119860459298954) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 118211795902611) (lf 139104597410012)) (node (lf 32437539397643) (lf 9150418326558640242840) (lf 1794139) (lf 3359031)) (node (lf 100617059360903) (lf 11806492703664571351088) (lf 15504007335) (lf 3309929))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 62125695672337) (lf 15906611405) (lf 68727597867061)) (node (node (lf 29139004497941) (lf 1982578) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947542) (lf 5973385237) (lf 1056881)) (node (lf 120409073868947) (lf 103366643761306) (lf 8389369947) (lf 3408193)) (node (lf 12416589993) (lf 47834057990151) (lf 136904835915977) (lf 3252619))) (node (node (node (lf 15944059559947) (lf 136351656640566) (lf 15944059559947) (lf 15944059559947)) (lf 132503030800529) (lf 5436465225) (lf 2039929)) (node (lf 100615582834835) (lf 35737953558569) (lf 119311441748167) (lf 3383707)) (node (lf 14832607389) (lf 106115557187757) (lf 995415378645057692) (lf 3457359)) (node (lf 102266259734699) (lf 1646665) (lf 139104396091565) (lf 3473791)))) (node (node (node (node (lf 1543626759) (lf 100065759117336) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 8560262142083443769480) (lf 13577380161132188794928)) (node (node (lf 13892722831) (lf 138551351017536) (lf 13892722831) (lf 13892722831)) (lf 133603213631667) (lf 50033618231379) (lf 68727329366109)) (node (lf 10330573028832560988168) (lf 101717107875993) (lf 103972048106303450790821912) (lf 3162411)) (node (lf 1482925) (lf 4362592303) (lf 1884387) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 113260167282716) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 6241755211) (lf 134706483585203)) (node (node (lf 5570256915) (lf 126458467762266) (lf 5570256915) (lf 5570256915)) (lf 12148170901) (lf 133605092909203) (lf 1139544861982818492)) (node (lf 10537361555) (lf 33539064487979) (lf 12765570287405265141786) (lf 3522871)) (node (lf 1035927981531660455) (lf 106115490054320) (lf 1908841) (lf 3342701))) (node (node (node (lf 80396297311661228071944203) (lf 131953073193006) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 62126769446929) (lf 1695823) (lf 13724936103172250435636)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107957927) (lf 16443416787) (lf 3187075)) (node (lf 33537051025429) (lf 35738222026797) (lf 6241820701) (lf 3522881)) (node (lf 15637881001) (lf 118211393167559) (lf 136904835670185) (lf 3506553))) (node (node (node (lf 112711552868493) (lf 117660227125306) (lf 112711552868493) (lf 112711552868493)) (lf 8855301943827497287824) (lf 7583965261) (lf 66527500640313)) (node (lf 100615582834823) (lf 66524279136281) (lf 118761685926086) (lf 3490065)) (node (lf 1237135) (lf 103916399599773) (lf 778331) (lf 3408215)) (node (lf 1417261) (lf 5973352521) (lf 138554573168812) (lf 85771570872336)))) (node (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 50033081278475) (lf 16175177905)) (node (node (lf 13892706439) (lf 1687630) (lf 13892706439) (lf 13892706439)) (lf 1089971177462849682) (lf 63227623530515) (lf 14020102025498824900700)) (node (lf 119307280507017) (lf 136902151184565) (lf 119311441666201) (lf 3359023)) (node (lf 56628540153895) (lf 11732417495893935570990) (lf 1612345848116297766) (lf 3539297))) (node (node (node (lf 110511187370119) (lf 1277980) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 7315628109) (lf 134156727763122)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 1089988771796639890) (lf 210015311609918)) (node (lf 102814874558611) (lf 11584825526706189451290) (lf 120410684874907) (lf 3391803)) (node (lf 1384489) (lf 1745101) (lf 66527500755017) (lf 3482023))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 106114751783081) (lf 12322848423038629232654) (lf 139104664576213)) (node (node (lf 30238247673875) (lf 138555109113976) (lf 30238247673875) (lf 30238247673875)) (lf 828762948696850582) (lf 14564368533) (lf 3285391)) (node (lf 10478164980977407000588) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 32438747504683) (lf 127008023109831) (lf 1117020816129196200) (lf 3391869))) (node (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 132505178595533) (lf 13872528070709319761976)) (node (lf 14429642899) (lf 35737953443865) (lf 118211594469526) (lf 3490073)) (node (lf 1581213) (lf 106115557073053) (lf 6376087631) (lf 3539287)) (node (lf 7315234859) (lf 7047028745) (lf 1974479) (lf 105562780467216))))) (node (node (node (node (node (lf 141838208024582) (lf 1179664) (lf 141838208024582) (lf 141838208024582)) (lf 11879686315) (lf 13490512009) (lf 131956832059566)) (node (node (lf 43433863536647) (lf 117660629778496) (lf 43433863536647) (lf 43433863536647)) (lf 11289920815357093109778) (lf 132505178579089) (lf 136905574121688)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 5973401625) (lf 3178789)) (node (lf 12953297049) (lf 7084401006900703232156) (lf 1585337443887579224) (lf 3473755))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899641358) (lf 120410416439435) (lf 64329148555347)) (node (node (lf 10035389090457605750796) (lf 119861129461846) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7852171315) (lf 12470512453668838203410) (lf 139104664527037)) (node (lf 1269787) (lf 136901614182553) (lf 1117012018962530456) (lf 3211569)) (node (lf 96218610196615) (lf 11806492703664705601592) (lf 15638257863) (lf 3424615))) (node (node (node (lf 900812294115631238) (lf 102266258800686) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446959) (lf 14832771277) (lf 66528306159701)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 34638441930803) (lf 7852433491) (lf 8658034801)) (node (lf 12550627467) (lf 846779546229620890) (lf 1810525) (lf 3162431)) (node (lf 12416524455) (lf 56630687899719) (lf 13282160193960348811304) (lf 3424627))) (node (node (node (lf 13624369291) (lf 126456051843126) (lf 13624369291) (lf 13624369291)) (lf 132504104607917) (lf 936862535504150670) (lf 1117027414004367540)) (node (lf 47832446984211) (lf 1515577) (lf 12617996333166656897046) (lf 3482023)) (node (lf 10537361549) (lf 68723570745373) (lf 139103053717661) (lf 3162443)) (node (lf 102816082665643) (lf 1035941177416278150) (lf 1639371844329504812) (lf 3383707)))) (node (node (node (node (lf 9799024774) (lf 138548129792016) (lf 9799024774) (lf 9799024774)) (lf 12685025453) (lf 15638143177) (lf 62129454063665)) (node (node (lf 96216999387271) (lf 131954281152576) (lf 96216999387271) (lf 96216999387271)) (lf 102816485367955) (lf 1080978823360086160) (lf 136904768684216)) (node (lf 48932092846101) (lf 106115288719529) (lf 8120901705) (lf 3309861)) (node (lf 160532187676712) (lf 9298023808193998979228) (lf 1859683) (lf 3318163))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 119860593516682) (lf 1666395641519685682)) (node (node (lf 5570207763) (lf 133055269191766) (lf 5570207763) (lf 5570207763)) (lf 7852236853) (lf 133605361361107) (lf 139104597409980)) (node (lf 50029725442059) (lf 9150449853405433495704) (lf 12765570287955625001034) (lf 3408183)) (node (lf 127005875364007) (lf 12953559225) (lf 127008828350631) (lf 3342697))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 35737416572945) (lf 14832738445) (lf 68727329169461)) (node (node (lf 46731190542357) (lf 2031736) (lf 46731190542357) (lf 46731190542357)) (lf 11437233557518980268054) (lf 7852499029) (lf 8657969217)) (node (lf 120409073868939) (lf 102816283967642) (lf 6241869853) (lf 3440961)) (node (lf 11879653513) (lf 56630151012359) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 24740957921293) (lf 138550679928886) (lf 24740957921293) (lf 24740957921293)) (lf 8855301943827497320616) (lf 7583965263) (lf 66528306077785)) (node (lf 10268893319) (lf 35737953558553) (lf 119311441748119) (lf 3293449)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 1135028616763703452) (lf 3490127)) (node (lf 95669055742090) (lf 5436416071) (lf 132507057627309) (lf 3506559)))) (node (node (node (node (lf 2617368583) (lf 102264782405656) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 1663051) (lf 13577380161131920359472)) (node (node (lf 11745222795) (lf 117661569302606) (lf 11745222795) (lf 11745222795)) (lf 133602945163411) (lf 63227757764691) (lf 68727329366077)) (node (lf 10330573028832560971784) (lf 136901614297257) (lf 136903762043093) (lf 3244331)) (node (lf 12081004712) (lf 4228341815) (lf 1982691) (lf 3473761))) (node (node (node (lf 9740205152083657170950) (lf 117658213859356) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11745452175) (lf 6241787981) (lf 133605898215603)) (node (node (lf 10403094675) (lf 1785946) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 133605361344659) (lf 1056863)) (node (lf 10537361547) (lf 11584834534455804051498) (lf 121510733439179) (lf 3211577)) (node (lf 1035923583082487942) (lf 178126521466952) (lf 66528037642343) (lf 3375473))) (node (node (node (lf 9597722763) (lf 133052584837166) (lf 9597722763) (lf 9597722763)) (lf 91880723694654925561987088) (lf 12322848423588720623686) (lf 139104933028083)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957911) (lf 14295916693) (lf 3195139)) (node (lf 51129237069845) (lf 35738222026781) (lf 8389369933) (lf 3547567)) (node (lf 15637749897) (lf 113812943986823) (lf 1117024664621465800) (lf 3187075))) (node (node (node (lf 774704907479523466) (lf 119859250413626) (lf 774704907479523466) (lf 774704907479523466)) (lf 8855301943827363070096) (lf 7583965257) (lf 13872528070710125199448)) (node (lf 118207768879239) (lf 35737953542169) (lf 972895731106496662) (lf 3522833)) (node (lf 10335993998) (lf 139100906021037) (lf 778327) (lf 3424599)) (node (lf 3288703019) (lf 7047094345) (lf 131957301805228) (lf 95667175669776)))) (node (node (node (node (lf 13355786375) (lf 119856968712216) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 1486237360156401674) (lf 16175145169)) (node (node (lf 13892968591) (lf 131955220676686) (lf 13892968591) (lf 13892968591)) (lf 1089973376486105234) (lf 63228026216531) (lf 14020102025498824900668)) (node (lf 10268876937) (lf 136901614280857) (lf 136903762043033) (lf 3440943)) (node (lf 56628540203047) (lf 1581121) (lf 1612345848116068390) (lf 3162467))) (node (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622125) (lf 7315496973) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 1089990970819895442) (lf 8658067577)) (node (lf 102814874558603) (lf 103916399648939) (lf 120960977617098) (lf 3440955)) (node (lf 3825606697) (lf 14228750536) (lf 66527500754985) (lf 3506545))) (node (node (node (lf 10403045515) (lf 105565330604086) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 14027448523) (lf 139104664576181)) (node (lf 47830433718291) (lf 101167352135846) (lf 16443482325) (lf 3293443)) (node (lf 10478164998020038606868) (lf 68723839311925) (lf 139103053766869) (lf 3293509)) (node (lf 32438747488267) (lf 118211393151111) (lf 1117024664621220008) (lf 3416479))) (node (node (node (lf 43431850270731) (lf 133053390143546) (lf 43431850270731) (lf 43431850270731)) (lf 63225878454323) (lf 114912858316945) (lf 136905641238745)) (node (lf 118209782145171) (lf 66524816023593) (lf 1777753) (lf 3522841)) (node (lf 1253521) (lf 139101174472877) (lf 6376054863) (lf 3211609)) (node (lf 4094042157) (lf 99135754527527676485877768) (lf 1974447) (lf 113259361976336))))) (node (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 14564335817) (lf 1974385)) (node (node (lf 9731956875) (lf 119859653066816) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 132505178546321) (lf 136905574121656)) (node (lf 7896026202252887867526) (lf 106115288719541) (lf 66526426882073) (lf 3195173)) (node (lf 12953297041) (lf 9298023808194401697948) (lf 1585337443887579216) (lf 3490139))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 11142112669538808283150) (lf 119860593524939) (lf 64329148424243)) (node (node (lf 10035389090457605750792) (lf 126458199326806) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 4094107701) (lf 120410953392339) (lf 139104664395965)) (node (lf 32437539397651) (lf 7084382990303170461848) (lf 1117012018962432152) (lf 3162419)) (node (lf 100616656707719) (lf 11806492703664705601584) (lf 15638257831) (lf 3457383))) (node (node (node (lf 900812294652502150) (lf 105564793733166) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 15906513101) (lf 66528306159669)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 6241853525) (lf 1056889)) (node (lf 14698111115) (lf 103366643826858) (lf 6241869909) (lf 3350935)) (node (lf 11342766217) (lf 56629748359175) (lf 13282196222757367775272) (lf 3309941))) (node (node (node (lf 13624500363) (lf 1490998) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 1712209) (lf 1135041812513849524)) (node (lf 47832446984199) (lf 35737953558581) (lf 12617996333166656798742) (lf 3514795)) (node (lf 14832345243) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3342667)) (node (lf 102815948431499) (lf 1035945575462789254) (lf 1639378441399271468) (lf 3408255)))) (node (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 14564270217) (lf 13577380161132188991568)) (node (node (lf 113809185431687) (lf 133053792796736) (lf 113809185431687) (lf 113809185431687)) (lf 133603213615283) (lf 1080978823225868432) (lf 1121530463204868280)) (node (lf 10330573011789929414664) (lf 106115288719513) (lf 5973286937) (lf 3326245)) (node (lf 1417385) (lf 4362592315) (lf 23757373539) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 102265050841116) (lf 13745036271623) (lf 13745036271623)) (lf 11879702695) (lf 1679437) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 133605361377491) (lf 139104597278908)) (node (lf 50031738724379) (lf 9150449853405299277976) (lf 12765570287955625000986) (lf 3424567)) (node (lf 127005875298439) (lf 12953559217) (lf 15503777959) (lf 3244397))) (node (node (node (lf 5033287691) (lf 126455514972206) (lf 5033287691) (lf 5033287691)) (lf 62126769446953) (lf 15906480269) (lf 13724918087124272185396)) (node (node (lf 10182981059645284720658) (lf 2064508) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11437260579666835849238) (lf 14564368595) (lf 1056833)) (node (lf 8043618171440365453450) (lf 1548349) (lf 68725718605853) (lf 3473729)) (node (lf 15637815465) (lf 56630687883271) (lf 136905372803273) (lf 3424633))) (node (node (node (lf 95117487743115) (lf 105565599039546) (lf 95117487743115) (lf 95117487743115)) (lf 8855234388183685070992) (lf 5436465169) (lf 66528306077753)) (node (lf 12282175639) (lf 66524816023607) (lf 119311441649815) (lf 3358987)) (node (lf 1269911) (lf 103916399665309) (lf 1135028616763637916) (lf 3293523)) (node (lf 102266125508746) (lf 5973286983) (lf 139104127393965) (lf 3539327)))) (node (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488486540) (lf 50033081294923) (lf 16175177961)) (node (node (lf 13892706443) (lf 119860592590926) (lf 13892706443) (lf 13892706443)) (lf 133603213598867) (lf 63228026200147) (lf 68727329235005)) (node (lf 12416393367) (lf 136901614297241) (lf 119311441764505) (lf 3309867)) (node (lf 1368103) (lf 4228341807) (lf 1892455) (lf 3490145))) (node (node (node (lf 92918464454791) (lf 119857237147676) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 7315529805) (lf 134156727894226)) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 1089990970954121427) (lf 1056831)) (node (lf 12550643867) (lf 11584834534455804051482) (lf 121510733439131) (lf 3326265)) (node (lf 1035927981128999046) (lf 1679561) (lf 62129454243913) (lf 3441009))) (node (node (node (lf 10403029131) (lf 136351119769646) (lf 10403029131) (lf 10403029131)) (lf 106114751783085) (lf 12322848423588720623630) (lf 136905641320661)) (node (node (lf 954862087519273109) (lf 136355683172466) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107859607) (lf 14832836821) (lf 3219847)) (node (lf 51131384569877) (lf 68723839311931) (lf 6241755165) (lf 3178821)) (node (lf 8560118009301034123400) (lf 127008023060679) (lf 1117024664621465768) (lf 3219847))) (node (node (node (lf 918820095555379338) (lf 126456320278586) (lf 918820095555379338) (lf 918820095555379338)) (lf 1466419) (lf 5436416017) (lf 13872528070710125199416)) (node (lf 118209782161559) (lf 66524816023605) (lf 118761685926038) (lf 3277077)) (node (lf 1286297) (lf 139100906021021) (lf 778319) (lf 3473751)) (node (lf 4094009387) (lf 7047159881) (lf 138554371571884) (lf 100065222246416)))) (node (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 34637770711055) (lf 120410416455883) (lf 16175145137)) (node (node (lf 7600842263877932630150) (lf 133054732320846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1482805) (lf 50033618214931) (lf 14020102025498824769596)) (node (lf 14564139161) (lf 106115288604825) (lf 136903762026649) (lf 3457327)) (node (lf 56628540137479) (lf 35738356260921) (lf 1612345298024710182) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688749) (lf 14027432139) (lf 133605831098546)) (node (node (lf 14161207443) (lf 1884262) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 1089990970954113170) (lf 8658067569)) (node (lf 120409073885339) (lf 103916399648923) (lf 120960977617050) (lf 3506491)) (node (lf 7046832169) (lf 1630279) (lf 66528037642313) (lf 3539313))) (node (node (node (lf 11476787339) (lf 113261912113206) (lf 11476787339) (lf 11476787339)) (lf 106114751783057) (lf 114912858300559) (lf 139104933028053)) (node (lf 30238247673863) (lf 101167352135830) (lf 16443416725) (lf 3326211)) (node (lf 10478164998020038606860) (lf 68723839311917) (lf 139103053766861) (lf 3342661)) (node (lf 1342104577880981547) (lf 127008023044231) (lf 1941613) (lf 3506557))) (node (node (node (lf 43431850270727) (lf 136351925076026) (lf 43431850270727) (lf 43431850270727)) (lf 32439284424723) (lf 132505178595529) (lf 136905641238713)) (node (lf 12282159239) (lf 66524816023577) (lf 5973401685) (lf 3244315)) (node (lf 1581209) (lf 139101174472861) (lf 6241853521) (lf 3359067)) (node (lf 3288702989) (lf 14027399367) (lf 1892559) (lf 117657408552976))))) (node (node (node (node (node (lf 1204359) (lf 133050571571216) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 15638077641) (lf 62129722695729)) (node (node (lf 113809185431691) (lf 126456722931776) (lf 113809185431691) (lf 113809185431691)) (lf 100617462112403) (lf 941365585509941392) (lf 136905573990584)) (node (lf 1253401) (lf 101717107974297) (lf 8120901717) (lf 3227941)) (node (lf 12953264273) (lf 9298023808194401632412) (lf 1585337443887546448) (lf 3539291))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 113263389532298) (lf 1666395641519816786)) (node (node (lf 7674638247921714299016) (lf 1753174) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639445) (lf 133605092925651) (lf 139104127525053)) (node (lf 50029725442067) (lf 9150449853405433594008) (lf 1117012018828214424) (lf 3277107)) (node (lf 127005875314855) (lf 11806492703664705568816) (lf 15504007367) (lf 3211625))) (node (node (node (lf 900812294652559497) (lf 113261375242286) (lf 900812294652559497) (lf 900812294652559497)) (lf 62126769446957) (lf 14027432077) (lf 68727597867093)) (node (node (lf 15944596496403) (lf 1966192) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579666835947558) (lf 7852466261) (lf 8658034753)) (node (lf 14698373275) (lf 103366643826842) (lf 6241869901) (lf 3375425)) (node (lf 15637749927) (lf 56630687948871) (lf 136905372803303) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 131953610063926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607913) (lf 5436465229) (lf 1135043461982617780)) (node (lf 10268893331) (lf 31339772813337) (lf 12617996332616565440534) (lf 3547567)) (node (lf 14832345237) (lf 106115557187765) (lf 1135028616763703500) (lf 3359055)) (node (lf 102816082649227) (lf 1035945575865442438) (lf 139104396091597) (lf 3441023)))) (node (node (node (node (lf 2617319431) (lf 95667712540696) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 15638012041) (lf 13577380161132188991536)) (node (node (lf 11745239183) (lf 136352327729216) (lf 11745239183) (lf 11745239183)) (lf 102816619585683) (lf 1728595) (lf 2072701)) (node (lf 10330573028832560988180) (lf 136902151184567) (lf 8120901657) (lf 3162407)) (node (lf 1482921) (lf 4362592311) (lf 23757471843) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 96218744414351) (lf 5436448843) (lf 134706483716275)) (node (node (lf 5570224147) (lf 138552827412566) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 120410953375891) (lf 139104060407996)) (node (lf 10404224881745549475850) (lf 1531963) (lf 12765570287955624935450) (lf 3506487)) (node (lf 819750800968704134) (lf 12953526449) (lf 1044962122311188646) (lf 3309933))) (node (node (node (lf 2885902347) (lf 1425454) (lf 2885902347) (lf 2885902347)) (lf 62125695639569) (lf 8707854109071898132620) (lf 13724936101522781667380)) (node (node (lf 954848893111279762) (lf 133057014022256) (lf 954848893111279762) (lf 954848893111279762)) (lf 11437260579116744491030) (lf 14832804051) (lf 3162371)) (node (lf 1286173) (lf 35738222026805) (lf 8389369941) (lf 3506497)) (node (lf 12416524425) (lf 12027736546106405347334) (lf 136905372803241) (lf 3449251))) (node (node (node (lf 95118293049483) (lf 113262180548666) (lf 95118293049483) (lf 95118293049483)) (lf 8855301943827497320592) (lf 62127843434513) (lf 66528305946681)) (node (lf 14429659287) (lf 31339772715033) (lf 118211661586583) (lf 3375377)) (node (lf 1269903) (lf 139100906021045) (lf 1135028616360984732) (lf 3359063)) (node (lf 102266259726474) (lf 7047028807) (lf 138554573168844) (lf 83572547584016)))) (node (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 43435877294091) (lf 16175177937)) (node (node (lf 11745222791) (lf 126457662455886) (lf 11745222791) (lf 11745222791)) (lf 837769598330101906) (lf 50033483997203) (lf 68726792364093)) (node (lf 14563877015) (lf 106115288703129) (lf 136903762043081) (lf 3326251)) (node (lf 30239724216359) (lf 4228309039) (lf 56631493189671) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 126454307012636) (lf 92919001325703) (lf 92919001325703)) (lf 792729753094504590) (lf 5436448781) (lf 134156727894194)) (node (node (lf 14161191059) (lf 133055537627226) (lf 14161191059) (lf 14161191059)) (lf 12416622741) (lf 981902380739747986) (lf 778303)) (node (lf 14698127515) (lf 11584834534455803985946) (lf 121510733373595) (lf 3359035)) (node (lf 1035927981531652230) (lf 1745097) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 11476770955) (lf 138550143057966) (lf 11476770955) (lf 11476770955)) (lf 97318524526737) (lf 12322848423588720590862) (lf 136905641320629)) (node (node (lf 1237015) (lf 138554706460786) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 16443449557) (lf 3227907)) (node (lf 10478020865789331144716) (lf 68723570860061) (lf 8389369885) (lf 3195205)) (node (lf 1400875) (lf 118210990497927) (lf 1080992019110232232) (lf 3375485))) (node (node (node (lf 918828892453707914) (lf 1523770) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284441139) (lf 7583965201) (lf 13872528070710125068344)) (node (lf 12282159251) (lf 66524279119897) (lf 118761685827734) (lf 3424537)) (node (lf 1286289) (lf 139101174472885) (lf 6376087639) (lf 3490135)) (node (lf 3020251149) (lf 5973286921) (lf 1974503) (lf 102264245534736)))) (node (node (node (node (lf 11208351879) (lf 1245208) (lf 11208351879) (lf 11208351879)) (lf 11142112670088899674150) (lf 113813212455051) (lf 1085497268139327664)) (node (node (lf 1187857) (lf 136353267253326) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 63227757748243) (lf 14020102025498287898684)) (node (lf 119309428007049) (lf 136902151184553) (lf 136903761928345) (lf 3506479)) (node (lf 10847144912192706764806) (lf 35738222010417) (lf 15638257891) (lf 3342691))) (node (node (node (lf 756688309946753158) (lf 138548935098396) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416622121) (lf 14832738507) (lf 2007157)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 5973385299) (lf 1056893)) (node (lf 12550627475) (lf 103916399583387) (lf 120960977551514) (lf 3522875)) (node (lf 7046897705) (lf 47834058006599) (lf 66528037642281) (lf 3359091))) (node (node (node (lf 13624270987) (lf 117659958689846) (lf 13624270987) (lf 13624270987)) (lf 132504104607919) (lf 113813078204559) (lf 139104933028021)) (node (lf 47830433718279) (lf 101167352037526) (lf 1761367) (lf 3350935)) (node (lf 10478164998020038557708) (lf 68723839311901) (lf 121510733389981) (lf 3162439)) (node (lf 1342097980676988938) (lf 1035945575865450695) (lf 68727060930637) (lf 3539325))) (node (node (node (lf 43433863553039) (lf 138550948364346) (lf 43433863553039) (lf 43433863553039)) (lf 63225878470707) (lf 114912858284177) (lf 136905641107641)) (node (lf 14429642887) (lf 66524279021593) (lf 5973401673) (lf 3490077)) (node (lf 1581201) (lf 139100905971869) (lf 12987084340327049003088) (lf 3391835)) (node (lf 7315267629) (lf 14564270279) (lf 1892527) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x236e12282511089 0x236c3f982430ff1 0x23762ba845291b7 0x10141dd48df88d6) (w 0x1e863f187a091c3 0x207238dc7cf0e35 0x23962d988e38a1e 0x2082473c7e30e8d)) (q (w 0x1d42474c8d10a1e 0x238c46147518dce 0x23ae3e787cc91c7 0x1f3c3da48ed8e96) (w 0x149a477c6130f9a 0x14641dd48f1880a 0x23ce3f187188a33 0x23d61c8838f1081))) (q (q (w 0x1f3447bc7cf0f21 0x19dc47cc5870f9b 0x23f62d9867291f7 0x1ba637487e10d71) (w 0x1f8247fc7e30f19 0x1ae43c689018fc6 0x1cda482c5871207 0x11dc40047378fc6)) (q (w 0x1b8c3d24907917e 0x240648087ca8f4b 0x239c38c49098d72 0x242e17182dc8e33) (w 0x1eca486c05f0015 0xeea487c7e10fc6 0xeea23fc47b08fe 0x18c0054911889e)))) (q (q (q (w 0x1eb63e487ac9227 0x1d6248ac5e50e0e 0x1eb61d985e50f5a 0x87a378c7970de1) (w 0x23bc47e49178336 0x23be2d9825108ee 0x20ea48cc243074d 0x1ae248dc8b50a96)) (q (w 0xd4c41d491d8fd6 0x248623b8586923f 0x13da491c3951089 0xe3c42c40f381e6) (w 0x15cc4514925871a 0xe3442149278ae2 0x5d441948438722 0x143c45188190a96))) (q (q (w 0x24a62c385850a02 0x161c338c6710c25 0x1d1c3c687b3074e 0x24b614a800a9257) (w 0x5ca392c7d30e49 0xbb4163492f8202 0x24ce1aa83a09263 0x11249ac2b90ccd)) (q (w 0x101427b49378032 0x11e41dd493987fa 0x13da49dc3fd07c6 0xab414b493d8b5a) (w 0x81410486aa927f 0x250e39b87469283 0x251636c87090315 0x1c440ef46f58dea))))) (q (q (q (q (w 0x146c34541df8da2 0x25263298638928f 0x2a18bc3170325 0xd24147894b83ce) (w 0x1f6c3c7494d868e 0x26c42e494f8fb2 0xe341d249519082 0x25563cb879492a7)) (q (w 0x25662c289578e9e 0x1daa3b4c7b90ed1 0xddc0c9476b8f2e 0x1b86370872c92b7) (w 0x257609c813b0015 0x1e343bec7e30ef9 0x2586372873c92bf 0x1e1239cc7db0e71))) (q (q (w 0x1b34442496192c2 0x25964ac83a492c7 0x3324b3c1330015 0x77c38140cd8dea) (w 0x1b7c3ae41df8316 0x2a37ac70d0766 0x1f9c35c4969895e 0xc5e18e83168fcf)) (q (w 0x14fa18ec4231101 0x14624b5c55d083a 0x12b427845158a2a 0x25b6371871c8a33) (w 0x2a4b7c74d0446 0x18044224971812a 0x51400549739102 0x1ca24bbc14112eb)))) (q (q (q (w 0xb343a387298fc6 0x25ee3e7877292f3 0x1fa23b7c7e30edd 0x1c7635c871d0f72) (w 0x1b9c39047b98446 0x25f62ae83ba8e43 0x217e42f850110d1 0x1f624bfc76f0f19)) (q (w 0x71c0c949818fb6 0x1ccc3ea87049307 0xc5416e49858316 0x1b943ca8584930f) (w 0x262612a81928dcb 0x1c9a4c5c1430015 0x1b6638482830db2 0x1c32384c7550765))) (q (q (w 0x1d7436fc18b0dbe 0x2a386c3b3054e 0x26360a18727827e 0x26224c7c6530d0d) (w 0x26461d8898984b2 0x1a1c34586571305 0x264e1b381929307 0x1b5636a87050315)) (q (w 0xd2a382c36b068d 0x255c1d2499580ba 0x26660a38172932f 0x211a4cdc4af09e9) (w 0x109a4cec0950126 0x24c0b9499f887e 0x21124d1c1431343 0x216c04d89a5872e)))))) (q (q (q (q (q (w 0xe3c4a849a79102 0x5ca4a8c9a70722 0x26c0b949a7931a 0x26164c283029353) (w 0x2a48ac9150315 0x194c31b49ab8846 0x26be147800a935b 0x2a4b7c96f0749)) (q (w 0x2f44d549b18282 0x1d9e3f187669367 0x26de22b89b58f1a 0x1dc43bfc7db0efd) (w 0x1aec44747718a5a 0x194c34149b98d82 0x26f60d081929377 0x26fe36686c5111d))) (q (q (w 0x14ea38dc71b0e59 0x126c458472d8846 0xd4c41f49c19182 0x239c3f049c386aa) (w 0xd7c473c6b9074a 0x21d41a98836938b 0x20e41af88cc938f 0x272e2d9859a9393)) (q (w 0x273627284571125 0x230a4e7c2b101a5 0x12a427a49d18d8a 0x1fae3cb87ea8953) (w 0x274e36486c511a1 0x27561b382850689 0x3a44ebc28f05b9 0x276e37187b693b3)))) (q (q (q (w 0x2776424850110a9 0x277e1db83b90919 0xc9e195818f064d 0xcae0c681910651) (w 0xa624f0c241074d 0x278e1a28349017e 0x1cec3e1c7cf0f85 0x1efe3f187be8e77)) (q (w 0x267e29e899f0a81 0xf6c01449e58136 0x21840cd88b093cf 0x27ae221856e93d3) (w 0x25c24f6c7cd0b11 0x1f2c33c49ef8132 0x27ce2ba889893e3 0x27d615682b5068d))) (q (q (w 0x7aa38dc71b0449 0xd1c1a589f7840a 0x27ee3e986ce93f3 0x27f60c580030e06) (w 0x19da4ffc6430ced 0x1f6c3e04a018a1e 0x280e17688888f83 0x1b3c0014a059196)) (q (w 0x3dc00546cf8da2 0x190431546d181fa 0x2826267856e940f 0x282e17582ed1049) (w 0x11a506c943066d 0x10260d889e70812 0x99c507c3890761 0x284e0c6818f1423))))) (q (q (q (q (w 0x22ca50ac1470a79 0x11f41dd4a178ae2 0x1b9e373873e88fb 0x27b439fc2f11401) (w 0x35c0b949ed8a1e 0x286617683a69403 0x16262c487cd0cf1 0x1d3250dc5b30cf1)) (q (w 0x72c4f346e38dc6 0x1b8c3db41cb8382 0x18fc1a686ac8dc7 0x16cc23b86128e9b) (w 0x25f62ad897c8f6f 0xd2250ec4d70cc5 0xacc3564a1f83d6 0x150c31f86ac9443))) (q (q (w 0x28961ed800a9447 0x1abc35482bb0cc5 0x28a613f8334944f 0xa62515c4d10971) (w 0x66c1634a2d8566 0x28c626d86ae945f 0x162623b85b30b11 0x22823b1c7d30ec5)) (q (w 0x26c445c4a338c82 0x28d604b800a9363 0x201251bc36b0d59 0x90c51cc8510482) (w 0x236c51c4a3b842e 0x28f6178888e9473 0x31415b84d901a9 0xade1ff83e281ab)))) (q (q (q (w 0x150251fc4f909ea 0x1f3c3d14a41895a 0x290e14d82dc8f47 0x2916011802709f1) (w 0x118a523c4d50775 0xeea524c01f004e 0x10341dd4a4b883a 0x82c1c14a4d89ae)) (q (w 0x29461ed84f8949f 0xeea529c18d0659 0xae43324a55899e 0x19da52bc6830d16) (w 0x84c2f94a598a0a 0x9ba52dc6a90d5a 0x8da137c271031a 0xab41924271840a))) (q (q (w 0x1a1c0e885d694bb 0x70c0d94a5f8d06 0xb84531c2dd14c3 0xc4fd875494cb) (w 0xc401687558766 0x43c08880cb018e 0x299e2ff859093f7 0x9de13b827d13f9)) (q (w 0x29a635282bb0ccd 0x18da535ca670c6d 0xa441704a6d8b16 0x29c6148834a94df) (w 0x62a539c3690691 0x17dc2c846f58dea 0x29de1a686ae94eb 0x17e43fd8241108d))))))) (q (q (q (q (q (q (w 0xaec1c54a799472 0x1b344484a7b8d4a 0xffc1f04a7d8d7e 0x265e4cb858287c3) (w 0x15ae2b583b90ad9 0x13d22b6c7970f75 0x14540794a7f895a 0x2a0626d863481e7)) (q (w 0x1a0a541c4ab0a7a 0x1a1a542c5d10a2e 0x13d2543c68303a2 0x62a544c4f907fe) (w 0x112c05346d98db2 0x10fc29e4a8b8886 0xa4431e4a8d8a82 0x2a461828988951f))) (q (q (w 0x19da549c28705b9 0x1904480c6b91202 0x240e4818582952b 0x14ac54bc77f0fc9) (w 0x15c435f85490d72 0x105420c87549533 0x2a7610986a89537 0x14f429d8063084d)) (q (w 0xacc3188662953f 0x2a8e0a383469543 0x11ac22a89b50afd 0x13944bf8586954b) (w 0x12742488754954f 0xacc15d83448923 0x143c47c86789553 0xf6427c48f98b66)))) (q (q (q (w 0x14b44af85829557 0x15b62b68794955b 0x114a3cac2910c6d 0xd22557c587136a) (w 0x23dc2c14ab1869a 0x11ac30647738ee6 0x2ace234858691ef 0x1dda55ac50f0b05)) (q (w 0x1ae23f5c6b90fd6 0x155c4814ab78fca 0x2aee2a489029573 0x1ae43ec87db0fc9) (w 0xeca3edc6990fb3 0x23fc2bf475d8eba 0x1e5c3bb47e18fc2 0x1f9637387ec8eef))) (q (q (w 0x1fb4398c7530e61 0xbc447fc6b90592 0x9427a4abd81c2 0xd5c19a4abf89e2) (w 0x2afc1f184f09583 0x2b1623586109587 0xb74563c0230365 0x63c5634ac985b6)) (q (w 0x1612563c2db05ba 0x134452f4acb92be 0x243e48786b8959b 0x138a567c1c905bd) (w 0xb6a568c79112f6 0x2f416e4ad38616 0x195c144863695ab 0x1d663ac83b295af))))) (q (q (q (q (w 0x1aa256cc5c70d05 0x19fc16e4adb8ca6 0x2b7e0e385d695bb 0x15fa570c63f0d39) (w 0xeca571c4e512fe 0xacc333475b8eb6 0x1eb2572c6350c7a 0x1f343394ae783fe)) (q (w 0x1f863f086b895d3 0x161a575c0890015 0x1e5c3c249b7936e 0x2bb60a585408f0b) (w 0x1f9619a87e50d71 0xec2577c10111e9 0x2a5c2964af1869a 0x7441d84a978d72))) (q (q (w 0x2bd61ec84f095e7 0xe9a57bc3bd08ad 0x8c16d4af985d6 0xc3c3434afb85ba) (w 0x24de0e2893695fb 0x28e24e7c0b5139d 0x136c5344a398736 0x23f636188fc94d3)) (q (w 0x29e239fc6c50e7d 0x1b244904a798736 0x24ce1c689329243 0x23ba498c38f1261) (w 0x1b2455248ef8d8e 0x249e4938928954b 0x2a9a494c6c513d9 0x1b344cb49ed8ae6)))) (q (q (q (w 0x2a9e2ba8aae932f 0x2b8a557c5711575 0x15c45564abb8ae6 0x271636089c495c7) (w 0x24aa47cc6c511f1 0x1b242c4492b8d8e 0x1b6e36d80028b13 0xa36ec6dd0005)) (q (w 0x1b5c00146d38da6 0x14637680508007 0x62a36bc7030315 0x1c2c0c546ed8e0e) (w 0xe663a183988317 0xfea1d9c7570765 0x1fb435c43fb8ec2 0x1ae63f486b88e07))) (q (q (w 0xfea37bc7cf0ded 0x1f8c02843fb8f9e 0x1be63cb86f880a3 0x1bca37fc7970dfd) (w 0x1d4c37d46f38ea6 0x1c063a987008df7 0x1d7a383c7d30f35 0x1f4c387470b8fa6)) (q (w 0x1c463e987108e1f 0x1b4a1ccc7d30731 0x1f541d946d38faa 0xe3e480028767) (w 0x1d62376c7c90dd9 0x1e2c37547438f92 0x1d4e3c5876c8dd7 0x1d6a36dc78b0db5)))))) (q (q (q (q (q (w 0x1d1438b47578f16 0x1cd63a287348e2f 0x2a8236ec7450db9 0x1b04499474589a2) (w 0x1d6e2ba8aa48eb3 0x2aba3afc6c5124d 0x4b456047618d7e 0x1e2e169893e8edb)) (q (w 0x1bd23cbc3530745 0x7aa3cdc5b90b76 0x2f453247c980c2 0x27dc1a347cf800e) (w 0x2406089f88fa7 0x1f8e37487468fab 0x14fa3f4c6e30c21 0x133c54047ed8842))) (q (q (w 0x18dc268863c924f 0x27de09a83469267 0x2ada1aec35d0dbd 0x2f425b4a818efe) (w 0x2a9606184b69543 0xe92557c05d03d5 0x1f8c1d347e98fd2 0xe9c47686789583)) (q (w 0x2bfe247863891db 0x1c0a64b0184ea 0x29b613a8a6c9607 0x2c1614980f705b9) (w 0x1aba583c2751215 0x123c2714b0986d6 0x3ec081800a9617 0x2c3e247853c961b)))) (q (q (q (w 0x29c2588c63f0c69 0x13e23e9c2910fa6 0xf7427c4b138962 0x1f41e58456962b) (w 0x2a6e2508a9a8797 0x1a7258bc7510745 0xc7c0c94b198fae 0x1f8c1d14b1b8632)) (q (w 0x2c7e26886ac963b 0x64a590c0e109c5 0xc2c0c94b2384ce 0xe8c3a68676964b) (w 0x1de43b787510f96 0x178c3ab87ae964f 0x1e9c2e145e38402 0x177c37a45c38daa))) (q (q (w 0x197452d47af8bc2 0x2cae32e86a89653 0x184a596c48f09e9 0x1f3a597c3a70dc6) (w 0x9d41a347cf8186 0xef427c4b318246 0x1f8623587e09667 0xeea59ac0ef09e9)) (q (w 0x64a59bc5630aca 0x12ea59cc26904ca 0x2cee27b84f1017a 0x116259ec0ef09ed) (w 0x2cfe1e484e50022 0x2d0633c82a90c9d 0x2d0e32c84a70c69 0x13da5a0cb410ce5))))) (q (q (q (q (w 0x196c31b4b4581ea 0x10cc2188452968f 0x13400886dc9693 0x128a5a5c45708a6) (w 0x2be27084e5015e 0x289a251c441084d 0x2a5a6c6a909a2 0x1e242ac4b4f817a)) (q (w 0x13420d45598e86 0x2c52026c45708a6 0x10e4573441b8206 0x114e2d9860d0c26) (w 0x2c423a1c6df0f55 0x253c2c14789891e 0x482573c69d0f57 0xdcc0f54b11939e))) (q (q (w 0xdac1a44b158696 0x2b46568858296a3 0x2b1e3338935158d 0x13da5a9c353132d) (w 0xabc14c4b5587ba 0xb225abc34b0692 0x64a5acc73104ea 0x1d1c1d34b5b8386)) (q (w 0x2d7e09d834896bb 0x2d8629f80c10971 0x254a5b1c0bf05b9 0x187a5b2c3550fc6) (w 0xf1c2704b678bba 0x2dae337869c96d3 0x12e43eac0c30fa9 0x2dbe2ef860c96db)))) (q (q (q (w 0x14fa5b8c48f0c55 0xad45ad4b73884e 0x2dd614882da96b7 0xe8a5bbc3730325) (w 0x1a123a6c9010e9a 0x3fc5aa4b798c7e 0x1343b1870896f7 0x1b96372891c8ec7)) (q (w 0x1a7a5bec30f0761 0xd5c2c2894f929e 0x179c3544b7f8aae 0xb7c156829a9703) (w 0x3f40d68b8385c2 0x2e1e27d8686970b 0x2bda5c4c2e3074d 0x2bde0b984f700f2))) (q (q (w 0x2e2e28b85130775 0xeea5c6c10316a9 0x238228ec51f0a3a 0x295a470c4d50886) (w 0x1a1a5c7c3b70b9a 0x2d8429d4b918cca 0x2e4e1aa83a296c3 0x6ba5cac35512a5)) (q (w 0x16bc01181c305aa 0xc2434241af89ee 0x6bc3454b978cbe 0xdbc35641af87aa) (w 0xa3c1704b998cbe 0x2e762d8859a9737 0x19925cfc3090d0d 0xe043574ba18576)))))))) (q (q (q (q (q (q (q (w 0x2e9618981929747 0x172c5d3c3130d15 0x203c07088409753 0x2a6e24a8a9a9083) (w 0x1fac5b4c49b16d1 0x2b7656e86368fd7 0x187a5cfc657173d 0x16122f5c5eb04ca)) (q (w 0x110429d4bab8ada 0x157456d4bad8892 0x12b45d68b8a975f 0x2ec622183ba975b) (w 0x18e25d9c291068d 0x2eba5dac657051a 0x15a25d6cb8b175a 0x194c56d86ab06ea))) (q (q (w 0x2ede2f486aa975f 0x25f41dd85e715b5 0x2a9431b4bb98956 0xda41d84aa58c6a) (w 0x2ef61488ac89777 0x2efe2c787070dad 0x175a5e0c0c30015 0x197452f4bc3839a)) (q (w 0x171c0d94bc5876e 0x140c5904bc78b9e 0x2ca659483ba9643 0x2cae4be8b2b0775) (w 0xd1a5e4c4770b09 0xb8c3444bcb8176 0x2f3615d83468d13 0x18425e7c63f0d19)))) (q (q (q (w 0x5c1e74bd18ada 0x1a7200bc4e309c2 0x1f342c143cf8c82 0x256e1bd895a8f9b) (w 0x1b7a5e9c3b70ad1 0x19325eac247049a 0x291a5ebc7570f8a 0x35c5854bd9887e)) (q (w 0xaac2638bd69617 0x12c407d84f497b7 0x129c32a863497bb 0x1a7c5ed869897bf) (w 0x11e623c847c97b7 0xd2a23ec4b109e9 0x10fc52a4be1852a 0x2f8e3ab87c494ab))) (q (q (w 0x2f96306856d0b0d 0x12ea5f3c5010b0d 0x2f457a4be9899a 0x161a5f5c3d909ee) (w 0xb40864ae995d2 0xee42f38a2697db 0x2fc617a86de97df 0xe9a5f9c3b90be5)) (q (w 0x1d1c2c386790c16 0x1f9c374895511d6 0x15b4309460b923a 0x2fde23b892117eb) (w 0x2cf25fcc49b09c5 0x126c27045158a2a 0x2fee2d98612967b 0x1a1a5fec92d068d))))) (q (q (q (q (w 0x197c3424bff8cbe 0x98c1338b1b0326 0x1aa447086829803 0x300e1318b2291c3) (w 0x12e2602c5e91635 0xc7c3454c078186 0x302e10786aa9813 0x253e2ab894f0b05)) (q (w 0x1a14606c4d70cc9 0x11dc5e88920981f 0x2b9e2ab8ae697a3 0x18a424c82c30501) (w 0x1e7c392858d0c4e 0xa063d786df0dae 0x126632486470f5d 0xd5c2df85bd0501))) (q (q (w 0x19cc47e836306c2 0x190434e86990cee 0x26043c687bf0d6a 0xa063c888eb0f1e) (w 0x19e2313c20303d5 0x191e35a85bf05fe 0x2d3a608c12d0a59 0xf6c27b4c138046)) (q (w 0x1b5c38881e0982b 0xa9c05580cc8e23 0x6ec0fe810b0992 0x254c0ae815b0a5a) (w 0x1d44380877d0746 0x2ae1a987990f1a 0x7f421b84c90e19 0x3360ae815b0376)))) (q (q (q (w 0x12bc27c845f0a81 0x57617e88688217 0x2e520fec0ef1021 0x7f2153c54912b2) (w 0x7f6434885f0a1e 0x64a21bc3570d3d 0xe8a1b6c37106da 0x1a72264c2f506b6)) (q (w 0x1c361ad83a30552 0x256611d823f0dad 0xe8a5a9c54b16a5 0x62a60bc34f05e6) (w 0xd2a60cc23b047e 0xd2260dc349055e 0x152c5714c1d827a 0x135c2668634983f))) (q (q (w 0x308e1ba83489843 0x19ca612c241054d 0x133425b4c278c82 0x30ae15786ac9853) (w 0x1dc659e849b0ee1 0x2a82616c0bd133d 0x257c2954aa1899a 0xa341a2495f8b06)) (q (w 0x30c64da8454985f 0x148e29183b70a49 0x1e42292cbe31681 0xfee018858707f6) (w 0x23b25a0c295068d 0x18da476c2430b66 0x264a5f1c28d0cae 0x2fc1a24c3386d2)))))) (q (q (q (q (q (w 0x11742084c358692 0x15742a0842708be 0x11a22ec53d12fa 0x118a08fc11f039e) (w 0x14f222fc3db011a 0x304c27b4c3792fa 0x164431e4c1389e2 0x30ee39082209873)) (q (w 0x5ca21ec43d090d 0x254a61ec0f90282 0xabc1c54a0d941a 0xd2a620c20b187f) (w 0x25e41d34c4385ae 0x31165f484f692f3 0x2ec2623c0bb0015 0x2ec62a0853f099e))) (q (q (w 0x18f431a82b3052d 0x312e10481929893 0x18f2626c4af147d 0xacc31e4c4f895a) (w 0x27f2628c4ad0c6a 0xa5c31e4c5383ea 0x2d5a62ac4ad18a2 0x143c2c44c5783ce)) (q (w 0x31664e188768b13 0x25e262dc60113e5 0x133427b497985d6 0xa6262ec3db14a2) (w 0x317e1a4834b06ce 0xb8416f83050535 0xf561ea83ba98c3 0x6cc0c781c31485)))) (q (q (q (w 0x25dc50b4a439706 0x1aac224856898c7 0x18dc19e8c658d5a 0xcd439d862a98cf) (w 0x219443b88c904fe 0xa6c16e86b70e77 0xd3415d863f0cfe 0x111435786a9144e)) (q (w 0x5fc0234c698776 0x6c41c389e702fa 0x10220d8c18f0322 0xe240be817f031a) (w 0xeea0d8c1b1070a 0xc3c0c4838588f6 0x24e416e811d0a4e 0x219413f88c8870f))) (q (q (w 0x254c3a38737066a 0xcd223dc9c30486 0xe1c3a382750e6e 0x1acc4e1847b12a6) (w 0xacc342447b8d6e 0xe1c1878adf0536 0x24e40be85271706 0x72c18f83b0870f)) (q (w 0x149c1c381b10812 0x91423d888902fa 0x17f42fc83851006 0x14e4231893918d2) (w 0x51c09b84ad0a6a 0x13dc528848f142e 0x318c0038c5d07b6 0x21dc62d812302da))))) (q (q (q (q (w 0x316c4278a17028e 0x16220d8c5f9118e 0x5fc40141cb85e2 0xe1e1218978870b) (w 0x13bc25289eb08c5 0x5e44d5853f0a82 0x6c40b980ff01f2 0xe1c40f4409942e)) (q (w 0x213c35b86b30336 0x35c07784091112 0x21940d88c5b02e6 0x2192204c1b1125e) (w 0x18aa23dc1b1125e 0x1cac13f85898f82 0xd1c166887712f3 0x197c35282e30532))) (q (q (w 0x232c341868b0c7e 0x101c40188c90396 0xe1c444817f091a 0x150c30286b70d66) (w 0x213c4b5881f0336 0x3bc07c80d718b6 0x123c27584ef08c6 0x108c520853f0a82)) (q (w 0x11ec20481b1125e 0xe1e390821e8397 0x3fc00581cb142d 0x9fc16341cb81f2) (w 0x6c40e581728813 0x72e15986aa8363 0x6c60d885fd1179 0x87a23dc24315f1)))) (q (q (q (w 0x98c5dd448d8e32 0x6c42fc88c68d67 0x102c20084f68363 0x6c60d889f28e33) (w 0x2a1c15a83ab0649 0x1a945d049e78d0e 0x13d401082b693d7 0x7c5c142b789f2)) (q (w 0x1740f74af99486 0x318e320867498b7 0x2a634c7190ba5 0x5c40b78a170216) (w 0x6c44f98099012a 0x6c629384f48217 0x27ce12083550749 0x42e2b9810b114d))) (q (q (w 0x285e0a080bd02e5 0x31ae09b85610a7d 0x14fa58acb15068d 0x31b657684b9099e) (w 0x240824c6f8846 0x1b440b94c71800a 0xb6c07e8c4698e7 0x133c25c4c7585be)) (q (w 0x31e62c8863698ef 0x31ee1dd84ab186d 0xedc2ad8b1f186d 0x6340e08a0e963f) (w 0x3f40d9818f141f 0x1a1263ec2dd05b6 0x84c0c94c7f89ae 0x320e31085929903))))))) (q (q (q (q (q (q (w 0x64a642c40107c9 0xffc1f24c87842a 0x1a403589fc9913 0x49c063815a80d3) (w 0x56e329879480d7 0x1fea645c3c708ad 0x269442d4c8d88d6 0x11ac5f248f591ea)) (q (w 0x30c42c349a58d92 0x213a5f2c6c908d6 0x11ac2c34a2f945e 0x1b2447b4c318d92) (w 0x152c565852e91ef 0x1c52647c6b70d6a 0x150c58447158db6 0x8140f64c918bba))) (q (q (w 0x32560a3834a9927 0x6d611b85ff0369 0x2b8a64bc50115c5 0x24c51a4c998936) (w 0x326e1cb8864946b 0x78c0c94c9d909e 0x32864a58348993f 0x328e29a84cf0975)) (q (w 0xb82652c17d1111 0x24d2653c1a901e2 0x5ca654c6371266 0x2cd2655c0e7027e) (w 0x1f3433b4cad823a 0x7c04d81b28f9b 0x32c62808882995f 0x32ce1a58205068d)))) (q (q (q (w 0x220a491c92310d9 0xd1265ac887078e 0x152c5d54cb7856a 0x32ee4da85869973) (w 0x325e35a849b192d 0x12da65ec37313c5 0x28c43314cbf899e 0x11242fd85f29463)) (q (w 0x250435686ab03d6 0x17cc2fd81ea9983 0xee426d86af0412 0x17fc43a4cc39982) (w 0x1e343b38457078e 0x11b443885010b0e 0x26c3fb8b3510de 0x5cc0bd811d00f2))) (q (q (w 0xc5443e86b70d6a 0x30c6528843071a 0x327c1a54cc5851e 0x331666282e0998f) (w 0x32944218cb30325 0x33141688311060e 0x944236889a9967 0x1d444aa83a90b0a)) (q (w 0x1ad434e87df0fba 0xe3443b47df8d6e 0x32cc6638ca51993 0xc441838cc505a2) (w 0x331604b81729967 0x32ce65989a10016 0x212a663c5930b5d 0x332e2a1854b0a7e))))) (q (q (q (q (w 0x32941c88cb3109d 0x32941c788649967 0x64a659ccb3199b 0x4546594ccf8646) (w 0x32de1568cb69967 0x33460e481c3046d 0x2282330ca310cc1 0xea42c2835f08da)) (q (w 0x1e1c3be87510f1a 0x226a3c3c6b70d6a 0x22ba518c46d08ee 0xd7c46c88d7192e) (w 0x16143cc87510752 0x14b42478b351462 0x200c35b86b50f0e 0x152c41f47879072))) (q (q (w 0x1e1e3c38cd38a92 0xd7c2ab86410fbd 0x22e441a87ff116e 0x198435587871176) (w 0x3b4091814714de 0x18fc358887e8f0f 0x161433a835f0a86 0x1d444aa88eb0752)) (q (w 0x184c3de87bb0f6a 0x1fdc41685b308ee 0x1e1c43e887910ea 0x83c12b8175023a) (w 0x17fc30082390416 0x1ad40d485fb046e 0x32941c682e30d6e 0x333418a83071966)))) (q (q (q (w 0x1e1e0a188768d63 0x2c3dac13f10ed 0x2eac30947878f0e 0x21cc2d984770a96) (w 0x21e443a87f7105a 0x4fc098814110fa 0x1ef61c686b70d6a 0x184c4168cb910e5)) (q (w 0x16cc23b8133028a 0x21e443a87f70016 0xe3435b86b510fa 0x1ac43c347bd8f7a) (w 0x1ac66598ca5071a 0x32941c687b51965 0x1ac404b80930016 0x1ed620d82b68d63))) (q (q (w 0x32943efc391109d 0xc4418381930d62 0x78c42746b1999a 0x1ac40c983911757) (w 0x329466683070622 0x1ac6652838d10ee 0xb84013811d1825 0x18409f83410016)) (q (w 0x12b40a64ca581da 0x329c14d8175195a 0xf8a653c307000e 0xb840d58cb38c02) (w 0x13e427a83ff017e 0x32e6080800b0182 0x1ad44908c8d0b0d 0x9145e84c8d8d6e)))))) (q (q (q (q (q (w 0x2992666c6b70d6a 0xb8465c8cd58b5a 0x2c06084f9017e 0x6ac04e4cb98202) (w 0x2aac6574cd7856e 0x33661ca884e995f 0x222260fc6b5183d 0x32cc0d94cc99992)) (q (w 0x32ce49c84f7127a 0x24e465984cd0a4d 0x336e2d989a49967 0x20f441b883b1062) (w 0x22d466d88b099bb 0x337460f88b9112a 0x48c0d585fb0d6e 0x212c60f882899b7))) (q (q (w 0x177466d8787072a 0x13a42318193042a 0x154099812309f6 0x70c659848f028a) (w 0x40402d806100c6 0x143c60f4cb38d62 0x20b4439887d19bb 0x48c42783951026)) (q (w 0x16cc235889e99bf 0x1e943c6859b0b0a 0x1ad429687830efa 0x143c4064ce18d6e) (w 0x152c6704ce3907a 0x22e4287881a99c3 0x33866718ce119cb 0x177466d88e311d2)))) (q (q (q (w 0x18042fd8193042a 0x13dc1de8cdf0356 0x48c358848f1966 0x51402a813300c2) (w 0xc1418781c3032a 0x32e466483ab075e 0x180451f4cb38202 0x3354664c1010356)) (q (w 0x4041688cb309f2 0x335666c87869967 0x203a421c8431245 0x2154425882919ba) (w 0x64c12b81889247 0x33546688237075e 0x4cc65982e1055a 0x1ac465c805b00c2))) (q (q (w 0x1c642ec4cb38202 0x1ad423689b69973 0x8d417049b78d6e 0x4b460f4cd58186) (w 0x17fc66a82b699b7 0x24bc049800b0136 0x336a659c1011966 0x212c414880f0a1e)) (q (w 0x26da66ac39510aa 0x11dc47c4cdb8a1e 0x32cc66c887699bb 0x1c642fb85da9967) (w 0xb8431985af03a2 0x2e140d6841b07ba 0xb8266fc0070202 0x210c19681a9055a))))) (q (q (q (q (w 0x1fc4db4ce78d62 0x25c0f6823699d3 0xc2c0e481c31086 0x149a675c005031a) (w 0x13d427c84d707ae 0x53453384ad0c6a 0x1c002809702e6 0x123c2568cd499db)) (q (w 0x104c26a853a99df 0x11b45538527029a 0x211c1de83d702e6 0x13d452884f90f6a) (w 0x203c3f9850f19de 0x5fc1ca8ced10aa 0x1ac435a887702f2 0x33ac6738c61000a))) (q (q (w 0x1ed665980070202 0x1fcc4268cdd10a1 0x2dfa630c855101e 0x1774423885708da) (w 0x287430f85f90d5a 0x20a43f98c610a6a 0x23c41ca8cd519de 0x5e41d7817f0756)) (q (w 0x5cc24784cd10ee 0x9c00f8a451826 0x339c18287b50352 0x1adc35a8cdf1972) (w 0x1408086b105c6 0x47a3daccb319d6 0x47e27b80290a2e 0x10ac104848b1221)))) (q (q (q (w 0x299c3008bdf03da 0x24425bfc2370bf6 0x83c5338bdf0856 0xf5c5bf82730916) (w 0x47c0b2813702c6 0x25c0b980050312 0x13d433f863482c7 0x5340bb816284e7)) (q (w 0x18045338273095a 0x25c5c181730bf6 0x1ed418788430352 0x32cc002800719d6) (w 0x216a0b1c6b10202 0x1ed6492886d0726 0x21dc488c39310c9 0x152c416492582c6))) (q (q (w 0x13ec1de89b696ff 0x27ea659c4f509f2 0x12c451f4cd581ba 0x339e66881b499bf) (w 0xc9415682b50685 0x33ae66881b5075e 0x4040b6800b03ce 0x28d449286b101fe)) (q (w 0x29140138c4499db 0x33c61c7888899df 0x33d61c28cf390ca 0x200c67bc2570325) (w 0xab41a08cd1046e 0x33d400581a905c2 0x28d467681730286 0x35427a4ced924a))))))))) (q (q (q (q (q (q (q (q (w 0x5cc047880281ab 0x2494676813f01f2 0x33d607f8cc499db 0x2c25789e51879) (w 0x27960f3814719ea 0x30f607c823302e5 0x24940f38cf50016 0x207c66e88c699f3)) (q (w 0x24a267dc8bd1196 0x6a41704cfd8c82 0x79c3938cf319ff 0x249467c834102da) (w 0x17ec58d8cfa99f3 0x1ac417186b70bfe 0x33e44928ced03c6 0x24c4978cea99f3))) (q (q (w 0x622675c0050286 0x27c0058cf5026a 0x249467c8ceb19da 0x6a411b4cfb8d62) (w 0x2b8a680c00b012e 0x307c35a883f0a92 0xa6433f8c671166 0x123c27d84cd0652)) (q (w 0x9c6098cb7068a 0x48c0a38a67148a 0x25c67a8cd1046e 0xebc68083ab02f2) (w 0x1ac44928ceb19f6 0x5bc1a44d0399f2 0xeac6808d0319ce 0x33e46758cfb075e)))) (q (q (q (w 0x2262673c6b1124a 0x5cc03c809b1966 0xd0c07c80c319da 0x249467c813f0756) (w 0x32cc4a84cfb99ce 0x335c5cd495180f2 0x33b404f8951000e 0x5cc04d8cf919d6)) (q (w 0x339c07c8925027e 0xd2a04dc6b119f6 0x339c09f809b0186 0x2baa04dc92519f2) (w 0x1f7c444409f810a 0x2222659c09b12a3 0x51c1a44ce78722 0x174010800a99d7))) (q (q (w 0x2c52282e099db 0x33b449781430682 0x335a676c10109f2 0x5cc0e18caf02ee) (w 0x4fc1478b9b01aa 0x40467680070012 0x32cc1878c9c81ab 0xe5c4274caf8136)) (q (w 0x33b6010817299af 0x5ca67cc299068d 0x34066238cfb813a 0x6c2676c0ff19d9) (w 0x6c61da83b90976 0x200c40f8cdb1195 0xd2266dc6b11132 0x2494005814303ca))))) (q (q (q (q (w 0x33e2681ccb30756 0xe5c43049f593ea 0xc140c94cf99096 0x26c64e4d058616) (w 0x340e6598d031a0a 0x327409f828f068d 0xeac04d89251a06 0x26c4274d039966)) (q (w 0x32a40d685909a0b 0x3112683c29114de 0xd1c5228027028e 0x311607f800705c2) (w 0x334c41a85571175 0x22542878ce89a13 0x342e40d87ff1172 0x143c335862b1045))) (q (q (w 0x227c23688088cd7 0x1e342cd85850cd6 0x1df410e87a50f86 0x336c47187830f02) (w 0x34246858ae30a5a 0x13dc1de8ced0246 0x1ad425d84cd16aa 0x1c0bf86b10d6e)) (q (w 0x3fc6838c4504ea 0x32bc0bc8d051936 0x249465983ab1a06 0x15bc5b9421d891e) (w 0x33b427b8527076a 0x1ac410e8147094a 0x5e468180ff000a 0x8766598925195e)))) (q (q (q (w 0x2272335cce91005 0x19dc33587819466 0x2312335c6b51196 0x23ac33547838f36) (w 0xef468485830f22 0x35427c84fb19d6 0x1adc35a821d157e 0x341c0bf86b105c6)) (q (w 0x3fc0bc8d051936 0x32bc65983ab1a06 0x190446440d5924a 0x202c3208806843b) (w 0x1adc35a87cc8cd7 0x28ce287881e8f4b 0x317449781470975 0x341c06a8a510132))) (q (q (w 0x32bc4928d051936 0x35668180ff000e 0x287429384d50d59 0x2afc27c8a6f07fe) (w 0x8245844c45948a 0xed41a285690326 0x133425d85270522 0x1d143564cdb800e)) (q (w 0x9c53782e11946 0x311466d84f719da 0x3fc003830b060a 0x248c0918a1e988b) (w 0x13542b44923891e 0x1aac3568abf0892 0x152c3d2863f1246 0x203c41488550a1e)))))) (q (q (q (q (q (w 0x31141958cf91936 0x32bc04d86b105c6 0x1465983ab02f2 0x215649280d51a06) (w 0xd1c27c87451981 0x21540a38ceb19da 0x340c00280ff01aa 0x32bc65989250756)) (q (w 0x215614c834a81ab 0x2142491cc2115c9 0x64a492c867072e 0x194c3554a1f8406) (w 0x1dce3b98bf8988b 0x32be35b86b515a1 0x1eec22b83ef0c25 0x29437786f10ece))) (q (q (w 0x11bc35b86b50062 0x1fcc1cb87f48ddf 0x106420a84909967 0x33a61158cb699b7) (w 0x1ab435584490be5 0x34161b783449a07 0x218a683c3c7136d 0x2bfa685c887071e)) (q (w 0xe3c4424aff8c7e 0xe3c4354d0d90c2 0x22c11b4d0f9122 0x15a2045c25b0346) (w 0x136c59b844312fa 0x344e2058ade9a23 0x1a2a68ac6850d0e 0x135c1db8d1795be)))) (q (q (q (w 0xca68ccd150cca 0x62a007c3f7001e 0x2940fb800f0dd6 0xed4245400f8146) (w 0x194c25d40338912 0x7de1dc84868147 0x183a1fbc46b0b09 0x122e12184898b66)) (q (w 0xec2375c3751839 0x34443574c1d86d6 0x17dc2ec4d118d56 0x12141dd45d98c3e) (w 0x346e09e853c890b 0x12ec59d800707c5 0xdfe1bf86ac9a3b 0x176a68fcb8b1851))) (q (q (w 0x74634081d10816 0x1bd22edc7250dad 0x2eea018c031005e 0x17f42eb4725861e) (w 0xbac5604d218bf2 0x3f40054d238d9a 0x349e187868a9a4b 0x34a628085031049)) (q (w 0xa6a695c50f1031 0xacc3188d2d8186 0x34c61c688889a5f 0x34ce6948d2b1159) (w 0x2b2c6084d35861e 0x1ad441e854b08ee 0x6546704acb8d6e 0x13d416f83bd091e))))) (q (q (q (q (w 0x232c695816309ee 0x13ec69488e311d2 0x338634e88cc82c7 0x1ad41fb878f1302) (w 0x140c4494d2b8d6e 0x34ac4634d37902e 0xd341bd8d091a6e 0xacc27a83b10326)) (q (w 0x18fc69781a1045a 0xc3c57e82df05ba 0x13ec0bc816d02c6 0x17fc2fd86010246) (w 0x34ae15982da82c7 0x34c4488832f02c5 0x26c18788ac82c7 0x51400581a905be))) (q (q (w 0x140c69cc16d0282 0x34a440c4d3b8a1e 0x6a416f809b061e 0x5b40a081450016) (w 0x1ecc3064d3b9a76 0x244469d81629a7b 0x100456141639a62 0x24c4b44d3b89e2)) (q (w 0x4044978cf509ea 0x3506281881e9a7f 0x58c69f8d43914e 0x34d269fc4fb1222) (w 0x24c5e0409b8136 0x24bc67a84f505ba 0x8d416f4bc18202 0x9c41c44d3582e6)))) (q (q (q (w 0x194c4c88271875a 0xe2616b82b30536 0x264632a84b71871 0xec26a2c5fb1a31) (w 0x26446a282bb045a 0x5e41c482db0356 0x34d407b8171065e 0x58c5e08d3315fa)) (q (w 0x34c469f89110136 0xdec0c9499189f6 0x197c11683b11a7f 0xe2416d81a11322) (w 0xcbc69a80f702e2 0x2f046998afd02f2 0x244469881630136 0xdec1d8409b89f6))) (q (q (w 0xe260c9816384aa 0xb7c16d80bb0535 0xe5404d884e9323 0x34d60be88428137) (w 0x223c28085151105 0xed420784030d16 0xb7c0d081a90086 0x223a6a3c0ed09f6)) (q (w 0x137459a86871962 0x351c09089cf09a6 0xb7427d817b02ea 0x5f435887b501da) (w 0x26c1c6832f1a6a 0x1ed635f8c248137 0x1a2a4e7c98d125d 0x275a612c4f10802))))))) (q (q (q (q (q (q (w 0xf1c4f649d781ee 0x13ec3458d329963 0xd240f38c469a6b 0x14f46844d47868e) (w 0x242447e4d498a86 0x219c235885c9213 0x25961a989649a97 0x27aa550c4eb1541)) (q (w 0x30465149eb89b6 0x2e563608b949947 0xf3a2f5c4830bd5 0x15dc5fc43cf8d76) (w 0x33fe0818cfe97f3 0x13225b4c57916d1 0xe3460b44c98d76 0x26962ba89a4982f))) (q (q (w 0x122a1fbc6c907ed 0x1b341d1448b8d86 0x309628b8c249a9b 0x1faa5c2c0071709) (w 0xe345a947eb8af2 0x27ce1c889f296a7 0x1ed223dc38f08f5 0x1b0c48447b58ae2)) (q (w 0x2a5635d8a949213 0x1f8259fc57b167d 0x15c415347e18d92 0x2f463648bd0854f) (w 0x2b9a386c6c10e19 0x11d41fd4d4f8d7e 0x2d961c68b6487f7 0x2ba2630c10b18c1)))) (q (q (q (w 0xe3c6914ae98d8a 0x23b61c888ec9a47 0x2c9a6a8c6cd1205 0x15d46184b278d8e) (w 0x2ae04d80aa9863 0x2cf2590c5731641 0x15d41fb4b3d8aee 0x2d4e2b88b5287ef)) (q (w 0x27ca5f2c57517c9 0x2462b49f38d82 0x11ee365847a98af 0xa9a3f0c5750fc1) (w 0x15dc3b842a78d9a 0xfee28683fa8ee3 0x23b25b2c6c116c9 0x1465348ed8d96))) (q (q (w 0x114e3618452994f 0x239a055c12d0155 0x8242f94d5386a6 0x11b403f84569aab) (w 0x2eea6abc573078e 0x14dc2144d598656 0x199c31b453780c6 0x6a45c14d5b9266)) (q (w 0x324e64982369abb 0x115a6afc49b183d 0xf2635b807d0792 0x26dc4f680791401) (w 0x150c29e4a018d6a 0x336e66d852e9ac3 0x15546b1c2010de9 0x31c0ac81570aa2))))) (q (q (q (q (w 0x4b464c4125824a 0x2c0a0abc09b0d6a 0xcac1d84159800a 0x5fc23b87f49607) (w 0x35964aa85829933 0x253e35b86b5129d 0x359e18283770761 0x35a6450846d1015)) (q (w 0x35ae3f8846d1061 0x35b604d8357129d 0x166a6b7c3050761 0x1e7c2c74d71878e) (w 0x1e845a58b690b3a 0x2aec3c687670ede 0x2d2e35b86b50afe 0x336a6b9c97702e5))) (q (q (w 0x336e35b812d0a96 0xb7400580c3147d 0x2fc14d4d7581aa 0xa6c00381b29aef) (w 0x22841e388c49af3 0x35f60b882de9af7 0xe546bfc5fb109d 0x360e1f184f69b03)) (q (w 0x2b9a6c2c01d05bd 0x2e92573c6b70d6a 0x6ac68a4ba58612 0x36261e38a009b0f) (w 0x5cc16e82b31aed 0xc3c11a8d7c9aef 0x8d61ca884f1222 0x212c0abc54b02ad)))) (q (q (q (w 0xe5441488531092 0x68469f8d449afb 0x28ac29e8d7d0bfe 0x27ac080816d01ee) (w 0xc3c19789911aee 0x27ae15d81791222 0x161c6468a311009 0x22ba6a2c6b70d6a)) (q (w 0x1dbc271883315ce 0x123c35b8d450f1a 0x35c08082d70c7a 0x3382573c9110136) (w 0x1e3c4c086b51a12 0x2b9c0b989771a8a 0x9c43008a670352 0xaec4f58653109e))) (q (q (w 0x26c1ca832f0c7e 0x5fc11a834d1222 0x3084290423582f2 0xb7c0c781011322) (w 0x17fc5338d870bae 0x2bf442786850816 0xe54197817d046a 0x36045be8911061e)) (q (w 0x361c16f42359222 0xe3411a888884e3 0x22b46838808846b 0x23ac50d89eb913e) (w 0x26c35a8d450f22 0x2b9e03c82351b02 0x338629f897d1189 0x23ec20988b10c82)))))) (q (q (q (q (q (w 0x20dc23b8be502ae 0x20044608897114a 0x1adc35a8ae71186 0x5e403c82350136) (w 0x22a2573c16f1a62 0x26c0b681011b12 0x231a5f2c46d1222 0x1b444884d079b02)) (q (w 0x1f444aa8c8c9afb 0x361e35a85b30cf2 0x362611a809b1196 0x330419c83571189) (w 0x23ec3cc863f0dce 0x200441b84771a8a 0x48c0eb8d891186 0x2c04b8173046e))) (q (q (w 0x360404d86b70d6a 0x341c30085ff046a 0xeac171817f02f2 0x244417082751a62) (w 0x5cc2088ae68673 0xa4c05f83e7007e 0x341c1708339000e 0xb8c0bf86010066)) (q (w 0x3604488830b0baa 0x5f406a85230bfe 0xce66be82351a62 0xb7c1d881711925) (w 0x34c4488832f0672 0x2b9e35a8cb08673 0x138a660c09b114e 0x224c2d98ae90f12)))) (q (q (q (w 0x1e343b78cc1113e 0x26c35b8d451462 0x2b9a3c4c2351b02 0x1fec3fe8cc188d6) (w 0x22b23c4c09b0f12 0x35f66c3846b15ce 0x23ac6be8a1b113d 0x286e35a8d450f22)) (q (w 0xec415787890535 0x22f450d82e305b6 0x1840b9892f01ae 0xce40048093046e) (w 0x26c1978d0702fe 0x34c411a8d811222 0xce653386010bfe 0x1e2646285b311b1))) (q (q (w 0x244419c81ab1179 0x226c64588a89437 0x152c3ff4d458d6e 0x11dc30087fa9afb) (w 0x361e698817f08d6 0x361c40286011461 0x3626698817f1b02 0x332445483c71695)) (q (w 0x4b460f854b091e 0x22fc0d481950136 0x35125a5c9110356 0x5040b98d7500f2) (w 0x180444d8b4b116a 0x6a400480a901ee 0x244419c81ab117e 0x1e343b381791076))))) (q (q (q (q (w 0x26c6c08d310b0e 0x35166c486b70d6a 0x2f964bb8be502e5 0x123c24e8cc91151) (w 0x22d40968c1f1696 0x6a404d889b17ca 0x201448881ab117e 0x351400580930c02)) (q (w 0xce40d48d811076 0x34c40bf81791222 0x246ba449d9b12 0x280444b4b4b81ee) (w 0x272c40089c10282 0x1e343d0876f09c2 0x2f9635b86b50b0e 0x1adc1ab86411a9d))) (q (q (w 0x104c6708cc98136 0x5040b9807908aa 0x225c46081571162 0x1e343b3891101ee) (w 0x1adc35a809b0b0e 0x35161e3889899c3 0x2f9604d8be519c2 0xf1c5b489b11401)) (q (w 0x230c44f880911aa 0xf9c208800917ca 0xfc6c085d50066 0x1dbc29181a102fe) (w 0x6a45a585870f1a 0x34c40be849d0c02 0xce40ca89110356 0x1adc35a809b046a)))) (q (q (q (w 0x162c31e49b19b12 0xf1c270859d091e 0x26c35b88c3113e 0x23ec31f8a6a9403) (w 0x2c1414982e31402 0x1e343d0876f1362 0x24440d586010b0e 0x26c11a8339032a)) (q (w 0x26c66c486b70d6a 0x1ec422a84170bc9 0x12644fe86df00f6 0x184c30682f703fe) (w 0x272c47c83c10796 0x1ff432388fd0b66 0x20644528893115a 0x1e844ed88eb1362))) (q (q (w 0x1e343c987910ece 0x1ad40548b4b0b0e 0x65411a809b0d6e 0x244419c81ab0352) (w 0x3624698817f02fa 0x492054c601093a 0x190c36d875d0876 0x49600588ab0092)) (q (w 0x24c25d8977125d 0x28fc27b8d75099a 0x105e0d581a90202 0x224c1e083cb0249) (w 0x1ccc1298301082e 0x62c36f86d50e46 0xef40ff81bb0552 0x272c309860d0cf2)))))))) (q (q (q (q (q (q (q (w 0x1d9c3d089db11d6 0x1e343c987910e02 0x1ad42c38ae90f32 0xe3404d83950d6e) (w 0x24440d481950726 0x2b2c45c41258b66 0x24bc69c8253891e 0x20240498101147e)) (q (w 0x286c092800b115a 0xce40d581a9046a 0x34c40bf81791222 0x2a4300849d1b12) (w 0x35c6b988b8824b 0x23540498ae702ae 0x26c461800b113e 0xc0648881ab0352))) (q (q (w 0x12436d80db09c5 0x2274005818b0c46 0x7fc0dd82a9102e 0x183433c83c7079a) (w 0x272c47e85990c26 0x1dbc35b86b50b66 0x1e4c4ed878d0f42 0x30da154c79111d6)) (q (w 0x23144bb81731616 0x24c0ab8cc91162 0x1dbc154800b1182 0x1adc35a85870f1a) (w 0x6ac0d481950136 0x148c20883011222 0x175409284df07ce 0x6a401f82350356)))) (q (q (q (w 0x244419c81a102fa 0x1804019849d1b12 0x2a46988d8102fe 0x25f44938aa4824b) (w 0x177424c88a10d52 0xf1c31f858b0376 0x184c30686790786 0x16cc4e588fd0b32)) (q (w 0x30420abc4df0d6a 0xaa635b854b19b6 0xc0663d897d0fd9 0xd5c6a784991ad9) (w 0x22c44bb8301118a 0xaa604d86b70552 0xaa42de83bf07f5 0x225c40086470792))) (q (q (w 0x23ac0ab800b103a 0x1d9c3be87a113b6 0x161c3c687930f22 0x65404d86b70d6a) (w 0x494054849d1b12 0x175401985230822 0x5fc01f82351b02 0xf9c0d08d3102fa)) (q (w 0x6a430081ab09be 0x16720abc9110672 0x1b6c3d0879d0b1e 0x161c00880db0f1a) (w 0x27ac02483c715ce 0x230c0058825113e 0x1adc35a84df02ae 0x6a40ca82350136))))) (q (q (q (q (w 0x5f448883390356 0x18046c48d3102fe 0x55e09286210152 0x40451f84ad04a5) (w 0x94e48888ad1012 0x123c0918c1f1165 0x40451f84ad125e 0xce40d581a90136)) (q (w 0x24c48881250c02 0x184c0ff8bbe8553 0xbdc3d089db0b32 0x23e43c6879305fe) (w 0x20644498587134a 0x26c35b86b50552 0x18846c4817d032a 0x180409282530b66))) (q (q (w 0x6ac698817902fe 0x8d448883390352 0x2c24e81571436 0x244419c81a90152) (w 0x20fc14483888153 0x40416e8b4b082e 0xf1c1e088330932 0x1e343d089cb077a)) (q (w 0x2ba44d282e305fe 0x20c42d988f90b0e 0x2a441e880d106e 0x5f46c4849d0c02) (w 0x26c35b86b502f2 0x6840ca8d31046a 0x244419c81ab0352 0x57a054c395109e)))) (q (q (q (w 0x1b6a050c1130142 0x1f4052412580f6 0x57e3a185c482af 0x2a11ac5a90c6d) (w 0x3362129cc750352 0xaec34242a99b0e 0xc062da87ae85ff 0xce646085b311a9)) (q (w 0xe3645e85b31195 0x34c217bc2f719b9 0x336405489111522 0xe5607b8b628727) (w 0x227a1dfc0f702e5 0x5b416f43c18c02 0xacc11682da8787 0x276c30985b10d0a))) (q (q (w 0x1adc35a85870f26 0x244415482390136 0x9541c982590326 0x232c69880a919b2) (w 0xf2615981928727 0xf9e30985b31179 0xfee4558641115d 0x255435b86b50b0d)) (q (w 0x26c35a86130f76 0x26e15480a90472 0x3364054c5ff1179 0x26e1c9809b0b66) (w 0x341a154c0d505b9 0x134427a409b8136 0x104620780448727 0xb6209cc1390015)))))) (q (q (q (q (q (w 0x26c43b44178342 0x126613187248877 0x6444ea87c9068d 0x3d416e449d86ce) (w 0x162e1488ca88a47 0x2eda2cec5e90d5d 0x1e922eac5e90cc2 0x2dd2306c50f0aae)) (q (w 0x852311cbbd0382 0x17be2f7807580ea 0x191e11b82d10689 0x1aa646486411195) (w 0x2eea36ac2850325 0x1344332472384aa 0x234c32088ce8e67 0x275411383b08e87))) (q (q (w 0x25143a0479d86ce 0xc7c12c83b08e83 0x1eee2d986748f43 0x2afa41fc4ad0c69) (w 0x1ad45e448d5895a 0x69416c49118d6e 0x26c65708686928b 0xd2c1a483710da9)) (q (w 0x27ae140858293ab 0xb7a4fec2910689 0x8c16e4a01804a 0xb7250dc29116ea) (w 0x8e01181a50daa 0x1aaa548cbd50eb9 0x128436746618cc2 0x1adc35a8ab48943)))) (q (q (q (w 0x1d1465186ac8d6f 0x13e41ff8a469597 0x15410a4a4789ea 0x2b862828bf880ab) (w 0x198a585c535096d 0x2d2e681866117e6 0x13543434b638572 0x7c6c24bbf8cba)) (q (w 0x101c202868a9793 0xf4e1e9846297cb 0x2fce14882850cc9 0xb7263dc36f16ed) (w 0x332614783430172 0x198266ccbc90015 0x7aa66dcb4b041e 0x3ec16e4ce18012))) (q (q (w 0x34c62478d609a0f 0xb7416f81a70da9 0x1aec3ec83ce9a73 0x14b457f869c8d77) (w 0x247437487850fae 0x2bfe6078d268fb3 0x1ba458c4c0f8b9e 0x1a14606868a9633)) (q (w 0xc7e18f85cb1ac3 0x2afa6b6c27f0591 0x1996606866509a2 0x1e526b9c36f068d) (w 0x1945204bcd979a 0xc943434d7580c2 0x36163ea86389b03 0x1bd254eca9d0d59))))) (q (q (q (q (w 0x2d6c16e4d8789fa 0x66c42e4d8985c2 0x18746004d8b912e 0x16c45bc4c018762) (w 0x36364ad8c0096f3 0x3e40ea8d77036d 0x5f400385210082 0x2f941dd8483013a)) (q (w 0x17dc30f84790bf6 0x1a2c35186530cba 0xdac00380090d0a 0x36341338c010b9e) (w 0x11e63298684836f 0x140338171147d 0x3fc67684f89b1f 0x2ec425d8d8f0016))) (q (q (w 0x5340028a3e9763 0xe5c42c4d8f8976 0x123c39d8d918136 0x5bc6bb8d8f0a76) (w 0x111c5d8812302da 0x7a442784870a42 0x17ec5f2843d0d16 0x1a8c32e85f70c3e)) (q (w 0x17e4342863f0d4a 0xdec1b5834d02fa 0x6dc1338c0106fa 0x6de6c685cf08f2) (w 0x187c5f284830775 0x99c60086a30cba 0x6dc3428d8d0b9e 0x30140dbcd8d0b9e)))) (q (q (q (w 0x10f61b5834486fb 0x1aaa243cb1b036d 0x25fc2c046a386d6 0x1cee070850317f2) (w 0x110c32e81790ad1 0xdec355867d0c3e 0xdf42438263036e 0x27d4061899e9763)) (q (w 0x33ac0a381e5068e 0x6dc18785f91762 0xdf4243837b188a 0x1d60f780749763) (w 0x3006315827f10ed 0x2322602c07f1139 0xb3439587c11802 0x25e46b64c018336))) (q (q (w 0x219460088751182 0x5cc2a080d7091e 0x3644029805912f3 0x316c03289789803) (w 0x364410b8c01042a 0x15a403a81450bee 0x110c10b817f02f2 0x19f432e82630c3e)) (q (w 0xc3c17186ab0c7e 0x121c1bd8c45036e 0x1abc5d88d7f06fa 0x1d61be848706f6) (w 0x240a0dbc6c50dc9 0x204c1bec6c50a1e 0xdf441144878216 0x1b14482437d8216))))))) (q (q (q (q (q (q (w 0x102604d840892f3 0x230a1c3c3870e05 0x14f25d8c8690336 0x30062568a8d148e) (w 0x1006200840b0a31 0xff61fe84050a31 0x2ec00584231a75 0x235428c86390b42)) (q (w 0xeec5ec84db124e 0x2a346008a410802 0x1ae2202c4ad0a7a 0x314a46ac09b0d7a) (w 0x314e111821f0096 0x29b23f2c09b0fc9 0x19d449885990c7e 0x29b647586e10f46))) (q (q (w 0xe9262dc28d168d 0x9f41674d8d8486 0x363e18782da84fb 0x2e1a604c5cb1811) (w 0x14c6434b878c7e 0xf1c45e405380ba 0x236c4454c8788ae 0x66c45e4d919476)) (q (w 0x36560e4826a9b27 0x27f2560c2ed1581 0x333a6cbc36903ca 0xa4431c4ccf8636) (w 0x366e53381ea9b33 0x1e42529c19114a5 0x153c3ab46f78dee 0x367e17e8d4c9b3b)))) (q (q (q (w 0x2dba1adc35b06b9 0x2f543e3435d88e2 0x95c12d819296df 0x154c2a7875c9b43) (w 0x2ace2858ab29b47 0xb7a6cec5531b39 0x26426d2c1ad01e2 0x6fc0af4da78c42)) (q (w 0x884009819e82bf 0x4e36b870f043e 0xb6a0cfc36f0325 0x10e43d6470f8daa) (w 0xa4c56a863c8f5b 0x36a62a4858495ab 0x1ba43eb8b6b1205 0xe8c55986df1b46))) (q (q (w 0x1d1c374878d0992 0x171c3424b6b8dd2 0x18f449984b69b57 0x155c23686e49b5b) (w 0x11b43fe4daf9066 0x1ede3db87fc9b63 0x36ce32b83190d0d 0x36a635e84771b51)) (q (w 0x42c23b85570dc9 0x26c3744db58d7a 0x36e62e585909b6f 0x19426ddc54b1821) (w 0x173c34646518986 0x18fc5b84dbd8646 0x7ce0f981de96e3 0x1ab2514c09b1451))))) (q (q (q (q (w 0x152c3724dbf8ca6 0x163c2cc4dc18136 0x1666285857e8b1f 0x18b26e1c5490d39) (w 0x1f1c2c686290ca2 0x194636b86df0e0e 0x76410f4197832e 0x371e06182969b8b)) (q (w 0x224a6e4c6590d59 0x367460c4dcb80fe 0xecc3bd85109b9b 0x121624184848767) (w 0x144668a82b31a31 0x240a3bdc0e90015 0x102c5e14dcf8a86 0x2cda5e1c98f08f2))) (q (q (w 0x263c23c8dbf0816 0x175c20586869ba3 0x2d1a5cbcb970cbe 0x131c3274dd38512) (w 0xb6a6eac6750cf2 0x2d926ebc2af056a 0x6844c84dd98486 0x377617683a29bb7)) (q (w 0x377e44887611109 0xd226f0c2ed1055 0x14044654de39882 0x23642a488b89bcb) (w 0x37a66ad88c89bcf 0x18aa6f5c2411431 0x79c5af4ded8936 0x37be103816a96bf)))) (q (q (q (w 0x1614280846d113d 0xd344734df18b06 0xd2c102838a9be7 0xa444644df5868e) (w 0x37e61de84629bef 0xe9a6c3c4ff1b0d 0x37ee174824b8496 0x234a1b2c74106c9)) (q (w 0x13ec090474188ee 0x37fe1af88309bfb 0x1a2a4a5c94b109d 0x2022700c3bb0ba2) (w 0x37c42c18e038a02 0x20f46b58be69be3 0x23646b48be69c0b 0x2f9e6f88e050aae))) (q (q (w 0x10a518ca311005 0x11dc3724df1881e 0x11dc28088d09c0b 0x2442703c5850b06) (w 0x232a704c5570502 0x5941a34e0b85da 0x136c5f94e0d82d2 0x384623688949c1f)) (q (w 0x384e2c185870a92 0x1b94481846d1a6d 0x135420585209c2b 0x1dca70bc6870d0a) (w 0x152458c4e198a92 0x282c0ae88109c37 0x282c51e881482bb 0x28f6070881e9417)))))) (q (q (q (q (q (w 0x203a70ec2eb103d 0x239a70fc8150722 0x194c4644e218486 0x197c18d86869c47) (w 0x2a963298aa49c4b 0x64a670cce10531 0x184a713c653150e 0x179c357490f921e)) (q (w 0x1ee2714cb370776 0x28c448247b98336 0x38b651886e49c57 0x1fd22cec3730b39) (w 0x904717c80905da 0x128a718c3a50746 0x90c56244a380ca 0x220403f87f8958b))) (q (q (w 0x214c5b4884c9c67 0xfda5b4c84b108e 0x23da71acac50ada 0x34a71bc3f70ada) (w 0xfda059c0b309ba 0x1ffa5fac46b17ea 0x234a71cc80b0a92 0x246271dc83b06be)) (q (w 0x306271ec3f712ae 0x15443ae4e3f8eae 0xd6436f4e418aaa 0x391617d835a9c87) (w 0x3902723c3531071 0xbec17a823b0dbe 0x392e3b38d569c93 0x200a726cdd11191)))) (q (q (q (w 0x9d43f24e4f8482 0x394e2a286f49ca3 0x2ba72ac1a71321 0x2fc41d140af87d6) (w 0xb8c16f4bf19c82 0x395e11183a7032a 0x178a72cc5c70d15 0x396e34c869d086a)) (q (w 0x14ba72ecd730325 0x2adc372877f085e 0x6b4005442f8a8e 0x397636a8e5c9cbf) (w 0x38ea730c6d51591 0x1c7a71dc3a31232 0xd3410a471f9aca 0x251e2e789469acb))) (q (q (w 0x141f14e638646 0x1b1c1218ac09ccb 0x1c6e38d82ce9ccf 0x1a1a710c6cb1c41) (w 0x9fc3f24e6997e6 0xc37e812e9cd7 0x4be6ab88c28007 0x166237ece5f0b21)) (q (w 0x2a6c296459988d2 0x90c463452f8a5e 0x35c60cd8d709537 0x1b3417685010cf1) (w 0x39b614683469cbf 0x227444f8501184d 0x39be23588c6984f 0x227a6f0cde11079))))) (q (q (q (q (w 0x1a12738c85d05da 0x25ba191c3230b96 0x1b346a9496f8722 0x39ce2a488b29aa7) (w 0x30c49f4e75919a 0x36aa73bc6350c6e 0x195c3424e798cae 0x39f631786849cf7)) (q (w 0x2a73fc54b105d 0x15a43574e818526 0xdac5918b4a9d07 0x3a1e1bd85d49d0b) (w 0x36be3fe8daf115d 0x233446380751195 0x3a2e36286bf1d13 0x200a746c5011201))) (q (q (w 0x1fda747c8bd1aae 0x2262748c8751aae 0x1eec4654e939d1e 0x18fc3ddc8bd118e) (w 0x3a5e36288ca9d2b 0x3a2274cc3771a05 0xaec31b4e9b8d8a 0x1b2435f88d29d3b)) (q (w 0x3a866f288a69d3f 0x2c4607a8b110a45 0x3a8e0c7819104d9 0x752752c07f0ff9) (w 0xedc5884ea7832a 0x3aae36488c69d53 0x2412756c65b1a05 0x36d43fe4eaf88ee)))) (q (q (q (w 0x20cc45788a91b6b 0x3ace13183b09d63 0x3a2275ace170d59 0xf1c45f4eb78cd2) (w 0x205c287889e9d73 0x3af6287887c9d77 0x11b4404850f0fdd 0x3afe2c185851d76)) (q (w 0x200a5ffc30917fd 0x143c46c4ec180fe 0x3af44094ec3904e 0x3b162ab883c9d7b) (w 0x3b1e41885571141 0x161c2c185491ad1 0x234c2ab883a9d93 0x3b3621483d29d97))) (q (q (w 0x3b3e75f85491d85 0x3b464138503115d 0x3b22762cec511b1 0x2dd457f4ecf9d9e) (w 0xc2c0c781c1039a 0x3aec23588e89da7 0x207276ac5830b0a 0x1fc3ff4ed78a06)) (q (w 0x9141114ed9912a 0x3b6e45a87ff1db2 0x227276ec1350691 0x224c41888951abe) (w 0x22d414088b69dbf 0xa0645c88351176 0x1fec44d8cdd112d 0x22b245bc817113e)))))))))) (q (q (q (q (q (w 0x1a72097c809025e 0x3b8645788ad07f6 0x3b8e53a8ad70325 0x11e44c7840b1a41) (w 0x30842e885209dcb 0x1f4a773c479131e 0x36fa3e9c0090172 0x3ba63298e1712b6)) (q (w 0x10cc47584cb0a49 0x1f9c2d9890908e6 0x3a1a292c9791206 0x38644674e878322) (w 0x301a70cc8d3116a 0x158468d8347163e 0x9c51f4c07827a 0x18f268dc2df09f2))) (q (q (w 0x39f2775cd8f0b52 0x168c28c4e7d8b3e 0x13b42d74eed9a4e 0x20fc776867b05ae) (w 0x39f62568eeb1cfa 0x24d41db84d71585 0xee426d8a9e9dd7 0x11ac4824935926a)) (q (w 0x6cc002842a9ddb 0x186c2b582df089e 0x84410984eb1a3e 0xec457e868506f2) (w 0x3b8c56482631a5e 0x846258830f0bee 0x363c55085a51a4d 0xb7a1bcc30f05ba)))) (q (q (q (w 0x2bf434284eb0b4a 0x84430183791a5e 0x168c2784211861e 0x339470943799a4e) (w 0x3afc7678e391176 0x3b3e26b863a9c27 0x356a771cd2f0d09 0x39cc3a04eef8b22)) (q (w 0x1d062c385831c72 0x164271cc3b90a4d 0xc3c2c58e738b52 0x3bc614882dd14de) (w 0x3bce44e846d100d 0x3bd64698a95119d 0x160c2c3846b1d8d 0x2e0c0138a429def))) (q (q (w 0x13d427b8ef98f9e 0x39560c78e549df7 0x25544018921118d 0x12647304efd923a) (w 0x1acc36a4e61861e 0xa1424e4eff9592 0x12742d28afe893b 0x7442d74f01861e)) (q (w 0x79400583dd16aa 0xd1c1a4828f05a2 0x3bd677a88d096ab 0x175c1db840b1721) (w 0xc3c564828515fe 0x201433588fc9723 0x303a781c809120e 0x180a607c30b031e))))) (q (q (q (q (w 0x99c36a4f05842e 0x13da783c3b1068e 0xdec7594f0987b2 0x187c49c8d109d67) (w 0x64c1bd85e904c6 0x1d465c8a751ba6 0x1ba44f84f0b8bee 0x28861bb8a2093e3)) (q (w 0xb7c31a8e7d1541 0x172c2d2859f1dd2 0x39f63298479131e 0xffc2d38b430a4d) (w 0x20c2786c4f509f2 0x340a787c8950a96 0x2a8431a4c0b9816 0x149a788c653131e))) (q (q (w 0x3c4e27a84f907fe 0x292278ac6531a29 0x149c47883b50852 0x3c5e00283db1826) (w 0x1fda78cc5b313e1 0x21f443a887919ba 0x34fe69f8c6499bb 0xa6a78dca210535)) (q (w 0x71c0d98ac9000e 0x349c343865f1322 0x2dfe5bf88729a4f 0xe4e50e83930cc5) (w 0xb7416f81c10da9 0x1a4469e4f1d983a 0x16cc48487e10dd2 0x303c730469188d6)))) (q (q (q (w 0x9427683e09a7b 0x18bc2fe85af09db 0x172c16f8d8f0d0a 0x9b2317c1a71812) (w 0x3a4549426d841e 0x302628088a69527 0x3c7e75182bb16f9 0x23447628e051011)) (q (w 0x3c8668c89909c0b 0x16cc23b82450c25 0x3c9601381b29e47 0xb7c25381c51621) (w 0x243a793c0f509ea 0x35e44c8490f8b66 0x140465d4d799592 0x9145fb4cbb9d1e))) (w 0x1e53 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2139948428184489377798),(7,370242004494155684002153376734995344924686),(9,50180425800181033961131493015947657256),(11,6937391252185562137352696987500616),(17,6899911046515666509959),(24,25390246351217788077613065),(25,131955422773392),(38,827043686091145484349154623558),(40,124824321182498850242396171),(41,71333560143779537324466315),(42,71333560125763489681858699),(52,15717511525130361974661126),(53,85837127803408787347546131),(58,139104932995265),(69,788223404620783751),(77,516155),(79,9799082127),(80,386607293668238145668766643469147292467217),(81,76473745672675772358877330),(84,1433702),(85,7160007531152248088733600763568157),(87,56831352556529929865878990329846833225),(89,1103480875222524053),(102,47189460052425859839010432891090083866),(106,14429921343),(121,968386083359498375),(133,95),(143,5050852365374812762992500056113287),(146,14942218493972044701702),(151,827018908129916254040988704815),(156,842259452384067718),(171,82209907568657337390530567),(172,981886983818403975),(173,9335174031210079281335),(174,1116992773347090489),(175,36271648864101102483046444),(177,1139516820946280621),(197,222104838832168),(203,503638508511097501598698292581171825311783),(207,1139514622124327080),(215,616564265785070719723181252782),(216,614091407541384104182428123282),(218,55012618834602977764950150),(219,544987238133006398),(229,1139540460714762419),(232,131957033476281),(239,1918668573440794230794),(249,1918682085339187970058),(251,959381633421082768),(254,1116992773280178230),(264,2810232856632034240181521057694300806558630056),(270,133049296560245),(282,1099011915244781735),(293,96718788228421268019683345),(297,828762948495360138),(310,8855504605810728960144),(311,1080969475564880016),(312,75264635363083714307678358),(313,75264598406562216347639958),(315,17833685210871661313736710),(318,93694038682141518159069203),(320,480520577804869152488502464714038332555327),(339,4612095889978306289712),(340,968374537145204799),(347,8486470663288824971407),(379,36574175471425633116168209),(383,1121523863249158325),(384,309519165997612324659009060904),(395,106115288629401),(398,8080588240571584856128),(399,76171514204268461733347497),(401,1121530463137374361),(403,1116998273120780440),(405,1116994424628682904),(412,9150675058121249792105),(429,1842040971433844776),(430,13577380167729594302541),(434,37478951172067865624117276),(438,103916399558813),(444,75264155639668451044761783),(446,8928908745346887942206),(447,1139544860908757149),(450,1581072),(451,38689094494803559316799526),(452,9334921797192266408104),(454,136354877808745),(457,9150688575523980214422),(458,101167351947411),(460,14351855154360691900462),(473,36271058496239748084465688),(479,100615649910926),(480,136351186878542),(481,101167352037531),(484,134702188298408),(485,100949106390483070995275783),(487,14020088512500852293692),(489,7674777890850203615367),(490,1040449725651321031),(496,977398780709625990),(499,111229661483347070807572528),(507,193521630543951),(509,9298249001915302977622),(510,1094495120404390089),(512,1094502817254269129),(514,1094502817254269082),(516,11437499272096421175334),(520,1049431082355728518),(523,6789226075725204103318),(525,1040449725516931207),(535,4722789871267564994586),(539,114852675792881974466011165),(541,1523775),(542,1139516821147631786),(553,7464233779847732961745848897241160),(558,5132024100098759596887591351304328),(559,7933036814230610911367),(572,1139547611231748280),(573,11806425149669825175577),(574,1094493471136465043),(575,116562259992721),(578,132505379938449),(579,6862873409089941520442),(580,111225898316026438285582384),(581,111225640025577860217970735),(582,11843088944889862635558),(584,27506272503542194532073478),(588,9187564022332975931565),(590,869297544702107822),(592,14352084853336527945734),(593,130305953980587),(596,972895731307430035),(612,11806479223652350410805),(630,119310837670039),(648,623997044361407791257462661287),(650,118211191816345),(652,1094495120471548102),(654,136903761952921),(657,968375087236792473),(658,2596455474971368998528150510698558),(663,7017998477485664975873325538689030),(667,121509726740635),(684,37480131907821365445066780),(693,138553297944732),(694,3023201),(708,1878064824006098994),(709,76171477315281164759933111),(711,13209463093723271061542),(716,106390195037557475152355401),(718,1139543211641364653),(737,33853797224871843798024232),(746,76473708765689468830515373),(748,74962293209714411527602344),(749,168778524885032),(753,4132561611054912176189),(757,1085495067303846033),(759,41875550150666088433361839619449159818),(773,316949224232488240312916361272),(774,37783396497475194570645529),(785,73450729886136926427553966),(787,97318457401482),(791,75264598429068118111740073),(803,465521978879489530049099808910),(808,7504798598752878630140239046606888),(816,9335169527061367193780),(818,9298262528113656627335),(821,9298248963432396005392),(824,911162559004888571988586995760),(836,1121530463204868153),(840,2596457950851410630759608411086910),(849,1139544861982597307),(852,136355683213429),(856,12416393279),(857,1085473625619234989),(859,1585333595462426649),(860,233105055793214),(861,37783396492988639789695036),(871,213856219643910),(872,12282159242),(873,216055242899462),(874,842273747646120104),(875,213308745809960),(876,34456525915544702910005266),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,3449143),(881,3023169),(882,576512435524599870),(883,3547451),(884,227057741840446),(885,1139531114798727325),(886,218256548134952),(887,279798327856941718981478326286),(888,3514641),(889,3547409),(890,3099395317540793450536),(891,2892057),(892,3514649),(893,3547417),(894,1022417731935420554),(895,3514653),(896,3547421),(897,237503102304318),(898,1139516821147631770),(899,3187043),(900,213310893555784),(901,3187015),(902,114859759342597481028894773),(903,6899911046515666518182),(904,2140056523923073073162),(906,164378196393990),(907,3350827),(908,128107534688406),(909,153521189446292954884379688974),(910,166584602312766),(911,1364661062146424920),(912,3547439),(913,869297544769167533),(914,9187347846252058771629),(915,102814740201606),(916,3383607),(918,990912328639307915),(920,3547447),(921,1135041812513841332),(922,3350841),(923,3383611),(924,3416379),(925,284754622187009191975177347097),(927,1693419988129865753),(928,871585958838962454439769391192),(929,9298249016208954138736),(930,136355885244595),(934,53174251825758666165099982740552925240),(936,3547457),(937,3318099),(938,3099395317538511470598),(939,222656742391880),(940,11806479192865622130736),(941,4169378540207890579470),(942,224306009833544),(943,1585386929964130384),(944,68725584363582),(945,6774557567550973927755008600244294),(947,3383631),(948,3481935),(949,3514703),(950,94905288935628472513347613),(951,3383639),(952,34760011924706101771681818),(953,316947410142773538019747749910),(955,3514711),(957,824242854582894726),(958,3383643),(959,3416411),(960,9298248997517256466510),(961,5111736710019457214804648511569964),(962,3514715),(963,10402971706),(964,9298276032309361516649),(965,837771247530205330),(970,1099011914909311159),(971,96718788228421268221132829),(973,36573880323514957748928556),(974,58337570707452373950128295),(976,1121502422705234089),(977,3449191),(978,4464634533977927442488),(981,1715941833081323608),(982,4575283473772280610860),(983,37783101318056363772248104),(986,37782289530702285125312529),(987,7464456616006681276377449464774704),(988,316943783365179566349508534286),(989,113648177709826065356980280),(990,41210936217145907301946027787164311600),(991,3383667),(992,3416435),(993,3449203),(996,95669055742107),(998,38690090862203211298308152),(999,1035943925054292115),(1001,8965959893570152489107),(1002,116011027513491),(1004,40378910957826702094111176657683841050),(1005,38690238436163497690366014),(1007,11677474879),(1008,508957341333971006),(1009,176480206962750),(1010,4722789854223926706202),(1011,230906032537662),(1012,316946806196318507278103183408),(1013,316947410474810426097557692478),(1014,990912328303329419),(1055,1099011914909573335),(1056,6715398552734161813527),(1057,105565599940671),(1066,73146911988722732079726738),(1071,1117010367546597430),(1115,5030631862445306618696730285817912),(1130,1909594969065898043),(1133,864786795631353905),(1134,1504246261309063238),(1135,1504264403250921542),(1136,9335174031760506552529),(1137,1117019161626460249),(1138,8486186887577791701081),(1139,4722789856972907184176),(1140,1117024659184681049),(1141,3449209),(1142,36574175471422335386845231),(1143,36574286196931021798645777),(1144,1117012018828288152),(1145,3383599),(1146,105565331505215),(1147,1657386792527921231),(1148,36574175471425634928361497),(1149,38690090862203211029807160),(1150,13872496542763753201752),(1151,38689094494807957900247062),(1152,38690090862203211029659704),(1153,576512435524665406),(1154,576512435256164414),(1155,1080990364070625361),(1156,36574286196931022201487422),(1157,100617260548153),(1158,111610229284998),(1159,316949224232528776009104212016),(1160,1585329197415915537),(1161,111610833289350),(1162,4575283464424284061736),(1163,91277699689437103546294314),(1164,96718788444595699803684911),(1165,1080983767806247005),(1166,235304079048766),(1167,8855139778499468304443),(1168,1585329197550338065),(1169,9298276039463033053394),(1170,1080963977804906559),(1171,133605831188693),(1172,4464634533977390506009),(1173,1020099166546584232057572409392),(1174,1094477525801844870),(1175,118209782169742),(1176,11437526296992653131814),(1177,133605831123122),(1178,76171477324284517267652793),(1179,109962371203209),(1180,118211527385238),(1181,8892366588004559020166),(1182,1040450275608158358),(1183,837771247731761298),(1184,139104596893867),(1185,2629947),(1186,6789226075724801294471),(1187,9187564034427402395801),(1188,1139547611231568050),(1189,842267148361449518),(1190,6936818045462168944774),(1191,4612172455569883889693),(1192,12886327359),(1193,11806492703664571375664),(1194,3514721),(1195,2892097),(1196,1747432393037717551),(1197,139101174472872),(1198,102814874558598),(1199,38689094629935190389702730),(1200,2842939),(1201,119859653386330),(1202,2596381189803045088713258345824285),(1203,86322065850502),(1204,986406530055225478),(1205,1139531116141191322),(1206,3481903),(1207,38688024574640084908032014),(1208,113809252540550),(1209,105558351282222),(1210,120406926311558),(1211,14698111110),(1212,544987237864570942),(1213,3449175),(1214,139103053766856),(1215,2892119),(1216,3416445),(1217,9187573042176412975271),(1218,36269877760486248263516184),(1219,1121496924475826326),(1220,106114953126063),(1221,102814740267142),(1222,12550627462),(1223,1139547611231617208),(1224,8929061902373466046630),(1225,869298644482097320),(1226,842270997189091467),(1227,28413151358205853660839984),(1228,120409073827982),(1229,986407080079573139),(1230,78624410157102),(1231,986403780940742794),(1232,96217603424395),(1233,102816082477195),(1234,508966138500808783),(1235,102814404690054),(1236,113811198787734),(1237,986402131471908998),(1238,1139547611231699122),(1239,842273747645841542),(1240,940909693458982192140555878460),(1241,8080624277619236593798),(1242,2892111),(1243,3246982779830578323470),(1244,136352327803005),(1245,1139547611231748312),(1246,824257699600760999),(1247,16644571265),(1248,8929260079443331440723),(1249,1134992872366907451),(1250,4612109392530649776157),(1251,8486340029205837258813),(1252,138548934615101),(1253,13208413754460270542886),(1254,56831271674513373186796507878004015118),(1255,968376736503939206),(1256,136354877939814),(1257,16644964481),(1258,6899906535768945041562),(1259,102816686727315),(1260,842274297670213779),(1261,3481969),(1262,1117010367009726510),(1263,131955691233424),(1264,96718788228421268019732497),(1265,8929070911221921120426),(1266,986406528444915883),(1267,9187577545776375971992),(1268,8486484158686758821927),(1269,21270183533375360719027403092029595677),(1270,4722762847470978908182),(1271,13892731023),(1272,38690090808160015501213752),(1273,11806479192865622056977),(1274,73146948904731627220058258),(1275,103366643826845),(1276,842270998531358858),(1277,5679292589441038684265956960772106),(1278,1094478076094898346),(1279,113643749955256794804297784),(1280,896317493198766215),(1281,105561236906039),(1282,136352327213111),(1283,13651153631026661179442),(1284,1135028616293875868),(1285,1116998270905163831),(1286,316932297389292601654705995802),(1287,623980117333645621125616820380),(1288,5111763965556690314089785361506460),(1289,76171218835662161023672476),(1290,120960977617083),(1291,120410684416142),(1292,96718788480624496822640688),(1293,1094477526137757831),(1294,1117027414004408500),(1295,98967926169768),(1296,1139531664957284531),(1297,139100838338653),(1298,968387732693991562),(1299,9335169527061367455956),(1300,11585073225236054728730),(1301,1103514963975757970),(1302,1103514961828012178),(1303,93698170950976262201860146),(1304,131955220938833),(1305,10201538649),(1306,11745247375),(1307,1139544860908855483),(1308,1080959577744744497),(1309,1080943079768596527),(1310,83568722632727),(1311,8486470663288824971398),(1312,1094495120404332698),(1313,599232499111764944048062873734),(1314,118211594215559),(1315,995413729243398294),(1316,936862535503896711),(1317,986404880519880904),(1318,134704738697353),(1319,7084401006900703273116),(1320,968389382498336903),(1321,1116998273120706712),(1322,121510196502728),(1323,9298280542513307254996),(1324,113643749955257344492765209),(1325,1139544862251253964),(1326,7084382990303103352984),(1327,9187577558973267247304),(1328,1035929630799093894),(1329,69519986937908557633470598),(1330,8486326530506415587462),(1331,1859759),(1332,136355885326525),(1333,134156727500975),(1334,69955552220664109067963232467118645286),(1335,1094477526070509718),(1336,1094477526070542490),(1337,869297544030929050),(1338,1974499),(1339,139104060407869),(1340,783705505234690097),(1341,9039899997201130422428),(1342,16913006721),(1343,1094495120471548054),(1344,190773858123838),(1345,1094498968963555482),(1346,1121530462063894697),(1347,136905573990569),(1348,118211594494102),(1349,8154384215269987958920),(1350,120410617782426),(1351,1094498968359362743),(1352,34155253799430815851380785),(1353,828762948898070675),(1354,37783396492988639521259576),(1355,38689094629935189986885658),(1356,562999986703908926),(1357,131945757810735),(1358,139104597278893),(1359,990912328639299788),(1360,119861331779735),(1361,120409141239986),(1362,76473745663672971553325268),(1363,4722762843622621134918),(1364,134702725243050),(1365,1040449725517127830),(1366,38689094629935190389702682),(1367,95669055742095),(1368,102815746965565),(1369,12987084355170590122057),(1370,12987084355170590228505),(1371,228707009282110),(1372,4722929484506019119133),(1373,38689020824942297481789462),(1374,316949223531480426020239458329),(1375,118761685926023),(1376,38690090763108074564018224),(1377,8486475169637500305608),(1378,111225898279994890541080623),(1379,623996742240588306150480822446),(1380,8486331036855090659496),(1381,76473708765672976156090523),(1382,75264487744112722557165768),(1383,824256049930616982),(1384,38689094629933541055152150),(1385,869295345343209638),(1386,1094498966614499475),(1387,1121529913046130869),(1388,1121530463808970968),(1389,1139547611231781084),(1390,75264598406563314047271062),(1391,1080992019110232231),(1392,103367622207080622914215958),(1393,4722780864069048614938),(1394,9298276039463033012434),(1395,31133086873890827478229014),(1396,4464634540575400067152),(1397,80274080784522),(1398,986403780672577675),(1399,968369587530244159),(1400,106115221553213),(1401,1049444828667314345),(1402,1040450275608510671),(1403,827009236169686802115452338255),(1404,599232499111764944048062873743),(1405,101167352135815),(1406,1121530462130938039),(1407,623997044361371742119478616244),(1408,134156726722611),(1409,74960522106096258035064984),(1410,133603012305043),(1411,100615380738099),(1412,1139540462862344379),(1413,8154424767462272884882),(1414,118209782145162),(1415,120960977158227),(1416,534855084556336815274632355976),(1417,1094492920239800467),(1418,9334894772295564476554),(1419,15975456864323064266808),(1420,38690238436155800974508092),(1421,136902151184556),(1422,4722789856972907184184),(1423,1139531116543705242),(1424,1540278906819895321),(1425,1085473625149415596),(1426,869296445190471852),(1427,849303339624973870246088130616),(1428,9335174029560409325768),(1429,9335174027361318961352),(1430,118761685434451),(1431,316946806048744554688426737712),(1432,103366642786331),(1433,118211594076231),(1434,118761685926041),(1435,139103053611165),(1436,132503232192657),(1437,8929206035155875692742),(1438,12618090910408166268998),(1439,103375480398456633684475911),(1440,1094478076094660755),(1441,1139544311555875029),(1442,972895730301067417),(1443,1139544311555596466),(1444,12322848430735546228806),(1445,76473708765688919074701484),(1446,9335169527061367455955),(1447,116008611299462),(1448,1139516821147566234),(1449,3357703773920434716701),(1450,326709458286836155839253387331335064076438),(1451,8929066404872709161106),(1452,15975686546254390026262),(1453,103916265373863),(1454,15200693613227263066160),(1455,846779546028187787),(1456,8929215044004330766538),(1457,626472622319213125289305907372),(1458,563001634830377008),(1459,1085495067505197165),(1460,6937183316949163745137512682283054),(1461,21270183533369012603965208392865513512),(1462,8929188018558074314926),(1463,1679904787778666545),(1464,1666466566462398514),(1465,8117553794013985980554),(1466,1094477526137757862),(1467,1139514622124392616),(1468,136901546647657),(1469,127008090284167),(1470,1121502422705299632),(1471,981886983817895994),(1472,1139544862318362829),(1473,8929061901822569136274),(1474,1089998115900416135),(1475,136901546647641),(1476,11806749443478283337776),(1477,136903762043084),(1478,1040450275608289415),(1479,9298280542513911234761),(1480,41875732786451682312077987517155360936),(1481,96718788498638895332155448),(1482,1441220604597854256),(1483,626472924366146514227314466984),(1484,1139547609687875765),(1485,842273746773524627),(1486,1612416766616059942),(1487,1121529912375042229),(1488,1135041812513849533),(1489,1139540462862180509),(1490,136901614297260),(1491,1121523865061089449),(1492,1121523315305275561),(1493,102815948431406),(1494,9335174031209609765079),(1495,626472924476854018960980017339),(1496,9150620988537844391975),(1497,1094478076094898330),(1498,1121529911972421813),(1499,1139544862318100653),(1500,76473745663681217957617864),(1501,869297544769175725),(1502,73450729886136926427529384),(1503,1139547609755197624),(1504,7969961814929763066010),(1505,76473745663680668939780273),(1506,9335174029561080512725),(1507,9187564044322335940742),(1508,101167351849095),(1509,846779544618852499),(1510,73450582312183786861117594),(1511,1121523865061097589),(1512,4169450601101067157521),(1513,995415378108162204),(1514,1842034374364004401),(1515,36272091640008665385730100),(1516,121510599155912),(1517,63140926257734053179022696360545189960),(1518,1094493471136735379),(1519,1121529913046393045),(1520,1094477525197996179),(1521,1121529913046163637),(1522,136903225057464),(1523,7140032177226189398194074076037207),(1524,1089990971155439762),(1525,1040450275608486035),(1526,84628054112583101765001223),(1527,9335169527061703000269),(1528,435582699761135632539308269503449024233501),(1529,9298262511619103187123),(1530,4722875446808317386800),(1531,38689795660254836148273169),(1532,12618090910408166268950),(1533,111225898316026437949849648),(1534,8965964399367460831366),(1535,1139547609419407541),(1536,1094495120403939478),(1537,132504104632497),(1538,8929151935873978343439),(1539,76473487301162949479456925),(1540,14362288217),(1541,1139544862250991793),(1542,1135041812513890484),(1543,76171514204273959291510953),(1544,104575551798932480008347677),(1545,972895730300936330),(1546,972895730904776839),(1547,11806492703664504217625),(1548,1819489987075645487),(1549,102816485294234),(1550,1139516821147680944),(1551,3357703783266551832602),(1552,133605831155925),(1553,1139513521471725722),(1554,1121514518809747640),(1555,7626800102380126349793428614340686),(1556,981904030141407378),(1557,1139544860908757171),(1558,8080601730480551911562),(1559,1094478076094881962),(1560,193521630511183),(1561,106115557187752),(1562,103366643761299),(1563,1139531116342476954),(1564,133606099534002),(1565,15975159617400802197518),(1566,968370138628964499),(1567,9298023808193931870364),(1568,9298023808193931911324),(1569,6899906535768877908119),(1570,1139547611231781052),(1571,98416425255046),(1572,8966135548799832473746),(1573,130304208887976),(1574,69521315270132641979064454),(1575,1094498968963571890),(1576,1094498968963571893),(1577,50179614501320403205255507223513284614),(1578,73450582456316567458594962),(1579,8929066404873044705419),(1580,1135009371148263485),(1581,1139544311555645621),(1582,968391031765778567),(1583,73147133372170714242826386),(1584,614090803521011477914552041518),(1585,113643749973274493660758072),(1586,9335151499467107565724),(1587,5132053817913626334644123978662043),(1588,9150666052579047956630),(1589,139102919409821),(1590,599229175598864247485581377675),(1591,599229175598886765483718230155),(1592,963870386017198219),(1593,100615649869962),(1594,101167352037514),(1595,1089992620221554834),(1596,134156727926962),(1597,139100906021032),(1598,5111736730875826035725387250909340),(1599,1121523865128444088),(1600,130304812941480),(1601,1859699),(1602,1049465171377447046),(1603,100953791863481641579700238),(1604,1035947225669755014),(1605,100949106390486919353589774),(1606,12987435648587183882303),(1607,3357667750071486357530),(1608,1139516821147066461),(1609,57128607958316401283940490),(1610,120409074057386),(1611,36574249208860685067870234),(1612,869294791224598582),(1613,12214329391),(1614,12215238719),(1615,842272098110234792),(1616,6936818041062713081990),(1617,133055739748507),(1618,64986662719836433367130265),(1619,532370438769445160685260710023),(1620,9298276039463032791218),(1621,102814606057614),(1622,118211594363033),(1623,3394597274164025352214),(1624,38689426653311919091998742),(1625,819750799357239312),(1626,8486466149785069477952),(1627,102816753819818),(1628,9150634525731381903510),(1629,4665310774261289150147209143640111),(1630,76473487157030168680571050),(1631,995415378779332754),(1632,34155954829757059619610646),(1633,1139527816330961034),(1634,96217603424391),(1635,1089998668676251814),(1636,6936818046012461760659),(1637,7453268316782458159133),(1638,4169450597800854544401),(1639,136901614207129),(1640,833262149740863630),(1641,138548934844507),(1642,46524764892700989860755427303318700039),(1643,11677458487),(1644,828762946549178506),(1645,76473708765688919074701489),(1646,5030631862444568712877494677995545),(1647,73450730012249808406995078),(1648,73146727512274246242238635),(1649,1116978479696125980),(1650,1117012564556595289),(1651,12885418031),(1652,842274847292006575),(1653,120409141239978),(1654,118210855911559),(1655,73148055835466941607329927),(1656,12885418039),(1657,12886392895),(1658,118209245298823),(1659,810745251451175057),(1660,981884786002575423),(1661,62266099870727869073277062),(1662,37783396492987539472703513),(1663,968374537145409671),(1664,62266284428242797739458694),(1665,1139544862250991788),(1666,1139513522210095274),(1667,968375087236792467),(1668,138553096110173),(1669,1035933479626129471),(1670,981890284097585215),(1671,1135012671428460607),(1672,1139540462124204220),(1673,1080992019110371495),(1674,9187577558973266985127),(1675,75264487744112721684529319),(1676,623997044361407791257462669479),(1677,69521167673662056447795350),(1678,4908912642396202648349303235002568),(1679,9187460452737296728210),(1680,128106997809320),(1681,423374102792110105),(1682,100615448576138),(1683,42041886285921773965133092213197562030),(1684,136349643120727),(1685,1103483076057931942),(1686,1089987120784113843),(1687,134704335896755),(1688,120406858768467),(1689,136353804386393),(1690,1044952773643403353),(1691,963883580156223566),(1692,8523238036351483216022),(1693,8597218685024632193230),(1694,5111783787408689519474229879693486),(1695,626471412397134196851934036124),(1696,10201276503),(1697,14362542169),(1698,113256610586695),(1699,6936818041062713122950),(1700,1135022565288525917),(1701,1080977172481056822),(1702,1441187619047702584),(1703,4612208487667115458589),(1704,423388948413816894),(1705,3468280653921995063325),(1706,131957301805227),(1707,12322888959833657434129),(1708,74960522101592658407694488),(1709,9298276039463032750258),(1710,73146875099735434166681735),(1711,34759975017706604103704602),(1712,9298280542513306992820),(1713,32946327979816186408239144),(1714,8707655931444491026493),(1715,1139516820879220912),(1716,1135020365459718225),(1717,927827294809628700),(1718,93695994050526330485137430),(1719,869298094457921712),(1720,108202698242195238399959087),(1721,1139513522210095258),(1722,1094495120404078731),(1723,74055635513298410416554126),(1724,599232499111769452597506064552),(1725,9298194954321929101383),(1726,981863889845329936),(1727,1974318),(1728,616567892008974100318041473176),(1729,69521204589668203077222534),(1730,9003105585495996219539),(1731,3283912300072813297704),(1732,851280946833752214),(1733,8486430115490425069607),(1734,96718788444595699803717679),(1735,1121502422369714342),(1736,8855301942176215605295),(1737,126447528566823),(1738,8855301948225745174700),(1739,8965986917367544127627),(1740,1099011913835569335),(1741,124806113878154),(1742,222659493994568),(1743,11806461178467314008089),(1744,98967926202513),(1745,224308761436232),(1746,1040432681274515591),(1747,6863017558368784269427),(1748,12987070839973661597713),(1749,1121530463808970936),(1750,8966135553199758000274),(1751,5111697105610455293368565435588670),(1752,963849490866511951),(1753,1121529912375124149),(1754,64682844574687970797797405),(1755,227057741840443),(1756,136904835883177),(1757,12765570287405265018909),(1758,9187577559522083152025),(1759,1139547611231649980),(1760,4722789871267766296605),(1761,14020102025498824761404),(1762,91276187042908412123127846),(1763,950361788171845811),(1764,1139544311153205436),(1765,7896134252353080664079),(1766,37782363281649782474809391),(1767,995365892702011454),(1768,9335174031207529119901),(1769,1139544311555612853),(1770,7627107077052457967525339045756980),(1771,103916131229862),(1772,4612194976866689835055),(1773,73146875104243433854066857),(1774,96718788480624496822681655),(1775,9298140903427403153470),(1776,9150404801458388541468),(1777,623979815139061685968404971674),(1778,16643727447),(1779,1135043460169924701),(1780,9298276030114096889970),(1781,792320315233275877971072507921),(1782,13651113095329869389874),(1783,66497856833793073716871316),(1784,1049431081818857606),(1785,6973445772295923023920),(1786,76169411027718040785748122),(1787,102816619585650),(1788,936862535503691847),(1789,96718788228421267952574481),(1790,6789090952341407989849),(1791,7600761188634916823101),(1792,9187451442788792991913),(1793,1116971878398484496),(1794,5111781310921011705068528291528766),(1795,871584749912737488353924669457),(1796,309521584070648503351145373713),(1797,136343804387383),(1798,121508585685149),(1799,9298262516566905512115),(1800,981897974504890385),(1801,7140032177226632345236223594332254),(1802,529900602102239621902550679569),(1803,9187577548526832779416),(1804,41875590804626043737734984586106691606),(1805,38690238436155800907399228),(1806,83567246254135),(1807,864786796167815192),(1808,4169387534761620635695),(1809,139104933027954),(1810,1139547609419391129),(1811,9335174031209408135340),(1812,9335137985368885264541),(1813,72543149884024840212119614),(1814,72543149884024840212152382),(1815,9150404794861318774800),(1816,6490985146439458115534816769703983),(1817,7600923328665922953231),(1818,38689795678268134542286895),(1819,508966138500841551),(1820,1117012018358452376),(1821,6490995067489639504846908025143343),(1822,316946805606018193319770128431),(1823,25390246441301327309316143),(1824,224306613780509),(1825,15089729419808250069021),(1826,15089999668772650590265),(1827,85766269542459),(1828,299609599688991978583224606749),(1829,15237474523479766589457),(1830,9335174000970690699378),(1831,79169199677487),(1832,6604510890821396422682),(1833,28110882955774701039091752),(1834,8929264565456276480169),(1835,53175245572228331539964294621739474958),(1836,1121528813870317752),(1837,7707632599820903830486333428211784),(1838,9334894775044209442970),(1839,13872496536164938293303),(1840,616566985831122729758635704488),(1841,1121528812796190873),(1842,1035941177416278155),(1843,36574175430877294155456559),(1844,623997043402050974995499638963),(1845,38689869402176441069002778),(1846,1094478076094881946),(1847,16106790991),(1848,9150512902143969075257),(1849,1859751),(1850,16913219677),(1851,9003105606937009922230),(1852,9187573055923462537397),(1853,1121529913448792245),(1854,626472924476831487217068597400),(1855,864776896603971648),(1856,1094475326778589318),(1857,76473265935729366899589276),(1858,626472622208311955327712370860),(1859,9335169527061702779053),(1860,106111194562672),(1861,12953067632),(1862,38690090862203210962550840),(1863,12323460948322952011823),(1864,827013466340099226410513023023),(1865,12323460982411637743663),(1866,113648177732349567897174072),(1867,2031745),(1868,9335151511560460345516),(1869,106111530139760),(1870,1094498966950027442),(1871,16913399937),(1872,16644751449),(1873,1080963428250927248),(1874,7895855029178331422735),(1875,8560118009301033877543),(1876,534855084150508445653022220424),(1877,1966209),(1878,9335147007960497430700),(1879,4722875441310490673169),(1880,76171182036733110419898430),(1881,1139543209829400749),(1882,76473745668169972097417368),(1883,136902150684784),(1884,8855473044873370263623),(1885,1117005967486820430),(1886,1116994972370542650),(1887,871584748658467005222938722396),(1888,79170139185167),(1889,1135043455740772441),(1890,1135043456009175133),(1891,1135020366264770638),(1892,871585957584250582256719716440),(1893,1135039057962598493),(1894,539804728908916651923290013831),(1895,8966135552649935339698),(1896,1135024764043100249),(1897,76171513983567890065268905),(1898,871584749913088801013112750172),(1899,1035911484024758359),(1900,8043708236831480209423),(1901,6125881977415719326687508350492710),(1902,103366643761309),(1903,4908882930625964778946045627850778),(1904,7707939646129764596837884078243900),(1905,9187523499831867146419),(1906,9335174031208804188328),(1907,626472924476808980763803721880),(1908,626472924476754926023403176088),(1909,623996742240588307801560432825),(1910,4722875441310490812478),(1911,9298276039463301185714),(1912,9298253493974487982230),(1913,1089984369185931345),(1914,5111781311528573523746344162279480),(1915,871585957584304625453523255384),(1916,599232500034174211926862971030),(1917,599232500218713710257996415126),(1918,8855085744101979258942),(1919,596756619291466620428480790696),(1920,5111783787408320417956270672560295),(1921,62478827583202574600534130421159043088),(1922,131956832059439),(1923,596745436543167744371519226010),(1924,1040450275608486038),(1925,626471111014243031384363171990),(1926,626472622245376595656147402902),(1927,981897978934173774),(1928,76473745663672971553079447),(1929,9150553451042148909206),(1930,76473745663680668939780263),(1931,614084153875772442266758742151),(1932,316949224232528776009641082936),(1933,76473487305655004100452498),(1934,76471679376112044857458838),(1935,616568195125877223662843969680),(1936,5111783787408652625982233968566452),(1937,111225898316026437949579281),(1938,1035937327380496551),(1939,601704149019882718219608490137),(1940,38689795660254836148264977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568819,get4 s2568819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c24e8d970325 0x365e5ba8a1b034e 0x1e3477b8ecb1205 0x16a46ad4ef78dd2) (w 0x3cae1488b75093a 0x224a754cea907c5 0x1ba43c68be71b5e 0x3c0c23b8eca9b5f)) (q (w 0x1ba43e58903120a 0x3b2c2808eb09d97 0x14046a74eb18cd2 0x230441b88a50c82) (w 0x392c3c64f2d918a 0x392e4058be71142 0x346c108c4ad0421 0x355c7634f2f8202))) (q (q (w 0x200c4538e150ed6 0x17e4797891d117a 0x38562fb821702f2 0x145e4814d18e5) (w 0x346c16f84ad0366 0x36bc797cb050202 0x5e410b8e150bf2 0x6345084e158bee)) (q (w 0x284421d8e149423 0x17dc0bc8c7d0512 0x155c6b54a11842e 0x240c4828d699ad2) (w 0xacc30e86849c2b 0x284c6bc82af0762 0x284e10b817918fa 0x3afc761855719c5)))) (q (q (q (w 0x3cc6374878d1c2a 0x284c21d8f338bf2 0x28462fb8a1102f2 0x9143098b791a9d) (w 0x231c401883906ae 0x276c509c877119a 0x2de651885870f26 0x353e41085031151)) (q (w 0xd341d882390c26 0x1e3c4ed89810d3a 0x5b46a485850f26 0x169416d82df1a5e) (w 0x18fc7688d350b62 0x3cd410883789e6b 0x28c45bc84fb0d0e 0x284431781790bfa))) (q (q (w 0x11dc5094211842e 0x20ea1bcc8c71006 0xde2317c7f108ee 0xb7a1bcc79313b6) (w 0x13ec6998101127a 0x8442fe8e151427 0x21ba108c43b02f2 0x21c25bcc8711d22)) (q (w 0x18ba70ac8130a06 0x234a748c9051572 0x3a44757c80b1d5e 0x18bc1ab8b189e6b) (w 0x140c4194b198afa 0x1b942ab8f37901a 0x3854343863f1632 0x2c6679a84fb1da2))))) (q (q (q (q (w 0x34bc5288a0f0365 0x2c6408082df1a2a 0x31f41448a111e0a 0x283e108821702f2) (w 0x1db258ccd331e69 0x12b46728dbb12c2 0x13ec67184f5091e 0x40446688771d22)) (q (w 0x9d45088a0f1632 0x84410b817918fa 0xabc1d842118876 0x1db67908c7d1d46) (w 0x276c2878f230fdd 0x38144b0c8e311d2 0x3c7c3424a0f8d72 0x3af47044aff95fe))) (q (q (w 0x16c457f809b10fa 0x24443c989db0c26 0x21e42ab8477048a 0x21fc3fb882d10f6) (w 0x20ea63ec2170136 0x160a702c7f11e52 0x234a1bcc55706f2 0xde479cc80b1e52)) (q (w 0x16944c843799c0a 0xde427d86871e3e 0x5e410b8aff0b62 0x1a721bcc2111422) (w 0x11dc4bc46a98d52 0x3a4440588d911a6 0x5e463e83791426 0x1ae21bcca110422)))) (q (q (q (w 0x1db476588cb12c2 0x8440bc8c7d06f2 0x3ce2108c2171422 0x8421bcc8d30f12) (w 0x6b463a421182fe 0x1904484476d8016 0x8460be821092c3 0x32a2508ccdd1025)) (q (w 0x84418785f70b22 0x31f604d8f349427 0xc34699817910ee 0x284c66ec211061e) (w 0x284e108810105a6 0x13e478985ab1d9d 0x6cc74082e08b57 0x84418582170bee))) (q (q (w 0x16ac5324e059426 0xa4c2588bdd05c2 0x85c7028cdd0016 0x284c108830f061a) (w 0x38162fc8dae8b57 0x1e343b385f916f1 0x21fc41685570b06 0x34cc2fb8e050136)) (q (w 0x8441868179061e 0x20e421b88cc9c0b 0x3baa21bc78f1302 0x164441f84ad0bf2) (w 0x24ec47884f69d03 0x10dc25385dd0c3e 0x342465c8a3f1c26 0xc2c1d7830d0bf2)))))) (q (q (q (q (q (w 0x38142fb8e811426 0x24ee0bc8211061e 0x342449d848710f9 0x381406a85f71d02) (w 0x8441868179061e 0x24ee0a28c00890f 0x14c497806100a9 0x384c21b85dd0326)) (q (w 0x21dc2fe893b1a12 0xc2c187830519ba 0xebc1d5830d02f2 0x121c2d58a130422) (w 0x338c1ab87e480a7 0x24bc0918c7d1d86 0x26c58c8603012a 0x6cc17082751422))) (q (q (w 0x284c2d5848700a6 0xc2c18782e3042e 0x14e108830d02f2 0x106c0e886330b5d) (w 0x17dc66e8b8d07ba 0x3f410881ad05c2 0x26d45f3405580a6 0x36bc04d887116f2)) (q (w 0x23c45b38436890f 0x13dc27c84a710ee 0x34240a68e1319da 0x17e42438e811972) (w 0x24d221bc007000a 0x121e256883f14a2 0x5cc2d5c0990c05 0x2c642c88487029a)))) (q (q (q (w 0x15421b8a110136 0x14c002800701fa 0xc341718217075e 0x5e4108830b061e) (w 0x1904306405382fe 0x21fc43d887d105a 0x3cc202ac09b1026 0x5e417180550bfa)) (q (w 0x844186830f00a6 0xb8c02a8f32886f 0xc34187805302f2 0x283c79a44878422) (w 0x5e402a8437090e 0x844187830d05c6 0x187a029c17f00a6 0xed45f280558bea))) (q (q (w 0x188c2e789830a42 0xc3c73084991b1e 0x356c499810101da 0x17dc24e8a751de2) (w 0x17dc69e42118522 0x121e6028806886f 0x121c3b98dcb0ff9 0x2540b944879db2)) (q (w 0x11542718ea48933 0x104c3c687670ede 0x35a429f848f0b0e 0x18362a18d491d8e) (w 0x309c09783c71e59 0xb5c02081d50b62 0xedc1a683ad0daa 0x1942b78ceb0696))))) (q (q (q (q (w 0x123c2a0853d151a 0x3f465784e51af6 0x23ac3c6876f0ece 0x14c30685830f22) (w 0x34cc0bc80d702da 0x99c578462382fa 0x260431181931dc2 0x2c30685830f1e)) (q (w 0x5e42fc8f33093a 0x5f421b8d330bee 0x3dc07e80d70d66 0x85c029821102da) (w 0x13946a289c08c1b 0x1dbc4538623995e 0x14da49ac5830f1a 0x74c2084537887e))) (q (q (w 0x2ce15e80b28823 0x3642154c1010551 0x26c19a42bd842e 0xcde04d8336866b) (w 0xe62199c09b0665 0x15ec64543998136 0x24ee2b88dba8af7 0xc7a507c0751d0d)) (q (w 0xa145e6431f831e 0x246636589189423 0x2aca1aec6bd06b9 0x1b0c2444a138aea) (w 0x2ace2b88da88913 0x37ea4f0c39113c1 0x1b142cc4af1871e 0x2c6603a8c0e8b33)))) (q (q (q (w 0x17525b3c6c31e45 0x8146c445d58322 0x2f3614a8d8496f3 0x1ee2602c3911bd5) (w 0xe5c73347b9872e 0x23ee36288fa981f 0x2fda4b2c6cd12c9 0x15dc6434bf78d92)) (q (w 0x1cee2b9873a8aef 0x386a560c38f1581 0x1b3471e4c278d7e 0x321e2b98e0698fb) (w 0x1c6a3b9c5710ee5 0xdd4603471b872e 0x1e1e04d8786980f 0x35b22b9c57317cd))) (q (q (w 0xe4448c4be78136 0x284e3628a129233 0x370a2bac5750b31 0x1b245fa45998d7e) (w 0x2b163658ac497eb 0x1e72602c6c71809 0x26c4b2479d860a 0x2b063638ac092cb)) (q (w 0x38d22b8c571184d 0xe4463e4c278d96 0x14be2bc852e98fb 0x17e47998d091269) (w 0x5fc0bc85f70c1a 0x14c10884371a66 0x15e606b817d042e 0x15e41d582d3068d))))))) (q (q (q (q (q (q (w 0x3c1a2bcc05302da 0x4bc44f460d8d66 0x161c6b48582825f 0x322e236857a926b) (w 0x336465cc05f18d9 0x5cc557834b051e 0x15e410b8211028e 0x227266cc0530d66)) (q (w 0x392c34e86411d1e 0x1e343b3812f1e5a 0x160c3c789811dc2 0xd2c14789ef1a12) (w 0x5cc306834d155e 0x1acc2bc817f0bee 0x10dc699817919b2 0x5f410b80530422))) (q (q (w 0x33660d281928c1b 0x2c8e3598b230761 0xcf40058cd905b1 0x50c09f849d1646) (w 0x85c02986b30c1a 0xedc0fb460d8af2 0x15dc6ab88b083ef 0x7dc25c899f0f02)) (q (w 0x19ac2d8861f08ca 0x4bc33b867907f6 0x1e343c8876711d6 0x17e455789350412) (w 0xd2403c828f00ba 0x5e42fb8173068e 0x84421b8d3302fe 0x15e40be821700a6)))) (q (q (q (w 0x18341d583af05c6 0x1e9474783fa8af3 0x17e46848edf025e 0x160c3c687671206) (w 0x15e409181471a12 0x5e42fb860d05c6 0x84421b8d3302fe 0x4be0be821700a6)) (q (w 0x15bc22484430c3d 0x187a2bcc4a50a7e 0x6c425d85f503ee 0x273c005805f0af2) (w 0x69413381c70f0e 0x1acc16f8eff1a36 0x3ccc15480d5051e 0x5e421b85f70bf2))) (q (q (w 0x844080817d02fe 0x4be029812f042e 0x2c03284630c05 0x195429083ff17ca) (w 0x286c4c18d971a2a 0xd1c1b4834b16ea 0x3cac77741f78522 0x5b41a3836703ee)) (q (w 0x5f416e8b0502e2 0x5b477841f78522 0xa440fb83ab068e 0x2eec1018a7283ef) (w 0xc7c780870e8423 0x26ac636800a863f 0x10de794880286d3 0x10dc2bcce191151))))) (q (q (q (q (w 0x1ff46f687fe886f 0x1ba44aa8911100e 0x1a743eb87dd0f7e 0x3b446a78a5f0c7e) (w 0xda4684843709f6 0x3f407b82750c06 0xb7c16d834d01ae 0x3b4c0e385d116fa)) (q (w 0x16c4108831f1722 0x5f40bf817915fe 0x85c029812f03ee 0x22647608454838f) (w 0x28c40058c6d0826 0x85c029812f03ee 0x34cc49a878d0ece 0x5e40bf817d038e))) (q (q (w 0x10da18fc0f701fa 0x27341de85af0b62 0x35c18f8d09090e 0x1dbc3b38a310b26) (w 0x24d40c981a70f1a 0x5fc0be8d330bfa 0x7dc0e38211093a 0x4bc0bc821700a6)) (q (w 0x10de02982111a72 0xf9c243c4771e05 0x8e41f3c8c71196 0x23ac354834d0762) (w 0x1e3c3c889db1302 0xde468487410f26 0x17d41b4831e8beb 0x71c0be8d33086e)))) (q (q (q (w 0x5e40bf821703ee 0x3dc07e8053025e 0x180c1478970838f 0x2dca18fc2dd1792) (w 0x267c25c84cf0772 0x71c18f817286d3 0x10dc10b8053025e 0x276c47583e6838f)) (q (w 0x8e42c187930f22 0xcf428883b11a66 0x5f40bf82dd05be 0x51c684816d03ee) (w 0x85c097817900a6 0x4fc0a1876d038e 0x200a0e3c053038e 0x10de30983e788ee))) (q (q (w 0x23222fac99316f9 0x232c41c88cd1c12 0x34cc79a8803118e 0x7dc0be817f02f2) (w 0xc3c10b8053025e 0x69c18f41c7838e 0xa1416f8a730326 0xa3c5e4800b00ba)) (q (w 0x7de497810105ba 0x5bc0a38cef139d 0xa3c0fb831f8202 0x7de08082df05ba) (w 0xa3c5aa85ab0015 0xd241a38aaf00ba 0x164c2d5c92f0202 0x17bc0c9460d842e)))))) (q (q (q (q (q (w 0xc7c0d882e10682 0x18340a38143027e 0x5f40bf81790202 0xc3c1d783050616) (w 0x14c10b81f70756 0x40477881c7025e 0x3a12029c053038e 0xdac24e8661041e)) (q (w 0x1ffc2a587f0825f 0x307410b812e8363 0x1504741412f80a6 0xed463a80651aaa) (w 0x1a2c515865d0a42 0xa3c0e081cd0d0a 0x2d441a382110326 0x30740be817906d6))) (q (q (w 0x292430141c780ea 0x10fc221800b0eda 0x83c3578bbf0ad2 0x50c09f8f1d05be) (w 0x3a8c0e3816d028e 0x85c60e812f00ea 0x5fc0bc805306d6 0x1ffc64b8808825f)) (q (w 0x20ea0e3c8070ffa 0x233c45a88a91abe 0x1fc42a581c683ef 0x71e0fb8ccd0ffe) (w 0x246c31784771af9 0x71c0fbc903120a 0xd2436a81230bd2 0x1774625834519d6)))) (q (q (q (w 0xc1418786611a66 0x5fc0be812f0616 0x4be029836b02f2 0x240a0e3cea319b5) (w 0x152c459443f8876 0x183621f85ef9072 0x85c35582b31591 0x17dc13381930c32)) (q (w 0x5fc10b81c71d66 0x1ab2133c0530762 0x2fda317c5430cc6 0x1fdc12286a98b66) (w 0x1ace43c887510fa 0x7dc0c9809b1caa 0x21f45b387f68e1f 0x26c4ed887910ea))) (q (q (w 0x1d062c189030f26 0x28c44b585f31699 0x14f4359809b120a 0x64a3a0c7410a86) (w 0x1d0638787411caa 0x229a3c3cd330c19 0x290c06b87a589c6 0x17dc4c887cf034a)) (q (w 0x150c4bd853d091e 0x21dc04d89030fce 0xdec3a082170f0e 0x5f4699826706ee) (w 0x14c097817902fe 0x99c1bd83770326 0x190c37a426780a6 0x240c58f862e8e83))))) (q (q (q (q (w 0x64a317c43b03ee 0xeac31787dd8baa 0x14c133830b060a 0x34cc0bf8179025e) (w 0x2514005426782fa 0x18be0a281410536 0x1c3e0c7818d0e1e 0x357c5c2897710e5)) (q (w 0x21c443d882d0d66 0x2b2249ac1230136 0x150c5188f1b0bfa 0x7dc48189050282) (w 0x14c10b870f126a 0x34cc0bf8179025e 0x1c3e133816d02fa 0x28c42fe8e950d59))) (q (q (w 0x1f9c482854311d6 0x4bc029843b1206 0xb8c0be8d3302fe 0x1e1a387c70f0756) (w 0x5f40bc818f0c5e 0x18be097826702da 0xb745108543087d 0x5b40be8d330326)) (q (w 0x1c3c759812f04ce 0x1f72133c62f00a6 0x99c18583050756 0xb62133c0530e1e) (w 0x1f3c4d5443f832a 0x7dc4bb853f0a7a 0x1a9430188770136 0x7040d284fb16fa)))) (q (q (q (w 0x39544c88d151a4e 0x5fc1878179031e 0x17f451841f780ea 0x21dc04d862f920a) (w 0x35e403a817f0e1f 0xc3c10b812f03ee 0x5f46a1805304ce 0xddc7518d6e825f)) (q (w 0x85c0bf812f03ef 0x4be029826700ea 0x4fc1708e731b59 0xa441a3816d028e) (w 0x16cc794426786d6 0x200c46388bd0f0f 0x5f4699817f1196 0x14c133817f0e1e))) (q (q (w 0x99e097817d1a66 0x1c3e359809b1df9 0x200c44c846d1975 0x17dc2fc88cb114e) (w 0x3b9a133c26702fe 0xc3c73e8ee90b22 0x14c097817d04ce 0x16ac6518a46825f)) (q (w 0x164c35683b10892 0x4041c981c70cc2 0x180a0e3c36b03ee 0x4fc00581ad1e2e) (w 0xd1c0308cc3028e 0x71c1488a6f13fa 0x5f40bf810106d6 0x71c0bf870e838f)))))))) (q (q (q (q (q (q (q (w 0x99e10b8053025e 0x2fc0618aab1a01 0x18ba2d5c29b0012 0x99c5c285ab0552) (w 0x71c0bf81f70202 0x18be10b8053025e 0x2e142d5893d05c1 0x13ec27b84f51df2)) (q (w 0x5fc0fb81010c5e 0x85c029812f038e 0x18c40d38d3e8b57 0x85c0fb82dd05be) (w 0x18be78684a7095a 0x3b6c387c93b1071 0x31943a282e1032a 0x1c843be862f0756))) (q (q (w 0x161c04d87990f1a 0x12b42538a3110ee 0x99c78685fd091e 0x5f40bf81790202) (w 0x4bc2d58217038e 0x2a0449d426780a6 0x123c2568ce50c5f 0x338c75e84f50136)) (q (w 0x71c2d5826709f6 0x4bc0808053042e 0x3c720e3c17d02f2 0x3c2c2ea4267964a) (w 0xdac24e8267031a 0xb746968d1a84cf 0x18640e545ab964a 0xc141bb8d6f05ba)))) (q (q (q (w 0x99c2fc8a0f0b56 0x16ae09688388397 0xd3443b88b30fca 0xb7413a863118ca) (w 0x186625685911686 0x3c4c30c830b1e15 0x5e42c881cb1686 0x4040e3826702fa)) (q (w 0x17dc10b8053025e 0xc7c10841c7838e 0xb7c16e8f1d051e 0x118427c41cb8202) (w 0x2fc061892f1a02 0x72c14d80070012 0x7dc080830f05ba 0x3c520e5c17f00ea))) (q (q (w 0x1d416f81cb1cfa 0x85c0be81c7061e 0x14e097810100a6 0x3072097c0091971) (w 0x16c430f41c78616 0x7de282881e8397 0x312c1048e85038d 0x71e1b5866116a2)) (q (w 0x99e4f88a950f11 0x13945fc83c71161 0x11be237857a88c3 0x213a0fbc1f7114d) (w 0x5c411b461984b2 0x264416d82df0676 0xec40c7884f0342 0x186618580530c32))))) (q (q (q (q (w 0x3b823eec5ff109d 0x1e3c3b789810c46 0xd0a311ced50f1a 0xd040b9493585ae) (w 0x79c11486d105b2 0xf0c1a44945844e 0x269c0b689348787 0x332451a83c30352)) (q (w 0x3b2c21d83af128a 0x5f4699817902fe 0x25c4d783428787 0x78c323809302de) (w 0x24d421d8eca926b 0xf0c6b783b10326 0x5fc029884f0c32 0xf0e0be8d3302f2))) (q (q (w 0x19e43c486410671 0x11dc3c888fb11d6 0x24d40c947899242 0x213c2ff83c2926b) (w 0x1aa43fb43c380a6 0x1aa604d887910ea 0x1f2c2a484871169 0x1ba44818eaf120a)) (q (w 0x25ae2808870928b 0xce24c1c09b0d52 0x20b2133c9f104ce 0x21ec43c87f71c12) (w 0x30cc758809b10fe 0x5f40bf88cb1a66 0x14c42785ff02f2 0x35fa1e1c3c30c32)))) (q (q (q (w 0xf0e1e1861980a6 0x3bd24c9c053109d 0x1e745ba426784ce 0x213c533858b1ab6) (w 0x14c21d89cd8522 0x5fc79a4a218786 0x28865108d3302f2 0x61c2808db51065)) (q (w 0x14044574a818306 0x61c79a8a811557 0x140479a4a818306 0x60c0c38a811152) (w 0x2734510843b1196 0x10da0c3c3c300a6 0x149446243c38b66 0x61e30c8186886f))) (q (q (w 0x273a4e6c21d0ce9 0xb7c12981a90126 0x40415480d5051e 0xb7c14289bc9443) (w 0x24d24dec72305ba 0xc1418583af0756 0x264c0c38101137a 0x4041168b82860b)) (q (w 0xc144c48187050e 0x24d608082dc8757 0xeae0c389930756 0xb5c0618b330b35) (w 0xabc4c8829b032a 0x1f9c3d185b3126a 0x232c45e88c70876 0xeac0c383050762)))))) (q (q (q (q (q (w 0x1ba43e589cc830f 0xc1421d85b3119a 0x22f4463818705c6 0xc1421d41879196) (w 0x5f47618524860b 0x143c55c43ab8c42 0x27360be881e937b 0x143c49049bd937a)) (q (w 0x60c0c2881f1006 0x1e341d589bd1072 0x22f40c383050dd2 0xc163008a30830f) (w 0x61e4658187118d 0x1df419a8b011821 0x11dc57443ab8e6e 0x1fdc32085b30a1e))) (q (q (w 0x1cde43d88751026 0x264a4dec18f1bb5 0x61e0c38a818bfe 0x21da574c30b1ca9) (w 0x14b44594aff866a 0x13ec5964b018efe 0x2c7e4938ae4960b 0x61a591c30b1379)) (q (w 0x5bc32341878c32 0xc2c33081c71896 0x71e1b58c1d1ade 0x35cc3ce816d05b1) (w 0x95412c8cdb0daa 0x61c1b581c7075e 0x2b4c0c941c79326 0x16445a3823103c6)))) (q (q (q (w 0x17ec0e3829113fa 0x71e0c3836b1326 0xb6604d898310f9 0x1b5a182c3051209) (w 0x1fdc124824f05ee 0x21f443c88751026 0x92604d839905b2 0x34cc124817f1c55)) (q (w 0xe6c160817f02fa 0x264c3008217038e 0x14043db88a48493 0x234428088a885b3) (w 0xc2e4b5887c85ef 0xe6611c825d0d51 0x11ac3cec60110dd 0x58c17187b791f2))) (q (q (w 0x204c43e88750326 0x25ac186816292d7 0x21f41cc8d670326 0x71c59181870136) (w 0x19143a043999326 0x27c448085bf0672 0x64c0f8816305c6 0x240c482843308e6)) (q (w 0x25ae2a588b88b7f 0xf06482846b0781 0x24744aa89211005 0xf042df8d6704ba) (w 0x264c0e38b230732 0x19143cd4399830e 0x27c448089ff0b7f 0x19160f8816305c6))))) (q (q (q (q (w 0x64c6b3825d0609 0x24143e584330c8a 0x21e46db809b1206 0xe6446888bf119e) (w 0x61c4c981c71646 0x3bb42928896860b 0x10ec310868f0782 0x71c4c983050c02)) (q (w 0x272a182c8c7030e 0xb7c1ccc3bd032a 0x207c07a830d09ee 0x1e8c28784fb0783) (w 0x64a322c09b0fce 0x13d40b187451d32 0x238c07a830d0a46 0xc1427d88770c8a))) (q (q (w 0x61c4c982491646 0xe22322c8cb038e 0xc3618681831e4e 0x1e8c1e043899026) (w 0x143c1c4809b0fce 0x238a1c4c18709f6 0x232a186c4fb061a 0x19146e9830d0712)) (q (w 0x264c1248591038e 0x18644638305030e 0xa3c68341879502 0x9262ab89ea838f) (w 0x2412182c3c31179 0xc363f388eb090e 0x21f443f873710f1 0x21d44b0887a8713)))) (q (q (q (w 0x318a1e0c87f10f2 0x23a43e588230b66 0x1ba428788e31d86 0x135c78943c384ce) (w 0x2f7414980fb0c72 0x3ec4cd44878962 0x50c0bb8de28c33 0x264e17e88ec8c8b)) (q (w 0x221c44587870ff1 0xbf463047878722 0x266e70f8787108a 0x22444468249105d) (w 0x5dc3ef89eb9116 0x257463749ff9336 0x3cd44a2800b1462 0x34224a2cd3312f2))) (q (q (w 0x5dc4818ef718de 0x7140d94a818286 0x22444b0888c95a7 0x2514540800a964b) (w 0x275c0c38d3313fe 0x108c0a2853e928b 0x5dc77b8d091503 0x222a596c9030a86)) (q (w 0x208a592c887164a 0x2084413881d12c2 0x25861338b2505fa 0x3dc5cd4b339086) (w 0xf0c0c389fe969b 0x61c599894505c6 0x39d431149459a66 0x34cc1a4834d0c02))))))) (q (q (q (q (q (q (w 0x24c0a1817301ae 0x188e4a2800b03ce 0x1e4c11c89db0609 0x108c16b8c8d046e) (w 0x24c636834b02e6 0x34cc005814703ce 0x28c2182c623128a 0xbf463688fb0846)) (q (w 0x222c3a188210016 0x61c3118147060a 0xf3c41143059a66 0xe7617e839d104e) (w 0x19e41fd8bf90671 0x2604475839d0cee 0x1e3c3c882810ede 0x27ac68485830f1a))) (q (q (w 0x34cc0b980d702ee 0xce406b85788673 0xce6699898d02e6 0xd2c16b8645046d) (w 0x1b44047817303ce 0x23c19c814702e6 0xc164a28187060a 0x23ec33587890e85)) (q (w 0x5cc4d4808f1462 0x275c07b813f05c6 0xc164a28d33060a 0x258219cc2fd103d) (w 0x190447e439d9a66 0x2084413881d1046 0xc141ce43cf8f96 0x5dc4164305830e)))) (q (q (q (w 0x21ec1c482498492 0x34cc04d887f10f2 0xbf41e74305860a 0x2c9469983c30dd2) (w 0xc160c38d33060a 0x356c5ba82311551 0xa445338a6b0b16 0x16445088d5a8713)) (q (w 0x298c537439d8522 0x50c1ce43c38522 0xe241e187d30016 0xbf43db43cf860a) (w 0x21e42bcc8751026 0x61c04d884310da 0x25e423b87f88c47 0xde415e86b316ca))) (q (q (w 0x28ea1bccb2d109e 0x234c43c8b65165a 0xde642783791116 0x1d844398dd91109) (w 0x108c3014645886e 0x188c0c383788cd7 0x1e6a1bccd33079e 0x25e4219854f0c92)) (q (w 0x354448089f10476 0x21e441082fd16ca 0x213c44588d3117e 0xa4c2598c388d67) (w 0x1acc32283790016 0x188c0c38621109e 0xc166998305079e 0x205c1bcc3551b3d))))) (q (q (q (q (w 0x18044b9886f1142 0x1d1c3c4ceed042e 0xc141e786230dd2 0x2082182cd33030e) (w 0x222c469887906f2 0x1ba43a3830506f3 0xc160c383cf0c46 0x27fa1e7c4651bf1)) (q (w 0x28840c38e1f0a1e 0x3ec5324791860a 0x28cc4b047b7851e 0x1e460c387910fa7) (w 0xa441c4810114c9 0x1cda3c8c3050f22 0x21e443d8ebd0492 0x61c3e9809b10fe))) (q (q (w 0x14f4489853a8493 0x19142a184ad090e 0x18840c386b31206 0x213c18282490c46) (w 0xbf478c42498f22 0xc1645888851036 0x1ba43a3878906f1 0x1e4431181870492)) (q (w 0x2d942648bd48493 0x276c3a3835d0eba 0x239440a88d50dd2 0x142c75e8ec311d2) (w 0x188c124850f0a0e 0x214a124c1870f22 0x20a442b88511c12 0x5ec0ba87870fe6)))) (q (q (q (w 0x3b404989a686f3 0x188e35889d90016 0xde60c3824906f2 0x2cd43af856d05b1) (w 0x30fc2698a3119d6 0x34c46d809500ba 0x4840bd817302ea 0x6cc5698143031a)) (q (w 0xb7416f800b050a 0x3b427d86b113b2 0x222c1c8885085b3 0x61c1bc862305b2) (w 0x5ec18642d98492 0x27645308b9a861b 0xb64186824886f3 0xde60748378861b))) (q (q (w 0x36741ad8c1911cd 0x231a269c9031b46 0xb8c3dd430d861a 0x232431582750a46) (w 0x229c07a84f5091e 0x1f2c28084fb043a 0x87655b87c10dd2 0x92416c830d119a)) (q (w 0xc362c88dac85b3 0x3d4005839d0296 0xa441c483c306f2 0x1d5a16cc24905b2) (w 0xd440c589090c86 0x231446b847108e6 0xe266ec89791c42 0x19cc2b6c5b909a5)))))) (q (q (q (q (q (w 0xe2446988bf0e86 0x2c9413382fb05ea 0x1ba43e5884f0782 0xe2616c81871086) (w 0x140445380f51df5 0xb64124838909f6 0x1ef427d8bc08713 0x1fdc12888ef1306)) (q (w 0x21d443d864102f6 0x1ac4436887f10f2 0x182434d46458136 0x23041aa8b650c82) (w 0xd4447346b3918a 0x1d5c3ae818b17aa 0x11cc35989090996 0x1f5c17d82f508e2))) (q (q (w 0x1ba413389791206 0xe243228b250782 0x1ace0c3824905b2 0x1a6c3cd81ff11cd) (w 0xbd42a9854f0ce6 0x99c35d87cb0fae 0x233c3a188bf0dd2 0x61c59288d306aa)) (q (w 0x15243d5859883ff 0xf0435981fe84cf 0x92416c83890c8a 0xd5443d41ff830e) (w 0xf0633786410746 0x1ace17080c31705 0x1e8c4e5821d1189 0x65427b83bd0fce)))) (q (q (q (w 0x3d427d84f50d66 0x9243228501114e 0xe2416c818703fe 0x94435441ff918e) (w 0x21e410ec17b0fee 0x21d21c4c09b10da 0x10dc6ec86970916 0x1ba471089030f66)) (q (w 0x213c0c388890c42 0x9240ff81870712 0x1a443ce464585b2 0x132437a469190ea) (w 0x153c239824d048e 0x25e45b287470aa6 0x10dc34886e91206 0xe2431086451112))) (q (q (w 0x61c12482d903fe 0x2f545c441ff918e 0xd740ca875d05be 0x22f426485b31396) (w 0x1f9c3a387b30f46 0xef428585070dd2 0x229c07a84fb09ee 0x10ec44488cd0a02)) (q (w 0x61c12482d903fe 0x5dc73f41ff918e 0x35c08088830ee6 0xa3c5318b9a8493) (w 0x5cc042800b05b3 0x330418e8c6c86bb 0x924441800b110a 0xd7406b810101ee))))) (q (q (q (q (w 0x263444688871336 0x5ec3c34249830e 0x9260c388450492 0x5d404a8ad31d51) (w 0x13dc06a800b05be 0x20541bc80f5139e 0x13ec280850f1106 0x212a124c1870492)) (q (w 0x2b842718143161e 0x21244d380d70da2 0x1adc0488543139e 0x11ac3b78955108e) (w 0x19e447c87cb0fa2 0x61c70f82fd1336 0xe4442685b310a6 0x2fdc3f940918492))) (q (q (w 0x61c048817b11b6 0x9241c8884d0b66 0x2fd466588288123 0x16c02f817511b6) (w 0x273c005817b133a 0x143c4ee8e1f06f2 0xe4442685b30122 0x14fa02dc1870492)) (q (w 0x1943ca8dad0d4a 0x2461a3834b0b22 0xaa407b800b0286 0x7fc02d82910786) (w 0xd241b98e5c80b7 0xaa60c388888493 0xc761a58d73193d 0xb5c0c48da1046d)))) (q (q (q (w 0x351c1a5837506de 0x79c4d181430126 0xe26047818886f3 0x4fc1a3817306ea) (w 0xde4005828f01ee 0x61c02d83798c46 0x26c2bc405b83fe 0x16c4368843043a)) (q (w 0x1ef210ec1870136 0x2f040bd87f704a2 0x13ec75e830b0d62 0x210c436821d0136) (w 0x16e04d818700b6 0x21e41c8837910a1 0x61c04d805b1116 0xa44048405b83fe))) (q (q (w 0x8761478b148123 0x92612481e51cb9 0x23b2048c0090121 0xaa442788bd0672) (w 0xde610e800a8673 0x21402e8c230311 0x28cc19c443782e6 0x7941428b4a8673)) (q (w 0x2442bcc349068e 0xd34710462383fe 0xce407a86230c8b 0xce602d884f0552) (w 0xf0c42786450af1 0x7fc02d82a90672 0x15e64d783468673 0x2c1478df3068d))))))))) (q (q (q (q (q (q (q (q (w 0xaa419c884f0486 0xce6463898d00b6 0x2b42246c48d0749 0x150429f848f0a86) (w 0x1916374892a8c47 0x1a4617d82f51ac5 0x24ac48c848b08e2 0x1ba471087470f66)) (q (w 0x190c48446a98486 0x11cc35485070a4a 0x213c3478243121e 0x5dc48386448c87) (w 0x271c71046458486 0xce40ff86430c8a 0xce602d884f0552 0x13ec28084f5114d))) (q (q (w 0x191607a881e8c87 0x225a19cc339118d 0x2fe429286a98c02 0x1ade48e8eed0eee) (w 0x150c1828b0f09c5 0x247448186b70eee 0x3b469988a70d1e 0x24c0b9892f01ae)) (q (w 0xce402d81ff030e 0x3bb47878902860b 0x1cde2a583f68d6f 0x122235bc6010d6d) (w 0x2f5436f88e70402 0xbec17a84cb0eba 0x1ba43d98f191212 0xaac5b78dd48e87)))) (q (q (q (w 0xb8c33a83a3074e 0x6545c182df0c42 0x22123afc5b31396 0x18be436882f0c5e) (w 0x1d1c3e587a30ebd 0x16123afc6e90fce 0x5ec2a589070156 0x21d447188371162)) (q (w 0x123c1de862f0ebe 0x229c080864309ee 0x51435b84fb0a02 0x240c381430266) (w 0x11c423987428157 0x2aa317c9791206 0xce402d81ff0d1e 0x129c31c40ab860a))) (q (q (w 0x1ade07d8b9a860b 0x25ca3a1c5011106 0x6843a1875f9dda 0x85c005828f063a) (w 0x64c1718416863b 0x35cc1a683730746 0x206414785790ef6 0x71c00544178016)) (q (w 0x15e41a683a305c6 0x18bc280850f082e 0x61c3748747063a 0x91c2398bf0863b) (w 0x239c4bc89030e8e 0xc4429144178dd2 0x105c28088e3114a 0xdcc0c988370372))))) (q (q (q (q (w 0x15e46b9834d06ea 0xc74443800b051e 0x85c3af41b9830e 0x13dc1cc86b2863b) (w 0xe6607d8bdd0c86 0xc7427d8501114e 0xc763f387a30016 0x140445383990015)) (q (w 0x1e8c18e862f09f6 0x3bb4354431d8fce 0x9440c088008733 0xb8c49d83a7106e) (w 0x341c45887470f0a 0x30c25786e9123a 0x229c07a8643091e 0x21d41cc850111c6))) (q (q (w 0x6e418e88870016 0xce402d81ff030e 0x39fc44241818156 0x60405587268373) (w 0x2e4321839883ff 0xc740c0800b0182 0x16c19c80ab03fe 0x158429e405b830e)) (q (w 0x16e02d88c68157 0x1e6a0c0c9b50af5 0x367c60b89f106a2 0x7fe374874705fa) (w 0x2a4202dc05b1195 0x1f9423984bf053e 0x24ec1d18903085e 0x152c6a9812d1b82)))) (q (q (q (w 0x1e14374874706a6 0x24ba14fc09b123a 0x2c14296431d8126 0xce648e87851206) (w 0x2da21ccc0910739 0x2774424858312fe 0x224c0bd8db0882f 0x6dc48185011a66)) (q (w 0x6de2fc84170722 0x6da20bc0ed0311 0x6de2fd83990bde 0x15c217c4dd02d5) (w 0xd241a382b30cc6 0x3b242a183750d5a 0x12fe374878d1206 0x12fa26ec5f900b5))) (q (q (w 0x5dc26e85fb0fbe 0x22240db81751a66 0xe6602d81870732 0x278225fc3c71139) (w 0x212c26ec3910fc6 0x206c3ff82fd0bf6 0x6dc0bb81750732 0x6de02d81871112)) (q (w 0x12ec1db84cd1b05 0x2541e182b70733 0x24497831d0202 0xec05341b7836e) (w 0x2c07b82d88077 0x17be3db800a85b3 0x20da0dbc1b705b1 0x17ec0db42d98a96)))))) (q (q (q (q (q (w 0xbec2b641b780b6 0x190454a84c90ce6 0x1ba43a387e711d6 0x139425f88c08adb) (w 0x290c06b84bf97f2 0xe6451f462f8bf2 0x198e0ba881e8733 0x16a125c2fb0495)) (q (w 0xf3445e46a98bf6 0x139427183eb0922 0x21474943cd914e 0xf3406b85f902e6) (w 0x1ddc48189790a8e 0x1404421891d0ed6 0x61c024884f114e 0x239c17a8c188093))) (q (q (w 0x1ab43ab834d163a 0x28fc43787451426 0x21fc08085f914ca 0x2554427805b10da) (w 0x15142a18761123a 0x61c42189030a8e 0x20e40ff8662879b 0x152c2a383cd1112)) (q (w 0x6dc42189030a8a 0x198c41c43cd830e 0x24743c2893b0923 0x404321848f10ee) (w 0x210c02d80490a1e 0x22f2331c187036e 0x16c0248663079a 0x12602d85fb036e)))) (q (q (q (w 0x5ec44481ff1019 0x3dc0b9809d02ee 0x152c2a285f90c5e 0x1ba43c685830a8e) (w 0x210c48e8777114e 0x6dc02d804910ee 0x28fa0ffc8bd030e 0x2c07d87cf0bf2)) (q (w 0x7fe02d804903fe 0x40427b8ef90c85 0x7fc27d8501114e 0x1f3c31e41b7836e) (w 0xf3600581ff8526 0x1aa402481b70b22 0x142c6e640499166 0x15b45b284c90d76))) (q (q (w 0x26c374874706aa 0x134c3a980ae836f 0x153c264823f1832 0x1404482890316ca) (w 0x24743bb86e90e8e 0x1d1c3a640af8136 0x367434e462f8dd2 0x13241d18c190cde)) (q (w 0x1f5c3a3835516ca 0x190e285809b0dd2 0x15e4032800918d9 0x17ec3ef457999d6) (w 0x22ba331c2a900b6 0x138c45288ab0ada 0x1d165b587808e87 0x1d1433983f309a5))))) (q (q (q (q (w 0x8fc11d87cb120a 0x1d1c1d182f511ce 0x35ec27044d38dd2 0xd241a684d3115e) (w 0x24743bb842300ca 0x14fc24787d50016 0x213c48185430a7a 0xaa402486630d52)) (q (w 0xaa451087de8cc7 0x134c46646738cc6 0x108c0328349069a 0x213c48185430a7e) (w 0x198c15480490bde 0x134e02d85fb0ce6 0xb7c2528ad31621 0x3540808175166a))) (q (q (w 0x13ec1c88e1f13ba 0x1a746e688e68cc7 0x15e41fd84c9069a 0x1d1c28585011556) (w 0x24ba1fdc6e90fae 0xfec339c34900ba 0x1d1602482a909a6 0x9d43158b6b1139)) (q (w 0x123c4d580650696 0x1a742a1853d0a7e 0x1ba43f387c30fae 0x8ec11f866f119a) (w 0x1d141a688e70746 0x1d1c1fd87b70bde 0x61c331884f0dd2 0x134c28782a90092)))) (q (q (q (w 0x442154c05b0bf6 0x29c3bc802b0df6 0x139423282fd04d2 0xf1c5738e1f0312) (w 0x5cc42380d701da 0x31b465c842300b2 0x301c1c888490012 0xef428a402b8492)) (q (w 0x1fcc29f89b70aba 0x10dc03c899d00be 0xac577892f06ba 0x22241c8884d06f2) (w 0x3b427188188057 0x1ddc02f817301ae 0xec411435d891e 0x1d04315403b900e))) (q (q (w 0x12941dd83e90076 0x8e411d824106ba 0xd2c1a6827511ce 0x17c03280590692) (w 0xbec17e800b0492 0x18bc24787d505ea 0x1f0c29e853f17de 0x1f9c2a1843308ca)) (q (w 0x22244818905123a 0x124154802b109e 0xf8a015c18700b6 0x13dc2fc8b110806) (w 0x1ac40ba8b35094a 0x198c70f888301ea 0x148c40f435d89f6 0xb8c337862b04ea))))))) (q (q (q (q (q (q (w 0x1d1c339834d0746 0xde63f387c30dd2 0x25f4188803d1621 0x150c1be8ef30492) (w 0x150c37283790ac2 0x150429f848f099e 0xf62fc850f09f6 0x18ac51386170075)) (q (w 0x14f424784a50492 0x34ec232861e8077 0x150c29986a70dca 0x8e4120866f0076) (w 0xd3413a88e70746 0x19402c83490696 0x1d1c3e1803d00be 0x17bc2fc86e90fce))) (q (q (w 0xd7442788891812 0xac27d85010a1e 0x16c1548049030e 0x290a015c05b0bf6) (w 0x24743bb874301ae 0x17c497848f109e 0xac42188890012 0x15b4466403b830e)) (q (w 0x2e542648dcc807b 0x235a02cc875118a 0x16401e887b015e 0x240c45384e107d6) (w 0x24743bb8747120a 0x123c01d89690dd2 0x240c2a1853d0a7e 0x2224421884f0a52)))) (q (q (q (w 0xee02481870056 0xf0434e835510ed 0x6de0db8876807b 0x162154c64310f5) (w 0x142c01e82a9036e 0x233437487d70e8e 0x2224421884f0076 0x16c2fd81870056)) (q (w 0x35c07a87a48077 0x3d63e78a42807b 0x3d20dbc2b31855 0x123c17e881f007a) (w 0x240c2a1853d0c5e 0x24743bb80491112 0x61c01588430076 0x18643228a428077))) (q (q (w 0x140428788a709f6 0xae024802b0076 0xee1ff84030241 0xae02d85fb0055) (w 0x229c1e380591969 0x2204057886e807b 0xfac01e89ab1af6 0x24143a3877709c2)) (q (w 0x14a4374891d1206 0x210c42788a70a02 0x16665a8880807b 0xf2057c9a10015) (w 0x12cc256839d0d52 0x61c29e853f091e 0xf6024802b0c42 0x229c256810109e9))))) (q (q (q (q (w 0x3d648184fb0a02 0xf42a180490056 0xac1ce81871086 0x35d4048403d8d52) (w 0xaa61488a71162a 0x35c29f805f02e5 0x24743bb88a709c6 0x61c1548843095a)) (q (w 0x1404005853d091e 0x14f425984ad114e 0xc46024802b007a 0x210c188854301e9) (w 0x124015803d0552 0xae02d85fb030e 0xf601581430e4e 0x1264488557105d))) (q (q (w 0xac4b3803d0c19 0x4042fc839881eb 0x16c07a8501114e 0xaa670887fe81eb) (w 0x2e405f85fb14c9 0x3d601580f500b6 0x3d4188c9750055 0x3d607a802b0282)) (q (w 0x2c0a0c1331071 0x210c45989030a96 0x3a321aec8a70a02 0x30431d863f1216) (w 0x210c1ae80bf0172 0x61c2fd88a70b22 0xf407a802b00b6 0x16440a083cc86bb)))) (q (q (q (w 0x48c08083390a96 0x61c421835d0056 0x17ec01e80f51166 0x30431e403d80b6) (w 0xc4401e4141817e 0xac07a85910282 0x10fa01ec8cb0057 0x19cc2bc40f585c6)) (q (w 0xe8c58383348623 0x1ab219cc74f0e7a 0xec21aeca9d0706 0x162c50d4379867a) (w 0x317425d8a5086fb 0x33440c9439d800e 0x33fc52982850682 0xf360a284988783))) (q (q (w 0xc121fdcc250775 0x12c431e43058cb2 0x52c63643ff8526 0x108429d44038012) (w 0x14fc257890c887f 0x25dc51f817309a7 0x5143f645158202 0x14ce07d8c4c8a47)) (q (w 0x164c0058b0d1625 0x10fe21f8a9e8adb 0x273c14881431329 0x17be21184028b17) (w 0x1d72306c2f1103d 0x335230bc1130196 0x27941a540018002 0x9e613c89308c33)))))) (q (q (q (q (q (w 0x11f2321cd931261 0x31c40b9447d81f2 0x19662fe85908c8b 0xc21eac3d50a31) (w 0xc608781110192 0x18da331c2eb10c9 0x19ce3438a8714ba 0x18ea354ca3d10c9)) (q (w 0x13da39ec4cf09b6 0x2dc06845a38b46 0x1d06505885a81a3 0x22ca306c60d10c9) (w 0x42c58045ab8b56 0x8400e84f68e87 0x200c23682a68e8b 0x1d141f1474d9112))) (q (q (w 0x1d4e080892f09ee 0x42c0bc8a7d0b09 0x1dee04d8b928ebf 0x200a3c0c1790ad5) (w 0x3fc623478782ee 0x26c72887d88f13 0x42c5b247918216 0xed41db85668f3b)) (q (w 0x22cc727874c8f4b 0x213c44c856b02ee 0x15ac0bc88890bf6 0x1c74112474d919a) (w 0x2f5a38ec10b0336 0x131c23384690e1a 0x1d8437287511302 0x42c3818ab70ae2)))) (q (q (q (w 0x1eae17189b08ae3 0x38b23dec5cf174d 0x1e423e8c10b0136 0xa5a3c8c357025a) (w 0x5dc3e847d38962 0x1d342a187911072 0x1f460b287528f23 0x1e4435e86c11115)) (q (w 0x42c6db46bd8e9a 0x1af63c086bc8e9b 0x1e0634185a10c69 0x18d431b83190fa5) (w 0x13c23c8cafd0d0e 0x1af445947818f02 0x33fc42746bd919a 0x1f660858d508fa7))) (q (q (w 0x64a3efc1750a4d 0x11ac45a47e38f42 0x304441c47ed912a 0x312240cc10b0fe7) (w 0x208e23e84f50202 0x26c55b877f1031 0x293c35548198216 0xf5c07948298c3e)) (q (w 0x53473284f681e7 0x37720a6c7530202 0x221441a886106a6 0x1d343a388191172) (w 0x15a424783b5029a 0x17dc2c88b431046 0x11f44df809b0a86 0x2ad440f474d865e))))) (q (q (q (q (w 0x42c48e89551196 0x42c67289028ea7 0x26fc2a187529087 0x26c3a6884582ea) (w 0x255476a474d8d7a 0x26fc085809b123a 0x2cd4247881890af 0x1f7242bc9bf10ae)) (q (w 0x22d423589650486 0x226442b8885106a 0x24ec41848578216 0xfdc45a487b912a) (w 0x1dfc4aa887b1032 0x208c2478ab7123a 0x26c2a188570b22 0x42c3a689bf065e))) (q (q (w 0x1d3404d88448e9b 0x312405d863c8e9b 0xed45e9477f89ea 0xe8612183a09033) (w 0xc922d1c1010b45 0x319427b82b501de 0x24fc4d683050b42 0x2a1c341898f0b46)) (q (w 0x18da182c47d0ca6 0xc142c8814d127e 0x20644c7865308fa 0x53635e874d065e) (w 0x34ec31b84b10f15 0x2cdc2e487190b22 0x1a0c4c7832f029a 0x53635e874d0ca6)))) (q (q (q (w 0xc1636486cd1115 0xddc14b8e9b030d 0x2d0c302868f18ca 0x164431a84b10c6e) (w 0x1af40a6832f0bee 0x274c716447d8216 0x150c0bf810b0136 0x11f60a6847d0b47)) (q (w 0x11f43a6c1790299 0x1e2e362889e88fb 0x300c2ec8af30c3d 0x1a8440c8d111047) (w 0x1af423e865b14d2 0x1d340a685a3029a 0xeec26784f088fb 0x164422485c90b42))) (q (q (w 0x2a1c3c8895b188a 0x53423e86530d06 0x240a0a6c6bd065e 0x90c5a9447d8216) (w 0x16864448839118e 0x373a2d1c91f1115 0x42c0a684fb0136 0x17ec79746a19d2e)) (q (w 0xa5c340874d8b9e 0x18d415784b11052 0xcbc2fb8591135a 0x110c35e865318ca) (w 0x1a8426a85690892 0xc142c14297829a 0x123c3f943058216 0x213c2ff85910c6a)))))))) (q (q (q (q (q (q (w 0xc143c6877d0b42 0x1a8432984fb052e 0x42c2a186bd029a 0x20e409683aa852f) (w 0x160a182c10b0f1a 0xc1475583ab8216 0x16447888270860b 0xa5c03a83048b43)) (q (w 0x31941a684fb0a86 0x1a8435e865309aa 0x17dc3a64297829a 0x21841718479065e) (w 0x1e643a88d4d05d6 0x150c27d89630b06 0x1354632834d0136 0x146c40d86bd0ca6))) (q (q (w 0x42c442814d0d42 0x213c2ff85a0860b 0x218418288b50486 0x1d446a682e305d6) (w 0x258c4cb85830f32 0x13ec04d8543110a 0x194c26a8c65069a 0xa5c28d881b0d7a)) (q (w 0xc16085814d0d42 0xc1403a87e11169 0x26c2a18297112a 0x1af4350814d09f6) (w 0x1a8428b86bd166e 0x42c473414d829a 0x23643638890852f 0xa4456343059372)))) (q (q (q (w 0x162c00545a18f2a 0x1a866ff88a08d03 0x21da35ec3911b19 0x169c58f474d829a) (w 0x1b04442479189e2 0x66c3fa47e19176 0x2d7c5fe47f39002 0x215e49689f89053)) (q (w 0x22760d6810314dd 0x27f45d980610271 0x168447a88449157 0x15ac0a685fb10ee) (w 0x21162fb8591124e 0x205c691817714f1 0x22be085888110ba 0x2f6c2b885090bc5))) (q (q (w 0x26041f888cd103e 0x42c55b89030dca 0x181453e86690c42 0x150c47a88af1112) (w 0x249c2b3842d0bf6 0x15ac0ba85f70b22 0x40456e4571908a 0x1e942b887d10522)) (q (w 0x17dc2c888450e9a 0x2a8456e45718ad6 0x16ec10085da8bc7 0x19d43ed869d0506) (w 0x18dc6ad863f053a 0x24c41668275015a 0x66c4c087cb0dc2 0x2adc37487e705da))))) (q (q (q (q (w 0x212c2d0839110c2 0x18842a188b90bf6 0x221443988bb124e 0xa0e08587e11162) (w 0x1434284870d1c7d 0xe4440d8d231aa2 0x1d1c0ba810b110a 0xe4455b86e91302)) (q (w 0x187a2d0c10b110a 0xdc433e83450406 0x178c3de8193177a 0x21841488a8f0f2a) (w 0x11242fd884b0b42 0x2f8c2b3842d0886 0x22ec43987e10506 0x17dc2c889270ae2))) (q (q (w 0x5e42b5814d0a86 0x29a445542838ad6 0x20a22b3c89d0f2a 0x383209ccb5f0272) (w 0x15ac43b87910c66 0x13543ef4571829a 0x15c62b587a50ae2 0x23d418281750ea5)) (q (w 0x21dc2ff85710ace 0xc162b5814d0a86 0x207a2b3c5a709e1 0x222443288c708f6) (w 0x29f42c187990ea2 0x115a2b8c10b09f6 0x213a2d0c10b1cde 0x146c2a188ab0ae2)))) (q (q (q (w 0xf7407f84f88ae3 0x17fc43b85670ae2 0x534141856b060a 0x15c64ae83468acf) (w 0x42c53e81231559 0x15c45bd84fb068e 0x21dc2b3848f0c66 0x159e2a1814d0ad6)) (q (w 0xa445d281a705b5 0x15ac0b485668ae3 0x16ee44e88aa8acf 0xe9c10f82e31d4d) (w 0x1d7c3cc87510e42 0x22240c985cb1462 0x10449681d703ca 0xd1c1a4826f057a))) (q (q (w 0x29f409a817502ee 0x21dc5f185db909e 0x16ec5bd88f50a86 0x176a2ddc16910ee) (w 0x176e5f188ab11ea 0x75c03c871f0441 0x3fc1a482bd02e6 0x213c09a810b02ee)) (q (w 0x150c2ed889d11ea 0x16ec0b484fb14fa 0x1e942ff856710ee 0xa0c2b5814d060a) (w 0xc162b581791166 0x33d20c1c1830651 0x5a409c4567826a 0x5342b588770ace)))))) (q (q (w 0x53614183050c06 0x2b0a141c2ed14d9 0x219a182c4cf09aa 0x36022ddc8bf0336) (w 0x133c26d8bb5150e 0xbb463e88c68bb7 0x232c2a187dd0bc7 0x21942fb88991112)) (q (w 0x2b428387548e3f 0x16e42c180830102 0x25541118931059a 0x1d3c47987290506) (w 0x66c1d387470e96 0x141c10b05da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,2139948428184489377798),(7,370242004494155684002153376734995344924686),(9,50180425800181033961131493015947657256),(11,6937391252185562137352696987500616),(17,6899911046515666509959),(21,74961887142613322904313950),(24,46524764912514075155380629188968103953),(25,131955422773392),(29,7416487435122425118868),(30,9150620989088540393566),(36,1135012669683376192),(38,827043686091145484349154623558),(40,124824321182498850242396171),(41,869295341987151919),(42,76171219011314642461261996),(44,8486466157489234174016),(45,74962256289190918019350622),(52,15717511525130361974661126),(53,85837127803408787347546131),(58,139104932995265),(69,788223404620783751),(72,626471110608410154864590667915),(77,516155),(79,9799082127),(80,386607293668238145668766643469147292467217),(81,76473745672675772358877330),(84,1433702),(85,1139531116342124698),(87,788214607252701318),(89,134700644655253),(102,47189460052425859839010432891090083866),(104,954879131560116373),(106,14429921343),(121,968386083560824967),(122,824256598410469415),(133,95),(143,5050852365374812762992500056113287),(146,14942218493972044701702),(151,73148092724462484783751307),(156,8965964399368870273158),(160,133605830647955),(166,9298253509369731408078),(171,82209907568657337390530567),(172,981886983818403975),(173,9335174031210079281335),(174,1116992773347090489),(175,36271648864101102483046444),(177,1139516820946280621),(192,13023865234634687766542),(193,74960522092585459421347997),(195,1116998822741934174),(197,222104838832168),(203,503638508511097501598698292581171825311783),(207,1139514622124327080),(215,616564265785070719723181252782),(216,981870490338172944),(218,55012618834602977764950150),(219,139102986346675),(220,981890282352779328),(227,968376736571383955),(229,1085497266528452713),(232,131957033476281),(239,1918668573440794230794),(249,1918682085339187970058),(251,117657945710681),(254,1116992773280178230),(255,8966153571994233585811),(264,869297544769151130),(270,76471457997163262328856714),(282,1099011915244781735),(292,9334894775043940892811),(293,96718788480624496822525969),(297,828762948495360138),(307,38690238436155800907612220),(310,8855504605810728960144),(311,1080969475564880016),(312,75264635363083714307678358),(313,75264598406562216347639958),(315,17833685210871661313736710),(316,93696215650149293718151206),(318,93694038682141518159069203),(320,480520577804869152488502464714038332555327),(321,2709714786299996984430758035294756117745631279),(331,576496490592567344),(335,38689795615217189063712797),(339,4612095889978306289712),(340,981897978128842833),(347,8486470663288824971407),(350,1080969473349263407),(364,1035913683048046683),(379,1117024663345430617),(383,1121523863249158325),(384,309519165997612324659009060904),(386,8486497687635838484680),(389,1117010367815032890),(390,8966153567598267482258),(392,599229174639565999459250823302),(395,106115288629401),(398,968374536943911051),(399,73147945028910507017592978),(401,1121530463137374361),(403,1116998273120780440),(405,1116994424628682904),(409,1414163272303001642),(410,1414163272303001626),(411,1414163272302936090),(412,8681324441756734285429564993134618),(429,1842040971433844776),(430,76473561092630749182853276),(434,37478951172067865624117276),(436,73148092724472930144239754),(438,103916399558813),(444,7121285486749288890523),(446,76171477315281164759916679),(447,1139544860908757149),(450,1581072),(451,38689094494803559316799526),(452,864787346192793743),(454,136354877808745),(457,9150688575523980214422),(458,101167351947411),(460,599232500292500697545736077446),(462,8929206034605582499975),(464,792320314938127972792055300143),(469,193522637176920),(473,36271058496239748084465688),(479,100615649910926),(480,337595834882643364765136807730477788151943),(481,73450729886136376067539078),(484,134702188298408),(485,100949106390483070995275783),(486,120410416005259),(487,932356183070220359),(489,7674777890850203615367),(490,73450766923757856256327884),(496,977398780709625990),(499,9664602193),(507,193521630543951),(509,9187446939189568438456),(510,1094495120404390089),(511,1094498968694874259),(512,1094502817254269129),(513,8929210537655118815371),(514,1094502817254269082),(516,11437499272096421175334),(520,128103306305670),(523,864791744239296656),(525,1040449725516931207),(535,74054823978158554413744268),(539,76471642482607402683383947),(541,1523775),(542,1139516821147631786),(543,990912328639299723),(553,7464233779847732961745848897241160),(558,5132024100098759596887591351304328),(559,7933036814230610911367),(560,6937153602757642903437406078885910),(567,100949475365900790123339790),(572,1139547611231748280),(573,11806425149669825175577),(574,70374918914110),(575,116562259992721),(578,132505379938449),(579,9150679553479170785427),(580,13577348635934797389872),(581,111225640025577860217970735),(582,316932297389292595607324934182),(584,229400),(588,113809789468811),(590,869297544702107822),(592,14352084853336527945734),(593,130305953980587),(596,972895731307430035),(607,6937183316948720518830955654995990),(612,11806479223652350410805),(617,66499000721098818089771142),(622,4722789856972504424465),(630,119310837670039),(648,623997044361407791257462661287),(650,69521352181640139468365958),(652,1094495120471548102),(654,136903761952921),(657,120960977576075),(658,2596455474971368998528150510698558),(663,856689267197407851383156326406),(665,69521315270132644193656966),(667,14832722075),(684,37480131907821365445066780),(691,968376735967191175),(693,138553297944732),(694,8375790192247954292870),(696,75264598429064819509657769),(697,871585959134056323021737558103),(698,1585333595462557769),(699,100953791849970842697588750),(700,599229175598801197092744413318),(701,12322888959833724805134),(708,1878064824006098994),(709,8966085996559346000006),(711,13209463093723271061542),(716,1711436585662898236),(718,1139543211641364653),(720,1504334222239252494),(721,8855301932278463569979),(725,119857236893723),(733,8855473083357954695207),(735,299616854830509825973505589292),(737,33853797224871843798024232),(746,9335169527061702738093),(748,74962293209714411527602344),(749,5050921696969480116896857270435992),(753,72540013703318188983771183),(757,1085495067303846033),(759,8929210537655454359691),(762,75262753556496865457176744),(773,316949224232488240312916361272),(774,100065759666233),(779,8275916391311053606835429172256776),(780,8080642281020952273050),(785,542278793643060786316937191446),(787,97318457401482),(791,5131994362031248947700329339142200),(801,93700237067378960164601903),(802,7896026203352466571403),(803,465521978879489530049099808910),(808,7504798598752878630140239046606888),(812,1859791),(816,9335169527061367193780),(817,100059920670745),(818,9298262528113656627335),(821,8855473103705027756171),(824,911162559004888571988586995760),(825,616567893005251421378190950552),(832,8966085996559346057350),(836,1121530463204868153),(840,299614435835041842712264810553),(848,9298086840439994327101),(849,1139544861982597307),(852,100065759387671),(856,12416393279),(857,8929174493463661822102),(859,968376736504135827),(860,233105055793214),(861,37783396492988639789695036),(862,11806492730053185994799),(871,213856219643910),(872,12282159242),(873,216055242899462),(874,842273747646120104),(875,213308745809960),(876,34456525915544702910005266),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,3449143),(881,3023169),(882,576512435524599870),(883,3547451),(884,227057741840446),(885,1139531114798727325),(886,218256548134952),(887,279798327856941718981478326286),(888,3514641),(889,3547409),(890,3099395317540793450536),(891,2892057),(892,3514649),(893,3547417),(894,1022417731935420554),(895,3514653),(896,3547421),(897,237503102304318),(898,1139516821147631770),(899,3187043),(900,213310893555784),(901,3187015),(902,114859759342597481028894773),(903,1558331239084736571),(904,2140056523923073073162),(906,164378196393990),(907,3350827),(908,128107534688406),(909,16624574905800796888285198),(910,38689426536200734379425806),(911,9150625513583721054390),(912,3547439),(913,869297544769167533),(914,9187347846252058771629),(915,102814740201606),(916,3383607),(918,990912328639307915),(920,3547447),(921,1135041812513841332),(922,3350841),(923,1585329197348937757),(924,3416379),(925,34760011924705551545983001),(926,1094498969097773234),(927,1693419988129865753),(928,9150449851754151936057),(929,1878120897555611674),(930,118761685377159),(934,8966113035201688486074),(936,3547457),(938,3099395317538511470598),(939,222656742391880),(940,11806479192865622130736),(941,4169378540207890579470),(942,224306009833544),(944,68725584363582),(945,6774557567550973927755008600244294),(947,3383631),(948,3481935),(949,3514703),(950,1040432681274458250),(951,3383639),(952,34760011924706101771681818),(953,38689869393186286190911510),(955,3514711),(957,11806492736650255753272),(958,3383643),(959,73450582442805770187129014),(960,75264635376620353927962834),(961,5111736710019457214804648511569964),(962,3514715),(963,1286160),(964,118209513709706),(965,136353267327054),(970,1099011914909311159),(971,96718788228421268221132829),(973,36573880323514957748928556),(974,68723839295536),(976,1121502422705234089),(977,3449191),(981,940909693458729988909940834361),(982,4575283473772280610860),(983,37783101318056363772248104),(986,37782289530702285125312529),(987,69521167570066619963170950),(988,38689426680315922522431502),(989,113648177709826065356980280),(990,1121528812863414441),(991,3383667),(992,3416435),(993,3449203),(996,95669055742107),(998,38690090862203211298308152),(999,1035943925054292115),(1001,968374537145081902),(1002,116011027513491),(1004,50583440990270),(1006,1892398),(1009,9187347846801613250732),(1010,4722789854223926706202),(1011,230906032537662),(1012,316946806196318507278103183408),(1013,316947410474810426097557692478),(1014,1080983771161509969),(1017,8486322008206566809616),(1036,121510666248348),(1041,614091105973980459235259416756),(1055,1099011914909573335),(1056,6715398552734161813527),(1057,74961444281140664475533374),(1066,73146911988722732079726738),(1067,8965959888621007880326),(1071,1117010367546597430),(1085,104580127104908851625443387),(1102,8966158069546815512711),(1115,5030631862445306618696730285817912),(1133,864786795631353905),(1134,1504246261309063238),(1135,1504264403250921542),(1136,9335174031760506552529),(1137,1117019161626460249),(1140,1117024659184681049),(1141,3449209),(1144,1117012018828288152),(1145,3383599),(1146,105565331505215),(1147,1657386792527921231),(1148,36574175471425634928361497),(1149,4464634535077439209528),(1151,38689094494807957900247062),(1152,38690090862203211029659704),(1154,576512435256164414),(1155,1080990364070625361),(1159,316949224232528776009104212016),(1160,1585329197415915537),(1162,4575283464424284061736),(1163,91277699689437103546294314),(1164,1441214007528063023),(1165,1080983767806247005),(1166,235304079048766),(1168,1585329197550338065),(1169,9298276039463033053394),(1170,1080963977804906559),(1171,133605831188693),(1172,4464634533977390506009),(1174,1094477525801844870),(1175,118209782169742),(1177,133605831123122),(1178,118209849516210),(1179,109962371203209),(1180,118211527385238),(1181,1558295504352665629),(1182,1040450275608158358),(1184,139104596893867),(1185,2629947),(1187,9187564034427402395801),(1188,1139547611231568050),(1189,842267148361449518),(1190,6936818045462168944774),(1191,4612172455569883889693),(1192,12886327359),(1193,11806492703664571375664),(1194,3514721),(1195,2892097),(1196,1747432393037717551),(1199,38689094629935190389702730),(1205,1117012562409136157),(1206,3481903),(1207,38688024574640084908032014),(1208,113809252540550),(1211,14698111110),(1212,544987237864570942),(1213,3449175),(1214,139103053766856),(1215,2892119),(1216,3416445),(1218,36269877760486248263516184),(1219,1121496924475826326),(1220,106114953126063),(1221,102814740267142),(1222,12550627462),(1223,1139547611231617208),(1224,8929061902373466046630),(1225,36574175471422335386771481),(1227,28413151358205853660839984),(1228,120409073827982),(1231,986403780940742794),(1232,96217603424395),(1233,102816082477195),(1234,508966138500808783),(1235,102814404690054),(1236,113811198787734),(1237,986402131471908998),(1238,1139547611231699122),(1239,842273747645841542),(1241,8080624277619236593798),(1243,3246982779830578323470),(1245,1139547611231748312),(1246,8929061902373466005673),(1247,16644571265),(1248,8929260079443331440723),(1249,1134992872366907451),(1250,4612109392530649776157),(1251,8486340029205837258813),(1252,138548934615101),(1254,1581080),(1256,136354877939814),(1257,16644964481),(1258,6899906535768945041562),(1259,102816686727315),(1261,3481969),(1263,131955691233424),(1264,11806492703664302841873),(1265,8929070911221921120426),(1266,986406528444915883),(1267,9187577545776375971992),(1268,8486484158686758821927),(1270,4722762847470978908182),(1271,13892731023),(1272,38690090808160015501213752),(1273,11806479192865622056977),(1274,73146948904731627220058258),(1275,103366643826845),(1276,842270998531358858),(1277,5679292589441038684265956960772106),(1278,1094478076094898346),(1280,896317493198766215),(1281,105561236906039),(1282,136352327213111),(1283,13651153631026661179442),(1284,1135028616293875868),(1285,1116998270905163831),(1286,316932297389292601654705995802),(1287,1139543762806513837),(1289,193522167308361),(1290,120960977617083),(1291,120410684416142),(1292,96718788480624496822640688),(1293,1094477526137757831),(1294,1117027414004408500),(1295,98967926169768),(1296,968376736504209471),(1297,139100838338653),(1298,968387732693991562),(1300,11585073225236054728730),(1301,1103514963975757970),(1302,1103514961828012178),(1303,93698170950976262201860146),(1304,131955220938833),(1306,11745247375),(1307,1139544860908855483),(1308,1080959577744744497),(1310,83568722632727),(1311,8486470663288824971398),(1312,1094495120404332698),(1313,599232499111764944048062873734),(1314,118211594215559),(1315,995413729243398294),(1316,936862535503896711),(1317,986404880519880904),(1318,134704738697353),(1320,968389382498336903),(1321,1116998273120706712),(1322,121510196502728),(1323,9298280542513307254996),(1324,113643749955257344492765209),(1325,1139544862251253964),(1327,9187577558973267247304),(1330,8486326530506415587462),(1331,1859759),(1332,136355885326525),(1333,134156727500975),(1335,1094477526070509718),(1336,1094477526070542490),(1337,869297544030929050),(1338,1974499),(1339,139104060407869),(1341,9039899997201130422428),(1343,1094495120471548054),(1344,120960977592459),(1345,1094498968963555482),(1346,1121530462063894697),(1347,136905573990569),(1348,118211594494102),(1349,8154384215269987958920),(1350,120410617782426),(1351,1094498968359362743),(1353,828762948898070675),(1355,38689094629935189986885658),(1356,562999986703908926),(1357,131945757810735),(1358,139104597278893),(1359,990912328639299788),(1360,119861331779735),(1361,120409141239986),(1362,76473745663672971553325268),(1363,4722762843622621134918),(1364,134702725243050),(1367,95669055742095),(1368,102815746965565),(1369,1585335795895197713),(1371,228707009282110),(1372,4722929484506019119133),(1373,38689020824942297481789462),(1374,316949223531480426020239458329),(1375,118761685926023),(1376,544987236320862256),(1377,8486475169637500305608),(1378,13577312604387052888111),(1380,8486331036855090659496),(1381,76473708765672976156090523),(1382,75264487744112722557165768),(1383,824256049930616982),(1386,1094498966614499475),(1387,1121529913046130869),(1388,1121530463808970968),(1389,1139547611231781084),(1391,1080992019110232231),(1393,4722780864069048614938),(1394,9298276039463033012434),(1395,31133086873890827478229014),(1396,8929264569304701395113),(1397,80274080784522),(1398,986403780672577675),(1400,11806492703664235683857),(1402,1040450275608510671),(1403,827009236169686802115452338255),(1404,599232499111764944048062873743),(1405,101167352135815),(1407,1414232541602660378),(1409,74960522106096258035064984),(1412,1139540462862344379),(1413,8154424767462272884882),(1418,9334894772295564476554),(1419,15975456864323064266808),(1420,9187568552321285021865),(1421,136902151184556),(1424,1540278906819895321),(1425,8929093428670369226921),(1427,849303339624973870246088130616),(1428,9335174029560409325768),(1429,9335174027361318961352),(1431,316946806048744554688426737712),(1432,103366642786331),(1434,118761685926041),(1435,139103053611165),(1436,132503232192657),(1437,8929206035155875692742),(1438,12618090910408166268998),(1439,103375480398456633684475911),(1440,1094478076094660755),(1441,1139544311555875029),(1442,972895730301067417),(1443,1139544311555596466),(1444,12322848430735546228806),(1445,76473708765688919074701484),(1446,102816619479187),(1447,116008611299462),(1448,1139516821147566234),(1451,8929066404872709161106),(1452,15975686546254390026262),(1453,103916265373863),(1454,15200693613227263066160),(1456,8929215044004330766538),(1457,626472622319213125289305907372),(1459,13577348635934461386769),(1462,8929188018558074314926),(1464,1666466566462398514),(1466,1094477526137757862),(1467,1139514622124392616),(1468,851280946833744022),(1469,127008090284167),(1470,1121502422705299632),(1471,981886983817895994),(1472,1139544862318362829),(1473,8929061901822569136274),(1474,1089998115900416135),(1475,136901546647641),(1477,136903762043084),(1478,1040450275608289415),(1479,9298280542513911234761),(1482,1441220604597854256),(1483,626472924366146514227314466984),(1484,1139547609687875765),(1485,842273746773524627),(1486,1612416766616059942),(1487,1121529912375042229),(1488,1135041812513849533),(1489,1139540462862180509),(1491,1121523865061089449),(1492,1121523315305275561),(1493,102815948431406),(1494,9335174031209609765079),(1495,626472924476854018960980017339),(1496,9150620988537844391975),(1497,1094478076094898330),(1499,1139544862318100653),(1500,76473745663681217957617864),(1505,76473745663680668939780273),(1506,9335174029561080512725),(1507,9187564044322335940742),(1508,101167351849095),(1509,846779544618852499),(1510,1099011912291958931),(1511,1121523865061097589),(1512,4169450601101067157521),(1514,1842034374364004401),(1516,121510599155912),(1519,1121529913046393045),(1520,1094477525197996179),(1521,1121529913046163637),(1522,136903225057464),(1523,11437499272096421175318),(1524,1089990971155439762),(1525,1040450275608486035),(1526,84628054112583101765001223),(1527,9335169527061703000269),(1529,9298262511619103187123),(1530,508963938672173104),(1532,12618090910408166268950),(1533,111225898316026437949849648),(1535,1139547609419407541),(1536,1094495120403939478),(1538,11806461178466844139537),(1541,1139544862250991793),(1542,1135041812513890484),(1543,4464621024277013389359),(1545,972895730300936330),(1546,972895730904776839),(1547,11806492703664504217625),(1548,1819489987075645487),(1549,102816485294234),(1550,1139516821147680944),(1551,3357703783266551832602),(1552,133605831155925),(1555,4169450600000951689263),(1556,981904030141407378),(1558,8080601730480551911562),(1559,1094478076094881962),(1560,193521630511183),(1562,103366643761299),(1563,1139531116342476954),(1564,133606099534002),(1565,15975159617400802197518),(1566,968370138628964499),(1567,9298023808193931870364),(1568,9298023808193931911324),(1569,6899906535768877908119),(1570,1139547611231781052),(1571,98416425255046),(1572,8966135548799832473746),(1573,130304208887976),(1575,1094498968963571890),(1576,1094498968963571893),(1577,50179614501320403205255507223513284614),(1578,73450582456316567458594962),(1579,8929066404873044705419),(1580,1135009371148263485),(1581,1139544311555645621),(1582,968391031765778567),(1583,73147133372170714242826386),(1586,9335151499467107565724),(1587,5132053817913626334644123978662043),(1588,9150666052579047956630),(1589,139102919409821),(1592,963870386017198219),(1593,100615649869962),(1594,101167352037514),(1595,1089992620221554834),(1596,134156727926962),(1597,139100906021032),(1598,4169378535259148582959),(1599,1121523865128444088),(1600,130304812941480),(1601,1859699),(1602,1049465171377447046),(1603,106394622792082212799569937),(1604,1035947225669755014),(1605,12322888959833657188366),(1607,3357667750071486357530),(1608,1139516821147066461),(1609,57128607958316401283940490),(1610,120409074057386),(1612,869294791224598582),(1613,12214329391),(1614,12215238719),(1616,6936818041062713081990),(1617,133055739748507),(1618,64986662719836433367130265),(1619,532370438769445160685260710023),(1620,9298276039463032791218),(1621,102814606057614),(1622,118211594363033),(1623,3394597274164025352214),(1624,38689426653311919091998742),(1625,819750799357239312),(1627,102816753819818),(1628,599229175598796675348692066443),(1630,76473487157030168680571050),(1631,995415378779332754),(1632,34155954829757059619610646),(1633,1139527816330961034),(1634,96217603424391),(1635,1089998668676251814),(1639,136901614207129),(1640,833262149740863630),(1641,138548934844507),(1643,11677458487),(1647,73450730012249808406995078),(1648,73146727512274246242238635),(1651,12885418031),(1652,842274847292006575),(1653,120409141239978),(1654,118210855911559),(1656,12885418039),(1657,12886392895),(1658,118209245298823),(1659,810745251451175057),(1660,981884786002575423),(1661,62266099870727869073277062),(1662,37783396492987539472703513),(1663,968374537145409671),(1664,62266284428242797739458694),(1665,1139544862250991788),(1666,1139513522210095274),(1667,968375087236792467),(1668,138553096110173),(1669,1035933479626129471),(1670,981890284097585215),(1671,1135012671428460607),(1672,1139540462124204220),(1673,1080992019110371495),(1674,9187577558973266985127),(1675,75264487744112721684529319),(1676,623997044361407791257462669479),(1677,69521167673662056447795350),(1678,4908912642396202648349303235002568),(1679,9187460452737296728210),(1680,128106997809320),(1681,423374102792110105),(1682,100615448576138),(1684,136349643120727),(1685,1103483076057931942),(1687,134704335896755),(1688,120406858768467),(1689,136353804386393),(1690,1044952773643403353),(1691,963883580156223566),(1693,8597218685024632193230),(1696,10201276503),(1697,14362542169),(1698,113256610586695),(1701,1080977172481056822),(1702,1441187619047702584),(1703,1080981568514555993),(1705,3468280653921995063325),(1707,12322888959833657434129),(1708,74960522101592658407694488),(1710,73146875099735434166681735),(1711,34759975017706604103704602),(1712,9298280542513306992820),(1714,8707655931444491026493),(1715,1139516820879220912),(1716,9298086840444423741521),(1717,927827294809628700),(1720,108202698242195238399959087),(1721,1139513522210095258),(1722,1094495120404078731),(1723,74055635513298410416554126),(1724,599232499111769452597506064552),(1725,9298194954321929101383),(1727,1974318),(1731,3283912300072813297704),(1733,8486430115490425069607),(1735,1121502422369714342),(1738,8855301948225745174700),(1740,1099011913835569335),(1741,124806113878154),(1743,11806461178467314008089),(1745,224308761436232),(1746,1040432681274515591),(1747,6863017558368784269427),(1749,1121530463808970936),(1750,8966135553199758000274),(1753,1121529912375124149),(1756,136904835883177),(1758,9187577559522083152025),(1759,1139547611231649980),(1762,91276187042908412123127846),(1763,950361788171845811),(1764,1139544311153205436),(1766,37782363281649782474809391),(1768,9335174031207529119901),(1769,1139544311555612853),(1770,7627107077052457967525339045756980),(1771,103916131229862),(1772,4612194976866689835055),(1775,9298140903427403153470),(1776,9150404801458388541468),(1778,16643727447),(1779,1135043460169924701),(1780,9298276030114096889970),(1783,66497856833793073716871316),(1784,1049431081818857606),(1786,76169411027718040785748122),(1787,102816619585650),(1790,6789090952341407989849),(1792,9187451442788792991913),(1793,1116971878398484496),(1797,136343804387383),(1799,9298262516566905512115),(1801,7140032177226632345236223594332254),(1802,963872585039945786),(1803,9187577548526832779416),(1806,83567246254135),(1808,4169387534761620635695),(1809,139104933027954),(1810,1139547609419391129),(1811,9335174031209408135340),(1812,9335137985368885264541),(1815,9150404794861318774800),(1816,6490985146439458115534816769703983),(1817,7600923328665922953231),(1819,508966138500841551),(1820,1117012018358452376),(1821,6490995067489639504846908025143343),(1824,224306613780509),(1825,15089729419808250069021),(1826,15089999668772650590265),(1827,85766269542459),(1828,299609599688991978583224606749),(1830,9335174000970690699378),(1831,79169199677487),(1833,28110882955774701039091752),(1835,53175245572228331539964294621739474958),(1836,1121528813870317752),(1837,7707632599820903830486333428211784),(1839,13872496536164938293303),(1840,616566985831122729758635704488),(1841,1121528812796190873),(1844,623997043402050974995499638963),(1845,38689869402176441069002778),(1846,1094478076094881946),(1848,9150512902143969075257),(1849,1859751),(1850,16913219677),(1851,9003105606937009922230),(1852,9187573055923462537397),(1853,1121529913448792245),(1860,106111194562672),(1861,12953067632),(1870,1094498966950027442),(1871,16913399937),(1872,16644751449),(1877,1966209),(1878,9335147007960497430700),(1881,1139543209829400749),(1882,76473745668169972097417368),(1883,136902150684784),(1884,8855473044873370263623),(1885,1117005967486820430),(1886,1116994972370542650),(1887,871584748658467005222938722396),(1890,1135043456009175133),(1891,1135020366264770638),(1894,539804728908916651923290013831),(1896,1135024764043100249),(1898,871584749913088801013112750172),(1899,1035911484024758359),(1902,103366643761309),(1905,9187523499831867146419),(1906,9335174031208804188328),(1907,626472924476808980763803721880),(1910,4722875441310490812478),(1916,599232500034174211926862971030),(1922,131956832059439),(1924,1040450275608486038),(1928,76473745663672971553079447),(1929,9150553451042148909206),(1936,5111783787408652625982233968566452),(1938,1035937327380496551),(1947,963856092365529116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2240428be10015 0x6345458aaf02de 0x187c2ec880303a6 0x150c14182390482) (w 0x213c2248443085a 0x26fc45e88891196 0x20642fd88990e9a 0x5342c88b430ad2)) (q (w 0x200a141c8650e3e 0x94440f858382f6 0xbb42358bf511f2 0x222445e88c70b66) (w 0xa0c44c810b1196 0x33cc43285430e3e 0x17dc2f188ca8507 0x17fc42785431132))) (q (q (w 0x28bc40045b990ca 0x1e643a88731180a 0xd1c0bb82751d7e 0xdd42a1813502ea) (w 0xbb4427814d137e 0xa0c46585fb0216 0x207a38fc74d0b72 0x11ac08588bd11f2)) (q (w 0x282c3a5c8cb118e 0x232c2a185e28ea7 0x1d4c0798139109e 0x2cdc2b2871f1132) (w 0x534141874d06ea 0x16e644488650b72 0x16e447a85670271 0x1d340a6828306ea)))) (q (q (q (w 0xa0e08588b68273 0x8ac60e82e30e96 0x2b0c0bf8631087a 0xc14632817d0a4e) (w 0x4e41b585ff0bf6 0x356221ec14d0e9a 0x16e61b58d031816 0x232c40f892910c9)) (q (w 0x16e431f817f1462 0x4e40be85f70a86 0x208a2f1c14d0e9a 0x316c2b484430892) (w 0xdac2c883050c06 0x10f42f1871f829a 0x10f640c874d0272 0x10f22f1c10b152d))) (q (q (w 0x5ca09cc13902f2 0x7245e143898712 0x146c5508388887b 0x2d0c31a8c6714be) (w 0x1d342fd85ff0b22 0x53409c88190ca6 0x2c04481888e97 0x19cc5508173086e)) (q (w 0x29d4182863518ce 0x1d3440c86530bee 0x176a3a9c14d0272 0x27c05345db89aa) (w 0x64c23c8d95039e 0x10dc575475f8b3e 0x18d46338aa102e6 0xdbc0c489e70ebe))))) (q (q (q (q (w 0x180c3298c6506e6 0x194c3a58bcd0ea6 0x176c2b4844b0886 0x10de0a681390e9a) (w 0xc14225cb7718c9 0x53409c86530e9a 0x133c22545db9032 0x2a1c18d85db0f02)) (q (w 0x1d3421b851b131e 0xc6e0a681390ca6 0x319452f84cf0f01 0x1a8c2248b8b1032) (w 0x1d3418d807506d6 0xc6e0a681390ca6 0x164433981150e31 0x2e2c34185c91ba2))) (q (q (w 0x2cdc2b2865306ea 0x312c0b28b50886f 0x374454284370632 0x158c1ba8baf166e) (w 0x4e4329831b0aca 0x294a09cc14d0e9a 0x2c0f58a1b194a 0x29a45d989fd00c2)) (q (w 0x17ec53a83ff0f2a 0x2ecc03089fc8637 0x1d3444e868080c3 0x18400544378272) (w 0x180c3ca8cff14d2 0xc6c14884370b22 0x28fa18dc1390e9a 0x3a41ff856d0b4e)))) (q (q (q (w 0x1c00484870962 0x1c7a074c1390636 0x274c2fb85fb1032 0x3a409c874d030e) (w 0xa441a381650216 0x3a43a6836b0272 0x15c40c940e9829a 0x2c030836f06e6)) (q (w 0x194c6cc84b1113a 0xffe55082dc8637 0x1d340ad831b0b21 0x3a60a6813901d2) (w 0x138209cc10b0f99 0x42c2c3414d8216 0x10de08589208637 0x14aa225c10b0a59))) (q (q (w 0x42c2c244878216 0x14ae085858089c3 0x1392296c10b0afd 0x42c27344e58216) (w 0x138e08584e289cf 0x1152298c10b0a61 0x42c22b44558216 0x1166085845888af)) (q (w 0x265a2b2c10b1389 0x42c47c456d8216 0x15fe08588fe8ae3 0x1ba22c0c10b1579) (w 0x42c48045858216 0x176e08587028b0f 0x2ada339c10b0fcd 0x42c48e46818216)))))) (q (q (q (q (q (w 0x1ae608586b88d47 0xf2a026c10b0099 0x42c5a443cb8216 0x1c0e0858af68dd3) (w 0x2f4238fc10b0ec5 0x42c00b474b8216 0x1d360858904802f 0x348a3a9c10b11f5)) (q (w 0x42c372475f8216 0x1aee08586ba8dcb 0x2b023b1c10b0fc9 0x42c4bc47818216) (w 0x1e960858dd88f23 0x1ee21c3c10b070d 0x42c76a47b98216 0x1f460858d528f9b))) (q (q (w 0x38823edc10b181d 0x42c73547df8216 0x149608585248fc3 0x1182029c10b00a5) (w 0x42c70944618216 0x1f9e08589f08fcb 0x61a411c10b1571 0x42c01541878216)) (q (w 0x137608584dc8057 0x12fa133c10b04cd 0x42c02d44bf8216 0x20a60858eec80b7) (w 0x243a305c10b0c15 0x42c31148458216 0xa7e085829e8c47 0x257a317c10b0c5d)))) (q (q (q (w 0x42c01e489d8216 0x42e3bb84e4807b 0x22f2455c0470051 0xffc31d48af9a8a) (w 0x18ee0138a0087ff 0x389a38dc19b0e35 0x15dc45348b7856a 0x22c42bd88a28aef)) (q (w 0xc644f145778aee 0x30722bdcc1d06d6 0x15ee2bd81e31636 0x2356284850d0eb9) (w 0x1a1a46bc2b90649 0x16ba472c3091a56 0xf862e58ba907c2 0x12a22d7c2871a0d))) (q (q (w 0x10e430844a981f6 0x11c43c687b309c2 0x239e0818c1488e3 0x23b6233854709c1) (w 0x79c0a58c43046d 0x23d60a5824891df 0x275247cc7190bad 0x1f3c51f413d827a)) (q (w 0x2e542f247cf800e 0x1d443908e568bcb 0x1a8c4aa852c91f7 0x1a02296c6c50a02) (w 0x81c0f548fd9302 0x1f7e1c887de840f 0x341247fc35f0d79 0x14fa480c1930daa))))) (q (q (q (q (w 0x2fe44424903828e 0xa3c05c834a920b 0x242e0a48c2c9213 0xb7c16e81a9135d) (w 0x243e6208236921b 0x36b41c581690a7d 0x2ecc14885910122 0x244e18982dc8123)) (q (w 0x2d6a48ec1a707c1 0x29c45d982dd040a 0x118a48fc29114de 0xc7c16f49218a6e) (w 0xc7e07f813f1436 0x30fc620818d0369 0x3c445d6898e836b 0x24ae24d85e29253))) (q (q (w 0x14c2498c6cd1111 0xf1c46145318936 0x2516091844a927f 0x100a4adccb713c5) (w 0x216a4aec1eb00ca 0x21a24afc81501c2 0x1d024b0c82501c2 0xee4594474182ba)) (q (w 0x34ec3414963876e 0x19442a496595b2 0x347425a48558012 0x25740f449678cba) (w 0x25762f48ba283d3 0x9224b4c58516b9 0x126c22542498286 0x25d624d84e692e7)))) (q (q (q (w 0x25e600380fd1705 0x2cba4c1c5f91131 0x276c35c49958486 0x266e7388880932f) (w 0x1ae44b489db0ce1 0x139e3bb84e68ce3 0x176a2c4c5890d01 0x50c368499d962e)) (q (w 0x26d62a483aa9363 0x9aa15ac2b505fd 0x191217fc18f0322 0x39ea4dcc1eb155e) (w 0x235c34549bf8632 0x14744c748d78d06 0x156e2ad8962938b 0x13824b1c0c30531))) (q (q (w 0xa8436c49cb88ee 0x272c64886108db3 0x1f8c5a549cf88ee 0x27660f18d030566) (w 0x27760c8865f1a05 0x1a8a2e1c1bd0b85 0x303472c49e78ed6 0x1f241a249eb9b56)) (q (w 0x50458547c9868e 0x187a4f8c3470c7a 0x30425b49ff890a 0x1f22500c4cf0a6a) (w 0xa340c88a751d3a 0x1a7e47e869e851b 0x23f627e84ff0eb9 0x282e25784ad0531))))))) (q (q (q (q (q (q (w 0x140c18d897f17f1 0x289e4ef8c649423 0x28be35f85570dc9 0x42e1e3810b0d45) (w 0x1b5a34fc3550d3d 0x21b2519c36106c6 0x14f251dc87d05da 0x90c10f4a4f94d2)) (q (w 0x1fbc1788808843f 0x298620585d694bb 0x1a7c34d84cb0c99 0x1a6e2c287d706aa) (w 0x267a371c6e31589 0x298e00481490faa 0x1af205cc0b91795 0xe409046e38dc6))) (q (q (w 0x29b61ba8edc8073 0xd244f1806318e9 0x27de1ba89f694f3 0xb3253ec46b0ae1) (w 0x28242a04a8585d6 0x102c7344a098a7e 0xa446b085d7076e 0x2c647304a8b850a)) (q (w 0x2a567078e169523 0x1ccc25c84cd0d0d 0x1cce28187ee8973 0x25ec23e8d3109c5) (w 0x28444414a978ce6 0x90c4468885102a 0x34d46a785b10c26 0xec2555c9310636)))) (q (q (q (w 0x2ab64c482370676 0x25d255ac49b1165 0x81c0534975878e 0x24164828882840f) (w 0x3f44d7488d911a 0x179c241861e956f 0x103408c8a4d0082 0x4ec4ea404183aa)) (q (w 0x383c2178bf28233 0x2a5426c816a8277 0x4041b8806f0a42 0x173455b814301da) (w 0xa446b085cf0326 0x1092217c28505a6 0x19c59c80a70902 0x135429e81710312))) (q (q (w 0xa3c25c81430772 0x17ec54880ed0822 0x2adc0f28101000a 0x27ac6b085cf0326) (w 0x10bc14882d3050a 0x200408587fc80cf 0x42c4e084e2884b 0x19cc4bd8899114e)) (q (w 0x622240c84f19ce 0x10bc290806700da 0x17ec54885cd01da 0x173c0c98ab70202) (w 0xb4c14289eb1ac2 0x2a4420b40678522 0xa4414289eb0bf6 0x1bc09d441785a6))))) (q (q (q (q (w 0x186c053406f86e2 0x104459c808500da 0xa140c9800501da 0x19c343806f082e) (w 0xa446b085cf0326 0x2adc0a182d3050a 0x2854498848080cf 0x29ec2fc84ed198e)) (q (w 0x40406b834914da 0x1092036c4fb00ea 0x1c84110898300fe 0x17dc4278ce70bb6) (w 0x8e4134806d03ae 0x1a1427d80411456 0x6342e787bd1262 0x50c033824900ea))) (q (q (w 0xa3c14885fb0202 0x1416b82d301ae 0x19453c4041956e 0x119435e8463069a) (w 0x11f43a6891b0372 0x16143a3809502ee 0x2aaa033c93119ce 0xd24032846308ca)) (q (w 0xaf44468297069a 0x25ec4aa87b300ce 0x339c33986a30b0a 0x13ec0a180951262) (w 0x1be755805280db 0xb4c06b828500da 0xa4402080ed05ae 0x40455b80051912)))) (q (q (q (w 0x4ee74f805280db 0x11944988ce70e99 0xec44ef8ba0882f 0x73420b817f183a) (w 0x4ea20bcbe50bae 0xaf414b413b96a2 0x24c46738067111a 0x19453c834d0276)) (q (w 0x254142841708c6 0x321434380410286 0x1804427806d0d16 0xb4c14880d705ae) (w 0x19e0808ab7000a 0x4ee4988ce70d45 0x14c0e68c1d1d3d 0x1ddc09d82110326))) (q (q (w 0x213c036868b00ce 0x18040a182d3050a 0x350a033c041156e 0x17f4033810101da) (w 0xa14108819280cf 0x1b655b814305a6 0xa140b88aad0c05 0x247402082d705a6)) (q (w 0x164c55b800500da 0x11f2036c1010522 0x5c6684893119ce 0x2144425846b1421) (w 0x211c40788531092 0x79408c8d4302e2 0x180c1f082490326 0x3b4080800501ae)))))) (q (q (q (q (q (w 0x19c03689310b26 0xa1416b8ab70082 0x29b40c441198522 0x64c0e6825b1ac2) (w 0x8dc4a681718416 0x1b408c81e70126 0xb5c16982850522 0x2adc0a180ed000a)) (q (w 0x2ad4315406780ce 0x84623088948233 0xa4408085ef00d9 0x2852036cab700ce) (w 0xf8412484b9152a 0xb4c142828f0cd6 0x3b4020800505ae 0x4042f784030b26))) (q (q (w 0x96e55b80670522 0x1b412d817111dd 0x19c2bc833b1972 0xa4408080ed0286) (w 0x141698285051e 0x152c3724067956e 0x5c626884ba80db 0x17fc11b81cd1515)) (q (w 0xa141488d610126 0x79c02082d705a6 0x5c43434041956e 0xd7c3f841cd97d2) (w 0x4e6362813884b7 0xf866a7846b1a6d 0x21e44378cc110e1 0x2642201c74d0136)))) (q (q (q (w 0x213a20bc1c1087a 0x14c427406f80de 0xdde1bb89dc885f 0x2e7a21ec3091cf1) (w 0xc24144865707fe 0x140c07084e487ff 0x1206300889888c3 0x14a048c0650121)) (q (w 0x213c64e8ce70d6a 0x12e644c86010907 0x184a26cc2b31a05 0x1ce434044ed932e) (w 0x1b24240842e8af3 0x3b946bc4481918e 0xddc0c945938bfa 0x363a2f7c30f02c6))) (q (q (w 0xa246d989bf1a26 0x22642fc84808c37 0x195e03382de8903 0x13e2335c30f1b1e) (w 0xf661ec84b101f6 0x1fc6013802514dd 0x203e48482050171 0x2a3a423c0b90015)) (q (w 0x242405e880f1b36 0x16a41e1480f8012 0xb8448f814114ce 0xf0e1488007101e) (w 0x203e1488e7305c1 0x13dc424c1471b59 0xf0c1b9837d0cfe 0xae40c987f1123e))))) (q (q (q (q (w 0xb8416e81c30c6e 0xa44424437d8522 0x19fc652832c9093 0x27f4301884911ce) (w 0x247c1e181ad06fa 0x18dc15c82e10386 0x12044c5829105ba 0x203c48f83c31306)) (q (w 0xdf40d4898a86fb 0xf0c14882e1123e 0x37d40a18d2486fb 0x12040c8837306e2) (w 0x6ca1b8c3c30522 0xaec6eb8a6b046a 0x2445384235831e 0x203e2fe88988123))) (q (q (w 0x203c4c580910015 0x120407e8101046a 0xdf41b883c30522 0x18407e88468123) (w 0x25a2048c37d0122 0x147401c42359536 0x51c30c4039862a 0xdf60c88cbc86e3)) (q (w 0x8721e1c41d08c5 0x14041d541498292 0xb6e32b82da8c33 0x90446389ff1005) (w 0x240a446578486 0x203e04c81728293 0x212604b80fd02e5 0xc4c16d484b828e)))) (q (q (q (w 0x6a44274851834a 0x21c605c817290a7 0x18d2446c5c912f9 0x17ec14646358ca6) (w 0xc1e1838a92851b 0x2fba3dbc0070f6d 0x1c29948ef8aba 0x1dee360877a8a67)) (q (w 0x245a35ec6cb0d79 0x1b244e54909872e 0x247635f89b4922f 0x12e2423c061108d) (w 0x1b14015498b936e 0x99e35f82668057 0x162a21fc72d087d 0xed4079458b800a))) (q (q (w 0x1cb636588fe81e7 0x242a238c6c908e1 0x2410e48ff8012 0x1e5e04d8796843b) (w 0x92a10fc391043d 0x1bbc25c424b8d8e 0x242e57384b88ddf 0xc123e8c09b0fa1)) (q (w 0x18c42a4305876e 0x1a7e04d869e90ab 0x208a371c6cd0dc5 0x1b2c59748238d7e) (w 0x1b0e3618844936b 0xc42246c3910919 0xe4471843118286 0x1cf639e89f0908b)))))))) (q (q (q (q (q (q (q (w 0x182a4dbc3911c75 0x7e42f2460b8d9a 0x1b2e36589948bcb 0x259a32bc2390cad) (w 0x26c19c49678cf6 0x23ee1c888fa8673 0xe92317c6c70c5d 0xaa1d2c39b1262)) (q (w 0xe5c38e402b8cd2 0x1a7e360869e8d8f 0x1eea360c309172d 0x52c097471d93a6) (w 0x52e3648828825f 0xe23ddc0fb0f9d 0xe44365403981e2 0x1b2e32989668723))) (q (q (w 0x331214fc6cd053d 0x350c65846cd81d6 0x4e23e7c899117a 0x58406941398a02) (w 0x58611d85c281a7 0x1aba2e1c63f146d 0x1b140c348298882 0xc3c20b41879196)) (q (w 0x2ba220bc18f030e 0x61c18785cb08f2 0x201220bc41712cf 0x24a4290499580fe) (w 0x308416f81170816 0x6842c8898f08f2 0x58c0c989671646 0x17d208bc187061e)))) (q (q (q (w 0x1a2a0b1c1870e4a 0x45c03745a58b4a 0x61c1878d67183a 0x105c2f78186822f) (w 0x105e755842f022e 0xc3c16d81c10491 0x2c20b8117030e 0x127450f8c35035a)) (q (w 0xc3c16d81c1045a 0x105c1b58117030e 0x105c16d822d0c06 0xc3c2408451022e) (w 0x29843424117830e 0x3c8459182b311ca 0x1bc2ff8117061e 0x8b60c3866b1b1e))) (q (q (w 0x2f244c48c9316f9 0x8b430d866b061e 0x2c0c3806f0bfe 0xc3c6c782df0176) (w 0xc3c56a422d830e 0x8b40d4800b030e 0x105e03785ff0b22 0x114451887cf114d)) (q (w 0x9740058d07060e 0xaec16e83b101ae 0x3aac20b8d190a22 0xc3c68a8481022e) (w 0x8b40d481870bfe 0x34bc68a422d80de 0xb7416f8a3f0577 0xc3c24084510202))))) (q (q (q (q (w 0xc1e1168005030e 0x3424518843b0dc9 0x114408b8eab02f2 0x385420144178902) (w 0x28bc79b440390ea 0x26c217c74d1da2 0x26840be80d70806 0x3aac0298a31109e)) (q (w 0x5142408451022e 0x5e420b8307045a 0x100e4f3846e860f 0x6841a183ad02c5) (w 0x45c4d181e70082 0x50c0c3830f05b6 0x11441838603045a 0x1ba020c17f0902))) (q (q (w 0x3ada020c0410bfe 0x1be0c380410c0a 0x35fc03786bf00a5 0x1ed445940418082) (w 0x15b2029c8cd1006 0x1fdc43982410a92 0x1e32029c05310fe 0x35a423e406f8b0a)) (q (w 0x1f0408c41178e9a 0x3b442a4881a8233 0x137c18d84e10a06 0x1be03787cc82c7) (w 0x61e40982fd10f9 0x1ffa116c2f10b0d 0x1fdc3fc880b054e 0x21dc4e18888860f)))) (q (q (q (w 0x12c414a863c861f 0x7060e08ace882f 0x120673a83f71131 0x2b6a00ac0150d9d) (w 0x216224ecdbf1902 0xbb446845ef9476 0x15c22fac8671116 0x29f4445457185fa)) (q (w 0x2204443888f102a 0x19ae0a588d08c37 0x84e6df821315b5 0xc1a392c2ed0ef5) (w 0x94414b43079462 0x227c75d89928f6b 0x1f3e44b889b102e 0x29f2409c5491141))) (q (q (w 0xdfa42cc8b905e2 0x204c44a437f8cb6 0x23961e3814c9027 0x15024b3c601109d) (w 0x226a4e0c53f18ee 0x38440e49c39d72 0x272e47284e310c6 0x2756445846b1101)) (q (w 0xe24efc46b10f1 0x103c09040d381a6 0x2374218871e881f 0x279e51c829691bb) (w 0xeac18d84691b45 0xccc02781f293d7 0xb8c49a41f3866a 0x3361f880cc926b)))))) (q (q (q (q (q (w 0x30e24f8c2330691 0xf6614984b107b2 0x22244328a191195 0x221c5fd888e8963) (w 0x213a4fec9311116 0x3114464425384a6 0x28463298a8693ff 0x286641883531101)) (q (w 0x28ae40d82eb1109 0x162251dc2430c21 0x293624d892b1662 0xbf44158041105d) (w 0xc546d24a6185e2 0x19ae335889e94e3 0xaa253cc00719bd 0x11f43a68d6b0a96))) (q (q (w 0x20f40bb88088553 0x2986530880c950f 0x1b5a545c621171d 0xb9417489591b8a) (w 0x76c04086c69523 0x38e071827c8d8f 0x9f66df88b7131d 0x1a1a2b1c5631b91)) (q (w 0x56c1c148b79cee 0xe0e6e982131b7e 0x1162549c5010e99 0x84c13e44598ed6) (w 0x2a561b38e6c84fb 0x385a1b3c367185d 0x37c2555c653138a 0x11b43a641d383a6)))) (q (q (q (w 0x2ad60208888955b 0x2ade078831505bd 0x51c55cc0fd101d 0x81e3138206957b) (w 0x1f7a313ca4905bd 0x292642782071562 0x2ac6462835f106d 0x2b0623180250c4d)) (q (w 0x12e44b486011471 0x10449885f908a2 0x3b32562c2e3156a 0x101e00283b5080e) (w 0x101c2e988510bad 0x2b142fe85f91792 0x159441a45d3957a 0x25a2298c5311176))) (q (q (w 0x10449884b9057a 0x259c1718451156a 0x46608c86808acb 0x1ab429b8a271581) (w 0x2ae409a87df069a 0x7431345378132 0x1a1446c401d9582 0x119430886c30d26)) (q (w 0x14c45588413003a 0x2ae409a81230fbe 0x229c08c863f0a6e 0x28e442785650ba6) (w 0x1ecc3518785156a 0x12e430088c70b0a 0x2af42fe80411262 0x114404888c908a2))))) (q (q (q (q (w 0x14c413a8afa8a63 0x25a2298c5f90aca 0xa4418645379472 0x16fa186cabd000e) (w 0x19dc46781fb0996 0x19e44c98d9f12d2 0x1f2c2ed875105fa 0x1d3423e84330b0a)) (q (w 0x152c0bb883c8acb 0x14c455a85651172 0x2af4020893108fa 0x1a422b2c4510972) (w 0x1f7c245860b08e6 0x206c41288210a8a 0x1d3423e84330aca 0x12e42c287b3156a))) (q (q (w 0x2af4020893108a2 0xbf430544739a66 0x11cc46188bf103a 0x2ad422884b91a66) (w 0x5ec2fc830d109e 0xc3630085fd0a62 0x292421489211051 0x1974463847f08c6)) (q (w 0x17e42888d1506e6 0x14c40468005156a 0x6450d8abd0c76 0x214456482db0046) (w 0x12e411a4019861a 0x213c020893108a2 0x641718ab50bf2 0x233200cc6010bfa)))) (q (q (q (w 0x1d8443f42358f3a 0xe2186c23510e6 0xe61dd856f02ce 0x85427d834d00a5) (w 0x111c222868b0a76 0xeec690826f0886 0x119422d8be508fe 0x114425c884f0082)) (q (w 0x14e00281ef0bf2 0x12e455a8a390619 0x10740bd801908a2 0xed4690868b09f6) (w 0x346432a8053003a 0x34bc15985930326 0xb740d685f91a2a 0x6455b81a501e2))) (q (q (w 0x59e18a8601156a 0x10a406980390a79 0x14c00e81670776 0x164c0c98d190caa) (w 0xb7468a8d2f0566 0x2adc0d681a50bf2 0x1c55a80f1062a 0xe63008019000a)) (q (w 0x2bfa029c13718b1 0x34e09180530af2 0x150c40f85030fb1 0x101c2c980d30a7a) (w 0x1a1c6908d2f0566 0x2ad402089310d16 0x114425c8019114e 0x2b2413a8bc90072))))))) (q (q (q (q (q (q (w 0x21e2069c5fd0c02 0x48c02987df0ec6 0x1a142148d2f0a7a 0x145f2840b07a6) (w 0x348463f405384ea 0xed402940f18a42 0xacc2c9847d0a86 0x13ec078840b0d0a)) (q (w 0x24c45e48ac901a6 0x213c00c8ab50082 0x17f422884b90c02 0x168a029c0390bf2) (w 0x25a4121887902ee 0x1044988537133a 0x2ad402982e3109e 0x114425c86010032))) (q (q (w 0x90c11a40538bf2 0x3c643b80d3918e 0x69418989911dce 0x17e42c88053031e) (w 0x213c00c8ab50bfa 0x1db201cc0390c02 0x1c6ae405383a2 0x746171853682cf)) (q (w 0x3b8a10ac4510121 0x1463a82dd15be 0x31e211ac5f90bfa 0x8d408f867f05a2) (w 0xf6c10a85fd0132 0x239c28b810314a2 0x292c1ce411f8072 0x3174232801d023e)))) (q (q (q (w 0xe447385170206 0x24c422884b90e9a 0xe447384fb0082 0x24c422884b903a2) (w 0x762fc82170082 0xe745c5847f0785 0x239c08183db18ba 0x23601c801d011a)) (q (w 0xe9c1d182391ac9 0x255473a83aa823f 0x1104109811f0e9e 0x11fc038845f14aa) (w 0x12b40f781931716 0x317404884fb0a2e 0xe4473810314a2 0xb8c1848313011a))) (q (q (w 0x24c400284510972 0x7600e82170082 0x294416f82bb05b9 0x1c62fc85fd0206) (w 0x17b41b9855d0d5d 0xe7401185111716 0xb6c56488e70206 0x17f400c88511436)) (q (w 0x1c401c408d8bf2 0x213c10b801d011a 0x247a00ecab50c02 0x2a3c6d680c1017a) (w 0x3a2c49840398522 0x23679284f680e3 0x1e7437286090d3d 0x7be049884e83a3))))) (q (q (q (q (w 0x1e4210ac24312d1 0x90c1cd8ce70ce2 0x9be4918abe846b 0xa4648c89571861) (w 0x222215dc63f0b31 0x2cd2186c80304a2 0x129c56143a38a36 0x1f721e1c3b70a26)) (q (w 0x106400143d399ce 0x227457180db01be 0x1382001c49b0ee6 0x1ad42a4846d0302) (w 0x19c01e40df8972 0x140f389a10696 0xa0c0c1350d6a 0x201c3f780038a06))) (q (q (w 0x12e435a809b01be 0x28840a788a70a92 0x5cc03c817702ea 0x1b4421d8135123e) (w 0x37e1e9843b0302 0x1524001891f1181 0x12e435a809b0da2 0x5d440e83d3114a)) (q (w 0x33cc510818101be 0xf4c0a7843b026a 0xb840d4898c8007 0xd2c16b890e81bf) (w 0x24c0f38143129a 0xc34786d101fa 0xd2c5bc83468303 0xf6e0c08727135e)))) (q (q (q (w 0x23243a4849b0e85 0xb7c17183a9114e 0x37c1a082370472 0x288435a85290246) (w 0x29bc444835f0a9a 0x6041ed80970352 0x6041ed809702e6 0xc0c089a31072)) (q (w 0x192c0c5400399e6 0x6062da85b70eba 0xe4a880030875 0x213c00180411935) (w 0x140c0708cae8753 0x74e0e9868c87b7 0xbbc01785c10c2d 0x1c4c38b86ed11aa))) (q (q (w 0x3640658754880f 0x294088811300f6 0xbe000802f0b82 0xc437780d90249) (w 0x177c00084b90f5e 0x142018c5e10316 0x1a420c812b00f6 0x32c08780d90db6)) (q (w 0x4017818b0062 0x101c0ee86f30f1a 0x96412a8193053a 0x20e4401817d103e) (w 0x1e6437d85df10ca 0x85c30885e117ea 0x1e4c4ed809b0752 0x14a40bc8d0909c2)))))) (q (q (q (q (q (w 0x181451882390d6a 0x10425c845102fe 0xc02018c0030d1e 0x18a4315858d092a) (w 0x26fc46486850c7e 0xbc436b88cb0e0e 0x16c41d782c305de 0x17843c687bf17ea)) (q (w 0x5f440f88650c22 0x1e4c4ed8193053a 0x14a40bc8d0909c2 0x181451882390d6a) (w 0x10425c845102fe 0xc12c82550d1e 0x1a2c46540518752 0xc427d850f00d3))) (q (q (w 0x2fd42d8881f00a2 0x34240be8239075e 0x1a3c25c852902f2 0x35403440318006) (w 0x16c427d8d430a1e 0x1a1a028c00302fa 0x1ebc4c083610576 0x93c06a878f1196)) (q (w 0x143c284850d1c6e 0x200c6a1891117ea 0x5f40bf84b91072 0xc34781791a12) (w 0x14602884fb0a52 0x2fb2034c9cd0005 0x5203dc6cf01ba 0x1d6c44e80b10256)))) (q (q (q (w 0x12e435a8c8f154e 0x193403e84a0802b 0x1d741f785bd0b42 0x1f63e386050986) (w 0x307c093815100f5 0x5420a841900fa 0xd840de86d70dbe 0x253c3a5869906c6)) (q (w 0x11443028a310d6a 0x219403480510972 0x1e343b387990df6 0x20e4488878f1302) (w 0x5e4684817f1006 0x14a4001868f0082 0xb60168156802b 0x60432483f90b89))) (q (q (w 0xb9c06482670226 0x1b743d386d71466 0x1ee36986cf0db6 0x43424b83f90f5d) (w 0x31c06c844b06c2 0x1a4028812700d6 0x1e6438086fb10ca 0x20e4488878d0efa)) (q (w 0x5e4684817f1006 0x14a4001868f0082 0x4ac647407d802a 0x1ea052c4b90832) (w 0x1bec432805100fa 0x181c01685df0bc2 0x24443cc86f3002a 0x1a440185291a12))))) (q (q (q (q (w 0x28c40bc8839014a 0x12e4228817f0c0a 0xb600180410d1e 0x181c01682ef005d) (w 0x1bcc37d80150bbe 0x20e440189110f32 0x14a40bc8d0910ca 0x11440bf86051462)) (q (w 0xc34780410972 0x28200ac06900a2 0x1b3c36b8a330192 0x600089fb01b2) (w 0x1ac36783cb0151 0xb9c36b83b1069a 0x1c043b3800105c6 0x17842ef824f0df6))) (q (q (w 0x2945fa87990f1a 0x20e44018911134a 0x1a4028801510ca 0x11443028a310062) (w 0x34240bf83a90972 0xc347804102f2 0x17ec46340018a52 0xcaa000c0010752)) (q (w 0x1524372400382fa 0x1f1c34d40158d7e 0x2eda016c09b17aa 0xbe2f4861f0cfa) (w 0x1d342a284690eb9 0x255447688d508fa 0xbe44b440318d46 0x1bfc0664051847e)))) (q (q (q (w 0x1a8c4118a2f133a 0x10d448a40698aae 0x1ee25186ae80d7 0x18ba03ec46b145d) (w 0x206a04dc2fd0a0a 0x1eda050c8270002 0x1d14005809d17d6 0xd543d5877a814b)) (q (w 0x299c41f80e88153 0x151c38440b18c02 0x86419940c78a8a 0x2322064c27f0812) (w 0x1d441040cb989e 0x33636286c9104a 0x273a086c6bf104e 0x206a089c7b30f1a))) (q (q (w 0x1e340a3877d12e6 0x48c3f788c9122e 0x49e5b18d02824b 0xf7a095c16f13e1) (w 0x2c2401485f3076a 0xd040a0873d0016 0x27b20a8c17306d6 0x54406b8753127e)) (q (w 0x274c6998a310506 0x4ac11b81e702fe 0x18fc32981c3039e 0x229c18b8d030326) (w 0x18041b583b105c6 0x17fc5338c5b0bf6 0x36fc50086348257 0x28043188a3682a3))))))))) (q (q (q (q (q (q (q (q (w 0x29cc0a8800282af 0x104533812b03c6 0x64a001c36b0762 0x97c12c82551d5a) (w 0x340a001c36b0006 0x27b2095c25f06d6 0x2c01480e1077a 0x2064023c04710ca)) (q (w 0x5b409f881f1a66 0x229c0b2817d028e 0x34cc02341518082 0x5f40b6813f103e) (w 0xed44e98041114e 0x274c0a88b090be6 0x79c32f825d1462 0xd1c55482270452))) (q (q (w 0x4ac12f836b0566 0x11e30082590326 0xec42bd85fb024d 0xc1b58041008e) (w 0x11c0f1837c808f 0x219a001c0410006 0x140c29540478d92 0xb243978955019a)) (q (w 0x49e3728041008e 0x49e093871b120d 0x11c09380e10219 0x17f403c845d0232) (w 0x114425c884f02e6 0xfc68088c90082 0x9d400380b902fe 0x229c0c6870513ea)))) (q (q (q (w 0x18fc50781e503ae 0xc8433f867d0a86 0xec417181910cc2 0x136c5b6836b0406) (w 0xdf44a082091612 0x49201fc0030082 0x1b944928cf90e76 0x28c445388651192)) (q (w 0x1b2439d88b4821b 0x28c40868047019a 0xc453817f028e 0xc842a18a0f1192) (w 0xfc10183b10cc2 0x824584819106d6 0x22d2023c04106fa 0x33436485030ee2))) (q (q (w 0x21843bb8460819b 0x33452686a31036 0x15a42218921077a 0x114425c816f028e) (w 0xfc0918165008e 0x18fc50788a71192 0x250458484db0a86 0x64410486610642)) (q (w 0x1041be82030762 0x194c581403f86d6 0xdac02089410406 0x36fc1368b02808f) (w 0x6341b580411612 0x232c3068138819b 0x31142a1810d8c7e 0x98410780cd0d56))))) (q (q (q (q (w 0x1044538c1d1d66 0xdac01f817d0006 0x169c2d488aa819b 0x5bc0b688190016) (w 0x6340bf8ceb0286 0x16445398165186a 0x3341948dbf0c6a 0x11c539834502ae)) (q (w 0x6440c6803f02fa 0x340a01fc36b0082 0x1d401f836b0ca6 0x278c67087c8808f) (w 0xc1b580410cbe 0xfc6818047007e 0xafa023c07506d6 0x13643e440cd8632))) (q (q (w 0x496001803f06d6 0x2640b7809510ad 0x17cc220844508c6 0xc1b58b091696) (w 0x4346814127807e 0x49401f81270a86 0xdac02088a7008e 0x66c52e82cc821b)) (q (w 0x5fc0208c9908ee 0x49448d83aa824b 0x1de43b787310f1a 0xef44f684e5120e) (w 0x213c4e98d33021a 0x5e445380470006 0x108c0f5410d82fe 0x4340a38ceb0c46)))) (q (q (q (w 0x274c699803f06d6 0x43645380470006 0x49641080e110cd 0x20943f78b671039) (w 0x218c5b387f4824f 0x265c09380e110d2 0x213c4e9810d024a 0x10445380470006)) (q (w 0x28c43a6410d82fe 0x274c699817f021a 0xe5c431410d808e 0x355c4204125909a) (w 0x32cc3b381251216 0x30c4235817f0f1a 0x229c08684b9124a 0x11c69980030082))) (q (q (w 0x1fc420890a821b 0xf1c659898b08da 0x10425c812502fe 0x4ae0208864824b) (w 0x54602086a9114d 0x1da41668d5714b9 0x13943bc87750e62 0x227a0abc19b078e)) (q (w 0x170a0b2c2f10bf2 0x227c1d586770a86 0x25543e585f90f16 0x594166872f0e52) (w 0x494427819b02ae 0x229c0238d33021a 0x5960bf81510006 0xc6c3e48b590f31)))))) (q (q (q (q (q (w 0xbc42fc889708da 0x59446189d11002 0x49401f836b02fe 0x229c0238d33021a) (w 0x205a0b2c1510006 0x5440bf81570bf2 0x4944278165103a 0x229c0238d33021a)) (q (w 0x43602088650006 0x432092c6c50635 0x26e467541518bee 0x335c1544157828e) (w 0xdac0ab81790bfa 0x434020803f0006 0x274c699817f0256 0xe0be8151008e))) (q (q (w 0x10a01fc6c900e1 0x13cc090803b0036 0x10e15b81728077 0x11e28c85f901d1) (w 0x3aca038c63d1191 0x1040c8818d0306 0x9dc199410d80ea 0x55e4a488c882a3)) (q (w 0x293a0b2c0e915b5 0x5ca0c0c83f1416 0x30c64a4183811e 0x29e446441bd933e) (w 0x83e01f83a083bb 0x13b210cc03f0d45 0xe344634227807e 0x9fc17281f2849f)))) (q (q (q (w 0x35c2bf41f38376 0x1fc6c54255807e 0x265444d425d8fe6 0x9865ce868a84bf) (w 0x143c1168a2308f9 0x12b44644267807e 0x9de310829a84db 0x2322141c2891191)) (q (w 0x18dc46442898cb6 0xa7631c88c88537 0x232215bc92d1191 0xfc1d342bb8c66) (w 0xa663108298857f 0xc6a161c6210975 0xfc1d542f9807e 0xc5e01f86768603))) (q (q (w 0x232218cc03f0ce9 0x12ac464431b894e 0xcae31084b48643 0x23221b0c6210979) (w 0x18c446443638966 0xe8601f8610872f 0x13821d3c03f0c1d 0xfc34e43a9807e)) (q (w 0xf2e32a88c88757 0x232214ac2951191 0xfc30942938526 0xfbe01f895287bf) (w 0x2872203ca411191 0xfc4f6440b8c42 0x10663108a56882b 0x2322220c03f08f9))))) (q (q (q (q (w 0x2b9446444479506 0x117601f857e88b7 0x232222fcadb1191 0xfc2c0446194de) (w 0x11f601f8aba88e7 0x2cea245c03f15c5 0x2d0c46444958c42 0x128601f8584892f)) (q (w 0x176a251c03f0b0d 0xfc33944a7807e 0x12b601f86808957 0x2322259c03f0d71) (w 0x24cc46444b5924e 0x12f65ef88c88977 0x2322261c6211709 0x18845b044d9975a))) (q (q (w 0x13b65dc88c889c3 0x2fba279c03f0fd5 0x308446445058c42 0x146601f8c168a23) (w 0x290a290cc551191 0x3144464452b8c42 0x15363108b828a63 0x1d320adc15b1191)) (q (w 0x2f8c4644565807e 0x15ee3108c5e8af3 0x23222bfc62118ad 0x18845d0458198ce) (w 0x161e3108af88b0b 0x328a139c2731191 0x188468c45938c42 0x169e5a088c88b33)))) (q (q (q (w 0x23222dacca91191 0x29ac46445bd935a 0x170641f88c88b7f 0x17522e1c03f0dc9) (w 0x286c46445d38c42 0x175e3ca88c88bab 0x35da2edcb751191 0x2d1c46445df8c42)) (q (w 0x17b631086648bc3 0x29622f9c6210cc1 0x1884565460d807e 0x11e623c88c88c1f) (w 0x2322308cc491191 0xfc3b146139aea 0x101620288c88c2f 0x23221fec3fd1191))) (q (q (w 0x316c46446239802 0x18c65e688c88c4f 0xa5a200c4011191 0x36fc4644297807e) (w 0x18de4c788c88c67 0x232231ccad71191 0xfc6ea463b9b5a 0xe1e01f83868c7b)) (q (w 0x1ee2324c03f13c1 0xfc72d464b807e 0x194e01f8af08c9b 0x15ca32ac03f190d) (w 0xfc3e64573807e 0x197e01f896e8cb7 0x1f82140c6210501 0xfc2924661807e))))))) (q (q (q (q (q (q (w 0x19963108d788a4b 0x3be21c9c6210725 0x188450746718c42 0x19d601f87e48ce7) (w 0x1f9a33bcee71191 0x18844de4679807e 0x4be310812e8cfb 0x12fa26ec03f09b9)) (q (w 0x7fc46444bf8c42 0x16e01f805a83ff 0x123219cc03f0671 0x1884477448d807e) (w 0x1a3631086b28d03 0xe621cec6210739 0xfc01e43998c42 0xc463108310807b))) (q (q (w 0x23222c5c58b1191 0x3a446441418282 0x1a4601f884281d3 0x2322349c77f1191) (w 0xf54464406180c2 0x178e01f85e287ab 0x25e234cc8571191 0xfc495469b8c42)) (q (w 0x1a7e3108cc68d3b 0xda20f4c62103d1 0x18844ad43698c42 0x1aa631089e28d47) (w 0x23ea359c03f12d1 0x2a9446446b5807e 0x18d631a88c88d73 0x232235fc9bb1191)))) (q (q (q (w 0x188442a46c59252 0x1b4e3108a2c8d93 0x1e5a36bc9c51191 0xfc42246db807e) (w 0x42e01f810a8dcb 0x2762146c28d1191 0xfc30c46ed8c42 0x1bbe01f8a968c33)) (q (w 0x58a212c03f0849 0x2444644163807e 0x10f621e88c88123 0x732379c6211ac1) (w 0xfc21741cd8c42 0x1bee48f88c8885f 0x2d5a37fc8471191 0x18845f447018c42))) (q (q (w 0x45e01f81168e0f 0x100a2c4c03f0b11 0xfc4db4403807e 0x5c631081708e13) (w 0x23221ffc3ff1191 0x18841be47138fe2 0x1c5e31089c086fb 0xaa2109c2131191)) (q (w 0xfc03742a9807e 0xdfe1bf88c880df 0x279a24ec49d1191 0xfc3da471b807e) (w 0x1ca601f899c8e4f 0x8b239dc03f0fd1 0x2844464422d807e 0x1d0e01f89ea8e7b))))) (q (q (q (q (w 0x23221ecc3d91191 0xfc5264417882e 0x12c601f84b08e8b 0x2322363c03f0d8d) (w 0xfc02845638ac6 0x1d2655588c880a3 0x23223a5ca951191 0xfc10a436786ce)) (q (w 0x14de01f8536842b 0x8d20e8c03f03a1 0xfc08c4235807e 0xc601f80308233) (w 0x23220b3c62102cd 0x29fc464427d84fa 0x1d4e01f8a3a8e9b 0x258a08fc03f023d))) (q (q (w 0x22dc46446218c42 0x9be13788c88eb7 0x2ab21c1c3831191 0xfc0164763807e) (w 0x1a601f8068805b 0x23221e1c3c31191 0xfc50640398072 0x1b601f806c8ee3)) (q (w 0x2a23b9c03f1525 0x2c446440a9807e 0xfe01f81128163 0x2322023c0471191) (w 0x604464411382ca 0x60671787f882cb 0x62c2e281f91211 0x10e41fa87570f52)))) (q (q (q (w 0x276c4b6875307be 0x168c43c41f98486 0x6ac2fd8d168873 0xb442d241ab85a2) (w 0x4840e281ab0cca 0xa1c14980bb016a 0x103a0d5c28f05a2 0x1a2c13b81ab016a)) (q (w 0x64a0d5c31517fe 0x35410c41c58e46 0x28c417c8955038a 0xd120e2c17f06ce) (w 0x16041cb819306e6 0xc6c1188a670c4e 0x122c6868440850f 0x159c0e282871a12))) (q (q (w 0x6a430085fb0246 0x123c27d82310346 0x51c0038a450e0e 0x140138c1319ea) (w 0x34340008d0e8347 0x22244e487288353 0x2cc09082e3038b 0x3cc27b8a5f0036)) (q (w 0x8c60c481a90a36 0x113c0c98b8b1c01 0x1cc2f884bd0af2 0x299c0038723039a) (w 0x14300842b0bf6 0x1cc06a85c280e7 0x159c684856b0462 0x33d40a385ff01fe)))))) (q (q (q (q (q (w 0x18042fd8a310066 0x64c0f182368067 0xdac1bb87a11312 0x2f140518a5e80e7) (w 0x1cc0c4851b01e6 0x33d40a38567000e 0x68c2ff85fb012e 0x10455b81888147)) (q (w 0x3cc051803281e7 0x2aa2019c5670346 0x17b42c283b10456 0x68c03985130cfe) (w 0x1a12039c0970bf6 0x17ec12c83af11f2 0x3343f140a38bfe 0x8dc0f18341067e))) (q (q (w 0x33c07f80730146 0x68c003851b0a26 0x1ce2b38cf5012e 0x1c4139898906f1) (w 0x146c0c480730af2 0x159c67a8033157e 0xa2019ca6701fe 0x3c4c29384e9081a)) (q (w 0x1ce00088cc8053 0x34242e186750502 0xa426b85110b72 0xa60208a3109f6) (w 0x206c45888591169 0x1e343be844b10c2 0xa244c440a38cb6 0x34242dc8c1d02e2)))) (q (q (q (w 0x1c25c80d50146 0x10401484f5091e 0x68c019817d0bfe 0x48c53385fb0c02) (w 0x51c04b80ff0ace 0xb8c38e40a399ea 0xa244c48c1d019b 0x34242dc863f02e2)) (q (w 0x28c25085c30f96 0x1040be802909ea 0x25c07f8567000e 0x33d40a385ff14ce) (w 0x18042fd8a310346 0x33409040298066 0xaa427d84f70036 0x12843e5863f0166))) (q (q (w 0xee416185be8147 0x17ec3568a5b067a 0x17ec00380a3019b 0x34242a185ff0c02) (w 0x2afc27d85648147 0x18042fd8a310146 0x18042fd8a310b86 0x3340e240a399e6)) (q (w 0x32b4171859302e2 0x28c16f8a2108c2 0x1c01980290312 0x33d40a380ff0ace) (w 0xf0416f40298346 0x1acc68181a88067 0x22c11c82570792 0x28e19e8341046e))))) (q (q (q (q (w 0x95c359819f0351 0x8dc1a2808b0472 0x189c0b88f12819b 0x6a40c98d031986) (w 0x3c4c1618626819f 0x1c0028cc30326 0x3cc684806e81e7 0x33e0038005019e)) (q (w 0xcfc067803503a9 0x28c066822b03c6 0xcc19387410c36 0x17ec533856718d2) (w 0x33d40a386010bfe 0xa40bf817b0346 0x13d2019c09701fe 0x2afa051c67b0d96))) (q (q (w 0x28c0b881d50cfe 0x28e0038d030b7a 0x1fb427a848f0bc5 0x6a422085c309f6) (w 0x33630085fb1a12 0x13e401a83d70145 0x16f44ee81710326 0x78c19f80cd1a06)) (q (w 0x299c09180070456 0x28e30085ff0bf6 0x95c47c82b50325 0x28c11b83450116) (w 0x17ec67a81470ace 0x25c0bf81a30bfe 0x28e07f80290066 0xf240c98ce90d09)))) (q (q (q (w 0x8dc045825711f2 0x17ec67a80a30682 0x3fc01481a30bfe 0x8da045c033012e) (w 0x2144184834119ee 0xcc04582df19fe 0x3fc67a81a30052 0x1bb415b4029812e)) (q (w 0x2d441b5870503ce 0x3282019c5fb0052 0x4435408b8b4e 0xbc416540a390c2) (w 0x1e6439880a30142 0x35c0ca806f0cea 0x24c4d18d09046e 0xcec15b81651196))) (q (q (w 0x17fc2c88de904ea 0x1d2c04583ad0c02 0xcc2fd80410052 0x3360be817f02f2) (w 0x27942bd857f0379 0x33f446640cf8082 0x1bc05180a11196 0x180451880cf1a12)) (q (w 0x5e401985fb0082 0x336066817d02fe 0x22ca079cd090b85 0x33c079807380e6) (w 0xcc0bf8a3102f2 0xcc03940cf8bf6 0x1e2421083fa82cb 0xdc4311840704da)))))))) (q (q (q (q (q (q (q (w 0x17fc1e180d502ca 0x28520b2c0cf019a 0x9b400584210ade 0x105c0798029080e) (w 0x5940bc83c30b22 0x5fc51880cf0bfe 0x180401985fb019a 0x2632019c029131a)) (q (w 0x9b44cf40cd8052 0x3ce014800a819f 0xbac46583a3103d 0x1884444872905da) (w 0x30d460d834b069a 0x3340198cf10582 0x33461e416581e6 0x7720b2c16501e6))) (q (q (w 0x3e44d481650bfe 0x1ca2079c0cd01e6 0xd34394416585d6 0x2e6c171822f0686) (w 0x71c55a8a21051e 0x2c07c817310ca 0x3ce066802901e6 0x5a40da86a50161)) (q (w 0xcc014826d142a 0xd2c18e857f0126 0x33407981e70692 0x8e414b88888163) (w 0x1c9c433419f8352 0x1b84167885b0fea 0x67c11b81950956 0x6a40da81770bf6)))) (q (q (q (w 0x268c06b80930066 0xd341a582750162 0x3cc18e81e70692 0x219a014c029019a) (w 0xe3c685881114fa 0x1d0444487290972 0x64c66886c51196 0x3bc01985ff14ce)) (q (w 0x17ec1a68c1b0afe 0xdcc18e89a30126 0x3cc0f383490052 0x11b42e14029819a) (w 0x4cc4d040939102 0x2be67a80ae8163 0x1aca066c40910ed 0x16441ff40f382ba))) (q (q (w 0x1ad4444415d887a 0x68e49d883c833f 0x20da0d4c18f0d81 0x2dfc22041bd82ee) (w 0x71e0bc8838838b 0x1e144aa85750a5d 0xed471c41e38432 0x14ec26684e08457)) (q (w 0x25e04b884e8463 0x25ec25542378016 0x1e3417c425797f2 0xe943298e4284b3) (w 0x20f4447880911fa 0x128422087470a02 0x232c50181388503 0x98c10586ab0c7e))))) (q (q (q (q (w 0x4e2131c5430bd2 0x3acc35582e30c7e 0x4e645385e906f6 0x1e8c23281cb0b35) (w 0x150c1e384ab0a5a 0x17ec427819b19e2 0x4e444c88bd0bd2 0x98c2fc85f71196)) (q (w 0x33aa09cc543114e 0x187c5348611143e 0xff42e080cb0176 0x4e41368a470802) (w 0x644160897d14ea 0x4e62ae85e9031a 0x72e30881410a79 0x128c17680590299))) (q (q (w 0x33c4255897b114e 0x9b446588a70a02 0x17e453a81cb091e 0x167454e863f06f6) (w 0x17a409c86af0582 0x22247058d4c8273 0x4e20e5c4a70ea2 0x238430f41398bee)) (q (w 0x15741058b2b0b9a 0x4e41098e2313fe 0xb8c08f41398bd2 0x287c106868b0ff2) (w 0x1194236861f04ca 0x17340c681910b86 0x260c08fc4a70ea2 0x33c42f4854312fa)))) (q (q (q (w 0xc02106c1390ce6 0x1e342a1820d09f6 0x4e43398cf10942 0x48c2478c36841b) (w 0x21dc13f86610c56 0x12ac3e1863f0b9a 0xd3454e867319e2 0x8342ce85e90d5e)) (q (w 0x195c1f742638272 0x90414b42879112 0x213c143886d0fee 0x98c30f84850bf6) (w 0x82c32e84a70ea2 0x1abc2ce8a9d069a 0x19cc67885e9041a 0x17bc394420b8272))) (q (q (w 0x190c444420d90da 0x1cc4106827f1196 0xb042fd884f094e 0xdcc1a6867319e2) (w 0x17dc09c820b0ba6 0x6441b985f28273 0x1d42f4811e8417 0x1d46788b371306)) (q (w 0x110208fc95d0a86 0x25742a1811f09f6 0x174a08fc07519e2 0x11a106c11f0702) (w 0x13ec45380e907a2 0x158c71484410c32 0x1abc2a184a10f1a 0x4e41c085e9041a)))))) (q (q (q (q (q (w 0x43408f88cb19e2 0x3acc0be8328808f 0x6340c882c100ea 0x47e3a386da821b) (w 0x22e2106ccf10501 0x25ac41e41a38346 0x1ca2131c5c30ee6 0x2204418886f06a6)) (q (w 0x19ec3658d3a8503 0x229c1c386570b9a 0x11441be874503ae 0x1974427819b1306) (w 0x1aac2fd85430c7e 0x21dc45983730d5e 0x43467885e90582 0xa1e08688890272))) (q (q (w 0x17bc1a6872910d9 0x82e2f485d30416 0xb0410582871179 0x22ca105c10d19e2) (w 0x1b9c1a98a29025a 0x4341058cf1094e 0x20e408688890272 0x1d6a096c5f7008e)) (q (w 0x388c53a844109f6 0x72a105c2130a86 0x82a0e5c10d19e2 0xb040e589ff06e6) (w 0x4b40868cf10bd2 0x3a410688a68397 0x176411c82650bf2 0x20642b4842d0886)))) (q (q (q (w 0x1aac4ff854309b6 0x4b40e5834d0d5e 0x17a409c8047021a 0xa023c18d03e2) (w 0x2ec31140038066 0xce29080cb0282 0x5a05dc4930ab1 0x5e063870b0936)) (q (w 0x15fa063c67f0815 0xd44328410d8286 0x4e612087d0825b 0x2c820a0ca3d08b9) (w 0x35320c6ca2b0936 0x5f463841cb85da 0x28ac16641f19346 0x2a14413420b90c2))) (q (q (w 0x1404305420d90d6 0x40c0b3428785da 0xa262a183f682cf 0xe82081c1030739) (w 0x118a15ac47704a2 0x862043c08708fe 0x14045d842cb89ce 0xc9e3ef88888637)) (q (w 0x138c42f831b059d 0x129c13a87770e62 0x213c2c884bb0432 0x12e430085fd14be) (w 0xc6e1db88a708a2 0x2b3212cc76f04b1 0x2f455084b7076e 0x150c6a184408653))))) (q (q (q (q (w 0x17f402d83291502 0x114425c80fd01da 0x138a19dc6d10202 0x17e419d43419a86) (w 0xd9e07f8b4e8677 0x73605e81cd0d89 0x2a640e6820d1121 0xb3410582e30e82)) (q (w 0x221a105c48f01ae 0x66c2dd881d08f6 0x734435420b8416 0x85454c82e30e82) (w 0x82c42d886110ce 0x1d1c25586e1091e 0x12e42c889670942 0x108c2fe833b08a2))) (q (q (w 0x7362fc841306ce 0x207c44482eb0d65 0x1bba105c2bd10ca 0x114425c88a71a82) (w 0x31c4214853901ae 0x12da106c33b039a 0x8341b8c3b9083a 0x2c820e6c0bd039a)) (q (w 0x207c1f3850304b2 0x17e445388c710ca 0x73419d848f02fe 0x96607f89b2841b) (w 0x20820d1c1a310f9 0x49e0d1873f024e 0x9f468484871165 0xa6c1a5863f024e)))) (q (q (q (w 0x23ac10c87850b22 0x49e25087b30956 0x27a40cd82d9090d 0x1e140938275059e) (w 0x49e25586e10432 0x2184415854b122d 0x49c16cc8670fea 0x180410c884f12aa)) (q (w 0x20642fe84510972 0x1941dd817f02f2 0x17e41b38063083e 0x104c19d848f01ae) (w 0x96427584ef092a 0x1a42031c1cd041a 0x296c52f8d09090e 0x17f410c87850bf2))) (q (q (w 0xee426884cf02f2 0x12e412c8063076e 0x734209848f08a2 0x98a031c20d09d6) (w 0x49e684857d0dae 0x49c24386871171 0x1ddc3c284e30a02 0x213c22884b90276)) (q (w 0x45445384130c02 0x123c06b817d02ea 0x12dc26883611542 0x2f403180ef06e2) (w 0x2f403180eb1356 0x118c23285c280c7 0x18c22884b909de 0xf3c2e141278a86))))))) (q (q (q (q (q (w 0x229c22884b90596 0x150c24780d7024e 0x2f44f780630a7e 0x49c0a28b4e824f) (w 0x8643bb8340824f 0x229c24784510972 0x35c09380ff01d6 0xedc2fe83e4824f)) (q (w 0x13bc05e8127096e 0x5e41054025804a 0x170c684817702ea 0x73642784510972) (w 0x82e0bf817d14b9 0x9d43f984bb08fd 0x914105845d059a 0x12e425586e10b22))) (q (q (w 0xe34113420b88a2 0x114425c84650416 0x177453b87de8417 0x6e2106c3a113fa) (w 0x83412188db02ee 0x12843d9884f0416 0x12e423285c30a86 0x3bc17b420b88a2)) (q (w 0x9f40fe820b11d2 0x12e42e185650a86 0x11940e68aa108a2 0x17f404a85f908c6) (w 0x49c03180250c02 0xc6a04ac0d70676 0x3fc2fc84b709a2 0x123c06b8095169e)))) (q (q (q (w 0x49c550833b017a 0xcec30081cc812b 0xee40b885f914b6 0x49c04a82c3099e) (w 0x25c42314171817a 0x18c012817108ca 0x49c04a836101fe 0x97461d4025817a)) (q (w 0x9f2031c387094e 0xb6a04ac4fb0a86 0x8e0c883090046 0x49e211841f1a3d) (w 0x3c220b8c4e91911 0x1c420e6caf5004a 0x2e045c5420b83ea 0x2a2106ce2304fa))) (q (q (w 0x21440c940a989f6 0x3a410640238046 0x96623383a8841b 0x3fc12ec08902e5) (w 0xa62165c1470587 0x3fc40741b7836e 0xcee28784408637 0xd0627a84d51e25)) (q (w 0xd8633b8db908f1 0x339c10a814110cd 0x222c3c088668283 0x5dc67d436791a2) (w 0x3dc0988009000e 0x8ec15086de8263 0xc422e872900a2 0x1fb21b8c2eb0ebe))))) (q (w 0xde622085650a96 0x1d1c35e85f50e51 0x8521bdcce70942 0x7e21c0c89b1336) (w 0x19ac23583f7098a 0xa9443287db05d2 0x8644aa84b3042a 0x7e61cd838106f6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(1,139101174456495),(7,370242004494155684002153376734995344924686),(9,50180425800181033961131493015947657256),(10,68725584298046),(11,6936868841488946826899891111444552),(12,963884132261617799),(14,136903090692231),(17,1121499123834781831),(18,14161666199),(20,14429937839),(21,126456119214201),(22,2535598340524442603861469882122289),(23,626472924402940925382088851629),(24,1837518681048334361),(25,8338914727845095194738),(28,8338910223695779127410),(29,4381532852081048213366829793575056),(30,136354878382214),(31,124528694342105642031251473),(32,1581239),(33,8486470663288825004182),(35,139104395567159),(36,1135012669683376192),(38,100957481194278136622710854),(40,292768063793995801),(41,72544146400066922349740170),(42,76171219011314642461261996),(44,8486466157489234174016),(45,1117024664419754118),(48,846779546564911218),(49,569514684466248475120794722346),(51,1121499123834839191),(52,37781330218942909485654042),(53,4575283467173063131176),(54,50033148280861),(55,9150666037730405482558),(56,124258908258418),(57,16913219647),(58,139104932995265),(61,9335043406478376927403),(62,563012081130389533),(67,7822351843439678726283),(69,6936818041062712983666),(70,69521204589650608743833750),(72,102816619053134),(73,7600923300078620753937),(74,1139547602573566041),(75,9597673518),(77,76472675203001115533099033),(79,9799082127),(80,1135026963065856024),(81,1135026965079121974),(82,534855083633995103040919691402),(84,940931153109499728501597020219),(85,1139531116342124698),(87,968370137488081042),(88,96217804750987),(89,134700644655253),(92,103366643605651),(93,2515303545172688881864884403896348),(99,1103501218133999731),(100,6369444173129812637842476311650351),(101,1017933926738837618),(102,11437819058456290058278),(103,8080642291464701821042),(104,954879131560116373),(105,1135039051855257647),(106,14429921343),(111,6899906540167461298326),(113,93694961032858202682998803),(116,995415378846400626),(120,1135039059975479343),(121,9150404799259365326896),(122,824256598410469415),(129,8043748803868984664179),(133,3800425643785434152982),(134,842273197621600371),(137,76473745632143375913828466),(139,9298086840444423700542),(140,8043302896921897058354),(143,1855518784564428829),(146,193522167382096),(147,75263639108311990523805835),(149,1581110),(150,503638508511097501599067267999990800597032),(151,8080637777418975797363),(152,927842140230492307),(156,292766414526455825),(157,28724166703),(158,8080516178031825715357),(160,4868253728863219482285842192810031),(164,9335038892432046801043),(165,62128313196606),(166,1540279456911474758),(168,6368825186185023938097789209231366),(171,1139547609016713330),(172,981886983818403975),(173,9335174021861613166706),(174,9187564036076602826866),(175,36271648864101102483046444),(176,277330306866150151540777033775),(177,12987642854854590390352),(178,292768064666525721),(179,7932937721842857205875),(184,1035947225468428422),(192,9150449851753615007760),(193,96217603424401),(195,9150422813657874776121),(197,222104838832168),(198,6937123884340047380452213776637977),(203,503638508511097501598698292581171825311783),(207,130873304347249111032258574),(209,104581233963612967367802962),(212,9335174029561080242357),(213,42041886221535592520729387290466631795),(215,616564265785070719723181252782),(216,981870490338172944),(218,41874576557865098696580131602163679366),(219,9335043393282626437235),(220,981890282352779328),(222,126453568815132),(224,100617193595030),(226,8043618171435868471354),(227,1581084),(229,11806461178467314008119),(230,127008090284239),(232,4612194975767178231867),(233,75264635254997320633229446),(238,8486470661086043594866),(239,1918668573440794230794),(241,299616249518986727677879336966),(244,8080637770274096636019),(247,9597706286),(248,7896075761092323041419),(249,6368961361402918594352950725189678),(251,117657945710681),(252,614090802635603769727734235183),(254,1116992773280178230),(255,8486520188039171563634),(259,62870562857093628412641416),(261,2250764014361141116938),(262,76473745654661374050680946),(263,96718234826099057001693231),(264,6937153602761000305435512970862614),(265,1139547609687761010),(266,508942496181977135),(268,3506238),(270,9334894775044343546003),(271,11142342363015744405542),(275,508963937866727472),(277,136354006147224),(278,4464634531777159290905),(280,8117553800061971415155),(282,544997682688041007),(283,80273946525742),(292,1139513522344231051),(293,11806461178467313852433),(295,136355549855849),(297,828762946549137454),(298,680077632351952946),(299,4243161012903638188054),(300,193520221151309),(301,5756032738067560767504),(302,84672462856327),(303,8855364976076176875535),(304,108208048306936699987476518),(305,9150566931046450462782),(307,9334899244551593451545),(310,120410953375858),(311,76171477238713925323776114),(312,75264635363083714307678358),(313,75263971167721363864731762),(315,837768498751094899),(316,93696215650149293718151206),(318,1139547609688113266),(320,62266764097633004798066744),(321,100617462112370),(323,4464621020428722749495),(324,193528878473295),(326,132503701987442),(328,4169360520860639100975),(329,100617327632498),(330,102816350888050),(331,35738289143856),(332,819754100241612915),(333,134155586650226),(334,134154512908402),(335,508956790034489373),(339,4612095889978306289712),(340,8043708243432174190654),(346,1657386792527601681),(347,842271545871089778),(349,124808731189362),(350,1080969473349263407),(351,1441187619047669808),(353,118207835938951),(357,986406528444670087),(364,106394327545127532753977398),(365,1121499123901980838),(379,1117024663345430617),(380,23623041104),(383,1080969475833340078),(384,23623073880),(386,1035949424760234190),(387,5111761497233136021715709961043984),(389,1117010367815032890),(390,105562780868657),(391,1135012671697158205),(392,66195625441946407068024947),(395,1693419988130136120),(396,1693419988130267192),(397,118211392782471),(398,968374536943911051),(399,7932942225992777425031),(400,120410819158130),(401,1121530463137374361),(403,105560700059695),(404,75264487744113822135902359),(405,981902380739747955),(409,1414163272303001642),(410,1414163272303001626),(411,1414163272302936090),(412,129361814882671981649944602),(413,66526628003865),(416,9150580474289180573846),(429,1842040971433844776),(430,76473561092630749182853276),(432,76473745533045489326555250),(433,120410684416114),(434,37478951172067865624117276),(435,9150666030035837517872),(436,66196584758190690435940467),(438,103916399558813),(440,225328965833232581956703821846),(443,1139547611030102197),(444,8855419053354955292701),(445,74962256118053577792389167),(446,9334894774494520754291),(447,1139531664151781490),(448,5030631855191235327246594361245743),(449,626472923849592648565219623026),(450,1581072),(451,279249568330498086),(452,7084337940011500634262),(456,4169432579004432842799),(457,9150688560678224183411),(458,101167351947411),(459,134704335839346),(460,569518312461471699435135221875),(462,8043748803866770071667),(464,1657386792527724592),(466,1441187619047702576),(467,1657386792527921200),(468,23623073872),(469,1711436585662906428),(473,36271058496239748084465688),(479,100615649910926),(485,136905641074802),(486,120410416005259),(489,15503720511),(490,69823546729544850863652978),(492,968387731620257906),(493,3394592767814343778329),(495,1657386792259289136),(496,8855401038960740999249),(507,193521630543951),(513,34155954825249060804501518),(514,1049459124130234482),(515,986406529451376754),(516,11437499272096421175334),(520,128103306305670),(522,396364601333694486),(523,1017931725836279922),(524,9298280537014675341427),(525,1040449725516931207),(530,569517100915682962544873619472),(535,9298122869241979469886),(539,193521630511121),(540,8855301948774091194429),(541,1523775),(543,120960977617035),(544,6174736446),(547,1017933926604423282),(553,7464233779847732961745848897241160),(554,1504246261309063182),(555,1504246261309030414),(556,1932087675817869326),(557,9298276030116244635762),(558,279253966913945622),(559,1139547610761887858),(560,842273746773524594),(567,100949475365900790123339790),(568,226506979254320),(569,4464503913093844582425),(572,1139547610493157490),(573,11806425149669825175577),(574,3394597274163891191830),(575,116562259992721),(576,1585405621930934385),(577,1425471),(578,132505379938449),(580,13577348635934797389872),(582,2398346971951317467174),(584,229400),(587,1139534964968824946),(588,113809789468811),(590,9335174018562608398450),(592,3383358),(593,544999332492329016),(595,3539006),(596,972895731307700371),(597,3440702),(598,3407934),(600,11807033205447031504944),(601,3473470),(602,124259646742642),(604,639039),(607,846820507706404471567714803734),(609,1040433780785995891),(612,11806479223652350410805),(617,66499000721098818089771142),(620,9335174018015335997554),(622,35737886384145),(625,1540279456911474710),(626,1540279456911376406),(630,76473745654661923538010226),(633,34760417753075723381891134),(642,9335169526510537777267),(648,124259378307186),(650,69521352181640139468365958),(652,1441187618846318617),(654,136903761952921),(657,120960977576075),(658,37481165033591828967522366),(661,569508639874179046496250413171),(664,1017933926738862194),(665,8486488680436113793171),(667,8855220860884947025976),(678,6863013045421294633075),(685,1139547611030315221),(690,5906235454),(694,3394597262068055244848),(696,4464621029225822429209),(697,106394770402106484743864407),(699,100953792421997814362005518),(703,6899902034917157068915),(705,1253392),(707,569508639874179046496250486899),(708,522480784197009458),(709,968376736503914610),(711,13209463093723271061542),(716,623997044287575753677314777203),(718,1139543211641364653),(720,1504334222239252494),(722,1121523315305283751),(725,119857236893723),(727,968375087236817043),(730,9298276030114432434290),(733,8855473083357954695207),(734,1139547610090455154),(736,1099002568590942322),(737,6174670910),(746,842274297670066290),(747,1099002566443196530),(749,842274297670320242),(751,74053569468954403721560179),(752,1139534962686836850),(753,414381199000584218),(754,901317066687058527838989058091),(757,1085495067303846033),(762,9150666030035837517881),(774,13872496542762007986201),(775,76473708626048742719709299),(777,986406527370879090),(779,32989308665882),(780,193522167414871),(784,950359589014364275),(785,986406526230118514),(791,76472675203001665288912952),(792,1098981125093744754),(793,1139547609687883890),(794,1139547610090717298),(795,1139547609419415666),(796,1121520564311597170),(797,8338910223695174844530),(798,931043344219167655751412285492),(802,7896026203352466571403),(803,465521978879489530049099808910),(804,1441187618644942865),(805,463901001410535438),(806,940872213068901044927098134600),(808,7504798598752878630140239046606888),(810,12987624852546682282001),(812,1859791),(815,2398346971951317434382),(817,100059920670745),(818,569508639911113083534869594227),(821,9150666037728257966142),(824,569516196250901509626647462003),(826,106394770402113085169139856),(827,626472923849565622568469332082),(828,544992735422562360),(830,6863017558368448749683),(832,9335169526510470668403),(836,1121530463204868153),(838,7785363769252576936051),(841,68312278770055771986509938),(844,6899865994574192230514),(845,837770147146031219),(846,4243165518152533000218),(847,1044962120431878259),(848,9298086840439994327101),(849,6936818046562150465651),(852,6936818044912748806259),(856,12416393279),(857,35738289111088),(858,130872972157190267312922638),(859,968376736504135827),(860,76473745587107379573063794),(861,4612231017210392854588),(862,1441214007528095791),(863,1139547610493419634),(865,4464621029225822404656),(867,3800385095994014294027),(868,7490220367124035100787),(870,96217603448967),(871,213856219643910),(872,12282159242),(873,1103481976277581939),(874,842273747646120104),(876,34456636623030742931537938),(877,1441187618846343197),(878,224851335921670),(879,224853617901608),(880,3449143),(881,4169450592853186543663),(882,96723215973965195295293487),(883,3547451),(884,1504253408134668358),(885,1139531114798727325),(887,8080367507011749265430),(888,3514641),(889,9298280537012527595635),(890,3099395317540793450536),(891,2892057),(892,3514649),(893,842273745968218226),(894,1022417731935420554),(895,6936818045460558168178),(896,6899902032168378056819),(897,100953275899619970961244239),(899,981904029939548275),(900,96723363809133160428929071),(902,114859759342597481028894773),(903,1558331239084736571),(905,896319142465953906),(906,164378196393990),(907,8080637785666051260531),(908,128107534688406),(909,8855220860884947025980),(911,826971150172988688578250342470),(912,3547439),(914,11806479223652350386231),(916,35738289143864),(918,11806479219254303776797),(920,3547447),(921,684626314170916880),(922,3350841),(923,1585329197348937757),(924,3416379),(925,34156139261156903927382064),(926,1139547609419292786),(928,1116998272919207993),(929,1837662170402979919),(932,76473745564587181741637746),(934,986407080079573106),(936,3547457),(938,3099395317538511470598),(939,222656742391880),(940,11806479192865622130736),(942,224306009833544),(943,35737819283481),(944,68725584363582),(945,48383813730321),(947,3383631),(948,3481935),(949,3514703),(950,1040432681274458250),(951,3383639),(952,19647332235251280530194458),(953,66526292607038),(955,3514711),(957,1441220604597854264),(958,3383643),(960,66524816007216),(961,5111736710019457214804648511569964),(962,3514715),(963,1286160),(968,66526359715902),(973,36573880323514957748928556),(974,68723839295536),(977,3449191),(978,563012080190840879),(982,4575283473772280610860),(983,37783101318056363772248104),(987,8486470650642897944723),(989,8486470661088258408595),(990,1121528812863414441),(992,3416435),(993,3449203),(996,846779546229653676),(999,614090803521155593098198786095),(1000,35738087718941),(1001,968374537145081902),(1002,116011027513491),(1004,50583440990270),(1005,544997681681326127),(1006,1892398),(1007,62126769537071),(1014,1080983771161509969),(1017,8486322008206566809616),(1031,113809789468807),(1033,1135026966689980494),(1041,68725382823965),(1060,100617059254407),(1061,986391135013691527),(1064,1121499123834757255),(1065,100616522227758),(1080,846779544618819726),(1085,104580127104908851625443387),(1094,9335174025712856965339),(1111,126457662332999),(1130,224306345377817),(1131,75264192533143952200892568),(1134,826972057088732343383112613958),(1135,1504264403250921542),(1137,1117019161626460249),(1138,12618036865563303231567),(1140,1117024659184681049),(1141,3449209),(1144,1117012018828288152),(1145,3383599),(1146,9335038892432046751883),(1147,1657386792527921231),(1148,8855486620552029077654),(1150,224306345467980),(1151,986401580642394259),(1152,9334894775044209459368),(1153,120960977551547),(1154,846816881224440323224990384150),(1156,11142297321521979711530),(1158,6899911046515867697290),(1161,1121496924475957398),(1163,193521630543889),(1164,1441214007528063023),(1165,1080983767806247005),(1166,193522435842136),(1168,8154397743114857177230),(1175,118209782169742),(1178,118209782366265),(1179,109962371203209),(1180,118211527385238),(1181,1558295504352665629),(1182,1040450275608158358),(1184,139104596893867),(1185,2629947),(1186,1558330689396105298),(1187,9187564034427402395801),(1189,842267148361449518),(1190,6936818045462168944774),(1194,3514721),(1196,1747432393037717551),(1198,1139543211641249949),(1199,7084369463005371957271),(1200,9150404799263056519191),(1202,75264635367604908268863694),(1203,1695790),(1205,1117012562409136157),(1206,3481903),(1210,103367400792108542871592982),(1211,14698111110),(1213,3449175),(1214,139103053766856),(1215,2892119),(1218,36269877760486248263516184),(1219,1121496924475826326),(1222,12550627462),(1228,120409073827982),(1229,9150512907648506642489),(1231,986403780940742794),(1232,96217603424395),(1233,102816082477195),(1235,102814404690054),(1239,842273747645841542),(1240,102816619389079),(1242,34155991687204314250936368),(1249,8855473096552094556231),(1251,8486340029205837258813),(1252,138548934615101),(1253,846820506821127387566534443087),(1258,1080977173152145472),(1259,102816686727315),(1262,1139547611030061237),(1263,1080966170586767418),(1268,8486484158686758821927),(1273,11806479192865622056977),(1275,139100771729565),(1276,842270998531358858),(1279,1139547610761625714),(1282,136352327213111),(1283,13651153631026661179442),(1284,9298145413631751454874),(1289,193522167308361),(1291,120410684416142),(1292,7600923335263932358715),(1298,968387732693991562),(1300,11585073225236054728730),(1303,68724845953053),(1304,131955220938833),(1306,11745247375),(1307,1139544860908855483),(1311,8486470663288824971398),(1314,118211594215559),(1321,1116998273120706712),(1325,1139544862251253964),(1328,702645112874147868),(1329,986401580642582675),(1330,8486326530506415587462),(1331,1859759),(1332,136355885326525),(1334,139100771664029),(1336,1121523313090437255),(1338,1974499),(1341,9039899997201130422428),(1347,136347495137296),(1348,118211594494102),(1349,9298280541962477576307),(1350,120410617782426),(1352,7870322661647908724924154431004710),(1357,131945757810735),(1359,990912328639299788),(1361,120409141239986),(1367,95669055742095),(1368,9298194926832661831741),(1369,1585335795895197713),(1370,1499200),(1375,118761685926023),(1377,8486475169637500305608),(1380,8486331036855090659496),(1391,1080992019110232231),(1398,986403780672577675),(1418,9334894772295564476554),(1427,849303339624973870246088130616),(1428,9335174029560409325768),(1435,139103053611165),(1438,12618090910408166268998),(1439,103375480398456633684475911),(1442,972895730301067417),(1446,102816619479187),(1464,1666466566462398514),(1469,127008090284167),(1472,1139544862318362829),(1475,136901546647641),(1477,136903762043084),(1478,1040450275608289415),(1484,1139547609687875765),(1491,1121523865061089449),(1493,102815948431406),(1496,9150620988537844391975),(1506,9335174029561080512725),(1507,9187564044322335940742),(1508,101167351849095),(1511,1121523865061097589),(1514,1842034374364004401),(1516,121510599155912),(1523,11437499272096421175318),(1532,12618090910408166268950),(1545,972895730300936330),(1548,1819489987075645487),(1549,102816485294234),(1555,4169450600000951689263),(1556,981904030141407378),(1560,193521630511183),(1563,1139531116342476954),(1569,6899906535768877908119),(1571,98416425255046),(1577,50179614501320403205255507223513284614),(1586,9335151499467107565724),(1589,139102919409821),(1592,963870386017198219),(1593,100615649869962),(1597,139100906021032),(1598,4169378535259148582959),(1601,1859699),(1605,12322888959833657188366),(1610,120409074057386),(1614,12215238719),(1619,532370438769445160685260710023),(1621,102814606057614),(1622,118211594363033),(1631,995415378779332754),(1639,136901614207129),(1640,833262149740863630),(1641,138548934844507),(1643,11677458487),(1651,12885418031),(1653,120409141239978),(1654,118210855911559),(1657,12886392895),(1658,118209245298823),(1665,1139544862250991788),(1668,138553096110173),(1672,1139540462124204220),(1674,9187577558973266985127),(1677,69521167673662056447795350),(1684,136349643120727),(1688,120406858768467),(1689,136353804386393),(1691,963883580156223566),(1693,8597218685024632193230),(1696,10201276503),(1697,14362542169),(1701,1080977172481056822),(1702,1441187619047702584),(1703,1080981568514555993),(1711,34759975017706604103704602),(1720,108202698242195238399959087),(1721,1139513522210095258),(1725,9298194954321929101383),(1727,1974318),(1731,3283912300072813297704),(1733,8486430115490425069607),(1745,224308761436232),(1747,6863017558368784269427),(1758,9187577559522083152025),(1763,950361788171845811),(1766,37782363281649782474809391),(1771,103916131229862),(1775,9298140903427403153470),(1776,9150404801458388541468),(1778,16643727447),(1779,1135043460169924701),(1783,66497856833793073716871316),(1786,76169411027718040785748122),(1787,102816619585650),(1790,6789090952341407989849),(1793,1116971878398484496),(1802,963872585039945786),(1803,9187577548526832779416),(1806,83567246254135),(1809,139104933027954),(1810,1139547609419391129),(1817,7600923328665922953231),(1824,224306613780509),(1826,15089999668772650590265),(1827,85766269542459),(1828,299609599688991978583224606749),(1830,9335174000970690699378),(1831,79169199677487),(1833,28110882955774701039091752),(1839,13872496536164938293303),(1841,1121528812796190873),(1850,16913219677),(1860,106111194562672),(1872,16644751449),(1882,76473745668169972097417368),(1886,1116994972370542650),(1890,1135043456009175133),(1891,1135020366264770638),(1899,1035911484024758359),(1922,131956832059439),(1938,1035937327380496551),(1947,963856092365529116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568819 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e04180810d9d 0xcc443c834d0689 0x2564041822503ae 0x1e0413a80ad0542) (w 0x23442fa82cd058e 0xe040fc88670b76 0x12cc4b684ab0dc2 0x3272041c39b06f6)) (q (w 0x4aa0fcc0410bf6 0x140c23e412b99ae 0x28c0508d0901c2 0x51c0f8899e8143) (w 0x155c1ed88b1091e 0x218c41b881d0002 0x12e422883c71af6 0x229c001817902fa))) (q (q (w 0x62ff80410052 0x12e417c897f1395 0x7c44cf848f1a86 0x5f400080a1028e) (w 0x1144518800302f2 0x229c0bf81f90972 0x4ac2ff80410052 0x2861e980018876)) (q (w 0x2432051c029109d 0x4ae21d84831346 0x325403941f98da2 0x10ec0fc81e70492) (w 0x4ac16b84830342 0x1cc16d803c80e7 0x4ac07e80a10876 0x2864d8843a80e7)))) (q (q (q (w 0x1cc35880d51a85 0x4d409188391abe 0x10ec0a388b30876 0x4ac6fb80de8257) (w 0x339c427843b0142 0x1cc06a88a70002 0x10ea06ac8490143 0x79c06a800b169a)) (q (w 0xd2206fc4830876 0x268c4d7412b86e6 0x37c039834b05a6 0x120c06a80a10876) (w 0x269c117834a81bf 0x37c16a82d101aa 0x120c050843b00e6 0x1cc0008cf280e7))) (q (q (w 0x1ce19486348003 0x227a050c5010249 0x86206ac0010ee6 0x425340df8002) (w 0x79e28182f8824b 0x10e439441f988da 0x59210cc0011116 0x246c18041658002)) (q (w 0x178419642259a9e 0x411142a18b7a 0x88600082208447 0xe9215fc001057d) (w 0x416442d18002 0xb3600082cc8593 0xb1a16ac0011a99 0x416742c78002))))) (q (q (q (q (w 0xca60008440859f 0x1d821c6c0010ad9 0x422e438f8002 0xe8e00084728737) (w 0x128a1d2c0010941 0x425543ad8002 0xec600084ac875f 0x2c9a1dcc0010965)) (q (w 0x427943c18002 0xf26000870c8787 0x15921e7c0010991 0x43ec43d18002) (w 0xf6e00085c287a7 0x1aea1f2c00118a5 0x43c843e78002 0xa5e000829687df))) (q (q (w 0x14921c3c001070d 0x400943fb8002 0xff600086788027 0x26d21ffc0011045) (w 0x40a544018002 0x102e00086c28297 0x377a206c0010c5d 0x42f1440f8002)) (q (w 0x107e000869c883b 0x92a210c0010d65 0x4085424b8002 0x10a60008a2e8217) (w 0x1092215c0010ddd 0x421744258002 0x45e0008116885f 0x100a21cc0010b11)))) (q (q (q (w 0x415444038002 0x10ee000866a8553 0x1c6a037c00100dd 0x4394443d8002) (w 0x112e000873a8883 0x38a116c0010459 0x425840e38002 0x11760008a90889f)) (q (w 0x852028c00100a1 0x429b42158002 0x74600081d088c7 0xc208cc0010231) (w 0x411340318002 0x11ce0008762844f 0x1f2034c00100d1 0x404d407d8002))) (q (q (w 0x1b6000806c8137 0x95223ec0010ee1 0x43b942558002 0x83e000820e8907) (w 0x98a133c00104cd 0x407942638002 0x18e000806281e7 0xa1a140c0010501)) (q (w 0x40e542878002 0x24e00080928397 0x71212bc00104ad 0x400a41c58002) (w 0x78e00081e2802b 0xdc219dc0010675 0x41bc43718002 0xe06000838086f3)))))) (q (q (q (q (q (w 0xb32000c0010105 0x213c2dd81250e62 0xae4063408390ce 0x1d603a8376818f) (w 0x18215cc0410705 0x1040f840618622 0xc460148ca683e3 0x5141e680250a81)) (q (w 0x185c43b43778846 0xf362c880328707 0x108e43389170fe9 0x222443b87251195) (w 0x1d44243c8cd10ca 0x124e136853c8917 0x106a20bc4170065 0x88215dc5910576))) (q (q (w 0x110224ac24100fe 0x1bfc16e449b869a 0xb22250cdf70baa 0xb2617683170c4a) (w 0xc5e0a18133061d 0x772251c9171015 0x202a0eec0f707b2 0x13c19a43d98ef6)) (q (w 0x1cf447c404f8666 0x35c16743338d7e 0xd7c0348296894f 0xf1c22c80de80d3) (w 0xa941fa815e88b3 0x1e3416882bf1862 0xfc41d9415f8e8e 0xfc62a1840c8767)))) (q (q (q (w 0x119c22a843107b5 0x57a1fac0df0ed6 0x10361ef83a10402 0xb32218c1950445) (w 0x146c71244558336 0x12b651a884e8957 0x12c627b870709f1 0x9f2259ca890775)) (q (w 0xbac16644b78a36 0x13ec1de84f68973 0x22044ea814b08ae 0x235a25dc0df0ed6) (w 0x12f6208868b039e 0xbe2036c06d1165 0x368c47e84e507d6 0xa401944c98aa6))) (q (q (w 0xb3c2cb88de899b 0x14fc06b862d0826 0x10fc0a289a1091e 0xef42aa871e899f) (w 0x3fc09b84f71072 0x13d226ac52919ea 0x2c26bc4af01f2 0x21dc13f84cf09aa)) (q (w 0x1f0406f876b0052 0x150c09287310762 0x2264266846b07b6 0x180453388bd118e) (w 0x10443285ff0bf6 0x350c286850909f6 0x200a014c17d103e 0x2264014817f08e6))))) (q (q (q (q (w 0x105623584148053 0x20e2014c6010051 0x1b40e34185830a 0x17ec463889908d6) (w 0x982014c6010052 0xb3427882e3077a 0x2892130c0d7004a 0xddc27a84f7095e)) (q (w 0x231c5598384895f 0x13361d2878d0bf2 0xe8443b81d90f59 0xfc284850d070e) (w 0x11dc21b8917048a 0x1334466817f1006 0x17e4463817d103e 0xa442788bd0336))) (q (q (w 0xe943d9878d10ca 0x12ba01fc0410bfa 0x91627d8d4304c2 0x22cc12284370709) (w 0x1cc41d787a3007e 0xa4427819b024a 0x231c432817d117a 0x17f41d2878d0bf2)) (q (w 0x17dc463403f8082 0x384085814b117a 0x10443288a71a86 0xfc44c817d103e) (w 0x3a242ab8184848b 0x11cc0a583291006 0x61601f88990cd2 0x14fc24980750d91)))) (q (q (q (w 0xfdc03e8543119a 0x17dc5bd88c70016 0x20e40a383a50f1a 0x298c0c284fb02f2) (w 0xa401f88990082 0x11b41c24075848a 0x18147448429030b 0x5e441c80750c06)) (q (w 0xa401f88990cd2 0x52c3a18e8880eb 0x37406c81090dba 0x1b1c13f8409059e) (w 0x164445e80330336 0x5f440f804110ca 0x21dc12288990cd2 0x1cc41d2878d00ea))) (q (q (w 0xa4427803f024a 0x1ebc11e86508213 0x1a2c2d888f7044e 0x2f9c17182ef05ce) (w 0x1c0c24980d704fe 0x135c5bd800b028a 0x13ec284850d0a86 0x231c618846b07ee)) (q (w 0x1cc408485950bee 0x1e343d9876b0f82 0xe9406f83b1024a 0x5f440f804110ca) (w 0x213c01f88990cd2 0x1d443b82450052 0x20e40c2806c80eb 0xfc44c807502f2))))))) (q (q (q (q (q (q (w 0x4a40ed8336807f 0x28dc1338877069a 0x390446687390dba 0xec41f9863f0a86) (w 0x8b41fe832907fe 0xbc4014884f07de 0x71c01f88cb0a1e 0x10443280d901ba)) (q (w 0xe6a014c17d103e 0x1d5c3e2864f0546 0xbe437b811080db 0xff403683f307f2) (w 0x232c014850f05e2 0x21940be881f007e 0x155c2aa85510082 0x232c287822d038e))) (q (q (w 0x21940be881f007e 0x232c28783290082 0x1b60be881f007e 0x207c01f833b1195) (w 0x554514407582fa 0x1be439c810f02a6 0x3765f3872f0e56 0x37443b836b04cd)) (q (w 0x1b403a8557119a 0xbc428781c70052 0x5f440f803f1196 0x1102014c04110ca) (w 0x223435f403f85c6 0x2fe445c406d84fa 0x21841e1886280eb 0xfc419440dd90ba)))) (q (q (q (w 0x25ec16484e28213 0x5a087c8eb0dc2 0xf443bb8b3d07d6 0x84200bc0df0652) (w 0x3844bd811184ae 0x7ca06ec0dd075e 0x43c03a4129873e 0x1d64bd890512f6)) (q (w 0x22fa087c2871169 0x28c20a9c8970296 0x4a43bd415582f6 0x1ce41d287470f3a) (w 0x5e63d281298762 0x4920c2c50107f5 0x186444f41c78916 0x2a6c11141db87ee))) (q (q (w 0x84617e86da83e7 0x229a116c2351195 0x73627d8501039a 0x57e235815f07bd) (w 0x8f623385530751 0x1b7c122c8d50e85 0xf9a130c23d05e6 0x21fc416830f0aae)) (q (w 0x57e3d9815e8547 0x2342164c2e30841 0x1d0a0edc61903b6 0x11ac11a42e791fa) (w 0x1d0a177c86f10f2 0x8f4509875d0a0e 0xbce38788b285e3 0x1b7c3ab8e4104b1))))) (q (q (q (q (w 0x114a0c5c3590316 0x52c1fb8a130a0e 0x142c326425988d6 0x152400a838f0a0e) (w 0x1aa19bc3a50fae 0xe7c24483df0402 0x1ae2d982f505f6 0x1002100c7df042a)) (q (w 0x18f219dc47704a2 0x23921acc6df0f8e 0x124c24788a70a02 0x394a055c5610156) (w 0x76623e838d03b2 0x21ba15fc24d057d 0x3a425b436b93be 0x1361f6804c870b))) (q (q (w 0x16ba15fc2e9057d 0x13ac16f43a18612 0x127431a83130342 0x145c0d741a184fa) (w 0xec626c806c835f 0xed41db851707a9 0xf5647e8328876f 0xf7e25285131585)) (q (w 0x19f21f5c5171515 0x164431a43ed8626 0x388c26c896487e3 0x393450c43f384da) (w 0x8543ef82e3069a 0x4a609488cc87f3 0xe943d9840d052d 0xbe448e87ec8803)))) (q (q (q (w 0x10de1de869e881b 0x231219bc641066d 0x66c3f985bb1566 0x21fc559887888a7) (w 0xf6a233c8730fee 0x2372037c06f02aa 0x13f423583f7078e 0x14040a543c789fe)) (q (w 0x10340a588d288fb 0x76c4098de70a02 0x52c04a83da881b 0xffc5c383aa812b) (w 0xe943eb855706ae 0x16f46e3863486af 0x21bc75e84728757 0x11b41ed44738fee))) (q (q (w 0x27610b809c8913 0x213a0f5c21703d5 0x8cc427408f811e 0x8be117884e8467) (w 0x9aa114c229109d 0x85c0d9426b842e 0x122e533884e8367 0x14aa257c2170fa9)) (q (w 0x85c53244b7842e 0x133e2bf884e899b 0x161a26ac2171629 0xc4442744d7842e) (w 0x1366668884e8623 0x213a26dc217178d 0x85c564427184e2 0x139e10b863089c3)))))) (q (q (q (q (q (w 0x19c2274c2170cc9 0x191c42744ef842e 0x13ce10b8aae89e3 0x1eda0ffc21703fd) (w 0xc744274509842e 0x14364a6884e863b 0x213a289c9a3109d 0x85c4fc43898712)) (q (w 0x148610b86988a2f 0x7a2292c2171e49 0x85c3dd41e9842e 0x6d60da884e8a57) (w 0x1f2210ec2170439 0x85c531452d842e 0xbfe10b82fe8a5f 0x213a29bc84b109d))) (q (q (w 0x85c0a445398d9a 0x10f610b843c8293 0x232231c21708c5 0x85c103408d842e) (w 0x14ee67a884e840f 0x2920c1c183109d 0x2bc42740a5842e 0x22e045884e815f)) (q (w 0x213a0f8c1f1109d 0x2c4427410d821a 0xe001884e8163 0x20a098c2170261) (w 0x85c0d74083842e 0x85e1f6884e835f 0x213a0d0c1a1109d 0x123c14e416782ce)))) (q (q (q (w 0x38413a863f09c6 0x229c0fb83a30c1a 0x37c3bb83a50f96 0xd3c1ac41f7903e) (w 0x11043e5824d048e 0x93617683a50f02 0x1f6c23181770431 0xa5a14ec2ed0052)) (q (w 0x5dc4004359869a 0x1a1c5b88d3a8747 0xd3431943ed8d16 0x3941f245518a86) (w 0x15560cd82cf01c6 0x12c10545598662 0x82e43a864b1212 0x9fc1a885550ca1))) (q (q (w 0xafc10a82a50416 0xe943a382430fbe 0x1f0c09287310e42 0x2b438a420b875e) (w 0x12c00881f503c2 0x242420482c7059a 0x65a008c19b0c96 0x9fc1a88409069e)) (q (w 0x90c107801110ea 0x10e42d88bce8023 0x13d41de848f0b36 0x1cc416780d709ee) (w 0x146c1d787a3024a 0x66c056c8a70097 0xb8c462820b104e 0x19a410a87a508f6))))) (q (q (q (q (w 0x65e13f83a50e8e 0x22444ea80151109 0x1524054838e83c3 0x2a61d287d70e8e) (w 0x242415282e90ab1 0x1cc439082970842 0xf7c1dd420f824a 0x1fe21c7cb8b1516)) (q (w 0x66436f40938126 0x59428c840906a2 0xe943a3803105d6 0xb9a018c1250e62) (w 0x8f407180e50dba 0xb9e26e83d88333 0x22e200bc501002d 0x11f4440410f821e))) (q (q (w 0x20921ecc88f1116 0x3243ac43df81c2 0xd543a887310dce 0xe9e12183a68193) (w 0x21bc1b582430801 0x4b223ec86d10f2 0x8543ef82bf05ca 0x1d94026875c825b)) (q (w 0xafe0148888809b 0x11f221bc195086d 0x4a4444447d8052 0x4a609482be8aab) (w 0x232c44c82591179 0xe943d9878d118e 0x20e212cc9670d1e 0x108436d830d02ee)))) (q (q (q (w 0xf1c45383ed05c6 0x226445e8c3109f6 0xe943c68747118e 0xebc3e180df0ed6) (w 0xa444482590a52 0x96643b896704fe 0x22cc018829f0921 0x22244638899117a)) (q (w 0x21dc014896704b2 0x2072018c8770252 0x100c401412985d6 0x9664638899117a) (w 0x82c0cd82e30159 0x231c45e8011103e 0x9fc39883a50e8e 0xc443b88890f86))) (q (q (w 0xa40928721075e 0x1f6c23d88cb0cd2 0x22241d28747118e 0x4634780290062) (w 0xa44638197090d 0xc41d287470582 0x4643b8011057e 0x90c22740318fba)) (q (w 0x1d1c16080ad918e 0x4b44634197874a 0x1f0c13f83a50e8e 0x16540cb8669075e) (w 0x4401482bf0d1e 0x2332008c8770062 0x4415f88c702f2 0xabc4ee401190ee)))))))) (q (q (q (q (q (q (q (w 0x4416085bd0756 0x2554144845e8063 0x1af4371874f0bba 0x150c2ee8c26825b) (w 0x4b41a6863313fe 0x5d449d882e825b 0x1a4c40a8885091e 0x229c27d850f0066)) (q (w 0x221c447818507f6 0x232a0bcc68f0052 0x1e140bc824f049a 0x1a3c160859101be) (w 0x1bd20bcc01110ee 0x15144028a130496 0x5dc45a889b0a8e 0x44019896700de))) (q (q (w 0x17d410c878d0b22 0xd3c3c081fb0582 0xe943a388d10396 0xa40bc888b10ee) (w 0x10cc265879a80df 0x18640508e5f075a 0xd3c03788a705ee 0x17d43c081cb03f6)) (q (w 0x5e445f888b11a2 0x1e343a388770582 0x1be01483a50f96 0x5e4445829d11a1) (w 0x1be3ee802900de 0xe943a380ad057d 0xa4160806f0143 0x22044ea809480df)))) (q (q (q (w 0x1bc2458030812b 0x1bc32c8030815b 0xc404a888a8063 0x256014801100de) (w 0x254463812d07f1 0x4443b80290062 0x71a018c0ad00de 0x1be01480310582)) (q (w 0x166a04ac0311199 0x181c45e819d078a 0x153c0ef81510f5e 0x1b9c0e88247005a) (w 0x1e741d787a3024a 0x1dec17482e506aa 0x163a056c3a50e8e 0x181c3cf88bd058a))) (q (q (w 0x2b40168bd5009e 0xebc3d181250dce 0x1dec17283550f3a 0x25446383a50e8e) (w 0x1bc33488770022 0x13444c40ad857e 0x154c30483d10bfa 0xb45ea854f0a92)) (q (w 0x1dac3ce866903a2 0x110417288c701be 0xd54056806f0022 0x4615f8877012a) (w 0x4415f803101e1 0xb606982be8023 0x20e2018cd7f0021 0x66c13c404d823e))))) (q (q (q (q (w 0x1fca037c87506ca 0xb04037840902ee 0xbb422084dd0d1e 0x8fc11d81250e62) (w 0x53c15f80310f02 0x332037c0110bee 0xbb422089c70336 0x20b204ac1250e62)) (q (w 0x17dc04a40ad8316 0xafc018801100de 0x2562fc801080df 0x1e1a066c5010211) (w 0xafc176803109ba 0x123c17980ac81a7 0x2541e686930502 0x25543c284410b22))) (q (q (w 0x1e0411f823b0276 0x142c28384fb0062 0x34c06688a70212 0xb0415f82ed0052) (w 0x391c056406f80de 0x142c03781cd0502 0x8fc06981090a0e 0x1e0422089550476)) (q (w 0xbb401880290276 0x832037c8cb057e 0x6f4400409587e6 0x102426e86db0336) (w 0x49439883a50e8e 0xa443b80311112 0x1b3c1cf804e815b 0x229c07280e3041e)))) (q (q (q (w 0xb3c40f845d0096 0x1b9c39887210336 0xbac171827f024a 0x222405688bd0097) (w 0xc403788770052 0x27fc30a8478809f 0x16f41d582af055a 0x441608591009e)) (q (w 0x13e00885f700de 0x1d1c1608029090d 0x21da037c04f074a 0x2b6014804f0aaa) (w 0x233445e804b0191 0x1bc05688771112 0x12e0278029024a 0x22ca027c04f1199))) (q (q (w 0x13241ea40a98152 0x66c11e86c70332 0x1e3445e88990dbe 0x37c3bb81250e62) (w 0xb943ce823f0476 0x17e41d287470ef6 0x16441608033114e 0x13c018804b0022)) (q (w 0x13c05482bf10ee 0x17dc15f887700de 0xc643280118022 0xeea019c0250665) (w 0x12e1f58b8b0952 0x3f412e817702b1 0x1be3d28200809f 0x24bc26680bf096d)))))) (q (q (q (q (q (w 0x1bc45e40ad8202 0xe943d98877118e 0x85407a821e80df 0xafc03788ca8193) (w 0x1792037c5f912ce 0x19b41d38227086a 0x1e7c3d8858d0c52 0x1f0c00986df0662)) (q (w 0xbec3a387b30e42 0x4941d7834f06a2 0x90c3ef8215074a 0x1be2fe806e8027) (w 0x21a069c5111789 0x941998171024e 0x9600e863501a6 0x21e6148cbf04f9))) (q (q (w 0x2c149836302ad 0x259a071c01d06ee 0x34c35c402d805a 0x2a446640d381c6) (w 0x2c07b85de8153 0x65468a81f300f2 0x231c10a82e31b4e 0xc40d4801d06ee)) (q (w 0x1bc4b381250e42 0x46405688a681c7 0x7cc31f833100f2 0x369c0ca8d15043e) (w 0x7410a87df05c6 0x49439080310352 0x231c071806f12ce 0x21da056c877057e)))) (q (q (q (w 0x2b6056802d805a 0x9428d81330311 0x40400583330932 0x259c01480d303fe) (w 0xc4016806f003a 0xefa012c0ad0b22 0x1ad41718079072a 0x17f4012402d842a)) (q (w 0x3dc0168124804b 0x90435a402d8486 0x962fc802480df 0x2b6111843708ad) (w 0x1532069c5c9035d 0x16c003885301fa 0x3b1a071c0310fba 0x3b5a072cd3702ea))) (q (q (w 0x10a41e3883702ea 0xf6c07288cd002a 0x1dac1d2878d07a2 0x5dc76340e581be) (w 0xdac51888a103a2 0x1fea078c02508d6 0x20e43ae81770dd2 0x9ec1a9825117aa)) (q (w 0x1104210887707d2 0xb8c1de83e30872 0x1a0c34584f70c7e 0xf6c3b584fb098a) (w 0x28fc24780df07a2 0x2ba07ac101004a 0x2be080853312ee 0x24bc0478a3101e9))))) (q (q (q (q (w 0x23e405783990182 0x38c10b82bf147e 0xc40808167004a 0x6ac6d340af8fba) (w 0x30618a80ed130e 0x350a07ac0251131 0x13ec3ee81a90182 0x3d4235814b01ca)) (q (w 0x9405788a70fba 0x2be463803101c6 0x143c060c17b1029 0x12ec447814b1c66) (w 0x9405780291102 0x1aa071c0310202 0x13ec21d8153140e 0x346c292848f09ee))) (q (q (w 0x9d41d787c30fbe 0xb7c1d287b3126a 0x1ae080821505c6 0x8d4177846b1431) (w 0x1ac3b681331196 0x24bc1ca8277031e 0xb8c49a86b500f2 0xa410a87df024a)) (q (w 0x90c0188101004a 0x13ba035c0af01c6 0x13dc27a868d127a 0x404440814b09f6) (w 0x9405780290062 0x12c409b830e81c7 0x40401485250352 0x4cc50c411f831e)))) (q (q (q (w 0x16543b6847d02be 0x87c13b81f5023e 0xb744978195017e 0x1ad4171807905be) (w 0x38c12182150fbe 0xa41d281250e42 0xc40808025015e 0x30da035c06b0cd2)) (q (w 0x21ba05fc97d09a6 0x13d41fb848f10f6 0x1d3c27d877d12aa 0xc3c35e838d0e8e) (w 0x90c01280291a12 0x6ac0ba804881c7 0xc54076898705be 0xf6c27d8503102a))) (q (q (w 0x22044ea814b07b2 0x229c01880250052 0x5543e7404980d6 0x229c01280af01aa) (w 0x261206ac04900d6 0xa94185850306a2 0x52c11a8227037e 0x35423582150fbe)) (q (w 0x90c03588a70022 0x227a06ac0af0092 0x94008886f0026 0x90c11a84008027) (w 0x1654009811f88d6 0x4e02480af01aa 0x23f42db87350605 0x52c11381e70802))))))) (q (q (q (q (q (q (w 0x1f7c152847108d6 0x35612183a5042a 0x19a409d895501ea 0x1ac45380490026) (w 0x231c05780110052 0xcb40f684d88027 0x94c141831114a6 0x1404b853b0fa6)) (q (w 0x1f7401481dd00b6 0x6a42c881a08093 0x9cc15d87d280d7 0x2be1368d1b147e) (w 0x2c24789450639 0x2252093c101147e 0x1e144aa812707ee 0xc5c0918d090672))) (q (q (w 0xa4005831d0162 0xb52058c101004a 0xd5417183351286 0x2334129812304ea) (w 0x2c4002853b0fa6 0x2bc074806b10ee 0x40415f802503ba 0x1f7400980310092)) (q (w 0x207c19d85828093 0x232c23585710b66 0xb8c0128899117a 0x16c002800704a6) (w 0x1ae3ee8031057e 0x12742b085350711 0x388c13883150626 0xd8470b849c815f)))) (q (q (q (w 0x2bc07682d30163 0x164414d80c3010e 0x2be71181a907e2 0x229c15f80f101c9) (w 0xc403580af004a 0x1f7401480130092 0x1ae04682de8093 0x23602480251e09)) (q (w 0xa409d895501a9 0x106c4bb40118022 0x8b2057c26d0c46 0x12415f80f508d6) (w 0x2be08080ae8187 0x233423382a71165 0xc1c03f86b50f32 0x11ac09680e302ee))) (q (q (w 0xc408080af01ea 0xa406182bf0486 0x4c04680250092 0x23604281728027) (w 0x30c07a86690021 0x12400988a7057e 0x5140464011918e 0x227c04d88168027)) (q (w 0x236108881e8093 0x12c41cc80270a99 0x26e01281010a56 0xc5428d894700d5) (w 0x2be11e824480d7 0x2a1a061cd7f0021 0x25c015889f08da 0xbe421580d702e6))))) (q (q (q (q (w 0xe943c68137029e 0x943c6867481ab 0x396236848281c7 0x3c646588991006) (w 0x23441c4127914e 0x3af4084408d90ee 0x23415f412d830e 0x232c1d2874702ee)) (q (w 0xbd4007408d82f6 0x92c24a822307de 0x1fc120846d09ba 0x1bc4012886f0fee) (w 0xe943a380290276 0x20e2007c1250e42 0x3a099c8030272 0xafc0998473020e))) (q (q (w 0xac002842718d6 0x1a04018808d004a 0x5d4239400f8022 0x4e601280290546) (w 0x4cc09b84d702e5 0x1c07e82bf0272 0x234465802b001e 0xf2007c0c30062)) (q (w 0x3c4018808d809e 0xc4007809b114e 0x442fb80250186 0x4ce2fb8010801f) (w 0x4e61d2874705cd 0x220440a81f90ff1 0x207209dc0250052 0x51640b87ef1916)))) (q (q (q (w 0x205c40d89751039 0x37c3bb811082a3 0x4042fb84b68223 0x55601281310022) (w 0x11d44f984330175 0xca41e884bf09c6 0x1d1c4378d370ff6 0x1e3409d80df0eee)) (q (w 0x2ee4538025074a 0x5120abc7330849 0x55c03f846d03ce 0x1e340a781770176) (w 0x941dc8769074a 0x4c425b80d7114e 0x5d42fb8155004a 0x55606180310022))) (q (q (w 0x36c2a383e503b1 0x14428c824108ea 0x2ec44a832907a2 0x21bc69b88170ff6) (w 0x4ec09287210e8e 0x9445383a50f1a 0x1ccc1e187fe8177 0x1fc03740db9002)) (q (w 0x4ec05d806f81b6 0xe9409288a70f1a 0x5d409181370136 0x1a6c26b819502e6) (w 0x3426180fd02ee 0x30c018813102aa 0x20e205dc025029e 0xe94026414f86ae)))))) (q (q (q (q (q (w 0x138415984e8809b 0x55600887bd0d0e 0xe0a063c0c70bbd 0x110417182dd04ea) (w 0x2e2c0638b81061e 0x291409184f70a6a 0x12dc2a6892f004e 0xa4080852b09ae)) (q (w 0x3c01880bb0022 0x1d52063c0250186 0x116424f84c10102 0x104c59f88bd11ca) (w 0x150c21984690462 0x1ddc3b4832907a2 0x13ec45383b901be 0x21dc02682e302aa))) (q (q (w 0x2282040c2bf01ea 0x20207ac83107fe 0x30c01882bf018e 0x712040c00f0176) (w 0xb8c18a804d1c2a 0x9d42d58616809b 0x20e406b835305ba 0x55427d81c50222)) (q (w 0x26c453804d004a 0x30c05d82bf0102 0x442fb8031001e 0x11047248328801f) (w 0x2aa026c3530fa2 0x232c45e82fd0782 0x34cc444881f1132 0x9401485610926)))) (q (q (q (w 0x20609b8175001e 0x35204dc1010c45 0x5dc09d40ab804a 0x2c1718bc88177) (w 0x5dc02f84730272 0x150c06b853f02e6 0x229c0ba83290856 0x4c400781370136)) (q (w 0x1e3405580bb004a 0x26c69988a7074a 0xc409b8175001e 0x8ac54f40818102) (w 0x9b468d8cad0682 0x9401881010e9a 0x94078409b801e 0x1360268a608157))) (q (q (w 0x11a4465812d0212 0x150c055817b0092 0x229c750832907a2 0x26c0088d7f057e) (w 0x3b12024c0250102 0x3d41948469009a 0x5ec6998187085e 0x1e3445380250ae6)) (q (w 0xa41878441074a 0x20402480c3057e 0x192440140498136 0x64c0d282df05c6) (w 0x35fc4ae88cb0056 0xe943a3801106fe 0x94007804901d2 0x5dc0188101057e))))) (q (q (q (q (w 0xe940ba80e2809b 0x136024804d02ee 0x68c015815919d9 0x13ec27a84f7091e) (w 0x1e14012808d0552 0x124026810101be 0x13c078404d8062 0x12401288a70056)) (q (w 0x4cc465804d0062 0xb542a883008093 0x9b41398d1a809b 0x34c4472404f8202) (w 0x21bc70a887507a6 0x37c3bb88a7004a 0x127418986768103 0x200a046c6390ac2))) (q (q (w 0x35fc0bb88cd13e6 0xafc04083a50e8e 0x13c09b8175011a 0x4453a80250bee) (w 0x23600780490062 0x14d43a483150101 0xafc15c86350aba 0x442fb8a75009e)) (q (w 0x9400780490062 0xf246c34081811a 0xffc11e81bb0476 0x21fc22082970aae) (w 0x21bc4168081061e 0x229c6bf82bf0052 0x942fb8a75009e 0xe943eb878d0e8e)))) (q (q (q (w 0x124008800f0062 0x3cdc1944081811a 0x1d2417183150db6 0xafc15c85430aba) (w 0x942fb8a75009e 0x3c01883a50e8e 0x20404680490022 0xb8c0a788cc809f)) (q (w 0x204027830f0882 0x12415f8029011a 0xafc04a80a8809f 0x3c0128011009e) (w 0x21c31a40818092 0x21dc04080a9010f 0x12402782bf0b22 0x940618131001e))) (q (q (w 0x20600885f70062 0xd7453a84b50d71 0x9401480951c46 0x44024800f02ba) (w 0x20443b80a90062 0x3e02782bf0092 0x18844cf4011865e 0x3c60d834b099e)) (q (w 0x245c34b82b4804b 0x1e341868803052e 0xc644483a50f66 0x3a024c285001d) (w 0xdbc007404f8516 0x23615b800e8103 0x3a04dc147001d 0xcf400740a98286))))))))) (q (q (q (q (q (q (q (q (w 0x2ee09a800e8157 0x3a061c13f001d 0xd2400740c7868a 0x38e1a3800e81ab) (w 0x3a078c375001d 0xd0c00740f58696 0x4b66fb800e8213 0x3a099cbab001d)) (q (w 0xa3c0074135852a 0x4e60f2800e826f 0x3a09dc373001d 0x2634007413f867e) (w 0x51e230800e8287 0x3a0a7c4af001d 0x56c00741559732 0x566576800e82af))) (q (q (w 0x3a0adc4d5001d 0x32ac007415d99d6 0x59e375800e82bf 0x3a0b8c6d5001d) (w 0x176c00741798bae 0x61e6b9800e830b 0x3a0c5c4e7001d 0xdb4007419798f6)) (q (w 0x676278800e8333 0x3a097c12f001d 0x143400741a18a12 0x696289800e8347) (w 0x3a0d4c9d7001d 0x145c00741ab9bea 0x6ee290800e835f 0x3a0dec6b7001d)))) (q (q (q (w 0x1aa400741bf8d46 0x71e47f800e838b 0x3a09ec13d001d 0xc7c00741cd9206) (w 0x76610e800e83a3 0x3a0eec249001d 0x14b400741df94da 0x79e297800e83cb)) (q (w 0x3a05cc0b9001d 0x24400741ed851a 0x7ce428800e8123 0x3a0fac537001d) (w 0x19c00741f985b6 0x7ee438800e80cf 0x3a0ffc6fb001d 0x1c0400742018dfe))) (q (q (w 0x8364fb800e8417 0x3a107caa3001d 0x1c4c00741498292 0x85e1be800e8423) (w 0x3a10cc59d001d 0x6400740398072 0x8762c5800e8033 0x3a113cc1b001d)) (q (w 0x184007422d992a 0x296052800e80c3 0x3a118c94b001d 0x28c007408b8116) (w 0x7c60f8800e8147 0x3a086c10d001d 0x26bc00740038006 0x8e011800e847b))))) (q (q (q (q (w 0x3a122cc43001d 0x266400742478596 0x4ae095800e8493 0x3a125c901001d) (w 0x23d4007424d8942 0x4600886d8801f 0x3c4635856100f5 0x20e403e889880f7)) (q (w 0x1a441d424f919a 0x2a138c88b11a6 0x9be136841704de 0x9bc33384b5087d) (w 0x9be29885c104da 0x352c430801510d5 0xde40a58830802b 0x1ffc07288a28297))) (q (q (w 0x8c11840e5912a 0x8cc50b42738266 0x259c4cf802506d2 0x8ce051810d0136) (w 0x226a13bc54b083d 0xa1c08781530786 0x232c43283d90a02 0x28c45380031afe)) (q (w 0x5f40bf8674821f 0x232c19b88cc82a7 0x43c20686051166 0x28c1d2878d114e) (w 0x332087c23312ce 0x5fe44f88811336 0x232c4448a050199 0x9e60d282368467)))) (q (q (q (w 0x10ec0a682871385 0x150c29e8de5091e 0x35fc43283d903b6 0x26c05188a70006) (w 0x35c13c8248829b 0x116c1b18de50856 0xe944bd878d029a 0x229c4b38447075e)) (q (w 0x43c04d85910146 0x16424d80e2829b 0x35c12a84e504ea 0x14e40b98d330e82) (w 0x37c3bb88a7012e 0x8cc45340598146 0x76e00180a310ca 0x72e28081cb081d))) (q (q (w 0x232a119c0e70461 0x164045834d0396 0x229c0a98747021e 0x28c0ed83a50f1a) (w 0xca202cc14d12ce 0x15cc684817b1a66 0x229c43280590176 0x5340ed83a50f1a)) (q (w 0x16a02cc0a312ce 0x43e02c81f51afe 0xf407e809702e5 0x225413b8830829b) (w 0x11ac6bf88c682a7 0x51c453826302a6 0x30c00580fd10a6 0x53409180bb0152)))))) (q (q (q (q (q (w 0x16408789670146 0x60c6bf825880b3 0x285c03c809b038e 0x940868231133e) (w 0x259c051809b114e 0x45431b81b4804b 0x13ec116817d02ea 0x71c2158231020a)) (q (w 0x28c453824901ae 0x8b2087c09b0116 0x267c04683630462 0x164012810f03de) (w 0x59a012c9670136 0x140c20a407b80f6 0x22bc44c881f118e 0x14e41248d7f01ae))) (q (q (w 0x229c4b38025012e 0x482012c09b0146 0x2dc19584d103a6 0x7542e78258816f) (w 0x61c0c980c50236 0x316667817300f2 0x15dc31f8dbd1461 0x43e44c81190326)) (q (w 0x2dc0628275009e 0x8c41178229199e 0x1e402c80a30266 0x43a027c173011e) (w 0x3d4113821704ea 0x5d415484fb009e 0x37c3b588a700b2 0x1e4051802512ce)))) (q (q (q (w 0x372027c173011e 0x23c0a240b78a06 0x1dac0b9804f00f2 0x944b380b701be) (w 0x3d2027c0a3114e 0x35c62381510466 0x37c3bb810d009e 0x229c0128967016e)) (q (w 0x35fc518404f8146 0x5140ba8d0907b6 0x1dac0b98079011e 0x944b380b701be) (w 0x13e02780a3114e 0x54407382310415 0x229c05b804f01ae 0x259c05180df0eee))) (q (q (w 0x1204463404f804a 0x35fc0d2808d0b7a 0x7bc0ba81b4811f 0x8c431d808d03e2) (w 0x1c2046c0a301ce 0x2340828135017a 0x35fc045808f00e6 0x1641d2878d009e)) (q (w 0x944b385910146 0x1c605b8150809f 0x1fb4194817719a5 0x21c0b183e11462) (w 0x5cc06b80711afe 0x1ddc00380970a72 0xe9406f804f0f1a 0x229c02c89670b22))))) (q (q (q (q (w 0xaa2027c0250146 0x5ec66780371bfa 0x203439b881a806f 0x2cc01b8073844a) (w 0x2ec4ee8d030326 0xde09f83a50f1a 0x1c606b80eb00e1 0x54c0998d7f006d)) (q (w 0x1c405b80bb0246 0x229c06f87770286 0xd640e240378146 0x6c448d815504a2) (w 0x1c651883db0a86 0x1e34038817b00e5 0x222401b8d7f074a 0x48c0a980590006))) (q (q (w 0x13c4b380b70176 0xe05188a7004a 0x11b440d817b0ffd 0x34241ed841f006f) (w 0x229c0a980b70006 0x13c05d8123004a 0xf82001c0a312ce 0xf6c1948a3102f6)) (q (w 0xc6bf80871a12 0x9405180590b22 0x259c02780c30176 0x9cc12281728007) (w 0xb8c0d481f9095a 0x4cc01140258882 0x941a680d50346 0xc02c80411112)))) (q (q (q (w 0x13e0d48252804b 0xd3411c82370339 0x10444484410842 0x9cc17180c30152) (w 0x9405480c3009e 0x1fe2001c0590006 0x96443888108de 0x1063508165102d)) (q (w 0xa027ccd3083d 0x114c4f440038fba 0x1c60cd838680b3 0x1ce1dc896d0441) (w 0x16c447987670159 0x90c48c83910e8e 0xc4c0d381f88117 0x7e42e88ade811b))) (q (q (w 0x7e2047c313174e 0x22c27d82e30b4a 0x13e204bc46b1862 0x3ec0a781bd0b5a) (w 0x6b41ee869e8147 0x1c8421881f8815b 0x25c045879905c6 0x2044ee408b8486)) (q (w 0x9841ad82d48103 0x25e057823b047e 0xc641cf8dcd07cd 0x37c4aa8a1302c2) (w 0x1d441e783a50f96 0x1082057c641024a 0xbc405782971c8a 0x3d2057c0df12aa))))))) (q (q (q (q (q (q (w 0x2ce4cf854100ca 0x7e40d9818f0b31 0x2f6001821505c6 0x136c0d9818f0de5) (w 0x8f40d740c583f2 0x32206ec00306ee 0x31c0eb800b0172 0x8f400187df069a)) (q (w 0x22e448e88d88173 0x32618a81f8818f 0x82c00580650399 0x26c0f3824712fa) (w 0x13ec0a540e78006 0x56c623862109ea 0x6e41fb40fb8006 0xd343ef810d9102))) (q (q (w 0x3ec004829901c6 0x20400180df12aa 0x39c46382c301f7 0x43e0018c8301a6) (w 0x30c25883dd0285 0x39c087811582da 0x320c00188a701a6 0xda4123800a81cf)) (q (w 0x43e001809b0292 0x28c00583dd0961 0x31cc1ca876c8237 0x22c63e807905c6) (w 0x228c419846b0a96 0x46c44988a91106 0x2340ee86d1021e 0xa073c0e70006)))) (q (q (q (w 0x5dc073811b9e0a 0x2c29183ba81cf 0xc0f3855b12fa 0x48407d88c68243) (w 0x229c0018c8301a6 0x1c14c815a81f7 0xc07d8121800a 0x26c08a40fb8102)) (q (w 0x2ca422686ae822b 0x2cdc14c80b502d6 0x45407d820d01e2 0x320c00188a701a6) (w 0x29c40c440b58102 0x77400181d90016 0x1fc04540d3811a 0x224c45488830ffa))) (q (q (w 0x14c5c6408b9462 0x22c051800b015a 0xc05a808d03ba 0x1912029c11b01ce) (w 0x2c045c17b010a 0xd340eb81c48147 0x43412187df00e6 0x56c623817300f2)) (q (w 0x28c00488c703ce 0x5dc06f89550006 0x52a056c0030242 0x26c0bd82251a82) (w 0x255426f8177015a 0x10f471940ad81be 0x38c0eb834d00e6 0x2d615e82990416))))) (q (q (q (q (w 0xc04e8c4702e5 0x240ad800701cf 0x54a078c003016a 0x75c039825f0802) (w 0x222421e834d038a 0x3c4091809b0176 0xc05682bd1462 0x2c033825c815b)) (q (w 0x3c600181d902b6 0x29c417189190449 0x30c0a188890eda 0xc0bb810f01e2) (w 0x3c604681dd09be 0x5cc07dc07900e5 0x56c0ef806703ae 0x2340ee800301a6))) (q (q (w 0x2224164876c81a7 0x3c415e80d30186 0x1d44056808d03ba 0x20406f812512aa) (w 0x14c33480030b2a 0x7ec0eb80fa80a7 0x34e1a680ad81aa 0x14e00180531e09)) (q (w 0x1e435083bd0b41 0x5cc08686bd09f2 0x3e446381e7029e 0x25543b580030016) (w 0x3c6092875101be 0x29a07dc9c90d79 0x10642e5841104d6 0x282427584a50886)))) (q (q (q (w 0x2082086c1590a7e 0xf6c02082eb08d6 0x7846848709002a 0x19409c8057021a) (w 0x2409287510416 0x3c4042817302f6 0xb0c0bb80530006 0x1f44484015914e)) (q (w 0x3ec0f040419102 0x2c46381e702ee 0x14c00181250ea2 0x1f600a84df0116) (w 0xa64078c19103d5 0x1c07dc1af0416 0x5426f808b00fa 0x100444c40158006))) (q (q (w 0xaf4039825f1c66 0x39c0d740739462 0x75c039407d8006 0x19a403e80090416) (w 0x1ce00180150b2a 0x1c10580f10169 0xc00a8073000a 0xfdc35040158236)) (q (w 0x37c13889550fbe 0x26c05d8d0903c2 0xc00a80738246 0x2a6c35a401580a6) (w 0x222a03ec0790202 0x24bc03c807d0976 0x89203ec1250202 0x1c5c0ca81e1043e)))))) (q (q (q (q (q (w 0x6ac0eb80651bae 0x5ec03380f501c6 0x2d60bb808502e6 0xc644580311121) (w 0x354071813902e1 0xaf401882d1069a 0x1d4406f8955016a 0x35603e81250e42)) (q (w 0x54029808d0016 0x104417408d8006 0x4c416e82e30e12 0x10609b88c701ee) (w 0x5cc15e8079033d 0x10404680fd04ba 0x14c00181250ea2 0x97c111408d802a))) (q (q (w 0xc40fc80bd032a 0x35405a8313057a 0x37c4aa807d0016 0x4943a880410e42) (w 0xc0298015011a 0x220c012888a8063 0x97403c82bd0d6a 0x1dac01880fd02e6)) (q (w 0x23406f812500fa 0x14c03980150006 0x34c14b40158006 0x17f400a40258486) (w 0xc19388c68063 0x20414c80e3069a 0x2084396880c8083 0x14e38482eb104e)))) (q (q (q (w 0x5dc15e8059070d 0x75c077886500a6 0x2c105849906ee 0x1d4406f89550006) (w 0xc400a8889024a 0x5d44e440598082 0x10f4005849918e2 0x10402c88890146)) (q (w 0x2222020c0150006 0x1044638003004a 0x140c215818c804b 0x1ddc4af8815059a) (w 0x216c092873101be 0x6bc04082988083 0x216c0cd804080b3 0x1c40944041910e))) (q (q (w 0x14c0bb82bd08c6 0x82c0eb804110ca 0x229c02c81250ea2 0x1c407831b01d6) (w 0xc0188025000a 0x3fc1ce4025802a 0x22140dc841e8063 0x81c00d89208083)) (q (w 0x1974104847f0d5e 0xb8c75a81e5038a 0x8943ef8215069a 0x2ec054800302f6) (w 0xa6404d80310132 0x108a00dc0c30102 0xe1c2a18119058a 0x25040eb86af0c7e))))) (q (q (q (q (w 0xd340f281c50412 0x6c15e843d08c6 0xa6406f89550082 0x30c05d81230102) (w 0xc0a18031114e 0x6e00a80250136 0x1f7c45d835f1069 0x34241388041083e)) (q (w 0x5401888a70036 0x50c04d80bb0246 0x68200dc003004a 0x40424c800b0bfa) (w 0x2412012c01d0006 0x13ec112834d0fbe 0x19c047820d01c6 0x1ddc4aa80d701da))) (q (q (w 0x2c06f849903ba 0xc2fe81d901ba 0x5400d8025003a 0x140c06087f88063) (w 0x2244442840f1566 0x422020c8831116 0x65416b821f03ae 0xb8c00581f90932)) (q (w 0x1f7c10a802d069a 0x494390801d0006 0x37c4aa8041118e 0xc400e80dd004a) (w 0x740a1801b002a 0xe0200ac0150036 0x60008595023e 0x240bd809d02bd)))) (q (q (q (w 0x231c00088888037 0x7600a80030003 0x1d042fe82150105 0x9624c80d701de) (w 0x2c46382430159 0xdec1a68025005b 0x222400e80150006 0x90c069837a804b)) (q (w 0xc1bb800b118e 0x1f6c4b586548063 0xb646f085f50302 0x31c415e81750842) (w 0x255445384990116 0xdec1a6802d01be 0xc44480250062 0x2412012c01d002a))) (q (q (w 0xb606f87770856 0xd3445a8275041d 0xb41bd82150282 0x229c694874104ae) (w 0x203c18d80d701d6 0x54001801d004a 0xea411a896a803b 0x37c4aa82151bc2)) (q (w 0x9448d83a8804b 0x602012c0df12aa 0x854079817b08ee 0x5ec474402d8486) (w 0x17d448d84630652 0x2ec4448025005a 0x54001801d0136 0x2e2016cab5003b)))))))) (q (q (q (q (q (q (w 0x1f7c390834d00c2 0x740168003024a 0x5c4494031918e 0x165408f889f112a) (w 0x54001807d00b6 0x231c018802d003a 0x542fe805a802f 0x49200bc01d002e)) (q (w 0x97415e80790d6a 0x5c07e81731112 0xf6a00bc01d0006 0x742016c9d50372) (w 0x98c45640318592 0x34cc0bd8a31046a 0xc12180310296 0x7405480c30016))) (q (q (w 0x5c04d80bb005a 0x246c0f1402d802a 0xb444d88d1116a 0x3405d809b0246) (w 0x5c05480c30016 0x40c00c400d802a 0x26c061800b001a 0x3600e80170152)) (q (w 0x29c134861d11ad 0x1ec2af838e802b 0x121400a40178bee 0x3bc25e80170312) (w 0x7340b984eb094a 0x15c02e87170a82 0x34105800b00ca 0x22c41b8881c802b)))) (q (q (q (w 0x362c25c88168033 0x66c70e82cc803b 0x1cc4432801d0032 0x3bc4448019824a) (w 0xc2fb839901ae 0x18a00ac015001a 0x75c105401d9c9e 0x22c2fb8889003a)) (q (w 0x3400180150016 0x17dc0a78042802b 0x79c00a402d81f2 0x2dc40f40318006) (w 0xc42fb88a70083 0xc00a801b005a 0x11544714015801a 0x1cc406b832903fa))) (q (q (w 0x3bc3a085f7024a 0x1c5c0e681730a86 0x82c005806500ba 0x32018c00d0006) (w 0x3bc00c40438bee 0x174444817301ae 0xc4001820b0016 0x380a00cc043002a)) (q (w 0x98c154817f08da 0x5cc08281750ae6 0x82c005805d0116 0x5401880df12aa) (w 0x10200ac019114e 0xb4453804303ce 0xc00a801b001a 0x1407d8002802b))))) (q (q (q (q (w 0x187a00ac015000e 0x70435389390e32 0x4044978515017e 0x10ac45640198bee) (w 0x3b40338d330056 0x7a40b9822d01ae 0x3c09d8019025e 0xc0f3800b00c2)) (q (w 0x4745e4400f8bee 0xda40b980a50312 0x3c00280fd04ba 0x79c00a800d00f6) (w 0x19bc1d9400f8006 0x110408b83db098e 0x62421681070872 0x150c0b482750ade))) (q (q (w 0x8b41a6848f094a 0x1740308541039a 0x2ad4005801300be 0x79c26f8101125e) (w 0x34cc21588a68027 0x8b406b80ed00ce 0x1c5c097806502e6 0x4e0f3801306d2)) (q (w 0x5c0cc8def0279 0x15200bc1f30046 0xcb452987190382 0x5c11588f10a4e) (w 0x2f2408e818901a2 0x5cc05284a50092 0x9744cf8369035e 0x3c009800501fa)))) (q (q (q (w 0x54006800303ce 0x4e0808398801f 0x5e06b8111114d 0x21402e81df0551) (w 0x1ef427d801702e6 0x4c01e85f703ba 0x17dc00181d90016 0x4ac101802e8027)) (q (w 0x49c01181f90276 0x1dac44c857708ca 0x8400f84b101be 0x3f412e817300f2) (w 0xc0ec85f70026 0x4042fb83988027 0x171c2f58192802f 0xe84025809d1226))) (q (q (w 0x5c00481370342 0x24bc080800d0006 0x202405787fa8013 0x49435a88cd0482) (w 0x4041cc809f0b2a 0x68200bc079156a 0x24bc00480170bee 0x3c00986050006)) (q (w 0x3d2004c00d002a 0x19c36881930272 0x1bc26e87fc802f 0x8f404288891132) (w 0x5c266831502e6 0xb8c1848313024a 0x4c00185f7018a 0x240068015001e)))))) (q (q (q (q (q (w 0x242fb803c8013 0x1ff2004c00d002a 0x108412087fb01b6 0x7e4064888905c6) (w 0x7c25881270bee 0x3f412e81730042 0x540078009000e 0x342fc800d0006)) (q (w 0x260348834800f 0x1d0403a80cd07bd 0x3e45383af1a66 0x150c20f80e51171) (w 0x1b941a681e5036e 0x1d44023800f02f6 0x229c4328889024a 0x6dc1828c64801f))) (q (q (w 0x5941a681e50da6 0x64a009c047103e 0x11c0098e630956 0x9d45d882c68027) (w 0x11041a681e504ce 0x4943988741103e 0x63c158803a802b 0x7940e281bf0c1e)) (q (w 0x1b94154834d09f6 0x1d4405d801502f6 0x7ac07f809b024a 0x30c00980470152) (w 0x2ec43288890286 0x107400440138136 0x542478abe802b 0x3424466832909f6)))) (q (q (q (w 0x2ec44481430026 0x1d5a009c1230136 0xb9460c821b07ea 0x4943a8844105a2) (w 0x35c420f88b0802b 0x1a2c0db85b10a86 0x541a681e5037e 0xaa427d84ff09fa)) (q (w 0x2dc40f817b003a 0x11c1d787a302a6 0x740eb8865001e 0x229c05b881f02f6) (w 0x13c004400f9112 0x4c453800f119a 0x3400180431112 0x26c06180bb0246))) (q (q (w 0x34440174009800e 0xd02007c0230bd2 0xe4c30786ad195a 0xb8402480ab03a2) (w 0x2c04d84b1004e 0x4e08080c30152 0x1ac00782650311 0x3400180130046)) (q (w 0x2ac1eb81d10176 0x26c258802705c2 0x40406180a90016 0x22244e48440801f) (w 0x2c0e882e3001e 0x1c06180bb0152 0xda007c0430012 0x229c20f81530a06))))) (q (q (w 0x37c4aa83a90602 0xd413480a68027 0x11942be82a90112 0x141403b88a704c6) (w 0x86401181eb0496 0x50c00985431a12 0x340018009001e 0x26c05d80a90246)) (w 0xa400685f9000e 0xf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150666037733090574383),(1,46),(3,115),(8,4206132396423546994706),(18,614090803078325651137270128687),(20,193),(25,5132066196407472388682942389018738),(28,1017933376915955826),(31,12415672380),(35,139104395567159),(38,871606511057650844145277214776),(40,35737282355225),(54,9335174024612539990130),(64,139104932987061),(67,76473745587107379572523122),(72,12281856078),(73,927847086019018816),(74,9335174030109829611634),(75,871606506334518722398326743065),(77,1794203),(80,1117024661869609007),(84,1269899),(88,626472924513648409222751387762),(89,986403780940939418),(93,1286299),(97,1269907),(99,12987642871351694262360),(101,1017933926738837618),(102,1139477232017219640),(103,8080642291464701821042),(116,995415378846400626),(133,463919145969901590),(137,76473745632143375913828466),(146,432),(147,136353804828816),(150,12282388594),(154,12013690994),(157,16980091053),(163,100616455241842),(171,1139547610090496114),(174,14698381482),(178,35738154885145),(188,134155586691186),(192,9150449851753615007760),(194,101167352037490),(197,134150284525615),(203,16980091048),(213,9298023803246062305434),(215,97866870767663),(220,981890282352779328),(221,693630217910894639),(230,14765744330),(238,139100503212171),(242,103366039797807),(246,16174719090),(251,7895891077219152756791),(255,100615649935474),(256,846777345394131058),(262,16980000925),(263,14698381490),(264,109413688991858),(265,1139547609687761010),(266,62126769504303),(268,139104395952301),(270,118209782046834),(274,106394327545145124940087408),(278,14698299562),(294,103366442541170),(295,138552290803825),(301,5756032738067560767504),(310,120410953375858),(311,76171477238716124682961010),(328,4169360520860639100975),(336,626465971271593633750669525106),(350,1080969473349263407),(355,1396146674501828646),(358,1396146674501730326),(383,1080969475833339951),(400,120410819158130),(401,1121530463137374361),(435,9150666030035837517872),(443,14698537099),(450,76473745551076932749303922),(459,134704335839346),(461,30790016974870),(465,126454374121488),(466,413),(470,66528238829624),(471,420),(472,9335174024612539981938),(475,9187519000632232583282),(485,136905641074802),(507,193521630543951),(510,66527433523256),(514,1049459124130234482),(515,986406529451376754),(517,544997684231667760),(528,4362534960),(542,1080943079768686639),(544,4362567736),(549,4169450593402942357552),(561,1080943079768653871),(572,1139547610493157490),(577,8120885328),(580,6174662673),(582,2398346971951317467174),(585,990912328974418034),(587,1139534964968824946),(590,9335174018562608398450),(593,12987642814170781327452),(595,1396198901304148006),(601,968390482211733654),(622,35737886384145),(630,76473745654661923538010226),(633,94569476775983),(654,136903761952921),(697,106394770402106484743864407),(730,9298276030114432434290),(734,1139547610090455154),(777,986406527370879090),(780,193522167414871),(785,986406526230118514),(794,1139547610090717298),(815,2398346971951317434382),(817,100059920670745),(836,1121530463204868153),(863,1139547610493419634),(872,12282159242),(880,3449143),(882,96723215973965195295293487),(894,1022417731935420554),(900,96723363809133160428929071),(920,3547447),(926,1139547609419292786),(928,1116998272919207993),(936,3547457),(943,35737819283481),(951,3383639),(961,5111736710019457214804648511569964),(1007,62126769537071),(1031,113809789468807),(1179,109962371203209),(1194,3514721),(1200,9150404799263056519191),(1229,9150512907648506642489),(1252,138548934615101),(1253,846820506821127387566534443087),(1279,1139547610761625714),(1304,131955220938833),(1325,1139544862251253964),(1332,136355885326525),(1338,1974499),(1341,9039899997201130422428),(1350,120410617782426),(1368,9298194926832661831741),(1442,972895730301067417),(1516,121510599155912),(1545,972895730300936330),(1586,9335151499467107565724),(1598,4169378535259148582959),(1668,138553096110173),(1689,136353804386393),(1771,103916131229862),(1809,139104933027954),(1850,16913219677),(1922,131956832059439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568819 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1374220825b1015 0x3604b88c48013 0xec2007ce230161 0x9d42534013800e) (w 0x5604d80cb0c46 0x1c04d86d103fd 0x21404481ba802f 0x73c0e480a702de)) (q (w 0x112c2e58a3108f2 0xd340c9844d088a 0x1774356821314b6 0x204009811301d2) (w 0x1c46382431c46 0x1a2463e40138006 0xeec2a18bd90796 0xedc2498405151a))) (q (q (w 0xc04d826d080e 0x39d463e4019800e 0x6c331881e8037 0x4c46380030032) (w 0xc78288991112 0x140c33182908027 0x22244638899103e 0x4e00988a70006)) (q (w 0x1d0444482150005 0x231a009c8c70026 0xe8c5584019842a 0xb1c06c80108037) (w 0x8ec00d819b059a 0x1d7c26e805102ca 0x1cc4003800305d6 0x2194008c81f024a)))) (q (q (q (w 0x6e00380950bee 0x1dbc3a8878d0099 0x1cf427d89cb0ef2 0x18d41718325091e) (w 0x32007c8a7001e 0x1d7c08587470f1a 0x207c28180e1074a 0x29d400788650006)) (q (w 0x222400d88a703da 0x226400980070bee 0x57430980ce801b 0x17dc009400f8136) (w 0xe6c06b84b28037 0x7942f38275072e 0x11c24b86af0d5a 0x164400880070006))) (q (q (w 0x11041a6800f01d2 0x222400d8865000e 0x4600687410026 0x132c34a82ab0f05) (w 0xff430c823b0866 0x11042108483075a 0xc1d2878d018e 0xe6c0fb89608037)) (q (w 0x11041a6820f04ea 0x1d0444488a7000e 0x764328011001a 0x9d41cd80cd12c1) (w 0x11c220834d03ca 0x17dc00d401f8006 0x34cc00e8865003e 0x343a08011114e))))) (q (q (q (q (w 0xa006c8890026 0xfc0c240118142 0x1c0ee81a70027 0xbfc02280a68037) (w 0xe2c1da8443031e 0x5e42c8801b0ade 0xc840b4818914f6 0x15c1a680b3039a)) (q (w 0x14102806509e6 0x26c00b822d041e 0x3409688890006 0x70c1504005800e) (w 0x51c16e80c30dfa 0xc10e8101035e 0x6e003800d025a 0x8541d2878d0449))) (q (q (w 0x9340d38196803b 0x164400e82e3030a 0xc106801b0072 0x1c006812d1112) (w 0x342463e401d800a 0x7fc16e80bb05c6 0x4b40018101118e 0x89200fc0070122)) (q (w 0x1c243a7895507ee 0xb7405d82e31a12 0x244096800303fe 0x1400e801f000e) (w 0x4a010c889001a 0x8041a685910b52 0x7c01c802101fa 0x1c0068889003a)))) (q (q (q (w 0x29a429f4005800a 0x5c116820f00ca 0x5e401c81570136 0x4b42fb801b0b22) (w 0x304a009c007001a 0x8440bc85b50cfe 0xb74061800b0dfa 0x87408081af028e)) (q (w 0x6e003812d0006 0x29c0ca82390919 0xed42218dd7126e 0x5a42b781890356) (w 0x15c1a68321039a 0x75c102806509e6 0x5c116820f0166 0xc003812d0136))) (q (q (w 0x222400680050026 0x5c53a8038802f 0x3400280130036 0x362fc8005800e) (w 0x207c00182eb0031 0x1c228809110ca 0xa400680051112 0xc8c2ae849c800b)) (q (w 0x2040368e230a3a 0x1afa006c005000e 0x18d4276851f0b9a 0xe12009c005000e) (w 0x4d4043851b0066 0x1400385bd0c6a 0x66075880e802f 0xe941af878d0945)))))) (q (q (q (q (w 0x147435f401b8fbe 0x21c4ff859f0892 0x64c1c282130276 0x204191818b0bfa) (w 0x14001800d1c46 0x5d4127400d800e 0x640dd401d800a 0x231c00e801986ee)) (q (w 0x1400380030136 0x6c41c401d801a 0xc0bd81751a12 0x3400e8889000a) (w 0x62006c011118e 0x1400380030136 0x362fb800c8023 0x16447828011002d))) (q (q (w 0x1200bc00d0006 0x5ec002401982ea 0xc00b80008037 0x1fe423b840a8003) (w 0xaf4443888f1116 0x60423b8366803b 0x4400e8463004a 0x6400d82bd0002)) (q (w 0x60068003002e 0x6400189c90879 0x600d80011112 0x460038013010d) (w 0x42009c1810011 0xc04a8e230316 0x90432f4011800e 0x200c0cd807f1392)))) (q (q (q (w 0x222445e889910ca 0x42c880110006 0x140ba801b001a 0x66c00a81b88023) (w 0x6c42d88870126 0x1c2c883af0dc2 0x12ca00ac00d0006 0x1abc0f285e7072e)) (q (w 0x3c63280e90432 0x1d4400a86e5069a 0x1c0778497024a 0x1644001801b000a) (w 0x64000800d0022 0x3e008801b024e 0x342400984891335 0x5d413780150012))) (q (q (w 0x3c2c88003000a 0x1c006801b0022 0x229c00c85728007 0x3c1d2878d0006) (w 0x42fc801b0022 0x2d142c880388003 0x2c10881ad023a 0xb74054809b0186)) (q (w 0x4b4076814703fe 0xa400280070002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h61 h79 h80 h95 h112 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2568819 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3912,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),(R u98 Z1828 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z316,Z4067,Z316,Z316⟩,(R Z1256 u17 17),Z2047,Z3117⟩,⟨(R u79 Z557 79),Z1415,(R u48 Z2229 48),Z3458⟩,⟨(R u80 Z814 80),Z1546,(R u48 (R Z2457 u16 16) 48),Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1153 u55 55),Z1887,Z2912⟩,⟨⟨Z365,Z4113,Z365,Z365⟩,(R u18 Z1293 18),Z2083,Z3220⟩,⟨Z615,Z1439,(R Z2271 u112 112),Z3543⟩,⟨Z948,Z1628,Z2623,Z3784⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4017,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1190,(R u98 Z1937 98),Z2966⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R u34 Z2122 34),(R u63 Z3268 63)⟩,⟨(R u79 Z657 79),Z1490,(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨(R u82 Z997 82),Z1752,Z2666,Z3835⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1222,(R u119 Z2003 119),(R Z3013 u114 114)⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),(R Z2191 u59 59),Z3333⟩,⟨(R u80 Z698 80),Z1519,Z2365,Z3654⟩,⟨(R (R Z1048 u17 17) u53 53),(R Z1794 u97 97),Z2768,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3916,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R u98 Z1838 98),Z2875⟩,⟨⟨(R u79 Z331 79),(R (R Z4074 u53 53) u117 117),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1265,(R Z2061 u112 112),(R Z3121 u123 123)⟩,⟨Z575,Z1424,(R u48 Z2236 48),Z3493⟩,⟨(R (R u80 Z829 80) u112 112),Z1551,(R u48 (R Z2461 u16 16) 48),Z3745⟩⟩,⟨⟨⟨Z139,Z3943,Z139,Z139⟩,Z1158,(R (R Z1903 u97 97) u117 117),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,(R u18 Z1303 18),Z2094,(R (R Z3224 u125 125) u128 128)⟩,⟨Z626,Z1444,Z2276,Z3572⟩,⟨Z960,(R Z1632 u16 16),(R u119 Z2633 119),Z3799⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,Z1198,(R u98 Z1948 98),Z2978⟩,⟨⟨Z471,(R (R Z4159 u53 53) u117 117),Z471,Z471⟩,(R Z1364 u59 59),(R u34 Z2132 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z663,(R (R Z1497 u95 95) u125 125),(R u48 Z2332 48),Z3615⟩,⟨(R u82 Z1007 82),Z1764,Z2681,Z3854⟩⟩,⟨⟨⟨Z249,Z4048,Z249,Z249⟩,Z1227,(R u48 Z2016 48),Z3071⟩,⟨Z541,Z1399,Z2198,Z3341⟩,⟨(R u80 Z713 80),Z1528,(R Z2377 u112 112),Z3684⟩,⟨(R (R Z1071 u81 81) u117 117),Z1799,Z2794,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3923,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z1850,(R Z2883 u55 55)⟩,⟨⟨(R u79 Z335 79),Z4078,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1274,Z2065,Z3194⟩,⟨(R Z590 u16 16),Z1428,Z2247,Z3517⟩,⟨(R u82 Z910 82),(R u63 Z1562 63),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3760⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,(R u119 Z1168 119),(R u34 Z1910 34),Z2948⟩,⟨⟨(R u1 Z424 1),Z4127,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1322 82),Z2106,(R Z3229 u128 128)⟩,⟨(R u79 Z645 79),Z1452,(R Z2302 u61 61),Z3579⟩,⟨(R Z965 u81 81),(R (R Z1654 u95 95) u128 128),Z2647,Z3817⟩⟩,⟨⟨⟨Z218,Z4030,Z218,Z218⟩,Z1202,Z1958,(R Z2991 u50 50)⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1369,(R u98 Z2151 98),Z3318⟩,⟨Z677,Z1502,(R u48 Z2342 48),Z3619⟩,⟨(R u82 Z1011 82),Z1777,Z2693,Z3863⟩⟩,⟨⟨⟨Z289,Z4054,Z289,Z289⟩,Z1233,(R u48 Z2025 48),Z3091⟩,⟨Z546,Z1404,(R (R Z2217 u111 111) u123 123),Z3397⟩,⟨(R u80 (R u79 Z755 79) 80),Z1534,(R u63 (R u48 Z2385 48) 63),Z3718⟩,⟨Z1076,(R u34 Z1810 34),(R (R Z2801 u114 114) u117 117),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,Z1867,(R u119 Z2889 119)⟩,⟨⟨(R u79 Z344 79),(R (R Z4109 u53 53) u117 117),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1285 u81 81),Z2074,(R Z3198 u61 61)⟩,⟨Z600,Z1433,Z2258,Z3536⟩,⟨Z926,(R Z1574 u15 15),(R (R Z2616 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨Z176,(R (R Z3956 u53 53) u117 117),Z176,Z176⟩,Z1182,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R Z2114 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z650,(R Z1472 u61 61),Z2320,Z3591⟩,⟨Z970,(R u98 Z1739 98),Z2655,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1213,(R Z1984 u55 55),Z2997⟩,⟨⟨Z515,Z4167,Z515,Z515⟩,(R Z1388 u95 95),(R u98 Z2158 98),Z3324⟩,⟨(R Z693 u16 16),Z1512,Z2354,Z3635⟩,⟨Z1025,Z1789,(R Z2697 u114 114),Z3874⟩⟩,⟨⟨⟨Z300,Z4061,Z300,Z300⟩,Z1239,Z2040,(R Z3096 u59 59)⟩,⟨(R u79 Z551 79),Z1411,(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨(R u80 (R u79 Z806 79) 80),Z1540,(R u63 Z2396 63),Z3724⟩,⟨(R u18 Z1083 18),(R u34 Z1815 34),(R u127 (R u119 Z2840 119) 127),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3913 u53 53) u117 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1103 82),(R u98 Z1829 98),(R u119 (R Z2855 u117 117) 119)⟩,⟨⟨Z319,Z4068,Z319,Z319⟩,(R Z1260 u17 17),Z2053,(R (R Z3118 u123 123) u128 128)⟩,⟨Z558,Z1418,(R u48 Z2230 48),Z3488⟩,⟨(R u80 Z815 80),Z1547,(R u48 (R Z2458 u16 16) 48),Z3738⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u55 55),Z1893,Z2920⟩,⟨⟨(R Z377 u16 16),Z4114,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1297 18),(R Z2089 u33 33),Z3221⟩,⟨Z618,Z1440,(R Z2272 u112 112),Z3546⟩,⟨Z949,(R Z1629 u16 16),(R u119 Z2626 119),Z3787⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4018,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1191,(R u98 Z1942 98),Z2968⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1342,(R u34 Z2125 34),(R u63 Z3269 63)⟩,⟨(R u79 Z658 79),(R Z1494 u95 95),Z2329,Z3606⟩,⟨(R u82 Z998 82),Z1754,(R Z2670 u50 50),Z3837⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4044,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1223,(R Z2006 u111 111),(R Z3015 u114 114)⟩,⟨Z528,Z1394,(R Z2193 u59 59),Z3335⟩,⟨(R u80 Z699 80),Z1520,Z2374,Z3661⟩,⟨Z1051,(R Z1795 u97 97),(R (R Z2776 u50 50) u53 53),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3917,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1113 82),(R u98 Z1839 98),Z2878⟩,⟨⟨Z332,Z4075,Z332,Z332⟩,Z1267,(R Z2062 u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨Z581,Z1425,(R u48 Z2240 48),Z3495⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1552,Z2488,Z3756⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u119 Z1159 119),(R (R Z1904 u97 97) u117 117),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z415 1),Z4121,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1306 18),Z2096,(R (R Z3225 u125 125) u128 128)⟩,⟨Z627,Z1445,(R Z2297 u61 61),Z3574⟩,⟨Z961,(R u80 Z1644 80),Z2636,Z3800⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1199,(R u98 Z1949 98),Z2984⟩,⟨⟨Z472,(R (R Z4160 u53 53) u117 117),Z472,Z472⟩,(R Z1365 u59 59),(R u34 Z2134 34),(R u63 Z3273 63)⟩,⟨Z664,(R (R Z1499 u95 95) u125 125),(R u48 Z2333 48),Z3616⟩,⟨(R u82 Z1008 82),Z1765,Z2682,Z3858⟩⟩,⟨⟨⟨Z261,Z4049,Z261,Z261⟩,Z1230,(R u48 Z2019 48),Z3085⟩,⟨(R u79 Z543 79),Z1400,Z2200,Z3357⟩,⟨Z722,Z1530,(R Z2378 u112 112),Z3686⟩,⟨(R (R Z1072 u81 81) u117 117),(R u34 Z1800 34),Z2795,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3924,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z1852,(R Z2884 u55 55)⟩,⟨⟨(R u79 Z340 79),Z4103,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1277,Z2067,Z3195⟩,⟨(R Z591 u16 16),Z1429,Z2252,Z3521⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z1566 63),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3761⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3950,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u119 Z1171 119),(R u34 Z1916 34),Z2958⟩,⟨⟨(R u65 Z437 65),(R (R Z4128 u53 53) u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),Z2109,(R u63 Z3235 63)⟩,⟨(R u79 Z646 79),(R Z1469 u61 61),Z2307,Z3582⟩,⟨(R Z966 u81 81),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3826⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4031,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1203,(R Z1979 u55 55),Z2992⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1370,(R u98 Z2152 98),Z3319⟩,⟨Z678,Z1503,(R u48 Z2343 48),Z3620⟩,⟨(R u82 Z1012 82),Z1779,(R Z2694 u114 114),Z3866⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4055,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1234,(R u48 Z2028 48),(R Z3092 u59 59)⟩,⟨Z547,Z1406,(R Z2218 u111 111),Z3399⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1535,(R u63 (R u48 Z2388 48) 63),Z3719⟩,⟨(R u18 Z1077 18),(R u34 Z1811 34),(R (R Z2802 u114 114) u117 117),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,(R (R Z1877 u33 33) u53 53),(R u119 Z2891 119)⟩,⟨⟨(R u79 Z346 79),Z4110,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1286 u81 81),Z2076,(R Z3199 u61 61)⟩,⟨(R u80 Z602 80),Z1436,Z2259,Z3539⟩,⟨Z935,Z1606,(R (R Z2619 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨Z184,Z3957,Z184,Z184⟩,Z1184,(R u34 Z1924 34),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R Z2115 u97 97),(R u63 Z3265 63)⟩,⟨Z652,Z1478,(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨(R u18 Z981 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3831⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4035,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,(R u119 Z1987 119),Z2998⟩,⟨Z516,(R (R Z1389 u95 95) u123 123),(R u98 Z2160 98),Z3325⟩,⟨(R Z694 u16 16),Z1513,Z2361,Z3639⟩,⟨Z1037,Z1790,(R Z2699 u114 114),Z3875⟩⟩,⟨⟨⟨Z304,Z4062,Z304,Z304⟩,Z1242,Z2041,Z3111⟩,⟨Z554,Z1412,Z2223,Z3439⟩,⟨(R u80 (R u79 Z808 79) 80),Z1541,(R u63 Z2399 63),Z3726⟩,⟨(R u18 Z1087 18),Z1824,(R u127 (R u119 Z2841 119) 127),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3914,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),(R u98 Z1836 98),Z2859⟩,⟨⟨(R u79 Z328 79),Z4069,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1262,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨Z562,Z1421,Z2233,Z3489⟩,⟨(R u80 Z817 80),Z1549,(R u48 (R Z2459 u16 16) 48),Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1155 u55 55),(R (R Z1899 u97 97) u117 117),Z2922⟩,⟨⟨(R Z378 u16 16),Z4118,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1299 18),Z2091,Z3222⟩,⟨Z624,Z1441,(R Z2274 u112 112),Z3553⟩,⟨Z951,(R Z1630 u16 16),(R u119 Z2627 119),Z3789⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4019,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,(R u98 Z1943 98),Z2969⟩,⟨⟨Z455,Z4157,Z455,Z455⟩,Z1343,(R u34 Z2128 34),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u79 Z659 79),(R (R Z1495 u95 95) u125 125),(R u48 Z2330 48),Z3613⟩,⟨(R u82 Z999 82),Z1756,(R Z2671 u50 50),Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4045 u53 53) u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,Z2011,(R Z3016 u114 114)⟩,⟨Z532,Z1395,(R Z2195 u59 59),Z3337⟩,⟨(R u80 Z701 80),Z1525,Z2375,Z3670⟩,⟨Z1057,(R Z1796 u97 97),(R (R Z2778 u50 50) u53 53),Z3882⟩⟩⟩,⟨⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R u82 Z1114 82),(R u98 Z1840 98),(R Z2880 u55 55)⟩,⟨⟨Z333,Z4076,Z333,Z333⟩,Z1268,(R Z2063 u112 112),(R Z3123 u128 128)⟩,⟨(R Z587 u16 16),Z1426,(R u48 Z2241 48),Z3496⟩,⟨(R u82 Z906 82),(R u63 Z1557 63),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3758⟩⟩,⟨⟨⟨Z146,Z3945,Z146,Z146⟩,(R u119 Z1162 119),Z1905,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4122,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),Z2102,(R (R Z3226 u125 125) u128 128)⟩,⟨Z628,Z1446,(R Z2299 u61 61),Z3575⟩,⟨Z963,(R u80 Z1646 80),(R u119 Z2639 119),Z3813⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4028,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1200,(R u98 Z1950 98),(R Z2989 u50 50)⟩,⟨⟨(R Z483 u2 2),(R (R Z4161 u53 53) u117 117),(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1366 u59 59),(R u98 Z2145 98),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z669,Z1500,Z2339,Z3617⟩,⟨(R u82 Z1009 82),Z1766,Z2690,Z3860⟩⟩,⟨⟨⟨Z276,Z4050,Z276,Z276⟩,Z1231,(R u48 Z2020 48),Z3086⟩,⟨(R u79 Z544 79),Z1401,Z2205,Z3361⟩,⟨(R u80 (R u79 Z751 79) 80),Z1532,(R Z2379 u112 112),Z3704⟩,⟨(R (R Z1074 u81 81) u117 117),(R u34 Z1801 34),Z2799,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3925,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1126,Z1854,(R u119 Z2886 119)⟩,⟨⟨(R u79 Z341 79),Z4104,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1280,Z2070,Z3196⟩,⟨(R u80 Z597 80),Z1430,Z2253,Z3524⟩,⟨Z917,(R u63 Z1568 63),Z2594,Z3762⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,(R u119 Z1174 119),(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),(R Z2111 u97 97),(R u63 Z3236 63)⟩,⟨(R u79 Z647 79),(R Z1470 u61 61),Z2309,Z3587⟩,⟨(R Z967 u81 81),(R u98 Z1735 98),Z2653,Z3828⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1210,(R Z1982 u55 55),Z2994⟩,⟨⟨(R Z511 u66 66),Z4165,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1375,(R u98 Z2154 98),Z3320⟩,⟨Z690,Z1504,(R u48 Z2344 48),Z3632⟩,⟨Z1021,Z1780,(R Z2695 u114 114),Z3868⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4059,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1235,(R u48 Z2029 48),(R Z3093 u59 59)⟩,⟨Z548,Z1407,(R (R Z2219 u111 111) u123 123),Z3417⟩,⟨(R u80 (R u79 Z804 79) 80),Z1536,(R u63 (R u48 Z2390 48) 63),Z3721⟩,⟨(R u18 Z1081 18),(R u34 Z1813 34),(R (R Z2804 u114 114) u117 117),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1146,Z1880,(R u119 Z2892 119)⟩,⟨⟨Z349,Z4111,Z349,Z349⟩,Z1288,Z2077,(R Z3200 u61 61)⟩,⟨(R u80 Z610 80),Z1437,Z2265,Z3540⟩,⟨Z937,Z1607,(R (R Z2620 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,Z1186,(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),(R (R Z4153 u53 53) u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R Z2116 u97 97),(R u63 Z3266 63)⟩,⟨Z654,Z1479,(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨(R u18 Z983 18),Z1746,Z2664,Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1216,Z1988,Z3003⟩,⟨Z520,(R (R Z1390 u95 95) u123 123),(R u98 Z2163 98),Z3327⟩,⟨(R Z695 u16 16),Z1515,Z2363,Z3641⟩,⟨(R (R Z1045 u17 17) u53 53),Z1792,Z2753,Z3878⟩⟩,⟨⟨⟨Z307,Z4063,Z307,Z307⟩,Z1247,Z2043,Z3112⟩,⟨(R u79 Z555 79),Z1413,(R u48 Z2224 48),Z3445⟩,⟨(R u80 (R u79 Z809 79) 80),Z1542,(R u48 Z2446 48),Z3733⟩,⟨(R u18 Z1088 18),(R u98 Z1826 98),(R u127 (R u119 Z2849 119) 127),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),(R u98 Z1837 98),Z2872⟩,⟨⟨Z330,Z4073,Z330,Z330⟩,Z1264,(R Z2059 u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨Z565,Z1423,(R u48 Z2235 48),Z3491⟩,⟨(R u80 Z820 80),Z1550,(R u48 (R Z2460 u16 16) 48),Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,(R (R Z1901 u97 97) u117 117),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z402,(R (R Z4119 u53 53) u117 117),Z402,Z402⟩,(R u18 Z1302 18),Z2093,Z3223⟩,⟨Z625,Z1443,(R Z2275 u112 112),Z3559⟩,⟨Z952,(R Z1631 u16 16),(R u119 Z2632 119),Z3794⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4022,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1197,(R u98 Z1944 98),Z2977⟩,⟨⟨Z460,(R (R Z4158 u53 53) u117 117),Z460,Z460⟩,(R Z1363 u59 59),(R u34 Z2131 34),(R u63 Z3271 63)⟩,⟨(R u79 Z660 79),(R (R Z1496 u95 95) u125 125),(R u48 Z2331 48),Z3614⟩,⟨(R u82 Z1000 82),Z1763,Z2678,Z3849⟩⟩,⟨⟨⟨Z244,Z4046,Z244,Z244⟩,Z1226,(R u48 Z2013 48),(R Z3017 u114 114)⟩,⟨(R u79 Z539 79),Z1397,(R Z2196 u59 59),Z3339⟩,⟨(R u80 Z710 80),Z1527,(R Z2376 u112 112),Z3680⟩,⟨Z1063,(R Z1798 u97 97),Z2793,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3922,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1115 82),(R u98 Z1841 98),(R Z2881 u55 55)⟩,⟨⟨(R u79 Z334 79),Z4077,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1273,Z2064,Z3177⟩,⟨(R Z588 u16 16),Z1427,(R u48 Z2242 48),Z3498⟩,⟨(R u82 Z907 82),(R u63 Z1560 63),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3759⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,Z1167,(R u34 Z1906 34),Z2947⟩,⟨⟨(R u1 Z421 1),Z4123,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),Z2103,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z639 u15 15),Z1447,(R Z2300 u61 61),Z3578⟩,⟨(R Z964 u81 81),(R u80 Z1649 80),(R Z2644 u123 123),Z3816⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4029 u53 53) u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1201,Z1955,(R Z2990 u50 50)⟩,⟨⟨(R Z507 u66 66),Z4162,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1367 u59 59),(R u98 Z2148 98),Z3317⟩,⟨Z671,Z1501,(R u48 Z2341 48),Z3618⟩,⟨(R u82 Z1010 82),(R Z1769 u33 33),Z2691,Z3861⟩⟩,⟨⟨⟨Z281,Z4053,Z281,Z281⟩,Z1232,Z2021,Z3087⟩,⟨(R u79 Z545 79),Z1402,Z2211,Z3392⟩,⟨(R u80 (R u79 Z752 79) 80),Z1533,(R Z2381 u112 112),Z3716⟩,⟨(R (R Z1075 u81 81) u117 117),(R u34 Z1802 34),(R (R Z2800 u114 114) u117 117),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,Z1856,(R u119 Z2888 119)⟩,⟨⟨(R u79 Z343 79),Z4108,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1282 u81 81),Z2071,Z3197⟩,⟨(R u80 Z598 80),Z1432,Z2257,Z3525⟩,⟨Z922,(R u63 Z1571 63),Z2610,Z3763⟩⟩,⟨⟨⟨Z175,Z3955,Z175,Z175⟩,(R Z1176 u95 95),(R u34 Z1918 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1328 82),(R Z2112 u97 97),(R u63 Z3246 63)⟩,⟨(R u79 Z648 79),(R Z1471 u61 61),Z2311,Z3589⟩,⟨(R Z969 u81 81),(R u98 Z1736 98),Z2654,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4033,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1211,(R Z1983 u55 55),Z2995⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,Z1381,(R u98 Z2157 98),Z3321⟩,⟨(R Z692 u16 16),Z1510,(R u48 Z2345 48),Z3633⟩,⟨Z1023,Z1781,(R Z2696 u114 114),Z3873⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4060 u53 53) u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1236,(R u48 Z2031 48),(R Z3094 u59 59)⟩,⟨(R u79 Z550 79),Z1410,(R (R Z2221 u111 111) u123 123),Z3434⟩,⟨(R u80 (R u79 Z805 79) 80),Z1539,(R u63 Z2394 63),Z3722⟩,⟨(R u18 Z1082 18),(R u34 Z1814 34),(R u127 (R u119 Z2837 119) 127),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z3935 u53 53) u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1151 u55 55),Z1882,(R Z2911 u128 128)⟩,⟨⟨Z353,Z4112,Z353,Z353⟩,(R u18 Z1290 18),Z2080,(R Z3201 u61 61)⟩,⟨Z611,Z1438,Z2269,Z3542⟩,⟨(R Z941 u17 17),Z1617,(R u119 Z2621 119),Z3774⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3960,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1187,(R u98 Z1936 98),Z2965⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,(R u34 Z2119 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u79 Z656 79),Z1481,(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R u18 Z985 18),Z1751,Z2665,Z3833⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4039,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1217,Z1997,Z3004⟩,⟨Z521,(R (R Z1392 u95 95) u123 123),Z2170,Z3328⟩,⟨(R Z697 u16 16),Z1516,Z2364,Z3642⟩,⟨(R (R Z1046 u17 17) u53 53),(R Z1793 u97 97),Z2767,Z3879⟩⟩,⟨⟨⟨Z310,Z4064,Z310,Z310⟩,Z1248,Z2044,Z3113⟩,⟨(R u79 Z556 79),Z1414,(R u48 Z2228 48),Z3456⟩,⟨(R u80 (R u79 Z811 79) 80),Z1545,(R u48 Z2456 48),Z3735⟩,⟨(R u18 Z1089 18),(R u98 Z1827 98),(R u127 (R u119 Z2850 119) 127),Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
