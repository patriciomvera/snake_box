import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 876619) (lf 3473779) (lf 141838208024582)) (node (lf 12282159251) (lf 8389369885) (lf 12282159251) (lf 12282159251)) (node (lf 58827831861259) (lf 132506990739632) (lf 58827831861259) (lf 58827831861259)) (node (lf 16711622809) (lf 3350935) (lf 16711622809) (lf 16711622809))) (node (node (lf 1122313) (lf 1504262754050588686) (lf 3441023) (lf 1122313)) (node (lf 3959644171) (lf 127558852821190) (lf 3959644171) (lf 3959644171)) (node (lf 11409866894) (lf 13724918087124272185396) (lf 11409866894) (lf 11409866894)) (node (lf 68723839311931) (lf 3506487) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1140973575) (lf 7852466261) (lf 1917034) (lf 1140973575)) (node (lf 87971266216078) (lf 13355938164705535475786) (lf 87971266216078) (lf 87971266216078)) (node (lf 133602945163411) (lf 13872528070709319761976) (lf 133602945163411) (lf 133602945163411)) (node (lf 4228341815) (lf 3408207) (lf 4228341815) (lf 4228341815))) (node (node (lf 12013707411) (lf 5973385241) (lf 12013707411) (lf 12013707411)) (node (lf 12282290311) (lf 138554371817676) (lf 12282290311) (lf 12282290311)) (node (lf 100617327796375) (lf 139104060407996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630279) (lf 3514795) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1105927) (lf 1679437) (lf 3252619) (lf 1105927)) (node (lf 48932092846103) (lf 63229100089443) (lf 48932092846103) (lf 48932092846103)) (node (lf 15771984011) (lf 1666395641519816786) (lf 15771984011) (lf 15771984011)) (node (lf 11584834534455804051482) (lf 3547567) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 1812062219) (lf 7583965201) (lf 1179664) (lf 1812062219)) (node (lf 102814874558603) (lf 127008761233574) (lf 102814874558603) (lf 102814874558603)) (node (lf 1581233) (lf 136905641320661) (lf 1581233) (lf 1581233)) (node (lf 68723570810909) (lf 3473723) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 44532435656719) (lf 14832836821) (lf 2064508) (lf 44532435656719)) (node (lf 10805813401) (lf 130307900334251) (lf 10805813401) (lf 10805813401)) (node (lf 133053122240658) (lf 136905574121656) (lf 133053122240658) (lf 133053122240658)) (node (lf 96718788228421268288176160) (lf 3359063) (lf 96718788228421268288176160) (lf 96718788228421268288176160))) (node (node (lf 14161436819) (lf 12691900403601361141784) (lf 14161436819) (lf 14161436819)) (node (lf 1515687) (lf 925807) (lf 1515687) (lf 1515687)) (node (lf 100617260679318) (lf 210015311740990) (lf 100617260679318) (lf 100617260679318)) (node (lf 6912794631) (lf 3424615) (lf 6912794631) (lf 6912794631)))) (node (node (node (lf 11208302727) (lf 14027432139) (lf 3187075) (lf 11208302727)) (node (lf 7969822190145161576596) (lf 15705358563) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094042157) (lf 134706483716275) (lf 4094042157) (lf 4094042157)) (node (lf 102816351084699) (lf 3178789) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11476787339) (lf 114912656949392) (lf 105565330604086) (lf 11476787339)) (node (lf 6936696433977169445004) (lf 136905372803303) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16174817457) (lf 138554908754132) (lf 16174817457) (lf 16174817457)) (node (lf 139100906021021) (lf 3375425) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7674638256168252850312) (lf 5973368855) (lf 138554169589866) (lf 7674638256168252850312)) (node (lf 12953329809) (lf 1941613) (lf 12953329809) (lf 12953329809)) (node (lf 7852204085) (lf 2072701) (lf 7852204085) (lf 7852204085)) (node (lf 106115490054304) (lf 3490135) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 30238247673863) (lf 119311240331416) (lf 30238247673863) (lf 30238247673863)) (node (lf 1450121) (lf 1974385) (lf 1450121) (lf 1450121)) (node (lf 66524816023607) (lf 8658034801) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047159881) (lf 3457387) (lf 7047159881) (lf 7047159881)))) (node (node (node (lf 11208417415) (lf 14027432077) (lf 3473789) (lf 11208417415)) (node (lf 32437539397651) (lf 13208364209916567371846) (lf 32437539397651) (lf 32437539397651)) (node (lf 96768433111182) (lf 133605831098546) (lf 96768433111182) (lf 96768433111182)) (node (lf 102816283967642) (lf 3277107) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 85771571798154) (lf 7718199315) (lf 1523770) (lf 85771571798154)) (node (lf 1319063) (lf 16712081641) (lf 1319063) (lf 1319063)) (node (lf 63225878470707) (lf 66528306077785) (lf 63225878470707) (lf 63225878470707)) (node (lf 138551150198940) (lf 3227973) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 3422773267) (lf 188022394503190) (lf 3422773267) (lf 3422773267)) (node (lf 1499303) (lf 132507057873101) (lf 1499303) (lf 1499303)) (node (lf 11437260579666835947558) (lf 14020102025498287898684) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1679561) (lf 3440987) (lf 1679561) (lf 1679561))) (node (node (lf 3691175943) (lf 190221686292554) (lf 3691175943) (lf 3691175943)) (node (lf 1908873) (lf 111225898279995991998988336) (lf 1908873) (lf 1908873)) (node (lf 12416639129) (lf 3187075) (lf 12416639129) (lf 12416639129)) (node (lf 14564335817) (lf 3457393) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1138823) (lf 614411) (lf 3539315) (lf 1138823)) (node (lf 12282159239) (lf 138553297895580) (lf 12282159239) (lf 12282159239)) (node (lf 1342104577746755594) (lf 132506990543024) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1531963) (lf 3449251) (lf 1531963) (lf 1531963))) (node (node (lf 13745036271623) (lf 1504262754050555918) (lf 3473791) (lf 13745036271623)) (node (lf 10537361555) (lf 127558852821158) (lf 10537361555) (lf 10537361555)) (node (lf 1450033) (lf 13724936101522781667380) (lf 1450033) (lf 1450033)) (node (lf 68723839311925) (lf 3522871) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1187983) (lf 7852499029) (lf 1966192) (lf 1187983)) (node (lf 1318945) (lf 13355938164705535475754) (lf 1318945) (lf 1318945)) (node (lf 133603213598867) (lf 136905641238745) (lf 133603213598867) (lf 133603213598867)) (node (lf 1581121) (lf 3457359) (lf 1581121) (lf 1581121))) (node (node (lf 12013723795) (lf 8120901705) (lf 12013723795) (lf 12013723795)) (node (lf 15503646887) (lf 138554573168844) (lf 15503646887) (lf 15503646887)) (node (lf 101167352135846) (lf 1056879) (lf 101167352135846) (lf 101167352135846)) (node (lf 843847) (lf 3309923) (lf 843847) (lf 843847)))) (node (node (node (lf 4764917767) (lf 6241755211) (lf 3375481) (lf 4764917767)) (node (lf 84626873552489231146975240) (lf 194620672491619) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 129205167022219) (lf 1666395641519816754) (lf 129205167022219) (lf 129205167022219)) (node (lf 11584834534455803985946) (lf 3383707) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 2885804043) (lf 62127843418129) (lf 1245208) (lf 2885804043)) (node (lf 12550627475) (lf 1908841) (lf 12550627475) (lf 12550627475)) (node (lf 1450129) (lf 139104933028053) (lf 1450129) (lf 1450129)) (node (lf 68723570745373) (lf 3506491) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 44533509398543) (lf 16443449557) (lf 131956831289446) (lf 44533509398543)) (node (lf 12953329821) (lf 129758144512202) (lf 12953329821) (lf 12953329821)) (node (lf 133053390676114) (lf 136905573990584) (lf 133053390676114) (lf 133053390676114)) (node (lf 96718788228421268019740704) (lf 3408215) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 86321931657363) (lf 136903762026649) (lf 86321931657363) (lf 86321931657363)) (node (lf 1368201) (lf 7449960551) (lf 1368201) (lf 1368201)) (node (lf 1515577) (lf 8658067577) (lf 1515577) (lf 1515577)) (node (lf 15436677319) (lf 3457383) (lf 15436677319) (lf 15436677319)))) (node (node (node (lf 10134610055) (lf 15906480331) (lf 3375485) (lf 10134610055)) (node (lf 7969822190145161576584) (lf 16242229475) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879669927) (lf 134156727894226) (lf 11879669927) (lf 11879669927)) (node (lf 103366643826858) (lf 3309861) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 13624270987) (lf 1728595) (lf 1490998) (lf 13624270987)) (node (lf 8117288054694580748428) (lf 132506789404873) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16174686353) (lf 138555110105300) (lf 16174686353) (lf 16174686353)) (node (lf 139101174472861) (lf 3522881) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 1204243) (lf 5973270551) (lf 138554572243056) (lf 1204243)) (node (lf 19596214316) (lf 68727060930667) (lf 19596214316) (lf 19596214316)) (node (lf 7852236853) (lf 14020102025498824900700) (lf 7852236853) (lf 7852236853)) (node (lf 106115489988768) (lf 3539287) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1677910023) (lf 136354006204568) (lf 1677910023) (lf 1677910023)) (node (lf 1908913) (lf 62129722499121) (lf 1908913) (lf 1908913)) (node (lf 66524279136281) (lf 8658034753) (lf 66524279136281) (lf 66524279136281)) (node (lf 14027399367) (lf 3539307) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355901063) (lf 14832738445) (lf 3359103) (lf 13355901063)) (node (lf 1946378251) (lf 13208364209916567371814) (lf 1946378251) (lf 1946378251)) (node (lf 11812552870) (lf 2007157) (lf 11812552870) (lf 11812552870)) (node (lf 1548349) (lf 3359031) (lf 1548349) (lf 1548349))) (node (node (lf 112159850864778) (lf 14228807826) (lf 1572928) (lf 112159850864778)) (node (lf 1319055) (lf 16712016073) (lf 1319055) (lf 1319055)) (node (lf 11289668611578937106450) (lf 70926621024313) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 138551351550108) (lf 3293509) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 5570256915) (lf 188021991850006) (lf 5570256915) (lf 5570256915)) (node (lf 1368199) (lf 139104127639757) (lf 1368199) (lf 1368199)) (node (lf 11437260579666835947542) (lf 139104664527037) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1745097) (lf 3473755) (lf 1745097) (lf 1745097))) (node (node (lf 10268893331) (lf 190221686292506) (lf 10268893331) (lf 10268893331)) (node (lf 1044936280432230536) (lf 111225898279995991730552880) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16711622839) (lf 3260675) (lf 16711622839) (lf 16711622839)) (node (lf 15638077641) (lf 3482023) (lf 15638077641) (lf 15638077641))))) (node (node (node (node (lf 1204363) (lf 7181262859) (lf 3178869) (lf 1204363)) (node (lf 819738705199775878) (lf 138553297830044) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550758539) (lf 132506722107568) (lf 12550758539) (lf 12550758539)) (node (lf 32439015923739) (lf 3482023) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 10268778631) (lf 1504262753647902734) (lf 3506559) (lf 10268778631)) (node (lf 12550643867) (lf 1044962122311188646) (lf 12550643867) (lf 12550643867)) (node (lf 62126769446957) (lf 13724936103172250435636) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723839311917) (lf 3391803) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1171595) (lf 14564368595) (lf 1982578) (lf 1171595)) (node (lf 35736342732817) (lf 13355938164705535279146) (lf 35736342732817) (lf 35736342732817)) (node (lf 102266796662930) (lf 136905641107641) (lf 102266796662930) (lf 102266796662930)) (node (lf 96718788228421268288241712) (lf 3490127) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 14161207443) (lf 5973286937) (lf 14161207443) (lf 14161207443)) (node (lf 15503515783) (lf 7584211051) (lf 15503515783) (lf 15503515783)) (node (lf 101167352135830) (lf 1056831) (lf 101167352135830) (lf 101167352135830)) (node (lf 581639) (lf 3342691) (lf 581639) (lf 581639)))) (node (node (node (lf 79187223900077411688054791) (lf 6241787981) (lf 3424633) (lf 79187223900077411688054791)) (node (lf 6789122479188201341064) (lf 194621209395299) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128655344099466) (lf 1666395641519685682) (lf 128655344099466) (lf 128655344099466)) (node (lf 11584834533905444192282) (lf 3424519) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 2885902347) (lf 12396716465226405969936) (lf 1277980) (lf 2885902347)) (node (lf 12550627467) (lf 66528037642343) (lf 12550627467) (lf 12550627467)) (node (lf 1974449) (lf 138555110105330) (lf 1974449) (lf 1974449)) (node (lf 106115557187741) (lf 3522875) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 6493974569610265067656) (lf 16443482325) (lf 133056342933606) (lf 6493974569610265067656)) (node (lf 10805780625) (lf 129758144512170) (lf 10805780625) (lf 10805780625)) (node (lf 4094074931) (lf 136904768684216) (lf 4094074931) (lf 4094074931)) (node (lf 106115557105825) (lf 3424599) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 1237015) (lf 136903761928345) (lf 1237015) (lf 1237015)) (node (lf 1908903) (lf 909419) (lf 1908903) (lf 1908903)) (node (lf 31339772813337) (lf 8658067569) (lf 31339772813337) (lf 31339772813337)) (node (lf 13423403142) (lf 3506535) (lf 13423403142) (lf 13423403142)))) (node (node (node (lf 11208351879) (lf 13758980237) (lf 3391869) (lf 11208351879)) (node (lf 7969822190145161560200) (lf 16242262243) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11879669903) (lf 134156727894194) (lf 11879669903) (lf 11879669903)) (node (lf 103366643826842) (lf 3326245) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 11476885643) (lf 696403) (lf 138550679928886) (lf 11476885643)) (node (lf 8117414157133615939732) (lf 16175145191) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16174817457) (lf 2039929) (lf 16174817457) (lf 16174817457)) (node (lf 105565801365660) (lf 3547567) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 3422740499) (lf 188022394601542) (lf 3422740499) (lf 3422740499)) (node (lf 1368103) (lf 62129722712109) (lf 1368103) (lf 1368103)) (node (lf 1499191) (lf 14020102025498824900668) (lf 1499191) (lf 1499191)) (node (lf 106115221553312) (lf 3178841) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 3691192343) (lf 136354006106264) (lf 3691192343) (lf 3691192343)) (node (lf 1515657) (lf 111225898279995991999184976) (lf 1515657) (lf 1515657)) (node (lf 66524816023577) (lf 8657969217) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270279) (lf 3285391) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 13356032135) (lf 7449698375) (lf 3383707) (lf 13356032135)) (node (lf 3959660571) (lf 13208364209916567142438) (lf 3959660571) (lf 3959660571)) (node (lf 11812552846) (lf 68727597867123) (lf 11812552846) (lf 11812552846)) (node (lf 35738222026797) (lf 3408183) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 112160656171146) (lf 7852433491) (lf 138551351017536) (lf 112160656171146)) (node (lf 1269903) (lf 1925227) (lf 1269903) (lf 1269903)) (node (lf 102816619585683) (lf 13872528070710125199416) (lf 102816619585683) (lf 102816619585683)) (node (lf 4362592315) (lf 3342661) (lf 4362592315) (lf 4362592315))) (node (node (lf 10134659219) (lf 1777753) (lf 10134659219) (lf 10134659219)) (node (lf 1892519) (lf 139104396091597) (lf 1892519) (lf 1892519)) (node (lf 11437260579666835849238) (lf 139104597410012) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1745101) (lf 3490139) (lf 1745101) (lf 1745101))) (node (node (lf 10268893319) (lf 190221686226970) (lf 10268893319) (lf 10268893319)) (node (lf 1400875) (lf 132507057856721) (lf 1400875) (lf 1400875)) (node (lf 12953526425) (lf 3293443) (lf 12953526425) (lf 12953526425)) (node (lf 15638143177) (lf 3391859) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 9799024774) (lf 13691871370) (lf 3342709) (lf 9799024774)) (node (lf 1253401) (lf 1859683) (lf 1253401) (lf 1253401)) (node (lf 15772115115) (lf 1990771) (lf 15772115115) (lf 15772115115)) (node (lf 11584834534455804051498) (lf 3514795) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 10268844169) (lf 1712209) (lf 3539327) (lf 10268844169)) (node (lf 102814874558611) (lf 127558852591782) (lf 102814874558611) (lf 102814874558611)) (node (lf 62126769446929) (lf 139104933028083) (lf 62126769446929) (lf 62126769446929)) (node (lf 68723839311901) (lf 3440955) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1171591) (lf 16443416787) (lf 2031736) (lf 1171591)) (node (lf 35736342700049) (lf 13355938164155175485482) (lf 35736342700049) (lf 35736342700049)) (node (lf 133053390700723) (lf 136905574121688) (lf 133053390700723) (lf 133053390700723)) (node (lf 96718788228421268288241696) (lf 3244369) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 12013756563) (lf 8120901657) (lf 12013756563) (lf 12013756563)) (node (lf 1450151) (lf 7584211047) (lf 1450151) (lf 1450151)) (node (lf 101167352037526) (lf 909375) (lf 101167352037526) (lf 101167352037526)) (node (lf 6912794631) (lf 3359079) (lf 6912794631) (lf 6912794631)))) (node (node (node (lf 9597689991) (lf 7315529805) (lf 3449251) (lf 9597689991)) (node (lf 7969714099905612644488) (lf 133606435250403) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7315234859) (lf 1666395090623021106) (lf 7315234859) (lf 7315234859)) (node (lf 103916399583387) (lf 3473689) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 10403045515) (lf 132505178546321) (lf 102266795671606) (lf 10403045515)) (node (lf 33537051025429) (lf 66528037642313) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953460881) (lf 136355885498580) (lf 12953460881) (lf 12953460881)) (node (lf 139101174472891) (lf 3350935) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 7674566190327676371080) (lf 5973368903) (lf 131957099724906) (lf 7674566190327676371080)) (node (lf 12953329817) (lf 129207784521898) (lf 12953329817) (lf 12953329817)) (node (lf 7852171315) (lf 1121530463204868280) (lf 7852171315) (lf 7852171315)) (node (lf 106115490054320) (lf 3473751) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1677910035) (lf 136354006204616) (lf 1677910035) (lf 1677910035)) (node (lf 1515697) (lf 909415) (lf 1515697) (lf 1515697)) (node (lf 35737953558553) (lf 8658067521) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973352521) (lf 3391851) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 13355835527) (lf 15906513101) (lf 3416479) (lf 13355835527)) (node (lf 1269787) (lf 1892455) (lf 1269787) (lf 1269787)) (node (lf 11476983951) (lf 134156727763122) (lf 11476983951) (lf 11476983951)) (node (lf 103366643761306) (lf 3309867) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624500363) (lf 942163) (lf 105565599039546) (lf 13624500363)) (node (lf 10805797007) (lf 16712016103) (lf 10805797007) (lf 10805797007)) (node (lf 1466419) (lf 70926621122617) (lf 1466419) (lf 1466419)) (node (lf 138551351550138) (lf 3178821) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 5570224147) (lf 188022394601494) (lf 5570224147) (lf 5570224147)) (node (lf 56628540137479) (lf 139104396091627) (lf 56628540137479) (lf 56628540137479)) (node (lf 31339772698647) (lf 14020102025498824769596) (lf 31339772698647) (lf 31339772698647)) (node (lf 178126521466952) (lf 3391835) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 3691175955) (lf 5570650139) (lf 3691175955) (lf 3691175955)) (node (lf 1908921) (lf 111225898279995991999184944) (lf 1908921) (lf 1908921)) (node (lf 12953526455) (lf 3162371) (lf 12953526455) (lf 12953526455)) (node (lf 15638012103) (lf 3375473) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 7305658333200028598407) (lf 1504262754050588742) (lf 3408255) (lf 7305658333200028598407)) (node (lf 3959644179) (lf 13208364209366475784230) (lf 3959644179) (lf 3959644179)) (node (lf 11812520078) (lf 68727597867093) (lf 11812520078) (lf 11812520078)) (node (lf 35738222026781) (lf 3424567) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1171471) (lf 6241853525) (lf 1884262) (lf 1171471)) (node (lf 1237135) (lf 59930565173291) (lf 1237135) (lf 1237135)) (node (lf 133603213631667) (lf 13872528070710125068344) (lf 133603213631667) (lf 133603213631667)) (node (lf 4362592311) (lf 3359055) (lf 4362592311) (lf 4362592311))) (node (node (lf 10403094675) (lf 8120901717) (lf 10403094675) (lf 10403094675)) (node (lf 15503646887) (lf 131957302051020) (lf 15503646887) (lf 15503646887)) (node (lf 11437260579116744491030) (lf 139104597409980) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14228750536) (lf 3318163) (lf 14228750536) (lf 14228750536))) (node (node (lf 12282175639) (lf 190221015138330) (lf 12282175639) (lf 12282175639)) (node (lf 58827831877675) (lf 132506990739664) (lf 58827831877675) (lf 58827831877675)) (node (lf 16711688377) (lf 3326211) (lf 16711688377) (lf 16711688377)) (node (lf 630859) (lf 3424627) (lf 630859) (lf 630859))))))
set_option maxRecDepth 65536 in
private def p2076594 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115621f82ad088d 0xeca22bc41d0761 0x103c20643b38712 0x116614782a0881b) (w 0x116e1c5841b06d1 0x106a22ec41d0815 0xe141f5445f883a 0x1186074816487d7)) (q (w 0xda422fc45f0815 0xe6e22e839a88c7 0x106c22ec41d07ed 0x119e083812088cb) (w 0x109a234c42506d1 0x10ba235c3690712 0x1a236c1bd037e 0x6840e2446f8286))) (q (q (w 0xf9e22e83e688e3 0xa8a17fc2d705fd 0xe2c209445d81c6 0x11ce1fd83c28717) (w 0xe7a1e2c3e10789 0xe1c1d543838706 0xe9620b83a4873f 0x11221cfc39f07b9)) (q (w 0x10841b4447586de 0x11ae23583a28843 0xf321c3c3870741 0x10741e443a1881e) (w 0x38c0b443c98816 0x102e20b8414879b 0x111a20ec0f30691 0x11de219843b02e2)))) (q (q (q (w 0xe0606983810729 0xd321cac3270695 0x414003447981da 0x2b4055800688f7) (w 0x11fe083811a88fb 0x120621d81bf0865 0xe72241c131039d 0x57c0c48485874a)) (q (w 0x121e193831482bf 0xf5a1c5c38b077d 0xc9c1a343bf882e 0x12261b5844687af) (w 0x111a245c371088d 0xa9a246c43b06e6 0xd32247c0dd056a 0x38c090449181e6))) (q (q (w 0x72422b841a8927 0xa2422041c986d2 0x115e094811e8837 0xf84212449581b2) (w 0x122e2458442884b 0xc1224bc13d02c9 0xfe224cc1f903fa 0xa042244385870a)) (q (w 0x103c1ff4281885a 0xc0410b82e087f3 0x126e07b83ff860a 0xe44208c41106ed) (w 0xff224ec0d30002 0x3c404643fd882e 0xde41bb8000893f 0x20c040800686ef))))) (q (q (q (q (w 0x5741cd834086f3 0x74606581d08737 0xd5a1c4c3890759 0x33c2154357863a) (w 0x55423b8173075b 0xcc1674155888e 0x49c22140338062 0x128e083811c8943)) (q (w 0xfc2242c48502b1 0x39c08e43f187f6 0x129e09c8188894b 0xd821f7c41707dd) (w 0x3540ae4361849a 0x12ae16983588953 0xd1a1f4c40f07d1 0x4dc0cc44ad8662))) (q (q (w 0xd1c07b834a895f 0x12ce08481208963 0xeda25ac3f10589 0xede0eb80010822) (w 0xd72208c13f02d1 0x7d40f644b78496 0xa0c0ee82848973 0xa1609f83188507)) (q (w 0x117e1b4845f067d 0x9e425dc3bf083d 0x80c1db44bd86d2 0x7cc15341ff83fe) (w 0x4d418044bf83f6 0x130e15883048983 0x482262c0ef0699 0x11ac0ad44a5894a)))) (q (q (q (w 0x131e06680c088d7 0xda21c3c38707a1 0xf0c1fd84238846 0xf421fdc2250787) (w 0x964212c369084a 0xda2264c1e305de 0x105c20f44cb883e 0xd4c20ac369082a)) (q (w 0xef61de81d6882f 0xf421a3c2fd068d 0xe2421343d187c2 0x13361b4818d083f) (w 0x59a1d1c3b50745 0xd321dac01d0036 0x11941b444cf82f6 0x1346156829888cb))) (q (q (w 0xd32269c0ef02cd 0xadc15184d581d2 0xee61dc81d689af 0xa84151801d03d9) (w 0x75e1dd81d6803b 0xda21ddc3e107b9 0xdc10343dd883e 0x62201bc2cd0596)) (q (w 0x66c0e743dd87ba 0xda425d827a87c3 0x2940d68194883f 0x13660f1821e8977) (w 0x11c2259c0450965 0x7040af4471837a 0xdf61be800082bf 0x21bfc37f0001)))))) (q (q (q (q (q (w 0xe34006400186f6 0xdee1c880d2801b 0xda2069c39301a5 0x103c0064369884e) (w 0xe3620483b8801b 0xdf2000c3f50001 0xf7c0eb437d87be 0xdfe1d7837e83af)) (q (w 0x75a1c8c36f08e1 0x8ea0ebc26304be 0x80426c439380d2 0x67c0e343af85d6) (w 0xf7e1df84ca8773 0xec21fac2010979 0x119417c440988b6 0xcfc1e48256881f))) (q (q (w 0xc541238318867f 0x6960d28380848f 0x72a1bfc37f07c9 0x2040b243c98812) (w 0xfbc16043e58282 0x103e169840e884f 0xbbc02081e70445 0x79e03a833e8083)) (q (w 0xfb219fc4270781 0x78c14c82790776 0x10240e343c18402 0xf0617583c087db) (w 0x79a204c015000d 0xb5c01b41e782e6 0xa2e1bf828a884f 0x95416083f1079d)))) (q (q (q (w 0x8dc10081e30512 0xcac16f835c86ff 0xfd617683f485bf 0x9bc238c249096d) (w 0x834105821e84df 0x7460d981d08417 0xa8a027c215009d 0x65a0fbc2a903ee)) (q (w 0x5240cc420d835e 0x7e40fe82fe8293 0x2a60548196842b 0x58a17fc1e304a9) (w 0x9ac0ef44b7827e 0x131418044bd84da 0x13660d081c6898b 0x136e21083f90611))) (q (q (w 0x133a26ec13d02d1 0xae426244df856e 0x6741bd44c585ae 0x6e00d84b8833b) (w 0xbbc212823705fd 0x109609f819485ff 0x12c2270c13702b1 0xe4c18a44e3864e)) (q (w 0xb640ef43938626 0xb7e16f81de85b3 0x9be16b821504dd 0x77a092c1250701) (w 0x85616b821508e2 0x752272c0ef0609 0xad426044e7819e 0x50e0a1819889d3))))) (q (q (q (q (w 0x4ea1a0c4630681 0x8dc12b413b8732 0x95611b82548733 0x79a231c46f0329) (w 0xd220f3c31d046e 0xe240c544eb82fe 0xcc6125833089db 0x58c0b380810295)) (q (w 0x47c07282908297 0x4140cb44ef820e 0x13ce083819889e3 0x66227ac0fd0239) (w 0x914189410b8216 0x10c08f44f78496 0x13ee099811c89f3 0x129227ec28f09ed))) (q (q (w 0x4cc08f44ff8212 0xb3410982068a03 0x76c13a4207859e 0x5f40ea427384e6) (w 0x140e06e811a84eb 0x14160cb80670325 0xaa415580d50735 0x18c003439b8542)) (q (w 0x52608281488a0f 0x622284c0e302cd 0x7f41534189890a 0x142e09c830c890b) (w 0xc32257c0fd095d 0x4e40ac430d87fa 0x5400b82a88a1b 0x58c0418506802b)))) (q (q (q (w 0x126416c450f82ce 0x1446193839285b3 0x84e1668213059d 0x6ea167c22905f5) (w 0x10b2059c0b303aa 0x13dc1c941a7834e 0x145607783488a27 0xe5a289c5130961)) (q (w 0x472081c10306fa 0x10221cbc105008a 0xbe08e811b005e 0xcca204c1970a0a) (w 0x1a282c315048e 0x7b228bc045008e 0xaa400b81f783ee 0x146e077811e8a33))) (q (q (w 0x147607780e90235 0x784154451f820e 0xcbe1b0832e8a43 0xcb21b0c1790865) (w 0x11f421c432d865e 0x148e1f5829c865f 0x11b421b81c10861 0x10de16b83008863)) (q (w 0x882236c201043d 0x3a408f45258402 0x99c1b281e68a4f 0x14410c803c83cf) (w 0x63c08c403d809a 0x4a40ea411983a6 0x7520bec17d031f 0x14ae094852982fe))))))) (q (q (q (q (q (q (w 0x10aa012c0250125 0x6fc21d852d82fa 0x14c606d811e8a5f 0xa4a297c52f0865) (w 0x41425245338a06 0x12ac1c582208a6b 0x149c059438b8452 0x6bc01c82830252)) (q (w 0x30402e8063032a 0x75201cc0050156 0xe601c812f0a4e 0x2ce0e98115032d) (w 0x115a141c107040d 0x145c06080850032 0x216240852f010e 0x1c06d81290231))) (q (q (w 0x48208cc0ad017a 0x4640424527808e 0x3a40ea40858902 0x120401c80848233) (w 0x10f40df84348073 0x10f606e8290886b 0x18c01c84bb0901 0xe604280ab0182)) (q (w 0x6bc106811503a5 0x2ce05580b280c7 0x10a422482010715 0xffc01f84410886) (w 0x10c1b3836501ee 0x41c059819b00c6 0x12040ea80850156 0x18c1408039022a)))) (q (q (q (w 0xe405981ad0156 0x46a01cc481010a 0x4a401c84810232 0x6408f40398902) (w 0x58c009c5070026 0x3b41a4406382ce 0x2ce0ee8230810b 0x46608f80310219)) (q (w 0x6b607780e90a3a 0x1392106c2ad05ed 0x80413e438b8572 0x12ee20583ca84fb) (w 0x11660fe81f508b1 0x47a272c2b70545 0x1122283c2a301e6 0x11d421d44898912))) (q (q (w 0x7060e0843288eb 0x14be22382670855 0x704094817703a9 0x10ea29bc1bd0876) (w 0x2ec24a41bd837a 0x6f60de85370382 0x59a018c0310235 0x125603f81c181b2)) (q (w 0xb62018c031023d 0xd341ff83490496 0x3cc076811e8497 0x14de15c83fe85b3) (w 0x13c224bc081092d 0x44c0cb4539815a 0xd34297453b839e 0x12ec255453d84ba))))) (q (q (q (q (w 0x1d40f1844304b2 0x10fc22483ff0a7a 0x3b422084330856 0x474140810701ba) (w 0x33c0cd81cd035e 0x125c060853b0196 0x12ee00383650156 0x14e406081cd072d)) (q (w 0x3a425d41cd815a 0x125c24041cd839a 0xe5a0e6c1cd000e 0x73607481cd01ce) (w 0x7660ec81dd04e1 0x12aa1abc36b06ad 0xba4167439786da 0x5260028148859f))) (q (q (w 0x46a14dc2890535 0x36408f44ab8232 0x14e605d81d48977 0x143a0dcc0cb0371) (w 0x14ee071803102f6 0x506040814102d1 0x18a017c035005d 0xd406040638062)) (q (w 0x10a201ac045023a 0x384003453f8452 0x7dc15445418a1e 0x1076193841c83ef) (w 0x11322a1c3990889 0x804163444d83c6 0x151e16483008a8b 0x15260bf8129039d)))) (q (q (q (w 0x64a2a5c2ad0679 0x640b24193827e 0xd7a00cc13f096e 0x7e41a64165865a) (w 0x124408d41f983f6 0xcb611b83c083f7 0xd5e1b5841506ad 0xd321b5c1290a05)) (q (w 0x5fc15b83490662 0xdae083836a8663 0x7020adc13902b5 0x36c08d41c182f2) (w 0xc1416e82308783 0xa2419644918602 0x13061ad84c0865b 0x12422a6c3270691))) (q (q (w 0x120c260834f0932 0x14a406882b9026a 0xbac1bf434f826a 0xd3e0bf834e85d7) (w 0xdfe06a80fd0235 0x11b2248c1bd0a19 0x6f41ee446d85da 0x126611b850a87bb)) (q (w 0x15020b8c1710791 0x10c27d44c1892e 0x11c03e80c089f7 0x68e0d181a48a17) (w 0x5441908125080d 0x29e0538006824b 0x7320d2c2e5081d 0x3742724321822e)))))) (q (q (q (q (q (w 0xda2272c28f081f 0x49c16744ed89da 0x1ec05180c0859f 0xc64123823a8147) (w 0x91e01f84f48477 0x116a08cc1190a05 0x8f41924319837a 0x129e0de84a689eb)) (q (w 0x143607b84370359 0x152a13ac0cf04e9 0x6f40c4454186e2 0xc2c27a830e8313) (w 0x152e034814489eb 0x7da0e0c07f0381 0x364031454f851e 0x4a2a9c17b0aa3))) (q (q (w 0x38c28481630062 0x1436096850c8027 0xc3a2a8c12d0aa1 0x36425545558512) (w 0x52e06c814a8aaf 0xc1222ec0f708b9 0xc02117c2b3045e 0x414054424b8496)) (q (w 0xace0dd81948153 0x48c01f80d5023d 0x156e15c824a8ab3 0x110a2aec2b7054d) (w 0x7f4138455f86da 0xd2e1a583490492 0x47a25dc12b0975 0x1a2b0c0d909a6)))) (q (q (q (w 0xae41a640198032 0x148614385208ac7 0x159607b80e90545 0x158a2b3c13907b9) (w 0x8dc18745638302 0x1b40ae45698272 0x152c18a456b81aa 0x2841be456d8626)) (q (w 0x66c1af409f813e 0xb5c274456f8636 0x13dc15d827089d3 0x21215dc54d072a) (w 0xad41ff4085864e 0x1ac0464135826a 0x62e0de818a872b 0x61a0c6c1bd0319))) (q (q (w 0xdd41674187837a 0x28e06480a2859f 0x1332106c3710419 0x6fc0b84371837a) (w 0x13360de84ec82e3 0x56a268c2e709a1 0xb9c106415b837a 0x5c61b98170841b)) (q (w 0x2ca0d2c36d0349 0xb4c22040b383b6 0xdce06c847e83b7 0x112a276c13d000d) (w 0x4ea225c2e905de 0xbbc21f40018002 0x15c607684aa8277 0x13722b9c1a30779))))) (q (q (q (q (w 0x6522bac13d08c2 0x8dc2aa457789da 0xe6422682588aab 0x13c62788576889b) (w 0x113a2bbc0450241 0x1362227c2ed05d2 0xf7c13e44d9837a 0x10ac063842887bf)) (q (w 0x76e0ed8442818f 0x8ba2bcc2ed0881 0x31c21d41338266 0xa4415b84ea845f) (w 0x118e054846289d7 0x118a2aec0dd0ab9 0x1122053c0a9014e 0x66c20440a983b6))) (q (q (w 0x11220edc1c70246 0x76c0e544098abe 0x118e077841c83b7 0x42a228c2ed08a1) (w 0x14017410b815a 0x157e08384a4805f 0x15ee08380bb0949 0x7322bec0e30551)) (q (w 0x1184208457f81ca 0x145c28d4411827e 0x107e11b841e88c3 0xae428dc12d0601) (w 0xdd4221848d0b03 0xa9c21f45838876 0x11b22c2c1e103c6 0x161412c83cf08e6)))) (q (q (q (w 0x97411382d70882 0x5ec219807501d2 0x12f421582fd0692 0xdd422182dd068e) (w 0x12342c184750876 0x80419f83ae868f 0x7cc150843f0512 0xc9c0ef8445052a)) (q (w 0x89c17e83470656 0xb74168848d06c6 0xdd422182d70882 0x89e23a85830876) (w 0xa8c29e82eb087d 0xae418280e701de 0x11041938445052a 0xae428a83048543))) (q (q (w 0x110c04382a10547 0x12f42b142a186ea 0xb5c11382a085d7 0xb74175842b05a2) (w 0x11d42c183750886 0x9fa113c43b091a 0xe2c1a642a1846e 0xbae014837685bb)) (q (w 0xf5c26b84c50529 0x8dc12d42fd8572 0x10e41dc842c8657 0xda19fc2270876) (w 0x76a1a3c2cb0422 0x119417d41db820e 0xdd609382f885f7 0x4820b8c12702e1)))))))) (q (q (q (q (q (q (q (w 0x1464283438b8a32 0xf3e1e8825a8773 0x132a1ebc41506a9 0x6c1a6430d861a) (w 0x89c0ed401b82ce 0x4b428141c38386 0x105625a842283b7 0x7b2182c2b50609)) (q (w 0xdb41eb4017802e 0x2ec22b41ed85a6 0xe2e06e838a86db 0x74e074836d03a5) (w 0x5a1b6c0850235 0x47c152801783e6 0x7ce15a80dd060a 0x1052152c57f023d))) (q (q (w 0x10ba1ebc2ed0402 0xeba20ac1bd0072 0x6ac1bd43af8786 0x4e41b841a98352) (w 0x1c04084dc8357 0x9641c3815a86e3 0x844027437b80ea 0x84620d843e809f)) (q (w 0x13b2195c1e30655 0x4142bb43878106 0xe1e1c381610837 0x110a0d3c1a70875) (w 0x5dc031442f8a7e 0x9620bbc12901b2 0x15fc233425980ea 0x11d61a7853688cb)))) (q (q (q (w 0x59e0b1838702cd 0x1362189c3270625 0x4b40f9436f86de 0xe1e17683ae83e7) (w 0x7b21d7c2ed0a89 0x11429a41ed85ca 0x12d615b8290891b 0xc0a262c09d0859)) (q (w 0xcc2af44d785c2 0xb8c01b40338506 0x2d60db80b485c7 0x134a0d8c1b1014d) (w 0x2a41eb44d381ce 0x88226cc4090882 0x3bc25b42218a7e 0x4621b9c0d906e6))) (q (q (w 0x47a08cc291087a 0x632007c011001e 0x8dc09c827f073e 0x10ec06284288023) (w 0x11c00f40c5885a 0xf9c268401f80fa 0x22412d439f841a 0xee2044c23704aa)) (q (w 0x8a41ba43e781ba 0x7a406b829e8453 0x67c26641e986c6 0x11bc279419f813a) (w 0x11be035808e86eb 0x116627e845903bd 0x2192c4070649 0x70a000c14f00aa))))) (q (q (q (q (w 0xf4412b40558766 0x8ec0328410829f 0xfb2032c13f050a 0x39428341c385ce) (w 0x8fc1a94015802a 0x68c1de831f08be 0x116c20983b1038a 0x116c1fb82f7055e)) (q (w 0xa1615c82dc8347 0x10bc05482f50885 0x10ac0f384470562 0xaac1b3836506a2) (w 0xf6c1c2843f0866 0x344067828104f2 0x79e11b83510196 0x38c0fb845d0769))) (q (q (w 0xb7614a82af8afa 0x1582157c28f055d 0x10e2173c0470106 0x5840e642f5837a) (w 0x11400181990242 0x5860528003820a 0x6620e6c0470ac1 0x1c09e84dd0642)) (q (w 0x2940b08379039a 0x11f209ec48105ea 0x13c2070c16901c2 0xde404180ad0376) (w 0xaca0b0c13d06a2 0x13b4070416989da 0x5841a8813d02d2 0xa09ec161039a)))) (q (q (q (w 0x120409e8003815a 0x58602184ba827b 0x4f60de813d0871 0x14620b4c0dd03ed) (w 0x36c00341bb850e 0xace09484a2839b 0x1c0a181290a65 0x11402380b70506)) (q (w 0x5dc01c82b3020e 0x2de09e81bd0872 0x4f2159c13107fd 0x91c16242f78252) (w 0xd9c23983f10a4a 0xbdc06882f1085e 0xbd401c82d30402 0x22a123c13d02ee))) (q (q (w 0x6a41bb80710046 0xd6402d809b015e 0xf6c20c827d04f2 0x10b42198247071e) (w 0x110410082d30852 0x34406180b706ca 0xbd401c80cb0502 0x8e09e835102ee)) (q (w 0x91c20c83e106b1 0x8c220816b05a6 0x32c14080b706ca 0xd440bb82f50072) (w 0xe2011c2f7027a 0x4f40bb82f5075a 0xcb40f340238046 0xe40658281016e)))))) (q (q (q (q (q (w 0x4f41a8817705ea 0xa441c9405b8402 0xffc09a82b90666 0x2cc26b40718262) (w 0xe4068807103ba 0xffa038c13102ee 0x1104038844500b6 0xbd42218131016e)) (q (w 0x16e09e802306a2 0x16c15582b30885 0xd4409e80b70046 0x15e429783408047) (w 0x1224219844702aa 0xffc15581770046 0xd4429b827506a2 0x1c607b81d480b7))) (q (q (w 0x16e1a883ff00b6 0x22e220857907bd 0x2ec04dc1ad03a9 0x39429340af823a) (w 0x16e098805a816f 0x96209ac17302b9 0xad42a3413d84ce 0x6a609681f303b6)) (q (w 0x139a0edc07f0a11 0x33c0be41dd8262 0xbb41e1846c83cf 0x12441bf8186848f) (w 0x96609c83a30712 0x73a133c0bb023d 0x74e0d7812903a6 0x9f621580750a85)))) (q (q (q (w 0xace2a684b50625 0x1a419384eb0625 0x10240d78145028e 0x1a611381770916) (w 0x13aa0a3c1d3044d 0x111415ac487064e 0x53e119814e858b 0x1432119c17f044d)) (q (w 0x89c2458483028e 0x10da0a3c2270a92 0x14e2169c48b05b2 0x6bc169848b0a1a) (w 0x10aa169c227028e 0x1132178c22704ea 0x1d406e853d0a9a 0x9d405d811f05b2))) (q (q (w 0x10cc29483d105e2 0xdb217bc22702ee 0x129c0c5844501fa 0x10b404e82f70756) (w 0xb4c0bf84330872 0x6bc0d9819b02ee 0x89c0948227028e 0xbde094822685a7)) (q (w 0x3fc02b81510939 0xc3c185800b0202 0xfc41fc829f0586 0x57c1d483a707d6) (w 0x66c1b184a70312 0xa2409c80d505a2 0x12ac06e843f0882 0x6bc24585710602))))) (q (q (q (q (w 0x51c17b82d3044e 0xa6c19d84468017 0xc9202bc36307d6 0x8f419b81510702) (w 0x61c187830b01fe 0xd4402b83a90802 0x15e14481470336 0x100c1608277061d)) (q (w 0x2c02b825907e6 0x66c1b181390512 0x10fc06a82d10882 0x15c418084ab01ba) (w 0xb4c11381af0916 0x1112005c14705ee 0xd6c00580578ada 0x15c418084ab087a))) (q (q (w 0x6bc16982f70916 0x2e113814702ee 0xddc0808205058d 0x56c0b684f5080a) (w 0xbc40f4823900ea 0xfc41c183f9061e 0x129c1d483a707d6 0xcd40cd835106c6)) (q (w 0x10fc144813905ee 0x11142208295081e 0x2c1a78069056a 0x27411382d3028e) (w 0x89c0a381b3085a 0x89c0bb84328017 0x51c0d784390016 0x1c41ff400b844e)))) (q (q (q (w 0x1c6005848880d3 0x1c400582330ab5 0x2e17b800b0812 0x52038c1430889) (w 0x2c234409d851e 0x2c17482fa8203 0x8dc18e84da8287 0x5e42a841478016)) (q (w 0x57e18a844482a3 0x11120c4c3170889 0xc1c14a41af851e 0x7a618884448367) (w 0x7120e5c00b0395 0xc9c22241c58016 0x89e005833c840b 0xd52119c00b05f1))) (q (q (w 0x4fc22242398016 0x8f61948444827f 0xa4a0e3c00b038d 0xc1c2564259860e) (w 0xa3e005846a84ef 0x117a149c00b08b5 0x2c1b442958016 0xad600584208537)) (q (w 0x108a161c00b0995 0x2c1fa42c78016 0xbc61f2844485a7 0xbfa17bc3930889) (w 0x2c18c42f98016 0xbfe27b844485f7 0x522185c5130889 0x2c1cd4149860e))))))) (q (q (q (q (q (q (w 0xc4e28284448623 0x5920c9c1930889 0xc1c1984165860e 0xc5e0058416862b) (w 0xf7218cc54d0889 0x2c1fd431d8016 0x72600581c8863f 0x111211dc23b0889)) (q (w 0x64222432189ca 0xc9600585668033 0x111215dc2bb0889 0xc1c0a54085810a) (w 0x29e05384448297 0x107a193c4630889 0x2c1e443298016 0xcc62888444865b))) (q (q (w 0x13220d5c00b0355 0x109422243378016 0xcf600583d68677 0xc321a0c00b070d) (w 0x6c4222430d8016 0x67e005819e8363 0x8a21a7c00b07d9 0x138c22242298016)) (q (w 0xd4e1b9844486a3 0x1112157c2af0889 0xc1c16e435588b2 0x22e005808a85bb) (w 0x11120e1c00b0385 0x2c0d1435986ea 0x19603284448347 0x11120a0c1410889)))) (q (q (q (w 0x2c123435b8a9e 0x91e183827c8017 0x111213ec2b30889 0x27422242b3883a) (w 0x1c0408574813b 0x31a040c047008a 0xbec1d840c782f2 0x110c17481270396)) (q (w 0x10e40de80c70a1a 0x5dc21d816b0102 0x52c17840818852 0x11c0228007092e) (w 0x52e22a82ce818f 0xb1a040c081018d 0x10d2063c1e30a46 0x8c22441798046))) (q (q (w 0x6fe0df843a85f7 0x104a034c13100d1 0x12a415443078526 0xd8e0e4843a8553) (w 0x7da1b2c04509fd 0x8ea0fbc1090366 0x47a1b4c145087a 0xe8415a436d825a)) (q (w 0x4ac27c43738732 0xec21bcc0dd06eb 0x6221bfc1c50526 0x11dc19f4387826e) (w 0xe3e0fa8484867f 0x13621c3c31b070d 0x37422b439385f6 0x91c21943998176))))) (q (q (q (q (w 0xea617484428737 0x11942bf81b30771 0xbd21d6c0b90176 0x6cc1f343b58072) (w 0x10cc1bd842a8787 0x3dc15381e10872 0x4a429781d502d6 0x5f418a836b01ba)) (q (w 0x5f61e181770732 0xea218ac3990a59 0xdae0be857909d2 0x754079853d0735) (w 0xdee0bb82b50742 0x10cc21c807502b5 0xe641bd816b02b7 0xc54043817d03a6))) (q (q (w 0x5dc1b582b50706 0x5f60be81d305ea 0xba418ac1a90885 0x111c22081a106ae) (w 0xb4c0be81bd0876 0xd5e0c08237037a 0xc5617483150af1 0x15a406080d50375)) (q (w 0xfe404b806d02b2 0xad418e828f0706 0x68418a8139037a 0xd5c140843b0192) (w 0x6ee1b0816b02fa 0x114417481a908a5 0x15a41438564863b 0x6ec18e82b507f2)))) (q (q (q (w 0x10e421581bd06c2 0xc760c0842a8377 0x140c0d682c902c9 0x12e423741658aca) (w 0xa9c02380bf000e 0x3d4064811f0062 0x5940da80e901ee 0xc7421580ef02fa)) (q (w 0x41c0d940f58376 0x59607785650a06 0x6461e681910925 0x52207ac16501e9) (w 0x119c0d94149815a 0x56023801501ca 0x119c08d80bb093d 0x66403080dd020e))) (q (q (w 0x41c00380ab00f6 0x76c0a480150786 0xa2a00ac0f50856 0x96c2b4807900ee) (w 0x80c10e83d107f2 0x63400883ab074e 0xbb409c82370356 0x10cc21684c5033e)) (q (w 0x3f4008c43b0872 0x5f407a81db052e 0x324055c087002a 0xb0a0a4c0bb094a) (w 0xa1c2b483fd062a 0x5421c84310866 0x5f404380f503b6 0x7dc00341ab8716)))))) (q (q (q (q (q (w 0x21c00a84388377 0x954290830e83ef 0x6341c483d30806 0x8dc12e84330272) (w 0x17c01281ba831b 0x30404b818d0122 0x3f404380f503b6 0x6ea012c1150226)) (q (w 0x7dc012807b00fa 0x960a481ab0226 0x1ec03e80dd0375 0x1c035801080bf) (w 0x5240128091006a 0x3d40ed817d052e 0x4607e8087002a 0x11c0728025023d))) (q (q (w 0x4602f8011002b 0x45c04680f9054d 0x1ee06480a300d6 0x1a03ec043098d) (w 0x94055803500f6 0x4402f84b90292 0x6ac00a808701ea 0x2cc17e82768023)) (q (w 0x5629782b10986 0x15e40b7805507a5 0x8bc21d8433048e 0xaac0b5853c804b) (w 0xfdc09382cf065a 0x4a01ac2e90526 0x51c224405582ca 0x1594040828705ea)))) (q (q (q (w 0x4c08f831500aa 0x4e26f844701c6 0xe405d80b90549 0xe8c0ad40558862) (w 0x91c1b983d3004a 0x10cc03a843b02de 0xd422140258856 0x10ec2148025002a)) (q (w 0x5f4008822f00aa 0x6fc01240138026 0x4c12e817d0866 0x4c139853b0022) (w 0xd421d40138022 0x4b4221822f0852 0x56009801102fa 0x38c1d085850111))) (q (q (w 0x9415a82ab065a 0xba40a1843b0856 0x442178443045e 0x54009812302fa) (w 0x143a008c013025a 0xb7407184b301de 0xeb420a40138026 0x440df80130862)) (q (w 0x113a008c37902fa 0x8dc1864013825a 0xb941838396802b 0xd61e78100804b) (w 0x26a02ac0750269 0x1d4254405f8196 0x20609880ae80f7 0xe741d284c50315))))) (q (q (q (q (w 0x35423a815502ba 0x3f4086803100ea 0x5dc21981bd0102 0x77421581d500be) (w 0x6b40e7819b0872 0x6f403d40318262 0xe0c067842b04ce 0xb940bb8433056a)) (q (w 0x6f422080310886 0x804110405f8872 0xf1401f804300f7 0x6f422082e50202) (w 0x15ac06040818872 0xe0c2198081023e 0x6f422082e5056a 0x43408e40878872))) (q (q (w 0x22a017c129005e 0xe40e980a50502 0x110a044c09702ee 0xc401780818102) (w 0xc4040402f8112 0x110c1e2807a8103 0xe40e980690202 0x110401f80430102)) (q (w 0x136203dc57902ee 0x74c034828f095e 0x5dc2bc84330072 0x110c09480868073) (w 0x30403680390062 0xbe0bb802f00f6 0x47401cc0fd0725 0x48c17d81a480f7)))) (q (q (q (w 0x110c220807b0892 0x344224805b085e 0x16e01780bb005e 0x16c0e9812900bd) (w 0x1041be402f805e 0x3fc20780d3087e 0xc940c3802d0132 0x5b409481cf0336)) (q (w 0x55429f842b0852 0x74421680cf01a2 0x4041e2802f02d6 0x110c172829b0712) (w 0x6cc0de84410062 0x10e40bb84330272 0x152c13e403183a6 0x5540188177058a))) (q (q (w 0x5dc21981d3031e 0x92018c02f02d6 0x14dc221828105f6 0x15240cd84490882) (w 0x10cc06581550252 0x106018802f02ee 0x16e020803100d1 0x48c097842f0349)) (q (w 0x16c22183b503aa 0x5ac01884490082 0xbe0bb8441005e 0xd3c0e482430249) (w 0x9617281ed004a 0xdb2018c2ff05ed 0x30c295404181ba 0x7e411e827080b7))))))))) (q (q (q (q (q (q (q (w 0x3ac07480510692 0x4ac02182d9023e 0x17e02d80c3045e 0x10c16c84d5023d) (w 0x16c02f822f0256 0x17428b811e80b7 0x3e407980950126 0x6040618479069a)) (q (w 0x86425e405d80b6 0x9c0218051009a 0x13602d805d0186 0x30c28b80bf0729) (w 0x1c084836880a3 0x129405180db08f6 0x86c058405f823e 0xe4a034c1b7016a))) (q (q (w 0x92c07e806908fe 0x3e407583190236 0x145c05e805100d6 0x3140ef855300be) (w 0x14ac1368181009a 0x16c02e826b0186 0x1ee03f84d2809b 0x1fe06183b509b1)) (q (w 0xd940f5801f000d 0x3f403d807f0642 0x14418c81210146 0x4ac07880f3018a) (w 0x14ac02680e7025a 0x16c0c0805d04da 0x684224404d8186 0x14621c83630876)))) (q (q (q (w 0x1442af80bd06b1 0x5e413681eb003e 0x1ec259844b069a 0x4b409480f101e6) (w 0x604026812301ce 0x1c4003405b8642 0x41c02380bd00bb 0x10a203dc4a300e3)) (q (w 0x112c028843b0942 0x33402f803c80a3 0x24a01ec0270086 0x47c07c80bf0176) (w 0x1fe0c08479069a 0x1ec01e855b00a1 0x604026817906ca 0x16e02d82750642))) (q (q (w 0x2341af806b0369 0x2fc05d82db000e 0x12f413a807b003e 0x3cc07682d903d6) (w 0x81418c826d01f2 0xc841b2805b06a2 0xbda02dc181092a 0x81418c826b096a)) (q (w 0xbda03dc18106a2 0x20615b83430522 0x11405e805d00a1 0x3f425283c10086) (w 0x14dc0bc804d0726 0x3ec00784b880bb 0x20402e80dd0aba 0x125413a807f04d6))))) (q (q (q (q (w 0x3e02d807b0302 0x157425c8039016d 0x66c19781968073 0xd8c00f818301fa) (w 0xe40f580510726 0x4c0bc834d04da 0x4a409580f101e6 0x3c09180e7025a)) (q (w 0x13424a805b00f6 0x29c0d3400f8302 0x155a009c19b0892 0x7e06c8163027e) (w 0x5ec06f801b054d 0xb2408d401b856e 0xacc1a5835d0073 0x5fc10282bb010a))) (q (q (w 0x15240dc852a80b7 0x14ac2bd800f00b6 0x12d418c402f805e 0xde4118405b8576) (w 0x9c412482df0546 0x8141a881d9071e 0x16e007805b01d2 0xa4202ec2ff0661)) (q (w 0x16e1a8805d00b6 0x16c23882c90a39 0x46a03dc35100ba 0x11c4164807b010a) (w 0xd4402d832700ba 0xec40e3843a80f7 0x206225829280ff 0x10c41af819b00fe)))) (q (q (q (w 0x5ec28e851f0592 0x9c40fe831902d6 0x16c10a835500f6 0xd4410281d900ba) (w 0x16e017800f009a 0xbc02d81790101 0x17600781d906aa 0xc2c02e80390601)) (q (w 0xd1407780e901ee 0xe42bc82928073 0xe6017805b02f2 0x110403a82e5051d) (w 0x10cc02ec42b0886 0x9c41228189026e 0x3c24d8291071e 0x3a40b5802f02f2))) (q (q (w 0x16c1a2803101de 0xdbc28f84388063 0x16c02684490876 0xec4018816b005e) (w 0xcdc21f40318072 0xe6215807502f2 0x8f413881f50ab9 0x97401c82b70692)) (q (w 0x16c01780310866 0x16c2244031801e 0x6408582908073 0x661788065027e) (w 0x1ee0bd80d902c5 0xb8c00f812b00a1 0x6403d81e90046 0x3c0ec801b02f6)))))) (q (q (q (q (q (w 0xbc02d80310072 0x5ec1a48551009a 0x3b403140198062 0xc40bd801901e6) (w 0xd3407985528033 0x160200dc01902f6 0x10fa00fc285042e 0x940e184410642)) (q (w 0x10ec21c816f0342 0x112419a842b0866 0xdbc21c40238886 0xbbc14d83b30876) (w 0x3a425f8449087e 0x7c1a681df02d6 0x8f401182b9050a 0x147c17040238962))) (q (q (w 0xae400f834d0b02 0x41c23c81fa803f 0x2f429840258a3e 0x66c00981950246) (w 0xb940f68137065a 0x110c012844100ba 0x10cc21d816f003e 0x5e401180390856)) (q (w 0x64258831b0036 0x134007802f00b6 0x140c07e84d8801f 0x68c11584288027) (w 0x4c091812b0466 0x2a417282c7070a 0x10ec23b84430882 0x52009c1790892)))) (q (q (q (w 0xbd200cc14d02a6 0xbd200dc2fb03a6 0xbd406c841b0982 0xbd4041847c803f) (w 0x9623e82f48047 0x894184802b0001 0x80414483af0aaa 0x6c0df8367037a)) (q (w 0xfc41fc823703c6 0xa841ed83d908e6 0x2404b84410402 0xa5c12c8283004a) (w 0x1102000c2f5015a 0xf2c1df827f0402 0x25c11b80010656 0x2b414b82590506))) (q (q (w 0x4fc070400185ea 0x617a80230002 0x20c0238191087d 0x6000802505ea) (w 0xbd408282e706e1 0x66400184ec8013 0xb9c00082f50012 0x1202000c01f01d2)) (q (w 0x5a2000c0010036 0x1f2001c1af013a 0x2c13f842f012e 0x574036825304a2) (w 0x80429783b901aa 0xc6c0af40098002 0xaac0ac8227026e 0x4cc280801d01aa))))) (q (q (q (q (w 0x41c1840d0086 0x12402581ca8037 0x11cc100800b044a 0x414d83b3058e) (w 0x78412982a88017 0x2400d84290016 0xb0c1df8441088e 0x42bc82b50706)) (q (w 0xb40c281028013 0x93c147827f00b2 0xb0c1df81e504a6 0x4ac08e401b8002) (w 0x894005803f0852 0xebc07e810f0036 0xfbc22082010582 0x15e416384730586))) (q (q (w 0x834221401b8002 0xafc08e84fb0246 0x54c1bf401d81fa 0xb5417985410702) (w 0xef41c683c7045a 0x10a400e833d041e 0xd04112800b007e 0xa1c004843f03c6)) (q (w 0x10341c284730036 0x110415a82c70402 0x111c12f82630af2 0x8240eb40098002) (w 0xa1c146803707c6 0x9c027401b857a 0x10c06682cb006e 0x3542808442803b)))) (q (q (q (w 0xad41f4829f09a2 0x6bc09d843f03c6 0x14bc223801b003a 0x110a00dc0010086) (w 0x13ec0f18123073e 0x6bc164843f023a 0xb440218447050e 0x28c0a2823a803b)) (q (w 0x10e4297819f085a 0x8e18a813a803f 0x1406a84e10475 0xe0c07e82070242) (w 0xcc01182b5003e 0x24021801b003a 0x1122002c0010866 0x110c09184270722))) (q (q (w 0x3f41148213023a 0xa6c00f83850766 0x10e40028429058e 0x421980090066) (w 0x3200dc2d10046 0x23c06b80790042 0x10b4112806b03fe 0xb1c0cf81e308e6)) (q (w 0xd6c09d843f056a 0x1c07e811700a6 0x11405f80bb040e 0x36000803f008e) (w 0xd6c22181130605 0x7c09d82e9013a 0x6c166834701fa 0x9740198439001a))))))) (q (q (q (q (q (q (w 0x111c12f82630a5e 0x146a006c4330012 0x134414c84430556 0x422382b507d2) (w 0x6e21f81e30276 0xc5c11c820b0ae5 0xfa423982990672 0xb0c15a82c70816)) (q (w 0x49c1cf401d8002 0x7422482d70886 0x10fc0f1801b05a2 0x3414381af0276) (w 0x97c00480050852 0x3c223847704c6 0xeda002c4330876 0x9fc01480098416))) (q (q (w 0x97c0ff831f04f2 0x36000823704c6 0x89413f82eb07a9 0x67200dc1ff04d2) (w 0xdfc1bb84390032 0x1564101803f08ce 0x88c10880d502ae 0x7bc14c829d043e)) (q (w 0x11cc15a83e903e2 0xd403c8077058e 0x411b843f03c6 0x4dc27984388033) (w 0x5424c80970882 0x8fc120832905a6 0x1e400680190036 0x11cc01a807500ee)))) (q (q (q (w 0xb1c0f183bf07fa 0x4409d843f0586 0x10cc21d8005046e 0x3c29740058002) (w 0x560008100801b 0x59a00cc0010535 0x6e0bd84cf01da 0x71200ec0e30281)) (q (w 0x4147401f8002 0x9600082928043 0xbe2013c0010529 0x418840298002) (w 0xb6000832c8057 0x31a017c001069d 0x401a40318002 0xde0008054806b))) (q (q (w 0x82000c001067d 0x8a2010c027070e 0x4240e6403985d2 0x4b4252811f0146) (w 0x9e40508008807f 0x1bc03981ff0542 0x4421f81e30656 0x8dc215826104ca)) (q (w 0x541dd83d1078a 0x78c008843e8013 0x6c2198075006a 0x10ac00482370872) (w 0x8c006825d0a5e 0x44014843e8013 0x1cc04f400d8012 0x8d4121825704f6))))) (q (q (q (q (w 0x6e0a981a10646 0x64c19780bd09dd 0x6c21c80650676 0x54c1c080d3080e) (w 0xeec09181110336 0x9c016802f07a2 0x5d40068009002a 0x6e0bb843b088e)) (q (w 0x3409d82af0af1 0x584117401b8036 0xaa00dc01b02ee 0x53c0104023835e) (w 0x3541ad4015802a 0xf4c1d18037013a 0x4ec01181e1027a 0x10cc0b98075002a))) (q (q (w 0x5cc03a80150af2 0x3400484470866 0x34007842b0036 0xa2006c1c10013) (w 0x4421f800d000a 0x340f38008801b 0x460a88008801b 0x6a4096811903e5)) (q (w 0x76c00e8460802b 0x6e006800901c6 0x7a001c00d0005 0x9c16880a90ade) (w 0x111c2218039024e 0xde4214843b08ee 0x6401283b307ee 0x6c0028003089e)))) (q (q (q (w 0x440004003802a 0xecc07e84fb018a 0x10e42168019033e 0x6001843b0276) (w 0x244075826f0955 0x2fc003806b011a 0x143402f8047008a 0x3240068011025a)) (q (w 0x1a401d40058012 0x10c003806b0162 0x6dc0238045017a 0x1e00480c9007e) (w 0x19c030824d0169 0x15c1898333028a 0x1400382910022 0x2400680010192))) (q (q (w 0x4ac01e40018006 0x10a2002c00d0012 0xfdc06a814b06ea 0x110c15680250062) (w 0x112c21d843f088e 0x240f380030002 0xc12000c00d001e 0x104096848f002e)) (q (w 0x1941a982908007 0x1c42af4007801a 0x22008c00d0522 0x5c422140158a16) (w 0x111c06284290866 0xde400d8003062a 0x5e21d800d001e 0x6c22380030025)))))) (q (w 0x12340d88359001e 0x5c06480a5002a 0xe0008009001a 0x10a4019800b0881) (w 0x1c002801108ee 0x4ec21d800d001e 0xc246843f03c6 0x481e70002)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076594 : (runProg 5 (evenMask 217) (s2076594,get4 s2076594 0) p2076594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h48 h59 h61 h79 h84 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u45 (R u39 Z1866 39) 45),Z3839,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z550 79),(R u45 Z2339 45),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1043,(R (R Z2907 u119 119) u128 128),Z1043,Z1043⟩,⟨(R u84 Z1440 84),Z3328,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨Z141,(R (R u39 Z1982 39) u47 47),Z3883,Z141⟩,⟨(R u45 Z638 45),(R (R Z2641 u119 119) u123 123),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2989 u50 50),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1504,Z3578,Z1504,Z1504⟩⟩,⟨⟨(R u39 Z307 39),(R u34 Z2131 34),(R (R Z4136 u48 48) u112 112),(R u39 Z307 39)⟩,⟨(R (R u79 Z771 79) u95 95),(R Z2721 u61 61),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨Z1277,(R Z3096 u59 59),Z1277,Z1277⟩,⟨(R u63 Z1566 63),Z3682,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z440 65),(R u43 Z2227 43),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z960 87),(R (R Z2804 u86 86) u114 114),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1381,(R (R Z3227 u125 125) u128 128),Z1381,Z1381⟩,⟨Z1746,Z3763,Z1746,Z1746⟩⟩⟩,⟨⟨⟨Z88,Z1905,Z3854,Z88⟩,⟨Z575,Z2499,Z575,Z575⟩,⟨(R u87 Z1065 87),(R (R Z2933 u59 59) u61 61),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R Z1470 u61 61),Z3339,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u1 Z205 1),(R u39 Z2021 39),(R (R Z3909 u48 48) u112 112),(R u1 Z205 1)⟩,⟨Z652,(R (R Z2646 u119 119) u123 123),Z652,Z652⟩,⟨(R u87 (R u84 Z1213 84) 87),Z2994,(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,⟨Z1519,Z3594,Z1519,Z1519⟩⟩,⟨⟨Z362,(R u98 Z2154 98),(R (R Z4140 u48 48) u112 112),Z362⟩,⟨(R u79 Z804 79),Z2733,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z3119 u123 123) u128 128),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1630,Z3716,Z1630,Z1630⟩⟩,⟨⟨(R u65 Z452 65),(R Z2249 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u63 (R u39 Z2814 39) 63),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u43 Z1766 43),Z3787,(R u43 Z1766 43),(R u43 Z1766 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1932 98),Z3866,(R u65 Z117 65)⟩,⟨Z614,(R (R (R Z2537 u81 81) u97 97) u114 114),Z614,Z614⟩,⟨(R u18 Z1087 18),Z2947,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1490,Z3488,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2059 u103 103) u112 112),Z4035,(R u65 Z232 65)⟩,⟨Z718,Z2678,Z718,Z718⟩,⟨(R u87 Z1217 87),(R (R Z3016 u90 90) u114 114),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1536,Z3614,Z1536,Z1536⟩⟩,⟨⟨Z404,(R u43 Z2174 43),Z4161,Z404⟩,⟨(R u79 Z811 79),Z2753,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u18 Z1303 18),Z3177,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3722,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z520,(R (R Z2271 u107 107) u112 112),Z520,Z520⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2859,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1401,(R u63 Z3269 63),Z1401,Z1401⟩,⟨(R u34 Z1813 34),Z3806,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1944 98),Z3877,(R u65 Z128 65)⟩,⟨Z624,(R Z2615 u59 59),Z624,Z624⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z2964 u123 123) u125 125),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3559,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R u43 Z2080 43),(R (R Z4056 u48 48) u112 112),(R (R Z294 u66 66) u86 86)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u84 Z2691 84),(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1248,Z3085,Z1248,Z1248⟩,⟨(R (R Z1551 u86 86) u90 90),Z3635,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R u43 Z2195 43) u47 47) u59 59),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u87 (R u84 Z948 84) 87),Z2782,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R Z1363 u59 59),(R Z3201 u61 61),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u98 Z1735 98),Z3737,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R u45 Z2297 45) u47 47) u61 61),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2883,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u84 Z1428 84),Z3318,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u98 Z1836 98),Z3829,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u39 Z1867 39) 45),Z3841,(R u65 Z24 65)⟩,⟨(R u79 Z555 79),(R (R Z2378 u109 109) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1044 u17 17) u23 23),(R (R Z2909 u119 119) u128 128),(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨Z1447,Z3333,Z1447,Z1447⟩⟩,⟨⟨Z146,(R (R u39 Z1983 39) u47 47),Z3884,Z146⟩,⟨(R u79 Z645 79),(R (R Z2642 u119 119) u123 123),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1182,(R Z2990 u50 50),Z1182,Z1182⟩,⟨Z1513,Z3579,Z1513,Z1513⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u34 Z2134 34),(R (R Z4137 u48 48) u112 112),(R u87 (R u79 Z334 79) 87)⟩,⟨Z777,(R Z2722 u61 61),Z777,Z777⟩,⟨Z1280,Z3111,Z1280,Z1280⟩,⟨Z1606,Z3684,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z446 65),(R u43 Z2231 43),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z961 87),(R (R Z2805 u86 86) u114 114),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3234 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u43 (R u39 Z1763 39) 43),Z3773,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z1910 34),Z3858,(R u1 Z103 1)⟩,⟨Z586,(R (R (R Z2511 u17 17) u33 33) u50 50),Z586,Z586⟩,⟨Z1069,(R (R Z2934 u59 59) u61 61),Z1069,Z1069⟩,⟨(R Z1471 u61 61),Z3341,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u1 Z206 1),Z2027,(R (R Z3931 u48 48) u112 112),(R u1 Z206 1)⟩,⟨(R u79 Z656 79),Z2647,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u87 (R u84 Z1214 84) 87),Z3003,(R u87 (R u84 Z1214 84) 87),(R u87 (R u84 Z1214 84) 87)⟩,⟨Z1520,Z3595,Z1520,Z1520⟩⟩,⟨⟨Z363,(R u98 Z2157 98),Z4154,Z363⟩,⟨(R u79 Z806 79),(R (R Z2747 u119 119) u125 125),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3120 u123 123) u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1631,Z3718,Z1631,Z1631⟩⟩,⟨⟨Z486,Z2265,Z486,Z486⟩,⟨(R u84 (R u82 Z999 82) 84),(R u63 Z2817 63),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1394,(R u63 Z3265 63),Z1394,Z1394⟩,⟨(R (R (R Z1793 u97 97) u103 103) u107 107),Z3789,(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R (R Z1793 u97 97) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1937 98),Z3873,(R u65 Z125 65)⟩,⟨Z616,(R (R (R Z2538 u81 81) u97 97) u114 114),Z616,Z616⟩,⟨(R u87 Z1156 87),(R (R Z2959 u123 123) u125 125),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3495,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),Z2064,(R (R Z4041 u48 48) u112 112),(R u65 Z233 65)⟩,⟨Z719,Z2679,Z719,Z719⟩,⟨(R u87 Z1218 87),(R (R Z3017 u90 90) u114 114),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1542,Z3619,Z1542,Z1542⟩⟩,⟨⟨Z406,(R u43 Z2179 43),Z4164,Z406⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2755,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u18 Z1306 18),(R Z3198 u61 61),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3724,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z2272 u107 107) u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2875,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1404,(R u63 Z3271 63),Z1404,Z1404⟩,⟨(R u98 Z1826 98),Z3809,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1949 98),Z3880,(R u65 Z129 65)⟩,⟨(R u45 Z627 45),(R Z2616 u59 59),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2965,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1500,Z3572,Z1500,Z1500⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R Z4070 u48 48) u112 112),(R (R Z296 u66 66) u86 86)⟩,⟨(R u111 (R u79 Z759 79) 111),(R u84 Z2693 84),(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨(R Z1256 u17 17),Z3089,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R Z1552 u86 86) u90 90),Z3639,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R u43 Z2196 43) u47 47) u59 59),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u87 (R u84 Z949 84) 87),Z2787,(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨(R Z1364 u59 59),Z3221,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u98 Z1736 98),Z3738,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R u45 Z2299 45) u47 47) u61 61),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1021 84),Z2884,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u84 Z1429 84),Z3323,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u98 Z1837 98),Z3830,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u39 Z1868 39),Z3842,(R u65 Z28 65)⟩,⟨(R Z562 u107 107),(R (R Z2379 u109 109) u112 112),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u87 Z1063 87),(R (R Z2910 u119 119) u128 128),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1464,Z3335,Z1464,Z1464⟩⟩,⟨⟨(R u84 Z175 84),(R (R u39 Z1984 39) u47 47),Z3885,(R u84 Z175 84)⟩,⟨(R u79 Z647 79),(R Z2643 u119 119),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1197,(R Z2991 u50 50),Z1197,Z1197⟩,⟨Z1515,Z3591,Z1515,Z1515⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u98 Z2145 98),(R (R Z4138 u48 48) u112 112),(R u87 (R u79 Z340 79) 87)⟩,⟨Z791,(R Z2724 u61 61),Z791,Z791⟩,⟨(R (R Z1282 u81 81) u90 90),Z3113,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1628,Z3686,Z1628,Z1628⟩⟩,⟨⟨(R u65 Z447 65),(R u43 Z2232 43),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u87 Z962 87),(R u63 Z2808 63),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3236 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u43 (R u39 Z1764 39) 43),Z3774,(R u43 (R u39 Z1764 39) 43),(R u43 (R u39 Z1764 39) 43)⟩⟩⟩,⟨⟨⟨Z113,(R u34 Z1916 34),Z3860,Z113⟩,⟨Z612,(R (R (R Z2513 u17 17) u33 33) u50 50),Z612,Z612⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2935 u59 59) u61 61),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1473 u61 61),Z3343,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u1 Z211 1),(R Z2037 u48 48),(R (R Z3952 u48 48) u112 112),(R u1 Z211 1)⟩,⟨(R u79 Z658 79),Z2652,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u87 (R u84 Z1215 84) 87),(R (R Z3013 u90 90) u114 114),(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨Z1529,Z3596,Z1529,Z1529⟩⟩,⟨⟨Z400,(R u98 Z2160 98),Z4155,Z400⟩,⟨(R u79 Z808 79),(R (R Z2748 u119 119) u125 125),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u18 Z1293 18),(R (R Z3122 u123 123) u128 128),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1646,Z3719,Z1646,Z1646⟩⟩,⟨⟨Z512,Z2269,Z512,Z512⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u63 (R u39 Z2820 39) 63),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1397,(R u63 Z3266 63),Z1397,Z1397⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z3791,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1938 98),Z3874,(R u65 Z126 65)⟩,⟨Z617,(R (R (R Z2539 u81 81) u97 97) u114 114),Z617,Z617⟩,⟨(R u87 Z1158 87),(R (R Z2960 u123 123) u125 125),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3496,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R u45 (R u43 Z2065 43) 45),Z4049,(R u65 Z237 65)⟩,⟨Z720,(R u84 Z2680 84),Z720,Z720⟩,⟨(R u84 Z1226 84),Z3071,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3620,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R u43 Z2191 43) u47 47) u59 59),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z917,Z2757,Z917,Z917⟩,⟨Z1341,(R Z3199 u61 61),Z1341,Z1341⟩,⟨(R (R Z1657 u95 95) u128 128),Z3725,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z2274 u107 107) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2880,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1413,(R u63 Z3273 63),Z1413,Z1413⟩,⟨(R u98 Z1827 98),Z3823,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u39 Z1970 39),Z3881,(R u65 Z130 65)⟩,⟨(R u45 Z628 45),(R Z2619 u59 59),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2966,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1502,Z3574,Z1502,Z1502⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u34 Z2125 34),Z4078,(R (R Z298 u66 66) u86 86)⟩,⟨(R u111 (R u79 Z765 79) 111),Z2700,(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1273,(R Z3093 u59 59),Z1273,Z1273⟩,⟨(R u63 Z1557 63),Z3641,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z434 65),Z2223,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 (R u84 Z950 84) 87),Z2793,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R Z1366 u59 59),(R (R Z3224 u125 125) u128 128),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R u98 Z1739 98),Z3739,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1023,Z2897,Z1023,Z1023⟩,⟨(R u84 Z1437 84),Z3325,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u98 Z1839 98),Z3835,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3849,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z565,Z2488,Z565,Z565⟩,⟨(R u87 Z1064 87),Z2912,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z1469 u61 61),Z3337,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u84 Z184 84),Z2011,Z3886,(R u84 Z184 84)⟩,⟨Z650,(R (R Z2645 u119 119) u123 123),Z650,Z650⟩,⟨Z1202,Z2992,Z1202,Z1202⟩,⟨Z1516,Z3593,Z1516,Z1516⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R u98 Z2151 98),(R (R Z4139 u48 48) u112 112),(R u87 (R u79 Z343 79) 87)⟩,⟨Z794,(R Z2726 u61 61),Z794,Z794⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z3118 u123 123) u128 128),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z1629,Z3691,Z1629,Z1629⟩⟩,⟨⟨(R u65 Z449 65),(R u43 Z2233 43),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u63 Z2811 63),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3245 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u39 Z1765 39),Z3784,(R u39 Z1765 39),(R u39 Z1765 39)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 Z1917 34),Z3861,(R u65 Z115 65)⟩,⟨Z613,Z2525,Z613,Z613⟩,⟨(R u18 Z1083 18),(R (R Z2938 u59 59) u61 61),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1481,Z3436,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z231 65),Z2056,Z4034,(R u65 Z231 65)⟩,⟨Z677,Z2664,Z677,Z677⟩,⟨(R u87 Z1216 87),(R (R Z3015 u90 90) u114 114),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1530,Z3613,Z1530,Z1530⟩⟩,⟨⟨Z401,(R u43 Z2172 43),Z4158,Z401⟩,⟨(R u79 Z809 79),(R (R Z2752 u119 119) u125 125),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u18 Z1297 18),(R Z3123 u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3721,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z2270 u107 107) u112 112),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u63 (R u39 Z2823 39) 63),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1400,(R u63 Z3268 63),Z1400,Z1400⟩,⟨(R u34 Z1810 34),Z3803,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1943 98),Z3875,(R u65 Z127 65)⟩,⟨Z618,Z2594,Z618,Z618⟩,⟨(R u87 Z1167 87),(R (R Z2961 u123 123) u125 125),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3524,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),(R u45 (R u43 Z2076 43) 45),Z4050,(R u65 Z239 65)⟩,⟨(R u79 Z752 79),(R u84 Z2682 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1235,Z3084,Z1235,Z1235⟩,⟨(R (R Z1548 u86 86) u90 90),Z3632,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R u43 Z2193 43) u47 47) u59 59),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z937,Z2781,Z937,Z937⟩,⟨Z1349,(R Z3200 u61 61),Z1349,Z1349⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3735,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u43 Z528 43),(R u45 Z2294 45),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2881,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u84 Z1425 84),Z3317,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u98 Z1828 98),Z3826,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨Z139,(R (R u39 Z1979 39) u47 47),Z3882,Z139⟩,⟨(R u45 Z637 45),(R Z2620 u59 59),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2977,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1503,Z3575,Z1503,Z1503⟩⟩,⟨⟨Z300,(R u34 Z2128 34),(R (R Z4135 u48 48) u112 112),Z300⟩,⟨(R u111 (R u79 Z768 79) 111),Z2707,(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1274,(R Z3094 u59 59),Z1274,Z1274⟩,⟨(R u63 Z1560 63),Z3680,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z437 65),(R u43 Z2226 43),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z952 84),(R (R Z2802 u86 86) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1367 u59 59),(R (R Z3225 u125 125) u128 128),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3756,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R u45 Z2302 45) u47 47) u61 61),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1032,(R (R Z2906 u119 119) u128 128),Z1032,Z1032⟩,⟨(R u84 Z1438 84),Z3327,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u45 (R u39 Z1854 39) 45),Z3837,(R u45 (R u39 Z1854 39) 45),(R u45 (R u39 Z1854 39) 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076594 ok2076594)
