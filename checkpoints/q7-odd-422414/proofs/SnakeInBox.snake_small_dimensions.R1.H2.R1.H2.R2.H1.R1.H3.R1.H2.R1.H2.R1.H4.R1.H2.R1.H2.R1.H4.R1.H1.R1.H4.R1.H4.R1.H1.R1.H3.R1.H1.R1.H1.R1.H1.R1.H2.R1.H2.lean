import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1314592 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (lf 7046897705) (lf 14027448523) (lf 139104396091565)) (node (node (lf 43431850270727) (lf 126454441230366) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688721) (lf 14832803989) (lf 139104664576213)) (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 1548349) (lf 14832853205) (lf 3293443)) (node (lf 87971601793174) (lf 5436416071) (lf 13208400238713586106406) (lf 3162443))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 62127843385361) (lf 1695919)) (node (node (lf 96217938911367) (lf 15033172003) (lf 96217938911367) (lf 96217938911367)) (lf 1466419) (lf 53332287234073) (lf 66528440295513)) (node (node (lf 50029859659787) (lf 133054732320846) (lf 50029859659787) (lf 50029859659787)) (lf 1548461) (lf 6376087583) (lf 3244315)) (node (lf 15100813471) (lf 8560262142083443769480) (lf 66527500755017) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 8855446076609906966672) (lf 1990771)) (node (node (lf 7674638256168252850316) (lf 13087653934) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094107701) (lf 123709622395033) (lf 68727329366077)) (node (node (lf 120407194820747) (lf 133055940280416) (lf 120407194820747) (lf 120407194820747)) (lf 614467) (lf 123709622460577) (lf 3195179)) (node (lf 1466531) (lf 120410416439435) (lf 1925227) (lf 3506535))) (node (node (node (lf 10403045515) (lf 128653061865496) (lf 10403045515) (lf 10403045515)) (lf 11142112670088899674150) (lf 8929206032956583854226) (lf 1099011914909499570)) (node (node (lf 954862087250813074) (lf 123157785346106) (lf 954862087250813074) (lf 954862087250813074)) (lf 1531963) (lf 990912328639266970) (lf 1056831)) (node (node (lf 990895282853150860) (lf 136354877866086) (lf 990895282853150860) (lf 990895282853150860)) (lf 1876173) (lf 860261) (lf 3522875)) (node (lf 56628003266567) (lf 15906480331) (lf 68727060930667) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 13893197967) (lf 8855504637150434525356)) (node (node (lf 25840603750411) (lf 136350046027806) (lf 25840603750411) (lf 25840603750411)) (lf 11879702701) (lf 14564253847) (lf 136905641074869)) (node (node (lf 84628054252200188107210760) (lf 16241942642) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1423205656064065580) (lf 139103322218709) (lf 3449251)) (node (lf 1318945) (lf 5973352521) (lf 15638257863) (lf 3457359))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 123709085573321) (lf 62129722499121)) (node (node (lf 7600770206283894702214) (lf 15435874339) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11289920812058490978322) (lf 16711885013) (lf 113643749955258445950943288)) (node (node (lf 10671579283) (lf 15369715802) (lf 10671579283) (lf 10671579283)) (lf 16980091053) (lf 53332555800657) (lf 3473695)) (node (lf 15100813457) (lf 58829979623499) (lf 108807456308923179341512744) (lf 3440993))) (node (node (node (lf 900812294652502150) (lf 86871619387416) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 63228026200147) (lf 65428660183123)) (node (node (lf 3422773267) (lf 11677769774) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 1794139) (lf 14020102025498824769596)) (node (node (lf 8043618172539877081226) (lf 15436914790) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1663171) (lf 123709555343520) (lf 3359023)) (node (lf 1384611) (lf 8634004080183119200394) (lf 58830516477995) (lf 3342697))) (node (node (node (lf 13624369291) (lf 138548666662936) (lf 13624369291) (lf 13624369291)) (lf 97318524510375) (lf 7852433491) (lf 66528306159701)) (node (node (lf 10268893331) (lf 131953878499386) (lf 10268893331) (lf 10268893331)) (lf 11584834534455804051482) (lf 1810525) (lf 1720445434319323198)) (node (node (lf 17044242358287) (lf 136355146301546) (lf 17044242358287) (lf 17044242358287)) (lf 56630151028807) (lf 1908965) (lf 3350935)) (node (lf 11342766215) (lf 14027432077) (lf 68726792478765) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 53331750412365) (lf 1974503)) (node (node (lf 87420906365067) (lf 12482723875) (lf 87420906365067) (lf 87420906365067)) (lf 11879686289) (lf 118761350283414) (lf 9298276040562678857908)) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980091067) (lf 16980386013) (lf 3383707)) (node (lf 53328528744465) (lf 14564270279) (lf 15504007335) (lf 3277139))) (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 8633913991695816810658) (lf 123709085573265) (lf 13577380161131920359472)) (node (node (lf 7600842271574514024582) (lf 16107462768) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12550824083) (lf 15101272217) (lf 136905574121688)) (node (node (lf 12550627475) (lf 133055537627226) (lf 12550627475) (lf 12550627475)) (lf 12685025441) (lf 106390194929471084095537232) (lf 3195173)) (node (lf 15100813457) (lf 99739700883462732043010058) (lf 136904835915977) (lf 3539297))) (node (node (node (lf 2885804043) (lf 10201096216) (lf 2885804043) (lf 2885804043)) (lf 12684992653) (lf 14698586323) (lf 13651122102529593851954)) (node (node (lf 10403094675) (lf 131953073193006) (lf 10403094675) (lf 10403094675)) (lf 12013854871) (lf 12765570287955625000986) (lf 139104664395965)) (node (node (lf 14832607387) (lf 16242221170) (lf 14832607387) (lf 14832607387)) (lf 11953940565911115726914) (lf 106994141352965631956762658) (lf 3506479)) (node (lf 1482921) (lf 6241755211) (lf 1630361895557480490) (lf 3457387))) (node (node (node (lf 1207006484530044938) (lf 102265185058846) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 11745452199) (lf 14564368595) (lf 68727597867093)) (node (node (lf 10268893319) (lf 13825065027) (lf 10268893319) (lf 10268893319)) (lf 103916399648923) (lf 68725987057749) (lf 8658034801)) (node (node (lf 86441664369572614550765582) (lf 138554572243056) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 13893181639) (lf 65427989127267) (lf 3227973)) (node (lf 15503515783) (lf 1695823) (lf 110016824868412175078228012) (lf 3473779)))) (node (node (node (node (lf 873787397950750854) (lf 3539325) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831894059) (lf 62127843434513) (lf 1925327)) (node (node (lf 113809185431687) (lf 1597603) (lf 113809185431687) (lf 113809185431687)) (lf 16174686377) (lf 66526963769429) (lf 1684412239321120870)) (node (node (lf 1269787) (lf 15369617486) (lf 1269787) (lf 1269787)) (lf 139100906021037) (lf 6510338139) (lf 3490065)) (node (lf 15100813471) (lf 15638077641) (lf 1908841) (lf 3440987))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 123709085524113) (lf 16175145137)) (node (node (lf 82209907429036952849072136) (lf 16912449571) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8929061900174174208146) (lf 136904298930389) (lf 136905574121688)) (node (node (lf 14698373275) (lf 15369764960) (lf 14698373275) (lf 14698373275)) (lf 12617908384) (lf 106390194929471083827036192) (lf 3326245)) (node (lf 417827) (lf 129207314784459) (lf 136904835670185) (lf 3359079))) (node (node (node (lf 5033517067) (lf 123155503644696) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 16309248211) (lf 133605898215603)) (node (node (lf 12013756563) (lf 12482797626) (lf 12013756563) (lf 12013756563)) (lf 1360022) (lf 121510733439131) (lf 139104060407996)) (node (node (lf 846764701211852940) (lf 16913309820) (lf 846764701211852940) (lf 846764701211852940)) (lf 1679561) (lf 8929260084949279064226) (lf 3162419)) (node (lf 1876149) (lf 7315529805) (lf 15772442827) (lf 3309933))) (node (node (node (lf 13758734477) (lf 119857371365406) (lf 13758734477) (lf 13758734477)) (lf 26941189365777) (lf 14832836821) (lf 112434676557187076642734132)) (node (node (lf 1237139) (lf 15033983072) (lf 1237139) (lf 1237139)) (lf 103366643826858) (lf 123709890977997) (lf 3187075)) (node (lf 88521357582479) (lf 13893165191) (lf 65427854876743) (lf 3162439)) (node (lf 3825541159) (lf 12322848423588720623630) (lf 139104127639757) (lf 3162487))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (lf 11879653543) (lf 14027448519) (lf 132507057627309)) (node (node (lf 25840603766799) (lf 128653464518686) (lf 25840603766799) (lf 25840603766799)) (lf 62125695672337) (lf 16443416725) (lf 139104664576181)) (node (node (lf 1253401) (lf 15705071722) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 139103053766861) (lf 3326211)) (node (lf 87971601793166) (lf 5973286983) (lf 13208400238163494748198) (lf 3244363))) (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 62128917192721) (lf 1080992568866095278)) (node (node (lf 113810124955783) (lf 15033720928) (lf 113810124955783) (lf 113810124955783)) (lf 32439150206995) (lf 66526963769369) (lf 66528306077785)) (node (node (lf 50031738740763) (lf 136353267253326) (lf 50031738740763) (lf 50031738740763)) (lf 16980091053) (lf 6375989279) (lf 3359007)) (node (lf 10805780625) (lf 1663051) (lf 66527500754985) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 133050571571216) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 8855446076609906933904) (lf 65428794531939)) (node (node (lf 7674638256168252833928) (lf 113261375242286) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852204085) (lf 136904298930329) (lf 68726792364093)) (node (node (lf 120409073901723) (lf 136354475212896) (lf 120409073901723) (lf 120409073901723)) (lf 680003) (lf 123709823844560) (lf 3244331)) (node (lf 1859747) (lf 129207314768011) (lf 59930565173323) (lf 3211625))) (node (node (node (lf 11476787339) (lf 131951596797976) (lf 11476787339) (lf 11476787339)) (lf 11142112670088899674126) (lf 1744981) (lf 133605831098546)) (node (node (lf 1237015) (lf 15369453626) (lf 1237015) (lf 1237015)) (lf 33539064422427) (lf 120960977617050) (lf 974943)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 1876181) (lf 893029) (lf 3244349)) (node (lf 10846892702916925472774) (lf 13758980237) (lf 62129722712141) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 13893165199) (lf 9298226494919463764140)) (node (node (lf 43432789794827) (lf 138549069316126) (lf 43432789794827) (lf 43432789794827)) (lf 11879702697) (lf 14161600663) (lf 9298276040563618513076)) (node (node (lf 119307817394327) (lf 16643981379) (lf 119307817394327) (lf 119307817394327)) (lf 12685107381) (lf 15101305045) (lf 3482023)) (node (lf 18144022437905) (lf 7047094345) (lf 15638257831) (lf 3490127))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 132505178595529) (lf 13577380161132188991568)) (node (node (lf 7600842263877932630150) (lf 15436374118) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12550840499) (lf 14564368537) (lf 113643749955258445950812216)) (node (node (lf 10671579275) (lf 126458467762266) (lf 10671579275) (lf 10671579275)) (lf 4228341807) (lf 53332555800609) (lf 3490079)) (node (lf 1843361) (lf 58829979639883) (lf 108807751456828358694338600) (lf 3473761))) (node (node (node (lf 1138699) (lf 10939990040) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 63228026183699) (lf 13651122103080490647634)) (node (node (lf 5570256915) (lf 15369355310) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 51133398278219) (lf 14020102025498287898684)) (node (node (lf 12684894363) (lf 15705350250) (lf 12684894363) (lf 12684894363)) (lf 1728707) (lf 1859683) (lf 3408175)) (node (lf 1417379) (lf 8634058123378647646346) (lf 1630362445917470794) (lf 3359083))) (node (node (node (lf 13624500363) (lf 10603487262) (lf 13624500363) (lf 13624500363)) (lf 11879702699) (lf 6241853525) (lf 66528306159669)) (node (node (lf 10671562903) (lf 133053390143546) (lf 10671562903) (lf 10671562903)) (lf 11584834534455803985946) (lf 53332555817045) (lf 8658067577)) (node (node (lf 86440483642843358226989070) (lf 138554169589866) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 56630151012359) (lf 1941733) (lf 3547567)) (node (lf 15503532199) (lf 15906611405) (lf 68727060930637) (lf 3359091)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (lf 58827026571307) (lf 53331750412361) (lf 1974479)) (node (node (lf 96216999387275) (lf 12483584058) (lf 96216999387275) (lf 96216999387275)) (lf 16174686381) (lf 14497136790) (lf 8121147507)) (node (node (lf 972865490711134356) (lf 119860592590926) (lf 972865490711134356) (lf 972865490711134356)) (lf 12685107381) (lf 16980353237) (lf 3244301)) (node (lf 10805829785) (lf 15638012103) (lf 127008828350631) (lf 3342675))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 8633859947400709554314) (lf 132506252353741) (lf 16175177937)) (node (node (lf 1187857) (lf 16241680498) (lf 1187857) (lf 1187857)) (lf 16308986035) (lf 16711885001) (lf 16712106216)) (node (node (lf 14698111123) (lf 136354072559706) (lf 14698111123) (lf 14698111123)) (lf 12617908384) (lf 106389051217826615441096736) (lf 3227941)) (node (lf 1335331) (lf 99740291233316286277107722) (lf 136904835915945) (lf 3162467))) (node (node (node (lf 5033287691) (lf 13087473688) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 16309199059) (lf 134706483716307)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 1458342) (lf 12765570287955624935450) (lf 139104597410012)) (node (node (lf 12684894349) (lf 16643981413) (lf 12684894349) (lf 12684894349)) (lf 1646787) (lf 106994141370980030466244642) (lf 3522863)) (node (lf 1876137) (lf 7315497035) (lf 15906726115) (lf 3539307))) (node (node (node (lf 112709673787531) (lf 10603749406) (lf 112709673787531) (lf 112709673787531)) (lf 11745419407) (lf 14832804051) (lf 68727597867061)) (node (node (lf 1253527) (lf 13826023502) (lf 1253527) (lf 1253527)) (lf 103916399583387) (lf 68725987057741) (lf 8658034785)) (node (node (lf 86441664369572064459407374) (lf 136355683172466) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 15503794375) (lf 57731273482311) (lf 3260741)) (node (lf 8486285992611741450374) (lf 44535523139655) (lf 110016824881924623227781164) (lf 3539315)))) (node (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 62128917192781) (lf 1925295)) (node (node (lf 113810124972175) (lf 13825064995) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 53332287332377) (lf 2039929)) (node (node (lf 32437673615379) (lf 126457662455886) (lf 32437673615379) (lf 32437673615379)) (lf 16980091067) (lf 6510338127) (lf 3522833)) (node (lf 10805829785) (lf 15638143177) (lf 66528037642343) (lf 3473755))) (node (node (node (lf 7305658333200028598407) (lf 15369109520) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 132506252353681) (lf 132507057856689)) (node (node (lf 97316511015049) (lf 16912769148) (lf 97316511015049) (lf 97316511015049)) (lf 3825639475) (lf 123709622493337) (lf 2072701)) (node (node (lf 102815008776339) (lf 126458870415456) (lf 102815008776339) (lf 102815008776339)) (lf 1441952) (lf 123709890961617) (lf 3211559)) (node (lf 811043) (lf 120410282221707) (lf 9150666052579048063176) (lf 3408231))) (node (node (node (lf 9597722763) (lf 10201374744) (lf 9597722763) (lf 9597722763)) (lf 26941189349391) (lf 14698569875) (lf 134156727894226)) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (lf 11946737814) (lf 121510733373595) (lf 1139544861982818492)) (node (node (lf 990879889287708812) (lf 128658296356966) (lf 990879889287708812) (lf 990879889287708812)) (lf 1745097) (lf 8929278099347788546210) (lf 3359035)) (node (lf 1026919682631073954) (lf 7315628109) (lf 15772442795) (lf 3285391))) (node (node (node (lf 918828891648401546) (lf 123155906297886) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688749) (lf 16443449557) (lf 139104933028083)) (node (node (lf 10671546503) (lf 1597541) (lf 10671546503) (lf 10671546503)) (lf 103366643826842) (lf 139103322218715) (lf 3195139)) (node (lf 87421577519247) (lf 15503777927) (lf 65427854647335) (lf 3211591)) (node (lf 7046766631) (lf 12322848423588720590862) (lf 139104127639725) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3473785) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 14027448463) (lf 139104127393965)) (node (node (lf 43432789811215) (lf 131951999451166) (lf 43432789811215) (lf 43432789811215)) (lf 62125695639569) (lf 14564352199) (lf 139104933028053)) (node (node (lf 48929945346057) (lf 16107044931) (lf 48929945346057) (lf 48929945346057)) (lf 68723570860077) (lf 14832853197) (lf 3350935)) (node (lf 87971601760398) (lf 7047028807) (lf 15638257891) (lf 3359055))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 123709085573325) (lf 1974385)) (node (node (lf 113811198828687) (lf 1335397) (lf 113811198828687) (lf 113811198828687)) (lf 63225878454323) (lf 66526426767385) (lf 66528306077753)) (node (node (lf 50031738707987) (lf 138552290541646) (lf 50031738707987) (lf 50031738707987)) (lf 2072765) (lf 1843297) (lf 3408159)) (node (lf 1319065) (lf 50033081294923) (lf 66528037642313) (lf 3375457))) (node (node (node (lf 900803498022609030) (lf 136349106503696) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879686315) (lf 8855446076609772716176) (lf 65428794531923)) (node (node (lf 1812127763) (lf 119858445107246) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 136903761928345) (lf 14020102025498824900700)) (node (node (lf 120409073868947) (lf 138553498501216) (lf 120409073868947) (lf 120409073868947)) (lf 811075) (lf 123709823844512) (lf 3309867)) (node (lf 434217) (lf 8634058124478226456770) (lf 59930565173291) (lf 3228009))) (node (node (node (lf 13624270987) (lf 133051108442136) (lf 13624270987) (lf 13624270987)) (lf 11142112670088899641358) (lf 5973385299) (lf 2007157)) (node (node (lf 17044108140563) (lf 126456320278586) (lf 17044108140563) (lf 17044108140563)) (lf 32439015923739) (lf 120960977551514) (lf 974911)) (node (node (lf 18144022454287) (lf 131957099724906) (lf 18144022454287) (lf 18144022454287)) (lf 1026937276964864194) (lf 958565) (lf 3277117)) (node (lf 10847144904496058220550) (lf 14832771277) (lf 62129722712109) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (lf 15637749897) (lf 936862535504150670) (lf 9298240007367613317292)) (node (node (lf 25840603750407) (lf 11677319203) (lf 25840603750407) (lf 25840603750407)) (lf 11879702673) (lf 14497235142) (lf 9150688575524852891828)) (node (node (lf 119307817394325) (lf 16644595832) (lf 119307817394325) (lf 119307817394325)) (lf 12685107373) (lf 139103322218701) (lf 3514795)) (node (lf 53328528793625) (lf 7047159881) (lf 128108608413863) (lf 3539279))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 114912858284177) (lf 13577380161132188991536)) (node (node (lf 7600842271574581174410) (lf 15704809578) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 16308936883) (lf 15101272265) (lf 113643749955258445145505848)) (node (node (lf 12550660251) (lf 128657491050586) (lf 12550660251) (lf 12550660251)) (lf 4228341791) (lf 53332555735073) (lf 3522847)) (node (lf 10805780625) (lf 50033081278475) (lf 108807751488355205353373736) (lf 3490145))) (node (node (node (lf 5033271307) (lf 95667712540696) (lf 5033271307) (lf 5033271307)) (lf 11879686285) (lf 12470404363979179180050) (lf 13651122103080490647602)) (node (node (lf 5570453523) (lf 126455514972206) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 51133398278171) (lf 139104664527069)) (node (node (lf 14832378011) (lf 16107044965) (lf 14832378011) (lf 14832378011)) (lf 1859779) (lf 63229100089443) (lf 3440943)) (node (lf 1482915) (lf 1679437) (lf 1630362445917470762) (lf 3391851))) (node (node (node (lf 7453250302387237781643) (lf 10940039198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524477583) (lf 7852466261) (lf 68727329415253)) (node (node (lf 10671562903) (lf 136351925076026) (lf 10671562903) (lf 10671562903)) (lf 11584834533905444192282) (lf 53332555817037) (lf 8658067569)) (node (node (lf 86441664369572614550798358) (lf 133057014022256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12027628456416746422278) (lf 2007269) (lf 3178821)) (node (lf 11745419399) (lf 14832738445) (lf 68727060930605) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 62128917192783) (lf 1974447)) (node (node (lf 113809185431691) (lf 1597475) (lf 113809185431691) (lf 113809185431691)) (lf 132503030833297) (lf 14094483606) (lf 8121147495)) (node (node (lf 972865490711134344) (lf 123159127523406) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021045) (lf 16980353229) (lf 3326221)) (node (lf 10805829777) (lf 13490512009) (lf 15503777959) (lf 3359067))) (node (node (node (lf 11208417415) (lf 113259361976336) (lf 11208417415) (lf 11208417415)) (lf 8633913990596238000266) (lf 123709085556881) (lf 16175177905)) (node (node (lf 44533509398543) (lf 16643981347) (lf 44533509398543) (lf 44533509398543)) (lf 16308920467) (lf 14564270233) (lf 16712106200)) (node (node (lf 12550627467) (lf 138553095848026) (lf 12550627467) (lf 12550627467)) (lf 1540272) (lf 106390194929471084095537184) (lf 3260709)) (node (lf 319523) (lf 120410416455883) (lf 136905372803273) (lf 3309923))) (node (node (node (lf 2885902347) (lf 113259898847256) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 14295916691) (lf 134706483716275)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (lf 1458326) (lf 12765570287405265141786) (lf 139104597409980)) (node (node (lf 14832607393) (lf 16644874360) (lf 14832607393) (lf 14832607393)) (lf 1679555) (lf 133606435250403) (lf 3309873)) (node (lf 1482925) (lf 5167996941) (lf 15906726091) (lf 3178861))) (node (node (node (lf 11610988683) (lf 13087522846) (lf 11610988683) (lf 11610988683)) (lf 792729753094504590) (lf 16443416787) (lf 112434528969722038816768052)) (node (node (lf 10671546515) (lf 14631329882) (lf 10671546515) (lf 10671546515)) (lf 102816351084699) (lf 12839492372788973043788) (lf 8657969249)) (node (node (lf 88521357615255) (lf 138554706460786) (lf 88521357615255) (lf 88521357615255)) (lf 13490512007) (lf 65427989127239) (lf 3293509)) (node (lf 1384489) (lf 44535523106831) (lf 139104396091627) (lf 3277173)))) (node (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 90067113590792198824411146) (lf 62128917192777) (lf 1892559)) (node (node (lf 96217938911371) (lf 13825761358) (lf 96217938911371) (lf 96217938911371)) (lf 16174686353) (lf 66526426865689) (lf 66528440393833)) (node (node (lf 50029859659795) (lf 128656685744206) (lf 50029859659795) (lf 50029859659795)) (lf 1548469) (lf 6510338079) (lf 3277077)) (node (lf 123705863954585) (lf 14564270217) (lf 62129454243913) (lf 3490139))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 8855446076609906966728) (lf 132507057660081)) (node (node (lf 7674566190327676371080) (lf 102266258800686) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 136903762026649) (lf 70926889492541)) (node (node (lf 120407194820755) (lf 128657893703776) (lf 120407194820755) (lf 120407194820755)) (lf 1597507) (lf 123709890961569) (lf 3309863)) (node (lf 1368227) (lf 129206375243915) (lf 8855486620552901755048) (lf 3424615))) (node (node (node (lf 11476770955) (lf 15369175064) (lf 11476770955) (lf 11476770955)) (lf 34637770743847) (lf 16309182611) (lf 134156727894194)) (node (node (lf 14161436819) (lf 113262180548666) (lf 14161436819) (lf 14161436819)) (lf 66524279119897) (lf 120410684874907) (lf 1056887)) (node (node (lf 990895282853200012) (lf 131956831289446) (lf 990895282853200012) (lf 990895282853200012)) (lf 1876169) (lf 1876069) (lf 3391803)) (node (lf 1368103) (lf 14027432139) (lf 1062978719843958954) (lf 3375473))) (node (node (node (lf 1171471) (lf 10604027934) (lf 1171471) (lf 1171471)) (lf 26941189333009) (lf 14564368533) (lf 136905641320661)) (node (node (lf 10671546503) (lf 1876163) (lf 10671546503) (lf 10671546503)) (lf 103366643761306) (lf 15101305051) (lf 3227907)) (node (lf 720663361889681550) (lf 8486430125394151096454) (lf 13208400238713586335814) (lf 3293511)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 130307900154029) (lf 3309943))))) (node (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 13893198023) (lf 9298240007368016167084)) (node (node (lf 43433863553039) (lf 133051511095326) (lf 43433863553039) (lf 43433863553039)) (lf 11215841098488869093392) (lf 14564352151) (lf 139104933028021)) (node (node (lf 84628054144109948558278664) (lf 16107724912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1423171021246464044) (lf 16980353243) (lf 3416479)) (node (lf 87421510402190) (lf 4899528713) (lf 128108608643271) (lf 3408207))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (lf 129204227498123) (lf 114912858316945) (lf 62129722695761)) (node (node (lf 6420178585566483398790) (lf 1876131) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225878437907) (lf 15101272277) (lf 113643749955258445950943320)) (node (node (lf 10404369013426299748362) (lf 123159932829786) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 16980091061) (lf 53332690018385) (lf 3440927)) (node (lf 1319057) (lf 58829174317131) (lf 66528037642281) (lf 3408225))) (node (node (node (lf 900812294115631238) (lf 138548129792016) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 1728595) (lf 64329148555347)) (node (node (lf 5570224147) (lf 123156980039726) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 9150593986187708924056) (lf 14020102025498824900668)) (node (node (lf 120409073868939) (lf 15435874405) (lf 120409073868939) (lf 120409073868939)) (lf 1630403) (lf 123709823778976) (lf 3326251)) (node (lf 10773348927599370633250) (lf 8043708269824413548682) (lf 59930564976683) (lf 3309929))) (node (node (node (lf 11476885643) (lf 136349643374616) (lf 11476885643) (lf 11476885643)) (lf 11142112669538808283150) (lf 6241820755) (lf 68727597867123)) (node (node (lf 17044108140551) (lf 128655343566906) (lf 17044108140551) (lf 17044108140551)) (lf 11584834534455804051498) (lf 120410617757850) (lf 778303)) (node (node (lf 34636831121435) (lf 133056611369066) (lf 34636831121435) (lf 34636831121435)) (lf 1630279) (lf 1876195) (lf 3326269)) (node (lf 11745435815) (lf 15906513101) (lf 68726792478797) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (lf 1044931881915957384) (lf 1712209) (lf 1974507)) (node (node (lf 43433863667727) (lf 11678277678) (lf 43433863667727) (lf 43433863667727)) (lf 16174686383) (lf 14497235094) (lf 9298262528114529304756)) (node (node (lf 720660063086346376) (lf 16912449603) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548475) (lf 15101305037) (lf 3547567)) (node (lf 53328528793617) (lf 14027399367) (lf 15504007367) (lf 3162451))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 132506252353743) (lf 13577380161132188794928)) (node (node (lf 7600842271574581174406) (lf 16107044899) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133603213615283) (lf 16711950553) (lf 136905641238745)) (node (node (lf 14698143899) (lf 131956025983066) (lf 14698143899) (lf 14698143899)) (lf 4228243487) (lf 53332287299617) (lf 3178789)) (node (lf 15100813465) (lf 58829174300683) (lf 136905372803303) (lf 3514795))) (node (node (node (lf 1812062219) (lf 102264782405656) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 12470512450370236071954) (lf 13651122103080490516530)) (node (node (lf 10134659219) (lf 128654538260526) (lf 10134659219) (lf 10134659219)) (lf 16443220149) (lf 12765570287955625001034) (lf 139104664527037)) (node (node (lf 12684845205) (lf 16108003440) (lf 12684845205) (lf 12684845205)) (lf 696393) (lf 106993846205060452603936802) (lf 3457327)) (node (lf 1417385) (lf 5436448843) (lf 1630362445917274154) (lf 3441003))) (node (node (node (lf 1155085) (lf 95668115193886) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 7852499029) (lf 68727329415221)) (node (node (lf 10268893319) (lf 138550948364346) (lf 10268893319) (lf 10268893319)) (lf 103916399648939) (lf 68725987057755) (lf 8658067553)) (node (node (lf 86441664369572614550798350) (lf 136355548954736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12027736542807803314182) (lf 1892455) (lf 3195205)) (node (lf 15503581351) (lf 8707854109071898132620) (lf 110016382146554406048989228) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 32438747488267) (lf 53331750412305) (lf 1925351)) (node (node (lf 87420906365063) (lf 1335363) (lf 87420906365063) (lf 87420906365063)) (lf 11879653521) (lf 1777753) (lf 7986896999)) (node (node (lf 972865490711117960) (lf 13825253454) (lf 972865490711117960) (lf 972865490711117960)) (lf 12685107373) (lf 9298167940976811344076) (lf 3457297)) (node (lf 1319071) (lf 14564335817) (lf 1044962122311188646) (lf 3391835))) (node (node (node (lf 13355901063) (lf 119856431841296) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 132506252353737) (lf 16175145169)) (node (node (lf 82209907429036952849072140) (lf 16644333688) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133603213598867) (lf 16711884953) (lf 16712007896)) (node (node (lf 14698111115) (lf 15033213024) (lf 14698111115) (lf 14698111115)) (lf 1540256) (lf 106390194929471084095471648) (lf 3309861)) (node (lf 352291) (lf 113813212455051) (lf 136905372803241) (lf 3342691))) (node (node (node (lf 5033385995) (lf 119856968712216) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 133605361361107) (lf 134706483585203)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (lf 11946737814) (lf 121510733439179) (lf 139104597278908)) (node (node (lf 14832607381) (lf 16912449637) (lf 14832607381) (lf 14832607381)) (lf 1745091) (lf 8634112179769926238370) (lf 3326257)) (node (lf 1876141) (lf 6241787981) (lf 15906726059) (lf 3244397))) (node (node (node (lf 13758472331) (lf 113260301500446) (lf 13758472331) (lf 13758472331)) (lf 1450033) (lf 14295916693) (lf 112434676543674628493180980)) (node (node (lf 10671546515) (lf 15033172035) (lf 10671546515) (lf 10671546515)) (lf 846779546229620890) (lf 123709890978005) (lf 3162371)) (node (node (lf 88521357615247) (lf 138555109113976) (lf 88521357615247) (lf 88521357615247)) (lf 15503843527) (lf 65427989127207) (lf 3342661)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 132507057873101) (lf 3309941)))) (node (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (lf 90068884478223274941366282) (lf 53331750363153) (lf 1892527)) (node (node (lf 113810124955787) (lf 14631067738) (lf 113810124955787) (lf 113810124955787)) (lf 8855234388183685070992) (lf 66526963769417) (lf 66528440393817)) (node (node (lf 32437673615371) (lf 131955220676686) (lf 32437673615371) (lf 32437673615371)) (lf 16980091061) (lf 6376087631) (lf 3522841)) (node (lf 10805829777) (lf 15638012041) (lf 62129454243881) (lf 3539291))) (node (node (node (lf 110510650499207) (lf 128652524994576) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 8855378520966094717072) (lf 1085497268139327664)) (node (node (lf 7674638247921714299016) (lf 11677491246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 136904298930377) (lf 68727329366109)) (node (node (lf 102815008776331) (lf 131956428636256) (lf 102815008776331) (lf 102815008776331)) (lf 581699) (lf 123709890896033) (lf 3326247)) (node (lf 1400995) (lf 129207314800843) (lf 9150634525732254580904) (lf 3457383))) (node (node (node (lf 13624254603) (lf 126454038577176) (lf 13624254603) (lf 13624254603)) (lf 25841409253391) (lf 133605361344659) (lf 134156727763122)) (node (node (lf 1243039680132456466) (lf 119859250413626) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 66524279021593) (lf 120960977617098) (lf 1056863)) (node (node (lf 990895282450497676) (lf 133056342933606) (lf 990895282450497676) (lf 990895282450497676)) (lf 1745101) (lf 827491) (lf 3506491)) (node (lf 56628003282983) (lf 14832738507) (lf 1941613) (lf 3408241))) (node (node (node (lf 17043571204103) (lf 15369224222) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688745) (lf 16443482325) (lf 136905641320629)) (node (node (lf 1302679) (lf 15435874371) (lf 1302679) (lf 1302679)) (lf 102816283967642) (lf 139103053766869) (lf 3260675)) (node (lf 720663361889681550) (lf 1646665) (lf 13208400238713586335782) (lf 3342663)) (node (lf 7046832169) (lf 114912858300615) (lf 139104396091597) (lf 3375481))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231a4bcc4590919 0x17c24bdc8390502 0x25f631586310482 0x25fe20a851b07ed) (w 0x15f24bec56312f9 0x15fa4c0c33f068a 0xd924c1c1b50376 0x1a542be4985872e)) (q (w 0x262640e87b8930f 0x250a391c81d0e45 0x217a4c5c93b0b36 0x128c431498d8946) (w 0x29a4c7c96f127e 0x263449d499180c6 0x200c400498d92c2 0x200440187e09327))) (q (q (w 0x265e1cb84c6932b 0x1d224ccc4b506c9 0x200c3d44749903a 0x1a54353499b9002) (w 0x1c8c3d2499d8b36 0x1ba24d0c171133f 0x1e924d1c7111036 0x207440d49a5903a)) (q (w 0x26a637487a5134f 0x26243ff49ab8a72 0x1a542cd899d0afa 0x1d6e40e875a935b) (w 0x108c41e49af8f4a 0x1c2c3df49b192ba 0x1ffa4dac5831367 0x26de37489a7934e)))) (q (q (q (w 0x137a4dcc3bf09bd 0xf744c249bb88b2 0x26fe40e87dc937b 0x1ba431889c19036) (w 0x27161f783649387 0x5bc4e3c70f0e59 0x1fec3eb49c98246 0x272e1a885f10ee2)) (q (w 0xb5238cc7af0e31 0x7b416c49cd8566 0x27463a487dc939f 0x1ba24e9c2b305f1) (w 0x1c3c41349d5904a 0x1ca24ebc72d0dd2 0xb524ecc74f0fca 0x77416d49db81c6))) (q (q (w 0x108c0c8853893bb 0x2786078849293bf 0x21e24f1c12302dd 0x21ea4f2c5190a3a) (w 0x27964f289270a42 0x21c44f3c21904c5 0xadc00c49e990de 0x20243ac49eb8382)) (q (w 0xaa60e382a90e5e 0x1b1a3acc0ff030d 0xc0e37586730606 0x9fe13f85a70c59) (w 0x124a015c02b0091 0x7ca4f6c38f072e 0x1ee24f7c03906e6 0x165424949f1937e))))) (q (q (q (q (w 0x27d64ec816e93e7 0x27de12382490da9 0x26f24fcc1a10309 0x138c2a2854708e2) (w 0x12dc35b49fb89ca 0x27fe076818493fb 0x21bc500c0ed0301 0x2816388880c9407)) (q (w 0x1eb2503c3251115 0x1f943c44a098f5e 0x255426186b89417 0xcea506c5690ada) (w 0x10dc2a44a0f8532 0x1e2e3d7878a9423 0x267c29b4a138ea2 0x4cc09b8018942b))) (q (q (w 0x4c409a8018942f 0x286e40e87949433 0x1c343af4a1d8f4a 0x2886408875c943f) (w 0x287c3ce4a238e4a 0x224c50b88de943f 0x227c00c4a2591b6 0x4c409a889f91ea)) (q (w 0x203247aca250272 0x244400c4a259436 0x23e400c4a279176 0x224c00c4a299146) (w 0x1c143bb489391b6 0x28b639c83511457 0x1434284842906c9 0x1ba2517c5450a92)))) (q (q (q (w 0x1c263848a319042 0x28ce286850906c9 0xc8c36c824f0671 0x140c1da84e4946b) (w 0x26662558998946f 0x28e644f809f1225 0x24523a7c70b0e9d 0xd9251dca29013e)) (q (w 0x229c00c4a3d884a 0xd241a584de914f 0x290615082e8947f 0x290e2b5856d0da5) (w 0x13ec2a384df137a 0x18c438787e8948b 0x29263f28822948f 0x1d4a087c0eb021d))) (q (q (w 0xa2419c4a4b8e1e 0xd92527c323149b 0x20444074a518a06 0x1c36386872a94a7) (w 0x76a52ac4b70d69 0xa240ed4a57840e 0x256445d88d714b3 0x296c14588d694b7)) (q (w 0x29763b6835094b7 0x297e2b5856d0da9 0x22ee4ac88bb03b5 0x1ce2530c3230671) (w 0x60a382c1c70e0a 0x19ec35a4739813a 0x29661458a5894c7 0xc3419a824505f1)))))) (q (q (q (q (q (w 0x15b433f8a5694cb 0x295e0de86b50d6e 0x299e17d806705f1 0x29a613287490f49) (w 0x230a535c45b091d 0xb6a536c09f013a 0x61a537c1bd0382 0x1252538c13f013a)) (q (w 0x62539c3470696 0x60416a806101b2 0x29d60d080ff030a 0x197253bc28f0669) (w 0x28143c24a798cf6 0x29f640e878494f7 0x20443cb4a7f8f4a 0x258c2d789709503))) (q (q (w 0x2a1650587289507 0x1bac4a14a8787f6 0x1bcc4444a898dde 0x1bd44a14a8b90f6) (w 0x29645304a8d8de2 0x24e44a288c703b6 0x82c0ed4a619146 0x92c35a86b7059e)) (q (w 0x2a461ef8546951f 0xc8c549c2930671 0x6f40e082d2952b 0x130c5068a8f152f) (w 0x6bc19b833b0d36 0x283616382d28987 0x2a6654b8a5904de 0x2a6e437832d1179)))) (q (q (q (w 0x2a6c197832b10e1 0x7bc5068a589537 0x53c0c04a59952e 0x6bc19b80eb021e) (w 0x230c291886e821f 0x2a761e084de952f 0x2a7e44485211265 0x2214550c59b0b01)) (q (w 0x148c4914aa39102 0x27c43184aa59112 0x2204442859b1546 0x223c46080189547) (w 0x29cc5378018954f 0x23cc44e80189553 0x24ec28e8880913b 0x221c2a688829557))) (q (q (w 0x2abe2a6893c955b 0x2ac6556851d1282 0x2ace43f851d1271 0x228e451851d10d9) (w 0x2a8e44486951545 0x2ad62b3856d0cb5 0xcbc13289d902e1 0x7ce0de81f2956f)) (q (w 0x1cae39587af1049 0x25ba55cc9d702e1 0x2a36546893f0de6 0xc2c55dc2ab05f1) (w 0x15a42b686b2957b 0x1c2e38587e2957f 0x18362b583e70c19 0x1ffc3e5c81d0f95))))) (q (q (q (q (w 0x2b0e10c82ea9583 0x1fba562c9d10c59 0x20743f54ac79006 0x2b2e1bc803a9593) (w 0x1faa566cac90fb9 0x1ffc35647eb940a 0x3f407b8018940b 0x2b462b5860a959f)) (q (w 0x249a569c1970301 0x1bda56ac9150a3e 0x199c4444ad79012 0x1fb640887ec95b3) (w 0x193456dcac90ffd 0x2b6656c888a95bb 0x1bde37c86f70009 0x1d2a37cca530fbd))) (q (q (w 0x2b863ae8adf9022 0x2b8e476821911a9 0x2b5428c851b1225 0x1c3e387876095ab) (w 0x15660e185670ab1 0x612572c75b1019 0xbfc4704ae78146 0x108c140863095d3)) (q (w 0x1e12576c6df15d7 0x147443b4785937e 0x148c43d49bf8a36 0xefc4dfc9bf122a) (w 0x19943694aef93ca 0x2bce2fa86d295e3 0x2bd6424851d10b1 0x137c27fc4ff14a1)))) (q (q (q (w 0x25ec562826294a3 0x2b1637386df118e 0x64514851d10e9 0x11ec34648a39146) (w 0x2be6147888495ef 0x2bc257dc2cb0dad 0x21ba57ec64b0bbe 0x20e257fc8c70a3a)) (q (w 0x5142714b018106 0x2c0e1b884fe828b 0x2c1649e851d1105 0x1a32583c7e50fa1) (w 0x2c2636c86d3059e 0x1f32585c2190b9d 0x146c44e4b0d9022 0x18f43044b0f9452))) (q (q (w 0xc043ae82ea8c7b 0x200c3e747078e0e 0x1d7632585d10fde 0x98a3f7c70f05cd) (w 0x2b7c3e649d193a2 0x2b7e18882fc8f9b 0x28c51d85191471 0x1b6251ccad507e2)) (q (w 0xd2c2734b1188fe 0x20243c74b138692 0x1e0258ac76d0f1f 0xec43b687819012) (w 0x199c4924b1786a2 0x28c0528aa69633 0x2c6e13b862e814b 0xd9258ec5e10d95))))))) (q (q (q (q (q (q (w 0x12542478371094e 0x12b41b88492963f 0x2c8e22c84e69643 0x1ef2592c5e10c5d) (w 0x13e41b24b279006 0xd401c84949653 0x2cb623c83649657 0x2cbe1f289ed091e)) (q (w 0x2cc601880390819 0xd92599c3b506c9 0x125259ac4a7095a 0x12fc1b24b3786f2) (w 0x2cee15082da9673 0x10342128b350925 0x2cfe27b8b28967b 0x12325a0c2a105fd))) (q (q (w 0x2bf42e54b4387fe 0x166433286b095fb 0x2d1e2cc86b6968b 0x28f25a4c20b0d6d) (w 0x291c3a94a3d8852 0x291e06c82d48ea7 0x625a5c0f50302 0xcea425c8531096)) (q (w 0x100c2464b4d84ee 0x246428f8928969f 0x75414f833a96a3 0x1f843184b5383a2) (w 0x1c4440686ca96ab 0x1456b876c8e23 0x186c2ab476d86a2 0xb3c3484ad78c3e)))) (q (q (q (w 0x72400c4b578da2 0x29cc5378a748393 0x10dc1b24a6f81fe 0x2d6e07f818096b3) (w 0xb625aec0910305 0x3f44fc8b5f8062 0xacc16d4a6f94de 0x15241f2854496c3)) (q (w 0x11ec30486d296c7 0x10045484b6586ca 0xb4a200c6190796 0x602548c57f03ba) (w 0x2da609e8b6781ea 0x26f62a389bd0a89 0xcda5b5c2b305fd 0xc3417e4b6d8496))) (q (q (w 0x28b651681c696df 0x1ada5b6cb6d0675 0x2dce2a48b718732 0x5ee018817b05b1) (w 0x2dd62a383970a89 0x1b4a5bbc3010db1 0x18cc1b28b7988f6 0x82c14f4b7b8866)) (q (w 0x2df619d86b316da 0x231a2abc5670aad 0x14e25bfc8c30a36 0x27c0c24b818846) (w 0x2e163d787e69707 0x27825c3c1a10301 0x11fc32d4b899332 0x115e22b84e31717))))) (q (q (q (q (w 0x3640308031154d 0x2daa5c6c181030a 0x13ec36b4b8f845a 0x3e408080189723) (w 0x2e564cf85349727 0x2e5e27383df09c5 0x1c925ccc2b30cc5 0x288c0b74b9b9022)) (q (w 0x10d42a34b9d85d2 0x269c3554b9f8362 0x1a4c33389a78dd2 0x2e8e4d485349743) (w 0x2e962678a81103d 0xeb43b64ba78dd2 0x1a41e44ba9874a 0x1a325d5c4e309be))) (q (q (w 0x10fa5d6c2cb0cae 0x150c2a28baf8352 0x2ece1af835b1763 0x1942305c3eb0c15) (w 0x1e52172c5d105ca 0x14c2388c4cf0e22 0x1e5620a83f914fe 0x1225dac5e10b95)) (q (w 0x5b25dbc02d072a 0xcda5dcc123065a 0x2e6c3cb4bbb834a 0x48c2698bb90f2f) (w 0x130425d83649737 0x130625c8b388977 0x1e6a59cc43316b1 0xbe23e8c7d10fca)))) (q (q (q (w 0x14e25acc2cb059e 0x105c0b78bbd933e 0xa40244bbf810a 0x1252024c0c30182) (w 0x13bc26940c186ee 0x2f0e50e85349783 0x1cac0b74bc589a2 0x2e143d6472b8dd2)) (q (w 0x2f1e159865c970b 0x2f262ce841d0c55 0x2f2e29c8a7f07ed 0x2f361fc8a8502e1) (w 0x2f3e46885f511ad 0x2f3a5e8c6f10dd6 0x5b25e7c6f50dde 0x12a435a4bbd977a))) (q (q (w 0x10543154bd38cfa 0x634095886e97ab 0x2f664eb816c97af 0x23425edc2970675) (w 0x2f7e29c8bdd882a 0x7ca5f0c4e91745 0xc9419b4be38406 0x13045e788c697cb)) (q (w 0x2f4446a867d0d6a 0x2f9e0c6884c979f 0x14d24ebc9d71771 0x207c3744be98f4e) (w 0x23044658bce97d7 0x22f454d89d6979f 0xc6c46b49d790de 0x20445f54bed89de)))))) (q (q (q (q (q (w 0x13bc5d14bef901e 0x2fce1878bba97e3 0x207e4078811103d 0xb623bbc77706a1) (w 0xd41694bf583ba 0x14840c689d697ef 0x29243df49d790de 0x23442cd89870dd2)) (q (w 0xacc07f89d68f7f 0x197c42688d50d2a 0x11ec25584a9118e 0x125424680e3166a) (w 0x23341af88c11196 0x206c4d285308957 0x275e2e9865a934b 0x27c631589f10af9))) (q (q (w 0x207e374881f0d95 0x1864460837d0955 0x1c3c41344ab918a 0x285a524c6e905da) (w 0x139c50bc88f1182 0x18aa255c5d50956 0x23442cd899d132a 0x40424745d5919a)) (q (w 0x123c23d89d697f3 0x174c3314bfb8202 0x12ae5fd84aa97fb 0x175646884150ba9) (w 0x2fee3158b850a61 0x25fc5ffc7850c55 0xa6419a4c01882a 0x2f3c30b84aa9807)))) (q (q (q (w 0x125c35b44ab86be 0x1232602c599179f 0x125c603cbf906fa 0x186446184150a62) (w 0x203c40887a71182 0x1bb432d86650d8a 0x125c2464c0991ae 0x30364cf816e9817)) (q (w 0x2a6c0c681231779 0x38c07f884d10de 0x123424a8497096e 0xb62607c8bd0a32) (w 0x2e4c16a4037806e 0x177c2e98c089823 0x13bc28c85f711a2 0x12ac1b285f911ae))) (q (q (w 0x2fea2fbc8cb1182 0x1ad435984970b32 0x304e25786b49813 0x2a6a60ac4af0a85) (w 0x30543484c178342 0x231c4eb88cb0596 0x17e41f583e70bee 0x12ac46588c106ca)) (q (w 0x275e4db899c8bef 0xb4c16a803503e5 0x2ff260dc1d11833 0xacc54d45f78bee) (w 0x3076593857c97fb 0xf842fb84df1189 0x2304255836507d6 0x3022255c6171196))))) (q (q (q (q (w 0x14c22fbc6f50cae 0xb4c52b87a7092e 0x1994362880f1022 0x230c20a85f70cba) (w 0x12ac2ef85d30c32 0x14da2fbc8d10dea 0x13bc2fb480f943a 0x14642fc85fd11ae)) (q (w 0x204623a86b48bef 0x232c2fb836508e2 0x280a2fbc4ab1182 0x14dc08c818902ce) (w 0x1e6c3d586e909a2 0x128c3f2884d1046 0x10543158bfb0fc6 0x1bd428c86191186))) (q (q (w 0x17e446b84ef11aa 0x1a5425584470bbe 0x231c2fb88d50b36 0xd920b3c8cd11a2) (w 0x2304465816708a6 0x23120b3c60f0956 0x59e255816708b2 0xd941f583e70a85)) (q (w 0x59c22984af0bef 0x1f8e46588c10956 0x2d644008c170e11 0x232c3328691133a) (w 0x21ba384c8d50d2a 0x2e7c4174a1d8342 0x20743ee862b0832 0xacc60b86e91036)))) (q (q (q (w 0x231428f87090cba 0x23542cd869508b2 0x230c604c49706be 0x18642eb85470a86) (w 0x2f4425585df0ba6 0xf9c1f585f911aa 0x27064e086e897a3 0x1f8c4688bd102cd)) (q (w 0x18645d847e3919a 0x1f8c1b2847108e6 0x59c25588c11196 0x273454d41678c1e) (w 0x1f8e33286b48957 0x2a6a5e8c1890671 0x166c4c34c1f8622 0x308e14e833a9843))) (q (q (w 0x30960c4818f105e 0xb52613c6b511a9 0x16cc35b4c2981ae 0x19fc156865c9857) (w 0x1dc63b88350985b 0x30be31586f90d89 0x14e2618c6a10d3e 0x185c0b34c338312)) (q (w 0x30d623a86b082cf 0x303c1be8039006d 0x105433188c10566 0xde46886191186) (w 0x4645eb8bbd10dd 0x12545c780e301fe 0x223c1be8019181e 0x12dc42684970a32)))))))) (q (q (q (q (q (q (q (w 0x30de37288c1180e 0x2cac61cc10105b1 0x303a61bcc371877 0x1dc0ac4c0f8566) (w 0xbe454d81970256 0x19fc36480e10602 0x1ba4607865f0cca 0x1eb43d78825102e)) (q (w 0x6428c84ef0a62 0x197a412c88f1182 0x209446b867b181e 0xd9401b85db06fa) (w 0x301c25b84971196 0x230c20a8c371182 0xde61d861911a2 0x241be80f90929))) (q (q (w 0xde4608619006e 0x14da412c67b0da5 0x2f9c4374c0f8f4a 0x6456780e917cf) (w 0x137a074c8c1111e 0xdc46283b90a0a 0xde46588c106ca 0x12bc567c619180d)) (q (w 0xde4608037118e 0xb6261bc12305d9 0x295c1694c3d8072 0x2eec547833a987f) (w 0x125c0c4818d109a 0x20743d285310a6e 0x223c27786e91036 0x28cc4124a8f9196)))) (q (q (q (w 0x1bb437a88d7118e 0x1522620c8c11196 0x6842a24c438342 0x137a622cc4307ca) (w 0x2314623c3b909f2 0x312e10385bc9893 0x19943644c4d8d6e 0x6a44174c4f8d6a)) (q (w 0x6a620784190a8e 0x1b12628c08510dd 0x312c16c4c538cca 0x315e09184d298ab) (w 0x23440b38c41006d 0xacc1168c10806f 0x3cc2634c119536 0xd4262cc48d092a))) (q (q (w 0x1e8c1b487758eea 0x71c2a58737130e 0x19c433981fd0cb6 0x267435686310cca) (w 0x1ebc40387c10fce 0x2fec29885ed0f5a 0x10542cd86950de2 0x23141dc84de8f5b)) (q (w 0x125c3d684e909de 0x18644618b7f180e 0x232444688bf118e 0x23041b283cd119a) (w 0xdc46a88d11196 0x201e29086e88f83 0x261c332854b0cb5 0x200c3ff87bd133a))))) (q (q (q (q (w 0x1bc440d8821103a 0x1a4432f4c5b8b36 0x304454d8abd0566 0x1aec46088cb111e) (w 0x198c16586909823 0x2cac16c4c5d8cb6 0x1ba46088a7501fe 0x1bc4460888f18b6)) (q (w 0x233446888d50d2a 0xd44515873e94eb 0x15fc33882df03c6 0x1ffc3de899d0d5a) (w 0x206c410881d1006 0x22fc4378c11100e 0x1a5437888c9111a 0x31742a588d50b36))) (q (q (w 0x125407f88cb0d76 0x29d41b3836906d6 0x312446688d10a3e 0x301c24b84b1109a) (w 0xf343e086191186 0xdc46588c106ca 0x1ef65c682d88e7f 0x17c4401824116a9)) (q (w 0x1a9c2ea87d51002 0x196c3d986651012 0x223445f854b0aa6 0x1bc42e086411192) (w 0x1054466859b0d2a 0x13a436945d591a2 0x199440e87a50a62 0x1bc44c389ad0f72)))) (q (q (q (w 0x105428c88cd0b36 0xd9c62c45f191a2 0x301c24b85d50be2 0x59c46386191186) (w 0x232c4608365079a 0x1cfc46b803711aa 0x2d8460b81848bab 0x12541be80390066)) (q (w 0x23043748c1f01fe 0x1a9c40088031042 0x230c603851f092e 0x1b4c36c86650c32) (w 0x23040b385d51466 0x166c34a86f11196 0x2334468803711aa 0x294201bc73f11ae))) (q (q (w 0xdc46245d58772 0xd9439f88d70baa 0xb5201bc8cb1182 0x9044e545d581e6) (w 0x17c64cd86a68483 0x16b239fc8230dd1 0x7ee2be858303f6 0x1ba23dcc4af180d)) (q (w 0x183c01b47c1934a 0xfe453f8536806f 0x19fc35a4807810a 0x77407182d89043) (w 0x269614e882e9337 0xc6e091831b1179 0xd424e5c3250db1 0x63c4d24a2b962a)))))) (q (q (q (q (q (w 0x1e763d7879c94a3 0xda3d7c4c10d69 0x11e435a4a7597a6 0x275e4eb88d0962b) (w 0x1efe46686950f7d 0x275e466869513ad 0x11ec567c8c1159d 0xd7c5d74b55806e)) (q (w 0x2fea5c6c5450a86 0x231427787ad0bd6 0x234426f84150b36 0x223445f860f0bb2) (w 0x231c30c88c31192 0x233453a88d5094e 0x1b4c46b84970cb6 0x59c5aa803708f2))) (q (q (w 0x129c60347ad959e 0x1eb430c88c116fe 0x308446847ad806e 0x14243694acf919a) (w 0x1bcc46b88c70d02 0x1b4c46b4b558dd6 0x14da5bfc4e909de 0xc0419a49a99352)) (q (w 0x23545aa87ac97a7 0xde0b3803714ea 0x8ba3d6ca330da5 0x123253ac2ef048e) (w 0x185c01b4b5586ee 0x11c42398bb0806f 0x183c01b861906be 0x60403081849763)))) (q (q (q (w 0x312624382d49823 0x23045d8850f06c9 0x52c17f4c5b9196 0x2ee44374c5f85f2) (w 0x1dac07180fd0e5a 0x1ba41b388270926 0x317c45e8c170f7e 0x234437685450312)) (q (w 0x230c28f88cd0d2a 0x223c4608019118a 0x121c32c82d48e5b 0x186462d872d006e) (w 0x194c3d688d708ba 0x183c46588c102ce 0xdc2a586590bb6 0x305c50c82fe8e5b))) (q (q (w 0x286600388c1111e 0x21bc62fc0851571 0x38c4178a19188a 0x151424984350312) (w 0x147c34a86ed0a86 0x1cb4003837d1892 0x196430c88c3118a 0x194c3d688d70bb6)) (q (w 0x183c4688167006e 0x23045d88365119a 0xdc22c8c5b1196 0x28662cc86b28e5b) (w 0x194c3968c1311a9 0x37416a472d806e 0x1afc5d24bb181ae 0xacc60b89d70dd2))))) (q (q (q (q (w 0x1aec60487090cba 0x125c229851f088e 0x233446888d50d2a 0x135408c82fe8e13) (w 0x200c3cc89d7182e 0x199432b899d1002 0x125c38488d70f5a 0x26f460a854311aa)) (q (w 0x17741d183df07ba 0x2344466844702ce 0x231428f872d0c1e 0x114c1b286191186) (w 0x1c2646588c1006e 0x21ba396cc4517f9 0x3fc16a4799988a 0x200e042816e9003))) (q (q (w 0x5825d2c1ab0a89 0x304407083e914ea 0x6845cf8b530a8e 0x18aa53ac88f17fa) (w 0x22f420c82e70d82 0x1d845cf82b3105e 0x209c40e876b0fba 0x29d437489d71036)) (q (w 0x2e9424b84870962 0x235c46a86950b36 0xa8432b87ad1826 0x231428f88d1119a) (w 0x2304229836508ba 0x12aa360c2111196 0x3114460888f1726 0xfea255cc17045a)))) (q (q (q (w 0x124c3c4876186ce 0x2ae441180e30fca 0x89c61f47898dd2 0x1a5446a82d51726) (w 0x206e46688c1111e 0x1e643c4c0850f11 0x208e417881d8312 0x208a447c3110db1)) (q (w 0x103c21a84ab1036 0x231428f85430a8a 0x1b0462486191186 0x114c1b2870918b6) (w 0xdc0b388c11196 0x12ae30c88c30c1e 0x5ba360cbf705a9 0x12aa384c085150e))) (q (q (w 0x2352255c03708b2 0x23442558c410de2 0x1562255c1670c1e 0x8140154559869a) (w 0x8160e185568057 0x1a3215cc1c10571 0x15b434745578ada 0x156e0e1855a8d1b)) (q (w 0x8ba230c34b08c1 0x6fc118422f837e 0x8d60df82348463 0xf1a119c1bf0465) (w 0xd1c1be43c78692 0x1a2e2b6868a86fb 0xf2a347c56d0d21 0x15ac30443cb8692))))))) (q (q (q (q (q (q (w 0xf261a483c88c13 0x16ea1e2c3490789 0x15a42de45bb8ad2 0x181e2b586068b7b) (w 0x27922dfc5690b7d 0x27c05246919472 0x208e2b68af6814b 0x2eb251cc1c315ad)) (q (w 0x11fc5ab4a758ada 0x87e0db821e95af 0x26724f7c1bd13dd 0x15842d4499d8de2) (w 0x19de2b286768b53 0xeca1b7c33f06dd 0xd041d843b38682 0x16ae2b085aa8763))) (q (q (w 0x19e22d6c5610b59 0x159433a46798aca 0x78e0da81e28ceb 0x17ba2f9c5630be5) (w 0xd0c22645ef8ac6 0x113e1a1844e889b 0x79210ec1b70439 0xcfc1b641e5836a)) (q (w 0x15460dd855086db 0x154a2a7c1bb0a9d 0x15ac31e41bb8376 0x18f62908bb88aa7) (w 0x277a57bc5191781 0x1bc413f49df8dea 0x26b637889ac84ff 0x26f25abc6f51701)))) (q (q (q (w 0x6e415449bd8692 0x2cbe5398b2e8553 0x1e523aec6e30eb9 0x142c5d947958dea) (w 0x2e4e37a8c009703 0x2c7a4f4ca9b13d1 0xd045d44b1f94e6 0x2dee29d8b7a9753)) (q (w 0x2efa5d6c51b1795 0x14645f84bb38a46 0x2ef628e8bbc9773 0x2f125dfc6f517f5) (w 0x148c3844bc18a32 0x2a8e55188808e13 0x125e2c18b0c79 0x1c0c00247018e02))) (q (q (w 0x1bee37d80048e07 0x1237ec6fd0009 0x1cbc0e340058dfe 0x1cbe39881c68dff) (w 0x71a398c733038d 0x1cdc0e347338e6a 0x1cd63b78350838f 0x1a621a8c77306a1)) (q (w 0x1fe434c47378ffa 0x1ba641386e88d33 0x1c6a38bc7e50e2d 0x1dac38f471b8ed6) (w 0x1dae40487b28e3f 0x1a623b7c8090ef1 0x202c3a046999012 0x1bee40586fa8e83))))) (q (q (q (q (w 0x1cd2397c80b0e5d 0x1fec3e247359016 0x1bf63fd86fc8ee7 0x1dc2398c7fb0e61) (w 0x1f6c00247718ff6 0x1cce3ed8732800b 0x1df21a8c7db06a1 0x1e8c38047798f46)) (q (w 0x1dd63d187748e03 0x1d1a38ac7690e29 0x1da43ab47478ed2 0x1d9e3b487668eaf) (w 0x62381c7690e05 0x73400c41bd837a 0x70e0e18018839b 0x620d9c1b30031))) (q (q (w 0x70400c41bf837e 0x72e0e580188383 0x623b4c8970031 0x21b400c477d914a) (w 0x1ece45580188f47 0x623e2c8b30031 0x22dc00c47db9162 0x1fe645680188fcb)) (q (w 0x76a00cc82d0031 0x440ed400b8016 0x5600a81da8023 0x15420edc89903b5) (w 0xd142a74551868a 0x6ee1a281ba8a9f 0x153a1a2c55f0aa1 0x157c0dd454f8abe)))) (q (q (q (w 0x154647e88a68377 0x156a3fdc34d0409 0x159c51c455b8ace 0x202623a8a748ffb) (w 0x70a405c56d15ad 0x22540d941c3869a 0xcf619e87688367 0x76a3b4c8fb0ef9)) (q (w 0xf9c2a941db91fa 0x1df643a87a28aa7 0x1f123d1c9010f65 0x241c3ed47b39212) (w 0x1f6e48687e48f8b 0x623f2c9030ff1 0xd2420040199066 0x1e5628d87948803))) (q (q (w 0x2dea3fcc5211735 0x63c5d94827886e 0x20ce3778bb8905b 0x12aa436c6f11861) (w 0xacc60b44ab8c2e 0x12342018c06912b 0x196c23d847f0a86 0x225e25588c1040a)) (q (w 0x177c2f087ad11ad 0x232c460859b0c56 0x225a44cc4ab119e 0x2304465836508a6) (w 0x22965408786912f 0x196a453c0ff17f9 0x22ae25588c1040a 0x1b1a456c0ff10dd)))))) (q (q (q (q (q (w 0xcc1be48b195ca 0x229c0c28495014a 0x198444a8bfd056a 0x198625588c1040a) (w 0x1972459c0dd0cb9 0x143c2a3472d8e5a 0x2943118433116f 0x197444a8bfd030a)) (q (w 0x814459872d090e 0x12ac44b86611182 0x4400581c08cc3 0x10cc44c88d08e5b) (w 0x143c2a38899881e 0x22ce34a873f0e16 0x2cf247dc5211439 0x21bc5c180a50802))) (q (q (w 0x230428f85211186 0x151a200c8c51196 0x100445948fd87ce 0x3745b18485090e) (w 0x22ce28785428803 0x1a5439f870b1132 0x226429087989133 0xeac20688c28f33)) (q (w 0x5bc26a807d0746 0xacc45e8a1d0246 0x6244ea870d0f3a 0x1e64242854111f6) (w 0x2304102865d0802 0x231444b84ab119e 0x111c46686950cc2 0x100660988d51156)))) (q (q (q (w 0x235c46885ff0f59 0x232c46086eb0de2 0x225c2008c270cc3 0x100433088d5095e) (w 0x14345d24401912e 0x19861af88cb18ba 0x19823ccc3891459 0x12ac44b88c1040a)) (q (w 0x10cc21286228cc3 0x225644a85470f5b 0x10944eb851f1185 0x23ec4eb48998866) (w 0x18fa455c497118a 0x1ffc35385990662 0x184c461851f1346 0x151c45585ff0db2))) (q (q (w 0x317428688951132 0x230410288cb0cc6 0x1994255889706be 0x125c46688d50d2a) (w 0x198646284010cc2 0x168e2d085a31459 0x301a44ac50f112d 0x230444a8543084a)) (q (w 0x198633084af112e 0x75444ac0670465 0x22ca44cc2fb05f2 0x1eb625588970f5a) (w 0xbfc17d82470465 0x1eb2455c00f01b6 0x100433086571892 0x1eb64e0862e8cc3))))) (q (q (q (q (w 0x22f409180851739 0xc04188886f1186 0x6240d082a10c26 0x151c33186d9105e) (w 0x14342ff8b9f0866 0x1bac37888d711a2 0x225c460820511aa 0x22ce37086df0956)) (q (w 0x2344219850f1829 0x23ee33d88d70dda 0x5ba459c8971166 0xeac04284d50f2e) (w 0x21bc46188bd0246 0x68441786130622 0x151c5cf86d90312 0x234428685ff0866))) (q (q (w 0x235437586f111ae 0x111c47d86e10dbe 0x233c20086611166 0x100646288970956) (w 0x232c62e814b0db1 0xf841ee8547182a 0x23041028b9709be 0x12ac22c84f906be)) (q (w 0x2e2a200c8970802 0x11d4331466188e6 0x2a140b748978cba 0x230a47dc3fd1167) (w 0x184446849018c3a 0x29d60b7886e9473 0x230a56bc58f0919 0x2cf628f8ae596aa)))) (q (q (q (w 0x11e42398ad70cc1 0x2b5e2538ad696f7 0x2e0e20086111719 0x23044658ad706c9) (w 0x2c1c39f4ad78802 0x2e2e46788d1176a 0x196c5bd847b1705 0x232c1b2840115ae)) (q (w 0x196c23d8b551182 0x2304465836515ae 0x18445d74ad78802 0x1e5c26a4b838802) (w 0x15145c18542971b 0xd945bd8ad708e2 0x2b5e20088c11196 0x1b5c5bdc2530c11))) (q (q (w 0x100430e8ad69707 0x4a40f881bc95af 0x27e40c082db00c2 0x2e760d58b629737) (w 0xc0419b4baf95ae 0x2ee62878ad69767 0x8445e5c30f05f1 0xfe43c38b0d0b9e)) (q (w 0x2e7c4178419010a 0x17844378bfd1536 0x152c3314bf18756 0x1ef63de8b9a97ef) (w 0x57406782cd01c1 0xb62067c18102b6 0x2fee07d8b9b83e2 0x4a455380fd0f79))))))))) (q (q (q (q (q (q (q (q (w 0xfa425880cf0256 0x2ee45f881990a8e 0x233c460861d1186 0x2ebc56b835f0802) (w 0x2daa3dec4ab11a2 0x5bc2e781190422 0x1e343c389c7161a 0x2ee6042818b07f2)) (q (w 0x1e325f8c50f173d 0x2ee41fc88bd1392 0x2fc441780850316 0x12c4426850f0352) (w 0x233c1d588d10bc2 0x2ee637c86c69393 0x111c1fc88a509a9 0x3f40c2849500fa))) (q (q (w 0x4ac0948aa706f6 0xfa425880cf0232 0x143c0d481990a8e 0xd7c20089c910de) (w 0x1ef44688baf15ae 0x240425588cf0756 0x184420041a98802 0x2c55341a98352)) (q (w 0x197a3dec011002a 0x271c0b849c9888e 0xbe43028894975f 0x225628686d905f6) (w 0x214459c8b307f1 0xf9c4e54bf18636 0x2b5c0d488d70a1a 0x21420c88b29803)))) (q (q (q (w 0x30260d585469167 0x111c5fb4c318a1a 0x30046184bf78542 0x6a656b81a911ae) (w 0x2ff454d8c1f1129 0x23442f0881e912b 0x62c459481f919e 0xad407a82d49803)) (q (w 0x30c627c89ba983f 0x2c342e54c3f87ba 0x31743c3854b1883 0x30c41d1845907f2) (w 0x21420c835f1196 0x20bc30e88c310de 0x225446b85e1173e 0x233c61f85470342))) (q (q (w 0x12ac27c861111a2 0x13e461f8c150802 0x1eb62f087ac8957 0x2b5c0d48c3f1189) (w 0x230c6008a38912b 0x137c08c83a3076a 0x21bc4268459172e 0x2e7c0d081af105e)) (q (w 0x13e42a384ab0802 0x12ae03080a6835f 0x3e4600c101154d 0x12541bd8aa69863) (w 0x6a40d788c4987f 0x22f20d4c89515ae 0x3cc24741af8272 0x316e10182d2912b))))) (q (q (q (q (w 0x2db45be829f0cae 0x147c4804b7d8676 0xdec24a4c61918a 0x4f455380fd18c7) (w 0x137c1dd83b5152e 0x318427c8459172e 0x6a62008ad70352 0xce2200c4af11a9)) (q (w 0x318613b8ad78602 0x206040836b07f5 0x1eea632c36707ed 0x2b3c3628c6794a6) (w 0x1864467854d0bc2 0x13a4603848d06ce 0x234c333847308f2 0xd9428488d70352))) (q (q (w 0x234446688c11196 0x11cc3098c06959f 0xd9423c88d5159e 0xfda567c8c11196) (w 0x17841d586c514f6 0x31ae30b88ce98d3 0x1234461836718d2 0x235c2748b5596aa)) (q (w 0x23142398479081e 0x234c46a866709ee 0xd9428488d70352 0x234456788c11196) (w 0x20bc20c8ae498d3 0x199c2a481b116aa 0x234c46a84e911ae 0x11e463488d10352)))) (q (q (q (w 0x142427b88c508e6 0x2b3c46088cb06ca 0x2cf659e88c495cb 0x2b925aacbb30d91) (w 0x11e45678b3d0c22 0x232c1b284f708e6 0x31043c34acf9182 0x17841d5871095cb)) (q (w 0xd9423f8b148e23 0x2b3e56788c11196 0xfda58ac0ff1535 0x123a59ec62b0f0a) (w 0xc3c19b48ad915a 0xce42ef8b1a9883 0x5b44374b1b8db2 0x2b3e567854498d3))) (q (q (w 0x2b3a636c2770669 0x177c3154acf8356 0x8fc5164c6f8da6 0x1b1c18185a50b4e) (w 0x1f74406862b0c5e 0x31ce15089da98e3 0x232c1b284a7159d 0x19943254acf9182)) (q (w 0x31de3ba87c698eb 0x233a395c0850e55 0x185c4664c798a9a 0x25e04b818498f7) (w 0x15344ce8ac11769 0x11446034ac18cce 0x31fe0698aa698fb 0x21ba640c48f17f2)))))) (q (q (q (q (q (w 0x1a46404c8397b2 0x1144642c4df09c6 0xf40778110990f 0x275a01ec137154e) (w 0xcea077c6670c2e 0x17ac51641118416 0x9dc3184c898bda 0x1a963528c8b8676)) (q (w 0xcec19b824b053d 0x1ffc35286ac991b 0x1a963ff86a70fba 0x2a9a647cbb30d8d) (w 0xce2648c141027a 0x18aa649c293061a 0x17843154c959382 0x326634286b4992f))) (q (q (w 0x2e0e3428b830da5 0xe8c64dc11909c9 0x327e34286d2993b 0x30ba650c3a309bd) (w 0x2e745674ca38cca 0x329616786d8973b 0x8ba653c2cf0aad 0xc3c58a8a9b1822)) (q (w 0x18c413b83390642 0x26742ee88050e16 0x185c46685590b36 0x10cc46883e7081e) (w 0x57406880e09823 0x2a6c5a9830f02c2 0x118458a8c3e81a3 0x33c094812d0256)))) (q (q (q (w 0x12c4608862301a2 0x26f421a83e90866 0x125c465850f0a8e 0xd7c46a88d30cce) (w 0x33e5ce81a9159e 0x14342a383e71611 0x6a446580cf11ae 0x1252067cacf06be)) (q (w 0x294c5aa40d186ce 0x13a4333869317d6 0x233c2f08c8e8253 0x2fac52980ef81de) (w 0x1a4c2a3843311a2 0x2b3c0948667092e 0x4a646a81a911a6 0x4b63698ca70db1))) (q (q (w 0x4b4567850d11f9 0x2b3c28681a906be 0x2e74067812911ae 0xdbc1a7844e819f) (w 0x32c381877f0f26 0x133c2698021009e 0xc9436b412992fe 0x123247ec4e90f27)) (q (w 0x2d4e1b389bd888e 0x286c608c97f099e 0x13a44e54c3f94fa 0x172c11e85f2991f) (w 0xa7431f4ca78ba2 0x1ef646587bc9953 0x2332655ca2b089d 0x32be34a8cad8c22))))) (q (q (q (q (w 0x133a658c60f119d 0x32d62238cb38756 0x183c5408c07119e 0x18441024cb797d6) (w 0x2f9446b4cb98cb6 0x13a45f686d89977 0x2e9e1d58ba697db 0x25fc65ec02106dd)) (q (w 0x192a65fc41507f2 0x177c4e54cc18996 0x172c2a68cac9987 0x17d446783ab0bbe) (w 0x1f0620a87c0995b 0x269c35382010b51 0x264c2a686470b53 0x1f5c65386931462))) (q (q (w 0x112439a87710f86 0x2fac58683ab174e 0x1c0c3bf49a78d26 0x32fc225804f0042) (w 0x133c269897f07f2 0x3b42474ca7882a 0x144c28a8364998b 0xc94663c6d90a27)) (q (w 0x322a664c8cb1182 0x331a645c4150b36 0x332e46588c10636 0x111c6658cc510dd) (w 0x21ba666c4cf09a6 0x14dc667ccc502ca 0x282422384d307f2 0x27545d38a810f16)))) (q (q (q (w 0x133a668c3ab17d6 0xd9c50d8491088e 0x18ac59e80f30fba 0x233c1d58cd10d42) (w 0x128c42685df02ce 0xeac6664cd3882a 0x18aa666c617119e 0x172c65f897f0ae6)) (q (w 0x268c586878b0fba 0x32fa66acbeb13aa 0x335434a86a117fe 0x177c0b388cf0756) (w 0x234c46889cb093e 0x1cd43bd852909d2 0x126445f88c909da 0x1a4c4ea4bff893e))) (q (q (w 0x32fc1a28ae499ab 0x1cd43ba877b0f6a 0x2de623c8b7895cb 0xb9426a4cbf825a) (w 0xfdc3bd8cbc85cb 0x127c294873507f2 0x104c20889a699af 0x7f435449a78a62)) (q (w 0x153a66cc5a70c62 0xb0432686a90b36 0x1ed466c81c7057a 0x1b242f685eb0eea) (w 0x1c2c24f84990d8a 0x1f04563899314a6 0x199c5188beb0e7e 0x1b122f5c4150d26))))))) (q (q (q (q (q (q (w 0x199c2f58cdb8bc2 0x1a4c5f58a5309de 0x22fc44688d51976 0x69442645eb9192) (w 0x33760c485390946 0x105466a8a090bd6 0xc9419c45eb91aa 0x18bc670c27719bf)) (q (w 0x339609685df19c7 0x1182673c1f7038d 0x33a6249848d01ae 0x294c65d866716a9) (w 0x2d5646a869317d6 0x1b1436482430bdd 0x105c0d1882e8487 0x21345aa81890a6e))) (q (q (w 0x235466a8a090946 0x8042f481c68bdf 0x1a9c36286c90582 0x11243338ba10eea) (w 0x183c4678ba7134e 0x17bc29884130822 0x2fac504899314a6 0x22fc4648cd51462)) (q (w 0x234446a8693111a 0x111c26842018bd6 0x280c66285ef8232 0xa7419c49a790de) (w 0x20bc66ac32516ab 0x235a675c1890322 0x235a676c4ef191e 0x11d46034cad995a)))) (q (q (q (w 0x2c24369835b16f2 0x232c4608cad0c22 0x2c3446b864107e2 0x13a446a869317d6) (w 0x17ac468820109de 0x17ae2cd8c7a8403 0x334438588cf0c56 0x2f925bcc4150e7e)) (q (w 0x3cc2494cad8312 0x1a54466837319df 0x125c2ef8cd316f2 0x23325bcc4a3109a) (w 0x334e30b8c8b9916 0x28243858cdd119e 0x125c4ea873f19a2 0x234420a84a3109a))) (q (q (w 0x6244074cf191aa 0x213424b8cbb199a 0x203e46b88d50946 0x203c666c3730925) (w 0x33c434a88cd01e6 0x804469849716f2 0x105446a84a3109a 0x1784635480f91a2)) (q (w 0x33c434a886d119a 0x234420a88d5101e 0x4743c8844e901f 0x3314269835110de) (w 0x33442238a810822 0x23241d58ba717d6 0x128c4268cb1117e 0x203c24b849f0932))))) (q (q (q (q (w 0xfda436c8d50402 0x21b25bcc3f9197a 0x203e40788d5195e 0x1e52436c37b13c1) (w 0x185c46783ab0252 0x1e944668a7d1436 0x10543e085310d2a 0x80446a888d117e)) (q (w 0x17fc46b4129901e 0x118c23483650d8a 0x27862ef88cb1182 0x21341fe84b5199d) (w 0x235c4668ceb0ae6 0x278436286a70c22 0x104c2088cab08d2 0x134c2e585310196))) (q (q (w 0x2c34529878b1412 0x2e8c22389931502 0x2e9c5188beb13aa 0x177c30788cf0756) (w 0x23424f0c8bf1192 0x32f60948cb18c1e 0x11a435385991951 0x104420b8cab105e)) (q (w 0x14c4065840f0826 0x264c5408a0909a6 0x2e9c5188beb13aa 0x278465e88cf0756) (w 0x80446a88bf1192 0x11a609488d1101e 0x23522aac55518b9 0x4a44688469195e)))) (q (q (q (w 0x113c1a78b788253 0x1437d87910ef6 0x133c02780210196 0x286c1fb83f909a6) (w 0x113e29887a514fa 0x335c234c3ab18d5 0x1c2c315859b119a 0x14a44ea873f0f16)) (q (w 0x13ac27688bf1192 0x331464147918bbe 0x31e22384cd018e 0x21bc0c980ed02fd) (w 0x31c26a8119023a 0xdac03e80510e06 0x173c66b83f707f2 0x27545408b0d0f16))) (q (q (w 0x17d446783ab17d6 0x22342ef879111a2 0x14ac24b84ef11ae 0x232424f87770a52) (w 0x213427584ed117e 0x235c27489cb0946 0x31e09488d509de 0x33342778bff11ad)) (q (w 0x3cc30888cd092e 0x21340638695119a 0x4a410088d50946 0x1ab41618676818f) (w 0x282466e8cba82ff 0x2354468841513aa 0x196a161c12909de 0x1844161467788a6)))))) (q (q (q (q (q (w 0x19de34086768f23 0x33520bfc17f0d4d 0xfdc20b882f034e 0xd443fa817f0ae6) (w 0x172c33b836506fe 0x17fc46782050756 0x232c46085df0bea 0x13b446988bf1192)) (q (w 0x264c27788d709d6 0x1e2c5f58b0d1462 0x1e444e588cd13aa 0x235c27488d50586) (w 0x31c100812909de 0x1a0646a8caf0587 0x23244668ae518d5 0x1a0c32e4791917e))) (q (q (w 0x1e424f0c2ad101f 0x177c466837f08d2 0x14e40c48cba8f23 0x169431587e71412) (w 0x59c46783ab15ca 0x22fc46485df0f22 0x13ac276820111a6 0x1a54063812909de)) (q (w 0x234420a88d50586 0x31e0948ced0d02 0x4a61eb83d107ed 0xd7c0b3c60f1755) (w 0x18fa100c8c1025a 0x7438142c3934a 0x761fd83f700a6 0x16a651889930b51)))) (q (q (q (w 0x80436984750259 0x1cd43e185a88403 0x18bc11f86c68b53 0x193415d81c70bda) (w 0x16943ba87b50a9e 0x199c5d08cd90d4e 0x294c5188993158e 0x153e39f870b17d6)) (q (w 0x31c4160823f060d 0x1a063338ba10d8e 0x1e4618f82970f79 0x13d23dac3db19c5) (w 0x1ed427ac7710f42 0x192c066844c8f43 0x2664640444d8c9a 0x137c27183c30772))) (q (q (w 0x2a9a3dac8cb1182 0x137c272845b026e 0x2b9618e8010934b 0x308a5ffc0f10929) (w 0x105c4178c71834e 0xfdc02983b29907 0x15cc2a6805387f6 0x1e0c3c78c83089a)) (q (w 0x1a9c2d0877114ba 0x2b1c45f88c90cce 0x27543c58a311326 0x2f22d0c4f109e6) (w 0x21340d1899907c6 0x1c0c24a80e5005a 0x5b403e808b01c6 0x104c296877702de))))) (q (q (q (q (w 0x232446588c1081e 0x13c4279888d117e 0x2ffc426401b8036 0x14e41fb818d06ce) (w 0x3204416882f0036 0x1a4099886f154e 0x138c1d18119025e 0x6e274845909be)) (q (w 0x10542d485a111a1 0x13cc45f88c90826 0x23322d4c66709e2 0x234c46a86110b42) (w 0x27543c58a090036 0x31c46286e9138e 0x1d8c340862e8b43 0x16942a787710bc2))) (q (q (w 0x16a42d088d1133a 0x6c46986670d4e 0x22fc46484f309e2 0x31c46288d5111a) (w 0x264c37489c71346 0x1e2c5f58a531462 0x1cfc38589d51412 0x19a41d384f48a9f)) (q (w 0x23342a6864b0b96 0x11441b2837f0c22 0x17fc4678bab088e 0x230410085df0bea) (w 0xfc445f88c91196 0x28c456384e911aa 0x153c46b8beb161a 0x13d632080c7118a)))) (q (q (q (w 0x232435385a50f41 0x1c2c5188993117e 0x14e40c488d70e7e 0x1e4a2d0c9d51412) (w 0x235c27485a10cca 0x118c67245a1882a 0x105429c81890b42 0x235432084f511a2)) (q (w 0x1c2c4ea8a0909d2 0x31c2a788d70e7e 0x2eac2ff8ca889eb 0x1fdc0bf85990c1e) (w 0x22fc46488c10eea 0x168646b88c509d2 0x131c01681a30179 0x38c1ac83e3092a))) (q (q (w 0x5bc0b68bab00fa 0x4bc553886f0c1e 0x20bc2d084630266 0x104420b852d11a2) (w 0x23042078413082a 0x46429288d507e2 0x138c26f80691902 0x2314469845909d2)) (q (w 0x3f40788be6805b 0xd9c24a80bd81d2 0x1a4016853907ee 0x116426f84e30746) (w 0x28242a784f511a6 0x27544e389930f16 0x231427486e91462 0x404631402d818e)))))))) (q (q (q (q (q (q (q (w 0x12542c982d681d3 0x2a9c06c80f90cc6 0x137c271806901d2 0x1a4c46688d308b2) (w 0x13a446a802d0d2a 0x2e22016c0c7118a 0xf0c1b28aa706e6 0x68e46588c10772)) (q (w 0x335c1d1886d1349 0x126445f88c9119a 0x13a424b84a3109a 0x2e2422d8aa685af) (w 0xee446588c10f6a 0x3c44d244f58786 0x14c1b3849309ea 0x14a416b854d119e))) (q (q (w 0x22fc46487710f06 0x128c426849f0932 0x13cc46284e9092e 0x2754563878b089a) (w 0x199c52e878f1462 0x127c45f88c909e6 0x41b740f18932 0x1dec3c183b300a6)) (q (w 0x127c39a877119ae 0x2692000c5290932 0xf3409483671712 0x1ed422d81a30002) (w 0x232446588c10b82 0x321c251884d117e 0x13a44628497119a 0x38c0768c688003)))) (q (q (q (w 0x19442e48a488347 0x22f45ec801d054e 0x2a9c648814710de 0x68c249836706f6) (w 0x1394223845b0232 0x1ddc66b83a309be 0x13a444688bf1192 0x14ac24c849f092e)) (q (w 0x271c251884d0a52 0x1e2c5188ac70dd2 0x87200ec8cd13aa 0x193c3a081c7054a) (w 0x1dec3bc80510472 0x173c22386a30b4e 0x18ac31783f916f2 0xf341ed83d11756))) (q (q (w 0x234400088cf003a 0x232446088cd0c22 0x14a424f83f1111a 0x2fac5868a31158e) (w 0x1cfc38589d50f16 0x231427488d5005a 0xf6c1204001818e 0x166c00ec62b0c62)) (q (w 0x22fc46485c11962 0xd9c249405191aa 0x46435181a3130e 0xe8c22384e50c96) (w 0x177c2ff85cb1756 0x23544608c87025a 0x233c2a68641092e 0xf6c1e885ca8347))))) (q (q (q (q (w 0x271c0d188c48483 0x28c45638b270dd2 0x339a0d1cbeb161a 0x234431586310bca) (w 0x19ac351857f0346 0x1dd452e878f089a 0x144467854d0482 0x2b1c586870b0002)) (q (w 0x28c45f5873f164e 0x22fc46480f111ae 0x31c27483f1111a 0x14a42958499093e) (w 0x235401684a3109a 0x14622c8c848003 0x14446986930001 0x2354274802d092e))) (q (q (w 0x1f5a000c0c7118a 0xc045aa402d8ee6 0x6245f58a530d92 0x1844307820481e3) (w 0x234c22c81a38cb6 0x230407886650cce 0x17fc5d540f19746 0x141c153c8c10402)) (q (w 0x233c2a6864b088e 0x23345188ac70c1e 0xf216bc6410c22 0x26641d184e5029e) (w 0x177c2ff845b0b96 0x230410082a70dae 0x33ac42681891196 0x153428388cf0c82)))) (q (q (q (w 0xb5c332860f119e 0x2fac5868611119a 0x12d42ff8cc8807b 0x213446080511756) (w 0x32a20a7c45919d6 0x81432d814f0d9a 0x184435385990c1e 0x116451889931182)) (q (w 0x53c33281a2829f 0x235c01e88d308b2 0x103c20b882f01e2 0x27545d18a090a62) (w 0xfc446087c111a2 0x31c462800111aa 0x15541ad8036807b 0x1a7436240f19196))) (q (q (w 0x3c446785e10c56 0x1eac3d3870b14a6 0x32bc46884150a62 0x1a5446680010d76) (w 0xf434988d308b2 0x3c606388c511aa 0xd7c1d18c6518b1 0xfc45d584df06b2)) (q (w 0x1e9453e86170a0e 0x184446884150a62 0x234c22c80f111ae 0xf434a8693119a) (w 0x231429288d51182 0x225201ec001018e 0x1f6412140f1892e 0x62419b414f8eea)))))) (q (q (q (q (q (w 0x53c20885370347 0x127c45f88c90b82 0x1b2418086250932 0x28ac226414f8cce) (w 0x53c467854d0bce 0x2b1c5298a090d8a 0x23345188beb13aa 0x232446986670c22)) (q (w 0x53e24c849f117e 0x53c100c4591129 0x31c46284970002 0x235401e84a3109a) (w 0x128c078884c829f 0x15f41b38cee81e3 0x111c32586a30487 0x128c426849701e2))) (q (q (w 0x2b1c30888cd0a9a 0x183c4678a31164e 0x3c646a803d11a6 0x235c078850700a1) (w 0x31c4628497029e 0x334c46a40f1807a 0x14dc0c4873f0e16 0x105400089d51412)) (q (w 0x336a0a7c0f111a2 0xe8c4d242a78cce 0xdec1b9897f09fe 0x33bc46588c106ce) (w 0x213406388c5092e 0x27543c5803d0946 0x53c46782a711ae 0x23445f58a5311a6)))) (q (q (q (w 0x322c46a800101e2 0x62439f870b11aa 0x44ea8a090a6e 0x53e07888d1082a) (w 0xe8c16bc1371645 0x123405e836712fe 0x14dc0a78459091e 0x10544ea878b1412)) (q (w 0x125c00080f111a2 0x601e80c7118a 0x4349820111a5 0xf424b84a3109a) (w 0x646a80c7118a 0xf60a383c309c9 0xfe2063c02f154d 0x195c17d40f18746))) (q (q (w 0xacc32f414f8dae 0xdbe60d868e8403 0x124a1d9c0e30929 0xdd4249437b86f6) (w 0xf6e1ba836487a3 0x197225aca1502d9 0xbf2295c683055e 0x1556116854f826a)) (q (w 0x1ef22c9cb390a8d 0x37445545a18556 0xcdc0ab81168b53 0xc3411282fc822f) (w 0x164c253854482af 0x10dc2198ace8b93 0xe3c67446818a86 0x12b450846a386b6))))) (q (q (q (q (w 0x6ac2e44741819e 0x446388cb1182 0x13e429e87408ec7 0xfc45678b9d0ec6) (w 0x28423a0c001118e 0x231c3a084ad0356 0x125c07747418002 0x294c46886670a8a)) (q (w 0xfe2077c69317d6 0x21bc0428803193a 0x231c07781890342 0x27543c5870d0002) (w 0x235c46988d50d26 0x3be3a088d10832 0x20bc07781ab019d 0x231c56783f1173e))) (q (q (w 0x14f45ce40ef8002 0x2b3c07784f9019e 0x33e00088c707e2 0x446381ab16e9) (w 0x13f446340ef819e 0x1522077c0ef0002 0x3bc0d586a38d46 0x446380cf095a)) (q (w 0x1a9424e884c819f 0x48c0928a031752 0x3be08c888d1192 0x3bc45e830f0671) (w 0x133c040863104ee 0x2a043c5870b09a2 0x2fac4ea873f1346 0x231427486950b36)))) (q (q (q (w 0x3fc62883f881df 0xeac267879b1416 0x3bc4668617119e 0x12342238459118a) (w 0x10e41c789ed105e 0x152427488d1081e 0xdfc46a85451422 0x33c077c1a9095a)) (q (w 0x231c0d58001118e 0xd7c09640cf8002 0x151c567812587ce 0x12b4351474196ea) (w 0x23043a08a3309f6 0x446380cf1196 0x1d062ff812c8d47 0x1a8c00081ab118d))) (q (q (w 0x6843c4886e8d47 0x1dce15982d28ec7 0x446380ef0d45 0x12b402886a281df) (w 0x446386a30352 0x10e43b1882e8f43 0x1a8c0d48543081e 0x3bc0c48001118e)) (q (w 0x2141d58bcc8ec7 0x185c417886f119e 0x103c21c80e301fe 0x23341b985430926) (w 0x6a446a87630d2a 0x62400088c70d46 0x12b43d088c501de 0x1a8c00088c70352))))))) (q (q (q (q (q (w 0x33c00088c70a22 0x33e63686308003 0x3be282850106c9 0x14063988743043d) (w 0x31ea351c0fd06f5 0x64441747638d2e 0x60c05e884d0122 0x62443781811406)) (q (w 0x1e8620a8cb08123 0x16aa021c043022d 0x4bc569411798ee 0x172a3ebc0ff0f6b) (w 0x1f5c46247d98d7e 0x19406347d790de 0x138c272818301ae 0x2bf2063c12f0f6a))) (q (q (w 0x138c27284470746 0x20b620a8a388f6b 0x1f242d5837f01dd 0x7fc11f866f0e0a) (w 0x18ac31786c50d96 0x232446588c10bc2 0x294c3d5870b111a 0x1f2627485370f4e)) (q (w 0x21b6437812f0121 0x22ae0008bcf0f81 0x61c249807d0ec1 0x12cc25483649407) (w 0x124c22d8c00942b 0x14e2515c367091a 0x12dc24b884d031a 0x2bf6080837a95a7)))) (q (q (q (w 0x2d325aac5af0d6d 0x62419d4b4d8312 0xf0c51583f6973b 0xbac0d74a2b8746) (w 0x14da0d7c1190d86 0x177410881af173a 0x177c13b8a2b09ca 0x1adc2cc862b0c62)) (q (w 0x282c5f58a2111ae 0x2754504873f0e16 0x234420a88d30d2e 0x105456980010c1e) (w 0x231c000860f11a2 0x28242ac88c50fae 0x185c466869713aa 0xf944c241af91a6))) (q (q (w 0x16d435b46c388f2 0x28ae2d886b6930b 0x2b4e46588c101de 0x3ba5cec68d0d69) (w 0x634417884d0086 0x282429b8189031e 0x1a5c3e089d5092e 0x234420a8617119a)) (q (w 0x234c46588c10c1e 0x1f5c0d784e9118e 0x17e41b24043918a 0xc9426284bd0db2) (w 0x282429c818d109a 0x232c460841513aa 0x1ac20d7c4970002 0x742cc857318ea))))) (q (q (q (q (w 0x2f429c85370936 0x1234249884d088e 0xfdc1b3836909ea 0x22fc46483a30786) (w 0x7620a86970b82 0x1f541c6897d1791 0x14c3c187810ee2 0x11ac24983670252)) (q (w 0x14e40b6853701c6 0x139408c8cad082a 0x170445f88c9003a 0x282c5188ac70d76) (w 0x2824386873f0e16 0x1a5c30788d113aa 0x18aa00ec001118a 0x4a62ef8053968e))) (q (q (w 0x183c46881af0039 0x234c30b88cd0d2e 0x141c02187d7118e 0x5c200ec8c50086) (w 0x214021c0b9020a 0x69c4268277105e 0xc0419b8bbb066a 0x435a86650d8e)) (q (w 0x294c3f4871b138e 0x7fc08b40b98fbe 0x2e4315862f071a 0x14dc29c84f109e6) (w 0x15bc34d88bf1192 0x2e600088d7082a 0x1adc249858d05b1 0x4160c6884d01e6)))) (q (q (w 0x2e43d5870b00a5 0x2d544688415020a 0x4cc27140538002 0x26941dd8aa708b6) (w 0x23442f080528173 0x14e00088d716aa 0xd9c2428ca11759 0x7c405c4117892e)) (w 0x28542cc81170b2e 0x14e43d5870b0c56 0x125c00088cb1182 0x1af882a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74959820859557094407782446),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,2158003676138219801562566651674430962542001429546629840942),(14,40213913793400293893683261419383406638),(21,109962371203209),(22,2990441),(27,8966176081197418266670),(30,1058466873409495179),(33,3189376806225323373304488776745499767196491790),(36,515043509127709532471063355532),(40,8966108532151883776046),(41,2810208351814578805382497021371291756969443359),(64,100949106390483070995275783),(72,6420160545322940243998),(75,720663361621205127),(82,932332543839166510),(92,8117553793462216736814),(94,6420147057067469160481),(96,127007687565462),(99,8117553776418847186990),(103,13577650385356503973968),(104,14094090311),(116,15503868039),(119,1026942225773822146),(120,12323339323644752551950),(130,616563962999979241241693134879),(135,123705729687688),(136,15637749920),(139,4462672396132142584577854215413792),(146,9335169527060293624013),(148,111230362950566458963140688),(150,9335169527061367455956),(162,990912328639144083),(167,76473524199153047258488986),(171,129205167038618),(179,72845898185577620919910594),(189,87421577453703),(191,62481261175213735669985597362130321492),(209,1540129),(212,1094498417932353582),(215,1416195013135629878854745859112058130517580480816523624480),(217,80273610948643),(221,194621209395299),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(241,1324083581899038726),(242,1324114368224616454),(249,1035923583082487942),(253,59822521210100598451387586619736916038),(256,134156727763131),(258,128658297348290),(270,10994520702001000833034),(271,10994736874783114616842),(279,837765199746654346),(280,1053944579064430763),(281,1053937981860438154),(282,1053944578930204810),(288,1630361895557636173),(289,108206830538064774816391266),(319,13577348635934796931113),(339,940873120095347694268727517276),(340,34458075442046894512341010),(348,1089973376486105234),(353,72846488539933673120972816),(363,133605361270923),(370,4126130648086971226868596664368570614302720059),(385,14020088512500382261301),(397,76471531743561523539468315),(414,80273610948675),(418,194621209362531),(424,14794739153262386675778),(438,1468216364308684806),(439,76171477324290564715593902),(445,127008089751687),(446,1035941177416278150),(472,12175256455500821782538),(473,14094483479),(482,1053962173398221003),(483,981897982156300426),(484,1053955576194228362),(485,1053962173263995018),(488,118760745910407),(493,8412670172896100368519),(512,1013429224847900718),(550,916177787656892921771339759700),(551,11693284379974864091114642612482516949436161605666),(555,1094498968963555482),(560,1089990970819895442),(564,8523179438422056591406),(597,6420178591613864501382),(602,21269615559050743809752956564605714454),(605,8412728726838417309849),(608,9187505493132019597506),(609,16711950489),(639,9335079443522806939842),(640,2150183021712667094620374800023562),(649,1139536064882999490),(661,1139544311555645621),(679,103366643761291),(680,125903880405126),(681,1067481768574460076),(682,129205234262155),(683,1117027414004367540),(684,16242229475),(685,133056612294850),(713,72846193360509895997669536),(720,6899888523569727340590),(721,20106703344301110340738612848971055138),(724,1053958323832209555),(725,13282196222757367775272),(726,13282196226605859799080),(733,1117024664621465800),(734,1080992019110232232),(735,1117020816129196200),(740,8892357587952868016288),(746,1458329),(757,8670753407506689368110),(759,12766097243746845032539),(760,106692426492474328196382808),(761,13429788193594314162220),(763,71637267540893067799756994),(771,1135039063399415980),(772,1080994218401956012),(773,9298226494919463903404),(774,1135039063399211180),(798,10551947470165694996502),(816,133605831188693),(826,13724918087124272185396),(827,139104530219221),(828,13724936103172250435636),(832,72846082657525254029574190),(837,1135043461982863540),(838,1135041812513849524),(839,1135043461982617780),(840,1008926173097484383),(844,1751966233731678310),(849,127008089825415),(850,8356748936207150407575091968409680),(864,1458311),(865,1026942225639678146),(884,1945625415687847998),(891,14351864145614343323654),(892,3121521),(893,14499438098204019736582),(894,14647012050793696149510),(895,14315123789751604543522),(896,14942159955973048975366),(897,15089733908562725388294),(898,15089887040847405711394),(899,15385435771892159299610),(900,198094285153421644000561152017),(901,3481969),(902,3514655),(903,3547451),(904,21270183513565901537836806884918157372),(906,3350797),(907,3481873),(908,3514641),(909,3547409),(911,3547417),(913,3383583),(917,2596440611529356789758327236280337),(918,68915929865480813025755282),(919,14499591230488700059682),(920,14647165183078376472610),(921,14794739135668052885538),(922,14499591248083033849922),(923,1819520228142235750),(924,788217906391629963),(927,1909596618668884030),(928,76473708765689470978261197),(931,3350827),(932,3383599),(935,3481903),(937,11179303431549678649392),(939,3350833),(940,10671571086),(941,3383611),(942,287236849679566781135001829418),(944,12323321309246243069966),(945,1058441577930580014),(947,3350845),(948,80273610948709),(949,3187043),(950,2028448957264014187361744988487686),(951,3187015),(953,16308986022),(954,14942313105852063088706),(955,15052993570294320398402),(956,3318087),(958,711649014735487006),(962,3023183),(964,35891752326804257962162614788631552017),(965,3514703),(967,3187027),(968,76471531757117960610783278),(969,16980541660),(970,34155733486843123370377230),(971,2842911),(972,16617155289764583561958767352223170594),(974,3514715),(976,8670753394310402138158),(977,1035908187906162790),(982,2596457949944716284063034502529072),(983,9187577552375861838018),(985,1089951383434608754),(986,61484137663793039905343292652800270434),(988,75264118786709951224545474),(990,810743601982406702),(991,39881505258598139833405193757630382126),(992,2596440617272418659862646610321470),(994,1080944184179867760),(996,1354889949276294114098590523282843652591123599371985600544),(997,3383659),(998,2973999),(1000,2974043),(1003,95663551791134),(1004,109412398888122354550677578),(1005,1116972981198831736),(1009,16711876725),(1010,1053922586415644778),(1013,3121523),(1014,3416435),(1015,15975159623998677336106),(1020,27808651491856696322809878),(1021,15705358563),(1022,15235301551),(1024,1458335),(1025,708130115142863265445177409553),(1027,21269615559050743809829540848082346001),(1028,136355885244595),(1029,136355885326525),(1031,1139544311555596466),(1032,136903694917843),(1037,4929207435027024464765807382945838),(1038,20554775534507718444401360282605034339269970608145),(1039,326709955692433855182855488555710415339566),(1040,136905506881717),(1041,1117027414004408500),(1042,1139547611231781084),(1043,76473450448213247966978242),(1046,8523179441720725725230),(1049,37783285731457754703839264),(1061,684627416971264024),(1078,8080457583949347299358),(1095,139104060407995),(1097,837749804301860922),(1098,14497235097),(1099,133605831123122),(1100,8633923006042501169326),(1102,927821796849270862),(1103,981864992377716826),(1105,8264852994036614611039),(1106,2842959),(1107,1094473127419895871),(1109,315810949807979833286665953362888003928110),(1110,972892979910262814),(1112,11622025295916583190588),(1113,2292145041819039744150326808363025),(1115,123709018448032),(1117,1135006073687965820),(1146,85221144477754),(1149,1906742119637174596216205915406350),(1150,16980541533),(1152,127005270589486),(1212,133605361385670),(1213,8264925050529462878257),(1215,12322934001327489499206),(1216,1612353544764842051),(1217,1612353544764842019),(1218,136905372664009),(1219,13208413749512468447302),(1220,3383655),(1221,9150621011627119288416),(1222,9150621011629736509529),(1223,9150666047626010296409),(1224,6420237140058287759494),(1225,3449209),(1226,3088753),(1227,9150593986187708997784),(1228,1026940025743884441),(1229,319511),(1230,13872496542763753201752),(1231,2892063),(1232,106691171848117653227094030),(1233,1860057022767808574),(1235,57493492249023496613125224299023941662),(1236,316948316947827721182359568416),(1237,316948316947827718983336312864),(1238,36574286196931022469922886),(1239,2892091),(1240,8855473062466563088465),(1241,3481959),(1242,15680263944040574664742),(1243,1697927436182470718),(1244,1058466873409683663),(1245,133605428519114),(1246,14497136723),(1247,123159128031327),(1248,1661898639163506750),(1249,316948317538168568636850552880),(1250,4787213233618450788608549353701516),(1251,3547423),(1252,134156727500883),(1253,16980476124),(1254,16308986006),(1255,11745280135),(1256,13613976375965979590670),(1257,133603280773290),(1258,1927611017178366014),(1259,39881505258598139833486258552131010606),(1260,2482463),(1261,1458199),(1262,11946606631),(1263,106389641527148872540037137),(1264,139104530219189),(1265,708130115585585138057680773134),(1266,123159933337695),(1267,91277847263391892245962766),(1268,747772005199160331514836926478),(1269,8965991420966902775942),(1270,14027399318),(1271,905332938186752167),(1272,2596440617272824533274312479211590),(1273,127008089890966),(1274,91579599102934788543299598),(1275,139104596893867),(1276,123705729663118),(1277,68917073743779359821660314),(1278,16712007833),(1279,87971601784974),(1280,87971601793177),(1281,827009234103651465859982557263),(1282,124524082331790107717861432),(1283,103914453041182),(1284,3514721),(1285,3481935),(1286,12685058214),(1287,16174620832),(1288,1085491219751575712),(1289,2744623),(1290,1121521666105114818),(1291,986383986308726830),(1292,16712106089),(1293,3383643),(1294,1013405584474882078),(1295,2842939),(1296,3416379),(1297,2580767),(1298,3121499),(1299,1134987379708313724),(1300,1008886590141939808),(1301,136904701575369),(1302,2028448957264014187371642338213922),(1303,76472970819351584162988192),(1304,1891582220159402046),(1305,9335079445721964413122),(1306,139102986281120),(1307,1139531116141191322),(1308,127005270868014),(1309,67705712620638843091812430),(1310,8412728724089973891266),(1311,14765744323),(1312,11585361456711785209882),(1313,16980418780),(1314,626465670036407043956284080288),(1315,10403102867),(1316,316948316837003123408071114778),(1317,3547439),(1318,103365838479520),(1319,139099966382240),(1320,72844311562863165521010719),(1321,3416445),(1322,16712106137),(1323,1121529912374952103),(1324,1040456870933176495),(1325,1135006074023149614),(1326,14315123807345938333762),(1327,16980418748),(1328,67706487482978475872878638),(1329,139104933011672),(1330,12550815917),(1331,103366643826827),(1332,13023680565607273906190),(1333,120411019985043),(1334,716150965162065966),(1335,1843359),(1336,842269348257251467),(1337,1597590),(1338,5801199997534087195496756371734542),(1339,16174776495),(1340,1139547611231699122),(1341,3121487),(1342,3383631),(1343,2892111),(1344,3416411),(1345,9298280537558256320614),(1346,2744607),(1347,10588854480660022738958),(1348,136354475286653),(1349,1117015863494451230),(1350,136355549806721),(1351,2776679635014623080234047049808556930858598431),(1352,13208670462387877109858),(1353,132503769030816),(1354,139104395567264),(1355,927837191353917486),(1356,125357010591919),(1357,102266259619903),(1358,990912328639307915),(1359,1117012564959494239),(1360,108203325499062034197168166),(1361,41210936217137443824796279840960725022),(1362,1117005967889727583),(1363,783706608773414958),(1364,82473171107974),(1365,1035951070201561183),(1366,8929278060856559296542),(1367,8634085096041432768608),(1368,73148646171804746002489439),(1369,125909115060319),(1370,16309330130),(1371,232747236229651964539936358414),(1372,316948316837003108563388907534),(1373,103366643851434),(1374,12550840490),(1375,2040037),(1376,309521584070648513799190675530),(1377,94904624722236330264092698),(1378,37221913377809567285519144020150140942),(1379,3449203),(1380,3383667),(1381,7637699726526800527495),(1382,3039601),(1383,8301953677456122576942),(1384,1135037413930401964),(1385,75264155662188648607367214),(1386,123159933730911),(1387,11812470845),(1388,9298275992726473170974),(1389,3088755),(1390,13909376520112424370226),(1391,139100771664026),(1392,2580783),(1393,9150422825756194070571),(1394,1026924630433398923),(1395,932333094467453063),(1396,8264943079224374984762),(1397,111225898279992692725637137),(1398,111225344837134236367839249),(1399,1058469071358771295),(1400,139104060407925),(1401,1139544862318485724),(1402,1008893188150911000),(1403,12765709902292852490266),(1404,797233351916126238),(1405,1139531664621740211),(1406,15503917191),(1407,1008901984646586414),(1408,8264789916147932979215),(1409,76472970801338834920988866),(1410,1053965468711075935),(1411,3481963),(1412,76473708765686722736128212),(1413,13355929156954310008879),(1414,3416427),(1415,8265069166818728394847),(1416,1139545411738575036),(1417,14698438810),(1418,102266259562559),(1419,2028463814962558657141726528421898),(1420,9298086821201158496334),(1421,911200341589544664752725041232),(1422,114852675792884724251983932),(1423,8412728722990328021142),(1424,123708951306390),(1425,133605361270938),(1426,111225898334040836727767088),(1427,3449191),(1428,68917073748282960657318082),(1429,14094229639),(1430,8412710712439907877058),(1431,1026942225169916054),(1432,936862535503896711),(1433,68916852346815081822617794),(1434,1026944424662892738),(1435,115462613680263),(1436,8892357587952331268290),(1437,11141300275),(1438,2596428236361126785952045410631750),(1439,8412728729038447247554),(1440,102815746965555),(1441,972892982260392139),(1442,136903694131305),(1443,16711876713),(1444,136903694622889),(1445,10738720915),(1446,401441),(1447,118761350373583),(1448,125908712800351),(1449,14496194631),(1450,136905372786904),(1451,106389641527148872540094481),(1452,134702725243050),(1453,10738720922),(1454,720663361889640587),(1455,10067501191),(1456,133603213492374),(1457,123709555318944),(1458,42041703724427696156305433852374433964),(1459,87971601793171),(1460,120407261962387),(1461,133603213525146),(1462,1417376),(1463,102815948423322),(1464,136903694885065),(1465,1121520016770539680),(1466,123709823721632),(1467,139104060407869),(1468,827042477460491789297842208840),(1469,1080994218401956029),(1470,75264598469610409691447440),(1471,73753182643374838283722798),(1472,1080987620124303566),(1473,76473745650166570851934412),(1474,3023201),(1475,123705729695894),(1476,8412634140800210641031),(1477,326709955692433855182855506571209241772078),(1478,10588854486707538051098),(1479,1094503914617913483),(1480,1139544861244612796),(1481,34156139369260888311283782),(1482,86745150360733360006561824),(1483,120410617782426),(1484,133605831098555),(1485,15503376519),(1486,9298280542512233480372),(1487,123709823754385),(1488,316950433453550339013697060920),(1489,316948316947827721182896439328),(1490,15101296856),(1491,2596440615458919240968511177744446),(1492,2028466290842674116885172300431366),(1493,70730278001252019864174786),(1495,130869688240410236721217550),(1496,1728659),(1497,1310781),(1498,13356005721448725102666),(1499,109412682498185),(1500,13614273655877214765116),(1501,1540249),(1502,2596388616234354967852985130106902),(1503,279807093712985205293582057552),(1504,316941969902793790644325449754),(1505,104879037654952797627154464),(1506,86441553675596823252877329),(1507,134156727894203),(1508,111225898279994892151955529),(1509,12550815914),(1512,12617908257),(1513,1441853),(1514,111225898279994892219064399),(1515,52593992269952896666443801),(1516,316948316837003108563388940310),(1517,11342708881),(1518,8855220835047497654318),(1519,58490900023682997685300998839569072160),(1520,547208187344234251881265217568),(1521,1035925232752582790),(1522,2072736),(1524,125733008043305150890836000),(1525,1873567821649920062),(1526,626468993401625645455355109422),(1527,1715941834691952702),(1528,23112102297568311189803653092321341207427470843921),(1529,1532057),(1530,1228839),(1531,133597307232307),(1532,14497235079),(1533,15503450247),(1534,1094473127419953215),(1537,16174776489),(1538,16710967385),(1539,8486475166888452751554),(1540,15101296848),(1541,14094483545),(1542,106691171848117653227126798),(1543,124524082223690521716064288),(1544,57495885677329483865791385017929818186),(1545,16712106209),(1546,136904298954960),(1547,1013412182418006079),(1548,126455783997608),(1550,15532689992000989839430),(1551,16308756627),(1552,13208413754460270772294),(1553,16174547089),(1554,8892114323192567570463),(1555,1098997068012126254),(1556,14161428627),(1557,136904701575337),(1558,136905506963637),(1559,316950433269073898775002185808),(1560,95667646185518),(1561,106391412554193186776088656),(1562,1121523865061335251),(1563,94904034426425421198606367),(1564,1360007),(1565,1720455),(1566,13355892871),(1567,8377169990560844665221493656510538),(1568,1532064),(1569,123709555343519),(1570,123709555318943),(1571,1058469622188753101),(1572,14564352178),(1573,8855486620552901755047),(1574,75264487744119319828168871),(1575,114857140314786375599358012),(1577,14020628948305098670172),(1578,8855486620552901755030),(1579,104575551798932479471476767),(1580,9150593983438795636934),(1581,11946827945),(1582,76171477315282266889027794),(1583,2596440611529356789758327236247569),(1584,10737918001),(1587,3121511),(1588,5801199997534087195496756371734550),(1589,127005270818862),(1590,1540145),(1591,911200342475132477885666623568),(1592,1974417),(1593,417815),(1596,8633859916060064243758),(1598,69521315274640093655662786),(1599,6420165078615556407342),(1600,7969939291432188723246),(1603,8117553799512148262958),(1604,20771479616325677961960456857401491490),(1606,1080959579356135568),(1607,16980475997),(1608,8080457618041523453998),(1609,132503701921952),(1610,316948317538186588533857845310),(1611,111225898334040836727963728),(1612,139104932790485),(1613,120960977551387),(1615,1139547610761887957),(1617,606629309488258987400050212944),(1618,1139545411738632373),(1619,258938448185570069859020344979794796626500551736573986),(1621,282280555201983913344918634514),(1622,2072609),(1624,129204294123566),(1625,104576031423286146071412815),(1626,104579868404601372392775759),(1627,1477497827560098299565863095136896475994158025430574546990),(1628,9003105615186568560834),(1631,9335169527061367455961),(1632,916111296663022627926080970827),(1633,16980344941),(1634,118761349963929),(1635,9335115476166841483452),(1636,1139540461520011310),(1637,626468993881240988070113959963),(1644,7627097173532032990508998829146153),(1645,114852675792886373922201692),(1647,16979984544),(1648,16979853361),(1652,1089990971088339142),(1653,76473450204948487867736089),(1655,14497136793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314592,get4 s1314592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe360c684b71099 0x17840d784bd8002 0x156c029861111a2 0x14e46b88cf1182) (w 0x2f64064808b0ded 0x1c05c408b9572 0x19b452e808b017a 0x38c3258651079a)) (q (w 0x321c249844706ca 0xd9c1b58369091a 0x261435b85990afa 0x22fc46488cb1182) (w 0x153446b8001111a 0x1a5c5188ac7164e 0x234c4638053119a 0xa94326408b919e))) (q (q (w 0x1d1c382821d0cde 0x1b120d7c88d1192 0x6bc3bb84f10cda 0x18ac31782390b3e) (w 0xebc1d38bc90b9a 0x23445c584150bc2 0x1f742a688bf1192 0x28c456389a3101a)) (q (w 0x233c34b8beb161a 0xfcc3ec844c835f 0x29743e3878f03f6 0x104c20884f10eea) (w 0x1e942a685391746 0x28c45638b271346 0x309434b8beb161a 0x6bc312808b092e)))) (q (q (q (w 0x232446b8053119a 0x234c000869b117e 0x233c3eb88c7118a 0x2d1c2be4053803a) (w 0x192c5a2857c8117 0x123c249844706ce 0x1ed408c8bd901c6 0x28c45638b270002)) (q (w 0xebe2a68beb161a 0xebc0c48a5119bd 0xfce0008b55119a 0x1a1c194c3290f79) (w 0x18ac2ef86d30db2 0x1f7435b85990b66 0xfcc46884151346 0x1f5c00e88cf00a6))) (q (q (w 0x446388d3118a 0x6241928b1a8823 0x105420888cd075e 0x268c3ee83f311a2) (w 0x233c3eb88c711a6 0xebe4628053003a 0x23042d880b906c9 0x457e8c871196)) (q (w 0xebc34b88cd0d6e 0x2e6462800111a6 0x105424b84bd0a71 0x16643578c6e875f) (w 0x104634386b287e7 0x181425ec3230db1 0x165c0f584110f7a 0x21340c6811707e6))))) (q (q (q (q (w 0x1eac3858a15096e 0x18444688415075e 0xebe00088cb1182 0x33240c685ff17bd) (w 0x285425984b7109a 0x233434b89a30f4a 0x14c05c8497075e 0x231446980011196)) (q (w 0x23042ad87d7118e 0x2b4c0004053803a 0x6bc4c280ee8173 0x232c46080b9119a) (w 0x2e646b88d30002 0x21340c687c91471 0x1a6c2b7882d096e 0xebe46b88cf0002))) (q (q (w 0x233434b838d1745 0x405c8497075e 0x14c28384e911a6 0x1f5c46388c5003a) (w 0x17ec18c86d8803b 0x1a1c18a86d680a7 0xe3661587bc8173 0x16642da862b11a1)) (q (w 0xfce30b8558875f 0x2dc44178435159d 0x185c46686970f12 0x62446981a110de) (w 0x42a1840f0a8a 0x287227ac01d098b 0x18ac3f489c71006 0x20bc27285990232)))) (q (q (q (w 0x2b3c21a83dd0d6e 0x103c2a2818916e2 0x233c2f080010a86 0x1a0446888d709ea) (w 0x231427e801d118a 0x15642ee44f5803a 0x1dc65b88ace8ae7 0x231427a84fb0989)) (q (w 0xdec31144c5803a 0xe321bdc1751922 0x1e2434b88cd0646 0x1394343837b10de) (w 0xf7441786d30db2 0x234c1f8843507ce 0x150c20785450312 0x13d427d86810002))) (q (q (w 0xdee262801d118a 0xe365188ac70c95 0x13ec2a1837b0ee1 0x231400e800109ea) (w 0x13160d0854686f7 0x7400084af06f5 0x32045eb884c803b 0x4642688447198a)) (q (w 0x234420a85370122 0x27543d2879d0c1e 0x21bc00e84ef1346 0x235c46388d30ec6) (w 0x234420a8a8e86f7 0x231c46b837b0c1e 0x234c3b18001003a 0x123c2f78a0286f7)))))) (q (q (q (q (q (w 0x2d1431544f581fe 0x294c3d5870b0d8a 0xb3c34645ef8f4e 0x29f450d84f48d03) (w 0x12f62fd84bc89eb 0x23423b8c5b70d6d 0x10544e587710252 0x1a1c3de877111a2)) (q (w 0x231c27484bd0d6a 0x268c3ee837b0002 0x185c46688d30d2e 0x42dc8cc8897b) (w 0x434387bd0d6e 0x16f41c98ce88ee3 0x1a143b881cf1156 0x183c46884150252))) (q (q (w 0x268c3ee84bd0992 0x2334469801d0d2e 0x4463837b0c2e 0x2b3a094c0010d6a) (w 0x1a321bdc35b06be 0x304c25ec5bd03a2 0x33a41c9860f0c2e 0x400e84c90d6e)) (q (w 0x2d8a3b8c12906f6 0x10d44178763103a 0x2b3c5198c15081e 0x234c46588c10726) (w 0x742648ce90ee2 0x4a6000812906f6 0x4a43b1c6b70001 0x17843238c2e8253)))) (q (q (q (w 0xeac4688b8b082a 0x234c00e84ef174e 0x179c3b64647919e 0x172c1b5836900aa) (w 0x23342a6857d0ba2 0x2c3457b86470b5e 0x1124225879d164e 0x2e9c4ea8a3117d6)) (q (w 0x444688bf1192 0x13bc46783ab11a6 0x2ed2323c599003a 0x1f7432187718f96) (w 0x10542f0862b185e 0x1a5c46685af11a2 0x234c00085990c8e 0x7427788cf0756))) (q (q (w 0x231c46b87630c87 0xc9c19446478252 0xca627486d9064f 0xca43e08383194d) (w 0x10544bf862b0bbe 0x15bc2d785b311a2 0xeac000888d117e 0x1f742cc8647118e)) (q (w 0x27543ce878b1346 0x234c00e8129119e 0x86c22587028653 0x2fb43bb88bd05ca) (w 0x22fc46484ed09d6 0x172c2ef85d1111a 0x21bc091821c8437 0x86c4de8ba6843b))))) (q (q (q (q (w 0x15f41b3836b06d2 0x2c3419488cd0a9a 0x2fac3ce8b27158e 0xeac46989d51462) (w 0x231c00e8129119e 0x1822172c5990c8e 0xd7c553815f00ea 0x33a457e847708aa)) (q (w 0x192426a8119091a 0x1f7450d87cb0b96 0x177c5c9862b06ce 0x233446783ab0992) (w 0x234420a88d30d2e 0x166427483270db2 0x1a5c46685b30b5e 0x286c653432991a6))) (q (q (w 0x2efc3ee838314fa 0x10541d58b930c56 0x111c08288ac88ef 0x2a043d584cf0a6e) (w 0x33a2082c7871416 0x2de43bd873508c6 0x2a043d385310706 0x4144bf83671822)) (q (w 0x105419484770bc6 0x1a5c46685af11a2 0x22fc464859905ca 0xeac46984c9111a) (w 0x231c00e8129119e 0x4163b180010c8e 0x30541b3840f1679 0x23442f0850f19d2)))) (q (q (q (w 0x1adc56785990b5e 0x233c1d584c91456 0xdec000801d0252 0x33a2172c8d7020a) (w 0x2c9c045832986ce 0x233434b854d1462 0x233c46984c905ca 0xdec000801d0252)) (q (w 0x28cc5d2408b820a 0x41446588c10b62 0x435b80010116 0x7ec01685f285cb) (w 0xe2c1ec8627047a 0xfdc2be85cb0ba2 0x2fac3c58b27161a 0x153419489d51462))) (q (q (w 0x1aec17288cd0d2e 0xeac082837b0116 0x1a6c4648129119e 0x234c00e84c90002) (w 0x22e3e08a38805b 0x74277802d092e 0x41c16080de820b 0x3fc43781650212)) (q (w 0x3fc63440df81c6 0xe1c06f410781c6 0x1254364871d14ba 0x112422580050dee) (w 0x8402784470c8a 0xfe457b84cf06ce 0x29f450d8a5307ee 0x1ec43d287a70e3e))))))) (q (q (q (q (q (q (w 0x223445f88c90a62 0x11a424b88d309de 0xf3425b884d105a 0x41446088cb142a) (w 0x1600e802d0002 0xb6416a81eb0b41 0x37e11682251862 0x17443a280ff0439)) (q (w 0x112c3248701092a 0xd9c010804f088e 0x1f2c1fb84d3099e 0x17943d28a7d1436) (w 0x22fc3ca8bbf0a62 0x1b5a027c415111a 0x13c082c4e9064e 0x16cc4688617119e))) (q (q (w 0x742cc86af0b5e 0x231c00288d7092e 0x426016800111a6 0x286c1fb8385194d) (w 0x14c402787a514fa 0xb62027c88d117e 0x1ef40f585970912 0x13a419286d90c0a)) (q (w 0x104446088cb142a 0x4a40278a388253 0x156c416856f092e 0x740848617119e) (w 0x234c463800511ae 0x11a44608001005a 0xc9c36d404f803a 0x1f0431584e90bbe)))) (q (q (q (w 0x268c46887dd082a 0x166435785af0b66 0x1446b802d092e 0x4a43e041098002) (w 0x125c000861111a2 0x42400288d7005a 0x13c46086170ab6 0x1f046584005918e)) (q (w 0x231c016849709de 0x144668697003a 0x33ac468404f91a6 0x2dfc084c5350f82) (w 0x285425b85f9109a 0x231c24b88cb1182 0x1a5c00e89a30f4a 0x1abc4698005119a))) (q (q (w 0x4016804f11ae 0xda410d81088253 0x153446b857d06d6 0x4a446786430756) (w 0x268c3d288c70b32 0x28c45638b270f3a 0x12dc4268beb161a 0x14466869713aa)) (q (w 0x4469801d092e 0x323c2984129805a 0x13c46b85f90f42 0x28544d187a5118e) (w 0x233434b88c11196 0x44698497000a 0x103c161404f805a 0x20cc29881658322))))) (q (q (q (q (w 0x1e9446384ef035e 0x125c25b884d1346 0x177c094802d0002 0x2fac586854d0b96) (w 0x1446688d30d2e 0x7402788cf0756 0x1e9408488c68253 0x1a5c25b884d1346)) (q (w 0x234c24b8005119a 0x409488d7005a 0xdac1b4821a8213 0x6be2a683ab0d2e) (w 0x160c209801f0435 0x4240d783f707fa 0xeac2a6812911ae 0x2b1c586804f119e))) (q (q (w 0x2fac3c5879d164e 0x233434b89d51462 0x234c00e88c7000a 0x16000802d095e) (w 0x185c243860f18a9 0x761cd80371196 0x121c16a86570d65 0x400e84b3006e)) (q (w 0x2d3429b402d800a 0x2a0438587a70c62 0xe4c246404f8f36 0x206c5b54109806e) (w 0x13d460741298566 0x22f4091886f0122 0x13c26881190252 0x234420a8109088e)))) (q (q (q (w 0x235c277802d0c1e 0x1adc00286170b32 0x422027c02d0002 0x117c331410988b2) (w 0x231408486b68253 0x231c000802d009e 0x74359402d800a 0x19ec35a801d8cf6)) (q (w 0x6be27f8824809f 0x4002804f0059 0x113c2d78bdc805b 0x13e44688bf119a) (w 0x87620a85e1177d 0x62403c8049105d 0x1e9c2988535082e 0xab426787bd1502))) (q (q (w 0x18dc32d865d088e 0x13c2b782050c72 0x232c4608a15096e 0xe6c1d580050c82) (w 0x87446885b70d5e 0x233c24b84ef0b32 0x20b4227404f8002 0x190444688bf119a)) (q (w 0x1dc43d24079800a 0x105410e85310ae2 0x15e417185d0847b 0x294c1fb84d30d92) (w 0x1e9c53e8a1b0f96 0x13bc1d585310f4a 0xb8e35980008587 0xa5630182950c7d)))))) (q (q (q (q (q (w 0x14d408c81230121 0x205c50d8a0909a6 0x18fc2ef86c5101a 0x20bc14a87bd0536) (w 0x2344161840f082e 0x8f61d584ef047a 0x22f45cc82b31891 0xb8c332867f047a)) (q (w 0x23044658a15000a 0x125c277800100f2 0x1e42b782050756 0x125c46783ab1182) (w 0xb446b804f09de 0x33ac5f4404f918e 0x125c26786231502 0x17fc311423d888e))) (q (q (w 0x196c11e82c396fe 0xfc4460856f040a 0x1e211ec8cf0756 0x12dc426823d11fa) (w 0xeac46588c1142a 0x433d8497119e 0x231c016804f000a 0x1e635a8000809f)) (q (w 0x17843158c3f0fb9 0x8f627783ab082a 0x1e460386571831 0x23442d785b70b6a) (w 0x141f888c1047a 0x1d8c2cc88cf0002 0x177c36a423d91ae 0x14531823c85c7)))) (q (q (q (w 0xb4463804f0002 0x23442d78204809f 0x1664357821d0cb6 0x8f624b88cf1182) (w 0x15bc33a834f0b55 0x1cbc10287f50f86 0xb1411f865b0e66 0x1b1436581ff0cca)) (q (w 0x1e9c3858a530c5e 0x178410e85310f56 0x30c20ffc641082a 0xfdc1b38495026e) (w 0x116429887a514fa 0xf8426f421d800a 0xa543de42e587d6 0x105c31f882f0536))) (q (q (w 0x171c3624295881e 0x1e9c3878a5305da 0xa54298821d0f62 0x198c15082b3117a) (w 0x199433f8611040a 0x8f40ff88d11972 0x233c34d888d1192 0xb945cb8119092e)) (q (w 0x23044658001142a 0x20920ffc00508b2 0x7fc46b821d8a06 0x230422c8a1505ca) (w 0x231c00280011196 0x7fe02788c5005a 0x234407184151779 0x8142c385af092a))))) (q (q (q (q (w 0x125c46086af0cb6 0xa6e25b884d031a 0x125c08b83b31779 0xa5208bc4e30232) (w 0x10544688cb90cfe 0x21bc0c6829b022e 0xb944268119025e 0x116450a84b709c6)) (q (w 0x400288cb1182 0x13c462802d118e 0x285208bc1ff09d2 0x328a097c45905ca) (w 0x161c468865b0bc2 0xe4c603882d0b5e 0x233c1f888c10b32 0x7fe24684e911ae))) (q (q (w 0xa5602884590d6e 0x1214dc2b305f5 0x45c5318001052a 0x14016804f118a) (w 0x242016c8c70002 0x1e740c68af70232 0x233c1d589d51066 0x425b884d0c1e)) (q (w 0x231c27787c111a2 0x2342027c497005a 0x2e8c11e853102ca 0x1c343c5801b0f82) (w 0x21344d189d50f4a 0x12cc25b812f006e 0x446588c108b2 0x231424b802d118e)))) (q (q (q (w 0x325a00dc005009e 0x6c46b4037882a 0x6c00e80008037 0x4143e0401d800a) (w 0x231c2d785b311a2 0x433d8497005a 0x19ec35980050036 0x13e002801b0002)) (q (w 0x196c22382c3174d 0x230450a804f040a 0xb446383f11196 0x1400d80010cf6) (w 0x87200ec01d119e 0x744628a15025e 0x1446588c10036 0xb4045401b8002))) (q (q (w 0x31aa00ec8c709de 0x268c46887dd006e 0xb400085990b5e 0xe0c1fb404f918e) (w 0x11940658cab0826 0xeac5d385e715ee 0x19943628617119e 0x20343c5879d0d62)) (q (w 0x22fc46489a313aa 0xb400080050c82 0x7446384ef0036 0x6c03c401d809e) (w 0x14dc13b8bd0809f 0x1e618084150c62 0x1e446885b5196d 0x230402786650d92)))))))) (q (q (q (q (q (q (q (w 0x13bc00d800107e2 0x20343ee87a5118e 0x1664016801d1346 0x400d86b711ae) (w 0x14408481fe803b 0x7446286b708b2 0x400288c70036 0xb630086d4803b)) (q (w 0x1400d8a630039 0x6ac2a4401b8002 0x6a425f8399003b 0x13e002801b0002) (w 0x306203cc30d0669 0x12fc35b408b8566 0x4002801b0352 0x1dac37f4001809e))) (q (q (w 0x6e30c88c2800b 0x6540c1404f8002 0x464091886f0136 0x41610585bc8197) (w 0x2332084c18d10d9 0x4be34b81178c3a 0x12dc42681091746 0x42624b80011186)) (q (w 0x2f5c04d80bd0309 0x6444378091105e 0x20cc048c189031a 0x213430e88cd0d2e) (w 0x44618497096e 0x2f408488c4817b 0x2c5a05ec8d311ae 0x1734336810980b2)))) (q (q (q (w 0x64442641658d8a 0x2f605e88c683ff 0x876000812f1185 0x32b45d1423d91a6) (w 0x2f424b88c7047a 0x4be09788d2817b 0x8f603e80a514e9 0x33ba14ac1f71459)) (q (w 0x25455342c386ee 0x1f8c36243298132 0x16dc2d781f2869f 0x194415f8678870f) (w 0x1a141b2438b8c96 0xf662fd86d48767 0x26e2224c0011201 0xd92225c47f08ea))) (q (q (w 0xe64358444f9706 0x2e2c2f0816488bf 0x203400088bf1192 0x233c5f58b0d1346) (w 0x327c1b2416591a2 0xf3c1d7446389fe 0x11a615082d2875f 0x77435a86650c9a)) (q (w 0x2c9c2a685990afe 0x234c10e8a31158e 0x233430c88cf0d6e 0x2f422480011186) (w 0x8765c2862e817b 0x11de1ad837119d1 0x137a26ac6670d91 0x1dec1b644f587fe))))) (q (q (q (q (w 0x19a42bf8735004e 0x275c2cd841d0836 0x22fc46488d10f7e 0x28c459388cd0002) (w 0x230c29886130d26 0x268c3d2854d0002 0x15e646a8693119a 0x1534468859b0485)) (q (w 0x1a4c4668a31164e 0x128c426849711a6 0x446185790c26 0x1732121c8d311aa) (w 0x71c2f2862d0472 0x1ab42bf877503f2 0x107420d86690cd6 0x232446889d70b36))) (q (q (w 0x1f742a6888d117e 0x28c459389a30ffe 0x1a4c4668beb161a 0x8e612188ce83f3) (w 0x8e2121c7350ef5 0x2f4463804f0892 0xcdc1488790817b 0x14c4211882f0676)) (q (w 0xaee15d82a88473 0xcd42cc82770c59 0xc042f085798d66 0x3fc05281868b43) (w 0x2352052c12310de 0x1b2c3d5870b0b42 0x1e9c52986c50cca 0xcda2d0c8cf0bc2)))) (q (q (q (w 0x168446b45ab834e 0x1dd43fb86748b43 0xde402081f28b8f 0x3cc24982d9022a) (w 0x24442684b70312 0x4461861d0be7 0x14d42988423105e 0x2344463804f0b42)) (q (w 0x29445e45a191aa 0x231426881190566 0x1974223845908ba 0x286c30e82050cb6) (w 0x446188c10f4a 0x23542d0804f0cf6 0x295442640a5817a 0x230c05285350122))) (q (q (w 0x23542d0867b0002 0x2cb2052c8c7017a 0x7f414345a187be 0x207c2f0862d047e) (w 0x1ddc30c8757119e 0x1ab4211841b083a 0x1e943ee87ff0a62 0x23244eb89a30ce2)) (q (w 0x1a5400088c3117e 0x235c46888cd0b36 0x180e22488c7014a 0x8e2321c0d909c5) (w 0x2e8c4d181890f4a 0x8e646888cd0d2a 0x8e2322c311066d 0x231c05286030892)))))) (q (q (q (q (q (w 0x20644e3863c814b 0xb1423685c68473 0x1b2c362841b08db 0x233c2f085ef1792) (w 0x125c45f88c90c32 0x294c3d5870b11aa 0x190400088c30f4e 0x112446688d711a2)) (q (w 0x171e46380bd014a 0x123a301c619119d 0x196a323c45d01f2 0x123a324c4530cfa) (w 0x17cc42680f316fa 0x1b12048c1890122 0x199445e886f0472 0x196c5cc80e301fe))) (q (q (w 0x11b43624239891e 0x122c4e6446d8d96 0xe8c065840d117a 0x8e422384cf09a2) (w 0x2c8a11cc6470652 0x25e41bc8407142e 0x203450d8239118a 0x108c20d882f08da)) (q (w 0x24429b840f0712 0x186446782050bc2 0x190445f88c91182 0x171c46a849711a2) (w 0x446188d70892 0x298c05280bd118e 0x23540528497017a 0x1a5416188cc8123)))) (q (q (q (w 0x23140b889a68473 0xdb44bc80250042 0x7dc0d6858106ce 0x1dd439a81c70ef6) (w 0x106c11f8673105e 0x18b4362852f0846 0x1c343ce8b270c56 0x28c440f87dd101a)) (q (w 0x233c2f089a313aa 0x22fc46488d7009e 0x8e424c849f111a 0x230c24b84a3109a) (w 0x1124466859b0002 0x234446380bd014a 0xdc466440258122 0x9c1b642c3891a))) (q (q (w 0x133c2e187bf0afe 0x1cd43bd82c3088e 0x232431585df0bc6 0x2344466859b117e) (w 0x27543ce89a30fba 0x230c11c8a31164e 0xfac0a742c38002 0x21bc45e831b1996)) (q (w 0x122c1b281870196 0x4641d1840d06e2 0x117426884cf0652 0x108c4178895088e) (w 0x233c46582c3081e 0x126402782050cee 0x1e7446088d1093e 0x128c426823913aa))))) (q (q (q (q (w 0x112400088c3092e 0x25e458180508197 0x2312028c8cb1182 0x24401280510196) (w 0x446180a5092e 0x230a012c0bd118e 0x94028c0010c26 0x24622e848e804b)) (q (w 0xbfa052ca5318a5 0x1e5c0b940bd856e 0x53e3ba87f68197 0x197211cc0e31399) (w 0x2e1429c42b78542 0x2f2408442c38c56 0x2e2c586870b0b9a 0x1a5c2a68beb0e7e))) (q (q (w 0x178400088bf1192 0x13c08b88cf11a2 0x13cc27880011186 0x234c463802509de) (w 0x2cda028c05111ae 0x138c0998aa70202 0x230c2748459153a 0x13bc46280510002)) (q (w 0x146463802511ae 0x302084c47108c1 0x15f208bc0db01a6 0x86c313857f004e) (w 0x7e41c584cb0b96 0x1e7446686bb0a9a 0x2fac3f68b0d13aa 0x1dd43fb8a31164e)))) (q (q (q (w 0x22fc46488d1083a 0x9446384ed09d6 0x86c02788ce8437 0x1444d187a50a72) (w 0x234c2248613118e 0x446188c5025e 0x1334083848e8437 0x1ac4332864b088e)) (q (w 0x1efc2be88d50b32 0x1c342a68497004a 0x2c9c5f587ed13aa 0xe2a083c8cd1462) (w 0x9c2bf859b137a 0x1dd43b787f706da 0x41c1b3838314ba 0x1aec45f88c911a2))) (q (q (w 0x9427584ed00a2 0x153424b8001118e 0x28c45938beb0fda 0x233c30e8613119a) (w 0x230c097821b009e 0x13e46288d30002 0x1694083c5f10a71 0x10443de412f883a)) (q (w 0xca61af87408437 0x8f40b7813d10dd 0x113211ec07d0232 0x172c2ef86d30cca) (w 0x137c52e83a30f1e 0x22fc464844708ce 0x90434b84c909d2 0x53c1c543838a9a))))))) (q (q (q (q (q (q (w 0x10741c1864b08de 0x1fb429c824103f2 0x268c5f587a5161a 0x184c46788d10a9a) (w 0x231c45f88c90c32 0x13c02886bb004a 0x233434b80011186 0x32020fcc8d30892)) (q (w 0x1efc6134383953a 0x192c206866506ce 0x230c1c1844709ba 0xe2646686970002) (w 0x1b5c36983e716f5 0xe24223864b0cca 0x1fb43da823d0706 0x27545f5870d161a))) (q (q (w 0x186430988cf0a9a 0x233434b81f9092e 0x230c469804f0892 0x14401284e90002) (w 0x19ec4eb88d4809f 0x330c31541f98cca 0x23442cd89a30fba 0x2334294805109d2)) (q (w 0x1aca1c1c025118e 0xe2635a848718aa 0x9601288fd00a1 0x7e446a86950705) (w 0x233402780510cf6 0x7e61af8608809f 0x1874309804f0049 0x18c2012c0011186)))) (q (q (q (w 0x108c5ab804f970a 0x9465680508707 0x14633389d6804b 0xa52224c9eb05f5) (w 0xb1411d866d0702 0x18ac2be857f0c5a 0x13a42cc881f0d8a 0x173425785430d6e)) (q (w 0x2c34529870b0752 0x2fac39f8b8b164e 0x234c34b854d1462 0x28f444688bf1192) (w 0x2304465802506f6 0x233c2f0861d119a 0x230c30988d10c32 0x7214ac8d70002))) (q (q (w 0x28f414a81a9097e 0x2304465802506f6 0xa5646280011186 0x199c1538cc11715) (w 0x231430988d10a9a 0x2fac5298a31158e 0x233414a88d50d2a 0x230c30c88cf0c3a)) (q (w 0x6a214ac8d70002 0xa5446982c5895a 0xdec51e801d004a 0x230c46088cb004a) (w 0x14446a42958002 0x234c0128497095e 0x230c30988d70c3a 0xebc0b240518002))))) (q (q (q (q (w 0x2b3c46a837f0d6e 0x150c27484f9054e 0x2e2c529870b00a2 0x1a5c2a68beb0e7e) (w 0x941bd8a3d11a6 0x187446688c11196 0x234430c88cf0bc2 0x235c00088c30c26)) (q (w 0xb14028c2950992 0xdc42464165804a 0x1440d4816508b2 0x44618025052a) (w 0x596257802480a3 0x28f40288a330989 0x230c46088cb06f6 0x103214ac0250002))) (q (q (w 0xf8418d816f00fa 0x2c2436b886f0312 0x2b3c51982950a8e 0x4461837b147a) (w 0x9402888c11196 0x235434986e9138e 0x1efc1b384ad11a6 0x23344eb854d0cca)) (q (w 0x235430c861d119e 0x9400088c302ca 0x184c24b88c511a6 0x28ca0b2c0011186) (w 0x28f40b2854308ee 0x230c46088cb06f6 0xb1402880250002 0x14442a14165804a)))) (q (q (q (w 0xdec51e8165052b 0x230446580011186 0x2e420b2c02500a2 0x18240ea82530aae) (w 0xc6e27d84c1025a 0x103437489c70479 0x137c46a84850d26 0xc6c1da8a37095e)) (q (w 0x234c2a381890a86 0x1440b284fb0c32 0x2304465837b147a 0x184c00088c3004a) (w 0x150c16280011186 0x28f4028816509f6 0x4461802506f6 0x1b52000c8cb1182))) (q (q (w 0x1abc1b2832707d6 0x232c460839b0b6e 0x17fc1d9402588f2 0x16dc19386d90dae) (w 0x14646588c10b6a 0xcd20b2c3270669 0x18e40b2423d8d9e 0xa6410d41658b6e)) (q (w 0x8f4359421b8526 0x1b0c4e5423d8436 0x1bbc46b88cb1182 0x86c11e863f0d6e) (w 0x235446888d702ca 0x231c37986f50dde 0xb16375840082cb 0xca218dc001003a)))))) (q (q (q (q (q (w 0x23042568b350352 0x235437888d11196 0x12b451943298002 0x230425783290753) (w 0x59418d88d71196 0xc6c46b82950002 0x2e9214ac00102ca 0x18dc25c86b108fe)) (q (w 0x1bac46888d51672 0x446588c10dda 0xca638782ea8637 0x209c46886f10801) (w 0x235c00088cb1182 0xa545d283af8636 0x28ca1d9c00102ca 0x232c46083b316e2))) (q (q (w 0xa541d7831b11ae 0x21ba1d9c00102ca 0x15140c481a117e2 0x142441786d90756) (w 0x2ce421d8633119e 0x235437888d10c1e 0xc6c46b83af0766 0x230c0b28295081e)) (q (w 0x231400088cb1182 0xc6e30988d082cb 0x59400083af8dea 0x113623f86b48803) (w 0x235c0b286ed0635 0x12bc463446d8002 0xc6a262c401097f 0x23540b2831b8de2)))) (q (q (q (w 0x11dc262c001098a 0x232c2368a3302ca 0x298c20088c71182 0x100446384c50a86) (w 0xc6c46a44cb88da 0x59400084cb0637 0x1bc464c88d48997 0x132c21788d1147a)) (q (w 0x11b446584c50002 0x100446381651182 0x86c11e863e82cb 0x86a028c0510437) (w 0x1bcc46a8051004a 0x1bbc46b86f511a2 0x1462388baa804b 0x86e2ff85f506ca))) (q (q (w 0x121c11ec2b905a9 0xc7c18884df08b6 0x118c41286d907ba 0x941cb86c30436) (w 0x1bbc46a88d111ae 0x232c46086f30dea 0x12fc012c1650002 0x6a410d8cbe8803)) (q (w 0x12b427d88cb1182 0x100446a86f111a2 0x9446382c511ae 0x12fa012c1650002) (w 0xc6c0128001075e 0x2ce2012c001004a 0x235c46884fb190e 0x1bcc37586f1118e))))) (q (q (q (q (w 0x230414a83b311aa 0x940b280011196 0x9612786d48003 0x1ef4163858b05a5) (w 0xcdc105824b0b7a 0x2a6a0b2c39b0676 0x86e0cb81a9861e 0x18c413b8295866a)) (q (w 0x105429c87ab0e16 0x166424b88d10dc2 0xa52162c0010312 0x430e85bd0416) (w 0xc6c16288c28637 0x5961cd88c702ca 0xb1603c830b0f79 0xfe430b83a30ae5))) (q (q (w 0xa7c4378085048a 0xc6e0d38197105e 0x1acc1d7c47b0d19 0x29f418d81d10767) (w 0x178446785df0f4a 0x14e43d5870b0c5e 0x1b8424b83370312 0x420a833504ee)) (q (w 0x299218dc8d111ae 0xcdc0cb8a9b17fa 0x118e5fe82d28803 0x10043de8203032e) (w 0x230c18d86b30cfe 0xc6e0008337066a 0x69c14f81d50765 0x180a200c337066a)))) (q (q (q (w 0x1eac385862f0bc2 0xa5c417842316ae 0x235c46886e10802 0x62419a8277092e) (w 0x2d5a200c001066e 0x1ef210ec423043a 0x87441782970522 0x19fc30c88cf0bc2)) (q (w 0x234437084010d66 0xcd413b849711ae 0xc6c00083370312 0x1aca18dc165118e) (w 0x3d415c4401859e 0x11b654d82d305b2 0x11b225fc21b0001 0x92c3de8203061e))) (q (q (w 0x420084bf0676 0xb4c45382d888db 0xcec12587bd0406 0xc6c200846d097e) (w 0x14e20b2c1650002 0x233420a859b009e 0x1b8430c86171186 0x13e0c484970002)) (q (w 0x1b8410e81a7105d 0xc6e0c482770002 0xc6c2f0804f119d 0x231c19a833704ee) (w 0x27fa027c8d5092e 0x2a6a236c84d0136 0x13bc462830f018e 0x282429880c789d2))))))))) (q (q (q (q (q (q (q (q (w 0x10542cd86310fce 0x186430b88c3119a 0xcec13b84970dc2 0x7fc10e44c58002) (w 0xa5c16c882f01d6 0xc7454d87bd0406 0x9dc00086e1061e 0x131446785e10496)) (q (w 0x13c10d84970676 0x13e46a88c70002 0x1d9427883070d91 0x336416e87331912) (w 0x1c2c52989930d56 0xcb43d587a70f52 0x2134437842316ae 0x69c0d28197105e))) (q (q (w 0x17b444688bf1192 0x1b940c48667025e 0xa7a097c0010dc2 0x152c2bf41ff8406) (w 0x2342183c65d03ba 0x26c0c2404f809e 0x235c0b2804e8137 0x19cc3388c88809f)) (q (w 0x1ee1f1807a82cb 0x230c41782df08d9 0x105420e84231912 0x2324318862d0d5a) (w 0x1b94370888d117e 0x1b842d386ad03fa 0x4bc36243e38dca 0x11b600086e10cce)))) (q (q (q (w 0x2354333846311a5 0x1ef410582030d72 0xcec1258a9b0616 0x13163328001066e) (w 0x1b8420e85a50c61 0x132c1f181648997 0x1ad446a86730ce2 0x1b243658665098a)) (q (w 0x1ea43858a531326 0x22fc46487ab0f4e 0xcec13b86e1111a 0xf8e00083370602) (w 0x20bc14b831d0f79 0x1b841f185310846 0x419b833b0496 0x40d4833687c7))) (q (q (w 0xb3c5a487bc8353 0xcdc19d824b0d6a 0x82405d8c8c898b 0x21340768115030a) (w 0x6a426288d50946 0xcec19b80c707c6 0x233a063c8d10002 0x18c42f084150036)) (q (w 0x1adc2cc801b8c5a 0x1b8429a87ab0e16 0x6a613b81890002 0xb5401a822d18fd) (w 0x118c46782f905f6 0xc6c46985e117fa 0x2a6c0d488d508da 0x1b8429a87a714a6))))) (q (q (q (q (w 0xf8e00083350312 0x23520d4c1a90669 0x178446781a90bd6 0x20bc211821d0c62) (w 0xcd413b83e3033e 0x14d43d5870b11a2 0x31c0c480010dc2 0x12fc46b88c7009e)) (q (w 0x235c463804f018e 0x1eac385801a8353 0x18740f9401b8dc2 0xaac16a82d30202) (w 0x230c41782910f7a 0x6c29b84150846 0x2a6c35b85990416 0x9dc0c480010dc2))) (q (q (w 0xf8e2cc86308037 0x14dc3d586b70e16 0x6c0cf882f0846 0x9dc0c480010dc2) (w 0x128c5dd884c8037 0x6e19a801b11aa 0x1932236c6e1189d 0x234c150861918f2)) (q (w 0x2334103846305a6 0x1ad461586b70cca 0x20bc0cf8a9b058a 0x14dc20a84231186) (w 0x203440b8ac91412 0x437286e108da 0x6c19883010312 0x1b240b286ca88c7)))) (q (q (q (w 0x14dc0fa87a714a6 0x20bc54d8423058a 0x128c42681ad0336 0xcc423188d5093e) (w 0x23240d4801b0602 0x4370888d117e 0x13c063818911a2 0xc6a00dc8d7118e)) (q (w 0x1adc46a84a3025e 0x914469829f0416 0x4e417d82fd17fa 0x86c4268a9b066a) (w 0x23140d381a5032e 0x4063801b09de 0x13c46388d711a2 0xd406b81bc8037))) (q (q (w 0x31e11482fc809f 0xbfa097c4b10925 0x1d8424941658456 0x86e03381be8353) (w 0xb1608d811f0e05 0x47608e81210e01 0x486287850b06c9 0x196a18dc6971345)) (q (w 0xd94231c47b08e2 0x12c623c8b2888db 0x12fe27280db09bd 0x5fa262ca7f07f1) (w 0x10c42a3414f829e 0x132e18e833682ff 0x30c106839f0091 0xabc33f865c8093)))))) (q (q (q (q (q (w 0x6140198492841b 0xbf406c82f8873f 0x13ae3d28534899b 0x26fa276c0611145) (w 0x2cec17645298c3a 0x222c3858b248a5f 0xbc432886d90fe2 0xb5437186df0542)) (q (w 0x774130821910e2 0x111c3738a4b05b2 0x18645588b05110e 0x2aac4f28b3708b2) (w 0x124c361840f0c3a 0xa0443a8ab306f2 0x22143108aff1056 0x222a2b9c9bf0c26))) (q (q (w 0x1fcc592864b15e2 0xa042b985c38fd2 0x109c1f384e51056 0x1b8c36f840f0d86) (w 0xde424988751566 0x184c4428887088e 0x2ac4582862115fe 0x279459b84590c32)) (q (w 0x15ce4df861d1556 0x170e37186df0b85 0x170c525813913d1 0x2cec32845c78846) (w 0x17ae37187dd1592 0x177c27f85c7146d 0x17ac592862f1116 0x26441584230502)))) (q (q (q (w 0x15cc2068b3100fa 0x21d455986df06b2 0x221c223837910f6 0x188457f8613110a) (w 0x116430c8ab1160a 0x187455589e5166e 0x17ac5764573937e 0x103459880991056)) (q (w 0x266444489970b36 0x2bfc5588573142a 0x188430c88851556 0x21d455986130c3a) (w 0x111c1bc849310f6 0x2cdc22c888708a2 0xbaa2b9c9e5137e 0x170c36c870f0602))) (q (q (w 0x2cbc27a45c38dce 0x11e45a744f5892a 0x21d41b2845109be 0x171e55989bf13ca) (w 0x34c2f6c1011145 0xffc24686c309c6 0x26fc27a85c70782 0x21d4559836508a2)) (q (w 0x26fc213842d13ca 0x171e06988a289eb 0x2b644d6852713e1 0x166c37186df0a9a) (w 0x137c4f245279112 0x2cdc017840c8be3 0x3bc2f845f386f2 0x17c643a89e51566))))) (q (q (q (q (w 0x103404a85c709cd 0x17cc2f88371092a 0x171e27a89e5137e 0x1adc3e785991839) (w 0x222c2f085270b9a 0x4dc0368a370422 0xd945828ab100e6 0xd9c1b884850c32)) (q (w 0x2acc3718095081a 0x1874555887b10ea 0x114444284f5137e 0x27942e38459110e) (w 0xde404c840c8bff 0x279422d85c68c4f 0x228c30985fe8b8f 0x13d44df86270b8e))) (q (q (w 0x17fe30989be8b8f 0x17b2319c1dd04c9 0x19ae24a85ed81f2 0x27942e386758782) (w 0x1ed233cc9bf06e2 0x1aae3718b0d0fda 0x166c1d08a151111 0x2b2a1d0c8750b32)) (q (w 0xe842bf81dd0bda 0x2aac55886ab0f76 0x221c04c803f0c3a 0x137422c84d71146) (w 0x1b8c1b8867908b6 0xf041da84f51566 0x2bbc58289bf13ca 0xfe2ff88850b8e)))) (q (q (q (w 0xe864df867513c9 0xde445180d3148d 0x114427ac4e30742 0x2acc01f836509fe) (w 0x171c1e083b510ea 0x221a01fc9bf13ca 0x123c3318a150a4e 0x178443a80d301b2)) (q (w 0x123a33ac45b1116 0x221c29384a90bda 0xd9422d867508ae 0xdc455582051146) (w 0x2acc1b3837706f2 0xf041da887b10ea 0x222c2f089bf13ca 0x2c142ff8885007e))) (q (q (w 0x221a1bbc5c715de 0x3544448ac10cc6 0x123424a8497142a 0x3172254c87508b6) (w 0x2b04443845908ae 0x149e44588890946 0x19d63e78b270afd 0x285433cc5ed0925)) (q (w 0x228c5c48af50a4e 0x2acc2b782050952 0xed41d1887b10ea 0x2c144df89e50782) (w 0x17fc44285c715de 0xfe1bb803f1116 0x2aac01f84dd0741 0x27942e383770a52))))))) (q (q (q (q (q (q (w 0xf0409b84e6807f 0x8164f289bf0cd6 0x1b0c20685f30955 0x123431084df09ce) (w 0xe8607784de86ef 0x26fc10283710be1 0x8164df8205080e 0x12a635b84bd0d69)) (q (w 0x166c3258acd0c55 0x1b8c36f888915b2 0x12f60ee8b3a8957 0x149e1b28a1516e1) (w 0x15cc2e3c1371145 0xf9427284a9090e 0x2acc2938359076a 0x114422d8875137e))) (q (q (w 0x18ca293c9e508b2 0x1fa42f585f19496 0x2bfc2438281164a 0x1034310807d0952) (w 0x1b9c36f8359076a 0x1164223856f137e 0x1c12335c9e508a2 0x188457f81df0426)) (q (w 0x9c337836d0efe 0x2b242bf85cd0c96 0x18ac3ee89890f96 0xfc437186df13e2) (w 0x108c43e886b137e 0x178443d803f1056 0xd9450a837f168e 0x21d455985270cd6)))) (q (q (q (w 0x108c25584510ade 0x178443d803f1056 0x17fc4428b051116 0x279422c88871562) (w 0x12a21bfc205088e 0x12ac1bf8371090a 0x17fc44284230bc2 0x116422888871562)) (q (w 0x26fc5828205088e 0xfc415887b13ca 0x26fa102c88b0ade 0x1864102437f8c32) (w 0x1cc43c14205937e 0x178c2f283b1057e 0x1744325865103be 0x1f2c56482610b9a))) (q (q (w 0x1b9c3f487dd1496 0x2d0432843b18dc6 0x177c1d8862e8957 0x51c43882190b86) (w 0x12c28384e50232 0x21ac26483f10dbe 0x1164443844710fa 0x15ca1d8c2810846)) (q (w 0x2bfc1d888a30202 0x26fc3098621110a 0x2c1401f882b10f6 0x279422c8ab108b6) (w 0x13921d8c20506fe 0x18844df4527826e 0x86418888708ae7 0x1b4c36c86650eba))))) (q (q (q (q (w 0x108c140862f0bbe 0x184c44245c38dbe 0x2bfc35587df0b86 0xe8c26e84d70ae6) (w 0x11644438ab10762 0x20ac43d89bf088e 0xdfc58289e5007e 0x13d426f403f840a)) (q (w 0xfc4f289bf153a 0xfe10289e50a0e 0x816246804f0925 0x26fc01f861d1101) (w 0xdc420383a0807f 0x23e44f28ab3092a 0xe864df803f0a3a 0x279427383c10bd9))) (q (q (w 0x228a1d8c3a1137e 0x10342f984f5812a 0x2acc24486c306ee 0xfc28e88f9137e) (w 0x279426d83a101a6 0xdc407743778762 0x27945598377091a 0x26fc01f851d11f2)) (q (w 0x3bc54e85ec81df 0x3be4f289bf0742 0x177c2f08cbf1289 0x267456d864a86ef) (w 0x17ac31643a18dc6 0xf9c598862712f6 0x4b436b82530c12 0xe843328667128a)))) (q (q (q (w 0x1b7c4a1898b06ee 0x14744a08451088e 0x18942438497007e 0x2ac4582862109ba) (w 0x279407784590c32 0xe864df861d1556 0x25ec2f58a190c59 0x177c1f38b310c4e)) (q (w 0x250422386df0da6 0x2ac431084dd090e 0x279407784590c32 0x28544df861d1556) (w 0xfc28e88f91566 0x4e447043b18742 0xfc28e85cd0432 0x2ac4582862115fe))) (q (q (w 0x279407784590c32 0x2c1c4df861d1556 0x2b0c47045738fe2 0x177c36c83010622) (w 0xfc28e86e70ae6 0x2c143108aff0232 0x1fcc38789bf0c32 0x1b8c1d886650c96)) (q (w 0x18645588941088e 0x2aac4f280ef08b2 0xfc28e89bf0c3a 0x15fc12c85cc8763) (w 0x1c2c4d98b070c5a 0x189a2e1c6e30dbe 0x18b4315897b081e 0x27742bf89890fba)))))) (q (q (q (q (q (w 0x170c3f886510542 0x250422386e30dbe 0x188457f803f0a3a 0x116430c8ab1160a) (w 0x187455589e501de 0x1f3413045eb937e 0x1c1413d82130b9a 0xafc33689dd0eee)) (q (w 0x15cc328864b0542 0x17842f5859f0b3a 0x28541e683b1128a 0x2acc37186e70742) (w 0x228449b88f911ee 0xfc28e8941088e 0x188457f84dd090e 0x116430c8ab1160a))) (q (q (w 0x187455589e501de 0x3bc22d85c7137e 0x2bbc272421393ca 0x1d4c13242bf93ca) (w 0x26fc20484e48743 0x19d21d8c21313ca 0xddc01d85cb03ba 0x2854451839d1316)) (q (w 0xe8c1da83c106ca 0x2aac55883b109ca 0x84c15f8b050a52 0x23e44df8ab30dc6) (w 0x116422d803f0a3a 0x121c24289e508a2 0x17fc49f403b81de 0xee01f851d0076)))) (q (q (q (w 0x84e592821913a1 0x177c33286d51289 0x17343258b250602 0x2c343f687dd05d6) (w 0x98c3a587491442 0x1b8c37386df0432 0x3bc22c8941088e 0xafe01f851d13ca)) (q (w 0xafc47081470bd9 0xafe41c897b0106 0x14744f2840f085a 0x124c08c8aff007e) (w 0x13b21bbc9bf06e2 0xddc1cec40d005e 0x116c4df83710926 0xe721bbc9e501de))) (q (q (w 0x3bc22d89bf0916 0xde42e3439d93ca 0x139422d839d0926 0x2794077803b137e) (w 0x109c15f8492873b 0xd941ce840f0806 0x2c1408c8ab106ee 0x139449f8aab15fe)) (q (w 0x184c30e86210c32 0x147447c89bf1566 0x3bc2288459007e 0x19e215fc03b13ca) (w 0xed41e0836506e2 0x26fc559803b057e 0x2794077845111f2 0x2ba201dc03f0a3a))))) (q (q (q (q (w 0x194410882190542 0x26fc04c84f4857f 0x2664f280ef08b6 0xdde4f285070075) (w 0x8643f884ab11c1 0x1b8c56285c30422 0xec26c8941088e 0x14741bf8ab1160a)) (q (w 0x27940778459007e 0x26403e8aff1556 0x74434683888133 0x12cc16c8b3103e6) (w 0x16644c586b7090e 0x11642288ab30132 0xddc4a285e10c4a 0x26fc30e837f160a))) (q (q (w 0x3bc4f2803b09ae 0x24fa04cc03f0a3a 0x14744df80990c26 0x170c40a4099807e) (w 0x250c4c585e1054e 0x121430984a9127e 0x2bfc04c840d06e2 0x13a44a084510dbe)) (q (w 0x11641bf8ab1160a 0x135c4df861d1556 0x25144f280ef0076 0x188401f851d06ee) (w 0x1adc4c54099937e 0x1b0c20786df0c62 0x10ac49f897b0732 0xf941b2861d085a)))) (q (q (q (w 0x3bc228803b0132 0x147447c8ab313ca 0x98a1bbc9bf007e 0x1f745258ac9057e) (w 0x2c1455883770fd2 0x20c30e86191556 0x1b8c3738aff12f6 0x136422c8941088e)) (q (w 0x10b441c842b127e 0x114401d83e506ca 0x23e455989e501de 0xfc28e89bf0132) (w 0x124a01dc9bf0c42 0x3540e0403f8212 0x3be06c82da8133 0x123c084c39106f9))) (q (q (w 0xdde22d82bf892a 0x198a1bfc4590cc5 0xe2622c865b0596 0xec0a0813d161d) (w 0x7bc16c439d95aa 0x60452386908763 0xf3601d80ff030a 0x24f2204cae105d5)) (q (w 0x11c4249442b8c32 0xb9a242c379166e 0x2d6c01d44ab95c2 0x13b40bd839c89db) (w 0xe763e685ce82f7 0xea0bdc17b0075 0x27c55444ed81fe 0x13b401d817b0146)))))))) (q (q (q (w 0x27e01d83cd16d2 0x3fc04f81850075 0x74411e409f8076 0xea0bdc2d903e6) (w 0x192a01dc09f032e 0xa04418409f8a9a 0x13b655f8954879b 0x90e19f824306d9)) (q (w 0x1b5227aca4b04c1 0xa4c03c45298596 0xe6c1c984928ae7 0x172e36886808b8f) (w 0x125424780330211 0x173e1f585dc8213 0x99a2f5cb5f02f5 0x131c24744ab8956))) (w 0x115423c848e8bdb 0x17fe33d86b28be7 0x1822313c0fb0131 0x19ae19a86d5049e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(2,13097638680886774136866),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,9298240000217162956846),(14,15101264080),(18,1139544858761240749),(21,109962371203209),(22,1139544862318100653),(27,911162559152462534475478999119),(29,1835103),(30,1058466873409495179),(31,8929206032405955264658),(33,3189376806225323373304488776745499767196491790),(36,70427603630808318149271692),(39,950366185211486346),(40,579422437386288075773136437442),(41,1139539913106481325),(60,12550799533),(61,914325292021031050),(64,100949106390483070995275783),(69,1094501165839007912),(72,133605159518355),(75,720663361621205127),(76,873796744135131270),(77,932333094467453073),(79,111829992268435379989569618),(82,15385688009759605489756),(92,1139547609687875765),(94,1094477525197996179),(96,127007687565462),(99,846779546028163211),(101,104877783118695159373676558),(103,13577650385356503973968),(104,14094090311),(111,8671010148973427384366),(116,15503868039),(119,91269868208275),(120,12323339323644752551950),(130,1080992019110232241),(131,21270102396309607776060447882545332256),(132,1035943376841785487),(135,123705729687688),(136,15637749920),(139,127007485812883),(142,122407096840658888262115334),(144,1026944424931295426),(146,9335169527060293624013),(148,1094498968963268755),(150,9335169527061367455956),(151,123708346933398),(162,990912328639144083),(167,34346715893769085497495991580828807711499473190978),(171,129205167038618),(178,1058448728716075162),(179,72845898185577620919910594),(189,73148498426724169733521542),(191,1013430876330262673),(209,1540129),(212,100953275606853005135699982),(215,626472924476854024459007885506),(217,80273610948643),(221,194621209395299),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(241,1324083581899038726),(242,1324114368224616454),(249,1035923583082487942),(252,1080994218402029740),(253,59822521210100598451387586619736916038),(255,8855234388183685062800),(256,134156727763131),(258,972886384183664778),(262,1121529913046163637),(265,21270183513565901021192847237761589262),(269,873792346357121158),(270,2596428236360868531539409442701329),(271,10994736874783114616842),(279,837765199746654346),(280,1053944579064430763),(281,1053937981860438154),(282,1053944578930204810),(284,16308985879),(286,1089973376485867666),(288,1630361895557636173),(289,30226244894692669781499910),(319,13577348635934796931113),(330,96768701505599),(333,133603280773274),(339,940873120095347694268727517276),(340,34458075442046894512341010),(347,134156727894067),(348,1089973376486105234),(349,34458075464564892649193490),(351,1035943376841785478),(353,2596428236361126799470541478166560),(354,123615100291544634567647238),(363,133605361270923),(369,139104597016685),(370,130306826453197),(385,14020088512500382261301),(387,886438821569248121581084672103),(397,15237587128865224638526),(403,1139514621251878958),(404,15975159623998677270554),(414,80273610948675),(418,194621209362531),(423,114857140314786375599489116),(424,14794739153262386675778),(438,1468216364308684806),(439,76171477324290564715593902),(443,8486488675484553076870),(445,1013427025824710702),(446,1035941177416278150),(447,133605831172274),(449,2596428235151942711924780267995153),(451,9187564044322335940742),(452,133605831172277),(453,7545972485668620737230982064275538),(454,316948317648898574874971881534),(462,1364650067902414890),(463,972865491113787527),(464,2596428235151315378489095767769102),(468,9335079445721964552386),(471,1135041812513890484),(472,15503581334),(473,9298280542513307263156),(482,1053962173398221003),(483,981897982156300426),(484,1053955576194228362),(485,1053962173263995018),(486,6862837375892594237487),(488,118760745910407),(492,1139544861915447469),(493,8412670172896100368519),(497,13577853047339735449648),(505,16242270435),(512,136904768463029),(516,11179006164834193850394),(520,139104932921525),(533,123159194714208),(548,73449401725068866288173190),(549,1103511116020621519),(550,136904030486741),(551,5132066196407620016681475903127746),(555,1094498968963555482),(559,1121530462131069129),(560,1089990970819895442),(561,133605831155925),(564,1359923),(566,73450656274819160408129730),(571,1089990971088298185),(578,117111881121927),(596,623997044361407791259610415304),(597,153522700935622380045549748238),(600,68917073748282960992862402),(602,21269615559050743809752956564605714454),(605,8412728726838417309849),(606,10066747431),(607,120960977551507),(608,9187505493132019597506),(609,16711950489),(610,13023824698389683585038),(613,1482912),(614,103366643761299),(618,114852675792889122835365948),(629,124524082223690521716129824),(630,1876088),(634,15975159617400802197542),(639,9335079443522806939842),(640,2150183021712667094620374800023562),(649,1139536064882999490),(659,120960977551499),(660,1139540460714762419),(661,1139544311555645621),(663,94906801834354894711373850),(679,103366643761291),(680,125903880405126),(681,1067481768574460076),(682,129205234262155),(683,1117027414004367540),(684,16242229475),(685,133056612294850),(697,16174768301),(700,111230362982076263191945324),(713,72846193360509895997669536),(720,8412710712439840768194),(721,20106703344301110340738612848971055138),(724,1053958323832209555),(725,1540241),(726,13282196226605859799080),(733,1117024664621465800),(734,1080992019110232232),(735,1117020816129196200),(737,8620303888645783627377463232553007),(739,15638012054),(740,8892357587952868016288),(741,1103514964445528253),(743,8670987649669068832938),(746,1458329),(757,73148498426724169733521551),(758,74961665912330613857386646),(759,7160307149515320967715207623966800),(760,15975632503058324643854),(761,121510330286227),(763,71637267540893067799756994),(767,139104933011688),(769,113811131285550),(771,1135039063399415980),(772,1080994218401956012),(773,9298226494919463903404),(774,1135039063399211180),(787,873796744672108682),(793,11142585555746422120462),(798,10551947470165694996502),(801,990912328639078547),(802,16980074656),(803,16309223571),(804,136905506963669),(816,133605831188693),(821,9335151511563211997372),(827,139104530219221),(832,1135041812513849533),(837,1135043461982863540),(838,1135041812513849524),(839,1135043461982617780),(844,1751966233731678310),(849,127008089825415),(850,8356748936207150407575091968409680),(864,1458311),(865,1026942225639678146),(884,1945625415687847998),(891,14351864145614343323654),(892,3121521),(893,14499438098204019736582),(894,14647012050793696149510),(895,14315123789751604543522),(897,15089733908562725388294),(898,15089887040847405711394),(899,15385435771892159299610),(900,198094285153421644000561152017),(901,3481969),(902,3514655),(903,3547451),(904,21270183513565901537836806884918157372),(906,3350797),(907,3481873),(908,3514641),(909,3547409),(913,3383583),(917,2596440611529356789758327236280337),(918,68915929865480813025755282),(919,14499591230488700059682),(922,14499591248083033849922),(923,1819520228142235750),(924,788217906391629963),(927,1909596618668884030),(931,3350827),(932,3383599),(935,3481903),(937,11179303431549678649392),(940,10671571086),(941,3383611),(947,3350845),(948,80273610948709),(949,3187043),(950,2028448957264014187361744988487686),(953,16308986022),(954,14942313105852063088706),(955,15052993570294320398402),(956,3318087),(958,711649014735487006),(962,3023183),(965,3514703),(969,16980541660),(970,34155733486843123370377230),(971,2842911),(972,16617155289764583561958767352223170594),(977,1035908187906162790),(982,2596457949944716284063034502529072),(983,9187577552375861838018),(985,1089951383434608754),(986,61484137663793039905343292652800270434),(988,75264118786709951224545474),(990,810743601982406702),(994,1080944184179867760),(997,3383659),(1000,2974043),(1005,1116972981198831736),(1010,1053922586415644778),(1013,3121523),(1014,3416435),(1015,15975159623998677336106),(1020,27808651491856696322809878),(1021,15705358563),(1022,15235301551),(1024,1458335),(1025,708130115142863265445177409553),(1027,21269615559050743809829540848082346001),(1028,136355885244595),(1029,136355885326525),(1031,1139544311555596466),(1032,136903694917843),(1040,136905506881717),(1041,1117027414004408500),(1042,1139547611231781084),(1049,37783285731457754703839264),(1061,684627416971264024),(1095,139104060407995),(1097,837749804301860922),(1099,133605831123122),(1100,8633923006042501169326),(1102,927821796849270862),(1103,981864992377716826),(1106,2842959),(1112,11622025295916583190588),(1113,2292145041819039744150326808363025),(1115,123709018448032),(1117,1135006073687965820),(1146,85221144477754),(1149,1906742119637174596216205915406350),(1212,133605361385670),(1213,8264925050529462878257),(1216,1612353544764842051),(1217,1612353544764842019),(1218,136905372664009),(1219,13208413749512468447302),(1220,3383655),(1221,9150621011627119288416),(1222,9150621011629736509529),(1223,9150666047626010296409),(1224,6420237140058287759494),(1225,3449209),(1226,3088753),(1227,9150593986187708997784),(1228,1026940025743884441),(1229,319511),(1230,13872496542763753201752),(1231,2892063),(1232,106691171848117653227094030),(1233,1860057022767808574),(1236,316948316947827721182359568416),(1237,316948316947827718983336312864),(1239,2892091),(1240,8855473062466563088465),(1241,3481959),(1242,15680263944040574664742),(1243,1697927436182470718),(1245,133605428519114),(1248,1661898639163506750),(1249,316948317538168568636850552880),(1250,4787213233618450788608549353701516),(1251,3547423),(1252,134156727500883),(1254,16308986006),(1255,11745280135),(1257,133603280773290),(1258,1927611017178366014),(1260,2482463),(1261,1458199),(1263,106389641527148872540037137),(1264,139104530219189),(1265,708130115585585138057680773134),(1267,91277847263391892245962766),(1268,747772005199160331514836926478),(1269,8965991420966902775942),(1270,14027399318),(1271,905332938186752167),(1273,127008089890966),(1274,91579599102934788543299598),(1275,139104596893867),(1276,123705729663118),(1277,68917073743779359821660314),(1278,16712007833),(1280,87971601793177),(1282,124524082331790107717861432),(1283,103914453041182),(1284,3514721),(1285,3481935),(1286,12685058214),(1287,16174620832),(1288,1085491219751575712),(1289,2744623),(1290,1121521666105114818),(1293,3383643),(1295,2842939),(1296,3416379),(1297,2580767),(1298,3121499),(1299,1134987379708313724),(1300,1008886590141939808),(1301,136904701575369),(1302,2028448957264014187371642338213922),(1303,76472970819351584162988192),(1304,1891582220159402046),(1305,9335079445721964413122),(1306,139102986281120),(1309,67705712620638843091812430),(1310,8412728724089973891266),(1311,14765744323),(1312,11585361456711785209882),(1313,16980418780),(1314,626465670036407043956284080288),(1315,10403102867),(1316,316948316837003123408071114778),(1317,3547439),(1318,103365838479520),(1319,139099966382240),(1321,3416445),(1323,1121529912374952103),(1324,1040456870933176495),(1325,1135006074023149614),(1326,14315123807345938333762),(1327,16980418748),(1328,67706487482978475872878638),(1329,139104933011672),(1330,12550815917),(1331,103366643826827),(1332,13023680565607273906190),(1333,120411019985043),(1334,716150965162065966),(1335,1843359),(1336,842269348257251467),(1337,1597590),(1339,16174776495),(1340,1139547611231699122),(1341,3121487),(1342,3383631),(1343,2892111),(1344,3416411),(1345,9298280537558256320614),(1346,2744607),(1347,10588854480660022738958),(1348,136354475286653),(1349,1117015863494451230),(1350,136355549806721),(1352,13208670462387877109858),(1353,132503769030816),(1354,139104395567264),(1355,927837191353917486),(1356,125357010591919),(1357,102266259619903),(1358,990912328639307915),(1359,1117012564959494239),(1360,108203325499062034197168166),(1361,41210936217137443824796279840960725022),(1362,1117005967889727583),(1363,783706608773414958),(1364,82473171107974),(1366,8929278060856559296542),(1367,8634085096041432768608),(1370,16309330130),(1371,232747236229651964539936358414),(1372,316948316837003108563388907534),(1373,103366643851434),(1374,12550840490),(1375,2040037),(1376,309521584070648513799190675530),(1379,3449203),(1380,3383667),(1382,3039601),(1383,8301953677456122576942),(1384,1135037413930401964),(1387,11812470845),(1388,9298275992726473170974),(1389,3088755),(1390,13909376520112424370226),(1391,139100771664026),(1393,9150422825756194070571),(1394,1026924630433398923),(1395,932333094467453063),(1397,111225898279992692725637137),(1401,1139544862318485724),(1404,797233351916126238),(1405,1139531664621740211),(1406,15503917191),(1408,8264789916147932979215),(1411,3481963),(1412,76473708765686722736128212),(1413,13355929156954310008879),(1414,3416427),(1416,1139545411738575036),(1417,14698438810),(1418,102266259562559),(1420,9298086821201158496334),(1422,114852675792884724251983932),(1423,8412728722990328021142),(1424,123708951306390),(1425,133605361270938),(1426,111225898334040836727767088),(1427,3449191),(1429,14094229639),(1430,8412710712439907877058),(1432,936862535503896711),(1433,68916852346815081822617794),(1434,1026944424662892738),(1435,115462613680263),(1436,8892357587952331268290),(1439,8412728729038447247554),(1441,972892982260392139),(1444,136903694622889),(1445,10738720915),(1447,118761350373583),(1448,125908712800351),(1449,14496194631),(1450,136905372786904),(1451,106389641527148872540094481),(1452,134702725243050),(1454,720663361889640587),(1456,133603213492374),(1457,123709555318944),(1458,42041703724427696156305433852374433964),(1459,87971601793171),(1462,1417376),(1463,102815948423322),(1465,1121520016770539680),(1466,123709823721632),(1467,139104060407869),(1468,827042477460491789297842208840),(1472,1080987620124303566),(1474,3023201),(1475,123705729695894),(1478,10588854486707538051098),(1479,1094503914617913483),(1480,1139544861244612796),(1482,86745150360733360006561824),(1483,120410617782426),(1484,133605831098555),(1485,15503376519),(1486,9298280542512233480372),(1487,123709823754385),(1488,316950433453550339013697060920),(1489,316948316947827721182896439328),(1491,2596440615458919240968511177744446),(1492,2028466290842674116885172300431366),(1493,70730278001252019864174786),(1495,130869688240410236721217550),(1496,1728659),(1497,1310781),(1498,13356005721448725102666),(1499,109412682498185),(1500,13614273655877214765116),(1501,1540249),(1504,316941969902793790644325449754),(1505,104879037654952797627154464),(1506,86441553675596823252877329),(1507,134156727894203),(1509,12550815914),(1513,1441853),(1514,111225898279994892219064399),(1516,316948316837003108563388940310),(1517,11342708881),(1520,547208187344234251881265217568),(1521,1035925232752582790),(1522,2072736),(1525,1873567821649920062),(1527,1715941834691952702),(1529,1532057),(1530,1228839),(1531,133597307232307),(1532,14497235079),(1533,15503450247),(1534,1094473127419953215),(1537,16174776489),(1538,16710967385),(1539,8486475166888452751554),(1540,15101296848),(1541,14094483545),(1542,106691171848117653227126798),(1545,16712106209),(1546,136904298954960),(1547,1013412182418006079),(1548,126455783997608),(1551,16308756627),(1552,13208413754460270772294),(1553,16174547089),(1556,14161428627),(1557,136904701575337),(1558,136905506963637),(1559,316950433269073898775002185808),(1561,106391412554193186776088656),(1562,1121523865061335251),(1563,94904034426425421198606367),(1564,1360007),(1565,1720455),(1566,13355892871),(1567,8377169990560844665221493656510538),(1568,1532064),(1569,123709555343519),(1570,123709555318943),(1571,1058469622188753101),(1572,14564352178),(1573,8855486620552901755047),(1574,75264487744119319828168871),(1579,104575551798932479471476767),(1580,9150593983438795636934),(1581,11946827945),(1582,76171477315282266889027794),(1583,2596440611529356789758327236247569),(1584,10737918001),(1587,3121511),(1590,1540145),(1592,1974417),(1593,417815),(1598,69521315274640093655662786),(1604,20771479616325677961960456857401491490),(1606,1080959579356135568),(1609,132503701921952),(1610,316948317538186588533857845310),(1612,139104932790485),(1613,120960977551387),(1618,1139545411738632373),(1621,282280555201983913344918634514),(1622,2072609),(1625,104576031423286146071412815),(1626,104579868404601372392775759),(1631,9335169527061367455961),(1635,9335115476166841483452),(1644,7627097173532032990508998829146153),(1645,114852675792886373922201692),(1648,16979853361),(1652,1089990971088339142),(1655,14497136793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98417381dd08d1 0xb4a33aca4b0e1e 0x1b62313c2d90c4e 0x68401d46798c0a) (w 0x27e371809e8d23 0xea355c5e10d8d 0x1cec0f246ad94de 0x4ac0c146b98df6)) (q (w 0x1b462a6864c8d9f 0x1bee043808f1055 0x1bec43b80831069 0x1c7654b80008e03) (w 0x18c238fc4af0075 0x105416147318832 0x23c55c42c38dea 0x105426285388e67))) (q (q (w 0x13e427244c58dea 0x10541fc47418772 0x1d5e37a8bd48e8b 0x1ba222fc39708bd) (w 0x2c3d9475d8fde 0x2a3b0c9510022 0x1d823b1c28b0512 0x1cb23b2c28b0512)) (q (w 0x8d23b7c28b0512 0x2c4494235848e 0xfe23b8c8e30022 0x543b8477b914a) (w 0x136423984608ee3 0x2c008877c8f03 0x1e141fc478390fe 0x1e1e20c83ab164a)))) (q (q (q (w 0x1e0e43f80150f05 0x1e2636a847f0aad 0x2b74354478f8db2 0x1b9c37087868f23) (w 0x17ec3c480528f0f 0x2c442ab47898632 0xfac30a86088f3b 0x27dc36b86d50466)) (q (w 0x182430a82328f43 0xd7c23f86d90492 0x1e7434547a98f42 0x105c211891e8d17) (w 0x4fc09d8a288f3b 0x6740c247bb91c2 0x42607481088f7f 0x1f0649984a310ad))) (q (q (w 0x23822dfc5c70b7d 0x177431147c98342 0x1f5622189c48f9b 0xafa3ebca7d07f1) (w 0x1edc1a247d98c3e 0xeac1fb47058e0a 0x151c1f4816087ef 0x4ec5b343e98a1e)) (q (w 0x2cac01c803e8f6f 0x139c5cb83c88fbf 0x3f405081868793 0xb6e0f682da8143) (w 0x42222ac45506c9 0x2aa40518033007e 0xbf201fc13f0286 0x2ac0c341098286))))) (q (q (q (q (w 0x11842f647e38132 0x24822f6c35906be 0x199c42147ef9632 0x18443fd47f3908e) (w 0x19ec36a481b8c1e 0x207e1f58608903b 0xfe2413c28b03b5 0x19944e4482d94f6)) (q (w 0x22362f0888290db 0x207e36a881f0dad 0x225625181910439 0x10d621a843906c9) (w 0x312a21cc6951345 0x228e35986b50736 0x1a3423d835b1899 0xf5c3cc48a79146))) (q (q (w 0x18ac11f81fd0582 0x1bb431686c70d8a 0x1e661e1852683fb 0x110622083590885) (w 0x18b2221c4150a6d 0x19542ac48ab8b36 0x22fe1888334915b 0x17d62fa8ca515e5)) (q (w 0x22fa464cb390a85 0xeac26948fd8532 0x240609c84e289a7 0x1184674800906f9) (w 0x1bb42f08c9492fb 0x269610c85cc92ff 0x1e0a4d3c4ef10f1 0x1a40a449ad83d6)))) (q (q (q (w 0x251437989769373 0x6f416949bd9512 0x184c30e85bc937f 0x15344da873e938b) (w 0x78e0f1857e936b 0x61416c826d0675 0xa3c19d426d81fe 0x272e54c833a9393)) (q (w 0x2a8c3c181dd1419 0x9dc147824b14b2 0xd9c43f83370676 0x11fc23986b5091a) (w 0x9b443a887f06ca 0x15145b1832d0dc2 0x274624b8549081e 0xcec4ebca99066d))) (q (q (w 0x189a4e8c9d106ba 0x76c0088015037a 0xb3c12587630f06 0x2afc35a83370676) (w 0x2796136888893bb 0x9b443d84a31091 0x125c4e889dd13ca 0xa2c19d49d1865a)) (q (w 0x2d9a4e8c9d113bb 0xae2077c0f501de 0xb2c32b89e581ba 0x23241cc8c4a93e3) (w 0x18542de49f78a86 0xd7c21f49ff8732 0x27c42474a0386b6 0x286635a8a1785aa)))))) (q (q (q (q (q (w 0x1e0c50ec2cb05a5 0xcd4145828904de 0x21ec25188890d6a 0x65c42481ab0296) (w 0x28de4e8832d092e 0x30ba51cc9f105a9 0x3e43be4a518bc2 0x30e252ac48f17f2)) (q (w 0x295422d877d03da 0x29be3f586c694ab 0x138253ac61f1101 0x21ea53dc4f90776) (w 0x274444484a30356 0x1ee2547c32d1092 0x150c27083ff0c3e 0x29ec1c9836509ee))) (q (q (w 0xcd21ffc6b7091a 0x27dc2e584e184de 0x11444f882d303de 0x21d452a83ff08b2) (w 0xffe35b86b510fe 0x27de2468393180d 0x29563f889b30afd 0x2ab4169864b03ba)) (q (w 0x111c22c89f1110e 0x186c30f888113ee 0x166433288750c42 0x125c54786b50d6e) (w 0x29ee19686e505c2 0xb6404e845b0379 0x29cc3ac80a1091e 0x319c2bf4a8f81fe)))) (q (q (q (w 0x29ec51b8a8e9533 0x3745544a7b892e 0x28424782d5013a 0xcd2050c0ff0eb2) (w 0x282547c2890646 0x2942050ca37092e 0x118453c888b09de 0x3e44f88475082a)) (q (w 0x21dc4fb8883110a 0x185430f87fd142e 0x19942cc86210c36 0x128c44486b50d6e) (w 0x212443a849710f6 0x35415c4a3790f2 0xb4a528c2d905a6 0xb2c19a8a7984de))) (q (q (w 0x182436d4aa3859e 0x1b840d58a369557 0xcb405089d105c2 0x3fc4f640a194f6) (w 0xdec622854906ca 0x232c46084970342 0x1ad407f8a1693a3 0x274446384a311aa)) (q (w 0x125c0508a9b109a 0x28619586e105c2 0x92c16682090f79 0x44c08a83370676) (w 0x82624b819b01d6 0xcac104819b04d9 0x3cc08942098142 0xa2c1448783059a))))) (q (q (q (q (w 0x69424b83370676 0x82454d832d0142 0xc743c140a185c2 0x12ec50841138642) (w 0xa4c3c1420986b2 0x185c44042cd8532 0x2aa2426c6950977 0x3fc3ac813f0276)) (q (w 0x12341c986b68277 0xe41ca804693a3 0x1ffa08ac493022a 0x156a21cc99d0872) (w 0xd343fe455b869a 0x154e12785528ffb 0x172a027c34b009d 0x36c3c045cb88fe))) (q (q (w 0x1ee02f807a8f03 0x312a305c56b0c15 0x6942654a178ad2 0x16861a485a0946f) (w 0x2c9253dc52118ad 0x543964ab18dda 0x135637584d48e5b 0xb6a559c6ed1639)) (q (w 0x148c40142db8202 0x278e29089e29007 0xb0a00dc03b0035 0x1bd422142c38a36) (w 0x1e260ea87888887 0x2eaa4e8c4b313a1 0x2ad462e4ac3947e 0xd0e1a18caa958b)))) (q (q (q (w 0x228a01bc6f5006d 0x1bc421c48a3957e 0x2b2e3758ba08873 0x3362459c5231165) (w 0x158c6444ad38de2 0x87637a821c95ab 0x41a2d1c5610b45 0x1bcc44a41078de6)) (q (w 0x1a9637886a4912b 0x19d22f7c6ed0bdd 0x1c05746758656 0x76c39640ad815a) (w 0x1cb619689e2815f 0x1d124f1c4b308ed 0x18843ec47458a36 0x110e28d84428fb3))) (q (q (w 0x1312153c6f1054d 0x147c5d344c58a36 0x26d634b89b48a37 0x84a06fc22b01bd) (w 0x92430442138dda 0x1a426d83ca95bb 0x1dc6471877095c3 0x2ba644b868f0cb9)) (q (w 0x15fa11ac23504e9 0xc7c19a4aed8a9a 0x249420b884695df 0x2bce089833495e3) (w 0x185454d4af583ce 0x2bfe0cb833a95ef 0x2c0e15c800903e5 0xb4a582c02f05b1))))))) (q (q (q (q (q (q (w 0x2bfc57b4307860e 0x7bc50b4af785c2 0xb1c359845f05a6 0x7bc451445f859e) (w 0x1b1c1d5882c961f 0x222c27385e110f2 0x1b84332867b13e2 0x20b619682e10dce)) (q (w 0x1ad4588c4870cb5 0x1944158419105a 0xae43be809300c2 0xb1c442888310ee) (w 0xb4c582817901aa 0x18843fe827305b2 0xc0419682e10c36 0x1534301409380fa))) (q (q (w 0x5c007864d0fc6 0x199433d82b911a6 0x1e9446688a31592 0x2d5c01882a103d6) (w 0xb6416a8327063e 0x5e400d88c7105e 0x234460b819f02ee 0x1b9c37280931536)) (q (w 0x624050832b05c2 0x440ed81bc8127 0xc9e4f887d884e7 0xae2301c0ff05b1) (w 0xb4c06a82c71622 0x1f6619a86b5161e 0x5544e886070fa9 0x19ec33e81ab034e)))) (q (q (q (w 0x27c4123805d00d6 0xcec169827514a2 0xcd4167869b09da 0x79c08946078026) (w 0x3e4080877d0c0e 0x1ff43ec832d0c42 0x24c0cb8a9b0c36 0xcd41708af70676)) (q (w 0x2c3c0f683268127 0x24c193c2d905aa 0xb8419d81971536 0x2c3c16c409395ee) (w 0xb0c2f08a068c0f 0x2840d5818910f6 0x188443b861b1106 0x221404988890b36))) (q (q (w 0xcd430f888115ee 0x20aa049c32d0c06 0x105420c887b0362 0x24e049833a8fab) (w 0x1f664b1859b12ed 0x20e420c86211229 0x20b631088348fc7 0xcb457f8af50125)) (q (w 0x20be58a82d88127 0x24c1708aff1535 0x281e0cb8be48127 0x2942417c203105d) (w 0x65c2654af58406 0x2bfe2d786b295ef 0xcdc125882f0f79 0x24c54d8af7032e))))) (q (q (q (q (w 0x6f2195c2e10656 0x20b2417c62703da 0x24c2118415051a 0x684136482d8656) (w 0x24c14687e30656 0x2452136c82d0656 0x1eba3f1c8390832 0x188443b47af8cca)) (q (w 0x9b4146882b0832 0x9b61958093065a 0x20b635982cb05a9 0x62458ac113066d) (w 0x28437386e10a72 0xcb4049832b0516 0x2c666198336962f 0x1acc58dc2cb14f1))) (q (q (w 0x187c440859b1112 0x1eac38586310b32 0x1b84079884913be 0x9b413b80a10dce) (w 0xa243c1828d1056 0xcb4049832b0516 0x166c359888893bf 0x282458b4b1d8b32)) (q (w 0xb2c58e86310fce 0x1b841d882d51102 0xa243c1826d04ee 0xcb4049832b0516) (w 0x187c1954b1793be 0x220458d8b1c964b 0xa2c1448783164a 0x2c6e19680930656)))) (q (q (q (w 0xa243c182ad14f1 0xcb4049832b0516 0x2c760d5833694f3 0x29e44438ad9063e) (w 0x1e0c0508889133a 0x2c5c43d828b0512 0x2c6c31887e11326 0xcac04986e104ee)) (q (w 0xffa53cc26d065a 0x27441c98ce90f02 0x1ad441085bd0d12 0x29e460a84af0d6e) (w 0x1e0c31282e10ade 0x21ec195828b0512 0x29d4049832d162e 0x1b5a1ffc32d0656))) (q (q (w 0x1a2618f83370a7e 0x2b6444382ad060d 0x264c35386650d12 0x18c43ee87e11312) (w 0x1b8459288810b36 0x9b413b80a10dca 0xcac14582890f06 0xcb444483ff0126)) (q (w 0x1b9c3708b18860f 0xcb443d826d0142 0xc1c31084408143 0xffc3128093051a) (w 0x277c43d43078656 0x7bc4ff86b70a82 0x117c19b82d505a6 0x1e0c312830707fe)))))) (q (q (q (q (q (w 0x24c195828b0512 0x2e140504441865a 0x1ad42cc85410c62 0xcdc22082cb0d66) (w 0x9dc370830708be 0xa243c1826d0c4a 0xcb4049832b0516 0x543d140a187fe)) (q (w 0xa2c14487630022 0x4400a87da84db 0x291a183c9550016 0x178410e43ff81ea) (w 0x117e07f8a728883 0x24c344c26f05b1 0x2844efc0ff0656 0x2844ef8af88143))) (q (q (w 0x24e19680930656 0x1adc359847b0d01 0xa6445f85b7066a 0x2afc15582b3015e) (w 0x121c5cc40a18ae6 0x1ef2196c81b0657 0xbea4efc2cd065e 0xcbc3be49ff81a6)) (q (w 0x2a6c55e822d01be 0x2266185889881bf 0xd40e881f301be 0xc2c16a89ff05a6) (w 0x37e30a8a9b0556 0x1854149829913bd 0x3e416a40df81be 0x291e06f833a93bf)))) (q (q (q (w 0x1fea3e8c7d10ba1 0x1dcc53acae903d6 0x37c14a4a798566 0xb206fc615148e) (w 0x2cd2016c6010d16 0x2a6436342958a1e 0x1b9437085e10a9a 0x2ac43c283fa948f)) (q (w 0x22c10187729533 0x254433389588117 0x199c3b04af992aa 0x4400a87db144e) (w 0x70a58bcaf90016 0x159c0058011002a 0x2c6e15580ae9633 0x76c00880150379))) (q (q (w 0x2ca61448078964b 0x27dc595c4750d19 0x2482597c6b70d6a 0x25b259dc8430832) (w 0xcd259ec9710cce 0xc2c55e8b4184d2 0x1934566862c968b 0x1b94370854d0b36)) (q (w 0x2d1e1458334959b 0x196a5a6c47f0951 0x11645fc4b5b88b2 0x2d9e14b878296bf) (w 0x2da658d824f00f1 0x22125b5c0f305b1 0x1be45584b7181be 0xbf418b8b1a8df3))))) (q (q (q (q (w 0xaac17b4b7b85fe 0xfcc2ee43138626 0xa4414b8b1a87e7 0x24c5e5887096fb) (w 0x21c4187854e96ff 0x34c17f4b838126 0x2e2615882d5170b 0x31025c5c5ef0885)) (q (w 0xc3c19a4b938312 0xb525d2c2031743 0x2e9e1598773006a 0x7a45d6cb1b05a9) (w 0x2efe61c8bbd806a 0x1e0a3c3c78710f1 0x69c14f4bc994ca 0x2f3630b88829797))) (q (q (w 0x2f3e2de839b0d69 0x1aa4325846503f9 0x2b1c3ee880d0d4e 0x17343e787cb1326) (w 0x21ac4398aad0b36 0x178437286e110fa 0x1e42325c8871106 0x1b5a3c8c6e50dc2)) (q (w 0x2cb25e8c8090f02 0x123c24a8a730722 0x8944e98788965b 0xc5c4e94225861a) (w 0x155a18bc09310e2 0x7e640f878f03f2 0x1df25eac2e50c11 0xcda5ebc00d0026)))) (q (q (q (w 0x21c417e8bdd829a 0x16e45b44bdf8126 0x21fc3028bbe8b73 0x2c125b4c09310e2) (w 0xe5c35b40318062 0x16e435b4b058732 0x4d43be8b6906ca 0x21fc17c86d905fa)) (q (w 0x1b5c34284cd17ae 0x2854049887117be 0x1df45b48bd710fe 0x1b6426682fd026a) (w 0x16e6049887117be 0x16e25b4c4890b2d 0x16e604988710622 0x1a325c1cb830ef9))) (q (q (w 0xb4a5dfc2b30556 0xebc5df81d5177a 0x2e0c5d386b308f6 0x16e4049887110fe) (w 0x7c406f88a297bf 0x2e0c5ef86af1872 0x1e0c18b868c9707 0x1ad42de8b5906b6)) (q (w 0x24c438861f0d6e 0xc5e5c180df0b72 0x1dcc30f8621165d 0x21c418b81d103ce) (w 0x2e0c5eb85b90126 0x2cbe1058ba0862f 0x2e0c35b809310e2 0x2f9e080877c97bf)))))))) (q (q (q (q (q (q (q (w 0x1c0456187871105 0x16f44e2861710ee 0xd6c1af847f08ea 0xa4413b8bbf1056) (w 0x2af43c1807914ca 0x1ad435b888517be 0x2e0c18b886f01be 0x16e4445809310e2)) (q (w 0xc2c4d688a6862f 0x21c443f80df061a 0x34c05e82f70126 0xc5c15882d305aa) (w 0x2f604988710b72 0xc5e0498b8910e1 0x16e6049830f10e1 0x291a3c3c5e11599))) (q (q (w 0x2dc24d6c6670b36 0x291e05e88890b36 0x24c43885b91575 0xa9c23581fc9577) (w 0x93c3c7446b8bc2 0x2e0e45f8b7183f2 0x20344ce846b1116 0x1fc4564870b0ffe)) (q (w 0x220c556864d0f22 0x1b9443e886b10e6 0x274c44380bd1112 0x2aec04988710b72) (w 0x37c4428b7f0542 0x1f541fd446b948e 0x123443b870106ce 0x21bc19b86e70c32)))) (q (q (q (w 0x21c443f8b7d0ede 0x16e418b8bd70126 0x111c19a8497110a 0x2b244c9864f133a) (w 0x1b943ee87e114fa 0x274c44380bd1112 0x2aec04988710b72 0x37c4428b7f0542)) (q (w 0xa04415464f88d6 0x1f862dc83348f23 0x20ac30c841910ed 0x1f8413b8b7d0c62) (w 0x1b8443f846b0c9e 0x22145bf809310e2 0x30e2235ca4701be 0x11ae235888103e2))) (q (q (w 0x1df2327c61d10ed 0xc5c17e846b026a 0xc5e04988710b72 0x199419b814d0dad) (w 0x221c18b8ad905fa 0x21c42dc80bd13a6 0x34c3be40bd8126 0xbd416982d5006a)) (q (w 0x2f4049887100ce 0x21c418782fa862f 0x7fa235c3170126 0x37c19a824516fa) (w 0x2f9a0ffc2ef04e2 0xac40ff82d9045a 0x21c443f846b017a 0x1f5454c45b98126))))) (q (q (q (q (w 0x165c43b870106ce 0x2b6432588810c3a 0x221c10886e71116 0x9dc442833703fe) (w 0x1dbc14f820b10de 0x9141588bd70556 0xcd443f8b7d01be 0x156c44180bd05de)) (q (w 0x11ac15988890b72 0x16e40fc809310e2 0x91406f82ab0566 0x21c423582ef066a) (w 0x57a0fcc0bd0126 0x2f9c02e8a150a2a 0x11ec08583af01c2 0x82c0fc86b70d66))) (q (q (w 0x9143b78b7d053e 0xc5c06f8335066e 0x2f5c17782ab0566 0x11ac0ff82d90562) (w 0x21fc0498871017a 0x7e61778334817b 0xb5416c81eb1635 0x1bac5f784d483ff)) (q (w 0x134443686c8862f 0x2ab42cd857e88d7 0xece1d986b689ab 0x1a4c18b45b98b6e) (w 0x192e33981c6862f 0x19323f0c6191105 0x175c11947f194de 0xbea2ebc2490c3e)))) (q (q (q (w 0x1ac5914315862a 0x54425406b80ce 0x2174005885d0022 0x4400587e490db) (w 0x1cc2437c94b002a 0x1c2438589d50aea 0x1cb409187290e1a 0x6fa523c0850832)) (q (w 0x2272537c0150016 0x246400a80110016 0x2aee1ee863e9533 0x2b6600080931179) (w 0x24c10c839d13cd 0x1b5431d86b2873b 0x76c4df463b866a 0x54008800b0526))) (q (q (w 0x18ec2b68687015e 0x18ee19a82931806 0x445bfc00b137d 0x2bc0ed8b89802a) (w 0x2bc00a8b7e97af 0x76c34d84ed0022 0x18ee192863a96ff 0x249a53fca7f0a65)) (q (w 0x1fe25efc9150756 0xc4417c4be78756 0x2fb637989a897d3 0x4400a800b1451) (w 0x2fc637989aa97df 0x2ffe28f852110ed 0x30060c5818d1071 0x24c13189d90e59)))))) (q (q (q (q (q (w 0x30460088018981f 0x1e8a5f7c93917dd 0x252400880150016 0x306e18f8336982f) (w 0xfe23b0c0150ec1 0x303a509c2631426 0x13d43744c1d8106 0x8640c78c1c89eb)) (q (w 0x2e5c59684e2984b 0xe6c4bc4c2788b2 0xe5c4bc4c2f8726 0xf044fb4397871e) (w 0x197c2c380d50382 0x11fc3308b5f12f2 0x2c8c61783650b42 0x138c5cb8b13184e))) (q (q (w 0x23c4d045a188b2 0x148c47d465f8886 0x24c376873e91f7 0x30c60cf83389627) (w 0x2f2619c08f156d 0x15a43584c45865e 0x17844d24c4b8ada 0xd2c1ab8ac4989b)) (q (w 0x88c4e94c4f869a 0x176c1194c51861a 0xa4419c4c538ffa 0x1bb420c87ac98ab) (w 0x48c041816e8f5b 0x31760d0818298af 0x1aa260ec2191839 0x13c43ba49b7936e)))) (q (q (q (w 0x14b62968ab298c7 0x319627984f10eed 0x318a15bc665056d 0x115c1b244f389e6) (w 0x319e1d18a7a98c7 0x30a615a8c290cc5 0x303629b81191819 0x14da634cb070b99)) (q (w 0x1c0c6324c6b89de 0x2d760958b5c8e07 0x2ae208fc11f0ded 0x31a45894c6581c6) (w 0xca43744c698bc2 0x168e2d1857e8653 0x11ae5298a8108d5 0x31aa637c70b1625))) (q (q (w 0x12d2635c6ed0846 0x1474049812309de 0x28f42a144b58dde 0x31d6211862e8a3b) (w 0x16b263bc67b0dad 0x16b62bf8583070a 0x1b2208fc11b023d 0x9dc1314c7989de)) (q (w 0x24c10c875c98f7 0x152428784c08ebb 0x9dc13244c18a8e 0x13fe27f86d698ff) (w 0x1cc20bfc1b102fd 0x27641314c818fba 0x13bc091846a9907 0x290604981231482))))) (q (q (q (q (w 0xb9a642c0e70589 0x32415d4c878432 0xaee04982eb05ce 0x229a644c54d18d1) (w 0x412645c8a30596 0x41653185ff0736 0x17fc63b839b0a25 0x1a1c5e74c7794c6)) (q (w 0x21c1fc4bcf8822 0x5f408c852e991f 0x279c130807d03ba 0x292c38782190126) (w 0x986047872c82fb 0x138a094c2b50251 0xeac585452f8296 0x32460f38a509617))) (q (q (w 0x18b264ac68714a1 0x266c0b845718ae2 0x10244f34c9784ce 0x1bf438944098432) (w 0x16bc1478c188e27 0x327e4d08538993b 0x49a2a7c2290a9d 0x99a093c6fd0e42)) (q (w 0x13aa390c17113b2 0x108c4b844eb892e 0x20d420a884093b3 0x9145b74ca18f3a) (w 0x53417d4ca380f2 0x11fc5df4ca582aa 0x32a62e586b4994f 0x244a655c6ed127d)))) (q (q (q (w 0x14d429c84ef082e 0x32c60098232995f 0x29ba65bc08f02e1 0x25b2537c1db0022) (w 0x8ca65cc843043a 0x1d8265dc2f914ce 0x13bc41b476192a2 0x269c4454cbd908e)) (q (w 0x38c2f882d8934f 0x29422f8cab90dd2 0x15843534cc183d6 0x200c41c45618aca) (w 0x331658d8c189987 0xc560088b1b0629 0x304600580151821 0x52600380090291))) (q (q (w 0x2272664c20714a1 0x26fa099c1370266 0x2b8c4b449bf8382 0x332e15685d495c7) (w 0xcfe19f834111f5 0xbe453386c1037d 0x1b065df86b48683 0x23ee48e85e1123d)) (q (w 0x1b621f1c7dd07c5 0x543e24a678a0e 0x24b2666c0110016 0x1aca667c96b09de) (w 0xc0436a4cd18cfe 0x335632a86b299a7 0x29ea61bc219186d 0x1b123e8c2190fa2))))))) (q (q (q (q (q (q (w 0x9145374a25944a 0x3366191802c99af 0x25ac4b2863b12d1 0x220c62b883e99bb) (w 0x315c41a4cdf91ce 0x86441f4ce390ee 0xc7c1834ce59062 0xc7c40f4ce78646)) (q (w 0x2212676c1d519d7 0x194c24847918f22 0x1bd437789708923 0x23744f3891c99e3) (w 0x23a410c896499e7 0x211c109884099eb 0x222a67bc831107e 0x84a67cc8ef0e5a))) (q (q (w 0x245441c87e3010e 0x33f61018b6a99f7 0x288e0b88a2305cd 0x33fe0e881d5053d) (w 0x340646e808f10e1 0x21c444582131109 0xcec67e8c8c9a07 0x12ae10c84aa9a0b)) (q (w 0x256a1e6c3cd11d1 0xa0441a4d078d2e 0x37c00d4d09923e 0xd241e181c89a17) (w 0x337e66f892c9a1b 0x2f62687c54d1349 0xcd2688c11901c6 0x342c0004d138526)))) (q (q (q (w 0x213c13088489a17 0x17c268ac85510ae 0x2c44f4d178106 0x294200ac0150022) (w 0x34660f585b30bfe 0x248a666c94f1999 0x20da68dc8550946 0x1ae268ec83104c2)) (q (w 0x18c413285a7036a 0x24a400a41b58502 0x1ae625188ec802b 0x1f0468d8d1504c2) (w 0x347e25183069a2b 0x105c42284a31051 0x348629a85371a36 0x10e4e3871b0085))) (q (q (w 0x1c6e58d8a6f17d1 0x25da691c83b1821 0x213a692c8690946 0x13bc57846b98d72) (w 0x3492693c5390a6a 0x3332694cd2109de 0x349a695c291053a 0x69c19d4d279a52)) (q (w 0x33e2696c2971a53 0x1e9c4e38a5318f2 0x4743254d2f8f62 0x39c44888d911da) (w 0x15940b8816f0e5a 0x82c3b983b2823b 0xb622b2c1d10406 0x10544c7464b9916))))) (q (q (q (q (w 0x149429a85371a36 0x63c0c888489123 0x20ac0c6882891b3 0xc845eb4d3191b2) (w 0x34d65068a509a67 0x34de49288fb0d95 0x5640ae848101c1 0x306461680ae82b3)) (q (w 0x1c0a240c6111036 0x1074044808d0236 0x245c48f8ab917b2 0x2ba08dc8f11136) (w 0x69c5b64d3989da 0xc8418e80149a77 0x327a69fc3371a7b 0x327e62287011942))) (q (q (w 0x333c49782810881 0x110635d84ef197a 0x27126a0c3250b55 0x350e2ff8a630736) (w 0x299e19a824f14cd 0x33620a7c46f029d 0x2df460c446f83aa 0x297c5338cc499b3)) (q (w 0x2f742fa4d458622 0xbe417d8a6f1132 0x297c31d846f1636 0x34c273446f8622) (w 0x141c5ea86d88beb 0x2f560e7881f13e2 0x2f7614983210669 0xab45ad856d015e)))) (q (q (q (w 0x183c30887fb1832 0x139c0a684de9a8f 0xf0c61d81ca9a93 0x2bc5b68d490692) (w 0xab415a8459156a 0x72e12b86171832 0xb6424a8039057d 0x5b44cf88909877)) (q (w 0x267e26f811909d2 0x352616985910cc5 0x25e266ac58519a9 0x12526a5c6b70b12) (w 0x353e16c8d4d8b2a 0x352c35782d116d1 0x11646a48cd516b6 0x139e4cf84e69a97))) (q (q (w 0x267e24b81a7193d 0x25e41b9858f18c5 0x139c1dd8069133e 0xab4057809916da) (w 0x38c6a58c4f1a92 0x11640748ab51a9e 0x318e62282570c46 0x40c0c68d470396)) (q (w 0x10544d541cb84ae 0x354e22c84e29aa3 0xcec19a814b02aa 0x13ac4bc4d558532) (w 0x27440b6837d0e46 0x137c273811909d2 0x40407c8d0d1646 0x116430b8c3b01c6)))))) (q (q (q (q (q (w 0x5c4696870089d7 0x13a444887b1138e 0x313c04c806909c6 0x35240718d4b09ce) (w 0x95c31180e91a9e 0x355462284eb08b2 0x3a60c681030396 0x20c21182810425)) (q (w 0x139e1a48b328397 0x19844bc840709bd 0xcda275c45908c6 0x2c8c26f814d02a2) (w 0x2b144e884e708b2 0x186430e87fb09d6 0x262273c459156a 0x139c07444eb953a))) (q (q (w 0x1acc25985bc81d3 0x1ada599c6b51647 0x30ec2de80e3133e 0x2db459989f113a2) (w 0x2afc60c82ad015e 0x267e30b860f04ae 0x1774129824f0669 0x13bc32f4227844e)) (q (w 0x5454c88bb199a 0x70416c80e3044e 0x343612b8c1903e6 0xc8419a824d02bd) (w 0x2fc1288334849b 0x145c12642518522 0x131c1ac835d015e 0x40416c80390926)))) (q (q (q (w 0x13bc3fc41498292 0x352e00a88bb0ee2 0x26e40718517049a 0x343416c83bd0746) (w 0x3840a481f30382 0x95c60c82ad0cb2 0x185c3078c450a4a 0x114c22e899f189e)) (q (w 0x14e469387c09373 0x32840b787230f4a 0x58408c81a70e02 0x26e20b0cc4502be) (w 0x26e60c680e90206 0x1ae469284b50f81 0x2db40d38ca1193e 0x30ec15680af01c6))) (q (q (w 0x26e455a82571832 0x40c3078617133e 0x12024cfc18d01d2 0x1ada240cabf17ba) (w 0xb5416984870b16 0x121c2c582d89373 0x26e44f886b50d66 0x1232686c4810c46)) (q (w 0x2da22c4c6b70b12 0x335432d85890d5e 0x188c6a78d4905a2 0x352a240cd0d0902) (w 0x5454c886f0756 0x7cc16c80e317ba 0x306415680e10292 0x114c22e852504ae))))) (q (q (q (q (w 0x24d43e08cae97bb 0x33566908d27197a 0xb3c19a8bcb066d 0x1644574865d03aa) (w 0x2f025e5c61105a6 0x34e427781230946 0x63400a88bb0ee2 0x5341ef806c9783)) (q (w 0x58405682450a2e 0xc8403a81a7066a 0x5240e08bc116da 0x14945e582ad01c2) (w 0x114c22e8c4f0206 0x95c0c68481088e 0x58630880e9133e 0x34225e0ccf91269))) (q (q (w 0x2f743114cf987f6 0x267c240810302c2 0x58612b80e9031a 0x9dc3d8804319ed) (w 0x1c046508cd5193e 0x2db419081a7066a 0x352407182ad015e 0x12040818c451a9e)) (q (w 0x95c074818d133e 0x2f763088161156a 0x2b141ad8463180d 0x313c0b08bdd0ff6) (w 0x58612b899f0902 0x311438089a119a9 0x328467c826488c7 0x31b2240cc450e02)))) (q (q (q (w 0x267e3808ab70642 0x30ac24b8d2d193d 0x2f7669684629343 0xb6407186111342) (w 0x206c33149a183d6 0x125c2438c9f19ef 0x38c0e782d314ae 0x27c424386b499f3)) (q (w 0xa642db820e9a1b 0x1142468497193e 0xb4468689d106fa 0x33e6071810119f2) (w 0x81c693c9f10d65 0x352e16a82d91876 0x26864d08d2d19f2 0x2f764d080e317b9))) (q (q (w 0x183c1e283e11575 0x32841fc8d08878b 0x84403683a3078a 0x292c53e826504ce) (w 0x2b466a87b10f4a 0x34b40a9814b0e02 0x311412b833b066a 0x81c0f482031552)) (q (w 0xb5416c82b503ba 0x40c0b089a117ba 0xd0a0b0c0e9031a 0x14d4066849b0942) (w 0x2a043d28c3709a2 0x1c9439183cf1442 0x63431e87f9096a 0x27621a1c12309de))))))))) (q (q (q (q (q (q (q (q (w 0x14e429a8cbd0882 0x20c461b883e878b 0x1c3c0b88083106e 0x11061e287b1138e) (w 0x271435b84971a76 0xab40578d0d13a2 0x184c30e8c190542 0x2afc30c80e304ae)) (q (w 0x72c42247f9988a 0x3494251898f12d2 0x149422089a18d72 0xd0a4ecc18d0206) (w 0x21bc45d87710aba 0x276469d80af002a 0x187460c82a1055a 0x190462282570c26))) (q (q (w 0xd0e0b0861901d2 0x69c19b831d04e5 0x1fe41a1455d9a76 0x38c0748161031a) (w 0x26c434a896e8687 0x21123fcc53916ae 0x128c3e0898f18d6 0x2aee08185251a4a)) (q (w 0x3843098b330291 0x7cc59b848513e2 0xad415682d90c3a 0x149412b834305aa) (w 0x5260b080e90206 0x98c4978281106d 0x1c3c17681690246 0x2aec1e241699496)))) (q (q (q (w 0xf166228cde8687 0x23b20b4c21902d1 0x5a45eec8e50d2a 0x1e944e389a3078a) (w 0xa844ec83430f62 0x3a40c68c4505aa 0x109c236849282d3 0xf165398403085a)) (q (w 0x109e3fd84870cc5 0x73c16981eb14ae 0x52c036442d8c32 0x724203840b02a6) (w 0x82c1a383350676 0x110424b86b7091a 0x10b41508d0d0c26 0x95c0e786190462))) (q (q (w 0x72607c810101c6 0x20c41b81231061 0x271c203c17102da 0x72430983430f62) (w 0x3a40c68c4501c6 0x52469681610c32 0x1254205806c81d3 0x228c50a89f1076e)) (q (w 0x74c0e7861314ae 0x184c0b441c98026 0xcd40a9814b0392 0x7a41018aa90676) (w 0xb5416c82b503d6 0x1864696823101d2 0x5240e7816104ae 0x74453a82d281d3))))) (q (q (q (q (w 0x185c0458ba08293 0x30644dc8d4882a7 0x4040e141618566 0x314417d80d302d3) (w 0x5845748b19061a 0x273415981531132 0x5a607c816882c3 0xb543fd832b0d6d)) (q (w 0xb4c0f5820714f2 0xacc0a9889902c2 0xcd2074c25701d2 0x75414f8161863a) (w 0xecc4ef855d0393 0x306455f86110b16 0xb4c01a82d304ae 0x183c599423181d2))) (q (q (w 0x13a45ca43438c2e 0x10b60d381c88817 0x110619b825715fe 0x98c29c841719c9) (w 0x110431c8b3288db 0xb1c16583350d66 0x3a411880d50572 0x40c63884628463)) (q (w 0x1a5c55c4441831a 0x1c04251898d12e6 0x40c6228525193e 0x1a5c3994463831a) (w 0x346c4c689731373 0x63408185250946 0x1a4c34a895e93b3 0x29e61908ae494eb)))) (q (q (q (w 0x72464f899f1a3d 0x1cca4cfc18d04ae 0x24644a88ae58d26 0x267c2ae8b9589da) (w 0x38c0c68c4501f2 0xd40ee80e90462 0xb4c60c86110c3a 0x14944d0499f84ae)) (q (w 0x1a5442249a18206 0x275429c87f91362 0x1fe6391870d0f4a 0x3222628c69712e5) (w 0x183c2164c898d2e 0xb44506833704ae 0x267c07480d50572 0x18444ec846c99bf))) (q (q (w 0x1c8c3a787a519e6 0x311438081710e52 0x184c07480e3031a 0x283419a8277053a) (w 0x3a406a82b905a2 0x283419b8cdf085a 0x267c06a82d10572 0x8c607482570462)) (q (w 0xcd2216c82d0765 0x2415c82c70c72 0x322a236c257070e 0xb64216846d0b16) (w 0x244a236cabf05aa 0x267e62288dd19c6 0xc0469e811d18f1 0x9dc13e8279066a)))))) (q (q (q (q (q (w 0x2f044cf8d1d04ca 0x1e9c52589c714a6 0x31143808cd50f62 0x139213cc18d0206) (w 0x464274815f00f6 0x1c34504816f1a42 0xcd413b82650ea2 0x31140ea82c70592)) (q (w 0x1c0416c81dd05aa 0x116c06c83c880f7 0x9e403d82b9001e 0xb54081818d08da) (w 0x183c11882d903ba 0x353c0f9407b81d2 0xb1c15c800901ba 0x184c03d829d066a))) (q (q (w 0x8c412b82d505b2 0x8c416c407b81d2 0x2bc21e825084f3 0x27bc263836306be) (w 0x2c424a848f176e 0xb5415c800f01ba 0x25c4565896c8163 0x9f616385aa84a3)) (q (w 0x10f612b81c905aa 0x185c0f98009047a 0x3a4118825704f2 0x374068423d80f6) (w 0x7240ee82b90902 0x29f412b82d505b2 0x14e43d887a51496 0x1ec11e89a11942)))) (q (q (q (w 0x634074823108da 0x10f4058423d988a 0x95c29282d903e2 0x3a4118846d00f6) (w 0x2c630e823d0206 0xb5416c81c91605 0x95c03d80e90462 0x8644b5407b8162)) (q (w 0x9f415c41c991de 0xb5416c81f30012 0x8c4058807b04ae 0x2b9448f407b81d2) (w 0x1a4c08d40b192da 0x105449088dd124a 0x1a4c4d140b18162 0x14e208dcc451242))) (q (q (w 0x46a058c5350162 0x1e944e38171011e 0x2c662280b10f62 0x25a45718c8912dd) (w 0x23b44bb897312c2 0x1bdc2098a5c8237 0x22bc4a6891f09e2 0x8c61eb8971120a)) (q (w 0x226c47887031249 0x8c420a841d122e 0x99c02a816e8463 0x248c34b8d5080ab) (w 0x8f64b9896112de 0x1ba43868a4b00a9 0x8c45fa808913aa 0x26ac5d180e501ce))))) (q (q (q (q (w 0x311411e8a750162 0xe40bd4055831a 0x124c044cbb105b2 0x8c60e88cc08163) (w 0x183c56883e109c9 0x1e9429c840f0c7e 0x31140b884410e46 0x2ec461d423d831a)) (q (w 0x1c0411e80e302f6 0x34b411881cf04ae 0xcd419d81550296 0x81c1d981e90532) (w 0x3a403d81d114a2 0x38c231423d8c26 0x1784687405580aa 0x210442188471062))) (q (q (w 0x33d41334279907e 0x2c3413c808316ae 0x2fac4d88a091496 0x29d45f889d50dd2) (w 0x229c02a86190236 0x74c0c68c451a5a 0x77412b8231047a 0x1ec07481d114a2)) (q (w 0x5ec5d8848e80ab 0x1a5c0418ab901c6 0x1adc4c68973108a 0x95c52881e9040e) (w 0x34b424b823103a2 0x1ec02a84a3188a 0x3a40c681030a4a 0x1ee2b98cc480ab)))) (q (q (q (w 0x26e4491411b957e 0x2c6a11ec96112e6 0x95c60c8573172a 0x81213cc18d01c6) (w 0xd8c0038039098e 0x2c6c0ed81f306ba 0x30642b982d90556 0x149413c827d8236)) (q (w 0x1543088103188a 0x258213cc0e904ae 0x9e2209ca7518a2 0xaac44c42798c26) (w 0x2c6c5be8078887b 0xb4c53282728883 0x2e5421e82738882 0x327c08080f904ae))) (q (q (w 0x9e40c68c4501c6 0x118e07480550c2e 0xc3c5258c7f0669 0x1c0465085390f62) (w 0x1a4c4d5446d988a 0x25444a78481882a 0x11b422084ed1232 0x311416a82d903ba)) (q (w 0x634074805508c6 0x120454c446384f2 0x120666683070ec2 0x1102231c61d08c5) (w 0x63412b8c19172a 0x31140718c9f01c6 0x118c0748055031a 0x192c60c44f184f2))))))) (q (q (q (q (q (q (w 0xa4403c464b957e 0xaac0ee848108da 0x192c6228c1905b2 0x154074818d04ae) (w 0x1206278827908c6 0x16f41ad839b1739 0x13c660c82ab0766 0x2c6c58b899d1291)) (q (w 0x192e1558ccd060e 0x26c442087f31339 0x75c22046f7908a 0x1ffc2788c190c96) (w 0x110627884131346 0x8dc16e82df038d 0x2534666825109e6 0x25c44b78905115e))) (q (q (w 0x1bdc5ab841f087a 0x268c50487ff0882 0x104c4d58ba313aa 0x120412b861909e2) (w 0x634622827908c6 0x16e2128c05501d2 0xa645d0441f83a2 0x118e14b8ba08883)) (q (w 0x7fc071861d193e 0x2572240c1d3039e 0x2482325c96d0d2e 0x2e82381c91b0d2e) (w 0x118c37b48998aca 0x26ac0718ab90106 0x118e20989a30ffe 0x22642318ba505b1)))) (q (q (q (w 0x9442208c450902 0x9460c680e900aa 0x11063d284170fad 0xfec1e780570ed9) (w 0x5bc249836707fa 0x23c07180e501ce 0x125c0c68d1b047a 0x242c08184a10936)) (q (w 0x15e2518953116a 0x10f434684750b11 0x125c30b86b504ae 0x282c07884e4847b) (w 0x13bc39487c111ea 0xb8432f817109d2 0x3c620a808f1a4a 0x1f04025845b1551))) (q (q (w 0x5bc44884ef024e 0x1e3453e89c70f4a 0x123c249836707f6 0x3c407180e501ce) (w 0x346c57e808f082a 0x349448588b512de 0x6340818c45047a 0x125c02a82e101d2)) (q (w 0x187413c82510946 0x18bc20d82428097 0x173412f825b0b06 0x25a2093c54d0bc2) (w 0x234093825b8c32 0x25bc4a980e31572 0x2fac58689a30fba 0x49e1f88a31164e))))) (q (q (q (q (w 0xa84328854d04b5 0x49c247844705aa 0x1c343c587ed00ae 0x25cc20989d517d6) (w 0x13c4093cd25131a 0x149412b82790096 0x3a40c68103188a 0x128424d849700aa)) (q (w 0x15a025c2510946 0x2754386878b0c26 0x3114308841f0826 0x15e025825101d2) (w 0x3c412dc61d1245 0x7fc4b780e30202 0x74c0e784971856 0x97e683896681e3))) (q (q (w 0x15c0788899024d 0x126c25084a30096 0x3a402a8251092e 0x6340818c450a4a) (w 0x5c420586d88097 0x248c183808f0c02 0x344a02ac63b19ce 0x1a5439940578646)) (q (w 0x15c0578a991292 0x15430882571832 0x184c40d89e101c6 0x18fc4f68cc680ab) (w 0x12aa074c6010526 0x15b42b5808f19a6 0x2bc4378a9903ba 0x15c16c82a10ee2)))) (q (q (q (w 0xb52078c2571832 0xc8c0744127815e 0x29cc40d89e1024e 0x3a6308863b0b7e) (w 0x1844307805501e1 0x15640d89e10c26 0xa64078c3250669 0x156622805504a3)) (q (w 0x180413cc14d111d 0xbec03382331926 0x154159831117d2 0x281202ac60f04ae) (w 0xc7c57d43cf9346 0x354205c2b907fb 0x95c1288c1888c7 0x30ea231c4e908c6))) (q (q (w 0xff415c8bb10c26 0x2e8c274846305aa 0x18ec62286110826 0x118e0c6804b00aa) (w 0x118c237c8fd08dd 0x12c0c6825700aa 0x15c128830680ab 0x118e31d881b13c2)) (q (w 0x1fd40fd8b530715 0xf4c39a83510f86 0x1fb459385d10b9a 0x15345f58a31161a) (w 0x25cc308898d0826 0x311412b8ae308c6 0x149424b86250d76 0x183c4b489531216)))))) (q (q (q (q (q (w 0xeac5c641fb8c76 0x4643e0844702de 0xbec1bf8663011e 0x184c159881b1a36) (w 0x25a40fd831108de 0x126c25084a30c1e 0x311412b863b00aa 0x156025818d0206)) (q (w 0x162c2c28b1105b1 0x7ee33d85ff14c6 0xd460718d41193d 0xc8c05744638c3a) (w 0x131c1ac835d0cd6 0x124c6a7867713e2 0xab40f585950b22 0x7ec23182d505b2))) (q (q (w 0x131a231c6170a4a 0x12541c8858f0cee 0x40c2314481891e 0x16160258055031a) (w 0x13aa2c4c32314cd 0x2bc5ea880b147e 0x2d6c55a867b0b12 0x13ae30c845906fe)) (q (w 0x101a012c025103d 0x2c4453144078ff2 0x350420345898cf6 0x4042758589080f) (w 0xd4430c87fb13c2 0x1540c680e3188a 0xf622cac5850096 0x1a545f843d98646)))) (q (q (q (w 0x34e46668949082a 0x16fe16a81271532 0x16fc32fc20301e1 0x188c61d89f107b2) (w 0x1540c68c4504ae 0xab416c85850096 0x131a2dfc59505aa 0xe4624784950722)) (q (w 0x2d6c22c86770cf6 0x19ec451466b8ff6 0xd641e58b308e6b 0xde410284c7132e) (w 0xdc420643cb800e 0x2fc039805f06ca 0x17e53983c5012a 0xf2c039c65f03e5))) (q (q (w 0x19ac53986770e6a 0xb642df86190ff6 0x154081852504ae 0x2fe2ca85850096) (w 0x1de450583a716f1 0x1a6439b872914ba 0xb621e2cab902e2 0xf1407183cb93e6)) (q (w 0x25a468d808f082a 0x7ec4c7890b12a6 0x15bc24b86410a4a 0x634081861d0c2e) (w 0xf1625184a10936 0x1ba41928575019d 0x271c3858a0b07f6 0x23c20a81710e52))))) (q (q (q (q (w 0x298c4c789611a36 0x33e07184970a4a 0xb4c60c82030669 0xbac15083010b0b) (w 0x18f43928a21186e 0x40427587c10246 0x298c35c8ae312d2 0x38c24b8c4504ae)) (q (w 0x33c30c87fb13c2 0x2a1c68a40cf988a 0x23c20a845906ce 0x263c68d8c3b0926) (w 0x13ae24b852514c6 0x80c62b805f1089 0xac3ed81f30e1a 0x30dc1b883790ebe))) (q (q (w 0xad43e084930cee 0x19ac35c89690542 0x298c27682d505b2 0x125c622852504ae) (w 0x33c27586190ff6 0x311405f84a3078a 0x154025818d0206 0x1ad42c58c948057)) (q (w 0x6341a8405f8d6e 0x2fe30e80550096 0xb546a7858b1a4d 0x1b6a067c0bf05b2) (w 0x75418f860908e6 0x27c415c85ed08c2 0xc7c55543c581ba 0x36412644eb83aa)))) (q (q (q (w 0x11e427582b9015e 0xd8c1af847b08fa 0x8c430b848f0722 0x33b415c40d985aa) (w 0x33c06c80dd13e2 0xac081852505aa 0x1540258617017e 0x17e24b805e817f)) (q (w 0x1ddc0b88c8502dd 0x284c3a883a70e1a 0x105419a827713ce 0x254c5718969011e) (w 0x346c673890b116a 0x8c402f898f0d72 0x6340818c450a4a 0x128424d82570c2e))) (q (q (w 0x11d456140cf8946 0x1b5c36c85570c0a 0x2fc30e80ce81b3 0x2fe01580550096) (w 0x30641a182cb0571 0xd446a58c3b1762 0x33e12b862304ae 0x30ec5d88be10815)) (q (w 0x104c622835105aa 0x1a2c1ec40cf819e 0xae2126c3230bf6 0x81c0f98c190012) (w 0x1adc35a868714a2 0x38c3c581a88687 0x23c399841513aa 0x14944c78d1b0826)))))))) (q (q (q (q (q (q (w 0x33c24b8343092e 0x6340818c4504ae 0x2fc01580550096 0x2ccc34382b8819f) (w 0x197c52841a99832 0x6a607c81a903a2 0x228c4f88b3700e5 0x95c0d482d505b2)) (q (w 0x13941e081bc80e7 0x2f64205811905a6 0x28fc071810101f2 0x102c5d886428353) (w 0x2d920d4c1a905aa 0xdc41b1835f039e 0x123c24a839103e6 0xb6453983c5166e))) (q (q (w 0x6a420380e305aa 0x149430c8ba309d2 0x40c039841304ae 0x2341624073831a) (w 0x123c0718bd91572 0x1ddc3fb838b088e 0x26942e883d30eea 0x2fac2a68b0d0fda)) (q (w 0x22d44a98ae312d2 0x263420989731216 0x128c1a186190d72 0x1cc24b849b0942) (w 0x1aec0c681030a4a 0xac05f80cf04ae 0xae02a804b188a 0x7c40de85a90721)))) (q (q (q (w 0x38c0478b6111e6 0x1ec44e3816d02de 0x223c40e84e90a6a 0x95c30b85d70f52) (w 0xbec03381190a4a 0x1ce18889d30566 0xd2c5d88ba7037d 0x19c31185db1732)) (q (w 0xc444e982b305f6 0x191c57e87da811b 0x1cc40e84970946 0x40c12b808d0bae) (w 0xacc17d8067031a 0xce2039c31113a6 0x924122888f029a 0x1cc30c8233017f))) (q (q (w 0xacc4e982fb00ce 0xc4402a8c4504ae 0x9ca039c04b0056 0x40407c8c9f052e) (w 0x95c30b843d01c6 0x299c1588460819f 0x33c0ff82d51a9e 0x297c19a80250d0a)) (q (w 0xc445c186170622 0x33e12b8617087a 0x914127827916f5 0x162c169816d9636) (w 0xcd419b8c2b0d6e 0x2e0c0d4c31114be 0x185c21e80cf092e 0x11b2067c31104ae))))) (q (q (q (q (w 0xb5416c8b7d03ba 0x9ce14b8cd88493 0x22fc12480e3193e 0x33c1888a5f04ae) (w 0x14c0a6815684f3 0x1adc1058c191636 0xc4452f8335066e 0x55e071873280a7)) (q (w 0xb5416c82031635 0xd461888a5f117e 0x346c209878902ae 0x9e424b862300a6) (w 0x40c6228257019e 0x12c0158055031a 0x5b460c415780e6 0xc4419b833514be))) (q (q (w 0x87434b883c82db 0x2b7a13cc64b1972 0x297c0a685131962 0x1f455c43638622) (w 0x9e41f0840d0717 0x223c2ef86090aa6 0x1adc259848906c6 0x5b40e782970416)) (q (w 0xcdc30c861d01c6 0x5b6188833504ee 0x93c4f18513111d 0x5b4539835114ce) (w 0x2e0c1888a5f066a 0x31141888619087a 0x35144f1416d84ae 0xcd435b820b0b7a)))) (q (q (q (w 0x125c12b861d0622 0x63402a807302da 0x2e0c02581570056 0x1cc0ab8619087a) (w 0x12c02a802b0622 0xb34579402b84ae 0x12e12b8c19055a 0xc043328d2f195d)) (q (w 0x1acc415870110f2 0x16dc6968d55066a 0x222c308804b0532 0x31c4415404b8056) (w 0x1a5c02ac9ab082e 0x12c44386111102 0x12e0158877188a 0x1844440869500a9))) (q (q (w 0x21dc0258889188a 0x34a43c8404b8056 0x1564428ab104ee 0x1c04318857507f5) (w 0x1ce44288770f22 0x2641b283bd044d 0x1e0c61d89d10202 0x19fc33e89f1115a)) (q (w 0x1cc6968b331832 0x21fc12b86171102 0x1a5c25d407390ea 0x1544418073110e) (w 0x21dc44284151116 0x9ec00240558056 0x2ac4181827f068a 0x213444185e1189a)))))) (q (q (q (q (q (w 0x15444486950d26 0x29f43e5870b14a6 0x26ac3d287ab0f4e 0x12c44284150a72) (w 0x222c43e886b188a 0x16015887710e2 0x12e19b8d2d0225 0x62446c882b0056)) (q (w 0x160158103000a 0x16bc60c89f1180d 0x2f32039c5b70b6a 0x31143c887011a06) (w 0x55e43b8885082a 0x1eac53e870b00a9 0x311422189a90f4a 0x1ad40398885082a))) (q (q (w 0x125c25188890d6e 0x21dc12b8875000a 0x69c02540558056 0xc6c22c88868097) (w 0x18c444089f70fba 0x269c025879102ae 0x10542cc8c4500aa 0x1adc35a8073110a)) (q (w 0x1424b84a31112 0xac43b825710ea 0x2364025882a800b 0xac081800500ab) (w 0x20aa039c613000b 0x12c4428791043a 0x2214445804b8bc2 0xac3f0802b00e6)))) (q (q (q (w 0x139c43c4157800a 0xc6c504888718d6 0x108c31887dd0fce 0x222c62287911056) (w 0x184c44286b70b32 0x55c24b861d1102 0xac081800500aa 0x16f44f889d082db)) (q (w 0x18740b68d2d1832 0x125c35b86b50c26 0x40c12b805502ae 0x71a0abc0050056) (w 0xb7c45584f304f6 0x19cc35f841d0fba 0x2fc45d189a3079e 0x220434a859b0872))) (q (q (w 0x21ac4398c450c3a 0x2224251888b10fa 0xab43c1416d910a 0x1540b642799832) (w 0x40c002815700e6 0x1c044f440058056 0x292c6a082570f22 0x1054039c5390f62)) (q (w 0x18ec442805510ee 0x40c00286171106 0x7ec02f861d0056 0x414078405f800a) (w 0x2ddc33a41578c76 0x8644d285df0c52 0x21dc30c8883155a 0x2fac20a84e9161a))))) (q (q (q (q (w 0x125c4d58ba30dd2 0x55c44383430d2e 0x154442805f1102 0x40c62282570c76) (w 0x156002802b10e2 0x15444484a300e5 0x21dc20a86171106 0x1430888850c3a)) (q (w 0x17e0028cad0056 0x95c02b825104f1 0x106c20e814e80e7 0x2fc45d184390ffe) (w 0x40e2cd86951346 0x1aec43e8873188a 0x1cc44286410946 0x222402f8881000a))) (q (q (w 0x14656802b00aa 0x1e0c1fe8c1880e7 0x332431f414f80ae 0x177c0a781d10532) (w 0x183c4418aad134a 0x53e440887104ae 0x22145ab8d411055 0x2e8c20784e9029e)) (q (w 0x1e94251800517e2 0x221c5f58b0d0636 0x220434a8c4500e6 0xac02a888900be) (w 0x86a002c005195a 0xbec17c82d501a6 0x21d41598ba7061e 0x1844025888480ab)))) (q (q (w 0xac30b88831116 0x10f4228868c8097 0x1b1427489a71202 0x193a02fc6651116) (w 0x17c40a870b006e 0x16642d788850bc2 0x128c44486b70d6a 0x185c441804b092e)) (q (w 0x1402a888b04ae 0x12e0028b930056 0x20ac16684231109 0xcd417d81a70556) (w 0x21e41878139066e 0x275450488330a72 0xbf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,95663820357678),(2,56220880359721633768136729),(5,1026919682631073927),(8,1026919682631073931),(10,981883686357368922),(12,657604719695413264),(13,1135039062526509102),(14,15101264080),(18,9335151511563211866289),(21,47757292678161566101921817),(22,76473708765689468830515373),(24,1171591),(27,111225787599529900205940815),(29,1835103),(30,1058466873409495179),(31,73146911885126195412615311),(33,589384679741348435351477003970130569469966),(36,70427603630808318149271692),(37,623991601095662044761142190105),(39,116009685147786),(40,579422437386288075773136437442),(41,76473745627646373423177902),(42,133603213426718),(43,16980517037),(47,254557465306236672703219986250984056946718),(53,133605361016971),(60,12550799533),(61,8892366596799175442600),(64,100949106390483070995275783),(68,73148498539327906729279638),(69,1094501165839032494),(70,76473524289235486374322350),(72,133605159518355),(73,516155),(75,720663361621205127),(76,873796744135131270),(77,932333094467453073),(79,111829918476951087208980562),(80,136905372426419),(82,15385688009759605489756),(86,927837191354318991),(87,1026919683100868776),(88,73148498561852501935898774),(92,1139547609687875765),(94,10603716638),(95,9334899280842927202459),(96,127007687565462),(99,846779546028163211),(101,104877783118695159373676558),(103,23112693357173382480614522294136453980926874222623),(104,14094090311),(108,42041866003513379386973340070493716653),(111,16174530623),(116,9335147008512937492630),(119,91270203826323),(120,2072752),(129,11693395909565141625105736331181485948691190104096),(130,9335174031211019157681),(131,2454463750953809599534918059819040),(132,986391685037899935),(135,123705729687688),(136,15637749920),(137,103915124408350),(138,65288193117387850813456528),(139,127007485812883),(141,9187564042673940971688),(142,214033263107156869202308766114736366055981833120849934),(143,117570471193471488694116358),(144,1026944424931295426),(146,9335169527060293624013),(147,1026919682631073942),(148,133605831172243),(150,9335169527061367455956),(151,123708346933398),(153,986401578494771278),(157,102815008669830),(162,990912328639144083),(164,9298276039463569604777),(169,133606434889902),(172,56826155070414719626133644),(176,1482928),(178,1058448728716075162),(179,72845898185577620919910594),(180,15234949258),(189,73148498426724169733521542),(190,1072104436920664117441204715567),(191,123709823770769),(209,1540129),(212,1139547610426310843),(215,626472924476854024459007885506),(217,80273610948643),(218,2256059431077121500592624726825008893746603904951939842054),(221,194621209395299),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,9298212957725321977899),(229,2535581007247681921232779333591057),(230,873797843311214726),(237,107214464712872),(241,7261830582517546880698289662263302),(242,1324114368224616454),(249,1035923583082487942),(252,102816351125675),(254,34714767393885933500583382057903757640672481845282),(255,1040456870798917782),(256,134156727763131),(258,972886384183664778),(260,72846193360499449428967577),(262,1121529913046163637),(265,2535581007247054731934273276076046),(269,873792346357121158),(270,279807093454717274161278091281),(271,10994736874783114616842),(274,1139547060938694829),(275,1058470170803413131),(279,837765199746654346),(280,133056410632361),(281,1053937981860438154),(282,579413066993516285054074077322),(284,16308985879),(286,76171514204268461329948719),(288,1630361895557636173),(289,30226244894692669781499910),(292,21925067125339920901725908103178014359703834189856),(294,9335169527061300019373),(296,16980517033),(301,136354944974926),(303,1089999768120123498),(304,86441553765684210439553055),(310,8486529193589360418918),(313,8486529197437651107985),(318,596756620435164747499908038806),(319,13577348635934796931113),(330,1026944424931434690),(333,133603280773274),(339,114852565094406983399596124),(340,34458075442046894512341010),(347,133605830336563),(348,1089973376486105234),(349,6368958896100940945220405467365416),(351,1035943376841785478),(353,34156139369260888915304480),(354,123615100291544634567647238),(358,1085466478122352670),(363,133605361270923),(365,11946811527),(369,139104597016685),(370,130306826453197),(385,14020088512500382261301),(387,1116991675178483832),(393,102816485294234),(394,76472970648190606449524875),(395,37783396492988639789695036),(397,15237587128865224638526),(403,1121528261094269078),(404,316948316837003123958430908442),(405,1094498968829124759),(406,1094507215166333079),(414,80273610948675),(415,23878757080335574443966478),(416,873801694353703058),(423,114857140314786375599489116),(424,139100771680406),(438,1468216364308684806),(439,76171477324290564715593902),(443,8486488675484553076870),(445,1013427025824710702),(446,1035941177416278150),(447,133605831172274),(449,2596428235151942711924780267995153),(451,9187564044322335940742),(452,133605831172277),(453,354089541215701400602175332374),(454,316948317648898574874971881534),(459,133605361328329),(462,32644945066125572801159182),(463,972865491113787527),(464,2596428235151315378489095767769102),(468,9335079445721964552386),(471,1135041812513890484),(472,15503581334),(473,1135044011537268916),(483,981897982156300426),(484,8634062630277010899082),(485,15503917206),(486,8855274904080005603375),(488,118760745910407),(493,8412670172896100368519),(497,15201166525826175991856),(500,1013422628717985940),(505,1090000867967975594),(507,100949253964441708053258310),(511,10671579283),(512,136904768463029),(516,264937908971150433195214979086),(520,139104932921525),(521,136355684073591),(527,1135044011537342633),(531,8966171588594048057495),(533,123159194714208),(534,1135044011537268886),(538,8412728724089973784721),(540,36574286196931022201487422),(542,128655411290286),(544,106691282672723124969152526),(545,12987016787981905813536),(548,73449401725068866288173190),(549,1103511116020621519),(550,136904030486741),(551,5132066196407620016681475903127746),(554,8412665669296540106899),(555,1094498968963555482),(559,1597599),(560,1089990970819895442),(561,189339275325816679138968360167791823653088803344875551),(564,1359923),(565,69290938346567771454956415572857290778),(567,1139543762806464686),(571,1089990971088298185),(576,626472622245376600603949727894),(578,117111881121927),(584,9039999095636198211734),(596,623997044361407791259610415304),(597,264937908971150434294726705166),(600,68917073748282960992862402),(602,309514329630138465305336471574),(606,10066747431),(607,120960977551507),(608,9187505493131415535776),(609,16711950489),(610,34155733468823776722681870),(613,1482912),(614,103366643761299),(617,104576031423286146071388186),(618,59487861733902764436764260410608369694),(624,12617900199),(627,138554774347983),(630,1876088),(632,623997044361407791257663946920),(633,122408351372412926619615298),(634,316948316837003117360555835430),(639,76473561128674390548431036),(640,2150183021712667094620374800023562),(649,1139536064882999490),(653,316948317316753594907674402878),(654,68917073743777711762563266),(659,120960977551499),(660,1139540460714762419),(661,1139544311555645621),(662,940872212958198065235281543201),(663,990912328639160481),(679,103366643802251),(680,125903880405126),(681,130307833077937),(682,129205234262155),(683,1117027414004367540),(684,16242229475),(685,16242262243),(686,8412471994167973781638),(688,13872528070710259392600),(690,1135044007845830825),(696,911162558931101606140653101104),(697,16174768301),(700,111230362982076263191945324),(706,126456455119022),(708,1139547611231699095),(713,72846193360509895997669536),(720,1094502817858281626),(721,3991998106810773545229533037847680853813280802),(725,1540241),(726,7302553858654858209397898622599206),(732,9298280542513910939817),(733,1117024664621465800),(734,1080992019110232232),(737,8620303888645783627377463232553007),(739,15638012054),(740,8892357587952868016288),(741,134706416558269),(743,8670987649669068832938),(746,1458329),(757,73148498426724169733521551),(759,874060931337305936670510252112),(760,2596440611528729537417672732696590),(761,121510330286227),(762,986403780672282771),(763,71637267540893067799756994),(767,139104933011688),(769,1360031),(771,1121530463741403286),(772,1080994218401956012),(773,1135037413930541228),(774,1135039063399211180),(787,106663769268362),(793,11142585555746422120462),(797,16980582641),(798,10551947470165694996502),(802,16980074656),(803,16309223571),(804,136905506963669),(805,1090003066655006832),(815,16979927207),(816,133605831188693),(826,15975150616248928559146),(827,139104530219221),(828,1139531665762648237),(832,1135041812513849533),(836,11879702678),(838,1135041812513849524),(839,1135043461982617780),(840,10805829727),(849,127008089825415),(850,1020110953868581484406994829392),(853,114852675792886373922201660),(854,1302623),(860,9150422813660022513722),(864,9298280528218313679027),(865,1026942225639678146),(871,87971601694859),(872,111829992268435379989569586),(884,1945625415687847998),(891,511826555561595491127575596415083153596432),(892,14056981996249687916592),(893,711647911263723535),(894,14647012050793696149510),(895,14315123789751604543522),(896,927828394320977935),(897,1089997567486255182),(898,282281160255261575416230772770),(899,15385435771892159299610),(900,198094285153421644000561152017),(901,3481969),(902,3514655),(903,3547451),(904,21270183513565901537836806884918157372),(905,9924645567924050935814),(906,3350797),(907,3481873),(908,3514641),(909,9335079424828491792552),(910,927837191353647150),(911,16711884895),(912,1906700021514556485133593624100878),(913,3383583),(917,2596440611529356789758327236280337),(918,10551947470165694996494),(919,14499591230488700059682),(920,111225898279992691517685777),(921,2596440611529356789766573640638486),(924,788217906391629963),(927,1909596618668884030),(928,1058469622188712090),(930,12322934001327489499150),(931,3350827),(932,3383599),(935,3481903),(937,11179303431549678649392),(939,13577312604388730871887),(940,10671571086),(941,3383611),(942,316948317316762585062955171887),(944,1089970077414260850),(945,1026919682966675591),(946,8929034876926873976946),(947,3350845),(948,80273610948709),(949,3187043),(951,68915929865480813361356946),(952,837768498281513018),(953,16308986022),(954,14942313105852063088706),(955,15052993570294320398402),(957,12802463769505168965646),(958,711649014735487006),(960,133055739748507),(961,810742502202261534),(962,3023183),(963,20771641892938202267211529747220021296),(965,3514703),(967,9335169527061367193780),(968,8855148803289835233310),(969,16980541660),(970,34155733486843123370377230),(971,2842911),(972,129207382007947),(974,1080977166776803345),(976,9335151508261589835914),(977,1035908187906162790),(982,2535593388461832583465130476830737),(983,9187505493131147100277),(985,1089951383434608754),(986,61484137663793039905343292652800270434),(987,102815075917971),(988,75264118786709951224545474),(989,8264857502583775559738),(990,810743601982406702),(991,1013397337601654926),(992,9150566928848098377817),(994,1080944184179867760),(996,837758052048044090),(997,3383659),(998,594282553966859995758321844394),(1000,264948790484262715057731133471),(1002,5940563222603443593246),(1004,9298276032309361516649),(1005,1116972981198831736),(1007,8929206008213478195335),(1008,113810057543710),(1009,8265069165717538734161),(1010,1053922586415644778),(1013,3121523),(1014,3416435),(1015,9298248997517256466510),(1016,2596457949944827000563971568140338),(1017,9298248963432396005392),(1021,15705358563),(1022,1859759),(1024,1458335),(1025,86441110967250403264249873),(1027,21269615559050743809829540848082346001),(1028,136355885244595),(1029,136355885326525),(1031,1139544311555596466),(1032,136903694917843),(1037,1974499),(1038,1139547611231781052),(1039,9335151511563211866284),(1040,136905506881717),(1041,1117027414004408500),(1042,1139547611231781084),(1043,878300895263449260),(1046,136904768397462),(1047,873794545648812170),(1049,37783285731457754703839264),(1061,684627416971264024),(1078,810742502202212376),(1079,1053941280395296874),(1094,8633787863964255625246),(1095,139104060407995),(1096,58491062446391488167112047417361137696),(1097,837749804301860922),(1098,299615645646399760565159534609),(1099,133605831123122),(1100,138555176738985),(1102,927821796849270862),(1103,981864992377716826),(1105,1121530463741853863),(1106,2842959),(1107,623997044361407791260415459495),(1109,111225898316026438285582384),(1110,134705611301043),(1112,11622025295916583190588),(1113,279798327893830694733579763729),(1115,123709018448032),(1117,1135006073687965820),(1119,16980074672),(1124,72846193360509896266252482),(1146,85221144477754),(1149,8855491110951476633678),(1212,133605361385670),(1213,8264925050529462878257),(1214,599232500292505204447992463560),(1215,309520677302469803284835729470),(1216,1612353544764842051),(1217,1612353544764842019),(1218,136905372664009),(1219,13208413749512468447302),(1220,3383655),(1221,9150621011627119288416),(1222,9150621011629736509529),(1223,9150666047626010296409),(1224,6420237140058287759494),(1225,3449209),(1226,3088753),(1227,9150593986187708997784),(1228,1026940025743884441),(1229,319511),(1230,13872496542763753201752),(1233,1860057022767808574),(1234,13355929156955920621615),(1235,9298140884736309698590),(1236,316948316947827721182359568416),(1237,316948316947827718983336312864),(1238,2535600816706752625042968336105510),(1239,2892091),(1240,8855473062466563088465),(1241,3481959),(1242,316947410622438425180156444710),(1243,316949224417054769039853207608),(1245,133605428519114),(1246,138555109933185),(1247,106662426919046),(1248,1661898639163506750),(1249,316948317538168568636850552880),(1250,128106997809320),(1251,3547423),(1252,16174669984),(1253,125357010575520),(1254,16308986006),(1255,11745280135),(1256,16711827657),(1257,133603280773290),(1258,1927611017178366014),(1259,125356205269152),(1261,1458199),(1262,11745435808),(1263,1458323),(1264,139104530219189),(1265,1121529362753642697),(1266,1089987120784113843),(1267,91277847263391892245962766),(1269,8965991420966902775942),(1270,14027399318),(1272,134704335896755),(1274,91579599102934788543299598),(1275,8597218685024296616130),(1276,123705729663118),(1277,68917073743779359821660314),(1278,16712007833),(1279,846779546229465235),(1280,87971601793177),(1281,1080981022584717456),(1283,2072735),(1284,3514721),(1285,3481935),(1286,12685058214),(1287,16174620832),(1288,1085491219751575712),(1289,1906744597028558015456429025345550),(1290,1121521666105114818),(1291,1080992019110232231),(1292,136903694696598),(1293,3383643),(1294,16443154598),(1295,2842939),(1296,3416379),(1297,15619686608438826125134542605666926606),(1298,12802616916633994494044),(1299,1134987379708313724),(1300,1008886590141939808),(1301,136904701575369),(1302,2028448957264014187371642338213922),(1303,76472970819351584162988192),(1304,1891582220159402046),(1305,9335079445721964413122),(1306,139102986281120),(1307,1482905),(1308,134704335896726),(1309,67705712620638843091812430),(1310,8412728724089973891266),(1311,14765744323),(1312,567643165151902399124844244688719760023583),(1313,16980418780),(1314,626465670036407043956284080288),(1315,1427401517451525362806272257967024104611766289),(1316,316948316837003123408071114778),(1317,3547439),(1318,103365838479520),(1319,139099966382240),(1320,133053390684326),(1321,3416445),(1322,13688015584630034677798),(1323,1121529912374952103),(1324,1040456870933176495),(1325,1135006074023149614),(1326,14315123807345938333762),(1327,16980418748),(1328,67706487482978475872878638),(1329,139104933011672),(1330,12550815917),(1332,13023680565607273906190),(1333,120411019985043),(1334,716150965162065966),(1335,1026919682631098536),(1336,842269348257251467),(1337,1597590),(1339,16174776495),(1340,125357010518155),(1341,12765561280205473407007),(1342,3383631),(1343,101251116484464441448595488),(1344,3416411),(1345,9298280537558256320614),(1346,2744607),(1348,136354475286653),(1349,1117015863494451230),(1350,136355549806721),(1351,16979976365),(1352,13208670462387877109858),(1353,132503769030816),(1354,139104395567264),(1355,927837191353917486),(1356,927840490828922958),(1357,102266259619903),(1358,990912328639307915),(1359,1117012564959494239),(1360,108203325499062034197168166),(1361,16443154607),(1362,1117005967889727583),(1363,783706608773414958),(1364,82473171107974),(1366,8929278060856559296542),(1367,8634085096041432768608),(1368,13577366650333239574576),(1369,14020088508102268911676),(1370,16309330130),(1371,232747236229651964539936358414),(1372,316948316837003108563388907534),(1373,479159448337180440222669433048563617890329),(1374,12550840490),(1375,2040037),(1376,309521584070648513799190675530),(1377,8634067138824709456076),(1378,9298276039463033012434),(1379,3449203),(1380,3383667),(1382,20106926480521241346459497879342301232),(1383,8301953677456122576942),(1385,931042135182654066981213962281),(1386,2535581007851665260734022372622370),(1387,11812470845),(1388,102266259095598),(1389,3088755),(1390,1080994218401956011),(1391,139100771664026),(1392,1053963822531436699),(1393,9150639005139001606187),(1395,932333094467453063),(1396,9298276039463032750258),(1397,111225898279992692725637137),(1398,108203214805083494590242854),(1399,16980025520),(1400,9298086833846011830353),(1402,1089973376486088873),(1403,1482911),(1404,1135043461781430389),(1407,136905574195431),(1408,8264789916147932979215),(1409,599232499111751435999570624679),(1410,16711819465),(1411,3481963),(1412,76473708765686722736128212),(1413,109411771653779054783848495),(1414,3416427),(1415,1121530463741403303),(1417,15643401989337891192891),(1418,92369715445790),(1419,76171477310752275358351477),(1420,124806650757288),(1421,1026923531391565992),(1422,1843388),(1423,8412728722990328021142),(1424,123708951306390),(1425,9187577558973267255464),(1426,8412526040113757872262),(1427,3449191),(1428,12550791341),(1429,1135041812513841332),(1430,1026942225169875094),(1431,15637897385),(1434,1026944424662892738),(1435,115462613680263),(1436,8892357587952331268290),(1437,8929151952371149840465),(1438,9298249016208954138736),(1439,8412728729038447247554),(1440,103365838463143),(1441,972892982260392139),(1442,102816485335207),(1443,12617900201),(1444,136903694622889),(1445,10738720915),(1446,5111783788315420822729688700616904),(1447,118761350373583),(1448,125908712800351),(1450,136905372786904),(1451,106389641527148872540094481),(1452,134702725243050),(1453,134156727894235),(1454,87971601719435),(1455,133605361385607),(1456,133603213492374),(1457,123709555318944),(1459,6641625098238087536670),(1460,8560329705974532456599),(1461,1360025),(1462,1417376),(1463,102815948423322),(1464,626472622208523650349258932401),(1465,1121520016770539680),(1466,123709823721632),(1469,1026923530787553434),(1470,1026923531391606929),(1471,136901278662824),(1472,1080987620124303566),(1473,626472622208523650349258989748),(1474,842270998262898835),(1475,123705729695894),(1476,8412589094907258699944),(1477,41376602678799061265625369024492331040),(1479,1094503914617913483),(1480,1139544861244612796),(1481,1531937),(1483,120410617782426),(1484,133605831098555),(1485,15503376519),(1487,123709823754385),(1488,1532080),(1489,316948316947827721182896439328),(1491,16308985991),(1492,2028466290842674116885172300431366),(1493,70730278001252019864174786),(1494,1026923530921771158),(1495,130869688240410236721217550),(1496,1728659),(1497,1310781),(1498,13356005721448725102666),(1500,13614273655877214765116),(1501,1540249),(1502,1026923530921762951),(1503,1135041810500378803),(1505,104879037654952797627154464),(1506,86441553675596823252877329),(1507,134156727894203),(1508,6899893029368109449246),(1509,76171477315283912934932648),(1511,9335174029561080225960),(1512,76473708765672976156090523),(1513,1441853),(1515,125356406571176),(1516,316948316837003108563388940310),(1517,11342708881),(1518,1117019163908300858),(1519,8265123242997524987979),(1521,1035925232752582790),(1522,2072736),(1523,264946977058585753522872246294),(1524,139100771729578),(1525,1873567821649920062),(1526,299617156397832397333771829280),(1527,1008905284121591904),(1528,299617156397832395134748573728),(1529,1532057),(1530,1228839),(1531,133597307232307),(1532,14497235079),(1533,15503450247),(1534,1094473127419953215),(1535,113260301639771),(1536,1008885483583037465),(1537,16174776489),(1538,16710967385),(1539,8486475166888452751554),(1540,15101296848),(1541,14094483545),(1542,25756388806950793224011475776887316494),(1543,225322920576877649162462814222),(1544,8412526040113757683728),(1545,16712106209),(1546,136904298954960),(1547,1035926881885814886),(1548,126455783997608),(1549,16980025504),(1550,264946673646399610962649014289),(1551,16308756627),(1552,13208413754460270772294),(1553,16174547089),(1554,264948488215770193770485899281),(1555,1094500068474699926),(1556,16309305491),(1557,136904701575337),(1558,136905506963637),(1559,133606300934345),(1560,103365905473681),(1561,232756605441688001758707834902),(1562,1121523865061335251),(1563,777458686794480180998057615391),(1564,1360007),(1565,126457931743382),(1566,13355892871),(1567,8377169990560844665221493656510538),(1568,1532064),(1569,123709555343519),(1570,10603716655),(1571,1058469622188753101),(1572,14564352178),(1573,16711983320),(1574,109412398870107956040917039),(1575,138555110088899),(1577,124806113878154),(1578,103365704155281),(1579,5801001906877113450976767297970193),(1580,9150593983438795636934),(1581,11946827945),(1582,123705729695886),(1583,2596440611529356789758327236247569),(1584,10737918001),(1585,1544937361305660176116041340452095043380196972459377033247),(1586,373896581844267485000561319950),(1587,12766061180315008196639),(1588,309520677302469799986300674090),(1589,871547570758171732196060299281),(1590,1540145),(1591,13614260141229840515131),(1592,1974417),(1593,417815),(1594,111225898279994891748900881),(1595,9335174031210213556412),(1597,11142630591742628675598),(1598,69521315274640093655662786),(1600,124524082295753612439453713),(1601,10588710347877613125646),(1603,94904624722236330264117295),(1605,623997044361407791260415451303),(1606,1080959579356135568),(1607,100948774286038799349047313),(1608,1089973376486072489),(1609,132503701921952),(1611,6125995830417320074450512155762702),(1612,139104932790485),(1613,120960977551387),(1614,9187564044322604458152),(1615,2676369842749191530955164320352798599383605270),(1616,1080977169931051089),(1617,12550774938),(1618,121508585685153),(1619,1135041811104358579),(1620,1121529362955043005),(1621,1080987064529297504),(1625,104576031423286146071412815),(1626,104579868404601372392775759),(1627,708130115142863273691581767702),(1629,8633923006042299809964),(1630,9298140877039728304144),(1631,9335169527061367455961),(1633,5801323787306849228419328769253402),(1635,9335115476166841483452),(1637,16308936857),(1638,1080962878159519856),(1639,9298212975316300472413),(1640,136905507012789),(1643,1026919682966642856),(1645,114852675792886373922201692),(1646,1053910490579599466),(1648,16979853361),(1652,1089990971088339142),(1653,9335151511563211808940),(1654,1139544862251368629),(1655,14497136793),(1656,138554572284001),(1658,8855491099955487432747),(1659,133606837731506),(1661,304927231303028826938675247132496579919919),(1662,11879653529),(1663,1080963428250927248),(1664,7600896314764337471503),(1665,343044506469098926320611030516779911987214),(1666,1080959578819207312),(1668,8855364976073895190575),(1669,9298167915134260592686),(1672,383807053851056296776956117023),(1675,2596440611528729537417672732696593),(1676,9335174024610325102761),(1677,9150512885652569923662),(1681,810742502202146832),(1682,9298275989428407902297),(1684,1441937),(1685,810745250981224560),(1686,1384593),(1688,711652313672720417),(1689,125357010616488),(1690,133053592060070),(1691,7707939643711617773674649356976188),(1692,810746350761476216),(1693,1417361),(1694,119859452379226),(1695,119858043027546),(1696,2072721),(1697,1139547611231543464),(1699,1094507215300444328),(1702,127007687237782),(1703,15503868054),(1704,2596440617272418659860446982946848),(1705,133605428519066),(1706,133606837805225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c2039c41f0235 0x222435b8073165e 0x17a069c4970946 0x220434b80d31726) (w 0x95c02a88870096 0xac4458005188a 0xb440f58bc88097 0x1abc12484890b2e)) (q (w 0x156c5b881a9092e 0x185c30e843d004a 0xcdc0c488bf10fe 0x12c02a846f0622) (w 0x17e0158257000a 0x2e4415824f16cd 0x26ac2748423111e 0xcdc0c488bf1746))) (q (q (w 0x1a5c23788850622 0x2e602a88871102 0x166c1c182731055 0x21fc62280b91112) (w 0xcdc0c488bf04ee 0x15423788850622 0x220412b80050096 0x274205cc02b00be)) (q (w 0x19941c689c5088e 0x1ad455686230416 0x128c44480530d6e 0x220434b80b9092e) (w 0x154443846f00be 0xac6228257117e 0xbea002c04b000a 0xc4415989d3017e)))) (q (q (q (w 0x12e18e886c8057 0x20a4029c5ab1a76 0x21a443088630396 0x146228055909e) (w 0x28dc1908ccc80bf 0x2fe190886e8173 0x28dc69940d3946e 0x17c0a7cbbb0273)) (q (w 0x17e3088617157e 0xb4c359865516d1 0x7ac61585b305b2 0x20a202fc05f02af) (w 0x184443181cb034e 0x5b630b8861066e 0x48c29a89af05d5 0x187463141a989de))) (q (q (w 0xc040d488570c22 0x21a4430821902da 0x185c0028c45109e 0x22ec10c81a883f7) (w 0x28dc1908d3d0ee2 0x2eec0698c450602 0x2d6a0d4c61703f6 0xc8458c80af0ada)) (q (w 0x6a412b8a371796 0x17e02f81fb1776 0x20a418080831445 0x2184696821902da) (w 0x185c622884f10d2 0xb4c15082d901c6 0x187464f416d83d6 0x69419d8299052e))))) (q (q (q (q (w 0x7ac16c80e302da 0x12a02fc00500be 0xcec12588291a5a 0x3042025c189066e) (w 0x5b60c7883b146e 0x1fa440c852d1561 0x1dc445d82190cea 0xc0451b80d30172)) (q (w 0xcdc19d824b04ee 0x92c0b6829d0312 0x2e60c483370676 0x12c05c81eb16d5) (w 0x185c002805f031e 0x2d5c1408a688097 0x93c14f405f8106 0x69453c83328173))) (q (q (w 0x86434984f482db 0xc1c13b81a983ba 0x29443b8886f0ec2 0x28dc5dd83210676) (w 0x2afc0a741fb834a 0x185c3088055029f 0x3114002804b0462 0x185c308805503f6)) (q (w 0x12c1188005188a 0x1c9438383348097 0x63c60e8c5704ee 0x452124c1230432) (w 0x20c64b411581e6 0x8c0da4279831e 0x2ae41328217018a 0x108c140827902de)))) (q (q (q (w 0x1f742b7818f0106 0x292c4ea870d1346 0xb3c19a40238dd2 0x3cc1e540c599fe) (w 0x185c3088c2b00aa 0x12c24b8c45000a 0x21840e58828836b 0x72e427886910c6)) (q (w 0xb640f581a50229 0x45624b81cb01e6 0x4546228d2d00a9 0x1402586110c2e) (w 0x1a7c3634055988a 0x19d42f088190dd2 0x22ec66683070432 0x9dc14b886f0ee2))) (q (q (w 0x28dc5dd833b0602 0x45402a8d3b035a 0x18440258005188a 0x26aa025c1b50c2e) (w 0x63c02f83830aee 0xfea02ac2810846 0x29f44d182650af6 0x1cc43f487dd1496)) (q (w 0x186442a41158502 0x1adc2cc8115036b 0x218c2118055092e 0x20a442f80830c1e) (w 0x27f202ac005188a 0x6940a7833b0416 0x694088814e842f 0x12c10b80548223)))))) (q (q (q (q (q (w 0x28dc08883b280ab 0x2afc4538a508223 0x14e69680528667 0x4e21a1c2c71831) (w 0x6b419d8337052e 0x1455f805500a6 0x4e62cd8aea80ab 0x1f7409c860f10c5)) (q (w 0x20a442f86951346 0xd160028c4510ce 0x34121b1ccfd0675 0x12c02a834504ae) (w 0xde40f943918c1e 0x3cc61d849505b2 0xd140d28390874f 0x7ca1a2c04b00aa))) (q (q (w 0x2bd419d43918072 0xd140028052877b 0x1a542cd89c2878b 0xc1c05784151292) (w 0xa5c6958c191532 0x186451b833b04ee 0xf2e12b81ad1a76 0xf1402a804b188a)) (q (w 0x2c0c5284055868a 0x95c6a343459832 0x2184414824910ae 0x1402a81cb109e) (w 0x92442b8d55188a 0x213c62281cb1052 0x14c002805510c2 0x31c44144053800a)))) (q (q (q (w 0x1c34525886304f2 0x15344ea86e918d2 0x86402988650d2e 0x213c434886110be) (w 0x12c02a8005188a 0x252434a875c80a7 0xc1c05787710397 0x2eec18080d30642)) (q (w 0x178445540d38542 0x211c124c83f1082 0x306415680d284f3 0xd8a1e2c257029e) (w 0x30621b1c3c5034a 0xcec14b814f01a6 0x34e0d28257146e 0x14c02a804b06c5))) (q (q (w 0x259459e86d08097 0x4440fd436392da 0x7ee33386aa8223 0x25744b1895f12b6) (w 0x4440e883bc878b 0x14c02a8c45034a 0x108c558404b8096 0x19d4442882b0fd2)) (q (w 0x44c13b82cd052e 0x28dc5dd833b0602 0x2ba029c1a50432 0x175466582d903d6) (w 0x14c424405581e6 0x185c441888b000a 0x220a088c04b10e2 0x34a029c60f00a6))))) (q (q (q (q (w 0x221409c882b0796 0x1a544d187dd00a6 0x212462282171112 0x2204438888b000a) (w 0x98a025c04b0222 0x23c3748a4b18da 0x217c42a82190d2a 0x183c308861310c2)) (q (w 0x213c4248325188a 0x12c002863b10ce 0x1a843a989e680a7 0x217c30b846310c2) (w 0x6244278c450d2a 0x20c19a8277066e 0x350441484231092 0x31dc433805310c6))) (q (q (w 0x2eec002885310ba 0x4e2069c04b064a 0x8c4d1885f0fba 0x219c069802390a2) (w 0x21744298c4518ee 0x14c431884f1092 0xc945dd8d411052 0x1ada069c0050096)) (q (w 0x99424b874907c6 0x20c52881dd00be 0x1a4c011405f8846 0x34c432805f10ce) (w 0x62413b882919fe 0x95c19b83351a82 0x218c4278849188a 0x12c1928bbb00a6)))) (q (q (q (w 0x9419a4023800a 0x1546a789f10646 0x184430b80f30baa 0x10f4532886c8097) (w 0x14e30b82b302ae 0x9dc414823d0439 0xc3c19b8335034e 0x14c30888630bc2)) (q (w 0x8c30b886104ae 0x295a029c00510d2 0x299416a87fb0656 0x17e159877302a6) (w 0x17c039889909e1 0x1412b886700a6 0x2fcc01140538046 0x17e0118b9300a6))) (q (q (w 0x185c15981491795 0x219434985f080e7 0x9dc414808300e6 0xc3c19b8335034e) (w 0x8c622869b04ae 0x21b2069c00500be 0x8442b982990626 0x5bc13188630232)) (q (w 0x1f743868a4b0272 0x20c4d189d50dd2 0xcd40d382771052 0x8c622830f066e) (w 0x34c002885f0d2a 0x3104011405f80be 0x8c5f9805f0312 0x34e4fa826280bf))))))) (q (q (q (q (q (q (w 0x29ba088c6d11291 0x22c2c8880f14ca 0x297c159877313a6 0x2b7a089c8bf0622) (w 0x2e4122888f029a 0x22fc089846f053e 0x33a0a9c311066e 0xc4419b81890c3a)) (q (w 0x26aa067c02300be 0x62462286b7092e 0x8c02f8311066e 0x14432885f0d2e) (w 0x219c4e0813882af 0x33c42f869702ae 0x1dcc43188650846 0x54c101820b0532))) (q (q (w 0x1462282571052 0x33e011805f117e 0x223c56f84e91819 0x2e46508701048a) (w 0x95c308861d053e 0xcdc0c488bf188a 0x4e6011805f0622 0x1ee1888a5f00f5)) (q (w 0xe9a0a9cb05198d 0x9144478adf0f02 0x4e403d829f0172 0x33c45f82570226) (w 0xd42089c02300be 0x44c06781cf01e6 0x25ba067c05f0046 0x6d2089c84518ea)))) (q (q (q (w 0x84408c80d3011e 0x21b45f482fb087a 0x6b4148829716fa 0xcdc13b8189019e) (w 0x146228257117e 0x17c011831114be 0x145f9884880bf 0x34e2002c05f0046)) (q (w 0x306415080af0396 0xc8414c877110de 0x2bdc19b833b0602 0x12aa011c257032e) (w 0x1844011405f810e 0x26fa011c0050c1e 0x24ba067c3490782 0x80c30140d39566))) (q (q (w 0x140cb833b191a 0x26fa011c2570046 0x6040c2812b0062 0x4e65a580ff14e6) (w 0x55e4df81f10c4d 0x76a04bc0fb012d 0x26fc69d8d2d15ee 0x2d2c04bc09716ba)) (q (w 0x199c21c41ad833e 0x140d68022836b 0x1845a58aa88047 0x2aa20d6c181030a) (w 0x45e03080ab022e 0x6120e5c3211525 0x45e07f8181022e 0x248a10bc0ff1399))))) (q (q (q (q (w 0x2b8211ec845010e 0x15a42d0429f87be 0xd2614b8d2a8627 0xbaa174c09305d1) (w 0x24c17642eb8126 0xb9e04982e685db 0x9b21d3c09313cd 0x147c1fb426d9292)) (q (w 0x9360ea824c877b 0xc6a0cac19516b9 0x3544ff431b8126 0x8261a982088797) (w 0x32721e7c5231865 0x1bc445543d38b6e 0xf8e28c8c6a87b3 0x107a1fbc0930811))) (q (q (w 0x75401643fb8c76 0x84e0498212805b 0x29221fec32f18ad 0x1bd41c144078126) (w 0x102629187328707 0x229a194c0930651 0x2afc645440b957e 0x107e291872a8837)) (q (w 0x33ea021c18b0085 0x2f468144638126 0xd8e34a836288db 0x822237c5191481) (w 0x147c269420986ba 0x126e0498c8686bb 0x34621fec52107f9 0x24c61b44a183a2)))) (q (q (q (w 0x102619784088977 0x11ba269c51f148d 0x2c5c088446f8dde 0xa84057886f0ec2) (w 0x13ae0cb80048223 0x1edc0c0803f0309 0x1410b84eb01fe 0xd8c4ae403f8046)) (q (w 0x108c37b421792de 0x13ae2f0883e86c7 0x1466318862d0846 0x5dc0a187df0275) (w 0x22543e2451f81fe 0x14b642580190fb6 0x15a636a82cb1831 0xcd21c1c59b0705))) (q (q (w 0x164618f857b99fe 0xb22cac6350671 0x297c1a881cf01d2 0x279461d45a18622) (w 0x18d429445a985aa 0x16a418f833505aa 0x328a2d0c5a10c26 0x2d2c2f5451f8a3e)) (q (w 0x24f22d4c0ff030a 0x184c48a45ab8bc2 0x8ca2dac08f0b5f 0x274c17d806714ca) (w 0x10f45c145bf8566 0x150c2258a028baf 0x13ec5c888230aae 0x24f430b893a8897)))))) (q (q (q (q (q (w 0x173412e857e8bb7 0x17843f0425d8a9a 0x1e44398862d10ee 0x196a2f6c88b1056) (w 0xa8417445fb8696 0x189e140883e8c07 0x26243e5825d1345 0x9762f083d90fba)) (q (w 0x32320abcb4b02ad 0x1be415346298462 0x190e55888e68c6b 0x43c3df80bb0675) (w 0x1efc014804701d6 0x283c0758209021e 0x11e2f589f88053 0xc1a05dc12307ed))) (q (q (w 0xcdc075c30d0616 0xc341858760821f 0x193e18e83068413 0x34e45c446559a76) (w 0x1a6c185856503b6 0xeca0edc24b157e 0x1aca2b2c1d10416 0xf4e16382cf07a6)) (q (w 0x1c12335c5e107b1 0x313413f83030abe 0x106410946738bc2 0x3242af82a88d17) (w 0x8641758c4d0606 0x151a064c5e10eba 0x11a43f8469989f6 0x199c2f0854d03ba)))) (q (q (q (w 0x235c4668469935a 0x234400088d5119e 0x26544ce469f91a6 0x9a416946a187b2) (w 0x1e1c4a446af85f2 0x2be44ac8951129e 0x2c6c4a582a11636 0x20c41c188e08d7f)) (q (w 0xe0e04988e911ca 0x250449f81b51275 0x19ac13641b5928a 0x1b6e30d8ad88da3) (w 0x1ef237bc1fd0d51 0x1be656c830b061a 0x21bc2f08bb907b1 0xc0413b826d0c36))) (q (q (w 0x92c185828b199a 0x272437c83368e0b 0x2f1444246f9941e 0x26ac0d389b08e0f) (w 0x1cce31088dc8e57 0x24ea39ac1031289 0xcea395c1890e56 0x18844914737851a)) (q (w 0x250c4d584150ea7 0xc74368886e8edb 0xcdc13b828b0512 0xa2432746d18676) (w 0x193e19d83370516 0xa2c144831d1999 0x29323bcc33b066e 0x52460c47878642))))) (q (q (q (q (w 0x52630782b30c2a 0x251449e898b04b9 0x250449f893b1286 0x20c41f47898826) (w 0x18b42f685e10be2 0x1ea662289a30fba 0x31144228d171111 0x221468b88408f6f)) (q (w 0x345c44047bf988a 0x220a3e1cc45107a 0x345c443888b04ba 0x1efc3e1859b04f2) (w 0x31144d187dd0f6e 0xfc3c481a10362 0x2a4212ec1890826 0x9e63ee82a11312))) (q (q (w 0x15342f0862d159a 0x234c467859b0cce 0x446a88d7119a 0x9dc209825d11a2) (w 0x9dc1a487be8f13 0x1f5e3c48c408f7f 0x67c0d0897b127d 0x25140fd893c8fbf)) (q (w 0x20fa0fdc941127e 0xa0442387f30d56 0x20c63282d48d57 0x1aac10b88410542) (w 0xfc0fd81b10f22 0x268c406825d0312 0x104c6228beb0fda 0x6c4140884483f7)))) (q (q (q (w 0x1f7c0fd894312de 0xfc12e83350602 0x15fc013824283f7 0x1f5c0fd425d9842) (w 0x1a7a355c7d70676 0x1aac34fc41317a6 0x147c05746ab8fae 0xb6416a82030562)) (q (w 0x68407f8cff1272 0x23c2f8451f833e 0x311448a887b0faf 0x166c3ee85ec8fc3) (w 0x1f0c3db89a30be2 0x1c0462282770f7e 0x147c3f081b119fe 0x1aac30c84130312))) (q (q (w 0x2e846208277007e 0x199c4c589b68a3f 0x250449f8943128a 0x6ac62045ed8826) (w 0x2ba228fc51f0036 0x17c615987fb087a 0x277c0de8135171d 0x313c2f88ba70ee6)) (q (w 0x4ea28fc51f0566 0xb6441781ed013a 0x117c07f88010562 0x1afc183413b8a3e) (w 0x9dc1358abd05f2 0x2e8459483310516 0x2c5c38246ab8a3e 0xc2c1458a5b01d6)))))))) (q (q (q (q (q (q (q (w 0x2ca435583370676 0x3332355c51f04ae 0x9dc136886f0cd6 0x1354440466b8516) (w 0x6245ec44d5910a 0xc2c17b83370232 0x38c0ee826909aa 0x19ac15582d505a6)) (q (w 0x28c459389a30fba 0x1afe2098ba11652 0x8a40c4838b04e9 0x38c08081c10676) (w 0xb6415882ab0ede 0x15342bf81dd05a6 0x25ac4b187d91116 0x25d44ac891112e2))) (q (q (w 0xe2e2098a31164e 0xb5417b818b1a21 0xa3458d80eb108a 0x8445d089550516) (w 0x22242a685e10b9a 0x25bc4b0886712d2 0x2ca41c586bf12e6 0x2fac586813b0a3e)) (q (w 0x19aa09dc4130d56 0x2af4574438b8512 0x4ec159877304e2 0x4ee28f861b0ff6) (w 0x7ee19d81fb0d3d 0xd1209dcbf30275 0xd0a28fca510406 0xcdc1a1c51f03a2)))) (q (q (q (w 0xe2a0fdc1fb0f12 0x1dc452d8ccd18de 0xe2e144828b04ae 0x1784566827907b1) (w 0x2394333854d0b36 0x23bc47588e911ce 0x263439542798126 0xf6428c85aa8cd7)) (q (w 0x268c3ee866b0b36 0x90a28cc4130356 0x178c210801f0cd2 0x2ae43268c210afe) (w 0x15341ec87310c62 0x258c3ec888b108e 0x14644ba895712d6 0x268c3ee80e301fe))) (q (q (w 0x85c0c48a31164e 0x7e2098beb0fda 0x25ac4b187d915d9 0x7c344442192ea) (w 0x1a7e14682770542 0x15fc1c2877f06d9 0x26d462f807f058a 0x257442088e90a9a)) (q (w 0x2c9c4b6890512ca 0x1fe5ec8ab91462 0x6e403f85190841 0x3fc00f81dd09aa) (w 0x1a7c16a82d301c6 0x2c9c0fd828d0312 0x4ec13b82791462 0xe2c0ec89d70826))))) (q (q (q (q (w 0x7e09d81fb0826 0x211404987ad0ea5 0x25dc4b788ed12d2 0x104c13b828d003e) (w 0x239200fc13b03f6 0x23ac47488e708d2 0x3442c0407f8126 0xae40ee82d101ba)) (q (w 0x90a068c2c714a2 0xf5c1fa83810ce2 0x1784559897f0d8e 0xc7405f40218042) (w 0x160455c855f0042 0x7740f384d50afe 0xb5416980e301fe 0x268c406859b01a2))) (q (q (w 0xc0403f8a31164e 0x119c0ee85a28043 0xa84152838d05a6 0x1b1c2f385e90a9a) (w 0x259410b88e9062e 0x25b44578905167a 0x1fb459383c50042 0x268c5f58a31101a)) (q (w 0x86180841300fe 0x28c459380d11521 0x1f64477854d0126 0x25d44b8896b12c6) (w 0x1674516407f8826 0x34d40ee857f0b3e 0x19bc3368241042a 0x2c1c36386cb0b9a)))) (q (q (q (w 0x17842a6880d1366 0x23b44b4831b1626 0x242c4a9896f12c2 0x1fc0108973116a) (w 0xcec19a81890602 0x8609d81fb0826 0x7ec00f80f30d11 0x4e200fc13b0042)) (q (w 0x2b6454d803f0f92 0xb0c46e40218126 0x6ac47086b90c42 0x166c1c5833b0312) (w 0x24c47788e70bc2 0x2c7203fc13b0042 0x9bc0b040bf863a 0x7c03f82ad05a6))) (q (q (w 0x70203fc13b0042 0xe2c0f681e702da 0x175466582d9056a 0x236c010807f01e6) (w 0x7c09d809311c6 0x3240d383cc80ff 0x9ec19d83350602 0x17841ec827f04ee)) (q (w 0xc0458e40c98c82 0x211a06ec67501a3 0x9dc140833b0362 0x23bc0e4894501ba) (w 0x6840d887a881bb 0x58601f893d0312 0x5842a482950a8d 0x252c13b8631081e)))))) (q (q (q (q (q (w 0x5b601f893d1206 0x24f40d8862702c1 0x5b419d4161807e 0xfc06e80c902c2) (w 0x1f74374870f0b36 0x2fac58689a3101a 0x3762118cbc8193 0x7d405a82830239)) (q (w 0x216441c887b124e 0x65c0d580dd17de 0x25fc0d28321034e 0x1b1c55981890b36) (w 0x2d6c18e85e10602 0xcd418086c70cca 0x17841ec82770676 0x3fc5e2888a816b))) (q (q (w 0xb5449a886901c6 0xab41c48ccb108e 0x23bc3fd838b051a 0x2514692873481bb) (w 0x6240d281ab12ae 0x271c32080dd0676 0x28c459389810dd2 0x2f1444140dd8b36)) (q (w 0x24b443080e301fe 0xe24665824905aa 0x9dc1c5828d055a 0x2d5a08ec8e70ff6) (w 0x218441f893d0946 0x6240d281a70356 0x37405a811d0676 0x1f7440680c90002)))) (q (q (q (w 0x1ba44d189c70f4a 0x7c09d87fb00fe 0x19cc182867480ff 0x2f1444040b58432) (w 0x24ac42f80e301fe 0xe24665883d05aa 0x4136828d055a 0x22a43208277016a)) (q (w 0x24ea05ac9c70126 0x24ac27780c98356 0x2acc363866516b6 0xcec19a830101bb) (w 0x1c2c583880d016a 0x2c4c2f086e91346 0x258c472895b0126 0x7c09d87fb00fe))) (q (q (w 0x71c27980c880ff 0x1b141808305066e 0x1a742d385a50d8e 0x1a544a388ff1152) (w 0x225449d40b58606 0x69c0d5885f107a 0x86433a40c9834a 0x9b40b0cad9023b)) (q (w 0x32419b8301063a 0x239405a862d0fd2 0x2d613b85e10d2a 0xcdc368830102c1) (w 0x206440a870b0192 0x17844728277016a 0x37205ac69512b6 0x2d5c49d40c98bc2))))) (q (q (q (q (w 0x69c0d5898d107a 0x32440b8a09034a 0xcec19a81890602 0x1a544b1895b016a) (w 0x7c09d87fb00fe 0x38c07f870680ff 0x210416a892f10c6 0xa3415683891996)) (q (w 0x1a5447487fb0716 0x34449f40b592ba 0x2d456c803f023a 0x1ba44e3896504ee) (w 0x257434a88e90126 0x3263108ca0816b 0x1e7441984e7125d 0x263c420893f17e2))) (q (q (w 0x6240d281a70356 0x1a5404980b50676 0x1fc4b8895d11d2 0x20a203fc01f0276) (w 0x2fba05ac4a30846 0x6ac33540d18642 0x1164274852e81bb 0x9dc49989a9066a)) (q (w 0x211408983e30846 0x6240d581a71286 0x44e4d187a512de 0x193c180827702c1) (w 0x178408983370676 0x2c4c38580930dd2 0x25dc4b488ed12de 0xe245048aba8227)))) (q (q (q (w 0x2ac410e83070fce 0x178413b82890516 0x25bc422842312ee 0x19945ad893282c3) (w 0x178455986c709de 0x2d5c6a98aba82db 0x52c0b688171412 0x58419a830102aa)) (q (w 0x2114029886711aa 0x69c0cb81a51286 0x25bc4bb81890356 0x1fa42b88c4c80a7) (w 0x9dc56c811d0fa6 0xcdc19d864f0602 0x25bc2f088ed00a6 0x3fc4fc405392ee))) (q (q (w 0x58603e80831112 0x25844b480530225 0x4ec3fd801f00fe 0x14e01186da803f) (w 0x41a03fc43f0a91 0x199c2cd84a30846 0x239442788e11062 0x744648411391d6)) (q (w 0x21b4251843882db 0xa2419a41c7962e 0x2d41b141f58642 0xc7419a82770c62) (w 0x2b640b681f5038e 0x268c3ff859b0046 0x2b540fe41c78826 0xb7c16e84a5093a))))))) (q (q (q (q (q (q (w 0x24dc42c81b50cce 0x260c0e385ed1282 0x26cc2cd880d1302 0x2c4c06e89a30e16) (w 0x69c0d281130126 0x37620981890356 0xcec18e861b0a3d 0x4ec00f80dd066e)) (q (w 0x8c30d88d081bb 0x4ec00f81ab127e 0xcec3bc83428047 0x37409d8023066e) (w 0x6940e389448047 0x1f7404981ab034e 0x258c47789710636 0xa2c45d40dd92ea))) (q (q (w 0xcec190831d0a3e 0x4ec01180dd066e 0x21ec34a8d168047 0x24fc49d897b1072) (w 0x6240d581a7032e 0x2ebc3f440dd807e 0x44e07187310316 0x80c14b82d91062)) (q (w 0x23744388d010b36 0x9dc472884f0ee2 0x2fbc14b87e2836b 0x24a463385dc838f) (w 0x143c59a856710fe 0x15242a384e909fa 0x84420785df038e 0x19d4540863107b2)))) (q (q (q (w 0x2c4c3748beb0e16 0x4e401f86950b36 0x9dc19b831d0602 0xe8c03641c78676) (w 0xfe4108811900de 0x282c17382e9016e 0x1c943948a210e2e 0x26420c818b02e2)) (q (w 0x2b415080e30202 0xa5c16982d9107a 0x305c440808f0406 0x6d40e3885f1236) (w 0xc0409c802115b2 0xcec13b8337063a 0x2fbc01c812e80db 0x3cc16c820303e6))) (q (q (w 0x21040c587be8073 0x22141a488630d2a 0xc7401c806d12ba 0x4e419b833b16da) (w 0x2b6401f802101ba 0x8c30d8c4f0c32 0x211a011c13b003e 0xa5c43482d90226)) (q (w 0x23c45d80390406 0x2db4445831d04ee 0x6ac09c83370676 0x2494049803f128a) (w 0x8c4b887d911de 0x4ec30d861915b2 0xd0c19d4023803e 0x452036c64f066e))))) (q (q (q (q (w 0x62c68b8ab70aee 0xb6442280e30832 0xe4101829710ce 0xc7413b808f060e) (w 0xcdc19d8b6d1112 0x250c0d589610272 0x186456c8923007e 0x25bc47680930c36)) (q (w 0x7e09d801f0046 0x1a2a011c79104c9 0x187c03940398502 0x24f430e846280df) (w 0x21dc20c846c80e7 0x1c0444187911056 0x12245b1807e815b 0x82c0ff859706e6))) (q (q (w 0x92c64681d303d6 0x353203fc3370676 0x45c04b80ef01b6 0x25e5fd80ff0302) (w 0x1eb206dcad70651 0x24fc41c869312f6 0x25044a2893d122a 0x65c00d8c45007e)) (q (w 0x187419b81ab034e 0x7c30b806f061e 0x25ec30b807281bb 0x1ce4708945127e) (w 0xfc00f81ab034e 0x6b2077c0dd15b2 0x18a2089cbfb01fe 0x45e00f80dd01de)))) (q (q (q (w 0x1d843b881a910dd 0xcec18e8d3504ee 0x3114118813b866e 0x2b6400f80ef0226) (w 0x185c08b8d3b01ba 0x2b44424113803e 0x2384231893c815b 0x122c5c08ac4822f)) (q (w 0x190a0d4c5970912 0x1ca4510870b05d2 0x103c08c81730e4a 0x143c03b854702b6) (w 0x12342538b3501c2 0x45c0d4858f0cb2 0x1de62780e30542 0x24d40adc18b181d))) (q (q (w 0x23bc0e48869108e 0x21040ad892e82e7 0x1dc4748cf510c6 0x45c49f407782e6) (w 0x4dc27184fd128a 0x1c04056807708b2 0x404627861d137e 0x82c02a82d9056a)) (q (w 0x9dc0e981eb05a6 0x32341808321063a 0x311430b83370676 0x21ba02acad90272) (w 0xc041908d3d0176 0x2b6401f805480ef 0x13f464d4055803e 0xe7403b83f70746)))))) (q (q (q (q (q (w 0x21bc54c85e1011e 0xd243b888bb17de 0xcec180831d04ee 0x2c5430e8d3b066e) (w 0x185c09c805517b6 0x2b6401f80ef0226 0x7c30f801f01ba 0x1de0d5807e80ab)) (q (w 0x1dc19b8bdb01d5 0x185c2ad861d0356 0x1fe0d5894280ef 0x15446a80bb807e) (w 0x211432a833681bb 0x2224491808f0072 0x25bc04b89690c3a 0x1dc476823111aa))) (q (q (w 0x7c06e861712ee 0x15446a803f1286 0x58401c825a80ef 0xcdc5ed8654812f) (w 0x23b404b88450362 0x1dc30b806f12d2 0x7c46a803f1286 0x187c02a896f12ee)) (q (w 0xfc43d401f803e 0x2512037cd0b00ab 0x9f203bc8d7007e 0x20e40418ab901c6) (w 0x37c685806f007e 0xc3c0cb81a51806 0x62400f84130356 0x38c2da8170812f)))) (q (q (q (w 0x37632682a105aa 0x199c2a6870d0fda 0x250449e89d517d6 0x342c037803f1276) (w 0x6c40cf807701be 0x183c2098189012e 0xc2c088406f803e 0x1fb420983371832)) (q (w 0x324c09c80df17d6 0x7c307806f141e 0x183c49e406f8826 0x199c2a680dc812f) (w 0x24ec43d8941127a 0x2754386803f00ee 0x37c56c8beb0fda 0x65c30781890356))) (q (q (w 0x3760378413003e 0x3be0e584cb17dd 0x4ea088c6131249 0x183c00f81cb141e) (w 0x1bc56c85a901be 0x43a037c01f01ba 0x235405d806d141e 0x7c308801f00de)) (q (w 0x1be613892680db 0x38c0b783fd0232 0x20c4ea8ab90e1a 0x24e441c80df0d2a) (w 0x65c470893b10f6 0x2b6401f81ab034e 0x62400f806d0292 0x52456c803f00fe))))) (q (q (q (q (w 0x36a03fc06d003e 0x6040be811904ee 0x24c374821901fe 0x12ec1508ae88177) (w 0x36e04986e90e1e 0x11641bf8ab5015d 0x2ec58a80db002a 0xc1c4378c170d2a)) (q (w 0x283c0e584cb0ee2 0x5243fd8ad900fe 0x1b600f806d0c1e 0xaa439d800303c9) (w 0x2692001c1b90e5e 0x7dc001855f0ac6 0xbac133823f057a 0x1d3c10c83a70976))) (q (q (w 0x1c943948a21161a 0x184403640038246 0x7e00f8615003e 0x28a2036c3110bad) (w 0x177c0d585550a5a 0x3e413985910f1e 0x9dc1a880f30202 0x1b4126831114be)) (q (w 0xcdc00f88bf003e 0x8ca03fc01f0622 0xbec03386190056 0x1fc15989d3011a) (w 0x1ea015c01f0622 0x7c01583111806 0x2dc41358abc8057 0xac30d88bf0622)))) (q (q (q (w 0x9c4169407b803e 0x29dc03d82b313a6 0xae00f83110056 0x21ec1d382911601) (w 0x9dc4708bef127a 0x1fe201854280f7 0x155c23a8509091a 0xd1c51940db9046)) (q (w 0x14f4284847719d2 0x188c06d8b910dae 0x21ec08f840681bb 0x179407f82a10dfe) (w 0xf6416c82d30582 0x7740ef81e10d52 0x47427a89930e16 0x8643748a310e7e))) (q (q (w 0x228449e898b0d2a 0x24ec4a1893711ee 0x3062087c8e1127e 0x6ac087411398b6) (w 0xcd413b80250cca 0xac56c803f0042 0xa8425d410f803e 0x21ec34a87d6823b)) (q (w 0xfc49d8943122a 0xcd40cb81ab04ee 0x43c30c81890042 0x7c192802b15b2) (w 0x845f2801e8043 0x32606489aa8043 0xcd41378a1d103d 0x1054352410f863e))))))))) (q (q (q (q (q (q (q (q (w 0x47e31089a31532 0x4ee13b828d0705 0x4ec5778a8f0ee1 0x5b400f809311da) (w 0x2fba09dc0210056 0x19a412e4149951e 0x21bc2cd899d0a9a 0x10745478c170ec2)) (q (w 0x2e8c4d583d7082a 0x2c9c4c985610292 0x1db20adc4131462 0x75408741618312) (w 0x4ec209816102b6 0x840c4802b02da 0xa34064410f803e 0x24c5478ccd15de))) (q (q (w 0x5b408788e9127e 0x8430d802b0826 0x32d2064c189003e 0x1b4c32d88df09d2) (w 0x1e943328a1b16b6 0xb0c29c81070bbe 0x238446e859b082a 0x1b9447688e511ce)) (q (w 0x3c2083c7fb0126 0x40c48d410f8516 0x43c0a48d5111e2 0x28c40b089930ac2) (w 0x1fec4f086410d76 0x6240648621020e 0x7c01580210c36 0x278413680f08207)))) (q (q (q (w 0x8430d80c90ff6 0x309c499410f803e 0x5c4396811901c6 0x69c42280851006) (w 0x1ec44e381971112 0x255449184150a72 0x1884083810f0d2a 0x8430d81890192)) (q (w 0xac0818bdd003e 0x24ec34a89428193 0x3282064c1030192 0x1a5404989ab034e) (w 0x25bc4ae88e9127e 0xac0c486210192 0x166c08f40c98042 0xc1c66680930d2a))) (q (q (w 0x27743b88a61182e 0x1aec0648c1b149e 0x7c01082570056 0x77452a86508193) (w 0x123c16c82a1088e 0x15342cd80f30baa 0x23ac47288e7109e 0xd9c2a689868207)) (q (w 0x66c249886510c2 0x774550410781fe 0x3cc24982d906ce 0x38c62f8242821f) (w 0x9c5f684930482 0x15fc05a882906ce 0x216c2a681a70afa 0x43c424886510c2))))) (q (q (q (q (w 0x62424b859b020e 0x2c3424f84990946 0x24c5188b2717d6 0x20246758c16804f) (w 0x3cc2ea848f151e 0x128c0818027131a 0x5b420980c9092e 0xac00f80210c36)) (q (w 0x46428387b4804f 0x18f45ec8927016b 0x124c07180ff10f6 0x1fb4593857d06ce) (w 0x2fac518870d161a 0x2504049854d13aa 0x238449d893d1316 0x6240648497004e))) (q (q (w 0x7c010861b0826 0x12f42c140278056 0x124c22383670ca2 0x2d43e04103891e) (w 0x38c079863d17b2 0x2c9c0cb88890206 0x28c43868b0d0fda 0x153404989d517d6)) (q (w 0x25cc4b488ed1286 0xac209802712c2 0x125c00f80210c36 0x213a013c1890192) (w 0x2040f140b5834a 0x2b4c15d82870b8a 0xc0439e87550d52 0x1b4c36c87750cca)))) (q (q (q (w 0x18c42ef85e30bca 0x224420a875709d2 0x2604430885b1a36 0x264c593870b021e) (w 0x1cfc3c58a090e1e 0x24c4ea86e91462 0x128c24c849f016a 0x62424b861b04ae)) (q (w 0x166c00f86210c82 0xd9c1de89268103 0x123c24987e308b2 0x2d648a80ff033e) (w 0x46409180e300dd 0x69c41c841f18be 0x27543c580b510f6 0x238449e89150126))) (q (q (w 0x125c30d80811272 0x2632037c6210312 0x83c0574081834a 0x2a3c61783950ede) (w 0x123c168837d068e 0xdfc5af8979156a 0x2d632389e108b2 0x65c42280851111)) (q (w 0x27543c583f9034e 0x24cc04984150756 0x25a447689431246 0x1be30d862100de) (w 0x211444481231165 0x24cc1d581a7032e 0x2f7434a89691246 0x20405a806f0dca)))))) (q (q (q (q (q (w 0x1fec01580270c42 0x125c00f80210c36 0x25b2013c1890192 0x79c4da8ccd13c2) (w 0x2a3c16c836703ba 0x263c04980f30926 0x1fec4ae896511d2 0x2c9c087406f892e)) (q (w 0x24c34a886d1462 0x1dc460b83070946 0x306c52789dd14c2 0x32424b806f004e) (w 0x186c12b802b0d76 0x2a82010c01f0042 0x6ac010402797ea 0x16ba010c01f17ca))) (q (q (w 0x38c07f887b0812 0xc04150875c80df 0x16840748c0305aa 0x238449c818900de) (w 0x8400f860f127a 0xfc49d89430d2a 0x2fba037c02b15b2 0x1bc5078c1b152a)) (q (w 0x2b6401f8021003e 0xe9a037c1ab0056 0x184c54c808f19c2 0x1ba405d8a4b0f06) (w 0x1dc418380930d2a 0x306c54a8c1710de 0x2b64307806f141e 0x1854010802b003e)))) (q (q (q (w 0x185c03640218042 0xc442df8021003e 0xae00f80210c2e 0x1f7c41c8087074d) (w 0x266c133406f833e 0x1bc43d808f0812 0x1a4c48a86e91496 0x250c0c489410c3a)) (q (w 0xfc47080930432 0x2f7c509406f95b2 0x20e43f18459010e 0x3fc0cf87df0902) (w 0x20630e8915127e 0x23c049800304c1 0x98c0d3897a8007 0x38c0b887290e9e))) (q (q (w 0xc49384590902 0x2454040887b011e 0x1bc320804b0c3a 0x24e447082190126) (w 0x2b6401f893f0bb6 0x842b781890056 0x292c03d402b803e 0x1a4c19186e90672)) (q (w 0x306c118894117de 0x1be01f88e10126 0xce45ed832317dd 0x1ee60d827712f6) (w 0x249c07184590901 0x24c2b7800302e2 0x187448a808f0c82 0x2f6c69d8bee8007))))) (q (q (q (q (w 0x1d4438680031802 0x2454047807b074e 0x1bc025861d10b2 0x23844a1813910f6) (w 0xfc49f85db1272 0xac60d864515b2 0x7c01086170ade 0x3152015c1ab0007)) (q (w 0x154c36c404b8646 0x144419285470672 0x185c001802b00df 0x8430f801f0042) (w 0x1aba001c0210c22 0xad44ef402b9636 0x20607c8a6a80f7 0x2d617e83190629))) (q (q (w 0x2d605a82230629 0xbf417d82b1037d 0x4f407f8aa88193 0x41e4f6837c8207) (w 0x57a087c8a50779 0x31c064411f8906 0x3265d8817a818f 0x1d62081c1410205)) (q (w 0x124a031c10900c6 0xec08084af187a 0x21e429189128213 0x50c5c3413b97fe) (w 0x1be0d5806e827b 0x29120a0c5e10d41 0xf2417286d90296 0x12b459a84b10d1e)))) (q (q (q (w 0x2d6c59b8ab5094e 0xec22c8b5f0712 0x404084800d000e 0xed42f5840c8293) (w 0x188451e836502b7 0x245908379090a 0x13ec5218101001a 0x10d421f41618076)) (q (w 0x124c2a1845106ea 0x3401d8b351586 0x2f4416d862282e7 0xf842a384e50296) (w 0xd7c09682e507ce 0x13ec521816102e6 0x52408081090076 0x170c40241618ff6))) (q (q (w 0x166c4ce854d0bc2 0x25444a7895915f2 0x2b3c4aa89491296 0x125c01d86df166a) (w 0x5cc212815a82e7 0x524084800d0012 0x124c01d8b210ff6 0x56e310810106f2)) (q (w 0x5f643f85231231 0x2fe4249845107b5 0x66e006803b166a 0x6a644085231235) (w 0x1fbc4928d090281 0x2b4291891d123e 0x50601d8497173e 0x4040a080b117f1))))))) (q (q (q (q (q (q (w 0x2a5c0d48109154a 0x5f40cd84f9139e 0x40401d816102b6 0x1b2058c7fb0292) (w 0xbc45e8406d8c42 0x1394036862305b6 0xd7c09682e507c2 0xec27d8a430336)) (q (w 0x1fec0a481010212 0xc4206406d8162 0x340b98425076a 0x1b43fd81490212) (w 0xde4249803b1642 0x188a036c6210202 0x247a058c101139e 0x2c2084c8850a46))) (q (q (w 0x1374206406d80da 0x2b9c24987590a82 0xec1bc8b370146 0x1b603680b10202) (w 0xd7c00681ab0b25 0x5f40cd803b09f2 0x28e080806d0c26 0x5240808009008d)) (q (w 0xec30a80a30ff6 0xec051813d00da 0x11e0808b9b0202 0x11646238ab50335) (w 0xefc2ee406d8076 0x75c2b5817d045e 0x38419083e88147 0xec0d584cb024e)))) (q (q (q (w 0x7a409780b186be 0x66c62382d90112 0x24003803b0146 0x404023806d0ab2) (w 0x66c30c817c8113 0xbd42fe83f28147 0xd8408082d5177a 0xee401d874105b2)) (q (w 0x28c023810100da 0x273c08080470112 0x11c30b86ad0202 0x124c22983da808f) (w 0x3401d8b3517f2 0x24ac2908880801b 0x24d4290888a80db 0x30e40f480b08113))) (q (q (w 0xec1bc812f0012 0x2cdc2308101001a 0x11c09d84850012 0x1484494400d8202) (w 0x11c00680a390fe 0x118459b400d8d5a 0x4ea023c009090a 0x336c3f240b18d5a)) (q (w 0x49e36f87c5144e 0xec06784fd09bd 0x33e22c8129001a 0x4be3be85231139) (w 0x2cd427d86b71589 0xc4c5cb84e308ae 0x4dc22c8ab50076 0xafc07f812f0026))))) (q (q (q (q (w 0x11640068129019e 0x222c2918924819f 0x70c1e182d6826f 0x311c59a800d0c8e) (w 0xec067834d0ff6 0x227a09ec459156a 0x720a0c77d0a42 0x225c2b68487147a)) (q (w 0x4ec01d865d0cc6 0x3e407f81410026 0x5263fd800d027a 0x56e49785211109) (w 0x1a840088277041d 0xfbc02285df0c0a 0x1034332805b012a 0x121c2dd83b70cb6))) (q (q (w 0x125c2568489166a 0x4c5218a3d0a86 0x14442c486770076 0x27841688589153e) (w 0x3cc30c87fb0292 0x3e40a0813b00da 0x4f407f815b001a 0x121c56240458076)) (q (w 0x14720a4c4af094e 0x586009803b08a6 0x584246807f0075 0x50409d803b0292) (w 0x3fc051800d01f2 0x4ea03fc045027a 0x66e3fd81618c32 0x1fe09e80ff00fe)))) (q (q (q (w 0x15240d6c1ab0075 0x198451e80450292 0x28c009803b00fe 0x3e407f81410276) (w 0x3fc0cd800d027a 0x19f46094045827a 0xec0d688b680ff 0x29cc22983650293)) (q (w 0x114051803b1642 0x28cc2a141b5827a 0x262401341b98076 0x199424b899d0ffe) (w 0x2a7c371849506ce 0x196c01d848f095e 0x114036815b036a 0x114c58f4027827a))) (q (q (w 0x9a0dac425147a 0x29cc05181b50336 0x1ab401d813d008a 0x1bda013c13d0162) (w 0x1f2c4c987dd101a 0x2b045da849d0f9e 0x17842cd86e30dbe 0x18840bd40458a9a)) (q (w 0x4f606d87928163 0xec27d8a3f039a 0x66e013800d025e 0x12bc64c8a3d1829) (w 0x28fc006812f0336 0x66e01d84fb1486 0x12fc15f83b5163d 0x290c0cd80f908b6)))))) (q (q (q (q (q (w 0x66e01d800d09f6 0x5fc31085910279 0x3e45908a33004e 0xec05180170276) (w 0x5c22a8b1e827b 0x305409e417f9642 0x2c84519817f084a 0x28c0a0801701f2)) (q (w 0x3401d819b0276 0x1144243851c827b 0x66e01d8a3f09be 0x1a9c1b384471815) (w 0x2b244c98c21013e 0x1b7c40688131312 0x6d62cd854d0dc6 0x66c42583a30089))) (q (q (w 0x1da40d9855101e6 0x2aa4333800d067a 0x199c0da812709d2 0x343f287c5144e) (w 0x11445a184de808b 0x12bc51f8c15147a 0x70416940f38076 0x12a41c98353040a)) (q (w 0x12bc07984f70d6e 0x154409780450fb6 0x3401d87b30f46 0x2552022c13d004e) (w 0x25444a589591582 0xed40bf8949129e 0x18840b940f38746 0x12b407984bf09f2)))) (q (q (q (w 0x20415f8497095e 0x11400b80f908b6 0x4f4013800d0076 0x24b42908882808b) (w 0x5fc212814881e7 0x3e409d803b0146 0x116022800d0282 0xafa093c619025d)) (q (w 0x49c07c845b0c32 0x1140b08045001a 0x13940a380b0808b 0x3c00683c10336) (w 0x2c601d84fb1486 0x121c59a82e5197d 0x49e01d84fb1486 0x18240ea825301b1))) (q (q (w 0x13ec5d58451025a 0x150c09280d98076 0x49601d84fb024e 0x13940a382b905a5) (w 0x304c50b83bb0d0e 0x305435b8399089e 0x3c00981250e3e 0x2c401d84fb1486)) (q (w 0x42092c027008a 0xb640f3826f15de 0x13940a3800d0192 0x36409683bb0c0a) (w 0xec27d8a430026 0x3409282bf08a2 0x49e01380450162 0x1c7c60a81070925))))) (q (q (q (q (w 0x13ec0588125024e 0x114013800d0076 0x1141e085268163 0x4960da82a6820f) (w 0x41e01d84fd020d 0x2cd4093c3bb09bd 0x4b6009803b090e 0x153409ec5231241)) (q (w 0x1f743e58bb5155a 0x50636f85e10c56 0x52644185231239 0x27a09ec13d110d) (w 0x1f7426f8ac9088e 0x199c0a0862b0746 0x5242f086df0b36 0x31f42544141827a))) (q (q (w 0x103c0a08aa5160a 0x4240d4803b0a86 0x4c0968141826e 0x9c058817d008a) (w 0x2b6c4ce4161820e 0x12bc5528667013e 0x111c0a0803b092e 0x4c0068161057e)) (q (w 0x2c409b8109008a 0x6a40a48027027a 0x199c0924141820e 0x1b143f5809e824b) (w 0x27dc22387af0dbe 0x13e459a85e10d6e 0x5f401d80450026 0x5042748125154a)))) (q (q (q (w 0x4dc0a48027027a 0x41c0d481090162 0x7740b58022813f 0x1fa469a8a4b138e) (w 0x16442cd844b0c56 0x62435b8701154a 0x151420784350732 0x2cd41b280e30a86)) (q (w 0x177c2fc8a970192 0x46403383f30c36 0xf426f84e508a2 0xec37386df09f6) (w 0xf0c0098027001a 0x186408481a902fa 0x1832011c045013e 0x3240968543044e))) (q (q (w 0x139403383f30c36 0x3401d803d09be 0x9c0be83c30ab2 0x11404f86190046) (w 0xf627e803a8047 0x28f460440238046 0x28c0228013094e 0x27e011803b0276)) (q (w 0x36c19186090da5 0x1884013859101ba 0x150c21884250076 0x114009809f145e) (w 0x8c01d813b0146 0x32625684768163 0x1140098a330161 0x8c09d80c90146)))))))) (q (q (q (q (q (w 0x1512058c03b004e 0x27e04f803b035a 0x36e4988521110d 0x27c04484e90249) (w 0x56c0368a9f0162 0x8c079802701b6 0x326451e81b880db 0x2d3c60a40898076)) (q (w 0x224254847f08ea 0x4c03684af1826 0x4ec06480a3008a 0x186401380230076) (w 0x1232011c0230276 0x2aa2013c34b068e 0x61c272845b00ca 0x11607f8103057e))) (q (q (w 0x10fa011c6ad0045 0x184c0114065960a 0x22607c837680db 0x27e1dd814709c9) (w 0x150c0968b3502f6 0x4bc009817d0076 0x33c30a800d0112 0x1b409d80231036)) (q (w 0x1b409d803b09fa 0x2cd463e40a38d5a 0x22409780131672 0x1b4006817d0276) (w 0x8c0518433086e 0x1145a840898076 0x117c2498b350a76 0x10cc1be808901fe)))) (q (q (q (w 0x8c03680a3086e 0xbaa011c00d0076 0x187401140458e1e 0x4bc22d814480db) (w 0x302401d4089813e 0x4c00b812e8147 0x23742918870802f 0x3260938ac28163)) (q (w 0x4ea01ec03d0145 0x4e4036803d0d22 0xf6036803d0276 0x28e41a85231055) (w 0x4bc56183c309bd 0x2cd427b84510102 0x5f409d801706ca 0xec21784370866))) (q (q (w 0x4ca067c03d001a 0x36e09d80ad0a46 0x7741b983990b2d 0x292c04f8265087e) (w 0x18bc10987e90162 0x10d405187010502 0x156c06485e108a2 0x4bc30b8a970292)) (q (w 0x1b7c2a080810c3e 0x103c011803b0dce 0x5c09d817d007a 0x4dc0678109001a) (w 0x10d404480da81bb 0x185c54b84a7166a 0xec30f89fb0a8a 0x5f4067803d0046))))) (w 0x37400680170276 0x113 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,95663820357678),(1,16644046942),(2,711639116379045935),(5,1026919682631073927),(6,1106015),(8,1026919682631073931),(10,981883686357368922),(11,927848736226328671),(12,657604719695413264),(13,1135039062526509102),(14,15101264080),(15,138555109146718),(16,136354877931614),(17,1884255),(18,9335151511563211866289),(19,1769667),(20,1085491215993135257),(21,68915708536076026592460968),(22,9335169527061702738093),(24,1171591),(27,111225787599529900205940815),(28,309519165923708230582120095758),(29,1835103),(30,1704031),(31,70375254507567),(33,71946372038738822674740844661039046670),(34,1950091627960025114),(35,1089990970483851399),(36,70427603630808318149271692),(37,139099832058001),(39,116009685147786),(40,579422437386288075773136437442),(41,1058448175604179038),(42,8264852984138056458270),(43,16980517037),(47,2170413440857499904501256263352337),(49,8080520683829738029195),(50,9187559527530716823696),(53,133605361016971),(54,1695839),(55,16980459745),(57,5111761501162808991221713489100847),(59,9298167915132247572574),(60,12550799533),(61,1990803),(63,136905506955477),(64,14698610835),(68,9298249005219542450271),(69,1094501165839032494),(70,76473524289235486374322350),(72,133605159518355),(73,516155),(75,132506184400992),(76,873796744135131270),(77,932333094467453073),(79,990912328303599755),(80,136905372426419),(81,927828394321371152),(82,15385688009759605489756),(86,5111761502068839273137235732848670),(87,1026919683100868776),(88,927843788423684154),(90,9335079424827686338699),(92,8855504605810728960144),(93,396188872095549335933270057007),(94,10603716638),(95,1843381),(96,127007687565462),(98,1103513862249234576),(99,7158183480145334190214),(100,8634067138824709456011),(101,104877783118695159373676558),(103,16174530655),(104,1008910232460787808),(105,940906973449409311594649436220),(108,42041866003515193292211596079197077599),(111,16174530623),(116,9335147008512937492630),(117,1116996623987441784),(119,1085490666774200416),(120,2072752),(130,9335174031211019157681),(132,1080977170870698079),(135,12802522322347705884742),(136,138554639351886),(137,126455784022190),(138,174243349318586598070527673520972848308238),(139,38884462646547523806025379523173154863),(141,9187564042673940971688),(142,94907281256061970101428255),(143,9039895505146307887244),(144,1026944424931295426),(148,133605831172243),(151,7600770207383070752863),(155,1135020366399242335),(156,1310879),(157,119860593147999),(158,1089984370125455455),(164,1053955573106425951),(167,16711483545),(169,76473745632148873069215932),(171,1040438177289199754),(172,56826155070414719626133644),(178,1058448728716075162),(179,72845898185577620919910594),(180,15234949258),(182,133053390643369),(190,125907907100767),(191,8412728721340858810515),(202,10671497355),(209,1540129),(215,626472924476854024459007885506),(221,194621209395299),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(228,9298212957725321977899),(229,16174653600),(237,1135044007980130481),(249,1035923583082487942),(250,1433773),(252,102816351125675),(255,1040456870798917782),(256,134156727763131),(260,1089975026223218802),(262,1121529913046163637),(265,309519165923712734181814820878),(269,873792346357121158),(270,279807093454717274161278091281),(271,10994736874783114616842),(274,1139547060938694829),(282,579413066993516285054074077322),(284,16308985879),(286,9150512881256066572303),(296,16980517033),(303,1089999768120123498),(304,86441553765684210439553055),(330,1026944424931434690),(333,133603280773274),(335,128657693171867),(347,133605830336563),(348,1089973376486105234),(351,1035943376841785478),(358,1085466478122352670),(369,139104597016685),(371,1414163272303001642),(372,1414163272303001626),(373,1414163272302936090),(374,1414162721943142426),(387,1116991675178483832),(393,133606300934298),(403,1121528261094269078),(405,1094498968829124759),(406,1094507215166333079),(409,76171514204273412018749620),(415,23878757080335574443966478),(416,873801694353703058),(418,8929260061856380600488),(423,114857140314786375599489116),(424,139100771680406),(430,12765628834750780792858),(439,76171477324290564715593902),(445,1013427025824710702),(446,1035941177416278150),(447,133605831172274),(451,9187564044322335940742),(456,1035937327380496551),(459,133605361328329),(463,972865491113787527),(464,2596428235151315378489095767769102),(467,11142315338119512449038),(468,9335079445721964552386),(471,1135041812513890484),(472,15503581334),(473,1135044011537268916),(478,12322906976431257542726),(483,981897982156300426),(485,103366643605651),(487,23878056036510077672480790),(488,118760745910407),(489,1121528811051458737),(497,106390084321065885076029457),(505,1090000867967975594),(509,136905439977641),(510,86441553675605619815735313),(511,10671579283),(512,136904768463029),(516,38689980015079740278038550),(517,76171514204273412018700455),(520,139104932921525),(525,76171514204273412018692263),(531,8966171588594048057495),(533,123159194714208),(534,1135044011537268886),(538,8412728724089973784721),(540,36574286196931022201487422),(542,128655411290286),(544,106691282672723124969152526),(545,12987016787981905813536),(548,73449401725068866288173190),(550,136904030486741),(560,1089990970819895442),(565,69290938346567771454956415572857290778),(567,8458542304514273450104985848602655),(584,9039999095636198211734),(589,11585037196439035723823),(592,1139547610426065065),(596,623997044361407791259610415304),(597,264937908971150434294726705166),(602,309514329630138465305336471574),(608,9187505493131415535776),(609,16711950489),(610,34155733468823776722681870),(613,1482912),(614,103366643761299),(617,174243349298274473371797157549224933711889),(624,12617900199),(629,8633724813569472438288),(630,1876088),(632,623997044361407791257663946920),(639,76473561128674390548431036),(640,2150183021712667094620374800023562),(649,1139536064882999490),(653,316948317316753594907674402878),(660,1139540460714762419),(661,1139544311555645621),(679,103366643802251),(680,125903880405126),(682,129205234262155),(685,16242262243),(686,8412471994167973781638),(690,1135044011536818345),(692,76473265989759366744883368),(697,16174768301),(700,111230362982076263191945324),(701,1080967276810059920),(706,126456455119022),(708,1139547611231699095),(712,1139542659268198544),(713,72846193360509895997669536),(714,132507057488032),(725,8634085101539662078048),(726,7302553858654858209397898622599206),(732,9298280542513910939817),(734,1080992019110232232),(739,15638012054),(740,8892357587952868016288),(741,134706416558269),(743,8670987649669068832938),(759,874060931337305936670510252112),(760,76171477315285565692141742),(761,121510330286227),(762,986403780672282771),(763,71637267540893067799756994),(765,134156727894211),(767,139104933011688),(769,1414228693312036890),(771,1121530463741403286),(773,1135037413930541228),(788,73148867564274225836720272),(793,11142585555746422120462),(794,309521584070648513798452412464),(797,16980582641),(804,136905506963669),(805,1090003066655006832),(815,16979927207),(816,133605831188693),(828,1139531665762648237),(832,1135041812513849533),(838,1135041812513849524),(844,1139534415481405600),(849,127008089825415),(854,1302623),(864,9298280528218313679027),(865,1026942225639678146),(871,87971601694859),(877,129205099282478),(884,1945625415687847998),(892,132501889335342),(893,711647911263723535),(894,14647012050793696149510),(896,927828394320977935),(897,1089997567486255182),(900,198094285153421644000561152017),(901,3481969),(902,3514655),(903,3547451),(904,21270183513565901537836806884918157372),(905,9924645567924050935814),(906,3350797),(907,3481873),(908,3514641),(909,9335079424828491792552),(910,927837191353647150),(912,1906700021514556485133593624100878),(913,3383583),(918,10551947470165694996494),(920,111225898279992691517685777),(921,102266326073402),(923,11745362065),(924,788217906391629963),(927,1909596618668884030),(930,12322934001327489499150),(931,3350827),(932,3383599),(935,3481903),(940,10671571086),(941,3383611),(944,1089970077414260850),(945,1026919682966675591),(946,8929034876926873976946),(947,3350845),(949,3187043),(951,68915929865480813361356946),(952,837768498281513018),(953,16308986022),(954,14942313105852063088706),(955,15052993570294320398402),(956,131953140695152),(957,12802463769505168965646),(960,133055739748507),(961,810742502202261534),(962,3023183),(963,11745468576),(965,3514703),(970,34155733486843123370377230),(971,2842911),(972,129207382007947),(976,9335151508261589835914),(985,1089951383434608754),(988,75264118786709951224545474),(989,8264857502583775559738),(990,810743601982406702),(994,1080944184179867760),(997,3383659),(998,594282553966859995758321844394),(1000,264948790484262715057731133471),(1002,5940563222603443593246),(1009,8265069165717538734161),(1021,15705358563),(1022,1859759),(1024,1458335),(1025,86441110967250403264249873),(1027,21269615559050743809829540848082346001),(1028,136355885244595),(1029,136355885326525),(1032,136903694917843),(1037,1974499),(1038,1139547611231781052),(1040,136905506881717),(1042,1139547611231781084),(1043,878300895263449260),(1046,136904768397462),(1078,810742502202212376),(1079,1053941280395296874),(1094,8633787863964255625246),(1095,139104060407995),(1097,837749804301860922),(1102,927821796849270862),(1105,1121530463741853863),(1110,134705611301043),(1112,11622025295916583190588),(1113,279798327893830694733579763729),(1117,1135006073687965820),(1119,16980074672),(1124,72846193360509896266252482),(1146,85221144477754),(1149,8855491110951476633678),(1213,8264925050529462878257),(1214,599232500292505204447992463560),(1215,309520677302469803284835729470),(1218,136905372664009),(1221,9150621011627119288416),(1224,6420237140058287759494),(1227,9150593986187708997784),(1228,1026940025743884441),(1233,1860057022767808574),(1234,13355929156955920621615),(1235,9298140884736309698590),(1236,316948316947827721182359568416),(1237,316948316947827718983336312864),(1238,2535600816706752625042968336105510),(1245,133605428519114),(1246,138555109933185),(1247,106662426919046),(1251,3547423),(1253,125357010575520),(1254,16308986006),(1256,16711827657),(1257,133603280773290),(1261,1458199),(1262,11745435808),(1263,1458323),(1264,139104530219189),(1265,1121529362753642697),(1267,91277847263391892245962766),(1269,8965991420966902775942),(1270,14027399318),(1272,134704335896755),(1275,8597218685024296616130),(1276,123705729663118),(1280,87971601793177),(1281,1080981022584717456),(1283,2072735),(1285,3481935),(1286,12685058214),(1287,16174620832),(1288,1085491219751575712),(1289,1906744597028558015456429025345550),(1290,1121521666105114818),(1291,1080992019110232231),(1292,136903694696598),(1293,3383643),(1294,16443154598),(1295,2842939),(1296,3416379),(1298,12802616916633994494044),(1299,1134987379708313724),(1300,1008886590141939808),(1301,136904701575369),(1304,1891582220159402046),(1305,9335079445721964413122),(1306,139102986281120),(1307,1482905),(1308,134704335896726),(1309,67705712620638843091812430),(1310,8412728724089973891266),(1311,14765744323),(1313,16980418780),(1314,626465670036407043956284080288),(1317,3547439),(1319,139099966382240),(1320,133053390684326),(1321,3416445),(1323,1121529912374952103),(1324,1040456870933176495),(1326,14315123807345938333762),(1327,16980418748),(1329,139104933011672),(1330,12550815917),(1334,716150965162065966),(1336,842269348257251467),(1339,16174776495),(1341,12765561280205473407007),(1342,3383631),(1343,101251116484464441448595488),(1344,3416411),(1345,9298280537558256320614),(1346,2744607),(1348,136354475286653),(1349,1117015863494451230),(1350,136355549806721),(1351,16979976365),(1354,139104395567264),(1355,927837191353917486),(1356,927840490828922958),(1357,102266259619903),(1358,990912328639307915),(1361,16443154607),(1362,1117005967889727583),(1363,783706608773414958),(1367,8634085096041432768608),(1368,13577366650333239574576),(1369,14020088508102268911676),(1371,232747236229651964539936358414),(1372,316948316837003108563388907534),(1374,12550840490),(1375,2040037),(1377,8634067138824709456076),(1378,9298276039463033012434),(1379,3449203),(1388,102266259095598),(1390,1080994218401956011),(1391,139100771664026),(1393,9150639005139001606187),(1398,108203214805083494590242854),(1399,16980025520),(1400,9298086833846011830353),(1403,1482911),(1407,136905574195431),(1410,16711819465),(1411,3481963),(1412,76473708765686722736128212),(1413,109411771653779054783848495),(1414,3416427),(1415,1121530463741403303),(1421,1026923531391565992),(1425,9187577558973267255464),(1426,8412526040113757872262),(1427,3449191),(1428,12550791341),(1429,1135041812513841332),(1430,1026942225169875094),(1434,1026944424662892738),(1436,8892357587952331268290),(1437,8929151952371149840465),(1439,8412728729038447247554),(1440,103365838463143),(1442,102816485335207),(1443,12617900201),(1444,136903694622889),(1445,10738720915),(1446,5111783788315420822729688700616904),(1447,118761350373583),(1450,136905372786904),(1452,134702725243050),(1456,133603213492374),(1460,8560329705974532456599),(1462,1417376),(1463,102815948423322),(1464,626472622208523650349258932401),(1465,1121520016770539680),(1466,123709823721632),(1469,1026923530787553434),(1470,1026923531391606929),(1471,136901278662824),(1474,842270998262898835),(1475,123705729695894),(1477,41376602678799061265625369024492331040),(1479,1094503914617913483),(1483,120410617782426),(1484,133605831098555),(1488,1532080),(1489,316948316947827721182896439328),(1492,2028466290842674116885172300431366),(1494,1026923530921771158),(1496,1728659),(1497,1310781),(1502,1026923530921762951),(1503,1135041810500378803),(1505,104879037654952797627154464),(1507,134156727894203),(1511,9335174029561080225960),(1515,125356406571176),(1517,11342708881),(1518,1117019163908300858),(1519,8265123242997524987979),(1521,1035925232752582790),(1522,2072736),(1523,264946977058585753522872246294),(1524,139100771729578),(1525,1873567821649920062),(1527,1008905284121591904),(1531,133597307232307),(1532,14497235079),(1534,1094473127419953215),(1536,1008885483583037465),(1537,16174776489),(1538,16710967385),(1539,8486475166888452751554),(1543,225322920576877649162462814222),(1545,16712106209),(1546,136904298954960),(1547,1035926881885814886),(1548,126455783997608),(1549,16980025504),(1551,16308756627),(1553,16174547089),(1554,264948488215770193770485899281),(1555,1094500068474699926),(1556,16309305491),(1557,136904701575337),(1558,136905506963637),(1560,103365905473681),(1562,1121523865061335251),(1566,13355892871),(1567,8377169990560844665221493656510538),(1568,1532064),(1569,123709555343519),(1570,10603716655),(1572,14564352178),(1573,16711983320),(1575,138555110088899),(1577,124806113878154),(1580,9150593983438795636934),(1582,123705729695886),(1584,10737918001),(1590,1540145),(1592,1974417),(1593,417815),(1597,11142630591742628675598),(1600,124524082295753612439453713),(1601,10588710347877613125646),(1606,1080959579356135568),(1607,100948774286038799349047313),(1616,1080977169931051089),(1617,12550774938),(1618,121508585685153),(1619,1135041811104358579),(1620,1121529362955043005),(1621,1080987064529297504),(1625,104576031423286146071412815),(1627,708130115142863273691581767702),(1629,8633923006042299809964),(1631,9335169527061367455961),(1633,5801323787306849228419328769253402),(1638,1080962878159519856),(1639,9298212975316300472413),(1640,136905507012789),(1643,1026919682966642856),(1646,1053910490579599466),(1648,16979853361),(1654,1139544862251368629),(1655,14497136793),(1656,138554572284001),(1659,133606837731506),(1663,1080963428250927248),(1668,8855364976073895190575),(1681,810742502202146832),(1684,1441937),(1686,1384593),(1688,711652313672720417),(1690,133053592060070),(1691,7707939643711617773674649356976188),(1692,810746350761476216),(1693,1417361),(1694,119859452379226),(1695,119858043027546),(1696,2072721),(1697,1139547611231543464),(1702,127007687237782),(1705,133605428519066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1314592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16642ef86b71611 0x103c36f86310c5e 0x114421a80a30502 0x1504040812f0192) (w 0x5c01e817d0c2e 0x2a5c0678109001a 0x4ec044803b0c3e 0x30ac05a40db8046)) (q (w 0x2c404f814701b2 0x36c3f48a4b074e 0x10d405187010502 0x20409780c908a2) (w 0x5c0be803d0a82 0x5240678109001a 0xec30f8a970c2e 0x27e011813b0112))) (q (q (w 0x12bc59a83e7197d 0xec044809f0a8a 0x3400b817d007a 0x4bc59a80808113) (w 0x138c26f806907ba 0xf401d808908b2 0x3400b813b02fa 0x18d430b814880d3)) (q (w 0x4f45528a970502 0x28c1cb8b050c3e 0x13dc09b843506ca 0x1a427484fb09f2) (w 0x5f409d80170212 0x103c011800d0076 0x1ab403680cf007a 0x5e2578026801b)))) (q (q (q (w 0x1032011cc6d0c59 0x2d3435a403b89ae 0xe60438038807b 0x1232034c0f70121) (w 0x3f41cf403b8076 0x2266308ab080db 0x2464a7890706c9 0x25c204fc10f06b9)) (q (w 0x24d2051c6f10dd6 0x2c64b5892506ba 0x124a067c0d31259 0xa019c033005e) (w 0x1bb44b740d38dd6 0x36e00180d98dd6 0x376006812309a1 0x3ce1fc8085108d))) (q (q (w 0xd7207bc79701b9 0x48c1d580850ef6 0x246443f894b1076 0x103c59c843b1252) (w 0x142c274801d001a 0x124c019837c803b 0xa07ec0ff0eb2 0x309441a4103937a)) (q (w 0x245443b891d1226 0x5410c8c0e820f 0xa6413b82cd10de 0x2164600887a8213) (w 0x12d449e410f9a62 0x48c04f412597ce 0x1f46848212813f 0x1ce43678ca115b2))))) (q (q (q (q (w 0x247c44e812b032a 0x49e0068915123a 0x1e9c5298bb31a6d 0x4b60068cf10a6a) (w 0x33a097c00d0005 0x31b431740898112 0x69c3d58ca10e16 0x13a4096853502aa)) (q (w 0x249447d8cf1092e 0x30a096c00d123e 0x28dc54c8041052e 0x63441a88551a76) (w 0x21dc0968189031e 0x149428b83ed07ca 0x31b4558404188f2 0x1c2c0aa81a71942))) (q (q (w 0x66450840c38f56 0x1bac05d412d8242 0x256462589550d2a 0x184409689491296) (w 0xb8430a8ad90342 0x11aa05dc60f001a 0x4b63928a210c06 0x7605d860f0039)) (q (w 0x2ee1ac835b0a2d 0x126c2e88bf7099d 0x286c3ad83ab0432 0x2aa099c00d0f96) (w 0x110429b41378066 0x4ee0068417010e 0x6040c2812b026d 0x40a076c19301da)))) (q (q (q (w 0x64409d4137801a 0x2fbc00c83ab0dde 0x44436801510de 0x2bdc5078a990016) (w 0x65c0e5806901da 0x183c170861515b2 0x2804024400b801a 0xa74618863f02a2)) (q (w 0xd841f283ed0016 0x182c3fd86610a2e 0x65c0e586110c1e 0x211a005c01d09d2) (w 0x344928af1191e 0x1e6c5058c710023 0x25ac22383ab099e 0x18443078ad9180e))) (q (q (w 0x251449289350c2a 0x2ec17084e90016 0xbaa005c00d003a 0x6609180dd143e) (w 0x12630a803f0e39 0x2c00e809310f6 0xfc37c413b801a 0x98430a8ad8827b)) (q (w 0x24f41ae879f138e 0x48c17084e9122a 0x41c38e4141801a 0x24c13b829d051e) (w 0x340498048820f 0x3de07b8260828b 0x3420a2c1450281 0x12419b8a0f1042)))))) (q (q (q (q (q (w 0x4ec09781450312 0x34005801d0126 0x1c7404289e68093 0x9dc14e828f1072) (w 0xcec43d89150126 0x1e7c52581410312 0x24f45ef887b14f6 0x7427480490dde)) (q (w 0x29da024c60f0016 0xfc56c86f902aa 0x3409e40d1801a 0x4f617080d08277) (w 0x342077ca0f01dd 0x7402489270dde 0x26f4068404985c2 0xb8400e8049128a))) (q (q (w 0x12409e894481a3 0x2bc4079413d803a 0xeac3cd8a0b18e2 0x2514274896b0162) (w 0x3ce0068935124a 0x71405b82590b59 0x8ec1848071043e 0x3340dd82ed05d2)) (q (w 0x1d1c3b3876b0f8e 0x29743ba8ba90e2a 0xeb41d284650eee 0x1e9453d80dd0a66) (w 0x28845408b270e2e 0x1c9439387290e46 0x214401836b06d2 0x24c57888470e12)))) (q (q (q (w 0x24944ab890f1172 0x211c0c7800d0246 0x170430b896318e2 0x1a6c09e86dd01e6) (w 0x24d4445812301a2 0x740058049128a 0x2e32084e90c4a 0x1b2200ec00d0e21)) (q (w 0xef2024c2e9056e 0x20342468a7d06ce 0x105400e8ab3088e 0xdf40a6839e803b) (w 0x3400580da819b 0x65c036812681a3 0x2032036c2e100d2 0x152206dcab30266))) (q (q (w 0x124c0908199071e 0x33424940f381fe 0x3ca066c0ff01fa 0x21ba079c0d11896) (w 0x1b24406813316da 0x1ad43328bb301fb 0x187c30b8ad900da 0x65c17084e91856)) (q (w 0x2ec066800d15ee 0x1b6068800b01e6 0x312c0d58b730241 0x1cb2093c0d101e7) (w 0x2b43808123025a 0x341708189034e 0x8640228818825b 0x21dc48e8d370246))))) (q (q (q (q (w 0x199433f80fc808b 0x13a409680450d6a 0xb8430f8ad91856 0x161c32d4045801a) (w 0x105449e40fd8d62 0x23ec1ae812512ca 0x38c07e86650d8a 0x374223848f091a)) (q (w 0x1cb43928a8114a6 0x69c05687010246 0xb8430f8ad90312 0x47432e40ad801a) (w 0x1f443cf854b0e1e 0x3f609183ab06ba 0x11418080ad066d 0x2234442404589d2))) (q (q (w 0x49c30b8044815b 0x11603680d10016 0xf8a08ec1ab0981 0x23ec41a8ca10bde) (w 0x2e2a092c915123e 0x221443d87d5015a 0x13ac42040ad8312 0x271c40688030d8a)) (q (w 0x48c06e879f1436 0x6240d38125015a 0x289406e40ad8126 0x72092c87711f6) (w 0x221443d88831766 0x20345d98048803b 0x3743cf8a1b0e1e 0x2b4092801d0246)))) (q (q (q (w 0x3401f8914803b 0x1560068054815b 0x3de056818901ee 0xc045258c7b0671) (w 0x37400c808f0f3e 0x2b6405680f700aa 0x742ee82110c36 0x24c60384470ca6)) (q (w 0x3435a866505c2 0x765a4833a8033 0xd941f583df0031 0x11409380bb089a) (w 0x312c00584e900da 0x49c49f401981a2 0x2c00c86ef0dda 0x6246158d3e8033))) (q (q (w 0x24b42f085ef0886 0x105406884e90c2e 0x24bc4898127124e 0x5c2022c00b0032) (w 0x1ec404289c713b6 0x69c29b8879106e 0x1560068189032e 0xce43c382450f99)) (q (w 0x15400e8d3d002a 0x13a460389f10ca6 0x249c20a86ed0126 0x19fc00c892f1226) (w 0xf7c1f5800b0d6a 0x2ec022844d0a2e 0x6609382e101a2 0x4ba022c00d187d))))))) (q (q (q (q (q (q (w 0x25c407989770de2 0x21a202ac0190016 0x1ce442380ed0322 0x1a8c513812b032a) (w 0x21a2034c18900d2 0x27c0c6836719de 0x1e9422180691116 0x10544b583ab008a)) (q (w 0x13a402a89450c2e 0x24940058971126a 0x28c4bb40458032 0x1dc4ee814e80d3) (w 0x6240c6897710d2 0x1e945f584430d2a 0x222c06e8a1b1502 0x301c6788447019a))) (q (q (w 0x258c02a80bb128a 0x24d404984e9008a 0x64492800b12e2 0x34c491400b801a) (w 0x34c4aa4019801a 0x2c2578295001a 0x1562d5893e808b 0x1b649f80db1279)) (q (w 0x1b204fccb31105 0x1b607789151766 0x2b643c389dd17dd 0xb840cb8af700da) (w 0x154585406d801a 0xb8430f861115b2 0x330a051c00d127a 0xc0419b8189034e)))) (q (q (q (w 0x203405187fb0092 0x286c4e3870f160e 0x48c53d879f0f36 0x24c274806d10f6) (w 0x12648a893d0756 0x502036c19701dd 0x31c4036887b021e 0x1bb4544893f096e)) (q (w 0xa024c9270092 0x2c02280490dde 0x65c09c406d801a 0xcd408380408147) (w 0x1e9c387846f0602 0x21dc0c685350f62 0x1bbc24b84e910aa 0xfc56c4041801a))) (q (q (w 0x3417080ad8c2a 0x33340aa8b468177 0x2ac2066c1f50ef2 0x2d1c19a886f04ee) (w 0x3440aa89ca81a3 0x105429887ab0e16 0x1ff40fa8c2d019a 0x2b6400686ef09d2)) (q (w 0x28c02080bb000a 0x11e428b8361092e 0x12dc17080490dde 0x294c0444041801a) (w 0x14c43d587a70e16 0x65c09d892f082a 0x3449686ef09d2 0x2b600680ac8113))))) (q (q (q (q (w 0x24bc06780c31765 0x14d43d38a53015a 0x24b40448879031a 0x12dc020891310ae) (w 0x13a402486ef00da 0x2c022849705c2 0x25ec2694041801a 0x24c0c481a71072)) (q (w 0x20e408784d28093 0x2db413b8bef1a5a 0x186c02484cb0676 0x24ec049860f127e) (w 0x183c49f404990f6 0x245405180490dda 0x185c09b84b7124e 0x11600580450082))) (q (q (w 0x3437782e100a5 0x3400286da8093 0x1040248044800b 0x249c130887a8083) (w 0x256414a800a808b 0x3408180498082 0x286c08c80b080db 0x14c403e87a50306)) (q (w 0x4ec4b884150f2a 0x25ac1d584e9032e 0x1f60068925126a 0x222c53d818d1785) (w 0x25ac1d584e900fa 0x1f60068925126a 0x2b640c88a7f0021 0x31c430a8af1108e)))) (q (q (q (w 0xb84274807d19e2 0x249449a896b0756 0x12dc4348497001a 0x3430d80768023) (w 0x1dc3078cf080ef 0x25140368011128a 0x2e00580410092 0x4600680dd013d)) (q (w 0xf42020c9e117dd 0x3f443d40498202 0x1b649e8927122a 0x2a2c49180fd19b9) (w 0x1b437989330de6 0x2554378800280ef 0x14342848a330122 0x2a34001407d801a))) (q (q (w 0x248c378891e8113 0xc940cb85948123 0x1b403b803e813f 0x189430a8ad9013e) (w 0x144417086bb09d2 0x3400583250daa 0x3400585110112 0x2454379892280db)) (q (w 0x2fbc3798306813f 0x2b8c379893c815b 0x341708ad90432 0x24cc37989268163) (w 0x30e149863e8177 0x198c4fb838f015e 0x32a066c611091a 0x3404980110246)))))) (q (q (q (q (q (w 0x23c06684470176 0x3a407180ff1516 0x206c30a8c0315b2 0x144c0018a8d013e) (w 0x1b3440586830a22 0xb84274806d0ada 0x2a32008c00d0016 0x44001860f0a22)) (q (w 0x2c531800d0016 0x1b630080c28023 0x18443fd8c030081 0xe6c03683250a22) (w 0x145449c83650d86 0x2c00884790a22 0x1f6256807c8083 0x1f405dca8d025d))) (q (q (w 0x10600580110082 0x8a03ec60f00f9 0x19943ee86d50bbe 0x262c34a84391346) (w 0x24fc19286171276 0x1f44a1860f151a 0x4424b80930082 0x222011c00d0016)) (q (w 0x18fa020c00d0a4a 0x23c36686830212 0x28c5458077031a 0x4bc379809f10ce) (w 0x131c4cb839b00da 0x4423c86bb09d2 0x2b6431280230a4a 0x34170800b0c2a)))) (q (q (q (w 0xc9452f85151332 0x149404480110016 0x102036c00d0046 0x8e03680230c1e) (w 0x297a020c58905b1 0x8c2598513064a 0x145a005c00b0022 0xd541ab8c4f002e)) (q (w 0x19ec2888c588023 0xd1c1ab865b0022 0x2c1a683530696 0x23b4375801e8017) (w 0x46006800b11de 0x1854011c6110be1 0x1a606c806880db 0x16dc08d401f803e))) (q (q (w 0x88405740778d6e 0x55465282fd055e 0x105c403407d829a 0x30e2a784488113) (w 0x2d82044c00d0111 0x6fa065c1f10202 0x274c14d80670262 0x146c05180de819b)) (q (w 0x2f743308ac5088e 0x23b437586110ff6 0x13a446e88e711de 0x8e30a80230016) (w 0x12bc0d58b390a91 0x33e377803e8147 0x23bc56c80a311c2 0x2492068c00d11c6))))) (q (q (q (q (w 0x46a069c9150dde 0x1984068830f1806 0x185401186110ff6 0x1f419c40238016) (w 0x8c03688de80fb 0x33c462406d8016 0x19840518615124e 0x24d403686110ff6)) (q (w 0x8e00680231252 0x12bc6258a2b0241 0x4c40df82f880db 0x28e2a780c313d6) (w 0x332061c0551289 0x3400f40cb8196 0x63c044401f8046 0x187c01f801a8113))) (q (q (w 0x23bc47488e10dda 0xc3c06540cd801a 0x2c00f806d019a 0x20341a7406d8046) (w 0x274422384cf1436 0x3427484af0242 0x2d1c0aa89dc8197 0xfc56c81f50ee2)) (q (w 0x1bb406588e1185a 0x23bc47483ab0bc2 0x1fec47188dd11ce 0x1d8c05140cb801a) (w 0xc3c0d583390c46 0x32c10684af1896 0x1fec00f800b0046 0x1d8c03e40cd80da)))) (q (q (q (w 0x1f618780a3168e 0xc3c03e82b30b09 0x834066851706c2 0x1984011800b0196) (w 0x28e00f806d0ff6 0x237c106892900f9 0x1fec00f800b0146 0x8c036862300da)) (q (w 0x802011c61b003f 0x301a036c47308fe 0xd0203ec47308f2 0x80422e80a3861e) (w 0x185c159806d06de 0x4600f80110046 0x4600884af01e5 0x8e6788cab1289))) (q (q (w 0x23bc47086ef00a5 0xacc0514053801a 0x2c008807b00a6 0xa4c38d4011803e) (w 0x188c29583350532 0x441888a5f0ff6 0x14e14580ae803f 0xa6c4e980490435)) (q (w 0x15b44058a330752 0x274a024cc29178e 0x2382033c29b00ce 0x23b400186f30a22) (w 0x1b6008800b001a 0x1fec2c781690921 0x7a024c0490752 0x12454686110c2a)))))))) (q (q (q (q (q (q (q (w 0x297c1598be90f42 0xc008831100ce 0x232001c00d00da 0x2fa4115860f0c2e) (w 0x4403680030566 0x8046248a628007 0x1fea00fc67b0566 0x181c30f85890c36)) (q (w 0x238437a803f15b2 0x18ec35a88e90752 0xc33d801f11c6 0xe006800b0022) (w 0xd341a58b9911b5 0x25f2001c00b0006 0x2e0018c0700fa 0x14e2008c00d02e1))) (q (q (w 0x3429a401f801a 0x1b6006816e8093 0xfe203dc00d0a6d 0x3455c407d801a) (w 0x28e0068ab6811b 0x1ba2065c00d1745 0x3451840cd801a 0x346006873e819f)) (q (w 0x872000c00d0001 0x344d540d9801a 0x376006897e81b7 0x284a074c00d1351) (w 0x3456c40ed801a 0x10e006804281df 0x45201fc00d007d 0x3439040f3801a)))) (q (q (q (w 0x3f600686f881ef 0x32da010c00d0041 0x18ec4ba400d801a 0x40e37a86ef12da) (w 0x26145aa8b3f0015 0x24244a884af182a 0x72c26587608017 0x1aca083c1ab141e)) (q (w 0xd342fd41098b96 0x46e1568d38822b 0x12bc62580271191 0xa03fc10700fe) (w 0x41c03f861309fa 0xcdc31c810880ff 0x1fc320853d0676 0x26140138b3e820f))) (q (q (w 0x2b0a013c1071896 0x150c1af8637186a 0x183c3098c4b1192 0x9e01384af147e) (w 0x2c3417386bd1349 0x8641d3874b1442 0x32a42a141078a9a 0x48651c86b48213)) (q (w 0x1182092c4af1431 0x9c24380d71022 0x9e092807f0c82 0x12344c28b5506f9) (w 0x184c01384af17f2 0x2d5430a8076804f 0x42013c027095e 0x774051407f810a))))) (q (q (q (q (w 0xeac10c80ec824f 0x4b62578b5481db 0x10bc59c88110f71 0x12bc4c2890912a2) (w 0x184c005412d825a 0x1434254400b825a 0x3e40bf85f313c6 0x10c43d98c150102)) (q (w 0xcc0058951012a 0x10140844033895e 0x1adc2de820b066a 0x1a3427d8c148103) (w 0x2041ad842913c6 0x188425786b5018a 0xce30e800b0066 0x28f46098475169d))) (q (q (w 0x206257890912a2 0x24244a88a330079 0xdc401d89e2807b 0x2042578c15007a) (w 0xce00580330c3a 0xa0401dc61f0001 0x34d431988d2807b 0x1b9419a861f0412)) (q (w 0x256071807e8103 0x3202096ca1d0d69 0x20435987490b32 0x2cc01e8cff018a) (w 0x7444b686e50dba 0x210c0d884ca8103 0x187c469808f0102 0x221c01989210016)))) (q (q (q (w 0xcec12587608103 0x2ce0d88bdb066e 0x18a4098c31103b5 0x25416c41338662) (w 0xe843f481dd138e 0x1ada04ac08f0e62 0x62c04a8599095e 0x2cc4218b3b007a)) (q (w 0x219430f88d30102 0x25b437286dd0986 0xcc49088870016 0xc440b685bc807b) (w 0x1adc0848681160a 0x9bc09640818d6a 0x2c04083350eca 0x12bc35a84751762))) (q (q (w 0x210c59d80948103 0xcd40c481b104ee 0x25b437286dd066e 0x166449088870016) (w 0x1adc4fb808111a6 0xf425789090066 0x103c07988428273 0x4e416781090166)) (q (w 0x27dc04088d3011e 0x242435b86b50b32 0x2c4b686e50dba 0x257c0198921110e) (w 0xdf2019c03d095e 0x304c23a8a3d187a 0x124c484895113da 0x12bc01980ff091e)))))) (q (q (q (q (q (w 0xf601984af1886 0x2e1c4fc806102ad 0xf401989090342 0x29640ca81328103) (w 0x1ecc0d083370676 0x254404080fb01ea 0x4bc01e80330016 0x2a3c3b0400b8dba)) (q (w 0xb5420d82cb0067 0xfc00082d90762 0x1b9400589410dba 0x1b7401f803a807b) (w 0xee372800b1282 0x1b7401f8aa30001 0x20600589410dca 0x1acc0408033075d))) (q (q (w 0x401d84b30b7a 0x2c4a086dd007e 0x1d82019c6250dca 0x454788bf02da) (w 0x2c4a086dd007e 0x18844fb403b8dca 0x3e43b2803b1656 0x1b7401f80011212)) (q (w 0x1ad4372800b1282 0x79c01e403b8d6e 0x1b7401f800105b2 0xf6372800b1282) (w 0xfc000861f0075 0x1b9400589410dba 0x138201dc6b5007a 0xec096803d859e)))) (q (q (q (w 0x250436e803f0002 0x1ad431286e50016 0x2061878b468077 0x401d803302da) (w 0x2c4a086dd007e 0x1b7409740338dca 0x18544b640338066 0x1b7401f80010066)) (q (w 0x2e00589410dca 0x42019c5c70b79 0x2bfa01dc0831906 0x116c06040b3943a) (w 0x3e635b812e8183 0x11f4164810d01c1 0xbec02e815f02ba 0x17609a800f05fa))) (q (q (w 0x40e379810312e5 0x6f2084c2b11709 0xb6416a81ed0562 0x4e63c2807c8267) (w 0x4ee2068619053d 0x1c2c01b413d8a7e 0x125c2cc80490f56 0xf1a024c6b50d66)) (q (w 0x994000414187be 0x526274835c828b 0x53603e8a851005 0x33e3268ac7019d) (w 0x19e20a7c6ed1249 0xac19a41518632 0x7641858b29168e 0x2261d580888057))))) (q (q (q (q (w 0x7a0abc42300f5 0x1bc546401f882a 0x2cfc028406f80d2 0x2140a6405186ca) (w 0x14442608068829b 0x56e2a3894f120e 0x5320b0c1db0675 0x259448f8ca10756)) (q (w 0x2ca45d641699082 0x13320b5c1e7129e 0x5ac16c416f9682 0x84188806882d7) (w 0x1dbc13a40218c3e 0x253c483817180c2 0x9d20b9c2fd05f2 0x5cc04c802f0ec6))) (q (q (w 0x8417c82ab05a2 0x5ac4a789070212 0x13c3fd8b988043 0x8a4115877303de) (w 0x9ac0fc82d2809f 0x3332010c02104e2 0x79c587816f059e 0x241c04c87c505a6)) (q (w 0x5be0108b2902d6 0x1dbc5a382ef04e9 0xbc16982ab1636 0x2ca40b78009006a) (w 0x260b5894f120e 0xc3c114800f02e5 0x5ae16982ab0012 0x2ca45878b591999)))) (q (q (q (w 0x24114816b03ce 0x292c06640098042 0x24bc09188e88043 0x5860b08336819b) (w 0x18ba005c6970015 0x7ac5b441398272 0x335c0ff8c2b0416 0x20c051416b848a)) (q (w 0x29c03082fc82df 0x2ca4186824516fa 0xbc15580af00f2 0x18456f4173957e) (w 0x22fc5be8991014e 0x29c2b28ba0814f 0xacc0178173157e 0x1b02040c1730102))) (q (q (w 0xecc2de835b0736 0x202053c2ab0566 0x3fc040409d813a 0x244431d890682e7) (w 0x28a401f86ef0dea 0xac40e08aa7002e 0xbbc1358334802f 0x9d4594805282f7)) (q (w 0xb44155801702f6 0x5e0b982b10aa2 0x5a029caaf1275 0xdc44540178202) (w 0x5ce4418877110a 0x5ee3b781f904e9 0x2dea0a8c50d02a1 0x47c5df417d826a))))))) (q (q (q (q (q (q (w 0xac40bd411f994e 0x2afc00982d10556 0x20607f8081002e 0x6a0bdc47508c1) (w 0x43708bbf06f6 0x5ac09a8ade82ff 0x2afc00b82ab117e 0x304a0b5c2b30ab6)) (q (w 0x5fe050801b02fe 0x5ae30b808102d6 0x5ac31183110aa9 0x28400b808102fe) (w 0x9d410580a68103 0xacc1d9809d0c3e 0x8a405082d10556 0x30ac311409d802e))) (q (q (w 0x285428a805c82d7 0x4d405a816b00bb 0x5c55f80130aaa 0x2d6050808104ae) (w 0x97c325804912c5 0x1ad424b80cb0016 0x24ec005840882d7 0x8c622816b10f6)) (q (w 0x82c66b8b7a82d7 0xaac15983b3157e 0x9520bfc017026a 0x32c48a41818446) (w 0x2bc2d9816b0e06 0xfb41f5817f0302 0x329c35a8497142a 0x5c00980e309d2)))) (q (q (q (w 0x20407f8c45157e 0x8c15583b30346 0x20615980b50142 0x1ad4086847d01c1) (w 0xac408f815f02ba 0x82c19a40cb8556 0x2d415583b301c3 0x1d4065410d8566)) (q (w 0x20408680af026a 0x2d455f80170556 0x185c07080a680eb 0xacc05a83b300ea) (w 0x305203ac0a10556 0x28419a8b7d00ca 0x2efc1af8ca7157e 0x19603a84af0d6a))) (q (q (w 0x8b456e83e71829 0x1d403286d90142 0x27442fb4081802e 0xbf40a3817b095e) (w 0x1b5c36c86850102 0x5c00982b10566 0x14440328075157e 0x196187807500ca)) (q (w 0xcd4105861d014d 0x28415983b3061e 0x5f2032c2ab00ca 0x1d645f8abf19ae) (w 0x1d4105805d0d6d 0xc4445f8abf0026 0x5e00b82ab00ca 0x7fc20d405d85b2))))) (q (q (q (q (w 0xacc05785b905b2 0x2032c0170556 0x26203ac01b01be 0x79c5eb40818202) (w 0x414528402b8056 0x43c0b740998406 0x2860b1883912f6 0x238441c805f1279)) (q (w 0x2be38080a280bf 0x2b8c05886f311c1 0x27c31d80d2816b 0x32e0d88736813f) (w 0x58430981a10035 0x24c45e86e1025e 0x34e05e88c3140e 0x18419b82f11125))) (q (q (w 0xffc04981770062 0x50c159804680c3 0x27e448a88e10f76 0x11e04982d500c2) (w 0xcec098812b1125 0x11c07d8175066e 0x1b84097809307fe 0xcdc1888160808f)) (q (w 0x23841588a3a80c3 0x61c5c382d50062 0xfc049804701fe 0x11e05e80d30dc2) (w 0x4cc02340d38c42 0x24c06988dd11e6 0x237402380bd14e2 0x31a070c09301a6)))) (q (q (q (w 0x23cc13a87390662 0x24c46e8229027e 0x3ec07a889d14da 0x2f4023825701c2) (w 0xb4417f40c781a6 0x227409f8229018e 0x237407080fb01ea 0x24c05e804701a6)) (q (w 0x2ca45a28a98808f 0x11c19788c303ce 0x4bc25780f8817b 0x1b8400d87bd040e) (w 0x11c0b180df065e 0xbe41868621018f 0xb4405e8be9157a 0xc3418880c6817b))) (q (q (w 0x26b407540c78616 0x22ec60b820910de 0x79c0b2804f0816 0xc2c063800903de) (w 0xc0418882f3061a 0x774023816301be 0xd02027c0bd05a2 0xcd413488c10796)) (q (w 0xcbc16880bd009e 0x5c097404f808e 0x13c16940bd8dc2 0x24c399404f817a) (w 0x11c0b1804f1536 0x2ca40f38b1a809f 0x246405ec2d905aa 0x4ba063c04f0c42)))))) (q (q (q (q (q (w 0x2c1422240d38dc2 0x223c018813b07ca 0x2df41278be30722 0xd4430e8ca30406) (w 0xb644658075117e 0xc409e40e185aa 0x13c45f18391111e 0x73c030861d16de)) (q (w 0x1e405c8cd700f2 0xd4403240eb839e 0xaac07081b101d6 0x18416c82d517fa) (w 0x31c46188cb01a6 0x58c02780df065e 0x1ccc54d404f808e 0x24c0238163009e))) (q (q (w 0x13e193812e808f 0x79c587803d1531 0x16f2063c1f5025e 0xb2c359839b0c3e) (w 0x2afc145876f025a 0x4bc16980d511e6 0x12d46a9891281a7 0x55443b89151942)) (q (w 0x69c0cb814b0356 0x16240c488dd124a 0xcd469a861b0ff6 0x31c069833b0c3e) (w 0x188402780e3025e 0x31e07f887a809f 0x38c000893f0142 0x3e40858d2d095e)))) (q (q (q (w 0x2f8c60c833b040e 0x401f812f0c3a 0x286168803503ba 0x24fc4bd80a310f5) (w 0xcec1258b248147 0x92c08d40d397b6 0x2f6c19b833b1a6a 0x10aa06fc2d30d36)) (q (w 0x38647083010936 0x3ae09781a701bd 0x724423803b1115 0x86401d80c681eb) (w 0x20e449f897b127a 0x62430c81ab11c2 0x28407580e3007e 0x30c458403b8002))) (q (q (w 0xa8401f80e1128a 0x12bc30c830105a6 0x82c35985ff0cca 0xcec646801d1a6a) (w 0x284075803b066e 0x34e201dc001025e 0x49409740a18496 0x3860d58be48187)) (q (w 0x3ae19d82031919 0x3aa061c03b0185 0x3ee01d82d9032e 0xec07d819f0135) (w 0x2f6c16380a08137 0x69c34d83370676 0x4bc01d82d50143 0x33fc06082b881f7))))) (q (q (q (q (w 0x309c00583351276 0x24f425580d10602 0xff408c89270c32 0x1d443a7870d00da) (w 0x25ec0c4808304ca 0x21ec07d80eb1072 0x30c470893f0136 0xb6416a81dd0542)) (q (w 0xfc0978abf0076 0x6ac48a403b8002 0x13c000803b007e 0x12bc00e406d808e) (w 0x24540368c8d0107 0x13c000803f0076 0x21da036c12f008e 0x304a04dc1a1015e))) (q (q (w 0x92c54c80af859e 0x6c419b833b17b6 0xfc01d891500da 0x11c097804f0002) (w 0x306c06983368077 0x1bb448a89250362 0x13e55f891f0dea 0x6c419d861d0225)) (q (w 0x3504011406d8196 0xb5401a804f00da 0xc1a027c03b05a6 0x12c036cccd0de2) (w 0x1a40d88bdb1836 0xa4419a404b951a 0x28402740c18646 0x26a027c03b0096)))) (q (q (q (w 0x26e0c489151a12 0x29442ff820b01e1 0x8a050c1d10cbe 0x28401d80c38356) (w 0x3460a7891e8197 0x34e4838a3d02b5 0x1bb44888a3d0239 0x7425c80d101a6)) (q (w 0xec05080230196 0x38403440a183a6 0x28601d80a1151a 0xec048861900dd) (w 0xc8c082833480df 0x30c2c88ccd068a 0x247c310861d191a 0x1bc050804f0076))) (q (q (w 0x18746a183448187 0x38448a40cb8b22 0x1bc050804f0196 0x30e01d80c30dea) (w 0x2a3c54c868719d9 0x30c30d86210197 0x285a037c06f0142 0x208466882d30736)) (q (w 0x6ac64640c3855a 0x1bc01180d10c42 0xee01d804f0142 0x22ea027ca0d066d) (w 0x34e2037c3070dd6 0x286027833b0526 0x2b2068c6130075 0x18ec5078a951836))))))))) (q (q (q (q (q (q (q (q (w 0x2a5460d8a98815b 0x34401d81ab141e 0xf4c1498a9881a7 0x6ac50783370676) (w 0xec06989250032 0x27c01f40d381a2 0x406880d3122a 0xec30a803b008e)) (q (w 0x132c0d3857a8077 0x185c089409f863a 0x34657782ab087a 0x1bd40978b470195) (w 0x2430d8621122a 0x33a004c03b0622 0x2504150866500a6 0x44c49d80250016))) (q (q (w 0x245430e86190116 0xec188803f066a 0x9602380090002 0xc444781530275) (w 0xe440f9824f1946 0x5c16c83510406 0x2454065c61d0226 0xc4419a8a5f11f2)) (q (w 0x241c06540cf8076 0xcd406786f5123e 0x297c0048025151a 0x29a004c03b0622) (w 0xcd42c2808b0aca 0x102c19580f8804b 0x19416a82d3040e 0x1fec012830d17de)))) (q (q (q (w 0x4dc55f861d087a 0x8c000803f0c32 0x11c000803f122a 0x9601d80090046) (w 0x194015c02b05a5 0x4dc55f80251652 0xaa004c03b0012 0x2afc59480bd002e)) (q (w 0x4bc3108090804b 0x2dc2015c03b004a 0x187445f808b0c32 0x1a402583110b22) (w 0xac01d812f0122 0x2462c68a168117 0x10b202ec05d05a5 0x2cb205ec41b0b16))) (q (q (w 0x93c65186d90f02 0xc441a888bf02a2 0x2455f8017017a 0x32e01d808b00ba) (w 0x10f465d83110815 0x38c04d86190c3a 0x14940658a6505aa 0x6c4023802b0002)) (q (w 0x1740ee800900c2 0x295a015c03b0116 0xac1598a65095e 0xec004808b00ba) (w 0x19419682d48013 0x17452b8abf0c76 0xae01d80090ae6 0xc2c3078a770879))))) (q (q (q (q (w 0x2ef401583fb164a 0xec55f805d0ae6 0x183c004402b8012 0xac3098018808f) (w 0x6600481110012 0x300c52f8b1b1975 0x15cc02380190622 0x62015c0090076)) (q (w 0xec015828f117e 0x136400140098012 0xc6430086d90536 0x91c1e540199732) (w 0x314c5cc402b8212 0x3c08480d70056 0xcbc006402b939a 0xee37a8156801b))) (q (q (w 0x12aa00fc6f5003d 0x67401440478126 0x22e54e80c88053 0x3da04dc06101bd) (w 0x2d5403b40c9865e 0x32e04980ec80ef 0x18a067c1b70a01 0x24c2694063827e)) (q (w 0x21c20c80f281a7 0x37e078813681af 0x269408985df0a51 0x278458689730a9a) (w 0xa6413183070e96 0x37c13b83310526 0x1b8400483f1047a 0x2c446a8961015a)))) (q (q (q (w 0x1fec4b4812f11da 0x184409b86150c1e 0x4dc09780ad034e 0x8943fd8018815b) (w 0xc4400483f1005a 0xb6307843c8033 0xc446018019060e 0x4dc3088615015a)) (q (w 0x177c2b440198176 0x1d2c2a68b0d134a 0x24f44f082631282 0xb8430787fb016a) (w 0xc7c0e886111276 0xa7441c808704ee 0x4004813715de 0x1b8400c86f30c2a))) (q (q (w 0x2382056c0bb025e 0x1bcc30a80ad005a 0xb605d8019025e 0x1bcc016805717dd) (w 0x2ec09b8019025e 0x6605d813704a2 0x6ac00c402d89fa 0xfc4307805080af)) (q (w 0xd7c5ba85450012 0x4bc03480570b26 0x644868955005a 0x24444ac85c880a3) (w 0x2c630a80ee815b 0xb403481ab0159 0x6409780510dd6 0x2114378884080a3)))))) (q (q (q (q (q (w 0x10cc2388166815b 0x1a6451f8a430b26 0x3ac40482d2816b 0xf9c52289dd0da6) (w 0x12c21f8a0300da 0x151460d8b75016a 0x241f88699146a 0x640288a3f025e)) (q (w 0xb600c81ab005a 0x14642386eb1089 0xb5416980e3024d 0x15c611804a816b) (w 0x14460d8d228097 0x12c00480fd010e 0x205dc057141e 0x2a5402880870c2a))) (q (q (w 0x1b8402b80090176 0x293c03640518096 0x21c60d800113ba 0x12c02880ad00d2) (w 0x4bc02b80090dc2 0x14602b8c228097 0x522036c0570395 0x103c3a585471502)) (q (w 0x1ba056c0cb074e 0x2409780ad19c2 0x2fc00a80fd0096 0x15c507802d0032) (w 0x16c0ac404b80da 0xbc03780ab064a 0x2d2c62e8b87025e 0x46409187830052)))) (q (q (q (w 0x1dc4307886f0096 0x95c028800907e2 0x6405f801501fa 0x1b402b8a0f005a) (w 0x1a200ac0571882 0x15c00a812f17ca 0x660e88099002b 0x52014c4a10029)) (q (w 0xa400c402d96fe 0xcec60d802d0033 0x12e1c98090805f 0x21c37d81a11071) (w 0x2454780c10002 0x5b40f3804080a3 0x186c30f802d0ff6 0xa020c015151e))) (q (q (w 0x16242e98825035e 0x298c2ff839b0c46 0x241f882d914a2 0xa400a869b09da) (w 0x9dc14481448007 0x2fc01140298dc2 0x2db4101802f005a 0xbe00a80610676)) (q (w 0x543438b0f0b21 0x16e0d5802e80af 0xf54026871300e1 0x1c643c580b700fa) (w 0x1d44026c0e701ca 0x7d401480010146 0x9dc101802d046e 0x216443d8335010a))))) (q (q (q (q (w 0x65c19288390fc6 0x22846a08057034a 0x1bd402d802311ee 0x774370800907e2) (w 0xf3a02dc02f0312 0xa40008751009a 0x80c016823703ea 0x15c192833504ee)) (q (w 0x24fc0118417010a 0x6ac43188851082 0x22bc0d28197034e 0xbc0c4805b120a) (w 0x6370800903ba 0x294419a80b91039 0x73c1918a8f0182 0xa600a805d03aa))) (q (q (w 0xb433d81150005 0x5402e802914a2 0x4011809f0007 0x74430f8bce8053) (w 0xa4017c041002a 0x54000805d0046 0x40d580828003 0x2db40164023802a)) (q (w 0x40d580bf0046 0x92c057802c8003 0x20c00a83370676 0xa8c37e4023802a) (w 0x16410f80cf0e86 0xc0417582e9036e 0xa0c2b185e1066a 0x1cc43158277050a)))) (q (q (q (w 0x1ca41b58a210e16 0x22cc19f87090e4a 0x35c04284191006 0x6ac01140298012) (w 0xcd4185802c8047 0x2a3c1a2404180f2 0x41400c8bcf005a 0xb8c2bc404d802a)) (q (w 0x13fc02287290e16 0x16442d88189033e 0x1a1c2088c1b063e 0x13400a869b09da) (w 0x23e449f800901e2 0xbc077803f11c2 0x2852022c0230002 0x166435b86d90a06))) (q (q (w 0x14406583a1124e 0x24f40ee83370fc6 0xc19180c1049e 0x24c022802d0c2e) (w 0xfc49f88f911c2 0x64026802f01de 0x1a6c276800907e2 0x9dc0118001002a)) (q (w 0x1e046a6400381e2 0x2b7c016824f111e 0x2fa400b831113a6 0x13b413780d119ae) (w 0x3c402e82030d36 0x50200bc003002a 0x188c1f9855509b6 0x274c127888f002e))))))) (q (q (q (q (q (q (w 0x34466b802d15be 0x174188820304de 0x241f880f10006 0xe00a869b09da) (w 0xe4432b82d10929 0x7540e7840b1832 0x5e00a88a30006 0x1a6c60c811b0835)) (q (w 0x20e200cc003002a 0x23840d3897b01a6 0x307c43d802b0312 0x7a4205833b1452) (w 0x5c00c81d10406 0x24ec49f80150012 0x8c001801b007e 0x17642fa40178002))) (q (q (w 0x2ec409482d50ff6 0x7a42058a29056a 0x8c00a800303a2 0x29c4f884948033) (w 0x6460c839105a2 0x544518017124e 0x8c001801b007e 0x20416c40178002)) (q (w 0xfc47c801705a6 0xc01180010036 0x660d3809a802f 0x185c49e80391072) (w 0x54004805d11c2 0x6c01f8945127e 0x5c00180230002 0x10b402584948057)))) (q (q (q (w 0x2ec400182d1056a 0x7c451489df002a 0x6c01f80170056 0x5e00180230002) (w 0x2c8c096402b8c36 0xc199816d0596 0x17416980170c3e 0x8d419a402f802a)) (q (w 0xc40158763008b 0x30c02e869b09da 0x5400b861f005e 0x5402e80448057) (w 0x11614488268063 0xc40bc81a70151 0x186c4df80450676 0x35401780c30056))) (q (q (w 0x241f882d305b2 0xae00b861f002a 0x5406181f50059 0x5c30f802b03ce) (w 0x102c01e88a2805f 0xac00b861f005e 0x228a00bc0150006 0xb5416c82bf13e2)) (q (w 0x5400483f101fe 0x173a015c017000e 0x2d40358a15115a 0x1acc35b83c31376) (w 0x2540698599124e 0x13b430d801b12f6 0xc00080150d36 0x1f8c49d80170026))))) (q (q (q (q (w 0x20e404283f1127e 0xbe04980090046 0x23407180331059 0x54199800b03a2) (w 0x249a018c0030002 0xa408c81230626 0x24c00189450b32 0xa60118001127e)) (q (w 0x249c5ef81230299 0x5c2019c09307e2 0xdfc15f8b9705a2 0x2854019845900d6) (w 0xe446380290d6e 0x30c01787fb127a 0x21ec04280930062 0x20e4470893b0fc6))) (q (q (w 0x1a6c276893f128a 0x1c0018023002a 0xfc400b800f0026 0xd92014c02b0012) (w 0x19244e8808b0a0a 0x5434d84ed08b2 0x4e3fd80170026 0x2ac406c80430fd1)) (q (w 0xc7442f833504ee 0xc44b185e1146e 0x328400a80130666 0x24c001802907e2) (w 0xc2017c009010a 0x24c017895b0026 0x6c30d8009010a 0xc0008029007e)))) (q (q (q (w 0x48415f402f8046 0x1fc00f80e3092e 0x1e3453e89c70f4a 0xce00a800907e2) (w 0xb5415f89f10c0d 0x1c00a800907e2 0xdc49a4039802e 0x333c35b83ab0b32)) (q (w 0x1e9400f803b092e 0x4439487230e16 0xcc3a2803901c6 0x1c00a802f000a) (w 0xfc00d802b002e 0x8c00180010052 0x4600480850126 0x24bc066800502d1))) (q (q (w 0xa4015800107e2 0x7e00880090126 0xc4017c0050025 0x214008895d003e) (w 0x401480090056 0x301406d40118126 0x2a00fc01501ba 0x328441f801f0026)) (q (w 0x4014800907e2 0x20f400188471082 0xa401f801b0c36 0x4e01180030002) (w 0x20dc25a80e30071 0x328400888470026 0xfc00d800907e2 0x8c00180010052)))))) (q (q (q (q (q (w 0x15d41de40118126 0x1c2c00281731106 0x3a43d287ab14fa 0xfc44d3887900f6) (w 0x4e00180010012 0x2204000802f0015 0x13a43cc8882805f 0x4c01780e9003e)) (q (w 0x4444288811116 0x5c00180010126 0xfc40148ca10056 0x1447340118012) (w 0x446f84ef0112 0x21c4004800311de 0x1f742cc8036800b 0x1d1424b8a7d0d6e))) (q (q (w 0x4e00a8009098a 0x132427488f509c9 0x12405287a6803f 0x4c1d1801f00f6) (w 0x1430d88e70bc2 0x23bc4188871010a 0x328400d801111d2 0x241f88029007e)) (q (w 0xc0118001002a 0x160158017000e 0x1c0420582390145 0xfc400d80c5007e) (w 0xc01180010012 0x1402e88a303ba 0x2d140164011802a 0x1740088b2903ce)))) (q (q (q (w 0x102008c015000a 0x2740f382f70662 0x1740018a710452 0x5c09f801500c2) (w 0x102c5c786228027 0x4409f8013018a 0xfc4002805d1146 0x5c00180150012)) (q (w 0x141468d28800b 0x4e00c80148023 0x440098d2d03e5 0x1600b8007000a) (w 0x46003826f17c5 0x7401584b7021d 0x4404d804f005a 0x18419b833b0496))) (q (q (w 0x8c00a80050312 0x185c08b4005802e 0x24fc4a2801312f6 0x241f8801b007e) (w 0x1400180230002 0x1430f801500ba 0x6c01f80728023 0xc002801103de)) (q (w 0x13b42ae80230002 0x3c00380150d36 0x1400881eb002e 0x38c05e82d4800f) (w 0x6240ee8009079e 0xc0f7801b00c2 0x4c403382770046 0x1400881eb0082))))) (q (q (q (q (w 0x3e0038017002a 0x1f8c5ef80870271 0xfc40cf80631072 0x154030893f0012) (w 0xfc30b893d128a 0x400181ef0036 0x10409882770046 0x54002801103d6)) (q (w 0x21ea003c007002e 0x6c01f8007001e 0xc002801103de 0x1a02000c0010046) (w 0xf3c13b833519ee 0x3fc243887b0007 0x1dc1c386b308f6 0x7745de800904ae))) (q (q (w 0x38c030818900ba 0x18ec2b9806505aa 0x5434d84ed0002 0x1e0128014800b) (w 0xfc37780031115 0x3fc2438075000a 0x1dc1c386b308f6 0x62416a80e3000e)) (q (w 0x1845de81dd00ca 0x13b4004805d0ae6 0x400a863b0d36 0x222c0cf88468007) (w 0x3372002c08f010e 0x200415080470c1e 0xcd418086250d36 0xcec002800311de)))) (q (q (q (w 0x2400a80010c76 0x3e3078000800f 0x7240238c730191 0x1c445800f12d6) (w 0x431d88ef000a 0xcd418080090006 0x1e00a833b0312 0x10041d98611084d)) (q (w 0xb5401a83870d6e 0x5419a80010c76 0x238404780468023 0x1bbc01f401790f6) (w 0x24f40cf80168033 0x2400882a100be 0xcd4180833b04ae 0x1c00c88e10126))) (q (q (w 0x1e007800303ba 0x4600086110225 0x24ec029800b0afd 0x20b44a08aff0b32) (w 0x44168811b0596 0x9943a68b27001e 0x238441c8093010e 0x2412b80030d36)) (q (w 0xb414e827703ba 0x1c00082930532 0x2bb45414017802a 0x46c41681030b32) (w 0x1a6c4b5801105a2 0x2c9c36e82570c4a 0x6400282650e9a 0xa6401683d3066e)))))))) (q (q (q (q (w 0x54000863b0526 0xfc37081dd04ee 0x1c00b860f0012 0x3fc07a40058002) (w 0xcd40c48277053a 0x1a6c1fd8d350142 0x1b8416c80e305a6 0x431d8019007e)) (q (w 0xa6408d4007802a 0x400a869b0526 0x3407f888a8023 0x62424d875f0e1a) (w 0x4419a833b0602 0x23bc007896b000e 0xc000863b0032 0x38c16982a10012))) (q (q (w 0x1e00a800505b2 0x1d7c386800d018d 0xcec18081890936 0xb4c1508011066a) (w 0xc47082d901c6 0x360048007000a 0xe9c00581070041 0xcd405982771276)) (q (w 0x3469a8a511282 0x238404982d30542 0x4c41c80870006 0x54000863b128a) (w 0x25c0048007000a 0xc0588001000e 0x9c00a40038002 0x10006)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h61 h78 h91 h92 h96 h107 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s1314592 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z985 18),(R u119 Z1987 119),Z2794⟩,⟨⟨Z307,Z3975,Z307,Z307⟩,Z1192,(R u98 Z2161 98),Z2997⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4092,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1500,(R u78 Z2362 78),Z3325⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1800 34),(R Z2619 u55 55),Z3661⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,Z2030,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z343,Z3999,Z343,Z343⟩,Z1235,Z2241,Z3079⟩,⟨⟨Z633,Z4111,Z633,Z633⟩,(R u96 (R u78 Z1540 78) 96),(R u63 Z2398 63),Z3445⟩,⟨(R u96 Z813 96),Z1850,Z2655,Z3745⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,(R u18 Z1089 18),Z2061,Z2912⟩,⟨⟨Z403,Z4021,Z403,Z403⟩,(R u18 Z1299 18),Z2267,Z3195⟩,⟨⟨Z659,Z4138,Z659,Z659⟩,(R u34 (R u1 Z1666 1) 34),Z2479,Z3519⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,Z2700,Z3791⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3935,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1151 u55 55),Z2115,(R Z2962 u123 123)⟩,⟨⟨(R Z509 u66 66),Z4056,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1447,(R Z2324 u111 111),(R u63 Z3236 63)⟩,⟨⟨(R u78 Z723 78),Z4156,(R u78 Z723 78),(R u78 Z723 78)⟩,(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3596⟩,⟨Z936,(R u98 Z1937 98),Z2755,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),(R u119 Z2000 119),Z2802⟩,⟨⟨Z314,Z3979,Z314,Z314⟩,(R u96 Z1210 96),(R u107 Z2205 107),Z3007⟩,⟨⟨Z590,Z4098,Z590,Z590⟩,(R (R Z1526 u14 14) u32 32),Z2367,Z3333⟩,⟨Z777,(R u34 Z1810 34),(R u119 Z2626 119),Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,Z2042,Z2875⟩,⟨⟨Z348,Z4005,Z348,Z348⟩,(R Z1259 u27 27),(R u107 Z2252 107),Z3093⟩,⟨⟨(R u78 Z645 78),Z4126,(R u78 Z645 78),(R u78 Z645 78)⟩,(R u78 Z1546 78),Z2446,Z3464⟩,⟨(R u78 Z818 78),Z1860,Z2670,Z3760⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3919,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),Z2070,Z2926⟩,⟨⟨(R u1 Z423 1),Z4026,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),Z2276,(R Z3200 u61 61)⟩,⟨⟨Z670,Z4142,Z670,Z670⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2486 u111 111) u128 128),Z3536⟩,⟨(R u82 Z901 82),Z1901,Z2719,Z3800⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3939,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1156,(R u34 Z2125 34),Z2968⟩,⟨⟨(R u107 Z542 107),Z4061,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1470 u61 61),Z2329,(R u63 (R (R Z3247 u55 55) u61 61) 63)⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,Z1752,(R u98 (R u82 Z2583 82) 98),Z3613⟩,⟨(R u91 Z951 91),(R u98 Z1944 98),Z2762,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,Z2013,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z328,Z3985,Z328,Z328⟩,(R u96 Z1222 96),(R (R u107 Z2220 107) u123 123),Z3017⟩,⟨⟨Z613,Z4102,Z613,Z613⟩,(R u96 Z1530 96),(R u78 Z2371 78),Z3341⟩,⟨Z795,(R u98 Z1827 98),(R u119 Z2633 119),Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1071,Z2046,(R Z2884 u55 55)⟩,⟨⟨Z352,Z4010,Z352,Z352⟩,(R u91 Z1273 91),(R u107 Z2256 107),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u78 Z650 78),Z4130,(R u78 Z650 78),(R u78 Z650 78)⟩,(R u96 Z1646 96),Z2456,Z3489⟩,⟨(R u96 Z823 96),Z1874,Z2681,Z3764⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3926,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1119 82),(R u107 Z2091 107),(R Z2938 u61 61)⟩,⟨⟨(R u65 Z437 65),Z4030,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1381 91),(R Z2299 u61 61),Z3222⟩,⟨⟨(R u78 Z707 78),Z4148,(R u78 Z707 78),(R u78 Z707 78)⟩,(R u34 (R Z1729 u2 2) 34),Z2512,Z3542⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R (R Z2726 u55 55) u61 61),Z3806⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u14 14),Z3965,(R (R Z272 u2 2) u14 14),(R (R Z272 u2 2) u14 14)⟩,(R u119 Z1168 119),(R u98 Z2145 98),Z2977⟩,⟨⟨(R u107 Z547 107),Z4079,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1479,Z2341,(R u63 Z3269 63)⟩,⟨⟨Z749,Z4164,Z749,Z749⟩,(R u107 Z1777 107),Z2596,Z3635⟩,⟨(R u91 Z963 91),Z1958,Z2778,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3879,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1038,Z2021,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z333,Z3992,Z333,Z333⟩,(R u96 Z1226 96),Z2235,(R (R Z3042 u27 27) u43 43)⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1535,(R u63 Z2385 63),Z3397⟩,⟨(R u78 Z807 78),(R u98 Z1837 98),Z2647,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2055,(R u119 Z2892 119)⟩,⟨⟨Z378,Z4015,Z378,Z378⟩,Z1286,Z2261,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u78 Z654 78),Z4134,(R u78 Z654 78),(R u78 Z654 78)⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2460,Z3496⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,Z2693,Z3784⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3931,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R u107 Z2102 107),Z2958⟩,⟨⟨(R u65 Z449 65),Z4051,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2309,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u78 Z718 78),Z4152,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u98 Z1735 98),Z2538,Z3553⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R u119 Z2738 119),Z3816⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3971,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1185,(R u98 Z2154 98),Z2991⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4086,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R (R Z1495 u95 95) u125 125),Z2357,Z3318⟩,⟨Z755,(R u107 Z1790 107),Z2608,Z3642⟩,⟨(R u18 Z972 18),(R Z1982 u55 55),Z2787,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z997 82),(R u119 Z1990 119),Z2795⟩,⟨⟨Z308,Z3976,Z308,Z308⟩,Z1198,(R u98 Z2163 98),Z2998⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,Z1507,Z2363,Z3327⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1801 34),(R Z2620 u55 55),Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,Z2031,(R u119 Z2855 119)⟩,⟨⟨Z344,Z4000,Z344,Z344⟩,Z1241,Z2242,Z3085⟩,⟨⟨Z634,Z4112,Z634,Z634⟩,(R u96 Z1541 96),(R u63 Z2402 63),Z3460⟩,⟨(R u78 Z814 78),Z1852,Z2656,Z3756⟩⟩,⟨⟨⟨Z185,Z3915,Z185,Z185⟩,(R u18 Z1094 18),Z2062,Z2914⟩,⟨⟨Z405,Z4022,Z405,Z405⟩,(R u18 Z1303 18),Z2268,Z3197⟩,⟨⟨Z660,Z4139,Z660,Z660⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2482 u111 111) u128 128),Z3521⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,Z2706,Z3794⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3936,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1153 u55 55),Z2117,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,Z1455,(R (R Z2325 u111 111) u125 125),(R u63 Z3242 63)⟩,⟨⟨Z724,Z4157,Z724,Z724⟩,(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3601⟩,⟨(R Z938 u27 27),(R u98 Z1938 98),Z2756,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),(R u119 Z2003 119),Z2804⟩,⟨⟨Z315,Z3980,Z315,Z315⟩,(R u96 Z1213 96),(R u107 Z2211 107),Z3013⟩,⟨⟨Z598,Z4099,Z598,Z598⟩,(R u96 Z1527 96),(R u78 Z2368 78),Z3335⟩,⟨Z782,(R u34 Z1811 34),(R u119 Z2627 119),Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3897,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,Z2043,(R Z2880 u55 55)⟩,⟨⟨Z349,Z4006,Z349,Z349⟩,(R u91 Z1262 91),(R u107 Z2253 107),Z3094⟩,⟨⟨(R u78 Z646 78),Z4127,(R u78 Z646 78),(R u78 Z646 78)⟩,(R u63 Z1568 63),Z2448,Z3465⟩,⟨(R u96 (R u78 Z819 78) 96),Z1866,Z2671,Z3761⟩⟩,⟨⟨⟨Z194,Z3921,Z194,Z194⟩,(R u82 Z1113 82),Z2083,(R Z2933 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4027,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),Z2281,(R Z3201 u61 61)⟩,⟨⟨(R u78 Z700 78),Z4144,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u98 (R u65 Z1694 65) 98),Z2488,Z3538⟩,⟨(R u82 Z902 82),Z1903,(R (R Z2721 u55 55) u61 61),Z3801⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3961,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u119 Z1159 119),(R u34 Z2128 34),Z2969⟩,⟨⟨(R u91 Z544 91),Z4062,(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1471 u61 61),Z2330,(R u63 Z3265 63)⟩,⟨⟨Z745,Z4161,Z745,Z745⟩,Z1765,(R u98 (R u82 Z2586 82) 98),Z3620⟩,⟨(R u91 Z952 91),(R u98 Z1948 98),Z2767,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1027,Z2016,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z329,Z3986,Z329,Z329⟩,(R u96 Z1223 96),(R (R (R u107 Z2221 107) u111 111) u123 123),(R u63 Z3019 63)⟩,⟨⟨(R Z614 u92 92),Z4104,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u78 Z1532 78),(R u78 Z2374 78),Z3375⟩,⟨(R u78 Z804 78),(R u98 Z1828 98),Z2636,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1072,Z2051,(R u119 Z2888 119)⟩,⟨⟨Z353,Z4012,Z353,Z353⟩,(R u91 Z1274 91),(R u107 Z2257 107),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u78 Z651 78),Z4131,(R u78 Z651 78),(R u78 Z651 78)⟩,(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2457,Z3491⟩,⟨Z830,Z1877,Z2682,Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3927,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),(R u107 Z2093 107),Z2946⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R Z2300 u61 61),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u78 Z711 78),Z4149,(R u78 Z711 78),(R u78 Z711 78)⟩,(R u98 Z1730 98),Z2513,Z3543⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),(R u119 Z2727 119),Z3809⟩⟩,⟨⟨⟨Z277,Z3967,Z277,Z277⟩,(R u119 Z1174 119),(R u98 Z2148 98),Z2978⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4080,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1481,Z2343,(R u63 Z3270 63)⟩,⟨⟨Z750,Z4165,Z750,Z750⟩,(R u107 Z1780 107),Z2597,Z3637⟩,⟨Z966,Z1959,Z2779,Z3841⟩⟩⟩,⟨⟨⟨⟨Z88,Z3880,Z88,Z88⟩,Z1043,Z2025,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z335,Z3993,Z335,Z335⟩,Z1227,Z2236,Z3071⟩,⟨⟨Z630,Z4108,Z630,Z630⟩,(R u78 Z1536 78),(R u63 Z2390 63),Z3399⟩,⟨(R u96 Z809 96),(R u98 Z1839 98),Z2652,Z3738⟩⟩,⟨⟨⟨Z139,Z3911,Z139,Z139⟩,(R u18 Z1081 18),Z2057,Z2898⟩,⟨⟨Z385,Z4016,Z385,Z385⟩,(R u18 Z1290 18),Z2262,Z3177⟩,⟨⟨Z656,Z4135,Z656,Z656⟩,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2472,Z3500⟩,⟨(R u18 (R u1 Z840 1) 18),Z1887,Z2694,Z3786⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3932,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1132,(R u107 Z2103 107),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2311,(R Z3229 u128 128)⟩,⟨⟨(R u78 Z719 78),Z4153,(R u78 Z719 78),(R u78 Z719 78)⟩,(R u98 Z1736 98),Z2539,Z3589⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R u119 Z2739 119),Z3823⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3972,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1186,(R u98 Z2157 98),Z2992⟩,⟨⟨(R u91 Z555 91),Z4089,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1496 u95 95) u125 125),Z2358,Z3319⟩,⟨Z761,(R u107 Z1792 107),Z2614,Z3644⟩,⟨(R u18 Z974 18),(R Z1983 u55 55),Z2788,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3862,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u119 Z1994 119),Z2799⟩,⟨⟨Z309,Z3977,Z309,Z309⟩,Z1201,(R u107 Z2198 107),Z3003⟩,⟨⟨Z574,Z4095,Z574,Z574⟩,Z1509,(R u78 Z2364 78),Z3328⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1802 34),(R u119 Z2621 119),Z3680⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,Z2039,Z2859⟩,⟨⟨Z346,Z4003,Z346,Z346⟩,Z1242,Z2243,Z3086⟩,⟨⟨Z637,Z4113,Z637,Z637⟩,(R u96 (R u78 Z1542 78) 96),Z2435,Z3462⟩,⟨(R u96 (R u78 Z815 78) 96),Z1854,Z2664,Z3758⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3916,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1103 82),Z2063,Z2915⟩,⟨⟨(R u1 Z417 1),Z4024,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),Z2269,(R Z3198 u61 61)⟩,⟨⟨Z663,Z4140,Z663,Z663⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2484 u111 111) u128 128),Z3524⟩,⟨(R u18 Z891 18),Z1899,Z2707,Z3795⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3937,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1154 u55 55),(R u34 Z2119 34),Z2965⟩,⟨⟨Z513,Z4059,Z513,Z513⟩,Z1464,(R (R Z2326 u111 111) u125 125),(R u63 Z3243 63)⟩,⟨⟨Z726,Z4158,Z726,Z726⟩,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2561 18) 34),Z3602⟩,⟨(R Z941 u27 27),(R u98 Z1942 98),Z2757,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1012 82),(R Z2006 u111 111),Z2805⟩,⟨⟨Z317,Z3981,Z317,Z317⟩,(R u96 Z1216 96),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3015⟩,⟨⟨Z604,Z4100,Z604,Z604⟩,(R u96 Z1528 96),Z2369,Z3337⟩,⟨Z784,(R u34 Z1813 34),Z2630,Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3899,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,Z2044,(R Z2881 u55 55)⟩,⟨⟨Z350,Z4008,Z350,Z350⟩,(R u91 Z1265 91),(R u107 Z2254 107),Z3096⟩,⟨⟨(R u78 Z647 78),Z4128,(R u78 Z647 78),(R u78 Z647 78)⟩,(R u63 Z1569 63),Z2450,Z3467⟩,⟨(R u96 Z820 96),Z1867,Z2673,Z3762⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3922,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1114 82),(R Z2086 u43 43),(R Z2934 u61 61)⟩,⟨⟨(R u1 Z426 1),Z4028,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),Z2283,Z3220⟩,⟨⟨(R u78 Z701 78),Z4145,(R u78 Z701 78),(R u78 Z701 78)⟩,(R u98 (R u65 Z1695 65) 98),Z2499,Z3539⟩,⟨(R u82 Z903 82),Z1905,(R (R Z2722 u55 55) u61 61),Z3803⟩⟩,⟨⟨⟨Z244,Z3962,Z244,Z244⟩,Z1161,(R u34 Z2131 34),Z2971⟩,⟨⟨(R u107 Z545 107),Z4063,(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1473 u61 61),Z2331,(R u63 Z3266 63)⟩,⟨⟨Z747,Z4162,Z747,Z747⟩,(R Z1768 u43 43),(R u98 (R u82 Z2587 82) 98),Z3632⟩,⟨(R u91 Z960 91),(R u98 Z1949 98),Z2768,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z2019,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z330,Z3990,Z330,Z330⟩,Z1224,(R (R (R u107 Z2222 107) u111 111) u123 123),(R u63 Z3023 63)⟩,⟨⟨(R Z616 u92 92),Z4105,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1533,(R u78 Z2375 78),Z3380⟩,⟨(R u78 Z805 78),(R u98 Z1829 98),(R u119 Z2639 119),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1074,Z2052,(R u119 Z2889 119)⟩,⟨⟨Z363,Z4013,Z363,Z363⟩,(R u91 Z1277 91),(R u107 Z2258 107),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u78 Z652 78),Z4132,(R u78 Z652 78),(R u78 Z652 78)⟩,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2458,Z3493⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,Z2690,Z3773⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3928,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R u107 Z2094 107),Z2947⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z2302 u61 61),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u78 Z713 78),Z4150,(R u78 Z713 78),(R u78 Z713 78)⟩,(R u98 Z1731 98),Z2525,Z3550⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),(R u119 Z2729 119),Z3810⟩⟩,⟨⟨⟨(R u78 Z281 78),Z3968,(R u78 Z281 78),(R u78 Z281 78)⟩,(R Z1176 u95 95),(R u98 Z2151 98),Z2989⟩,⟨⟨(R u91 Z550 91),Z4084,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1490,(R Z2354 u14 14),(R u63 Z3272 63)⟩,⟨⟨Z751,Z4166,Z751,Z751⟩,(R u107 Z1781 107),Z2602,Z3639⟩,⟨Z970,Z1965,Z2781,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1044,Z2028,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z340,Z3994,Z340,Z340⟩,(R u96 Z1228 96),Z2239,Z3073⟩,⟨⟨Z631,Z4109,Z631,Z631⟩,(R u96 (R u78 Z1538 78) 96),(R u63 Z2392 63),Z3417⟩,⟨Z810,(R u98 Z1840 98),Z2653,Z3739⟩⟩,⟨⟨⟨Z172,Z3912,Z172,Z172⟩,(R u18 Z1083 18),Z2058,Z2901⟩,⟨⟨Z401,Z4018,Z401,Z401⟩,(R u18 Z1293 18),Z2265,Z3192⟩,⟨⟨Z657,Z4136,Z657,Z657⟩,Z1659,Z2474,Z3505⟩,⟨(R u82 (R u65 Z859 65) 82),Z1888,Z2696,Z3787⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3933,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1140,(R u107 Z2106 107),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4053,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1410,Z2320,(R u63 Z3233 63)⟩,⟨⟨(R u78 Z721 78),Z4154,(R u78 Z721 78),(R u78 Z721 78)⟩,(R u98 Z1737 98),Z2541,Z3591⟩,⟨Z917,(R u98 Z1932 98),(R Z2751 u125 125),Z3826⟩⟩,⟨⟨⟨Z300,Z3973,Z300,Z300⟩,Z1188,(R u98 Z2158 98),Z2994⟩,⟨⟨(R u107 Z556 107),Z4090,(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1497 u95 95) u125 125),(R u78 Z2359 78),Z3321⟩,⟨(R Z771 u95 95),Z1795,(R Z2615 u55 55),Z3649⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),Z2789,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u119 Z1996 119),Z2801⟩,⟨⟨Z310,Z3978,Z310,Z310⟩,(R Z1203 u32 32),(R u107 Z2200 107),Z3004⟩,⟨⟨Z587,Z4096,Z587,Z587⟩,(R (R Z1521 u14 14) u32 32),(R u78 Z2365 78),Z3331⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1803 34),Z2623,Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1059,Z2041,Z2871⟩,⟨⟨Z347,Z4004,Z347,Z347⟩,Z1254,(R u107 Z2250 107),Z3092⟩,⟨⟨(R Z643 u14 14),Z4124,(R Z643 u14 14),(R Z643 u14 14)⟩,(R u78 Z1545 78),Z2440,Z3463⟩,⟨(R u96 (R u78 Z817 78) 96),Z1855,Z2665,Z3759⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3917,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),Z2064,Z2920⟩,⟨⟨(R u1 Z421 1),Z4025,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),Z2275,(R Z3199 u61 61)⟩,⟨⟨Z664,Z4141,Z664,Z664⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2485 u111 111) u128 128),Z3525⟩,⟨(R u18 (R Z900 u2 2) 18),Z1900,Z2710,Z3799⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3938,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1155 u55 55),(R u34 Z2122 34),Z2966⟩,⟨⟨Z517,Z4060,Z517,Z517⟩,(R Z1469 u61 61),(R (R Z2328 u111 111) u125 125),(R u63 Z3246 63)⟩,⟨⟨Z727,Z4159,Z727,Z727⟩,Z1746,(R u98 (R u82 Z2577 82) 98),Z3604⟩,⟨(R u91 Z948 91),(R u98 Z1943 98),Z2761,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1021 u92 92),Z2011,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z320,Z3982,Z320,Z320⟩,(R u96 Z1217 96),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3016⟩,⟨⟨(R Z612 u92 92),Z4101,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u96 (R u78 Z1529 78) 96),(R u78 Z2370 78),Z3339⟩,⟨Z786,(R u98 Z1826 98),(R u119 Z2632 119),Z3697⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,Z2045,(R Z2883 u55 55)⟩,⟨⟨Z351,Z4009,Z351,Z351⟩,Z1268,(R u107 Z2255 107),Z3111⟩,⟨⟨(R u78 Z648 78),Z4129,(R u78 Z648 78),(R u78 Z648 78)⟩,(R u63 Z1573 63),Z2453,Z3488⟩,⟨(R u96 Z822 96),Z1868,Z2678,Z3763⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3924,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R Z2088 u43 43),(R Z2935 u61 61)⟩,⟨⟨(R u65 Z434 65),Z4029,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3221⟩,⟨⟨(R u78 Z703 78),Z4146,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u34 Z1720 34),Z2511,Z3540⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R (R Z2724 u55 55) u61 61),Z3805⟩⟩,⟨⟨⟨Z247,Z3963,Z247,Z247⟩,(R u119 Z1162 119),(R u34 Z2134 34),Z2972⟩,⟨⟨(R u91 Z546 91),Z4064,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1478,Z2332,(R u63 Z3267 63)⟩,⟨⟨Z748,Z4163,Z748,Z748⟩,(R Z1770 u43 43),Z2594,Z3633⟩,⟨(R u91 Z961 91),Z1955,Z2776,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,Z2020,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z331,Z3991,Z331,Z331⟩,(R u96 Z1225 96),Z2223,(R u63 Z3029 63)⟩,⟨⟨(R Z617 u92 92),Z4106,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u78 Z1534 78),Z2376,Z3395⟩,⟨(R u96 (R u78 Z806 78) 96),(R u98 Z1836 98),(R Z2644 u123 123),Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2054,(R u119 Z2891 119)⟩,⟨⟨Z377,Z4014,Z377,Z377⟩,Z1280,(R u107 Z2259 107),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u78 Z653 78),Z4133,(R u78 Z653 78),(R u78 Z653 78)⟩,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2459,Z3495⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,Z2691,Z3774⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3930,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z2096,Z2948⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2307,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u78 Z716 78),Z4151,(R u78 Z716 78),(R u78 Z716 78)⟩,(R u98 Z1732 98),Z2537,Z3551⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R u119 Z2730 119),Z3813⟩⟩,⟨⟨⟨(R u78 Z282 78),Z3969,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1182,(R u98 Z2152 98),Z2990⟩,⟨⟨(R u107 Z551 107),Z4085,(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1494 u95 95),Z2356,Z3317⟩,⟨⟨Z752,Z4167,Z752,Z752⟩,(R u107 Z1789 107),Z2603,Z3641⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),Z2782,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1046,Z2029,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z341,Z3998,Z341,Z341⟩,Z1231,Z2240,Z3074⟩,⟨⟨Z632,Z4110,Z632,Z632⟩,(R u96 Z1539 96),(R u63 Z2396 63),Z3439⟩,⟨(R u96 Z811 96),(R u98 Z1841 98),Z2654,Z3741⟩⟩,⟨⟨⟨Z174,Z3913,Z174,Z174⟩,(R u18 Z1087 18),Z2060,(R Z2911 u128 128)⟩,⟨⟨Z402,Z4020,Z402,Z402⟩,(R u18 Z1297 18),Z2266,Z3194⟩,⟨⟨Z658,Z4137,Z658,Z658⟩,(R u34 (R u1 Z1663 1) 34),Z2476,Z3506⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,Z2697,Z3789⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3934,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1141,Z2109,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z4055,(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,Z1414,(R (R Z2323 u111 111) u125 125),(R u63 Z3235 63)⟩,⟨⟨(R u78 Z722 78),Z4155,(R u78 Z722 78),(R u78 Z722 78)⟩,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3595⟩,⟨Z924,(R u98 Z1936 98),Z2753,Z3827⟩⟩,⟨⟨⟨Z305,Z3974,Z305,Z305⟩,Z1189,(R u98 Z2160 98),Z2995⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4091,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3323⟩,⟨(R Z772 u111 111),Z1799,(R Z2616 u55 55),Z3651⟩,⟨(R u18 Z983 18),Z1985,Z2793,Z3858⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
