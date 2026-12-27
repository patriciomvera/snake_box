import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2082778 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874339) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6715398561535624495238) (lf 14564270279) (lf 68727060930667)) (node (node (lf 43433863553039) (lf 123158187999296) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688270) (lf 114912858316945) (lf 9298276040562678857908)) (node (node (lf 30238650327059) (lf 15033303136) (lf 30238650327059) (lf 30238650327059)) (lf 30790016974870) (lf 66526426882073) (lf 3342667)) (node (lf 35736342749213) (lf 139101174472877) (lf 53332220182560) (lf 15369175064))) (node (node (node (lf 11208302727) (lf 113261375242286) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 129206509478091) (lf 876623)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 97318524526737) (lf 133604958691475) (lf 68727262117948)) (node (node (lf 3246879176145877778440) (lf 15435956326) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737953443865) (lf 136904298930377) (lf 3309933)) (node (lf 53330676293649) (lf 12953551024) (lf 827491) (lf 117658213859356))) (node (node (node (lf 92919001391241) (lf 113261912113206) (lf 92919001391241) (lf 92919001391241)) (lf 8633859947400709554314) (lf 14832738507) (lf 63779392733266)) (node (node (lf 7674566190327676371080) (lf 123159127523406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133602945179827) (lf 14295916693) (lf 3350935)) (node (lf 50031738724379) (lf 103366643826858) (lf 68725718605901) (lf 100065222246416)) (node (lf 352291) (lf 1745091) (lf 127008828350631) (lf 548894))) (node (node (node (lf 11476787339) (lf 117660227125306) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 14027448519) (lf 112434528969722038816768052)) (node (node (lf 14161436819) (lf 133055269191766) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 14564384919) (lf 3326259)) (node (lf 121506840682651) (lf 68723839311901) (lf 139103053652125) (lf 138548129792016)) (node (lf 1482925) (lf 118210990497927) (lf 1117020815994978472) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 1335408) (lf 1597575) (lf 1597575)) (lf 3288670247) (lf 14027399305) (lf 139104127639757)) (node (node (lf 96216999387275) (lf 128655746220096) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 123709085524113) (lf 66528238829624)) (node (node (lf 47832447049751) (lf 15436914790) (lf 47832447049751) (lf 47832447049751)) (lf 12282380454) (lf 66526963769369) (lf 3211609)) (node (lf 53328528793625) (lf 7084401006900703232156) (lf 15101272273) (lf 133051108442136))) (node (node (node (lf 13355835527) (lf 11677769774) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 927853687049044106) (lf 647215)) (node (node (lf 79724190736521) (lf 15436636262) (lf 79724190736521) (lf 79724190736521)) (lf 106114751766673) (lf 1744981) (lf 139104664527037)) (node (node (lf 119307817394325) (lf 15704391786) (lf 119307817394325) (lf 119307817394325)) (lf 94300641405253634983526424) (lf 9150593986187843240136) (lf 3277173)) (node (lf 106113677893777) (lf 1597507) (lf 1876195) (lf 126454307012636))) (node (node (node (lf 900812294115631238) (lf 12214640694) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 15906513101) (lf 134706483716275)) (node (node (lf 7674638256168252833928) (lf 128656685744206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619585683) (lf 16443482325) (lf 3178789)) (node (lf 102814874558611) (lf 1548349) (lf 68725987057741) (lf 13087408144)) (node (lf 1400995) (lf 1745101) (lf 127008761233574) (lf 737310))) (node (node (node (lf 13624500363) (lf 15369453626) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 13893165199) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 827482) (lf 86321931657363) (lf 86321931657363)) (lf 4094074901) (lf 118211661586583) (lf 3350935)) (node (lf 121508719763613) (lf 106115557187765) (lf 1135030266232406172) (lf 10939990040)) (node (lf 1368103) (lf 7896134315035445444742) (lf 7181459531) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 8560262142083443769480) (lf 1135037413930598572)) (node (node (lf 113811198713999) (lf 138551351017536) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688721) (lf 1008921229187940496) (lf 16712106216)) (node (node (lf 118209782145171) (lf 1876080) (lf 118209782145171) (lf 118209782145171)) (lf 100617260679318) (lf 123709622509769) (lf 3318163)) (node (lf 35736342732825) (lf 1581121) (lf 1013430876934635680) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 11677859886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 6241755211) (lf 7584161873)) (node (node (lf 97317584773263) (lf 16241279043) (lf 97317584773263) (lf 97317584773263)) (lf 864788446778294416) (lf 5704933397) (lf 139104597409980)) (node (node (lf 7969714099905612644488) (lf 16241279088) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32989308665882) (lf 50583642456090) (lf 3187075)) (node (lf 123705863905425) (lf 811075) (lf 1892455) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 12214730806) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 15906480269) (lf 134156727894194)) (node (node (lf 10403094675) (lf 138552290541646) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 48384350765126) (lf 3309861)) (node (lf 102265051635850) (lf 68723839311931) (lf 105181121517887267174711324) (lf 123154966773776)) (node (lf 827437) (lf 1630279) (lf 66528037642281) (lf 15435874334))) (node (node (node (lf 95118293082253) (lf 133053390143546) (lf 95118293082253) (lf 95118293082253)) (lf 3154468903) (lf 53331750412305) (lf 134706483601589)) (node (node (lf 117108525703317) (lf 917594) (lf 117108525703317) (lf 117108525703317)) (lf 16443154611) (lf 53332287348821) (lf 3260741)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 1761487) (lf 105563317338136)) (node (lf 96218610196615) (lf 1646665) (lf 130307900137643) (lf 14362001443)))) (node (node (node (node (lf 4764803079) (lf 102266258800686) (lf 4764803079) (lf 4764803079)) (lf 11342766217) (lf 58829979639883) (lf 925799)) (node (node (lf 927820697673220230) (lf 14362894422) (lf 927820697673220230) (lf 927820697673220230)) (lf 62126769446953) (lf 63228026200147) (lf 2072701)) (node (node (lf 963870386017198214) (lf 16644874360) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524816023607) (lf 136903762043033) (lf 3178857)) (node (lf 53330676293661) (lf 35738154827808) (lf 133606435250403) (lf 105563585773596))) (node (node (node (lf 84122371432583) (lf 102266795671606) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 5436448781) (lf 62129454063665)) (node (node (lf 114909770817673) (lf 16912449603) (lf 114909770817673) (lf 114909770817673)) (lf 92487031301390908245950482) (lf 7852433429) (lf 3162371)) (node (node (lf 972865490711117960) (lf 138554706460786) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916399648923) (lf 53332555817045) (lf 9663922192)) (node (lf 1008911880453062808) (lf 1859779) (lf 6912794663) (lf 11677319198))) (node (node (node (lf 10403029131) (lf 105565599039546) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 5436465223) (lf 68727597867123)) (node (node (lf 12013723795) (lf 15369683030) (lf 12013723795) (lf 12013723795)) (lf 8929061901273685835922) (lf 14564384979) (lf 3244337)) (node (lf 3394471143134332141580) (lf 35738221977629) (lf 139103322218701) (lf 128652524994576)) (node (lf 1482915) (lf 98531217785703672605851654) (lf 128108608430249) (lf 16643981342))) (node (node (node (lf 918828892453707914) (lf 13087801408) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524477583) (lf 62128917192777) (lf 139104664330421)) (node (node (lf 1237015) (lf 15033213024) (lf 1237015) (lf 1237015)) (lf 1098981675319574676) (lf 66526963769431) (lf 3211591)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 53332555800609) (lf 117657945423896)) (node (lf 100617059360903) (lf 7047094345) (lf 129758144315562) (lf 15033172003))))) (node (node (node (node (node (lf 1138823) (lf 15436374118) (lf 1138823) (lf 1138823)) (lf 8486285992611741450374) (lf 15638012103) (lf 68727060930637)) (node (node (lf 25840603750411) (lf 12885729344) (lf 25840603750411) (lf 25840603750411)) (lf 96768768655502) (lf 114912858284177) (lf 2039929)) (node (node (lf 47830836371475) (lf 133055940280416) (lf 47830836371475) (lf 47830836371475)) (lf 30790016876566) (lf 66526963769429) (lf 3211601)) (node (lf 53328528793629) (lf 139101174472861) (lf 15101305049) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 117659421818926) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957384) (lf 113813212455051) (lf 876591)) (node (node (lf 1771031555610981269512) (lf 1597541) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751783081) (lf 133605092909203) (lf 68726725247036)) (node (node (lf 88520954929301) (lf 133056342933606) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023593) (lf 123709622395033) (lf 3211631)) (node (lf 88521223381137) (lf 12953551008) (lf 860261) (lf 10469720092))) (node (node (node (lf 110511187435657) (lf 117659958689846) (lf 110511187435657) (lf 110511187435657)) (lf 8633913990596238000266) (lf 15906480331) (lf 63779392733234)) (node (node (lf 7674638247921714299016) (lf 13825253454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816485367955) (lf 14832836821) (lf 3178761)) (node (lf 50029859659795) (lf 103366643826842) (lf 68725718605853) (lf 102264245534736)) (node (lf 417827) (lf 1679561) (lf 127558852821190) (lf 1597470))) (node (node (node (lf 13624270987) (lf 12482986042) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 13893198023) (lf 112434676543674628493180980)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 4094107701) (lf 119311441649815) (lf 3277113)) (node (lf 121506572230805) (lf 68723570810909) (lf 1135030266232471756) (lf 85772107743256)) (node (lf 1876141) (lf 127008023109831) (lf 1925227) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 16241279011) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 15638143177) (lf 139104127639725)) (node (node (lf 113809185431691) (lf 12885819456) (lf 113809185431691) (lf 113809185431691)) (lf 35737416622121) (lf 941365585509941392) (lf 66527433523256)) (node (node (lf 100615582834835) (lf 15704342629) (lf 100615582834835) (lf 100615582834835)) (lf 12282380438) (lf 103972048106303450790821912) (lf 3293529)) (node (lf 35736342749201) (lf 9298023808194401697964) (lf 15101272225) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 15369355310) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 1053954476615417994) (lf 13503521123394619293742)) (node (node (lf 97316511015053) (lf 15705071722) (lf 97316511015053) (lf 97316511015053)) (lf 106114751733905) (lf 5973385299) (lf 139104664395965)) (node (node (lf 119307280490633) (lf 133056611369066) (lf 119307280490633) (lf 119307280490633)) (lf 1531963) (lf 8265118743802991411352) (lf 3309941)) (node (lf 123705863938193) (lf 581699) (lf 1908965) (lf 128653330300956))) (node (node (node (lf 900812294652502150) (lf 15369420854) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 14027432077) (lf 134706483585203)) (node (node (lf 1204243) (lf 13825343566) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 14832803989) (lf 3195173)) (node (lf 102814874558603) (lf 35738222026805) (lf 53332555702301) (lf 113259361976336)) (node (lf 1466531) (lf 1876173) (lf 1908841) (lf 15033171998))) (node (node (node (lf 7453250302387237781643) (lf 126456320278586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 936862535504150670) (lf 136905641320629)) (node (node (lf 99516071190675) (lf 1876058) (lf 99516071190675) (lf 99516071190675)) (lf 7852236853) (lf 14430036119) (lf 3178821)) (node (lf 121506572181645) (lf 106115557187757) (lf 1135028616360984732) (lf 95667712540696)) (node (lf 30239724199943) (lf 8486430125394151096454) (lf 7181262891) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 3825541129) (lf 1663051) (lf 1067481769849749676)) (node (node (lf 113811198697611) (lf 13825065027) (lf 113811198697611) (lf 113811198697611)) (lf 35737416605713) (lf 1728595) (lf 16712106200)) (node (node (lf 118209782145159) (lf 16241279077) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558581) (lf 136904298930391) (lf 3162467)) (node (lf 53328528777241) (lf 35738222010417) (lf 1859683) (lf 95667980976156))) (node (node (node (lf 22541666230281) (lf 133052584837166) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 5167996941) (lf 7584161841)) (node (node (lf 114910844559503) (lf 16241942642) (lf 114910844559503) (lf 114910844559503)) (lf 1466419) (lf 7852466261) (lf 139104597278908)) (node (node (lf 972865490711134356) (lf 16643981424) (lf 972865490711134356) (lf 972865490711134356)) (lf 32989308600346) (lf 50583642390554) (lf 3219847)) (node (lf 123708011454617) (lf 1630403) (lf 7047274567) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 133053121708086) (lf 5033385995) (lf 5033385995)) (lf 4094009357) (lf 8707854109071898132620) (lf 134156727763122)) (node (node (lf 12013707411) (lf 14362034262) (lf 12013707411) (lf 12013707411)) (lf 8929061901273753084066) (lf 48384350765078) (lf 3326245)) (node (lf 102264984453258) (lf 68723570860085) (lf 105181121531399715324264476) (lf 9664503824)) (node (lf 10773348927599370633250) (lf 47834058006599) (lf 108807456308923179341512744) (lf 15704342558))) (node (node (node (lf 112710479126669) (lf 136351925076026) (lf 112710479126669) (lf 112710479126669)) (lf 216198623455920142) (lf 62127843434513) (lf 139104933028053)) (node (node (lf 117110136316053) (lf 16241279066) (lf 117110136316053) (lf 117110136316053)) (lf 12685058197) (lf 66526426882133) (lf 3293509)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 15034138830) (lf 10201096216)) (node (lf 127005338443943) (lf 5436416071) (lf 129207851638955) (lf 14362632278)))) (node (node (node (node (lf 4764917767) (lf 105564793733166) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 50033081278475) (lf 925775)) (node (node (lf 927837190414786698) (lf 737347) (lf 927837190414786698) (lf 927837190414786698)) (lf 62126769446929) (lf 63228026216531) (lf 68727329235005)) (node (node (lf 963870385950048390) (lf 16912449637) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279136281) (lf 136904298930389) (lf 3211625)) (node (lf 35736342700049) (lf 35737886392352) (lf 8634112179769926238370) (lf 10469531676))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 6241755149) (lf 508966138500743216)) (node (node (lf 114910844559497) (lf 16913031292) (lf 114910844559497) (lf 114910844559497)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3187075)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 53332555817037) (lf 9663963152)) (node (lf 1008911880453062800) (lf 11953940565911115726914) (lf 128108608643271) (lf 12214255646))) (node (node (node (lf 11476770955) (lf 12482797626) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 5302214727) (lf 68727329415253)) (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 119311441748167) (lf 3162419)) (node (lf 3394471143134332092428) (lf 68723839311925) (lf 123709890863261) (lf 9664593936)) (node (lf 1417385) (lf 127007486189767) (lf 136904835670185) (lf 16912449566))) (node (node (node (lf 1171471) (lf 113262583201856) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 53331750363153) (lf 9298276040563618513076)) (node (node (lf 30238650343447) (lf 15369764960) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 53332287348761) (lf 3162443)) (node (lf 1318945) (lf 106115557138589) (lf 53332488683600) (lf 10201284632)) (node (lf 127005875364007) (lf 5436416009) (lf 1062978719843958954) (lf 15033720928))))) (node (node (node (node (node (lf 1204359) (lf 15704809578) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 14564335817) (lf 68727060930605)) (node (node (lf 25840603750407) (lf 15369502784) (lf 25840603750407) (lf 25840603750407)) (lf 96218677297294) (lf 123709085573265) (lf 66528238960728)) (node (node (lf 30238650327047) (lf 136354475212896) (lf 30238650327047) (lf 30238650327047)) (lf 30239925518358) (lf 53332287332377) (lf 3244369)) (node (lf 18144022437905) (lf 139100905971869) (lf 15101305041) (lf 128653061865496))) (node (node (node (lf 10134610055) (lf 11677679662) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 129206375243915) (lf 843855)) (node (node (lf 2951695242168969052172) (lf 1876163) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 97318524493969) (lf 963886882651390098) (lf 563013732344234044)) (node (node (lf 119307280507029) (lf 136354877866086) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023577) (lf 136904298930329) (lf 3285391)) (node (lf 106113677893785) (lf 106115489988768) (lf 893029) (lf 123155772080156))) (node (node (node (lf 110512261177481) (lf 12214550582) (lf 110512261177481) (lf 110512261177481)) (lf 8633913991695749628042) (lf 13758980237) (lf 63779392602162)) (node (node (lf 7674638256168252850316) (lf 15369617486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213615283) (lf 16443449557) (lf 3178773)) (node (lf 50029859659787) (lf 103366643761306) (lf 68725987057749) (lf 105562780467216)) (node (lf 811043) (lf 1745097) (lf 127558852821158) (lf 13825064990))) (node (node (node (lf 11476885643) (lf 123157785346106) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 113813078204559) (lf 112434676557187076642734132)) (node (node (lf 10182981059645284720658) (lf 138552827412566) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825639445) (lf 14430134471) (lf 3277117)) (node (lf 121506572230797) (lf 68723570745373) (lf 1008927826794610844) (lf 10200793112)) (node (lf 1876149) (lf 127007486173319) (lf 7315742819) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 16241680498) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 14564270217) (lf 130307900154029)) (node (node (lf 96216999387271) (lf 133053792796736) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 1008921229322190992) (lf 136905641238745)) (node (node (lf 100615582834823) (lf 15705350250) (lf 100615582834823) (lf 100615582834823)) (lf 100617260679318) (lf 136903762043093) (lf 3244381)) (node (lf 53328528793617) (lf 9298010295745849426076) (lf 15101206689) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 126455514972206) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 1679437) (lf 7584194641)) (node (node (lf 88520417992841) (lf 917571) (lf 88520417992841) (lf 88520417992841)) (lf 864788446912544936) (lf 6241820755) (lf 139104127525053)) (node (node (lf 119307817394313) (lf 136355146301546) (lf 119307817394313) (lf 119307817394313)) (lf 33539064487979) (lf 9150593986187708924056) (lf 3342709)) (node (lf 123708011454621) (lf 614467) (lf 1941733) (lf 10469900316))) (node (node (node (lf 1138699) (lf 126456051843126) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 15906611405) (lf 133605898215603)) (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 16443416725) (lf 3227941)) (node (lf 85772310036618) (lf 35738222026797) (lf 68725987057693) (lf 117657408552976)) (node (lf 1859747) (lf 1876181) (lf 66528037642343) (lf 827422))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 3288719403) (lf 1712209) (lf 139104664576213)) (node (node (lf 99516339626131) (lf 15435874394) (lf 99516339626131) (lf 99516339626131)) (lf 12685058227) (lf 972895731106496662) (lf 3195205)) (node (lf 121508719730829) (lf 106115557187741) (lf 1843415) (lf 100065759117336)) (node (lf 56628540203047) (lf 8486466154191170060422) (lf 130307900334283) (lf 13825064995)))) (node (node (node (node (lf 873787397950750854) (lf 16912769148) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046897705) (lf 50033081294923) (lf 1135037413527748780)) (node (node (lf 113811198697607) (lf 13826023502) (lf 113811198697607) (lf 113811198697607)) (lf 62126769446957) (lf 50033618231379) (lf 16712007896)) (node (node (lf 963853893275631750) (lf 16242221170) (lf 963853893275631750) (lf 963853893275631750)) (lf 35737953558569) (lf 136903762043081) (lf 3228003)) (node (lf 35736342732817) (lf 35738154893360) (lf 63229100089443) (lf 100066027552796))) (node (node (node (lf 40133852274697) (lf 136351119769646) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498123) (lf 6241787981) (lf 7583965233)) (node (node (lf 97316510998665) (lf 16643981379) (lf 97316510998665) (lf 97316510998665)) (lf 63225878470707) (lf 5973385237) (lf 139104060407996)) (node (node (lf 972861642219094152) (lf 16912449648) (lf 972861642219094152) (lf 972861642219094152)) (lf 32438948806682) (lf 50033282596890) (lf 83572547584016)) (node (lf 123708011454609) (lf 1663171) (lf 57731273252903) (lf 286750))) (node (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 1695823) (lf 133605831098546)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 48384350666774) (lf 3244331)) (node (lf 1286173) (lf 68723570860077) (lf 139103322218709) (lf 15369109520)) (node (lf 1384611) (lf 56630687948871) (lf 136904835915977) (lf 917534))) (node (node (node (lf 112711552966797) (lf 138550948364346) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510375) (lf 62128917192781) (lf 139104933028021)) (node (node (lf 954862087250813074) (lf 16643981402) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443220149) (lf 48934106603545) (lf 3342661)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 1843297) (lf 13087473688)) (node (lf 100616656707719) (lf 7047028807) (lf 129758144512202) (lf 737315)))) (node (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 58829979607051) (lf 925743)) (node (node (lf 927837190414786694) (lf 1597530) (lf 927837190414786694) (lf 927837190414786694)) (lf 91882494582086001678942224) (lf 50033618214931) (lf 68727262249052)) (node (node (lf 1253401) (lf 16913309820) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 123709622493337) (lf 3309929)) (node (lf 53328528744465) (lf 106115557105825) (lf 8929260084949279064226) (lf 13087506460))) (node (node (node (lf 110511187370119) (lf 12214362166) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 7315496973) (lf 1990771)) (node (node (lf 114910844690577) (lf 117661569302606) (lf 114910844690577) (lf 114910844690577)) (lf 102816619602099) (lf 14832804051) (lf 3293443)) (node (lf 32437673631771) (lf 102816351084699) (lf 68725987057755) (lf 10939924496)) (node (lf 1008911880453030032) (lf 1646787) (lf 128108608643239) (lf 12482723870))) (node (node (node (lf 13624254603) (lf 13087752250) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 14027448523) (lf 68727597867093)) (node (node (lf 12013756563) (lf 128657222615126) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 119311441748119) (lf 3277107)) (node (lf 88521223397525) (lf 35738221912093) (lf 139103322218653) (lf 133050571571216)) (node (lf 1482921) (lf 113812943986823) (lf 1117020816129425608) (lf 11678277678))) (node (node (node (lf 17043571204107) (lf 117660629778496) (lf 17043571204107) (lf 17043571204107)) (lf 792729753094504590) (lf 62128917192721) (lf 9150688575524852891828)) (node (node (lf 47830836387863) (lf 126458870415456) (lf 47830836387863) (lf 47830836387863)) (lf 252231819058266134) (lf 66526426882121) (lf 3195211)) (node (lf 18144022470681) (lf 139101174472885) (lf 53332488683552) (lf 123155503644696)) (node (lf 127005338427527) (lf 5973286921) (lf 129207784521898) (lf 1335397))))) (node (node (node (node (node (lf 1335431) (lf 917539) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 15638077641) (lf 110016382146554406048989228)) (node (node (lf 43433863667727) (lf 126456722931776) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 123709085556881) (lf 66528238960696)) (node (node (lf 47830836371463) (lf 138553498501216) (lf 47830836371463) (lf 47830836371463)) (lf 100617327796375) (lf 66526963769417) (lf 3293521)) (node (lf 35736342749209) (lf 139100905906333) (lf 15101304993) (lf 10201464856))) (node (node (node (lf 11208351879) (lf 123156980039726) (lf 11208351879) (lf 11208351879)) (lf 32438747488267) (lf 129206509461643) (lf 843823)) (node (node (lf 2951695242168969052168) (lf 15435874371) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 106114751783057) (lf 1089988771729391762) (lf 139104664527069)) (node (node (lf 119307817394327) (lf 138553901154406) (lf 119307817394327) (lf 119307817394327)) (lf 66524279021593) (lf 136903761928345) (lf 3309935)) (node (lf 123705863938201) (lf 12953452704) (lf 958565) (lf 15369207836))) (node (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 14832771277) (lf 63228495937586)) (node (node (lf 7674638256168252850312) (lf 126457662455886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602810945683) (lf 14564368533) (lf 3277077)) (node (lf 50031738740763) (lf 102816283967642) (lf 53332555767837) (lf 9664225296)) (node (lf 1368227) (lf 1876169) (lf 127558852591782) (lf 14362001438))) (node (node (node (lf 13624369291) (lf 12483076154) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 13893197967) (lf 139104933028083)) (node (node (lf 10182981059645553156114) (lf 15033172058) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852204085) (lf 14430134423) (lf 3309885)) (node (lf 121506840682645) (lf 95509714816837451367415836) (lf 1135030266232471708) (lf 10200834072)) (node (lf 1026919682631073954) (lf 127008023044231) (lf 7315742795) (lf 12886237248)))) (node (node (node (node (lf 1597579) (lf 16643981347) (lf 1597579) (lf 1597579)) (lf 3288670217) (lf 15638012041) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 136352327729216) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446959) (lf 1008921229322158224) (lf 136905574121688)) (node (node (lf 118209782161559) (lf 917605) (lf 118209782161559) (lf 118209782161559)) (lf 12282282134) (lf 119311441764505) (lf 3277149)) (node (lf 53330676293663) (lf 9298023808193998979228) (lf 123709890961569) (lf 10469228572))) (node (node (node (lf 13356032135) (lf 128654538260526) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 5436448843) (lf 7584194609)) (node (node (lf 114908697059465) (lf 1597552) (lf 114908697059465) (lf 114908697059465)) (lf 797232803100295312) (lf 7852433491) (lf 139104597410012)) (node (node (lf 720660063086346376) (lf 138554169589866) (lf 720660063086346376) (lf 720660063086346376)) (lf 32989308665898) (lf 50583642456138) (lf 3252619)) (node (lf 106113677861009) (lf 680003) (lf 2007269) (lf 133051376877596))) (node (node (node (lf 5033271307) (lf 128655075131446) (lf 5033271307) (lf 5033271307)) (lf 3288702989) (lf 14832738445) (lf 134156727894226)) (node (node (lf 10134659219) (lf 136353267253326) (lf 10134659219) (lf 10134659219)) (lf 133603213598867) (lf 1761367) (lf 3260709)) (node (lf 102265051635858) (lf 35738222026781) (lf 68725718556701) (lf 9664413712)) (node (lf 434221) (lf 1026937276964864194) (lf 66528037642313) (lf 1875998))) (node (node (node (lf 112710479093899) (lf 12483166266) (lf 112710479093899) (lf 112710479093899)) (lf 3288719399) (lf 62128917192783) (lf 139104664576181)) (node (node (lf 99516339658901) (lf 15704342618) (lf 99516339658901) (lf 99516339658901)) (lf 12148170901) (lf 1777753) (lf 3227973)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 1843407) (lf 102264782405656)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 130307900334251) (lf 13825761358)))) (node (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 50032947060747) (lf 925803)) (node (node (lf 783705509597364358) (lf 14362001475) (lf 783705509597364358) (lf 783705509597364358)) (lf 35737416572945) (lf 63227757764691) (lf 136905574121688)) (node (node (lf 963870386017198226) (lf 16643981413) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953558553) (lf 119311441666201) (lf 3309923)) (node (lf 53328528777233) (lf 35738154893344) (lf 106993846205060452603936802) (lf 102265050841116))) (node (node (node (lf 9740205152083657170950) (lf 138550143057966) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816082649227) (lf 7315529805) (lf 62129722695761)) (node (node (lf 114910844559501) (lf 16644595832) (lf 114910844559501) (lf 114910844559501)) (lf 92484965266054652776169490) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 972865490711134344) (lf 136355683172466) (lf 972865490711134344) (lf 972865490711134344)) (lf 103916399648939) (lf 1810525) (lf 85771570872336)) (node (lf 1008894837687255184) (lf 1728707) (lf 6913024071) (lf 1335326))) (node (node (node (lf 9597722763) (lf 138550679928886) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 5436465227) (lf 2007157)) (node (node (lf 10403111059) (lf 14362124374) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 47834259308566) (lf 3309867)) (node (lf 3394471143134332141588) (lf 68723570860061) (lf 123709890928797) (lf 126453501706256)) (node (lf 1417379) (lf 47834057990151) (lf 136904835915945) (lf 16241279006))) (node (node (node (lf 918828891648401546) (lf 12885450816) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510351) (lf 53331750395921) (lf 136905641074869)) (node (node (lf 954862087519248530) (lf 16912449626) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154581) (lf 53332287348809) (lf 3162439)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 53332555800657) (lf 113259898847256)) (node (lf 127005875314855) (lf 5973352521) (lf 129758144512170) (lf 1335386)))) (node (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (lf 15637815465) (lf 99740291179273090748661770) (lf 876647)) (node (node (lf 927837190347636870) (lf 15033172035) (lf 927837190347636870) (lf 927837190347636870)) (lf 106114751783085) (lf 133605092925651) (lf 68727262249020)) (node (node (lf 3246879176145877778452) (lf 128658296356966) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 66524816023605) (lf 136903762026649) (lf 3244397)) (node (lf 53330676293657) (lf 106115489988768) (lf 8929278099347788546210) (lf 113260167282716))) (node (node (node (lf 110512261111943) (lf 13087719478) (lf 110512261111943) (lf 110512261111943)) (lf 6862972516324592599178) (lf 14027432139) (lf 64329148424243)) (node (node (lf 6493974569610265067656) (lf 13825163342) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 100617462112403) (lf 16443416787) (lf 3326211)) (node (lf 50029859676187) (lf 846779546229620890) (lf 53332555816989) (lf 95667175669776)) (node (lf 319523) (lf 1679555) (lf 128108608413863) (lf 12885426206))) (node (node (node (lf 10403045515) (lf 113262180548666) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 114912858300559) (lf 68727597867061)) (node (node (lf 14161240211) (lf 14362214486) (lf 14161240211) (lf 14161240211)) (lf 3557187605) (lf 14564384967) (lf 3309875)) (node (lf 103914654638235) (lf 68723839311917) (lf 139103053717661) (lf 136349106503696)) (node (lf 1876137) (lf 127008023060679) (lf 1049465172316979368) (lf 12214255651))) (node (node (node (lf 25840603766799) (lf 12885639232) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 101553901283135817486237712) (lf 9298262528114529304756)) (node (node (lf 47832447000599) (lf 128657893703776) (lf 47832447000599) (lf 47832447000599)) (lf 30790016974886) (lf 48934106505241) (lf 3244363)) (node (lf 18144022470673) (lf 106115557073053) (lf 53332488618016) (lf 10201374744)) (node (lf 127005875298439) (lf 14027399367) (lf 1941613) (lf 1876131))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa46148829b1035 0xa4439f828f0e89 0x186430d88c68523 0x24fe20283ce927b) (w 0x2506490861d1059 0x250e30c86271061 0xa341cd49419282 0x24042848786928b)) (q (w 0x18404b49479266 0x252e2cc85c29293 0x1a124a6c517079d 0xc941cd494f8b9a) (w 0x254e0c7858092a3 0x1d5e490847d0ead 0x17d24aac31905fd 0x17824abc3b50772))) (q (q (w 0x120c1e749598436 0x8e414244838902 0x25760fc830e92b7 0x11b42c0495f821a) (w 0x258e165834092c3 0x1eb24b2c28f0735 0x1eb24b3c8f10a7e 0x8e43de4969869e)) (q (w 0x42c185496b8f72 0x185c30f892092db 0x24840fb885092df 0x63c0c5875092e3) (w 0x72c167801492e7 0x1b6e39886da92eb 0x25de0e982b90d92 0x17e24bcc5cd0d15)))) (q (q (q (w 0x1ac24bdc28100c6 0xe5a4bec25904ba 0x7ec2e2497f86a2 0x260e33386529303) (w 0x524c2c1a70f95 0x524c3c8990fe6 0x52c3fbc89d0fee 0x524c4c8630292)) (q (w 0x524c5c8151176 0x523f3c8790fce 0x523fdc7fb1142 0xe323f1c85d0fc6) (w 0x26361d183a704be 0x1b4c1dd86c10de9 0x15642aa83ce931f 0x1ad413183a49323))) (q (q (w 0x143c4a649938702 0x25360fd827e8a1f 0x16b42d783890d61 0x53a4cac1e303ca) (w 0x520a7c1510016 0xcc20a8c3cf0ffe 0x16bc35747ff8566 0xad418249978b5a)) (q (w 0x266e06b811a9333 0x1f8641f87e10029 0xe044cec29f0749 0x210c18c88e2933f) (w 0x7ec18849a190fa 0x210c27c88549347 0x86c0f349a5908e 0x220418c8904934f))))) (q (q (q (q (w 0xa7c0f349a9908e 0x23643f981e69357 0x26b637583ba8fe7 0x26be2d685af0d61) (w 0x205648e881503cd 0x1f124d8c61d1269 0x26d63ea89b38c36 0x26de30e86270ba5)) (q (w 0x1b4a4dcc61b10f5 0x1bd4360c1d30d82 0xa12369c3bb05ca 0x199c34949bb80be) (w 0x26ae15189aa937b 0xdac1d082570681 0x16bc33589a6937f 0x269e0e386930d2a))) (q (q (w 0x27062d485af0ca1 0xd0c4e1c0650681 0x209c11b87fa938b 0x272611c827e938f) (w 0x19424e5c2390bf1 0x16642fb49cd8cce 0x27462cc8654939f 0x1a3a4e9c49b0a61)) (q (w 0x72c18449d58cce 0xecc1f649d7838e 0x276e176830893b3 0x22a44eec619115d) (w 0x7ec4ed89aa93bf 0x185c3e949ab93ae 0x7ec2e349d78faa 0x278e0fd828493c3)))) (q (q (q (w 0x27963e886250f89 0x279e3e286210fa5 0x27a61a8834f0f65 0x27ae435834f0f51) (w 0x27b63d7834f10e1 0x21ea4f7c2370509 0x17224f8c81b0c52 0xd124f9c3b30772)) (q (w 0x524ddc2371376 0x3da4fac7dd103e 0x27de06884cb02c6 0x27e645e862511b5) (w 0x1fbe44a87ef0029 0x239a4fdc2ef01ed 0x193a4fec7a5027e 0xa024ffc5a90b5e))) (q (q (w 0x280e0498a01846e 0x24a2101c1c70405 0xa0a502c61f0c32 0xd02503c1ef0546) (w 0x1a42504c369057a 0xc2a505c5ab0b5e 0x20c2506c10b0592 0x20ba507c9290c46)) (q (w 0x283e507861d0c2e 0x20d641184f91069 0x209c508c62311fd 0x241c2a188e69427) (w 0x99c2fc4a158f4a 0x112430a4a1784b2 0xf242484a198b5a 0x19643444a1b878a)))))) (q (q (q (q (q (w 0x287e07f8302943b 0x1a22510c361072d 0xad41984a238a02 0x289e2848688944b) (w 0xd0c1a382590481 0x28ae39886b89453 0xd0a516c6590fb1 0x3ec1814a2f8692)) (q (w 0x28ce26380f69463 0x1f6a51ac40d0091 0xd5c3504a2d945a 0x1aec35c8000946f) (w 0x1aee15983048d73 0x1a82513c31b144d 0x18043514a398cb2 0x28f632b869e9477))) (q (q (w 0xe6251fc2570485 0xacc1804a41850e 0x29161a483969487 0x7a41814a478686) (w 0x292e143839a9493 0x293618b83190f15 0x1a22527c38d0741 0x16a42ce4a518636)) (q (w 0x19c2fe459d839a 0x18c2fe4a5380ca 0xc641cd4a5580c2 0x29661a7839694af) (w 0x1aca52dc4c90ac9 0x1efa52ec6570692 0x131433e4a5f8632 0x298e07d830094c3)))) (q (q (q (w 0xad41804a658636 0x29a632b86b294cf 0xbd43574a6b8a6e 0x97c1404a6d8d6a) (w 0x85c1404a6f84b2 0x29ce15982fe94e3 0x1ad253ac3490731 0x1cc437d4a778992)) (q (w 0x29e632c88d08df7 0x28a253dc5cb0d15 0x1aca514c3470392 0xa343ad4a7d86de) (w 0xa3c540c83114ff 0xa445404a8384d6 0x2a1618d888e9503 0xf3a543c3570f31))) (q (q (w 0x7841584a898986 0x131420683ce9517 0x2a3e12f8388951b 0x1902548c521079d) (w 0x17fc34e4a938cb2 0x2a5e15a8644952b 0x1a5254cc5cb0d29 0x8ec1424a9b843e)) (q (w 0x2a7e10085c4953b 0x1da63ba87690029 0xeec0008a2b0dd5 0x1aac17a86809457) (w 0xdbc1b6856a9543 0x7560ea80149547 0xc42552c407079d 0xb2c1a34aa78596))))) (q (q (q (q (w 0x2aae1b583449553 0x1a824c7c98f03a5 0x13143574aad8cae 0x2ac633386ae955f) (w 0x2ace46981410f41 0x166a55ac5430d45 0x1141e7459b8b52 0x10041f4404583be)) (q (w 0x159c1e48568956f 0x15a623e85808acf 0xe6255cc4c90c9d 0x13ec2be4abb869e) (w 0x176c28a868e957b 0x2b0629b857c957f 0xc2a561c2cb0ca9 0xc9c0904ac5857e))) (q (q (w 0xffc2e340338066 0x166432743ff880e 0x2b2609e8332958f 0x2b2e2e586570d09) (w 0x14ca566c1a50745 0x12545154acf828e 0x14741e74a2b893a 0x146c5484ad18a46)) (q (w 0x106409f85329523 0x5411681e695a7 0xd0256ac1fd03e6 0x160256bc2f105ea) (w 0x13ec26a4ad988e2 0x14f42994adb81fa 0x29c6538828495bb 0x107c35f86e90e01)))) (q (q (q (w 0xb2c32846bf8002 0x2b7e33485e08e03 0x1a72570c61b1061 0x2b844104ae38a7a) (w 0x16642fe842715cb 0x2ba6159865295cf 0x2ba2575c0ff09a9 0xd241a24ae98cae)) (q (w 0x2bbe08484d495db 0x2082578c53f0af9 0x1b40354af38c4a 0x8d4336861495eb) (w 0x20ac2cc8ae70c9e 0x14242be4af78792 0x2bee29e857c95f3 0x135257bcaf71281))) (q (q (w 0x2b8c4134afd87aa 0x15f257fc56f104a 0x97411f4b018a9a 0x2c0e32a85fd12ea) (w 0x2502579c56f15e5 0x207c57b8b030b32 0x2bfc2144b038fba 0x193c32b866d106e)) (q (w 0x207c57b8b030bda 0xc3a57bc3c90bfe 0xdb45664aff83ea 0x1bd637a83ba9607) (w 0x1712582c3831599 0x2b7c2e18b07805e 0x193c336861503b6 0x2bdc4a083c90b32))))))) (q (q (q (q (q (q (w 0x17fc5714adf9056 0x15fa571c8370cae 0x6342c04af788da 0x2c2e11e89749613) (w 0x2c36168800b047d 0x2c3e1ab81410661 0x2942588c19f0af9 0x6cc1d14a518a02)) (q (w 0xbc016830e9627 0x15c41f6846a962b 0x2c5e277857c87db 0xc24185802b0405) (w 0x2c6e07e84d49633 0xbc0fb8b0b1619 0x1a042eb85c30b8a 0x19542fe82f103ce))) (q (q (w 0x18344a085990c9e 0x2b7c1e784430c12 0x2b7e40f882b0fba 0x1342586c1470a61) (w 0x1cc43754b1d87aa 0x1caa375c3bb0e26 0xeec33186f30e22 0x2c8641a857c963f)) (q (w 0x17f2591c0db0615 0x1854297825d0826 0xc42592c4a50792 0x1a52593c5c9005a) (w 0x18340f34b298bae 0x2cae25f866b079e 0x2cb62eb81f70b89 0x2cbe33582c10ca1)))) (q (q (q (w 0x199c1e784bb0d25 0x1bbc1dd4b318c12 0x2b7c5988ae28ddf 0x2082571c82b103e) (w 0x38459285710c36 0x16642498ae30ca2 0x20dc29e88311282 0x20ac40f8adf1662)) (q (w 0x170c2eb8b2a95c7 0x1407083e90ca2 0x2b9c2144b258b32 0xf2430a825d0bfa) (w 0x15bc2b68b25094a 0x25042cc8ae3104e 0x20ac40f8adf1662 0xfa2571c8250fba))) (q (q (w 0x2b9e2e185c5005e 0x1722592c3e50b91 0xcca4acc5c312b2 0x20d42684b2b828e) (w 0x2b7c24984e51046 0x1664571895907a2 0x2b7a598c82b1282 0xcdc1684b3389ca)) (q (w 0x185432885fd0d66 0xf2425f84bd0852 0x7740ed830f094a 0x86c0018005005a) (w 0x15bc57383e90bc2 0x2b7c40f87dd1666 0x25042cc8ae312b2 0x2b7e59888271056))))) (q (q (q (q (w 0x14c2571c53d0a5d 0x14f42bf4b318276 0x2cd610d85de9667 0xb043294b378d2a) (w 0x1bcc1dd4b398cd6 0x2cee29e88248de7 0x193c32a82f10d01 0x2cfe0c4857c967b)) (q (w 0x14ca5a0c1090601 0x1a42144b438282 0x1a725a2c5f70bea 0x15fa5a3c6030a82) (w 0xd241d04b498a6e 0x2d364c886ae9697 0xb340ed85e1153d 0xf944ba8015047e))) (q (q (w 0xcdc12c823e953f 0x256454f8ae4969f 0x1a440f882b0fba 0x193c32a89cf0cd2) (w 0x250456f85990bea 0x206c1a8832e953f 0x95c11983a11032 0x20ac3ee85d703ce)) (q (w 0x206617882b3044a 0x5459482cd0401 0x1714573802f09be 0x20dc59e88190b86) (w 0x1a45a7864f0d6a 0x11043ee89cf0caa 0x207c54f83cf0842 0x2b7c2cc85f51056)))) (q (q (q (w 0x4fc29847dd9282 0x2a7e18b839a9033 0x2b96185802b0611 0x27ea2cec3b90b39) (w 0x7342cd49fb81a6 0xb5e0e582d68b37 0x1292100c1c70401 0x16bc33e44a5876e)) (q (w 0x19fe2d7867e8cfb 0xfba2cfc1cd0b3d 0xecc1f443ef8766 0xb560e582d487d3) (w 0x90a11fc1c9047d 0x72412042438392 0x10a61da84288483 0x812253c3b7094d))) (q (q (w 0x72c16c4205838e 0xfae1d983ea85b3 0xb4a33dc5af0cf5 0x72c16842d38396) (w 0x1a062d7868085a3 0x10aa122c1c90489 0x16b4309442b876a 0x17762d585dc8c27)) (q (w 0x17822efc5ab0bbd 0x16b430a45e18b56 0x18462d686108c2b 0x2a32540c3911501) (w 0x16bc5304a8d8b5e 0x28fe0e48a3e94c3 0x2a8255bc3b3156d 0x7041144aa18992)))))) (q (q (q (q (q (w 0x174e2d185d28453 0x107a331c5a70cc5 0x169c332441f875a 0x19862d386608ccb) (w 0xae215dc1c30575 0x70c15b42b98386 0x181e2d28606856f 0x165a1ecc3ab07b1)) (q (w 0x168c4db41c5838a 0x26de0868afe8b2f 0x2b524bbc1c312ed 0xeb435f4ad58392) (w 0x28ae1d78a2a8d7f 0x257fc4fb15d5 0x1b240e940018d7a 0x1b2636581d28d7b))) (q (q (w 0x74a365c6cd03a5 0x1b440e946cd8d9e 0x1b3e37683ba83a7 0x18aa1ddc6f10775) (w 0x1c9c31546d18e46 0x1bb639887128c57 0x1bf2378c7310ded 0x1ccc36446f78e66)) (q (w 0x1b3e39986ce8d93 0x1b2a37ec72f0e29 0x1cbc37746cb8e5e 0x1b3639286cc8ddf) (w 0x1c1a1ddc7250775 0x1c4438547078e22 0x638880008e17 0x1b82379c7110de5)))) (q (q (q (w 0x71c00a46e18dd2 0x7660ec8014838f 0x520e6c1cd0029 0x72c00a41c98392) (w 0x75e0eb80148397 0x52374c7e90029 0x1edc00a47118ffa 0x1c5640180148e27)) (q (w 0x52391c80d0029 0x1e4400a47259012 0x1cbe40880148e4f 0x52398c8050029) (w 0x1c0f340158e7a 0x3600681e6800f 0x79a008c01103cd 0xec40e241e78fd6))) (q (q (w 0xee42cd41c58b42 0x167e2d4859e8b37 0x732399c5af1541 0xea437441cd8772) (w 0x1ba645187108753 0x1c4a0f3c8a503cd 0x22a438a47118f86 0x1c5645987228e27)) (q (w 0x1c9a391c8af0e49 0x22dc39747258f3a 0x1cbe45587308e4f 0x2b6200ac7490029) (w 0x13cc3794731831a 0x2bcc41644f389fa 0x1d2608484d68e7b 0x3840e583e70949))))) (q (q (q (q (w 0x86c18582008f23 0x36c07083e90b92 0x10a41e484a5000a 0x1a42b6856f15ce) (w 0x1cf42cc89cf0bea 0x1cf640f8adf0fba 0x19423dbc0210405 0x1c0e547e981c2)) (q (w 0x1fa425247eb801a 0x19412047e98c9e 0x200e032814c8ffb 0xd441cc48058686) (w 0x20360a383309013 0x134a408c38d0745 0x12f455c482d81fe 0x194425f86549147))) (q (q (w 0x2ae619283969543 0x2b6635982670c25 0x2ad2579c35f0d81 0x18844104ab586ae) (w 0x1cf639e882f0ade 0xc3a417c0db0949 0x1c4fa4b4f83fe 0x194a5a8c00d0022)) (q (w 0x2d561598b538926 0x1ad25abc2b30615 0x126c40c4b5986de 0x2d7618d868696b7) (w 0x14c25afc63f0a61 0x2d7c5874b618282 0x2d7e0a083570d42 0x2d8e28080fd09a5)))) (q (q (q (w 0x1aca5b2c3610d41 0x97430a4b6786f2 0x71a5b5c5fd16d3 0x195c3204b6d804e) (w 0x181c379872096df 0x174a5b9c25516e3 0x2c725bac6c90e36 0x12409a4b1d8936)) (q (w 0x2de6300869e96ef 0x263a51bc543146d 0xaba301c6050c06 0x18161d383a304be) (w 0x1a4a56ccad90d5d 0x150c5af4b7b8cae 0x4fc2a1853096bf 0x2dfe17a867c96fb))) (q (q (w 0x5e40ba80d101e9 0x1abc5bf86b49703 0x2d464158b5096ff 0x174a5c1c1990af9) (w 0x15841e74215842a 0x7dc1874b858abe 0x2abe2618aae970f 0x181a5c4c6590d39)) (q (w 0xbc41a1471f8e3e 0x1bae37581c49717 0x206a5c6c4930a61 0xf7c2e14b8f8706) (w 0x2e4e2cc8b3c9723 0x198a5cac5990be9 0x193a5cbc68b05ce 0x1a125ccc66d093e)))))))) (q (q (q (q (q (q (q (w 0x19bc3284b97972e 0x1a1410a86889737 0x2e761558b50842b 0x2e7e377870d0aa1) (w 0xd7c34f82510731 0x2e8e0c783969743 0x2b7c12e83c30c29 0x2b7e2cc8b950bfa)) (q (w 0x2e962e484030b89 0x2e9e1a383770481 0x2d125d4c36f0689 0x2d162cc8b950882) (w 0xb525d5c6490d61 0xd1c1a28bad85da 0x19bc1628650975f 0x2ece0a583449763))) (q (q (w 0x8cc30a4bb5847a 0xd125dbc5fd0bea 0xb2c1844bb98466 0x4e406780f69777) (w 0x15342bf4bbd826e 0x17f42268b68977f 0x1b541144b698bea 0x11bc2bf46d58d96)) (q (w 0x170c01782009783 0x13bc3494bc38b8a 0x145428683ce978b 0x2f1e2ea85c28a1b) (w 0x2b9a5c8c5d51721 0xf3a5e4c5c30802 0x19fa5e5c5270a3e 0xdec5ce4bcd85e2)))) (q (q (q (w 0x2e7656683a706fe 0x111e2618447127d 0x1ad249fc67f0d25 0x1a425e7c60b142e) (w 0xddc35a4bd18cea 0xdcc3594bd38c16 0xb525ebc67517ab 0xd045ecc34501ba)) (q (w 0x196e32d864097b7 0xd0a5eec2c90621 0x1ad25efc371057a 0x4da5f0c60b070e) (w 0x19d45a84be38082 0x177c0ee867e97cb 0xe141c38b5097cf 0x2fae30786b497d3))) (q (q (w 0x14dc29f8be10f25 0x2fbe0168ab697db 0xd025f8c66b0d25 0x1e4a5f9c2cb0466) (w 0x14dc29f86b317d2 0x2fd613386b297d3 0xd0a5fbc10d169d 0xb143294bf98596)) (q (w 0x1c405f4bfb8cd6 0x2ffe12f834097fb 0x2c62600c36b0741 0x16645c84c038596) (w 0x301610f85de9723 0x1342603c3e30b85 0x10841e74c098936 0x303612e823e9817))))) (q (q (q (q (w 0x107a607c209131d 0x199237dc9ad0df6 0x3046320864705c2 0x1bba609c673079d) (w 0x1b440e284790cb6 0x107c37f86f70dfa 0x14bc298842f00a6 0x1ac2029c81d1052)) (q (w 0x714608441f8c16 0xeec37987290e2e 0x1b4627d882c8cb7 0xd0a029c0530afd) (w 0x1bf617886f785ea 0x276401680230269 0x134400d83d88047 0x18245bf401b89a6))) (q (q (w 0x1b3c37c46ff879e 0x1ca61e285648e2f 0xa6614a82990d81 0x1a72416c36f0681) (w 0x2e3c3c94c118c5a 0x305e25083ce982b 0x198260cc1a90745 0x2a2260dc6f30e56)) (q (w 0x172c2e34c1d8882 0xbac2598c1a983f 0x3086334864e8967 0x12ce35184b30d39) (w 0x14ba611c68d0fd1 0xf242944c258826 0xbb41684c278786 0x30ae16783469853)))) (q (q (q (w 0x14a616c3d109a9 0x208c412849b0b62 0x178c57088210ae2 0x30be0a286fa80a7) (w 0x20dc41380531281 0x1e4a029ca0f1066 0x1dac39f881b173a 0x6240c6818f0306)) (q (w 0x209c029873f82f6 0x124c3ee40538f72 0x1a5420985d50a5e 0x15f4277894115be) (w 0x15c45908a0f104a 0x30ba56fcae11042 0x2c862978531085e 0x14e4138adf00a5))) (q (q (w 0x206c56fc17b0745 0x1cfc0294b9d831e 0x15fa029c7b9104e 0x15f427b84f11642) (w 0x2b8440e88290bc6 0x1cfe4118a0f0936 0x20ca590c2b30c8d 0x20943dc85710e7e)) (q (w 0x20d239fcae11042 0x15c42be84ef137a 0x14c39f8ae11042 0x30545ce473f904e) (w 0x14c39f818f0306 0x171a029c8270f72 0x20da39fc1ff07ca 0x2cee02988271676)))))) (q (q (q (q (q (w 0x2b8441085711045 0x170c2058958982b 0x26b4378801a985f 0x2b8440e88291863) (w 0x11e42c04c338936 0x16c429c853b1866 0x20cc4128c151062 0x1912619c82700a6)) (q (w 0x11e46184c358cae 0x30cc4a04c318b02 0x2fb45f28be89867 0x209c0298b29141e) (w 0x30cc27788351282 0x209c4128c15099e 0xf6c5e34be59676 0x2fa610b8200978f))) (q (q (w 0xbc42e1821b16a1 0x195432783db174a 0x30c23eec5990fba 0x20a42d887dd0926) (w 0x2fb429c853b103a 0x14c59d8be51062 0x25045708821104e 0x208441285711046)) (q (w 0x1cac5cb47dd95c2 0x1f7450748298de6 0x26f42b888348fbb 0x1f7459d8be509de) (w 0x1f765708821104e 0x134a418c3c90c25 0x2e3c5ce48358936 0x14fc3c987b9031e)))) (q (q (q (w 0x209c3ee8b3b00a6 0x2b84410856f104a 0x1e4e4ba834280a7 0x1bfa3eec0fd1069) (w 0x19d434946ff9322 0x2cee33a86b2904b 0x1aca5a8c6090d5d 0x19bc3584b8f8cde)) (q (w 0x2e7613186b0972f 0x19fa5dfc47d177d 0x2fb63488be5898a 0x1da60ac54d0d41) (w 0x11f42bf4c31888a 0x30de2cc89589867 0x30e601580db038d 0x30ee3ca8af11089))) (q (q (w 0x14fc42b83790f29 0x8ec2fc4c3d8a7a 0x310611b8344987f 0x93c21c84b50da5) (w 0x12d60ac8157041a 0x2152369cb010f29 0x14fc2bf4c43864a 0x311e11c8346988b)) (q (w 0x17f2624c0650391 0x14f44224c4b8b32 0x173c2e88602989b 0x313e14d83988ba3) (w 0xa02628caf90ed9 0xa3c1cc4c539482 0xc7c1ad839698ab 0xe5c17386a098af))))) (q (q (q (q (w 0xa2c35e42e786b6 0x5140004c598512 0xe0c3ca4c5b8286 0x31760c781831076) (w 0x317e2ad8557079d 0xe5a630c53f1705 0x74a631c34b063a 0xe62145c2890516)) (q (w 0xbb41a34c658302 0x343f04c67868a 0x2142634c84b0022 0x6342b44c6b8c36) (w 0x1eec637c74118db 0x187440b88410122 0x14ec341865a98e3 0x21145bf849b0a72))) (q (q (w 0x11ac2b885ed1086 0x2104424883d18e2 0x185c42786190a6e 0x252c2e1885310ae) (w 0x186430b884d109e 0xf142778c4d10a2 0x1014200840b07e2 0x11f42bd465b98d6)) (q (w 0x205c048874116ff 0x9e45f44c4d8c3a 0x31344284be9804e 0xa9c0634c4d9082) (w 0x18743a0883b102e 0x21440bd818d031e 0x13bc62687bb0afa 0x196c635840d080a)))) (q (q (q (w 0x313630b88508cb7 0x18644284c71909e 0x196c2b7884698e7 0x31a232dcc6b1082) (w 0x12ec3274c69800e 0x31bc4234c75898a 0x11ac2b780910f76 0x210430e88170842)) (q (w 0x2446374c778c36 0x211c3dd861d102e 0x31e630d88410ade 0x17c41c28a7118d1) (w 0x1e5455786b317c2 0x212c29e853f10ae 0x31ee42284c50986 0x1d0463ec2a7074d))) (q (q (w 0x5ec0c7818d1076 0x31e42358c7b0afa 0x205c2b787bb108e 0x13bc63b83cf0c3a) (w 0x31c441f884b0cb6 0x31de428861b1082 0xd1263cc08d0505 0x15bc4204c7b8472)) (q (w 0x16742fe4c7f98d6 0x320e2cc8c749903 0x13bc3598c5d0b01 0x20fc425844708da) (w 0x15ec29e8857098a 0x1eec63f884708da 0x214262ec4ef18ee 0x20fc1e7848118de))))))) (q (q (q (q (q (q (w 0x31dc32d84ef1096 0x31743dd8c6b1082 0x31764228c7f108e 0xa12637c4bb0949) (w 0xa1263bca71040a 0x8ec642c5fd0b82 0xfb44288617109e 0x317432d883f08c2)) (q (w 0x1aca230c0930006 0x118c2304c8785da 0x3024422446198ba 0x2142645c8531913) (w 0x323e40b8c8d8c3a 0x13bc604446188c2 0x32464218c5d07a2 0x322a649cc731099))) (q (q (w 0xf8c42183d1172a 0x214c64488429917 0x32261f183d10b32 0x19ac2e281f30021) (w 0x302442987e90d1a 0x212c2b78845184e 0x210c1e483d109de 0x31741f287e107c6)) (q (w 0x322c3068c8908c2 0x214430e88170842 0x118662e84ef1926 0x15c44298c911089) (w 0x31746418c9298bb 0x20fc425865b079e 0x28fc142446188c2 0xe14359465b8506)))) (q (q (q (w 0x11862308c70947f 0x210262ec1f30b89 0x11862308c6b98d6 0x1e52417c4bb105d) (w 0xb141a04c8995e2 0x17dc22184289917 0x212c6344c918bfa 0x325615583a698d3)) (q (w 0xd0a64bc37b0745 0x5240b94c99859e 0x2441414c9b86f2 0x5d40688178993b) (w 0x97c13186b4993f 0x328e10d82049943 0x2dae5ca859916d5 0x3296162866b0ca1))) (q (q (w 0xd02653c1f304fd 0x1da654c34501ba 0x32ae0b8817304ca 0x1e3a656c4190a65) (w 0x2f9c3494caf832e 0xbc416a4be78d2a 0x32ce5b7868e9963 0x72a524ca490b91)) (q (w 0xbc41684cb581b2 0x2eba65bc6550c9e 0xa6c4044cb9846e 0x32f60fd830e9977) (w 0xa1265fc1e90609 0x802660c1c9038e 0x8062e185c90436 0x185255dc1951575))))) (q (q (q (q (w 0x30342fa4cc3889a 0x11f43a64c0d8bfa 0x331e4d0839a998b 0x1592664c5df0d21) (w 0x1acc3588ccb889a 0x333e3288339199b 0x2462668c2f10d21 0xa3c54f4cd39416)) (q (w 0x16ac603890899ab 0xbc43584c078b52 0x974134806a99af 0x336e133861499b3) (w 0x337601380290b91 0x263a5d3cba70685 0xa341cc4cdf86be 0x17ec19b82d099c3))) (q (q (w 0x1abc358844105da 0x14343f445fb8c12 0x193c07085fb076e 0x334c63a86670ca2) (w 0x17ee33386930d06 0x110e2fb84430bf9 0x31d432784d90fd1 0x204043873899c7)) (q (w 0x1f1403f874a8103 0x42426940818102 0x339663a87e8810f 0x1d12673c1790299) (w 0x33a644087bf031a 0x1a4a675c61d1115 0x336c1a24ce399c6 0x223266dc4430bee)))) (q (q (q (w 0x1c52676c75d054e 0x33be48a800d000e 0x33c6151829f000d 0x33ce151829f0fd5) (w 0x33d613f82590485 0x1f8a67bc7cf0021 0x33e6434800d000e 0x33ee00680070fed)) (q (w 0x1c0e481c704fd 0x3267ec1e7001a 0x1a67fc7110f9e 0x33de67b8cff0f9e) (w 0xa0413f805f16d9 0x33e60088cf896db 0x16a42d783cd0fd1 0x34060f381c899ff))) (q (q (w 0x33f2681cca916d9 0x340c1a24cfd8022 0x33f4682c22b1a07 0x1912683c7c30f9e) (w 0x132433e4d098936 0x343635a8d0b8d62 0x1c00680110fcd 0x150c34e4d0f910a)) (q (w 0x344e24d86409a23 0xd0a68ac4710afd 0xc268bc34704b2 0x2e941f44d1987ca) (w 0x34762cc85c89a37 0x347e44383d510f9 0x2f4a690c5990b89 0x342e1bb860b1a16)))))) (q (q (q (q (q (w 0x2f6a691c3d10b91 0x12f42524d2586ee 0x19f2694c6531a4f 0x11343094a7794ee) (w 0x34b635986b11a57 0x196a5facbf50d5d 0x17da697c285045e 0x34ce1178d318c16)) (q (w 0x34d61158a6f0689 0x232a33dca770cf5 0x1eca53bc47108fa 0xc4269bc53d0a7e) (w 0x14243bd4d39838e 0x14fc3cb4d3b91ea 0x7e41884d3d90ca 0x350657887989a7f))) (q (q (w 0x2be26a1c2310689 0x153447b4af98a9a 0x23326a2cd370f46 0x35142be4a7994f2) (w 0x352603083449a8f 0x1e26a5c6670d61 0x353605f80c70896 0x28ce09b8a33025d)) (q (w 0x28aa6a7c3690745 0x34aa20dc41b082a 0x28ae35986b10472 0x441b482c3067d) (w 0x34ae13b829f0546 0x32426a8c47d1665 0x8e42fe4d538472 0x2d4e32b8b529aab)))) (q (q (q (w 0x194a50acd451429 0x129264ccc9901be 0x7f41414d578ada 0x31e60f88c789ab3) (w 0x8ac11b81c919ee 0x2240e34d5b8f86 0x356c140827f011a 0x12241e74d5b8f86)) (q (w 0xac1414489890e 0x357e65a8d5d804a 0x341a6b0c30f0612 0x99c13181db03c2) (w 0x1a4c2058b349ac7 0xf1459b4d658d22 0x2cde6b2867f098a 0x123624683c3091d))) (q (q (w 0xbd456b80650685 0x98c13f448f85e2 0x1841214d6784ba 0x19242ce4d698506) (w 0x35b602181309ad7 0x1ac26b7c36f0741 0x191a6b8c67506e6 0x32640a64d738936)) (q (w 0x35d61a0834300ca 0x26d26bbc53d0f91 0x10044a54d798ae2 0x2c6064d7b8816) (w 0x33dc0fb81f305a2 0x193c32a866b1616 0x1342585c5990f86 0x110c2778b0b0926))))) (q (q (q (q (w 0x2e5430687c70b32 0x1f3c64183cf0842 0x339434685c50f86 0xf941f183d10b32) (w 0x2ca467b44d187b6 0xf243f44ce58cd6 0x2cb467b4d7d8b32 0x35f45b585fb0582)) (q (w 0x19440708711084e 0xf8c2cc84d119ca 0x108460b44d187ca 0x97411a8b950e22) (w 0xf943e787c309a2 0x128438844d187b6 0x17f42218427079e 0x16643e787c309a2))) (q (q (w 0x1712268c3db07ca 0x2c2c67b8c178bae 0x110c2108b950c1a 0x193c334866b079e) (w 0x16643e787c309a2 0x1e3a268c3db07ca 0x37c3e481771a22 0x1fa432b868105ea)) (q (w 0x1f6c59e84a501aa 0x17fc22684510c12 0x1f3c1e48421172a 0x18743ea4b0b8b32) (w 0x8ec688c7b919cb 0x128438884270bfa 0x5dc3c74d7d8b32 0x185455a826904ce)))) (q (q (q (w 0x2f0a6bfc7db0bfe 0x76c1178d818bc2 0x171410f82829b07 0x33dc11f81f31b0b) (w 0x1ef46bf89cf1b06 0x1c444ba82cd01ba 0x1f245b58465084e 0x193c33884cd0cda)) (q (w 0xf3c4518aa11afa 0xf941ed84d11616 0x16643e787c307c6 0xfa400284a487c7) (w 0xf8e1f189b489a3 0x273a585c30f05a1 0x2cb467b860b12fa 0x199c2fd86510582))) (q (q (w 0xf0c5b54d7d8b32 0x19ac6bfc66f0bc2 0x80467b82c10ca2 0xc034823b046a) (w 0x252c2cc85c90436 0x7f4388423587c6 0x193c328823f01c2 0x8fa6c1c66b194a)) (q (w 0x384162871103fa 0x35fc6c3c64f0ca2 0x9742f88cf71b06 0x252c2cc85c90436) (w 0x1eea6bfc23507c6 0x2d763ec81ff16ba 0x30bc5ae81350ec9 0x252c2e582010042))))))))) (q (q (q (q (q (q (q (q (w 0x30e418582f70cae 0x19bc3e78671167a 0x360c6c382f10f86 0xf8c2e4823503c2) (w 0x26140b945cb8b32 0x50429b853d0f1e 0x29443b285350a5e 0x128c06f87c90f8e)) (q (w 0x9ac0fe896b0e22 0x30e418587bb0b96 0x19bc59e87db0926 0x19c417882f505ee) (w 0x360c6c387d90cae 0x17243e787c303c2 0x104c11a83e30b32 0x1ad211acd7f172a))) (q (q (w 0x8bc68845cb8a6e 0x172410d823519ee 0x8d61f1894b0b32 0x4d43b2831b05fd) (w 0x7a413582010056 0x26d24c2c7bb0b92 0x1ee40fe8711084e 0xacc16082ef130a)) (q (w 0x33dc207866f0ca2 0x182c3ec85e1185e 0x172410d87cf1afa 0x17dc2fe83e31296) (w 0xb424c2c599046a 0x2d760f081fb1ac6 0x19445ae861d0f71 0x86c2f083c50d02)))) (q (q (q (w 0x1f541f1894b0b92 0x2614221861503c2 0x26162cc82350bee 0x17541e7866919c5) (w 0x8d422183e31296 0x26143e187cf0b32 0xf143348c36930b 0x2cf42ea83ce96bb)) (q (w 0x193c67b860b16ba 0x1f3c3e180e1058e 0xf8c4a585c90436 0x166411a84430bee) (w 0x182c3404985930a 0x19bc30a4b5d99ee 0xf3c2ea8b5d03c2 0x110c4c286511542))) (q (q (w 0x172410d82350bee 0x1f0c2cc83e31296 0x19c0a942358f9e 0x13e434a87d887c7) (w 0x14043b6498589de 0x101c2f04b5d90aa 0x23ec27c8cd2985f 0x13e4280877c9ac7)) (q (w 0x1e2c27d89049afb 0x14243bc4d7f9afa 0xa8c1d34d8391aa 0x192c07082d69b0f) (w 0xf242454d8985e2 0x360c4714d8b878a 0x14fc5b04d7f9afe 0x1ddc27d88bc9b1b))))) (q (q (q (q (w 0x364617883089b1f 0x364e47f84fb0f09 0x365614f83810741 0xb5a030c06104fd) (w 0x365e187830901b2 0x69439c8bbf0f1d 0x33da5dfc17b035e 0x25ea6ccc37f06f6)) (q (w 0x184141497b8476 0x366e228807680c3 0x5cc0bc86b500b2 0x87c10d82829b3b) (w 0x368616183429b3f 0x368e27786951afd 0x16a42cd81f319f9 0xd1411b8cb49b4b))) (q (q (w 0x6843e54da78686 0x2b5a4b9c9730e72 0x60c5784da98472 0x36b602e80789b57) (w 0x1226d7c677079d 0x4f41984db1803e 0x4e26dac3571b67 0x195c17c4db781de)) (q (w 0xcc435080e30566 0x213a071c35702ae 0x2f2c6db4db98c46 0xf0c1e4852a9b77) (w 0x167e1dc859e9b7b 0x20ba61cc3b71871 0x17461844dd89ba 0x2cd62d58b349863)))) (q (q (q (w 0x33a2570c62915c1 0x69464b4ce992e6 0x37060d78c949b7f 0x30726becd7d1b05) (w 0x443f54c1d876a 0x34fe0898d3e8fd7 0x342a3c8c3b70f21 0x27fc59e4d0b83c2)) (q (w 0x306e2d38c1a967b 0x359237dc3ad0df5 0x6645804d659416 0x36ee0f28dba9b07) (w 0x1742301c5a50c05 0xc04e45d18b46 0x1408c409b8136 0x1a4214409d822e))) (q (q (w 0x1faa08bc5f50bee 0xb3c64c411983ce 0x32660058cb88fd7 0x10aa55cc19f1571) (w 0x21a467c4cb980ce 0x2a84340865099f3 0x37162a18a389b87 0x252c2cc8b0707d1)) (q (w 0xbc2df8ca2960f 0x371e1be83a09947 0x372646884710ec1 0x1a46e5c25d0485) (w 0x1846e54dcd8be2 0x16b408b4dcb84fe 0x16a46e8c3cb1b9f 0xb5c00282029ba7)))))) (q (q (q (q (q (w 0x375e012830e9bab 0x19526ecc1fb1ac9 0x37641874ddb81be 0x377e0328b6c9bbb) (w 0x37862e28ba50bc1 0x8fa6f1c8a30fd1 0x37962fb85f500d2 0x23026f3c4cd01e9)) (q (w 0x14d2239c75108e6 0xafc1844de98936 0x37b66cc83a29bd7 0x37be2fb84430c29) (w 0x34660c0111981 0xa7c15181e719e2 0x3400887129be3 0x33c6151829f19e2))) (q (q (w 0x1c00680110e4d 0x17226fac9191be7 0x20d446a4d1b9a36 0x37e64818df791ce) (w 0x37ee470865911c9 0x6da6fec0d70299 0x10ac2354dff82c2 0x2440614e018786)) (q (w 0x381602f83449c07 0x381e1b5836919f9 0xd0a704c0d70685 0x78450487fd8ffa) (w 0x43c1854e0b86d2 0x383e12e83409c1b 0x4fc708c54313a5 0x385601681149c27)))) (q (q (q (w 0x300e60182171775 0x246448a86591239 0x3866002814c9c2f 0x1c00680110399) (w 0xaf408c4e1b8b52 0x387e00881c69c3b 0x191a710c29f1801 0x19644984e238b2a)) (q (w 0x9d41d04e25926a 0x1b9636686e49c4f 0x532714c2a30741 0x38ae654834500ce) (w 0x340a716cb5d1085 0x7f42ce4e2f8472 0xed41df8bb69c63 0x17042354e338772))) (q (q (w 0xaac67b4e359432 0xe8c1d3836b06d2 0x38e621385fc9c6f 0x1ce271dc1f70b39) (w 0x1efc0bd81971c6e 0xdd41a241978332 0xcfa71bc3471c3a 0xa1271ec371057a)) (q (w 0xaac70e4e3f811a 0x6a41d24e418552 0x2eec015830a9c87 0x38741854e458596) (w 0x392601581f51c8f 0x452725cd7f0af9 0x140441a4e4d89c6 0x3434418867c9c9f))))) (q (q (q (q (w 0xf9c2e348319a5a 0x17f43094e518b36 0x375e0138dd69ca7 0x101620384050d29) (w 0x19fa72ac3dd08d5 0x29ba72bc2cb057a 0xa1272cc34700be 0x52c71e4e5b83f2)) (q (w 0x396672c83409c7b 0x9fa72ec25f00c1 0x35c1a34e5f9536 0x398e164830b1cc3) (w 0x256a732cb8d0ca5 0x98c2fb4e6794aa 0x140450e4e699bde 0x39ae088830a943b))) (q (q (w 0x3872736c1fb0611 0x39be185830f03ee 0x346a738c3370741 0x2bec3e44e7383ee) (w 0x14c45a986a09ceb 0x2fb65f6869496a7 0x1e3a73bc2a3194d 0x1f420cbc36d032e)) (q (w 0x13e42be4e798c32 0x1a4a73ec7c71cf7 0x2ab62be84ef155a 0x2ab43ec85711cf9) (w 0xd240cb8bc10f8a 0xdbc3ed87cb0a9a 0x65e3ea836d0f1e 0x39f63eb82350fa5)))) (q (q (q (w 0x39da73fc5d717d9 0x13f43424e778472 0xe9a27ec6030ba2 0xc6c50f45d18366) (w 0x287e1b983428c07 0x1da25b2c65916c9 0x1c3c0800d0022 0x13c44c74e818f02)) (q (w 0x10ec129821307fa 0xe641cd89530afe 0x1cba053c0a5014e 0x2434008800d000e) (w 0xff60f7830e8427 0x72221dc22b1951 0x1fba741c011000e 0x2314008800d000e))) (q (q (w 0x189c311891e9d0b 0x3a2609e87a29d0f 0x239a745c6670d21 0x3a22746c8c10832) (w 0xdbc3584e89828e 0x7a4112827e9d1f 0x42407d87789d23 0x4400387fa9d27)) (q (w 0x51c3c74e95801a 0x3f44214e978282 0x1d4274cce930eda 0x5274dc1850312) (w 0x23ec74a4e9d801a 0x4400387129d2b 0xe8a74fc909001a 0x446774ea186fa))))))) (q (q (q (q (q (q (w 0x3a9628087dc9d47 0x3a9e007801302a5 0x34c2754c1090605 0xf440184d318466) (w 0x3ab612f827e9d57 0xe5a757cc551201 0xc3a758c317030e 0x114430a4eb39c92)) (q (w 0x3ade30e89009d6b 0x38240e34eb9904e 0xc2c01582f5091e 0x1e9275dc2f10612) (w 0x3af64738acd16fa 0x3afe19982710605 0x5cc0b780730ac5 0x2a5e24d8a969d83))) (q (q (w 0x2402761c6191201 0x1cb2762c8ff0c2e 0xb8415c86610dc2 0x16bc2d5868e8dc3) (w 0x2a0c148888a8d1f 0x18a431188c88523 0x3b1e00582d09507 0x314060821d0559)) (q (w 0x1e0c0c387d09d93 0x3b3615383a49d97 0xee41db83c11679 0x3b4616586529d9f) (w 0x482769c2a90749 0x3a6453340198032 0x185c46f4ed59086 0x2f8476cc8dd1daf)))) (q (q (q (w 0x3b760fd8d669db7 0x1bca76fc1f10505 0xd6c5794ee18a8a 0x3b8e14c872c95e7) (w 0x3b9615082a50fe5 0x3b9e2a485450de9 0xc3a770c5491dc1 0x18f46cb4ee9821a)) (q (w 0x3bb60fe8b249dd7 0x37822e7c5cf0de9 0x3962777c5c51b3e 0x5244c34e59846e) (w 0x3bce2098ace9de3 0x1d3277acba5079d 0x166446d4ef78122 0x3bee11789ce9df3))) (q (q (w 0x295477ec23b0501 0x3c0604982809dff 0x346a77bcef71179 0x25432d4f0399ba) (w 0x3c1e04989869e0b 0x3c2646983511655 0x305a785c5250d25 0x3c362cc8c1783e6)) (q (w 0x1de238fc6cb0e3d 0x237a787c8431d62 0x3c2443e4f118c32 0x27e2784c2250f8e) (w 0x3c244304f138ade 0x17fc51e86509e13 0x3c561a889cf0b32 0x3c545d18f1311a9))))) (q (q (q (q (w 0x21f44d083510f8e 0x3c5621085f89e27 0x234a788cf1111b5 0x28f46714f1795f6) (w 0x3c444e785990bfe 0x237443e83511e26 0x3c4e40688d2947b 0x3c6647082b506a2)) (q (w 0x21f278dc56f11a9 0x28f43e388431e32 0x32ee0c58cba947b 0x21847848ed71479) (w 0x195455084a4947b 0x3c2618c897e9daf 0x22f478cc61b11bd 0x2e365c686549e3b))) (q (q (w 0x14f45c685991db1 0x15bc78e4b8d828e 0x2e34790c8d51e3f 0x21843e388d31e22) (w 0x3c8e0d283a6971b 0xc0a792cd69194d 0xe9a793c3331d22 0xfdc37d4f29835a)) (q (w 0x17ac22b842f0932 0x14c42be857f00aa 0x235c29e833515ba 0x3cae0a38843056a) (w 0x21840a38a251085 0x1e840d683a29e5b 0x2354796834906ae 0x1e82795c8611e56)))) (q (q (q (w 0x3cac4694f2d9b66 0xa7c3f94f2b91c2 0x3c8e7918dbf0546 0x2e34795cf2b0f8d) (w 0x3c6c45e4b8d947a 0x237c3a6861b031a 0x3c8c3bc4f1b854e 0x3cbe0c181890f42)) (q (w 0x5ec3e38f1b074d 0x3c4a51eca3d171a 0x21f41a88a3d0566 0x7a44aa4b8d90c2) (w 0x2e365c687c69e63 0x18aa082c1050d71 0x11f425986f30bce 0xfdc2828d7d0b62))) (q (q (w 0x3c4422a857f085e 0x15cc29e8acf15f6 0x9ac46b889711a6 0x3c8c3bc8f2f0aea) (w 0xa9c72145058f8e 0xd24282874d0c57 0x1f1c6da87a11e26 0x218451e82b30c7a)) (q (w 0x2e347978f2b171a 0xd2478945058f8e 0xacc43081ad0746 0x23543e38b8d147a) (w 0x36d43d045058a0a 0x28f415988610a0a 0x348446d45058f8e 0x237c30b861911ba)))))) (q (q (q (q (q (w 0x1fca51ec21f042e 0x237a5c6c385070e 0x390e43e83990536 0x237446d860b1df5) (w 0x3bee46f86170c32 0x3cae14184690b91 0x237446d81f30b32 0x186c30b8619117a)) (q (w 0x11345e54f3391be 0x199c3498d4b0d66 0x390a79ac39b1342 0xa6c79a4e438692) (w 0x68c3a68e4311be 0x239443e889911b2 0x9840b74e438a0a 0x37c3f980e91e6b))) (q (q (w 0x166432a8b9b1dae 0x185c30c88dd11b6 0x28f651e8b8d11be 0x186446d85991735) (w 0x1ac42b088df0c26 0x3bec3f9866f0d66 0x239451e8f33171a 0x51c7324a3d8a0a)) (q (w 0x28f67218a3c9ccb 0x2682721cbc50af9 0x236c1cb8599139a 0x21f430b861911ba) (w 0x14dc73288d29e6f 0x239479b88de9ccb 0x1e8443e834f0a0a 0x2a7a51ec861147a)))) (q (q (q (w 0x21f279bc843050e 0xc5c1cb4a45948a 0x238a79cc8430ef2 0x210c32b8667144e) (w 0x1aca513c8d50ef2 0x21845228a271cca 0x1de418b850511ca 0x3ce2522c84310fa)) (q (w 0x3bec3f94e658692 0x3994359866f1e66 0x3cdc4728a450aba 0x21f451e87790f8e) (w 0xd3c7584a458a0a 0x28f43bc8a450f42 0x1f1c43e884310c2 0x29160f98f10947b))) (q (q (w 0x185c30c8ef911b9 0xa1c1cc887c9ccb 0x199625786649df3 0x1a543a684ef0ad1) (w 0x235410f82a511be 0x1acc33a8edb0fe6 0xa1c472839b1342 0x3be478f887d0692)) (q (w 0x186c14d8ef69df7 0x2e3452288df0506 0x2ca43f94b8d8d66 0x254c5f084ef1def) (w 0x186431a88dd11b6 0x187c46d4f118c2e 0x19d478888de9e67 0xe5c1cc89a1171a))))) (q (q (q (q (w 0x3c8443e850511ca 0xe6c3198686971b 0x18ce43e88e31342 0x18cc5e586751ded) (w 0x186446e88db0c12 0x236476d88df0c2e 0x195c28288e51132 0x141447286b30d6a)) (q (w 0x141477d8b8d0692 0xd3c6d946338f8e 0x18cc6d9c7a10d0f 0x238415a87c710fa) (w 0x18ce4308843147a 0x218477c8b8d1e59 0x2e3631982b30f8e 0x5dc35b81a31b35))) (q (q (w 0x34c0f082f102e6 0xb64169800b01ba 0xb661348d9a85a7 0x34c0b981770346) (w 0x362465b800b01ba 0xb4c35986b50c92 0x2e341a4834f0f42 0x141447288610c66)) (q (w 0x28f447042d390fa 0x210c43082b3056a 0x1ade78787c68c67 0xb625c6ca6711c1) (w 0x5cc0bb8a270356 0x32dc00580dd01a6 0x1acc35a86491b12 0x1e841a488e5147a)))) (q (q (q (w 0xb4c43e86b7069e 0xc5c5c688610a0a 0x218416987791d32 0xb4e3e3887d1086) (w 0x142a16ccf130f8d 0x2384298857d0932 0x149c0e9870b137a 0x235c4d08319062a)) (q (w 0xfc408e88430fe2 0x11fa24cc87d028e 0x1c0c11482970832 0x1b3c36b81d30532) (w 0x12ac21786f30dea 0x14c42be857f00aa 0x12641cd8335159e 0x234c1f888d5028e))) (q (q (w 0xd2c3d08b850aba 0x225c16c834d069e 0x22643f888d911ae 0x14dc3e3887d04d6) (w 0xd342558c0e8453 0x10bc29882fd0afa 0x15fc7588c630736 0xfc446a8147159e)) (q (w 0x225c5c2855d11a6 0x22643f888d911ae 0x3a646d983170a6e 0x18cc16982290ef2) (w 0x1414472884310c2 0x3c82114c7c710fa 0x21f43e38229031e 0xb4e33386b28453)))))))) (q (q (q (q (q (q (q (w 0x237c7918d7f0ad1 0x235478d82a70e9a 0xbf662288d285b3 0xc6c1d181b30ef1) (w 0x23941c183a08933 0x15fa319c2290a0a 0x185c46e46b7998a 0x235429b8e4a8daf)) (q (w 0x289e61988de8e17 0x1f1c16c82fd0f41 0xa9c3a688d508fa 0xdf41d1817b11be) (w 0xb6614f82a30fe6 0x2c4c24c8ed50f8d 0x1acc33788e105b2 0xa8c14f87f306fa))) (q (q (w 0x289a16cc8e31086 0x126646982fd8a7e 0x3cbc1d381af0e9a 0x19442cc8dca944f) (w 0x173415981e911b6 0x1a2c180830311be 0x1a2447086570d5e 0x35fc74c831b1daa)) (q (w 0x18cc3d08a270ef2 0x239411482d91086 0x238c46a88610a0a 0xc6c79342d98f8e) (w 0xd242e887791d32 0x3c7c16c46339086 0x14dc78d857e85b3 0x1d3446f88d508fa)))) (q (q (q (w 0x22f2513c7c7054e 0x289c51ec56f0c36 0x6bc35b4b8d91be 0x3cbc29b88df074e) (w 0xb645c68f2f0e16 0x1ade3e388d50452 0x1f1c55986330749 0x2e3435b855d0b0e)) (q (w 0x239443088e305b2 0x2cea16cc2290a0a 0xa8c14f87f306fa 0xbf617e88d48c67) (w 0xbf43a68a451939 0x1fcc3d088d30ae6 0xbf61be83810706 0x141447282d90c66))) (q (q (w 0x8a446a87c71e5e 0x239416c86330742 0x238235bc2290a0a 0xe9c2c589bd144a) (w 0x1f1c09e88430692 0x18cc35b8f290f42 0x8a428288e505b2 0xb6431983a110c2)) (q (w 0x18ce114850511ca 0x1f1c46a8f2f05f9 0x23941148633144e 0x8a451383a10a0a) (w 0x176c34b42fd8c66 0xdf41c086ab0fe6 0x236444c89910a42 0x264429088248d6f))))) (q (q (q (q (w 0xe92385c8d91132 0x1c2c3f9829f0b0e 0x239417e86b71c52 0x18cc16c82290a0a) (w 0xb6630e88de8453 0x8a611482fd9046 0x14161ab813d1449 0x1f1a080c1010209)) (q (w 0x19943234105831e 0x1bb439681c50c86 0xc4c0e2c6bd0d82 0x16642fd4633862a) (w 0x21404180008ccb 0x20e07082d08003 0x2162cc866d1de9 0x2d4a35bce990f8d))) (q (q (w 0x346a376c53d028e 0x1ffc376470b8b32 0x1c242854a27828e 0x98c2fc450b8d9e) (w 0x1846af470984ae 0x29160fd8cbd0612 0x2ace6b282f1166d 0x234a5c6c0611ac1)) (q (w 0x186446d4c0f8a7e 0x33160858986993b 0x8944f18dd71e0d 0xacc06c8147066a) (w 0x32f473687c711a6 0x186c30c88bd11b6 0x237c411822910c2 0x3586525827e9abf)))) (q (q (q (w 0x26f4745840b1809 0xb4c2058b84980b 0x2d226c4c9bd1d16 0x259446f4b4988fa) (w 0x21630480849b67 0x1ad26afc2d91abd 0x9644e74dcb9582 0x175429386949dab)) (q (w 0x3bd60f78d969db7 0x247a77bc0630e11 0xe5a77cc96f140a 0x18844664efb8632) (w 0xc643ca4f079256 0x24ec29e88f49e1f 0x3c4e01081349e23 0x5da78dc1e90d75))) (q (q (w 0x35444994d9b9b36 0xa4c0e94f2191ea 0xe5c1cc8313062a 0x1b0414b80a69e4f) (w 0x3b84793835f06b6 0x24ea793c57f1dce 0x2112794c4f91e42 0xa3452b4f2d95f6)) (q (w 0x3cde57d887e9e5f 0x11dc189831519bd 0x337e793839b0732 0x15a4793c53d11e1) (w 0x7e45c64f398afa 0x15a449a4f3b8012 0x2eca79ccf391e7b 0x52c71b4bb3846e)))))) (q (q (q (q (q (w 0x3c8627c8f209e7f 0x3ca60bd8f291e71 0x1a241cb869b0af9 0x3d0e50a857c9e83) (w 0x1d047a0c3191e81 0x13e43a2876102f6 0x5ec57d874e9e8b 0x1d843af84f91e8f)) (q (w 0x3d143af4f299e52 0x1c0068d389e8b 0x34e670e81e70022 0xdd471b825b02ed) (w 0x13e47a086d29e93 0xd1c12c838e8da7 0x18e449a4f418686 0xc642c0868b0736))) (q (q (w 0x18e627c86d310ae 0x24ca369c0910ae5 0xa0411c892d1476 0x1ec42a684cf0da6) (w 0x24ec1b0893b0346 0x3ca40d186390f62 0x24ec1b08a4102f6 0x3ca40d186390f62)) (q (w 0x13e45804f4b82f6 0x224444787991e9b 0x1bcc21b86a29e9f 0x15fc51083130516) (w 0x360c27b84f10732 0x1ec442a854d06c2 0x22d448b880f1276 0x3d3c7a580530c72)))) (q (q (q (w 0x18e679481a302f6 0x314a7a5c4f91e85 0x1c9c1b082370112 0x257c7a5893b0f62) (w 0x9741a24f51941a 0x109c2b94f5384ce 0x8f41a2838f142e 0x3d5e311892c9eab)) (q (w 0xd1c08681c7047a 0x22dc50683090616 0x7fc31389249eb3 0x3d5a7adc10d061e) (w 0xaf47ad87271eaa 0x14c50684cf1eb2 0x5ec0d18f4b1ea2 0xb2c5a988f49ea3))) (q (q (w 0x384c47a4f558276 0x3d447aa8e13926e 0x1ec43ec854d06c2 0x68c0bd8f4b1276) (w 0x68c0bd86391e9e 0x290c52346399e52 0x291e3e581091487 0x14c14380950505)) (q (w 0x3aa4797839b03d2 0x52c0a487fb0ae6 0x133c42389a9148e 0x291e44087cb120a) (w 0x271c0fb823d1d0d 0x26dc50683090ff6 0xd0c1b883751d2a 0x7ec68d4f29868e))))) (q (q (q (q (w 0x191424d88e69e97 0xb2c4818f4f8cb2 0x3d464828f290566 0xacc48186591a11) (w 0x239c086830b1c8a 0x3d440a581490ff6 0x241c482817b148e 0x2882523c6390ea2)) (q (w 0x291c0dd4f519352 0x22047a887a4948f 0x8f45094f51920e 0x4340ec82371eab) (w 0x22847a083470616 0x13f44804f57941a 0x1a8434f83230a9e 0x240c32c8a2118ae))) (q (q (w 0x1fe47ab84fd8596 0x22043d28361113e 0x2d4c481454f920e 0x28544738a3918af) (w 0x13f47abc13b120e 0x1e941b0889f0ff2 0x68c7a8854f120e 0x18e44408905148e)) (q (w 0x201c0e944fd82f6 0x1694128854f9dc2 0xfcc60d86398d3e 0x21c26a8635075e) (w 0x4242a285490b02 0xeac1d784d6948f 0x944317854f1dc3 0x1a4c32b869f0b4a)))) (q (q (q (w 0xc4c52384ef09ee 0x2ab429e88450212 0x153e3418399041a 0x1bc400e85b907b1) (w 0x169c31f89ad060a 0x18d422c83f30c72 0x15242c0808709aa 0x18e60848ee10a8a)) (q (w 0x1b042f281c30c85 0x9443178ee716e2 0x1a4c32b869f0b4a 0x3b8431c84ef09ee) (w 0x211410681090626 0x15242a2853d0732 0x153e5d1854f155a 0x153a2f2c3430692))) (q (q (w 0x2546ac463982f6 0xa1c54085df148f 0x18e631c84fc9747 0x2ca477c82391281) (w 0x1be447486c89ab3 0xfcc00e85b907b2 0x13bc26a858108b2 0x5ec18281bf1ab2)) (q (w 0xacc1038109068a 0x356222cca0b0232 0x116429e86c9962e 0x13f4505817b0232) (w 0x23a466f4459868a 0xfcc2a2853d0e9e 0x13542be8581037e 0x151608483051dc2))))))) (q (q (q (q (q (q (w 0x151403d8c2d08d5 0x112c0ec85731746 0x1dc2778527077e 0x1a4c3488c3100b6) (w 0x3bc17882c302ee 0x5ec267845903ba 0xd7c15981a309fa 0x4241a4834506b6)) (q (w 0x1be61198a0e88b3 0x179422c8ba38456 0xd241a2817b09fa 0xa6c42844598c72) (w 0x1b3437183290736 0x2124341811d040e 0x13bc79643298fbe 0x8cc6dc80528dc7))) (q (q (w 0x1a4c17881190456 0x11643a083290dc6 0xd241af835b068a 0x68c0bd85e50c72) (w 0x14a194c4fd1416 0x1166143828d16da 0x13dc27884770de9 0x160423d8ee68bcb)) (q (w 0x1b0427786398afa 0x1fd400382071ab2 0xcac4c4874f11d2 0x386c76b4c2d9416) (w 0x13bc24d8d5919de 0x30b429e857d0a62 0x2e8c0a4813b099e 0xd042a7835f06b6)))) (q (q (q (w 0x14a2a7c1091dc2 0x7a4143826f04fe 0x35746f78a0e985b 0x1a5409a8649043e) (w 0x1a7266fc03b0d26 0x3b9c37a857f086e 0x19846dcc4f709e2 0x1b04396863909e2)) (q (w 0x263a773c74f11d2 0x13c460d869d0b4a 0x15f42bf842f09ee 0xd7c773853d15ba) (w 0x82c1898c2d0732 0xc14180863d037e 0x153c159833d05aa 0x4ec77081490d06))) (q (q (w 0xc44c4454f8212 0x151429e83d100f6 0x49c096857d09aa 0x1a4c0f48c2d09de) (w 0xacc19e82f1060a 0x5ec08481a30656 0xa5e14b839a80f7 0x36e431c4545862a)) (q (w 0x23a43fa85450d82 0x18b45b846398e9e 0x13c42d28ee78bce 0x15fc34e842f09ee) (w 0x18e429e8add0afa 0xbe432b86399742 0x57c0ae81a300f6 0x4240bd813b1dc2))))) (q (q (q (q (w 0x68c0bd854f05b6 0x179c5b8407b82be 0x14c434e84950a9f 0x11dc23d847d15ba) (w 0x2ab25d0c53d0afe 0x2e8629e8ba106be 0x1b8c3498f2d8cae 0x212441e8741108a)) (q (w 0x5ec194813b00f6 0x39e203dc4fd0346 0xca64eb87d5046a 0x8cc02986230fa5) (w 0x13bc73a46e38456 0x33dc7accd591ea3 0xca416a46e38dc6 0x3d7637183411eb7))) (q (q (w 0xb147afc9d30fad 0xbe43358f5e9ec3 0x1f2429e8f5d1ec2 0x4ec0a4815d02be) (w 0x188c0294f5d82f6 0x3d8637183449ebf 0x13bc4c282210269 0x3d841ba8cf70afa)) (q (w 0x14f47ad80e901b2 0x1b8c1a34f5b8f92 0x3d4434946e39eb6 0x1b8c1b8834305e2) (w 0x1ec27e817b1eba 0x126c60d863880f7 0x11dc2988ee105ce 0x13c427b81090afe)))) (q (q (q (w 0x1b941b346398a7a 0x1b9638b83d88dc7 0x10b423d85390b72 0x2f2c2c0857d09aa) (w 0x337c08c471789de 0x1c5c34982f105aa 0x1b8c12380170012 0xc1422c83130732)) (q (w 0xcac159833d1682 0x204c48e891b1172 0x215c2a280090212 0x14c311892e9027) (w 0xaea66fc22b0466 0x127418986f30dbe 0x3aa4182847b0a72 0x16042be8087085a))) (q (q (w 0x13bc5e58717106a 0xcac66f80071ab2 0x42448e891b1172 0x1baa15dc0170012) (w 0x13c429d85b70bd2 0x14d432084d709ee 0x24e424d88350a62 0xaec17c86570cd6)) (q (w 0x246c45c88130682 0x115442b813b0212 0x57c4c5857311ee 0x133c0a5814902ba) (w 0x68c3b0815502f6 0x30b41cc42bb8fb6 0x1b7e1a485e9860a 0x1bae1598109068a)))))) (q (q (q (q (q (w 0xc1426a801d0e2d 0x1dc1df84ef0212 0x3564094817700b6 0x22e40bd8cdf0232) (w 0x68c3b0891d1236 0xcdc15984550fb6 0x763ed817b0dd6 0x126c375c4ef010d)) (q (w 0xb1417889390d26 0x24d200ec7db003a 0x741a18349189e 0x5ec267857311ee) (w 0xaec42b81a30ec2 0x23b200ec4fd00f6 0xc3c02981ff0c4e 0x28343fb810d12be))) (q (q (w 0x244c60d8ba080f7 0x125424d84f708ee 0x14c42be857f075a 0x1a0c556835b15ba) (w 0xb2c09d807b0a7a 0x13bc789830e80f7 0x1ec00a8f47021a 0x3cb203dca0d02f6)) (q (w 0x544c483a90dd2 0xc2c093810d0d26 0x4ec0a5815d00f6 0x28340d1817b0656) (w 0x8cc0ff8e8680f7 0x1c1878e3700a6 0xaee08689b712be 0xa1c1468a0300a5)))) (q (q (q (w 0xea60498a7086b7 0xc3c10d8f491c39 0x1a4c34881270252 0x3d2400346e99416) (w 0x16c0bb4717936e 0x14f43504813868a 0x9fc54083989407 0xcdc70e821b043e)) (q (w 0x204e409834906ea 0x3c434a87170396 0x1ba472b8be50782 0x68c0bd82cb057a) (w 0x34025d0ca0d1416 0x43434a821b001a 0xc241b88375024e 0x2e841a383430616))) (q (q (w 0x13f45068a0b00f6 0x86c34a407b803a 0x30b631389269743 0x257c187805303fe) (w 0x28340a5898b021a 0x1c5c409898a9a03 0x395c5f280f10d2a 0x5ec16582bd0dd2)) (q (w 0x1c5e0d18a0d1416 0xdd40938ba11029 0xd0c185830906e2 0x7403d8d010e2e) (w 0x19a44fd401d89fa 0x110a03dc693026a 0x18342fc47178b32 0x204e06e814c8c1b))))) (q (q (q (q (w 0x2e41e78a9508a5 0x1ec32b86690086 0x2c5c0078a0b0d26 0xd8455640b982f6) (w 0x2e605c82d4952b 0x30c2dd8e690c21 0x12041f6846b08a6 0x1a44293812d1796)) (q (w 0x2e40f082f10d26 0x16408d8a150ae6 0xc007805f00ce 0x133c19e80dd1026) (w 0x13f4505801d0376 0xd2450a8aac8173 0x2c5c09a412d8682 0x282c5d180110082))) (q (q (w 0x18464e987a288a7 0x53406b80d108a5 0x4b60968065142a 0x2ab2229c0df18dd) (w 0x2e861a088138692 0xd84308c6110f5d 0x53406f8bfb155a 0x4ec50a8ba100ca)) (q (w 0x13f40bd80b9025a 0x312a05cc01d0376 0x20dc49789270472 0x11fc30e86170c32) (w 0x104c21786cf0e06 0x4b648d88b90a66 0x1c0e47b80a10276 0x1c0c41bc9d31271)))) (q (q (q (w 0x15f422a84f709e2 0x28542b988f70afe 0x24d2381c13b099e 0x97c5b68053051e) (w 0xd041a4838f0732 0x5ec05c87029a03 0x279205cc01d0376 0x36e211ac9e7046a)) (q (w 0x1a741af85a50d82 0x13bc3498657155a 0x204c1a247038afa 0x8ac7af87aa93cb) (w 0x1b2408c4db98466 0x27946dc8a0b1e27 0x19ac7214db9858a 0x3cb46dc8f409e5b))) (q (q (w 0x3d026dcca15152a 0x195c32282b30dee 0x126c41a84ef0d26 0x42454a87af0f46) (w 0x3b7a37bca151b72 0x8e471f4db9854a 0x2e40bd86f69c7f 0x2a52796c4fd003a)) (q (w 0x338a7a8c7950a9a 0x3d42325c64b0c9a 0x7427e817b1e5a 0x3d6e1598b409e5b) (w 0x305634886571829 0x34d467b8f5914e1 0x339402989b50122 0x275a7acc17b0376)))))))))) (q (q (q (q (w 0xbb41a28f5d8472 0x3d847ae83469ec3 0x13f47ac8ce500a6 0x3cb679680b9003a) (w 0x3d6669b854d0f45 0x1b2666f86c91029 0x4fc36482c5106d 0xd241a2834311ee)) (q (w 0x13dc09689388d93 0x14c42be84b10936 0x23dc09f857f02ae 0x186c49a412d88aa) (w 0x1b2409688d1106f 0x1ecc0bd81bb0142 0x2e47968a150fb6 0x1a4a05cc4fd003a))) (q (q (w 0x258c308412d986a 0x2aca308c34906c2 0x2ab2364ca0b03f6 0x28540a680650c22) (w 0x18460bd8a0d0276 0x126c57d84ef0259 0x1e8c15982cb0f5e 0x337e1a483610686)) (q (w 0x3d04185812717e1 0x49c3494f2d8596 0x3d041a1830b05ea 0x285466f8aac9e83) (w 0xa12308c61102f6 0x1b2604482370d92 0x24e409d89d311ed 0x1944c54cdf8596)))) (q (w 0x28341858341021a 0x337e50a8cde9ebb 0x262c56b800f1a01 0x49c086833b0d26) (w 0x28340bd830b1eba 0x337e3088cdf0c22 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122406174417886809864421391),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,26598987721399481596559367),(13,98531217830747915955060808),(14,343041848702793487117198615907775793520705),(17,69521204585161304847884436),(25,36573252854964684002082833),(34,7822338328240803946633),(41,1425454),(48,96768768655499),(61,616567589777460635570128732296),(64,113259361722383),(65,950361788171845811),(66,5132056293794110810345937164583078),(67,396364601467789343),(77,113261375783055),(78,117659959230615),(83,9135466937891829281239810894720436752733215793166),(92,343041848702793487117973397173270104170561),(113,465520163276740927363072892954),(128,117570471175457090184601610),(130,963823652343128097),(139,1062978719843991756),(140,1026919683100868776),(150,1121515062189244466),(167,12483526811),(168,64080595611984007657504902),(203,1008912432088178718),(226,168799994745461830155495944966730982686754),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(256,8523413684433464967302),(257,1035923583082487942),(258,1035927981128999046),(265,1053941280395296874),(266,108807788399861599707005000),(276,117660227911766),(282,16309141534),(287,837765199746654346),(288,1053937981860438154),(289,1053944578930204810),(290,1053944579064422538),(325,122105197422654854925770786),(328,864786795630829615),(331,292764764856385553),(332,123616834470152191827386402),(347,11289668611578937106450),(348,11289920813158069854226),(349,564557181948519454500539539591),(360,837769598330101906),(361,1139547611231649980),(362,1089971177462849682),(363,1089973376486105234),(364,14362001455),(371,563000535318700064),(382,14362722390),(404,1990686),(429,7637794296066493259793),(468,932341341543014539),(477,14794739153262386675778),(492,12027736546106405347334),(497,111612913737874),(500,963883583378350214),(501,1035941177416278150),(502,569515289851756770775348134022),(503,1035945575865442438),(510,100617059377302),(511,127007620407462),(514,16711819465),(525,2028466291749516073564784185065478),(527,1139544861915447469),(532,113263389532298),(533,128656552321162),(541,846779546028318867),(545,129207784546474),(547,1026942225639678146),(553,119311374639259),(556,58639174842432787174531089),(560,14564114486),(569,8265069165717538734161),(577,8412670175645416308881),(580,8412728724089973784721),(582,123159329751184),(583,134702725243019),(588,7895643359992690745361),(594,117661972979858),(595,133055269986450),(601,20771621605574722358532351492748804162),(602,9135411188751258165245873797788206449078548275226),(616,7896161342680993431751),(622,14564352151),(633,122408203798455938494070850),(638,623996741465653904523467628631),(642,4612203964823819771933),(645,2434136767347830231678982132613144),(646,9187505488733838868674),(647,8412692696941886718105),(674,292764215100571665),(679,2271899776763796186066940924018732),(691,138553499295900),(692,508960090112655377),(715,1621353595046060072),(717,15705358563),(718,16242229475),(719,16242262243),(741,139104060145757),(743,1010195646232350740450671951938),(744,123708011577497),(745,13282160193960348811304),(750,136355080093896),(751,128108541313192),(752,136355079848104),(754,1010189298781429888547734175761),(756,51381745680597539734421526),(765,9335174031210683580598),(769,544983387358937113),(770,869290396869722256),(771,13429734148749316948012),(774,1058458625931321514),(776,2810232853474488916251356725900511318448463937),(777,130307833036972),(778,138554371571884),(789,869298093920854161),(793,1382809556954823312633823260814337371994947618),(796,13154908695904689285198517600047065258824632057873),(805,136905506840755),(813,8633913992245169733770),(816,13724918087124272185396),(817,13724936101522781667380),(818,9335174031210683621558),(829,9150688575525389566132),(830,1117027414004367540),(831,1135041812513849524),(832,1135043461982617780),(835,292766414727798813),(839,16711983320),(859,963870386016665623),(860,14351864145614343323654),(861,98409981984790),(862,14315123789751604543522),(863,262466865186225991416331452422),(864,15089887040847405711394),(868,5111783787406697059437389374693515),(869,14647165183078376472610),(870,14794739135668052885538),(871,14499591248083033849922),(872,436896998114123801),(873,1008923976020402319),(874,2150183021712667094620374800023562),(875,128657222672470),(877,3186995),(879,57128017162540505456967702),(880,36272091640008663909163026),(881,2515266397298923014271456770277404),(882,2069053392970647705593469678927878),(884,41377170821498938871663306582290284697),(885,977328953398583327),(886,601692660903790582222297718815),(887,14647165200672710262850),(888,3187015),(889,14942313105852063088706),(890,15052993570294320398402),(891,188591534372158210462070687987427966250611363478241311),(892,102816015556779),(893,262473514573395310948597170186),(894,134702725243034),(895,5132063721132041249219137427275970),(896,1099011914909311159),(897,338942008608310387738047611679302809305120),(899,3318097),(900,129206173704365),(901,73450914551752541345202310),(904,80273610948638),(905,1035908187906162790),(906,1089951383434608754),(907,1094503917571121322),(911,2271899778577775211286597128749090),(913,80273610948720),(914,702641815480746012),(915,1116972981198831736),(916,1008927826257715356),(919,1053922586415644778),(920,436897547668414481),(921,136355885326525),(926,1094498417932353582),(927,1044962121035997319),(932,391858252256043039),(939,1035907085978312785),(948,684627416971264024),(968,8523350641186648252554),(969,73449401725068866288173190),(987,1035923583082487945),(1006,4243161012903637934105),(1008,819735405792378934),(1009,837749804301860922),(1011,864771402066083904),(1012,1099011914909532372),(1013,1099011912359174291),(1015,927821796849270862),(1017,963869287847886934),(1019,80273610948698),(1021,1008886590141939808),(1022,70729097265498520043225259),(1023,98410317701146),(1025,94018714427538),(1026,6936818042713121456274),(1028,562985691509030944),(1030,409860555399381023),(1032,76169447916702588174860444),(1033,9187329797762916778016),(1034,1135006073687965820),(1036,414381199000330269),(1042,139104932790453),(1044,20605488388510002600252167781001789506),(1046,1139516821147631786),(1047,119311374639255),(1048,76473708765685620539818156),(1050,517963990832963606),(1051,16912449615),(1105,133605831188693),(1182,15436726385),(1183,9298280542512233480372),(1184,1884334),(1185,1425511),(1186,292764765259038737),(1187,1117015863091658841),(1188,783720353071489158),(1189,1094503917638443206),(1190,1040432131049119914),(1191,544999334170386520),(1192,544971292261220377),(1193,436897547735801887),(1194,544971292731129894),(1195,15839617219),(1196,9150625517433353994438),(1197,1058448728514674830),(1198,100617059221639),(1199,100617059246215),(1200,114905475383328),(1201,1094478076094898346),(1202,508942495779250208),(1203,85769423954013),(1204,702623118883528763),(1205,1058439924568932382),(1206,100617260572819),(1207,1884267),(1208,761200153763561526),(1209,123154966519841),(1210,8965991420966902775942),(1211,282280554095039643588122443794),(1212,544997684231733304),(1213,1062978716488294539),(1214,139104596893867),(1215,562985691509096480),(1216,1044962122311065775),(1217,1139547611231568050),(1218,1044888445837303838),(1219,963850593868234838),(1220,707150362641645626),(1221,1134987379708313724),(1222,9298028310144358809756),(1223,2028448957264014187371642338213922),(1224,9335079445721964413122),(1225,1139531664957218976),(1226,1139536612692541596),(1227,16980418780),(1228,517946396431925270),(1229,963870386218524806),(1230,869298093920985248),(1231,1139516820342284448),(1232,9150548936445525671993),(1233,1040432131183337622),(1234,9150593984536427307062),(1235,1121529912374952103),(1236,9150593972441799458873),(1237,69823878667341090608521391),(1238,14315123807345938333762),(1239,16980418748),(1240,16912449583),(1241,13825351710),(1242,1687582),(1243,100616656593031),(1244,113262583488576),(1245,846779546028261515),(1246,139104933011672),(1247,106115422896301),(1248,16309330098),(1249,846779546229497995),(1250,103366643826827),(1251,67706745750898610778406958),(1252,1058448728581857446),(1253,1062978718233223343),(1254,1139547611231699122),(1255,1094504467595583658),(1256,1094503917571162290),(1257,517964540790104090),(1258,1139547611231748312),(1259,1916958),(1260,1035945575462789254),(1261,103916131229862),(1262,1597543),(1263,1884355),(1264,1044962120432017583),(1265,1040432130981970062),(1266,616550663118772968943531032608),(1267,15705161758),(1268,1134992872366907451),(1269,8486340029205837258813),(1270,8929061886975671803965),(1271,842269348726947979),(1272,113262583988288),(1273,15503745190),(1274,783706608773414958),(1275,121508115734677),(1276,126458200178774),(1277,116560246309013),(1278,1008892084880662555),(1279,16309330130),(1280,842269899086741643),(1281,563013731606028348),(1282,1917031),(1283,869295345141883022),(1284,869297544702107818),(1285,2040037),(1286,102816619372691),(1287,1917102),(1288,128657893621807),(1289,128657894260832),(1290,138553498763357),(1291,129206173802669),(1292,138554371612844),(1293,123159598211216),(1294,4612231017210057261081),(1295,1139513522210095258),(1296,562985691307573277),(1297,544999332425170969),(1298,517946946456313882),(1299,73446855664506345412321311),(1300,8633918497494601515146),(1301,76473560948512811589664939),(1302,1135043453391888414),(1303,102816283836477),(1304,252231818252902425),(1305,54407565543407564495143048),(1306,977373487780929670),(1307,563013731203112989),(1308,563016481593065532),(1309,563012083009683516),(1310,123709420347478),(1311,1139544860908757149),(1312,97311141625888),(1313,56522963956923382255321110),(1314,1040438178832842927),(1315,1040445325188653191),(1316,8523413684425008275478),(1317,97311141593120),(1318,1116976274834137143),(1319,76169447916702588443394204),(1320,544999332425162777),(1321,129207784136843),(1322,129207784038539),(1323,544971292731113504),(1324,292766415130460189),(1325,1103505068840812700),(1326,139102985822269),(1327,864757652734271518),(1328,1117027414004408500),(1329,252231819058208793),(1330,544965794837291033),(1331,517946396499173398),(1332,139102986403957),(1333,139100838338653),(1334,139104060407989),(1335,103915594293390),(1336,96218677321870),(1337,98410049232934),(1338,103908211294240),(1339,113256207884305),(1340,9298248997517256466510),(1341,128101225529400),(1342,1139544860908855483),(1343,648579923354984495),(1344,95667175825457),(1345,15705161775),(1346,9150449786876590481433),(1347,7084252354570109820987),(1348,8412710712439907877058),(1349,864790646137094288),(1350,1103501219409182857),(1351,7084401006900703273116),(1352,9187505493132019597506),(1353,563016481593114706),(1354,75260244393928839265517597),(1355,4280162589091381600311),(1356,16711876713),(1357,136903694622889),(1358,1058442130840731787),(1359,292764215570333721),(1360,133605831123122),(1361,8154415755863763951803),(1362,8597209675625951494338),(1363,1094477526070509718),(1364,1094477526070542490),(1365,869297544030929050),(1366,9187041551993266470944),(1367,139104060383445),(1368,1139547611231781084),(1369,76171514204267914326335655),(1370,563009333156601885),(1371,977398780709625990),(1372,544988885588344857),(1373,292766414593564689),(1374,436899747228549145),(1375,1121530462063894697),(1376,121502545149984),(1377,1094498968359362743),(1378,100617461874835),(1379,1099011915513651410),(1380,270248416054075421),(1381,134705811759192),(1382,106115489833113),(1383,414381198463688735),(1384,8412728726838417309849),(1385,3948017612972643049501),(1386,571997214079711165617330774162),(1387,134702725243050),(1388,1139544861848600780),(1389,436896997308620825),(1390,563003285842771994),(1391,12953550881),(1392,1425487),(1393,563003285842837578),(1394,12282380423),(1395,70126220951341723301773506),(1396,133604756594739),(1397,396364600662482969),(1398,102815746965565),(1399,396364600662482975),(1400,436899197539844125),(1401,123617277192009961460531234),(1402,61057026490673648194666635),(1403,114905475416096),(1404,4612231007310761402393),(1405,563003285842886688),(1406,463919145969901590),(1407,436896997308817433),(1408,563003285641101341),(1409,106115422724249),(1410,139101174210713),(1411,73450914556265487358607560),(1412,436897547735523345),(1413,6862999541770311876754),(1414,414381199000559647),(1415,562999985160208413),(1416,436899747295928345),(1417,123708011675801),(1418,13356163207),(1419,119303521927200),(1420,1035928531555958952),(1421,396364600662286361),(1422,4243215057748501389391),(1423,2515308503280075497729613917339700),(1424,98414009008210),(1425,116010759110803),(1426,1040455772629418119),(1427,8523413676186859257991),(1428,136904701575337),(1429,409860555399315487),(1430,1121523315976364201),(1431,1121529913046130869),(1432,85218325913682),(1433,563003285842821152),(1434,128108541313191),(1435,76171514204267914326343847),(1436,1121529911972389045),(1437,1139547609687883957),(1438,9298276039463033012434),(1439,436899747295649817),(1440,391843957598208031),(1441,414381198463688733),(1442,73450951463264434129584322),(1443,563013732679770189),(1444,995357646565670929),(1445,12953452605),(1446,76473561164708137047490754),(1447,127005875159175),(1448,1139544861915709645),(1449,73448811145479500027363354),(1450,134156726722611),(1451,12282150963),(1452,1139540462862344379),(1453,4243165518152532746269),(1454,9150404799260976144438),(1455,563013181447299101),(1456,414381199000559645),(1457,544983389170819097),(1458,4612231017210392879133),(1459,1139544860908806301),(1460,1135036313882042570),(1461,9298253517067185127626),(1462,7158129430352400441490),(1463,134697892724818),(1464,2271899778577775247328590166507564),(1465,2271899778577775247328590166507581),(1466,2271889873848535090615370251567138),(1467,534850549461060152197859377286),(1468,563013732679901244),(1469,16711876725),(1470,562999986703556637),(1471,508960090381549585),(1472,544757697290793403921059741836),(1473,436899747295928349),(1474,9335079443521531822237),(1475,127005875314838),(1476,563016481593196636),(1477,1103485275349622938),(1478,873798944836411558),(1479,1139544311153000629),(1480,9187573052624927908041),(1481,623996742166823858302160109778),(1482,1094504467595583690),(1483,1139544312226742453),(1484,1139544311555875029),(1485,1139544311555596466),(1486,1139544858761240749),(1487,2515266406971510306941989988876316),(1488,616550663413992931716921786400),(1489,12550774955),(1490,127008761258150),(1491,76473192009122789901680778),(1492,1139516821147566234),(1493,9335147005764091478195),(1494,1089975025887764626),(1495,8929066404872709161106),(1496,1139544311555645621),(1497,846779546028187787),(1498,1058449279075721355),(1499,9298217483320551882939),(1500,1058449279075852442),(1501,133603213631654),(1502,65289816489413132611166344),(1503,58336611337117062203711518),(1504,508960090381475872),(1505,8560329705972183711912),(1506,16712106073),(1507,1121523315976560841),(1508,70126220951343373106135234),(1509,9187505488733100589209),(1510,1135041812513849523),(1511,1139539913106604205),(1512,139104932921525),(1513,1139539913106481325),(1514,1139544860908806325),(1515,1139547609687875765),(1516,73146948904729977818603690),(1517,8929070911221921120426),(1518,842273746773524627),(1519,842273747780214938),(1520,1139539913106366621),(1521,7969754636150751019153),(1522,1135041812513890484),(1523,76171514204267913521299656),(1524,100067437764751),(1525,1139531665762648237),(1526,1135044011537268916),(1527,977398780709626007),(1528,136905506881717),(1529,8966176069101918019757),(1530,139104597278893),(1531,127005875183751),(1532,1094478076094898330),(1533,1121529911972421813),(1534,53199119357155448965939336),(1535,842270998732841130),(1536,106115422879917),(1537,8966153550553756868782),(1538,1139547611231731889),(1539,125908511481958),(1540,517963990832963654),(1541,71032804572534009650282690),(1542,8670987639222433071242),(1543,963823652813062173),(1544,563013732679778385),(1545,76473745672681269380055234),(1546,9187523452546893447197),(1547,1121523315976298665),(1548,106115489833105),(1549,297140974714950986839901093940),(1550,1026942225639629000),(1551,127006881923177),(1552,1121529913046376658),(1553,75264598438093461523185876),(1554,111606604980306),(1555,1117015867454570701),(1556,851282596369686674),(1557,1094477525197996179),(1558,138553901154351),(1559,136355079921832),(1560,111611974123661),(1561,508960090381090833),(1562,134697892593714),(1563,74962366992199753001402566),(1564,116009685147786),(1565,6715317457704366555168),(1566,57128644878783260614418486),(1567,1062978718233125003),(1568,846779546028163211),(1569,9150404751430072582169),(1570,436899197002973213),(1571,1058448728716075162),(1572,873792346357121158),(1573,1094503917571096746),(1574,12214689846),(1575,508942496047562769),(1576,55011733147652922553057312),(1577,6457126115804684189728),(1578,508942496047685664),(1579,4543700495655097923344163733471258),(1580,117269494144196338226946082),(1581,122407096840658888262115334),(1582,1044962122311000233),(1583,8412728729037172129949),(1584,436899197540114461),(1585,292766414929133593),(1586,292766964349394973),(1587,102816485294234),(1588,819754099772031030),(1589,13825916982),(1590,508960090112647185),(1591,119311374639250),(1592,15704965174),(1593,12214657078),(1594,133605831155925),(1595,8486322025257252274310),(1596,792729753027223687),(1597,1058449279075868826),(1598,106114617442449),(1599,15100985398),(1600,1090000317876617386),(1601,1094503917571219669),(1602,71032915207958055708082318),(1603,1139544860908757171),(1604,55011880613515822369259552),(1605,1094478076094881962),(1606,12214255663),(1607,12215238710),(1608,1058470171071824010),(1609,15436529718),(1610,106114214789265),(1611,106115020095645),(1612,8929066404873044705419),(1613,76472675500278829288685715),(1614,126458199416918),(1615,8117414157133615882380),(1616,139102986313901),(1617,128106460790951),(1618,1121529913046163637),(1619,1040428282691272873),(1620,103366643761299),(1621,544755278406032920444406988938),(1622,481935743771074586),(1623,702614870398582801),(1624,1103514961828012178),(1625,9187523502575880781906),(1626,873796744135131270),(1627,8966135548799832473746),(1628,128656552321179),(1629,4612194960923368349713),(1630,127005875363990),(1631,91812912316438),(1632,4624869764775942602002249773301894),(1633,138554371711148),(1634,64684283546847403920375894),(1635,614082944101267425730824110112),(1636,1121530463070519464),(1637,1067476271821914268),(1638,9335151502765642449052),(1639,5132053817913626361665721742885019),(1640,136904768397491),(1641,1876088),(1642,4169256924873861890073),(1643,1139540460714762419),(1644,8744666513181148037259),(1645,9298217483319410770074),(1646,127008760782983),(1647,23021427535663844050612589158600882149531602051137),(1648,292766964282294289),(1649,136905574211810),(1650,385054),(1651,544750442702745451429784289418),(1652,123158188392481),(1653,12885426223),(1654,8929021365024385925136),(1655,8929034874177625145458),(1656,69521647212432485109850214),(1657,564559297937638673671957897362),(1658,70729134154481968390389898),(1659,98967590600734),(1660,837768498281513018),(1661,8412526040113757700186),(1662,8412526042313250930856),(1663,16309330134),(1665,7158183480145401471146),(1666,7158183480145401471149),(1667,56826413414915840278855710),(1668,522480784801194034),(1669,9335169527061300076717),(1670,9335169527061367193780),(1671,864790096045736000),(1672,1425438),(1673,522480785270988887),(1674,436899746691678225),(1675,102816283992218),(1676,69823103782471361639809159),(1677,8523413693231168536710),(1678,1094503917571063974),(1679,8486466149785069477952),(1680,1094503917638443174),(1681,127008760971335),(1682,76473487157030168680571050),(1683,121510397894802),(1684,9003105604190109843602),(1685,564558995484809328130700501135),(1686,1139544861848338604),(1687,6862977020473640075402),(1688,1139539913509134509),(1689,1139539913509036205),(1690,842269349196808334),(1691,1134992874514653275),(1692,68915671624575129729958038),(1693,1116976276981891161),(1694,8264979100320718872634),(1695,968374537145409671),(1696,58034195162552395306106912),(1697,846779545893945483),(1698,138548934877277),(1699,1134992874514612256),(1700,846779544618786955),(1701,1139547611231781052),(1702,435806883542358030672054009992),(1703,106115422920864),(1704,4612194978517701885969),(1705,8670987641421523443850),(1706,1058470170803527855),(1707,123709286932626),(1708,1121515067021811881),(1709,56523923687580200839815198),(1710,96768768532615),(1711,14362820694),(1712,6457126128998823690272),(1713,125909114495063),(1714,136905574105255),(1715,130303873360038),(1716,70729023428980979902275750),(1717,134705611301043),(1718,65289410570967669760229521),(1719,139101174456496),(1720,1139547610761617589),(1721,517967839324987442),(1722,9003105586046356045980),(1723,68725987057694),(1724,1761310),(1725,1094503917571219657),(1726,1008923974476701785),(1727,1117015867252736089),(1728,74961924229792541808378024),(1729,563003285641371677),(1730,8523413671788208767118),(1731,106114617516192),(1732,76473745663674069454127261),(1733,117112015798416),(1734,436899197137412125),(1735,7896134288640320413774),(1736,134702456807590),(1737,8634085116382599127127),(1738,139101174358189),(1739,1089973376687440038),(1740,869298643206905886),(1741,4807475826508591366795195292188810),(1742,626464157735231702525732356240),(1743,128104850071694),(1744,846779546430816403),(1745,1044958273214808153),(1746,70730536080009972552138919),(1747,58639839069350577686372486),(1748,1103511113872875695),(1749,436899197539835933),(1750,918845935957803149),(1751,75264672202539662455619765),(1752,900812294585450633),(1753,7895593808853528338464),(1754,562982392370028573),(1755,7969808679346547925128),(1756,788222853254332551),(1757,616555801939071663091001532552),(1758,1008925627905581208),(1759,106115020071065),(1760,106114214731921),(1761,9298276039463032750258),(1762,4612231017210325729309),(1763,139101174407344),(1764,9298086833846011830353),(1765,9335115454169695846432),(1766,130305752514731),(1767,1058471821681737932),(1768,129207986045134),(1769,15772459214),(1770,599232499111751435999570624679),(1771,12282093703),(1772,1121530459916198055),(1773,1094498966211616915),(1774,1121530459916198038),(1775,7158129430351393734795),(1776,1117019716348870822),(1777,1099011914909589718),(1778,8707921672960638042284),(1779,1103480874954039442),(1780,517963990765748250),(1781,100617462005907),(1782,869287097797943326),(1783,1135036313881641130),(1784,8412584591307564245134),(1785,9150611980242568675448),(1786,1116991675178483832),(1787,8265105178570498179094),(1788,8929233055646141317142),(1789,9298249001915302977622),(1790,85772310077578),(1791,8265136729060617158800),(1792,70729835225346106966786186),(1793,62871780364736984255660168),(1794,846779545692528779),(1795,68915893012529460567990440),(1796,846779546229465235),(1797,70729281732942006387622062),(1798,118209782366361),(1799,1067456478330634413),(1800,4612203982418153283610),(1801,74962329603254614212468765),(1802,963879731866034322),(1803,1135043461781430389),(1804,85772309971079),(1805,124806650757288),(1806,8412557571359201657000),(1807,564559297457987292910505246854),(1808,106115422871725),(1809,517972787932577842),(1810,1135040155125457008),(1811,869298093920968871),(1812,106115489980585),(1813,914334090999971996),(1814,9150548930945954291766),(1815,8670843516337842946223),(1816,1089995916138832007),(1817,138554237280443),(1818,5111754073522684053995493568864398),(1819,68915671624569631903293594),(1820,1058470171138932875),(1821,1089995916675719335),(1822,6899906541816393212043),(1823,8670811983992216232071),(1824,68915893003520062491336849),(1825,1121530454144155680),(1826,133603213631623),(1827,8412557571358731862166),(1828,8412557571358731853959),(1829,74961665921305920362217504),(1830,8006783227888810475654),(1831,4464630029828476837910),(1832,8634121186418619629703),(1833,8744774616617856630954),(1834,7674777890850203615367),(1835,9298262511619103187123),(1836,842270998598623371),(1837,824254950485901447),(1838,851276548451647627),(1839,9187451422445546053798),(1840,842270998262898835),(1841,102816619511955),(1842,1094499518383005782),(1843,8670987630975357599883),(1844,1135036313881682090),(1845,118209782366355),(1846,127005875388591),(1847,8523422685585472848022),(1848,869297544433631403),(1849,69823804974949733793865862),(1850,563003285641101342),(1851,8671010152272834715817),(1852,15435964446),(1853,544988887400505376),(1854,127001244287006),(1855,9298280542513239851177),(1856,810742502202212376),(1857,68915929865476964667949194),(1858,927840490828922958),(1859,15705358383),(1860,85765866643483),(1861,139104933011688),(1862,1008919573410086987),(1863,1139544861982597307),(1864,96768767647783),(1865,963853886832238615),(1866,1008905284121591904),(1867,85768014356507),(1868,963870386016215063),(1869,1008885483583037465),(1870,564555065922452710034360025104),(1871,1035926881885814886),(1872,139101174407328),(1873,8929251051358054056050),(1874,4464630029828476887065),(1875,13087752347),(1876,391843957598109727),(1877,6124994650490130194503),(1878,851276548451680422),(1879,8264573726324261511200),(1880,292766964819157017),(1881,8412557571358731714695),(1882,138554371309709),(1883,15033172015),(1884,15033811040),(1885,1103488573884522677),(1886,554655475207311660196186177567),(1887,18136064262251954204524566),(1888,5111721881337825933207185560600721),(1889,15033229408),(1890,15705309280),(1891,837769598330101899),(1892,515041091202301341315915432076),(1893,1035911484024561697),(1894,869298093920878737),(1895,138555110088899),(1896,1099011913835569335),(1897,869298093786661009),(1898,8966180598543021482157),(1899,1094498968627724434),(1900,15705227350),(1901,136904701452441),(1902,1067480117562171565),(1903,792729753027199111),(1904,5839020054),(1905,112736502093620529255030818),(1906,7896017208799139078230),(1907,2211030260196320079027192029790252),(1908,100616455266439),(1909,837770148085809267),(1910,1040455772629491847),(1911,9150625516330419536014),(1912,64684431138816591129526358),(1913,914281307998478367),(1914,8929061901823508865193),(1915,1058443230822129803),(1916,1917158),(1917,544971293066715168),(1918,1058442681200525451),(1919,1058470169058599051),(1920,932341891634380939),(1921,8523413693231168536719),(1922,70729798237268071574225031),(1923,133056612122738),(1924,4612230989720387510304),(1925,136905574064281),(1926,9187573052624927580329),(1927,6715317470896962609180),(1928,1135043453593067613),(1929,41376846221239122084311627388334866464),(1930,1062978718568915114),(1931,7895769466833329635360),(1932,14362001487),(1933,98417498316822),(1934,14362984534),(1935,15101247574),(1936,74958012939023534180794385),(1937,7896075754493575372886),(1938,579425760714622238660811366566),(1939,68726993723485),(1940,554653661634227405102091804768),(1941,8523413689380864647334),(1942,41875732788913053694348331886098727065),(1943,4464404830053214715921),(1944,752167662586880050),(1945,126458199367766),(1946,56826044448500371395133588),(1947,7084112727590109184032),(1948,1134960438317154321),(1949,100617126535303),(1950,9297717512835627745297),(1951,68915671624569631903293579),(1952,41875732662641658382368554972106408089),(1953,9298167905234562252832),(1954,5111781296414861176954799306498064),(1955,5940500178806803988496),(1956,4624934139773900778510925570457748),(1957,69823804974949733793915014),(1958,4612231007314452414493),(1959,67704458129436444445040690),(1960,616549151444858996808690876448),(1961,130304678666394),(1962,8264983613821185777760),(1963,623989486213473614785684439100),(1964,1134992876393734237),(1965,806192165813674015),(1967,1425515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082778,get4 s2082778 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082778 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34063d98b5b11ed 0x24e43ed8f5d942a 0x2e43088cdf1e5a 0x222a00ec4fd003a) (w 0x222a05cc87f1aa2 0x2e43a246118c2e 0x2e60bd81a31122 0x10bc10584f7131d)) (q (w 0x15f41b28363092a 0x2ab45be8533060a 0x153409f857f1682 0x5ec159887f0212) (w 0x1e6443b87e51106 0x954773420b9122 0x13dc44684b316a6 0x15f424a849b085e))) (q (q (w 0x4fc2bf8b7d0a66 0x21fc2a688771106 0x1e64341817b0416 0x20ec05c87bf1122) (w 0x1ba205cc01d09fa 0x223424d8b31186a 0x343a105c2b30596 0x86c0a5848f1e92)) (q (w 0x43434a86930fce 0xc2c18481270246 0x82a1b1ca0d110a 0x21fc1b188910a7a) (w 0x7405c84fd0376 0x22345ad887e8417 0x1e642a687bf0596 0x2e821b1c8910346)))) (q (q (q (w 0x3d0408687e700ca 0x28340bd83630616 0x22440d187990a9a 0x13f400e80b90416) (w 0x294316871e803b 0x105c027841d0d3a 0x126c35c866100fa 0x14c4299849d092a)) (q (w 0xf9468e404f8d7a 0x209c509862711fa 0x29604a828480fb 0x29403e8d091205) (w 0x1cb40f4804f0d36 0x5c579835f060a 0x239c18a83130bd2 0x2d043fd84590ae6))) (q (q (w 0x4ec0a58149067a 0x227c3fc88f9099e 0xacc3e581091142 0x42465f807c809f) (w 0xd245da8a1280fb 0x29c474a40b98732 0x2ecc11b809306ea 0x2bba05cc35b0172)) (q (w 0x1a5427781271d56 0x3b7c0f8821d1b3e 0x1f404a8d351d2a 0xb1416780b90ff6) (w 0x23f205cc2b302f6 0x23fc235861f07ca 0x8e461880770896 0x3bc04a834502ee))))) (q (q (q (q (w 0xb543fd81e106e2 0x42436f8ca88417 0xd8e11c8ec486b7 0xacc423820b06b6) (w 0x2e475b80531932 0x1d440bd84cf0ae6 0x5ec02788470f96 0x13e42387510d06)) (q (w 0x3adc05cc36300a5 0x57e0af83410417 0xd0c1a48ce10171 0x13c0bd815f068e) (w 0x241c44084fd0376 0x9fa027c01d0ea2 0x240a05cc3471e36 0x57e5a98b7d0936))) (q (q (w 0x14cc35185e711fd 0x239c4fe85e90472 0x241c3d28361142a 0x5ec75b80530212) (w 0x239c4fe815e86b7 0x57e3d28907142a 0x1e941b0835b0566 0x13c0d187cb120e)) (q (w 0x13e00e8881108e 0xc2c0a5810d0ff5 0x2e321adca0d1e52 0x1ba40f78be51536) (w 0x1fec4e3814b1c6e 0xaf475b805312be 0x228447d835b0596 0x13c27e8a0d003a)))) (q (q (q (w 0x1b243fd435b8376 0xb2c75b805312be 0x28543504363941a 0xc2c09386930cae) (w 0x68c3d2836106c6 0x741ad89071102 0x12200ec04f09fa 0x1a5403d821f0806)) (q (w 0x11b4235857d09de 0x784157404f8afe 0x13c16a807b83ba 0x38ac001805f0236) (w 0x37419c814d0742 0x3c4a027c4cf067a 0x282c19b83a104ae 0xd6c03d83a086b7))) (q (q (w 0x26c402789e5066e 0x14c2678a150ae6 0x1ee30b88f0809f 0x1a8408c83491c51) (w 0x13bc349865705e2 0x24d21adca0b0afa 0xd8e3b0857f08fa 0x13c7108a1506b6)) (q (w 0x13e0bd81a5035e 0x23d21adc33704fd 0x39ec49943659cf6 0xb1424d8936882f) (w 0x358c3d88df316fa 0x105a20ec57d09f2 0x15f220bca150c3a 0x105c0294459934a)))))) (q (q (q (q (q (w 0x13f60bd8364882f 0xc141d081e906b5 0x424159841d0546 0x39ec49d441d9c42) (w 0x285427e841d0bd3 0x105c22c81a502f6 0x6940bd84cf142a 0x185c4654417809e)) (q (w 0x3d6473d441d8c42 0x105c27ec7db0fb2 0x13e0d2817b009e 0xaba20bc61d11e1) (w 0xd241a083a11ab2 0x15f427789bf155a 0x2854029861d126a 0x1406b8b768d37))) (q (q (w 0x1a4c0a682f70baa 0x9dc6f88ef90d2a 0xe8427780650472 0x15f41a183411c52) (w 0x1a0c6698aad0692 0xd8c0d781a502f6 0x1a6c50a81af02f6 0x5ec0d281af009e)) (q (w 0x2d4c12a854e86c7 0x2b7424d89370966 0x4fc5be8d5108ee 0x13c448b87b10ebe) (w 0x15fc2be84f909ee 0x4242a7c3651dc2 0x5ec267845902f6 0x5ec50a85e9142a)))) (q (q (q (w 0x5ec027836309fa 0x23c2027c1af034a 0x1d3c1b1c57f08fa 0x1d2c237875a88b3) (w 0x2d6c49844fd94ee 0x2d6c3ae469b8f5a 0x354434d46c98e6e 0x95c555469b8596)) (q (w 0x1a6c36446df9802 0x6940bd82cb08b2 0x123c0064459835e 0xd0c1b481e6891f) (w 0x86c247814d038e 0x49c08686950d26 0x6941858309137e 0x24e234dca0b141a))) (q (q (w 0x1a6c16584591a02 0x116602781a5142a 0x7234dc21b061d 0x384c3d8445988b2) (w 0xb2c50a857d09f2 0x18a431388c68d93 0x2b9c31289088dd3 0xf1c2d588a5118a)) (q (w 0x3d7449c472d8b52 0x153a364c2cb0d92 0x1b2450a830b01f2 0x5ec22c8a150bd2) (w 0x7402781af034a 0xaf46798d1088b3 0x31222a7c7cf0f86 0xc2c1a18341021a))))) (q (q (q (q (w 0x65c3e183a10a9e 0x740278a0d08b2 0x38a4151835a88b3 0x282c70e81ef06b7) (w 0x13e4499454f9c42 0x17a62bf857d08fa 0x388460087091425 0x8f462588fc8fcb)) (q (w 0x1f450981ed0ff6 0xb3c74a835b104e 0x7a448187e5058a 0x14cc182849b0826) (w 0x15cc47389fd16fa 0x1e9448384cf142a 0xacc3e588470212 0x23f44e8890280fb))) (q (q (w 0x3af476184930936 0x239c0af83491d8a 0x116403e87cb120e 0x284a0afc01d034a) (w 0xd6e11582cf8466 0x24122a7c54f1d71 0x241c159854f1e9e 0x123a2a7c2cb1206)) (q (w 0x123e34a86930436 0xd247ab8f55068d 0x27141b48e9503de 0x2834185810d0ff6) (w 0x123c4828309137e 0x26fc093810d0ff6 0x28342a7830b0612 0x69422c88fb02be)))) (q (q (q (w 0x175c2e3401d803a 0x282c1628f1282bf 0x13245e644599746 0x14dc22c8b170d26) (w 0x5a40b0834502f6 0x17a222cc01d0376 0x11640bd801d0a6e 0x1f9630e8932891f)) (q (w 0x22965a088278632 0x3d124d8c4f911e9 0x159a22cc459091e 0x116600e84590346) (w 0x123e0b481610685 0x7422c89c78ace 0x27462648e5688b3 0x274429b817b1c85))) (q (q (w 0x3ce222cc01d08b2 0x3c843af49d189f2 0x3ce47a349e589f2 0x68c4f281a302f6) (w 0x274449d49e582f6 0x5ec4f28a778ec2 0x742b384590346 0x159a22cc01d138e)) (q (w 0x116600e8459034a 0x5a40b0820b0689 0x720b4c01d08b2 0x1f200ec1690ace) (w 0x11c445f407d8a9e 0x5a62be85810a7a 0x1a44261840b0a55 0x175c4a0420b8d26))))))) (q (q (q (q (q (q (w 0x153e32b8a0288b3 0x8ac4e3c2a10501 0x2934621876c93cb 0x2934542877095cf) (w 0x3a6407f8764949b 0x7bc1414a85899e 0x105c0294b31854a 0x79c0068e8296b7)) (q (w 0x2f5c16982d496ef 0x2e861bc814902c2 0x2e8e37c8d590231 0x25f411986671255) (w 0x3744de82d4979b 0x2e8a61ac01d104a 0x182403b4ba3904a 0x2c074824102ee))) (q (q (w 0xb4c35a82d504ba 0x26bc5d183449887 0x31262778ba386f2 0xb544fd80d90269) (w 0x10434989bd0ce6 0x1be408c4cdf904a 0x35664d78d01868a 0x3562624cba11891)) (q (w 0x337c08c8377186a 0x744128c490376 0x333a624c4ef0d1e 0x1f5c3338e8b0b76) (w 0x30ec57787c91812 0x12041f6846b07a2 0xc007808b1796 0x6ec71585270a3e)))) (q (q (q (w 0x2e8461a814d135e 0x5ec19e833901ba 0x199c3f44ba1803a 0xee400982d5186b) (w 0x30ee2b88c43170a 0x241d982010bbd 0x19d45c286910772 0x147c61d81dd17ae)) (q (w 0x26bc1a28ba30a4e 0x372a5d1c3790346 0x337c08c4c3b84ba 0x332c6a54c43904a) (w 0x18246e54ccf85a6 0x2c5e58cdf8482 0x356647582d50026 0x35645eb8ccb1ae1))) (q (q (w 0x30ec621851f199e 0x23c2665c8eb068a 0x332c1a48d5998aa 0x1a3c6214ccb80a6) (w 0x372e3048f149887 0x175c1dc859b1796 0x15c43338e8b0fd2 0x1eb26f9ca0b0a3e)) (q (w 0x15f429f8e138c3a 0x2e8c0dd8ccb1c6f 0x31245d0801d02f6 0x2bc43c74ba180a6) (w 0x14dc1694ba38f92 0xde441a857d111a 0x21fc6a0810902f6 0x332e0bd87bf1076))))) (q (q (q (q (w 0x3adc00e8c491742 0x244cd4ba180a6 0x176c11083cf026a 0x11aa624c5710d2a) (w 0x124400483b31292 0x17c462485271796 0x19cc1208b770c12 0x1ad4359815d04ba)) (q (w 0xd044e289af17ae 0xde40d1848f0686 0x2526020813482bb 0x3444a486f916ed) (w 0xd044e2814d01ae 0x13bc34788250686 0x44006814c8df3 0x350659489409893))) (q (q (w 0xddc34788251892 0x17d41da8c0a9d07 0x46c07b81349817 0x302c12080030016) (w 0x19cc354859d0bb6 0x1043498b290d2a 0x26f4741834716ee 0x20942b886f906ee)) (q (w 0x3a5237cc4ef0d1e 0x35c0688949059e 0xd0c1a089c5029a 0x25245bb8c3b104a) (w 0x35c4d78341104a 0xd0c4e2814d01a2 0x252661d8cde859f 0x240c605c1091069)))) (q (q (q (w 0x333c4a488e7108e 0xd04167851f1796 0x27140a68013135e 0x2e8c3e542cf8686) (w 0x356402942cf859e 0x332c1a480531c6e 0x3abc440494982f6 0x14c16783491292)) (q (w 0x2e840ae81bb0df2 0x283a0aec17b003a 0x14dc1b142cf97a6 0xb3e3a7817b059e) (w 0xb3c1b1c4591c39 0x24c2167c6951416 0x14c30e89499a12 0x1a4c32b82cb0566))) (q (q (w 0x13bc167c1a3059e 0x57400e80531d6e 0x2e8e2b488f09743 0x14dc5f04c3b8e9e) (w 0x5ec665c57d141e 0x333c7378940999f 0x3adc50582cf024e 0x57400e8ba100a6)) (q (w 0x97410d81e6859f 0x2f5c35a81c90d2a 0x123c1a089c5024e 0xb3c185830915ca) (w 0x574506801d06f2 0x182c71585f8859f 0xd8c5078ba18466 0x333e27786951416)))))) (q (q (q (q (q (w 0x282c667837706c5 0x1eba1b1c4ef0d2a 0x333e2be853f1a12 0x1a4c32b82cb0566) (w 0x342632b8cce99bf 0x1ac4359860f0ac9 0x3592667cccf0cae 0xacc5058e6f1a12)) (q (w 0x333a684c30f0596 0x49c28f8d0906ee 0xacc00e817b19be 0xd8c5ad8eb70596) (w 0x574167801d00a6 0x27141bb800c999f 0x2e9c11981e699bf 0x337c0a681c7068e))) (q (q (w 0x49c41286950436 0x333c185830915ca 0x5745058a0d059e 0xdcc74a415d803a) (w 0x354446f42cf86ee 0x333e2b882d8974f 0x5760ae8d0980a6 0x2d025d3cba70e99)) (q (w 0x23d4422887f0632 0xc644994d598f92 0xa34741c39b1c6f 0x3234755c61d0eb6) (w 0x1b9275ec05302f6 0x7b424a847708f6 0x134c26a858103d6 0x20ec27c8109060a)))) (q (q (q (w 0x220c43b888f0e8a 0x14c22a817b1d7a 0x29ac2be46e58566 0x3cbc39c48778d12) (w 0x1b943df87bb0fb2 0xacc6ac817b0346 0x2292372c05302ba 0xd740e948838566)) (q (w 0x22961cc8323063e 0x220c535c9a51911 0x13e457848838ae2 0x3b9e44787991d7b) (w 0x3af43c748839106 0x1b944418f138fb2 0x574029817b1ab2 0x13e45d146e58566))) (q (q (w 0x6a441c8f50e9e 0x1c6c37886cf075e 0x1a1410a85a30e32 0x14e423d86b30cae) (w 0x15f44a985370a76 0x13e430e86270eb6 0x14c44187e50037 0x29a4322471986f2)) (q (w 0x13e424d857d0a6e 0x21fc447888d0c8b 0x1f2432287d69107 0xde444187190fb2) (w 0x17e2322c17b0346 0x2bc43d64719884e 0x29a649984f91107 0x5ec5d1cb5b0c3a))))) (q (q (q (q (w 0x1b94165864500a6 0x11540ae801d0566 0x1b9627c85688c8b 0x42418c83e51491) (w 0x250442889330e46 0x356630e8ceb19ca 0x223c3a286e51115 0x9042f78d588dcb)) (q (w 0xd044e2814904ba 0x123c1bc86b50686 0x141004d5980a6 0x2e8e5d180529e2b) (w 0x135434583d1183d 0x3aa40f481ed11da 0x21fc08484f90632 0x307e3e488f5108a))) (q (q (w 0xc4c37a835d0d81 0x259423a8399062a 0x13c45348f1b851e 0x14fc2bf857d09ee) (w 0x245c40788550f62 0x2592794c053116a 0x2bc43d68f2d8632 0x3ca427c8c8909f2)) (q (w 0x356460f8ee700a6 0x740ae805302f6 0xddc7074c1f8c8a 0x1c6611e87189913) (w 0x33925d0c3771741 0x1b943f2801b8036 0x14c0bd81a306f2 0x35663f280528dcb)))) (q (q (q (w 0x383e1b98ebb0d61 0x1eb44e2828f14e9 0x4340858af10e4a 0x1c9627c80530616) (w 0x35624ffc9ff1229 0x1b94773817b0e4a 0x5ec3228c1f16b6 0x57600e815d08aa)) (q (w 0x5ec4d489651201 0x57475b46459102 0x15c402982d900a6 0x78412e8bd882bb) (w 0x1c963fe83408dcb 0x2ee23fec9151d45 0x18744654a7586ee 0x13f42c04bb98c52))) (q (q (w 0x307e27e857e97b3 0x254a751c62111fd 0x2b943914ee788da 0x71c1844f298672) (w 0x3d06003800d1e73 0x3ace505810d1d65 0xf2c1e68565132d 0x222c1b083989e8b)) (q (w 0x23fa7a3c9350f5a 0x239c46087a515a6 0x3c9c49a4f498f96 0x1d8429e874e9e4f) (w 0x1eb454a89349e9f 0x3d5e5e0888a9eab 0x24d26bbcd770fb5 0x5327acc7ad06c2)))))))) (q (q (q (q (q (q (q (w 0x4fc4784f6180be 0xdc45c54f638f5a 0x4645bb83469717 0xfae1f584ec9ecb) (w 0x574276cbb900a5 0x3d9e79788e282bb 0xd1a7b4c53f15a5 0x1bd27b5cb771892)) (q (w 0x33822a3c54b0a8e 0x1d3c47b854b86a2 0x202449a4f6d90c6 0x2bea7b7c86f0522) (w 0x214449a81470c72 0x18747b6886f0eb6 0x18ce1a686329edb 0x3db602986831ed9))) (q (q (w 0x241c3a8854b10c9 0x574029817b1eda 0x25043328a0e8a97 0xe6c15a86329edb) (w 0x2144403890f0732 0xcd2148c2911262 0x42415a830504e2 0x21bc7b6829084e3)) (q (w 0x14c30e86270c46 0x152c0bd86990d06 0x14c672815d1abe 0xccc13683988523) (w 0x27a42a5c14704db 0x14c30e8b5b10de 0x1eac33289ec9ee3 0x9b41a789eb04e2)))) (q (q (q (w 0x21440a386230c4e 0x14c30e886f082e 0x68c6728d5f1ee2 0x574029817b0522) (w 0x1f6c27c8e7484e3 0x3cbc3a142918fb2 0x1d3a4f5c83910e6 0x3aa273ac8f51e5e)) (q (w 0x263a797c39b04de 0xc8c29d853908f6 0x15f44a9834b069a 0x26941468399128a) (w 0x21143dd874110aa 0x3aac42487df107a 0x14c0bd89eb0c8a 0x2112322c15d04e2))) (q (q (w 0x3afa3efc79518c2 0x21943d289fd069e 0x14c0848ba31352 0x211c4d287de93d7) (w 0x3bea3efcd5f13d6 0x1f643dd87bd069e 0x19140d187df0f1e 0x9c60ae817b04e2)) (q (w 0x9c4322cceb00a5 0x1f7e30e886e84e3 0x3dba4f5c15d00a6 0x2e8e029861d02f6) (w 0x7a4139832d1291 0x105c32b8d970732 0x187434989bd104a 0x46429b8b3a9293))))) (q (q (q (q (w 0xe641a48ccb0afa 0x187450582fb12e2 0x49c187830b0c4e 0xa3403f894909de) (w 0x5ec30e8ba30eb6 0xee43f4494980a6 0x26f43338d890a3e 0x25240dd49719416)) (q (w 0x27ac138815d1abe 0x51c4b4826c84e3 0x2526029861d082e 0x27ac0bd82710346) (w 0x1a8a138c05319ca 0xd447574969942a 0x9c475c49eb920e 0x1d0c2b4886e84e3))) (q (q (w 0x2bc43cb4ba382f6 0x218c27c8ba30346 0x5746af817b10e6 0x14e44c74ba384e2) (w 0x11dc4a2857d0646 0x365a755c0a708f6 0x1fc7554ebf83ee 0x201c48788ad09f2)) (q (w 0xd341a589330eb6 0x3aae029861d0732 0x2e8c0bd84171502 0x5740298d5f04e2) (w 0x1eb427c8c609503 0x14c30e84171266 0x357c1388a810346 0xd442a5415d82ba)))) (q (q (q (w 0x5760ae8eb884e3 0xc8c36085470af9 0xe641cd835906ba 0x169c2d186848a97) (w 0x19140ae8d108b47 0x2a0671d8d9682bb 0x2e8e02985711771 0x2f04437415d82ba)) (q (w 0xe641598a2e98c3 0x1fc3ad4a2f860a 0x1c0a71dc0530c3a 0x15dc29847038a7a) (w 0x1994498849b106a 0x4240538703126a 0x283c403890f115a 0xa3430e88df1282))) (q (q (w 0x15de0c7854500a6 0x1a0c2be86391269 0x15dc4284639831e 0x14c30e894505c6) (w 0x14c30e875b031e 0xe622bbce3b16b6 0x18740c7857714fe 0x11ec01b457780a6)) (q (w 0x74412980a70146 0x1c0c37386c306ce 0x7ac7708c5b0d72 0xcac0848a2f037e) (w 0xa340a181450276 0x63c4a282e30a8a 0x474029861d11be 0x14c146818f0732)))))) (q (q (q (q (q (w 0x38ec2bb8c8f0eb6 0x2d6c029861d02aa 0x3b5c4e281cc806f 0x1c8a051c2cb1c8a) (w 0x25045078bb517ee 0xe641a48143941a 0x14c30e828d031e 0x14c30e8142837f)) (q (w 0xdc0df875a83a3 0x211201bc0530c3a 0xe620dfc8d30212 0x39d442241eb831e) (w 0x274447a4253831e 0x3c842be42e3831e 0xb8c53b818f0a7a 0x6c49942e3831e))) (q (q (w 0x18741718379082e 0x187446f818f00a6 0x18743ad8053006e 0x4ec37b401b80a6) (w 0x351449a8f510c72 0x4ca01bc61d031e 0x124002801f01ee 0x1a4c3398bbd081e)) (q (w 0xb8e6a088250d2a 0x25121b3c4ef1105 0xd9c1714545831e 0x18745ad803706cf) (w 0xde029818f02ba 0x151c37984f10af9 0x1b040e9847708f6 0xd641ae8315014e)))) (q (q (q (w 0xda1accce1128a 0x3c6c3ad40378036 0x2bc42bf84f709e2 0x1d4c3a087370a7e) (w 0xdc3a787470e76 0x342400d818f00a6 0x21041468358806f 0x230c040874b0f3e)) (q (w 0x63c45e88930fda 0x2bc436085e48103 0x203c3d8835d014e 0xc4c67088b5122e) (w 0x63c2a28319062a 0x63c7b3807f051a 0x1d7c75e873680ff 0x94c535807f0e9a))) (q (q (w 0x63c0298081006e 0x1e6c5b840378036 0x1a842d2825506c2 0x1a4c49a86570d3a) (w 0x13bc27b84f108ee 0xd9c6a2857d0afe 0x63c029861d0c46 0xb8c472407f96b6)) (q (w 0x14fc2be8a9509de 0x63c03f88d30f42 0x254c23d854a80ff 0x226c3d188f509f2) (w 0xa340c788e90fea 0x1664561408180a6 0x13e449b8925125a 0x14c42be84930936))))) (q (q (q (q (w 0x188c709813f0a7e 0x14c040818f0c4e 0x1bcc45289448103 0x15fc283850308ee) (w 0x238c3d0853f0afa 0x225c46b87f111a6 0x14c146807f0102 0x18743ad407f831e)) (q (w 0xdc029807f0103 0x1c8200dc15d0036 0x10dc303847f0e0e 0xde556835f0d3a) (w 0x1a74350843716e5 0x29e680834280ff 0x94e1a08c8916ed 0x26bc12986e50231))) (q (q (w 0xee41d985c284a7 0x149c30483cf051b 0x11646a08941141e 0x1ad4359867304a6) (w 0xde44d78bd705a6 0x94e29b853d126a 0x1a4c32b80370afd 0x63c7974037831e)) (q (w 0xd045e68cee85c7 0x52429882d50936 0x20944de80a70276 0x13dc01b893506f2) (w 0x2c5c3478d410afa 0x1874311841704a6 0x29e050818f00a6 0x1a4a129c23317b5)))) (q (q (q (w 0x29c16c42d59716 0x310c37c40a780a6 0x13dc01b435989de 0x351449a8b170afa) (w 0x188c30e80a1031e 0x2e84507403780a6 0xdc3d68af106b2 0x2d6c0c780530c3a)) (q (w 0x14c16c801b014e 0x29e41382e2806f 0xdc0298c8d00a6 0x26840c78db285c7) (w 0x15cc01b805305c6 0x28347948142806f 0x109c03542e38296 0x1c8c036806b847a))) (q (q (w 0xdc415d8359941e 0x282c50682e303a2 0x1c8a0e8c0530c3a 0x74415dc08b1bae) (w 0x74650680530c3a 0x18746a2818f1ea9 0x2e8457b8ec885c7 0x5740a68059141e)) (q (w 0x2834029861d0576 0x2bc41b183468577 0x2e847598723047a 0x18743d68a0d141e) (w 0x1eb429f82bb00a6 0x14c30e8b5b05c6 0x6c01b81d1031e 0xaee73d892483a3))))))) (q (q (q (q (q (q (w 0x2fdc171ce7b0e4d 0x2fdc4c543638576 0xd8e1b1853d124e 0x43404781ff1a31) (w 0xaec17183678072 0x249c1b3898a8577 0x52420b82bb0a7a 0x1aa15dc6270296)) (q (w 0x2fdc3fb806d0116 0x1ae50688ef11da 0xd8c001808b06b1 0x187415d8a0d00d6) (w 0x3bc2035c6230c4e 0x1ac46f42bb8296 0xde40a1406b8c3a 0x2bea035c61d00d6))) (q (q (w 0x1ac029414389f2 0xc70c406b831e 0x3a1c1b3872e85c7 0x8cc2fb43598c46) (w 0x29a420b43639ea6 0x116630e8ccf086f 0x11de0068e1d143d 0x1ac0c7845900a5)) (q (w 0x116608c8f6a80d7 0xdc00d81d100d5 0x96c0b7401b8ae6 0x350a01bc375068a) (w 0x3b9c064406b86ea 0x1c0088e9c83a3 0xdcc1bb8f6484b7 0x151e17881188a8b)))) (q (q (q (w 0x6e00d84550ae5 0x152e001800502a5 0x15de4a08599141d 0x24d22f2c00d02a5) (w 0x179231cc86f04e2 0x18e420b45e58022 0x18e6029861d031e 0x2bec42b46c38036)) (q (w 0x10c6d786928dcb 0x2d02373cdbb1796 0x24c415a826d0c66 0x3db4428890f100e) (w 0x187434c8683031e 0x105c0a386230c4e 0x14c30e8d5f10de 0x1aca319c6c30036))) (q (q (w 0x19d41c286e70ac2 0x1bde03981708dcf 0x4e237cc6730d25 0x5c402080731796) (w 0x25b2381c0e90022 0x46458c470781ba 0x1cee5058edb0bb6 0x4da3a3c0ef025d)) (q (w 0x3b6c2078b19060e 0x1a543498673079e 0x2faa3a5ca0b1796 0x22aa3a9c3870ac2) (w 0x3c1da8c0d0c46 0x1d2c6cb47ed8772 0x76c1c3875312e2 0x1cec609474b83c2))))) (q (q (q (q (w 0x2f2c41286950d26 0x86c6cb473b9416 0xfb23fbc695137a 0x37cc6cb81f712c2) (w 0x282c2f287f709de 0x17c03283e30a96 0x36721f1c70702a6 0x71a2f2c0ef070a)) (q (w 0x1fdc6cb800d000e 0x3d02413ca0b137a 0x86c74548838232 0x494185830f05ae) (w 0x26dc0ea806f02e2 0x158450588271106 0xc3c10c812e80df 0x1bc074810b0022))) (q (q (w 0xf0c2b085e507c6 0x63c3f6874b0e76 0x30341ac41259416 0xee40078013076a) (w 0x1796029874b06b3 0x15841f1870300dd 0x282c373873b0786 0x3bc1c2817280df)) (q (w 0x17941ac806e87c7 0x15cc0c78053024a 0x18cc00d815d0d86 0x4960e58f3880df) (w 0x63c02989490fbd 0x2142037c01b00de 0x14c6af861d014e 0x5760c7826c814f)))) (q (q (q (w 0x63c0298eab082d 0x4113827286b3 0x1af40e981e90d72 0xd2c1cd8323061e) (w 0x11fa000c18f069a 0xfcc29d86ef0e0a 0x134c26a857d095a 0x13e42c085a31dc2)) (q (w 0x168c1d7800084e7 0x89c29d86bf0a6a 0xacc19a857d0382 0x3e408381030616) (w 0x105c0a381eb04e6 0x11540c783590142 0x13e402986230c3a 0x14c30e886f1ab2))) (q (q (w 0x6c6af806f014e 0x1f9427c88768003 0x51c0ae83490726 0x18e44378001082e) (w 0x357c0c780530c3a 0x2e8c2b9801b00de 0x6e1bb8bf28003 0x1be30583871a95)) (q (w 0x3ae2053c2c11c19 0x13bc41a40018002 0x52c0a487fa82bb 0x89e03680c083d7) (w 0x17e2139ce570d25 0x1d4c119860b0852 0x468843598ae2 0x11fe66b8d0c8003)))))) (q (q (q (q (q (w 0x1796086810b0e21 0x18ce00780130e25 0x18e61ba837119ed 0x1afe46486011195) (w 0x1ec2361c3710fe5 0xc6446746e79e1e 0xe1467c47039082 0x443914705870e)) (q (w 0x1e7a39dc00d000e 0xad46b9474b8332 0x263a3f2c5930fbf 0x1fb647487f51136) (w 0x201c48788ad131d 0x1ede10c87b6904f 0x21de497853d11dd 0x9961c5826502e1))) (q (q (w 0x22962fb82591bc9 0x230e32780830ca1 0x17da4a4cbab0681 0xad4711495384ce) (w 0x186c44549618936 0x3b5c06f834292db 0x25b443d49718caa 0x27463358690931f)) (q (w 0x30da35dc6bb0681 0x7a46914a2f8786 0x6000864494ef 0x221a322c83510fd) (w 0x2a5643d8a7f8c4a 0x2b7257bc1830f31 0x52c3f34b5b8826 0x2e8e12b8b7696e7)))) (q (q (q (w 0xe9c12f82ab19f1 0x2eae0d28dbf159a 0x2f36460861b1201 0x2fae08c80111dad) (w 0x17125f9c4f909a9 0xe9c609c21f042e 0x60c0c687369887 0x7841be8d2c98b7)) (q (w 0x323608c8ed69913 0x333e17682f50ca1 0x220e0f380111105 0x32be62d8caf0e71) (w 0x32541548d4f1d29 0x1f41844cd7835e 0xe8c302836f042e 0x1f60008b0319ae))) (q (q (w 0x22946f785ad16ed 0x186c3914cd79c36 0x34060d283a499df 0x386c6488dd116ed) (w 0x34660bf87a49a13 0xc24572810b038d 0x18743914d438616 0x3d1400680070022)) (q (w 0x14c1c0837d0706 0x2c140004d598002 0x1ac42108a5a9b5f 0xabc13187090d6a) (w 0x296e1d183a1035e 0x296a6d9c18314d1 0x13b40008d591b5e 0xdfc66b4d59941e))))) (q (q (q (q (w 0x1ce427c8b7e99af 0x2dfe3ea8d770fb2 0x46df8cd71599 0x29a266bcd59141e) (w 0x24d40c18357155a 0x240443787ad0faa 0x335c50a861d082e 0x13b42b882291ab2)) (q (w 0x19bc6964a6980a6 0x2c0c52d4cd783c2 0x42768a0f06de 0x97c22c4a5b94d2) (w 0x282c6a783a70746 0x1d3424c87a09b5f 0x5ec0d7801d0933 0x1eb46d78db29ba3))) (q (q (w 0x1f5446f804f1606 0x13b42b8861d082e 0x296c534800100a6 0x2c5a027c0531d6e) (w 0x2c146578d4112ce 0x296e029861d1b82 0x37045828caf086d 0x13c52d80530c3a)) (q (w 0x15c430e88df0002 0x14c75b805309da 0x2c5c6a085e8886f 0x237c3ad853d031a) (w 0x187420b89350faa 0x370402984ed0ae2 0x13e21b8001009e 0xe840d2801d0719)))) (q (q (q (w 0x13c75b4437874e 0x27140a6404f80a6 0x35044994a5b8686 0x1eb457884ef09f2) (w 0x3704657861d082e 0x14c0008b051ab2 0x35646e08caf0932 0x458284ed0ae2)) (q (w 0xa443e344999d72 0x385c50142918ae2 0xf344758a0b0fd2 0x20544418e1b0b5e) (w 0x36fc566834906fe 0x29a61ab8aac879b 0x356643187a311ee 0x36d41ab82b30dd9))) (q (q (w 0x1ecc0a187b09b67 0x24ec6d988729be7 0x15f424d84f9126e 0x36ce6f9813f0a62) (w 0x141c3768dfb00fd 0x2bec62282b30a06 0x21844718db506ae 0x1e84472889711ae)) (q (w 0x234a376c6231b66 0x1bb665786ed06ca 0xb2c051834916a5 0x37ec311807e8147) (w 0x14c42be84ab0146 0x1e8409f8c4508f6 0x238c46b889711ca 0x60c70940a391a6))))))))) (q (q (q (q (q (q (q (q (w 0x15c41e68ce51be7 0x12642768001009e 0x1eb4534886e9bf7 0x37ec30e8a69926a) (w 0x15c402783cd142a 0x37ee27684990002 0xf346fd8dd11b5d 0x13b42b8804f0932)) (q (w 0xf346d94daf8002 0x33946f982d906ca 0x15c402783cd142a 0x36bc27684990002) (w 0x358c0c18afa86cb 0x220c3f988eb0f4e 0x353c30282a9102a 0xf341b28dd1074e))) (q (q (w 0x4027857119ca 0x25021b2c4ed0932 0xf363488649165a 0x21d2596cb7f0f8d) (w 0x6342f4853d101a 0x13e458440818102 0x23c447a874f08fa 0x63459940818102)) (q (w 0x234c46f874d08fa 0xf34596808111ca 0x85c1848d970566 0x2b341d38349043e) (w 0x7742b881a51606 0x49c1d140819b82 0x305434a830f0692 0x1e3c21b821f042e)))) (q (q (q (w 0x15c43e387db0522 0x370465781db03ba 0x49c5dd8810879b 0x1a54348830f17ca) (w 0x76c0ee821f042e 0xe9c6e8838c8bd3 0x76c0ee85e90742 0x1b2430e86ec8bd3)) (q (w 0x77421b82170612 0x37046578a1503b6 0x10de2b885e9079a 0x11f43768a0d0145) (w 0x1e84469874d188a 0x32bc1e685e9086e 0xd946e08081142a 0x1264000804f0ae2))) (q (q (w 0x1ffc184408189da 0xdfc0a38e95042e 0x2b341d388650692 0x28e6df81a51606) (w 0x2c3c5af82b318ad 0x1f41d3436586ae 0x23541b28865003a 0x1e944fe8a150ae2)) (q (w 0x1f2c47389070146 0x12640298081009e 0x1aca000c00109da 0xe1433a801d8416) (w 0x1e1c0cf888a809f 0x63c0c4877080fb 0x63c0cf87648103 0x4470d8c8c8147))))) (q (q (q (q (w 0xf360088cfa86cb 0x7dc2eb8e8b1b2d 0x6240c18762886f 0x1d940c9878e8933) (w 0x2bc420b44998932 0x1e1c27d861d0f5a 0x15c4135800105b2 0x424c85750c3a)) (q (w 0x38522f4c57504d6 0xc3c18485c701b2 0x1b2610b821f1282 0x1bb61358ccb055d) (w 0x1bb23ffc9af1105 0xe8c1d081a90d92 0x9ac0008d7f0706 0x244439d46ed8aea))) (q (q (w 0x17a42b886ec8e77 0x1ffc5608be08ddb 0x24a402784fb0d92 0x9ac16c87870742) (w 0x187431185710aea 0x9ac00086ed0706 0xe0c56f85e90aea 0x2482027cceb0bd2)) (q (w 0x142446745e987aa 0x2f044a346238eee 0xf3647583cc8d93 0x1ad2376c50910e5) (w 0x142439a47ff82c2 0x15fc31184710ebe 0x15a43ea44718afa 0x13c5dc480d8e72)))) (q (q (q (w 0x20465bb882c809f 0x2e52475c0d301e9 0x217a4fecc4b04ba 0x15c43f94a0d8ae2) (w 0x28344304adf9d0a 0x187429e8934941b 0x24ea584c57d15e3 0x1dba587c78d0a12)) (q (w 0x1b2431146ed8dda 0x46bf85710d93 0x15d450a857504d6 0x37225afc57d165b) (w 0x15f429e88e50ae2 0x1c6c2cb4b7f8b02 0x1b3c72788290066 0x246c49d847b01fa))) (q (q (w 0x14f47a7878d1172 0x16042be84350a72 0x2dfc26785730522 0xce2ba826b0002) (w 0x2c3c2b8853d08e1 0x9ac00080331afe 0x14f46e440338aea 0x15fa148c5810afa)) (q (w 0x239223dc4fd15e2 0x3cf47a74597974e 0x1c6e2be853d0d9f 0x1e1c3c68d510e69) (w 0x15c42cb871b09f6 0x15d4135800108f6 0xe8c0bd81a9082e 0x165e55e88d288f7)))))) (q (q (q (q (q (w 0x283a55eca151ab1 0x11ac1da83cf0842 0x2c642df85d51772 0x220c17886770612) (w 0x2cb434786950d26 0x34dc135857d09de 0xaa405880bd082e 0xe840bd847b036e)) (q (w 0x15d413580010746 0x1a540198d3a88f7 0x15d4135800109de 0x3d3c2b48f268b7f) (w 0x10ac72a4af18afa 0x87c2df8af0965b 0xe8c1d0817b0556 0x13ec472447b88f6))) (q (q (w 0xaa439d45bf8f1a 0x1a4c270857296ff 0x2e9e17682f50616 0x11ec1bf85751579) (w 0x2f0455688d0957b 0xdfc55e8d3714d2 0x15d45058ba71106 0x351a534c47b0692)) (q (w 0x15d413580011a76 0x2af469b8b5e957b 0x2d7e23d837b157b 0x2af25d3c6291d09) (w 0x29a45af8ba706fe 0x28547214a6988f6 0xbd450a8e4b0aea 0x15d4135800106f6)))) (q (q (q (w 0x2af6534857108f6 0x42be8aad0b7d 0x11ec1a4857504d6 0x282c441837f142a) (w 0x29a42b8847b0aea 0xdfc7a14b5f957a 0x2c225d3c575079a 0x35fc5d385751afe)) (q (w 0x29a42b88abd16be 0x11ec2ba826b0002 0x1e9c57c8cd294d3 0xdac44188151d02) (w 0x4534836906da 0x29a623d857504d6 0x3a0255eca151471 0xdec6cc837f0312))) (q (q (w 0x9ac0008a690932 0xe9a534c47b0aea 0x23c257cc2ab0352 0x1a6a584c8bf0c36) (w 0x1a6e349869109c2 0x2c2414884ef1a81 0xa46534826b15f2 0x34ec47b81690e9d)) (q (w 0xa442ba826b0002 0xa440198a6915f2 0x2bc20b4ca6915f2 0x43bd88d309f6) (w 0xa462b8857504d6 0x2bc42df853d1559 0x15d413580010522 0xcc20b42918ae2))))) (q (q (q (q (w 0xd2457c81690522 0x2fb2019ca6908f6 0x77410b821f1776 0xa465e088f082d3) (w 0x15d401988bf142a 0x23447b4892e95e3 0x336c69b8aad0f66 0xc2419b83391ad6)) (q (w 0x13bc59486950436 0xe340cb83490afa 0x34dc23d81db03ba 0x2bc42b9869b0066) (w 0x1dea34dca690aea 0x285413580010b2e 0x153c34945978aea 0x165c2be84ef0b7e))) (q (q (w 0x434d8571142a 0x15d4019834904d6 0x1b242be447b88f6 0x450a854f8aea) (w 0x11ec2ba803304d6 0x15c450a8e4a8b2f 0x4019847b0b2e 0x1d92019c57504d6)) (q (w 0x1cd20cec18d033a 0x6760ce87390312 0x29a4019849915f2 0xce2ba826b0002) (w 0x365a23dc4fb0f05 0x3cdc448459793b6 0x13c01987bf0102 0x1a6e2ba826b0002)))) (q (q (q (w 0x21fc43d853d1ead 0x1a6c27d887d0ae2 0x1efc04087711122 0x9ac000804f0066) (w 0x132c07a40338aea 0x462027c16f02ea 0x6a4769469b99a6 0xdfc1bd83cc8d93)) (q (w 0x2bc61c18c1894d3 0x14aa5afc1191399 0x3a2c4de8c750bb6 0x10d425b8828974f) (w 0x2a0225bc94f08f2 0xdfc3644a8183ba 0x44408981cc8d93 0x24ec6da87b097cb))) (q (q (w 0x35fc78b4c1590e6 0x315e0ee8ebe9833 0x24fa646c2bd1c15 0x2fb42ef83c50816) (w 0x387a49fcb19057a 0x332e00681e7000e 0x34b2672c4dd0c9d 0x33944de4b9d973a)) (q (w 0xe0420f4ce58cce 0x33ee3338d64883f 0xc2458c82170741 0x34ee17882d69a6f) (w 0xe04305867b083d 0x34f669e88628cf7 0xc2c18782171c39 0x35061b789af1ade))))))) (q (q (q (q (q (q (w 0x15f26a3c5690e71 0x12de2e68581096e 0x3ce22e6c3910065 0x138c55b4d598022) (w 0x36fc12d44e3805a 0x96e0c68c5b0eaa 0xe8a157c263055d 0x42c562475586fe)) (q (w 0x316e30e8786958b 0x358e5058b371b2d 0x3a026b5c26b1281 0x37546cb4d998582) (w 0x87c2e24b199632 0x1e9a6d9c1f71b5f 0x35022a6ca390a9a 0xdbc1d18695024e))) (q (q (w 0xed421381249b93 0x1e1c27d88de9ba3 0x37ce6c988dc9bab 0x37ee3b784fb10c1) (w 0x382e3b184fb0f41 0x2fc06284090095 0x10262208cb88097 0x2a1265cc2691d69)) (q (w 0x52c0354a8585f6 0x2dfe1558b7e80d7 0x33c2382c3790e09 0x78433d4cf19212) (w 0x382606c8e088cf7 0xd62709c1dd1cfd 0x2c0c5d5435980d6 0x2dc62d28b709757)))) (q (q (q (w 0x2122d2c5a50e3d 0x62c4a240858b5e 0x25165058b368e3f 0x20a2559ca0b1565) (w 0x7743fb48298b46 0x10de0ee84368fef 0x288a59bc1831889 0x1e1c49988df1c4a)) (q (w 0x1d3c29f8736988b 0x97612e8b769c2b 0x2b22408c1191021 0xedc3274e1786ae) (w 0x37161ab8dc49c33 0x1f243a781850ef5 0x240c55e89069c3f 0x3a944784abd920a))) (q (q (w 0x388e46f89310f0e 0x38ee1b583691be9 0x35fc3be80fd1bf1 0x356273ac8d50f96) (w 0x79c34d8007001a 0x282c341836902d2 0x87c5f6416984be 0x3b8444b4d5983ba)) (q (w 0x3a761338dee9cff 0x3400881c71a35 0x3aae70d81e7000e 0x72a759c1ef1391) (w 0x7ec6f04eb58592 0x218427c88649d7b 0x248431288ca9d7f 0x38cc6814ec9927a))))) (q (q (q (q (w 0x30543ec4ed38472 0x33c630c8cf0982b 0x291276dc0d90229 0x248a770c1fb13e6) (w 0x249a778c92b0c3e 0x2372787c92f0c3e 0x18944604f1b9e66 0x18944684f2191fa)) (q (w 0x3ca630c873a9e4f 0x3af42d489ab0745 0x34643e54f2f8546 0x239268cccaf0ea2) (w 0x33c2799c90709f2 0x33c61d383a306f6 0x33d24cec37f1339 0x3cbc0fd83a500c2))) (q (q (w 0x1ea430f87aa99eb 0x23b430f88ee9e5f 0x3cf60be87a49e6f 0x165632c85950c85) (w 0x1d0a321c47d1e9d 0x77477a4f419aa2 0x3d3e14f83a09deb 0xd241994f5186fe)) (q (w 0x3d9630b88fe9eab 0x231a7b3c2a31489 0x3c9c4934f698c42 0x21bc30c886a9e4f) (w 0x3db630c88fc9ed7 0x35a413f4f6f9202 0x3dc615383a09ad3 0x24026a3cd470f95)))) (q (q (q (w 0x3dce49988df09f2 0x23d27bacebf10e5 0x365408c4f778a7e 0x3a5c74487c89ef3) (w 0x3df61b783a29ef7 0x36d2735c2c91cd5 0x35c6d34f7f8566 0xd027c0c1150026)) (q (w 0x38747c1c30904ea 0x3e1e30c89249f0b 0x126c5864f899266 0x3bf27c6c53d1f17) (w 0x7246f74efd8112 0x3ca67948e9e9f1f 0x3e4604080a30f7d 0xc2a7c9c3511405))) (q (q (w 0x18643894f958596 0x13243294f978e46 0x3e6e0c787d49f33 0x3e761a2837708ed) (w 0x31247cfc1ef1775 0x258c1a3837306ee 0x21fa624c2cb046e 0x11da7d0c7991b56)) (q (w 0x2dca23bcf9d0462 0x1efc0c187990292 0xd0c16481c896e7 0x43c6624f9d868a) (w 0x3a40d1812e998b 0x2bde57b87be9f47 0x3b227d2c2b30669 0x194a71ccef91c72)))))) (q (q (q (q (q (w 0xb241a3449f893e 0x18d41cd4fa78472 0x63c3c74fa98b02 0x1c4257bcaf70332) (w 0x63c3e24fab831e 0x63c3e84fad90f6 0x3eac3f34faf910e 0x3ece1bc8f9c9f63)) (q (w 0x28d60998a35025d 0x2bdc5b981491f55 0x3eae02180c096e7 0x1f627dac2ef02ed) (w 0x187c4444fb7831e 0x6ec0984fb9910e 0x17f41da81ca9f77 0x3ef67d38239068e))) (q (q (w 0x3efe389861f0e5d 0x21d214bc323052d 0x7bc13f4fc195f6 0x31066208f9c9f87) (w 0x21ae435862510bd 0x321a070c0e11645 0x321e16b8b2385e2 0x23227b4cf69123d)) (q (w 0x3da67b4861f0c4a 0x3f163e8861f0fa5 0x376a7e3cafb1e1d 0x117c2144ddb81ba) (w 0x3f260c78d0e88bf 0x2dce57b814b16e5 0xf3a7e5c8a30ac5 0x63c4424fcd8976)))) (q (q (q (w 0xd445134fcf8f9e 0x2d5e5ab83309fa3 0x3c12592c1ff1649 0x61c3bb4fd383f2) (w 0xf0c3048b4c9fab 0x127e336849e969b 0x19b616684a30ca9 0x22fc3cf8ab510bd)) (q (w 0xef41d98958956b 0x2ad635f8ab49faf 0x1f143cf8db510bd 0x1ade54286b69fb3) (w 0x17d2542ce2b0bf9 0x3e3a7edc441089a 0x1e27c7c1cd03ae 0x2b9c1cd4fdd84c2))) (q (q (w 0x31de11b8c769fbf 0x3f8648888af079d 0xee41db8013196d 0x3f961a88a3a9fc7) (w 0x24a2526ca4d1075 0x1cda7f3c41d0c36 0x2c327f4c18b0302 0x20243df4feb8926)) (q (w 0x1df474d87ca9fdb 0x3eb4460419d833a 0x23fc0c788889d37 0x3fbe0c7887e9f5b) (w 0x1f227f8c1870ef9 0x3eb43e94fef9fde 0x1f240c087a29fe7 0x1dc40be87be9feb))))) (q (q (q (q (w 0x61c3b14ff78f32 0x2ad655a88d09ff3 0x21e27fdc18f1781 0x228c2b54ffd830e) (w 0x15ae5a28599089a 0x158a6e7c5a91b9d 0x22227ffc3c3078a 0x22fa800c87b0c42)) (q (w 0x239a801c8ef0c42 0x11347e54fef9fde 0x3a527e5cb450b32 0x3f9c4645005992e) (w 0x124c61248c9883a 0x16644518b3d16d2 0x2c2446485371d92 0x3f2c2d68c5e984b))) (q (q (w 0x23245a28b910ad6 0x2f022b5cec9184a 0x2a6c1d34c258312 0x3fe60c08ff89f97) (w 0x401e3bb8b3f0f89 0x36fc4ce8d871c35 0x51c3df5009834a 0x40365888776a017)) (q (w 0x23fc3d28e8d1685 0x1e940c087ca9687 0x1ac257bcaf71102 0x192476e897d1d5a) (w 0x7ec75e8e1b0622 0x4053810f07fa 0x2e642b24e8d8ada 0x3ab65a28599089a)))) (q (q (q (w 0x2d143538feb158d 0x1f2c790856b0a6e 0x239a7f5c8c90ada 0x1ca27f5cfeb0ada) (w 0x3ab476447298786 0x40462b58575201f 0x46417781350a9d 0x194410d840f09ce)) (q (w 0x1a9c5d2894b158e 0x2d142cc83df0c16 0x373c2af83cf0a6e 0x23247f590110ac2) (w 0x1e92808cec90ad6 0x36dc4614b6196c2 0x2d142cc8e8d0d4e 0x3fac7c880431d92))) (q (q (w 0x15842af8dcf079e 0x5ec2b68ce915ee 0x15ac19588c92022 0x21fc52c87a28abf) (w 0x15ac4de855e9d1b 0x15b480788c88abf 0x3b340ce4feb8ad6 0x2f342a7900f82f6)) (q (w 0xe0c2b68acd0a6e 0x3fae7f584ed0ad6 0x3a5c198455f8abe 0xff47bc830aa023) (w 0x157a053c10f014e 0x26422afc56b137a 0x1d2c43d45118a22 0x3de657b857c8e97)))))))) (q (q (q (q (q (q (q (w 0x404e47f86211181 0x2d0a80ac6211219 0x26542884b438a6e 0x15ac2af8b43132b) (w 0x6643d64b438656 0x15f43a5861b1116 0x14dc7bc8b428333 0xcac2b5899509de)) (q (w 0x2ba4198474b8abe 0x5041a78493129e 0x1e944808b6111fa 0x3ab40cc89051102) (w 0x265427785370e96 0x5062af832b0ad6 0x21fc4738b830f45 0xcac29b89950282))) (q (q (w 0x5062af84ef0ad6 0x404c6bd897911f9 0x2e14287877d064a 0x23ec48288811202) (w 0x15842ae855f09de 0x21ea0ccc56b0282 0x15f403e861b201a 0x186c488407d89de)) (q (w 0x66403e850f118a 0x5042b0855f0a6e 0x2c3203ecfeb0ad6 0x199c3e5901116aa) (w 0x50424c857c8283 0xd2428c851309de 0x1e8c0c982908283 0x50445f88e70ef6)))) (q (q (q (w 0x144c2618537199a 0x1f428c856b0cce 0x2c4444241418abe 0x23ec3c089af0706) (w 0x146428a8141170a 0x157c277807d0a26 0x158a03ec5370ad6 0x5061df83c10ada)) (q (w 0x1a9c2fa8cad1155 0x193c3e181470282 0xedc1da889d112a 0x1f629b807d0772) (w 0x1e3a0c9cad30f79 0x3fdc7fc87650322 0xa46192877a8333 0x217c43185370325))) (q (q (w 0x64e03e879710da 0x462289c6010d39 0x1e4a28ac2c50456 0x12f47cc45199766) (w 0xd1428a83428abf 0x5240e48b6c8a2b 0x25d451445638296 0x7fc0898aa68d3b)) (q (w 0x1940a481c88e97 0x1ef23c0c96317f2 0x1e4e42c8865031e 0x7aa4a7c1490399) (w 0x139c553499596e6 0x57a569ced103ee 0x7f42e4415f83e6 0x7241a04ae987ce))))) (q (q (q (q (w 0x2ecc28c89750292 0x253e0a5894e8a33 0x2c4616581f70611 0x1ef2035c06b0019) (w 0x14dc42c8b439ff6 0x2d56432886f10be 0x231a5b0c2370391 0x21ba463c8cb0c32)) (q (w 0x3e6642f8f798c36 0xe5c14383491a05 0x113422089ca9fd7 0x12f42648ed09fef) (w 0x3fe63748052897b 0x1a4a7fdd0071181 0x2d0c43750078992 0x1dba5a1c85910ca))) (q (q (w 0x15b45aa4c25984a 0x60c6304b5580fa 0x217c29b87970f7a 0x403603e856d10ca) (w 0x3092809c18d1a29 0x404c3a1862b0002 0x40341c187bd10de 0x217c2b5853716aa)) (q (w 0x309603e856d10ca 0x3ab2806c6231b55 0x1ce2756c56b0ada 0x6567f4878f032a) (w 0x3fa67968bc11209 0xacc79882391ac1 0x47fb8565093e 0x1c0c42087c5201a)))) (q (q (q (w 0x230445f88cf0f3e 0x3fae7f5839a9ac3 0x2cda7fbc2390632 0x1f64482900d88de) (w 0x3fdc47a87b11266 0x1f544a38daa9fef 0x3fa447887ad1202 0x14dc7fb80530002)) (q (w 0x214480687ba9fd3 0x3fa44228795108e 0x2324612856b1ac2 0x35862b68af70ada) (w 0x220443d85371ead 0x35862b68d6115ee 0x3d5e4828f2d1201 0x1eea7dbcfb71209))) (q (q (w 0x25227f4c847031e 0x335c003822b1ace 0x7f45748e510bb2 0x25261bc89af0a32) (w 0x211a6b3c54f1ead 0x46b3885518a2 0x2e147b4894900a6 0x15ac2ae8379135e)) (q (w 0x314629b8c251ac2 0x27945d88db9000d 0x14644a4808d0b36 0x1f2a4a4c379135e) (w 0x252400080a31fe2 0x2e142ae8c5119d2 0x35846128379135e 0x145c7ef49498ad6)))))) (q (q (q (q (q (w 0x8742468ce90822 0xb1408c82a5043e 0x340c1a083e1050e 0x8761bc82390a32) (w 0x252c5d885d91a11 0x13b228bc3df0b32 0x15744a48359043a 0x30941bc89af170a)) (q (w 0x1d1210ec56b1ac2 0xb1408c82a52026 0x176611c8d030682 0x7b45268a310ee1) (w 0x221c2ec80530002 0x40045da83590a2e 0x21ec41d88810f7e 0x14dc4d78b85043a))) (q (q (w 0x30946b083790aba 0x201441641ed8ad6 0x188c7fd421d86de 0x11c475145179182) (w 0x5ec2a744718a2e 0xdbc29b83a31e92 0x15b42b58c2503da 0xa7c15184588a2f)) (q (w 0x466b8d6f0a9f 0x7b41b789af0a2e 0x145e2b6856b184a 0xe8c0bd81a908e1) (w 0xdbc28b856d0a6e 0x2c0c2b58c2503da 0x11c60f68c250a2e 0x20b468182c50a9d)))) (q (q (q (w 0x145e1b789af0472 0xb8c2518e0907d5 0x127c1a1821d0a5a 0xaa422c42e386de) (w 0x17bc74743eb8556 0x3f6c2b2449f8c92 0xfac6b7452d9732 0xb8c16283a3036e)) (q (w 0x15b4394836f135e 0x7b475685170002 0x11c42b6856b184a 0xb14151811885c7) (w 0x26bc11c882d1a06 0x123c1d1451786de 0x86c018448f86de 0x193c26c84e70822))) (q (q (w 0x26c24f81170d4e 0x5840d48ba9091a 0x4641d183e1007e 0x15b424782c512ea) (w 0x2ed44d78b850ac2 0xb8c1ac851706de 0x15ac61281ed08e2 0x26e2619006807f)) (q (w 0x2d7a0f6c5d71d15 0x7b42cd42e39c36 0x116434984d90c9e 0x26c666837306ee) (w 0x30942b68f450cce 0x260a04dc56b007e 0x17e419b869309b2 0x33342b286ad0882))))) (q (q (q (q (w 0x1a4a0f6c56d0cce 0x309404d81ed0986 0x26e2b5803f0cce 0x26c1bc89af1b11) (w 0xfe2b58c25007e 0x217c0c9855d1685 0x26e2b5807d0a6e 0x1ccc5fc880312c5)) (q (w 0x258a0c9c66d0e02 0x2562032cbf900ca 0x312455384eb17ca 0x1aac56941ed83f6) (w 0xd6616589c519be 0x1a747ca81110299 0x1d2c0f68e0f06b2 0x159422687291e8a))) (q (q (w 0x64a0f6c4bd0ada 0x26c2b581ed0b36 0x39143c04193807e 0x26c0c981ed86f2) (w 0x3e520c9c03f0ad6 0x11042fc823d17ca 0x12f42968565089a 0x7b42b6856b007e)) (q (w 0xfc2b5819316aa 0x1dbc3768b3e8327 0xe440198053014e 0x15b443287bd10d2) (w 0x1f401f81930ad6 0x39ac10e40a78a6e 0x15ac0c9848f0596 0x29e01f80a70596)))) (q (q (q (w 0x143455f8bf119f1 0x199c2b0806f170a 0x2ce41c4406f90d2 0x307426c8ccd142e) (w 0x15b439486930986 0x1f4434809b00de 0x15ac0538667007e 0x26f426e830a80df)) (q (w 0x26e33382cb1da2 0x33945f2897b0b35 0x33e46ee8f670546 0x17341be838100a6) (w 0x1434432844d1a96 0x21a403786930a22 0xfc05386670136 0x22aa01fc07d0ad6))) (q (q (w 0x193c35386210bea 0xedc1da88950282 0x233a01fc03f0772 0x115c2bf406f94f2) (w 0x4440e4407d8a66 0x391a04dc3111a7e 0x9414240a787fa 0x50616483070396)) (q (w 0x26ea0c9c0251cb5 0xee470c41ed9cba 0x3a6435b87ba843b 0xd6624984d28623) (w 0xf863f4866b17d5 0x217a22bc0270409 0x23443cf87c51c2e 0x1236744833288e3))))))) (q (q (q (q (w 0x12343e48e970665 0x127e2c58692891f 0x23ca25ec2391509 0x291402944d98a7a) (w 0x14461cc8c55050e 0x1a4a28bc3210d81 0x1c40dc452d9b22 0x38340db40c38186)) (q (w 0xa7c117827e8a9f 0x17665c281788ad7 0x11ac2e485f30b3d 0xc00581148cdb) (w 0x30e06180c68d5b 0x30235bc4470271 0x2dc0bc46ed82ca 0x1d2e30d88cc8e67))) (q (q (w 0x377a113c08b044d 0x4ac06448038016 0x3d2095c07302e2 0x5d426382ef0252) (w 0xd141a1805b02ee 0x1642094c14b0016 0x117a263c1b115a2 0x11a4141445f887e)) (q (w 0x24c2402c1f302be 0x9d433649498c3a 0x209449b466d84ee 0x28c648184ef09f2) (w 0x72a53cc1f912b5 0x3982553c0a50126 0x64c08a4abf8592 0x7e416481c695a7)))) (q (q (w 0x220259fc30f0616 0x2ecc25e40338066 0x2c9a5a1c56f1aa6 0x29dc26b4b2783fe) (w 0xad45a04a77860a 0x2d7e24d8d8c96ab 0x1fca5ccc4191bd1 0x10a25f5cd5f17ae)) (q (w 0x1c6604bf98882 0x2a5c4374c25801a 0x31465a087d49893 0x14d2660c2b510dd) (w 0x1f743ea4cdf827e 0x954125833299cb 0x29365738a4c8497 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,26598987721399481596559367),(13,9335147005211651268781),(14,76473745668175471400419480),(17,69521204585161304847884436),(25,1008911881928704047),(27,6899861494274374975636),(31,133605495595214),(34,7822338328240803946633),(37,435805674616520401644369838214),(39,465519862336850895076083253388),(41,1425454),(48,96768768655499),(50,1094478076094898315),(53,8412557569709195894923),(55,9298276038911934242894),(61,876634),(62,3579082731498452025370),(63,20771540470983943131799324541116284994),(64,864774697848676383),(65,950361788171845811),(66,626471715551038917278556504230),(67,396364601467789343),(77,532372856547274895651708911754),(78,117659959230615),(81,83569393803297),(82,932341341542989959),(83,8412557571358933221526),(92,56523776109121263293095958),(97,4543774792309250267780996622565512),(112,14161469587),(113,465520163276740927363072892954),(128,117570471175457090184601610),(130,963823652343128097),(139,1062978719843991756),(140,1026919683100868776),(146,873798942822842502),(148,8117544776917985763467),(149,36558171682014199202284711022618157201),(150,1121515062189244466),(160,480377259277109102104450097290),(161,4612231007314721300512),(167,12483526811),(168,64080595611984007657504902),(174,977344347165614102),(175,1121523314097250473),(180,76171513983568989845381297),(201,824254950485975175),(202,85771571175457),(203,1008912432088178718),(204,105563586494497),(206,123155504037921),(223,963870381855465495),(226,168799994745461830155495944966730982686754),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(232,3570100274883991978216511746088991),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(245,8264983604474263158880),(246,842269349196906635),(256,8523413684433464967302),(257,1035923583082487942),(258,1035927981128999046),(261,9187577550176570228888),(265,1053941280395296874),(266,108807788399861599707005000),(270,16376553667),(275,62871780292669494613074056),(276,117660227911766),(282,16309141534),(287,837765199746654346),(288,1053937981860438154),(289,1053944578930204810),(290,1053944579064422538),(293,59927343505434),(297,73148682903179255057121453),(301,477896845173195353846318374943),(302,1067478468093370536),(306,41875144472763757057525538908229812372),(310,2398346977998631338010),(312,37782289463144991374442527),(313,76171514087164425658622131),(325,122105197422654854925770786),(326,15571148995),(328,684613669854126137),(331,544971291791458321),(332,123616834470152191827386402),(343,1067450430144184464),(347,11289668611578937106450),(348,11289920813158069854226),(349,7896048723000072126550),(359,9335061411529963667552),(360,837769598330101906),(361,1139547611231649980),(362,9187451429043353919642),(363,1089973376486105234),(364,14362001455),(369,76473745663674068514472104),(371,563000535318700064),(382,14362722390),(392,117659959230487),(404,1990686),(428,116004383023126),(429,1008909132479422560),(433,1058470169796780186),(434,8966144558197707735208),(435,8523328107792261324935),(468,932341341543014539),(477,14794739153262386675778),(486,98967590600794),(492,12027736546106405347334),(496,616567590220394194411441193128),(497,76472675473257231524511897),(500,963883583378350214),(501,68915893003518413089505425),(502,569515289851756770775348134022),(503,1035945575865442438),(510,100617059377302),(511,127007620407462),(514,16711819465),(516,128657693171867),(523,737327),(525,2028466291749516073564784185065478),(526,1687659),(527,1139544861915488429),(532,113263389532298),(533,128656552321162),(539,9335174024610325127337),(541,846779546028318867),(545,129207784546474),(547,1026942225639678146),(553,119311374639259),(555,1035927981128999055),(556,8412557569709464420508),(559,114912589373578),(560,14564114486),(568,9298086856937903341610),(569,8265069165717538734161),(571,76472970648196653763477643),(573,8486186877131357364311),(575,9335169527061367193779),(577,8412670175645416308881),(580,8412728724089973784721),(582,702594531178397727),(583,85765933981738),(588,85772108308513),(591,136905574064289),(594,117661972979858),(595,133055269986450),(601,20771621605574722358532351492748804162),(602,9135411188751258165245873797788206449078548275226),(603,20605488388512722794080815482061471776),(606,8670987631525918793884),(611,564568668108990981562980049041),(616,7896161342680993431751),(620,1089939836951601245),(622,14564352151),(625,119310837670039),(630,1687726),(633,122408203798455938494070850),(638,113259362132049),(642,4612203964823819771933),(645,2434136767347830231678982132613144),(646,9187505488733838868674),(647,8412692696941886718105),(648,69822624243666292723646496),(649,563013732679901276),(650,73450656103665879947215002),(651,1012665177679264893948108488729),(652,73449401725068867697614982),(662,1121515066753458342),(674,9335079425928473149594),(675,1103507265045233832),(677,12483518599),(678,69216759120104999225139260),(679,67707778822627528040218768),(687,133605495578802),(689,58639802126322834567553158),(691,138553499295900),(692,508960090112655377),(693,1058452027049615526),(699,16309313710),(714,4612231017211399823410),(715,1089975026156232870),(717,15705358563),(718,16242229475),(719,16242262243),(721,8121000024),(722,277331515939561726010775109666),(735,9298122867041077305433),(741,139104060145757),(742,106115153797167),(743,1010195646232350740450671951938),(744,123708011577497),(745,13282160193960348811304),(748,5132014190835235914860768030523532),(750,136355080093896),(751,128108541313192),(752,136355079848104),(754,824242854582894622),(756,1035889492785487943),(765,9335174031210683580598),(769,544983387358937113),(770,869290396869722256),(771,13429734148749316948012),(774,1058458625931321514),(776,12885778496),(777,130307833036972),(778,138554371571884),(785,9150512885652569923662),(789,869298093920854161),(793,126456924520550),(796,851283145185796126),(801,9297807593624872656977),(802,7084067686645966045206),(805,136905506840755),(813,8633913992245169733770),(816,13724918087124272185396),(817,13724936101522781667380),(818,9335174031210683621558),(822,599232802154984686535585423531),(829,9335169527061300125869),(830,1117027414004367540),(831,1135041812513849524),(832,1135043461982617780),(835,292766414727798813),(839,16711983320),(845,810746350761476216),(846,601709588411321238805166506118),(854,117657945956491),(859,564567458777279922725404704904),(860,14351864145614343323654),(861,6936818038307289350166),(862,14315123789751604543522),(863,1053955570891857998),(864,15089887040847405711394),(865,64684505060910222651138134),(868,106114483200145),(869,14647165183078376472610),(870,14794739135668052885538),(871,76167639856514552707088416),(872,436896998114123801),(873,1008923976020402319),(874,2150183021712667094620374800023562),(875,128657222672470),(877,3186995),(879,106115422855322),(880,36272091640008663909163026),(881,2515266397298923014271456770277404),(882,76169041687463665823301664),(883,9150404801458388541468),(884,15436726319),(885,977328953398583327),(886,547232367410423296172934414472),(887,14647165200672710262850),(888,3187015),(889,14942313105852063088706),(890,15052993570294320398402),(891,66498483964537087903039633),(892,139104932790485),(893,262473514573395310948597170186),(894,134702725243034),(895,5132063721132041249219137427275970),(896,1099011914909311159),(897,9150512902143969075257),(898,1139514620849135674),(899,100615717068947),(900,129206173704365),(901,73450914551752541345202310),(904,80273610948638),(905,1035908187906162790),(906,1089951383434608754),(907,1094503917571121322),(908,1062978718568767627),(909,9297807584828376940576),(911,292764765259030545),(913,80273610948720),(914,8633923006042299809964),(915,1116972981198831736),(916,123160135016604),(918,15369683150),(919,1053922586415644778),(920,436897547668414481),(921,544756790596415182150296567953),(925,98967590600816),(926,1094498417932353582),(927,1044962121035997319),(931,6678442016945168629896),(932,391858252256043039),(933,133054732320881),(937,139101979648157),(938,106114483224733),(939,1035907085978312785),(948,684627416971264024),(960,73449401725068868234485894),(968,8523350641186648252554),(969,1008911882129981473),(987,126455515504777),(1006,4243161012903637934105),(1007,4243192539750297198647),(1008,819735405792378934),(1009,837749804301860922),(1010,8375339773454902059063),(1011,864771402066083904),(1012,1099011914909532372),(1013,1099011912359174291),(1014,27203930336646697224339496),(1015,927821796849270862),(1017,963869287847886934),(1019,9335174016363987919017),(1021,1008886590141939808),(1022,1089970077414260850),(1023,9335115454173991379099),(1025,873795096478441611),(1026,9187518994032545357993),(1028,562985691509030944),(1030,648571678561140766),(1032,76472970675220451356410024),(1033,9187329797762916778016),(1034,1135006073687965820),(1036,414381199000330269),(1042,139104932790453),(1043,33853022344527157685223464),(1044,2515318406800537372743199611224130),(1046,1139516821147631786),(1047,119311374639255),(1048,76473708765685620539818156),(1050,517963990832963606),(1051,16912449615),(1077,126457663143994),(1083,1135035756072149085),(1089,1026921332435419304),(1105,133605831188693),(1106,8707921672960839467182),(1121,9003105606937009897652),(1123,15436726350),(1124,1917134),(1141,954862089062776981),(1182,15436726385),(1183,623997044361362731621621809320),(1184,1884334),(1185,1425511),(1186,9298280542513172742311),(1187,1117015863091658841),(1188,16241279023),(1189,1094503917638443206),(1190,1040432131049119914),(1191,1022419930287661190),(1192,544971292261220377),(1193,1058470169930997930),(1194,544971292731129894),(1195,15839617219),(1196,9150625517433353994438),(1197,1058448728514674830),(1198,100617059221639),(1199,100617059246215),(1200,34760565381073157854027831),(1201,1094478076094898346),(1202,508942495779250208),(1203,85769423954013),(1204,9298167905236441464892),(1205,1058439924568932382),(1206,12885549120),(1207,1884267),(1208,8966135550998989988018),(1209,123154966519841),(1210,8965991420966902775942),(1211,282280554095039643588122443794),(1212,544997684231733304),(1213,1062978716488294539),(1214,139104596893867),(1215,562985691509096480),(1216,1044962122311065775),(1217,1139547611231568050),(1218,1044888445837303838),(1219,963850593868234838),(1220,707150362641645626),(1221,1134987379708313724),(1222,9298028310144358809756),(1223,13825998912),(1224,9335079445721964413122),(1225,1139531664957218976),(1226,67706930290402990635401249),(1227,16980418780),(1228,517946396431925270),(1229,963870386218524806),(1230,869290946961080477),(1231,1139516820342284448),(1232,9150548936445525671993),(1233,1040432131183337622),(1234,9150593984536427307062),(1235,1121529912374952103),(1236,9150593972441799458873),(1237,69823878667341090608521391),(1238,14315123807345938333762),(1239,16980418748),(1240,1116946039942357079),(1241,13825351710),(1242,1687582),(1243,100616656593031),(1244,113262583488576),(1245,846779546028261515),(1246,139104933011672),(1247,106115422896301),(1248,16309330098),(1249,846779546229497995),(1250,103366643826827),(1251,788225053955334286),(1252,1058448728581857446),(1253,1062978718233223343),(1254,1139547611231699122),(1255,1094504467595583658),(1256,136905507012789),(1257,517964540790104090),(1258,1139547611231748312),(1259,1916958),(1260,1035945575462789254),(1261,103916131229862),(1262,1597543),(1263,1884355),(1264,1044962120432017583),(1265,1040432130981970062),(1266,842269349196734606),(1267,15705161758),(1268,1134992872366907451),(1269,76170591209447962200891424),(1270,8929061886975671803965),(1271,842269348726947979),(1272,113262583988288),(1273,15503745190),(1274,783706608773414958),(1275,121508115734677),(1276,126458200178774),(1277,116560246309013),(1278,1094503917571096749),(1279,15369650290),(1280,842269899086741643),(1281,563013731606028348),(1282,1917031),(1283,869295345141883022),(1284,869297544702107818),(1285,2040037),(1286,102260353384506),(1287,1917102),(1288,128657893621807),(1289,128657894260832),(1290,138553498763357),(1291,129206173802669),(1292,138554371612844),(1293,123159598211216),(1294,4612231017210057261081),(1295,1139513522210095258),(1296,562985691307573277),(1297,544999332425170969),(1298,517946946456313882),(1299,73446855664506345412321311),(1300,8633918497494601515146),(1301,76473560948512811589664939),(1302,1135043453391888414),(1303,74962366992199753001443526),(1304,76473487323662800707592279),(1305,54407565543407564495143048),(1306,50780788071051228687237254),(1307,563013731203112989),(1308,563016481593065532),(1309,563012083009683516),(1310,123709420347478),(1311,1139544860908757149),(1312,97311141625888),(1313,56522963956923382255321110),(1314,1040438178832842927),(1315,1040445325188653191),(1316,8523413684425008275478),(1317,97311141593120),(1318,1116998272919207993),(1319,76169447916702588443394204),(1320,544999332425162777),(1321,129207784136843),(1322,129207784038539),(1323,544971292731113504),(1324,292766415130460189),(1325,846779546229506194),(1326,139102985822269),(1327,864757652734271518),(1328,1117027414004408500),(1329,252231819058208793),(1330,544965794837291033),(1331,517946396499173398),(1332,869298643206905946),(1333,5030592243527460782342438541246496),(1334,139104060407989),(1335,103915594293390),(1336,96218677321870),(1337,98410049232934),(1338,1139539910891774106),(1339,69823804402924402805981206),(1340,8670811988390866698375),(1341,128101225529400),(1342,1139544860908855483),(1343,126456722743360),(1344,1089995916877160617),(1345,15705161775),(1346,8670987631525918752924),(1347,7084252354570109820987),(1348,8412710712439907877058),(1349,864790646137094288),(1350,1103501219409182857),(1351,7084401006900703273116),(1352,9187505493132019597506),(1353,563016481593114706),(1354,126457663193152),(1355,4280162589091381600311),(1356,16711876713),(1357,136903694622889),(1358,1058442130840731787),(1359,292764215570333721),(1360,133605831123122),(1361,8154415755863763951803),(1362,8597209675625951494338),(1363,512565815771121345115649622159),(1364,1094477526070542490),(1365,869297544030929050),(1366,9187041551993266470944),(1367,139104060383445),(1368,1139547611231781084),(1369,9298280542513172734119),(1370,9298212968724599898190),(1371,977398780709625990),(1372,544988885588344857),(1373,292766414593564689),(1374,76171477310776463539830844),(1375,842273747041968275),(1376,121502545149984),(1377,1094498968359362743),(1378,100617461899411),(1379,1099011915513651410),(1380,270248416054075421),(1381,134705811759192),(1382,106115489833113),(1383,414381198463688735),(1384,8412728726838417309849),(1385,64684283645937042022654098),(1386,571997214079711165617330774162),(1387,134702725243050),(1388,1139544861848600780),(1389,436896997308620825),(1390,563003285842771994),(1391,810742502201671758),(1392,1425487),(1393,563003285842837578),(1394,12282380423),(1395,1116992773347090489),(1396,1040455773166362759),(1397,396364600662482969),(1398,102815746965565),(1399,396364600662482975),(1400,139101174210705),(1401,123617277192009961460531234),(1402,61057026490673648194666635),(1403,123158188490785),(1404,106114214764689),(1405,563003285842886688),(1406,463919145969901590),(1407,436896997308817433),(1408,563003285641101341),(1409,106115422724249),(1410,139101174210713),(1411,73450914556265487358607560),(1412,1687642),(1413,6862999541770311876754),(1414,414381199000559647),(1415,9298275989428407902297),(1416,1094501715594895529),(1417,123708011675801),(1418,13356163207),(1419,119303521927200),(1420,73148498426729119549341864),(1421,396364600662286361),(1422,4243215057748501389391),(1423,2515308503280075497729613917339700),(1424,98414009008210),(1425,139102986346675),(1426,1040455772629557383),(1427,1040455771018903687),(1428,136904701575337),(1429,409860555399315487),(1430,579418810166048820720061988999),(1431,1121529913046130869),(1432,824254950418817166),(1433,563003285842821152),(1434,128108541313191),(1435,436899197002965021),(1436,1121529911972389045),(1437,1139547609687883957),(1438,9298276039463033012434),(1439,7158178974346683531402),(1440,391843957598208031),(1441,8670987651866951114927),(1442,73450951463264434129584322),(1443,563013732679770189),(1444,995357646565670929),(1445,12953452605),(1446,76473561160204537420161218),(1447,127005875159175),(1448,1139544861915709645),(1449,73448811145479500027363354),(1450,4243142982560129671199),(1451,824241199207899162),(1452,1139540462862344379),(1453,914299450343251994),(1454,9150404799260976144438),(1455,4243188036150669828125),(1456,7158178969948368552070),(1457,544983389170819097),(1458,4612231017210392879133),(1459,1139544860908806301),(1460,1135036313882042570),(1461,9298253517067185127626),(1462,7158129430352400441490),(1463,134697892724818),(1464,277331515939597768003812868140),(1465,7084391982655930638369),(1466,2271889873848535090615370251567138),(1467,1026919682631098536),(1468,563013732679901244),(1469,16711876725),(1470,562999986703556637),(1471,869293696008462448),(1472,544757697290793403921059741836),(1473,436899747295928349),(1474,9335079443521531822237),(1475,127005875314838),(1476,563016481593196636),(1477,1103484725190959258),(1478,873798944836411558),(1479,1139544311153000629),(1480,9187573052624927908041),(1481,623996742166823858302160109778),(1482,1094504467595583690),(1483,1139544312226742453),(1484,4243233072146943696922),(1485,1139544311555596466),(1486,1139544861848338609),(1487,2515266406971510306941989988876316),(1488,1139539910891774108),(1489,1026919682966642856),(1490,127008761258150),(1491,626472924476808986263375126680),(1492,1139516821147566234),(1493,869281050014130234),(1494,1089975025887764626),(1495,8929066404872709161106),(1496,1139544311555645621),(1497,846779546028187787),(1498,1058449279075721355),(1499,9298217483320551882939),(1500,1687599),(1501,133603213631654),(1502,65289816489413132611166344),(1503,58336611337117062203711518),(1504,508960090381475872),(1505,8560329705972183711912),(1506,16712106073),(1507,1121523315976560841),(1508,70126220951343373106135234),(1509,9187505488733100589209),(1510,15034073184),(1511,1139539913106604205),(1512,139104932921525),(1513,1139539913106481325),(1514,1139544860908806325),(1515,1139547609687875765),(1516,927820694585802784),(1517,8929070911221921120426),(1518,842273746773524627),(1519,842273747780214938),(1520,1139539913106366621),(1521,7969754636150751019153),(1522,1022435325195247754),(1523,76171514204267913521299656),(1524,100067437764751),(1525,76473745560083579966652502),(1526,1135044011537268916),(1527,977398780709626007),(1528,136905506881717),(1529,544988887064821782),(1530,139104597278893),(1531,127005875183751),(1532,121509860958346),(1533,1121529911972421813),(1534,53199119357155448965939336),(1535,842270998732841130),(1536,106115422879917),(1537,8966153550553756868782),(1538,1139547611231731889),(1539,125908511481958),(1540,517963990832963654),(1541,4243161012903638130719),(1542,8670987639222433071242),(1543,963823652813062173),(1544,563013732679778385),(1545,127008761061545),(1546,9298276008122253246514),(1547,1121523315976298665),(1548,614085967227338115000784568352),(1549,297140974714950986839901093940),(1550,1026942225639629000),(1551,927820694585835552),(1552,1121529913046376658),(1553,75264598438093461523185876),(1554,68915929865478614002499726),(1555,1117015867454570701),(1556,851282596369686674),(1557,1094477525197996179),(1558,138553901154351),(1559,136355079921832),(1560,111611974123661),(1561,508960090381090833),(1562,9335174031210079502548),(1563,74962366992199753001402566),(1564,116009685147786),(1565,648571678695817248),(1566,57128644878783260614418486),(1567,1062978718233125003),(1568,58639839069354977142194310),(1569,1040455771689918624),(1570,76171477310770965713387576),(1571,1058448728716075162),(1572,56219330774680893146193975),(1573,1094503917571096746),(1574,12214689846),(1575,508942496047562769),(1576,504450990779850802),(1577,6457126115804684189728),(1578,508942496047685664),(1579,1089998115900416169),(1580,117269494144196338226946082),(1581,10200932376),(1582,1044962122311000233),(1583,8412728729037172129949),(1584,6862625695166645092384),(1585,292766414929133593),(1586,292766964349394973),(1587,102816485294234),(1588,819754099772031030),(1589,13825916982),(1590,508960090112647185),(1591,119311374639250),(1592,15704965174),(1593,12214657078),(1594,133605831155925),(1595,69520134529876093897367686),(1596,792729753027223687),(1597,1058449279075868826),(1598,106114617442449),(1599,15100985398),(1600,1090000317876617386),(1601,1094503917571219669),(1602,71032915207958055708082318),(1603,9335142493365619548306),(1604,1139544861848379573),(1605,1094478076094881962),(1606,8633945524040772264110),(1607,12215238710),(1608,1058470171071824010),(1609,15436529718),(1610,106114214789265),(1611,106115020095645),(1612,8929066404873044705419),(1613,76472675500278829288685715),(1614,126458199416918),(1615,8117414157133615882380),(1616,139102986313901),(1617,128106460790951),(1618,1121529913046163637),(1619,1040428282691272873),(1620,103366643761299),(1621,544755278406032920444406988938),(1622,481935743771074586),(1623,85771571437601),(1624,1103514961828012178),(1625,9187523502575880781906),(1626,873796744135131270),(1627,8966135548799832473746),(1628,16913375373),(1629,4612194960923368349713),(1630,127005875363990),(1631,91812912316438),(1632,837732760126152755),(1633,138554371711148),(1634,6752197464743073595478),(1635,614082944101267425730824110112),(1636,1121530463070519464),(1637,1026919682631073959),(1638,9335151502765642449052),(1639,133605830926517),(1640,136904768397491),(1641,1876088),(1642,4169256924873861890073),(1643,1139544312092524725),(1644,8744666513181148037259),(1645,9298217483319410770074),(1646,127008760782983),(1647,409872651033763869),(1648,292766964282294289),(1649,136905574211810),(1650,4243255590145147723801),(1651,544750442702745451429784289418),(1652,123158188392481),(1653,12885426223),(1654,8929021365024385925136),(1655,80273610948687),(1656,8486371564852482383985),(1657,564559297937638673671957897362),(1658,614088990169261131205445017760),(1659,98967590600734),(1660,837768498281513018),(1661,1139547611231731879),(1662,8412526042313250930856),(1663,16309330134),(1664,869298093987963033),(1665,7158183480145401471146),(1666,7158183480145401471149),(1667,56826413414915840278855710),(1668,8670897555134318182538),(1669,9335169527061300076717),(1670,9335169527061367193780),(1671,864790096045736000),(1672,1425438),(1673,522480785270988887),(1674,436899746691678225),(1675,102816283992218),(1676,123155772473377),(1677,8523413693231168536710),(1678,1094503917571063974),(1679,8486466149785069477952),(1680,1094503917638443174),(1681,127008760971335),(1682,76473487157030168680571050),(1683,121510397894802),(1684,9003105604190109843602),(1685,564558995484809328130700501135),(1686,1139544861848338604),(1687,6862977020473640075402),(1688,1139539913509134509),(1689,1139539913509036205),(1690,842269349196808334),(1691,8486371572000851640494),(1692,68915671624575129729958038),(1693,1103514962096447634),(1694,1008908581582118970),(1695,968374537145409671),(1696,9334921798841735151766),(1697,873798944970449034),(1698,138548934877277),(1699,8264789925496533286942),(1700,846779544618786955),(1701,1139547611231781052),(1702,435806883542358030672054009992),(1703,106115422920864),(1704,4612194978517701885969),(1705,8670987641421523443850),(1706,1058470170803527855),(1707,123709286932626),(1708,1135044011536818345),(1709,56523923687580200839815198),(1710,96768768532615),(1711,14362820694),(1713,76171514204267911507796148),(1714,136905574105255),(1716,8633913992795529773222),(1717,1884207),(1718,65289410570967669760229521),(1719,139101174456496),(1720,1139547610761617589),(1721,517967839324987442),(1722,9003105586046356045980),(1723,138544975421470),(1724,1761310),(1725,1094503917571219657),(1726,1008923974476701785),(1727,1117015867252736089),(1728,74961924229792541808378024),(1729,563003285641371677),(1730,8523413671788208767118),(1731,106114617516192),(1733,117112015798416),(1734,436899197137412125),(1735,7896134288640320413774),(1736,134702456807590),(1737,8634085116382599127127),(1738,139101174358189),(1739,1089973376687440038),(1740,73448995856158602634133528),(1741,4807475826508591366795195292188810),(1742,626464157735231702525732356240),(1743,128104850071694),(1744,846779546430816403),(1745,1044958273214808153),(1746,70730536080009972552138919),(1747,58639839069350577686372486),(1748,1103511113872875695),(1749,436899197539835933),(1750,918845935957803149),(1751,1040455770616176806),(1752,900812294585450633),(1753,1040455771018895529),(1754,562982392370028573),(1755,7969808679346547925128),(1757,616555801939071663091001532552),(1758,1008925627905581208),(1759,106115020071065),(1760,106114214731921),(1761,9298276039463032750258),(1762,4612231017210325721117),(1763,139101174407344),(1764,626472924070831977511016300697),(1765,1139539912234213546),(1766,130305752514731),(1767,129207985881292),(1768,8670902071379067289734),(1769,15772459214),(1770,963853890657984601),(1771,12282093703),(1772,1121530459916198055),(1773,133605830647955),(1774,1121530459916198038),(1776,1117019716348870822),(1777,1099011914909589718),(1778,8707921672960638042284),(1779,1103480874954039442),(1780,517963990765748250),(1781,100617462005907),(1782,869287097797943326),(1783,1135036313881641130),(1784,8412584591307564245134),(1785,8634085150470546735193),(1786,1116991675178483832),(1787,8265105178570498179094),(1788,8929233055646141317142),(1789,7896044216647773003834),(1790,85772310077578),(1791,8265136729060617158800),(1792,70729835225346106966786186),(1793,62871780364736984255660168),(1794,846779545692528779),(1795,68915893012529460567990440),(1796,103366643605651),(1797,7895909108658951888924),(1800,4612203982418153283610),(1801,1135044011537260713),(1802,702640713217318928),(1805,124806650757288),(1806,8412557571359201657000),(1807,83572548124705),(1808,106115422871725),(1809,8929187985566685069343),(1810,1135040155125457008),(1811,869298093920968871),(1812,106115489980585),(1813,914334090999971996),(1814,9150548930945954291766),(1815,8670843516337842946223),(1816,1089995916138832007),(1817,138554237280443),(1818,5111754073522684053995493568864398),(1819,1116954284601581623),(1820,126459005190283),(1821,9150454359204419666040),(1822,6899906541816393212043),(1823,8670811983992216232071),(1824,68915893003520062491336849),(1825,1121530454144155680),(1826,133603213631623),(1827,8412557571358731862166),(1828,8412557571358731853959),(1829,74961665921305920362217504),(1830,8006783227888810475654),(1831,4464630029828476837910),(1833,8744774616617856630954),(1834,7674777890850203615367),(1835,9298262511619103187123),(1836,842270998598623371),(1838,851276548451647627),(1839,9187451422445546053798),(1841,102816619511955),(1842,1094499518383005782),(1843,8670987630975357599883),(1844,1135036313881682090),(1845,118210050842771),(1846,127005875388591),(1847,8523422685585472848022),(1848,869297544433631403),(1849,69823804974949733793865862),(1850,9150675054829426114656),(1851,8671010152272834715817),(1852,15435964446),(1853,544988887400505376),(1854,127001244287006),(1855,14361845782),(1856,810742502202212376),(1857,9150089499456022380576),(1858,927840490828922958),(1859,15705358383),(1860,85765866643483),(1861,139104933011688),(1862,7084252335328320749600),(1863,1139544861982597307),(1864,96768767647783),(1865,963853886832238615),(1866,1008905284121591904),(1867,85768014356507),(1868,963870386016215063),(1869,1008919579114192929),(1870,9298226495469085237418),(1871,1035926881885814886),(1872,139101174407328),(1874,4464630029828476887065),(1875,13087752347),(1876,391843957598109727),(1877,69823878761926028430770344),(1879,8264573726324261511200),(1880,292766964819157017),(1881,8670811988390934077609),(1882,7158178974346951868550),(1883,15033172015),(1884,15033811040),(1885,1103488573884522677),(1886,9150625516330956480680),(1887,8265105217604838694970),(1888,5111721881337825933207185560600721),(1889,15033229408),(1890,15705309280),(1891,837769598330101899),(1892,1884366),(1893,1035911484024561697),(1894,869298093920878737),(1895,138555110088899),(1896,1099011913835569335),(1897,9298217462428689891503),(1898,8966180598543021482157),(1899,1094498968627724434),(1900,15705227350),(1901,963868736749756550),(1902,1067480117562171565),(1903,792729753027199111),(1904,127005875372207),(1905,112736502093620529255030818),(1906,7896017208799139078230),(1907,941305654340493343),(1908,100616455266439),(1909,837770148085809267),(1910,1040455772629491847),(1911,9150625516330419536014),(1912,133056612319346),(1913,914281307998478367),(1914,1089973376687399081),(1915,1058443230822129803),(1916,1917158),(1917,544971293066715168),(1918,1058442681200550027),(1919,1058470169058599051),(1920,932341891634380939),(1921,8523413693231168536719),(1922,70729798237268071574225031),(1923,133056612122738),(1924,4612230989720387510304),(1925,136905574064281),(1926,9187573052624927580329),(1927,138554170458236),(1928,1135043453593067613),(1929,74959156637157203684622366),(1930,8523413684433464967315),(1931,7895769466833329635360),(1932,14362001487),(1933,128658297241686),(1934,14362984534),(1935,15101247574),(1936,126458871267424),(1937,7896075754493575372886),(1938,579425760714622238660811366566),(1939,138553901826172),(1940,126455918198952),(1941,8523413689380864647334),(1942,4464621008333423632416),(1943,128658296766492),(1944,752167662586880050),(1945,9298167937122211668057),(1946,56826044448500371395133588),(1947,15705358426),(1948,7158160957197448724614),(1949,100617126535303),(1950,8264843959342521901081),(1951,68915671624569631903293579),(1952,460557220555862567430465732640),(1953,9298167905234562252832),(1954,139103590678684),(1955,9298023790047492702240),(1957,69823804974949733793915014),(1958,4612231007314452414493),(1959,106115489980589),(1960,106114617548957),(1961,130304678666394),(1962,103907808591898),(1964,1134992875521056829),(1965,806192165813674015),(1966,76170591479696379194564639),(1967,1425515),(1968,85772310036623),(1969,85769423413275),(1970,128657893761120),(1972,15705358542),(1973,15436562490),(1974,126458870505568),(1975,15436873824),(1976,106115489980561),(1977,1117015867252408409),(1978,9150593984536695742522),(1979,1116958684795871261),(1980,12482895930),(1981,10469466139),(1982,139101174456480),(1983,806213056735731741),(1984,64684468167423723425685638),(1985,6936818045462370459823),(1986,564557484327561832542917460136),(1987,136354877866097),(1988,16644882552),(1989,4243165518152532975647),(1990,37783175050993312379396127),(1991,9298217465724473000070),(1992,105563317608481),(1993,4612208489316584267835),(1994,133603213631638),(1995,126453636219014),(1996,13825949754),(1997,61579161247777),(1998,58639839069354975732777094),(1999,1094477526070583465),(2000,7084252339178557669407),(2001,5792966772361025167496),(2002,98410250453018),(2003,8670811988390866796691),(2004,4169401058205087760416),(2005,62871558931738411075223692),(2006,8634085138372831223839),(2007,1035933474257379361),(2008,7084207325725359611937),(2009,626456299680560257235109888134),(2010,66497856869826268782346380),(2011,1117015860943790113),(2012,128658297061440),(2013,4543794599349140874029354768793736),(2014,581900129672843494267743715462),(2015,1053968766440915078),(2016,76169189261416255499747360),(2017,824255500577489065),(2018,15705358366),(2019,76170960747829380793434144),(2020,58035080944080237218766879),(2021,1121515067424448672),(2022,8412692694742863511746),(2023,125906967076897),(2024,73446855664506345747865631),(2025,70729798237272470224715911),(2026,7600743148397011410975),(2027,1117019716483563715),(2028,7600896313669322391602),(2030,918831641232777354),(2032,116561924391024),(2033,133603750527158),(2034,4612194984015327404091),(2035,15705161807),(2036,1008906376451637281),(2037,58639802121816479986286624),(2038,7084112706696703639582),(2039,123158187950113),(2041,1053965470992777249),(2042,85767947296801),(2044,15436726446),(2046,878307482668359705),(2047,138553499295945),(2049,15705161818),(2050,67706967116343191293632608),(2052,1022423230030520473),(2053,864741160529649691),(2055,8265010643115799937057),(2056,702611573675876402),(2058,15705350223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082778 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299a6b0ca2510a1 0xa4c3604d67862e 0x36260a385348527 0x22044238eb10ef9) (w 0x377e30f88fe9b73 0x38362fa843f022d 0x2e3254fc187153d 0x8e47f54e0f83de)) (q (w 0x21043818ea89c2f 0x7a47648e1983f6 0x7a470c4e5190f6 0x7ec75488409c33) (w 0x6d41d34e5b83d2 0x155435387e89cc3 0x16642b6856f168a 0x21ec632879e968b))) (q (q (w 0x3a8e1a4836f06f2 0x32381c70310f5 0x399c5378ccf03e6 0x312c6488b4300c6) (w 0x2d0e11c856f0b32 0xd043208ea300dd 0xa1c2c98d730566 0x126c4ad827f1e06)) (q (w 0x35ce45e8239119a 0x22546818e071ca1 0x7cc4648239118a 0x399e7648bb91042) (w 0x29bc74283691ca1 0x399c13c8ec903e6 0x3942733cbb91042 0x1ddc6b98e671626)))) (q (q (q (w 0x23145a188cd1d4a 0x233c3e288bd117e 0x208476488c90ada 0xa126b9c56f1772) (w 0x7a411285931e06 0xad418283350c8e 0x42445f81470936 0x15bc3e2856d117a)) (q (w 0x37847818d849ca3 0xe9c13a8c909b0b 0x1ddc76b81b30016 0xc1443d831b0566) (w 0x4244678e191cb6 0x15bc3e2856d117a 0x16646c281e90b32 0x15b44208e51119a))) (q (q (w 0x2ee44108ec91192 0x35ce2b78d7310be 0x164c32382b31cd9 0x22f42cc88cd0936) (w 0x36142b788bf0ada 0x3b244108d7303f6 0x15bc2b68bb91192 0x39b415a88409043)) (q (w 0x126c2c986470566 0x21026b9c8bd119a 0x346c016830f1ca2 0x217c45f8d730b92) (w 0x35ce2b7856d119a 0x21044ccc1091331 0x217c6b981e903f6 0x15b445e88cd0f8a))))) (q (q (q (q (w 0x14842ef4d738ade 0x24f270cc6930d22 0x13b42b788cb1ae6 0x2e741d24d738ade) (w 0x107e3338381083e 0x394646485991d91 0x271a72dc2d311a1 0x37c414149c7845e)) (q (w 0x39861558e609be3 0x162c0d689bd0719 0x13b41518e29074e 0x35cc2b788211d0a) (w 0xdec2cc8ab49ccf 0x146c1d187e906fa 0x19ac5f8849f1c32 0x20842b7856d03ba))) (q (q (w 0x127c20f4ab59ae6 0x6b43aa441f8cce 0xacc1968b528eab 0x1f1442f81471fb2) (w 0x1d54238879f0a86 0x2ad4733841f11a2 0x35cc2b78821117e 0x107e2b788c6865b)) (q (w 0x61c75885111081 0x273c35f4471912a 0xccc34f82250bfe 0x195c33388d106a2) (w 0x22fc3e2885f028e 0x15bc196887b1ae6 0x396a35fc821083e 0x1ddc238834906a2)))) (q (q (q (w 0x1afc3498f0b0b06 0x217c41088cb083e 0xcb443d8d730f8a 0x3f43bb432d8ade) (w 0x11c62778525106a 0x232235fcb071191 0x23323aac41f0b32 0x1a5429084710d7e)) (q (w 0x15b445e88bf083e 0x107e410856f0f8a 0x308a35fc56f0ea9 0x24f23aac56d0a36) (w 0x8cc1f088c78bae 0x1a4c334856d118a 0x324249ec56f0eaa 0x232c49e8cdb14a6))) (q (q (w 0x1d544de832d0ade 0x2324410841f0d7e 0x15bc46446bf8ade 0x11c623886928eab) (w 0x1a4c2c18b511521 0x19d44638e84927b 0x231444a8d31127a 0x8e427648c78ade)) (q (w 0xcb43aa85f7156b 0x2ad42214b518ade 0x2d4e2b7832d0eaa 0x18542148a5306c5) (w 0x231c5a88b53176e 0x2084196841f0eaa 0x1f1220fc56f1196 0x233445f882108e2)))))) (q (q (q (q (q (w 0x15bc2b688bd0d7e 0x22f4466849b16de 0x164c2b788bf0ada 0x14c220fc41f0d7e) (w 0xbb432944718a6e 0x8bc4a946bf85ea 0x38a47c283a09043 0x18404c48c79c42)) (q (w 0x231a4a9ca0703de 0x1cba5a8c1e506d2 0x340038def0c42 0x386c34c8b770022) (w 0xf2c6e7901496a7 0x6b464b4b5396a6 0x27e4736805296df 0xb044fcc4550c52))) (q (q (w 0x161c59189f89847 0x38c43049f99d42 0x1ab40bd8dfd0686 0x2dbc3d08b130746) (w 0x38e18584550ae6 0x35ce3148dd900a5 0xd2417a8a3911c6 0x238a071c30901c6)) (q (w 0x21841d18dc5093e 0x1e8415e82ed05e2 0x23942a180e316de 0x4fc61188e113f2) (w 0x11542b98b6f0f42 0x38fc1628e3081c7 0xc3c5f7869490c3 0x2dbe2de827e93f3)))) (q (q (q (w 0x2fbe4c382bb1b41 0x308e0398ad11b6d 0x208a082c10511a9 0xe9c1538db78c3a) (w 0x2b426e2c17b11be 0x1bda6e7c5830dee 0x9406046f78ab6 0x3c7c0824e198262)) (q (w 0xbf2082cdc510fa 0x6143d087791e46 0x4143a687c702fe 0x21f40c587c685fb) (w 0x416082874d05fa 0xee01d810d025d 0x31a17ecbcb198d 0x3a408d80250912))) (q (q (w 0x4e409b821f01e2 0x371602081a30d2a 0x268409b80f91485 0x8a442181051b8a) (w 0x10446c88990346 0x237a521cdc110fa 0x4ac15288231e5a 0x16242928ad111c6)) (q (w 0x370443e8a430b06 0x210c08288d91132 0xdd43f9412b8346 0x68c6e7817501de) (w 0x236456880730b06 0x331c43e4a439132 0xe40648bab050e 0x2b440398a430576))))) (q (q (q (q (w 0xcac08285890a4a 0x236444c82290346 0x122407881389487 0x236444c81a30b22) (w 0x161470c4bab8072 0xe45d5816502c6 0x2e8a0b2c1a30576 0xd141a1816f05de)) (q (w 0x1b0e1ba86c29757 0x1fca5d5cbab0191 0x10c5d580711846 0x22640d18c5f0b0a) (w 0x12225d5c6c311b2 0x2eac0b9859101e2 0x68c52181650d86 0x290e44c88d90452))) (q (q (w 0x26840398a4b0191 0x5942c4852515a2 0x3704020812b10fa 0x41446c88991486) (w 0x3b7a095c2290346 0x15cc00080911dca 0x77409582290576 0x3a408d813682cb)) (q (w 0x290e0d180410272 0x68c5218025026d 0x11bc46f4a438082 0x235408285811497) (w 0x22f45d5c4ef0256 0x4147d44c23811e 0x22640398bcb1342 0x21f409588d511b2)))) (q (q (q (w 0x290c27782291606 0x23540d181d111be 0x2c0c43e80410256 0x1f1c52184ef0452) (w 0x754074817083a3 0x22f42be82270a6e 0x74405580b31756 0x226452184ef1846)) (q (w 0x4ac46a81a3020a 0xbf2059c1650082 0x160423680c100e6 0x68c08288d91132) (w 0x21f4020812b11aa 0xa1c05982291606 0x259434a89a082cb 0x5940e8c87d020a))) (q (q (w 0x2c0c152821f1046 0x3b9c06341658452 0x4ac46a81a302ca 0x8a4581887d0082) (w 0x59646f80b30f8e 0x13bc02081a30271 0x1cc552422782ca 0x208a111c0bf0446)) (q (w 0x88c152821f03a2 0x237c09b811b0056 0x2c0c0d188d91132 0x13bc05980410452) (w 0x89c07480f102ca 0xf3c016841083a3 0x1b4039813703aa 0x74406380c1043e))))))) (q (q (q (q (q (q (w 0x13bc11380f101d2 0x236444c80b302ca 0x3b62036c0410346 0x2ce114802b1c7e) (w 0x226405982bb1b4d 0x2ce114806d0d86 0x2cc5f78039025d 0x2ecc4f287f301de)) (q (w 0x8a403686c30346 0xa72059c12b0002 0x1bcc36c847504de 0x93410481d30d96) (w 0x140c1cd83970606 0x26842be857f0a0e 0xb6c6dd887d11c6 0x2ac05487f3074a))) (q (q (w 0x5bc29b844f00e2 0xaec08d80e902e6 0x235c44c80f9004a 0x28408288970fe2) (w 0x4ac46a81a31086 0x2cc114806d0d86 0x2a458b81308157 0x4140b9816f0a6e)) (q (w 0x1b0c09588d50346 0x2ac059822900da 0xaec04785728153 0x2ae05982290256) (w 0x23c45e8a4b0afd 0x35244c34165820a 0x1c40ba853702ca 0x2a407480ef0fe6)))) (q (q (q (w 0x1b436180b30156 0x8a40d1812b11aa 0x2a626580f680db 0x2ae0ee81e10559) (w 0x8ac1b5829f1a05 0xda41b587f28167 0x15bc000852a81ef 0x2ca42e18bc90802)) (q (w 0x3292095c5d71132 0x37ba0b2c2291cca 0x166433282391042 0x3b520e8c2290dae) (w 0x19a409587f304ce 0x74436b859919c6 0x305c029412b82ca 0x1b5a0e8c61d1cca))) (q (q (w 0x8ac5b68263139e 0x1fcc6db85150876 0x22640b2812b03a2 0x2095c22911b2) (w 0x304c6b741658366 0x16646988bb10fe6 0x19c38b842883a3 0x1fcc4fe823306c6)) (q (w 0x298c3bc81651886 0x7442cc8dc30566 0xb14667897083a7 0x23540008c188413) (w 0x74447281d30ade 0x7462cc8209020a 0x1f1c0e88f2d10f9 0x4ac4718843020a))))) (q (q (q (q (w 0x74641182290dae 0x310c1d383eb0c09 0xc6c3bc81651606 0x236442181d11342) (w 0x1664104812b11c6 0x3b4a095c2290dae 0x7461338d3104c6 0x74e0f98daf194d)) (q (w 0x8e44e781d10fe6 0x1b5c2cc82090256 0x9fa095cc9d0452 0x26f2111c28108ae) (w 0x18f464042279796 0xa7609588e084df 0xab65378467142d 0x2ca43498ad70fe5))) (q (q (w 0x1a5217ecdef0b3a 0x88c2fb83638b7a 0x2f6c12f826704fe 0x8e417e81e103b6) (w 0x1b5c4d082291b6e 0x235214ec29d0c7a 0xa7427785251e2e 0x1de44d0810511ca)) (q (w 0xa7643e8843062e 0x1d340368c0f0f41 0x149446a857d0ad2 0x2faa17ec10509de) (w 0x8e46e58a710aca 0x12a44f2861711ba 0x11d43a6850b0122 0x30cc2be88bd08f2)))) (q (q (q (w 0x23546078bc10afe 0x36dc082889711ae 0x210c18c83171342 0x1e84114829d10fa) (w 0x2a6431d43eb947a 0x95451e88d508fa 0x1d3414d83990dc6 0xbf41f5815500da)) (q (w 0xc4c3bc829d0d32 0x235c4d08317062a 0xcac42181050fe2 0x1b5a036c87d0452) (w 0x1b408288991c2e 0x1b61148db710fa 0x167212ac1fd0149 0xdbc07b8def1cee))) (q (q (w 0x3de44c80b30472 0x24c4dd8e350e31 0x95415d89871c56 0x31ec654861b117a) (w 0x226405982391bde 0x22640598def0b3a 0x1b5c09580f70472 0xa7603682291b6e)) (q (w 0x15cc6668a1b08d5 0xa9c4ad85c10b0e 0xe8c0b088991a06 0x3a3c2f6823918f6) (w 0x32a47b08e2b0bfa 0x8e41d18c7b02c2 0xbf42ce8a8485fb 0xbc414e8b2302c2)))))) (q (q (q (q (q (w 0x31ec1a08bdb0746 0x1b5c11c812b01ee 0x1b61148db700da 0x1a5a07bc21116e9) (w 0x19e4747412b9796 0x194c3f58d268423 0xb14694422994fa 0x8e42cd429d8fd6)) (q (w 0x1b446f42fd8682 0xdd41b88cfc80db 0x21045cc884e87d7 0x1bd2227c853108a) (w 0xcca22bc4f109ee 0x393c42a447986a2 0x10c05a85d88953 0x140e2cc8c90816b))) (q (q (w 0x391a283c18114b1 0xc2a285c1ef1222 0x17dc77c45c38672 0x170c55485d98b3a) (w 0x7ec285826704b2 0x7e44578c408a17 0x38e439145c38a16 0x16740fc85c301ba)) (q (w 0x18ee285896303f6 0x1a5e0a4814b0e45 0x8ac1a0822b0c75 0x270c59f463b8a16) (w 0x2444457863b1c3a 0xc3c2e1850b03de 0x170e0c583988a17 0xd1a31dc2391191)))) (q (q (q (w 0x22415846c380be 0x222a365c061050a 0x3094143836918ca 0x24444578a6f16da) (w 0x17c3d687d50692 0x7bc0fc87230d2e 0x142c55f83470612 0x222c2e187d48daf)) (q (w 0x2241438cf30eb6 0xc1c142827f0282 0x22bc1a486d7057a 0x170e2858abf1222) (w 0xc1c142805f0281 0x170c1a083450283 0x31122e1c50b115e 0x7bc1928e6b0a8a))) (q (q (w 0x2b9418487870e46 0xcdc49989111a86 0x170c11b888b0676 0x166c561433b915e) (w 0x8e45dd81fb1872 0x281c61246d7846e 0x2444457833b06d2 0x170c28586d70456)) (q (w 0x9ec13b8b8c8677 0x9de2e188af0676 0x1c8c04d810b1f01 0x8dc13d8025196a) (w 0x3be213dc50b115e 0xc2470e833b9b66 0x167c11589110506 0x9ec11c850b0dae))))) (q (q (q (q (w 0x3be213bc5c304ee 0x170c11c827703f6 0x1b5c55f872284ef 0x1c8a13dc50b1c8a) (w 0x32d2088c1110226 0x7ec2e4830907ca 0x22bc2cf88c91df2 0x1c8a13dc50b04f6)) (q (w 0x142c11c8abf0326 0x20d4478427b84f6 0x2ca4271815e8b87 0x1b5c2ce8e388daf) (w 0x9ec11b850b0752 0x387236cc2771776 0x9ec48886d91cba 0x1b6613d89bb0612))) (q (q (w 0xc1c13d82370d85 0x9ea361c6d90a16 0x1eb2361c6c31402 0x97c39d8e3d18ca) (w 0x8dc1a486c3050e 0x1b640f787d504f6 0x9ec11b83411116 0x142e36c850b060e)) (q (w 0x38846ec8ad70e75 0x8dc36c81ef0a16 0x21fa13dc27704f6 0x6fc3e4450b9fea) (w 0x2162361cc0909aa 0x1eaa36cc8730632 0x142c74646e3827e 0xda4589450b90c6)))) (q (q (q (w 0x51c437471788b2 0x204440474d91e2 0xe8c0b483a68103 0x1fae2808aea82d3) (w 0x17f23f8c40b0bbd 0x1d72410c4270476 0x13040bb48238c56 0x22f60d18d6c9087)) (q (w 0x8e4140821712b5 0x1acc56b8bda91b3 0x26860868cc492e3 0x224653859d1aa5) (w 0x236411c82a50122 0xbfe18b82fe9387 0x2a22500c0dd1ec1 0x10360978133081a))) (q (q (w 0x2b609a80ad0265 0x1bfa22fc06308bd 0x1bb228ec51d0a46 0x2f4399452382c2) (w 0x19d4304812a8ddb 0x15bc000412b9ae2 0x281e0d780c88e67 0x291451ec619124d)) (q (w 0x290e12f89351176 0xcdc1e08e391969 0x16746b783a117ce 0xb2c594821f0bb6) (w 0x25a525c695004a 0xdac12b8e411c0a 0x25e08c8c011c42 0x282c01282bd1496)))))))) (q (q (q (q (q (q (q (w 0x9415e80969497 0x39342e340979416 0x76c70985d71b92 0x292c04b8941150b) (w 0xb2c1648307004a 0xa8c7598ef89513 0x292c04b8a851512 0x9418382c90596)) (q (w 0x2fb410f8e0e812f 0x292e00782bd0596 0x177c1e2840b04e5 0x9ce15e82cb17da) (w 0x282c15e81ed0231 0x207a525ca4b060e 0x1c4c7df86271aaa 0xed40e6830713e6))) (q (q (w 0x2e8a40fc2c90396 0x3cec0c9859f0676 0xc1c15e82cb12b6 0xcee505881f1bae) (w 0x1ad406081610371 0x2e8c1318261068a 0x35ba061c3770186 0x30e15e80c31c82)) (q (w 0x181415787ff036d 0x18161bb86df1ade 0x10262048e550ae5 0xde20480370e51) (w 0x1ad41348ce71ea5 0x30c30281bd006e 0x250201bcd3106ee 0xc1c20580c38b8e)))) (q (q (q (w 0x102640f833b005a 0x1754003859d006d 0x1a4c34a8e570bb6 0x44c6eb82cb0812) (w 0x101419d8a0b003e 0x207c08683c501ea 0x107a01bc2bd0592 0xcec01b840995c2)) (q (w 0x1b7e31287d0806f 0x13b23ffca191c19 0xe9a542c56f0676 0x61c0404a899c82) (w 0x2067c8877d0f96 0x2a260bd819d1512 0x181254cc33b1281 0x532302cd6f1c82))) (q (q (w 0x2a965e98a75170a 0x2522575cafb11c9 0xb2c6fc8aeb106a 0xd141a48a0295d7) (w 0x2d6c2354b758276 0x14f45ba857f08da 0x344c46a4b5b8b7e 0x1a4c32b8b5b1206)) (q (w 0x15cc20b8aeb09de 0x44c6eb80f90596 0x14c5058a89005a 0x386c1198aa5021a) (w 0x171c2eb85930b3e 0xdc5428a990b92 0xb241658a0b0676 0xb40048307057a))))) (q (q (q (q (w 0x13ec39a4037903e 0x33cc738827c8677 0x207e2228dac84fb 0x2234542c64510f9) (w 0x14345e581149513 0x2a962df89069533 0x2402575c5c311bd 0xc1c4dd4b5b9baa)) (q (w 0xda5bac053006e 0x1b5c7644a4b9496 0x282c5ba833908ee 0x2ee40298a4b006e) (w 0x4a62b081288daf 0x2dd668d84eb0b91 0x107a212c4250bf1 0x146c37c4b998c52))) (q (q (w 0x2eae6bb87ca8df3 0x24025e0cfcf11f5 0x452239c4fd08e6 0xc0b4857102ca) (w 0x282c04b827d0dae 0xaf41838037001e 0x5940db4bc98592 0x35bc5058ba31e7e)) (q (w 0x6da5f3c36f0746 0x1a546e48a990252 0xc5f381db043e 0xe8c6b78a0b001e) (w 0x35bc720856f06de 0xb2404b827d1792 0xdc0078307057a 0x45204bca0b0dae)))) (q (q (q (w 0x26ec094c0010ae2 0x1b5c2b783070006 0x11aa13ec2c9006e 0xea409449bb8896) (w 0x9f419b833908ee 0x1b5c2b78a0b0006 0x4a213ec2c9006e 0x115413e8a4b083e)) (q (w 0xb2401b80030dae 0x8f45298cda806f 0xce62e68eb684fb 0x9f4507447780a6) (w 0xb2c18789450b7a 0xb2c5f68037057a 0x278c13946d7857a 0x1b5c11b80930752))) (q (q (w 0x7b40fd89448daf 0x251450580a6928b 0x251601b82bd0596 0x2aca525c037061d) (w 0xb2c5258a0b1cde 0x9f44644ab3806e 0xb2c1018bed0b7a 0x76c36b8003057a)) (q (w 0xdc18789451566 0x7fc2e687fa8407 0x24fc101830f00a6 0x76c16482cb006e) (w 0x173473a427d9c42 0xb2c13e80530002 0x76c302427d9c42 0x1816710800103c6)))))) (q (q (q (q (q (w 0x24042b8861b1181 0x14c2e6827d0daf 0x30a13ec6051c42 0x19f41e08cb5005a) (w 0x17bc6d989408187 0x30c53e81611752 0x6dc23f8831176a 0x85c10f8e41012e)) (q (w 0x41d183a11a82 0xdbc4d781191c52 0x25e13e82bd0596 0x16a475e86191211) (w 0x14c46382a304ee 0x2af2061c3a10672 0x165410942778b9a 0x1a6c75e8def1212))) (q (q (w 0x46440a87fd1c36 0xa8c7e143398566 0xce615e82cb0672 0xdb419c827700a5) (w 0xb2c0618349066e 0x17da061c09704fa 0x2acc06142778472 0x220a04bc27d012e)) (q (w 0x762061cb5103de 0x323411e8e091c66 0x30c4418a0906d2 0x250213ec68319a6) (w 0xc2c572827d03ee 0x1a0c66989bf0186 0x27d213ec0970612 0x271470487fb0b9a)))) (q (q (q (w 0x30c13e836f066f 0x334c4df830b15ca 0x9f604b86830612 0x25c57283370615) (w 0x173431388fc866f 0xda444181f700a6 0xc244df80c3066e 0xdb42a64337812e)) (q (w 0x16a438087fd0692 0x24740ef89bf03ca 0x24642d785ad1d1e 0xce47c183a08673) (w 0xcdc47d85cd1056 0x176204bc27d012e 0xbc41848e6d04ea 0x9f6358866f1b8e))) (q (q (w 0xfa19bcd951105 0x9f419b403f8ae2 0x383a13ec9af1c52 0x255c12143378546) (w 0x7bc030827f171a 0x3d1444142438546 0xe041c1837d0486 0x2e3213ec09704fa)) (q (w 0xa8c0f78ef5043a 0xe04354837d1106 0x44c72543398b5a 0x3a84187817b021a) (w 0x11fe1848b230a6e 0x49454e8093183d 0x371c153817b08fe 0xbc46448ea11bd6))))) (q (q (q (q (w 0x11fe1848b230a6e 0x244f989dd0c65 0xefc729447f88fe 0x366a2a6c3b9076a) (w 0x35c06782f90d4e 0xafc562830b036e 0x182477c4595824a 0x38a4441847f03f6)) (q (w 0x9f404b83390b5a 0x1740bb854e8b9b 0x17f452988210ae6 0x1acc33782f70b3a) (w 0x59c09181b68a9f 0xc2c2a786a705f2 0x14dc4108c1e8247 0x48c1608b230b3a))) (q (q (w 0x7ec0bd85cd0c26 0x7e413a854d0b2a 0x3a846e382a708fe 0xce42d68e291106) (w 0x3be2091c27d012e 0x9f40918edd0c16 0x361c4ce8df48247 0x15c47254167992e)) (q (w 0x6943af8d15119e 0x14f40b3817b0352 0x59e091893b11ea 0x334257863f0dc1) (w 0xd5c29e8d8d0d42 0x59c3d882fb182a 0x21cc091893b11ea 0xa9c6574167812e)))) (q (q (q (w 0x33c213ec17b074e 0x386c39d8ebd02f6 0x361c13e8c97133a 0x3a7a23fc05302f6) (w 0x1cec75e84af8c32 0x361c64b899d1c36 0x3b3c5c6454d80a6 0x153e15181ef1dea)) (q (w 0x16ac4888981095d 0x12be2a78e1b1106 0xfdc21784ab0df5 0x2b3c5868dab0c3e) (w 0xacc73688db0afe 0x1e8402680e31b6a 0x38e4c387c711ae 0x15c40878cbd1d91))) (q (q (w 0x38e73d80e28957 0x1eca2e6c2c10615 0x38c79987db1b56 0x36fc4af8ac50956) (w 0x188a071c12302ce 0x1d942b8814700fa 0x59c2be85091afa 0x48c23f84af01c6)) (q (w 0x1b3a071c09700a6 0x15346df81a9161e 0x12bc071853d142a 0x25c029812308fe) (w 0x14f423f857c81c7 0x14c09180e310ea 0x318450644ab812e 0x21d429e84ab09f2))))))) (q (q (q (q (q (q (w 0x48c0b3847f01c6 0x3be2071c09700a6 0x37c414081fb045e 0x11fe14f81e303c2) (w 0x3be42338a170741 0x12ae14f81fb1d92 0x12ac13f82590741 0x14c071847f053e)) (q (w 0x227414f8a4488ff 0x23b430c88f08957 0x9f2255c4ab095f 0x12aa13ec17b133a) (w 0x290a255c26b08fe 0xd247a88a15155a 0xa7c1d08d9504fa 0x2d6c2378d8e84fb))) (q (q (w 0x9f613e84aa88df 0x7ec13f822f1ec9 0x9f414f89011eda 0x3c846e88c3e84fb) (w 0x1afc2cd80db1872 0xc2c6b28abd199e 0x276c17a8e6d15ca 0xd241be837b05da)) (q (w 0x9f404b82431d2a 0xb047368f6c8957 0x17e42cf454d9202 0x32d42b8806316ea) (w 0x894142819315a6 0x36fc4738147066a 0x1f2c4838db50f4a 0x37ac15982f10d62)))) (q (q (q (w 0x3dbc0fd8e6d197a 0x90c74a84ab0a9a 0x25c43288a104fa 0xd241bd896880c7) (w 0x12ae6e383a1120e 0x2a74160859f1d79 0x15360fd8e6d0a5a 0x49c3fd80931eda)) (q (w 0xcdc74a895f158a 0x1766480827d1142 0x185465c844d02ed 0x4542ca80ed01ae) (w 0x3e92076c6ad036e 0x7e40528ae5044a 0xe742ec80ec8b2b 0x15c403185ff0956))) (q (q (w 0x239c0a38bcd0b2a 0x228419b8e950f96 0x18e04b886504fa 0x89414080911e41) (w 0x1e941a4813d0666 0xa9c0d483a1148a 0x25c43287cb00c6 0x26ac7b640639142)) (q (w 0x23ec1d383a31202 0x18c65e8f6e81db 0x37bc77c406381da 0xe842ce812304ea) (w 0xbc417682c11bba 0x9f4187830b197a 0x11fc25740ed80c6 0x218a09ec06304d6))))) (q (q (q (q (w 0xbb643788751e82 0x1f544988f8d11bd 0xbb430c893511e2 0x2ce44178bf085db) (w 0xa9c031809705da 0x3b22176c17b01da 0x4f417684ab8ae2 0x1384093801c85db)) (q (w 0x23b22cac8250cea 0xbb449387571666 0xe74153813d0b2a 0xbb60bd80ed00c6) (w 0x23dc27c8b010f45 0x59c23f817b11a6 0xe841bd806304d6 0x276c6b282ed1b8e))) (q (q (w 0x165617683a105ea 0x11fc47b8a3911e5 0x351435f869302ce 0xbd42ca84e709c2) (w 0x371c1d0834906f6 0x3b4031826b05da 0x1534049857282cf 0x257c087812703b2)) (q (w 0x27cc6f580ed03ba 0x2f62087c16703f6 0x35fc2f08c2f1caa 0x19b45ec412780c6) (w 0x1754277852b1436 0x17242f981270d26 0x375c016865b13c2 0x25c08a86ad15a6)))) (q (q (q (w 0xbc46f581dd00c6 0x3b40878e6d0582 0x27cc52282a702f6 0x5da093c16703f6) (w 0x153402f8fff00ae 0x14b40ec81230bc2 0x13ac270811313c2 0xbbc08781b7024e)) (q (w 0x39b44d58deb054e 0x59c0fd89f3148a 0x7940ee806301da 0x26ac6b2813c80af) (w 0xe9c1d189db05ea 0x220a02bc1e500ae 0x15c13e80ed9416 0xf3407680e2821f))) (q (q (w 0x18c13e826b1b0e 0x2be44a940e380ae 0x90c19c838d1e76 0x334c4418e290546) (w 0xf32089c5710d06 0x48e091847f0a9e 0x9f413580970226 0x48a089c05700c6)) (q (w 0x18c13e826b012e 0x69408a406380ae 0xe3479d830f0026 0x7bc12183370672) (w 0x18c0878e290546 0x9f402b80e30226 0x30146cb4057812e 0x40444734063842e)))))) (q (q (q (q (q (w 0x1f74481409790ca 0x1df446a87cb11ce 0x43e30e805281c7 0x404202bc05708ed) (w 0x24c65a41138566 0x49e22a832c8247 0x346c0018cdd1a5d 0x6d463e413d83f6)) (q (w 0x22bc522885082cf 0x90e14a828900a6 0xadc1368147082d 0xa3c48786cd0dba) (w 0xb7410681c300a6 0x160213ec3170726 0x211a144c4fb0c6a 0x21041958289024e))) (q (q (w 0x1b7415b88510c36 0x9f477088490d9a 0xb7410681c3050e 0xa1c18b8243062e) (w 0xe8c1b78168824f 0x90e548869482d3 0x2ea459181611c55 0x387213ec36f105a)) (q (w 0xc3c1858e2103de 0xa563338b9c8513 0x3d5215bc13b02e1 0x3dfc18442dd844a) (w 0xcb633a8c8885db 0x15a19bc9db0745 0x35641394339883e 0x9ce1d08d371806)))) (q (q (q (w 0xa2401b80c30611 0x160201bca0b1c42 0x259402940c389f2 0x2afc12c8e088513) (w 0x11fe7ea87c488ef 0x7240e683b71585 0x360a270c9631c12 0x1cd43b0873709f6)) (q (w 0x3492273c7510e8a 0x292c184454d83c2 0x1aca2cac1f50a9f 0x19427045d9853a) (w 0x9762d6825c80cb 0x12e43318ee301ed 0xe6c08f824d05d6 0xdf466b40f7872e))) (q (q (w 0x1efc0bf874485d7 0x3f9a0cac1950f32 0xfc6f144b988aa 0x1816007880289c3) (w 0x2d32311c1ab0ded 0x74413b43cb8796 0x4a62b7812883a3 0x1b52319c1e71849)) (q (w 0xcf40a041c18382 0x4ae0f2812a8283 0x1b0a19ec5250a39 0x8e4140451d899e) (w 0xf2e1df83ca8cc7 0x8a2336c0951dbd 0xdcc70d422986de 0x11346a5469b86ee))))) (q (q (q (q (w 0x175434d83cf0d66 0x1eea226c6670bae 0x1a6c35946a794be 0xce422a8bb88d87) (w 0xce422a89b48d9b 0x1b567c588728d9f 0xce436ec61b1265 0x1bde30d83388dc3)) (q (w 0x15b436781b31c45 0x1c0637b86e100ae 0x24845638acb1295 0x2c6c57e849307a2) (w 0x1e1c28080fd16c6 0x1bdc38088df0366 0x15b436783390dc2 0xdf45c746cf80ae))) (q (q (w 0xce436784b88dc3 0x1bde73c87d48d9f 0x1c0614f8a6f0749 0x1cde1b789af1021) (w 0x1d5e6848dd30019 0x115439b8b531029 0xa7c57047618672 0x1b3c19c836b074a)) (q (w 0x200e6c38ae08f33 0xce46a787990ec2 0x115476447618d9e 0xcdc2b58b528f33) (w 0x361c3cc8cf503f6 0xce422a86cd00a6 0x1d5a2b5c7610d9e 0x1b3c4c6467b8cf6)))) (q (q (q (w 0x19ec25c47618ec2 0x361c19c84550ec2 0x19ee36786cd00a6 0x19ec3b0cea1106d) (w 0x19ee2b586cf0672 0x15ac36787610671 0x267c67f83648ec3 0x361c33d8761106e)) (q (w 0x1b3c19c86cd00a6 0x19ee2b580570ada 0xce441b83830745 0x15ae33d856b0d9e) (w 0x15aa33dc7570971 0x15aa031c1dd00c6 0x3b42b546cd886e 0x18e366806281db))) (q (q (w 0x1b3e1d38ea101da 0x3b419b82f51ae5 0x15ac1d383a304be 0xcde19c88030672) (w 0x2b823b0c7990671 0x1f54176880383f6 0xce43d6886f126a 0xbb63b08337035a)) (q (w 0xbb2408c2871dc1 0x153a176c3390c36 0xce42b582ed1006 0xe841b480ec902b) (w 0xdc139482b9802 0xde40a82ed0ad6 0x20ac10d858b0d29 0xbb42a78037073a))))))))) (q (q (q (q (q (q (q (q (w 0x1ad201bc56b066e 0x7ec0da82af0b0e 0x153c0b4836f042e 0x5a63b080370ad6) (w 0x127a139cae10671 0x365436780ed0cea 0x15ac0b4806304e6 0x1b340764063806e)) (q (w 0xe846e38d6f0702 0x15c01b876100c6 0x15e0de8caa806f 0x1dea031c4fb15f5) (w 0x15fc27d85bf0a7a 0x23d2076c4cf0b02 0x3cf43be41698522 0x4fc03e42738932))) (q (q (w 0x1d5c11784428523 0x2e442cc8f0d079e 0x19ac2b88dd3115e 0x295446c42ed8cd2) (w 0xce60fd85c8866f 0x39a41cecb230231 0x29544e7828104c6 0x17240e581f30476)) (q (w 0x128c272865115d2 0x374c01f8ac70b32 0x354a2b5c21d0ae2 0x15ac7644337866e) (w 0x194631480530ae2 0x128c0ec823b1bdd 0x19c43378b931d9e 0x2ba42b88dd303c2)))) (q (q (q (w 0x29943c346cd8b32 0x195406980ad0566 0x137c27287230132 0x1724030885109d6) (w 0x7cc10f8d9f171a 0x2ba42b8823518ba 0x186c457862900a6 0x140c7638dc2815b)) (q (w 0x3af411781d11a66 0x2b4272c5990eae 0x12ac2cc86cd1266 0x14c30d85710ca2) (w 0xbb42b540ad8c52 0x186c2b880ad1d92 0x15c4464862900a6 0xbb62b888c8815b))) (q (q (w 0xf24255c615022d 0x2ddc2518f0d167a 0x231428187ef045e 0x3b242cc8ae9015a) (w 0xa02275c2ed0ae2 0x8ec328ca551cd2 0x15c4764859909d6 0xb744e744eb85da)) (q (w 0x217c04281470d6a 0x34cc3ab833703e6 0x225411a803f09d6 0x15ac2cc80ad117e) (w 0xfe17685711d92 0x15ac01f866b0d99 0x13b417685711d92 0x5cc0cc403f8ae2))))) (q (q (q (q (w 0x294c1a240ad82f6 0x1640bc42dd9922 0x5ca02cc153029e 0xc94439426584ca) (w 0x6944ce44eb8ede 0x1b361bc85188ad7 0x1f6a367c8770a61 0x217a3b0c7bd1fda)) (q (w 0x20563e288bf028e 0x88a281c22f0a05 0x11142fa482b845e 0x1944648445188a2) (w 0x20b602f81528ca3 0x20be32d822d0509 0x262416cddb1059 0x3d4463c0050016))) (q (q (w 0x40ce40f584ca 0x23ee7db888e84cb 0x20e2484c6a70fb1 0x38dc44546d98db2) (w 0x3a0c445491d90a2 0xdac1d1492190a2 0x13162628680927f 0x5ec364899d04c9)) (q (w 0xb4c1338ab084cb 0x254e1508efc928b 0xa6e3ea829b0e71 0x31e23b0c7610f7e) (w 0x137c34a4969854a 0x6ec51944df82be 0x263629e88d08377 0x76c2cd8da51e49)))) (q (q (q (w 0x2bea4d7c2a31357 0xda46ba49bf89de 0xd8443a49c5858a 0x28fa1b0c9e90f2e) (w 0x1640b949dd8cde 0x26364c688be93c3 0x34624f4caa70509 0x27a24fac19d1b7e)) (q (w 0x7ec0858cb50476 0x17f2504ccbd1cda 0x45a519c5f504ba 0x28e62c885f50882) (w 0x221e4458619110d 0x28fe562895f0249 0x232a521ca3d1269 0x4243e845e98bd2))) (q (q (w 0x11c5de4a45909a 0x5ec6c38ce89497 0x297e3358ce294ab 0x3f343294a9d9466) (w 0x2a9e3378b23043a 0x440f38aa102a1 0x3408c80071c36 0x31444284119954e)) (q (w 0x8ec3654151923a 0x14412481c08d97 0x1f62028c331065e 0x1e22553c765064a) (w 0xfdc25a4ab19b32 0x394127815a896b 0xeec37a86c70d82 0xa841528cf681cb)))))) (q (q (q (q (q (w 0xdbc1bc819882b7 0xd0c26688ea849f 0x5246ad48eb82e6 0x6642ae8b6711d6) (w 0x5ec1278ecd0102 0x344097424f82b6 0x4ba475c04101ae 0x279a559c0d901a6)) (q (w 0x23ac5598abd988e 0x1040ad856f1ab6 0x2afe04889e691d7 0x326c0988447018e) (w 0x38bc3e780e91c12 0x2bdc6ad87c306f2 0x93c475804102b6 0x93e0ad8d6f02f6))) (q (q (w 0x15e414c85cf0d15 0x197451d83950a92 0x1f043e98b790cbe 0x1f543df87cd0f6a) (w 0x2dcc5598c468533 0x104331808d1ab6 0xe560bd815b1b0e 0x57c3ec89090531)) (q (w 0x179427186250fa2 0x1043ed8fa30272 0x2bdc074800b0f96 0x2443e2817b1b0e) (w 0x1f6448489788533 0x7cc5e587d10faa 0x2fc14184ef0896 0xa6409c8b31018e)))) (q (q (q (w 0x1f0c3e78d5b01d2 0xd241ca8af70082 0x93c0bd8d870f96 0x38bc4eb40bf82b6) (w 0x1adc0b942998f86 0x1f3c6ad814901d2 0x56c02080c70f86 0x56c05f8298872b)) (q (w 0x76c1ca8d4c817f 0x56c6ad800b0082 0x56c3e18e2f157e 0x15bc0a48abc872b) (w 0x76c1ca838f1566 0x56c6ad8d870082 0x2fe127817b017e 0x1262127c56f13cd))) (q (q (w 0xe563e5808106da 0x7a418b8a73188d 0x23413f87bb0ac6 0x9ac331896b1d66) (w 0x3f12223c32b0f86 0x56c223863903e6 0x59c3df863906e2 0x2afc141444b8eca)) (q (w 0x18e40ad84470896 0x59c3df819906e2 0x2020b3c765072a 0x59c0bd824f074a) (w 0xe56310841e849f 0x1f4c12782a70102 0x1eec0f482fe849f 0x1efc15982bd1c7e))))) (q (q (q (q (w 0x56c0a483410e22 0x38bc63d8bb5054e 0x1f0c135824f12d6 0x93e0b387650656) (w 0x59c1278ecd0331 0xdac67b416782f6 0xa9c6c383a506d2 0x59c0ee80be849f)) (q (w 0xbfe2b789b4817f 0x93e0bd824f15ee 0xd0438888611cd1 0x38bc5da8ca902b6) (w 0xcac3e1826b12d6 0x93c05f863913ae 0x112e32b8512888f 0x1c44097802b1c7d))) (q (q (w 0xcac135896b1952 0x1f0c3e780b513ae 0xa6407786391766 0xe45fe40b58c72) (w 0x10ec388808d811a 0x2ecc05a815b19ee 0x2fc1278639088e 0x164205ac17b02ce)) (q (w 0x3b220b3c521080a 0xdf4589424f8ade 0x2b4452589908533 0x15542ae81dd03be) (w 0x185c43644478ab2 0x185c45544e390de 0x21145aa87c88a93 0x6460c88a588ac7)))) (q (q (q (w 0x17622bcc1b31325 0x3ac52d45cf86e6 0x17665de813913f6 0x1eb22f2c56f1611) (w 0x19763cf86398c36 0x1eaa32fc56f0aba 0x382452d46638c42 0xd1450083408d6f)) (q (w 0x1f3630d89308f6b 0x17f40558e6d0b39 0xc02d811b0c26 0x3040638079103e) (w 0x224276405b83c2 0x194c02d802503b2 0x27ec07586b1094a 0x4dc5de82f305ee))) (q (q (w 0x15b42b783bd0272 0x16142ac85550aba 0x32202dc5830b0e 0x3c03c809f04f2) (w 0x79408d89910612 0x27ec075802503c2 0x15bc09c8137177a 0x15642aa855d0ada)) (q (w 0x16c2c185870b0a 0x3c3968990813f 0x27c06080c71fba 0x15742b6856f00b6) (w 0x16e2c385850ab2 0xd241a785d91ef1 0x160c2c385550732 0x16c2ae8195050e))))))) (q (q (q (q (q (q (w 0x197420f896d083e 0x1ef202dc55d0ade 0x27e3df878f1576 0x14c6ae8ee10235) (w 0x2ef4075824f1772 0x15542b78139026e 0x16c2ae85830b0e 0x1884742405b8ada)) (q (w 0x1ef2179c7570426 0x17663c787bf14b2 0x207e09f8e970f2d 0x218643c88851321) (w 0x15743d3879d1321 0x1e9e2b78f988f3b 0x1bd414b831f0525 0x201c4998a591576))) (q (q (w 0x2b3c20a87ad121e 0x14c430d83af092a 0x2d143ae429387e2 0x14c43ac849b049e) (w 0x157474b8537195a 0x179474b85370526 0x16c02183bd0aba 0xa6c04f4293883e)) (q (w 0x10c34a82930e72 0x16c2c1855d081e 0x27e3d3856d1abe 0x264444a861b1fc1) (w 0x15642aa856f0b56 0x1cb414689908527 0x15bc04f8293049e 0x27e2b7898f0ada)))) (q (q (q (w 0xbfc43081810f39 0x10e2ae81950086 0xa4e2b6856f0e59 0x18a44558c7b00a5) (w 0x22540a685450c42 0xa4c4c8800f0026 0x27c2ae856f0082 0x22a214bc05b0086)) (q (w 0x124110828d0c4a 0xa6e2b78009112a 0xa5c14d82931321 0x75c22c429380b6) (w 0x27dc34e429783b2 0x8cc20686951a1a 0x382421d8ca904ba 0x161c2ac845906ee))) (q (q (w 0xf414b840f0b06 0xa4c1de83c7008e 0x157402d8043013e 0x3ac70481328537) (w 0x157414b829b06e6 0x10c04f85830b0e 0xf402383c7077a 0x1032075c05b0526)) (q (w 0x296c4fd8e1d0236 0x1d5214bc1e106e6 0x1a5408d89631a16 0x2a42078583081a) (w 0xa5c22c823106ee 0x161c1de803d0016 0x11c2b685550ab2 0x27c14983c70aba))))) (q (q (q (q (w 0xf6075805b0086 0x1d5c20f899f15c1 0x161c22382990ade 0x10e2b788c9007a) (w 0x11e744881f10c5 0x4c08d80a90265 0x161c2ae80430012 0xf401b82990b06)) (q (w 0xe041d1403d8ada 0x14cc1e9841a8087 0x1e242808aef07ae 0x2334489880b10a6) (w 0x1b429b84710936 0x15b401e89b5006e 0x124c5b1405b8ade 0x27e01b806d0ca6))) (q (q (w 0x27a054c5871d41 0x158c5a088f30566 0x1aac551831b10c6 0x1dec7e583a311ea) (w 0xdc0368845079a 0x20e418d8b4081d7 0x1b404f82b32022 0x186c3c3409f806e)) (q (w 0x107c36e809f0463 0xe8c1a486ab1546 0x3ac67f83651f96 0x10c2b789b50152) (w 0x15642c38583007a 0x27e2b6855d0aaa 0x207c02d86d5126d 0x14dc7e583a31546)))) (q (q (q (w 0x2a4075803700da 0xf4021856f136a 0x15542ac85870b06 0x16e04f856d0aba) (w 0x1cdc3fe8f8b19f1 0x2a4075809f00b6 0xdc0368043136a 0x155429b856d0ade)) (q (w 0xf42c185870ab2 0x404409383988087 0x1ebc4388a5913da 0x127424d888d0f12) (w 0x357c40f824f0a62 0x10c0cc85370ada 0x24c202dc55d007a 0x4fc30d88df13a6))) (q (q (w 0x14dc2b6865f083e 0x27e2b789b50bca 0x22aa054c56f0469 0x166412740eb8c42) (w 0x1d543058a39024f 0x160c2c385850ade 0x15b404f8cff06ca 0x2d140fb89f2846b)) (q (w 0x93c3aa8235013e 0xa4e5a2824e846b 0x27c11a87551fc6 0xf4c40080f6852f) (w 0x135434583d51a3e 0x3de28085a31446 0x215470b8cd500a5 0x3dc45b888f1266)))))) (q (q (q (q (q (w 0x385c14440f780da 0xa6e3ba87710f0e 0x33fc5a285991fad 0x160c04f89bd0ada) (w 0x3dc14d43c78eaa 0xa5c1e38a4d0d32 0x1d5420f82350622 0x15b404f863d137a)) (q (w 0xf402181990b06 0x186c0a8409f8aba 0x8e441283410566 0x160c20f862900a6) (w 0x1b404f83730086 0x2ad41a040f78ada 0xdcc2b780f7057a 0x198c3cf40f7813e))) (q (q (w 0x3c1c24d8531027e 0x546036900313ce 0x1adc39289a3049d 0x15b42b78151057a) (w 0xdcc0f0855d0a6e 0xa7207bc0f7013e 0x15b41b980f70cde 0xa4c3aa40f7813e)) (q (w 0x54604f866f043a 0x27e04f85831049 0x1574021805b0a15 0x21fa11ac15101ee) (w 0xf411a805b02d2 0x27c0a880f70086 0x1f6419285d880b7 0x16c0cc87650f7e)))) (q (q (q (w 0xf402180f7013e 0x32c092403d8aba 0x1ab4159897715ca 0x2d5c1cc90110492) (w 0x23d43d8834f1592 0x29342758917116e 0xc7418b8199008e 0x25da021c3250642)) (q (w 0x30e406589831226 0xacc5728309022a 0xe6480882490d5a 0x16e1a78ac916ae) (w 0x148410d85bd0bbd 0x3a2c61a838913b6 0x27e4a282d3137a 0x1be401e856d10e2))) (q (q (w 0x16c04f87ae81ef 0x664023803d01ee 0x1be4190831d062e 0x2ce202dc56d0086) (w 0x26f45ab838909ba 0x23cc1a7894505a6 0x31fc07b805b0f46 0x15b401e83170086)) (q (w 0x141c4394043808e 0xb4c32b8a230f62 0xe5c1a489ed0d66 0x15b46af803d0086) (w 0x116c20f40438332 0x16e24d853509ae 0x23b41cc88111089 0x18941a7831700a6))))) (q (q (q (q (w 0x1e8c431850b0c52 0x15bc021805b117e 0x11c2b68d5f01fa 0x3f402d40438332) (w 0x263a04fc56d1abe 0x1dda021c56f0086 0x15bc02180f78462 0x21445408d848087)) (q (w 0x7cc19e8a971652 0x23c44988ec9115e 0x265c30d873b1192 0x1acc32b856d1abe) (w 0xf42b78bb900a6 0x39b44284125883e 0x23c44988ec9152e 0x494591841f0c36))) (q (q (w 0x1acc32b856d1abe 0xf42b78bb900a6 0x10e2b78f990086 0x10c092c60b1191) (w 0x10e01e856f0d6a 0x24c46b081fb0b2d 0x18a430d80531d92 0xd24023856f083e)) (q (w 0x10e2b78f990086 0x16646678d330711 0x15bc3148ec900a6 0x15bc464841f0086) (w 0x5a624484c682a3 0x54435a856f0249 0x7cc0424125807a 0x2163148ec900a6)))) (q (q (q (w 0xd9420f856f0c26 0x19bc01e89970ada 0x66430488c88333 0x39cc7cb41998ade) (w 0x2400780131fc6 0x1ad42b781990772 0x265c2b6812506ca 0xf40a886b30cde)) (q (w 0xe82021c2ff0086 0x49601e86b504c6 0x15bc20f80851191 0xd9435a80371fc6) (w 0x1b844cb856d024a 0x1022042c03d0086 0x7cc6c241258546 0x23242cc8de502a3))) (q (q (w 0xe0435483651d92 0x265c2b78667010a 0xf402186e10ada 0x16644d78ae0810b) (w 0x26f20ccc0371186 0x8c601e89971522 0xd942b781991d91 0x265c2b6808517ea)) (q (w 0x107c01e80430dc2 0x6665a58a24810b 0xdc0cc84a91089 0x218c04f8870846b) (w 0x21417f80470ede 0x3b2204fc0430ba2 0xe9c2c582939652 0x11c6af82350ade)))))))) (q (q (q (q (q (q (w 0x15b401b85d10622 0x8d40cc876c846b 0x174420f809f0f9a 0xbfc0238043006e) (w 0x27e0218125010a 0x84c68d89610e25 0x1c6348cf9079a 0x386c3ab800d0022)) (q (w 0xa642bc87fd1996 0x357c01e89970ade 0x21402180370ada 0xf5448f4125813e) (w 0xad424d8a7709ae 0x357c1ca892b11de 0x15b402180370622 0x2142cf8125083e))) (q (q (w 0x15b46af856f089e 0xbfc0238043006e 0x20943ab4235810a 0x104c2778b5d179e) (w 0x211424d853509a6 0x297454b429790a6 0xa6e3e68299944a 0x23d430586750ead)) (q (w 0xd2418d86b50d66 0x1dec4798a2514ce 0x15bc11a82970536 0x2140238d5f007a) (w 0xdc188841f013e 0x10c17f81250ada 0x33e45e7886c846b 0x337c41284130832)))) (q (q (q (w 0x20d424d887309de 0x218c43887971c9e 0x357c01e82350ede 0xc4404f808505fe) (w 0x107c2b68043006e 0x1f344664043824a 0x21402d8b08810b 0x16e2b68d5f0ade)) (q (w 0x16c40a861b0e99 0x116c26b405b8ade 0x16c07e80f6813f 0x26d42b68d5f0ade) (w 0xf2c464405b8ade 0x15bc333821d0462 0x14c2cc8150824b 0x4940a8cbb91d92))) (q (q (w 0x15bc464856f0ada 0x8c65f088c8824b 0x16c4ee812506ca 0xf44cb856d0ade) (w 0x15bc118405b8086 0x4960928364846b 0xa5e3bd831710fd 0x1dc09880410021)) (q (w 0x5e400580d704d2 0xf2407889e102e6 0x5a20b9c67d14c2 0x265c0bc8d9d00e6) (w 0x10c02d81a7007a 0xf411a804284d3 0x1ad43598173024a 0x69c2b6803d132e))))) (q (q (q (q (w 0x4920b9c04300b6 0xe1c2b6803d132e 0x4e2092c04302e6 0x1bfc0788d8b0082) (w 0xcf40f9859107fe 0x3b245dc88af00a6 0x15bc30d88c905e6 0x16c0d3803d132e)) (q (w 0x4940218173070e 0x19e41344125883e 0xf8c07786b31d4e 0x69c01e81e1070a) (w 0x79a0b9c04300b6 0x59c1e742358526 0x11244cb856f046a 0x69c29285910d6a))) (q (q (w 0x1acc339804300b6 0x8c40b98125007a 0x59e021803d0ade 0x1672118c6a90d25) (w 0x23243ab8e0d1652 0x14942c8856f0462 0x69c01e8173024a 0x10c0b3838700b6)) (q (w 0x5cc0928525137a 0x15bc149404380b6 0x2ddc382834080b7 0xcac4cb8459073a) (w 0x59e2eb8ec8824b 0x10c5eb805b0249 0x18247f0405b807a 0x166a0b9c61b1192)))) (q (q (q (w 0x874745893d089a 0x265c2b68667186a 0x262118c043007a 0x270c0af84250052) (w 0xa611c81f3050a 0x14a11ac1f70a9d 0x2ee40b98fe10052 0x107c30d88c91d92)) (q (w 0x8c429080430ade 0x2f5c092805b0a36 0x1d22014c043007a 0xde43d68cdf08b6) (w 0x8e424d885112e2 0x237c478893104f6 0x18a402988c9136a 0x15b42b7841f0c36))) (q (q (w 0x1e1a02dc043007a 0x13cc26a416982d2 0x201c18f85e90516 0x24cc46f88ad121e) (w 0x1cf41cb839918aa 0x3e4588830903de 0x15b42b782cb0616 0x24720b9c42d0786)) (q (w 0x2322118c39718aa 0x1cf2134c56f1686 0x5cc12782690462 0x4941b783c3132e) (w 0xd24021803d06e6 0x1cf20b9c02900b6 0x8c61e1841f0c52 0x8c405f81810c71)))))) (q (q (q (w 0xde402d8173032a 0x10c1b78373024a 0xdbc4b6803d083e 0x1eb205fc41f0086) (w 0x184a0b9c7d50302 0xa42b6856f02a2 0xf41b9812500b6 0x45a014c0bf0086)) (q (w 0x15bc0148755024e 0x2152014c0bf00b6 0x5a43ad40bf8212 0x8e42044125915e) (w 0x192416e41278086 0x15bc09381518682 0xf401486b30086 0xa62b788c900b6))) (q (q (w 0x10c0148bd31191 0x1b12014c56f007a 0xd407383d90de2 0x47c09084b105be) (w 0x642808b63019a 0xc6c28080fb14c6 0xd623f887a8033 0x8e41dc83b50bf9)) (w 0x376a021ce17007b 0x88c000405b8b32 0x49e27c84d2819b 0xb4c975188d))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,164713615011443249617939263883297801052177),(13,9335147005211651268781),(14,76473745668175471400419480),(17,69521204585161304847884436),(20,2072801),(25,1008911881928704047),(26,927847086555775009),(27,1581239),(29,6752269527285920596103),(30,129205704024239),(31,1990871),(33,8670811983985437507616),(34,7822338328240803946633),(35,102265050619931),(37,435805674616520401644369838214),(39,465519862336850895076083253388),(40,2150183024130998385228195511517224),(41,1425454),(43,37222846517228018069547797502592417930),(44,66497856892333821424468114),(45,1094503917570711699),(48,96768768655499),(49,4612122917624860639257),(50,8965964399369407094918),(53,8412557569709195894923),(54,14362787926),(55,9298276038911934242894),(61,876634),(62,3579082731498452025370),(63,20771540470983943131799324541116284994),(64,123158188458017),(65,950361788171845811),(66,16242032754),(67,396364601467789343),(70,435807790716356108556700885127),(75,8264979100320919945266),(77,532372856547274895651708911754),(78,117659959230615),(79,391858252860186646),(81,83569393803297),(82,932341341542989959),(83,8412557571358933221526),(84,16309297182),(85,105565264421038),(86,66498004475290311619412001),(89,873804443132747949),(90,842269347316768798),(92,56523776109121263293095958),(95,9150404781668655423511),(97,544988887064903712),(102,69521499588938100039286937),(112,14161469587),(113,8929233055649899479128),(114,613067066593211500511471382748047497704131291957579415570),(117,15705071695),(118,9297843613625127403552),(122,23021104158527237994784095648260819785136991240335),(123,13825671192),(128,117570471175457090184601610),(130,14362001441),(135,1425521),(136,968374535333167216),(137,806230101313683515),(139,1062978719843991756),(140,5132051337499854574891833459310760),(145,62569069307998209798430854),(146,564568668109008995955985547280),(147,544988887064920086),(148,932340790511943814),(149,626472924181688086187300266137),(150,1121515062189244466),(158,571996610354788220889556443309),(160,58639802157850232190361751),(161,4612231007314721300512),(167,12483526811),(168,74055672627475034540564650),(173,810745251450986526),(174,977344347165614102),(175,1121523314097250473),(178,106114550341785),(179,136904835711145),(180,601709890642776143012215996550),(185,85769423691809),(200,292766415130435609),(201,824254950485975175),(203,1008912432088178718),(204,7121235909212182601754),(206,123155504037921),(221,4543735174600477716932271952494728),(223,963870381855465495),(224,262473513392659557448776220682),(226,168799994745461830155495944966730982686754),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(232,1058470169796796589),(233,1040455770481967273),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(245,8264983604474263158880),(246,842269349196906635),(256,8523413684433464967302),(257,9298280512273448853643),(258,1035927981128999046),(260,1094498968627798197),(261,9187577550176570228888),(264,9335115467920034455733),(265,1053941280395296874),(266,108807788399861599707005000),(270,16376553667),(273,8486322025807343861928),(275,76473745663674070125265049),(276,76473561196225635710099634),(282,1121523313359118505),(287,837765199746654346),(288,1053937981860438154),(289,9187523509180333392066),(290,1053944579064422538),(293,59927343505434),(295,1884385),(297,73148682903179255057121453),(298,1040445325121503367),(301,477896845173195353846318374943),(302,130304208887976),(306,1008912431014191137),(310,2398346977998631338010),(311,1058472369826644083),(312,37782289463144991374442527),(313,1008892088638775327),(315,1062978719843836079),(317,102816619552880),(318,76472048338016765945921697),(324,783688461931970592),(326,15571148995),(328,29319845736435318991872029),(330,9335174031210616160433),(331,864774697379110967),(332,626464155041642236055568965658),(342,1058459724570550445),(343,1067450430144184464),(347,8117288054694178029595),(348,11289920813158069854226),(349,7896048723000072126550),(359,9335061411529963667552),(360,837769598330101906),(361,1139547611231649980),(362,9187451429043353919642),(363,1089973376486105234),(364,14362001455),(369,76473745663674068514472104),(371,563000535318700064),(373,1139544312092565685),(374,1917143),(377,113261778665640),(382,8486524694388450672815),(383,1843230),(392,117659959230487),(404,1990686),(406,1139547610627449013),(411,8670987641421523443881),(412,1040455772025577647),(413,5608458770086332391440),(428,116004383023126),(429,1008909132479422560),(432,1135009371148263485),(433,1121523316043743399),(434,8966144558197707735208),(435,8523328107792261324935),(462,9335079442970366541992),(468,932341341543014539),(477,14794739153262386675778),(486,98967590600794),(492,12027736546106405347334),(496,616567590220394194411441193128),(500,963883583378350214),(501,68915745429563624255717533),(502,569515289851756770775348134022),(503,1035945575865442438),(510,100617059377302),(514,16711819465),(516,1843374),(518,564567458592812481988309205140),(523,737327),(526,1687659),(527,1843278),(532,113263389532298),(533,128656552321162),(539,9335174024610325127337),(541,846779546028318867),(545,129207784546474),(549,1103450635766685788),(552,129207784546445),(553,119311374639259),(555,123314123386405015691821122),(556,8412557569709464420508),(559,14027415695),(560,14564114486),(567,67707742032707874103959633),(569,123159127916625),(571,842273747243294867),(572,562985691508981786),(573,8486186877131357364311),(577,8412670175645416308881),(580,8412728724089973784721),(582,702594531178397727),(583,85765933981738),(588,85772108308513),(591,136905574064289),(594,117661972979858),(595,133055269986450),(597,9298217483320686117036),(599,1884250),(601,20771621605574722358532351492748804162),(602,1115162498626862554142646482961081441754259482),(603,20605488388512722794080815482061471776),(604,1917007),(606,8670987631525918793884),(610,1135043461982658740),(611,564568668108990981562980049041),(616,7896161342680993431751),(620,1089939836951601245),(623,9187523510828929507497),(624,134156727894237),(625,15704997946),(626,614091710400100364491519549608),(627,623989486729982447201827872784),(630,1687726),(638,113259362132049),(641,73450914551748141218373770),(642,4612203964823819771933),(643,292766415130451997),(646,9187505488733838868674),(647,8412692696941886718105),(648,69822624243666292723646496),(649,563013732679901276),(650,73450656103665879947215002),(651,1012665177679264893948108488729),(652,73449401725068867697614982),(654,819718360006320198),(657,66800826086393288456257672),(662,1121515066753458342),(675,1103507265045233832),(676,15705071729),(677,12483518599),(678,9335142475223409205418),(679,136901748514982),(687,133605495578802),(691,138553499295900),(692,508960090112655377),(693,869290946961055897),(699,16309313710),(714,1121499123834757255),(717,15705358563),(718,16242229475),(719,16242262243),(721,8121000024),(722,277331515939561726010775109666),(735,9298122867041077305433),(737,517975535705055254),(741,139104060145757),(742,133602945179798),(743,9335151513211137122485),(744,123708011577497),(745,13282160193960348811304),(750,136355080093896),(751,128108541313192),(752,136355079848104),(765,9335174031210683580598),(769,544983387358937113),(770,96768768565387),(771,13429734148749316948012),(774,1058458625931321514),(776,12885778496),(778,138554371571884),(785,8301958157414907936913),(789,869298093920854161),(793,8412526041763293757582),(797,113262248452267),(801,9297807593624872656977),(802,7084067686645966045206),(805,136905506840755),(808,9298217483320685879466),(813,8633913992245169733770),(814,13825703964),(816,13724918087124272185396),(818,9335174031210683621558),(822,932341891634372743),(829,927840490828922959),(831,1135041812513849524),(832,1135043461982617780),(835,292766414727798813),(839,16711983320),(843,842259452384034928),(845,1139535512979595432),(851,864791192133902366),(854,117657945956491),(860,14351864145614343323654),(861,6936818038307289350166),(862,14315123789751604543522),(863,133604757184693),(864,15089887040847405711394),(865,9335151504415446753448),(868,106114483200145),(869,71031476240308272547283083),(870,76473524082046261934661766),(871,76170960189383026999443482),(872,436896998114123801),(873,1008923976020402319),(875,15034146912),(876,9150449853955188408377),(877,3186995),(878,16643981391),(879,15435685918),(880,1139544311153041589),(881,8633778846318163386395),(882,76169041687463665823301664),(883,9150404801458388541468),(884,15436726319),(885,977328953398583327),(886,66498631664601462463430801),(887,14647165200672710262850),(888,3187015),(889,14942313105852063088706),(890,15052993570294320398402),(891,1884190),(893,262473514573395310948597170186),(894,134702725243034),(896,869290946961080462),(897,9150512907648506642489),(899,100615717068947),(900,129206173704365),(901,73450914551752541345202310),(904,80273610948638),(906,1089951383434608754),(907,564568667112772208396558631065),(908,1062978718568767627),(909,9297807584828376940576),(911,292764765259030545),(913,80273610948720),(914,8633923006042299809964),(915,1116972981198831736),(916,123160135016604),(919,1053922586415644778),(920,436897547668414481),(921,13892960409),(923,9334921798841533825192),(925,98967590600816),(927,1044962121035997319),(931,6678442016945168629896),(932,391858252256043039),(933,133054732320881),(934,102262097829915),(937,139101979648157),(938,1917153),(939,1058459174210732200),(944,9298023806542314471454),(948,684627416971264024),(960,73449401725068868234485894),(968,8523350641186648252554),(969,1008911882129981473),(972,1884239),(986,846779545692635279),(987,126455515504777),(1006,4243161012903637934105),(1007,4243192539750297198647),(1008,819735405792378934),(1009,837749804301860922),(1010,8375339773454902059063),(1011,864771402066083904),(1012,1099011914909532372),(1013,544983388365709337),(1014,27203930336646697224339496),(1015,927821796849270862),(1016,128108541452456),(1017,963869287847886934),(1019,9335174016363987919017),(1021,1008886590141939808),(1022,1089970077414260850),(1023,9298217483320887460012),(1025,127005875298383),(1026,9187518994032545357993),(1028,562985691509030944),(1030,648571678561140766),(1033,9187329797762916778016),(1036,414381199000330269),(1040,1058470171138973835),(1041,73147133376670464706756624),(1042,139104932790453),(1043,33853022344527157685223464),(1044,2515318406800537372743199611224130),(1045,71032878224385271357874344),(1046,1094498966748487823),(1047,8633913992245639692430),(1048,76473708765685620539818156),(1050,517963990832963606),(1051,16912449615),(1057,66498779342142890883367052),(1077,126457663143994),(1083,1135035756072149085),(1089,1026921332435419304),(1091,15436611648),(1105,133605831188693),(1106,8707921672960839467182),(1118,65289410557456870878118033),(1121,9003105606937009897652),(1123,113259563843727),(1124,1917134),(1132,1058448728514699406),(1149,1117015865776078881),(1156,1116998272918429726),(1166,1116998272918880313),(1168,9150449851751467450400),(1183,106115422855328),(1184,1884334),(1185,1425511),(1186,1139547611231649965),(1187,1117015863091658841),(1188,16241279023),(1189,1094503917638443206),(1190,1040432131049119914),(1191,1022419930287661190),(1192,544971292261220377),(1193,1058442131310518411),(1194,544971292731129894),(1195,15839617219),(1196,9150625517433353994438),(1197,1058448728514674830),(1198,100617059221639),(1199,100617059246215),(1201,1094478076094898346),(1202,508942495779250208),(1203,85769423954013),(1204,96218610016391),(1205,1058439924568932382),(1207,1884267),(1208,76473487305652255388516522),(1209,123154966519841),(1210,8965991420966902775942),(1213,1062978716488294539),(1214,139104596893867),(1215,562985691509096480),(1216,1044962122311065775),(1217,1139547611231568050),(1218,1044888445837303838),(1219,963850593868234838),(1220,707150362641645626),(1221,1134987379708313724),(1222,1135020362305347662),(1225,1139531664957218976),(1226,67706930290402990635401249),(1227,16980418780),(1228,4243142982560062423071),(1229,963870386218524806),(1230,869290946961080477),(1232,824242854582894678),(1233,1040432131183337622),(1234,9150593984536427307062),(1235,1121529912374952103),(1236,9150593972441799458873),(1237,70730536107033769406750889),(1238,14315123807345938333762),(1240,1116946039942357079),(1241,13825351710),(1242,1687582),(1243,100616656593031),(1244,113262583488576),(1245,7637875395503328444557),(1246,139104933011672),(1247,977349845126438944),(1248,16309330098),(1249,8929282580403937681553),(1250,9003105588795135139996),(1251,1058442131310518414),(1252,1058448728581857446),(1253,1062978718233223343),(1254,1139547611231699122),(1255,1094504467595583658),(1256,136905507012789),(1258,1139547611231748312),(1259,1916958),(1260,1035945575462789254),(1261,103916131229862),(1262,1139544311152943261),(1263,1884355),(1264,66497856892333821558685842),(1265,1040432130981970062),(1266,842269349196734606),(1268,62569069307998211073687698),(1269,76170591209447962200891424),(1270,8929061886975671803965),(1271,842269348726947979),(1272,113262583988288),(1273,15503745190),(1274,1008912431550955553),(1276,75264192524144450668519590),(1278,1094503917571096749),(1279,15369650290),(1281,563013731606028348),(1282,1917031),(1283,62871263855890825760309384),(1284,581901641568037319497951158406),(1285,2040037),(1286,102260353384506),(1287,1917102),(1288,128657893621807),(1289,128657894260832),(1290,138553498763357),(1291,129206173802669),(1292,138554371612844),(1293,123159598211216),(1294,4612231017210057261081),(1295,1139513522210095258),(1296,562985691307573277),(1297,544999332425170969),(1298,517946946456313882),(1299,73446855664506345412321311),(1300,8633918497494601515146),(1301,76473560948512811589664939),(1302,1135043453391888414),(1303,74962366992199753001443526),(1304,76473487323662800707592279),(1305,1058470170803470504),(1306,50780788071051228687237254),(1307,563013731203112989),(1310,138553901154417),(1311,7158160958848662446218),(1312,97311141625888),(1313,16913318012),(1314,1035927976699158551),(1315,1040445325188653191),(1316,8523413684425008275478),(1318,1116998272919207993),(1319,76169447916702588443394204),(1320,544999332425162777),(1321,129207784136843),(1322,1008902535140999201),(1323,544971292731113504),(1327,136905506963637),(1330,544965794837291033),(1331,517946396499173398),(1332,869298643206905946),(1333,5030592243527460782342438541246496),(1334,139104060407989),(1335,103915594293390),(1336,96218677321870),(1338,1139539910891774106),(1339,69823804402924402805981206),(1340,8670811988390866698375),(1341,128101225529400),(1342,1139544860908855483),(1343,126456722743360),(1345,15705161775),(1346,7896071217903967928342),(1347,7084252354570109820987),(1348,8929188007554702639126),(1349,864790646137094288),(1350,1103501219409182857),(1351,7084401006900703273116),(1352,9187505493132019597506),(1353,563016481593114706),(1354,126457663193152),(1355,4280162589091381600311),(1356,616563056342643179739413627014),(1357,136903694622889),(1358,9187573052624592257192),(1359,292764215570325529),(1360,133605831123122),(1362,9298167937124090740825),(1363,1116976274834137118),(1364,1094477526070542490),(1365,869297544030929050),(1366,9187041551993266470944),(1367,139104060383445),(1368,55314960956459177848225816),(1371,977398780709625990),(1372,544988885588344857),(1376,121502545149984),(1377,1094498968359362743),(1378,100617461899411),(1379,1099011915513651410),(1382,106115489833113),(1383,414381198463688735),(1384,8412728726838417309849),(1386,571997214079711165617330774162),(1387,134702725243050),(1388,1139544861848600780),(1389,436896997308620825),(1390,563003285842771994),(1391,810742502201671758),(1392,1425487),(1393,563003285842837578),(1394,12282380423),(1395,1116992773347090489),(1397,963833549692796950),(1398,102815746965565),(1399,396364600662482975),(1400,139101174210705),(1401,123617277192009961460531234),(1402,61057026490673648194666635),(1403,123158188490785),(1404,106114214764689),(1405,563003285842886688),(1407,436896997308817433),(1409,106115422724249),(1410,139101174210713),(1411,73450914556265487358607560),(1412,1687642),(1413,6862999541770311876754),(1414,414381199000559647),(1417,123708011675801),(1418,13356163207),(1419,119303521927200),(1420,73148498426729119549341864),(1421,396364600662286361),(1422,4243215057748501389391),(1423,2515308503280075497729613917339700),(1424,98414009008210),(1425,139102986346675),(1426,1040455772629557383),(1427,1040455771018903687),(1428,136904701575337),(1429,409860555399315487),(1430,579418810166048820720061988999),(1431,1121529913046130869),(1432,824254950418817166),(1433,563003285842821152),(1434,128108541313191),(1435,436899197002965021),(1436,1121529911972389045),(1437,1139547609687883957),(1439,7158178974346683531402),(1440,391843957598208031),(1441,73450914551760239201837231),(1443,563013732679770189),(1444,995357646565670929),(1447,127005875159175),(1451,824241199207899162),(1452,1139540462862344379),(1453,1008923974476628057),(1455,4243188036150669828125),(1456,7158178969948368552070),(1457,544983389170819097),(1458,4612231017210392879133),(1459,1139544860908806301),(1460,1135036313882042570),(1461,9298253517067185127626),(1462,7158129430352400441490),(1463,8597223194668955984042),(1464,277331515939597768003812868140),(1467,1026919682631098536),(1469,16711876725),(1470,562999986703556637),(1471,869293696008462448),(1472,544757697290793403921059741836),(1473,436899747295928349),(1474,9335079443521531822237),(1475,127005875314838),(1476,563016481593196636),(1477,1103484725190959258),(1481,623996742166823858302160109778),(1482,1094504467595583690),(1483,1139544312226742453),(1484,1843247),(1485,1139544311555596466),(1486,1139544861848338609),(1487,2515266406971510306941989988876316),(1488,1139539910891774108),(1489,1026919682966642856),(1490,127008761258150),(1491,626472924476808986263375126680),(1493,138553498247198),(1494,1089975025887764626),(1495,8929066404872709161106),(1496,1139544311555645621),(1497,846779546028187787),(1498,1058449279075721355),(1499,9298217483320551882939),(1500,1687599),(1501,133603213631654),(1502,65289816489413132611166344),(1503,58336611337117062203711518),(1504,125909115338785),(1505,8560329705972183711912),(1506,16712106073),(1507,1121523315976560841),(1509,9187505488733100589209),(1510,15034073184),(1511,1139539913106604205),(1512,139104932921525),(1514,1139544860908806325),(1515,1139547609687875765),(1517,8929070911221921120426),(1518,842273746773524627),(1519,842273747780214938),(1520,1139539913106366621),(1521,7969754636150751019153),(1522,1022435325195247754),(1524,100067437764751),(1526,1135044011537268916),(1528,136905506881717),(1529,544988887064821782),(1531,127005875183751),(1532,121509860958346),(1533,1121529911972421813),(1534,53199119357155448965939336),(1535,842270998732841130),(1538,1139547611231731889),(1539,125908511481958),(1541,4243161012903638130719),(1542,8670987639222433071242),(1544,563013732679778385),(1546,9298276008122253246514),(1547,1121523315976298665),(1549,297140974714950986839901093940),(1550,1026942225639629000),(1551,927820694585835552),(1552,1121529913046376658),(1555,1117015867454570701),(1556,851282596369686674),(1557,1094477525197996179),(1558,138553901154351),(1559,136355079921832),(1560,111611974123661),(1562,9335174031210079502548),(1563,74962366992199753001402566),(1565,648571678695817248),(1566,57128644878783260614418486),(1567,1062978718233125003),(1569,1040455771689918624),(1571,1058448728716075162),(1572,56219330774680893146193975),(1573,1094503917571096746),(1574,12214689846),(1575,508942496047562769),(1577,6457126115804684189728),(1579,1089998115900416169),(1580,117269494144196338226946082),(1581,10200932376),(1582,1044962122311000233),(1583,8412728729037172129949),(1585,292766414929133593),(1587,102816485294234),(1588,819754099772031030),(1589,13825916982),(1590,508960090112647185),(1591,119311374639250),(1592,15704965174),(1593,12214657078),(1594,133605831155925),(1595,69520134529876093897367686),(1597,1058449279075868826),(1598,106114617442449),(1599,15100985398),(1601,1094503917571219669),(1602,71032915207958055708082318),(1603,9335142493365619548306),(1605,1094478076094881962),(1607,12215238710),(1608,1058470171071824010),(1609,15436529718),(1610,106114214789265),(1611,106115020095645),(1612,8929066404873044705419),(1615,8117414157133615882380),(1616,139102986313901),(1617,128106460790951),(1618,1121529913046163637),(1619,1040428282691272873),(1620,103366643761299),(1623,85771571437601),(1624,1103514961828012178),(1625,9187523502575880781906),(1626,873796744135131270),(1627,8966135548799832473746),(1629,4612194960923368349713),(1630,127005875363990),(1631,91812912316438),(1632,837732760126152755),(1633,138554371711148),(1636,1121530463070519464),(1637,1026919682631073959),(1638,9335151502765642449052),(1639,133605830926517),(1640,136904768397491),(1643,1139544312092524725),(1644,8744666513181148037259),(1646,127008760782983),(1648,292766964282294289),(1649,136905574211810),(1650,4243255590145147723801),(1652,123158188392481),(1653,12885426223),(1654,8929021365024385925136),(1655,80273610948687),(1659,98967590600734),(1660,837768498281513018),(1661,1139547611231731879),(1662,8412526042313250930856),(1664,869298093987963033),(1666,7158183480145401471149),(1667,56826413414915840278855710),(1668,8670897555134318182538),(1669,9335169527061300076717),(1671,864790096045736000),(1672,1425438),(1673,522480785270988887),(1675,102816283992218),(1676,123155772473377),(1677,8523413693231168536710),(1678,1094503917571063974),(1680,1094503917638443174),(1681,127008760971335),(1683,121510397894802),(1685,564558995484809328130700501135),(1686,1139544861848338604),(1687,6862977020473640075402),(1688,1139539913509134509),(1689,1139539913509036205),(1690,842269349196808334),(1692,68915671624575129729958038),(1693,1103514962096447634),(1694,1008908581582118970),(1695,968374537145409671),(1697,873798944970449034),(1699,8264789925496533286942),(1701,1139547611231781052),(1703,106115422920864),(1704,4612194978517701885969),(1705,8670987641421523443850),(1706,1058470170803527855),(1707,123709286932626),(1710,96768768532615),(1711,14362820694),(1713,76171514204267911507796148),(1714,136905574105255),(1715,4243043903368260165654),(1716,8633913992795529773222),(1717,1884207),(1719,139101174456496),(1720,1139547610761617589),(1724,1761310),(1725,1094503917571219657),(1726,1008923974476701785),(1727,1117015867252736089),(1728,74961924229792541808378024),(1729,563003285641371677),(1731,106114617516192),(1732,409872651033993247),(1733,117112015798416),(1734,436899197137412125),(1735,7896134288640320413774),(1736,134702456807590),(1737,8634085116382599127127),(1738,139101174358189),(1739,1089973376687440038),(1742,626464157735231702525732356240),(1743,128104850071694),(1744,846779546430816403),(1745,1044958273214808153),(1748,1103511113872875695),(1749,436899197539835933),(1752,900812294585450633),(1753,1040455771018895529),(1754,562982392370028573),(1756,67706930267882239759450143),(1758,1008925627905581208),(1759,106115020071065),(1761,9298276039463032750258),(1765,1139539912234213546),(1766,130305752514731),(1768,8670902071379067289734),(1769,15772459214),(1771,12282093703),(1773,133605830647955),(1775,128657893679200),(1776,1117019716348870822),(1779,1103480874954039442),(1780,517963990765748250),(1782,869287097797943326),(1783,1135036313881641130),(1785,8634085150470546735193),(1786,1116991675178483832),(1787,8265105178570498179094),(1789,7896044216647773003834),(1790,85772310077578),(1791,8265136729060617158800),(1792,70729835225346106966786186),(1793,62871780364736984255660168),(1795,68915893012529460567990440),(1796,103366643605651),(1797,7895909108658951888924),(1799,873798944836411561),(1800,4612203982418153283610),(1801,1135044011537260713),(1802,702640713217318928),(1803,71031550081329405268262944),(1805,124806650757288),(1806,8412557571359201657000),(1807,83572548124705),(1808,106115422871725),(1810,1135040155125457008),(1811,869298093920968871),(1812,106115489980585),(1813,914334090999971996),(1814,9150548930945954291766),(1815,8670843516337842946223),(1817,138554237280443),(1821,9150454359204419666040),(1823,8670811983992216232071),(1825,1121530454144155680),(1826,133603213631623),(1827,8412557571358731862166),(1828,8412557571358731853959),(1831,4464630029828476837910),(1832,16309313742),(1836,842270998598623371),(1839,9187451422445546053798),(1840,123708011520145),(1841,102816619511955),(1844,1135036313881682090),(1846,127005875388591),(1847,8523422685585472848022),(1851,8671010152272834715817),(1852,15435964446),(1853,544988887400505376),(1854,127001244287006),(1855,14361845782),(1856,810742502202212376),(1859,15705358383),(1861,139104933011688),(1863,1139544861982597307),(1864,96768767647783),(1865,963853886832238615),(1866,1008905284121591904),(1868,963870386016215063),(1869,1008919579114192929),(1870,9298226495469085237418),(1871,1035926881885814886),(1872,139101174407328),(1874,4464630029828476887065),(1876,391843957598109727),(1877,69823878761926028430770344),(1879,8264573726324261511200),(1880,292766964819157017),(1882,7158178974346951868550),(1883,15033172015),(1884,15033811040),(1885,1103488573884522677),(1886,9150625516330956480680),(1887,8265105217604838694970),(1888,5111721881337825933207185560600721),(1889,15033229408),(1890,15705309280),(1892,1884366),(1893,1035911484024561697),(1894,869298093920878737),(1895,138555110088899),(1896,1099011913835569335),(1899,1094498968627724434),(1901,963868736749756550),(1904,127005875372207),(1908,100616455266439),(1909,837770148085809267),(1910,1040455772629491847),(1911,9150625516330419536014),(1912,133056612319346),(1913,914281307998478367),(1914,1089973376687399081),(1915,1058443230822129803),(1916,1917158),(1917,544971293066715168),(1918,1058442681200550027),(1919,1058470169058599051),(1920,932341891634380939),(1921,8523413693231168536719),(1922,70729798237268071574225031),(1923,133056612122738),(1924,4612230989720387510304),(1925,136905574064281),(1926,9187573052624927580329),(1927,138554170458236),(1928,1135043453593067613),(1929,74959156637157203684622366),(1930,8523413684433464967315),(1932,14362001487),(1933,128658297241686),(1934,14362984534),(1939,138553901826172),(1940,126455918198952),(1941,8523413689380864647334),(1943,128658296766492),(1944,752167662586880050),(1945,9298167937122211668057),(1946,56826044448500371395133588),(1947,15705358426),(1948,7158160957197448724614),(1953,9298167905234562252832),(1955,9298023790047492702240),(1957,69823804974949733793915014),(1958,4612231007314452414493),(1959,106115489980589),(1964,1134992875521056829),(1965,806192165813674015),(1966,76170591479696379194564639),(1967,1425515),(1969,85769423413275),(1970,128657893761120),(1972,15705358542),(1973,15436562490),(1975,15436873824),(1976,106115489980561),(1977,1117015867252408409),(1978,9150593984536695742522),(1979,1116958684795871261),(1980,12482895930),(1981,10469466139),(1982,139101174456480),(1984,64684468167423723425685638),(1987,136354877866097),(1988,16644882552),(1990,37783175050993312379396127),(1991,9298217465724473000070),(1992,105563317608481),(1993,4612208489316584267835),(1994,133603213631638),(1995,126453636219014),(1997,61579161247777),(1998,58639839069354975732777094),(1999,1094477526070583465),(2000,7084252339178557669407),(2001,5792966772361025167496),(2002,98410250453018),(2003,8670811988390866796691),(2004,4169401058205087760416),(2005,62871558931738411075223692),(2006,8634085138372831223839),(2007,1035933474257379361),(2008,7084207325725359611937),(2009,626456299680560257235109888134),(2010,66497856869826268782346380),(2012,128658297061440),(2013,4543794599349140874029354768793736),(2014,581900129672843494267743715462),(2016,76169189261416255499747360),(2019,76170960747829380793434144),(2020,58035080944080237218766879),(2021,1121515067424448672),(2024,73446855664506345747865631),(2025,70729798237272470224715911),(2033,133603750527158),(2034,4612194984015327404091),(2036,1008906376451637281),(2039,123158187950113),(2041,1053965470992777249),(2044,15436726446),(2046,878307482668359705),(2050,67706967116343191293632608),(2052,1022423230030520473),(2053,864741160529649691),(2055,8265010643115799937057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082778 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ba0c0c3691915 0x2a441054195980a 0x89e3338227137a 0x222c3ad818b0fa9) (w 0x320c6bd83ce8463 0xc241058c8684d3 0xdc040428b8a9e 0xdc2b780328527)) (q (w 0xa7601b900a8537 0x2941128fa510b1 0xb7601b87e703f2 0xdc16e8e6d110d) (w 0xdc14e887e85bb 0xa7601b885905ba 0xa74029803719d5 0xa6e14d8052853b))) (q (q (w 0xa6c16ec09514f1 0xa6e01b829d0fce 0xdc2cf8b251f71 0x1f9c14e829b1c8a) (w 0x265c1ce429b806e 0xf0c2038b2c853b 0x344c46b42df8006 0x169c2d088e91226)) (q (w 0xe0601b8ce8867b 0xac21c3ce8700a5 0x7e405282830456 0x153a1c4c037012a) (w 0xe241c3839583fe 0x39142cf43878b2a 0x14c7438389964a 0x3cdc41a8f1a873b)))) (q (q (q (w 0x3e46bf8e451de2 0x257c0048003167e 0x15bc1c3839d0712 0xe762c08902870f) (w 0x1e1c46f8ce51261 0x35fc0298c3b0c3a 0xe046bf80e30002 0x34742b782dd0002)) (q (w 0x153c1c381ff07ca 0xe1c16e894103fe 0x1e2c3ee87d885bb 0xe1e471893711ea) (w 0xf1e3c581870fb1 0x347430e8aeb1261 0x3e42b783891afe 0x7fc1f28367061e))) (q (q (w 0xd9e16e80531282 0x3be216fc2df0bc1 0x38fc59882df0e7e 0xb74047836703f2) (w 0xb741ca894085bb 0xb7c0fc854e85bf 0x282c00342dd85ba 0x7e400182dd1a5e)) (q (w 0x15f404b42df812a 0x2d6a1b3ca1506c2 0x139c1b08367189e 0x26ec03b43899abe) (w 0x152c1c4804f1862 0x3a2c0de82b30716 0x3bd45988309162a 0xa6c01b82df043e))))) (q (q (q (q (w 0xc16e8d2f000a 0xa4c04a81f90506 0x13c6688308809f 0x2dc0b741bd83f2) (w 0x2c943f842df817a 0xb7c23585f30a5a 0xa0c05280370562 0x2c544ed81dd012a)) (q (w 0x34bc0fc830905de 0x2540fc865b0a96 0xb7e16e8003009e 0x13ec6fd8db50ec9) (w 0xd9c04b85bf1c16 0xa6c0de82df06c2 0xacc00282931abe 0xc0fc82dd0612))) (q (q (w 0xc2416082f10516 0x3ba40fc8005009e 0x25e000804f83f2 0x15da0dec9eb10c9) (w 0x15bc2b88b25009e 0x15c4027810e8517 0x1f543ee87868537 0xa6c5ad893111e2)) (q (w 0xb746af828b012e 0x24c204bc56f0ae2 0x1e1a145c9230c32 0x23b214dc7830c32) (w 0x13a16fc7d104e2 0x25c4a0856f0ae2 0x4c426186ec809f 0x97c060848301e2)))) (q (q (q (w 0x14a204bcbfd00e2 0x2f8c01880f107ba 0x25c00381f50076 0x15c457b8bc10e8e) (w 0x5ec1c0808f0072 0x43402780370012 0xee0018fd28063 0x3e52018c0310525)) (q (w 0xb2c5618ed701b6 0x25e2138c3e811f 0x306001809318ed 0x3bba078c1dd1515) (w 0x2e22098ccdd03fa 0x28520fac57b0c6e 0x15c43cf42938d32 0x1ec427c87a10c36))) (q (q (w 0x7d434243678f4a 0x19643d2829306ce 0x3a742fb41f58f62 0xd9e30d841e8527) (w 0x7446f741f583ea 0x119c14043818472 0xe262cc8c4b1cd2 0x3ed21c5c62f0d45)) (q (w 0x421cac2d11852 0x23f21e5c37b06fe 0xb0476b43d388f6 0x9fc0fd892487ab) (w 0x24c39343d78c3e 0xf8e1f2871487bb 0x3ea21f8c9491065 0x9f46a743ff8a12)))))) (q (q (q (q (q (w 0xdc11c8d5517b6 0xac012895a880f 0x8e456b8690881f 0x24ac30b8930882b) (w 0x106e1f882390833 0x1096498856f0e95 0x208a223c4791119 0x1ebc2bf83f108fa)) (q (w 0x240c199834906ae 0x109448184d9084a 0x214a1abc4471262 0x3bc17c44259cda) (w 0xc5c49b87890cea 0x86c6b444478632 0x111c212444d83b6 0x248c19a839b0566))) (q (q (w 0xe641a489ed0c32 0xd5c49c832b07e2 0x2382212c88d1262 0xe9a223c4f90ae2) (w 0x63c0c6888d19da 0x23ca227c3f102f6 0x21c222dc871028e 0x4fc0a387af07d6)) (q (w 0x116a238c3f1122a 0x4ec12b825f068a 0x11c4682887088b7 0x76c22d88f3028e) (w 0xd1222dc3f11166 0x355477844798836 0xa0465384670b3a 0xfc423c84710836)))) (q (q (q (w 0x106e0a388710276 0x8e44918ca708e1 0x2334783862518f6 0xfc40a388710836) (w 0x214a20dc8f30276 0xfc407c8109197a 0x3c1c1f185c888e3 0x31ec13a82c30b3e)) (q (w 0x2f7c1a283431932 0x51c3d7887106e2 0x106c09d83f1027e 0x87c23485c687c7) (w 0x21c43fe88d9042e 0x24ac479814707c6 0x24c430d8617119a 0xa2c20d845b07e2))) (q (q (w 0xa0423385fc87c7 0x18d41d084248837 0x7cc3fe8a310b02 0x24e4498828b045e) (w 0x2384199834906ae 0x15bc481844f0ae2 0xf8c1f8823910e2 0x2d2435a4425844a)) (q (w 0x3cac04885ef0eba 0xccc1a484250506 0x21c41ab89311272 0xf8c1f882250472) (w 0x15bc481844f0516 0x13e434a893686af 0x1d74498856909de 0x9fc20d80910b7a))))) (q (q (q (q (w 0xa2c1f883570502 0x240c227857111c2 0x21604284190ade 0x15a46a88a311271) (w 0x23342b888e111e6 0x186c20f8903089e 0x36a443843579262 0x24dc49c86931012)) (q (w 0x24ac27784471462 0xfc41ab8ced0c2e 0x113c466857111c2 0x24c430d841f1206) (w 0x24da1f1c085050e 0x24e441485371676 0xfcc3188475092a 0x16042698afb0afa))) (q (q (w 0xe641a483e309aa 0x22c4238835719da 0x214143828b07e2 0x23342b888e111e6) (w 0x186c20f8903089e 0xa943fe43579262 0xa121f1c3f10542 0x98c23385f706c6)) (q (w 0x2ca43fe8ba30e12 0xe742778447126e 0xd5c1f1875d08fa 0x107c4958903089e) (w 0x24c430d8617119a 0xfc448a828b010a 0xde471740858fae 0xd5e0fd8bdc8517)))) (q (q (q (w 0x1840fd85710235 0x171a1b1ca470016 0x38fa1cec21f042e 0xdbc20343e383fa) (w 0xb244f489b887e3 0x8e444581fb10f2 0x2a22203ce6d006e 0xdc43e87bf01fa)) (q (w 0x186c2b7887a8833 0x2204223c88b084b 0xdc43e841909f6 0x7ec15f8d968833) (w 0xdc40d84071cda 0x72c0f086ca889f 0x21e477a844f05ae 0x1dc44af8e6d03f6))) (q (q (w 0xdc40d84070832 0x343c13189ce8397 0xb04770821f1746 0x7ec01b88851a42) (w 0x15c44dc44079cda 0x206c20381cb1116 0x184444441cb806e 0x72e01b81cb080f)) (q (w 0x21220cc61d110e 0x7ec2a7444f807e 0x11c61b88e0888b7 0x26b223ccd1d0109) (w 0x1df223dc5390a76 0x18743b540a38146 0x12a6766847f8f0e 0x2be43648c971d01))))))) (q (q (q (q (q (q (w 0x136651380848963 0x13763c386170f09 0x28aa273c029108d 0xa7c39b81810cde) (w 0x6061b78d6f0546 0x11ac2b787290921 0x8e44f482790b82 0x15ca248c59d007a)) (q (w 0x15a43a044eb8052 0x17b424884ea89e7 0x5841a08ca907e2 0x34b43048c7b0472) (w 0x6041b78e8f14fa 0xa8c39b8d4f054e 0x9d46f08ef882c3 0x36a456b86750b3e))) (q (q (w 0x604151873702c2 0x9d604881b682c3 0x5861b781610741 0x6040b0822b0a99) (w 0x95c1d04161806e 0xabc1d0418186de 0xfc60ed836f16b2 0x124601481610001)) (q (w 0x35bc1548dff07e1 0x2aac7be802902c2 0x6520c0c4910302 0xdc3338d2d0cca) (w 0x38a0cac18106de 0x1a54277858f0afa 0x1cdc6b7821f0a6e 0x6541d1817b0302)))) (q (q (q (w 0xaa633a80e386de 0xe8c15781b50415 0x58407181dd1ade 0x38e1b782a91d1e) (w 0xaa62f785c51281 0x2f6c5ac81610e4a 0x87c1b78195006e 0x2f5c39b8d6f042e)) (q (w 0x902157c18101c6 0xabc658800b0552 0x2f6c6b7821f042e 0x29f45ac8bd70e6e) (w 0xdbc01b819501c6 0x2502071c18102c2 0xb14114419582c2 0x6458d42298cde))) (q (q (w 0x20c41788d2c8033 0x58464742a98e4a 0xaac1d042af806e 0x17c413e43f186de) (w 0xf442358bb884fb 0x35fc01b806d09aa 0x12460b080e300a6 0x2d6410884410ac9)) (q (w 0x2c4248421184fa 0xaa41088d6f017a 0xfc439b836f0452 0xdc0b080e30622) (w 0x2c60da81a90302 0x663ee80190e9d 0x6600c87dd11e9 0x620dac8350ef5))))) (q (q (q (q (w 0x23d200cc1b50c52 0x20343e541b5906a 0x15a470a857c8423 0x2c40bd821084fb) (w 0x84607180291afe 0x35bc10b821f1a41 0x6060c082290e6e 0x283c0c080190109)) (q (w 0x5ec0ca85b100da 0xdc74c80e31afe 0x5540b082af00a6 0x2c40148211036e) (w 0x351a00cc36f0746 0x2c63ea87cb130a 0x58400c81650745 0x16bc2a3401986de))) (q (q (w 0x58632a808481c7 0x22a20b2c2950109 0x157c0424181851a 0x8465bd8a96832b) (w 0x85e14c85371619 0x260c04242298936 0xa663328c04852b 0x20d2154c56d1d25)) (q (w 0x143441242af8622 0x110654b806c87e3 0x212248c8c30109 0x2a8404244eb9b86) (w 0xacc65f89e88a17 0x39dc71d83411952 0x143601b8855116e 0x146e49686171265)))) (q (q (q (w 0x8e428d450d8a1a 0x185c496450d8a1a 0x14a630c89328a43 0x1ec40c1856f1209) (w 0xb9410680e48a6b 0x14cc1cc83970866 0x1434447815902ae 0x42427d84f709e2)) (q (w 0x24944d188551b56 0x203c48b88b50a52 0x37406b80cb0276 0x15c447187d90a6a) (w 0x241429f8ca90692 0x23d40a487b10ade 0x223c1a48c528197 0xa1c05c40dd9c76))) (q (q (w 0x25439380cb0732 0xd2442a80dd0126 0x24b205cce3b111e 0xe647d3828707ae) (w 0x24c04a87270196 0x38ec44780b918a6 0x278c7c440b98692 0x32c164833e81bb)) (q (w 0x37404980950e4e 0x2e41a240e58172 0x215405c86ba82af 0xa1205cc1e901ca) (w 0x32c05c80a507ba 0xd2465440b982ae 0x223c0c582870732 0x2464065827f1a56)))))) (q (q (q (q (q (w 0x1f641d480950e4e 0x39653880910ebe 0xc14084857111c5 0x7a43ec83470566) (w 0x29c404a87270196 0x3940f788550752 0x2e408488e281cb 0x1f6429a81578ae2)) (q (w 0xb246fa885506ea 0x32c654834718ce 0x2540eb40cb81ca 0x37d412f8a6f1e02) (w 0x39445b8c67068a 0x2fc47142e58196 0x2e407c85711c8e 0x97c6fa83710a6a))) (q (q (w 0x32c5b680e51232 0x3940ab40b9916e 0x223c153875e817f 0x4bc3c583c7030a) (w 0x2ecc393802b0042 0x215405f817b0a6a 0x24646fa8e1d05de 0xd044f48b6d01ca)) (q (w 0x32c45b82e50172 0x2fc06e88548043 0xa84447875f0316 0x27a413c80210166) (w 0xb945b680b90682 0x863ec88b70196 0x233a05cc6dd119d 0x24cc11c80210c36)))) (q (q (q (w 0x32e6158084817f 0x376445842515ed 0x2bdc20f861b02e5 0xe244dc40dd81ba) (w 0x17ec687822f1116 0x13e44478a5f1652 0x221c2cc803f10fa 0x13ec3b8800109de)) (q (w 0xfc440887d1f42 0x39420c888a81cb 0x39622387bf080e 0x4be45f862511d9) (w 0x217a0abcc4700a5 0x18a446888bf04e2 0xd941608b2684f3 0x4f43858f031b3e))) (q (q (w 0x9e402981fb1302 0x39401f80dd011e 0x2a42b78dd30052 0x4f63aa824f0b32) (w 0x3b5c65b864b0261 0x4c62cc803f000a 0xbc43f483c512b1 0x7cc2cc8dd309ca)) (q (w 0xb9601f870b1946 0x38c19fc22f0ca1 0x7cc2cc82e519c6 0x19421a3c03f0e16) (w 0x45c3f482f104ba 0xd1c58383c3078a 0xfc38581f30b32 0x2c1c1e184aa84bb))))) (q (q (q (q (w 0x16642b78029007e 0x374c51784aa868f 0xd1c65183898b32 0x3b5c005850307c2) (w 0x1c2c0f9825d1542 0xfc13c80530262 0x16642b78dd30052 0x374c5a184ec8263)) (q (w 0x93c09e81310ade 0x39406e87550152 0x1ac430782268153 0xee470d869b0d86) (w 0x1dc201fc03f0b52 0x6246f641318146 0x12640ce8af90962 0x409ec57502f6))) (q (q (w 0x15d400080810aea 0xd1e09e8f9084bb 0x2954132825b19ed 0x15d46748caf13ea) (w 0x56a1a3c34704ba 0x56e15082a51f92 0xca40c786111f59 0x9741a38c7d0aea)) (q (w 0x1b4c000425d82f6 0x2a740ed87fe8753 0x1a4c33484890772 0xf1e34780290ade) (w 0xf5e15282a10c65 0x1d521eec56f1b15 0x122c21f8449172a 0xf86127856f080a)))) (q (q (q (w 0xbdc0998db10271 0x93c59483e10cfe 0x16240148f0b080a 0x2b8217bc3dd0b1a) (w 0x107c2b78757138e 0x4e4057824f1652 0x3c2c014867f099a 0x23242c682f70b12)) (q (w 0x255c07540af8ade 0x78433b8a190912 0x1a3c0148f0b015e 0x2be17b841f0b12) (w 0x4941da83c70a91 0x161478586690912 0x121c050811d0d1e 0x2862c480af05ee))) (q (q (w 0x5441ba836b0151 0x17e2057c56f0466 0x15bc75540eb9432 0xdd45c041258ada) (w 0xbde2b7867a82a3 0x1eb21e3c6211251 0x1f5449a88f116fa 0x153c4018b3487bb)) (q (w 0x107c2c48695080a 0x2b840e887fe87c3 0x107c014856f1192 0x117c50b8bda880f) (w 0x36a44ad82390eae 0x175c2de8ae10ade 0xf84203859f0b3a 0x107c2c486930d2a)))))))) (q (q (q (q (q (q (q (w 0xc8412885a487c3 0xe5c34f839918c6 0x126c29883510a82 0x201c3a6886f030e) (w 0x24d4445878711e2 0x357c20e861b136a 0xa42b6856f07c2 0x162434986570142)) (q (w 0x1cea1f0c085083e 0xe8c12f82f50c36 0x16341f083a71f96 0xf8620f85890d26) (w 0x3f2c1d1825f06c9 0x1a3c2c6856d074e 0x162434983e10cd6 0x98412f8b80880f))) (q (q (w 0x1d4038848a84c3 0x20b424480f480eb 0x9fc1408fe30b7a 0x54412c8ae1129a) (w 0xd9413080751702 0xa42b6856f0bbe 0x284347858d0b0a 0x19ac20f84050d2a)) (q (w 0x2a42c486930cd2 0x1a540b383e1080e 0x1cd203ac56f0b12 0x1d92050c739030e) (w 0x286050819b0316 0x37a207ac3511449 0x285c129409f813e 0x15b478c415183c2)))) (q (q (q (w 0xcfc3ff4167883e 0x15bc31488c900a6 0x2a4a0cdc41f0052 0x389468942538936) (w 0x237c4788933010a 0x66c2c9861b1ca2 0x15b42b78075083e 0x19c456340758052)) (q (w 0xc4c028419b9726 0x2bd2028c20d056a 0x273c04240898112 0x9862cc8a5e84b3) (w 0x35c400c860907e1 0xb5a196c1e5065a 0xb0404242d78c7a 0xb1616280848583))) (q (q (w 0x212163c2c70109 0x19c4042433f8cd6 0x1016337808487c3 0x212203c64f0109) (w 0x166404244198ca6 0x109631e867e883b 0x167a219c9750109 0x1924042443f8c7a)) (q (w 0x117e3268084888f 0x212244c6670109 0x18f4253448b8942 0x128e25180848943) (w 0x212165c2cb0109 0xb3404244a78cd2 0x12c64d38084859b 0x212272c63d0b39))))) (q (q (q (q (w 0x2e4c042450d9672 0x14ce4a580848a53 0x21229ac8a30109 0x1fa40424545972a) (w 0x15565f880848a8f 0x2122accc370109 0x338c042455f98ea 0x15965b580848ac7)) (q (w 0x32622b4cca50109 0x18f468545798c7a 0x16164e680848af7 0x38922c3cb070109) (w 0x391404245898c7a 0x16364b180848b17 0x2122c7cbbb0109 0x2e6c04245959a96))) (q (q (w 0x166676780848b2f 0x2122cec63d1c25 0x3a2c042459f9da2 0x16be5fd80848b43) (w 0x2122e0ccb70109 0xb4c04245d99762 0x17964de808485a7 0x2122f4cb2f0109)) (q (w 0x199404245f79dae 0x183e62580848bf7 0x212308cf0d0109 0x15dc04243298652) (w 0x184e31e8bda8aef 0x21230fcccf0109 0x335c042462193fa 0x18de31e8d628c5f)))) (q (q (q (w 0x21231cc63d1631 0x2e9c0424649958e 0x193e67d80848c9b 0x315a328c63d1de9) (w 0x376c04246538c7a 0x146628c80848cab 0x21232fc7810109 0x6c04245158a2a)) (q (w 0x198e31e8bac8037 0x212332cfe30109 0x18f4037464b8c96 0x199e602808480df) (w 0x212334caa90109 0x30d4042436586ca 0x87610e80848cd7 0x212337c9d50109))) (q (q (w 0x2d0c04242098412 0x19ce31e89c28ce3 0x21233cc63d12e1 0x2744042467b9a42) (w 0x19fe35f80848cfb 0x2fb2270c4e10109 0x3e5404246858c7a 0x19603280848d1f)) (q (w 0x21234ec63d175d 0x18f42a6469f9382 0x1aae61080848a9b 0x21235ac9450109) (w 0x140c04245cf8b9e 0x1ade36680848a07 0x212171c2e30109 0x277404246bb8dc2)))))) (q (q (q (q (q (w 0x1b0e52f80848d7f 0x212362c9c50109 0x3e7c04241198232 0x1b4e7e880848d9b) (w 0x212113c2270109 0x16c04243d587aa 0x9a6134808480b7 0xe1a19ec63d0679)) (q (w 0x5a404243878c7a 0x1b5631e8d3a82d3 0x212047c08f0109 0xbac04246dd972e) (w 0xa6614c808485d7 0x2122e6c5cd0109 0xb9404240e581ca 0xe261c4808485cb))) (q (q (w 0x212054c0a90109 0x974042403f807e 0x2be057808484bb 0x2120a8c63d02a1) (w 0x984042419b8336 0x9261248398810b 0x2412130c1bd1101 0x2bec3c6463d9eee)) (q (w 0xa94150800c8dc3 0x1be64d888e68ddb 0x5d203dc07b11dd 0x28a37fcc9f02a6) (w 0x34f42be419f833e 0x60c3e9470590ca 0x2c74426470b8f56 0x353c7b881b68e27)))) (q (q (q (w 0x1c960c187ba8e2b 0x1eea393c041140d 0x60c273472d8312 0x18ac00047378f76) (w 0xa47f4883b0706 0x1ce439b87948e73 0x1eec0c484e68e6f 0x139a39bc7370eda)) (q (w 0x1cdc3a087bb031a 0x121c230859089cf 0x5ec3dd817f0e82 0x1c9442344878f2a) (w 0x131a243c795090e 0x1db4423874100ea 0x1eec0be818302fe 0x1e5441f884b090e))) (q (q (w 0x5fc273856682ff 0x132c206417f98fe 0x188c568440d8792 0x26746c38c68890f) (w 0x15bc7f4883b1b7e 0x131e0bf817b0e66 0x107427044cb98d6 0x1a04426884f0acf)) (q (w 0x155c41a86250c2e 0x1644422806d1c5a 0x1d42b6841f0622 0x132c0bf84e702f6) (w 0x3f2c63444e788c2 0x61441d87410d92 0x214427387bb030e 0x1db40bf817b08c2))))) (q (q (q (q (w 0x1cb442344e78996 0x139e265876d09ce 0x1d041bd862b191d 0x1eec0c381851076) (w 0x5fc265876d09ce 0x132e404885682ff 0x2132273c3811785 0x186440b8381083a)) (q (w 0x155e428861d18e2 0x1ef2311c41d0701 0x218c4328ebf1b56 0x3afc38247258f2e) (w 0x18f43d8472d90e6 0x8b61168f008c7b 0x23b2399cfaf11f9 0xe1459d4737906a))) (q (q (w 0x1cf64fa8ce88e73 0x240078fb11141 0x1fec0c680148e7f 0x19be2ea866e8e83) (w 0x26743a3cd8719ed 0x1ee4766873d02f6 0x1f5430e838302f6 0x1d7601482728e97)) (q (w 0x403c02981891d6d 0x1d742ae80810706 0xe0c807805318b6 0x1d763ae855d0102) (w 0x1574040855d0e96 0x1d2e3ae82fe8abb 0x1d2c24cc4990f95 0x5822aec75d0aba)))) (q (q (q (w 0x367c31940d581aa 0x19d41be801c8e97 0x196632c8a508ebb 0x6023b5c6e5108d) (w 0x10fa0c0c3bd0bc2 0x34f429847818472 0x7161a681c48f13 0x72a3cecd8f1181)) (q (w 0xcec3a847a78066 0xf8c0e68d528677 0x126c36888808f5f 0x241214bc297062e) (w 0x13ec75c47b99e22 0x9543c08eec8f9b 0x2d6c2898aa48f03 0xf471747d19be6))) (q (q (w 0x1f9e2ea86948faf 0x1fa61b08a871121 0x77c74f86191221 0x24423fec1e303ca) (w 0x26043ffc0530c3a 0x20062d585a90ffa 0x79434f808313fd 0xc1408487ce8107)) (q (w 0xc6427c8fa88d3f 0x301c34f87f28f9f 0x212c15a861b118a 0x17140f487ff1302) (w 0x21a448885ab0b52 0x16c40f281e303be 0x185c48641df8ffa 0x77c400808283c7))))))) (q (q (q (q (q (q (w 0x16a413b81e28107 0x43c04189110b5a 0x4c08a40839222 0x3ec43fd41df8012) (w 0x796674808b03c7 0x9de3ec8aa707fd 0xffe045848308d5 0x134a2d4cddf11f9)) (q (w 0xb742b78d5f1afe 0x124c07c8115009e 0x17da2d5c57101b6 0x16ac08681cd196a) (w 0x15c406d83b70942 0x2ee05d81388b57 0xd8c5bb859b07a9 0x2ec780822d1dfa))) (q (q (w 0x1ab400080931662 0x31bc50d80830ade 0x36c25084a50982 0x2ee2d5856f0ae2) (w 0xc1e183859b0bed 0x2f40308efd1dc2 0x129423580bb1436 0x404980db0942)) (q (w 0x16ac2b785710d5a 0x278c18382848177 0x24c05d842700d2 0x16ac356856f0002) (w 0x2ee06d85710942 0xc1e4738d8910c9 0x16421b1c08307fd 0x39b20d8c4850362)))) (q (q (q (w 0x11a40fd8eef08be 0x27642b786930002 0x129425083c5097e 0x36c016811518de) (w 0x24ea05dc0bb09d2 0xd8442c43ff9e66 0x15bc50d43618fd2 0x49c183445f88d6)) (q (w 0xacc1ca80b1182a 0x1dc28586af0e7a 0x17cc6e6849102a6 0x29420785dd04ae) (w 0x15bc00086931aba 0x117c209842b08f2 0x274036849301f2 0x94016802b0006))) (q (q (w 0x349c63780bb0236 0x12fc1e483c50942 0x3c4203bc0db094a 0x2c6269857f09f2) (w 0xc782859b0411 0x285473d8c14824f 0x2c8c09c817b0346 0xc1e2aa850b0566)) (q (w 0x2f4058817101b9 0x11ac357846d016e 0xa9c18385f30bde 0x6c400083d70aaa) (w 0x103c0a98f6f0106 0x15542f085c7024e 0x35744b480a507ae 0x12fc03b81b10002))))) (q (q (q (q (w 0x129425083c50982 0x7c0128c6f1a4e 0x274001802b005a 0x124c07c811b00da) (w 0x7e04180bb01b6 0xf3a012c7410e21 0xd8c211805d1f56 0x1de04184830116)) (q (w 0x218a00fc571003d 0x21dc2be408b94ce 0x2c604183ce813b 0x2b5205bc0830a1d) (w 0x20c4ac40bb8106 0x49e0418528817b 0x32008c0830021 0x20c003400d8106))) (q (q (w 0x54e0418bca800f 0x2e120b8c0830ab1 0x20c60e41b18106 0xd8e0418cfc860f) (w 0x39221cac0831c39 0x20c70343cf8106 0x108e0418e6e881f 0x391a215c0831a71)) (q (w 0x20c22c446d8106 0x1216041888288b3 0x1aa250c0830a29 0x20c62f406b8106) (w 0x13060418632897f 0xfaa1b2c08306c9 0x20c33843eb8106 0x143e041871689d3)))) (q (q (q (w 0x120a28ac0831745 0x20c66544838106 0x15660418a988a53 0xb8a053c083014d) (w 0x20c12142e38106 0x46604181188487 0x9a2113c083044d 0x20c1e542698106)) (q (w 0x49604181248797 0x66a1ebc08307ad 0x20c1f8419b8106 0x16ae04186ec87e3) (w 0x121a206c0830819 0x20c3a544878106 0x16b64af8a088107 0x1f0c3df86a7154e))) (q (q (w 0x36fc3a345c58d06 0xe8a2eec1a50ad6 0x18ce0db85f3832e 0x1f541968bbf0fb5) (w 0x65c2f98e2919ee 0x1f2c3de87c31c42 0x18ac38a8d068be7 0x19c60cb8e29054e)) (q (w 0x31ec4a787811365 0x185c3e98e7d0702 0x33dc19687d51cf2 0x38a43e180b30c66) (w 0x1ef42f98671032e 0x2d605a8972832f 0xcb644b81091cfd 0x2c321f5c3eb0fad)))))) (q (q (q (q (q (w 0xeb46c445f38a7a 0xeb45714633875e 0x18cc3e04671875e 0x1a7e25380b08c67) (w 0x22b2353c619114d 0x15c419646ed8c36 0x22b2196c8930f82 0x14a46f046a78d4e)) (q (w 0x17ec2ec8d3103a6 0x74e20e86230472 0xcb6456861b0659 0xe3a2ecc55f0a8d) (w 0x7c1854711929e 0x20f444982cb052a 0x22e238ac6ed065a 0x107c44f871515c6))) (q (q (w 0x226c1d783ad0dda 0x19c41b3889e875b 0x19c645c889b115a 0x1946d583790f35) (w 0x1f0444b82dd09f2 0x224c20f8571113e 0x22d444d832d107a 0x1a3c3768671075a)) (q (w 0x216a032c32d107a 0x19644d80650c66 0x20841b284651a5d 0x184419c85e91466) (w 0x1dca1d6c1fb083a 0x227c1d5800115b6 0x3e721d5c26b0f82 0xeac44b45e9976a)))) (q (q (q (w 0xeae31488930ae2 0x1941d783b11641 0x2074196883d1cda 0x1962b786a70756) (w 0x19603286ed1125 0xbc407180af05a1 0x151c1e2817085a3 0x107422785f705a2)) (q (w 0x11e40ff85330436 0xb442fb4171800a 0x10740b885630ada 0x7fc00285330436) (w 0x192c172417188f2 0xb4620e85c10bee 0x140c3ab80850711 0xa427482d10016))) (q (q (w 0x1074100844f0ade 0x5c423c85330436 0x195406a817685a3 0x72422888a5059a) (w 0xed42148bf90be2 0x113c0478c0d1922 0x355c693884281ab 0x5dc0d38de685cb)) (q (w 0x1754340417582ea 0x101c0ba8535097e 0x174034829305ca 0x2c52983d51466) (w 0xa405480d5001e 0x86c20e844f0ade 0x7ec01b81710a66 0x71a02ec47905a2))))) (q (q (q (q (w 0x3561e0850b059a 0x38c121860b024d 0x2c45d2825903ee 0x139a071c41d0886) (w 0x170401481271652 0x2c2fb84a501c6 0x100c1ef84290a8e 0x9a430780b107b6)) (q (w 0x1741d9841d0886 0x142c32586aa81c7 0x161a0b8c41d01c6 0x178401781c7084e) (w 0x107430a81db1bc2 0x183c12c844f0766 0x38c1e2805d0886 0x36020bac171083a))) (q (q (w 0x1854734828103b6 0x2c166842908ca 0x110c307825902ea 0x38c28583c500ba) (w 0x38e0148171083a 0x5c6197839910b1 0x2c20bac4db09a1 0x5de1d983db0842)) (q (w 0x49c2b6868d0b0d 0x17420e8175080e 0xb458541758052 0x2bc0b08005005e) (w 0xd942a384d107d2 0x10743618b290ada 0x762017c17500ba 0x134427583e70946)))) (q (q (q (w 0xf0c01781270f22 0xecc20e8177022e 0x1514034802900ba 0x15bc08b406981c6) (w 0x1a620e80690792 0x17c401483c90ac9 0x1342057c0e300d2 0x1740178127089e)) (q (w 0x1592017c0af0052 0x1a42f880290786 0x15bc017405d81c6 0xdc46d0402f80ba) (w 0x1a62eb868480bb 0x3ce2057c44f0ae5 0x5244a78161076e 0x38e2c582cb0296))) (q (q (w 0x2bb208bc27b10dd 0xc2418783990282 0x72c11c827f050e 0x49e0fd89f304d6) (w 0x7220a0c6770161 0x58611e8233079e 0x8120bac57d120d 0x13020bbc95b11b2)) (q (w 0x8e446c8d3518ce 0x29a41c1859c838f 0x3dec30c88ed0742 0xcac0cc874d028e) (w 0x106c1178362847b 0x90e308841d010a 0x14a149c1db1055 0x105c03d88ed0c22))))))))) (q (q (q (q (q (q (q (q (w 0x1f22168c8f10c32 0xb9643f877b030e 0x1a542c885db097d 0x672178c0a90a4a) (w 0xaac6c380531732 0x1efa196c17b074e 0x2843b88745030a 0x15bc31480348143)) (q (w 0xcb4040832d00a6 0x1f0c7fe8774830b 0x29fc3128eca865f 0xd44b48ab702be) (w 0x113c040856f0142 0x26aa01ac185065a 0x5b43088c170a32 0x176c20880c907de))) (q (q (w 0x156c25f8969008a 0x164454d80a1065e 0x113c03a856f0152 0x1a4c25381dd02f6) (w 0xcb40c280350102 0xea40f28098806b 0x403082831aba 0x3240c58014808b)) (q (w 0x5ac004800f10f2 0x1d42c882f105fe 0x2ef409b80cf008a 0x129c110821f0272) (w 0x1a4c7e584b10d2a 0x5ec0ed81dd089e 0x4c39f4015806a 0x2440638483008b)))) (q (q (q (w 0x2bc52a82a50082 0x46c3800102f6 0xd400a851f0a4a 0x2bbc230401582f6) (w 0x39b403684ef0652 0x305c0af844707a2 0x87c34a86911df2 0x11147014035889e)) (q (w 0x24424183ed02a6 0x3be2030c5270a3e 0x2bc0008035100a 0x7748048a4e806b) (w 0x32ec432409983b6 0x1f2c3a889071202 0x31e38d80a19102 0xfb422485f50132))) (q (q (w 0x149c0a980610842 0x7bc0f8866509de 0x236434a85a10432 0x541688d9f0506) (w 0x401a8611015e 0x1f5c388816880c3 0x76c0ee803d1aaa 0x3dac3698a428133)) (q (w 0x2640508329110e 0x5d204cc61105a2 0x17fc27786570d4a 0x27244e584b11aca) (w 0x6941a4838d142a 0x77404c83a70742 0xd4308801503b6 0x113c1d48093012a))))) (q (q (q (q (w 0x4057806108ce 0x1bdc246870480c3 0x1ac435783490362 0x272433582250bde) (w 0x147c293821d04fe 0x1794244864f09de 0x1844227801500c2 0xd02030c001006a)) (q (w 0x24c22381690e22 0x236411c8381012a 0x1a4427780c7007a 0xa9410f86670d2a) (w 0xd430880610546 0x76c0ee8001015e 0x152201ac01505a2 0x156c1dc88af0956))) (q (q (w 0x2a40d3859105e2 0x149434a821f0ba2 0xd401480750ade 0xc3c188403583b6) (w 0x27e42e3406181f2 0x3b2204cc5d703ee 0x15bc064c755005e 0x255c1348d6a819f)) (q (w 0x33c6de81db0c2a 0x35aa0b5c44f006a 0xa520b5c16b1652 0x1c1429584bb0226) (w 0xe0c27785db0692 0x168400e82991ade 0xb440b585e50912 0xd40678037002a)))) (q (q (q (w 0x17bc13f4113889e 0xa6410580530d5e 0x122432685fb0c9e 0x3daa0b5c44f006e) (w 0x5b613f82251656 0x17e20bac71b10c9 0x2cac1128a7108ce 0x368c6de861502ea)) (q (w 0x2bc0b6821b0962 0x7741c68af90dee 0xa8c00a82d103b6 0x14c3088e290692) (w 0x44c01a80cf02d6 0x9d4057416b889e 0x38a40b588d906da 0xd408980531b0e))) (q (q (w 0x368c2be4113819e 0x283c76280911b3e 0x5457c80af142a 0x44c2278035019e) (w 0x5b60898a0e82d7 0x361c714836d036d 0xd4067816b02da 0x11346d1871a82d7)) (q (w 0xcea0b6cec50546 0x1c6c0768b5b08fa 0x1b40b680531422 0x2be452740ed806e) (w 0x113c0b580ed0556 0x5416881db03ba 0x3b608980cf006a 0x5ae6de820b15b1)))))) (q (q (q (q (q (w 0x3b40b6c5e50912 0x33c01a844f0226 0xd4067816c81db 0x157c3354113889e) (w 0x9fc2bb416d889e 0x5b455785ef0c9e 0x36f408982690cce 0x8742278035019e)) (q (w 0x1682089c5e50912 0x1794089852b0816 0x44e0678035089e 0x24d20bac44f0bb1) (w 0x13bc3b541858c2e 0xb4400a89be8317 0x7960af8288836f 0x129c29584011202))) (q (q (w 0xc5c7b785d70d22 0x62c0db877d1102 0xd4067811301da 0x6de22782d1002a) (w 0x14ac20081e51269 0x113c2eb8691094e 0x6dc448878d062e 0x33c08980ed0316)) (q (w 0x290c1688015006a 0x290a0c5c113036e 0x3642ac41b78226 0x7dc5c3804f0612) (w 0x44c45d81b70132 0x113c01a80cf1b7a 0x2bec0de40998316 0x7960298033036f)))) (q (q (q (w 0xb3408a830f03de 0x44c07680150596 0xd4168809909de 0x33c057804f089e) (w 0x280c75741f18316 0xcc0db83430692 0x1a4402980d70cae 0x86c0f781df0ab2)) (q (w 0x13c0f883090616 0x3b400a82d1015e 0x62c04c84ef0226 0x113c01a80cf1b7a) (w 0x228403188ba8133 0x20246fd418b8eea 0x7945ad828f037a 0x14c61680530066))) (q (q (w 0x163c6af818b1c1e 0x2ca434a84b1043e 0x5416881db089e 0x44c07680cf006a) (w 0x1844497418b8132 0x14c30c8617124e 0x24d418b889112ca 0x6de3c6889110ae)) (q (w 0x186447f861111f9 0x9840dec0530c2e 0x1dc20efc1b715f6 0x1b46fd84fb1f26) (w 0xc5c4b281bc83cb 0x7943be88471102 0x6f622781b703be 0x24044458f9310dd))))) (q (q (q (q (w 0x1a4c32b81b7037a 0x249c311892e836f 0x259402986190c2e 0x215c4488317126a) (w 0x2640c581b70f1a 0xd406780ed0226 0x1b20dec2d1002a 0x14a031c44f00c6)) (q (w 0x186430e87830c46 0x2d1c22b41df8f0e 0x1e1c2be8a0315e6 0x18c3bf87670ee2) (w 0x1b43498657040e 0x62c032853d089e 0x5401a80ed0132 0x397a031c2d1037a))) (q (q (w 0x3b140ed82390962 0xc5c480896500a6 0x18c3be88471102 0x44c04c818b036e) (w 0x5401a80cf01da 0x3ea4448401585a2 0xc6449a890707fe 0x13e43b58afb1122)) (q (w 0xd600a844f00da 0x21443ad81a114ad 0x2c7a031c9331116 0x266032853b0a72) (w 0xd9446c8467066d 0x113c1048d5503a2 0x13c4330807e81db 0x14f42bf8afb07ee)))) (q (q (q (w 0xc1c306407f80ca 0x25f4113859b0816 0x1ad427085a10bca 0x101432441138912) (w 0x179443b418b8336 0x8bc13182588337 0xdd41b241a18486 0x6de227865f06e2)) (q (w 0x11d428985a70965 0x35f41fb8b5b0c02 0x67c2be857f1be6 0x15d401b844f0f4e) (w 0x236a0cfc0650a7a 0x294c2bc41bd87a6 0x86c2a741d19aa6 0x74402941e58d2a))) (q (q (w 0x139422a86291ed2 0x86e4aa893283e3 0x3422110ceb11115 0xd142bc8c6706ea) (w 0x8e41f186970ce6 0x184a113c27b0ae2 0x222a121c3750466 0x3d643514259854e)) (q (w 0x10f42d24261926a 0x201c130815905ce 0x24d4510820d1eb2 0x9441c88f470f5a) (w 0x150c1c88f4704c2 0x23c43d685e3126a 0x9465bf83a6841b 0x55e25c862902ad))))))) (q (q (q (q (q (q (w 0xf2a130c5891265 0x9a60d28acd1b0e 0x1d34005811116ad 0x2d5a088c86f0faa) (w 0x21bc1a887d50e9a 0x70213ac0371116 0x17ac190831d0492 0xe5c6c4878700aa)) (q (w 0x126c13a810b1656 0x33c487811111be 0x21bc3ea835104e2 0x44647880371116) (w 0x5241648157083d 0x5247d941118222 0x9d60058013000a 0x444144c0291269))) (q (q (w 0x164445e84be8223 0xa3c3838486851f 0x1e1c074810b00ea 0x4440bd8231030e) (w 0x1f5400980371116 0x214437587d48223 0x23c4067849b0222 0x1f9c1298932851f)) (q (w 0x2fe45b4859309ca 0xf1c1478591097e 0x107c03a856f11be 0x33c478800b0ada) (w 0x4c0148935034e 0xa662b688de84a7 0x2da449987e709c9 0x24d425f8bf90cb2)))) (q (q (q (w 0x1d401483c70b22 0x4c147856f1196 0x44442880cf0016 0xa3e14c82530f0e) (w 0x1722152ca6710dd 0x3be40f483d1087e 0xb4675484d71c2e 0xa9438f80530026)) (q (w 0x6ac3ad83170936 0xa3c0bd81ad1116 0x33c08888510552 0x94c3c388f10faa) (w 0xa22088c56d11be 0x3d8c3d688f11c22 0x33c14c87d50222 0x42c166830a8223))) (q (q (w 0x16142de85a08357 0x2d6c6d542538c9e 0x23c43d6844f1202 0xa260d581110faa) (w 0x2b6c34583f50131 0x243c49983251446 0x63c46f8afb0afa 0x36c129830c851f)) (q (w 0x21bc631828f052a 0x2d6c57d893504ea 0x6ac3c38289089e 0xdc166888b031e) (w 0x44448087d511e2 0xacc249829481b7 0x13bc4378331010e 0xb4c2f28b670692))))) (q (q (q (q (w 0x259c29e89350912 0x1fa129c8f10a6e 0x1c843958607039e 0x10bc25986f30bce) (w 0x13c42f2893515ba 0x15f42bf84ef09ee 0x2404478890f04a6 0x1fe032868311be)) (q (w 0x4e42aa80410e75 0xb1c19f82f88083 0x1c9a09cc3cb0e76 0x1cc24081390556) (w 0x14c5dc804102a6 0x1eb436480e904d2 0x60c44587870eb6 0x5ec0c78189031a))) (q (q (w 0x444480801300fe 0x1063ea80db10a2 0x1ce0ee81a504a1 0x14dc49a83831b39) (w 0x1d6c0c6857d15f6 0x2a3209ccdab0f5a 0x35c7d18133184e 0xbe420283e11d82)) (q (w 0x1cc1e5873b058e 0x69407480130272 0x1047b98dab0f5a 0x1f5447881111202) (w 0xe7c06b8f3480e7 0x76c364837f146a 0x694074800500e6 0x1047b98dab0f5a)))) (q (q (q (w 0x1f5447881111202 0x2bec170809880e7 0x2d041f986890afa 0x63c09ccaef0b02) (w 0x2144487888b123a 0xc6c09c418d9266 0x63403987870312 0x237c02089331ee6)) (q (w 0x24043ea88f1121e 0x10606d88510222 0x2bec17083f90131 0xc04344868b0afa) (w 0xe0c11040738b02 0x14dc49a82d30692 0x36ac3d6857d15f6 0x113c02040998312))) (q (q (w 0x36e0328b9e8083 0xeea0e7c0650ddd 0x194379422180ca 0x9a603289ac84a3) (w 0x1ae213ac0650de9 0x194259428980ca 0xa560328c1a851f 0x2dc214cc0651051)) (q (w 0x19408042a980ca 0xaae03284b68203 0x11ea170c0650969 0x2e0c445406580ca) (w 0xde41b787ad12ce 0xb9c56082d285cf 0x14c2173cafb126a 0x19a2178c69712ce)))))) (q (q (q (q (q (w 0x3d8c10640e381c6 0x3e6c445420d8faa 0x357a186c901060f 0xaec6af431d8656) (w 0x82622782088577 0x1e9a019c0370065 0x9cc24c432d806e 0x60e0c1829084e7)) (q (w 0x173a121c1e10485 0x259c2be4291880a 0x108a197c56f1202 0xcbc34b85e906ea) (w 0xb7413d88af141e 0x11f43a1432f8ae2 0x275c0848c70866f 0xd8e30b87aa8677))) (q (q (w 0x31ba1b7c835005d 0x3862aa850d01c2 0x3c9c2b78aa51069 0x2b14736830b01f2) (w 0x239424288f7057e 0x24c4f184e4857f 0x24ba1c4c23b1042 0x18fc1804185830a)) (q (w 0x5021c6c3190d12 0x5060a986930fce 0x72a1d5c361091d 0xebe127856f1772) (w 0x257c07c8e4f0f0d 0x3240298933169e 0x357c2b78bb90c36 0xec6127841f0ada)))) (q (q (q (w 0xd442888bf705c9 0xec447b886311e2 0x93c0148009006e 0x69c09b424f875e) (w 0x257c36a87b70152 0x4342928ae5061e 0x1401b8bf71e16 0x15bc7fc40a9849e)) (q (w 0xebe4ae8b4f05cb 0x20d44f083ab10c5 0x127c277858305de 0x276c6c8852d15ca) (w 0x34bc0418225005e 0x171c20482850cb6 0xa40028003006e 0x93c6eb856d1abe))) (q (q (w 0xebc015802d01f2 0x2b41b08170805b 0x160c15982ef13c2 0x3644296849f15ca) (w 0xa4002803713b6 0x16054824f0a96 0x140038651019d 0x34bc6ae8225050e)) (q (w 0xac6eb8003050a 0xe1d7802d05ca 0x45a002c6290395 0x2e64029841f0c36) (w 0xe001802b8656 0x4dc07480390e45 0x1cea016c1a30266 0x40407786bd040e))))) (q (q (q (q (w 0xb4005804d13c2 0x3e4403890f0346 0x1f5442880fb0f0e 0xd2c1a681c0805b) (w 0x20e15a8a25066a 0x2a60f9823b04fd 0x39b4428874d0105 0x178c487886f05ae)) (q (w 0x222c135804d0016 0x19ec3ea820703ba 0x20e0f980a9043e 0x256c13d805f0d39) (w 0x2a410f867b0106 0x20e11d800b03e6 0xacc3c3812b0435 0x7a42de8341153e))) (q (q (w 0xa1c384869b1c36 0x1f540b9820d12b6 0x19c02f860514a6 0x21440e9869d0296) (w 0x8ec00588af04f6 0xac2005c0831116 0x17e11d87090112 0x19e18b80fb0549)) (q (w 0x2263a68a2510dd 0x2a61aa824b0d45 0x83c29d8539104d 0xba41cd857d049a) (w 0x47c2c0839707f6 0x14243ea81890242 0x672056c0371116 0x15d40bd808118fa)))) (q (q (q (w 0x3ee0c48d11023a 0x1702080ccef0fdd 0x186c183411d883a 0x63c44841219d36) (w 0x8e4100412b8fb6 0x52e33281c8826f 0x7a418281090f85 0x17220b8c1c9056a)) (q (w 0x42418241c18766 0x7340b881c08397 0x1f8c3f0814b0392 0x3034122414b85f6) (w 0x357c2b8810082e3 0xce40b8414b8296 0xecc0e6814b107e 0x1cba0a5c1c9076a))) (q (q (w 0xce40a582331ebe 0x5c60e681c90766 0xe540a68a1f1c65 0x17240fb81e70296) (w 0x7341d983390482 0xbe20e0c1710392 0x2f45eb867502c6 0x7041b88343176e)) (q (w 0x17240fb839503ce 0x73419c81710482 0xefc1da83b3077a 0x22ba05ec14b0392) (w 0x73409b872f0c2e 0x2f40a581c90766 0x186c13040bd9f2e 0x3304428406f80de)))))))) (q (q (q (q (q (q (w 0xad404d8840826f 0x15b42b880af0566 0x34fc00980bc82c7 0x15841f8409b8136) (w 0x21ea0b8c3851676 0x7061a8814700fa 0x7040e4cf791419 0x23241a483a10fae)) (q (w 0x133c5568bb900a6 0x15c45848d790ae2 0x1eb4145874c8383 0x186c0c1807d126a) (w 0x8bc5b78d3283cf 0x209434a85d715be 0x133c0f388d1162e 0x14c46481c11af2))) (q (q (w 0x7062b88b091772 0x4c01e814b1921 0x7041dc8009001e 0x15c44648bb900a6) (w 0x1d32007c5711d92 0x60c03e87ad07d6 0x186c0b141c18c36 0x8ec7078335026e)) (q (w 0x329c0f9828d044a 0x3b242b680af0bae 0x133c0e481471192 0x58e6bc85711612) (w 0x22544c681710f3d 0x5c44b341e78ae2 0x79c30d88af126a 0x15c4584853f0a7a)))) (q (q (q (w 0x329c11c816282e3 0x3b24464817105e6 0x26320b1c00f0ae2 0x79e584853d106e) (w 0x14fc0f38be10cb9 0x14c0b188c91612 0x15c400785371772 0x58e10f84de801f)) (q (w 0x5c40f38ca105e5 0x2ee402981630a6e 0x307a0b8c5711d92 0x7de5dc80530542) (w 0xbcc4648da91c85 0x14c0b1817103ee 0x3c2b88ec91772 0x202441288d08403))) (q (q (w 0x11cc27782a710f6 0x51c03e857f0afa 0x81e5dc8053050e 0xbcc10382010391) (w 0x14c0b1817103ee 0x133c7648bb91612 0x3c6bc856d0ae2 0x95c12f8344801f)) (q (w 0x15c40078bcc82c7 0x15b436b400f8ada 0x36fc4a3873082e3 0x186c03e89670eb6) (w 0x21ec381839a83ef 0x182405b802c8403 0xc045368787069a 0x79c1c280670112))))) (q (q (q (q (w 0x4dc12c891d0a6e 0x186c03e896710a2 0xcac05782a70402 0x2c240a388c9050e) (w 0x7740c082db03c2 0x3c0b88ec90b62 0xb62b8856d1af2 0x1e7a033c1f71611)) (q (w 0x29943bb8dbf166e 0x19c4678841056a 0x2bc01680f109fa 0x51c0b8800f0ada) (w 0xb66bc85711612 0x19e151829f05e5 0x19c100861b1241 0x15c4143800f005a))) (q (q (w 0x19e0fd8eea805b 0x78465e86cb17c9 0x19440fd8ebd00ce 0x3b24464802d006e) (w 0x3c2b68571015e 0xad4532402d8656 0x2544196884100cf 0x18a43748777119e)) (q (w 0xa1c01680530002 0x35e42b68571015e 0x3b84764402d801e 0x2262b8802d09da) (w 0x340205bc1471611 0x1e1c0f389670706 0x3a4419a41379116 0x19c09b81f792aa)))) (q (q (q (w 0x2c2403e861b056a 0x35e401684ed016e 0x5c42b8856d015e 0x22430d88511266) (w 0x7dc43d4067801e 0x66442082b5119e 0x22405b80671082 0x15c4057802d09da)) (q (w 0xb60078d790ada 0x15b405781d11191 0x133c17d802d141a 0x3bec43d40678ae2) (w 0x10fc3eb8349081e 0x233c2b680af00ce 0xb45068571001e 0x18ec6534067899e))) (q (q (w 0x283403380899d92 0x19e2b884cf005a 0x8ac11b83950135 0x354a04dc94d03f6) (w 0x2de7b484e51dfe 0x22403388410136 0x28342b68571015e 0x15c427684cf005a)) (q (w 0x18a40e0805280cf 0x21fc5b288f6826f 0x1a6c50a81370f46 0x2fc1f581d1081e) (w 0x18a402980890fae 0x3c6bc809b0972 0x18a4029808902e2 0x15c42b680af00ce)))))) (q (q (q (q (q (w 0x15b42b880af016e 0x724033862900a6 0x198a033c02d099e 0x71c63d8227118e) (w 0x1e6446487ad02ae 0xb40e4856d015e 0x60c30d84cf0ae2 0x1f409d862900a6)) (q (w 0x14c08b81711af2 0x1f6016861b0c52 0x23245dc812700a5 0x15c401681c91d92) (w 0xa9c60f4089899e 0x5c40338bb900a6 0x19c14382010ae2 0x15c403e8089001e))) (q (q (w 0x19e2007c5711612 0x259c08b823906f2 0x18a402988c903ce 0x7242b680af0c36) (w 0x133c2b88171005a 0x19e2033c00f0a6e 0x3b244648239024e 0x1e7c1bc8bb900a6)) (q (w 0x2c2429f8067131a 0xb40e4800f0a6e 0x15c405784cf02e2 0x8d421b400f8ada) (w 0x19e1eb8282805b 0x1fda016c02d00d1 0xa7c674406983ca 0x234003407d8542)))) (q (q (q (w 0x33a47d8815b12d2 0x226000817b15ee 0x1f4657825b0bb9 0x5ec1d3407d854e) (w 0x40bd8d8700fa 0x15c40b8812100fb 0x3da04dc00f0ada 0x26c0b885710312)) (q (w 0x3ec3b240b7801e 0x3c0b8809b016e 0xb1c19f8418801f 0x1ecc0fa87ac8137) (w 0x2fe04889c6816f 0x36003800d0049 0xc32012c12b120d 0x44408041218c36))) (q (q (w 0x185c18641018c36 0x12a09bcff30257 0x3fca025c1dd0156 0x325410940ab8aea) (w 0x2ac0bd837b06fe 0xe7c1538a0e82af 0xd1c055815702f6 0x18c410a40ab8e16)) (q (w 0x1acc49686570532 0x9441c1871d05a6 0x12b429b88770a76 0xfcc269857d15f6) (w 0x36ac3d5858115de 0x237408480ab1216 0x1f4c01b884f001e 0x3044599415791de))))) (q (q (q (q (w 0x195c494892f02b7 0x24b4349819b0bca 0x16c40ab84ef09f2 0x23bc00788dd0156) (w 0x2c0c3d541579df2 0x6443b8531027e 0x23bc0ab849b0fa6 0x1eaa0b8c00f11ba)) (q (w 0x2c3443b853f160a 0x55c24d817110da 0x1f4c00788dd11de 0x1d6423e892882af) (w 0x14fc3d583830c56 0x2bec2be8581125e 0x37ca055c8ef0156 0x55c2ba80ab05da))) (q (q (w 0x5c61e887ea8157 0x60e3ed8f5d11c9 0x357c44c8ebb0d25 0x2d6a0c4c00f00da) (w 0x2fc6f9419b8c3a 0x1cd430e861700a6 0x1df4007847d08de 0x7262bf877c8383)) (q (w 0x1df429b855d0afd 0x264c09841e78382 0x185c6c941f582f6 0x72429f876317c2) (w 0x7043bc877d0ef6 0x16fc0f381f5001e 0x3c5ad800f0efa 0x3c54b877883cf)))) (q (w 0x14c63d8df283eb 0x4ec5ad861d0c2e 0x126c0fa8dfb0a62 0x1df400787790ef6) (w 0x1f78eda 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033811097),(1,15100993671),(2,127005874577472),(3,98967590600839),(5,71032915162915462364356720),(6,67706487500997273905659937),(7,215),(8,98967590600851),(10,16711491698),(12,139102583791803),(13,9335110950026084720754),(14,76473745668175471400419480),(15,14161666199),(16,9150517408498885935224),(17,69521204585161304847884436),(18,1135030264285593633),(20,2072801),(21,15101026487),(22,9187518980838674210931),(23,129208120254578),(24,1008920128266493985),(25,123157583757359),(26,41875225602400055416567872919245119520),(27,1581239),(29,8634008573885799587975),(30,129205704024239),(31,626472924513706957667174776946),(32,80821755969562),(33,8670811983985437507616),(34,123158390112289),(35,102265050619931),(37,3894670830789518825024209370054790),(39,136903090692231),(40,19109802622433807865576990167013924910),(41,1425454),(43,37222846517228018069547797502592417930),(44,66497856892333821424468114),(45,1058472916428152946),(46,842272646657949843),(47,4766866442668984120385261169492107),(48,117658885488663),(49,74960485185565617835221040),(50,14315123814493904920648),(51,810744151335379086),(52,1139547609419407529),(53,842272097640358027),(54,14362787926),(55,1135043459364593779),(57,20106885878558996534003890483062112278),(58,1843409),(59,524949145873950733104911097995),(61,1917018),(62,1008912429671522337),(63,5050874653128603497390883985416218),(64,123158188458017),(65,71032915162908864891936880),(66,1121525515335147634),(67,396364601467789343),(68,554655172680708862907230461985),(69,6862706758858882605078),(70,435807790716356108556700885127),(71,1017931176080760946),(75,1062978718568669323),(76,5050602275491725029701407408906265),(77,1121511768084078706),(78,9298212913743045263392),(79,34759975013200256770981910),(80,9298167925031744700512),(81,1008889883777048600),(82,932341341542989959),(83,842273747377684630),(84,563000534915981338),(85,1053948427421696097),(86,453122628517000094851946192918),(87,15034073202),(88,116561924391106),(89,873804443132747949),(90,8264983614363827183646),(91,1135043456009134108),(92,16644685944),(93,69822624230189585816412306),(94,94018043199622),(95,1058459723631009937),(96,8486434621845811880075),(97,544988887064903712),(99,623989486730117550789045714976),(100,15101182066),(101,842266599142613106),(102,69521499588938100039286937),(103,1843314),(106,68312167945452498931728498),(109,307039356319764441765379637276),(110,12886179873),(112,1121513967241830514),(113,842273747042017394),(114,105563586183232),(117,9298217473974568583338),(118,1058470169796796530),(120,105565264421008),(122,4612203968122623287322),(123,13825671192),(125,6509830169),(128,1013423175118143567),(130,14362001441),(135,1425521),(136,15100698736),(137,76473745605119577716793458),(139,100617058910266),(140,626464158805286995980201558130),(142,71032915243979706371031154),(144,123158187860001),(145,62569069307998209798430854),(146,1040455221061714088),(147,8671010148974031396896),(148,932340790511943814),(149,123158188089377),(150,1121515062189244466),(151,15436726362),(152,1008911879848075288),(155,128657894408225),(156,164715609117155299606560010449384571666463),(158,106113073422369),(160,9187518992384485925017),(161,4612231007314721300512),(165,8523233525602546958470),(167,12483526811),(168,8670879544584770527347),(169,1121515617918664857),(171,1053948425945301089),(173,37783212016542352707117088),(174,977344347165614102),(175,1121523314097250473),(176,71031550081333810429223058),(177,102816216883354),(178,9335174026259726737522),(179,1843286),(180,581890458266250536891381235826),(181,626472924513738503208014889112),(182,1139547610090774642),(184,896282852139130905),(185,85769423691809),(186,134155586969714),(187,71032878246906568029356166),(191,12214255649),(192,136352529449062),(193,9298167937124359176307),(194,16913350780),(196,136903694655574),(197,9150643533480057020530),(198,41209962542620925998984425444177797151),(200,292766415130435609),(201,824254950485975175),(202,121510330515570),(203,9187487461138504302622),(204,7121235909212182601754),(205,1008923974476439599),(206,123155504037921),(207,579425760603833660335813566555),(208,75264303281170634736246898),(213,100615582802034),(216,1139532215182966941),(218,9150125555743046950934),(219,58639802157844183668277362),(221,4543735174600477716932271952494728),(222,8486511197880870289497),(223,963870381855465495),(224,67706229156478009029042200),(226,11327975890573912577096280152738643719470711111714),(227,1058448728514576526),(228,8264825942748143288344),(229,391843407506751519),(230,124804368777350),(231,1787984033285242952),(232,71032730758525120522084467),(233,8671010148973964288114),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(239,9298217461876584759320),(241,8265006116423945207841),(242,1121515067021910185),(243,8264920551328620159000),(245,8264983604474263158880),(246,842269349196906635),(248,1035930730847166543),(250,45943461307944998141354008),(251,4543725271684478603092366379917336),(257,9298280512273448853643),(258,1035927981128999046),(260,124257364779122),(261,9187577550176570228888),(262,9298217444831469772832),(264,75263601782414499417382967),(265,1053941280395296874),(267,5131734383439180753751129289121818),(270,16376160370),(272,1805998431794724936),(273,8486322025807343861928),(276,626432419853415606709733548058),(278,932341891634405515),(280,105562780860449),(286,75262753506919878308061215),(287,837765199746654346),(289,8670811987840976789619),(292,292766964148166688),(296,1824012830304206920),(297,5050602275491725038708056907833370),(298,1040445325121503367),(302,128650511654945),(306,1008912431014191137),(308,1747451636638908488),(310,2398346977998631338010),(311,1058472369826644083),(312,37782289463144991374442527),(313,123155772538913),(314,1837523629186318408),(315,614064202836095017817093685273),(316,76169927531985274314948639),(317,102816619552880),(318,5756032731472638705696),(324,1751918947952836614),(327,2535598340524258100406781188079688),(328,1139528366019747954),(329,8671005642625155195053),(330,36272091640008665385730100),(331,554655171647520025552626311193),(332,307045703955143722258691358792),(333,15436283928),(334,1139531664017686696),(338,6862706770953510510614),(340,33853944816845430664527916),(341,2515318406800869481699318296150048),(342,1058459724570550445),(343,64684246648835862510108759),(347,8117288054694178029595),(348,11289920813158069854226),(349,963856642323038294),(351,5111697113771848472098951985594483),(352,100617462112370),(354,102816485367922),(355,99517816004722),(357,102816619585650),(358,100617327632498),(359,9335061411529963667552),(360,2163426844547122407025442151810012536853749782),(362,9187451429043353919642),(364,14362001455),(366,963884132261617799),(367,69517846773262505013010464),(368,136128234695661931065241579828655627149338),(369,9335173996571838972018),(371,616550661052548466110146215968),(373,1139539361538678898),(376,463036425512474157937639178266),(379,1013408883748962383),(382,8486524694388450672815),(383,1843230),(387,105560633253921),(392,117659959230487),(398,14362001467),(404,933918),(406,127008626892864),(407,571990866960917268833256538144),(411,6862837375895211745338),(412,1040455772025577647),(413,128655074975767),(414,14362239077),(415,136905640812658),(427,8523238035801190350995),(428,116004383023126),(429,1008909132479422560),(432,1135012671697158205),(433,128653330358300),(434,963869287847886962),(435,1843313),(439,71032915311481467670552598),(448,1135036313881764015),(451,9150548914451132604504),(452,8670902060383414083699),(453,563012082002788401),(454,36574249190841887035416598),(462,127006882013353),(468,1008923974544007311),(470,5050901892951092285847840415408242),(486,98967590600794),(490,8338892192254436458610),(491,810745251450986638),(492,12027736546106405347334),(494,138548935000146),(497,8671010148973494280327),(510,100617059377302),(511,9298276029016866521177),(514,139104664068210),(515,134155586912370),(516,1843374),(518,8154420253963618295958),(522,9187537022175688433839),(523,737327),(524,134154512908402),(525,8670987641970541060266),(526,129208120270962),(527,1843278),(529,1040434330542112918),(530,1135041810500321395),(533,6899906541266771706006),(537,7158178972145177116786),(541,846779546028318867),(543,15705333875),(544,64684246486706275924533303),(547,134705409581170),(549,1103450635766685788),(552,129207784546445),(553,119311374639259),(556,842272097908883612),(557,1121523313359118511),(559,7859245331587097821326),(560,14564114486),(566,842273747176325270),(568,842272646657925267),(571,842273747243294867),(572,1058472919313989746),(575,11678187544),(577,954878033860771985),(578,100617394946216),(580,139104933027954),(581,117112149532786),(583,85765933981738),(584,9003029023752843591794),(592,6936818041063652671602),(596,7121289977152964534296),(599,1884250),(606,8670987631525918793884),(607,1013431425616593053),(608,810744151738220686),(610,1135043461982658740),(611,932345188691918881),(613,76169041543330883279650848),(620,37783138157505163148353567),(622,15704719384),(624,134155587002482),(625,15704997946),(626,15436898419),(629,9298276030114096889970),(630,1687726),(633,55011437963718945912832032),(642,4612203964823819771933),(643,292766415130451997),(647,68009198638803042557984921),(648,69822624243666292723646496),(650,98967926169768),(651,1012665177679264893948108488729),(652,58639839069350577887559794),(653,16644915320),(654,819718360006320198),(656,136355146301553),(657,66800826086393288456257672),(660,98967590600871),(662,1121515066753458342),(665,1058473471284658290),(678,9334894774494520754291),(679,136901748514982),(682,136903694655602),(683,1135009922649309238),(689,136905574072434),(691,1099007517198622834),(692,1121520564580032626),(693,869290946961055897),(700,6899902034917157068915),(701,9335169523209788039283),(710,846779546565165170),(711,102816619479154),(714,1139547610761625714),(715,1139534962686836850),(716,138555109695602),(717,15705358563),(718,1135044010798555251),(719,1098993770350174322),(720,139104932921458),(721,8121000024),(724,128658297323616),(725,810745251450986635),(726,71032915230473305602777241),(727,1121511768487010418),(735,9298122867041077305433),(737,517975535705055254),(738,581901641568028307897025241118),(741,139104060145757),(742,100617461874802),(745,13282160193960348811304),(750,869290945887281182),(751,128108541313192),(752,136355079848104),(754,139104932790386),(761,4612122917624525316127),(765,9335174026812368273522),(769,544983387358937113),(777,6936818044912748806259),(778,138554371571884),(783,124257498996850),(784,1058472919582482546),(791,1139539361203134578),(795,76171514150200526522187891),(796,69520097640894297032425587),(798,1117015863360159837),(801,9297807593624872656977),(802,7084067686645966045206),(808,837770147750289523),(809,1040433780786274419),(810,124255217016946),(813,8633913992245169733770),(815,58639839069354975934070898),(818,107214867447922),(822,932341891634372743),(823,9335174024612338540658),(825,8670811983992417558643),(828,76472675504797274000932979),(830,136904768397426),(831,115461405974642),(835,292766414727798813),(839,102816619348082),(843,842259452384034928),(847,9187582042779671871602),(854,117657945956491),(858,1139547609687761010),(859,76471716269595242729095282),(861,1139531664957284466),(862,14315123789751604543522),(863,1139531664151781490),(864,15089887040847405711394),(866,9002880405514828873842),(868,106114483200145),(869,71031476240308272547283083),(870,842273747377660018),(871,76170960189383026999443482),(872,436896998114123801),(873,37783138157505163483897887),(876,9150449853955188408377),(877,3186995),(878,1139540460714762354),(879,15435685918),(880,76167934882819243250024472),(881,8633778846318163386395),(882,76169041687463665823301664),(883,9150404801458388541468),(884,15436726319),(888,3187015),(891,1884190),(892,1117015858930720855),(893,262473514573395310948597170186),(894,134702725243034),(895,66497856892333821558620298),(896,869290946961080462),(900,129206173704365),(905,569507428439228404984684601398),(908,1062978718568767627),(913,80273610948720),(914,8265105217607187767354),(916,123160135016604),(918,74961665921324616019034144),(919,1053922586415644778),(921,1035951072483262497),(923,8486020243944540659734),(924,1139547609687826589),(925,98967590600816),(926,123157450194977),(932,391858252256043039),(934,102262097829915),(937,139101979648157),(938,1917153),(939,1058459174210732200),(942,76473745578097979885527192),(944,9298023806542314471454),(948,684627416971264024),(964,67706708789826228889010202),(969,1008911882129981473),(974,8265105228602035347534),(983,581901641531112301753147728010),(986,846779545692635279),(988,1135043460572577885),(998,1008901980016009241),(999,36574175444400187866800160),(1000,623992510225384313268684423257),(1006,4243161012903637934105),(1007,4243192539750297198647),(1010,8375339773454902059063),(1011,136904701575369),(1013,544983388365709337),(1014,27203930336646697224339496),(1016,128108541452456),(1017,963869287847886934),(1028,562985691509030944),(1033,9187329797762916778016),(1036,414381199000330269),(1040,1058470171138973835),(1042,139104932790453),(1043,33853022344527157685223464),(1047,8633913992245639692430),(1050,517963990832963606),(1077,126457663143994),(1083,1135035756072149085),(1091,15436611648),(1124,1917134),(1132,1058448728514699406),(1149,1117015865776078881),(1156,1116998272918429726),(1166,1116998272918880313),(1183,106115422855328),(1184,1884334),(1185,1425511),(1190,1040432131049119914),(1191,1022419930287661190),(1193,1058442131310518411),(1199,100617059246215),(1205,1058439924568932382),(1207,1884267),(1213,1062978716488294539),(1215,562985691509096480),(1216,1044962122311065775),(1219,963850593868234838),(1220,707150362641645626),(1221,1134987379708313724),(1226,67706930290402990635401249),(1228,4243142982560062423071),(1229,963870386218524806),(1232,824242854582894678),(1233,1040432131183337622),(1234,9150593984536427307062),(1236,9150593972441799458873),(1242,1687582),(1243,100616656593031),(1251,1058442131310518414),(1252,1058448728581857446),(1253,1062978718233223343),(1259,1916958),(1261,103916131229862),(1263,1884355),(1265,1040432130981970062),(1266,842269349196734606),(1268,62569069307998211073687698),(1271,842269348726947979),(1272,113262583988288),(1273,15503745190),(1282,1917031),(1284,581901641568037319497951158406),(1287,1917102),(1289,128657894260832),(1290,138553498763357),(1292,138554371612844),(1294,4612231017210057261081),(1295,1139513522210095258),(1297,544999332425170969),(1300,8633918497494601515146),(1302,1135043453391888414),(1305,1058470170803470504),(1307,563013731203112989),(1310,138553901154417),(1311,7158160958848662446218),(1312,97311141625888),(1313,16913318012),(1314,1035927976699158551),(1315,1040445325188653191),(1316,8523413684425008275478),(1318,1116998272919207993),(1331,517946396499173398),(1332,869298643206905946),(1333,5030592243527460782342438541246496),(1334,139104060407989),(1335,103915594293390),(1336,96218677321870),(1338,1139539910891774106),(1339,69823804402924402805981206),(1341,128101225529400),(1345,15705161775),(1346,7896071217903967928342),(1351,7084401006900703273116),(1354,126457663193152),(1355,4280162589091381600311),(1363,1116976274834137118),(1366,9187041551993266470944),(1368,55314960956459177848225816),(1372,544988885588344857),(1378,100617461899411),(1383,414381198463688735),(1387,134702725243050),(1389,436896997308620825),(1390,563003285842771994),(1392,1425487),(1395,1116992773347090489),(1400,139101174210705),(1403,123158188490785),(1404,106114214764689),(1405,563003285842886688),(1407,436896997308817433),(1409,106115422724249),(1412,1687642),(1414,414381199000559647),(1417,123708011675801),(1419,119303521927200),(1422,4243215057748501389391),(1425,139102986346675),(1428,136904701575337),(1429,409860555399315487),(1432,824254950418817166),(1433,563003285842821152),(1453,1008923974476628057),(1455,4243188036150669828125),(1456,7158178969948368552070),(1457,544983389170819097),(1460,1135036313882042570),(1470,562999986703556637),(1475,127005875314838),(1477,1103484725190959258),(1484,1843247),(1486,1139544861848338609),(1488,1139539910891774108),(1493,138553498247198),(1497,846779546028187787),(1500,1687599),(1506,16712106073),(1507,1121523315976560841),(1511,1139539913106604205),(1512,139104932921525),(1514,1139544860908806325),(1520,1139539913106366621),(1524,100067437764751),(1529,544988887064821782),(1531,127005875183751),(1535,842270998732841130),(1541,4243161012903638130719),(1547,1121523315976298665),(1558,138553901154351),(1559,136355079921832),(1566,57128644878783260614418486),(1569,1040455771689918624),(1571,1058448728716075162),(1572,56219330774680893146193975),(1574,12214689846),(1580,117269494144196338226946082),(1582,1044962122311000233),(1585,292766414929133593),(1587,102816485294234),(1588,819754099772031030),(1590,508960090112647185),(1591,119311374639250),(1592,15704965174),(1593,12214657078),(1598,106114617442449),(1599,15100985398),(1602,71032915207958055708082318),(1609,15436529718),(1619,1040428282691272873),(1620,103366643761299),(1625,9187523502575880781906),(1626,873796744135131270),(1630,127005875363990),(1631,91812912316438),(1633,138554371711148),(1636,1121530463070519464),(1638,9335151502765642449052),(1644,8744666513181148037259),(1648,292766964282294289),(1652,123158188392481),(1659,98967590600734),(1660,837768498281513018),(1672,1425438),(1675,102816283992218),(1676,123155772473377),(1677,8523413693231168536710),(1681,127008760971335),(1689,1139539913509036205),(1690,842269349196808334),(1694,1008908581582118970),(1697,873798944970449034),(1703,106115422920864),(1706,1058470170803527855),(1711,14362820694),(1714,136905574105255),(1715,4243043903368260165654),(1716,8633913992795529773222),(1726,1008923974476701785),(1727,1117015867252736089),(1729,563003285641371677),(1731,106114617516192),(1732,409872651033993247),(1734,436899197137412125),(1738,139101174358189),(1748,1103511113872875695),(1749,436899197539835933),(1753,1040455771018895529),(1754,562982392370028573),(1756,67706930267882239759450143),(1758,1008925627905581208),(1759,106115020071065),(1765,1139539912234213546),(1768,8670902071379067289734),(1776,1117019716348870822),(1783,1135036313881641130),(1785,8634085150470546735193),(1786,1116991675178483832),(1787,8265105178570498179094),(1789,7896044216647773003834),(1790,85772310077578),(1792,70729835225346106966786186),(1797,7895909108658951888924),(1805,124806650757288),(1807,83572548124705),(1808,106115422871725),(1811,869298093920968871),(1812,106115489980585),(1813,914334090999971996),(1817,138554237280443),(1831,4464630029828476837910),(1836,842270998598623371),(1840,123708011520145),(1841,102816619511955),(1844,1135036313881682090),(1846,127005875388591),(1851,8671010152272834715817),(1853,544988887400505376),(1856,810742502202212376),(1866,1008905284121591904),(1868,963870386016215063),(1869,1008919579114192929),(1872,139101174407328),(1874,4464630029828476887065),(1880,292766964819157017),(1882,7158178974346951868550),(1886,9150625516330956480680),(1888,5111721881337825933207185560600721),(1889,15033229408),(1890,15705309280),(1892,1884366),(1901,963868736749756550),(1904,127005875372207),(1909,837770148085809267),(1910,1040455772629491847),(1911,9150625516330419536014),(1913,914281307998478367),(1915,1058443230822129803),(1916,1917158),(1918,1058442681200550027),(1920,932341891634380939),(1924,4612230989720387510304),(1925,136905574064281),(1927,138554170458236),(1928,1135043453593067613),(1929,74959156637157203684622366),(1930,8523413684433464967315),(1933,128658297241686),(1934,14362984534),(1939,138553901826172),(1940,126455918198952),(1941,8523413689380864647334),(1943,128658296766492),(1944,752167662586880050),(1947,15705358426),(1953,9298167905234562252832),(1957,69823804974949733793915014),(1958,4612231007314452414493),(1959,106115489980589),(1965,806192165813674015),(1967,1425515),(1970,128657893761120),(1972,15705358542),(1973,15436562490),(1975,15436873824),(1977,1117015867252408409),(1978,9150593984536695742522),(1984,64684468167423723425685638),(1987,136354877866097),(1990,37783175050993312379396127),(1991,9298217465724473000070),(1995,126453636219014),(2004,4169401058205087760416),(2006,8634085138372831223839),(2007,1035933474257379361),(2012,128658297061440),(2013,4543794599349140874029354768793736),(2014,581900129672843494267743715462),(2016,76169189261416255499747360),(2019,76170960747829380793434144),(2021,1121515067424448672),(2034,4612194984015327404091),(2039,123158187950113),(2050,67706967116343191293632608),(2052,1022423230030520473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082778 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x382a0fac1f50ef5 0x1d941bc8531027e 0x1df40fa8dfb03ee 0x13bc6bf80690eda) (w 0x3c3bc877b0936 0x14c11c8df283eb 0x184c5ad861d0c2e 0x1d8c54b8dfb06f2)) (q (w 0x1df43bd81f50a7e 0x35fc034876d0ef2 0x79c74084ef001e 0x35fc32b84890cea) (w 0x1a4c3be800f0b7e 0x1a600784ef1afe 0x35fa0f3c2031d69 0x2d6a0fac00f178a))) (q (q (w 0x2e2c0e48e810382 0x2c346fd813b03ea 0x126c298813f0ec6 0x1a43be853d0ef2) (w 0x7063b2877b001e 0x1c64029867300ad 0x2d6c3e886150c3a 0x13341e486570ae6)) (q (w 0x7d45c584250992 0x14c409d813f0ec6 0x14f45868dfb0d32 0x1dec3bc849b00d2) (w 0x76c007877d0eca 0x38a44a040578382 0x70402b859d06da 0x14c46fd813f0ec6)))) (q (q (q (w 0x14f434c8d7f161a 0x1de424d80690efa 0x15e00787650ef6 0x15c0e0c13d0261) (w 0x68402940578efa 0x179c31682a88393 0x2ccc217828f0152 0x1dfc3b28147159e)) (q (w 0x14f43bc84f709e2 0x1a43bd877d1afa 0x1f42054c00f00ae 0x37ec349865703be) (w 0x1a643be853d0152 0x35fc277877b00d2 0x14a02bc057001e 0x70402b40698336))) (q (q (w 0x7043be40578efa 0x357c22d806c8153 0xaec5d0419b801e 0x7060078d5f14ea) (w 0x77e7e582651d29 0x704029819b1e35 0x1b478e804f05b2 0x28cc78d419b801e)) (q (w 0x29bc1ab846709ca 0x39641a0814d1bfa 0x345c78e806d0456 0x1a40078d5f0fe6) (w 0x66c0f38d170576 0x7943f98f1d009e 0x1b46af88990312 0x3c6bf84ef09f6))))) (q (q (q (q (w 0x18645ad406980ae 0x1f340fd81bd0313 0x15c6bf84ef0a5a 0x154a0e0c00f11aa) (w 0x1c34190897f0322 0x9d40e78c630d82 0x6466c48b0d0862 0x6441a682491655)) (q (w 0x23e43fc88810102 0x84446a41918f96 0x64401b8847001e 0x13d427f8d7f09de) (w 0x235402b88e70936 0x32f20c8c00f00d2 0x186402981bd1f02 0x79416789010c3a))) (q (q (w 0x73e277800f1afe 0x4ec0f58a150a61 0x3a540e781e71a2e 0x13bc0f281c1009e) (w 0x239c24d88a11afe 0x219400788d50ae6 0xf620e0c0690322 0x150413486f10312)) (q (w 0x7ac2988749002e 0x2df43d282d50276 0x35fc2778825120e 0x126c27a84ff11f2) (w 0x1f2c2b9845511ce 0x219400788d500ae 0x1a40e088470322 0xd241b58db8802f)))) (q (q (q (w 0x6263e5835b0c26 0x240430e82d100a5 0x126c18b88d51142 0x15c3e580fd11ce) (w 0x704423800f11aa 0x15e034819110ca 0x16a427283811281 0x15c44080190b3a)) (q (w 0x35fc00b81891d2a 0x1a40c88865001e 0x353c0ef40178382 0x5c0bd808104e6) (w 0x13bc034819110ca 0x2d6a00bc00f1afe 0x15e007879d0c36 0x3b1414f81a10525))) (q (q (w 0x3c2aa8d7e80d3 0x6f20c8c01709de 0x18640298df30342 0x3c6bf861d0c2e) (w 0xd945ad8057002e 0x35fc00b80150322 0x15bc05c4017801e 0x15c28080f680af)) (q (w 0x15e00b81670ade 0x5a05cc6fd0d25 0x1d3404f419182ce 0x107c24d80fd0c36) (w 0xac04fc56f1612 0x6f60c8801705fe 0x13b40e0cda90d25 0x90c1ee41cf9192)))))) (q (q (q (q (q (w 0xa446485d70eae 0x2c2424d86950ade 0x27c0e7861b03e2 0x15c0c881bd136a) (w 0x107c27780170ade 0x5c2b780f7002e 0x15c067801680af 0x15e21a80da802f)) (q (w 0x27e42087131089 0x21f41928fa911bd 0x238c00788d5006e 0x3c1c340db801e) (w 0x3ea42e140f7802e 0x5c41a4191864a 0x73e1968886837b 0x77e3df82770fa9))) (q (q (w 0xdc0e780170321 0x64607b801701b6 0x77a0f2ca1d11ed 0x36c01b819101fa) (w 0x3a943e54191802e 0x36c07b819111ce 0x170c03640db802e 0x5c5738fa9001e)) (q (w 0x21120c8c00f0622 0x1b418d87bb1d4a 0x20d4045884483bf 0x6472781e48117) (w 0x6440ef808b0c8a 0x36c03680170622 0x2412045c0f7001e 0x22c47387cb1d4a)))) (q (q (q (w 0x22e00780db00da 0x3ec3e580fd1bed 0x5c007808b020a 0x36e1bc865e8117) (w 0x39c1a68517023d 0x9d415c86c70662 0x127421a86db0442 0x318c2be8065092a)) (q (w 0x2b6c2c083f309a6 0x245c17d8873028e 0x36ac01b888f101e 0x1963ec88f501fa) (w 0x1a8400f86570b3d 0x24ec788868f0692 0x19416e80db0cbe 0x2bc3ec8dab0f62))) (q (q (w 0x23d445b800f11c6 0x36e01b81ce80cb 0x357c3ea80fd0159 0xc9400b8fa9001e) (w 0xc9400b8fa911e2 0x22c00b806501b6 0x195c249859e815b 0x4fc344853101cf)) (q (w 0xd2455c40f78a7e 0xc9407b87a10cbe 0xdc43e88d30f8e 0x288a07bc08f0772) (w 0xca41928b6301ce 0x3c05782dd01ee 0x38c11c8fb881cf 0xcc072832d00a6))))) (q (q (q (q (w 0x19401b80ad01ce 0x14ca019c0170116 0x3f426a83d114f6 0x3c46a87cb00cb) (w 0xdc4408905064a 0x38e2d9868a815b 0x23f43e580fd09aa 0x3b12073c00f11aa)) (q (w 0x22c00b80e7015a 0xdc4408905064a 0xce01b80810066 0x1f52056c41d1491) (w 0x3c03680e7831a 0x3ea404588f10722 0x3de0198ae7002e 0x2bc43af8c6d1265))) (q (q (w 0x36ac3d8857d0f72 0x47e44787d911ea 0x1c7431885b30ba5 0x125429d82510532) (w 0xfcc269857d15f6 0x21143dd8adb0b02 0x4fe18d83271092 0x19456d80e31099)) (q (w 0x1ca032c13f0f76 0x16e430140738b46 0x19409f807281c7 0x38c476419180da) (w 0x64457f83d1015a 0x5c188813f00ca 0x5c08f800f00da 0x19607b80330116)))) (q (q (q (w 0x1b409f807318e1 0xc4428d807b001e 0x3c019808b002e 0x1074076406580ca) (w 0xc0c2da868a81c7 0x1fac1e880ad11fa 0x2b60b880ac81ef 0x3c03680ff01ed)) (q (w 0x241476288470636 0xcc045801700ca 0x3de1ba84a080cb 0x23f207dc0fb00c9) (w 0xc6c07f8ec3015a 0x1940bf80fb120a 0x22c007803300da 0x2a52019c0fb1d8a))) (q (q (w 0xc94526887b000a 0x19641a81e4800b 0x59c1c38029000a 0x3c00b80330ade) (w 0x2a9c50e4005806e 0x1407e87db0f7e 0x3c1c38c7f006e 0x5c01981670052)) (q (w 0x192002c033019e 0xa400783870636 0xcc0b3800501fe 0xcc2b780c9002e) (w 0x39841bd8124800b 0xce36481ad0746 0x3c032c8350ef1 0x1e1a045c005002e))))))) (q (q (q (q (q (q (w 0x125429d82990c62 0x16041f984d30afa 0x22c056c69909aa 0x1dec00787790f16) (w 0x5c3708005002e 0x11fa045c0050ef6 0x14dc5f0829d0ca2 0x51c6c685310ec6)) (q (w 0x143bc849b0ede 0x58413740fb801e 0xb7416484231ba2 0x18418580fb0af6) (w 0x143b280f90eea 0x1e1a07dc00f0622 0x3164029411f9f52 0xd34558839903de))) (q (q (w 0x1d9c3bf86bd048e 0x1e0a09fc2cb0ede 0x1da40ff81f91286 0xb3409f8289009a) (w 0xc8c18f80610616 0xc4407c878b0ece 0x1de43b281070206 0x3ec08f800f000a)) (q (w 0x1b840028771002e 0x1df405185730116 0x1dec3b8800f002e 0xdbc3c1404d800a) (w 0x22e3bd80618c4a 0x2c743c18cbd15c1 0x140078779002e 0xbc31287828147)))) (q (q (q (w 0x22c07c83110146 0x1dec026856f0eee 0x140078779002e 0x1361c684d2805f) (w 0x2b2045c00f0ae5 0x1d9418881470452 0x1e2c3bc80170ef6 0xa43be80370eda)) (q (w 0x3c01780190ede 0xe0c25440a3800a 0x28c0bd8273033a 0x28e002802f0052) (w 0x5c18880610ae5 0xbc01b800f0ef2 0x186002877b08aa 0x3c3bc8017055d))) (q (q (w 0x1401780370ef6 0xdb426c876e815b 0x5ec0ce84a90692 0x36ac3b180ad15f6) (w 0x15bc3be877b0eca 0x28c3c680610eee 0x13740028017005e 0x360c3d04005800a)) (q (w 0x23540f38d170576 0x1400b856f009e 0x239444c8d5f00da 0x1074762402f801e) (w 0x14dc270857d11fa 0x1400b84890d6a 0x2c406a847880c3 0xed4210842708c6))))) (q (q (q (q (w 0x13c20e8621178e 0x45412b81928147 0x32f47708e6d01b2 0x3c07040ad801e) (w 0x12241bb801c8163 0x1d0a070c005001e 0x1e413684670096 0x14c11f85fd19c2)) (q (w 0x16f40dc80470d5a 0xe142ef830b03f6 0x102c591834913b6 0x2f446de820b003a) (w 0x13c24288250cea 0x76002800f0ae6 0x14a40088115061d 0x20d4431404b801e))) (q (q (w 0x32f476d8e6c80f3 0x24d4138841681f7 0x3c07d80530c3a 0x12ba081c005009e) (w 0x277c7c782bf1f1a 0x5c03c81030712 0x36c002804f003a 0x3c6af80fd0ae6)) (q (w 0x189c16f8c2c820f 0x1e4081810700a6 0x357c07e8017003a 0x76007857301b6) (w 0x3c33a816b1049 0x3d7c04e40db800a 0x3e34787410381f6 0x36c03c81031e6e)))) (q (q (q (w 0x3f400b804b003a 0x3c2b9804f1abe 0xb44a0401d800a 0x37da025c1dd0ca2) (w 0x357c07e8017003a 0x76002804b001e 0x12e029827913e1 0x3ec06dc835025d)) (q (w 0xa42b780030096 0x357c07e8017003a 0x20d420b401d801e 0x3f400b80ad00a6) (w 0x3cda025c00f1abe 0x18e46998103906a 0x3f400b804b09ca 0x76c0f0800f1abe))) (q (q (w 0x18dc025801c820f 0x740f08005020e 0x23bc0cf892e803b 0x1840568f5f1426) (w 0x2c41b285b10146 0x3c2b98005002a 0x14dc35a8a428097 0x1400b8afb0afa)) (q (w 0x2c41b28f6f095e 0x3c0258005002a 0x218a00ec01d019e 0x1f7443f88451ace) (w 0x214271404b81fa 0x27a2083c0050147 0xacc2de8335044a 0x26c20384190d22)))))) (q (q (q (q (q (w 0x41c0a384d30926 0x3c6af80fd002e 0x1ec002833f0cca 0x7402580850ae6) (w 0x1400b800f1abe 0x740258085141e 0x3c00280171abe 0x118418b83008137)) (q (w 0x124c20c86930566 0x1419f801709a6 0x12c07e809b110e 0x5c0078d5f003a) (w 0x357c00e804b019e 0x43a04dc017001e 0x41e271886f0342 0x185c47f80610139))) (q (q (w 0x1ec638814700fe 0x1860078005002e 0x2765e384210d3d 0x18420e86210922) (w 0xd9433285b1020e 0x3c2b98005002a 0x31e15080c680c3 0x31c1498fc70b51)) (q (w 0x44c4a08017095e 0x26c1b2866500c2 0x357c00e804b002a 0x33c0028017001e) (w 0x3c6af801d0096 0x287c106401d802e 0x35c30e84711452 0x108c02981290d5a)))) (q (q (q (w 0x13c00782bd01f6 0x454215404b800a 0x3c025802d0022 0x452025c005009e) (w 0x26e007806188ee 0xbe002819b005d 0x2b4029861d065d 0x5c196804b0136)) (q (w 0x140078573009e 0x208473189868097 0x236c31380530472 0x26e027800f1e36) (w 0x45406b8fbd0205 0x5c15e830b0d5a 0x140078573009e 0x7bc24240ad89ca))) (q (q (w 0x139404d80ad0a9e 0x2b6002800f0ae6 0x31e02986270e6d 0x5c04d80fd015a) (w 0x13940078573000a 0xbc43e409b8096 0x1f74257402f801e 0x15cc025809b005e)) (q (w 0xac00e8017001e 0xa5c021402b803a 0x5c0e08461150a 0x3a64036801d000a) (w 0x1ea017c00f0056 0x5c017804b906a 0x3c0158e9900da 0x11641bc83808137))))) (q (q (q (q (w 0x11a453840ad9c36 0x8e430980ad02be 0x305c3ee83cc815b 0x5c04d80ad087e) (w 0xac036801d000a 0x105a04dc00f0ae6 0x35e007806d0fba 0xac00b809b00a6)) (q (w 0x5c01781028137 0x3c0158e9900da 0x119c46c84c0805f 0x1f7479b40fd9aaa) (w 0x7400b802f01fa 0x3c2b9802b00da 0x26c063809b09ca 0xac74c806d002e))) (q (q (w 0x2ab40c1402f801e 0x184c1a48375142a 0x3c002822b0a9a 0x5c06b409b83c2) (w 0x7840c4809b00a6 0xbe015801d005e 0x1b400b87dd1611 0x15bc007802b0137)) (q (w 0x1841b2402b805e 0xb2c058804f1346 0xbe0028015001e 0x1400b83590b5d) (w 0x1860078e9900da 0x7b413f843317fd 0x3ac407240c78456 0x345c1a0894f0692)))) (q (q (q (w 0x31c2de8691088e 0x172206bc22b0772 0xacc26a83d1197e 0x3d0c6dc41038682) (w 0x35c081834906ea 0x6840708c7104aa 0x3a6403083650456 0x7400b802f00da)) (q (w 0x15cc002802b002a 0xb9c480402f801e 0xbc029861d082e 0x14015801d002e) (w 0x6c7a18f6e805f 0xee42cd8365036e 0x5c04780b1009e 0x3c2b98005002a))) (q (q (w 0x311c22981c08037 0xb142d785690b36 0xc5c7ad4061801e 0x97c44385570682) (w 0xd9411580e10446 0x3c00d806d00c2 0x140158015003a 0x33c0178941005e)) (q (w 0x13c07d401b8056 0x7436887ba803b 0x1f1c24d87cb1a22 0x3c4da856f0f92) (w 0x6c37b801b000a 0x17546de8118803b 0x3c2d085e50416 0xae002833f03c2)))))))) (q (q (q (q (q (q (q (w 0x6e00d801d0651 0x61c17f401d8102 0x6c00e83671116 0x14dc2be8ec48037) (w 0x7601b85fb0d6a 0xbe310809d0ac5 0x18604f80ff01b5 0xdc18881bd00d9)) (q (w 0x3c3ae4081801e 0xa7c1e6409d800a 0x218c029823d0546 0x2043e48845082e) (w 0x3c0028019013a 0x20400d409f806e 0x6a4636874e8103 0x14143d18a690746))) (q (q (w 0x35e01b884511ce 0xd0465485bd13d1 0x8e420a838106d2 0x23c406b805310c6) (w 0x15cc00b807b082e 0x1f24002859d001e 0x27c04088f7113a 0x8f403c40d78036)) (q (w 0x105c029829f0166 0x227442280d7079a 0x27c2ce80810f92 0xc440368005002e) (w 0x206007801b006e 0x51c30b80410399 0x2ac14f8a47045a 0x283c271836500d2)))) (q (q (q (w 0x17ec04e83290922 0x15cc01b84890032 0x27e0028015001e 0x3b1405586170131) (w 0x2142308a0f0652 0xdc00280170aaa 0x47204cc0810036 0x35e20e81a11e2a)) (q (w 0x1a4055861700fd 0x124c06b8a0f18e2 0x51c26a83d109a6 0x1b40028017020e) (w 0x3c2b980370622 0x1074719802e80ff 0x2ac30b82e6805f 0x5c0178a0f00d2))) (q (q (w 0xca2017c037000a 0x2641b2802f00fe 0x3c2b9801b013e 0xbe0028081002a) (w 0x72203fc08500f5 0xd9404cc07b082e 0x20400a802f00fe 0xbe002800f0ae6)) (q (w 0x24d44788f8d10dd 0x28141c089010faa 0x1cdc31380530c32 0xdc03680170622) (w 0x6c04e84e5001e 0x8f44224081805e 0x3ca415186f7106a 0x1400b80fd1ed6))))) (q (q (q (q (w 0xdc18884e500da 0x250477c800f0ae6 0x27c14f8292813f 0x20401b8ef91282) (w 0x19f2040c02f0036 0x27e00a85550fe2 0xa7c11140ab800a 0xdc77c8941045e)) (q (w 0x54055836501af 0xbc00d8005001e 0xdc04d402f8102 0xbfc2b7800f0036) (w 0xbc2b780c9005e 0x99457c9004805f 0x6c09e8273033a 0x1e8a040c02f02f6))) (q (q (w 0x387c3e4817d0066 0x5c41a802f0036 0x1b4017817f01fe 0x204007801b006e) (w 0x5c040856f00c2 0x3c00d803700da 0x1d8a00dc081019e 0x14f429f878d0e72)) (q (w 0x1dec002857d0a6e 0xaba017c0170036 0x1d8c5f08e81005a 0x14dc29e853f0f1a) (w 0x1e1c30b87850afa 0x1400b877b005e 0x3c3bc81310efa 0xb600d829b0036)))) (q (q (q (w 0x1df400b802b0dc1 0xb400a877b0262 0x1e12015c01b000a 0x187430b80530342) (w 0x54057802b1d02 0x6c3c38005005a 0x1dea015c01b0536 0xac01b831100ca)) (q (w 0xb600d800f002e 0x1e3404e801d05c5 0xac3be801715f6 0xb400a801b0ef6) (w 0x2a400d829b000a 0xd9c3c340058036 0x1302002c01b000a 0x14200bc0b91a6a))) (q (q (w 0x28fa00dca670726 0x378428a843f0712 0x7ec4f18b310506 0x29b200ec091000a) (w 0x2684053402b8c12 0xb6002800f1abe 0xe2451f81271dd5 0x1400081fb13e6)) (q (w 0x357c7ba8078805f 0x32f451f80f913de 0x87c23489e30a2a 0x10fc4c083391e56) (w 0x3c0fd89f3005e 0x20e2017c0050002 0x1b44318f751816 0x4240264033801e)))))) (q (q (q (q (q (w 0x215a028c109150a 0x2bec29b8c3d0cf2 0x13e402888450afa 0x401982390042) (w 0x22c017806d000a 0x42403c4033801e 0x18f429840519072 0x2062030c13b0292)) (q (w 0x17450f87b11e22 0x2d846fa82c300c2 0x126c45b80210456 0x1400086f909f2) (w 0x6d2030c00f00da 0x1482026ca85009a 0x134032cf7309f2 0x1b40198c710676))) (q (q (w 0xbe045800f005e 0x7ec4f98a090009 0x10fc3298ebc8067 0x14000895f0066) (w 0x126c53b404d8656 0x1be40848079856a 0x1f94007831d134a 0x3c18e89a50df2)) (q (w 0x4cc0d184f28103 0x329a04dc00501de 0x195c1ce86af0bde 0x164c28e864107a2) (w 0x274691851c813b 0x2f8404d8c6903e6 0x3e43ca853710ae 0x20d46c6857d15f6)))) (q (q (q (w 0x211423088510936 0x23c204dc00f063a 0x23d443f80a78f9e 0x20404d8109106a) (w 0x3c18e80050002 0x26e045802f009a 0x26c032833b0095 0x3c017831d009a)) (q (w 0x257c019402f8116 0xce76280050002 0x10c43280811069 0x42447380050002) (w 0x3b1400788d5108e 0xbc44080331352 0x57403d402f8116 0x282407c8d5f0a5a))) (q (q (w 0x32f42a78eeb13e6 0x1400781fb17ee 0x51437d852e8067 0x50429e842d0a62) (w 0x2174002882510ea 0x16f4659404b90ce 0x119c384404d8b26 0x26e117827f050a)) (q (w 0x2a66998e690835 0x33e4117809b009a 0x1154431849b0096 0x1b427b84f10bc6) (w 0x12e2778b29001e 0x2b2026c46714dd 0x2ae0e08613055a 0x12e277804b0472))))) (q (q (q (q (w 0x7042be8c3d0c25 0x2b611c884508c2 0x1c3c1ae835f0aa1 0x18d411087ed0732) (w 0x23c41898315086a 0x15f42c0849707e6 0x147441a8a850086 0x2b4084833d010e)) (q (w 0xcc036804b00a2 0x1340a8404b801e 0x13bc055404d8c26 0x211c24d8239010e) (w 0x1b402588e710ca 0x4045802f0066 0xe62025c00f000a 0x14f4028c3510716))) (q (q (w 0x172a055c82510ae 0x104c233852f14de 0x2b6117860b0bf2 0x31a405685f310ad) (w 0x20ec428849b0156 0x3c019806d108a 0x164c53b40ab9652 0xad4084849b0c8e)) (q (w 0xcc23080aa8193 0x36e0d887388157 0xc5440481c50731 0x23a4533801b0626) (w 0xad4064887f0fea 0x16c413580ab0212 0x3c019806d0d06 0x324423401b8bc6)))) (q (q (q (w 0x1b4025801b11ce 0x4045802f0066 0x1b3a00dc00f000a 0x12e05c88250276) (w 0x21dc1ba86e30a61 0x84c115854d0c26 0x3c036849b0096 0x2ae09d82f08097)) (q (w 0xdd406c80d31f75 0x24421d8d170092 0x2e400b87230e76 0x12c30b80ab0af2) (w 0x305c7768bc709c6 0x1b424d801b087e 0x4045802f0066 0x4240ae800f000a))) (q (q (w 0xcc036801b18e2 0x14000808b005e 0x3b1400d807b001e 0x1e403d40178036) (w 0x3c0368c710676 0x6c00b804b887e 0x14000802f0066 0x3ea43ea40178116)) (q (w 0x1400085c50037 0x1f1c27c808b0f7e 0xbe00b87cb001e 0x275a019c14900b9) (w 0xbe00b87d9005e 0x2ca40e0804d19ed 0x1ef422d826b12d6 0x15f46e58baa809b))))))) (q (q (q (q (q (q (w 0x25ac02684ef02a6 0x1f0c002800104d6 0x16b4002404d8f96 0x2eac02887da80bb) (w 0x2fc3b04051904a 0x2ca40288cf7015a 0x1f1c3e4849b0f7e 0x1400087d5001e)) (q (w 0x5c017804d0656 0x2742fa404d8116 0x2f3c015860919ee 0x15f421085371756) (w 0x17402684ef02a6 0x1f2c3e180050002 0x1f1c04587c90936 0x275c017800f002e))) (q (q (w 0x26540e34017802e 0x41f1808b0122 0x5c6748af7000a 0x3fbc06484c68057) (w 0x1360908e9a805f 0x1e4c026805d005d 0x41400280010056 0x4dc00b8045001e)) (q (w 0x3cc4777402b802e 0x131c15a87df0b26 0x1e4c02288fb003a 0x404887bf016a) (w 0x22c3e48ce9000a 0x3c00b81050056 0x3c3ef8104803b 0xbe002805d098e)))) (q (q (q (w 0x8945b482b70665 0x37bc1a8842108a2 0x36c07780250282 0x164c60b8bc70982) (w 0x1f244e3801d005e 0x2bdc0bd808b0122 0x2d43c9804519d2 0x14000802b0f7e)) (q (w 0x5e01589d7002e 0x76007802d00d9 0xae4318f751f81 0xad43a485b70c8d) (w 0x3e3424d892710ae 0x2f42fe402d802e 0x260048013076a 0x1302009c22f0151))) (q (q (w 0x3f43288a3308ce 0x20840048005147e 0x13e47c38f728013 0x1efc484801a805f) (w 0x29140848c728037 0x6e017801b106a 0x23c442283191f51 0x6c43f86f911ea)) (q (w 0x24410801d001e 0x5c272808b0026 0x324a00dc0050002 0x240a3802d042e) (w 0x2084009801d0936 0x400b84e50116 0xad4096402d800a 0x126c004802d0f76))))) (q (q (q (q (w 0x22c4108013003a 0x14000801709ca 0x118460586f6805b 0x747b5802d09de) (w 0x22c00980091042 0x14000801709ca 0x3dbc00b84af0036 0xe4291401b802e)) (q (w 0xac40bb8bd5097a 0x7746338ad706e6 0xe0420d846708ba 0x6c11c8d5501fa) (w 0x404580130012 0x3be400b84e5000a 0x18641834009802e 0x3dbc00480171f5e))) (q (q (w 0x12fc2c84009802e 0x1d400285250fce 0x6e0b38008802f 0x278c4a68ef70d95) (w 0x14c11d808303f6 0xc20f8bb90202 0x7600483670ade 0x14c44580430549)) (q (w 0x2144084856f1772 0xb600d800906ce 0x247410681a7002d 0x74457888b005a) (w 0x241b38029000a 0x3c0018f4a803b 0x74464402d8ade 0x15bc76480090ade)))) (q (q (q (w 0x1944365401d8012 0x8c413d810112a6 0xd9c2b781fb083e 0x13b40048003003a) (w 0x14a001c0090ade 0xc21f8a83005a 0x15bc76480090ade 0x2c3d740038012)) (q (w 0x5cc00b806f1892 0x22bc08882311116 0x6c1b3856f0052 0x74001817f02f6) (w 0x2e64004400b8012 0x14c00588c8802f 0x2e004856f002e 0x744435814701e9))) (q (q (w 0x3da47938a9500a6 0xa400584e50dd2 0xc0bf80090ade 0x242b78b09003a) (w 0xe004856f136a 0x211c0078b5f00d9 0x31a2004c003006e 0x15ac0d290091886)) (q (w 0x20e400487951b7e 0x260018037000a 0x33e2005c0470f11 0x15ac0d290091886) (w 0x24064800b1b7e 0xdc036849b000a 0x11aa004c00f0006 0x1ed47158c8501d6)))))) (q (q (q (q (q (w 0x39dc804845906d2 0xf41c082390166 0xc002800f0032 0x13bc41280808017) (w 0xa9c47b83cd04fa 0x6646da82a3053e 0xad447380470f46 0xc01b884510c6)) (q (w 0x402462183cc802f 0x5c6df856b034a 0x15cc005800911e2 0x260018005001e) (w 0x361c00385291a35 0x36fc2b581a52012 0x32003c005001e 0x1cf468c856b0022))) (q (q (w 0x31f4002817b1b0e 0xc004800b82f6 0x24d451b886e8013 0xd9c584806f016e) (w 0xa458982f51e16 0x3600180050ade 0x9c133897b0201 0xa7c380827f074a)) (q (w 0x1c0068125045e 0x140d98d870ade 0x360048003083e 0x361c287803d0165) (w 0x1c00680050366 0x1e00180090ade 0xc01b804b09c5 0x1846d54009800e)))) (q (q (q (w 0xc00c8037016e 0xdc626400d801e 0x4ec27780b88023 0x440848531106a) (w 0xdc036849b001a 0xc0028157001e 0x6450a857300f6 0xa006c00f0006)) (q (w 0x3422c40119c42 0x3600180051606 0x340f982a31e55 0x15cc77680090022) (w 0x1c762843f001e 0x1e00387550006 0x1400384090001 0x119c2fe8ef8800f))) (q (q (w 0x266411281e9050a 0x3dac64982b5066a 0xc01b806d008e 0x14000800709ca) (w 0x3ca2004c00f0ae6 0x36fc2b581a51b0e 0x400380030012 0xe0477c4009800a)) (q (w 0x1400084e50032 0x3c00180070012 0x15bc0038ec88013 0x2d7c3c740078012) (w 0x1f2c3e485dd0f7a 0x3c001803700da 0x260028001000e 0x1c001807d0f95))))) (q (q (q (q (w 0x3d343ec400d800a 0x17743c781970fb6 0x1c01b806d0f96 0x6419580050002) (w 0x3400780030012 0x195c7858a2c8013 0x240148007000a 0x1f240078440801b)) (q (w 0x1c00180370f76 0x310c36f4011801a 0x19042c9893f05ee 0x3400887bd1a9e) (w 0x6cc3e487c50936 0x1b400380090ade 0x140078003006e 0x7ec16083088007))) (q (q (w 0x13bc2aa40078006 0x1c943cb88731b56 0x3c001886510c6 0x360078a6a8013) (w 0x1b9c3d884f900e5 0x245c17040118212 0xc641cc857f0386 0xd3c29f8dab0d0e)) (q (w 0xc00680110a0e 0x36023800f1abe 0x1e8c47a83190a0d 0x141c3d24011908a) (w 0x36008800d1352 0xe641a4816506c1 0x1a442de8d69050e 0x155419f808502ea)))) (q (q (q (w 0x7840038009001a 0xc07280050002 0x357c73d88728023 0x138a00bc865001e) (w 0x3c69e8017075a 0x5e00280010006 0x1eb45fb8a0906c5 0x7ec4f98003015e)) (q (w 0x1bea00dc0050002 0x17ac23a801d922e 0x13c427b8f7300aa 0xccc567857f09f2) (w 0x6c1a7853f1b56 0x39422a800f1abe 0xc0578017008e 0x24041a785108037))) (q (q (w 0x43450440278f4a 0x9c00d8cbd00f6 0x7ec4f980af002e 0x14000800301ca) (w 0x145416689e8802f 0x5c00a8e6d1dc2 0x1400081fb13e6 0x5e0088003015e)) (q (w 0x6e006872510e5 0x5c00180e5001e 0xa60018106804f 0x209a016c3630f59) (w 0x13c427b84390c6a 0x14fc6d581590afe 0xc4c18a83991d8a 0x2640168507069e))))))))) (q (q (q (q (q (q (q (w 0x91c0d0802918e2 0x5c013801506ca 0x357c00280010022 0xc07280af001e) (w 0x29047804011808e 0x734202823b06c2 0x257c00f84190b36 0x2b142e682c107aa)) (q (w 0x5e0018005001e 0x1eb2013c00f0e59 0x72014c7a90c32 0x10bc24a84f900aa) (w 0x36ac567833307ee 0x357c29f857f0a62 0x25bc257834f001e 0x9c7b780470052))) (q (q (w 0x109c66c401d88aa 0x111c6a180970126 0x3be4009809b1aca 0xd94002800313be) (w 0xc00b801d002a 0x5e00780050002 0x155419f85271991 0x774004800d003b)) (q (w 0x53c0088017000a 0x2600180af01ca 0x53c00880170035 0x3c00180af01ca) (w 0x3cbc1a7848e801b 0x40668293044a 0x2854779401b800a 0x98c77c85950bf2)))) (q (q (q (w 0x3dac00d8a8f0a2a 0x3400a8365095e 0x3c00880170012 0x53c00180e5015e) (w 0x16ac19b80c28013 0x39b465e8ee1196a 0x2194439811717ee 0x27cc003800f1abe)) (q (w 0x36002800103f6 0x20bc04981ab03ad 0x3c1b2809b0076 0x7ec4f980070006) (w 0x241a008c0050002 0x20241a48065173a 0xe6422383d109aa 0x28241438db3073a))) (q (q (w 0x26dc07c8e6d1dc2 0xc0068011170e 0x27cc196800f1abe 0x36002800103f6) (w 0x32f41b28123105d 0x13c00a83ad1cda 0x7ec00389f3001a 0x140008003001e)) (q (w 0x360158864800f 0xe6426a835107fd 0x2fcc4474017801e 0x3c6af80171102) (w 0xf4450c846a802f 0xa1c202800d002e 0x109c11d8f010832 0x7c2cd80970126))))) (q (q (q (q (w 0xf544af81cd01f2 0x78456285cd0582 0x3c00280010006 0x27a411d81d4801b) (w 0x26dc0f7810b0612 0x8b200bc00507fa 0x6e7cb8dd10e12 0x26c0fc80050216)) (q (w 0xb3400d40279df2 0x26c0fc80030616 0x400dc0271df2 0x3be400b8365000a) (w 0x4006800f13be 0xc0578007000a 0x2c400d8364801b 0x3c003800d002a))) (q (q (w 0xc05780050002 0x1b647ba8138800f 0x219441c886710e6 0x360078d5f0006) (w 0x21cc7ba87cf01cd 0x357c432883910b2 0x5e0018007001e 0x24ea00dc6d307fd)) (q (w 0x3c42013c0030da6 0x76458682c70b2e 0x62c4108eed0926 0x3c03284f9083a) (w 0xae00280010006 0xe1420285670c5d 0x1b9201cc0030d7e 0xac0c680270f9e)))) (q (q (q (w 0xc332800f1abe 0x22440a1888e8057 0x357c01c802b0077 0xe4483402b801e) (w 0xac44089a912fe 0xc007801a8057 0x246c18c81388037 0x6c0138afb10ae)) (q (w 0xec0078d5f0006 0x3caa00dc00f1abe 0x9e0f98c5d043e 0x31c420e801318d2) (w 0x9c1b2403b8006 0xc007841d0026 0x24b43e788888027 0x4c032818d0c2e))) (q (q (w 0x357c00280010076 0x9e0158003001e 0x9c48080131ec9 0x1400080170056) (w 0xc0578009000e 0x211405388f4802f 0x357c00b887f11ce 0x215200bc007001e)) (q (w 0x9e42688490556 0x221c30c87cf1249 0x1a64017818d004e 0x3c6af80030036) (w 0x3dbc003800d002e 0x12b402b400d802e 0x21c2c08e7b07e6 0x23d437c8f0909aa)))))) (q (q (q (q (q (w 0x239c42281bf10c6 0x357c006887f11d2 0x1c0048155001e 0x5e00180a2801b) (w 0x5400b810706c9 0x5e7b5800f0006 0x68c1d480770cb5 0x16ec2de8d6901e2)) (q (w 0x21428f81750d22 0x3c0f08555067e 0x140008003015e 0x6c40a9866e8037) (w 0xc00286b50ea6 0xa540ad888a804f 0x13c4217835106a6 0x2bec56e84d907ee))) (q (q (w 0xc0c2853d1666 0x1ec015c1470d06 0xd9400980271d8a 0x357c00280010036) (w 0x5c00a8665001e 0x2bc0048007001a 0xc04f40098006 0x199400781128077)) (q (w 0x132c41d403d8006 0x94c29e8a3c8087 0x1c242098043159e 0xc0158293050e) (w 0xa84149402b828e 0x140008ec50142 0x10c01584ae8087 0x2401d8365007a)))) (q (q (q (w 0x1c0068015002e 0x3c6af80050002 0x330a003c003015e 0x19fc20c8059080a) (w 0x25c2138efd00be 0x3bc51f801f0b36 0x2b142e682c107aa 0xc002800f03c2)) (q (w 0x166c06a84828013 0x8b4141800d818a 0xd941eb8071138e 0xc459880110012) (w 0x3740bd80af0002 0x33a41d480450006 0x3b02004c005001e 0x20840a5805b0916))) (q (q (w 0x62c776861f1bde 0x7840008003083a 0x4601c800501de 0x2bc008812b1f59) (w 0x33a400180dd02f6 0x10342414011800e 0x5bc0bc80c51336 0x14a4074807114de)) (q (w 0xa0414180bb03e6 0x400883d7148e 0xc06e817b015e 0x3c67483a9008a) (w 0x260038009000a 0x1ccc761818f110d 0x3f92004c0070012 0x1bfc02088810a6e))))) (q (q (q (q (w 0x8b40f1802504ba 0x291c013807114de 0x4c1eb83651f5a 0x5ec05780010036) (w 0x33a41d4804501ba 0x3fbc0a38005001e 0x2400a80070f26 0x3410240118006)) (q (w 0x23403889c7045a 0xec1eb83650506 0xea400480150022 0x5ec06e8ce9008a) (w 0x14000800f000e 0xca2003c003015e 0x159a003c0070006 0xc17586bb080a))) (q (q (w 0x37bc7138de08013 0x774001841d0c3e 0x36aa006c00903c2 0xb403d8ec500ca) (w 0x140008dbf001a 0x36003800f1abe 0xb40328dab00f5 0x3b140078d5f0023)) (q (w 0xc057800d0026 0xd9200bc0050002 0x6e2b581a51b0e 0xc007800d002e) (w 0x3600380050002 0x2e002800b0001 0x8c4f48be908bd 0x3cc0ca84c3058e)))) (q (q (q (w 0x1b7466685ed0bde 0x1ca427081af0742 0x1aec750837d080a 0x4001800f05d6) (w 0x5e0028dbf006e 0x28547b7802f0af9 0x2bc0028dbf002e 0x3c6af80030cca)) (q (w 0x1c005800d006e 0xbc6d58028802f 0x346af84af001e 0x6c0068f6f001e) (w 0x4001800f002e 0x3c4a006c007000a 0x343e587c90bba 0x3c6af80050002))) (q (q (w 0xd92006c0070016 0xc00780091b2a 0x3b146d5802c8013 0x1554042807f09de) (w 0x204c0c240178006 0xd9400980691e9e 0xdc0078a15002e 0x5405780090016)) (q (w 0x4003800d0006 0x15ac1b24009800a 0xc002800f1b7e 0x35c00e83648017) (w 0x54005800f0012 0x40038003001a 0x1e0018329000a 0x2600181fb0b1d))))))) (q (q (q (q (q (w 0x3c03680110651 0xc003800903a6 0x19a005c0050002 0x14000800f0752) (w 0x3c008806c801b 0xc003800903a6 0x4619480050002 0x171c6178e010bc1)) (q (w 0x14641f2809503fa 0x7741b881811766 0xc00481d30b62 0xdd412a85188027) (w 0x3c0c083650456 0x5e00985b10006 0x6e1f2839d0cd9 0xd443f80a71089))) (q (q (w 0x33a400d86b70a36 0x5c0f989f3001a 0x1b400581d30026 0xc00780af0012) (w 0x3600380050002 0x155414884ef1e85 0xc06e8007001e 0xfc0b64013801a)) (q (w 0xc00a85e50912 0x16f458b8694802f 0x95406e83b9018e 0x5400783650456) (w 0x5c50a8003015e 0x3400280010026 0x1954065401b800e 0x1240dd401d8006)))) (q (q (q (w 0xd94115801d0236 0x140008003002a 0x279200ec00f000e 0x6c5e3801d0752) (w 0x4c1b2822b04aa 0x422d800f015e 0x3400a8005000e 0x31bc2aa40138006)) (q (w 0xc00785af0066 0x87429e844a8037 0x1a5c4c4898b0e5e 0x2bc0e982550a32) (w 0x116c00b806b0656 0xdd421d84a10456 0x6c1b280050002 0x5400780070026))) (q (q (w 0x302006c003001a 0x37c00f814d08da 0x166c6d48c470832 0x7740f08209058a) (w 0xab42cd40138006 0xc007808f0b1a 0x10ec0a640178456 0x304111816304be)) (q (w 0x3c1b2822b002e 0x1b3200dc0130006 0x1aa420c401d8006 0x10cc4e5838f01be) (w 0x119c3da81d502d2 0x166c11c88d9012a 0x76c00980030772 0x7e00d801d0182))))) (q (q (q (q (w 0x7c011c0ed1df1 0x140008003015e 0x2ba012c00d000e 0x1400080030036) (w 0xdc417e401b800e 0x9e0018209058a 0x16042be864300c5 0xd0400184470d62)) (q (w 0x8427c802506ea 0x3400b806d0456 0x3c0028001000e 0xdd421d80890046) (w 0x98c150828700d6 0x8ac05780170446 0x94013800f06ca 0x140008007001a))) (q (q (w 0x35944f440218006 0xd0421d83b9088e 0xd94010822b06ea 0x2bc0128027001e) (w 0x14000800d0006 0x1c0068023000e 0x8600180050002 0x236404a894f02d1)) (q (w 0x8c014c3b90b36 0x2bc010801d0182 0xc003800d004a 0xd92006c0050002) (w 0x86001800f01ee 0x400481d31d89 0xc0068007000a 0x8e07685a88013)))) (q (q (q (w 0x1c0028001003e 0x340048003015e 0x7a415981ca803f 0x5c0528341108e) (w 0x3a540f5822b06ea 0x1f2c00180af0042 0x1c013800f11aa 0x8a00bc0050002)) (q (w 0x5c00e80c10052 0xc0578009003e 0x3400380050002 0x1b1419f800a8013) (w 0x2e00480070006 0x2c1b280150021 0xc00280011c42 0x2e00780070012))) (q (q (w 0x12006c00301c5 0x2c76240119606 0x1c0048011001a 0x4d2005c0050002) (w 0x34410c8419098a 0x311c4e48dfd01be 0x75421984eb0b36 0x5415185990cda)) (q (w 0x2c060801b0026 0x6401b8003015e 0x1c0048011001e 0xc06780050002) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h79 h92 h95 h109 h120 h123 h125 h128 h143
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082778 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4005,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z964,(R u98 Z1827 98),Z2755⟩,⟨⟨Z310,Z4070,Z310,Z310⟩,(R (R Z1179 u95 95) u119 119),Z2041,Z3017⟩,⟨⟨Z524,(R Z4137 u120 120),Z524,Z524⟩,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2233,Z3670⟩,⟨Z780,Z1541,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4022,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),Z1881,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,Z1211,Z2100,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨⟨(R Z590 u140 140),(R Z4154 u120 120),(R Z590 u140 140),(R Z590 u140 140)⟩,Z1411,Z2266,Z3816⟩,⟨Z797,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3950⟩⟩,⟨⟨⟨Z184,Z4038,Z184,Z184⟩,Z1072,(R u98 Z1936 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨Z401,Z4105,Z401,Z401⟩,Z1265,(R u98 Z2152 98),Z3328⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),Z2337,Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),Z2636,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),(R u111 Z1989 111),Z2989⟩,⟨⟨(R u65 Z452 65),Z4121,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R u111 Z2203 111),Z3561⟩,⟨Z701,Z1516,Z2375,Z3917⟩,⟨(R u82 Z910 82),Z1781,(R Z2699 u120 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4010 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z971 18),(R u98 Z1838 98),Z2787⟩,⟨⟨Z329,Z4074,Z329,Z329⟩,Z1184,Z2055,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2242,Z3726⟩,⟨Z784,Z1547,(R u111 Z2466 111),Z3937⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,(R Z1900 u109 109),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z380,Z4092,Z380,Z380⟩,Z1222,Z2117,Z3221⟩,⟨⟨Z604,(R Z4158 u120 120),Z604,Z604⟩,Z1418,Z2270,Z3847⟩,⟨Z817,Z1659,(R u98 (R u82 Z2577 82) 98),Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4042,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),(R u98 Z1943 98),Z2947⟩,⟨⟨Z405,Z4109,Z405,Z405⟩,Z1273,(R u98 Z2160 98),Z3488⟩,⟨Z650,Z1500,Z2343,Z3905⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4058,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),(R u111 Z2002 111),Z2994⟩,⟨⟨Z486,(R Z4125 u109 109),Z486,Z486⟩,(R u18 Z1305 18),Z2211,Z3613⟩,⟨Z713,Z1527,(R Z2379 u109 109),Z3921⟩,⟨Z917,Z1794,(R u55 Z2712 55),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),Z1850,(R Z2801 u120 120)⟩,⟨⟨Z336,Z4078,Z336,Z336⟩,Z1192,(R Z2063 u120 120),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z554,(R Z4146 u120 120),Z554,Z554⟩,(R (R Z1393 u95 95) u123 123),Z2254,Z3756⟩,⟨Z789,Z1606,(R Z2487 u128 128),Z3942⟩⟩,⟨⟨⟨Z139,(R Z4030 u120 120),Z139,Z139⟩,Z1057,(R u34 Z1910 34),(R u55 Z2865 55)⟩,⟨⟨Z387,Z4097,Z387,Z387⟩,(R Z1234 u120 120),(R u34 Z2126 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z613,(R Z4162 u120 120),Z613,Z613⟩,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3866⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),Z2594,Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4046 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4113,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3495⟩,⟨(R (R Z668 u79 79) u109 109),Z1504,Z2354,Z3909⟩,⟨(R u18 Z896 18),Z1746,Z2665,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z287,Z4062,Z287,Z287⟩,(R u55 Z1142 55),Z2020,Z3001⟩,⟨⟨Z498,(R (R Z4129 u109 109) u120 120),Z498,Z498⟩,(R u82 Z1323 82),Z2224,Z3637⟩,⟨Z719,Z1532,(R u127 (R u111 Z2425 111) 127),Z3925⟩,⟨Z949,Z1799,Z2736,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z999 82),Z1866,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R Z348 u79 79),Z4082,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1200,Z2070,Z3177⟩,⟨⟨(R Z563 u79 79),Z4150,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1401,Z2259,Z3793⟩,⟨Z793,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2525,Z3946⟩⟩,⟨⟨⟨Z172,Z4034,Z172,Z172⟩,Z1064,(R u34 Z1918 34),Z2878⟩,⟨⟨Z397,Z4101,Z397,Z397⟩,Z1259,(R u34 Z2137 34),Z3317⟩,⟨⟨(R Z617 u92 92),Z4166,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1479,Z2330,(R Z3897 u79 79)⟩,⟨(R Z826 u79 79),(R u98 (R u65 Z1695 65) 98),(R u55 Z2613 55),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4050,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),(R u55 Z1964 55),Z2966⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1287,(R u111 Z2197 111),Z3547⟩,⟨(R Z695 u142 142),Z1512,Z2369,Z3913⟩,⟨(R u82 Z903 82),Z1769,Z2683,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4066,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1161,Z2028,Z3010⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,(R Z1337 u92 92),Z2229,Z3644⟩,⟨Z723,Z1536,Z2448,Z3929⟩,⟨Z960,(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,Z966,(R u98 Z1828 98),Z2767⟩,⟨⟨Z314,Z4071,Z314,Z314⟩,(R (R Z1180 u95 95) u119 119),Z2044,Z3071⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2235,Z3690⟩,⟨Z781,Z1542,(R u111 Z2462 111),Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1021 u92 92),Z1882,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R Z374 u136 136),Z4089,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1213,Z2106,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨⟨Z592,Z4155,Z592,Z592⟩,Z1412,Z2267,Z3820⟩,⟨Z814,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z185,Z4039,Z185,Z185⟩,Z1074,(R u98 Z1937 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨Z402,Z4106,Z402,Z402⟩,Z1267,(R u98 Z2154 98),Z3351⟩,⟨Z631,(R (R Z1496 u95 95) u125 125),Z2339,Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4055 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),(R u111 Z1995 111),Z2990⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,(R u18 Z1299 18),Z2205,Z3585⟩,⟨Z704,Z1519,(R Z2376 u109 109),Z3918⟩,⟨(R u82 Z912 82),Z1789,Z2700,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4011,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),(R u98 Z1839 98),Z2788⟩,⟨⟨Z330,(R Z4075 u120 120),Z330,Z330⟩,Z1187,(R Z2060 u120 120),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2247,Z3730⟩,⟨Z785,Z1548,(R u111 Z2468 111),Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,(R Z1903 u109 109),(R u55 Z2829 55)⟩,⟨⟨Z382,Z4094,Z382,Z382⟩,Z1225,(R u34 Z2119 34),Z3222⟩,⟨⟨Z606,Z4159,Z606,Z606⟩,Z1447,Z2271,Z3848⟩,⟨Z818,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3956⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4043,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),(R u98 Z1944 98),Z2948⟩,⟨⟨Z406,(R Z4110 u120 120),Z406,Z406⟩,Z1274,(R u98 Z2161 98),Z3489⟩,⟨Z652,Z1501,Z2344,Z3906⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2647,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z244,Z4059,Z244,Z244⟩,Z1129,(R Z2007 u119 119),Z2995⟩,⟨⟨Z488,(R Z4126 u109 109),Z488,Z488⟩,(R u18 Z1306 18),(R u111 Z2214 111),Z3632⟩,⟨Z715,Z1528,(R Z2380 u109 109),Z3922⟩,⟨Z934,Z1795,(R u55 Z2716 55),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z984 18),Z1852,(R Z2802 u120 120)⟩,⟨⟨Z342,Z4079,Z342,Z342⟩,Z1196,Z2064,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,Z1395,Z2255,Z3765⟩,⟨Z790,Z1617,Z2488,Z3943⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,Z1058,(R u34 Z1912 34),(R u55 Z2866 55)⟩,⟨⟨Z389,Z4098,Z389,Z389⟩,Z1235,(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z614 u92 92),(R Z4163 u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3868⟩,⟨Z822,(R u98 (R u65 Z1689 65) 98),(R u55 Z2600 55),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4047,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1093 18),Z1955,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),(R Z4114 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1283,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3496⟩,⟨(R (R Z670 u79 79) u109 109),Z1507,Z2355,Z3910⟩,⟨(R u18 (R Z900 u2 2) 18),Z1751,Z2670,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z288,Z4063,Z288,Z288⟩,(R (R Z1150 u31 31) u151 151),Z2021,Z3003⟩,⟨⟨Z501,(R Z4130 u109 109),Z501,Z501⟩,(R u82 Z1331 82),Z2226,Z3639⟩,⟨Z720,Z1533,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3926⟩,⟨Z950,(R u34 Z1800 34),Z2745,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4019,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),Z1867,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R Z350 u79 79),(R Z4083 u109 109),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1202,Z2076,Z3196⟩,⟨⟨(R Z564 u79 79),Z4151,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1404,Z2261,Z3794⟩,⟨Z794,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2537,Z3947⟩⟩,⟨⟨⟨Z175,Z4035,Z175,Z175⟩,Z1065,(R u34 Z1923 34),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z398,Z4102,Z398,Z398⟩,Z1260,(R u98 Z2145 98),Z3318⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,Z1481,Z2331,Z3898⟩,⟨(R Z827 u79 79),(R u34 (R Z1729 u2 2) 34),Z2623,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4051,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),(R u55 Z1970 55),Z2971⟩,⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,Z2198,Z3553⟩,⟨(R Z697 u142 142),Z1513,Z2370,(R Z3914 u120 120)⟩,⟨(R u82 Z906 82),Z1778,Z2693,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z300,Z4067,Z300,Z300⟩,Z1167,Z2029,Z3013⟩,⟨⟨Z518,Z4134,Z518,Z518⟩,Z1341,Z2230,Z3661⟩,⟨Z777,Z1538,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3930 u109 109)⟩,⟨Z961,(R u34 Z1812 34),(R Z2751 u125 125),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u98 Z1836 98),Z2768⟩,⟨⟨Z317,Z4072,Z317,Z317⟩,(R (R Z1181 u95 95) u119 119),Z2046,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2236,Z3691⟩,⟨Z782,Z1545,(R u111 Z2463 111),Z3935⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4024 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z1888,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R Z377 u136 136),Z4090,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1214,(R Z2112 u109 109),(R (R Z3203 u64 64) u190 190)⟩,⟨⟨Z595,Z4156,Z595,Z595⟩,Z1413,Z2268,Z3823⟩,⟨Z815,(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3952⟩⟩,⟨⟨⟨Z186,(R Z4040 u109 109),Z186,Z186⟩,Z1075,(R u98 Z1938 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨Z403,Z4107,Z403,Z403⟩,Z1268,(R u98 Z2157 98),Z3412⟩,⟨Z633,(R (R Z1497 u95 95) u125 125),Z2341,Z3903⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z1997,Z2991⟩,⟨⟨(R Z483 u2 2),Z4123,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1302 18),(R u111 Z2207 111),Z3602⟩,⟨Z706,Z1520,(R Z2377 u109 109),(R Z3919 u79 79)⟩,⟨(R u82 Z914 82),Z1791,(R u55 Z2701 55),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4012,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),(R u98 Z1840 98),Z2789⟩,⟨⟨Z332,Z4076,Z332,Z332⟩,Z1190,(R Z2061 u120 120),Z3111⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,(R (R Z1391 u92 92) u123 123),Z2252,Z3745⟩,⟨Z786,Z1551,(R u111 Z2470 111),Z3939⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,Z1905,(R u55 Z2862 55)⟩,⟨⟨Z384,(R Z4095 u120 120),Z384,Z384⟩,(R Z1230 u120 120),(R u34 Z2122 34),Z3223⟩,⟨⟨Z609,Z4160,Z609,Z609⟩,Z1452,Z2275,Z3849⟩,⟨Z819,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z194,Z4044,Z194,Z194⟩,(R u18 Z1087 18),(R u98 Z1948 98),Z2958⟩,⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,(R u98 Z2163 98),Z3491⟩,⟨(R (R Z666 u79 79) u109 109),Z1502,Z2345,Z3907⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2652,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,(R u55 Z1133 55),Z2011,Z2997⟩,⟨⟨Z491,(R Z4127 u109 109),Z491,Z491⟩,(R u82 Z1319 82),(R Z2220 u123 123),Z3633⟩,⟨Z717,Z1529,(R u127 (R u111 Z2414 111) 127),Z3923⟩,⟨Z935,Z1796,Z2732,Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4016,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z985 18),Z1854,(R Z2805 u120 120)⟩,⟨⟨Z345,Z4080,Z345,Z345⟩,Z1197,Z2065,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4148,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1399,Z2257,Z3769⟩,⟨Z791,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2499,Z3944⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,Z1059,(R u34 Z1916 34),(R u55 Z2869 55)⟩,⟨⟨Z391,Z4099,Z391,Z391⟩,Z1248,(R u34 Z2132 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z615 u92 92),(R Z4164 u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3895⟩,⟨Z823,(R u98 (R u65 Z1692 65) 98),Z2604,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4048,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z1958,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3521⟩,⟨Z671,Z1509,Z2367,Z3911⟩,⟨(R u82 Z901 82),Z1763,Z2681,(R (R Z3977 u79 79) u120 120)⟩⟩,⟨⟨⟨Z293,Z4064,Z293,Z293⟩,Z1156,Z2025,Z3004⟩,⟨⟨(R Z509 u66 66),(R Z4131 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1332 82),Z2227,Z3641⟩,⟨Z721,Z1534,Z2435,Z3927⟩,⟨Z951,(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),Z1872,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R Z351 u79 79),(R Z4084 u109 109),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1205,Z2077,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,Z1406,Z2262,Z3799⟩,⟨Z795,Z1646,Z2538,Z3948⟩⟩,⟨⟨⟨Z176,Z4036,Z176,Z176⟩,Z1069,(R u34 Z1924 34),Z2912⟩,⟨⟨Z399,Z4103,Z399,Z399⟩,Z1262,(R u98 Z2148 98),Z3325⟩,⟨Z621,Z1490,Z2332,Z3899⟩,⟨(R Z828 u79 79),(R u98 Z1730 98),Z2624,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4052,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R u111 Z1986 111),Z2977⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),Z2200,Z3559⟩,⟨Z698,Z1514,Z2371,Z3915⟩,⟨(R u82 Z907 82),Z1779,(R Z2694 u120 120),Z3982⟩⟩,⟨⟨⟨Z302,Z4068,Z302,Z302⟩,(R Z1176 u95 95),Z2031,Z3015⟩,⟨⟨Z519,Z4135,Z519,Z519⟩,(R (R Z1362 u31 31) u155 155),Z2231,Z3663⟩,⟨Z778,Z1539,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3931⟩,⟨Z962,(R u34 Z1814 34),(R (R Z2752 u119 119) u125 125),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4009 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u98 Z1837 98),Z2776⟩,⟨⟨Z320,Z4073,Z320,Z320⟩,Z1182,Z2052,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨⟨Z530,Z4140,Z530,Z530⟩,Z1381,Z2240,Z3694⟩,⟨Z783,Z1546,(R u111 Z2465 111),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,Z1894,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R Z378 u136 136),Z4091,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1216,(R Z2116 u109 109),Z3220⟩,⟨⟨Z598,Z4157,Z598,Z598⟩,Z1414,Z2269,Z3824⟩,⟨Z816,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3954⟩⟩,⟨⟨⟨Z187,Z4041,Z187,Z187⟩,Z1076,(R u98 Z1942 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨Z404,Z4108,Z404,Z404⟩,Z1271,(R u98 Z2158 98),Z3417⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),Z2342,Z3904⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4057,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R u111 Z1999 111),Z2992⟩,⟨⟨(R Z484 u2 2),(R Z4124 u109 109),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1303 18),(R u111 Z2209 111),Z3603⟩,⟨Z710,Z1525,(R Z2378 u109 109),Z3920⟩,⟨(R u82 (R Z916 u66 66) 82),Z1792,(R u55 Z2703 55),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4013,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z982 18),(R u98 Z1841 98),Z2799⟩,⟨⟨Z333,Z4077,Z333,Z333⟩,Z1191,(R Z2062 u120 120),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z548,(R Z4145 u120 120),Z548,Z548⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2253,Z3746⟩,⟨Z787,Z1552,Z2474,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R u34 Z1906 34),(R u55 Z2863 55)⟩,⟨⟨Z386,(R Z4096 u120 120),Z386,Z386⟩,(R Z1231 u120 120),(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z612 u92 92),Z4161,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3854⟩,⟨Z820,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3958⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4045,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1088 18),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1280,Z2170,Z3493⟩,⟨(R (R Z667 u79 79) u109 109),Z1503,Z2348,(R Z3908 u109 109)⟩,⟨(R u18 Z894 18),(R u98 (R Z1745 u66 66) 98),Z2664,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z282,(R Z4061 u120 120),Z282,Z282⟩,(R u55 Z1136 55),Z2019,Z2998⟩,⟨⟨Z497,(R Z4128 u109 109),Z497,Z497⟩,(R u82 Z1322 82),Z2223,Z3635⟩,⟨Z718,Z1530,(R u127 (R u111 Z2416 111) 127),Z3924⟩,⟨Z948,Z1798,Z2733,Z3994⟩⟩⟩,⟨⟨⟨⟨Z88,Z4017,Z88,Z88⟩,(R u82 Z997 82),Z1861,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R Z347 u79 79),Z4081,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1199,Z2067,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R Z561 u79 79),Z4149,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1400,Z2258,Z3773⟩,⟨Z792,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2511,Z3945⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4033,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1063,(R u34 Z1917 34),Z2871⟩,⟨⟨Z395,Z4100,Z395,Z395⟩,Z1256,(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨⟨(R Z616 u92 92),Z4165,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1478,Z2329,Z3896⟩,⟨(R Z825 u79 79),(R u98 (R u65 Z1694 65) 98),(R u55 Z2606 55),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4049,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),(R u55 Z1961 55),Z2965⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3524⟩,⟨(R Z694 u142 142),Z1510,Z2368,Z3912⟩,⟨(R u82 Z902 82),Z1764,Z2682,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4065,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1158,Z2026,Z3007⟩,⟨⟨(R Z510 u66 66),(R Z4132 u109 109),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1334 82),Z2228,Z3642⟩,⟨Z722,Z1535,Z2446,Z3928⟩,⟨Z952,(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4021,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1009 82),Z1875,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R Z352 u79 79),Z4085,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1210,Z2093,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨⟨(R Z588 u140 140),Z4153,(R Z588 u140 140),(R Z588 u140 140)⟩,Z1407,Z2265,Z3813⟩,⟨Z796,(R (R Z1653 u92 92) u95 95),Z2539,Z3949⟩⟩,⟨⟨⟨Z177,Z4037,Z177,Z177⟩,Z1070,(R u98 Z1932 98),Z2922⟩,⟨⟨Z400,(R Z4104 u109 109),Z400,Z400⟩,Z1264,(R u98 Z2151 98),Z3327⟩,⟨Z622,(R Z1494 u95 95),Z2333,Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),Z2630,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4053,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z1988,Z2978⟩,⟨⟨(R u65 Z450 65),(R Z4120 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1296 18),(R u111 Z2201 111),Z3560⟩,⟨Z700,Z1515,Z2374,Z3916⟩,⟨(R u82 Z909 82),Z1780,(R Z2696 u120 120),Z3983⟩⟩,⟨⟨⟨Z308,(R Z4069 u109 109),Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),Z2034,Z3016⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2232,Z3665⟩,⟨Z779,Z1540,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3932⟩,⟨Z963,(R u98 Z1826 98),Z2753,Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
