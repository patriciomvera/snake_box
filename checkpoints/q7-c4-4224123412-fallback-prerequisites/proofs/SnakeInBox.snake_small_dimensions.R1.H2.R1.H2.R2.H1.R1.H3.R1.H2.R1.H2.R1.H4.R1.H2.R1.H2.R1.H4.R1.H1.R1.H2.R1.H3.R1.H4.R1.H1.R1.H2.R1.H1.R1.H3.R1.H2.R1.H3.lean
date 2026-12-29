import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119857237147676) (lf 90119) (lf 90119)) (lf 1482915) (lf 14430036103) (lf 110016382146554406048989228)) (node (node (lf 13758734477) (lf 128655343566906) (lf 13758734477) (lf 13758734477)) (lf 3288702989) (lf 7583965261) (lf 1900760)) (node (lf 1237015) (lf 102816485367955) (lf 999917878962176150) (lf 3309875)) (node (lf 837755303000948874) (lf 35738222026797) (lf 53332555800657) (lf 3342691))) (node (node (node (lf 1543626759) (lf 548899) (lf 1543626759) (lf 1543626759)) (lf 12282306727) (lf 14564335817) (lf 1974385)) (node (node (lf 14027071631) (lf 786499) (lf 14027071631) (lf 14027071631)) (lf 26941189349415) (lf 133605092925651) (lf 3482023)) (node (lf 118209782145171) (lf 3825639445) (lf 119311441666201) (lf 3473729)) (node (lf 103914386137229) (lf 106115557187741) (lf 1876195) (lf 3457393))) (node (node (node (lf 13356032135) (lf 100067235512366) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 129207314768011) (lf 7852679219)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 5973385237) (lf 3293467)) (node (lf 119307280507029) (lf 3691405335) (lf 121510733439179) (lf 3195211)) (node (lf 4362346525) (lf 1441187618644951072) (lf 127558517047462) (lf 3375485))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 15906480331) (lf 68727329169461)) (node (node (lf 14161207443) (lf 1876092) (lf 14161207443) (lf 14161207443)) (lf 16174686381) (lf 5973401671) (lf 3326245)) (node (lf 6107144219) (lf 33539064422427) (lf 68725718605853) (lf 3391835)) (node (lf 811043) (lf 827477) (lf 1630362445917470794) (lf 119856968712216)))) (node (node (node (node (lf 9518817198302440800262) (lf 128653330300956) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 5973286983) (lf 130307900154029)) (node (node (lf 122891) (lf 12885450816) (lf 122891) (lf 122891)) (lf 11879686315) (lf 62128917192781) (lf 1711436585126035516)) (node (lf 5838675991) (lf 133603213631667) (lf 1777753) (lf 3522871)) (node (lf 981886983751221386) (lf 68723570860077) (lf 1585320401323032608) (lf 3342697))) (node (node (node (lf 4764917767) (lf 14630469667) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 15638012041) (lf 1657386792259289136)) (node (node (lf 14027071629) (lf 1015875) (lf 14027071629) (lf 14027071629)) (lf 1360113478899384334) (lf 133605361377491) (lf 3424519)) (node (lf 963870385950048390) (lf 12685058227) (lf 977398781112287384) (lf 3178821)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 16040927459) (lf 3391859))) (node (node (node (lf 10268778631) (lf 117659421818926) (lf 10268778631) (lf 10268778631)) (lf 15637749897) (lf 128657491845258) (lf 13651113095330339110962)) (node (node (lf 3422740499) (lf 827488) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 14832804051) (lf 3522845)) (node (lf 119307817394325) (lf 100617260679318) (lf 999920078253867210) (lf 3408207)) (node (lf 6510092321) (lf 106115489988768) (lf 62129453998121) (lf 3506557))) (node (node (node (lf 11476885643) (lf 15369420854) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 14027432077) (lf 16443662517)) (node (node (lf 7748434236364146507923) (lf 133057014022256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174817457) (lf 12617969311018801217558) (lf 3162411)) (node (lf 6107127827) (lf 1414162721943142426) (lf 53332555702301) (lf 3244381)) (node (lf 1859747) (lf 1876169) (lf 131407411962059) (lf 128653061865496)))) (node (node (node (node (lf 1204363) (lf 11677319203) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 7047094345) (lf 1067481769849749676)) (node (node (lf 11745222795) (lf 12885729344) (lf 11745222795) (lf 11745222795)) (lf 12685025453) (lf 131955422757064) (lf 3187075)) (node (lf 5838659591) (lf 8929043885775664726162) (lf 53332287348761) (lf 3473723)) (node (lf 85837127663781805736280084) (lf 35738221912093) (lf 13060772240729089523746) (lf 3506539))) (node (node (node (lf 10134560903) (lf 15704342563) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 7181279307) (lf 1085498367919587536)) (node (node (lf 14027202697) (lf 15369683030) (lf 14027202697) (lf 14027202697)) (lf 1071953480082866342) (lf 981902380739747986) (lf 3277077)) (node (lf 48932092846101) (lf 16443220149) (lf 50033349713947) (lf 3293509)) (node (lf 2214813711) (lf 851282596235411612) (lf 16040927399) (lf 3162487))) (node (node (node (lf 1138699) (lf 15369355310) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 7315497035) (lf 133605898215603)) (node (node (lf 5570453523) (lf 16241279072) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 16443449557) (lf 3473695)) (node (lf 972865490711134356) (lf 100617260679318) (lf 990912328639266970) (lf 3162451)) (node (lf 10805813401) (lf 680003) (lf 16175145129) (lf 10200834072))) (node (node (node (lf 10537246859) (lf 12214829110) (lf 10537246859) (lf 10537246859)) (lf 8633913991695816810658) (lf 8707854109071898132620) (lf 942135)) (node (lf 10182981059645553156114) (lf 32439284424723) (lf 122610110881991) (lf 3326251)) (node (lf 85232590957988797898440714) (lf 102816351084699) (lf 121510733455517) (lf 3440993)) (node (lf 434217) (lf 1630279) (lf 1071986469458493610) (lf 10469269532)))) (node (node (node (node (lf 1105927) (lf 12482723875) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 14027399367) (lf 16175194287)) (node (node (lf 11879440525) (lf 133053792796736) (lf 11879440525) (lf 11879440525)) (lf 15906349229) (lf 63228026216531) (lf 3293443)) (node (lf 118207768879251) (lf 4094074931) (lf 12691760790363645214744) (lf 3350935)) (node (lf 103914386186389) (lf 68723570745373) (lf 827491) (lf 3285391))) (node (node (node (lf 11208351879) (lf 16241279011) (lf 11208351879) (lf 11208351879)) (lf 3288670217) (lf 99740291233316286277107722) (lf 1085497268139327664)) (node (node (lf 936845489046913160) (lf 14362312790) (lf 936845489046913160) (lf 936845489046913160)) (lf 1071952929991475342) (lf 5973385299) (lf 3277079)) (node (lf 84628054252200188107210760) (lf 3825655859) (lf 1558296054712582170) (lf 3293511)) (node (lf 157232310435854) (lf 35738221944865) (lf 15235342503) (lf 3342711))) (node (node (node (lf 2885902347) (lf 11677958190) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 7315628109) (lf 133605831098546)) (node (node (lf 12013707411) (lf 16108003440) (lf 12013707411) (lf 12013707411)) (lf 12953460911) (lf 16443416725) (lf 3195173)) (node (lf 1269787) (lf 35737953542169) (lf 53332555817037) (lf 3178841)) (node (lf 105563922071704) (lf 696387) (lf 16175145129) (lf 102264782405656))) (node (node (node (lf 112710479093899) (lf 119859250413626) (lf 112710479093899) (lf 112710479093899)) (lf 3288703019) (lf 183623811121166) (lf 16376463576)) (node (lf 99516339658901) (lf 92487031319405306755432466) (lf 122609976631447) (lf 3506479)) (node (lf 120407060603019) (lf 846779546229620890) (lf 121510666272924) (lf 3539297)) (node (lf 827445) (lf 12027664485213765386246) (lf 68726792478797) (lf 102265050841116))))) (node (node (node (node (node (lf 155655) (lf 10469769244) (lf 155655) (lf 155655)) (lf 1417385) (lf 117661167575174) (lf 110016824868412175078228012)) (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 6510223433) (lf 1711436585663037532)) (node (lf 1677910035) (lf 133603213615283) (lf 972895731106496662) (lf 3326259)) (node (lf 981870491076804746) (lf 35738222026781) (lf 53332555735073) (lf 3178857))) (node (node (node (lf 2617368583) (lf 1335363) (lf 2617368583) (lf 2617368583)) (lf 11342766215) (lf 15638077641) (lf 1657386792527921232)) (node (node (lf 14027202703) (lf 15704342595) (lf 14027202703) (lf 14027202703)) (lf 26941189316623) (lf 118211795902611) (lf 3514795)) (node (lf 118209782145159) (lf 7852204085) (lf 14564384921) (lf 3506497)) (node (lf 121508719730829) (lf 103916399665309) (lf 1908965) (lf 3482023))) (node (node (node (lf 22541666164743) (lf 102266258800686) (lf 22541666164743) (lf 22541666164743)) (lf 15637749927) (lf 128657491853515) (lf 64329148555315)) (node (node (lf 1543675923) (lf 131956025983066) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 7852499029) (lf 3375389)) (node (lf 88520954929289) (lf 3691307031) (lf 122610245066955) (lf 3244363)) (node (lf 6509830173) (lf 106115489988768) (lf 130857454583974) (lf 3391869))) (node (node (node (lf 10403045515) (lf 119858981978166) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 13758980237) (lf 13724904574675183108148)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 12953460905) (lf 5973401623) (lf 3162407)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 68725987057749) (lf 3473755)) (node (lf 1368227) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 10201333784)))) (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 7047028807) (lf 132507057627309)) (node (node (lf 3154239495) (lf 117660629778496) (lf 3154239495) (lf 3154239495)) (lf 12684992683) (lf 62128917192777) (lf 1958111)) (node (lf 3691175955) (lf 133602945163411) (lf 53332287348821) (lf 3211577)) (node (lf 1286173) (lf 68723570860061) (lf 1585320401054597152) (lf 3359083))) (node (node (node (lf 4765048839) (lf 14631067738) (lf 4765048839) (lf 4765048839)) (lf 12282290311) (lf 8560262142083443769480) (lf 132507057856721)) (node (node (lf 14027202701) (lf 119861129461846) (lf 14027202701) (lf 14027202701)) (lf 1360112928808026126) (lf 120410953375891) (lf 3178761)) (node (lf 1253401) (lf 12148170901) (lf 1794139) (lf 3195205)) (node (lf 8117414157133615939724) (lf 864795044787683500) (lf 15638225095) (lf 3277173))) (node (node (node (lf 11342651529) (lf 119858445107246) (lf 11342651529) (lf 11342651529)) (lf 1400875) (lf 1679437) (lf 134706483716307)) (node (node (lf 5570224147) (lf 1876064) (lf 5570224147) (lf 5570224147)) (lf 11216124826914795126824) (lf 16443416787) (lf 3359007)) (node (lf 119307280490633) (lf 12282380454) (lf 8191345281055680184474) (lf 3457359)) (node (lf 53328528777241) (lf 12953452704) (lf 1621353596925313064) (lf 3539325))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 15906611405) (lf 16443416757)) (node (node (lf 1220629) (lf 16107143280) (lf 1220629) (lf 1220629)) (lf 8855301943827497320616) (lf 122610110882003) (lf 3195179)) (node (lf 3959644171) (lf 103916399648939) (lf 68725987057693) (lf 3318163)) (node (lf 368675) (lf 1745101) (lf 131407411962027) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (lf 30239724216359) (lf 7047159881) (lf 1080994217999302828)) (node (node (lf 11745222791) (lf 15369502784) (lf 11745222791) (lf 11745222791)) (lf 11879686285) (lf 1728595) (lf 3195139)) (node (lf 5838921751) (lf 8929061900174174208146) (lf 48934106505241) (lf 3506491)) (node (lf 85837127663781805736280076) (lf 68723839311917) (lf 13060808269526108487714) (lf 3539307))) (node (node (node (lf 11208302727) (lf 15704809578) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 7181393995) (lf 1085498367919587504)) (node (node (lf 14027202721) (lf 128657222615126) (lf 14027202721) (lf 14027202721)) (lf 8781442908838841073806) (lf 1089988771796639890) (lf 3326229)) (node (lf 84626873552489231146975240) (lf 16443154581) (lf 1558296054712647754) (lf 3342661)) (node (lf 1812127759) (lf 864795044384964764) (lf 15637995687) (lf 3211639))) (node (node (node (lf 1006739467) (lf 128654538260526) (lf 1006739467) (lf 1006739467)) (lf 58827026554891) (lf 6241787981) (lf 134156727894226)) (node (node (lf 82814444134824463330082835) (lf 1015904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 14564368533) (lf 3490079)) (node (lf 972861642219094152) (lf 35737953558581) (lf 999919527894007962) (lf 3277139)) (node (lf 106113677893785) (lf 811075) (lf 1908937) (lf 10939990040))) (node (node (node (lf 11610988683) (lf 105565599039546) (lf 11610988683) (lf 11610988683)) (lf 8633859947400709554314) (lf 5436432399) (lf 712759)) (node (lf 86321931657363) (lf 63225878470707) (lf 122610110881943) (lf 3359023)) (node (lf 102814874558611) (lf 103366643826858) (lf 121510733389981) (lf 3473761)) (node (lf 827433) (lf 5839069255) (lf 1071985919098699946) (lf 10940022812)))) (node (node (node (node (lf 1006706695) (lf 12483584058) (lf 1006706695) (lf 1006706695)) (lf 96218610196615) (lf 14564270279) (lf 1958123)) (node (node (lf 10805698697) (lf 12885917760) (lf 10805698697) (lf 10805698697)) (lf 15906218125) (lf 63228026183699) (lf 3326211)) (node (lf 100615582834823) (lf 3557187605) (lf 14564384981) (lf 3375425)) (node (lf 121508719730843) (lf 95509714816837451367415836) (lf 860261) (lf 3375473))) (node (node (node (lf 13355835527) (lf 16241680498) (lf 13355835527) (lf 13355835527)) (lf 7046832169) (lf 129207314784459) (lf 1990771)) (node (node (lf 936845490254889100) (lf 14630518874) (lf 936845490254889100) (lf 936845490254889100)) (lf 1450033) (lf 7852433491) (lf 3424537)) (node (lf 84628054252200188107194376) (lf 3825655847) (lf 1558295504352788506) (lf 3342663)) (node (lf 157231907782670) (lf 1441187618913452080) (lf 16040648871) (lf 3449251))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 90068884532266470469812234) (lf 7315496973) (lf 2007157)) (node (node (lf 14161191059) (lf 16241279077) (lf 14161191059) (lf 14161191059)) (lf 16174686383) (lf 9003002018649834406036) (lf 3227941)) (node (lf 1946378259) (lf 35737953443865) (lf 68725987057755) (lf 3211609)) (node (lf 319523) (lf 696393) (lf 15638012073) (lf 105563317338136))) (node (node (node (lf 112711552835723) (lf 12483035194) (lf 112711552835723) (lf 112711552835723)) (lf 4094009387) (lf 183623408467982) (lf 1999080)) (node (lf 117108525703317) (lf 102816619602099) (lf 118211661586583) (lf 3522863)) (node (lf 120409073885339) (lf 102816283967642) (lf 121510263619740) (lf 3162467)) (node (lf 10773348927599370633250) (lf 14430052551) (lf 68726792478765) (lf 105563585773596))))) (node (node (node (node (node (lf 286727) (lf 10469810204) (lf 286727) (lf 286727)) (lf 1482921) (lf 1646665) (lf 132507057873101)) (node (node (lf 918828892453707914) (lf 133053390143546) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 7583965257) (lf 1711436585663037500)) (node (lf 1677910023) (lf 133602810945683) (lf 999917878962077846) (lf 3359031)) (node (lf 981886983818403986) (lf 68723839311931) (lf 1585320401323098192) (lf 3211625))) (node (node (node (lf 4764852231) (lf 14362001443) (lf 4764852231) (lf 4764852231)) (lf 100617059360903) (lf 14027399305) (lf 1657386792527921200)) (node (node (lf 14026907785) (lf 16107044931) (lf 14026907785) (lf 14026907785)) (lf 1360113478899417126) (lf 133605361361107) (lf 3547567)) (node (lf 819738705199775878) (lf 4094074901) (lf 14564368537) (lf 3522881)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 1941733) (lf 3506545))) (node (node (node (lf 40133852209159) (lf 105564793733166) (lf 40133852209159) (lf 40133852209159)) (lf 11879653513) (lf 119860459298954) (lf 64329148424243)) (node (node (lf 1812111379) (lf 133055537627226) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 7852433429) (lf 3391773)) (node (lf 119307817394327) (lf 11437233557518980268054) (lf 122610245066907) (lf 3342667)) (node (lf 4362346521) (lf 12953551024) (lf 130857051930790) (lf 3416479))) (node (node (node (lf 11476787339) (lf 12214599734) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 14832771277) (lf 13724936101521842143284)) (node (node (lf 14161240211) (lf 133056611369066) (lf 14161240211) (lf 14161240211)) (lf 132504104607913) (lf 5839151127) (lf 3211559)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 53332555767837) (lf 3490139)) (node (lf 1400995) (lf 1679561) (lf 1630362445917274154) (lf 10201374744)))) (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 4899528713) (lf 1080994218402152652)) (node (node (lf 122887) (lf 119859653066816) (lf 122887) (lf 122887)) (lf 11611234445) (lf 16174948557) (lf 1949918)) (node (lf 5838659603) (lf 133603213598867) (lf 48934106603545) (lf 3359035)) (node (lf 51131384569883) (lf 35738221977629) (lf 12986944727638820388896) (lf 3391851))) (node (node (node (lf 79187223900077411688054791) (lf 786467) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 6715398561535624495238) (lf 1663051) (lf 132507057660081)) (node (node (lf 11879587977) (lf 14362083414) (lf 11879587977) (lf 11879587977)) (lf 97318524510351) (lf 133605092909203) (lf 3326217)) (node (lf 31337759301653) (lf 16443154611) (lf 51133398278219) (lf 3227973)) (node (lf 8117414155484147122316) (lf 864795044787683484) (lf 15638225063) (lf 3309941))) (node (node (node (lf 13490135177) (lf 11677728814) (lf 13490135177) (lf 13490135177)) (lf 58827026571307) (lf 5436448843) (lf 134706483716275)) (node (node (lf 3422773267) (lf 15704342624) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 14295916693) (lf 3408159)) (node (lf 720660063086346376) (lf 12282380438) (lf 999920078253867162) (lf 3490127)) (node (lf 53330676293661) (lf 581699) (lf 1974505) (lf 3383707))) (node (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 14832738445) (lf 1103514964915290292)) (node (node (lf 29138736029715) (lf 16241361010) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 119311441748167) (lf 3244331)) (node (lf 6107127819) (lf 103916399648923) (lf 68725718556701) (lf 3375457)) (node (lf 434211) (lf 1876173) (lf 1071986469458690250) (lf 133051108442136)))) (node (node (node (node (lf 1335443) (lf 12214255651) (lf 1335443) (lf 1335443)) (lf 30239724199943) (lf 5973286921) (lf 16175194347)) (node (node (lf 95667109314694) (lf 128655746220096) (lf 95667109314694) (lf 95667109314694)) (lf 15906250925) (lf 50033618231379) (lf 3227907)) (node (lf 84023517546404981246148614) (lf 1482805) (lf 53332287332377) (lf 3522875)) (node (lf 121506840682651) (lf 68723839311901) (lf 16309379299) (lf 3244397))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (lf 7046766631) (lf 6107521035) (lf 1085498367919390896)) (node (node (lf 792721504878035080) (lf 131955757547606) (lf 792721504878035080) (lf 792721504878035080)) (lf 1071953480082866318) (lf 1089990970819895442) (lf 3162391)) (node (lf 84628054144109948558278664) (lf 1098981675319574676) (lf 12765561280206010400794) (lf 3162439)) (node (lf 157232310468630) (lf 1581121) (lf 16040878279) (lf 3252619))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 58827831861259) (lf 7315529805) (lf 134156727894194)) (node (node (lf 10134659219) (lf 15705350250) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 16443482325) (lf 3522847)) (node (lf 972865490711134344) (lf 35737953558569) (lf 1810525) (lf 3359063)) (node (lf 12953329821) (lf 598083) (lf 1908905) (lf 95667712540696))) (node (node (node (lf 13758472331) (lf 12482797626) (lf 13758472331) (lf 13758472331)) (lf 8633913990596238000266) (lf 183623811153990) (lf 205616325509174)) (node (lf 117108257235091) (lf 63225878437907) (lf 119311441649815) (lf 3408175)) (node (lf 120407060603027) (lf 103366643826842) (lf 121510666338508) (lf 3490145)) (node (lf 434221) (lf 4899528711) (lf 1941613) (lf 95667980976156)))) (node (node (node (node (lf 2617319431) (lf 12885426211) (lf 2617319431) (lf 2617319431)) (lf 11745435815) (lf 15638012103) (lf 16040943791)) (node (node (lf 14026924169) (lf 14362001475) (lf 14026924169) (lf 14026924169)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3350935)) (node (lf 118207768879239) (lf 7852171315) (lf 119311441764505) (lf 3408193)) (node (lf 103914654638221) (lf 106115557187765) (lf 893029) (lf 3408241))) (node (node (node (lf 11208417415) (lf 1015843) (lf 11208417415) (lf 11208417415)) (lf 3825541129) (lf 120410282221707) (lf 7852679267)) (node (node (lf 936845490254889096) (lf 14630559834) (lf 936845490254889096) (lf 936845490254889096)) (lf 35737416622125) (lf 6241853525) (lf 3522841)) (node (lf 88520954929301) (lf 3825655831) (lf 122610379350227) (lf 3424585)) (node (lf 1318945) (lf 1441187618913452064) (lf 130857454813382) (lf 3187075))) (node (node (node (lf 10403029131) (lf 105565330604086) (lf 10403029131) (lf 10403029131)) (lf 102816082665643) (lf 14027432139) (lf 68727329415253)) (node (node (lf 10403111059) (lf 16242221170) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 1761367) (lf 3260709)) (node (lf 1946378251) (lf 11511025036863824265240) (lf 53332555816989) (lf 3277145)) (node (lf 352291) (lf 827465) (lf 1925227) (lf 10201096216))) (node (node (node (lf 11611119757) (lf 12483076154) (lf 11611119757) (lf 11611119757)) (lf 7315234859) (lf 1712209) (lf 1999064)) (node (lf 954862087250813074) (lf 100617462112403) (lf 122609976533143) (lf 3326257)) (node (lf 120409073868947) (lf 1548349) (lf 14967070935) (lf 3195235)) (node (lf 1384611) (lf 118210990497927) (lf 68727060930637) (lf 10469531676))))) (node (node (node (node (node (lf 548871) (lf 15369207836) (lf 548871) (lf 548871)) (lf 1876137) (lf 5436416071) (lf 132507057873069)) (node (node (lf 1171471) (lf 12483264570) (lf 1171471) (lf 1171471)) (lf 7315234829) (lf 7584096337) (lf 1711436585662906428)) (node (lf 3691192343) (lf 102816619585683) (lf 999917328870719638) (lf 3424567)) (node (lf 981886983818403978) (lf 68723570860085) (lf 1585320401323098144) (lf 3309929))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 12282355879) (lf 15638143177) (lf 1657386792527724592)) (node (node (lf 11879587981) (lf 16241279043) (lf 11879587981) (lf 11879587981)) (lf 1360113478899417102) (lf 133604958691475) (lf 3383707)) (node (lf 963853893275631750) (lf 7852236853) (lf 14564270233) (lf 3547567)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 2007269) (lf 3539313))) (node (node (node (lf 1188989886728839174) (lf 11677491246) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 15637815465) (lf 128656552321162) (lf 7718199347)) (node (node (lf 1812127763) (lf 14630748250) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 14564368595) (lf 3490077)) (node (lf 119307280507017) (lf 100617327796375) (lf 122610245001371) (lf 3359055)) (node (lf 6509830169) (lf 12953551008) (lf 1908841) (lf 3473789))) (node (node (node (lf 13624270987) (lf 12214640694) (lf 13624270987) (lf 13624270987)) (lf 102816082649227) (lf 15906513101) (lf 16443662549)) (node (node (lf 14161436819) (lf 15704490090) (lf 14161436819) (lf 14161436819)) (lf 16174686377) (lf 5839052823) (lf 3326247)) (node (lf 3959644179) (lf 1414163272302936090) (lf 68725987057741) (lf 3539291)) (node (lf 1466531) (lf 1745097) (lf 1630361895557480490) (lf 15369175064)))) (node (node (node (node (lf 1335431) (lf 10469998620) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 5973352521) (lf 1080994218402152620)) (node (node (lf 385039) (lf 12885688384) (lf 385039) (lf 385039)) (lf 15906218155) (lf 16174948553) (lf 3162371)) (node (lf 3691175943) (lf 6863008549520194945170) (lf 53332287348809) (lf 3391803)) (node (lf 51131384569877) (lf 68723839311925) (lf 1859683) (lf 3457387))) (node (node (node (lf 9597689991) (lf 1335392) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 6107537483) (lf 132506789224625)) (node (node (lf 14027071625) (lf 14362124374) (lf 14027071625) (lf 14027071625)) (lf 792729753094504590) (lf 133605361344659) (lf 3424531)) (node (lf 48932092846103) (lf 12685058197) (lf 51133398212635) (lf 3260741)) (node (lf 8117414157133615890572) (lf 864795044787617948) (lf 16040927431) (lf 3342709))) (node (node (node (lf 900812294652502150) (lf 11677769774) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831877675) (lf 6241755211) (lf 134706483585203)) (node (node (lf 5570256915) (lf 16107044960) (lf 5570256915) (lf 5570256915)) (lf 11879702701) (lf 14832836821) (lf 3440927)) (node (lf 7969714099905612644488) (lf 12282282134) (lf 999920078253801626) (lf 3539279)) (node (lf 53330676293657) (lf 614467) (lf 16175145161) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 133053121708086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6862972516324592599178) (lf 15906480269) (lf 942167)) (node (lf 46731190542357) (lf 32439284441139) (lf 119311441748119) (lf 3309867)) (node (lf 6107389979) (lf 103916399583387) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 368681) (lf 125358554317000) (lf 1071986469458690218) (lf 10201563160)))) (node (node (node (node (lf 89070240874630) (lf 12215148598) (lf 89070240874630) (lf 89070240874630)) (lf 10846928731713944436742) (lf 99135754527527676485877768) (lf 1974511)) (node (node (lf 10805698701) (lf 131954281152576) (lf 10805698701) (lf 10805698701)) (lf 12684992653) (lf 63228026200147) (lf 3260675)) (node (lf 100615582834835) (lf 3825639475) (lf 53332287234073) (lf 3326269)) (node (lf 86322065875085) (lf 68723570810909) (lf 1089999767986790562) (lf 3309933))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 3825606697) (lf 7181262859) (lf 1085498367650955440)) (node (node (lf 936836692953890952) (lf 133055269191766) (lf 936836692953890952) (lf 936836692953890952)) (lf 1071953480082833550) (lf 1744981) (lf 3211543)) (node (lf 84628054252200188107210772) (lf 1499191) (lf 1558296054712647706) (lf 3211591)) (node (lf 157232310468622) (lf 35738222010417) (lf 16040878247) (lf 3277175))) (node (node (node (lf 5033287691) (lf 133052584837166) (lf 5033287691) (lf 5033287691)) (lf 90067113590792198824411146) (lf 5436448781) (lf 134156727763122)) (node (node (lf 10403094675) (lf 16107044965) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 14832803989) (lf 3178789)) (node (lf 972865490711117960) (lf 35737953558553) (lf 53332555817045) (lf 3424599)) (node (lf 12953329817) (lf 630851) (lf 16175145161) (lf 100065759117336))) (node (node (node (lf 95118293049483) (lf 117660227125306) (lf 95118293049483) (lf 95118293049483)) (lf 1417261) (lf 183623811153934) (lf 16443580633)) (node (lf 99516339626131) (lf 92487031301390908245950482) (lf 122609976631495) (lf 3457327)) (node (lf 102814874558603) (lf 103366643761306) (lf 121510666338460) (lf 3514795)) (node (lf 827437) (lf 5839052807) (lf 68727060930667) (lf 100066027552796)))) (node (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 13490512009) (lf 1958063)) (node (node (lf 11879587983) (lf 14630469699) (lf 11879587983) (lf 11879587983)) (lf 1433647) (lf 120410953392339) (lf 3449251)) (node (lf 118209782161559) (lf 4094107701) (lf 14564384969) (lf 3440961)) (node (lf 121508719763613) (lf 106115557187757) (lf 958565) (lf 3441009))) (node (node (node (lf 13355901063) (lf 1335420) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 129206375243915) (lf 7852679251)) (node (node (lf 936845490254872712) (lf 15369715802) (lf 936845490254872712) (lf 936845490254872712)) (lf 62125695688749) (lf 7852466261) (lf 3244315)) (node (lf 84122774184073) (lf 3691405351) (lf 122610379350171) (lf 3162443)) (node (lf 2214830105) (lf 1441187618913386528) (lf 130857454813350) (lf 3219847))) (node (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (lf 96218878664843) (lf 14832738507) (lf 68727329415221)) (node (node (lf 12013723795) (lf 1015909) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 5973401683) (lf 3309861)) (node (lf 3959660571) (lf 1531963) (lf 68725718605909) (lf 3359067)) (node (lf 417827) (lf 827469) (lf 59930564976683) (lf 117657945423896))) (node (node (node (lf 13758603405) (lf 15369453626) (lf 13758603405) (lf 13758603405)) (lf 4094042157) (lf 6510223437) (lf 16376463576)) (node (lf 954862087519248530) (lf 133602945179827) (lf 999917878962176198) (lf 3162419)) (node (lf 120409073868939) (lf 35738222026805) (lf 14967062742) (lf 3309923)) (node (lf 1417379) (lf 13490512007) (lf 68727060930605) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfba477c48708e9 0x1f3436548f18842 0x6d447ac71b11e7 0x23e63e6871a91ef) (w 0x1c9247dc16f0369 0x1a8c39147258d4a 0x21ea47ec6d30782 0x16542de48ff82de)) (q (w 0x148629083ee9203 0x162a481c7cd0de5 0x23cc3b649058392 0x1c32484c1b9120f) (w 0x23e4379470d8f9a 0x243622e88f09217 0xfba487c7cd0f35 0x1a9436a491188e2))) (q (q (w 0x1cb43da87949227 0xae2301c3e30c06 0x92c1bb491584d2 0x6dc1538159122f) (w 0x246635386cb0de6 0x46c48dc225069d 0x247e481879a923b 0x1b42490c2c50781)) (q (w 0x202a491c6f70f46 0x4041a649258706 0x24a60b781b6924f 0x944153492b8392) (w 0x79c1868016925b 0x1b5c3de86fe925f 0xeea37fc1fb05ee 0xb443194931870a)))) (q (q (q (w 0x17d42fb88c30c32 0xad403385f09267 0x71c08381b8926b 0x24e6386871a926f) (w 0x7241c283bd06c6 0x1da43da872c9277 0x16fa2b7c56f07c6 0x185c2e68769844e)) (q (w 0x24f644b884510ba 0x6e249fc5230d01 0x1dba4a0c3bf11ea 0x16244a1c7c30f8a) (w 0x251e4138016928b 0x1dd24a4c6a70f81 0x2536391894b8eee 0x1e8c3a5494f8b12))) (q (q (w 0x1d363bb874c8e97 0x1a7c38349518df2 0x1c1e4a486ca8d3f 0x1c724a4c9070b11) (w 0x5a4a9c7c30f8a 0x1d7a4aac17502f2 0x25663b689578f9a 0x1c3a4adc6a30e25)) (q (w 0x257e366895d8f8a 0x21e24adc95b0ec9 0x5a4aac81b12aa 0x5cc0bb882b9056) (w 0x1f024aac95502f6 0x20fc00b496192ae 0x207e40f801692c7 0x5a417c82f002d))))) (q (q (q (q (w 0xa441d8481b9036 0x1cca4b2c3c70796 0x259e37083e30d3a 0xac2290c51d0a41) (w 0x12a427f4969844e 0x1bde35086f692d7 0xaa24b6c7210552 0x612379c6a70de6)) (q (w 0x1c120c2c1870022 0xbb41b241878f9a 0x1d5e3dd87568e0b 0x1b2a3aac7cd0ea9) (w 0x1a943d346cb921e 0x374094496f8c52 0x25ce339885c92e3 0x205c00b49759116))) (q (q (w 0x25de35286fa902f 0x21c24bcc2cd0791 0x89c1a8497b8ce6 0x1d563aa876c92fb) (w 0x1b4a3e1c7c50f85 0x148c33e497f8d46 0x260e121820e9303 0x7ec38587bf0db1)) (q (w 0x1a8c3ba85888e17 0x261e166820e930b 0x1b4c15486a30df1 0x22c4413820e8d47) (w 0x209e39483e28da7 0x20fe470883f041d 0x1a760fd869d0dc1 0x1b861f183210e66)))) (q (q (q (w 0x261a470c0630571 0xa241b9498785a6 0x260a4c4c39f078a 0x19f434085a70cd2) (w 0x1a41b9498383c6 0x25341df498b86ea 0x263e2558500931b 0x17c24c8c2690561)) (q (w 0x19bc44c499384d2 0x16542f749959116 0x26664b683be932f 0x1d1a4cdc227056d) (w 0x267e3b6899d8f9a 0x1f143b049a188f2 0x26962e688ea9347 0x11e44d3c74b0da1))) (q (q (w 0x26ae2e688b49353 0x26b60f181e70695 0xd2a4d4c9a90371 0x89c4c389af8652) (w 0x187c2e14987935a 0x89c15c49ad844e 0xe141c1880e9363 0x26d647e81b89367)) (q (w 0xdda1aec70b06b9 0x1c2e345826711c2 0x3fa470c813002d 0x15cc0d349b78656) (w 0x200c0b088ba9373 0x16842d386529377 0xaa449181b8937b 0x27062518500937f)))))) (q (q (q (q (q (w 0x270e1ce82fb06e5 0x27162d185a70cf5 0x271e08b83070699 0x272621084270c6d) (w 0x165a4e5c6a10f41 0x22ea4e6c06b0be2 0x273e40188d30ac2 0x274614582990be1)) (q (w 0xd9a3e6c7cd0f15 0x18924e9c38b04a2 0x19405a49d5923e 0x23e43c549d780be) (w 0x276e183837493b3 0x1f024eec9530779 0x18d447449df8f9a 0x169430849e188fa))) (q (q (w 0x27963de868e93c7 0x279e0fd80090dae 0x1ea24f4c24d04a6 0x94415547a98f8a) (w 0xa9c48583be93d7 0xd26176834893db 0x1a3e348868f0011 0x1a46353878b0bc5)) (q (w 0x9d23c5c7c30f39 0x1f1437a49ef8512 0xec41e2470f8e1e 0x1a96352871493e3) (w 0x17ca38ac70d0f81 0x17ca4f9c06900d6 0x1d1a4fac06500ce 0x1a843904747921e)))) (q (q (q (w 0x275415346a18f42 0x243e0be854c8f43 0x1c444eac7a30f1d 0xad24fcc5e713ef) (w 0xd924fdc28b0522 0x9442f249fd85e6 0x17944fb836693ff 0x1e363e2878c93ef)) (q (w 0xa9a500c2d5056d 0x1ef43a8491f923e 0x1ef439f47518e52 0x280e2fb86888e7f) (w 0x189a502c4a90aa5 0xe2c3fd4a078bee 0xf402085069413 0x283626783ee9417))) (q (q (w 0x283e2e3865b0cf1 0x1a02508c5c70d01 0x247c3134a13848e 0x1bee4b786fa942b) (w 0x1a223e9c7d3002d 0x1ca2353c6a70f82 0x25be1f1800913ca 0x279617782f113cd)) (q (w 0xd420fec1fd002d 0xc241bd4a178612 0x286e1cf83769433 0xf1a4b3c96703f5) (w 0x22ca50ec3cb0522 0x106c2014a1f8c36 0x26364c685869443 0x15de2bb83eb0af1))))) (q (q (q (q (w 0xd322bcc7770f49 0x12a42804a238612 0x289e26a8652944b 0x2e2514c4a50a9a) (w 0x265a515c46508da 0xb6415a49978c36 0x28be4838586945b 0x5642aa8a31836a)) (q (w 0x117c2a64a338a92 0x4240da4a358aa6 0x28e61848658946f 0x25ba51dc7c50d99) (w 0x194a51ec42f086a 0x257c1b34a3f8b2a 0x290e0af8a371483 0x15342a4806b088d))) (q (q (w 0x291e1ca83bc948b 0x1d7a308c46b0c21 0x136a353c5330d4e 0x161226dc4fb09ea) (w 0x29262438477133e 0x13a525c5f70bc1 0x18da20fc035083e 0x293e3458a4d8b9a)) (q (w 0xf1a528c4e30b0d 0xe144384a5383a6 0x1d8651d876094ab 0x28ee0b7853911f6) (w 0x295e21981610a71 0x18dc31882950c21 0x1e3c3d187628c23 0x1e3e21985e70a66)))) (q (q (q (w 0x87400b825f041d 0x182c1f747a38452 0xdca52cc9c90c66 0x162a52dc32d0662) (w 0x297e0db8a5d920e 0x1112530c15f0369 0x13a531c3ef093e 0xbe05f80bb005e)) (q (w 0x161a532c55b0a71 0x29a629b8a6792b2 0x19522bcc5790ee9 0x267c23a47758612) (w 0xba44224a6b8b16 0x29be52e81b494db 0x29c6333851b0cf9 0x1ba539c4870c45))) (q (q (w 0x17442df4a7580e2 0x199c3294a778442 0x29ee10f834e94f3 0xf8a53ec3a114a5) (w 0x165453c47338e66 0x2a06326834a94ff 0x1622541c9530d11 0x9b44974a8588fa)) (q (w 0xc3c008826e950f 0x241e48381b49513 0x2a2e3bc8725148d 0x1c22546c1d70795) (w 0xfc28047098e4e 0x2a2c2c34a8f89fe 0x188c2bc85849517 0x2a4e1b988429523))))))) (q (q (q (q (q (q (w 0x23bc54ac7470c45 0x14243404a97890e 0x2ea54dc5c71533 0x2a7604381bd0576) (w 0x2a4254fc4870c4d 0x2a1c5444aa1890e 0x16f42df80410442 0x17cc196820f0baa)) (q (w 0x165430d86530cb2 0x29fc1f784610c12 0x1622544c8511026 0xe145494aa392b2) (w 0x1ef43944a9386fa 0xd32394c3e30ef6 0x186c3464aa581c2 0x2aa62ea8680954f))) (q (q (w 0x19a41f78609041d 0x2aae554867d0996 0x44556c26f0be5 0xfbc25884610c12) (w 0x16f42e38aa0955f 0x3845114aa189ee 0x186c2ca84b1155e 0x2abc2638aaa955f)) (q (w 0x2a8442486731082 0x2144409852b0ab6 0x186c2ca8a890bea 0x175411085be9543) (w 0x19a417f8654955f 0x2104557820f1563 0x21241f786730c12 0x214440984a9094a)))) (q (q (q (w 0x2ace30d85951512 0x213455085091555 0x2a9c559884b10b2 0x215454488511026) (w 0x1cb639683e29543 0x2aae311878b0d05 0x2ace2df80410805 0x173433c4ab58b7a)) (q (w 0x2ab62228aac956f 0x2c201822d0b89 0x83c17f8303155a 0x186c2ca8ab50ba2) (w 0x129425084cb0caa 0x2a84303860507de 0x165454488511026 0x2a860b783689513))) (q (q (w 0x2ab633482ff0cad 0xf8a55cc16f0a71 0x123431a47318e62 0x2af630a868c9577) (w 0x1c9c08086d50371 0x2afe14486348dab 0x162a3a8c75107c5 0x7245364ac19342)) (q (w 0x2b0e292867c94db 0x154a3b2c7770ec9 0x23e43af4ac582fe 0x1b4222475f877a) (w 0xdd247cc5ef0bda 0xa2c1374ac78742 0x1c543434ac986d6 0x210c422838506c6))))) (q (q (q (q (w 0x83c1448265078a 0x92c42888130baa 0x2b2e19682ed0cb6 0x5c554830b0459) (w 0x16fc55a804109e2 0x21642ad8acb0b7a 0x19640368ac90ca6 0x212c4268813132e)) (q (w 0x214453f83ef0876 0x186c54485950bda 0x18c2409c61b0d1a 0xfc423c4a7f8b9a) (w 0x2b2e1ab83c09593 0x2b361a6803d0695 0xc4a4dbc0d9136d 0x78c116431383ce))) (q (q (w 0x19b62d3866c845b 0xc422cbc1e90b2d 0x794137431183ce 0x9c60f2827084df) (w 0x9ca13ac1e504e9 0x79c187427383ca 0x184e2d28612861f 0x183a306c5a50c19)) (q (w 0x15f4502460f8b4a 0x27be0f289ee940b 0xfe212cc1dd04b1 0xf3c21c43f9879a) (w 0x96e0ee825a8873 0x19922e5c59b0b95 0x167c33146658b3e 0xbe60ef82f88cc7)))) (q (q (q (w 0x180217bc1df05ed 0xf4424e46018b3a 0x95e0ee8256893b 0x164a10bc1db042d) (w 0x7842c8459383c2 0x164608d8a7a83c3 0x1e8a37fc1df0dfd 0x7a44e647a383ca)) (q (w 0x27a60ee89e8939b 0x2251ec3cf1479 0x1a6c00446998d32 0x1a4e34980088d37) (w 0x2234ac6950011 0x1aa401640098d2e 0x34e35780d2805b 0x7ea34bc6d703f5))) (q (q (w 0x1b6c0fd46a98db2 0x1b5e36e81fa8d5f 0xf8a0fdc6df03f5 0x1cbc1f146d98e56) (w 0x105e39e841687c7 0x19d236dc7b70ce9 0x1ee433a46dd8f66 0x19d63d886748dbf)) (q (w 0x1aea362c7c50d89 0x1eec01646bb8f76 0x34e3dd80d2805b 0x1b1a20bc7bb082d) (w 0x1c9c35e46c78eee 0x1b2639386c88d7b 0x1cd2393c7bd0ef5 0x1ef435a472b8f7a)))))) (q (q (q (q (q (w 0x1b8e3de86e28d6b 0x19d2374c7bd0dd1 0x1efc3be46758f7a 0x1bae3df86ea8e5f) (w 0x1a4a39ac7bf0e81 0x1efc35446938f7e 0x1b663df86d88d53 0x1aba34ac7b50d29)) (q (w 0x1ed439646af8f6a 0x263cc80088e5b 0xf8a36bc7990dad 0x1dac36043e38f32) (w 0x1ce63b587388d83 0x1cc234cc76b0d31 0x1c6435647318ed6 0x1ace38c86b28d5b))) (q (q (w 0x1bc2373c7190dcd 0x1c6437e46f18e32 0x1c0e38c87028dfb 0x1a6a38bc7190e2d) (w 0x78c00b469b8e32 0x806100801683c7 0x5a0f4c1e9002d 0x79c00b41e583ca)) (q (w 0x7fe0ff801683cf 0x5a38cc823002d 0x20dc00b473d9076 0x1dae3f980168e83) (w 0x83a00bc833002d 0x4c107400f801e 0x5600a820e8027 0x782107c3d30b25)))) (q (q (q (w 0x166410741e187a6 0x7862cc81e0841f 0x27322c9c5a10b2d 0x6fc521459780d2) (w 0x1dee4d187488eef 0x79a3bec7150d09 0xef23ccc013001e 0x1a413947b18706)) (q (w 0xdd414582728f67 0x3943dbc37b0f6b 0xd842f247b98022 0x1eee350862686c3) (w 0x1c023dec761036d 0x8441a747018d32 0x1f162648a268f7f 0x1fce32a84cb0cb1))) (q (q (w 0x11ec411c9a7036d 0x20de30b868c9067 0x18c431b829513c5 0x444086869a9077) (w 0xe4c34e49cd8372 0x290e3338ab6944f 0x29ee1fb83f312dd 0x2b3e1c286a1077d)) (q (w 0x189a568c56114ad 0x2a0c1df4ad39396 0x2b5607084b09507 0x1e0256bc0e70961) (w 0x1a2256cc20f0d36 0x1eec1df4adb86fa 0x2b763c586848f77 0x4c00a800f11c1))))) (q (q (q (q (w 0x2b86249865695bf 0xd2a571c24b14b5 0x1842572c67b0b5a 0xaec5414ae78b9a) (w 0x173431886370bea 0x48409188e09507 0xc243da8a1895d3 0x2bae20085068f6b)) (q (w 0x28f2576c7c30d0d 0x2bb43664aef8936 0x17dc21986a695e3 0x2bce3b085368d4f) (w 0xef257ac74b08f5 0x1d1c23a4af791ea 0xa3c3094af98c46 0x141257ec5f315f7))) (q (q (w 0xe40f14aff8202 0x2c0e39887869603 0xa1430087310f2d 0x37403588e08f2f) (w 0x140454785490a9a 0x1a12583c49f160b 0xe7c1e44b098f86 0x17dc3114b0b85be)) (q (w 0x2c3e0ac81b4961b 0x10b4588c1590a9d 0x2c5621685489627 0x140258bc5cd1569) (w 0x196c33e4b198926 0x2c7632d8aaa9637 0x2c7e1e086a10c51 0x2c860b085610a6d)))) (q (q (q (w 0x3f2591c0e71549 0x2c960d781ab01ae 0x2b7a593c03b0a0d 0x1d4424e4adf90a2) (w 0x2ca621985328ea3 0x23bc595c02507f1 0x1612596c48708ee 0x1a6c39d4b2f9296)) (q (w 0x2cb424d8055004a 0x14cc29c88ef08ee 0x10b42994b2d890e 0x165430d84930bda) (w 0x73c1de4b319026 0x2cd62fb86829667 0x2cde1f8849309fd 0x12d259cc8ef0a66))) (q (q (w 0x2cee28284ff01c2 0x16f2300c7950c01 0x1e561fd86170b9e 0x14da59ec32d06e9) (w 0xfec2de4b3f8926 0x100411585c49683 0x11dc59584749687 0x240630d89009657)) (q (w 0x2b625a2c2e90c6d 0x178402a8025019e 0x11d423b85390a66 0x1db44ce89570f9a) (w 0x2caa56cc4330b0a 0x1d4c39b849d07b6 0x9406780090d26 0x11dc29c853300aa)))))))) (q (q (q (q (q (q (q (w 0x1db44ce895708ea 0x16542f640cf8b0a 0x14125a4c61b168f 0x12944094b4b823e) (w 0x2b7a5a6c85107de 0x10ec2f64b4f874e 0x5e44704b518c0a 0x15f42a4854f0956)) (q (w 0x2d561d3801296a7 0x11e423a80570871 0x2d5e23180b680af 0x23825acc12315d5) (w 0x41fc4b5b8956 0x15f42548b0496bb 0x2d7e34e8788960b 0x161a5a6c43b1699))) (q (q (w 0x2d8e3438b619286 0x21c5b2c42d08ed 0xa3c1f2861296cf 0x16545a385f31512) (w 0x196c32a4b698c36 0x171420e85be96d7 0x2d1c22f88f896db 0x10042824b6f8b2a)) (q (w 0xddc194831096e3 0x25240da4b7386f6 0x2dde0bb837696eb 0x5643824b7984da) (w 0x1ee25bdc54d0cae 0x9941bb47b981ce 0x173c41d4b7d873e 0x153a5bfc3e50c2e)))) (q (q (q (w 0xc241a54b81888e 0x2dae2c78b6a9707 0x1eba579caf30369 0x15c41f74b858d3a) (w 0xba41e54b878ae6 0x17cc2358afa9713 0x196c33d4afb8bda 0x1dbc3e186871717)) (q (w 0x2a0e541847d0b12 0x2e3635786ed04b1 0x172a541c5cd1505 0x250c3444b039606) (w 0x2e3e2b5838b0b12 0x16fc2de80410459 0x2b9e30b8ae68083 0x11f42438b9190aa))) (q (q (w 0x2e1c3fa4b9390a2 0x172c12b8405171e 0x178c3c486ed086e 0x18f434e86af1496) (w 0x1a2411d827f0cbe 0x17dc31186270d06 0x1f34408884f10a2 0x1f0c3b989cb0eda)) (q (w 0x2e562aa85890ede 0x2e5e1fd851f0a09 0xfba5ccc5090cf9 0x175c1f74b9b8876) (w 0x147c28d83ee973b 0x2d062e98b40973f 0x16125d0c12316e1 0x2ad25d1c5630a16))))) (q (q (q (q (w 0xfba5d2c5bd0836 0x29ba5d3c5270a4a 0x1f540ac81c70212 0x142426385250aa2) (w 0x2eae33788489753 0x212c42b8aa70afa 0x2ebe2e68680975b 0x23c6267846511e1)) (q (w 0x1a025d8c5d70d01 0x1fd45c38bb38ba6 0x1a1a5dac8510386 0x13fa5dbc3851636) (w 0xfbc1f8843d16b6 0x10b42e385d3152e 0x21445838b530d02 0x7541e34a978afa))) (q (q (w 0x2d6e1c283bc960f 0x16242b58a970fe9 0x15f433888411742 0x2164243866f1092) (w 0x16cc1a74a9790ae 0x47c34085051773 0x2ef60e387d51777 0x1dcc4e58a110c45)) (q (w 0x19c44208bbd152e 0x121c33788490afa 0x2a5e42b8baf10aa 0x12ac5dec1750a99) (w 0x15f45a9843d11c2 0x21542fb8a9696a7 0x20da54bc859175e 0xe141df4bbf8afa)))) (q (q (q (w 0x17345df8ba49783 0x214c2c98a970c2e 0x13b458a8a6a9787 0x2c562be850907e2) (w 0x15ac5e2cb8b0d05 0x17041158b530fea 0x188c5cf85c7162a 0x272c3e188491082)) (q (w 0x1dcc3b7866f0ce2 0x142442c88510b16 0x148c5d54b53890e 0x17dc5a981c70faa) (w 0x215c54b8bc310aa 0x212c42c88530b26 0x215254bcbad109a 0x2e4c5d78bb5172a))) (q (q (w 0x2d4e42c885310ae 0x1f540e38b951721 0x2e4c33788490a46 0x2144478885910a6) (w 0x2eb454b885716a6 0x16f254bc84d1096 0x19bc42b4b538b8e 0x276e4ed88e09723)) (q (w 0x140a5cac47d149d 0xd3c2658bab8b66 0x2eb608f86810cfa 0x272c3418a0f0c45) (w 0x283e3b787c30ee6 0x4841be8b7911c1 0x18fc28186870246 0x2ed633888410926)))))) (q (q (q (q (q (w 0x210a5e1c66b0cf9 0x5bc1f887f5176a 0x14cc29c88ef02c2 0x1db44ab899d0ab6) (w 0x140a5dac76f0f86 0x6d429b81010926 0xe8c17d8374978f 0x210c1328adf1793)) (q (w 0x5640b0816f0fea 0x17c42f685ab178e 0x1a042ea8bb5085a 0x244c4ab8a0f0bea) (w 0x156c2c487790eda 0x121c33888410d16 0x215c42c8a9710aa 0x2f1e198866c976b))) (q (q (w 0x1fd45d6867d14a6 0x7240e187d5108a 0x19c44208bb5038e 0x2a9c5c88849175e) (w 0x5525c8c857109a 0x2b3c3144bb58096 0x18f43e68a4a959f 0x17dc3118aab0f36)) (q (w 0x171c2e68855090e 0x156c429843310ae 0x283c2c44bcb952e 0x1a025e7c5f7179b) (w 0x2e4442688591796 0x2bbe24b8aee9723 0x4e409a831f01e1 0x2f4608081610362)))) (q (q (q (w 0x6c40d983b70271 0x1a1c1be83c5108a 0x11d4596863f081a 0x211c5248a650a66) (w 0x1de435e866f1022 0x1f0c3b68957133a 0x156c24385850ede 0x16b41a74b2d8576)) (q (w 0x2a9c27985ed17a7 0x272c3148b2d085a 0x161454887730bea 0x173430d8855090e) (w 0x156c28485c71796 0x1f543388841152e 0x215c33788490a46 0x10345e84b2d9722))) (q (q (w 0x141c34386b1104e 0x125c24d80090d1e 0x9402a84930c7e 0x11dc532853307e2) (w 0x26744ab87c308ea 0x1de43b6876f0d7a 0x2044423884f0b0a 0x1ac633788490ab6)) (q (w 0x210c27a82fb0699 0x164c4c683850b7a 0x181415d82e715be 0x1424318863705c2) (w 0x21140e78851173e 0x148c3ea8617168a 0x11f424388551797 0xdf45bc89da97a3))))) (q (q (q (q (w 0x18fc3fa88430d0e 0x8ac0b0816f02b2 0x170c53285330b26 0x1ac434584f10b7a) (w 0x19c4420866f1092 0x1f0c3b6895710ae 0x14242ad85850ede 0xfd42e484168d63)) (q (w 0x1a5439686af008a 0x17fc1c382590dda 0x14c4341868706d2 0x18fc24b849b0c8e) (w 0x10cc4088847109e 0xe144c64045886a 0x88417d8ade87eb 0x994574834f069a))) (q (q (w 0x17d456d441784da 0x17c221ac5f106ee 0x1a0c42185f5082e 0x19bc424863f008a) (w 0x186c21686711082 0x10d2022c43310a6 0x5640b78843082e 0x12345e544178c36)) (q (w 0x105c29b804510aa 0x1ac4216843310a6 0x1dc435289570f86 0x16143bc876d0ede) (w 0x112c3ea8b2d17a2 0x21244208b9f0a46 0x21442ad866f0ce2 0x2e442848857152e)))) (q (q (q (w 0x105e4ac8538808b 0x116426804510b1 0x16f221ac03f1441 0x1dbc2c2449789e2) (w 0x2cc442a89a3090e 0x14242ad8a890b9a 0x10ec5a44531884e 0x131c1f785311096)) (q (w 0x214421388131512 0x2e9427688128a63 0x24042ca861b0836 0x1622298c0450a62) (w 0x1dbc23b8629153a 0x118c22e874b1396 0x10b447c87631346 0x2da45448b31090e))) (q (q (w 0x186c2e685d310aa 0x21642ad852b0b2a 0x11f431a45c98b8e 0x1dc6334867c8d63) (w 0x11f4409c2e10c69 0x17262e480449087 0xdca4edc9dd0d0d 0x1024eec30904ca)) (q (w 0x17243404a899552 0x2da22e4c8590a62 0x2a5e2e685d3169a 0x1a0254ec4af0cb1) (w 0x14c42e4884b152e 0x14c6022884d10b2 0x172624385f71521 0x1724548c5cd10a9))))))) (q (q (q (q (q (q (w 0x14244298a978b8e 0x19a433d4adb8ab6 0xb841738adf15d3 0x121c42a86170c6e) (w 0x204442380cf08fa 0x18da067c0450c76 0xe143af4b2d85ce 0x182c17086388ebf)) (q (w 0x10cc26e80ce8c73 0x2b6c2ad850910a6 0x121c2fb8ad8819f 0xe145414ad98ab6) (w 0x2cc62108b7e95b7 0x2154295857f106d 0x18ec429850915b2 0x33c02288471022))) (q (q (w 0x33e426853110b2 0x255c23b81b10a71 0x188c2c4879b133a 0x10cc24385f7141e) (w 0x171c4298a910ab6 0x2a4625c85328363 0x6c642c81b10d01 0x2b664ce89571671)) (q (w 0x14c442680cf0361 0x198c1ed85ca819f 0x1b5c35487ab0f0a 0x1a2411d832704fe) (w 0x272c3e186270d06 0x17242c287730ede 0x6c631d84870bee 0x15221edc1070369)))) (q (q (q (w 0x21522e4c46b08c2 0x213c0d88b39906e 0x15f428488531022 0x2f120d8c859008a) (w 0x17dc2c2876f0f86 0x2632408c509090e 0xa2453688451526 0x2b7c52c82bb05be)) (q (w 0x19a4326834b0442 0x185c5d2867b0cce 0x114428881110aa 0x216454b86731082) (w 0x33c42581b11092 0x213429888530a12 0x29bc08085068363 0x15340ac8509162a))) (q (q (w 0x121c59c48118afa 0x148c3ea81c71022 0x14a23eac4a90afa 0x2f4c4708ba90236) (w 0x292c216855102f2 0x195c329830b0b1e 0x19dc2138849109a 0x1ca6394820e9023)) (q (w 0x17dc57c8a4b07e6 0x2a4e115834e94db 0x2be64708a978236 0x211452983a9169d) (w 0x20442638529120a 0x1e6c3d287cd1296 0x171c21385d50c46 0x212433988410a12))))) (q (q (q (q (w 0x15542b587f50faa 0x114067884b0362 0x214c2fb884d090e 0x2be429448118a62) (w 0x15341f2817902ea 0x154257cc667148a 0xf940088175088e 0x69a58ac529024e)) (q (w 0xfbc470808302f2 0x149c08b8141028a 0x8841158adf162a 0x2e94326834d0696) (w 0x19ec3338af90d16 0x19cc4208851155a 0x15ac3fa87d51092 0x33c42581b10aaa))) (q (q (w 0x204442680450a62 0xfbc293812695f3 0x23840bc854f087a 0x1a2c1a6834b0456) (w 0x19ec325864f174a 0x214457c84c7095e 0x1f5442486731082 0x6c42aa856b0fea)) (q (w 0x213402280cf1096 0xa4c0d748119022 0x29640a081450522 0x8841158adf162a) (w 0x199c326834d0696 0x21044288aad0cf6 0x173430b8ba50ce6 0x1f54424881110aa)))) (q (q (q (w 0x6c42aa856b0fea 0x213429880cf1096 0x19ea57cc859008a 0x185c5d28af90c96) (w 0x1f5440888550b9a 0x212c426804510b2 0x6c60d88555019e 0x215432985f71639)) (q (w 0x171c5c985cd0b56 0x13fc2aa885910a6 0x2c14254857d0d02 0x171c58d8aaa8fab) (w 0x173442a85f7090e 0xfc32685c49023 0x8ac33e834f0696 0x1a2c0bc817511c2))) (q (q (w 0x10b42aa85490aa2 0x15ac2b387f514da 0x18ec423884f1022 0x2e8c3cd87cd008a) (w 0x17dc31187a51296 0x173442a84870b8e 0x5e456688e0909f 0x3f409e834c94db)) (q (w 0xdf453681ad0356 0x19f432d864f0d0a 0x15542b587f50106 0x17543b8881115be) (w 0xfbc257879d0f86 0x188c42885d3094a 0x215424385c70bee 0x4f6022884f0b9a)))))) (q (q (q (q (q (w 0x1a023fac30906e9 0x21243398841027a 0x214c42c80450faa 0x14c4067884b0362) (w 0x121c5864045909a 0x19a41818656819f 0x9944e88376827b 0x14c603e80b48363)) (q (w 0x1f563298ad70ca9 0x2d02408c39f0789 0x492427c5950c36 0x18141f748518016) (w 0x204e303881290a7 0x6ea42acb870a9d 0x3d4074485982de 0xb1c164869c81eb))) (q (q (w 0x2b5e08981b894db 0x189256fc3170dfd 0x19ec1e285c70576 0x1cc43d6866295f3) (w 0x2c1622f8a0c8f5b 0x198a58ac91311f5 0x12fc3d64b1d970a 0x4842804327864e)) (q (w 0x128453c4b39895a 0x1a241938682969b 0x12bc0be8552864f 0x2da62308630969f) (w 0x20ea5bcc329061d 0xc341bd4b6996d2 0x2e162bc858a96ff 0x9542f34b918c46)))) (q (q (q (w 0x2ea62578bbc9727 0x279a5dec4c70969 0x15e4314425584aa 0x2f2e4978374978b) (w 0xd2a4adc95b06cd 0x41c51d4bd185da 0x2f563de8ad097a7 0x18c25ebc7bd14ad)) (q (w 0x2f1a5ecc3ef08d6 0x13443364bdb89aa 0xf225efc67b17bb 0x92c2f14be185ba) (w 0x2f960b2853697c7 0x2f9e01e80e103c5 0xfd25f4c55b10e1 0x130437043f58ab6))) (q (q (w 0x64411b828108ae 0x15ac54542818326 0xe542b5898c8983 0x156c4a78bc08dc3) (w 0x2fae2ca85f29517 0x1a225f6c24b0569 0x5ac34d4bef8506 0xe3c1de4bf182ce)) (q (w 0xef4191868697e7 0xb0434b4bf5871e 0x5b434c4bf7857a 0x256429a4bf982d2) (w 0xd641de45358b12 0xb040fd4bfb86fe 0xca41bd4bfd857a 0x4c40b4bff86ee))))) (q (q (q (q (w 0x30060078869002a 0x18da5a9c58f16a5 0xb6c31a4c0385b6 0x13442638652980b) (w 0x302612182b0980f 0xad2605c093056d 0x9a41bb4c0d85b6 0x5bc20b8584981f)) (q (w 0x30462ca8c06882f 0x304e2d6862f056d 0x12c260ac2d10569 0x27bc15c4c17898e) (w 0x3942a449ef856e 0x250c3424c198a9e 0x8742df4c1b8b16 0x2b562638ad4983b))) (q (q (w 0x161c60fc9590a65 0x17bc23084449843 0x267c23b44458be6 0x30064348c009847) (w 0xf2a612c1c710c9 0xc341ba4c2785c6 0x30ae0b981a89853 0x107a616c3a7078d)) (q (w 0x107e05b80bb048a 0x30be1d483a71801 0x6ba07bc0f71855 0xba615c1ab01ae) (w 0x30c605f82490852 0x2bf2619c56b0fed 0xfba57ecb470b2a 0x30445d28b47884e)))) (q (q (q (w 0x2a7261ac5950c36 0x195261bc817125e 0xac261cc3030cd2 0xe746004c3b843a) (w 0x38c1b94c3d873e 0x5840db4c3f86ee 0xd5c29187e29883 0x274c38a8a029887)) (q (w 0x2f9c28247158716 0x1bec1544c4589fe 0x281c128891e8df7 0xfbc267854c923f) (w 0xa4419483b2988f 0x312e06f81e69893 0x1964329832d061d 0x313e2fd8684989b))) (q (q (w 0x1962628c4a90cb1 0x314e2548653065a 0x196262ac27b13cd 0x315e2548c53061e) (w 0x2dca62ccb9f0cf9 0x28d46234b7384ce 0x316e113834e988f 0xdf41c2837510ed)) (q (w 0x7940f182b898bb 0x3186147863298bf 0x16f42e282430459 0x310e621886498c7) (w 0x170a632c70f06c5 0xfec1f74c67884e 0x281c2bc858c98d3 0x196c56e86248b1b))))))))) (q (q (q (q (q (q (q (q (w 0x2b76340867d0b8e 0x196c635c5090cf1 0x2b2e1628aca98db 0x2042485c90b0549) (w 0xa643094c6f85be 0x319663282aa98e3 0x31ce01c803b0b89 0x141c28083fb188d)) (q (w 0x31d64e483ee988f 0x2b1425984c90a9d 0xd8c1088bd098ef 0x2f464bb86a5054a) (w 0x16fa63cc0e10cad 0xe1c1b14c7b8b9a 0x17c44604c7d85de 0x214e4e4885298ff))) (q (q (w 0xc3c1068b470cf5 0x17bc23085f2968f 0x1e8616287a088c3 0xeca5c8c4871721) (w 0x162a640c1a70796 0x318a611c4871846 0x320e137800b1442 0x3216441815f1015)) (q (w 0x161a643c6731159 0x19cc4d54c898ad6 0x322e2e38c871722 0x21b4646cb9110c9) (w 0xd40a681bd1916 0x79c11485c5007e 0xc0c1958c8304d6 0x171c2ea85290f32)))) (q (q (q (w 0x16942fa860907ca 0x2d2457e85f3174a 0x186c27587d50a86 0x195432980e7154e) (w 0x26d257ecc070a12 0x176c33d4c83820e 0x9942d2879907de 0x2d1c2f685f31872)) (q (w 0x13ac3ea8b510a86 0x301c57e8abd0c2a 0x176e32a865301ce 0x2bf643186731155) (w 0x11da2edc5db0cf9 0x31c41bb4b47890e 0x1bba638c4610bde 0x2262645c2570d32))) (q (q (w 0x3c39e4c8f85b2 0x3a648c8dd0026 0x206a649c2d3059a 0x325643f8013001e) (w 0x11da64bc61f0569 0x78c1584c998ef6 0x326e009800f03ca 0xad415880631601)) (q (w 0x325600a8c949603 0x326a64ecc3f1601 0x32741bb4c9b802a 0x207a64fc25d193b) (w 0x224c0078013002a 0x328e1678b009943 0x18dc652c46713c5 0xa2c1ba4ca78c66))))) (q (q (q (q (w 0x39c2a94ca986f6 0x32b65b684029957 0x16fa657c5950b89 0x13242584cb18b2a) (w 0xae413089ee9967 0x156c2ae880e996b 0x32e630b89c8996f 0x32ee43d855d0ff1)) (q (w 0x11da65ec43308e9 0x28d42234cbf8866 0x2bd43b14cc18aa6 0xd4257ac53307e2) (w 0x18742224cc3844a 0x331e30d85c2998b 0x32dc400856b118d 0x332e1ce83c69993))) (q (q (w 0x99c666c0910569 0x33161348cc4999f 0x2b8248ac61d1229 0x33244e74ae18cb6) (w 0x30a40728656939f 0x334e1348ca699a3 0x33562808a8f0249 0x335e6398229056d)) (q (w 0xaba66cc21b1815 0x336e16a821b0126 0x119c211862b0921 0xdc01e82b68c57) (w 0xd2c625868b19bb 0x5e42a74cdf869e 0xdd2671c44119c3 0xcb41988a5b00d2)))) (q (q (q (w 0xa3c14a82b099cb 0x121c2c44ce78d16 0xadc032827499d3 0x33b6026814e99d7) (w 0x33be2e686170c65 0x14e2678c06b0301 0x123c1f74cf38866 0x33de0bd854c99eb)) (q (w 0x240267cc2510bc5 0x16fa67dc4270836 0x15f46234cfd8baa 0x34063028b9c99ff) (w 0x622681c5d307dd 0x8241d74d0580d6 0x251434343ad875a 0x251616983ca875f))) (q (q (w 0xcb432780e70625 0x341e21988e681cf 0x2e2684c32d0695 0x14444684d0b8852) (w 0xb641e24d0d8fda 0x344603282b09a1f 0xd3c1a580df0625 0x345616c83ca9a27)) (q (w 0x24d268bc11d02a9 0x344415b493584d6 0x19ec26888529a23 0xada429c681194e) (w 0x329a68cc2470486 0x6fc1ed4d1b8bb2 0x168410e8c9a87b7 0xddc1338c4a9a3b)))))) (q (q (q (q (q (w 0x187c3464d1f86ea 0xf341f98b029a43 0x1c10b43f38b36 0x1e0c3c286e30db2) (w 0x1e2cd82350b96 0x3002581c3a1078d 0x2102691c2e505be 0x121c4364d25811e)) (q (w 0x34a633583ee9a4f 0x34ae16e82e31801 0xcd2696c0f902ad 0x1a1c07582ed0cb6) (w 0x25743e1819106ca 0x162a075c38b0d8a 0x34c64368d2f890e 0x34b2699c08f1845))) (q (q (w 0xfac2944d35974e 0x13bc56a4d3787ca 0x25ae2be896a95ab 0x264a5a8c61516a1) (w 0x185c53f49938c3a 0x18e6246863894ff 0x1e6207bc3a301ed 0x187c61d4799802a)) (q (w 0x330e0918cc29877 0x34022cbc5a10b2d 0x187449a4d018b4a 0x1d461e88750926b) (w 0x304a3d6c59f0f59 0x7746454c138c2e 0x1b860e686e09917 0x34d269cc2031a35)))) (q (q (q (w 0x82c52c4d35841a 0x2eb628d8bac94b3 0x3342541c6171505 0x445b94cd1861a) (w 0x2dbe30d8b6e96e7 0x34ee46981c3101d 0x2c9a64ac87f1929 0xd6c34b4b27806e)) (q (w 0x26c269ec68f0722 0x16545594d3f8c3e 0x169447c4ab39202 0x2e3c45c4d4187da) (w 0x18ca6a1c7ff115a 0xd326a2c5a30b4a 0x1f0c5014d478652 0x17dc2f14d498ede))) (q (q (w 0x353600981e29a97 0x9ba6a7c0691601 0x35462f785ed00da 0x2d24036828904dd) (w 0x2d7c2e54d53932e 0x35562db865496bf 0xd326abc3310cf5 0x164a6acc67b065a)) (q (w 0x89c1a54d5b85fe 0x184a6afc2ff1abb 0x317a6b0c5ef08c2 0x324c0098d63802a) (w 0x1712649c2cd05a6 0x19442a94cad995a 0x19bc4564d658b26 0x14ea6b4c8d11acf))))) (q (q (q (q (w 0x10cc2f34d6b8866 0x35be06e81829adb 0x326a214c429009d 0xdd26b8c39f073a) (w 0x1ecc1ba4d7381ba 0xe7410489c30f67 0x35de17483c49aeb 0x1a326bcc11f0699)) (q (w 0x540f44d7b8afa 0x35f62d0800f0026 0x78a6bfc2fb0f31 0x360e0098d81802a) (w 0x19b26c2c2cd1021 0x132c19a4d878996 0xb4c1e24335899a 0xddc03581829b13))) (q (q (w 0x32ac1ba4d8b987e 0x264c4354cab82fa 0x32726c6c5f50bee 0x194a6c7c2690c3a) (w 0x12a45474d918952 0x35266a48ce89b27 0x153a6cac1050d35 0x272c3144d9782f6)) (q (w 0x366e0eb83c69b33 0x3676501878b140d 0x35fa606c6191819 0x367e1bd8377074a) (w 0x17c26d0c0930571 0xb8c6bf4da38c36 0x7541e44da585ba 0x36a618483729b4f)))) (q (q (q (w 0xc245c1803d0699 0x36b66bf834c9b57 0xf126d7c03d043e 0x106c5064db185c6) (w 0xdca506c5010a0e 0xb3c15a4db386fa 0x187c20085c29b6b 0x36e608d81529b6f)) (q (w 0x36ee01c8037069d 0x36f621184210d01 0x19b26dfc0910571 0x27ea6e0c30905f6) (w 0xae26e1c37b00c6 0x370c1b94dc5844a 0x371e1488d109b87 0x17ba6e4c0911a7d))) (q (q (w 0xada6e5cd61052a 0x4841a64dcd85b6 0xd3c1108d7e9b9f 0x8846564dd1869a) (w 0x14dc57086869ba7 0x37565ef868095c3 0x2f7c5544dd78bb2 0x5f45804dd98baa)) (q (w 0x173427986809bb7 0x377e2be84029bbb 0x3786034806d1409 0x1f4a6f1c96d0775) (w 0x3c3f38013002a 0x139c0dc47d38fce 0x335e3458cd68fcf 0x54009800f002d))))))) (q (q (q (q (q (q (w 0x8641a748d591aa 0x379e12e8c3e9bcb 0x37a600a800f03c9 0x20026f5c2fd0695) (w 0x6dc4948ded82be 0x37c62e680409bdf 0x27da5c5c5c71715 0x10cc45d49f784a2)) (q (w 0x37b60b78dec9be7 0xac26fac4331475 0x41c3ef4df78496 0x3c4174df98226) (w 0xad26fdc013002a 0x9d6005803904ea 0x21da6fec1610ff1 0x21826ffc7d90212))) (q (q (w 0x37e66fc87d70212 0x37ea700ccbf10d5 0x546484dfb9196 0xa9c4a884769923) (w 0x380e30b85be92a3 0x311e2be84a9188d 0x107620e842712d5 0x108620c842112d5)) (q (w 0x2c143e285ab12d5 0x28d4502841d07de 0x1076254857d0a9a 0x33a4702c08f1211) (w 0x3826047847a9c0f 0xef2705c2c5077d 0xd3a706c357038a 0x16412c4e0f9b5e)))) (q (q (q (w 0xd32708c36306ca 0x172a63cc30b18f2 0x4740f24e13846a 0x35cc0f14e158232) (w 0xd3401e833119ca 0x234270bc32d0696 0x22b43378e198cd2 0xb146ee88ce9c37)) (q (w 0x1f8c04781c5137e 0x21344478e1b1af2 0xd34080834b0422 0x23c4df4e1b865a) (w 0x6f470fc2bb1c3b 0xcc470d83c7078a 0x4041a58211109a 0x265a426c32d069a))) (q (q (w 0x23c42c4e1b8bea 0x21943388e1890b3 0x44c456484d909a 0x1c0c3d74e198afa) (w 0xbde18e82f70cc6 0x1c0e3388673116d 0x1a1c2c3865b1731 0x169c2d186789c43)) (q (w 0x388e2fb8cf88b4f 0x2ec05b824505d5 0xbae16c83c8848b 0x1402712c3090cad) (w 0x17ac1394e2781be 0x256c29c4e298c3e 0x38ae1138ce692b7 0x38b614d82950175))))) (q (q (q (q (w 0x22b210dc21b056d 0x38c64458e2f8392 0x289a719c5630e61 0x92c2f24a27871e) (w 0x1ebe53687ae9c6b 0x159c2b183230f59 0x17dc5018685077a 0x159c2b187329c6f)) (q (w 0xc8c3d786629c73 0x1f0c2c486850ac6 0x188c3d2879d1296 0x1e7622085f28647) (w 0x344a3d7c5671c65 0x29b43c04e338c76 0x38f607d84b29c77 0xa941538023042d))) (q (q (w 0x18f424587288047 0x1a1450385670ac6 0x1c843e189cb1406 0x162a71fc3bf0e3a) (w 0x122e24586230826 0x1a0a71fc5f71c7d 0x8643694e418f5e 0x39162168b469c87)) (q (w 0x99c6e14e47810e 0x39262438a069b87 0x392e1df87211396 0xdd2726c0710349) (w 0x1b8c0114e4f82e6 0x4040da40238d2e 0x394e2ca87029ca3 0x180a72ac4af121d)))) (q (q (q (w 0x9ac15a460388b2 0x396639d83f89caf 0x23c1534e5b8d36 0x397e2b587fe9cbb) (w 0x6da730c24b1cb9 0x2c4c2f34e63811e 0x2c4e38687cd06ce 0x22cc4308e530ca9)) (q (w 0x399e0b5868e9ccb 0x33f2734c5cd0cf5 0x18742ca8cfd843a 0x399433486d31cd7) (w 0x1802732c8b304c2 0x399438146018d5e 0x57c3ff4e6590c2 0x33bc1478ca69cdb))) (q (q (w 0x22d2737c8b51356 0x122c71b4e719cd2 0x1c944a5879b0f82 0x178c3c987910f9a) (w 0x22740e48e710bee 0x19542c788ad0496 0x21dc732888b070a 0xb443694e378c76)) (q (w 0x22d47378e7185ae 0x38ec4984e6f8c3e 0x31f42f18339041e 0x1c9435287cd06c6) (w 0x17dc34287cb0f82 0x38dc32d86691cde 0xe144308825115e 0x39942ee824b1116)))))) (q (q (q (q (q (w 0x2184381863b10ee 0xfbc67d8bb29c6f 0x22c472984610fe6 0x38ee459861d10c2) (w 0x38ec732c70310c1 0x182c16b86d29c77 0x173430f8c029cdf 0x17d47388cee9ce7)) (q (w 0x2adc32d86690d0a 0x39cc23e89050a12 0x171c63689049ceb 0x17dc06784870d0a) (w 0x252c636ce75116a 0x1c8439187c31396 0x22b40e483bd0e3a 0x39bc31b4e77870a))) (q (q (w 0x39be2e6861f14fe 0x243453781590aa1 0x2e943258e6f08fa 0x19a42848ba71156) (w 0x1a042aa855b0cce 0x22c42e68a831cd2 0x2e42737c1c90c3e 0x19ec33e85c70a12)) (q (w 0x2d7c5394e798392 0x252c1df848b058e 0x1f1c3e487251396 0x39e432d86850f96) (w 0xcf473788b50bee 0x209445788ad0392 0x1f7c1a98355070a 0x222c4308e7706ae)))) (q (q (q (w 0x218471b87031c76 0x1fcc2584e3790ee 0x92c5164e3b8cb2 0x12e420787ac945b) (w 0x16242c382ef089a 0xd9453285370d0e 0x25744d187c30eda 0x39be2ad86cd11e6)) (q (w 0x2b863e189a315c1 0x2fb273bc3a90da5 0x2fb60db8367010e 0x294a73cc087056d) (w 0x74c1e54e7b874e 0x8746758c3a9cfb 0xe9c1d486d31cd6 0xb6473fcda70d16))) (q (q (w 0x38dc43b815f0ffe 0x3a0e3b68ce89d03 0x2a346fc4e8591e6 0x13143d64e87836a) (w 0x6443438455081e 0x15ac2c386890b12 0xd941778e7f0ffe 0x1b144ae87c30eda)) (q (w 0xb6474386cd11e6 0x227469088ad1d02 0x21dc71b863b10c2 0x3a0616c8da69cff) (w 0xe2c1be87ff1c6e 0x1b4a73fce7f10ee 0x39f473d82d3059a 0x39de1d38e7685a7))))) (q (q (q (q (w 0x1f7a732ce7f1cc9 0x70c0e387ff05a6 0x39fe4af81ba85a7 0xb4c4564e8786ce) (w 0x372a71bce371cca 0x31b473a88b31ca6 0x43c3474e658c3e 0x84412582b29ceb)) (q (w 0x6e41a28363010e 0x23cc0c3870d0c3e 0x37e41ab8e0d0e36 0x61e1c288610fbe) (w 0x1c743e18e6510c1 0x1c8c4a587211396 0x1c6c38683630496 0xbb41c282bb077e))) (q (q (w 0xace45688771c6e 0x123c5d38a4307dd 0x22ca732ca4f091a 0x31b4313824b1c36) (w 0x1f0c4e5894b06c6 0x1c7439087230e1a 0x121c1c283bf0e36 0x21c72285f29c37)) (q (w 0x92c45982b51ca6 0x272c4a5836318da 0x1c8c386899d0f86 0xe1438d871d0e42) (w 0x1db46368e109d13 0x23cc4ae87c31396 0xe1414f86cd0da2 0x3846046868e98db)))) (q (q (q (w 0x6d40dc816702d6 0xcf434b86e918da 0xb2474483bd06a6 0x399445a8e1b058e) (w 0x22c4457889d0d1a 0xe141768861104a 0x21dc1598e370c3e 0x222c71788ad1116)) (q (w 0x714159818698db 0xbb443b8c6d0fbe 0x2184381888b1c6e 0x84207896e830f) (w 0x115c02984c50186 0x6d42c385890d0e 0x1f040c98191036e 0x1c34363897f1296))) (q (q (w 0x57c2b583650e26 0x7541e540218716 0x2dd2061c2d900a7 0x1ffa159c16f0ab6) (w 0xbb416980210186 0x22bc41288771c6e 0x30e4568187113a 0x22aa0c3c76114ad)) (q (w 0xb4e0ac816f0a9e 0x6ba363c55d17c9 0x93c12a496f89a6 0xef419c836484ab) (w 0x2d765ae843897cb 0x388a061c0c31171 0x31b616283851c7e 0x24142fa847d14fd)))))))) (q (q (q (q (q (q (q (w 0x1a0432d85090d0a 0x386e45a89ab1cd2 0x92c152833f06c5 0x22cc30d8e531b96) (w 0x252c70d862118da 0x240c38687cd0f86 0x2f0438d871d0e46 0x2184457889d0576)) (q (w 0x72445c83851092 0x134452c42a59116 0x185c42986811c5f 0x22d44d58cef1cd2) (w 0x23c4f64e379162 0x1a142fa89970496 0x22cc72985db0cb6 0x1c0c3e687c318da))) (q (q (w 0xb145e0871b0e3a 0x22b40e482a51c6e 0x212443088af113a 0x21dc45c888b070a) (w 0x123453f42a58186 0x160c5b24c6d8c0a 0xd042fa81b91692 0x1d341b186850d0e)) (q (w 0x1be44ae87c312fe 0x7540d545838dea 0x1ffc1d4807d170e 0x5bc0af86d31156) (w 0x16fc74385d502b2 0xaac108834316da 0x186c72988b10b06 0x176c32d8669011e)))) (q (q (q (w 0x30c42488771ca6 0x160e43082a51172 0x2d9667c8b6b0d09 0x17dc45a82e91c6d) (w 0x1f0c1b182ed16ca 0x22e437a895d0f1a 0x83c7118e3696d7 0x2fc4388878113aa)) (q (w 0xd0c19f8e8706c6 0xa9c15582bb042a 0x22e4412889d16d6 0x160c459808f0c76) (w 0xa9443b80c31092 0x2e94554458390c2 0x38fe0b38e6696d7 0x1a5c71f8e7f06d1))) (q (q (w 0x8541a1833f0426 0x3a262fb86249ccf 0x25fc49b8a530fbd 0x227473382ab0df2) (w 0x21844248825115e 0x1ffc1c3838906fa 0x21242c1808f0716 0xa9443b88b90186)) (q (w 0x174c67d8a88854b 0x186c333846107de 0x9444598e530bb6 0x21dc45882a50496) (w 0x22b4061884910c2 0xa9671f86968187 0x30e43080c30e05 0xaaa2c1c10b1ce9))))) (q (q (q (q (w 0x3a1c38883430dee 0x156c343471186ce 0x399e15d82a89513 0x189c31284110b95) (w 0x170273ac27f050a 0xa9a743ccc70b26 0x5bc5704e8b9246 0x2345f84e8d8ab6)) (q (w 0x32b2747c1b50372 0x1c147464e918b2a 0x1c743868e9382de 0x10cc55c4e958e36) (w 0x196c2e38c6a9d2f 0x252c3428a730b16 0x1c8439187c31396 0x3012635c4870e3a))) (q (q (w 0x1a2445a847d0bea 0x1c743e18ce90b12 0x2d9a602c7231296 0x18d415a85f108fa) (w 0x2d9e168860704c2 0x1a1436983150f59 0x18d431b85f50bb2 0x3a6644e847d0906)) (q (w 0x1dc434085d90da5 0xb6c74c858b0a12 0x1c6c4ce863b16ce 0x1c8c4a5871d0f86) (w 0x2d9e60285630ace 0x391e15a8e470be1 0x391c130898319bd 0x1b6a74dc68b126a)))) (q (q (q (w 0xaec314841307c6 0x162c2fa85091d36 0x2d9c45a848718d6 0x18ec19b88af113a) (w 0x1c844e5871b133a 0x158c2b387231296 0x1f7a5b3c68b180a 0x2fc40d5810503a2)) (q (w 0x38e403e82991d1e 0x11f42418e990c6a 0x155441288af113a 0x15ac3ff85630ace) (w 0x17d455d4e8f82b2 0x199c2eb868507de 0x142433e86810cb6 0xb6c5f68e8f0b16))) (q (q (w 0x1c34479863b1162 0x252c38e87c30e36 0x175e43b8c050e46 0x175c45a85f718d5) (w 0xef42ebcb671166 0x30c43b88b9070a 0x348434588ad0392 0x1a2c2eb80c29577)) (q (w 0x2d9e3108e368baf 0x34842eb8bc10576 0x22b40e488b9070a 0x1d6c28c4bed90ee) (w 0x89c66f475b8db2 0x171c19185f5126a 0x22bc2c585090d02 0x2aec061863b104a)))))) (q (q (q (q (q (w 0x34842eb8bc10576 0x21dc0e488b9070a 0x22b45f688b5090e 0x337c1308e42980b) (w 0x24d634589351c8e 0x29cc5c5cb8b0d09 0x272c3e189350bea 0x1db43b9876f133a)) (q (w 0x175c5e082bb180a 0x72445c83851a42 0x357c45a8877115a 0x306a49ac0c317da) (w 0x1a0433d85090cb6 0x22cc2fb83230b8e 0x2fb445a8487126a 0x348455d85d71782))) (q (q (w 0x22e41c28825115e 0x22b40e4863b10ee 0xa2414a85f08647 0xe141628e4a8baf) (w 0x18dc3058b9c926b 0x123467a460b8c6a 0xb4a305c60b1577 0x6dc7228ce90aaa)) (q (w 0x1c8c479899d1296 0x22d416283bf0e36 0xc8c424808f106e 0x22b445c83850392) (w 0x1efc15442d390ee 0x1c6c08089030f7f 0xaec5cec3bf1282 0x7241918849011e)))) (q (q (q (w 0x30c45688b9070a 0x17c25b3cb6710ee 0x22cc4ce85f51c8a 0x247c38d8c6b0496) (w 0xb1424383bf13da 0xb4c3458b67116a 0x7241918849011e 0x21dc45c8385115a)) (q (w 0xc8e128836285a7 0x2d9e17382e10da5 0xd9c1b180cd15bd 0x21c1258d3e95bf) (w 0x404176894106c6 0x1c341138c5b0696 0x22e41c283bf0e36 0x251a5f6c0c310ee))) (q (q (w 0x344c6888deb19ba 0x2fb415d822718b6 0xb4e061884905a6 0xd2c6888cdd1895) (w 0x386a5f6c22718b6 0x1c7439187c31296 0xe1445682bb077e 0x38dc44588771172)) (q (w 0x306e0478b9c980b 0x30c43b88b9070a 0x222c1698c05058a 0x301615d8e3685a7) (w 0x287a635c6171169 0x187c4248c6b126a 0x22e4456887705a6 0x22b444581c91116))))) (q (q (q (q (w 0x21266888cde85a7 0x18da50fc4870c51 0x1a022e7c5cf091e 0x24a2635c5d30a4e) (w 0x10cc4ff4cdf811e 0x33d610c8d1293ff 0x6e41088101069d 0x24b438783669bd7)) (q (w 0x3e41d5470f84a2 0x214e42986329c37 0xf1c1e582e31ced 0x1c0417c4e4385a6) (w 0xe8c1d28c0085f3 0x2426484858a8e03 0x2dda722c2251091 0x5dc6cf4b7784ce))) (q (q (w 0x392e04888169c8f 0xdd41bd828b0765 0x115e22b89669d1f 0x1a5634a86bf02e1) (w 0x2ff439884550d11 0x248c15546bf86a6 0x4041258e998372 0xd2c1a6837b0422)) (q (w 0xa6414783769d37 0x30042ec886c9d3b 0x1b343e18e209d3f 0x112710c8f30eda) (w 0x21c10882a3056e 0x33417c42a38576 0x176431b40cd83be 0x161c272890685f3)))) (q (q (q (w 0x138c5794ea194d2 0x11e226fcea109be 0x1db4489899d0fce 0x13844d44ea18ef2) (w 0x26a6750858b09c6 0x3a8e3378a970e79 0x19f40a98667136d 0x3a9e2ca84609d4b)) (q (w 0x3aa6339866f10dd 0x3a7c4294eab8606 0x3ab615d82c510da 0xb9c757c5d910a5) (w 0xc8411b84569d63 0xefc1de819304ee 0xc861be83b30322 0x33a428489a50d01))) (q (q (w 0xb1447544578b0e 0xa44580860b008a 0xdcc1be83b3077e 0x22404686949603) (w 0x36861348da09d67 0x2fd411b82c706b9 0x1c943e18a47077e 0x21b467487790ede)) (q (w 0x15ac40a88671506 0x19cc75ac7f7072a 0x74409581bd1d6f 0xa641488cee9d73) (w 0x3ae675c897a9d77 0x271c3b58dab1d45 0xd341848ea29d7b 0x271c71081b50202))))))) (q (q (q (q (q (q (w 0x3af41ca856b02b2 0x6f426e857f02fe 0xd340a287709d7b 0x23a275fc3091d1e) (w 0x1246dc4ec19506 0x19f46e084d903ce 0x51433e4db9938e 0x3a3c1ba834d0662)) (q (w 0x3b16337880c9d87 0x99c4d84ec7872a 0x23c75049b18122 0x26c42438ce9008a) (w 0x6f43378ea31d82 0x15ac7624ec1938e 0x3af475f8ec71d82 0x3b0633788ec9d7b))) (q (q (w 0x1a44b14ec78612 0x271c1a683730236 0x12dc28783209d93 0x2c044e785890b0e) (w 0x5fc362871b0eda 0x258c36688f314b6 0x46c1b781b50cfa 0xd347648101028a)) (q (w 0x22a44e389c5037a 0x564407883d11be 0xc8675e8ec71d7a 0x3af41908ebf1d81) (w 0x25cc190c1d11d72 0x13741848994896f 0x1a46d98e2092e7 0x46c0ac881f036a)))) (q (q (q (w 0x25cc1a68ec30202 0x1fec2b589c7037a 0xc8425b889b03a2 0x12de0508c0c8643) (w 0xc844b9c67310c9 0xc2433788d09603 0x1f0c4e786869b67 0x20bc366865b02fe)) (q (w 0x46c0ac81b50cfa 0xd347618101028a 0xe544e381bd1b66 0x234c44781d11006) (w 0x21b2190cb010642 0xb947574b018b9a 0x20441448a1a9d7b 0x339667280129d7f))) (q (q (w 0x28c2760c243069d 0x17546fd4a3182c2 0x3b0e2ca8c390b7e 0x170a190c1d70641) (w 0x22c5fc4ec78baa 0x67c0ca83748117 0x3b2e26a8dc09d93 0xc4433384d30cf9)) (q (w 0xa340d680d901fa 0x109c2944ecd8412 0x3b3e33e867b099e 0x36d2596c5d91659) (w 0x24bc5ee4ed184ba 0x346410d86810cf6 0x3b444e2879905aa 0x346611482b88437))))) (q (q (q (q (w 0x6b42c980a719ad 0x80468c837104d2 0xcac19683011d9e 0x335e5bb821b0606) (w 0x1f5a685cdbd1a15 0x340c0204d198ce6 0x15cc2b8866d0c9a 0x27141018ecd1d9e)) (q (w 0x13742bf817b06ee 0x2f743268ba49a07 0x1374766c6810cf6 0xc8468187990baa) (w 0x3b32681ceab138a 0xe8c1d287990baa 0x340e26e89c51a06 0xcac1968ecf0359))) (q (q (w 0x3aac2ea8c9a9d57 0xddc04b809f04ba 0x5ec4e2832119ae 0x302204bc4dd0afe) (w 0xe941b5879905aa 0x25e4e280970746 0x335c04fc09303cd 0x33340fe4c0996ee)) (q (w 0xdac3cc8cdb05aa 0x2f741868c09074a 0x25c340867b065a 0xc8426e89c51a06) (w 0x86a04bc32103b2 0x370210dc2fb1362 0x1734734868109a2 0x24c0938c5a9363)))) (q (q (q (w 0x7ea10dc3070436 0x26c44744bdd86b6 0xc243b6858b090e 0x333604781b89813) (w 0x30244798cd78212 0x86c33781bd008a 0xc243378d0d0fda 0x25e26e8321012e)) (q (w 0x86e16a8219056d 0x60a604c0131bd1 0x21b266dc0150026 0x1a4c35b4d03858a) (w 0xb9c3cc46b7822a 0x15745184de985c2 0x1ece3d983729463 0x2a7a648c8dd1921))) (q (q (w 0x2a6c2c54a9f858a 0x1c8c4e5894b0c52 0xb1424383bf0e42 0x3aae0f1834a9537) (w 0x383a766c00f0026 0x3a6a707c9c50236 0x232c6e84e9b811e 0x3b5634583209da7)) (q (w 0x2a7c76bc57919d1 0x23c21988329db3 0x29ca76dc8c311c6 0x3b6c76ecce90af2) (w 0x140c14e83f10bea 0x3a943278073015a 0xdcc61f83110306 0x7440ac8209037a)))))) (q (q (q (q (q (w 0x24fc2e385230cfa 0x3a960478478815b 0x121c674876d133a 0x140c1f88edb9db6) (w 0x2b403481830f72 0x7440ac81bd0b9a 0x2b6022893f0a46 0x35e06b84d901fd)) (q (w 0x140c2e2864b0b25 0x8b431a8edb07e2 0xa640a98049015e 0x6f434580ad0522) (w 0x35c0ac8203008a 0x8240e885230cfa 0x121c5e28ce8815b 0xc443268c6281af))) (q (q (w 0x3fe33e82090d16 0x2dd25e2c43314c9 0x262c14880b908fa 0x60c039806301fe) (w 0x47408c814309fa 0x5640de80ad0202 0x17ca039c52303a2 0x30fc6c583110c9a)) (q (w 0x140a056c68b06e6 0x60c07281190b56 0x274414c806b0bde 0x7443458265015a) (w 0x23c5eb40ad8412 0x1cc45d8803119a 0x148c49f867d015a 0x5640de857f139e)))) (q (q (q (w 0x6da039c04503a2 0x15ac04780ad9c42 0x222c45c87ff072a 0x744039857d115a) (w 0x11476a81bd02b2 0x3fe16280d680e7 0x23ac0a1c3951c41 0x230c405808f1882)) (q (w 0x13644db431181fe 0x30fe36a877897af 0x11f4057858902a6 0x3a1462040af837a) (w 0x223404787fb112e 0x6f4188c5cd0622 0x74449f85c7008a 0xe545788c409d0b))) (q (q (w 0x223c45d8803011e 0x19f432d8e8511a6 0x6f42bf89cf0a46 0x18d2578c1d1008a) (w 0x3fc05788b516ce 0x1a0433e85c717ae 0x23c0e881bd0d16 0xb1430588b4815f)) (q (w 0x142429286e10576 0x22e43ff856b015e 0x2bc42be88ad1116 0x1cc0e88e8f1d3a) (w 0x8240228ed50d16 0xe5447540738416 0x58446140af9016 0x25344904af19016))))) (q (q (q (q (w 0xe8c59e4b6799d2 0x1e64604837a967b 0x24fc2e3831097af 0x26aa188c57f139e) (w 0x15ac34085c701fe 0xaec1628e369d0b 0x22e474285090dc2 0x15f444587ff1c6f)) (q (w 0x260c76143118622 0x19c452b88d1119a 0x22ec0db86cd1346 0x15f44dd808f139e) (w 0x22b443288030a46 0x1a2c03981d10622 0x1ce0228ed5037a 0x310248cc9190e35))) (q (q (w 0x336c1bd4187830e 0x24641e049839812 0x15a42b287329233 0x17d42ef8c7e8acb) (w 0x2a7c674842d0a5e 0x272c4a581b7168e 0x1c8c12588f3133a 0xefc4f6871b0e42)) (q (w 0x15a6047868b058a 0x38da63fc509175d 0x7443ff888b037a 0x336e76a88ad008a) (w 0x38de2d984b50a05 0x24fc184834f175a 0x15f46bc8523023e 0x1ce03989c719b6)))) (q (q (q (w 0x137a66dc9131881 0xe5454144df82de 0x3a1644387f91106 0x21c2761c67310b5) (w 0x239275ac6731d6a 0x25ca76ac8e31cca 0x25d403982d31d72 0xe44119835c9d73)) (q (w 0xefc1e082a9071a 0x3a121c8c6f90e46 0x221c2b583951536 0x1140de81d10ff2) (w 0x249c5304e8580e6 0x306a76dce2105da 0x15ac0564c1b9366 0x2b640588eb190a))) (q (q (w 0x23cc3b68e2108ad 0x2714732880c88af 0x31ac5598ed49c43 0xd9c4d288ed04a2) (w 0x115c710815f0ad6 0x271434586cd12ba 0x3a844824ab39366 0x6e42718a4f08fa)) (q (w 0x26cc33780ad1566 0x306c162808f0576 0x1140de81d1015b 0x3a1475c807305a6) (w 0xef418b835c9567 0x23cc4ae871b06ca 0x200c0af81b70d9a 0x2e7415e82c103a2)))))))))) (q (q (w 0xcdc0de812b070a 0x23c469882d1192 0x2acc43d8eb9008a 0x8846894ab380e6) (w 0xbb4010889a9837 0x224415482110696 0x1b4437b8889103a 0x38860de815f036e)) (q (w 0x26a42438e65112d 0x388415d8893132a 0x6f404781d10ff6 0x223c75c82d3008a) (w 0x2ace0398ab310e6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3874194599633979097127),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(16,2535548817783202240660741470552093),(17,50180385215554181418736295569766285346),(22,127242025229758921382625287),(23,62871522110316105037971596),(32,8781695138456325701800),(34,1425454),(41,12953452701),(43,100957481266341228285886534),(57,8228112650818930614425),(69,122407096840666035289022479),(75,589326863398676522280355110999),(79,806240550365814922),(86,2486824402250511772846256785464454939790401568),(87,1080949679992610877),(97,117660227911766),(102,282270278373146871828672757766),(103,13577366650333239771233),(105,127242468005662085500534803),(107,4169432588352093552672),(115,134704335896755),(117,8458230324886023307713366859161626),(122,64383048328715367900954771),(123,8117409665079062012051),(127,34155991763780351524462624),(158,133604757168309),(161,86745039680267816425226269),(194,119859250954395),(195,3948017612969488916494),(216,8781708636061403816090),(240,23757406307),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(263,23757471843),(267,1324087979945549830),(269,1071957328373555342),(278,819750800968704134),(290,594274090083935937877033205900),(298,17780452848009533727295386665674227718),(299,10994520702001000833034),(300,10994736874783114616842),(301,10994736881380184383498),(311,837765199746654346),(312,1053944579064430763),(313,1053937981860438154),(314,589330187723269991831885373575),(320,212523165492200682788326650029407069528578917757329434),(337,130845172359183),(338,2028404386283927211470834052063238),(345,37782510941179011878092822),(361,117660630597718),(373,106115489980576),(379,4317051569788667977746),(380,1085498366040080553),(391,837769598330101906),(392,552179291716694359877848784928),(393,1089973376486105234),(400,8781654584617793167447),(401,11585037196439035723823),(403,63140865383266934065693321275441217602),(410,959382731724595378),(420,100616455241779),(430,247605237042488134778759692312),(432,109411771653769707727052827),(456,582580028837084297168154006596161378648078),(470,105565801365660),(471,37783211944482009084559392),(493,1288059731944095769),(497,14794739153262386675778),(505,3874208114831176294440),(506,309514329630174497402702397472),(508,1468220762355195910),(523,29319845736440270015774779),(526,8966167083895043580058),(527,7674741838960152133772),(528,1094495120404390089),(532,1049431082355728518),(538,119311374540951),(540,12175328519691929477130),(546,8781708649257623699594),(555,1292586425543786528),(560,1071985919098724522),(581,111234162421339913628229664),(587,8781695138459077517527),(590,12470512451469814947858),(603,1085482420906836129),(608,37782510927659966457446429),(621,73752592532275843088703636),(623,3579082731498989117472),(656,1026940026482163865),(664,6494033124652764741768),(666,240188176272891670371462545434),(690,123314123386407213708361757),(692,552187148147849645455399313440),(695,2028478672963555933725056765018140),(699,14832844956),(700,3023201),(705,14351864157160289263626),(710,2535581007247682056356713288040480),(712,100616656593031),(713,16242262243),(715,8929296118144344219787),(723,1876184),(740,1067475172176052429),(741,197919140020264),(743,132507124703408),(747,1071985917487882413),(749,1099011915513610422),(768,2271899778577775211286597128749090),(769,2515288693821595332952751874785324),(773,8892402625597872144557),(774,131957302051020),(775,131957302050988),(776,72846562335930364978766032),(777,131957301805228),(789,15906709713),(796,132506722082989),(817,1675403390463148084),(818,1675407238955171892),(822,134706416484532),(826,213862662717494),(839,14351864145614343323654),(840,1860046026913366058),(841,14499438098204019736582),(842,1825580289944514897476308764278790),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,3449143),(848,3023169),(849,1292559484488826894),(850,3547451),(851,37783101309053563839332412),(852,14499591230488700059682),(854,3350793),(855,14647165183078376472610),(856,1085498367919128657),(857,3350805),(858,3186967),(859,1744450650320982378149293051691014),(861,3449113),(862,3547417),(863,2329486767356351424437063343924869841002446768916767563810),(864,3318043),(866,3416349),(867,12765583798204147130397),(868,3547421),(869,3023135),(873,963869287847886934),(874,238054401114126),(875,14794739135668052885538),(876,14499591248083033849922),(877,219909976670262),(878,215511930159158),(879,224308023181366),(880,4612122915974116933661),(881,3186983),(883,3350823),(884,3186987),(885,3219755),(888,3350827),(889,1860013037537509390),(891,3481903),(893,34155991687194967395319822),(894,3350833),(895,282280554095039643588122443794),(896,6973711533059362496566),(897,16242098231),(898,1414228693312036890),(899,3121439),(900,3547447),(901,8228094636420488282251),(902,3383611),(903,32340979549718945017839630),(904,18136064257743956195098638),(906,309519165923766777377276010522),(907,3350845),(908,80273610948675),(914,3547457),(915,3187043),(916,34458075653734221088358466),(917,3187015),(918,14647165200672710262850),(919,3219811),(920,14942313105852063088706),(921,15052993570294320398402),(922,3219787),(924,3318087),(926,1089951383434608754),(927,3187019),(928,1080944184179867760),(931,3023183),(933,3481935),(934,3514703),(936,282280555275775397087943393298),(938,2892119),(939,3449175),(941,247614909629780805311978291224),(943,12802603372845937917984),(944,2842911),(946,3514715),(948,1071984269831102639),(949,702641815480746012),(952,16309223605),(954,1099011914909311159),(955,3210003717241516040217),(957,2842959),(958,1418702609883955260),(965,3121521),(966,3416427),(967,3948044635120968810538),(970,132506319511753),(971,2271899778577775247328590166507581),(972,1026919683100868776),(974,8781708649257690808459),(976,34156139369243293977493518),(977,8412526041763226640530),(980,3416435),(982,35365286459720864111280180),(983,122408351372412926619615298),(984,11806208973589243494429),(985,8633923006042299809964),(986,73450877460088965743984778),(987,8633918497494601515146),(988,1053958323832209555),(989,34156139261156903793066016),(990,190767415115790),(991,11142657661718971670542),(993,3416445),(994,133605831188693),(998,3383659),(1001,810742502202212376),(1002,9003105606939157643476),(1011,1288077326948761614),(1017,133605831123122),(1018,1094478076094898330),(1032,106115422879917),(1033,1085498367852282029),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1041,184170345349134),(1043,14315123807345938333762),(1045,981864992377716826),(1047,80273610948704),(1049,333304857480085518),(1051,1974494),(1053,8892402628897749467340),(1055,98967590600828),(1057,1085498367919104081),(1060,8781654582419776725158),(1062,1103504516400398432),(1063,133606435119305),(1064,819738705199775883),(1065,8892402627797969141932),(1066,68916963058801972490772634),(1068,1288079525166833686),(1130,1053941280395296874),(1136,783706608773414958),(1143,1504264404458881094),(1144,125359158403281),(1145,3383583),(1146,2629919),(1147,176473763954710),(1148,8781713157805590659276),(1149,1288079525166710806),(1150,1292568830941724704),(1151,102261024579611),(1152,133606435258566),(1153,3383599),(1154,1585320401054597185),(1155,194065949999126),(1156,3579064711049474392078),(1157,1445681871819456550),(1158,1026940026280878283),(1159,8191345281055680061587),(1160,584376615431939793531317059724),(1161,3547423),(1162,1058448728514674830),(1163,103366643630123),(1164,465521974451698924828796125198),(1165,100617059221639),(1166,100617059246215),(1167,309519165923712734181814820878),(1168,11806425149669892284448),(1169,2482463),(1170,8855139778499468304443),(1171,12282380311),(1172,1288079525166710798),(1173,10551974509357860085774),(1174,11142315338119512449038),(1175,1094477525801844870),(1176,11806479192865622130736),(1177,574470071142725062103885766746),(1178,309519165923789298674753200160),(1179,1288082823433101326),(1180,2629947),(1181,37782510824073876493189162),(1182,8338793074022119030830),(1183,15571017881),(1184,2398346971950310670350),(1185,3121505),(1186,106114617516192),(1187,963850593868234838),(1188,1292586425543950368),(1189,3514721),(1190,2892097),(1191,1445708812874547232),(1192,2951812344557387202574),(1193,3121473),(1194,707150362641645626),(1195,3383643),(1196,2892123),(1197,27808651491857247890653210),(1198,3416379),(1199,2580767),(1200,3121499),(1201,80273610948732),(1202,869296994744795292),(1203,2028448957264014187371642338213922),(1204,1071957328440713386),(1205,1094495120471548102),(1206,1445681871819423758),(1207,66498926925102680015872140),(1208,963870386218524806),(1209,12214599767),(1210,117660630564928),(1211,3547439),(1212,869298093920985248),(1213,12214829143),(1214,100617260753046),(1215,3514655),(1216,16376324249),(1217,564566551271195432012400099484),(1218,1932097572630560800),(1219,8412584596255769239727),(1220,106115422896301),(1221,103366643826827),(1222,29319845722916825407553568),(1223,8191340775807120490643),(1224,8781708627814328426662),(1225,1062978718233223343),(1226,133055269830720),(1227,133606502391978),(1228,19647258394225192422604814),(1229,1071957328440713358),(1230,3383631),(1231,2892111),(1232,194069171585038),(1233,3416411),(1234,15637381232),(1235,2744607),(1236,436896997979717646),(1237,128107466850390),(1238,127556637876399),(1239,103916131229862),(1240,132503702003891),(1241,85766269542459),(1242,2398328957551801188366),(1243,116560246309013),(1244,66196252509633430609363084),(1245,119857237196827),(1246,16309330130),(1247,1771099121151471960078),(1248,8191327264458348347539),(1249,869297544702107818),(1250,229),(1251,102816619372691),(1252,1085498366644265136),(1253,3481969),(1254,1012721393541574235948188811274),(1255,14631010397),(1256,1071985917487980717),(1257,94905289007684416478355482),(1258,3481963),(1259,792727553399939208),(1260,2974017),(1261,37783211921949166198521888),(1262,8966176069101918019757),(1263,3121515),(1264,73148793799810427550302289),(1265,130307833036972),(1266,16616688732438838669006218255830958086),(1267,2028404384168011861222355525255174),(1268,2170465435547780508135207559380998),(1269,11142315338119445266446),(1270,19647258394225192691040270),(1271,71939720181062681064751242),(1272,7121280980950436905116),(1273,1071985919098314891),(1274,1071985919098216587),(1275,32644945066126123295170586),(1276,1418692713071067178),(1277,1071960626908471438),(1278,11585073225236054728730),(1279,13355929156955450859567),(1280,1071952929924366478),(1281,14020088508102268911676),(1282,1094495120404332698),(1283,13577366650333239574576),(1284,7084252354570109820987),(1285,999917328870465671),(1286,68916963067816319242567830),(1287,106695673137442950270910544),(1288,1769577),(1289,14496964777),(1290,34156139261147557071765518),(1291,1094477526070509718),(1292,1094477526070542490),(1293,869297544030929050),(1294,12953428128),(1295,1657386792259428400),(1296,119311374540934),(1297,133603213631638),(1298,8966117539351138853014),(1299,123617277192009961460531234),(1300,8966135555399117086874),(1301,995408229403050120),(1302,1071962825931472939),(1303,1292586425544015904),(1304,3579078226246403072022),(1305,4503237213223936543161780395048982),(1306,999919527894032538),(1307,1288077324331466777),(1308,1094498968359362743),(1309,3394610777814538125334),(1310,247615514018863101733507317766),(1311,134156727967954),(1312,1292566082363932698),(1313,133606837780693),(1314,8634076146574324023500),(1315,11806479192865420607517),(1316,4169401060405654667278),(1317,13356005721448725102666),(1318,132507124760752),(1319,132506118127792),(1320,12986944727638752886807),(1321,106115489833113),(1322,819690870403457078),(1323,1558304301117038621),(1324,72846562326914918312706221),(1325,134702725243050),(1326,1292586425275514912),(1327,3579064711049474424846),(1328,1288061931168702486),(1329,68916704768357243251392650),(1330,12765709902292852490266),(1331,1562802403186245664),(1332,29319845736440270149648410),(1333,3579064711052293357600),(1334,123616834470152191827386402),(1335,3579064711049474424854),(1336,16309215445),(1337,1657386792527921249),(1338,7453250304037310546059),(1339,1085498367248097449),(1340,133605831123154),(1341,2028456387322249135360833805762570),(1342,106115422724249),(1343,16175169744),(1344,1103515514603757734),(1345,72842392754699580916334624),(1346,1585381974309830688),(1347,8966176068551625236614),(1348,14020088509750865256508),(1349,309514329630138468605683433504),(1350,12953452697),(1351,999917878962176135),(1352,12765561280206480253002),(1353,12282151047),(1354,1508768004824694864),(1355,12282175623),(1356,1900633),(1357,4169401045560368422944),(1358,1094498968963268755),(1359,13577312604388260847663),(1360,1414180314733232170),(1361,1562802403186180128),(1362,116010759110803),(1363,1925342),(1364,1769641),(1365,37783212016548400826384464),(1366,133604757135541),(1367,130857051807913),(1368,133605830877365),(1369,8228211732759511834777),(1370,1071984269831356616),(1371,16376537304),(1372,1558296054712582203),(1373,132506453704913),(1374,16175161566),(1375,8892402629995650195627),(1376,3579064711052024610830),(1377,16376307865),(1378,8191340772507713495179),(1379,869297544366366874),(1380,183631797157902),(1381,96718234826095207838384153),(1382,12282380423),(1383,309519165813032273038830600224),(1384,1558314197728321565),(1385,1914091971287842864),(1386,119861331779735),(1387,1288077325875019790),(1388,8377184876975509462034030915182666),(1389,596759034633943281110413172768),(1390,7969556451925602828336),(1391,52174511276858908223245567086349860904),(1392,1032515441575152628765896966170),(1393,134702725242923),(1394,134155653800114),(1395,1085496168359370960),(1396,16309354677),(1397,999917328870326407),(1398,1878069771875614780),(1399,284756435538809090376894529542),(1400,1080983767806246939),(1401,3394610782210772647958),(1402,7342218522535402225678),(1403,1292568831210225696),(1404,13577902622674797863020),(1405,8855509141299683631306),(1406,119861130215514),(1407,999917878962077719),(1408,128105319366710),(1409,106115422748829),(1410,1026942225639629000),(1411,12953551005),(1412,1878069771875745852),(1413,1085473625619144864),(1414,13577366650333239771216),(1415,157240564908054),(1416,999920078253801499),(1417,8377184878184582828580199610146858),(1418,1950108670390173718),(1419,1085498367248351432),(1420,999917878961684563),(1421,1769589),(1422,289712427268365146958739079202),(1423,34155991687204313848217632),(1424,1558314196654506013),(1425,14161469587),(1426,544757697290793403921059741836),(1427,999917328870269063),(1428,1558304301117038674),(1429,12323893262000872570952),(1430,132507124760745),(1431,1932097572630626384),(1432,132506856399049),(1433,11806353092076122865689),(1434,14020088509751939129436),(1435,999917878961135687),(1436,8966117537701804040339),(1437,73148203422957272563351750),(1438,1103484725190959258),(1439,1558361475721682970),(1440,130857052070089),(1441,1071980970558021767),(1442,1085498367650955457),(1443,1504264404458881038),(1444,133606502392010),(1445,8191327264457341984921),(1446,133605831139541),(1447,8966117539350199099539),(1448,1085496717980950733),(1449,130855172120675),(1450,68915893012521213693763723),(1451,7674768884197953224840),(1452,999917328870596743),(1453,11806479192865622130720),(1454,6694002338150520328914122431856711),(1455,31737992437986521172475938),(1456,1715924790516842528),(1457,37783211944482009621430304),(1458,63145672633752686771464434882573721647),(1459,34155733486830477442932768),(1460,8892402628897749467339),(1461,1071984269831356585),(1462,130857051955366),(1463,1094504467595501786),(1464,999917878961684615),(1465,8929066404873044705419),(1466,3579082725447983906838),(1467,846779546028187787),(1468,851282596369686674),(1469,6369280803736230665563365718851643),(1470,1058452027854921882),(1471,1094477525197996179),(1472,70730351792736861997449354),(1473,133603213631654),(1474,1661881594719895584),(1475,1026942225773822109),(1476,16174817440),(1477,1711436585126142012),(1478,2150183021712667094620374800023562),(1479,37782916796570231252451357),(1480,4169450606599229603872),(1481,13355924648406880313355),(1482,132506117865553),(1483,122060220735638),(1484,1998937),(1485,8670996655769281716424),(1486,55310754594341236060192782),(1487,125358889951436),(1488,999917878961954951),(1489,12987070831177098764368),(1490,1071984269831381206),(1491,125358889861273),(1492,8966117539901095518355),(1493,8597155634079757295766),(1494,118211795673241),(1495,1974488),(1496,16175005897),(1497,1769673),(1498,972870438983245974),(1499,14020498342264422539323),(1500,128106460799126),(1501,999917878961954969),(1502,1089990971155439762),(1503,16175030487),(1504,11806479192865622065184),(1505,14497259701),(1506,12765709907790813421594),(1507,134706416484541),(1508,842273747780214938),(1509,8965964399367460831366),(1510,534827880072597838668734529568),(1511,534827880072593335069107159072),(1512,130872971751863002314694698),(1513,27808651491856697866321945),(1514,37782879876034095776743438),(1515,8412557569709464420506),(1516,596759038582136555363808968904),(1517,134706416558269),(1518,1000285777286411091199117246489),(1519,133056477995188),(1520,106115489964192),(1521,1630397080600928354),(1522,792376528217830102324822147098),(1523,116009685147786),(1524,819708464737247286),(1525,1094505567106973866),(1526,130854166069423),(1527,14020088496554242351149),(1528,15089733922307694616582),(1529,11806479192865420779552),(1530,114859759342597481028821024),(1531,117269494144196338226946082),(1532,14942272563556993163270),(1533,11806208973589042167833),(1534,122105197422654854925770786),(1535,102816485294234),(1536,819754099772031030),(1537,1085498367650955439),(1538,117655261069361),(1539,133605831155925),(1540,1026919682631098536),(1541,1071953480082833543),(1542,132502896590990),(1543,1058449279075868826),(1544,133606435135701),(1545,8892380107049778143374),(1546,8892402596458196713614),(1547,981904030141407378),(1548,999920078253801619),(1549,1089973376687440041),(1550,1071984269831037097),(1551,1589821252104241226),(1552,29319845736440270149992480),(1553,4169401058205691543566),(1554,100059182276633),(1555,12953395360),(1556,1094478076094660755),(1557,8117414157133615882380),(1558,106115020095645),(1559,7121294492848293650486),(1560,8597119583838906024076),(1561,6715317473098133643318),(1562,8966176091094164095180),(1563,601707171482019217629267410998),(1564,133605830910133),(1565,96768768688297),(1566,7121294495598012334134),(1567,194073936003086),(1568,1288079523354746894),(1569,8006855301971831169081),(1570,8191327264457341853834),(1571,8966144560948835467414),(1572,864795044317896860),(1573,98416425255046),(1574,8966135548799832473746),(1575,14020088509751536091181),(1576,1094498968963571890),(1577,1094498968963571893),(1578,16616688737389691836617105506075492358),(1579,73450582456316567458594962),(1580,134155721171148),(1581,12282355862),(1582,64684099083895969310842941),(1583,8781438389294415822982),(1584,8892402627794479456427),(1585,8781668101465398689926),(1586,18136064235225958058344462),(1587,1071976021816295590),(1588,1026938926769209543),(1589,1646745),(1590,16175161549),(1591,132504104689837),(1592,72544330885527006025695386),(1593,130857051480199),(1594,72846562308900519803453616),(1595,4908892835657731691631724427624587),(1596,134156727541907),(1597,132507124908198),(1598,11585118260682304167978),(1599,1974361),(1600,4462598108546373278291672949751948),(1601,19647110851798349490888718),(1602,1080966175620202523),(1603,14362083383),(1604,12987070831177165439005),(1605,163425616307353245215308726278),(1606,55010294243072226074476576),(1607,1089968428347703360),(1608,1089970077414260850),(1609,71939498851661743459262606),(1610,837768498281513018),(1611,96768768688270),(1612,190770636734478),(1613,71939498793112749145948328),(1614,8781496958631842013354),(1615,8781496958631842013357),(1616,864790096045736000),(1617,8781438404139701985426),(1618,130307833077932),(1619,8892402628897749205164),(1620,102816283992218),(1621,8191340768108727459987),(1622,1071980970490773638),(1623,1094505567106941094),(1624,1094505567107219622),(1625,995415378779332754),(1626,71937949244090909535092874),(1627,85768417288283),(1628,132505715417264),(1629,837755298839748666),(1630,1504261105521393734),(1631,1504261105521393678),(1632,8634076146023963771018),(1633,968374537145409671),(1634,8670987648018593210506),(1635,129208187142310),(1636,119857237205085),(1637,106115422920864),(1638,157233317150742),(1639,1071959527463968907),(1640,1099011912359174291),(1641,596759038581951883037591830699),(1642,67103352950441142543122578),(1643,1288077325338148889),(1644,1071953480082858119),(1645,1950108668578209806),(1646,1071953480082710663),(1647,1288079525166833696),(1648,8191345281055142944907),(1649,8670969634721742692491),(1650,9039931519648602062987),(1651,1067475718978773158),(1652,1585329197751697440),(1653,589330187723269991831885406374),(1654,7969898751338826875028),(1655,16175169712),(1656,914332989407846546),(1657,1558304301117038618),(1658,8929061901823508865193),(1659,8191345281055680061597),(1660,13355929156955920621615),(1661,133606435135689),(1662,130857051742377),(1663,8412701704141543784598),(1664,1085497818096672980),(1665,8855256846250518388783),(1666,981896331680506002),(1667,128651182694475),(1668,134702456807590),(1669,1049449225908240524),(1670,1089954680358510679),(1671,12953551023),(1672,1071953480082833547),(1673,1089973376687440038),(1674,12953444512),(1675,7969961801733609947271),(1676,100065759387672),(1677,8892402628893991076009),(1678,71939461899624601726845095),(1679,6936818041062713122950),(1680,1818799),(1681,8892199938323725557814),(1682,100067235512335),(1683,1080963972637270070),(1684,1103507266723184821),(1685,869294795721678902),(1686,7969808679346547925128),(1687,1585329197751664672),(1688,106394327382951212360319008),(1689,4169401058205691666464),(1690,7527086821577518686344),(1691,119311374590104),(1692,1085498367784911017),(1693,10469998625),(1694,1115127105272613118710286232465629873531076614),(1695,100617059385486),(1696,1071985919300223194),(1697,64683287219969702352085024),(1698,132507124932784),(1699,103916131229846),(1700,37783101309056312685330464),(1701,13356005721448725102634),(1702,68915413320611904489668742),(1703,8781442908837834277003),(1704,71939794188743396533059756),(1705,8966180598540001484974),(1706,1099011915781652647),(1707,15570804917),(1708,127555631227030),(1709,1053967119656853683),(1710,12282380463),(1711,133602945179823),(1712,8855509141299683229866),(1713,4827778040735130712100415426609286),(1714,70730536269184798213693594),(1715,14362239072),(1716,16242098272),(1717,1558304301049856026),(1718,1630361895557619754),(1719,981870491076845706),(1720,589328374592853540312551121064),(1721,846779546229465235),(1722,70729281732942006387622062),(1723,16174817468),(1724,118209782366361),(1725,15973703895),(1726,124806650757288),(1727,8412557571359201657000),(1728,68915413320611904489603206),(1729,8412526040113757872262),(1730,106115422871725),(1731,134706416476340),(1732,106115489980585),(1733,8043694750228364476572),(1734,500184299868763656465291255862),(1735,1058449279075877039),(1736,1099011914909573335),(1737,8966117539351138852999),(1738,123615100178949695544115210),(1739,8191345281055143190685),(1740,1914091971019407408),(1741,12953551001),(1742,37783101309053563100954672),(1743,68915671624569631903293594),(1744,8781708627814261244039),(1745,129758144315562),(1746,8412584595156257628337),(1747,106115489988765),(1748,1094478076094898346),(1749,133603213631623),(1750,8412557571358731862166),(1751,8412557571358731853959),(1752,12953551017),(1753,842273747645497431),(1754,1071952930192834702),(1755,1044953322795352199),(1756,7969835713590172262538),(1757,12282093703),(1758,1712329),(1759,1071952929991475339),(1760,1103498469489172659),(1761,8781492450084345192587),(1762,8781474434036232470663),(1763,8781501455634198216843),(1764,100617059385483),(1765,8855509141299683270826),(1766,1085498363825406094),(1767,118209782366355),(1768,1026923531660001430),(1769,8781668110261558780038),(1770,16242245812),(1771,133057081671849),(1772,16241819817),(1773,71939166783244619765596315),(1774,132506118185111),(1775,1004423126850265222),(1776,1094495120404078731),(1777,19647258430254539801411598),(1778,100617059377302),(1779,846779546028318867),(1780,1085492866602918065),(1781,1288130101359411214),(1782,119857236893723),(1783,10552519480646496944142),(1784,8892402624496347234472),(1785,119853948862539),(1786,3948017612971300880406),(1787,1071953480082833451),(1788,117659959230487),(1789,98967590600800),(1790,837755298705260571),(1791,963872585039691799),(1792,100953939833753197487767566),(1793,132506722255014),(1794,194066956681238),(1795,4169401060402902859798),(1796,183623408468015),(1797,11806425149670160719904),(1798,1441187618913443865),(1799,842273747176202375),(1800,14351864145614343364618),(1801,197919140020263),(1802,968367938397724810),(1803,134702725259445),(1804,1004423119869763607),(1805,58035413048526161824653461),(1806,216198623187435542),(1807,797162975118229526),(1809,109412398870107956040917039),(1810,1099011913835569335),(1811,8191327264458147258515),(1812,1076485117055426698),(1813,1067475719515660461),(1814,1067467472507240590),(1815,74055598854023834181697709),(1816,117660629778465),(1817,837770148085809267),(1818,1630397080600928330),(1819,4908920070036438360630949676499090),(1820,123315045737123898500644930),(1821,8966135553199758000274),(1822,73147908243494456064647314),(1823,14351864159359312551942),(1824,8215316761691995404733564278341698),(1825,963872585577373782),(1826,8781654582419776725127),(1827,68915671624569631903293579),(1828,13577366650333239713840),(1829,6715403053039013118006),(1830,6936696433977169445003),(1831,846779546229514387),(1832,157240296472602),(1833,129207851728951),(1834,8966117539901095764115),(1835,8781708621766947094667),(1836,1837515931799576582),(1837,212947450041573385342862573574),(1838,166029477404714),(1839,7895909093815544946774),(1840,166037731803183),(1841,157233317150746),(1842,8966203112692330659993),(1843,1360184397399375886),(1844,1999089),(1845,133606434791593),(1846,963856087936098331),(1847,390664928725106378055877600119264175718426),(1848,8892294512816187367510),(1849,16174940335),(1850,13578424996242584346664),(1851,7896075762190894997590),(1852,1071953480082833423),(1853,106115020071065),(1854,106114684526745),(1855,173174826385422),(1856,106115489980573),(1857,1855545175393927200),(1859,133056477839526),(1860,13577366650333239771184),(1861,1292559484488859662),(1862,1032515441575152631514676035643),(1863,7084391996402779259034),(1864,8966189605741135184006),(1865,1032536902406527520764768780347),(1866,97025262704697099954913339),(1867,1558304301117038651),(1868,1734183115005916004366),(1869,6899906540166051127328),(1870,130304678666394),(1871,8597002492448422625334),(1873,8929048374529670332503),(1874,183623811121199),(1875,1094505567106998442),(1876,16241836119),(1877,824256598142697606),(1878,4827778041339778089291836354338863),(1879,8892402625595456192681),(1880,1085498367382225065),(1881,222849156487367541195838472207),(1882,55011880613513621802319896),(1883,450657327018966306025455747096),(1885,16174784685),(1886,8892402625596597043369),(1887,106115422855322),(1888,128105386942614),(1889,102266795909178),(1890,133051376656412),(1891,130855172645030),(1892,995398333932773533),(1893,1103503417291497651),(1894,68915524037110641659805842),(1895,134155251400856),(1896,1071959527396843662),(1897,842273747176177760),(1899,1661890391416995872),(1900,34156139337732941200875552),(1901,3711990471797922629463808468582429),(1902,4169450606599229636640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a710c3851cdd 0x23c65d8c410286 0x24fa0a1c8790ff2 0xe0c2b488c30b9a) (w 0x203a737c57d1002 0x1ff43fb86711c42 0xce443386fe9c43 0xaf4160831b0c8e)) (q (w 0xef41b2819101a2 0xe0c2ae86c7077e 0x268c4ae86c51c42 0xc6e479871b0d9a) (w 0x24fc33e80e71755 0x47c5d5cd79069e 0x39bc0b7831b1c43 0x1140478def0a46))) (q (q (w 0x1140de81430afa 0x744559857d00e6 0xce46bc88648287 0x1c6c1b282ed077a) (w 0xe0c36688f312ba 0x22ec40189bb19be 0x6f40e8814310f6 0x2acc2be8073008a)) (q (w 0x1b4437b87be8287 0x120c25c875a8637 0x222444885890b0e 0x1b1c55c842f0aba) (w 0x1db40e887fb0aba 0x24a436688f31346 0x223c439808f111a 0x2acc26e857d0286)))) (q (q (q (w 0x4ac0de8073008a 0x50e433835c80e7 0x2e0a363c1c91739 0x25fc6204ab38442) (w 0x219c40a87f70722 0x11543cb43918392 0x2e9a22ac6830d0e 0x6a40d2867d08da)) (q (w 0x1e5e07c83a3167a 0x2d259ec07f016d 0xdda737c04b0482 0x1f40d54e8584c6) (w 0x2c00681829d43 0xef449080ae9d73 0x3a7413285ee9dab 0x134c4db4edf8d16))) (q (q (w 0x46c5668155029a 0x1e644c149b78092 0x1f414480b49307 0x16446dd8e0f1b3e) (w 0x1947374e0f8092 0xdd41bd83a51812 0x1c45e483091706 0xddc14681a49cdf)) (q (w 0xe947424ee1874a 0x2e1c6de80be9dc7 0x1f41bb81ab0512 0x5ec024800f074a) (w 0x19cc40b4ee5938a 0x2f5c7708ee301e6 0x3b9e4e2817b1dca 0x3ab2774c9c50f2d))))) (q (q (q (q (w 0x50a756c9c50d16 0x24644f6831f0726 0x20540e483770496 0x6dc02c86949dd7) (w 0x43434ac71b11e6 0x21c47568eea9ddb 0xefc0888eec9dd7 0x3ab40e489ed1282)) (q (w 0x205442f8eeb06fa 0x3b9c101822f0ce6 0x23c1af812b1dd2 0x3ab60bd818b0a56) (w 0x3b8477180f303fd 0x5ec3cb86d31dca 0xcf40dc4ee5938a 0x246415386f912fe))) (q (q (w 0x22d2773c08f0392 0x1a2c15d82c51d5e 0x3b9a757c203138a 0x3b9e02283770496) (w 0x25041df810b0d29 0x64773837d13da 0x114047835f0392 0x14407989469dcf)) (q (w 0x6e40808583029a 0xe4c37c869712fe 0x92c1a989ed054e 0x22740e483771232) (w 0x1a52774c825115e 0x25041df810b021e 0x3b9c774837d13da 0x3b94117804b1d5e)))) (q (q (q (w 0x227441288611172 0x23c1af81c91d5a 0x5ec0c5852b008a 0x2d2085c57f00e6) (w 0xa246dc80950296 0x35fc03e8ee11dc6 0x1a564e28e0f1b3e 0x6e4756c1011ba1)) (q (w 0xa9c37c897f1d5f 0x3b864e2808f0392 0x1d046dc85d917bd 0x3b8415d82c513ae) (w 0xc244e383770496 0x12c10181c91d36 0x1b1e04786c697bf 0x2e1c6408e3d0aa1))) (q (q (w 0x2d405f80671b7a 0x1b1c15d81fd00e2 0xc244e38bc906fa 0x5ec70781c91d36) (w 0x2f7c0258203138a 0x271474d8e0f0d2a 0x5ec5e480450392 0x2f7e5138e388d2b)) (q (w 0x15fc03986950215 0x1a562b5880c8217 0x25ec09581c91d6d 0x1140e483110216) (w 0x28e475143118216 0x271c2a2817f03d2 0x275c1238dd49903 0x271413180130096)))))) (q (q (q (q (q (w 0x26a433789e09b73 0xecc54d82990522 0x79c6dc837706fa 0xbec18489c70d16) (w 0x15fc4db8c811d36 0x11403981c9011e 0x30121d9c3110216 0x22e41ca86c71536)) (q (w 0x5524f0c7ff0392 0xecc4f04c058a12 0x42e022810b0622 0xc46005800d0311) (w 0xece3458d7d1be1 0x8040248b3d1a69 0x134694867c93c3 0x216a59ecd35174e))) (q (q (w 0x1fc59e4c8182de 0x4a2694c0f9034a 0x34d60aa80b7006e 0xa540aa8471174d) (w 0x12405b80bf006e 0x36e423e89a89b73 0x1f40ff808f0392 0x55c01889709b73)) (q (w 0x1fc0cb8ba702a2 0x19cc69389a892e3 0x3a8e5548d7c9c7b 0x3ade187866d0cb2) (w 0x1140478e3d05a5 0xfba770c10b0392 0x19f2772cba71762 0x3c04a4eb79d6e)))) (q (q (q (w 0x52c05f80b705ce 0xeac0d780fb1d6e 0x12401b814c8297 0x52c07c89e10402) (w 0x27862ec86808297 0x123459e8ba70766 0x15144b88ee10296 0x5d429f85471b72)) (q (w 0x42c169857f02f2 0x21a20a5c073008a 0x2b5c68143b38ce6 0x7243928913077e) (w 0xdc60289048a7f 0x12405f80b508fa 0x134033891092e3 0x55256bc0bf0176))) (q (q (w 0x1174284806f013a 0x11f46de8491120a 0x25c409481ff15ae 0xa2c07d853f0ef2) (w 0x69c1be82990522 0x34d204ec07d0356 0x2e1c5d3804d1b7a 0x3ec305453f8ae6)) (q (w 0x6ac0d3809d0522 0x1f42bf868b0a7e 0x2e1c6858680813b 0x6940d38ba70522) (w 0x4407980951372 0x1f42bf809d001a 0x14fe0e48e3c813b 0x1141d9808f0139))))) (q (q (q (q (w 0x6ac70d81a6813b 0x14fe772853e92e3 0x2cf41d581a901f6 0x3016047897100fe) (w 0x30142b985710a7d 0xecc0a5809d011e 0xb4c2bf804500e6 0x30ac682409d8216)) (q (w 0x13540d4414b88e2 0x19f463583ef01f6 0x271459e8ba70756 0x15c407d81a68767) (w 0x3c07c814c8a7f 0x164608d85910092 0xc6a59ec7991d99 0x5d40db81ff0236))) (q (q (w 0xc6e0e4815902f2 0xaec0248dbb0169 0x5e40ba831b03fe 0x24b4471431b80fa) (w 0x1b4407f86f71106 0x17c40d581b90aaa 0x36ec04a80670202 0xaec14a82890522)) (q (w 0x36f405f80b702aa 0x171c77283ef009a 0x7243458ba70d02 0x1f4022808f138a) (w 0x2a5c56b81fe8be3 0xa6414889a908fa 0x26e42b980f30356 0x72418d853f0be2)))) (q (q (q (w 0x1f4022808f138a 0x17c60f38eaa8637 0x25c2602c17902ea 0x30141d9807f0ae6) (w 0x15fc4e2831b0b22 0x42c1698073013a 0xb4c0e48eb4813b 0xc6e04e810b0256)) (q (w 0x1a2c3058525175d 0x17344294525938a 0x1b1c44182bb0a4a 0x221c3fc83951536) (w 0x1144e281c90d16 0xc6c0e48045015a 0x27608582d3013a 0x3872056c55b09bd))) (q (q (w 0x1bca085c33b067a 0xc6e4da871b0686 0x72426fc10b0782 0x2afc1bb4591811e) (w 0x30042fa815908fa 0x3e434181b70b12 0x5443e1897f1296 0x40437a86f910da)) (q (w 0x3874154865b01fe 0x8cc33e822f047e 0xe3c1c989190286 0x724095868b06fa) (w 0x3fe0478591102a 0x15a4363ca8310d9 0x218c1c8855b01fe 0x23c0e4812b0b22))))))) (q (q (q (q (q (q (w 0x164443840ff808a 0x114291857d01fe 0x19c473288c481ff 0x218c1c8c8c30b4e) (w 0x1bce04e85230afa 0xc9c25c8b290c01 0x162423f84830e66 0x268c3e1876d0b0e)) (q (w 0x2a6e2ad86cd11e6 0x6e40db816d0b05 0x22945138bf71536 0x23c0e488d7106a) (w 0xe3c16082bd058a 0x2a6e5ca85888b07 0x2a6a55fc8f30eda 0x92c15586f91296))) (q (q (w 0x6dc1a1815906ee 0x19c42c18abf0372 0x23c2ad82bb0392 0x156c55f458386fa) (w 0x99474f4a9b90da 0x10cc23e886b0c6e 0x1be43a6847b08f2 0x9c014824b0556)) (q (w 0x5645fc83771a52 0x2ff454d81b9036e 0x205442f87f710da 0xe541c7858310ce) (w 0xaec0e4868b06fa 0x276a2c1c08f058a 0x115c0dc833d1636 0x160c363808f0392)))) (q (q (q (w 0x148c2d381c90ab6 0x269449f4457858a 0xb1415d86f308ae 0x114039809d01fe) (w 0xc2426c8e3681ff 0x271c49f867d02a2 0x3fc08f834f069a 0x2742be80730a46)) (q (w 0x115e01386b681ff 0x331a2c1cbe90b0d 0x5a422b46b78802 0x240c0db82a902da) (w 0xefc4a0871b11e6 0xaec162839088af 0x148c2be80450b22 0x148c710857d10c6))) (q (q (w 0x257438d8be48723 0x220a363c6cd11e6 0x1bce2d388851cca 0xe144758e6511d9) (w 0x19c415d82c50de6 0x148c2d380450b22 0x2a6c52a885a9537 0x337a52ac09d01fe)) (q (w 0xaec379816f0d8e 0x72402285910ce2 0xef418b81428b23 0x23cc4ae871b06ca) (w 0x337c15e82c10d9a 0x217c42d845702de 0x16420a1c08f102a 0x1142be85690a46))))) (q (q (q (q (w 0x4ac52a81430392 0x3fc1c884dd0392 0x2eaa0a1c045013a 0x50c1c8c11f0a46) (w 0x22b204ec0ff013a 0x3a6a07fc09d12e6 0x22b40bd81439b66 0x5fc0a14457808a)) (q (w 0x22b422b89b7105e 0x3fc2bf8045138e 0x3a720a1c09d00e6 0x504769445782b2) (w 0x19b433e8ba71372 0x3b8c0388e6f0a7e 0x5ec3cb8e0f105e 0x200c07f89c70afe))) (q (q (w 0x232c03981430382 0xe8c6fd40ff813a 0x9946fd4143874a 0x164634588128ad3) (w 0x1bce0bb8173105d 0x233a3cbc071016d 0x232c15d82c51cca 0x2e741c288d29027)) (q (w 0x23c33788d11026 0x22b407f887b12e6 0x2e6a4dbc045013a 0x1a2c03e89d10a7e) (w 0x1f403f83b294ab 0x247c23e8ad68767 0x3cc46788cd105e 0xa4414c852514aa)))) (q (q (q (w 0x6ac4b8853f034e 0x204c5c38c050766 0x23444698c6b152e 0x26dc0e088030cde) (w 0x1cc2bf808f12e6 0x21ec45688cb008a 0x374a07fc09d01fe 0x378a1d9c68b0b2a)) (q (w 0x24644da837d0686 0x6ea292c08f0216 0xddc15481590686 0x1e9c12589771226) (w 0x140a3d0c6250f42 0xdcc3798e150802 0x193432583751316 0x2aa434586790082))) (q (q (w 0x30e42b446f38a46 0x17dc4668595132e 0x173446787a10bea 0x11404786f30b8e) (w 0x148c554867111a2 0x148c554814310ca 0x3fc29281c11006 0x2744698865008a)) (q (w 0x19c440988d08287 0x219402281430a4b 0x50e04e887b013a 0x35e22b4cdc10cf9) (w 0x148c5d6867d1b82 0x50c43d80ff0de7 0x52c0d54143813a 0x2d245b7845d0297)))))) (q (q (q (q (q (w 0x37ec1f786090106 0x176c5548b4d109a 0x15f44658523109e 0x42c4ed47a18b2a) (w 0x200c4e7865b0382 0x23442ca87a10bb6 0xd7c03988650ce2 0x234c1c2870f119a)) (q (w 0x22ec0a1816f011e 0x27402280ff0afa 0x204e1af83908f43 0xfbc1d5828b08c1) (w 0x16542ed8b4d109a 0x1e8433888d1109e 0x1c3c466881310ca 0x11404788cb0d16))) (q (q (w 0x15f445d816f06be 0x274469838501fe 0xe44432470f8286 0xd7c022870f0a4a) (w 0x27604e80ff0286 0x2da07fc68b0889 0x121c555414388da 0x2bbc29b44458bee)) (q (w 0x253467445258a72 0x121c6ce886a8e1f 0x3aa4339886d132e 0x204e4bd88b88f43) (w 0x4c00780150ed5 0x24662ea867a9197 0x3ac24b8cec50ffd 0x1d024bdc9c50d16)))) (q (q (q (w 0x26de009800f002a 0x22f4414889f12cd 0x235c45289669537 0x156c4604967906a) (w 0xa5c0d34abf91ce 0xa2c6a84ad78756 0x39a2577c68b0bde 0x1a2c4214b1b8cd2)) (q (w 0x33c3a38b469087 0x1a045d785c7112e 0x14ac219857f0a46 0x2ca6422808f111e) (w 0x2e56446857d12e9 0x1542594c09d1652 0x226a5cdc42d0aaa 0x2ca604e88951652))) (q (q (w 0x10b45a3877b1571 0x17d41328b4910e6 0x156c5558ca108c2 0x226c32d866907de) (w 0x19c444c85db169a 0x1a2c5a0885d1126 0x2ebc2e38897090e 0x15fc2918aa90d02)) (q (w 0x23c594888f0a56 0x1a02555c09d108a 0x2e525cec68b174a 0x2262555c09d1556) (w 0x2ca455585950ce2 0x1182555c09d10ba 0x1bcc1c84a87950e 0x1bce326867a8723))))) (q (q (q (q (w 0x2a82594c1c30ff5 0xe442bf4aa184a2 0x18e46504b959556 0x170c3348ba70442) (w 0x1a2c2e68e690d02 0x18e604e8aab1126 0x9446028d9f10e5 0x70c15587fb0496)) (q (w 0x33c3d389a912ee 0x2e7465685c70422 0x2a5c449868b155e 0x2114047857d1116) (w 0x10c41f94b9d890e 0x2d1c23c8ba3019e 0x1f343a6894b0f36 0x247c71182c30f22))) (q (q (w 0x98c67243f3890e 0x16b40bf867b06f6 0x271c5c1881f0442 0x163c1f988730612) (w 0x226c31c8897173a 0x377c445808f132a 0x223c4498b950afa 0x2aac54b8c6b108a)) (q (w 0x1fea1f9c09d112a 0x29547504b9d8aba 0x70c3fd8b87180a 0x225c65084871352) (w 0x165431c83b31562 0x223c5ca808f132a 0x100c1f9888b108a 0x1cc04e88930722)))) (q (q (q (w 0x1ce5558a9718d6 0x1a0a04ec55d14ad 0x5dc40f439192c2 0xfce1448c088767) (w 0x19c439e4639848e 0x30040078013002a 0xdec1cf8c0894ab 0x57c0db4aab86ea)) (q (w 0x218a5d1c1c3172b 0x11145804bab8afa 0x156c222c65b0b8e 0x21ac4388981127e) (w 0x2eb675486710186 0xf2c14882e31929 0x2f960e98e7b14a6 0x3aa43388bab0185))) (q (q (w 0x2eac4304bad975a 0x21aa5d5cea90ce2 0x111449f4cc78ce2 0x19c443888611302) (w 0x331c2958cc91d52 0x2eac0398bad14fa 0xf1415d8950888b 0x1c44474837d090e)) (q (w 0x23c0b78433175e 0x1c0c2be88c50a46 0x114039888504a2 0x1c4622288e510de) (w 0x70c5d5ccdb0ecd 0x2314047809d813a 0x29f440687030afa 0x111443788e50e22)))))))) (q (q (q (q (q (q (q (w 0x2342222c04500e6 0x111622288650ce2 0x1c463cc80151c75 0x2204404808f1745) (w 0x23c0e18dee9747 0x35f25d6c8791002 0x25246204cc785be 0x1e6471d4cc98aba)) (q (w 0xca4198865499b7 0x13e4275815099cb 0x342e5c480729a07 0x342a694cc411759) (w 0x34aa685c07303ae 0x39ec06183cb0ce6 0x3a3437a4d3580e6 0x4c047892d1056))) (q (q (w 0x20fc00a800f0f32 0x24fc1238c9511aa 0x11473d8d350afa 0xa4415d89c5088a) (w 0x1cc1e3837d0796 0x19cc61987a09a6b 0x19a44c080c31026 0xaec2228d350762)) (q (w 0xa44307827106fa 0x342c03983c70796 0x220c12888e284e3 0x1cc0eb82708f43) (w 0x19642a2837a84e3 0xb8c6be8c090f32 0x27141e58ccb0afe 0x260a619c3c7073e)))) (q (q (q (w 0x30cc2be893f048e 0x271453e83c7073e 0x111413883cb1996 0x1e9c503427180e6) (w 0x1cc0eb82709867 0x195c6818c8684e3 0x21341e38329065e 0xb746fd432f80e6)) (q (w 0x75c1e5832f184e 0x9c4432844500e6 0xcbe1cf8be084e3 0x2cf2222cbab15a1) (w 0x75c5c44b3d802a 0x2f442438c329757 0x235441f825111b2 0x309c73d8be5167a))) (q (q (w 0xaec1e3829106fa 0x38725f2c1d70796 0x3212619c8090386 0x1e6c69d81bb1c92) (w 0xaa437c890312fe 0x4046198e1d011e 0xec44d782111a8e 0xf2c14882bb17ca)) (q (w 0x9c402281d7078e 0x31925f2cd0b00e6 0x121c6ce4c3384a2 0x235440388d90ad6) (w 0xe7c15d8b3d107e 0x332c1e383cb06fa 0x319653e81d7184e 0x22e43ff856b1c0d))))) (q (q (q (q (w 0x340e080811f116a 0x9c45f28d0b18c9 0x18f44684be580e6 0x1f2c67c8b650d0a) (w 0x234c5e885f70f26 0xf1c6fd837d0652 0x9440eb8c2705ba 0x233443d8a8d0576)) (q (w 0x9c468588cf00e6 0x1ca138cbe5008a 0x332c6fd463d951a 0x75c5b2cc2705ba) (w 0x1cc5f282710c7a 0x18f62d28aee84e3 0x2f46754859519c9 0x2bbc6b085a51811))) (q (q (w 0x381a5f2c68b1afa 0x3196089856b0386 0x2f925e8cbd10185 0x9c45e88d35984e) (w 0x1cc1e583c70522 0xcc44c04bd19a16 0x2f4469a83c71b67 0xf2c1e3829104e2)) (q (w 0x1fe25e8cd0b00e6 0x75c5e84d299a52 0x151c5554bd180e6 0x30243cc89830be6) (w 0xf246a28d7d0742 0xba46138ccb1616 0x260a555c68b03ae 0x2c2e6be868b1a82)))) (q (q (q (w 0x2f440398aab04e1 0x236463288069557 0x35842be8c090da6 0x35f46fd883f1616) (w 0x1a2c1ce839f187a 0x1141388a7d1b36 0x2aae5558bd100e6 0x33a25e8c1d7184d)) (q (w 0x17d450a4c658ad6 0x2f445554a158496 0x18f43cc4aab80e6 0x17d46a9463d9afa) (w 0x240c3cd862712e2 0x202c04784870552 0x387415d80450386 0x40415d804504e2))) (q (q (w 0xaa449181ba9a6b 0x200c491c08f02be 0xd340808d3510f6 0x39ec4d783290422) (w 0x1cc1388aab17ca 0xa4415d80451a16 0x35e4194863c97cb 0x2aac138829117ca)) (q (w 0x2b3408b81e28c7b 0x2a325f2c34d0696 0x21da31ec0730c7a 0x18f46cd4d0b9cda) (w 0x35ec55a463d80e6 0x35f458583e90b46 0x1a2c1ce839f167a 0x9946c585d687d3)))))) (q (q (q (q (q (w 0x15fc6bc82fb1616 0x38744704b0b8d16 0x2b344c581010422 0x1b4a470c34d0696) (w 0xc8617d868b0642 0xc845be85470bad 0xaec5858d7b11c2 0xfa41e383c5037a)) (q (w 0x1a2c31e89c714fa 0x2f440398aab04e2 0xe2c76d407380e6 0x202c44182718042) (w 0x23ac41a88d7114a 0x20a444f82708643 0x21e440088c7117a 0x1fac0e7889684e3))) (q (q (w 0x7240e387da87d3 0x1a2c24b8aa88a8f 0x546be8cda892f 0x4c007882a8c7b) (w 0x35bc1a64aab802a 0x71c0e187ce9617 0x26de46c89b696fb 0x336e66b848714b9)) (q (w 0x23c243815f14bd 0x34d63e787eb0fb2 0x2382685cd0b1cc5 0xaec6d2834d1ae6) (w 0x22fc55548e1878a 0x244c6f582a89557 0x24a44394d4192ee 0x5642be8bc9111a)))) (q (q (q (w 0x354e66b81b71116 0x362e5f5828f1691 0x1fba694c08f1a51 0x15f46854db999ae) (w 0x397c45c4d0b975a 0x342a6e9c9cf0afa 0x374c2c387791226 0x15ac66b87ce9bc7)) (q (w 0x37ae14f80731b72 0x383e475856b1015 0x34d62c38d3519b6 0x14443b8866f0fd9) (w 0xa7c0398d350a12 0x1cc69a85110fa6 0x3ac4054e15853e 0x23ac6428883136e))) (q (q (w 0x374c6858ce90d9a 0x23c6a04e159c2a 0x273c1384d418576 0x38546a0877884e3) (w 0x8440808e1c9c2b 0xcb41a58e1b869a 0x14242d3867d167a 0x337a710ccb70b0e)) (q (w 0x34a471bc7791226 0x38f63bc89130a56 0x35dc16e8e151c42 0xf140de82bb160e) (w 0x23626bbcdb1078e 0xba42c588e1090e 0x169c47048d9878a 0x35dc14f88d90a12))))) (q (q (q (q (w 0x1fbc28888b88b4f 0xb7417489b691b3 0x1de46a083c491c3 0x6f41e345a78b4e) (w 0x111a2d3c5a71a83 0x37430985511aa2 0x3b3c1f584c70022 0x13cc294857f024e)) (q (w 0x19ec2d68e690ba6 0x26bc1a68acd0cfa 0x1a2c10483290662 0x162c3588d348c27) (w 0xa7c039868b1bc6 0x1f3c63287ea8d63 0x22d46e98ce898cb 0x319646c8c650a22))) (q (q (w 0x162423c84e11ba5 0x23c632863508fa 0xa7c039868b0afa 0x342c6f58a849aa3) (w 0x1d3c63289130c6a 0x1ac4138857d1aa2 0x9c614f80730d16 0x335c3e7815f0fb1)) (q (w 0x1de44898d0b1cc6 0xea414f807304e2 0x9c62d382990522 0x11f431a8ce90641) (w 0xc8665b868b0b12 0x94421689d11745 0x34a40b783670a72 0x1db448986a512ae)))) (q (q (q (w 0x14ac65b83210ef2 0xea4148829904e2 0x1a2c4e28613167a 0x169c1be829f00e6) (w 0xc864e28b3c84e3 0x169c138839d073e 0xea40e387d284e3 0x1cc1388b7d074e)) (q (w 0xbe2138c5a7053e 0x14a17cc68b05ca 0x13cc760461385c6 0x9c2358c67d0cf6) (w 0x2e0c6ea49d18c26 0x2e8e1028241048e 0x121c23e82f91c1d 0x374a17cc5870b16))) (q (q (w 0x36e445c4d0b9bd6 0x1a1c32d89189a53 0x244c3e18d0b1a52 0x1cc17c87790ede) (w 0x9c44e8837d053e 0xd3a17cc57d0b4e 0x1764632808f187e 0x15f417c8a990486)) (q (w 0x9c44e8829f00e6 0x230c7568e0685f3 0x1a2c17c89cf1d7a 0x8144e883b1040e) (w 0xbe62d382710406 0x161c48cc5091551 0x9c417c89d1196e 0x31960478c40987f))))))) (q (q (q (q (q (q (w 0x1f0c3438d0b901e 0x30fc3bc876f1226 0x32dc2bf86b10cb6 0x27441be82f90a56) (w 0x2df217cc5a704e2 0x1cc13882f90c26 0x305c5564271853e 0x169e4d78d1285f3)) (q (w 0x225c2be8b1b1329 0x162c2ad8487111a 0x354c479876d0b0e 0x151c44d87db011e) (w 0x1ac614f807304e2 0x4046ee8e07112d 0x2234196855b069a 0x1444445857d0cfa))) (q (q (w 0x1f6c44d86b10a12 0xa7c03982710a8e 0xd343668e508d63 0xbb4075c15f01d6) (w 0x1ac43fd856b0042 0x2244444881d1136 0x1cc138854710e6 0xa5452749d1853e)) (q (w 0x225c4d4884308fa 0x15f4169808f19b6 0xa7c03985470fb6 0x156c71b8586987f) (w 0x21cc44d8c3f111a 0x30fe14f80730a8e 0x225423e8591112d 0x1db4679858919d2)))) (q (q (q (w 0x337c36688f31346 0x15f4446816f0ab6 0x1f6c61f85111116 0x1cc2a3889b10e6) (w 0xeb44e84c3f853e 0x9c461f8ca10d62 0x1fec0bd8bc8875b 0x1ac62ad856b111a)) (q (w 0x222c2888a2f19ad 0x1cc2a387db0afa 0x31043fd49d1853e 0x2e642c34a2f9aa6) (w 0x23c51788f30eda 0x385c35889d1111a 0x9c42a387db1136 0x6aa358c29f00e6))) (q (q (w 0xdd41bb8097051a 0x15f41d2817b1116 0x156c2b5888d0ff6 0x25e44d868b0aaa) (w 0xa9c1558231042d 0xe941bb86e50496 0x1fec0ac816d0d26 0x31040db80c7020a)) (q (w 0x1de44bb89130372 0x222440e83370b0e 0x1f6c2a38097111a 0x28be138829f00e6) (w 0x30fe0db876119e5 0x164474e889502b2 0x33a423e88971086 0x11fc23b45918b12))))) (q (q (q (q (w 0x5b434d8a3d0e66 0x6e40db80c7020a 0x1de43b68913133a 0x28bc28a85170b22) (w 0x25c4e8888d011e 0x1f6c2a386b11942 0x222440e829f00e6 0x25e1d682711122)) (q (w 0x6940d584d701f9 0x135e4bd8896875b 0x151c04b820319b6 0x1cc13887db0a22) (w 0x33a426b4591853e 0x156c66f88f30eda 0x1644445857d111a 0x80c039889b0a8e))) (q (q (w 0x9c4439829f012e 0x1de44898eae89af 0x22342ad88930b0e 0x40470346b19136) (w 0x90c2ec834f112e 0x156c35885090d02 0x222c2be888d011e 0x9c444d85470b22)) (q (w 0x25c101829f00e6 0x754616409789ae 0x1a3430b8d35136e 0x185c0ea8d3484e3) (w 0x121c138868d143a 0x185c5a242718b16 0x8ac09344d78b9a 0x9c22c8c34b069a)))) (q (q (q (w 0x244c66b42718256 0x9c613887790d63 0x2f82421c9c50f31 0x7545c4497b83aa) (w 0x9c60e3827093a3 0x28be1d483a71555 0x28f61e289d10761 0xb8c4f8c61313e1)) (q (w 0x14441388203040a 0x23a2138c3b5012e 0x310628881c719b6 0x16442db8ab10029) (w 0x27141848b831312 0x164441b8c408b23 0x4ac1da80970d1a 0x3106138866f09ba))) (q (q (w 0x1ed22c8c5910d19 0x3745bf8a390bd6 0xd3409380111646 0x37641848dab0d1a) (w 0xa7c1388c41040a 0x137409583b5012e 0x2c8c06e855284e3 0xd2c1a6821f024e)) (q (w 0x87c25781268bd7 0x87e1a5834d0cb2 0x1ed601081d50ffd 0x2dfe1da8097154d) (w 0x350c15d8e770789 0x23c2fb8487123e 0x22e443b88b3116a 0xd2c2db86589883)))))) (q (q (q (q (q (w 0x336e2d486f2996f 0x344e34085af12d5 0x16ee1a785bb0a0d 0xd1c694c4f50b81) (w 0x336c6c88d130cee 0x16ec689c4a9196e 0x1a3462084a91a6b 0x20dc5bf83b5012e)) (q (w 0xed404b81c704e2 0x8141728a3c9883 0x17a42f54a3d8406 0x184c3ff421f843e) (w 0x71c10f82ed0042 0x22bc44e88251172 0x1a340958c4110ee 0x87e1da809704e2))) (q (q (w 0x247c6a182bb00a5 0x121c10f88b30bee 0x22e443b88b5011e 0x9c46208a3d038e) (w 0x12a469a868c80a7 0x14e02983b5012e 0x22d210fc1d51c85 0x33cc67488b3157a)) (q (w 0x1b3447989a30eda 0x21dc0b7855b19be 0x6b22f4c8ab1172 0x17ae1d483c50526) (w 0x2b5451ec5b10d01 0xd3a620c34d0696 0x19f433d84ef0b62 0x34d63468c4101ce)))) (q (q (q (w 0x350e34085af09fd 0x194c6a186771a51 0x16ec65b834719b6 0x14c2f4868d1a6a) (w 0xed404b81c704e2 0x16ee1d4897a80a7 0x1d422f4c5b90a0d 0x161c06885150a2e)) (q (w 0x268c3b68aa10a6e 0x1b34479844d12ba 0x71c47d8a3b0566 0x231a4bdc16f0ab6) (w 0x353251dc88702de 0x16ec0ea83c7074e 0x344c6208cb69a53 0x288c34683090b22))) (q (q (w 0x48409181e88b23 0x1644110834a9883 0xed404b80530612 0x387c1e240538256) (w 0x16c46ea867b0662 0x8441da80970d1a 0x23c74c45918696 0x34d60ac8a6e9a27)) (q (w 0x1c522c8c1010b21 0x1dac6a1c56b02be 0x206c4b18741002e 0x14c0e385908ed7) (w 0x22bc3da88768b23 0x1ed645c8825113a 0x209651a843d1465 0x1de471e89131759))))) (q (q (q (q (w 0x2e7c41289cf0b0e 0x25c73481d50ed6 0x14241e389c5076a 0x1ed409184ef0cfa) (w 0xcb41e3867d16fe 0xbb406f83130652 0x14c13881c70b22 0xea45aa42718202)) (q (w 0x164634a88ec8627 0x1a323b5cd591ba9 0x20963b587b58b62 0x21de1da8097069e) (w 0x28ce1da8097106d 0x2eb6443825111cd 0x9c6029827110ed 0x242243bc2051835))) (q (q (w 0x35d2484c08f090e 0x36944084c1b85f6 0x37526a8cd7f1a9b 0x2a9c3468c1b0b62) (w 0x25c14f8d510696 0x35422d8c9c5076a 0x9c26a8c34d138a 0x375a138c0530b62)) (q (w 0x244c66645b1840a 0x35d61028dd89aa7 0x17ca029c05304e2 0x23c619427184da) (w 0x4c0078d809867 0x32ee65d88789aef 0xb9610182e51a35 0x280c32d837d15f1)))) (q (q (q (w 0x15ac0754d1b8d06 0x7543e987cf05fe 0x3ae1e283c705ba 0x1f3c2dd83a70fa5) (w 0x1fa43f580eb1a86 0x3ae02987d90fde 0x360673d83a91679 0x19a44d787b50cf5)) (q (w 0xec41488a8c8f6b 0x3ac6cd8d810f6a 0x25c41b8aa7138a 0x13d451040eb876a) (w 0x19342e08a8d807e 0x17541a7834b0cf6 0x2df26c8c2211552 0xec26d8c7d3074e))) (q (q (w 0xa446d88d810f6a 0x27140de83c70796 0x25c6c880eb1b22 0x26a2075c053076a) (w 0x21e23dac08f090e 0x1f4a6d8c7f902c2 0x16ec0ea8db9985a 0x1fac3f48d430f9e)) (q (w 0x294a6a1c7d90fde 0x386a6ebc9c51b02 0xb741d889af0652 0x366c0eb83cb0576) (w 0x2dfc5198d431bae 0x26be075887700a6 0xaec56e852312e1 0x202c40485f706fa))))))))) (q (q (q (q (q (q (q (q (w 0x70c69d83c70796 0x350c6eb89af037a 0x3ac43b8b7f1466 0xbfc42140eb80a6) (w 0x26be2918bba90ef 0x1ed633787b511d1 0x28ce53088fb1001 0x364460d89890fa5)) (q (w 0x2c1a56ecaa70612 0x2eee0758b7f8742 0x381c0808d751aa1 0xa7c56e88370fd6) (w 0x15ac1da809701d6 0x14c3f78bbb0f9e 0x32dc0098be680a7 0x271434689891836))) (q (q (w 0x884184834d154e 0xaec06b4add9706 0x37443b588110b8e 0x22e445a8d030ad6) (w 0x3ac53e89710f6a 0x2eac1da8097135e 0x3ac0298add138a 0x14e14f83b5012e)) (q (w 0x1ed60de8b0316f9 0xe741cf8ba31195 0x29f44e283c70796 0x14c0de81c30f6a) (w 0x91c2df405381d6 0x201c46540eb8442 0x1fac28888b48f6b 0x232e50188c2900f)))) (q (q (q (w 0x15ac3e785110ffd 0x18342338e2c935f 0x1094027460d8c1e 0x10a2212c0b50176) (w 0x15f46c942498492 0x10762d1841c8853 0x2faa53bc61714ed 0x5dc7714add8c36)) (q (w 0x2eae30d8d8a9607 0xb4a470c2e311c1 0x187c3b4421f843e 0x173e30b85ce8ed3) (w 0x125a5ddc68b1c89 0x37c6b944978baa 0x2fae30f8bec97cf 0x2d7a424c68b1091))) (q (q (w 0x187c68e4b5f8b36 0x18062ce860097db 0x82301c59d0c05 0x7bc73a40218386) (w 0x27960ef89e4996f 0x214a305c20b0c15 0x18746d048539a8a 0x350e30b8df09a3b)) (q (w 0x28c2305c2e10c15 0x7342604a318386 0x33260e18cc88983 0x2b6a103c2071d79) (w 0xfac5c04adb8c2e 0x2e0666084b30992 0x23326a8c28f1811 0x7544014d738bee))))) (q (q (q (q (w 0x36460848a609b17 0x37ea6c9c1bf1015 0x2e8c59e4d9b874e 0x2e8e14889c5073a) (w 0x79a6d0c2991ac1 0x36444054dd7860e 0x18743464de38fd6 0x22d46f188829bd7)) (q (w 0x37c62ad85869bc7 0x1faa4bcc3a912f1 0x6fc4014d939b26 0x2bfe1f88afe9c2b) (w 0xf1267ac20519e9 0x12a42a44e1b859a 0xe2c0af83649c3f 0x38b66888c409c43))) (q (q (w 0x85a58cc5091631 0x1aa437f86e50006 0x167467c400383be 0xc6411880030b32) (w 0x2a841b382ab04fe 0x1e3437b8251125a 0x5bc36686d112ba 0x77e30c868c8007)) (q (w 0x337a118cceb0561 0x373a001c08f0006 0x24472b4319860e 0x33ae16c8bea8b33) (w 0x263a6b0c1e51ac1 0x67405c498f8242 0x23c155419d817a 0x21cc0e787d89c6f)))) (q (q (q (w 0x156c5b08a889c7b 0x390e2ad8a0296c3 0xeca722c4871979 0xece0e187fb02e6) (w 0xdd4125837d13d9 0xc1c0f24e4986f6 0xefa72bc37706ea 0x2e14314490b9216)) (q (w 0x3cc0e8814c9cbf 0x1e76135879c9ccb 0x2232736c1d10349 0x7245944b9d973a) (w 0x39be0e4881e9653 0x39d644a8d6b1119 0x2a721d9c1c90765 0x1dec65e4a9d8616))) (q (q (w 0x39de26c81ac8ef7 0xddc036801118ed 0xe0c1b34e8d9cae 0x226c2b587fa9d37) (w 0x38c07286589d3f 0x3ab60e48ca09d53 0x3a4a757c7c50ae9 0x311a758c95d070a)) (q (w 0x99c1bd4eb58242 0x440bf8c769d6f 0x3af621e854898ef 0x3b062d185a50c61) (w 0x3b1621e817f0a9d 0x25b649082c512d9 0x2912487c4ab121d 0xb143124ebd9d7a)))))) (q (q (q (q (q (w 0x27bc034854a9d9b 0x3b4e08387e89d9f 0x2baa6fbc2bb1bed 0x12945224edb8202) (w 0x7fc6b04ee187d6 0xa4c0424d6183d2 0x280a042c0b7017a 0x31a44b54293872a)) (q (w 0x3b8e2e68ba498d3 0x22cc45a82931171 0x90469c4ee58ffe 0x3b9e6a185cd1c06) (w 0xd921ddc6a10775 0x36c07e4ee982b2 0x1dee3bd8cf29dd7 0x3bb64738cf3118d))) (q (q (w 0x2302777c45f0885 0x3bb429b88cb9196 0x1b5a778c7c31346 0x9e42cf8753046e) (w 0x12ec24e8bc117ea 0x141224ec3bd0d0e 0x12723a9c03b006e 0x5bc29b40d181a2)) (q (w 0x1f8c6f98bd29de7 0x37d25e9c865119a 0x72444a4ef5820e 0x7244464ef7919a) (w 0x1dee0b7877a9df3 0xe1455c89611405 0x233c45d88cd1be6 0x28b40224efb911e)))) (q (q (q (w 0x24a466f85e5010e 0x1d9c3b1891313aa 0x23346f985f71572 0x33ca516c8cf1176) (w 0x6fc3ed4efd92ae 0x7143e74eff8ff6 0x5941c5895a9e03 0x1fa24adc43302cb)) (q (w 0x16320e7c895039e 0xfd61fa8897090e 0x235c25d85fb1639 0x2a243448237106a) (w 0xe145fa8b5b1406 0x280c2fb83609e07 0x14cc1fa8f03112e 0x1de43928cf30866))) (q (q (w 0x1f0c3b687cd12ae 0x232a1fac5870ede 0x1f22781c88d070a 0x230c7818487165e) (w 0xd9c065849c965f 0x5bc47d8ef3070a 0x1f0c1fa8831112a 0x1c9448986a512ae)) (q (w 0x161c3bc876d0ede 0x225c24384168197 0x32c77b84330392 0xdf41e340cb965e) (w 0x127674b88c2882f 0x255c219836119e5 0x9444ad43618f9a 0x383408388f692b7))))) (q (q (q (q (w 0x1c163828ae0965f 0x3a5e1f283e70ae9 0x2b9a782c669156d 0x290c2ba4f079d82) (w 0x3c1e30b8f0708ca 0x3aba784cef91175 0x2dbe5b7859508d6 0x1c6c38e870d0e09)) (q (w 0x1c6c4798cde8e0b 0x24e45ad4eaf808a 0x2dbc783493986ca 0x3c3604780449e17) (w 0x2674787c3f11979 0x280c24987c109fe 0x2d7a788c4870d4e 0x3441b24f138826))) (q (q (w 0x1dbc3528ef106ce 0x33a44a18ce90ef2 0x3bc6241875081a3 0x255c4a585330b12) (w 0x2c7278ac71b0e46 0x2d6c5e08bf5046e 0x10cc1fa84bf1e2a 0x1a2434385f90bf6)) (q (w 0x12e423f8ef08bf3 0x255c4a585330b12 0xfd42fc87c10f92 0x8ec78943f58866) (w 0x1e6c5038585019e 0x17dc1b084870eda 0x207444b8895111e 0xd861c283870712)))) (q (q (q (w 0xfd435280c906c9 0x7243b386cd11f6 0x235c24e816f1d62 0x32644b863b106a) (w 0x3421fac4dd1e22 0x22540b781c90e0a 0x34631d883111c6 0x178406783f116a5)) (q (w 0x26743e689cb197a 0x17dc24387c10f8e 0x32424ec4331406 0x3bec06883f50d16) (w 0x155426e8b6f06c2 0xe4467940c99e16 0x258467940d18bee 0x257474943619406))) (q (q (w 0x194a1fac6cd0723 0x25ea2fcc6790b56 0x41c7034705820e 0x3444db47c7838e) (w 0x19a40b785bb11aa 0x15dc5b7867d0cb6 0x32478585551552 0x20c650983ca8193)) (q (w 0x19f477c865b075d 0x22341c288bb090e 0x3c2c06488c30aaa 0x283c6a08ce8875f) (w 0x2dbc51788c10bee 0x15dc1d785551552 0x32446188bb090e 0x2a8c55c40c99e16))))))) (q (q (q (q (q (q (w 0x121c47384330392 0x231c2aa88d316de 0x3c2c06488eb1136 0x25866908044875f) (w 0x25ee5e88e7b107d 0x16ec4188771107d 0x16ec4bd4a1383aa 0xebc509857692f7)) (q (w 0x70478040c98192 0x32e0658efa875f 0x32a509cd73119d 0x155426e8b6f15ce) (w 0x11941f685090c76 0x2c7606484cf0aea 0x27fa5a9c2c51185 0x348457380451426))) (q (q (w 0x2ae43b189d5119a 0x22ec46684330aaa 0x133c2ba846507da 0x27fe2fb89fe97a3) (w 0x238c46b870510d9 0x1f1c43547058fd6 0x1db43e689ff0fd2 0x11438284870b0a)) (q (w 0x2582382c63b1a42 0x13744e8870500a6 0x2f442bb85090aaa 0xaec1e447058a46) (w 0x121c0ea837d0b1a 0x1f0c57388c31196 0x23040e385870ede 0x2f4429187050fc2)))) (q (q (q (w 0xfb42bb85090aaa 0x324267857508ca 0x121c4614705963a 0x28743098dfa93a3) (w 0x71c3f54b1d985a 0x107e20f850697a3 0x2b9a382cb6f0e09 0x18ec0654c2d937a)) (q (w 0x6f420b83608197 0x23344678a2d02de 0x10cc5254a2d8d16 0x21b40e38ef49ae7) (w 0x3a4a778c7eb11c6 0x1de43b786a5082e 0x75477884870b0a 0x316c0224417945a))) (q (q (w 0x28b420b80970b0b 0xdf44654417876a 0x75415d87c30792 0x121c2c3858d0ede) (w 0x22ec46088c3038e 0x13cc20b85550fc2 0x23c461680cb0aee 0x155428484eb137a)) (q (w 0x324382852309ba 0x105e66f88ba8197 0x299a065cb6f0195 0x10cc2aa8ab9038e) (w 0x1fbc28488c711ce 0x32c4698b6f0a46 0x73c46640c98192 0x223c0e088028197))))) (q (q (q (q (w 0x37c32c41cf9652 0x16f22c6c501189a 0x16842d189bd09ee 0x4640a745a38d16) (w 0x17e4281470581e6 0x28b64ab8e82937b 0x29ca533c1bd05d5 0x249444b4b298b8e)) (q (w 0x30b61d78efe924b 0x3a0e4078a5711cd 0x2f524a9c9531c15 0x2b9a5eac8e315e2) (w 0x3a4e267857507da 0x3bc6181825d0f31 0x34e2713ce2719a9 0x2ddc5e54d398c2e))) (q (q (w 0xddc77883749797 0x302e1148c0a9de3 0x3bd617082e71929 0x2bd277dc92f0f6d) (w 0x2bd628085050926 0x3bfe1158123142d 0x1fd4034817303c9 0x11947494f019b52)) (q (w 0x3a4e78384cf0aea 0x3c1e43981c910f5 0x35ca785cad50699 0x7a2788c76313aa) (w 0x2ddc5e58f1382e6 0x3c5e24388e29e2b 0x1e6c67483b9140d 0x121c3c887cd1296)))) (q (q (q (w 0x16477e879a8773 0x1bc45368257140e 0x292c2f2820f0f02 0x121c1c9838f0772) (w 0x21ec219849d0bee 0x21f444388731106 0x187c14f88191102 0x35cc4ef8a029dfb)) (q (w 0x277e46988cd119e 0x35f278cc04b02ad 0xdc2ea82b904ba 0x100411485030b86) (w 0xe947514f1b8c3e 0x3a8e09e8f1b1e2a 0x3a8c78dc64b0cf9 0x974167829c9d47))) (q (q (w 0x8a46db85d51afa 0x8747634db79e2a 0xe946db4ec78c3e 0x11b409e8ec71afa) (w 0x2e7c27584f108d6 0x3bf42d08d211d46 0x17126dbc5550c76 0x3a8e30f84010452)) (q (w 0x24bc0b981e506e5 0x2f2e5bb8bcb1e2b 0x2f5c67ec61f19f9 0x3a8c5e5819b074a) (w 0x1f1461c857507da 0x18ec2aa8efd1b6e 0x2f5e2bb8e930192 0xb1424383b91b39)))))) (q (q (q (q (q (w 0x220c43d80451ae6 0xee6440888710e6 0xdcc1bb8177125d 0x262c326867e9b6f) (w 0x393c0f24efd84e6 0x36dc77e8263125e 0xee427f85ab151e 0x3a4c2bb8bd70b1e)) (q (w 0x24826dbc5550192 0x233c6218d7313b2 0x276646988cd111e 0x21ac4718acb0fd1) (w 0x1f34565cd6d112a 0x161c3bc876d0e4a 0xeb412581bd13b2 0x163c0f4817706ee))) (q (q (w 0x5dc7894e4f8a12 0x11e42198f169dfb 0x26740478f1388f6 0xfc44ec85870eda) (w 0x4941d68507037a 0x13c5154f178a12 0xde413982890406 0x3c5c008830d012a)) (q (w 0x155478080451dfa 0x11b4291813d0b1e 0x2da139c5a1173e 0x38142c34a2b832a) (w 0x28ac1d681bd13b2 0x141c0808031008a 0x342008eff164e 0x2e7c478846d04e6)))) (q (q (q (w 0x4f46db85090a46 0x163c1dc85a11d2e 0x324749857717ae 0x1f1c3f442738aaa) (w 0x23346dbc86b11c6 0x262c0f44e978f1e 0xc451583749e2f 0x161a78ecb710ea6)) (q (w 0x234a065c8cd0196 0x151c2c34f1f9426 0x32c21985e11e3e 0x1d8c4ab89d50eda) (w 0x3a5a065c1590a6e 0x148c06583790496 0x3bfc0228f1d0a12 0x15d4232846d1e2e))) (q (q (w 0x124c25684c90ca2 0x2f5c2c783b904e6 0x15540648e930aee 0x17c72789bc8197) (w 0x49418186510c9a 0x30a41ba837703d2 0x50a02fcf011dfa 0x15d4764814388ca)) (q (w 0xdc33e84d50c9a 0xee420085030062 0x3c6c2aa80c90b1e 0x1f8c0e289d884e7) (w 0x33cc6db4379911e 0xddc1258aca89ab 0x255c3e684d502b2 0x161c3bc876d0e4a))))) (q (q (q (q (w 0x9cc28483790a8e 0x1cc022805f1dfe 0x2f5c2c783b90196 0x15540648e930aee) (w 0x35b45b188e680bf 0xdec32b824b0cb6 0x32e2c3876d0f9a 0x141c04383f11e25)) (q (w 0x24bc1b5812500de 0x26741be80cb061a 0x238a139c5870eda 0x308421988951c16) (w 0x1de439282730926 0xdf42c785470b0e 0x226c70588ea84e7 0x151c37980ca86f3))) (q (q (w 0x148c4ef827309d6 0xdf47778aa90a12 0x1142ea81a30336 0xe941d18d7d1566) (w 0x15dc2c783b900be 0x2f5c2aa80c91d26 0x2c9c47882448197 0x1a2c3db8651151e)) (q (w 0x2c20082230b86 0x67c6be85d50196 0x66c1d181a3074a 0x163c2d083b900be) (w 0x15dc74980c90aaa 0x148c56c405f97ae 0x3b643cd8e3d00e6 0xb1424385f7140e)))) (q (q (q (w 0x220c43d80450866 0x32e440888710e6 0x3c020cfc9531405 0x5dc78a42239dfe) (w 0x9ce327867c848b 0x24bc1318aa91811 0xfb4122837506ee 0xee62aa80cb1872)) (q (w 0xc4515827306e9 0xee45478b710ea6 0x1554065846d08ca 0x3bec55480128063) (w 0x17021dcc3a51872 0x10040078c450baa 0x66c1d283b90016 0x32c61c83ed0062))) (q (q (w 0x2c0c00940318aaa 0x1d4e1228efa8773 0x140c3278a2b0f6d 0x171433e803d0066) (w 0x1554065840118e6 0x3bec0cd875292a7 0x1a2c24b83b912a6 0x11b423283ed0062)) (q (w 0xc62aa80cb1872 0x1f8c162808f1905 0x223c43288cf1886 0x254e0838ccc8337) (w 0x8a4dec86d0fd6 0x166c18f82850676 0x35c5b38ed91c16 0x2252011c1db058a)))))))) (q (q (q (q (q (q (w 0x84401185c11e1e 0x26744de84871c6e 0x1db439289771226 0x17540cd85870ef2) (w 0x98c0de8c09045e 0x441bb83ad0496 0x11461c8753048a 0x8e2918f010a12)) (q (w 0x223c3f181c50335 0x161c4ac84d48337 0x14240ac819b0a8e 0x381c1a18e00848b) (w 0x38da26ac487011e 0x26744de84d5122e 0x1de43b689771226 0xeb40de819b0b0e))) (q (q (w 0x3477f8045048a 0x11b41f685550046 0x8e29185091872 0x26f47058a031129) (w 0x1c9448987c306f2 0x151c2c387790ede 0x148c28480450336 0xc247858a388337)) (q (w 0xc4011837d0336 0x17c3e285750196 0x15dc064855517ae 0x3be476b40239d26) (w 0x8a42e185c714e6 0xc630f8bcb0802 0x1f34158858f17c5 0x1f0415d821d19fa)))) (q (q (q (w 0xe944658d9d1556 0x187c018837d0746 0x230c24388c10bee 0x212c77c8ed88063) (w 0x230c2fb88bb0062 0x231c43c888d1182 0x15dc06485550046 0xdf474040239d26)) (q (w 0x2ca2018c61f093a 0x267428486810f36 0x1140478b471492 0x21ec21985f70062) (w 0xc644088871106 0x168c7788195078d 0x17e1d08d211b12 0xc62aa8b7f0061))) (q (q (w 0x1f8442587c710c5 0xe8453e805f0446 0xc443c88c31176 0x15dc06485550046) (w 0x13ac33e40239d26 0xaec1be8c9c8063 0x284406b405f877a 0x32e1628e5c8193)) (q (w 0x8a0cac26b1881 0x23c61f402396de 0x1fec0c388948337 0x916688892e8447) (w 0x233a02fc05f0781 0x21920e6c80b039a 0x244c3c943798392 0xb8c16e8982875b))))) (q (q (q (q (w 0x1356111888c87db 0x1d4e2198c990a65 0x212e3fa80691b51 0xd44661812103c9) (w 0x27666f28dac922f 0x1c2a4efc0371b89 0x112385c68b1b8e 0x15840b24a2b856a)) (q (w 0x22040c387f882cb 0x23ec6fe418790f2 0xa145af4a49836a 0x2312565c6290c4e) (w 0x2dd430f81611af6 0x41c3e38487008a 0x75c468880d0fda 0x2b660de870303aa))) (q (q (w 0xc6e162831b1241 0xaec16283cb1131 0x2d9e1988a549653 0x2aa41e3867d143a) (w 0x2dbe3818523066e 0x23440e4810b1369 0x16bc2828101011e 0x1a2c38185230d02)) (q (w 0x23a430f88571652 0x23745b788990c2e 0x2f8e0e488d097af 0x23c162810b0635) (w 0x42c0eb88988217 0x23a442b8bd7037a 0x1e9a18dc6170c3e 0x1bec31483431aa6)))) (q (q (q (w 0x30a624388d097af 0x30a4594808f17ad 0x23a434085c703ae 0x2ca63818523175e) (w 0x2ca40de88dd16dd 0xf1c1668b669653 0x19f419b8aa90796 0x1140eb87030a46)) (q (w 0x6d2594c8dd1652 0x1c9448983bf031a 0x35c58f87a7067a 0x23b20c6c4870c52) (w 0xe543434b678ad6 0x5740ad8e1096df 0xd4c0da81b90d2e 0x2dbc4764bd7867a))) (q (q (w 0x2d9c674876f0f86 0x22640e8880d11a2 0x2ebc47481bd1652 0x1c0c291867d0cb6) (w 0x30a657f847896cf 0xd542b5894917ad 0xccc26c866c97af 0x1c0c29181511302)) (q (w 0x1c3c47444d996ce 0x347a336ca83077a 0xe14406888502ee 0x347a387c37d072a) (w 0x2d9c7264c458746 0x136408e81190e7a 0x1c40d34c998e06 0x19fc2e98b871987)))))) (q (q (q (q (q (w 0xacc4628c990662 0x40446e8c45110a 0x136408e81190e7a 0x23a40858045090e) (w 0x3e45948899175e 0x3116381852316ce 0x5e45ba855b1189 0x1cf40808c4502b2)) (q (w 0x121c26c811d0232 0x1c0c2918baf11d2 0x17fc1638ad2988b 0x19b46748bd70ee6) (w 0x20e445388db0ad6 0x166447245ff890e 0x1f0c1df8a030576 0x33a43bc876f0e4a))) (q (q (w 0x42c022870f0636 0x46439e8baf11d2 0x2ca444c84d9023a 0x295218dc7030a46) (w 0x4fc05a82cf05aa 0x5e40388091034e 0xc6c2aa855b118a 0x1c3c2ff880d188a)) (q (w 0x2ebc474810b008a 0x136408c811d0e7a 0x2264381852311ba 0x234419b8b671652) (w 0x2ca444c8be311da 0x145c5ef88ec8637 0x383423e8589120a 0xb0438d876d0c6e)))) (q (q (q (w 0x23cc30b85cd0576 0x23c66688e9136a 0x20e445388db0216 0x1fb40e28357020e) (w 0x2eba26cc8d10636 0x33bc31b8467173e 0x1c0c46e85cd05b6 0x136626c80450c3e)) (q (w 0x1a6c02380ed0265 0x145c39986ad14da 0x2414044808d0a2a 0x23cc35d894b126e) (w 0x41c38d871f0e46 0xb2424381c506ae 0x145428b87328b33 0xc9406289e68bff))) (q (q (w 0x24dc09b8089011a 0x162c3bc89130d7a 0x23b2336c10714de 0x1cf62ff870f944e) (w 0xb242cc8e0d0cda 0x20e445388db058e 0xc6c3f681c506ae 0x231622588d1090e)) (q (w 0x23964a58a991209 0xf0458f87230b8e 0x1fb40e28357118a 0x231646884870636) (w 0x121c0e28a11163d 0x17fc3878e0c9423 0x284416488390b32 0x1c0c46e88c5173e))))) (w 0xc6c3f6835711a2 0x2ccc8db114e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,34458333872108710631170080),(3,3874194599633979097127),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(16,309515236545801054768156917789),(17,133605495619799),(22,127242025229758921382625287),(23,62871522110316105037971596),(24,134155385626835),(32,8781695138456325701800),(34,1425454),(41,106115153797167),(43,100957481266341228285886534),(47,792353563128780953336347557920),(57,14966702233),(66,62871669612204502398615688),(69,122407096840666035289022479),(75,1004403328727646255),(78,481938492549734414),(79,806240550365814922),(86,4612122917624860860448),(87,1080949679992610877),(97,117660227911766),(100,7969502399932907520032),(101,1360149214235320362),(102,282270278373146871828672757766),(103,13577366650333239771233),(104,37783212016547850265255962),(105,127242468005662085500534803),(107,4169432588352093552672),(115,134704335896755),(117,1071980968410489001),(122,64383048328715367900954771),(123,8117409665079062012051),(127,8670987650769452613770),(133,508942495712141344),(158,133604757168309),(161,995408228329308296),(165,39216688545572550453213186462837874828),(178,4612095886679368613917),(194,119859250954395),(195,579421831705618373486062075918),(198,279805884528767037000967782429),(202,71032767692543465094471831),(205,3948017612970495574042),(206,7674696811760306995336),(207,309519165923766780676683456544),(216,8781708636061403816090),(230,1080949679992610849),(231,12886179873),(239,16175055023),(240,23757406307),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(259,1085498365033414825),(263,23757471843),(267,1324087979945549830),(269,1071957328373555342),(271,117660227706966),(273,579413972580698003048348516366),(278,819750800968704134),(280,71939720181063231424790694),(290,601710797078850408706309668998),(292,128103306305670),(298,17780452848009533727295386665674227718),(299,10994520702001000833034),(300,10994736874783114616842),(301,10994736881380184383498),(311,837765199746654346),(312,8781708649256550097035),(313,133605160018099),(314,589330187723269991831885373575),(320,212523165492200682788326650029407069528578917757329434),(329,114852565058373786924490781),(337,130845172359183),(338,2028404386283927211470834052063238),(345,37782510941179011878092822),(361,117660630597718),(370,1085498367785050281),(373,106115489980576),(379,4317051569788667977746),(380,73450287299403638893879442),(391,837769598330101906),(392,119859250946183),(393,8412584596254762442891),(396,118210050842771),(397,133051175551031),(400,100617394946216),(401,11585037196439035723823),(403,63140865383266934065693321275441217602),(407,106115422855328),(410,959382731724595378),(420,100616455241779),(430,247605237042488134778759692312),(432,37783101309053563839152154),(444,100059920646177),(456,126039482375448200147861563),(470,2973983),(471,85772108046369),(473,7084391982655930638369),(476,8412557569709195894923),(477,1661864000654606384),(493,1288059731944095769),(497,14794739153262386675778),(500,8855301930079440609313),(502,68916815367747544823505052),(505,1026919682966642856),(506,86749393237972751969910843),(508,1468220762355195910),(523,10552519447661148233760),(526,1094502817254269082),(527,4503227309703843643596704584941708),(528,1094495120404390089),(530,53198934889711962890010758),(532,1094495120471548039),(538,119311374540951),(540,12175328519691929477130),(546,4612167953617443332110),(554,517249969260297448407461202620828797698114),(555,130304678666267),(560,1071985919098724522),(581,111234162421339913628229664),(587,124259780976809),(590,589297241801150067164668715068),(603,1085482420906836129),(608,4612122915974116999197),(618,579421831926979302370979348494),(619,16174940353),(620,1090003608625750071),(621,73752592532275843088703636),(623,2398324453953180532750),(656,1026940026482163865),(658,7017998479299053705291418459914246),(664,6494033124652764741768),(666,240188176272891670371462545434),(671,66196547657538609962229900),(675,105563317608481),(690,123314123386407213708361757),(692,972894080295428275),(695,2028478672963555933725056765018140),(699,14832844956),(700,3023201),(705,106392187177829395190956064),(706,12282150958),(710,601707171592830304607492587702),(712,1089956879381831773),(713,16242262243),(715,8929296118144344219787),(716,73144218453289562108600375),(721,133606032531671),(723,1089975026156232870),(728,16242319529),(733,12953428125),(740,1067475172176052429),(741,197919140020264),(743,16174882992),(747,1071985917487882413),(749,1099011915513610422),(756,8375821726793006899350),(757,8117436682278578372756),(760,100615112966278),(764,1099011914238410951),(767,123314123386405014953541657),(768,277331515939561726010775109666),(769,307042076882487431396084695084),(773,132507124793517),(774,1080994218401595534),(775,131957302050988),(776,72846562335930364978766032),(777,12953395357),(789,15906709713),(796,1049464069583937707),(798,73450656238788712510881960),(817,1675403390463148084),(818,1675407238955171892),(822,9135466939252958748913662437443771212316725739545),(826,213862662717494),(839,14351864145614343323654),(840,1860046026913366058),(841,14499438098204019736582),(842,8928926761944420720733),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,3449143),(848,3023169),(849,1292559484488826894),(850,3547451),(851,37783101309053563839332412),(852,14499591230488700059682),(854,3350793),(855,14647165183078376472610),(856,1950106470561611801),(857,3350805),(858,3186967),(859,1058473470210654343),(861,3449113),(862,3547417),(863,2329486767356351424437063343924869841002446768916767563810),(864,3318043),(866,3416349),(867,86742825904327642453377050),(868,3547421),(869,3023135),(873,963869287847886934),(874,238054401114126),(875,14794739135668052885538),(876,14499591248083033849922),(877,219909976670262),(878,215511930159158),(879,224308023181366),(880,4612122915974116933661),(881,3186983),(883,3350823),(884,3186987),(885,3219755),(888,3350827),(889,133606233890995),(891,3481903),(893,34155991687194967395319822),(894,3350833),(895,282280554095039643588122443794),(896,6973711533059362496566),(897,16242098231),(898,65289927079803932852248712),(899,3121439),(900,3547447),(901,8228090126223656927371),(902,3383611),(903,1012708096353835794439290028066),(904,601707776203323071159241900200),(906,309519165923766777377276010522),(907,3350845),(908,80273610948675),(914,3547457),(915,3187043),(916,34458075653734221088358466),(917,3187015),(918,14647165200672710262850),(919,3219811),(920,14942313105852063088706),(921,15052993570294320398402),(922,3219787),(924,3318087),(926,2698545354398838909484462851773503894999810073),(927,3187019),(928,1080944184179867760),(931,3023183),(933,3481935),(934,3514703),(936,282280555275775397087943393298),(937,3948017612972844777486),(938,2892119),(939,3449175),(941,247614909629780805311978291224),(943,12802603372845937917984),(944,2842911),(946,3514715),(948,127558516924591),(949,133056477716630),(952,16309223605),(954,1099011914909311159),(955,3210003717241516040217),(957,3948017612972710477883),(958,1418702609883955260),(965,3121521),(966,3416427),(967,3948044635120968810538),(970,132506319511753),(971,7674566196924746129544),(972,1026919683100868776),(974,8781708649257690849419),(976,8855491099955487432747),(977,8412526041763226640530),(980,3416435),(982,35365286459720864111280180),(983,122408351372412926619615298),(984,11806208973589243494429),(985,8633923006042299809964),(986,810742502202245148),(987,8633918497494601515146),(988,1053958323832209555),(989,34156139261156903793066016),(990,190767415115790),(991,11142657661718971670542),(993,3416445),(994,133605831188693),(995,4169401060403439853593),(998,3383659),(1001,810742502202212376),(1002,9003105606939157643476),(1011,1288077326948761614),(1017,133605831123122),(1018,1094478076094898330),(1027,8855401009271242760281),(1032,106115422879917),(1033,14362787964),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1041,184170345349134),(1042,1089993167896633494),(1043,14315123807345938333762),(1045,981864992377716826),(1047,80273610948704),(1048,118760209195168),(1049,333304857480085518),(1051,1974494),(1053,8892402628897749467340),(1055,98967590600828),(1057,98968060395688),(1060,1004403334030155942),(1061,1094478076094898315),(1062,1103504516400398432),(1063,133606435119305),(1064,819738705199775883),(1065,1085498367650693292),(1066,68916963058801972490772634),(1068,1288079525166833686),(1083,1094475326778867880),(1122,8929147432278780551223),(1125,940906974040123966614305194044),(1130,1053941280395296874),(1132,963853891463290969),(1136,106114953126000),(1138,1932171790000980033),(1143,1504264404458881094),(1144,125359158403281),(1145,3383583),(1146,2629919),(1147,176473763954710),(1148,8781713157805590659276),(1149,1288079525166710806),(1150,1292568830941724704),(1151,102261024579611),(1152,133606435258566),(1153,3383599),(1154,1585320401054597185),(1155,194065949999126),(1156,4169401058203879604246),(1157,19647258394225192691089440),(1158,1026940026280878283),(1159,8191345281056015605907),(1160,584376615431939793531317059724),(1161,3547423),(1162,1058448728514674830),(1163,64986515114354248252702858),(1164,1384537),(1165,100617059221639),(1166,100617059246215),(1167,309519165923712734181814820878),(1168,11806425149669892284448),(1169,2176931999320914501654),(1170,8855301932278463569979),(1171,12282380311),(1172,1288079525166710798),(1173,10551974509357860085774),(1174,11142315338119512449038),(1175,1094477525801844870),(1176,11806479192865622130736),(1177,574470071142725062103885766746),(1178,309519165923789298674753200160),(1179,1288082823433101326),(1180,309504657079788838461712367642),(1181,37782510824073876493189162),(1182,8338793074022119030830),(1183,15571017881),(1184,2398346971950310670350),(1185,3121505),(1186,106114617516192),(1187,963850593868234838),(1188,1292586425543950368),(1189,3514721),(1190,2892097),(1191,1445708812874547232),(1192,2951812344557387202574),(1193,1288059733152104473),(1194,707150362641645626),(1195,3383643),(1196,2892123),(1197,37782879880570133010571293),(1198,3416379),(1199,2580767),(1200,1818670),(1201,80273610948732),(1202,869296994744795292),(1203,594245071879327059109264850984),(1204,1071957328440713386),(1205,1094495120471548102),(1206,34154552733070276633559054),(1207,66498926925102680015872140),(1208,133055269535772),(1209,12214599767),(1210,117660630564928),(1211,3547439),(1212,869290946961080477),(1213,106113409425532),(1214,100617260753046),(1215,3514655),(1216,16376324249),(1217,68916815340722098231640220),(1218,1932097572630560800),(1219,8412584596255769239727),(1220,106115422896301),(1221,103366643826827),(1222,29319845722916825407553568),(1223,8191340775807120760979),(1224,8781708627814328426662),(1225,1062978718233223343),(1226,133055269830720),(1227,133606502391978),(1228,19647258394225192422604814),(1229,1071957328440713358),(1230,3383631),(1231,2892111),(1232,194069171585038),(1233,3416411),(1234,15637381232),(1235,2744607),(1236,436896997979717646),(1237,128107466850390),(1238,127556637876399),(1239,64683287418149527574257753),(1240,132503702003891),(1241,85766269542459),(1242,2398328957551801188366),(1243,1080962878159519856),(1244,66196252509633430609363084),(1245,119857237196827),(1246,86447051359340069157986336),(1247,1771099121151471960078),(1248,8191327264458348347539),(1249,869297544702107818),(1250,229),(1251,102816619372691),(1252,1085498366644265136),(1253,3481969),(1254,1012721393541574235948188811274),(1255,14631010397),(1256,1080983763846643793),(1257,94905289007684416478355482),(1258,3481963),(1259,792727553399939208),(1260,8412557571358933221526),(1261,37783211921949166198521888),(1262,8966176069101918019757),(1263,8781474434036232544391),(1264,16175005865),(1265,130307833036972),(1266,2028404386284037923462673126735878),(1267,2028404384168011861222355525255174),(1268,2170465435547780508135207559380998),(1269,11142315338119445266446),(1270,19647258394225192691040270),(1271,71939720181062681064751242),(1272,7121280980950436905129),(1273,1071985919098314891),(1274,1071985919098216587),(1275,32644945066126123295170586),(1276,1418692713071067178),(1277,1071960626908471438),(1278,11585073225236054728730),(1279,109412398870107955571154991),(1280,1071952929924366478),(1281,14020088508102268911676),(1282,1094495120404332698),(1283,13577366650333239574576),(1284,7084252354570109820987),(1285,999917328870465671),(1286,68916963067816319242567830),(1287,106695673137442950270910544),(1288,65286163660235535534129177),(1289,1080992561818869856),(1290,71635164107590728847581198),(1291,1094477526070509718),(1292,1094477526070542490),(1293,869297544030929050),(1294,12953428128),(1295,1657386792259428400),(1296,119311374540934),(1297,133603213631638),(1298,8966117539351138853014),(1299,123617277192009961460531234),(1300,8966135555399117086874),(1301,1071953479747092526),(1302,1562811199614844960),(1303,8043649714780571410522),(1304,436899197539819542),(1305,10552519480646496944150),(1306,999919527894032538),(1307,1288077324331466777),(1308,1094498968359362743),(1309,119859250692123),(1310,16040788135),(1311,134156727967954),(1312,1292566082363932698),(1313,133606837780693),(1314,8634076146574324023500),(1315,11806479192865420607517),(1316,10552375365460568571926),(1317,13356005721448725102666),(1318,132507124760752),(1319,132506118127792),(1320,12986944727638752886807),(1321,106115489833113),(1322,8929251052458102587560),(1323,1558304301117038621),(1324,72846562326914918312706221),(1325,134702725243050),(1326,1292586425275514912),(1327,3579064711049474424846),(1328,1288061931168702486),(1329,68916704768357243251392650),(1330,12765709902292852490266),(1331,106115489980449),(1332,29319845736440270149648410),(1333,3579064711052293357600),(1334,123616834470152191827386402),(1335,3579064711049474424854),(1336,16309215445),(1337,1657386792527921249),(1338,7453250304037310546059),(1339,132506319249577),(1340,133605831123154),(1341,2028456387322249135360833805762570),(1342,106115422724249),(1343,16175169744),(1344,1103515514603757734),(1345,72842392754699580916334624),(1346,1585381974309830688),(1347,601710798849949524908637053062),(1348,14020088509750865256508),(1349,309514329630138468605683433504),(1350,14564253847),(1351,999917878962176135),(1352,12765561280206480253002),(1353,12282151047),(1354,1508768004824694864),(1355,12282175623),(1356,1900633),(1357,539769061058762446553242501160),(1358,1094498968963309715),(1359,13577312604388260847663),(1360,11585037213481465954351),(1361,1562802403186180128),(1362,116010759110803),(1363,1925342),(1364,1769641),(1365,981883686357368922),(1366,133604757135541),(1367,130857051807913),(1368,133605830877365),(1369,133603213631657),(1370,1071984269831356616),(1371,16376537304),(1372,1558296054712582203),(1373,132506453704913),(1374,16175161566),(1375,1053962166686457949),(1376,3579064711052024610830),(1377,16376307865),(1378,8191340772507713495179),(1379,869297544366366874),(1380,183631797157902),(1381,7464206532773866210142081138360354),(1382,12282380423),(1383,309519165813032273038830600224),(1384,1558314197728321565),(1386,119861331779735),(1387,4462605538907061055616509398958228),(1388,73147133255039736710135863),(1389,72842392754699580916326432),(1390,133606435012778),(1391,52174511276858908223245567086349860904),(1392,1032515441575152628765896966170),(1393,134702725242923),(1394,134155653800114),(1395,1085496168359370960),(1396,16309354677),(1397,999917328870326407),(1398,1878069771875614780),(1399,71335294344913888814252206),(1400,1080983767806246939),(1401,3394610782210772647958),(1402,549710667369743574253500448782),(1403,1292568831210225696),(1404,13577902622674797863020),(1405,8855509141299683631306),(1406,119861130215514),(1407,999917878961037335),(1408,128105319366710),(1409,102815948316811),(1410,1026942225639629000),(1411,12953551005),(1412,1878069771875745852),(1413,8043604672736178430090),(1414,13577366650333239771216),(1415,157240564908054),(1416,999920078253801499),(1417,8377184878184582828580199610146858),(1418,1950108670390173718),(1419,1085498367248351432),(1420,999917324843294803),(1421,16309428405),(1422,106113610784864),(1424,1558314196654506013),(1425,14161469587),(1426,544757697290793403921059741836),(1427,999917328870269063),(1429,12323893262000872570952),(1430,132507124760745),(1431,2398346975798601400345),(1432,132506856399049),(1433,11806353092076122865689),(1434,14020088509751939129436),(1435,999917878961135687),(1436,8966117537701804040339),(1437,73148203422957272563351750),(1438,1026921332435419304),(1439,1558361475721682970),(1440,130857052070089),(1441,1071980970558021767),(1442,1085498367650955457),(1443,1504264404458881038),(1444,133606502392010),(1445,8191327264457341984921),(1446,133605831139541),(1447,8966117539350199099539),(1448,1085496717980950733),(1449,8855418989581737271343),(1450,68915893012521213693763723),(1451,7674768884197953224840),(1452,999917328870596743),(1453,11806479192865622130720),(1454,6694002338150520328914122431856711),(1455,3874140543242431954978),(1456,37783211944481459865616416),(1457,37783211944482009621430304),(1458,869297544299282528),(1460,8892402628897749467339),(1461,1071984269831356585),(1462,130857051955366),(1463,14020088509750529499165),(1464,999917878961684615),(1465,8929066404873044705419),(1466,3579082725447983906838),(1467,846779546028187787),(1468,851282596369686674),(1469,6369280803736230665563365718851643),(1470,85772108308513),(1471,12953542813),(1472,599233709365912283561411625098),(1473,133603213631654),(1474,1661881594719895584),(1475,1026942225773822109),(1476,16174817440),(1477,1711436585126142012),(1478,2150183021712667094620374800023562),(1479,37782916796570231252451357),(1480,4169450606599229603872),(1481,13355924648406880313355),(1482,1288061931168702478),(1483,122060220735638),(1484,1998937),(1485,986403777450582091),(1486,8043645193034236928064),(1487,125358889951436),(1488,999917878961954951),(1489,869298644482187441),(1490,1071984269831381206),(1491,125358889861273),(1492,8966117539901095518355),(1493,133606435012781),(1494,1053944575707963435),(1495,1974488),(1496,16175005897),(1497,1769673),(1498,972870438983245974),(1499,14020498342264422539323),(1500,128106460799126),(1501,1004403334030155911),(1502,1089990971155439762),(1503,16175030487),(1504,11806479192865622065184),(1505,14497259701),(1506,12765709907790813421594),(1507,134706416484541),(1508,842273747780214938),(1509,8965964399368870273158),(1510,534827880072597838668734529568),(1511,534827880072593335069107159072),(1512,1080947480969617441),(1513,4746623644123352340063695841746976),(1514,39881586497183740525574657474623152142),(1516,596759038582136555363808968904),(1517,134706416558269),(1518,1000285777286411091199117246489),(1520,106115489964192),(1521,133048557903905),(1522,100617260572810),(1523,103366643605651),(1524,819708464737247286),(1525,12282364079),(1526,8375632554165831827623),(1527,14020088496554242351149),(1528,15089733922307694616582),(1529,11806479192865420779552),(1530,114859759342597481028821024),(1531,117269494144196338226946082),(1532,14942272563556993163270),(1533,11806208973589042167833),(1534,122105197422654854925770786),(1535,102816485294234),(1536,819754099772031030),(1537,1085498367650955439),(1538,986388934245441670),(1539,133605831155925),(1540,1026919682631098536),(1541,130853696299143),(1542,132502896590990),(1543,1058449279075868826),(1544,133606435135701),(1545,8892380107049778143374),(1546,8892402596458196713614),(1547,981904030141407378),(1548,999920078253801619),(1549,8633945524040772264110),(1550,1071984269831037097),(1551,1589821252104241226),(1552,29319845736440270149992480),(1553,4169401058205691543566),(1554,100059182276633),(1555,12953395360),(1556,100953497265085985509793806),(1557,8117414157133615882380),(1558,105563586494497),(1559,7121294492848293650486),(1560,8597119583838906024076),(1561,3947873480190435123238),(1562,8966176091094164095180),(1563,601707171482019217629267410998),(1564,133605830910133),(1565,96768768688297),(1566,7121294495598012334134),(1567,3948017612969488891918),(1568,1022435325195247754),(1569,8006855301971831169081),(1571,8966144560948835467414),(1572,864795044317896860),(1573,98416425255046),(1574,8966135548799832473746),(1575,14020088509751536091181),(1576,1094498968963571890),(1577,1094498968963571893),(1578,16616688737389691836617105506075492358),(1579,73450582456316567458594962),(1580,134155721171148),(1581,12282355862),(1582,64684099083895969310842941),(1583,8781438389294415822982),(1584,8892402627794479456427),(1585,8781668101465398689926),(1586,1288079524361404445),(1587,1071976021816295590),(1588,73450656243293413999018188),(1589,1646745),(1590,16175161549),(1591,132504104689837),(1592,72544330885527006025695386),(1593,130857051480199),(1594,72846562308900519803453616),(1595,73148203427459771806474379),(1596,134156727541907),(1597,132507124908198),(1598,11585118260682304167978),(1599,1974361),(1600,837769592356388891),(1601,19647110851798349490888718),(1602,1080966175620202523),(1603,14362083383),(1604,12987070831177165439005),(1605,163425616307353245215308726278),(1606,55010294243072226074476576),(1607,1089968428347703360),(1608,1089970077414260850),(1609,71939498851661743459262606),(1610,837768498281513018),(1611,96768768688270),(1613,71939498793112749145948328),(1614,8781496958631842013354),(1615,8781496958631842013357),(1616,864790096045736000),(1617,8781438404139701985426),(1618,130307833077932),(1619,8892402628897749205164),(1620,102816283992218),(1621,8191340768108727459987),(1622,1071980970490773638),(1623,1094505567106941094),(1624,1094505567107219622),(1625,995415378779332754),(1626,71937949244090909535092874),(1627,1657522582549143597),(1628,132505715417264),(1629,981886983817895994),(1630,1504261105521393734),(1631,1504261105521393678),(1632,8634076146023963771018),(1633,8117288054694580748427),(1634,8670987648018593210506),(1635,8892353066758370107560),(1636,436899197002948622),(1637,106115422920864),(1638,157233317150742),(1639,1071959527463968907),(1640,1099011912359174291),(1641,596759038581951883037591830699),(1642,67103352950441142543122578),(1643,1288077325338148889),(1644,1071953480082858119),(1645,133606703653043),(1646,1071953480082710663),(1647,1288079525166833696),(1648,8191345281055142944907),(1649,8670969634721742692491),(1650,133605830926517),(1651,1067475718978773158),(1652,1585329197751697440),(1653,12953510063),(1654,7969898751338826875028),(1655,16175169712),(1656,914332989407846546),(1657,1558304301117038618),(1658,1089973376687399081),(1659,8191345281055680061597),(1660,13355929156955920621615),(1661,133606435135689),(1662,15168037033),(1663,8412701704141543784598),(1664,1085497818096672980),(1665,4868231438084531699681922143084576),(1666,981896331680506002),(1667,128651182694475),(1668,134702456807590),(1669,10552240239879561535520),(1670,1089954680358510679),(1671,12953551023),(1672,1071953480082833547),(1673,211692274780995606),(1674,12953444512),(1675,7969961801733609947271),(1676,100065759387672),(1677,940945658153299779342371217500),(1678,1058448728514674823),(1679,6936818041062713122950),(1680,1818799),(1681,8892199938323725557814),(1682,100067235512335),(1683,1080963972637270070),(1684,68915892917942872001626246),(1685,869294795721678902),(1686,7969808679346547925128),(1687,1585329197751664672),(1688,106394327382951212360319008),(1689,4169401058205691666464),(1690,5718927560397696532502),(1691,119311374590104),(1692,132506856063145),(1693,10469998625),(1694,1115127105272613118710286232465629873531076614),(1695,100617059385486),(1696,12953550881),(1697,1085491767225467048),(1698,132507124932784),(1699,103916131229846),(1700,37783101309056312685330464),(1701,13356005721448725102634),(1702,8412584595156257628333),(1703,8781442908837834277003),(1704,1067478468093370536),(1706,1099011915781652647),(1707,15570804917),(1708,127555631227030),(1709,1053967119656853683),(1710,12282380463),(1711,133602945179823),(1712,8855509141294314242182),(1713,4827778040735130712100415426609286),(1714,70730536269184798213693594),(1715,14362239072),(1716,16242098272),(1717,1558304301049856026),(1718,1630361895557619754),(1719,981870491076845706),(1720,589328374592853540312551121064),(1721,13356005721448725102683),(1722,1982633),(1723,1026919682631073959),(1724,118209782366361),(1725,15973703895),(1726,124806650757288),(1727,8412557571359201657000),(1728,68915893012527261007716505),(1729,8412526040113757872262),(1730,106115422871725),(1731,134706416476340),(1732,106115489980585),(1733,106113677393948),(1734,500184299868763656465291255862),(1735,1058449279075877039),(1736,10551929455767185498137),(1737,1080949682677350433),(1738,123615100178949695544115210),(1739,8191345281055143190685),(1740,1914091971019407408),(1741,7121294487350735511648),(1743,68915671624569631903293594),(1744,72544330894539155700162730),(1745,129758144315562),(1746,8412584595156257628337),(1747,106115489988765),(1748,1094478076094898346),(1749,133603213631623),(1751,8412557571358731853959),(1752,981886983817609243),(1753,118210185044121),(1754,1071952930192834702),(1756,58337017233059922631131160),(1757,12282093703),(1758,1712329),(1759,1071952929991475339),(1760,1103498469489172659),(1761,8781492450084345192587),(1764,100617059385483),(1765,8855509141299683270826),(1766,1085498363825406094),(1767,118209782366355),(1768,1026923531660001430),(1769,1004388485320908886),(1770,16242245812),(1771,842273747645841542),(1772,16241819817),(1773,71939166783244619765596315),(1774,132506118185111),(1775,1004423126850265222),(1776,1094495120404078731),(1777,708174245916458613843268861984),(1778,100617059377302),(1779,846779546028318867),(1780,1085492866602918065),(1781,15772401839),(1782,119857236893723),(1783,10552519480646496944142),(1784,12987070831177367224352),(1785,119853948862539),(1786,3948017612971300880406),(1787,1071952929722081323),(1788,117659959230487),(1789,98967590600800),(1791,963872585039691799),(1792,100953939833753197487767566),(1793,132506722255014),(1794,194066956681238),(1795,4169401060402902859798),(1796,183623408468015),(1797,11806425149670160719904),(1798,1441187618913443865),(1799,1080949679992873053),(1801,197919140020263),(1802,85768349687833),(1803,134702725259445),(1804,1004423119869763607),(1805,106115489980589),(1806,216198623187435542),(1807,8966117539901095993546),(1808,1414199006430904349),(1809,109412398870107956040917039),(1810,1099011913835569335),(1811,67103352950441142543343768),(1812,1076485117055426698),(1813,1067475719515660461),(1814,589328073173028348253332357271),(1815,74055598854023834181697709),(1816,117660629778465),(1817,837770148085809267),(1818,1630397080600928330),(1819,166029410254886),(1820,123315045737123898500644930),(1821,8966135553199758000274),(1823,14351864159359312551942),(1824,8215316761691995404733564278341698),(1825,114852565058373787260248124),(1826,12322934006826255736902),(1827,68915671624569631903293579),(1828,463043377573595008880301309966),(1829,6715403053039013118006),(1830,6936696433977169445003),(1832,157240296472602),(1833,129207851728951),(1834,8966117539901095764115),(1835,6936818045460759527558),(1836,1837515931799576582),(1837,212947450041573385342862573574),(1838,166029477404714),(1839,34155991763778153507848224),(1840,166037731803183),(1841,157233317150746),(1842,707149264204226696),(1843,1360184397399375886),(1844,1999089),(1845,133606434791593),(1846,6936682921528952782988),(1847,7084207325725359611937),(1848,8892294512816187367510),(1849,16174940335),(1850,104580717454782197068726298),(1851,74054823978158554413744268),(1852,1071953480082833423),(1853,106115020071065),(1854,106114684526745),(1855,173174826385422),(1856,106115489980573),(1857,12766200827090043633755),(1858,846779545893945483),(1859,133056477839526),(1860,13577366650333239771184),(1861,1292559484488859662),(1862,4908892835657731628581331590660230),(1863,7084391996402779259034),(1864,8966189605741135184006),(1866,97025262704697099954913339),(1868,1734183115005916004366),(1869,11584848044703789326362),(1870,130304678666394),(1871,864776896872423488),(1872,8117414164280642871450),(1873,124259243778183),(1874,183623811121199),(1875,1094505567106998442),(1876,133605830647955),(1877,824256598142697606),(1878,7084360466806669582369),(1879,1445751144004935712),(1880,126039482375448200147902523),(1881,222849156487367541195838472207),(1882,73450656243292862095245459),(1883,842270998598467723),(1884,119857237680263),(1885,16174784685),(1886,8634076146574324023435),(1887,106115422855322),(1888,132507124932816),(1889,102266795909178),(1890,8191345281055344517259),(1891,13288988841),(1893,1103503417291497651),(1894,13577312604388730609711),(1895,2654107219811121707669984299500325437902733454),(1896,1071959527396843662),(1897,1053925882802397207),(1898,96722920708922994317451296),(1900,34156139337732941200875552),(1901,999917328870203415),(1902,4169450606599229636640),(1903,8670987650767372263578),(1904,8966171584196203208917),(1905,1085498367248376022),(1906,940906974040105969258225909825),(1907,8892402628897346601134),(1908,1414215499172503602),(1909,954879131560116373),(1910,12766200861174904094746),(1912,73450656103665879947215002),(1913,1558296054712647739),(1914,1085469776858718266),(1915,128655746220065),(1918,1022419930287661190),(1919,1094492919501873287),(1920,8965964399369407144070),(1921,7707909931336695836263705259753531),(1922,133606837780661),(1923,105565598990369),(1924,119859653066785),(1926,1425423),(1928,12802603399237438554203),(1929,100954161428872561898864654),(1932,972870438983245972),(1935,131957099700320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289c71c85fd1799 0x2cac2288a7295a7 0x1db43b9899d1396 0x2a545954451890e) (w 0x1144674844f08b2 0x121c39d87890b96 0x383456988ec88a3 0x20e40e282c9090e)) (q (w 0x1c0c46e8b9f1422 0x1fb41ab88d111d2 0x2a5646d88a70636 0x1a6c02380c50265) (w 0x24dc0da8089011a 0x1c6c38f88f30d76 0x166422886ad152a 0x41c33988390a2e))) (q (q (w 0x2e7c50882c9038a 0x234438188dd118a 0x229c18d87ed06ae 0x1c94706445191d2) (w 0x11442c5866d0ef2 0x2e7c50882c70592 0x13644748487118a 0x20e445388db11ba)) (q (w 0x1fb40e283570e06 0xbaa228c8d10636 0x181c2c98d43096e 0x2f0c52a8d511d76) (w 0x33bc24683ef173e 0x16c41748b450b9e 0x1c0c46e86170b9a 0x226424882eb866e)))) (q (q (q (w 0x302c212448d88a2 0x21c0478045191e 0x1d0c39b8b5c896f 0x156c28b872d0db2) (w 0x11dc674858b0ac6 0x1d2c3b680cf08f2 0x6e436888f31396 0x1a5456c44d9838e)) (q (w 0x187c25b459983aa 0x136404780450b32 0x1234225846911a2 0x11f46de86810b8e) (w 0x41c33988a711b6 0xbac474831b0fda 0x23b422888991552 0x12de64783ca891b))) (q (q (w 0x136644c808f008a 0x22622d8cc310d01 0x15ac3e344b7896e 0x19b603e880d11a2) (w 0x2f0c33e8bc70785 0x23742d8866d14aa 0xbac474831b0fda 0x16c647683371552)) (q (w 0x2f0c33e8bc7078d 0x23742d882dd14aa 0x1122d8c3371552 0x12de44c85b1096e) (w 0x123425b859911a1 0x226417588e911da 0x164456c448d88a2 0x244c49b84d903aa))))) (q (q (q (q (w 0x71c243858b0ef2 0x1fb4246850911a2 0x226417588e90636 0x3341a242eb88a2) (w 0xf040da838f0546 0x244c3848e0d16b6 0x3361ab81070e4a 0x24a4151c8f516b5)) (q (w 0x11465f580448637 0x12361df8e0b0576 0x177c27484950871 0x172c39986250a1a) (w 0x11e423d84850902 0x1b8c10b800107ee 0x1a7434b87450f12 0x1bdc3a582a704f6))) (q (q (w 0x8cc18f87571396 0x25044da86cf0da2 0x23c0848cd71c3a 0xc7c1ae43f7858a) (w 0xefc1e082850466 0x1bdc38d86250552 0xb1436888f31396 0x1256684867c86bb)) (q (w 0x267425bcc290371 0x4844e044d991e6 0x14c16288988b23 0x166646882eb10de) (w 0x7622d8c1231235 0x164a2efc0b900fa 0x46c6258cad04d6 0x89c69f8c5b0696)))) (q (q (q (w 0x21bc04780450c3e 0x309c6c0466d85d6 0x70c44c880d14a6 0x234446e81bd0392) (w 0x11234ac2eb10de 0xf1c02983cb130e 0x2f0447646ad83ae 0xb3c16a8d7f110a)) (q (w 0x89c5f5834b0576 0x21bc46886ad1132 0x2b2a384c8dd05d6 0x8d4003831f0912) (w 0x16644df835d1242 0x1c6c246870910ae 0x6e436888f31396 0x2ebc474883911b6))) (q (q (w 0x234435688990d2a 0x8d646e82eb10de 0x142411a80870cd9 0x234428585110a1e) (w 0x8d668684dd09c6 0x1e6c2c484590c4d 0x4521aec4890eda 0xaa40db8027018e)) (q (w 0x23cc481808f0372 0x1d7435a83e306ba 0x236c09585190eb2 0x22640e48235114e) (w 0x2344175886f00a6 0x1ccc1ad870e88b3 0x1c6c1ae89211c16 0x226441c88a711b6)))))) (q (q (q (q (q (w 0x2344175886f00a6 0x384c2448d9886bb 0xf043c188270e42 0x41409780590d1e) (w 0xaa40db82a70206 0x23cc481808f0372 0x236c22c87ed06ba 0x22640e48839114e)) (q (w 0x2344175886f00a6 0xd7463f88e886bb 0x11fc2ac858886bb 0x14041968d8688b3) (w 0x323c5f54489869a 0x22644688053008a 0x21ba28cc2eb10de 0x1242336c2eb17d6))) (q (q (w 0x269c5a3469588ba 0x1ad627a86808d5b 0x1c262438acf11d9 0x17346bf88e9110a) (w 0x26b476382890b8e 0xd2c625803f13be 0x21bc46e861f044e 0x72433682bb05d6)) (q (w 0x3722387c8d10a32 0x89c656859304d6 0x2c175886f0c3e 0x2ebc27a89ac8e3f) (w 0x171c38444f58b9a 0x9ac44285930ed2 0x23a40488d3f04ce 0x72433682bb09ea)))) (q (q (q (w 0x1c3c38f88d10a32 0x21bc62d82eb10de 0x40c34d44f585d6 0x1c2630c8c148cdb) (w 0x26d2387c17b1b3d 0x21bc080811f0a8e 0x14641da88d105d6 0x1cb674581b88e3f)) (q (w 0x1d0e27a808f10ad 0x1d160058011024d 0x162a3abcbe30a31 0x234431b847d1c0a) (w 0x1d5c08084f510ae 0x11bc23581ae8eb3 0x51629483ef028a 0x106c2e182111c39))) (q (q (w 0x203455d8a7f028a 0xcc433583330dc2 0x32447348baf11da 0x1d6415d82e105ce) (w 0x234446e86170b9a 0x40427a88570a32 0x51645b82350eae 0x4043ab82351211)) (q (w 0x23a446884f510ae 0xd720a2c8b7028a 0x215c46885170a2a 0xc945fe433389ea) (w 0x158c476435d826e 0x6e4479876d0b0e 0x1d5c46881010e86 0x250413d872c88df))))) (q (q (q (q (w 0xd641ad8bfd03f6 0x1c7c1ae83bc8cd7 0x146441c88db0cd6 0x47c3f684f510ae) (w 0x1aec175886f028a 0x6e4479871b0d9e 0xd763ab81010e86 0x11bc1ae84830e61)) (q (w 0x236c2c5858708a6 0x23cc3b688d1114e 0x1d5c08087430372 0x23b471c868686bb) (w 0xedc33e869d0cb6 0x20e445388db06b2 0x1d0c0dc86cd0f86 0x145c28487570202))) (q (q (w 0x146415e82c111a2 0x47c3f6835d0666 0x215c175886f028a 0x11fc468445389ea) (w 0x1624227847688df 0x1b443a588d108de 0x1d0c0dc88f30eda 0xef439e87570202)) (q (w 0xd7419982c108a6 0x1d0c0dc88f30e36 0x236c0a2811f0fda 0xbac4378839114e) (w 0x13d442b851911a2 0x31520a2c7570202 0x31c02c80270466 0x6e40db82a9054e)))) (q (q (q (w 0xd7618f891312ee 0x236c1e083bf011e 0x215c28c8839114e 0x162c3bc872509ea) (w 0x1034023445391a2 0xd641de83250276 0x1aac5fb86b9022a 0xa402d868f0012)) (q (w 0x11dc0db80c70fce 0xb040478ccd1d4a 0x244c35e899d08a6 0x162c3bc876d0e4a) (w 0xbac41c88a711b6 0x13d442b851911a2 0x11e10b82aa8013 0x11f408ac6171499))) (q (q (w 0x1a6a09dc2bb0012 0xa9c063802700b2 0x240c66681b70552 0x20da013c08f11e6) (w 0x289c1ad87ed00e6 0xefc27a883911b6 0x23b471c85190782 0x16646888a711b6)) (q (w 0x1c6c0138e3911d9 0x20e445388db00b2 0x2424184f510ae 0xf0202cc13b11a2) (w 0x26343bc872506ba 0x23c09d80590b0e 0x234441c88a711b6 0x16627a88570a32))))))) (q (q (q (q (q (q (w 0x16209dc5df0179 0xd743a7405998fe 0x1c6c75283c1077e 0x1cc28284d907e2) (w 0x229c46d83330fda 0x14240a285191072 0x215c0478235116e 0x267c2c4414589ea)) (q (w 0x29fc14a8114846b 0xcce3038cee85d7 0x2211fc23f16bd 0x16447488d1090e) (w 0x234424381448013 0x215c02c88e90b32 0xefa004c00909ea 0x16639283c106ba))) (q (q (w 0x40c09b80c50369 0x5164bb87be818b 0x221aec4890cfd 0x2646885190392) (w 0x10360d388f102ad 0x353a229c0ab035d 0x244c0dc446f8022 0x9e613c869c8913)) (q (w 0x2b0226cc08f1065 0xe5470544f5890e 0x16662a08afa8a33 0x207a2efc55b0a65) (w 0x244768466b8122 0xc1c06e837a8d57 0x1c7e183834d0d73 0x1cf60be80e11981)))) (q (q (q (w 0x2b423a1c74708f1 0x48c40f47579e22 0x89418381e28eb3 0x14ca3aec34f069a) (w 0x1d1c23b47839346 0x1efe11385c48e8f 0x33a04bc097111d 0x1d8429d47ed9396)) (q (w 0x4c0078d628ec3 0xb446308708901b 0x20e641184768e13 0x215e0b787611251) (w 0x21be5198a4910f1 0x21943f189bb165d 0x117447c4885911e 0xb4464f48998bda))) (q (q (w 0x15542c448a78c32 0x23160e28b2e916f 0x16f2468c2191091 0x36d246dcab50832) (w 0x324c15b48dd84c2 0x1a2c75348ed8d16 0x23e60e28a3691eb 0x195a4c3c4e50369)) (q (w 0xf6a4cfc3310652 0xe8474049c182c2 0xd3c21a86809423 0x18bc2d682b0886b) (w 0x1ffc0e188ac8c5f 0x6f4665421f843e 0x309c3694a33843e 0x6f410f832f1466))))) (q (q (q (q (w 0xdc0a7421f9c62 0x12405f80bd032e 0x65e2ad88b8829f 0x251a519c0f3034d) (w 0x61a51bc0911bce 0x19cc4354a499976 0x19347014a4d9166 0x80252ac2410cf6)) (q (w 0x22e254ac13d01ca 0x23c26f4acb8bee 0x2b4e430821f09bf 0x39ac76f8c390da5) (w 0x2c7e4598ad98b2a 0x2e940ac864d18b9 0x1a0433d81b51026 0x244c1e083bf067a))) (q (q (w 0x35c3bc85c70e4a 0x11430f821f19d2 0x22b4430870315a6 0xdd452a88529653) (w 0xefc1be88a71de2 0x39c408a4a558c3e 0x1624284847d1e0a 0x2c3a595c21f0b0e)) (q (w 0x244c1e08a55067a 0x26ac59587790e4a 0x87c0618b29116a 0x11443087031162) (w 0x374a587c8ad15a6 0x17346908a5502f6 0x303416d8cd294ab 0x30c0db80871da2)))) (q (q (q (w 0x2ca62e6861f043e 0x39c416b83a31de1 0x3a746534b2b9162 0x2b646e98b2b19de) (w 0x1c6c4798b2902b2 0x22c410f85cd14aa 0x2c3c0cb88ab0c3e 0x2b4c0228d21115a)) (q (w 0x295643087030186 0x2c7a472c8e50f49 0x204c6e98a0702f6 0x34840cb88ab090e) (w 0x2b6643087030186 0xdf43ff817b1de1 0x171c2ea83bf031a 0x2b643d388e50e4a))) (q (q (w 0x22ac52a88b5090e 0x87c4568b0f032e 0x30c56980451162 0x305a0c6c8610e06) (w 0xb3464e419799a2 0x100a472c25d073e 0x2aa4476841b0076 0x2394369821d1d8e)) (q (w 0x23b64588d210c3e 0x22ac6668c891c31 0x1f243ab89131296 0xe8434287ff0f96) (w 0x163c32687b306fa 0x1142ee821f174a 0x17dc345865b0a12 0x23b43458207116a)))))) (q (q (q (q (q (w 0x2aa410180c315d2 0x19ec43087031026 0x121c5c28626840f 0x22d42fb88ad14ab) (w 0x14244098207106e 0x634445821f1552 0x87c5658a5495a7 0x37e422b8a6e94ab)) (q (w 0xb7c039847d19de 0x30c10f883705d6 0xb7c52a88b485bf 0x14240c6888b115a) (w 0xeb61d68d7285bf 0x23b456982df0da5 0x1c0c0c6888b15d2 0xb7e34080c310c2))) (q (q (w 0x115e1ce839f0da5 0x1dc40728545182d 0x34844768ef1027a 0x398a52ac4571162) (w 0x39841bb4ad3843e 0x29540228ad302b2 0x1e9c4bb891308ae 0x17544d58acb0c4a)) (q (w 0x218438182df0b8e 0xb7e0c6888b0186 0x174c13288f507dd 0x2a9c45880410da6) (w 0x222c61c88ed0c36 0x176c33380c3031a 0x1c0c16f88b30b2a 0x1cc294404190c2)))) (q (q (q (w 0x1042ea8b6a831b 0xb7c45985950c36 0x2daa020c8610e06 0x1c0c16fc5950c36) (w 0x222a476c5d510c2 0x32e445a82c5040e 0x29342ea82bb031a 0x10402288ed1552)) (q (w 0x81c333867a840f 0x81e2ea88610e06 0x2a644568df91211 0xb1444583cb03ae) (w 0x1141038837116a 0x175402082bb043e 0xec5108aa8840f 0x33f45f68ec7056e))) (q (q (w 0x81410182070c3e 0x80201dc0410576 0xc0c6ab8cd11316 0x15841b042078cd2) (w 0x5640be8a4d15fa 0x1ffc74789971026 0xe9414c8947125e 0x3b4451b809106fa)) (q (w 0x302c10386d304ba 0x295430f80410576 0x30c43087030076 0x229e75d88a6840f) (w 0x4f478284c718e9 0x293c23388a70da6 0x23b630f88b119de 0x204c57e87570ffd))))) (q (q (q (q (w 0x79477884af0746 0x293468882b1152a 0x30e42c78e530b5a 0x302c10388b1027a) (w 0xec69088ed116a 0xaec06188610e06 0x3a3a510c61f0082 0x16b44a3892f1d52)) (q (w 0x28dc1588091074a 0x2884369825d1da2 0x23b445a82071816 0x1c0c30f8d2114aa) (w 0x10415d80c310c2 0x374c70342078076 0xb14408888a91db 0x11402082bb0186))) (q (q (w 0x1bcc1b94947840e 0x350c6778ebb1aa2 0x1b4c4a388b51356 0x30c43087031162) (w 0x81c01d80410576 0x26ac6ab87b28de7 0xf12458c3030412 0x22c4162888b08ae)) (q (w 0x1143798c391ca6 0x10415d803b040e 0xee43080c30e06 0x170a020c21d056d) (w 0xae412380871592 0x30e10e861f1876 0x1fcc07285450961 0xc0c67283750cb2)))) (q (q (q (w 0x115e2ad8ce8840f 0x1ffc45c856b1dc9 0xe941d18c9a8de7 0x142c28787328e07) (w 0x121424087328fe7 0x9fc19289e690c3 0x31409b82390036 0x6e0dc81390782)) (q (w 0x153207fc59501fd 0x1a5a09cc54919e2 0x11ea11cc3970732 0x2844039439795fe) (w 0x72440587eb112e 0xe6646781c3038e 0x1d020e0c1c10f61 0x36fa3d8c17302ee))) (q (q (w 0x22c611382670c3e 0x31cc69f475d8eba 0x6c1de49478c3e 0x279e1be8af68037) (w 0x26da47bc8f70779 0x7244674a119312 0x28de1138b829443 0x293e09081230e81)) (q (w 0x293c52ac66f1169 0x22c451b88e90eba 0x22c61ce8d0e8ebb 0x23a64008ab90ff1) (w 0x2a56461816f1105 0xf2a54cc547111d 0x3882564c3c71746 0x57c73f4acb92be)))))))) (q (q (q (q (q (q (q (w 0x17844514ad39c42 0x2a7a56cc3cf07a6 0x1d1c3134a9f8d42 0x2bde22e8b568e8f) (w 0x440be87b91981 0x2a7e54f8e0a8f73 0x320a57fc1d119d9 0x26c0a84b0f86ae)) (q (w 0x5cc0d2409b82a6 0x114e059845282a7 0x234a58fc1d7017d 0xb443cc4b29968e) (w 0x636279818c85a3 0x2eec4ef821b07e5 0x1a2c6eb8dbb05f6 0x2f544614b2b938a))) (q (q (w 0x2d5e6d283ca965f 0x1f8c54cc1c51531 0x2d5c5b3c54716bb 0x48c2bf4b57837a) (w 0x2e9647981b4970b 0x2433788ed1355 0x1145c2870f1ad2 0x17542c98d7d04ca)) (q (w 0x2cac5ab85c51d0e 0xbec184868b138a 0x48c08d83470202 0x1bca476cdd7007e) (w 0x1f0400489950cde 0x2e040ac817b174a 0x2d5c08080530c36 0xc24183868d138a)))) (q (q (q (w 0x23b46eb811b0246 0x281a379c8ed106e 0x19bc0044b2b858a 0xc243798d689703) (w 0x3482379cdd70246 0x1bce379804511da 0x22cc3a58433168d 0x33345c086d11356)) (q (w 0xfdc4464b85811e 0x20a43f088ab1186 0x186c5c288bd113e 0x1a3419b88371d0e) (w 0x1bcc08d89c516ae 0x375c091803f11da 0x35a41848101068e 0x25846eb83090246))) (q (q (w 0x3764421403f91da 0x369417d83091022 0x222a01fc03f138a 0x185c63d43f78cde) (w 0x2e7c5d381268de7 0x3b2c73b8dc09157 0x233c78f8ecc91db 0x201c4674b85911e)) (q (w 0x67e1ca819e974b 0x22cc44588b90ffe 0x33c5c247ff9356 0xfc1338d3e9777) (w 0x12d25e1c03f0122 0x2f0c02244cb8996 0x3ec0a085689787 0x73c0bb8071034a))))) (q (q (q (q (w 0xfc0de83c716ae 0x1cc07e4569938a 0x30fc4614b57835a 0x30fc45d4bc791c6) (w 0x23c5e380d7119a 0x2f562778ac4979b 0x2f5e005817f1d1a 0x271412383f31b3d)) (q (w 0x5dc17d83091baa 0x98c14e4bdf807e 0x2f8e2ea8798853b 0x2f5c2bb8bdf053a) (w 0x117c236846b031a 0x19f44558427099e 0xfc00583071d96 0x37545e1829f138a))) (q (q (w 0x3f25ebc30905f6 0x6ac33e814909a6 0xbec18388ed035a 0xc2417d8dd88293) (w 0x32b427e85c489a7 0x76430648ed8d16 0x2f3415d83c5053a 0x18c0bf805d139e)) (q (w 0x171c08f837702b2 0x2e04681429d84c6 0x375414e81271ad2 0x1dc0a4429d8016) (w 0x134c3cc829d02ee 0xbec183830917ae 0x2f0c4e289b1007e 0xf1409d40778ad2)))) (q (q (q (w 0x1e6403985d70492 0x27142ea8aa70c36 0x1ac6d1862b053e 0x1dc136837700c6) (w 0x2c17d83091baa 0xefa03bcbc3007e 0x226a0a4c897015e 0x31da124c8eb058a)) (q (w 0x1754723857717aa 0x133c213845f031a 0x2f6c33e867b1156 0x49a14ec9c50016) (w 0x19f2213c0730afa 0x3b142a688ab1b0e 0x109e4e2800b084e 0x132e5de84cb0cf9))) (q (q (w 0xe7c0e78b810ffd 0x2aa42d7879909fe 0x1a3434084cb138a 0xdac14e8427139e) (w 0x2f0c14f807706da 0xc2418382fb007e 0x76401744cb954e 0x1e641cf8291052e)) (q (w 0xf9c1f584911552 0x19f426580731b82 0x2f0c14f8077138a 0x230a017c2fb1362) (w 0xa5e467880b1462 0x132e162808f1281 0xa5c265808f09a9 0xdf408081cf154e)))))) (q (q (q (q (q (w 0xfac1f2818d0a12 0x2c01789c51156 0xdac14e8427139e 0x2f0c14f807706da) (w 0xc24183803f1362 0x286c5f1402f85f6 0xdac4e28dd5005e 0xc2417d807706da)) (q (w 0xbc6ec8d9e805f 0xdac1b689c505f6 0x3822017c30900ee 0x330a01fcccd134e) (w 0x1de0de81cf02ee 0x2d20c6c4230d29 0xb147444297837a 0xa7645c88b51166))) (q (q (w 0x1a2c13689f318e1 0x108e113870a86db 0xbc21189c513b1 0x109e017834e8847) (w 0xbc265c9c51ba1 0x1e9c2438b8489a7 0x23c16281450df6 0x2bc40478bc689ab)) (q (w 0x13562be89cf09aa 0x22e414e86a10a31 0x2e042e389711356 0x1142e3809709aa) (w 0xc246ea802f039e 0x16b41b68d4d05f6 0xbec18482111baa 0x108c2698b030416)))) (q (q (q (w 0xa76017834f1362 0x37421b6c5ad1ba9 0x14c4174423805e 0xa741a780450456) (w 0x134c6c28307005e 0x22c410c8b3c89a7 0x9b45f3820089ab 0x2cf44e1839d1836)) (q (w 0x2b3411089c509aa 0x134c1a58989069a 0x1a2c6bd802289a7 0x194c29e87d489ab) (w 0x6f468a453d8f8a 0x175e24388ea8ad3 0x1a56343862b8b12 0x2e92270c4e108f1))) (q (q (w 0x10cc41c46a1890e 0x592455c8cd0fff 0x17bc2f6824b085a 0x134c4f848b18d16) (w 0x2cf417189c5167a 0x9044f848b3938a 0x337c0de8a1c92e3 0x200c56988d29357)) (q (w 0x22b404781090b76 0x1cc3f180450afa 0x26c6269887b19d6 0xd94389897f1355) (w 0x21ec4d888bb02de 0x26ae2698ceb008a 0x22cc1be82dd0789 0x2bbc4cb836c9363))))) (q (q (q (q (w 0x1b344ae89d3119a 0xa640af8a6111a6 0xf1440181bd0516 0x11416e85bb0796) (w 0xd2c67584d310f6 0x26ac176834d0202 0x11402988b31362 0x14c022436d99d6)) (q (w 0x256c40148b399d6 0x21ec45d88cd11a6 0x2134734495b939e 0x2136675836d1166) (w 0x2252459c1bd1711 0x188c12482c50bee 0x23c59749ab8c52 0x2c824d8c8eb1016))) (q (q (w 0x255c4798161130e 0xc240348b0a930f 0x1fe44e1c7f51b52 0x382c5e0837d13b3) (w 0x27624f8c80b058a 0x214a4ecc37d070a 0xaec7348baf1c5e 0x185c2e689d9077e)) (q (w 0x261c38d49d993e2 0x20d4246881493e3 0x198c73487ab0dae 0xa1c262859f0cb6) (w 0x6445b78bf50d12 0x261c36187c10326 0x1584337867302c2 0x291c1ca83bf046e)))) (q (q (q (w 0x1dd40b28872850f 0x2d242ca824b085a 0x39a444b4165932e 0x196c0b288950bee) (w 0x158434486870bea 0xe2c4e1887282cb 0x261c3e0816506fa 0x62c4f8828710ba)) (q (w 0x5962958b810ce6 0x129c2648d050359 0x165451f87d5099a 0x124c04788568317) (w 0x139429d4287885a 0x1c4c4bf8765036a 0xa1c32c82ed06d2 0x994022887302de))) (q (q (w 0x2eac216824b04c2 0x2abc44984dd0e22 0x21742ca8ab10c36 0xa1e5c0852b0ce6) (w 0x1da41f884d90089 0x5bc1f785d31202 0x27740c588730cce 0x17bc230829b0532)) (q (w 0x1c445d5842d050e 0x186c2ca8aaf1562 0x21742958b8109ba 0x223a0c5c8930ce6) (w 0xe8c6504287815a 0x36ac78044a78f66 0x28dc55984a7074a 0x62c14388730612))))))) (q (q (q (q (q (q (w 0x2e0433987fb10ba 0x36ac0f4418b82ca 0x1fd442581731c76 0xc2429584dd074a) (w 0x370c6b742879702 0x3942253c61f12fa 0x276438d834d11e6 0x3a3c0ac84a7008a)) (q (w 0x62c0b2852b050e 0xa1e5c083090412 0x39a2262c2cf0089 0x133630b860b0cce) (w 0x13662ad877919d1 0x5647788e070089 0x21b426c8913036a 0x82c1018b81099a))) (q (q (w 0x156c0b287f7074a 0x1586339828710ca 0x1a5c02282c100b1 0x1f0c3478ef117ea) (w 0x16c0ac81b30e4a 0x308453487790ede 0x138c08884e514a2 0x21942ad8561021a)) (q (w 0x82c1018b810316 0x219c40a885f04ee 0x19cc14387f7074a 0x187c768411182ca) (w 0x82e043808f008a 0xa1e3128411047d 0x412d85f71656 0x1abc37286ed042e)))) (q (q (q (w 0x26fc1c782330d52 0xb144908e0b0e5a 0x23cc38d86d11396 0x33f438842338372) (w 0x138c27a44119872 0x136448981b90fce 0x3c12272c67310ca 0x1c04334813d032e)) (q (w 0x2c0465382d71802 0x10442ca84e510da 0x13742958b810c3e 0x21920cbc67310d2) (w 0x1de45d785091be2 0x173465382bb00b2 0x219c40a885f0c2e 0x10463398b810b2a))) (q (q (w 0xb1402c84d910c9 0x217c208886d09b3 0x10463398867102a 0x219c40a885f09b1) (w 0xb7c77344d98ce6 0x175426c886d0c2e 0x1142088c390c7a 0x13745c0852b032e)) (q (w 0x28020cbc67310d2 0x3494043861f043a 0xcd425842df8ce6 0x19a4181813d19a2) (w 0x65c16f8c010e02 0x14ac33984dd0fee 0x2a9471d41979702 0x2e0216fc3091472))))) (q (q (q (q (w 0x16545c04335946e 0xcc4734880a8823 0x242c60482c50746 0x92c1be82110442) (w 0x1ecc0228a191706 0x19fa258cb810612 0x296c6a38aad15aa 0x2e0c11085ad0c7a)) (q (w 0x10443d984b106de 0x2e0418484dd066a 0x13745c082df0b42 0x5942958111032e) (w 0x31e417c41118316 0x16b46be86690cfe 0xbfc1a541658442 0xb7e54685c2832f))) (q (q (w 0xbe62ea834b19b6 0xd3c17c8a810cfd 0x21fc0cb863d0baa 0x23c119416582ca) (w 0x19cc1a5885a832f 0x2e04326867c85f3 0x1e9c0438488866b 0xaec14486251a7e)) (q (w 0x65c022436f97d6 0x19cc42d85c706de 0xb7c13b887d1032 0x65e73488830202) (w 0x18943d3808f00b1 0x65c1a742df858a 0x39a444185f7066a 0x216c17c8cdb0c9a)))) (q (q (q (w 0x2e042ca88810ce6 0x19cc42d81650316 0x13745c0852b0222 0x35cc02c8792832f) (w 0x21f443a8819011e 0x1654440858f058a 0x2aea17cc0451702 0x220c1758e690cce)) (q (w 0x5940cb822705f2 0x62c2958b8109ba 0x44443f867310b6 0x1dc41758c9482cb) (w 0x173430b8ee311b6 0x115c43d419794ee 0x206404780590ef2 0x114162887d10ea))) (q (q (w 0x13740cb88830ed2 0xbe65c0867310b6 0x21f443a881905bd 0x2c6398cb485bf) (w 0xcd6113861f195a 0x2204704842d1755 0x8cc2fb874f09ce 0xb1404782df00b2)) (q (w 0x325413b8335008a 0x2ac417c85c70baa 0x21f40b281971106 0x44442d881910ea) (w 0x62c5c0867309ba 0x21b458088528223 0xaf4022861f17d6 0x59615d8277058e)))))) (q (q (q (q (q (w 0x2ebc26889c90a51 0x188a0c5c6171cd2 0xf120cbc4070816 0x86411842339ae2) (w 0xa446c142df9936 0x21da17ccc270796 0xf1c1e585a70522 0x29821b7c34b184e)) (q (w 0x3aec6c144119596 0x2a22244c34d007a 0x1f0c1b28ef30c8a 0x5bc366895d1346) (w 0xd2a258c55b1252 0xa2c5f34427884e 0x2f9c0f244d98d72 0x38a451c44e59b52))) (q (q (w 0x4435c80e109b2 0x8a45b640e19446 0x186431b44d98c3e 0x16946a845618bb2) (w 0x314425485e88b4b 0x17a66ae80728b4f 0x234a30cc2e30785 0x1e7231ec89b0392)) (q (w 0x15f44c746458c3a 0x1aa62be8e1e8cc7 0x243a357c61b1961 0x4ac54c46c38afa) (w 0x14f626a853c8ddb 0x364230cc1d70c31 0x185c1724711837e 0x1d9630f8c0a85cb)))) (q (q (q (w 0x3072272c84b09c9 0x4439e47758c3e 0x1e760e28b0e8e7b 0x18421b7cac906dd) (w 0x364c6f146119d82 0x1f9e0ee8b8c8fab 0x18ba0a7c1d1029d 0x2f4c45d462f8c2e)) (q (w 0x1afe1db86be8feb 0x1a02066c1c50199 0x8841a785c1151a 0x185c77348578baa) (w 0x12762ad849c90ef 0x34ba43fc5230851 0x1334652490b8a12 0x3ada487ccef022a))) (q (q (w 0x1ab40dc492182fe 0x261e32584fe8d5b 0x3a624c7c389189d 0x4040dc49c384a2) (w 0x2766198867c9393 0x20441e2839d0641 0x200c0ea836e873b 0x21ec080808f15a6)) (q (w 0xd2c213834f05da 0x1141b7c05311a6 0x16cc2838d6893bb 0xc2c17e876b06da) (w 0x2c8c0228053068e 0x200c1d382f88ed7 0x27140de81bf078e 0x2a9c18a836c837f))))) (q (q (q (q (w 0x94471088cd0dfe 0x25740ea887b1006 0x1b3431d83cb073a 0x3a6415d82bf0586) (w 0x6fc70e81b91ad2 0x40408b87e3011e 0x3043b5834d1b9e 0x844110822b105e)) (q (w 0x233c46488d313ba 0x33ac19b804500a6 0xbe62fb8b8e837f 0x171c06746ff890e) (w 0x153c4aa87f88ed7 0x27c629585550ad6 0x86610c82d90739 0x2e524eecceb13b9))) (q (q (w 0x1a8e0de808f0d46 0xf1c6a381011245 0x88469488030d46 0x27140df80110016) (w 0x89c022805310f6 0x1a8c4b289dd0422 0x34a4401887b0422 0x6fc008800b0442)) (q (w 0x89c0228053138a 0x13cc4ec46a393ba 0xd343a28aa706da 0x1b344ae8e2105da) (w 0x6f40eb808f172a 0x1a8c15d83c50796 0x34a4401887b11a6 0x6fc008800b0442)))) (q (q (q (w 0x89c0228053138a 0x190c17b436d93ba 0x280c34281630ada 0x1f0c4e983231c46) (w 0x58e1c5895d0f1a 0x9440b186f51c6d 0x200c1b68a13119a 0x271419b887b1a52)) (q (w 0x8440df80110016 0x14c46988cf0442 0x58e4ee8227008a 0x84470e81011049) (w 0x1142698ac9037a 0x2e8c42582bb044e 0x6fc4ee8221073a 0x185c653416382c6))) (q (q (w 0x2af42e68e1d0576 0x6f42138211109a 0x108c1a681011592 0x6fe4e2816318de) (w 0x11210cc219084d 0x58a0dfc219037e 0x34e42444219957a 0x58c4e285cd1aae)) (q (w 0x30cc43d436d878a 0xdf41b682ed119a 0x6fc1088053078a 0xba40b1884d0432) (w 0x112029c36f02c6 0x110a029c05319d6 0x4840ff416388ba 0x199c2fc41bf8246))))))))) (q (q (q (q (q (q (q (q (w 0x256c67489b08433 0x37bc479876d139e 0x2e74111436d9492 0x33ba111c88d111e) (w 0xefc34482bb0bea 0x268c3e1871b1dda 0x37b46f786cd11e6 0xdbe1d781871366)) (q (w 0xe2c17787ad0d0d 0x218c23f85150042 0x227c45e87e11002 0x20221cec40f1052) (w 0xe741c8838b187e 0x1db477685890b0e 0x23cc3fa89a30f86 0x88c6f780530d9a))) (q (q (w 0xe466f689cf0c76 0xe765be8e150fc5 0xebe1ce8391030d 0x21aa1b7c9cf06de) (w 0x108e52b8a311da6 0xb6415b821d0465 0x3344378045111a 0x21c0478089011a)) (q (w 0x1f844318937020e 0x244c21188bf113e 0x161c3b689570ef2 0xe5454188ca819b) (w 0x15f43b787c3111a 0x130409681908467 0x28c43f48895072a 0x14c1198a5702c2)))) (q (q (q (w 0x15f4345863b019a 0x1db44ab87790d92 0x3a0a066c39d0b0e 0x15f4463876d12ae) (w 0x3361ce8587019a 0x9f4047808d1915 0x1fdc6b685e1126e 0x124c3298e250b1e)) (q (w 0x2ae4610816902da 0x20042198cf311d2 0x3343fe88090f9e 0x255c3bc89130afa) (w 0xe742c3876d0f9a 0x325c6808dca819b 0x79c13589f5132e 0x128432a8ea31202))) (q (q (w 0x28fc2ca84ad09ee 0x1ef429b412d8d16 0xe1474a8bc08323 0xe141fa892a8467) (w 0x18d431c863084fb 0xb6623086051132 0x30b21fac04f0275 0x218a211c1bd0352)) (q (w 0x3bb2221c7e1020e 0x1740d744899476 0x6a202ec189030a 0xc443418595ae) (w 0xeba269c8e7118e 0x9121d7c3b50afa 0x91610e8775048e 0x140a2fcc68b150d))))) (q (q (q (q (w 0x9ca318c6530cee 0x1a2c2de863109d6 0xc34184812504e7 0x35c16282228c73) (w 0x1144d889cf011e 0xfb4408464396fa 0x17342d9870b0c86 0x18e427886810b8e)) (q (w 0x24bc1f783b90bf2 0x1a2c24b8b410f32 0xfb62d18b4d0afa 0x1a2c03986ab125d) (w 0x1a2c35546398f32 0x18e2321c79900e6 0x1cc12283ed0b46 0x30ea122c68b07da))) (q (q (w 0x99c3218775048e 0x91441785a300e6 0xd5c02f43ed861a 0x233202fc8e5111e) (w 0x11ec1f78df30bf2 0x318c04783f107f6 0x1d2c38d805f008a 0xe740da86d111e6)) (q (w 0x1e641dc82631376 0x168c5a6857d0d16 0x1f8c083830d105e 0x914184886507da) (w 0x16ec376405f892e 0x41c4e08ccd1006 0xf413942458fc6 0x17c34584010b8a)))) (q (q (q (w 0x21c768804480bf 0x26942438b291356 0x112423842738b8e 0x14d44c5808308fa) (w 0xe641be80af0bea 0x33c5448683112e 0x1d2c3e082730ab6 0x10cc29d876312ae)) (q (w 0x32a40ac85c70d16 0x231c06788c284e7 0x14da139c5c704e6 0x3bdc4718399945a) (w 0x56413988c1157e 0x82c0db42739952 0x244c4ab8e750392 0x262413987a70f36))) (q (q (w 0x13545a085cd07de 0x56432a865b0b46 0x1a2c27b85bd1952 0x82e2be86590926) (w 0x1a2c4f9826501fd 0x275471a837284e7 0x14ec4e78763074a 0x284c466843301a2)) (q (w 0x82c45d88d3119e 0x32a40ac85cd04e6 0x16f42e282431aee 0x195424984f70cb6) (w 0x15f4345805f0cb2 0x328a02fc5a3169a 0xc440c48c6304be 0x9ce0338db48417)))))) (q (q (q (q (q (w 0x318c139809100dd 0x90c6bb800b00f6 0x269203dc5c50b7a 0x156c3a584331652) (w 0x6dc0c886d1157e 0x6f40d38b7c84e7 0x231c3f688c287db 0x6dc13986d11182)) (q (w 0x171c047808107da 0x110c4e142738b9a 0x22021f6c8c110f2 0x14d60b7855b0ea6) (w 0x14d43f081c707d9 0x28ec54a808f090e 0x7fa139c5cd04e6 0x82c75187a300f6))) (q (q (w 0x2d041f784f9069a 0x16f41218d77169a 0x12b427b85c50b46 0x1a2c2be805f0cb2) (w 0x11407e827280f7 0x844249807b00e6 0xfbc27c834d0416 0x90c6bb8b4d1682)) (q (w 0x13dc2e285a30b7a 0x135402f8659095a 0x4ea03dc68b0afa 0x1cc1e28c730066) (w 0x984144828b03ca 0x2eac47a845d087e 0x2d345a083ef00f6 0x168c2de82431aee)))) (q (q (q (w 0x196425684f70b8a 0x2d5c40140338d16 0x22c423182610516 0x1ee5d588f50c12) (w 0x188c6b984850e51 0x157c3b189cb13aa 0x23346f980d10a76 0x233c0b7807b1426)) (q (w 0x228445d887b11a6 0x112c10580331192 0x2d042e683ef069a 0x2d3426a857d0c76) (w 0x12b427c849300be 0x35dc2e386550cb6 0x17142d185bd0486 0xce345865909ee))) (q (q (w 0x220a03dc16f1ad5 0x34646188e30006 0x17c01980e70061 0x171427e834e81cf) (w 0x16cc34040fd8d16 0x18c42de413b89e2 0x3f41a3813b0417 0x3f607380330d16)) (q (w 0xeba105c68b0415 0x27ec1d48087139e 0x1c4a139c57d0d16 0xd1e1b187f5130a) (w 0x221c440849d1105 0xd1e1a3887b10f2 0x88a130c26101fd 0x273c1a381871366))))) (q (q (q (q (w 0xa2c1e381a70846 0xac423e80a10496 0x204167809b08e2 0x1a2c67389ef010e) (w 0x2062be844909aa 0x15f41ce808f06d9 0x1e6c4d589bc8137 0x11e43a7899d1226)) (q (w 0xa440ce847d011e 0x69c2f581ad037a 0x254027809b0106 0x13540408073008a) (w 0x2541e283f48103 0x634144828b00e6 0x2045d580ff04c2 0x4ec2df85c70b9a))) (q (q (w 0xfbc10583f109e2 0x37c24b8b410f32 0x340088ea901b2 0xbb407380fd189a) (w 0x1a2c2d1805f0066 0x151a019cb4d0afa 0x2d7202fc1bd0796 0x17e0de805f0796)) (q (w 0x230c441827d112d 0x18ac469408191d6 0x23cc3e1876d0d06 0x36c40db40838d9a) (w 0xc3432c409b9bde 0x9041a740e7895a 0x4ee04088ce81fb 0x6220c3c42b1221)))) (q (q (q (w 0x97c15c418980c6 0x9f444a418d93de 0x206a0cec8c11102 0x258c415881f04fa) (w 0x82e0438091105e 0x1c2212fc2c51331 0x1a2c0c642618d16 0x1db434a8f1e831b)) (q (w 0x1b3447980830f86 0xac414583c48107 0xb363458073059a 0x2ca41a3cd07118d) (w 0x24fc02f436391d6 0x17e6bb82430482 0x906039811f1bc9 0xdb60de81ab039d))) (q (q (w 0x22ea1d7c4871071 0xb3c64f43ed9156 0xfd60198d7d0d16 0x230a211c5950065) (w 0x2afc2ad86790ed6 0x1db42c585890a12 0x1b4447983471396 0x2f1a215c1b71072)) (q (w 0x121c47588c30ab6 0x10ae2be808f0856 0x10fe0de832f0a8d 0xeb4122442b8856) (w 0x234c43288cd119e 0x15f421583ad9176 0x1cc02284231cd2 0x163c1bb815907ea))))))) (q (q (q (q (q (q (w 0xcc32683091afa 0x33a42ad836287eb 0x252c66689bd0886 0x10ae047897f0e9a) (w 0x171c2438ebf1355 0x230c6b688e2892f 0x170c3c8857d092e 0x1be43d282ab0422)) (q (w 0x15f4345808f0856 0x100467783ad087e 0x98c0f28073008a 0x974147837107e6) (w 0x15f41fa824b04ca 0xc346be85a10b1e 0x3321d6c0330612 0x273c44280cd9732))) (q (q (w 0x7a21fac57d039e 0x27ec15880390d56 0xc3434583f500e6 0x31241b5837d0612) (w 0xeb41cf83a50c9a 0xcc2ca80331afa 0xc360418e628073 0x25414683f30849)) (q (w 0xc341be898b06e6 0x1140ec80cd0cb6 0x108c0ac85a100e6 0x32a42be8eb9139e) (w 0xc360198d7d0072 0x195c32d8083036d 0xdf44fd84ad010e 0x9746e1837303d2)))) (q (q (q (w 0x108c0ac868b061a 0x32a42be8eb9139e 0xc360198d7d0072 0x272c6b689ab1185) (w 0x1b343688abf0f1a 0x40423e81b516ea 0x199c1f7850308e2 0x19f42e385d30c96)) (q (w 0x16842c784d50d02 0x25dc71b43ad8afa 0x162c2e187790422 0x11c432b847d0cee) (w 0xeb42848b9f09d6 0x974147828d008a 0x11241b984010496 0xc3458183a51dfa))) (q (q (w 0x5642d0868b099a 0x35f401c857d1952 0x2624019842309aa 0xa360198d7d0072) (w 0x151c03980931da1 0x1a2c0de832f0766 0x35f401c828d1952 0xbac467428d8066)) (q (w 0xfb43c6847d1ae6 0x114122808f0d9a 0x91646688bb00e6 0xdf41d289cf06c1) (w 0x9744538373119e 0x32a40ac858f048a 0x234c2be88bb0066 0x1ca122c8cd10ca))))) (q (q (q (q (w 0xe943f1837304ba 0x6f419781cf0dda 0xcc6be828d048a 0x2332122c4230072) (w 0x26c20cdc8bb0336 0x1624674847d05d6 0x23c0db88f30eda 0x129c02289cf0336)) (q (w 0x14c77f8efd039e 0x15f46548159048a 0xcc2118d7d0072 0xe41398e1a8073) (w 0x1a020cdc0331afa 0x66c29182cd0b5a 0xcc2ca80331afa 0x1b343c68d6c8337))) (q (q (w 0x21ec466841704a2 0x16ec52442459176 0x16ec1c84273811e 0x16541da8273011e) (w 0x15f40cd8073008a 0x66e01c80331afa 0x6f42dd803912c9 0x66e0198d7d0336)) (q (w 0x2f045ad835314d9 0x1e4c2af87250e66 0x1784242848106c2 0x11f431a8f1f119e) (w 0x10cc41688a11192 0x9ce4698385119a 0xad412589f906cd 0x5bc13983ed010e)))) (q (q (q (w 0x23344478433070a 0x22ec469886510f6 0x5640e88ea084e7 0x2b44679843311d2) (w 0x22047588894851b 0x1db43b78957051a 0x3c0a146c55b0b12 0x16243b78cef0f86)) (q (w 0x6ac23781e8859b 0xc360e8807d1856 0x122414682cd10f1 0xa362c4876d12ae) (w 0x202c6fa83410041 0x229446b883511c6 0xb36243888310da 0x175a197c33d16b5))) (q (q (w 0x11f431a89d1059a 0x273c1678273051a 0xb3c2c78765061a 0x73c3b2830c851b) (w 0x4642918502859b 0x8a42dc820b095a 0xb3c166828d19ce 0x1cc345857d09aa)) (q (w 0x1f0c3448488861b 0x29244d986cd1346 0x26e4e782230136 0xa342d2830d0569) (w 0xb3c26a868b059a 0x35f401c819b00e6 0x24fa111c57d0066 0x88c14582b10b5a)))))) (q (q (q (q (q (w 0xcc6be868b059e 0x88e019859500e6 0x172c3e18e410f0d 0xd1c2cd823b0816) (w 0x2e4427a876f079e 0xc6a11dcd2f1846 0x234c43d888f1886 0x196c11d857d1176)) (q (w 0x8ee28186570a12 0x4ec25680d501b2 0x37411d40d58afa 0x4ec06a81ad01c6) (w 0x26c61580a10c6e 0xa6c14c85f509aa 0x12b467385b90b5a 0x1a2c2d282b50416))) (q (q (w 0x16543b280390336 0x15f40198d7d059e 0x10cc22181b881ab 0xd1c3d3819d1226) (w 0x36624387470c4e 0x223c11dc79d0fc5 0x18dc09d80d910ca 0x26c06a8c2b0142)) (q (w 0x339c15a85ad0416 0x17d414c85a50536 0x66c01c84d50d16 0x15f42ca87650446) (w 0x26e0198d7d059e 0xa2c0f280a11855 0x16b43178c131a22 0xdbc319863500fa)))) (q (q (q (w 0xeba050c2cf0eca 0xa8a06aca3b068e 0x1f8444681b906ae 0x36643188790886) (w 0x33a43b687cd1ae5 0x67406c820b8ab6 0x4ec139828d81aa 0x1354345809b0142)) (q (w 0x88c0cd80390b1e 0xcc6be82cf0b2a 0xe14462409b8afa 0x230449986908143) (w 0x41c59982b30e36 0x1f8214dc38506ae 0x21aa151c7e9093a 0xa8c14d8863093a))) (q (q (w 0x220214dc487070a 0xaca105c8790416 0x217444687db020e 0xa6e243820b0536) (w 0x35b40838b150f25 0x21c444388e70fde 0x156c6fa42a3918e 0x1fac46188e3020e)) (q (w 0xa8c14d888310da 0x92c147826104e6 0x21c15b82b50b5a 0x66c2c7868b0136) (w 0xb3c2ca80390446 0x26e019857d1afa 0x9862c785950489 0x4ea139cbad0545))))) (q (q (q (q (w 0x1654047828d099a 0x1145b382610b1e 0xcc6be857d0136 0x66c1118b670072) (w 0x23c4cd80448137 0x9f415d8223810e 0x1c9424642338466 0x3c0c46187cb04c3)) (q (w 0x1a2c1c28adb0466 0xb3c73c8c3e8467 0x2254022816f044e 0x1a2c1198097111a) (w 0x89c16788488467 0x182c28d8a42851f 0x11449a80d10537 0x2afc2ad888d051e))) (q (q (w 0x15f4345863b0466 0xa6c44140d1866e 0x15f434580d10416 0x23aa068c5950b1e) (w 0xadc677808701aa 0x1147158227059e 0x1a2c31d80d109a6 0x3462ca83370afa)) (q (w 0xb14243891f0415 0x82e047819d0276 0x38b2068cb6701a1 0x11462d8227059e) (w 0x2d9c2ca80d1048a 0x3462c7857d0d16 0xc2c1678d11013d 0x1654113897d031a)))) (q (q (q (w 0x34408f80730d16 0x35f401c819b0136 0x1a2c66c40398066 0x464732409b85aa) (w 0x3462908704813f 0x18da0cdc2e70071 0x1684345819b1576 0xe453885d90066)) (q (w 0xb1411d88648337 0x134a119c88f119e 0x8ee122863b0416 0xb7c02280971a72) (w 0x15f434580fd142e 0xcdc10185a10b1e 0x2d9c01984230442 0x25a07ec0390482))) (q (q (w 0x34445c180450476 0x31042e185d1048e 0x8845b380fd09fa 0x15f434583370482) (w 0xcc21180390b1e 0x21ac001885a81fb 0x82c139423b90c6 0x2d9c211824501fa)) (q (w 0x82e2be80330b1e 0x1f6c08384330d59 0x22540478241912e 0x91411d820b111a) (w 0x108c2c7857d0c76 0x82e5b380fd0066 0x175476384f10d01 0xe41058045048b)))))))) (q (q (q (q (q (w 0x82c12280728417 0x91401c420b8072 0xa3e48c84f484e7 0x230c4de89a71e25) (w 0x90444a428f851e 0x1d3a120c85d111a 0x20544338e0100b2 0x121c162810b10c6)) (q (w 0x15f45b382330482 0xd1417687b28537 0x35b470682a106fa 0x23cc3c6869f0e36) (w 0x1e741ab86cd0d9e 0x1fac43689bd020e 0x90414d88c311c6 0x163c2be828f079a))) (q (q (w 0xcc21180390406 0x1141198b670416 0x23c07e827300e6 0x34e207ec273008a) (w 0xe421180fd05ce 0x82e32687b281fb 0x2aa427889710b85 0xe4101868b0baa)) (q (w 0x82c33d423381fa 0x200c1d08d890baa 0x233446788d30eae 0x82e101858f1176) (w 0x2d8c0418d0b118d 0x17c1be83a1139e 0x19342e180450f66 0x142427882450cb6)))) (q (q (q (w 0x1a2c2ea8aa90cf6 0x8cc10582030b42 0xcc01c80fd0336 0xce01985950afa) (w 0x19a4018c0310cad 0x28444740398066 0x6f42088d8a80bf 0x1f8c083805f078e)) (q (w 0x21ec432898102de 0xbb418182ff0652 0x22ec33488d30072 0x203a01cc0330afa) (w 0xf1c0838a3103aa 0x13ac291899f0fde 0x1dc446388710a12 0x20e01c80330afa))) (q (q (w 0x332050c6690065 0xf1c2ad8a3f03aa 0x2843b884eb133e 0x3f601980390106) (w 0x230c46085f71721 0x142407e8e69147e 0xf1c0de8ae90b8e 0x2843b884eb133e)) (q (w 0xcc2be80390106 0x2602041c0a11302 0x3a2050c0330cd2 0x13ac51f40e98232) (w 0x28401c867d019a 0x15f44e780330cd2 0x1fe41ca88868143 0x13dc2e240cd9366))))) (q (q (q (q (w 0x1a2c2ca8a3f01fb 0x1a2c07e86528337 0x4ee734813a81fb 0x66c07e858f051a) (w 0xa7c039808f065a 0xcc18180390106 0x42c04040fd8afa 0x8ec4f186350482)) (q (w 0x3fc053807f0152 0xc4413781a9035a 0x1cc07e822d0016 0x1a2c31d829f011e) (w 0xe410482050afa 0xc0c26a80a10106 0x20601983290656 0x156c32984930ea5))) (q (q (w 0x121c2c780d9033a 0x29e09d828d01aa 0x2cc307847118b1 0x6b42378d0505b6) (w 0x15f43458071035e 0x1354050820d0412 0xc14194832b0606 0x2040228033065a)) (q (w 0x80411489ee8153 0x1a2c05380870152 0xc1418180390afa 0x20c0408045025a) (w 0x6a201cc033065a 0x74402e408183a2 0xca419583030102 0x2842be8039060a)))) (q (q (w 0x6a201cc03309aa 0x6f401c405d80ba 0xcac194830500ba 0x135405080330606) (w 0x13ac3b840398afa 0x19a401c80308103 0x20401940318066 0xc60198031155a)) (w 0x17ca019c2d705a1 0x2f6201cc5ed0b4a 0x40c4cf11e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,34458333872108710631170080),(3,3874194599633979097127),(4,1982578),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(13,29233222134314316329596799643072931738253458063370),(16,309515236545801054768156917789),(17,133605495619799),(19,124836680609126723541549088),(22,127242025229758921382625287),(23,102816619585687),(24,16309280983),(25,8892357563211104788655),(28,8781708649256550039720),(29,14362787926),(31,333304858486767638),(32,1071953480082858126),(34,1425454),(35,747804641768571413518958575622),(41,1581239),(43,100957481266341228285886534),(44,8782530966338704686193726175051790),(46,544759510679549847462585991314),(47,58033051459898631285587993),(57,14966702233),(59,8117432186374928293921),(61,1558304301049856059),(64,72846562326920966230974664),(66,62871669612204502398615688),(69,122407096840666035289022479),(75,1004408282301333551),(77,122607291932807),(78,481938492549734414),(79,968360241816297608),(86,4612122917624860860448),(87,1080949679992610877),(97,1504298494219067472),(98,86448526675474819022266387),(100,7969502399932907520032),(101,1360149214235320362),(102,102265050898493),(103,13577366650333239771233),(104,564565645203929936007949082760),(105,127242468005662085500534803),(107,4169432588352093552672),(112,1094506113641406611),(115,1094498968694907027),(116,64987511238522682488291475),(117,1071980968410489001),(122,64383048328715367900954771),(123,8117409665079062012051),(133,508942495712141344),(136,7084112724291507142688),(138,16174940336),(156,67103500542408130997485714),(158,133604757168309),(161,995408228329308296),(162,15975704609030874193934),(164,96722920871102612439957536),(165,39216688545572550453213186462837874828),(167,65289668897444495090720903),(169,56826413324833400558870668),(177,128657491894475),(178,35737752182829),(194,544751652587908354480348020884),(195,321265106610177820609422879338280969666696),(196,981886983751221391),(197,132505513885848),(198,70730388533078430749868174),(200,3394610782210772647950),(202,71032767692543465094471831),(203,1657386792527667271),(207,309519165923766780675810918429),(216,8781708636061403816090),(223,968374536809668746),(224,1441187618846343197),(230,1080949679992610849),(231,12886179873),(239,16175055023),(240,23757406307),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(259,8966135555948537143477),(263,23757471843),(267,1324087979945549830),(268,1094493471002738887),(269,1071957328373555342),(271,14362001441),(273,130854166069263),(280,71939720181063231424790694),(282,1508759207657734176),(284,117270416639030957860732957),(287,3874140545991747928098),(292,1080969472007086127),(298,17780452848009533727295386665674227718),(299,10994520702001000833034),(300,10994736874783114616842),(301,10994736881380184383498),(303,34154552751084675143041038),(304,15975704588691050037280),(312,8781708649256550097035),(314,589330187723269991831885373575),(316,123616354638624696568184866),(318,73446855664506345747865614),(320,212523165492200682788326650029407069528578917757329434),(323,7464206541236678970823413623783458),(329,114852565058373786924490781),(331,792711609139134497),(334,1004405533523206283),(338,2028404386283927211470834052063238),(345,37782510941179011878092822),(361,117660630597718),(364,596759038692817022555247976628),(370,132506856202409),(373,16174940333),(379,4317051569788667977746),(380,309519165923789306921090285597),(391,837769598330101906),(393,8412584596254762442891),(396,118210050842771),(400,100617394946216),(401,11585037196439035723823),(403,63140865383266934065693321275441217602),(407,96718677547955176427749399),(409,132506923172013),(410,8338892193903838355629),(419,128657491198027),(420,100616455241779),(430,73148572375853145263628438),(432,37783101309053563839152154),(433,12323506033806040596494),(438,8117432186925086769185),(444,100059920646177),(459,100953497265085985107140622),(460,34155733486844772838801434),(462,10470228001),(476,8412557569709195894923),(477,1661864000654606384),(493,1288059731944095769),(497,14794739153262386675778),(500,8855301930079440609313),(502,70730203660261490925191182),(505,1026919682966642856),(507,117660630016064),(508,1468220762355195910),(518,4624906896931827901477658102431880),(520,4611951758295341178902),(523,10552519447661148233760),(526,1094502817254269082),(527,4503227309703843643596704584941708),(528,1094495120404390089),(531,12550856870),(532,1094495120471548039),(538,1044952774650290342),(540,12175328519691929477130),(545,981884784526180375),(546,4612167953617443332110),(552,12282363950),(553,8117508748120295710868),(554,517249969260297448407461202620828797698114),(555,12987070839973862924320),(556,1585320401255899168),(560,1071985919098724522),(567,1071953480082743435),(581,111234162421339913628229664),(582,11806740428032691372064),(586,118759538204838),(600,309519770017737200168606105614),(603,827030392630063734068028375054),(608,4612122915974116999197),(610,11879686190),(613,102816619528342),(619,16174940353),(620,124258304254087),(621,73752592532275843088703636),(623,292764215570456608),(624,1504251209648308238),(626,8965964399369407094918),(634,4169401058205423108110),(652,96718677764131256539545629),(656,1026940026482163865),(658,7017998479299053705291418459914246),(664,6494033124652764741768),(670,1099011914909606109),(671,66196547657538609962229900),(675,105563317608481),(688,1085481871218172073),(690,123314123386407213708361757),(692,12953444385),(695,2028478672963555933725056765018140),(699,14832844956),(700,3023201),(705,106392187177829395190956064),(706,12282150958),(710,601707171592830304607492587702),(712,8191327264458348617875),(713,16242262243),(715,8929296118144344219787),(716,72544330885527008307798227),(723,73450434882363977245188246),(728,118209782341767),(733,12953428125),(740,1067475172176052429),(741,197919140020264),(743,16174882992),(749,1099011915513610422),(751,12765709902292852555850),(756,122607828877465),(760,100615112966278),(767,123314123386405014953541657),(768,277331515939561726010775109666),(769,307042076882487431396084695084),(773,132507124793517),(774,1080994218401595534),(775,131957302050988),(776,8892402628897749573840),(777,12953395357),(780,106115489931417),(798,12885917729),(802,1058470171944280203),(817,986407080079843475),(818,1675407238955171892),(821,7084337934513204150336),(822,123615100178949695544049670),(826,213862662717494),(839,14351864145614343323654),(841,14499438098204019736582),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(848,8855401009270236061777),(850,3547451),(851,37783101309053563839332412),(852,1094495670428688586),(853,1071959527396843659),(854,4169401050506291494926),(855,133606435258534),(856,1950106470561611801),(857,3350805),(858,127557778858135),(859,1058473470210654343),(860,842273747041968275),(861,3449113),(862,3547417),(863,284361177655804617240852458975203837999482091549876258),(864,3318043),(865,990912328974688403),(866,3416349),(867,86742825904327642453377050),(868,3547421),(869,3023135),(873,963869287847886934),(874,238054401114126),(875,14794739135668052885538),(876,14499591248083033849922),(877,219909976670262),(878,215511930159158),(879,224308023181366),(880,4612122915974116933661),(881,3186983),(883,3350823),(884,3186987),(885,3219755),(888,3350827),(889,16175087782),(891,3481903),(893,34155991687194967395319822),(894,3350833),(895,37783101309056310470508573),(896,6973711533059362496566),(897,589328374445270574476238848157),(898,65289927079803932852248712),(899,3121439),(901,8228090126223656927371),(902,3383611),(903,68916852234211894783967389),(904,1288077326143430681),(906,309519165923766777377276010522),(907,3350845),(908,80273610948675),(911,102816619511955),(914,3547457),(915,3187043),(917,3187015),(918,1771099123350495215630),(919,3219811),(920,14942313105852063088706),(921,15052993570294320398402),(922,3219787),(924,3318087),(926,8634076146022420242579),(927,3187019),(928,1080944184179867760),(929,202865264607246),(931,4169450593403546238990),(933,3481935),(934,3514703),(936,282280555275775397087943393298),(938,2892119),(940,64986847178252377344000064),(941,247614909629780805311978291224),(942,1080966727188471920),(943,12802603372845937917984),(944,1292583126337929242),(946,11812593799),(948,127558516924591),(952,16309223605),(955,3210003717241516040217),(957,3948017612972710477883),(958,1418702609883955260),(961,1878051628255952970),(965,3121521),(966,3416427),(967,3948044635120968810538),(970,132506319511753),(971,7674566196924746129544),(976,8855491099955487432747),(980,3416435),(982,35365286459720864111280180),(983,122408351372412926619615298),(984,8855279414832968810608),(986,810742502202245148),(987,8633918497494601515146),(988,8634076146022420430995),(989,34156139261156903793066016),(991,1071980969417171119),(993,3416445),(994,133605831188693),(995,4169401060403439853593),(998,3383659),(1001,810742502202212376),(1002,86447051503473951885164656),(1011,262473513392659557448776220682),(1017,123314123386405015691821122),(1023,3948013103322547568654),(1027,8855401009271242760281),(1030,71939498793112199188775054),(1032,106115422879917),(1033,14362787964),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1041,184170345349134),(1043,14315123807345938333762),(1045,981864992377716826),(1047,80273610948704),(1048,118760209195168),(1049,333304857480085518),(1051,1974494),(1052,360328654267564046),(1053,8892402628897749467340),(1055,98967590600828),(1057,98968060395688),(1063,133606435119305),(1064,819738705199775883),(1065,1085498367650693292),(1066,68916963058801972490772634),(1067,15168102569),(1068,1288079525166833686),(1072,15053052125886106181698),(1079,10552519497145680920598),(1083,1085496168224833710),(1087,1094495120403931271),(1113,16174817313),(1115,1585388571379499040),(1122,292766964819116057),(1128,1004403334030155945),(1130,1053941280395296874),(1132,963853891463290969),(1133,1071984269831356625),(1134,1071985915675910286),(1136,106114953126000),(1138,1071962826737049773),(1142,1017936122473537670),(1143,1504264404458881094),(1144,125359158403281),(1145,3383583),(1147,2398346976348357214230),(1148,1288077326546059289),(1149,1288079525166710806),(1150,1292568830941724704),(1151,102261024579611),(1152,133606435258566),(1153,3383599),(1154,1585320401054597185),(1155,194065949999126),(1156,4169401058203879604246),(1157,1585386373430124576),(1158,1026940026280878283),(1159,133606837928112),(1161,3547423),(1162,1058448728514674830),(1163,64986515114354248252702858),(1165,100617059221639),(1166,100617059246215),(1167,309519165923712734181814820878),(1168,986391134678147211),(1170,8855301932278463569979),(1171,12282380311),(1172,1288079525166710798),(1173,10551974509357860085774),(1174,11142315338119512449038),(1175,1094477525801844870),(1176,11806479192865622130736),(1178,309519165923789298674753200160),(1180,309504657079788838461712367642),(1181,37782510824073876493189162),(1182,8338793074022119030830),(1183,15571017881),(1184,2398346971950310670350),(1185,3121505),(1186,106114617516192),(1187,1017914132845117575),(1188,1292586425543950368),(1189,3514721),(1190,2892097),(1191,1445708812874547232),(1192,2951812344557387202574),(1193,1288059733152104473),(1194,707150362641645626),(1195,3383643),(1196,2892123),(1198,3416379),(1199,2580767),(1200,1818670),(1201,80273610948732),(1203,594245071879327059109264850984),(1204,1071957328440713386),(1205,1094495120471548102),(1206,34154552733070276633559054),(1207,66498926925102680015872140),(1209,12214599767),(1210,117660630564928),(1211,3547439),(1212,869290946961080477),(1213,106113409425532),(1214,100617260753046),(1215,3514655),(1216,16376324249),(1217,68916815340722098231640220),(1219,74055672591455035493900486),(1222,29319845722916825407553568),(1223,14020088509751536082989),(1224,8781708627814328426662),(1225,1062978718233223343),(1226,133055269830720),(1227,133606502391978),(1228,19647258394225192422604814),(1229,1071957328440713358),(1230,3383631),(1231,133604757184693),(1232,194069171585038),(1233,3416411),(1234,15637381232),(1236,436896997979717646),(1238,127556637876399),(1239,64683287418149527574257753),(1242,2398328957551801188366),(1243,1080962878159519856),(1244,66196252509633430609363084),(1245,119857237196827),(1246,86447051359340069157986336),(1247,1771099121151471960078),(1250,229),(1251,102816619372691),(1252,157240296472590),(1253,3481969),(1254,1012721393541574235948188811274),(1255,14631010397),(1256,1080983763846643793),(1257,94905289007684416478355482),(1259,792727553399939208),(1260,14497063093),(1261,37783211921949166198521888),(1263,8781474434036232544391),(1264,16175005865),(1266,2028404386284037923462673126735878),(1267,1292637001266692128),(1268,2170465435547780508135207559380998),(1269,11142315338119445266446),(1270,19647258394225192691040270),(1271,71939720181062681064751242),(1272,4503237210805494513561964932472890),(1273,1071985919098314891),(1275,32644945066126123295170586),(1277,1071960626908471438),(1278,11585073225236054728730),(1279,109412398870107955571154991),(1281,14020088508102268911676),(1282,1094495120404332698),(1283,13577366650333239574576),(1284,7084252354570109820987),(1285,999917328870465671),(1286,68916963067816319242567830),(1287,106695673137442950270910544),(1288,72542670462362300680831088),(1289,1080992561818869856),(1290,71635164107590728847581198),(1292,1094477526070542490),(1294,12953428128),(1295,1657386792259428400),(1296,131948912058401),(1297,133603213631638),(1298,8966117539351138853014),(1299,123617277192009961460531234),(1300,8966135555399117086874),(1301,1071953479747092526),(1303,8043649714780571410522),(1304,436899197539819542),(1305,66496823744058005826723980),(1306,999919527894032538),(1307,133603213631663),(1310,16040788135),(1312,1292566082363932698),(1313,133606837780693),(1314,8634076146574324023500),(1315,11806479192865420607517),(1317,13356005721448725102666),(1318,128657223237738),(1319,8855405529915917942896),(1321,106115489833113),(1322,131955757572208),(1324,72846562326914918312706221),(1326,1292586425275514912),(1327,3579064711049474424846),(1328,1288061931168702486),(1329,68916704768357243251392650),(1330,12765709902292852490266),(1331,106115489980449),(1332,29319845736440270149648410),(1333,3579064711052293357600),(1334,123616834470152191827386402),(1335,3579064711049474424854),(1337,1657386792527921249),(1338,7453250304037310546059),(1340,133605831123154),(1341,2028456387322249135360833805762570),(1342,106115422724249),(1343,16175169744),(1345,72842392754699580916334624),(1346,1585381974309830688),(1348,14020088509750865256508),(1349,309514329630138468605683433504),(1351,999917878962176135),(1352,12765561280206480253002),(1353,12282151047),(1354,1080983769819512859),(1355,12282175623),(1357,539769061058762446553242501160),(1358,1094498968963309715),(1359,34156139337718097458356256),(1360,11585037213481465954351),(1361,1562802403186180128),(1363,1925342),(1364,1769641),(1365,981883686357368922),(1366,133604757135541),(1368,133605830877365),(1369,133603213631657),(1370,1071984269831356616),(1371,16376537304),(1373,132506453704913),(1374,16175161566),(1375,1053962166686457949),(1376,3579064711052024610830),(1377,16376307865),(1378,8191340772507713495179),(1379,869297544366366874),(1383,309519165813032273038830600224),(1388,199027308986435),(1389,72842392754699580916326432),(1390,133606435012778),(1391,52174511276858908223245567086349860904),(1392,1032515441575152628765896966170),(1393,134702725242923),(1394,134155653800114),(1395,1085496168359370960),(1396,16309354677),(1397,999917328870326407),(1398,1878069771875614780),(1400,1080983767806246939),(1401,3394610782210772647958),(1402,549710667369743574253500448782),(1403,923349534779752584),(1404,13577902622674797863020),(1405,8855509141299683631306),(1406,119861130215514),(1407,7969898749689559433364),(1408,128105319366710),(1410,1026942225639629000),(1411,12953551005),(1412,1878069771875745852),(1414,13577366650333239771216),(1416,999920078253801499),(1417,8377184878184582828580199610146858),(1419,1085498367248351432),(1420,999917324843294803),(1421,16309428405),(1422,106113610784864),(1423,7674714826158548025480),(1424,1558314196654506013),(1426,544757697290793403921059741836),(1427,999917328870269063),(1429,111225787599529898595065903),(1430,132507124760745),(1432,132506856399049),(1433,11806353092076122865689),(1434,14020088509751939129436),(1435,999917878961135687),(1436,8966117537701804040339),(1437,73148203422957272563351750),(1439,1558361475721682970),(1440,130857052070089),(1441,1071980970558021767),(1442,1085498367650955457),(1443,1504264404458881038),(1444,133606502392010),(1445,8191327264457341984921),(1446,133605831139541),(1447,8966117539350199099539),(1448,1085496717980950733),(1449,8855418989581737271343),(1450,68915893012521213693763723),(1452,999917328870596743),(1453,11806479192865622130720),(1455,3874140543242431954978),(1456,37783211944481459865616416),(1457,37783211944482009621430304),(1458,869297544299282528),(1459,12886147105),(1460,8892402628897749467339),(1461,1071984269831356585),(1462,130857051955366),(1463,14020088509750529499165),(1464,999917878961684615),(1465,8929066404873044705419),(1466,3579082725447983906838),(1467,846779546028187787),(1468,851282596369686674),(1469,6369280803736230665563365718851643),(1470,85772108308513),(1471,12953542813),(1472,1982551),(1473,133603213631654),(1475,1026942225773822109),(1477,1711436585126142012),(1480,4169450606599229603872),(1481,13355924648406880313355),(1482,1288061931168702478),(1483,122060220735638),(1485,986403777450582091),(1487,125358889951436),(1488,999917878961954951),(1490,1080981568514555993),(1491,125358889861273),(1492,8966117539901095518355),(1493,133606435012781),(1495,1974488),(1496,16175005897),(1497,1769673),(1498,972870438983245974),(1499,14020498342264422539323),(1500,128106460799126),(1501,7464521016091916258736734250795055),(1502,1089990971155439762),(1503,16175030487),(1506,12765709907790813421594),(1508,842273747780214938),(1509,8965964399368870273158),(1511,534827880072593335069107159072),(1512,1080947480969617441),(1517,134706416558269),(1518,1000285777286411091199117246489),(1520,106115489964192),(1522,100617260572810),(1524,819708464737247286),(1525,12282364079),(1527,14020088496554242351149),(1528,15089733922307694616582),(1529,11806479192865420779552),(1530,114859759342597481028821024),(1531,117269494144196338226946082),(1532,14942272563556993163270),(1533,11806208973589042167833),(1534,122105197422654854925770786),(1535,102816485294234),(1536,819754099772031030),(1537,1085498367650955439),(1538,986388934245441670),(1539,133605831155925),(1540,1026919682631098536),(1542,132502896590990),(1543,1058449279075868826),(1544,133606435135701),(1548,999920078253801619),(1551,1589821252104241226),(1552,29319845736440270149992480),(1553,4169401058205691543566),(1554,100059182276633),(1555,12953395360),(1559,7121294492848293650486),(1560,8597119583838906024076),(1562,8966176091094164095180),(1563,601707171482019217629267410998),(1564,133605830910133),(1566,7121294495598012334134),(1568,1022435325195247754),(1571,8966144560948835467414),(1573,98416425255046),(1574,8966135548799832473746),(1576,1094498968963571890),(1577,1094498968963571893),(1579,73450582456316567458594962),(1581,12282355862),(1583,8781438389294415822982),(1586,1288079524361404445),(1587,1071976021816295590),(1588,73450656243293413999018188),(1589,1646745),(1590,16175161549),(1592,72544330885527006025695386),(1598,11585118260682304167978),(1600,837769592356388891),(1602,1080966175620202523),(1603,14362083383),(1604,12987070831177165439005),(1606,55010294243072226074476576),(1610,837768498281513018),(1615,8781496958631842013357),(1616,864790096045736000),(1619,8892402628897749205164),(1620,102816283992218),(1621,8191340768108727459987),(1622,1071980970490773638),(1623,1094505567106941094),(1625,995415378779332754),(1627,1657522582549143597),(1630,1504261105521393734),(1631,1504261105521393678),(1632,8634076146023963771018),(1633,8117288054694580748427),(1634,8670987648018593210506),(1635,8892353066758370107560),(1636,436899197002948622),(1637,106115422920864),(1638,157233317150742),(1639,1071959527463968907),(1642,67103352950441142543122578),(1643,1288077325338148889),(1646,1071953480082710663),(1647,1288079525166833696),(1648,8191345281055142944907),(1649,8670969634721742692491),(1652,1585329197751697440),(1655,16175169712),(1657,1558304301117038618),(1658,1089973376687399081),(1659,8191345281055680061597),(1660,13355929156955920621615),(1661,133606435135689),(1662,15168037033),(1663,8412701704141543784598),(1671,12953551023),(1672,1071953480082833547),(1673,211692274780995606),(1674,12953444512),(1675,7969961801733609947271),(1676,100065759387672),(1677,940945658153299779342371217500),(1678,1058448728514674823),(1679,6936818041062713122950),(1680,1818799),(1681,8892199938323725557814),(1683,1080963972637270070),(1685,869294795721678902),(1686,7969808679346547925128),(1687,1585329197751664672),(1688,106394327382951212360319008),(1689,4169401058205691666464),(1690,5718927560397696532502),(1691,119311374590104),(1693,10469998625),(1694,1115127105272613118710286232465629873531076614),(1695,100617059385486),(1696,12953550881),(1698,132507124932784),(1700,37783101309056312685330464),(1701,13356005721448725102634),(1706,1099011915781652647),(1707,15570804917),(1708,127555631227030),(1709,1053967119656853683),(1710,12282380463),(1711,133602945179823),(1712,8855509141294314242182),(1714,70730536269184798213693594),(1715,14362239072),(1721,13356005721448725102683),(1722,1982633),(1723,1026919682631073959),(1724,118209782366361),(1726,124806650757288),(1727,8412557571359201657000),(1734,500184299868763656465291255862),(1735,1058449279075877039),(1738,123615100178949695544115210),(1739,8191345281055143190685),(1741,7121294487350735511648),(1743,68915671624569631903293594),(1744,72544330894539155700162730),(1745,129758144315562),(1747,106115489988765),(1748,1094478076094898346),(1749,133603213631623),(1751,8412557571358731853959),(1752,981886983817609243),(1753,118210185044121),(1756,58337017233059922631131160),(1757,12282093703),(1759,1071952929991475339),(1765,8855509141299683270826),(1766,1085498363825406094),(1767,118209782366355),(1770,16242245812),(1771,842273747645841542),(1773,71939166783244619765596315),(1774,132506118185111),(1775,1004423126850265222),(1776,1094495120404078731),(1780,1085492866602918065),(1781,15772401839),(1782,119857236893723),(1784,12987070831177367224352),(1785,119853948862539),(1787,1071952929722081323),(1788,117659959230487),(1789,98967590600800),(1791,963872585039691799),(1795,4169401060402902859798),(1796,183623408468015),(1797,11806425149670160719904),(1798,1441187618913443865),(1799,1080949679992873053),(1803,134702725259445),(1806,216198623187435542),(1808,1414199006430904349),(1809,109412398870107956040917039),(1811,67103352950441142543343768),(1817,837770148085809267),(1819,166029410254886),(1820,123315045737123898500644930),(1821,8966135553199758000274),(1823,14351864159359312551942),(1825,114852565058373787260248124),(1826,12322934006826255736902),(1828,463043377573595008880301309966),(1829,6715403053039013118006),(1830,6936696433977169445003),(1832,157240296472602),(1834,8966117539901095764115),(1835,6936818045460759527558),(1836,1837515931799576582),(1837,212947450041573385342862573574),(1838,166029477404714),(1839,34155991763778153507848224),(1843,1360184397399375886),(1844,1999089),(1846,6936682921528952782988),(1847,7084207325725359611937),(1849,16174940335),(1853,106115020071065),(1854,106114684526745),(1856,106115489980573),(1858,846779545893945483),(1859,133056477839526),(1863,7084391996402779259034),(1864,8966189605741135184006),(1868,1734183115005916004366),(1869,11584848044703789326362),(1871,864776896872423488),(1873,124259243778183),(1874,183623811121199),(1876,133605830647955),(1877,824256598142697606),(1878,7084360466806669582369),(1879,1445751144004935712),(1881,222849156487367541195838472207),(1882,73450656243292862095245459),(1885,16174784685),(1886,8634076146574324023435),(1889,102266795909178),(1890,8191345281055344517259),(1895,2654107219811121707669984299500325437902733454),(1896,1071959527396843662),(1898,96722920708922994317451296),(1900,34156139337732941200875552),(1901,999917328870203415),(1902,4169450606599229636640),(1904,8966171584196203208917),(1905,1085498367248376022),(1908,1414215499172503602),(1909,954879131560116373),(1913,1558296054712647739),(1914,1085469776858718266),(1915,128655746220065),(1918,1022419930287661190),(1919,1094492919501873287),(1920,8965964399369407144070),(1921,7707909931336695836263705259753531),(1922,133606837780661),(1923,105565598990369),(1924,119859653066785),(1926,1425423),(1929,100954161428872561898864654),(1932,972870438983245972),(1935,131957099700320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e16980530075 0x225a050c5990ca5 0x121c44140a7890e 0x2ce16b85608153) (w 0x3563348ab10bb5 0x9ac6df40d98072 0x162c2418e3881fb 0xa0c34b40ff8b0e)) (q (w 0xef411b868917ea 0x103c140412d877e 0x54e07981528277 0x66e04980490a61) (w 0x173430b8081175d 0x6766f68db08103 0x1a2c043808f1455 0x8061c1848c83ab))) (q (q (w 0x218a105c06708e1 0xeec313420d9902 0x8ce2848df0845b 0x8ee5c084270105) (w 0xef42c4813b0b0d 0x1b1438d876d077e 0x9061c186cd11e6 0x452122ca050045)) (q (w 0x3aa2137ccef08ce 0x253424642738b2a 0xa365a882d88503 0x32ba147c2e5198d) (w 0x12a4593429b8c36 0x126c72d42a18afa 0x14cc01280550932 0x255c65f847519e6)))) (q (q (q (w 0x17ca012c433133a 0xfba02ac5ed142a 0x397a151cc1119f6 0x181c6d142b1858a) (w 0xb4633987f6859b 0x1e52169cda10bdd 0x20ec1f78419130e 0xfbc42786170062)) (q (w 0x9bc5cf8a43156e 0xb5e2e686171a8a 0xb666bb8d7d0de5 0xb7e0048031106d) (w 0xcdc339803b0ce2 0xc161c286c685cb 0x23ec1a0833d1271 0x29ba186c385060a))) (q (q (w 0x24d440f4311820e 0x5e4b18741002e 0xc6e25480310271 0xcae1d383a90029) (w 0x2e7c1f7821909fd 0x187c3df42198062 0xa965fd82a4865b 0x18741698dcb1b1d)) (q (w 0x8a468e42d384d2 0x155411a84768453 0x8d62a9854d085a 0x10b43b688b70a91) (w 0x5640db883911e6 0x257c5ca4235846a 0xdbe33685fe868b 0xe0e3b284031359))))) (q (q (q (q (w 0xc1c6dd80910be1 0xe466ae8227122a 0x265a1d6c0531329 0x91c1f98ca1052a) (w 0x224c35782ff17d6 0xebe6ae822700a6 0xd3c6dd80fd1895 0x34fc6ae861f044e)) (q (w 0xbf43ac834e8767 0x33d41d9826b07e6 0xe4411380531126 0xeb45f583af1aba) (w 0xbf60298845075e 0x14c42282ad17d5 0x121c159888c855b 0x226c4478b670aa6))) (q (q (w 0x32b4476811f09f6 0xcb430f822700a6 0x164c19b893d0202 0x2c029884505fa) (w 0x27bc034806d069e 0x187c1138873055a 0xab6029884505fa 0xd3c68f80eb19b9)) (q (w 0x9741b583711afe 0x187c1138893055a 0x14c42282fd0b26 0x3ae02988451aba) (w 0x187c11381211959 0xbf42c989470cd6 0x14c42280eb1a7e 0x3ae029884518b6)))) (q (q (q (w 0x35745f582ff0065 0xb546af8ca08067 0x3ac0298845059e 0x3ae029884517d6) (w 0x3572156c61b1d21 0x2d4461a436b85da 0xa6c00443718b2a 0x155c2ac88268537)) (q (w 0xeb60e487e28723 0x15cc2b88b9f18d1 0xece6288008875f 0xeee1d68d410fb5) (w 0xea41d386130fa5 0x2df41d687db0776 0x16ec6dc43bb8fc6 0x2ba42c943f58c26))) (q (q (w 0x103e02985cd10ee 0x2af2211c6590011 0x14c69544258afa 0xbac78282d88857) (w 0x112604b80ea887f 0x125e018848992ea 0xfd21d6c3ad0fb5 0xfd60de8b7d038e)) (q (w 0x12660398b6700e6 0x122224ec3f516cd 0x126401885690392 0xb3c16a8eac8913) (w 0x129e21988e28933 0x1a2c16a82cf1019 0x134e3458968899b 0x13560b7838506c9)))))) (q (q (q (q (q (w 0xbe2275c09114e9 0xcfc1b444f78386 0x13f64cb800889f3 0x2206ac59501a9) (w 0xbfc00444a98952 0xc0e181800885ff 0x22281c6690011 0x194c00445318caa)) (q (w 0x155e32b80088a6b 0x222afc5950011 0x18ec2c94561925e 0x15c632680088ad3) (w 0x222c9c6510011 0x18ec25a45958c96 0x12862508008896b 0x12ca252c4a50011))) (q (q (w 0x12bc00444b38c76 0x12b62568008895f 0x222ccc64f0011 0x199c00443098612) (w 0xc2e18580088b43 0x222cbc63b0b2d 0x28a400445a3940a 0x16fe55680088b4b)) (q (w 0x222e8c63b1675 0x240400445d79486 0x17863e280088bb3 0x222f5cb4d0011) (w 0x2d2400445ef909e 0x17e64b580088be7 0x22303cb7b0011 0x1dc400446099672)))) (q (q (q (w 0x18ae5a780088c47 0x22317cc070011 0x2ea400446319822 0x18d662b80088c67) (w 0x2231bcc530011 0x30e400445db8bb6 0x190e31d8b728c73 0x2f6a325cc370011)) (q (w 0x10a4004464d8c76 0x193e6d580088853 0x22328cda90011 0x18ec6ba46539706) (w 0x4f609e80088cab 0x2232bcc4d0011 0x107400446599bc2 0x10862108008883b))) (q (q (w 0x22333cc470011 0x38ec00446699562 0x19b657080088cd7 0x22348cadd0011) (w 0x2eac00446959caa 0x1a8e6aa80088d3f 0x22357ca230011 0x3ad400446c7953a)) (q (w 0x1c2675480088ddb 0x22011c0230011 0x2f2c00447299dfe 0x16362c680088e8b) (w 0x223a9cee10011 0x3c0400446a98d52 0x1d6663480088eaf 0x3a1a3b5cab30011))))) (q (q (q (q (w 0x286400447718c76 0x1e5631d8cf48eeb 0x221aec63b06b9 0x28dc0044207840e) (w 0x1e7657480088f33 0x223d1c99f0011 0x243c00447a59636 0x14f629e80088f67)) (q (w 0x223dec63b1ba9 0x18ec5de44e589ca 0x169e2d380088f7f 0x223e2c87f0011) (w 0x29e400440e181c2 0x8ee31d823a8fdb 0x22122c2450011 0x39c00440318062))) (q (q (w 0x286050800881cf 0x2213ec27d0011 0xc6c00440d981b2 0x9ce13980088637) (w 0x22151c2a30011 0x289400442198432 0xb5e16b80088c77 0x22150c2a10011)) (q (w 0xab400440338066 0xdc61b88008855b 0x221d7c3af0011 0x125c004443f887e) (w 0x12262448008892f 0x220a004c0d50011 0x7444dc40d5924a 0x21cc55088948feb)))) (q (q (q (w 0xe1411647fd911a 0x200646788d31e3e 0x2674012840b1979 0x16242fb876d1dba) (w 0x218c436886b10e2 0x19c442f881510ca 0x20362548cc0804b 0x203e16a82cf0025)) (q (w 0x2c02412c7c10d09 0xa1c3134839991a 0x21ac722886c850f 0x21160e188089077) (w 0x2be2424c08d0375 0xdf442e884b8cb6 0x17dc5018293166a 0x29fc4368aa710d6))) (q (q (w 0x23c42bb88710afa 0x272c4348b9f08d6 0x161c3b787c30ee6 0x1fdc29187d70396) (w 0xa4e43285090aaa 0x2c8440b86c310c5 0x18fc4ab8ccf0eca 0x322415d8b630eda)) (q (w 0x21c41ca86e10ad6 0xa4c3fb85090c3e 0xa4e4328523073a 0xe561ca856b1505) (w 0x217432a8c3d1a1d 0x319402242938526 0x17dc4258b348aef 0x218c2be8aa710d6))))))) (q (q (q (q (q (q (w 0x11428c885d0aee 0xa9c571867a8aef 0x217415d808f1a46 0x21b4580839504de) (w 0x21a45cf8293008a 0x21c4644877912ee 0x148c3eb88650396 0x30f2425c5090fee)) (q (w 0x14642bb885d0caa 0x244c4e587c31096 0x1de43b9876f0e4a 0x72c438856b1912) (w 0x142429187d710ca 0xa4e14980450fee 0x2d8c35286411c41 0xe2c644856b0ef2))) (q (q (w 0x1fdc28481cb10e2 0x72e432829310b6 0x72e0e585230fad 0x72c149c66f0075) (w 0x36c5cf84b28397 0x21a40d581a908c6 0x36e26381cb02f6 0x3bac0d38463173d)) (q (w 0x33dc26380db0746 0x72c0bd88691b2e 0x36c28f8b8681b7 0x148c0e588690526) (w 0x148c14940db8526 0x6d476d88168967 0x1fc0d5815902ee 0x244c0e580f70f7e)))) (q (q (q (w 0x21c45cf8df10ef2 0x219428480db10c6 0x1fc59240f790d2 0x21a45cf81cb01ee) (w 0x19bc01d81c70a36 0x11207bc8650fae 0x21b42168e0b1b1a 0x217431f8a831842)) (q (w 0xdf41d08b610d12 0x1f0c3bc87250ab6 0x1dc2263cdf10ede 0xfc415d82111862) (w 0x23c75282a70556 0x264c6d180450496 0x2044368487004a 0x23c4235845f08da))) (q (q (w 0x2e7c28f84c701ee 0x1de43b68977133a 0xec438855b1be2 0x12cc3eb81c70cde) (w 0x142443480db10c6 0x107a06dc8650396 0x3bcc04381010926 0x11b4431892911f6)) (q (w 0x255c2918b9f0ae6 0x1de43b680831226 0x72c28485870cde 0x155406d885b10ca) (w 0x217207bc86911e2 0x2c7a1e3c1c9078e 0xe9c6178d2b0096 0xf1c3eb885d0346))))) (q (q (q (q (w 0x72c07b81c70392 0x3de43488f110ca 0x29720d1c1bd0795 0x219220fccd70a22) (w 0x55a235c7f70386 0x6f443484b3974e 0x146e1bc885c8a33 0x1dc607c85779a56)) (q (w 0x2dc05e807f0a32 0x146a05ec46b037a 0x11ac0de81a10786 0x6f443484b30343) (w 0x34aa055c0ab08d2 0x114c28d84b3874e 0x6f4434815711e2 0x2ac05a877108d6))) (q (q (w 0x2ae23581bd017a 0x28c1bc81a310b9 0x12cc73640a38156 0x2f623581bd017e) (w 0x217405e80990345 0x28c40b80dd06f2 0x2ac0de814d006e 0x69c07b82448133)) (q (w 0x1c403380630252 0x53401b80990022 0x2ac23581bd02ae 0x6f40d080be8133) (w 0x3e42bb80990146 0xeaa04cc46b0132 0x30bc28d40a38522 0x26604c804b08d6)))) (q (q (q (w 0x2640de83c710c9 0x17dc21987468133 0x25e44a28c008157 0x2f623581bd1cf6) (w 0x26604c80730a36 0x1f5a07bc2ed0aad 0x303a04cc099184a 0x2c2438e414d8e02)) (q (w 0xde62af82d28343 0x319a1d5c57d09fd 0x37c33343c78836 0x114e31a83b30e12) (w 0x121c4368de90171 0x241c644446b90d2 0x15343fb815910e2 0x141c080809919ee))) (q (q (w 0x219428484a90062 0x12ce43484530bf2 0xc451a8b9f0eb1 0x76228cc8690952) (w 0xd405b80b91a56 0x6dc08080870a0e 0x1db44798099036a 0x10a43e285090b0e)) (q (w 0x15ec325846508da 0x14640ac817b02fe 0x18dc25480310132 0x17842aa886908a6) (w 0x11ac53540b990ca 0x24341f7886508c6 0xff401a85090c5e 0xfc432582a10852)))))) (q (q (q (q (q (w 0x1534259842d02fe 0x18dc22980b90d52 0xc443480990766 0x157c52240b98952) (w 0x12a40188aea87fb 0x172453f8d3088c7 0x1db4537847d07fa 0x4040da88f310ca)) (q (w 0x264214850908c6 0x12a42a681590172 0x27bc42043fd8062 0x20cc2da8087011e) (w 0x13441f7843b0b4e 0x18ec2ab83f10836 0x1a5406e80e30a0e 0x56403583fd102e))) (q (q (w 0x264354854d085a 0x2e4254803110d2 0xd9432d80f687fb 0x26442d838b16c6) (w 0x3b6c5ba40f790e2 0x3dc315817f03d2 0x2c143fb824502b2 0x2e42548031170e)) (q (w 0x1de435284870aaa 0x21a41fe88651a5e 0x21b428f80990a12 0x15cc07b87f68837) (w 0x5640da8101141a 0x1a9448984a90062 0x21a443285870ef2 0xff42aa85090132)))) (q (q (q (w 0x3dc51a8b9e81ef 0x3de43484a90062 0xff4434845f173d 0x23c6e6884088c7) (w 0x7a40db82a11416 0x9143158ac502b2 0x106c30b80f708c6 0x244c05c84a90062)) (q (w 0x26443285870ef2 0x3de1fe85550a12 0x161c674851508a9 0x106e3b687c10b12) (w 0x2982231c55f0171 0x26434387cb1226 0xc431d81010aaa 0x21c45c387f70716))) (q (q (w 0x21a407b85f907f6 0xbb4010446b87fa 0x216c235865b0aae 0x12a442f881510ce) (w 0x21c44328b870fee 0x21a407b85f907f6 0xae4420446b87fa 0x19642168067007e)) (q (w 0x11ac39e8817158a 0x12a404c84630b72 0x17e41f884290172 0xc407b863b0202) (w 0x210470388648173 0x2e430b861f10da 0x155407b863b0202 0x2e604c803107fa))))) (q (q (q (q (w 0x3de2b4887710d9 0x21a43378b9f0075 0x21b463680f68573 0x23c15440f78572) (w 0x397c2e385c30422 0x121c30d88410576 0x264697877912ee 0x21746178b0687fb)) (q (w 0x14242e385d50562 0x30bc6d342b18132 0xb14231c85d0caa 0x23c2e182110552) (w 0x25dc30d884107fa 0xff604c8d2f0ef2 0xac41fe83f11d49 0x267424388410396))) (q (q (w 0x3dc4328d2f0eda 0x118a158c5090132 0x272c5038b2b0576 0x34bc158877310d6) (w 0x26428480f7090e 0x21c442088650396 0x303c1148efc81ef 0x33c58042b1998a)) (q (w 0x21ac2b485bd0b8e 0x1dcc5bb89cb0562 0x1a2c04c8df1098e 0x15f4278887110c6) (w 0x3dc43281cb0a12 0xff616d826e8563 0x218c21687011955 0x333c41d8a6b102e)))) (q (q (q (w 0x281c2de82bb07e2 0x33f42fb8b910b8e 0x187c43585691d46 0x272c3b6899d090e) (w 0x2644368d2f0ee6 0x30c77e814c88c7 0x118c13482d30452 0x121c697876d133a)) (q (w 0x21c404c83fd10da 0x72c28485290562 0xae41f583e510ca 0x30e0e581d101ee) (w 0x30c06d82b10525 0x5d40bc88168187 0xda413d825881b7 0x3bcc679864706ca))) (q (q (w 0x255c34c86ef17d2 0x1de43b681030d4a 0x21b42438d2f14de 0x2054046808907fa) (w 0x1f5c0b7809910be 0x30c42d82930a46 0x142443282b9053e 0x1db42c1414d81ee)) (q (w 0x14240a6892911e6 0x30c42d88650132 0x5362be8d208187 0x272c06785f71715) (w 0x72e3b787c30ee6 0x218c07b814d0525 0x300c47540c38186 0x15a207bc47d134a)))))))) (q (q (q (q (q (q (q (w 0x53662f8cad04d6 0x8a62848baf0d41 0x2ec20c5c2e10315 0x226a12ccb171dc6) (w 0xd72134c0cd1412 0xac6039811f0a46 0x20ba15cc3a10791 0x307c2c442d39cde)) (q (w 0x23ec0b7876085c3 0x18403581a68793 0x118e0e88cc280c3 0x33613480cd10e5) (w 0x9a646383c9110d 0xf260de8061039d 0x225c43982f91135 0xbe63fd888f112a))) (q (q (w 0x11ae2c5875509d1 0x218c42d82b310e1 0x172236c09910ca 0x2d423282e316aa) (w 0x18c03c85bb016e 0x74c4e2817702f2 0x2c7a259c9c50a42 0xe9c1d4801305c6)) (q (w 0x1e425981a5081a 0x4a40a081470a42 0x14c005812503a6 0x12c0924079938a) (w 0xc4a094c0530016 0x12d40114147938a 0x4a40a38e4c8627 0x14c005812503a6)))) (q (q (q (w 0x2c09281d302ae 0x4a094c07900a6 0x4a407c85bb0c32 0x2714029800b024a) (w 0x51c1718e7c8253 0x14c00581250252 0x51c0cc8f188253 0x1e40948a5303a6)) (q (w 0x1e6029800b024a 0x4a64e28b9f19a9 0xfba0a3c9c50519 0x27142904157938a) (w 0x74e4e28a628333 0x52146c9c515cd 0x27140094015938a 0x3e4e2800e8027))) (q (q (w 0x23c21f7c9c5173d 0x27145c3440d938a 0x131e4e28ba68967 0x35fa268c9c519fd) (w 0x27146cf44e9938a 0x14664e28dae89e3 0x199a28dc9c51419 0x27146044521938a)) (q (w 0x160e4e288548aef 0xee22d3c9c50dd9 0x27143ac43b9938a 0x17864e28aba8b73) (w 0x1c3a315c9c51305 0x2714381462f938a 0xfce4e283f28c6b 0x61a31bc9c51aed))))) (q (q (q (q (w 0x27140404187938a 0xa8e4e282a28103 0xb6210cc9c50431 0x271419542d9938a) (w 0xebe4e283ae8657 0xca266c9c50999 0x271421f4033938a 0xdc64e28370887f)) (q (w 0x342323c9c5101d 0x271422940d1938a 0x51e30a814688a7 0xec30ac0310d19) (w 0x219433886730c3e 0x19cc01d464b80a6 0x199e254803a8cab 0x1ccc34aca270779))) (q (q (w 0xb043e0871b0d7e 0x1afe28c84268d43 0x1e34376ca4b1151 0x1c061e983cf0dea) (w 0x6e43128343000d 0x1e4c3e689130f36 0xaa445485f71496 0xf5c1e983cf0e02)) (q (w 0xa3a1ebc3d907aa 0xa3e43b8cef081e 0x19c401886731139 0x177a207c83707b3) (w 0x228a2efc3d1079e 0x1d243c68a4b0c36 0x103c45283d3079e 0x22a41e783cd1c12)))) (q (q (q (w 0x1c041ec868c8e03 0x1d2c47743d9908e 0xf3445485df0ec6 0x1c0620788a5079e) (w 0x1c0e2af837908a5 0x292c3c8874d11dd 0x227c45487031146 0xf4c1e783cd0e02)) (q (w 0x19c420788a5066e 0x22841ec8673113a 0x1e341e986ec87b3 0xf3c45088ef0e92) (w 0x12943f6440f879a 0x8ac5b681570ddb 0xe421d84410e32 0x157c36388570cd2))) (q (q (w 0x217c20788a30c36 0x211a207c8a507b2 0x20cc0478701981a 0xf3c1e6815900c6) (w 0x14c44481c9081e 0x18e45083d910be 0x404033803f0e01 0x72403185210b46)) (q (w 0x14c44483cf079a 0x103c45083d910be 0x10ec1f740638cb2 0xf645ac885e8e03) (w 0x373a384c0310952 0x217c38487190616 0x103a031c06307b2 0x42401f4709906e)))))) (q (q (q (q (q (w 0xf3442380730fba 0x22743848033079e 0x22240e4840f00c6 0x22841ec885f00a6) (w 0x278430582d88067 0x18e30b87a50bae 0xb861e883cf05c1 0xcc44f855b1151)) (q (w 0xf440e482e087a3 0xf6442f80531112 0x11f44508033113e 0x18142f08a7e87a3) (w 0x18e03182a30c62 0x33e432d87cd1049 0x21d47348847070a 0x17d416c876b0166))) (q (q (w 0xf4c3d28a7f05d6 0xf6442f80531112 0xf4403188a31152 0x7242ad82e080c7) (w 0x222445088a9090e 0x2294019889f00a6 0xce1ec885f00c6 0x18e21d81d30a99)) (q (w 0x2e5c2c184b30882 0xb1421288a48167 0x19bc3a78145113a 0xf3c1e68e09011e) (w 0x217c02988890066 0x177c454414587b2 0xf3470487491346 0x51444f88a1079e)))) (q (q (q (w 0xf3c1e6803e828b 0x217c02988890392 0x51408088a107b2 0x72416283d6828b) (w 0xf6442f80531112 0x399c67741d39142 0x2b6437985f50422 0x74c4bb878d114a)) (q (w 0x3824047874f0e92 0xf340a288a30ad2 0x18a20a2c033079e 0x1e343cd85e71bee) (w 0x23bc2438749133a 0xf3c1e686f3114a 0x187c11388a107a6 0x17742b487690b8e))) (q (q (w 0x211c1ec885f0066 0x373445241d3828a 0xb8623d88ef010e 0x22841e783cd0e9e) (w 0x187c1ec885f044e 0xb821e8c145108e 0x287a170c3cf079a 0xf0418a88a5047e)) (q (w 0xfcc6e683bf0702 0xadc43a87950576 0x20840438d3f122a 0x228c44481c907aa) (w 0x1e6c1e8872503a6 0x89c30f82e1133a 0x14c4508145108e 0xce01983d910be))))) (q (q (q (q (w 0x6e40e9c10118b5 0x14c44481c90066 0x211c1ec885f1142 0xce1e88913028a) (w 0x21720a2c671092d 0x6da0a2c1450892 0x3652170c08902da 0x13321e6c0330206)) (q (w 0xf3e04381d517fe 0x2a9a1e8c5d50f79 0x396a04bc2fd012e 0x31c014840b00b6) (w 0x34cc48484f514be 0x16e0198487011e 0x3aaa17ec0310afd 0x193c184817702e6))) (q (q (w 0xf5647e81b687a7 0x7921ebc75d1105 0xf6613682650a32 0x23cc4ce83971999) (w 0x127c0ab4397811e 0x153c60c8180881f 0x2160ec80848303 0x9b41ec8a4f069d)) (q (w 0x128c07a41d98632 0x15d4264851a81eb 0x109652081b487b3 0x2daa251c68b1321) (w 0x10d42e144c98abe 0x10d62ea868b0442 0xa6c11586770bb5 0xc45b884010bb2)))) (q (q (q (w 0xc455345198abe 0xed408888ea8aeb 0x22c0da45c3916a 0x1faa045c0330372) (w 0x112c0ab45df8a46 0x19de5d981568c63 0x13863a784e10b15 0x9e2379c5110b15)) (q (w 0x226a13cc3bf06b6 0x2d1415d80cd077e 0x1c2634589a5022a 0x1ddc0e08bfb04f1) (w 0x21b4029844901aa 0x1c2441a88d70aca 0x1c6c241848708fa 0x23cc3b68c890b0e))) (q (q (w 0xcc2be80830ce6 0x23cc3b68c89110e 0x335c739804484f3 0x9e43ea85658106) (w 0x9e6243847d0afa 0x11404780cd1281 0xaec17482db0ff6 0x9e44058109022a)) (q (w 0x121c23e857d0106 0x1f6c37087ee84f3 0x454384c2bb05d2 0x121c13c87cf0fd6) (w 0x3a6c3ed427988fa 0x37e40ea80530496 0x57c5308b950e12 0x1c262be87d90f9e))))))) (q (q (q (q (q (q (w 0x162c3bc89130e21 0xb6c1c18ec28e1f 0x107c24780450b9a 0x1c242be80830aca) (w 0x162c3bc89130d4a 0x89c168438384f2 0x6e402280871b9a 0xe0c3878109083e)) (q (w 0x15f4041868b0e12 0x162c3bc86a51226 0x1a645ee438384f2 0x2fec00d8381011a) (w 0x12340dc816702d6 0x424537841f01d6 0x20143fc87f10fee 0x244c392857d0106))) (q (q (w 0xcc2c587790d7a 0x14c1008448891f 0x6c1c68d3c8403 0x12340ad815d011a) (w 0x29bc0dc80530892 0x21f440c8dff10b6 0x1af4392848f0e22 0x244c2be80830ce6)) (q (w 0x56e019858b0ef2 0x1f643e782010fad 0xe0c3ea867302b6 0x162c3bc87251226) (w 0x56e2be808304f2 0x190a0aec1d71a29 0x8063458cc513e6 0x90e3408243084d)))) (q (q (q (w 0xf3c768821b0aed 0x1a2c043808f008a 0x9e60198a7a8437 0xa6a0d8c68b0361) (w 0xa6e28c803d0802 0x11446781c71379 0xc434687eb0c3e 0x2a446f843838e52)) (q (w 0x71c22c855b0db2 0x101c1fc88cf0e6e 0x1140478e09197e 0x268c3a5876d1a42) (w 0xe0c36686d111e6 0x4743f5843311d6 0xc446184dd11ae 0xcc14d88e30032))) (q (q (w 0x30842918bd08707 0x2dc447585090ab6 0xc41c185070926 0x238c46184330802) (w 0x23aa14dc8cf0536 0xe0e479876d1be2 0x14241f488c3137a 0x101e022838d8a46)) (q (w 0x23c04e8b7f1015 0x230c30d88e3080e 0xe34467409d808a 0x288444b438d808a) (w 0x123e3388030880f 0x21b428cc22b084d 0x31c22b2c0310ce2 0x186c348855f00d6))))) (q (q (q (q (w 0x1c1c344406b84da 0x23ac0e680af036e 0x1b3431f8aec8c87 0x1ec40db8191015e) (w 0x375a0c8c8eb02b2 0x6441bd8689853a 0x21b40ec88eb0ab6 0x123c04788c3119e)) (q (w 0x114018857d0aca 0x2fd422d86008323 0x2bc41a86430326 0x8dc36687c30d8a) (w 0x52440588eb148e 0xed40db88f30e36 0x5f40bf87408327 0x190c141819286f7))) (q (q (w 0x6dc479871b0292 0x19042ab4149876a 0x841c58b630cb6 0x10ec0c0855511d6) (w 0x15f4280850907de 0x37446b88350022 0x5f444180e501c6 0x5d440588cf0386)) (q (w 0x19bc13941818066 0x161a0c0c181116a 0x23cc3b681939c1e 0xd9c11b82548507) (w 0x1a940e083bf17f6 0x64a0e0c0330e4a 0x225c06a81c10ef2 0x41c082886d00a6)))) (q (q (q (w 0x56446b88350182 0x202c0e1817d1106 0xa0c0da419382ea 0x238c28085090326) (w 0x15f407280dd02b2 0x6040ba880b0386 0x3544624181919e 0x844674193912e)) (q (w 0x202c46b883511d6 0x5f40ba888305e6 0x2e52010c86d0066 0xd9c389897f011e) (w 0x220c0ac82730f42 0x7340be80d51016 0x3560228175112e 0x15f40c085df0a01))) (q (q (w 0x39406e866f116a 0x70c46740d581aa 0x177c31d41c19016 0x37433988b50302) (w 0x21b4338805310da 0x148c31d418180a6 0x64c3f58673116a 0x3544be802110da)) (q (w 0x38c06e81590302 0x21b2010c17502fa 0x15f445a8673069a 0x8606e80e30042) (w 0x1e8402282cf09a5 0x249c21240d58496 0x26dc475838501aa 0xc2c36385bf0abe)))))) (q (q (q (q (q (w 0x22d43378435095e 0x14c44b88830afa 0x6062af844681c7 0x12bc3638a350aa6) (w 0x13420c9c0210022 0x95645a84ab149e 0x21b407181930cde 0x602071c0210022)) (q (w 0x15f422985a3146a 0x19c445a84af0303 0x4407183370ce6 0x8dc56f40e38042) (w 0x1c9435283bf077a 0x179c5cd86868507 0x35414187930f96 0x64c21a89b704ee))) (q (q (w 0x140c47188eb070a 0x155c2c7855f0cb6 0xc2c2d386c7112e 0x8446b833700a6) (w 0x18ca06ac4af1106 0x19cc45a857d075e 0x21b206ac0d510da 0x64e338866f04aa)) (q (w 0x440718c8501aa 0x440c940d58042 0x1d743db40e38042 0x9562be880c8327) (w 0x64c4368673116a 0x158425784230abe 0x84008800d01c6 0x101a06ac0d50327)))) (q (q (q (w 0x22d206ac0d500a6 0x35443686730302 0x440c980e3095e 0x70420840218042) (w 0x32140a440d59016 0x60608c851a81c7 0x2d6a0c9ccbf11c5 0x1a32179c55b129e)) (q (w 0x1d5c44140e181c2 0x225c006837d070a 0x445f2438b80a6 0xe2c05743b58616) (w 0xe2e029889711d6 0x12ec35282f706c9 0x37c45b08a690ef2 0x220c475838b0ab6))) (q (q (w 0x8446180c101c2 0x14c44b81c9066e 0xc43048509119e 0x2e941c188f881c3) (w 0xed43f580e1116a 0x230c02988970392 0x22d2070c8cf0042 0xbde070886d0ce6)) (q (w 0x14e21c5c1190a01 0x1b343a889a3089a 0x156c0da8af316ea 0x23ac0e385150a2e) (w 0x140408081190fd6 0x230c46b80c10a12 0x12b401884dd119e 0x6d2060c02105ee))))) (q (q (q (q (w 0xe0e0e381070706 0xe0c3f585230715 0xbdc01884ad0182 0x8446180e110da) (w 0x12b407440c1919e 0xbde01989e881c3 0x1a6a1c1c0330d31 0xcc4e643b58066)) (q (w 0xf8e01983e28823 0x209a212c0330e61 0xcc39944478066 0x116e01986d8889b) (w 0x1a4a247c0330d1d 0xcc19344bb8066 0x134601987ac864f 0x2fe228dc0330add))) (q (q (w 0xcc5f845398066 0x159601987ae8aa7 0x27922b7c0331c71 0xcc71f45a78066) (w 0x177e01986028b7f 0x3aca22ac03308a9 0xcc02c46018066 0x17fe01985fe80b3)) (q (w 0x6a013c033004d 0xcc3ad401b8066 0x182601987f28c07 0x4ea319c03310c1) (w 0xcc07f413b8066 0x906019824081ff 0xe42152c0330549 0xcc1b743918066)))) (q (q (q (w 0x106e019841a86df 0x225a019c0330d41 0x19cc43680530b86 0x22a2e1c35f116a) (w 0xef45fe8675067a 0x235c1df812d17ea 0x22e26e8045106a 0x196c34685a90cf5)) (q (w 0x1906018837d0d0e 0x27433c859509fd 0x14c34685b50b52 0x10cc1cb409d8062) (w 0xc4022852b071a 0x225c04580af0eae 0x157c4718641013a 0x22e2ad852b0536))) (q (q (w 0x10b421985f311c5 0x202c5bf8896813b 0x1e043938239144e 0x179c2bb820f045e) (w 0x20d446b824b04c6 0x2be3e688e306ee 0x274057826d09f9 0x186c13840af8bea)) (q (w 0x8be216843311c6 0xdf45328159015d 0x14d432d86831512 0x1d041178c210926) (w 0x22c31c80e70536 0x244c392855b0a56 0x1f0c3b689570ef2 0x170c4758df10ede))))))))) (q (q (q (q (q (q (q (q (w 0x19cc30a88b48117 0x22c3ae886d0c3e 0x2be66588e08117 0x6f40e688970796) (w 0x204455489b681cf 0xae407341cd8c46 0x734284808b037a 0x2be0de80ae81cf)) (q (w 0x22c284862311c1 0xdd2057c0e7015e 0x196c2ad89db06fa 0x389c1ab855711d6) (w 0x2bc1f4889710da 0xc454787b10fd6 0xfc0ec84a681cf 0x39c3ae8775008a))) (q (q (w 0x2a3c1f881010f62 0x2bc1f484ff0a02 0x1e0c366403f8062 0x7644718ccd0866) (w 0x1abc3ae80450202 0x1b2409d40e78926 0x1d9c52383bf0b12 0x14dc405871d0ede)) (q (w 0xdf40ac83d30cda 0x156c07386510eea 0x20d446b830911d6 0x201c05783e9112e) (w 0xcc12b40e78926 0x2ccc1e08cbd04f6 0x83c392874b0f1e 0x1dfc3b3876312ae)))) (q (q (q (w 0x17fc21285330de2 0x55c471844b0866 0x14141f883fb0aea 0x1454284883511ae) (w 0x156c1ab80310a2e 0x124c3a08051024a 0x23ac43684a1095a 0xfa43f5880701ce)) (q (w 0xa6c1af80af112e 0x233a019c52b100e 0x279c66640af815e 0x1abc080812309ca) (w 0x16bc2cc84fe81cf 0x4ee01886810cfa 0x28c4461843d1589 0x14240cc84ef119e))) (q (q (w 0x2b1c57841cd8202 0x158406e80210182 0x4ec50841d98e82 0x73434686231552) (w 0x4409280791016 0x4ee01881d900a6 0x230a0e6c37b0a41 0x2be09d81cd015e)) (q (w 0x75c57b81430d51 0xd421482a10332 0xd601884a90a0e 0x142409dcc8911d5) (w 0x1db446780af0852 0xd43f583db11e6 0xd6057805310da 0x23cc3b6813b119d))))) (q (q (q (q (w 0x142401a8101036a 0x202c0c184290382 0x564057800d0016 0xd40bd829a806b) (w 0xa6c0574035815e 0x4a608e81288277 0x4ec2548521146a 0x14c057800d006a)) (q (w 0x48c094400d8062 0x12a40188521146a 0x63c2c340358042 0x23cc35d876d026e) (w 0x41c46283db0d9e 0xd42057c1c906ae 0x1faa094c3090246 0x5ec40580af0f8a))) (q (q (w 0x3444b803502b2 0x21b42148509119e 0xc42548a0b0252 0x1dd449f8124806b) (w 0x7343a0841d0cb2 0xd6010803506f6 0x1a1c405837d0e89 0x23c25f804516de)) (q (w 0x1f0465e84830c06 0x2bd43b189570e96 0x23ac095855b0a66 0x137446b808b0066) (w 0x3420388cf112e 0x10cc0ab844b07e2 0x124c250857511c6 0x230c01885050a02)))) (q (q (q (w 0xc428283fb006a 0x22a057c0350536 0xd446180af0a12 0x2be0068407119e) (w 0xe32094c0311a41 0x4ee0948035001a 0x12e42fa809d0a65 0x16242418603064e)) (q (w 0x268c3e1876d08b2 0x4ac66686cd11e6 0x156c08084dd11ae 0xfc57880c0813b) (w 0x23ac04e8033024a 0xa6c46784070116 0x2bc09480450276 0xce01a88c3001a))) (q (q (w 0xaf41ac86d70db5 0x7144a080e7046e 0x1143f5808f06fa 0x1d74091811f09ca) (w 0x2bc0808033066e 0x20d446b800d112e 0xc4103400d89ba 0xd62be863a8067)) (q (w 0x1e201fc0530891 0x187446e40118022 0x22e1898cb280f3 0x8c204ec1c7083d) (w 0xc42c640af84ea 0x39e30e80fc8183 0x217207ec6b51ab1 0x13dc43241238ce2)))))) (q (q (q (q (q (w 0x21ac42d87f710e2 0xb6433787a48253 0x121c475843505d6 0xefa09dc08308fa) (w 0xd6c152838102ca 0x1af40dc801b011a 0x1de40b587251226 0x42409d890514de)) (q (w 0x237c19b87ef11b2 0x7241af8083107a 0xbfa00dc0531136 0x17a408b83f3029a) (w 0x10d454b8c5b17d6 0x15f43458d3f044e 0x21c4e4413b80e6 0x50e039813b18b6))) (q (q (w 0x271c0f1829d1241 0x536039891d084e 0x272c2e38a1f1349 0x377c15d86d1135a) (w 0x7246358beb0286 0x234c029889b123a 0x15f4409414380e6 0x60e113842682cb)) (q (w 0xbac41f8e171cd1 0x242423e88eb086a 0x221c0c18045013a 0x1fbc46c801b0212) (w 0x59402981430a8e 0x6e469857d1172 0x34ec3f7897b1135 0x50e46981c70392)))) (q (q (q (w 0x14020b2c4a90a99 0x41c13441838a46 0x141c3f781430926 0x21c45b884010a46) (w 0x100428384a9068e 0x27ba0c7c0311236 0x63c01b803d0c3e 0x2e0188deb0016)) (q (w 0x18f2018c1790b05 0x6c17e403780a6 0x92417e8836807b 0x23cc0bf871b077e) (w 0x40435c81b512c6 0x3a3c0ac864f069a 0xc2410483a50516 0xdf402280531136))) (q (q (w 0x1a8c01e868c831f 0x194c110883f0662 0xd3201ec18f0612 0xf4184864f09ca) (w 0xd9201bc0370f32 0x6dc366895d0692 0x63e21b8b92807b 0x123a0e0c57d19c5)) (q (w 0x195a0e2c3910112 0x72444d41c78abe 0x7662438234839b 0x24a20f1c5f71db9) (w 0x3562103c55b1292 0x2ebc2e687bd09e6 0x8fa117c57d05fa 0xf04697831f0826))))) (q (q (q (q (w 0x8de38d876d077e 0x80610085ad0945 0x9bc11cc3ef175d 0xa2414883768493) (w 0x9be16d804484af 0x9c611388ed18b5 0x245a13ac0e71881 0x89c12e826709d2)) (q (w 0x3a8c138429b89a6 0x15a413a8c5a84e3 0x9d62be82fd044e 0xd3c719870b037d) (w 0x6fe104857d05fa 0xa761548211084d 0x123a150c4f30929 0x1a2c59642a582d2))) (q (q (w 0xae46ac82d88573 0xae62e682eb1bba 0xbae6f882d991d6 0x23408181c50a49) (w 0x14920e2c1b7036a 0x3962189c1b7011a 0x6e47898105079a 0xf5c5e4821b0322)) (q (w 0x13740ac816f152a 0x20d41708053028a 0x120c0e243278afa 0xc9e1938af0838b) (w 0x255c15c8835038a 0x1de43b68913133a 0xbf423e848305d6 0x6440c941c58afa)))) (q (q (q (w 0x2a541eb8bc90436 0x6462be815902de 0x6d404781010b09 0x162c3bc891314be) (w 0x64c0c88af08327 0x267402981450afa 0x714117858b0eda 0x121c0b081928323)) (q (w 0x99465f8808838b 0xbec1e885770436 0x5640ce837506ee 0x121c246819306fa) (w 0x1db44ce87790e4a 0xdf472b419d9a5e 0x12345e483b90456 0x15a444088570b8a))) (q (q (w 0x6c4265421b8d16 0x11413a85ec8363 0x96c0cb80cb0bea 0x1e2437783f9196e) (w 0xf3429c848d0e76 0xfc410d81b11032 0x32fc0808105085a 0x13740dc8c2308f2)) (q (w 0x5142be82fd0d16 0x25dc392848700a6 0x1dcc4e5876d133a 0x34bc3bc891305c2) (w 0x9c20d8c16f02b2 0x23c022821b84ea 0x67424381930362 0x5142be82fd038a))))))) (q (q (q (q (q (q (w 0xe6a0c8c19100a6 0x17fc1b7871703da 0x64e082855b0ab2 0xfe4217872b088d) (w 0x1db44ce847908ee 0xef416381930b12 0x6e4082812f0782 0x1c9448982e11252)) (q (w 0x121c66485170a2a 0x172c2ef8a728327 0x8da0cec2c9058e 0xefc3148627050a) (w 0x23cc002871b033a 0x1cac3c281b707f2 0x111c22d855b0a5e 0x11dc65f84590b12))) (q (q (w 0x1d3c3bc87a708f2 0x121c28b85150326 0x32f42ef8626800b 0xe6a0c9c74f0f4e) (w 0xf041ac812f11f6 0x64c3928913077e 0x18a436581b4825f 0xf341da85cb02d2)) (q (w 0xfe409781eb03de 0x116c39587170f0a 0x15742ac83910bfe 0x121c28b85150ab6) (w 0x4be002808d0112 0x1492064c5090192 0x1b3a0c9c58912b2 0x266a076c0ed01a6)))) (q (q (q (w 0x23c02280c90576 0x3263458005010e 0x4c46ae82ed01a5 0x89c15b82bb0782) (w 0x126c36788f30e36 0x1141b7848f036a 0x1564043808f0112 0x11e2069c5170722)) (q (w 0xa92069c0d31046 0x1cac1fc80d302da 0x1922069c5170722 0xd646ae866505da) (w 0x4c615483d5008a 0xaac5fe8bfb04b5 0xaec5f58045057a 0x14b429781e10262))) (q (q (w 0x11e423b8cbf0056 0x1ea437b874b0e36 0x6e436686d111e6 0x34c000808d020a) (w 0xbf402981450d16 0x10942ad84dd0afa 0x1eac1c886e90e4e 0x145428b855907c6)) (q (w 0xae2ad883d0322 0x1de4489857d064d 0xc4c5d7876d133a 0x64406485170a12) (w 0x15f417e8053028a 0x255c3bc891309ba 0xae01585890eda 0x14240158baf1069))))) (q (q (q (q (w 0x14c0a281910192 0xf340da402b89ba 0x115416c40d385c2 0x1f0c29b8cf30c7e) (w 0x11f406986cd1346 0xac2c0847f0bfe 0x137402981450192 0xbf40c885150a2e)) (q (w 0xaac16541318afa 0x7c41ac825b0782 0xb6c1eb419d83ea 0x2fbc4a041b197d6) (w 0x1c6c5fa8a2703f6 0x6e436687c311e6 0xd6c0218132838b 0x1acc5fa80f1038a))) (q (q (w 0x1b3c35d86cd0f86 0x10e0dc88f30e36 0x7423d84330339 0xe6c1928133003e) (w 0x761e083bd04fe 0x7e15d8bfd08a1 0x9ec15381b10089 0xd6c0fd801f077e)) (q (w 0x1c6c021801d06b2 0x23cc35d86f70e96 0x2340dc86cf0da2 0x5a40b083cd076a) (w 0x324098816f02da 0x160426e8053028a 0x1bc428b8515084a 0x11fc2ff87170dfa)))) (q (q (q (w 0x20d200ec1910056 0xac23e801d0572 0x14c0a281910192 0x2ebc436401d89ba) (w 0x946c7885a803f 0xf0415d867116b6 0xe0a015c3bd06fa 0xedc01540438206)) (q (w 0xb1402288710d0e 0x1a0432d85c70c52 0x1c944e587c30cfa 0x16243bc87730ede) (w 0x121c31086710186 0x74061801f17d2 0xae2be82fd0ce2 0x1145db820110b5))) (q (q (w 0x1dbc15d82c50f86 0x156c2c480d7004a 0x188433880c310e2 0x1a1a012c5c7090e) (w 0xaec3e183c506fa 0x156c2c480d70ede 0x196c2e3848710e2 0x2ebc33e868110da)) (q (w 0xbf433880c98186 0x7401581450afa 0x15f43de82fc803b 0x1e9c314402b8412) (w 0x230c4e882c500b2 0x23c01585c70b9a 0x218c01f8829008a 0x15f417e8671003a)))))) (q (q (q (q (q (w 0xac11381be8057 0x15f417e867110c6 0xa841a7402b803a 0xe1412f88c281e3) (w 0x132c6ac88790b9a 0x37745a98e1c8263 0x3c410881310202 0x86c022808f007e)) (q (w 0xf4455541318afa 0x218c463802b0262 0x15f417e8671003a 0x252c54282b8803b) (w 0x1a0c76e87c912ce 0x219c45e88df0ab6 0x7cc0fc83dd07c2 0x166c2ce83df03ee))) (q (q (w 0xbf4338801d0b3e 0x86c039401d8afa 0x33a402c87788057 0x156c11787eb058a) (w 0x1f942be87e1007e 0x23c00e802b0fa2 0xac3f7821b008a 0x274423c401d803a)) (q (w 0x5bc439403f9e26 0x9442e4131911a 0x30c34080c91602 0xbf400e867110c6) (w 0x86c432401d8afa 0x742be82fd0ce2 0x8440788e32804b 0x23c33888650552)))) (q (q (q (w 0x11420b86d10dee 0x15f417e887b004a 0x92446740c9803a 0x11406482bb058a) (w 0x2194029888f004a 0x15f400e82fd0ce2 0xccc23e83ec804b 0x11416288cf0572)) (q (w 0x941e8829b1bf6 0x15f417e8053111e 0xb1402240c9803a 0x92414d88cf01e3) (w 0x223c01280c9040a 0x233a064c01d00a6 0x14c44782c5045e 0x327c6fd4133803a))) (q (q (w 0x4cc02288d10c6a 0x744dd8bc90d16 0x9406481590afa 0x37ec12e84f08193) (w 0x20bc2b48b428267 0x37ec27883b904ca 0x1a2c724830707a2 0x2f24029888f05fa)) (q (w 0x5642be801d1376 0x23440994161804a 0x26ec5e48161008a 0x74012857d02b2) (w 0xaa402241338192 0x1bdc2138beb0422 0x32409981b70da2 0x3263458223004a))))) (q (q (q (q (w 0x324099c67110c9 0x32600e857d05fa 0x6dc36886f70539 0x23c338886502c2) (w 0x15f400e82fd008a 0x86c06482bb004a 0x15f417e801d0266 0x963388098803b)) (q (w 0x5865b380c980a6 0x584338802b10c9 0xae2be82fd003a 0x126404d819b001d) (w 0x1cc0de81cf1cde 0x299c0e4814482c3 0x5b600e802b00e6 0xbf40b6864d0cf9))) (q (q (w 0x7320c8c5230afa 0x3e42bb419b8ab6 0xa5c15a81a70096 0x1c404881bd08de) (w 0x276424c419d839e 0x2444fd8523033a 0x1cc015801d0d16 0x6f468a819102da)) (q (w 0x2f20c8c073003a 0x2f603980530ce2 0x5420b6cdb302d9 0x58408c80f30a46) (w 0x73c0c881bd02da 0x15f417e802b017a 0x127400e40bd803a 0x192a00ec0bd0056)))) (q (q (q (w 0x16ec6cd402b87ea 0x25dc72e40bd8786 0x3c7c31282510f4e 0x1e7400485c7119a) (w 0x19c443d8045119e 0xb8c16e8dfb16ca 0x6f40d182bb05d2 0xac1fa80530132)) (q (w 0x47400881fc8057 0x4429181548023 0x6f4015804b013e 0xe9c1d4883e8023) (w 0x55651783c2823b 0x50c0aa855b0179 0x114a05ec011037a 0x2640a1cd7d0ce2))) (q (q (w 0x6f41e1415580a6 0xe9c1d4814282c3 0x26405e81610287 0x26205ec01100a6) (w 0xf0c00880530286 0x23c0dd4143837a 0x19b40ae86cd008a 0x32540b781010ce2)) (q (w 0x2a2432d853082db 0x255c35287c113fa 0x5bc6be8ef30ece 0x124c0c14191992a) (w 0x4746fd816d0322 0xea41958a2f16f2 0x50c0b0837d074e 0x14c04c801d017a)))))))) (q (q (q (q (q (q (w 0xac53e80110056 0x6442498422817b 0x554555855b0192 0x2de408e8d7d1bf6) (w 0xdf41d083a70656 0x4405e82dd1a82 0x37ea008c0530132 0x2f8405ec7b50386)) (q (w 0x4401581bd0c32 0x50e42288cc823b 0x55608e80110761 0x15544e7842d0d51) (w 0x50c78f871513ee 0x13f469d88cf1006 0x1140aa828b0532 0x200c43d815f0c96))) (q (q (w 0x32408e837d0022 0x1a143c58a7282ab 0x2604340865b0b8e 0x13f40a185f70a46) (w 0xac14582991a76 0xec40e1880b06fa 0x32408e801102aa 0xe7c61380bc8193)) (q (w 0x47400881bd0192 0x260401540119166 0xac33885028057 0x4600880530132) (w 0x160a015c3fb02ad 0x148c5b340bd887a 0x1245b340c98022 0x445b38d170022)))) (q (q (q (w 0x445b38523037a 0x12ac0ba854a823b 0x33841694143803a 0x73c08e801d0286) (w 0x47c5cb41438022 0x5e412286710132 0x47400e82d30966 0x50c00881cf16ce)) (q (w 0x12cc0cc8afe82ab 0x15cc0aa811901e6 0x440e78b670286 0x6ac07c80a28287) (w 0x13fa0aac07108c6 0x2d420c81550a82 0x6640ab804d016e 0x1c4033843d0a7e))) (q (q (w 0x73c5b381bd003a 0x13406841618022 0x6120b6c5730966 0x3a40b681a90652) (w 0x58416980f30956 0x73c5b3811d037a 0x5d416940e98022 0x73c0a180e902f2)) (q (w 0x1ea074c11d0022 0x1ee65e87491346 0x11942348a330969 0x118c169414387d6) (w 0x55c1ec859101f6 0x4740de801d0286 0x445b3811f039e 0xfac5d7849082c3))))) (q (q (q (q (w 0x15d40b080e5096a 0x3c1c23e807b1dee 0x10641f880e91e12 0x60c27684930022) (w 0x445b3801d023e 0x13ec33881c682c3 0x2d9c0b080990232 0x39425a416d8022)) (q (w 0x2ebc24883eb0286 0x740b685010aea 0x10640e78b67037a 0x50e00880e90192) (w 0x212411682c90b4d 0x3c7c4678339049e 0x29941b283671192 0x5bc1728433070a))) (q (q (w 0x40408c82d300a2 0x244c35289a30a02 0x1ec3a787490926 0x3240a18ef7197a) (w 0x2d9c23e801d0c7a 0x440748f091e0e 0x58404c811d07e2 0x7425084fe8287)) (q (w 0x5b600e8b4a82c3 0x2620bac67102c1 0x445b3816d05ca 0x191c0588d2c8307) (w 0x10cc27e8ef68163 0x119c0ac80690a76 0x13409f8491034e 0x6f404880b1016a)))) (q (q (q (w 0x6160e7807116ce 0x1c6c498833909a9 0x1b3447982c512ba 0xb2434b419190b2) (w 0x3bdc400848f049e 0x1a4419c82ef05e2 0x212426a836700d2 0x244c35281a700c2)) (q (w 0x61405a8767027e 0x64402280910162 0x5bc41688c9119e 0x22c31e83850392) (w 0x3c2423e81bd0ba2 0x2d9c0b6809901d2 0x60c0e7807100a2 0x404783811d05a6))) (q (q (w 0x32427f84930a0a 0x5d40a1801d0022 0x50c064816d0132 0x1412045c01116ce) (w 0x50c064808b0232 0x22e0088b67003a 0x11940d380e50a01 0x1c1457f80a502ae)) (q (w 0x3cc08c81bd003a 0x3bdc0cd877a814b 0x2d9c06480a481cb 0x48a052c011039e) (w 0x7425a8501023e 0x392091c01101d2 0x117423381230be6 0x11f41f8841902ae)))))) (q (q (q (q (w 0x223c7848f0716ce 0x44052808b01d2 0x1a9c77b40e58192 0x174233837d0be6) (w 0x13409f815700c2 0x11404380b1016a 0x1d9c48988590376 0x6f431e855b1de6)) (q (w 0x4c44478f091e0e 0x1c404585e1112e 0x73c08e80a505a6 0x3a4011801116ce) (w 0x13fc24985050202 0x1744072801d0192 0x3a400e80c901ca 0x2d9c28e8bae80c3))) (q (q (w 0xf9c1f584910022 0x6240aa406180c2 0x22e03880bf016e 0x3cc08c81bd02a1) (w 0x29600881cf0a46 0x47c0b68bb906b9 0x8c33880990163 0x2c205ac01d01d2)) (q (w 0x3ec0a840b1803a 0x7408f8501096a 0x2940e780e9037a 0x22a072c0250022) (w 0x136c0b0408b827e 0x18344fb826e8247 0x48c0ab84710bea 0x4c219833102a2)))) (q (q (q (w 0x12c02682911dee 0xdf405b80bb0d22 0x1740ac818900d2 0x1840de81a70792) (w 0x1c40748f091e0e 0x73c08e80a505a6 0x17607280b50022 0x3a403081bd0115)) (q (w 0x2d408e80a505a6 0x22e00881cf00ba 0x28c14c820b0175 0xfec0ab8bb50026) (w 0x1840de808b0a0a 0x2941698071003a 0x3ec07c80b5023a 0x22e00881cf00ba))) (q (w 0x4c0ab82950295 0x2dc05d804b009a 0x3ec045836d0312 0x1c405a805d01f2) (w 0x440de81cf05a6 0x29403080e9023a 0x1760088b670a46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,34458333872108710631170080),(2,18777373921610175839476466020272775182),(3,3874194599633979097127),(4,15772065906),(5,7932937717442126250098),(6,1080982120619196528),(7,98967590600839),(8,14429986849),(9,98967590600843),(10,98967590600851),(11,39881586432807836647900275015529390112),(13,14967070844),(14,1827031),(15,118759470530614),(16,131956093378672),(17,121510666362994),(18,12214755361),(19,15238852603523117629472),(21,118211728736455),(22,127242025229758921382625287),(23,102816619585687),(24,8191340768109532520587),(25,1017936123883069554),(26,986407080079573106),(27,102816619135090),(28,8781708649256550039720),(29,14362787926),(30,453136230334256658252078202894),(31,100954161428939082754998286),(32,1071953480082858126),(33,14942015835837506338822),(34,1425454),(35,747804641768571413518958575622),(41,1581239),(42,4827795385799323491411717003796494),(43,100957481266341228285886534),(44,1072086299564922611997169942542),(45,279806186760325540492054118432),(46,14429929505),(47,58033051459898631285587993),(49,4766915968734585979564082393727114),(53,1080993115735679090),(57,14966702233),(59,8117432186374928293921),(60,129204361732238),(61,3948013104425280782395),(64,16175046856),(65,14362820694),(66,515044718643770909864697610376),(75,129205502664768),(76,12214255649),(77,122607291932807),(78,436896997979840537),(79,968360241816297608),(80,604187283502151101159080419442),(83,1080969470195408960),(84,1080966171660525626),(85,37783101309053013345042446),(86,4612122917624860860448),(87,71939720181063231424790663),(88,972895729294188659),(89,71032583243134717486383254),(92,986406528108871734),(94,67103463585864089290883211),(96,68312278770055771986509938),(97,119309226369078),(98,86448526675474819022266387),(100,14564384801),(101,1360149214235320362),(102,105565599793213),(103,13577366650333239771233),(104,64987289796530653948436616),(105,123623217003052254913314841),(106,72541305124040277894774806),(107,4169432588352093552672),(108,8781708649256549941362),(109,8080493645739030790198),(112,64986330538815023928729714),(113,4868238865723254576284793934446606),(115,129204361674891),(117,12281446446),(118,710602367484690443780088840211),(120,95665095450673),(122,64987621918987124745617555),(123,1071952926904025169),(126,1044953324406104245),(127,123323420671525002857349152),(133,508942495712141344),(136,7084112724291507142688),(138,16174940336),(142,14429511713),(148,70729023455992128345866294),(150,64475265903537215234865257122017591328),(151,153824247165835512841722036024666675740697),(152,981890284365807643),(153,12214755424),(156,67103500542408130997485714),(157,1004423125709037710),(158,115461271756914),(162,14966849600),(163,1085496717980836020),(164,4868164576022492013713254145802254),(166,1004423125977718937),(167,65289668897444495090720903),(169,56826413324833400894414988),(171,14228750536),(173,552187453072794944083541557280),(174,12953444505),(177,128657491894475),(178,8191345281056015335538),(192,67103537417881881115041939),(195,39216931939441972540383522010923368584),(197,132505513861272),(198,70730388533078430749868174),(199,1630361895557357579),(201,156546506101200544669018357662805964046342),(202,71032767692543465094471831),(203,1657386792527667271),(204,119311441690777),(207,309519165923766780675810918429),(208,1445724207648178236),(224,8670960626972463702155),(226,556769080831991280749670487092035387047950),(227,8670915572832033456242),(229,13023964328121953165372),(231,12886179873),(233,12282355735),(234,122607359049743),(236,67103463608334254644396046),(239,16175055023),(241,37783101309060161311834144),(242,94018043199622),(243,98416089710726),(244,124804368777350),(253,14905419600110310195234),(255,95117554827398),(259,37782510941179011878092814),(262,981886985562406939),(263,23757471843),(267,1324087979945549830),(268,968389382297419890),(271,14362001441),(276,963853889651286097),(280,71939720181063231424790694),(281,12987485177736650776608),(282,67103463608325457410523150),(283,8356632562891248436603077232181280),(284,16174997708),(285,117660026454131),(287,3874140545991747928098),(288,47688082829932397421023843468236267546),(289,118759806656681),(292,16174997680),(298,8634062633022300176498),(299,102816216883354),(300,132507124908246),(301,10994736881380184383498),(304,15975704588691050037280),(308,65893319916284148711686166),(313,129203019341938),(316,247614305093047990154204168202),(318,37783138157505163483897870),(320,13024225536897521778720),(321,71946777714161043026866710741162213408),(323,911158025053197449290488053794),(326,132506856431824),(327,8892393621695877267630),(329,14362787955),(337,129207180558450),(342,1058463571317407858),(344,8560257624738108743795),(345,37782510941179011878092822),(358,1085496716369961130),(360,100066027823132),(361,864771402066083873),(363,132505580994674),(367,16174997618),(368,157236269940747),(370,1974327),(377,309514329630138468605683499040),(379,264949393471234821048244518918),(380,594281948101817467360734871584),(382,14967062642),(383,100617462112370),(385,102816485367922),(386,86745039536134485736423450),(388,102816619585650),(389,100617327632498),(390,37782289463144991911313434),(391,837769598330101906),(392,29319698112929939274809369),(396,118210050842771),(397,66499000721085074328666226),(400,100617394946216),(401,11585037196439035723823),(406,124258102993071),(407,96718677547955176427749399),(410,8338892193903838355629),(418,1418666320362446862),(419,128657491198027),(430,70125888864912948468039795),(432,37783101309053563839152154),(433,12323506033806040596494),(437,12282355763),(438,8117432186925086769185),(439,2028481147634191950828891317288966),(440,8892389109851523563634),(444,1080993115735974002),(449,1823976541990764550),(453,8191327264458147045523),(456,14315123814493904920648),(458,8891893646812101476381),(460,34155733486844772838801434),(462,10470228001),(469,986407080080064710),(470,105563317084184),(471,995415928601813106),(473,1017933926738837618),(474,1841990940500246534),(477,10200817688),(483,130856447975590),(486,1841990940970115082),(487,8228090126223455502351),(503,14564384972),(506,106113073422369),(507,117660630016064),(508,1468220762355195910),(510,16174915759),(515,131954281152545),(518,14832836817),(519,986406530055766216),(520,123623216985037856403734538),(523,10552519447661148233760),(525,68457777371357753251562782948707270681),(528,986406529921523826),(529,124258908258418),(530,1824012830304206920),(531,12550856870),(532,986407080079450226),(533,106114953125942),(538,122609909293225),(540,12175328519691929477130),(543,1085486271412109426),(545,981884784526180375),(546,4612167953617443332110),(547,1747451636638908488),(550,1837523629186318408),(552,12282363950),(553,8338914727845095194738),(555,12987070839973862924320),(557,1769969634775760968),(560,1071985919098724522),(565,240186967199498103152342990870),(566,8043618185728982695958),(580,122603197702177),(581,111234162421339913628229664),(582,11806740428032691372064),(583,1751918947952836614),(587,122608432332864),(594,120410819158130),(596,120410953375858),(598,118211661160562),(599,120410684416114),(600,309519770017737200168606105614),(601,121510733349021),(603,827030392630063734068028375054),(605,1769933346462318598),(608,4612122915974116999197),(610,11879686190),(611,14564294809),(612,8781708652555890139250),(613,102816619528342),(614,1004401684829823118),(616,4317051569790144544820),(618,11585118278275161350194),(619,16174940353),(620,124258304254087),(623,292764215570456608),(624,130576975463104840372322318),(626,6936818045460558168178),(629,7453272829182474403979),(634,4169401058205423108110),(636,11584821020907001929754),(641,16443154546),(652,12550856839),(653,247617025508246573941046968348),(656,986406526230118514),(664,134155586650226),(666,134155586912370),(668,1824007879146037254),(670,1099002568859426930),(681,1842004685469474822),(687,15772442738),(688,842271545871089778),(690,14942425704640249831496),(692,15705333875),(695,15053106169082507141192),(696,134705409581170),(698,15772344434),(699,98967590625448),(700,3023201),(705,8191340768109532520602),(706,12282150958),(713,124808731189362),(714,134705409843314),(715,8781713153402778771571),(720,16443416690),(721,986406529451376754),(722,8338928240844812271730),(728,118209782341767),(732,8080646800016024371314),(733,12953428125),(735,1751932692922064902),(740,1067475172176052429),(741,197919140020264),(743,16174882992),(747,132505648406642),(748,129208187142258),(749,1099007516862759026),(752,16174973137),(756,122607828877465),(757,124259244089458),(759,129207046316146),(760,100615112966278),(764,986407080079966322),(767,15052993577442018426905),(768,27202970916779489044348943),(769,30226429398166602210934808),(771,6369280797389296321101713841291323),(772,15052993577442018517068),(773,132507124793517),(775,131957302050988),(776,8892402628897749573840),(777,12953395357),(785,14496997490),(789,8043622688235273388188),(791,8080516178031825715357),(792,14228717645),(793,1837530777085706321),(795,98967590600871),(796,124257364779122),(798,12885917729),(802,1058470171944280203),(805,12953444448),(807,102816619225202),(809,102816619479154),(810,14362787895),(811,8338874179505261527154),(812,986406527370879090),(817,986407080079843475),(819,986404329085616214),(820,124257096343666),(821,8338910223695174844530),(826,213862662717494),(827,14497251532),(836,1004405533523206278),(840,129206173646962),(842,8296297847301297351307029624668192),(843,14315123789751604543522),(846,15089887040847405711394),(847,129206173671538),(850,3547451),(852,990912328974811250),(853,1071959527396843659),(854,4169401050506291494926),(855,102816619348082),(856,1950106470561611801),(859,1058473470210654343),(861,3449113),(862,3547417),(863,102816619528327),(864,3318043),(865,990912328974688403),(867,1017933924591100018),(873,963869287847886934),(874,238054401114126),(878,215511930159158),(879,224308023181366),(880,4612122915974116933661),(881,3186983),(883,3350823),(885,3219755),(886,124259512524914),(889,12986944724889504055321),(891,3481903),(893,34155991687194967395319822),(895,37783101309056310470508573),(896,1058466323519693003),(897,72544220132998922081001586),(902,3383611),(911,102816619511955),(914,3547457),(918,1771099123350495215630),(919,3219811),(922,3219787),(924,3318087),(926,8634076146022420242579),(927,3187019),(928,1080944184179867760),(929,202865264607246),(933,3481935),(934,3514703),(937,8634076146574324047986),(943,12802603372845937917984),(946,11812593799),(948,127558516924591),(954,842273747041992818),(958,1418702609883955260),(966,3416427),(971,7674566196924746129544),(972,102816619552882),(974,15570739314),(976,8855491099955487432747),(977,115461405974642),(978,16174719090),(985,132506856063090),(988,8634076146022420430995),(989,34156139261156903793066016),(990,15570731123),(993,3416445),(994,986406526162886770),(995,4169401060403439853593),(998,3383659),(1001,810742502202212376),(1011,262473513392659557448776220682),(1014,124259109847154),(1018,66196252496120982392701068),(1022,777497074875311477968066723887),(1023,3948013103322547568654),(1033,14362787964),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1045,981864992377716826),(1047,80273610948704),(1048,118760209195168),(1049,333304857480085518),(1051,1974494),(1052,70426644093840919970103328),(1057,98968060395688),(1064,819738705199775883),(1065,1085498367650693292),(1067,15168102569),(1079,10552519497145680920598),(1083,1085496168224833710),(1122,292766964819116057),(1130,1053941280395296874),(1132,963853891463290969),(1133,1071984269831356625),(1138,1071962826737049773),(1145,3383583),(1147,2398346976348357214230),(1149,1288079525166710806),(1151,102261024579611),(1153,3383599),(1154,1585320401054597185),(1156,4169401058203879604246),(1157,1585386373430124576),(1161,3547423),(1167,309519165923712734181814820878),(1173,10551974509357860085774),(1174,11142315338119512449038),(1178,309519165923789298674753200160),(1181,37782510824073876493189162),(1184,2398346971950310670350),(1185,3121505),(1189,3514721),(1192,2951812344557387202574),(1193,1288059733152104473),(1194,707150362641645626),(1195,3383643),(1196,2892123),(1198,3416379),(1199,2580767),(1200,1818670),(1201,80273610948732),(1206,34154552733070276633559054),(1207,66498926925102680015872140),(1209,12214599767),(1210,117660630564928),(1211,3547439),(1215,3514655),(1222,29319845722916825407553568),(1223,14020088509751536082989),(1228,19647258394225192422604814),(1230,3383631),(1232,194069171585038),(1233,3416411),(1234,15637381232),(1236,436896997979717646),(1238,127556637876399),(1239,64683287418149527574257753),(1242,2398328957551801188366),(1243,1080962878159519856),(1247,1771099121151471960078),(1253,3481969),(1256,1080983763846643793),(1257,94905289007684416478355482),(1259,792727553399939208),(1261,37783211921949166198521888),(1263,8781474434036232544391),(1264,16175005865),(1269,11142315338119445266446),(1270,19647258394225192691040270),(1271,71939720181062681064751242),(1272,4503237210805494513561964932472890),(1273,1071985919098314891),(1277,1071960626908471438),(1279,109412398870107955571154991),(1281,14020088508102268911676),(1283,13577366650333239574576),(1287,106695673137442950270910544),(1289,1080992561818869856),(1294,12953428128),(1299,123617277192009961460531234),(1303,8043649714780571410522),(1306,999919527894032538),(1310,16040788135),(1314,8634076146574324023500),(1315,11806479192865420607517),(1317,13356005721448725102666),(1318,128657223237738),(1319,8855405529915917942896),(1322,131955757572208),(1324,72846562326914918312706221),(1328,1288061931168702486),(1330,12765709902292852490266),(1334,123616834470152191827386402),(1335,3579064711049474424854),(1337,1657386792527921249),(1342,106115422724249),(1343,16175169744),(1348,14020088509750865256508),(1349,309514329630138468605683433504),(1353,12282151047),(1355,12282175623),(1357,539769061058762446553242501160),(1359,34156139337718097458356256),(1360,11585037213481465954351),(1361,1562802403186180128),(1363,1925342),(1364,1769641),(1370,1071984269831356616),(1371,16376537304),(1374,16175161566),(1375,1053962166686457949),(1376,3579064711052024610830),(1377,16376307865),(1378,8191340772507713495179),(1383,309519165813032273038830600224),(1389,72842392754699580916326432),(1391,52174511276858908223245567086349860904),(1394,134155653800114),(1398,1878069771875614780),(1405,8855509141299683631306),(1406,119861130215514),(1407,7969898749689559433364),(1408,128105319366710),(1412,1878069771875745852),(1414,13577366650333239771216),(1416,999920078253801499),(1417,8377184878184582828580199610146858),(1420,999917324843294803),(1422,106113610784864),(1429,111225787599529898595065903),(1432,132506856399049),(1434,14020088509751939129436),(1435,999917878961135687),(1439,1558361475721682970),(1440,130857052070089),(1441,1071980970558021767),(1443,1504264404458881038),(1452,999917328870596743),(1453,11806479192865622130720),(1455,3874140543242431954978),(1459,12886147105),(1460,8892402628897749467339),(1464,999917878961684615),(1466,3579082725447983906838),(1480,4169450606599229603872),(1482,1288061931168702478),(1483,122060220735638),(1488,999917878961954951),(1490,1080981568514555993),(1495,1974488),(1498,972870438983245974),(1501,7464521016091916258736734250795055),(1503,16175030487),(1506,12765709907790813421594),(1511,534827880072593335069107159072),(1525,12282364079),(1529,11806479192865420779552),(1530,114859759342597481028821024),(1531,117269494144196338226946082),(1533,11806208973589042167833),(1534,122105197422654854925770786),(1536,819754099772031030),(1538,986388934245441670),(1548,999920078253801619),(1555,12953395360),(1581,12282355862),(1589,1646745),(1598,11585118260682304167978),(1602,1080966175620202523),(1603,14362083383),(1604,12987070831177165439005),(1610,837768498281513018),(1615,8781496958631842013357),(1619,8892402628897749205164),(1620,102816283992218),(1622,1071980970490773638),(1627,1657522582549143597),(1631,1504261105521393678),(1637,106115422920864),(1638,157233317150742),(1642,67103352950441142543122578),(1643,1288077325338148889),(1647,1288079525166833696),(1649,8670969634721742692491),(1652,1585329197751697440),(1657,1558304301117038618),(1659,8191345281055680061597),(1660,13355929156955920621615),(1662,15168037033),(1672,1071953480082833547),(1673,211692274780995606),(1676,100065759387672),(1677,940945658153299779342371217500),(1680,1818799),(1683,1080963972637270070),(1687,1585329197751664672),(1690,5718927560397696532502),(1691,119311374590104),(1695,100617059385486),(1700,37783101309056312685330464),(1701,13356005721448725102634),(1707,15570804917),(1709,1053967119656853683),(1710,12282380463),(1712,8855509141294314242182),(1714,70730536269184798213693594),(1715,14362239072),(1721,13356005721448725102683),(1724,118209782366361),(1726,124806650757288),(1739,8191345281055143190685),(1773,71939166783244619765596315),(1781,15772401839),(1784,12987070831177367224352),(1785,119853948862539),(1788,117659959230487),(1789,98967590600800),(1795,4169401060402902859798),(1798,1441187618913443865),(1799,1080949679992873053),(1803,134702725259445),(1808,1414199006430904349),(1809,109412398870107956040917039),(1819,166029410254886),(1825,114852565058373787260248124),(1829,6715403053039013118006),(1832,157240296472602),(1844,1999089),(1846,6936682921528952782988),(1856,106115489980573),(1858,846779545893945483),(1868,1734183115005916004366),(1871,864776896872423488),(1873,124259243778183),(1874,183623811121199),(1879,1445751144004935712),(1885,16174784685),(1886,8634076146574324023435),(1890,8191345281055344517259),(1895,2654107219811121707669984299500325437902733454),(1896,1071959527396843662),(1898,96722920708922994317451296),(1900,34156139337732941200875552),(1908,1414215499172503602),(1909,954879131560116373),(1914,1085469776858718266),(1915,128655746220065),(1921,7707909931336695836263705259753531),(1923,105565598990369),(1924,119859653066785),(1926,1425423),(1935,131957099700320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13421080670f2d 0x28d40c084b305a6 0x5ec25481650b46 0x2d9c08e81bd003a) (w 0x13602e8011039e 0x1c4030c0230355 0x22e02e81bd02ee 0x15840b980f301c1)) (q (w 0x2d9c02e811d05a6 0x1aa051c011039e 0x1a4403380b70bc2 0xe941d180130096) (w 0x1345b381bd0116 0x73c051826d00e2 0x1da035c05d0022 0x2d9c03580fb0046))) (q (q (w 0x73c051805d009a 0xfec0c3406b8022 0x11c4123819902ae 0x1dc07d81bd017e) (w 0xe941d180130096 0x5dc026802306da 0x1740e780a300e2 0x223a045c01116ce)) (q (w 0x1d2416287c31c86 0x22c23e8cbf0156 0x3bdc78484070c1e 0x21c275804500d6) (w 0xdb431e83a506fa 0x5dc026806f0046 0x73c02e80a300e2 0xb9c05f406f8022)))) (q (q (q (w 0x4c025806f0bc2 0x1dc1d283a301f6 0x2d9c0de802306da 0x1c402e8177009a) (w 0x8e00881cf0146 0x1be07c83a30349 0x11f4219808f12a1 0x12c4eb80b70576)) (q (w 0x99c03280450026 0x134784824b04c6 0x1c4037806b1dee 0x2d9c0e780a302ee) (w 0x1960de805d0022 0x1de0258163016d 0x1dc00983a500c1 0x1bc032802300ce))) (q (q (w 0x28c0bb807100d6 0x2d9c02e81bd009a 0x3a12011c011039e 0xe940a982d302ee) (w 0x17408e81bd00fa 0x13600881cf16ce 0x324012811f1769 0x5dc03780130046)) (q (w 0x1740088b67039e 0x27a009c04d037a 0x5cc03780150096 0x4740de801305a6) (w 0x440e78b6700ba 0xc0407a4013809a 0x2bfc0258157002a 0x3440b9811901e6))))) (q (q (q (q (w 0x1c403f82d30332 0x2d9c0e7804d0026 0x17408e8011037a 0x4e0298a4c8023) (w 0x1a3200acef70022 0x75c50e4023803a 0x148c554862311aa 0x14c4358671149a)) (q (w 0x12e0478234804b 0x3af2026c08d0aa5 0x187c011405d8aaa 0x12a011c053149a) (w 0xb9425488e3090e 0x54009801d0ce2 0x8c022805310d6 0x11455f87c6802b))) (q (q (w 0x14c43580150046 0x20dc47180250fd2 0x2362009c013003a 0x15fa00ac7e3003a) (w 0x385c33e4023803a 0x7433787de804b 0x1de41308ba48097 0x1861c2858915b6)) (q (w 0x19628485d70c15 0x23cc0dc804d0369 0x1945d2848d0e36 0x8a43e980610ade) (w 0x1f9434584e31552 0x1f7c3f1850f0fa2 0x12c28486230776 0x14c3ed8385003a)))) (q (q (q (w 0x1f7c68c87d9002a 0x26bc5ba404d803a 0x1f4c654815902f6 0x1f7c2718aa90452) (w 0x8c1dd80150fc6 0xc2400e85090c46 0x1f7c68c804d0096 0x9401d4015803a)) (q (w 0x7fa012c01d0106 0x1a24654817d02fe 0x1860118519009b 0x142401282430da6) (w 0x54288803b0106 0x746b38025803a 0x136327804c80cb 0x174c2d086310849))) (q (q (w 0xd64340867d03f6 0x19417e406b86b6 0x1de113818c80df 0x335c043804500f2) (w 0x2d6c38d88f30372 0x37ec13b806b0036 0x14240298623111e 0x144c464882d00ca)) (q (w 0x5403781090a1a 0x9443d801d115a 0x1ae00e8c86802b 0x1ac4328aa90029) (w 0x25ca00ac0250a12 0x944568dfb009a 0x1bc03280150c46 0x25ca035c509003a)))))) (q (q (q (q (q (w 0x142400a806b0486 0x5600e8025115a 0x188c41885bb1bf5 0x540de8b67073a) (w 0x562848065004a 0x963bc86b10089 0x3fa032c381077d 0x1c6c3b68bfb0d3a)) (q (w 0x250447982bd0582 0xe14084808f19ae 0x1be484804480d7 0xec7348e170f79) (w 0x742e6866f0106 0x89c03788b480f3 0xec00a842700f2 0x22b400e866f0106))) (q (q (w 0xea03cc01d0cde 0x40403080830996 0x19bc01d808300f2 0x344c0224061803a) (w 0x49c38f824b0f32 0x1afc213834d0422 0x7401d80830612 0xec0418023009a)) (q (w 0x4043574079803a 0x7401d808300f2 0xbfc572407980c2 0x22e19085030cd2) (w 0x19da04fc01d0869 0x10ec2a182a30fda 0x2962af869f0147 0x1aa05ac01d0315)))) (q (q (q (w 0x2424441883511ae 0xa244ef40b78212 0x2fac6ae80df024e 0x32600e868b18b6) (w 0x2d406480b70089 0x206430040c9802a 0x1af45ad81b9018a 0x29bc3bc87251226)) (q (w 0x31626081090de6 0x32600d80c900f1 0x335c04380770089 0x123438d88f30372) (w 0x2941c280b5119e 0x42403080c910f6 0x1f9a03bc01b00f2 0x5ac1ad83590396))) (q (q (w 0x1de453780c50506 0x22a062cd2f090e 0x1840a2809f00ee 0x10d404540778046) (w 0x8c03b804d003a 0x2b4088404d80c2 0x218c00e88651026 0x72c69740778ce6)) (q (w 0x54734886d013f 0x21944ba885b070a 0x1e433980770036 0x1840048a4d0a06) (w 0x355a064c04d003a 0x12940ab83750ba6 0x4f41818d370a8a 0x1dc00e80c90c46))))) (q (q (q (q (w 0x3260308079009a 0xf1c436821d00dd 0x34dc29482a31662 0x1a2c33d86810b42) (w 0x17544328015003a 0x346339810900df 0xe1403580c510d9 0x205400a885b016a)) (q (w 0x9dc295886510ce 0x1dc00d80d11802 0x18400e89750212 0x13403c86730192) (w 0x6e412b81d480d7 0x114489815904ba 0x121c484877914de 0x1ac05a886d1a5e))) (q (q (w 0x219406480d11802 0x18400a8673009a 0x1322026c0790212 0x18600e868b0baa) (w 0x1842af80a30071 0x2d9c02640398d16 0x175c267896e809b 0x18603e860b1d76)) (q (w 0x13400e80530525 0x4c2fb883880d7 0x1e7400485c71602 0x94644407780a6) (w 0x1a2c0ad87f711ca 0x14c00e803b002a 0x14c0374025809a 0x30042dd802480df)))) (q (q (q (w 0x54339807700de 0x14c00e8df90076 0x8c035801b009a 0x14c00e803b12e6) (w 0x4c4664025809a 0xfd458e839c8027 0x9601281bd009a 0x13617e804b8096)) (q (w 0x7421a80b50115 0x327c3ec406b8096 0xdf41c282bb008a 0x272c2468a071656) (w 0x34bc3bc87730e4a 0x1fbc03587eb090e 0x10d404580a50fd2 0x1f8c00a801d0d16))) (q (q (w 0x13402583ad0fb6 0x743ef8d19004a 0x14c68c4015804a 0x7401287df002a) (w 0x74113823a802b 0x74149801500e6 0x12e47f88ba804b 0xaaa026c0210e81)) (q (w 0x32b2035c1dd03b6 0x32b2037c00f0c6e 0x1a2c037400f801e 0xbfc1a5406f803a) (w 0x1e9203bc025044e 0x19cc41c4079804a 0x1b84168408b8b8e 0x19cc094886c8147))))))) (q (q (q (q (q (q (w 0x79c03a847108fa 0x14c429e8543095e 0x8c405785ad0a6a 0x17d400d80a30576) (w 0x1424263867b0116 0x24311850300f2 0x1cc345820900ee 0x73c00a801d0106)) (q (w 0x1d60118025092e 0x1eca037cd7d00dd 0x5403982cf004a 0x21ac37f886c80f3) (w 0x19cc045c85b0fee 0xe45f580790036 0x1cc03a806f059e 0x73c00a801d0106))) (q (q (w 0x8c203ac023004a 0x87416a809b055a 0x9400e868b0406 0x25ca04dc01500e6) (w 0x74041807300ee 0x1de00a809b00ea 0x37ec1678beb12e5 0x1cc04d807500ee)) (q (w 0x1d600e8083002a 0x1fd40d785450f45 0x131c25981d100fe 0x3e401186230a4e) (w 0x1de012801500ea 0x164c60280670aa1 0x17a4259830b03ce 0x2a5c63583350276)))) (q (q (q (w 0x540398025003a 0x131c50740678046 0x542aa85730b12 0x27ec0798e4a8147) (w 0x121c05181ab034e 0x293443680db0bee 0x1cc00e868b0ce6 0x8c03e801503a2)) (q (w 0x1224167876500f2 0x1cc01c801d0106 0x94033801b002a 0x8c03b806f00ea) (w 0x1dc037806712e6 0x26c03a801d0106 0x8c0a680148073 0xde41b88bae80cf))) (q (q (w 0x540398025003a 0x1584654406f8046 0x3b4416780931bb6 0x94345825d0d56) (w 0x1d6011801500e6 0x943118aa91801 0x163c6a5801a80ef 0x102019c0250066)) (q (w 0xcc020cc01099a 0x6e404383cf0496 0x1db40ac89130f9a 0x121c6978a6f0ef2) (w 0x142426383fd10da 0x19cc526807500ee 0x8c00a80730d16 0x1bc00e80670076))))) (q (q (q (q (w 0x139c56040338072 0x33c00d407989c6 0x94281867b0b8e 0x1dcc04389cb0082) (w 0x21b42438d2f00f2 0x1dc28484c707fa 0xcc089886b00ea 0x8c00a80730d16)) (q (w 0x1bc00e80670076 0x19c01d89730072 0x26200dc01d0072 0x19c01d80238ce6) (w 0x6e01c801b003a 0x6c00a815d00e5 0x21ec5e28880802b 0x25741b584d48037))) (q (q (w 0x760e988fb0d9a 0x9608985750105 0xce62d81951a7d 0xe624382370c51) (w 0xe453686090dbd 0x1c6c246838106fe 0x1b4447985591396 0xcdc47d8b7514de)) (q (w 0x1612020c48702de 0x1622033c3370006 0x3fa037c47f0ace 0xd6434e80738bfe) (w 0x2ff44cc407580de 0x1de1ad8359042e 0x252c037836f01fd 0x1b9403b8b5b0e46)))) (q (q (q (w 0x4141e684bb0706 0x18c2c14077870a 0xe2031c01519c6 0x1d3c5a340398f36) (w 0xb1402a8059085a 0x121c40c887d011e 0x1c6c032803880ab 0x129413981c68073)) (q (w 0x19600a855f0b4a 0x5e42a680bd081d 0x13ec1a74093802a 0x1db403a8b5a8137) (w 0x1b44f740a38e36 0x167453940a59a7e 0x40453040af8b36 0x57c2b58c5b0482))) (q (q (w 0x31630f8044816b 0x160430484250389 0x6d2064c4e30a16 0x19644f740d1860a) (w 0x11430f82271a7e 0x12a411a8087011e 0xb1402c40df802a 0x77a070c045011e)) (q (w 0xd144e940e5802a 0x57c0728045011e 0x155412040e99006 0x202c6428139172a) (w 0x121c41a88d70042 0x3ce00a808f046a 0x6e207ac0151a41 0x163c29840f9821e)))))) (q (q (q (q (q (w 0x263c2fd865b0bc6 0x22f434b40fb849e 0xef2084c16f0b7e 0x414021410f8342) (w 0x108c75e81e68087 0x540ec411d802a 0x49e32281e48247 0x37c209ccb090d99)) (q (w 0x268c3b685371632 0x542ad86cd11e6 0x4f612081b68277 0x4fe53f86050471) (w 0x10fa0a1c015106d 0x1ac02c414593c2 0xbd4076414b92ee 0x123c0698a6d0936))) (q (q (w 0x15641c8844d06de 0x2240468193025e 0x1628b80050a2a 0xe1400e8f0d0961) (w 0x274424388eb1106 0x74757848c81db 0x22ec46988cf070a 0xaec5f5412f90f6)) (q (w 0xb241e0414d8c52 0x104c11f8b5f02a3 0x12341c98819029a 0x5362e3814c82a7) (w 0xfc4019808709e9 0x5343b489ad0ad2 0x1f0c5fa80e102a6 0x1dcc3b787251396)))) (q (q (q (w 0x220c2ad85890ef2 0x21f440c8879110e 0x81c00e8f0c81c3 0x55646188eb02a7) (w 0x1fba0adc1d314dd 0x56c28480050162 0x137400e88df107a 0x20f401c400582de)) (q (w 0xb1466f8a8b11e6 0x6e2002c005008a 0x5ac2a983cd011a 0xe47288c5a8073) (w 0x20a405887e10bfe 0x15ba01cc509117a 0x9c7528acf0816 0x1bc01c8045058a))) (q (q (w 0x26744a589050b12 0x123438d872311e6 0x20a445e88c7070a 0x160708155000a) (w 0x1401cc66f0105 0x349a002c12f01da 0x19c442d40e18ce2 0x556338887081db)) (q (w 0x1db42808957167d 0x20c2c481010186 0x2b42ad82b30ce2 0x4220afc01502de) (w 0x19c4431416186a6 0x384076815502be 0x160a180050266 0x74022808f04f9))))) (q (q (q (q (w 0x2a424380e191d6 0x171c3b440ed93a2 0x32c2af80d7008a 0xe4c12d888114da) (w 0x12341708d7317ea 0x25dc48987cd0f86 0x1db43b7820f0e4a 0x162439786eb0ef2)) (q (w 0x156c08886dd0dbe 0x21f440c88871106 0x145c1c840cb866e 0x29bc5ba87ef11be) (w 0x5bc080811f0566 0x19c0a988e681af 0xcdc33a80d70aea 0x3c4545406789ba))) (q (q (w 0x56c786401d803a 0x10404184e300f2 0x7446f883d00ce 0x7606580e102de) (w 0x10242098b0d00ad 0x6d2020c73508b6 0x138c04684470b7e 0x10436e84e10a1e)) (q (w 0x24142c4806f0ac6 0x23cc4ce89cb1296 0x1c6c39087230e4a 0x231c4618385091a) (w 0x7443c8829117a 0x1419b812f01da 0x1d7c532401d8286 0x24ac47d8473067a)))) (q (q (q (w 0x5bc24388eb060a 0x10669389d10152 0x4b202bc35502a1 0x123c3c381fb196e) (w 0x19e0b48bf50a72 0x2dd2065c08d01f1 0x32c033801b004a 0x272c3e182e100ae)) (q (w 0x1dbc392891312ae 0x16243bc876d0ee6 0x221c441885b0ab6 0x21aa00dc87d1032) (w 0x156c1b080830aea 0x21c44368385015a 0xcf4159405782de 0x9ac4b1406785e6))) (q (q (w 0x3040ab84ad08c2 0x187c2af85ef0bd6 0x9a459b84748183 0x11400580c1068e) (w 0x1b44284810b0e96 0x19c0b788fb14de 0xfc403d40c1802a 0x148c28085050926)) (q (w 0x9408388e70fde 0x5403380c10202 0x19c47580671026 0x6e020801b00ae) (w 0x15e2c489431e05 0x122c046802d0f3d 0x180c0848409082a 0x2d6c70683530676)))))))) (q (q (q (q (q (q (q (w 0x154c226402d870a 0x23cc4e580cb0916 0x2414016871b0e42 0x2d6c0658160805b) (w 0xb43bc87251226 0x15c2b3856301a2 0x17dc3dd82c9058e 0x22f441485751182)) (q (w 0x137443c83851186 0xabc2d98678805b 0x20ac32d824b0122 0x12b415d810f1276) (w 0x1eec022833d0682 0x24d45b885010a0a 0x110c46085230bee 0x218c0168101004a))) (q (q (w 0x5443c83851186 0x10400d88c715fa 0x1600e8143000a 0x12c469830d10c9) (w 0x74002887b1176 0x6e00a8abc800b 0x26743bc8913096d 0x37aa00ec0150eda)) (q (w 0x1a32016c045002a 0x2b44384041802a 0x20428f8bae80af 0x153c3808bae80cf) (w 0x1ada03dc01500ce 0x5455340818456 0x16f407e87bc815b 0x30630b85cd0ad2)))) (q (q (q (w 0x2b430b856904b2 0x1e9477a82d68197 0x8d42ca8ab681a3 0x184423e88db081a) (w 0x35e00a85cd0c2e 0x5142ca847d0469 0x236c52c8015156e 0x1d4c77a8115194e)) (q (w 0x11404780d101ae 0x2b406587a501ea 0x32e00a86170b9a 0x89c2d880e71035) (w 0x2e844f840d18956 0x24142c4842d0a12 0x1643a7877908ee 0x48c0688045058a))) (q (q (w 0x54441881910fa 0x34fc090812681a3 0x1142d88c5b0066 0x221c0688087011e) (w 0x34600280cb0152 0xcb40a683f10e85 0x1643d340d78ed2 0x11402cc2c51656)) (q (w 0x35e40c887d01ae 0x1a40f185550a95 0x2944f785c70136 0x89c3b4832d1a7e) (w 0x21c04780450c3e 0x22042b4888701ae 0x32c054888301a2 0x34601c8015000a))))) (q (q (q (q (w 0x325206bc57501bd 0x1543348045066a 0x15630d855f10ae 0x3d4022808f00b1) (w 0x35c02a8881110e 0x32c44180a901a2 0x156002887d1032 0x6e01c801b0181)) (q (w 0x321402cc13d1015 0x155425980e28183 0x321470781488197 0x293c0ac803c81a3) (w 0x32c068809300c6 0x26941c285d30bba 0x23c0198044807b 0xf62d6803d010e))) (q (q (w 0x11044f98afb0a9d 0x8401e8b431ac2 0xa0201ec0150c36 0x15542598ce9019a) (w 0x237c0a587a680c7 0x23c1628acf0c52 0x33607a80448197 0x171c01e84870196)) (q (w 0x1d040488032807b 0x106a048c5b10ed2 0x333433f88f30cb6 0x12cc28f8b970202) (w 0x35e00a85dd0aaa 0x23c3f580d10382 0x1d0404880450562 0x120c01088d711d6)))) (q (q (q (w 0x37e04085dd090e 0x704018840501ad 0xac404787eb01a2 0x1d042208091008a) (w 0x177401088d711d6 0x8d2048c0150102 0x26b4019809b010e 0xce00a82270ed2)) (q (w 0x10e425e873f088d 0x24142c48409089e 0x1de40288ea508ee 0x12ac0a58d610e9e) (w 0xb1406581230b36 0x2440198045011e 0x14ac01e808101be 0x186c2ee801b00aa))) (q (q (w 0x21c0524033800a 0x5e425989410a96 0x3444080880b0576 0x1d041a78385016a) (w 0x8441a88d7134a 0x54113861f0ba6 0x1d3c36a8500807b 0x121c27a84790a12)) (q (w 0x2947674091802a 0x18c04880871a7e 0xcb41f8809b007a 0x15a430f82270b62) (w 0x30201ec0150ba6 0x235c41a85550966 0x321470780588137 0x2a4a02cc8d7106a)))))) (q (q (q (q (q (w 0x1da060c04d149e 0x24c06040778206 0x23c2e9809b00b2 0x6c019803d008a) (w 0x32a068c00500aa 0xf402280d1090e 0x6c02a80050b8e 0x23cc051403d8066)) (q (w 0x1dc16082bd199a 0x1fac1c2805113da 0x235c3d088eb0182 0x1de0478337106a) (w 0x14242de8a3d0b81 0x1de47528d2f07e2 0x32c2cd814b0e9e 0x23c03b8487058a))) (q (q (w 0x15a43b480450562 0x1540028033007a 0x306200dc0390036 0xce00a86630e02) (w 0x235c47580b50089 0x18c40580f3106a 0x16e201ec4a9075e 0x1de1f283e70a3e)) (q (w 0x11430f82270149 0x1340918087011e 0x50c01e86a91d7a 0x1dc2ba84a916b2) (w 0x18c04d403d802a 0x540bc80bc80c7 0x2ec02480950137 0x2dc3f581d1017e)))) (q (q (q (w 0x138423e84830192 0xaf403f82830ef2 0xe144f682bb0582 0x235c47587a100b2) (w 0x112c022808f106a 0x52c3bc84e08093 0x121c16280cb0b36 0x1d4c0ab804900b3)) (q (w 0x3d4022808f00c6 0x50c0568083066e 0x1402a801b007a 0x138c4a04049802a) (w 0xe1468882bb131a 0x33a2031c8eb009a 0x18e03184871342 0x27bc0bc8d651ab9))) (q (q (w 0x15ec0318087014a 0x89c30f80830aaa 0x164c6ae4063802a 0xfc41ff8063148a) (w 0xf9c1f28769135a 0x161a031c0150ba6 0x1de4270806f0192 0x27b416082bd0506)) (q (w 0x235c47587a1070a 0x381a03fc08f106a 0x23c03f848700f2 0x10444af8ade80f3) (w 0x1e4c38d818f077a 0xaf410782831626 0x15944f6877f0582 0x23ac3d0856f070a))))) (q (q (q (q (w 0x23c41a88d711c6 0x16400a80790aaa 0x10140318045011e 0xcdc05681430092) (w 0x15400d803d0106 0x1df41b2401b800a 0x1534176865b02b2 0xf600a84230a6a)) (q (w 0x154c13c860908d5 0x22404681670366 0x257418b83648093 0x23dc30486cd14da) (w 0x15a202aca6f036a 0x542e68769157a 0xb34316885280b3 0x11044f98597027e))) (q (q (w 0x204019882f00d2 0x19c2e6861700f6 0x27b415d82488067 0x23c01988cd04a2) (w 0x234c1c28059008a 0xce00d887b000a 0x2c343128a6d0c65 0x1a142e3865d0cbe)) (q (w 0x23342b48f1f0ed2 0x1f0c464882d015a 0x123439089cb0e3a 0x233c43d88d3070a) (w 0x233202cc01b0066 0x4040ac88030166 0x33340db8b95125a 0x164022808f058a)))) (q (q (q (w 0x123438d88f31206 0xcc46788d3070a 0x5400d887b000a 0x12cc3a940338072) (w 0xaec08a85cf0bc2 0x3a4047825113da 0x3944698045070a 0x16600a80ad119a)) (q (w 0x134428d831d1c41 0x18e26184850902 0x89c3b28d11105d 0x2cac02240678c3e) (w 0x18c50382bb00ce 0x155432d8607095e 0x1f0c4e58a030d0a 0x1c6c38e87210e1a))) (q (q (w 0x234c78f8385091a 0x2b44668059119e 0x54464887b0a56 0x6e002801b0066) (w 0x6c33880c3175d 0x5455385688067 0x104c2b1800680b3 0x16c4cc85fd19d2)) (q (w 0x32c1628a9f003a 0x1e1c284dd011e 0x13c25984910109 0x37408c854d146a) (w 0x12ac0918501010e 0x13e00a86451ac2 0x24c2a684ab102d 0x13c09484b301b6))))))) (q (q (q (q (q (q (w 0x1645a08cfd1d46 0x349c00380450c3e 0x2054061887110da 0x6c019800510b6) (w 0x1e01c8671002a 0x3745ba85550635 0x16e451a815912aa 0x4042d5867f0b42)) (q (w 0x14ac01a84290bf2 0xce00a84530952 0x13e51a81071a69 0x142429183ef0fb2) (w 0x2e425480a90066 0xce406a4033802a 0x15541d7865b13b6 0x7a42d58ebd0cfe))) (q (q (w 0xd421485f90202 0xe14010855f0952 0x2312010c01511d6 0xfbc3f58a3502b2) (w 0x23ac1c280210a46 0x7a2010c0150952 0x56406e8b7500ba 0x19fc2d085b9146a)) (q (w 0xd42fc81010b56 0x16600a855f0952 0x148c1f7804f0fdd 0x12a400580590a12) (w 0x10a402c400b802a 0x1c941978a6e809f 0x34bc51a877902b2 0x2c027850907de)))) (q (q (q (w 0x84243810b008a 0x3ba2005c0150952 0x1f2c19c8a350d4a 0x1684342810f0b72) (w 0x17e42d5867f0cb6 0x8600a83850952 0x114c0a1800b0065 0x1c00d80050172)) (q (w 0x1540a78df88017 0x29140ac80db08ba 0x2054433854d0a92 0x19fa02cc0150576) (w 0x1542718b910b8e 0x16424985950092 0x1eec2aa85630ace 0x293404585f71a92))) (q (q (w 0xe1440a88670abe 0x26a442d886d10e2 0x1dba02ccd270106 0x284674865b15da) (w 0x9cc2a6405d8aaa 0x362031c0150cae 0x358426c81570876 0x19402e8063095e)) (q (w 0x21c41c2886d0c8a 0x17667e861f10b6 0x15bc2e384051569 0x43427183b51722) (w 0xf4249804900aa 0x1eec2aa85630ace 0x17452685f71a92 0x21c41c2881510ce))))) (q (q (q (q (w 0x224046885b10da 0x26a404780450c3e 0x27a01ecd270106 0x157c02c8a4d0a12) (w 0x21b44388385007a 0x20c0a1867310b6 0x1c00d80050016 0x12f42048a9a8017)) (q (w 0x10c407d858b0b12 0x12b41878df3197e 0x11e423b83f109fe 0x2744025403d802a) (w 0x84c01e83691542 0x9444f58c7d067e 0x1d2c3b683630026 0x25743c687c30dee))) (q (q (w 0x23c36686d111e6 0x14c6908045199a 0x2a9c00a862305ca 0xe24084403d802a) (w 0xd8c1b4832318fa 0x76c19f82150426 0x1b4474c895d0e96 0x333404782510d9a)) (q (w 0x37c44e8404985ca 0x184c517404b8b16 0x15647d886f1d02 0x162c697804b01ed) (w 0x192c02a88f30eda 0x4c02480450c3e 0xf4284857505ca 0x1d3401f8416807b)))) (q (q (q (w 0x23c4f586f912fe 0x40428283f112c2 0x34ba024c0150026 0x5bc2ad8cf312b2) (w 0x110c3f187ef0fd6 0x14c02485090a46 0x9408383430026 0x220a01ec2e5007a)) (q (w 0xb7416b80a9179e 0x1263118aa9192a 0x1de44898ccd12c1 0x4c02485091be2) (w 0x21ec44388790ab6 0x12e00a8aa7002a 0x4c3ec85230091 0x156c0258025020e))) (q (q (w 0xf443d8879110e 0xf43398082807b 0x349c2848144807b 0x21c42368df108fa) (w 0x23cc3b6886310ca 0x14c42d886311f6 0x34c0ae87d68093 0x21c4001813b008a)) (q (w 0x13742ba86df10d6 0x205442d820d10c6 0x15c041400380a6 0x216c43188650006) (w 0xf4024810100a6 0x21b201ec6710007 0x21c45d7855b0732 0x218c28084930186)))))) (q (q (q (q (q (w 0x12600a80530186 0x14c23e84d71a4d 0x124080846d0097 0x2194106866f0106) (w 0xe0298003007a 0x1404282849f0055 0x2443f5402b802a 0x148c1f8828f0fc6)) (q (w 0x86401a85070b92 0x41c04184a900ee 0x14c08080250226 0xc6908045011e) (w 0x33e201ac0150ce2 0xf643d88d31426 0xcc3d084f913d5 0x564147803d0246))) (q (q (w 0x157c51a85c90026 0x114c03b82190b1e 0x25743c686f70952 0x19cc36686d10106) (w 0x14c04780350372 0x19c40018d21008a 0x2c440db4033802a 0x1d3c2c489130aaa)) (q (w 0x1140478ea5003a 0x12ac40b843d01ea 0xac282850107e2 0x54025805316e2) (w 0xc0808039006b 0xcc02988650186 0xfe400c8124807b 0x180c25587370256)))) (q (q (q (w 0x102422783ab08b6 0x12f4752847707e2 0x1b442c4858b0e96 0x1140478ccd003a) (w 0xc26e803501ea 0x219402580c310ce 0xe401e803300a6 0x11404789a8806b)) (q (w 0x2e4041804b1a42 0xc0198865006a 0x2b0a001c01500a6 0x14c01140338b42) (w 0xc011c011043e 0x44339821e8007 0xe2a01cc099006b 0x17e201ec0150956))) (q (q (w 0x5428240498b6a 0x15600a854e8097 0x2dc202bc0151469 0x545d04059802a) (w 0x18e00a8ac480bb 0x33da032c01519a9 0x547624067802a 0x1e600a8d9680d3)) (q (w 0x1cf203dc01506b9 0x543dc407f802a 0x21600a82348103 0xc2043c015172d) (w 0x540b24031802a 0x2261128044802b 0x112045c2270089 0xa7c43b408d85aa))))) (q (q (q (q (w 0x20614f80808123 0x11204acd5d0089 0xa7c158409f81ce 0x11638180448143) (w 0x3a051c011043d 0x2a8c679400f9afa 0x21cc003887a814b 0xc78340a98006)) (q (w 0x28e33780a28167 0xc439800b10f5 0x22340228974816b 0x223c44d80a70566) (w 0x19c40228654816f 0xc05b8005066e 0x19c405a8025066e 0x25d4229888c808b))) (q (q (w 0x223c44d80a70566 0x42c46740b78006 0x11405b800b0177 0xcdc0018025016a) (w 0x9601a86710abe 0xa8c0ab84190289 0x176c2ec81470b42 0x157c01285cd0012)) (q (w 0xf2004c3370ce2 0xe4c14340258a46 0x2cc05a403d8bee 0x2ce001800a808b) (w 0x148c0ac83110fb5 0xebc02780150a12 0x13e001833708a6 0x2234098855b0149)))) (q (q (q (w 0x25d405382f9009e 0x2444a8671066e 0x13e001888f1136 0xcdc027801112e9) (w 0x296059804f8006 0x1f8c02b815900bd 0x12a4010852307de 0x25cc01d800508a6)) (q (w 0xc0528f1f11a6 0x240228671066e 0x161728035009e 0x20ba004c31f0079) (w 0x1c4324017802e 0x1e002800310ba 0xc42e800b10c9 0xc04b400b800a))) (q (q (w 0xc003801b000e 0xd625481228043 0x20c44d8207111a 0x223c053808f1352) (w 0xb40018873112e 0xc005801b0042 0x4c43ff888c8043 0xe1c09c402d8006)) (q (w 0xf3434e81b90cbe 0x17fc00e806e807b 0x16c5c840458a12 0x14401e8044809f) (w 0x2c402e80170fb6 0xafc02785090cc6 0x226c2fb891f0586 0x23c4d483f7005a))))))))) (q (q (q (q (q (q (q (w 0x223c44a80a701d6 0xc40e8891112e 0x6c01080a9000e 0xd3a003c003000e) (w 0x6c07540178112 0x20a01ec00b0006 0x23c4d4802d006a 0x225c4478895014e)) (q (w 0x2c01080030036 0x5a003c03d000e 0x27c6ad400b8236 0x23408b81e7001e) (w 0x2540058cad098a 0x31404584510b0a 0x2640018b670022 0x1a005c005000e))) (q (q (w 0x174c33f400f8146 0xdb43fe81410966 0x5641be83851cda 0x1e4c35283690646) (w 0x18f42c7857119f2 0x3bdc1288b67039e 0x5e17680031e0e 0x27fc3e6879b1775)) (q (w 0x170404d85c71e12 0x31ac019840302ae 0x45c0f38071002e 0x3c1c008834f0696) (w 0x3bdc2fb8a970016 0x73c007863d015a 0x1404c8b67080e 0x2cd2008c0070006)))) (q (q (q (w 0x149c2aa867f0cb6 0x5e401880550ba6 0x3c2421686c705a6 0x388c4ff85e50b1e) (w 0x38dc37a878d0f86 0x9442fb80110422 0x3c1c54b80ad1dee 0x73c007863d0016)) (q (w 0x1404c8b67080e 0xe0a180070006 0xa002c06f00e5 0xe8c001400786be) (w 0x3e2b080028017 0xa008c17f0005 0xe84001401782f6 0x861b980028037))) (q (q (w 0xa016c00702e1 0xe9400140318612 0xf603180028067 0xa022c6390005) (w 0x29f4001405580ce 0x16e329800280af 0xa02fc3190005 0x1e4001406380d2)) (q (w 0x1a63ba800280cf 0xa038c62b0005 0x18bc001407380fe 0x1fe040800280f3) (w 0xa003c0070221 0x109c00140818d86 0xbe01780028107 0xa044c6af0005))))) (q (q (q (q (w 0x332c001408b89ca 0xde01b8002811b 0x19a001c00d0005 0x15da006c42d0aaa) (w 0x25603c800b0066 0x2e019800b0c6d 0xec409800715f9 0x184c2dd8842800f)) (q (w 0x1e1c65b81fa8067 0x26617b82aa812f 0x10b42aa80670fed 0x1d3c5a38ce90ad6) (w 0x1554031409b8ef2 0xac00e88170b12 0x19bc01d84ab00b2 0x26c4898ccd0202))) (q (q (w 0x3340618d270246 0x115a015c86510da 0x21946938059803a 0xac431866f0076) (w 0xae43880c310da 0x2b401585690121 0xae33880cd011e 0x20a031c2210105)) (q (w 0x26e6978509147a 0x22bc04d814b0ef1 0xb14047866f115a 0x1e4036881e8137) (w 0x3a7c446808100ce 0x7467484570aaa 0x17dc027850900ba 0x207444a888f014e)))) (q (q (q (w 0x137404780531136 0x252c485807a80bb 0x1bec37c81010b8e 0x20c10882a9137e) (w 0x19e162808f090e 0xb144cc800912d9 0x2410880828013 0x2334469814b0f4e)) (q (w 0xb14033882d1192 0x26047806300ba 0x241fb809b0081 0x2b4066802b00a6) (w 0x2842d980828013 0x17fc28487eb0096 0x17646788d701fe 0x1340d68a971dd5))) (q (q (w 0x24c04a807d093e 0x1a1c2aa8e0f00aa 0x1a7418a865f136e 0x4040ac808700ba) (w 0x1c6c47981b9036e 0x18c41a88d7077a 0x14c44b82c1057a 0x1de403787cb019a)) (q (w 0x1faa026c8eb119e 0x3fc2ff805d023e 0x156467806f11ae 0x13432f8a891185) (w 0x1f2c02a8a270d3a 0x23ac41a88d70ef2 0x225c16082bd119e 0x11a026c0cd00a6)))))) (q (q (q (q (q (w 0x1e4016824b0002 0x14e2000c3370a56 0x4461803f0052 0x1b04371876d133a) (w 0x31c5fe8bf700aa 0x6e40db838f144e 0x244c52383bd1daa 0x235c026872512ee)) (q (w 0x18c46788eb106a 0x33402988970582 0x47c2d9804a8003 0x6e2014c5230142) (w 0x2ff43bc89130086 0xa43f5835900ea 0x17c115874100a2 0xaf416080010106))) (q (q (w 0x23ac41a88d7019a 0x64678053112e 0xd6c04180290fd5 0x1c6c1df83c1144e) (w 0x52c3bc8055004e 0x20d446b80cd0002 0x2954029889711d6 0x3340158009011e)) (q (w 0x82000c143015a 0x2504396837d0496 0x1a52004c101005e 0x1415e82c100ea) (w 0xaaa013c71b0eda 0x1b9c1e6821704a6 0x85c04c4029820a 0xae1608bf70dc6)))) (q (q (q (w 0x1c94015835917e5 0xb0401480050ef2 0x6dc66680c7020a 0x240c047802711e6) (w 0x28c0004005804e 0xa62b5819e8003 0x222015c0910199 0x40668ccd0202)) (q (w 0x1f6c053809c805b 0x17e4446402f911e 0x162c65f83f10a12 0xfe00080cd1d4a) (w 0x2da46f886a91119 0x185c2e6828d0a12 0xfc23e80a7028a 0x223c000889b12ea))) (q (q (w 0x1d2c04780ad112a 0x254c479876d0da2 0x2d9c06687db10ba 0x349c05588628087) (w 0x21ac43888650172 0x400182c50216 0x7a023c0cd011e 0x52c43187790466)) (q (w 0x219c43888650172 0x416b82bb09be 0x11c31080cd011e 0x9540398850803f) (w 0x2b400f40478a42 0x1d200fc04316ce 0x1cb43b6835b049a 0x6e400288f3136a))))) (q (q (q (q (w 0x219c04787d710ca 0x204c5268673102a 0x2b400f803b1bf2 0x160218b67019a) (w 0xb14154821100b5 0x29a00fc001019a 0x223c44a803f0286 0x1d2c066808f015a)) (q (w 0xb4479876d0da2 0xa01fc00516ce 0x23c01f801f0286 0x1b4437b8001019a) (w 0xfe0028b67005a 0x3344458143005d 0x24044402f807e 0x1fac46788d7004e))) (q (q (w 0xbc00f806b006e 0xb436886f711e6 0x145b38001011e 0x2412002c143019a) (w 0x48a004cb2b0af2 0x155468d401f811e 0x4419842d0d52 0x25a013c0cd011e)) (q (w 0x4d409b8661047a 0x15b40778b351406 0xfe439b873908b6 0x142400c8027032e) (w 0x112c46488d31e3e 0x48c0328803105e 0x56400b80110432 0x11c03f80770952)))) (q (q (q (w 0x1aec36687c300a6 0x1bdc03589cb0d9e 0x13740098ccd0da2 0x23c02086170006) (w 0x400280ad019a 0x1e1c16185ca8033 0x33c24585650c4e 0x272c3e380af090e)) (q (w 0x3334479876d0da2 0x82013c5f7020e 0x200c022801b0066 0x1794222858f0496) (w 0x9c6f988bb1496 0xc00c83630bee 0x23c00080410c2e 0x1b443a586cd0f1a))) (q (q (w 0x4c08380cd199a 0x14c32a8005015a 0xd43f04013800a 0x13c284801d08ae) (w 0x23c3e8800109ba 0x14c32a8487019a 0x1fac2fb87e3000a 0x2b400987ef0fd2)) (q (w 0x218a009c0410c2e 0x13c05c850900b2 0x334243809d0076 0x17dc43288150002) (w 0x1f5c438886b10da 0x14c30b8013011e 0x1402080cd015a 0x381a002c0050046))))))) (q (q (q (q (w 0x199c04240139d3e 0x4c053808f0226 0x4e44b80cd0002 0x4e0098bbf12e9) (w 0x5c00083af0029 0x4e447801312ea 0x12a4001801f0199 0x33405d86550002)) (q (w 0x545df8654802b 0x381c00686ac802b 0x117c2bd400d811e 0xecc007811d007a) (w 0x143e284a9004a 0x4a007c0010dda 0x343fb4013802a 0x22006c0cd0052))) (q (q (w 0x21c400684e31a4e 0xec066886b10da 0x35f2004c0010172 0x1ecc0e8806105ce) (w 0x17343ce802b0c2e 0xe543fb80050002 0x2174004800d90e2 0x26056801310ca)) (q (w 0x29c047801d0b11 0x1c06680050a46 0x223c446889b0ab6 0x42c00140138012) (w 0x4c00380cd0002 0x416f40038012 0xe0048003000e 0x21c42ad85f71db1)))) (q (q (q (w 0x21ac431885d10da 0x217400680cd015a 0x240018865015a 0x92c00880688007) (w 0x46c1088e990be2 0x141a680830202 0x4066808f0062 0x102003c0cd00fe)) (q (w 0x35e408b866b0b6e 0xc4002834d0106 0x2b40018001000e 0x18c003c0390007) (w 0x2a5c005808a8013 0x73c002834d0106 0x400380310006 0x12400740038012))) (q (w 0x402b80410a46 0x10aa000c003000a 0x75c04683cb0ce6 0x401d80050006) (w 0x600180ad00a6 0x309c0468a1d00e1 0x1400181d700ae 0x2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h39 h59 h72 h79 h92 h95 h97 h103 h112 h115 h124 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3951,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z903 82),(R u115 Z1792 115),Z2776⟩,⟨⟨(R u72 Z289 72),Z4060,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u18 Z1088 18),(R u39 Z2014 39),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨Z512,Z1267,(R Z2219 u123 123),Z3560⟩,⟨(R Z665 u79 79),Z1502,Z2446,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3989,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u115 Z952 115),(R u98 Z1836 98),Z2859⟩,⟨⟨(R u72 Z388 72),(R Z4085 u112 112),(R u72 Z388 72),(R u72 Z388 72)⟩,Z1130,Z2093,Z3335⟩,⟨Z554,(R u18 Z1302 18),Z2258,Z3617⟩,⟨Z714,Z1529,(R u98 (R u82 Z2577 82) 98),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z1898,(R u59 Z2916 59)⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,Z1187,(R u34 Z2132 34),Z3447⟩,⟨Z595,(R u59 Z1357 59),Z2307,Z3663⟩,⟨(R u15 Z780 15),(R (R Z1631 u31 31) u64 64),(R (R u115 Z2644 115) u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4039,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,(R u98 Z1937 98),Z2984⟩,⟨⟨(R u65 Z447 65),(R Z4152 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u72 Z1224 72),(R u59 Z2178 59),Z3496⟩,⟨(R u15 Z622 15),Z1455,Z2339,Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1726 34),(R (R Z2721 u55 55) u61 61),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3956,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),(R u34 Z1801 34),Z2789⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4065,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u82 Z1103 82),Z2025,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u15 Z519 15),Z1274,Z2223,Z3579⟩,⟨(R Z670 u79 79),Z1509,(R (R Z2459 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u115 Z962 115),(R u98 Z1841 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u72 Z394 72),(R Z4101 u126 126),(R u72 Z394 72),(R u72 Z394 72)⟩,(R (R Z1154 u31 31) u55 55),Z2102,Z3343⟩,⟨(R Z564 u79 79),(R u82 Z1319 82),(R Z2271 u112 112),Z3632⟩,⟨Z720,Z1540,(R u115 Z2621 115),Z3835⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4023,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u82 Z1012 82),(R (R Z1904 u97 97) u103 103),(R Z2937 u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z4133 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,(R u98 Z2148 98),Z3458⟩,⟨Z604,(R (R Z1388 u92 92) u95 95),(R Z2323 u125 125),Z3682⟩,⟨(R u15 Z787 15),(R (R Z1656 u95 95) u128 128),Z2666,Z3878⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4043,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,(R u98 Z1944 98),(R u124 Z2995 124)⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,(R u72 Z1228 72),(R Z2192 u47 47),Z3517⟩,⟨(R u15 Z631 15),(R (R Z1473 u31 31) u61 61),Z2344,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2738,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3981,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R u34 Z1811 34),(R Z2804 u126 126)⟩,⟨⟨(R u72 Z329 72),Z4071,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u82 Z1113 82),(R (R Z2058 u103 103) u112 112),Z3318⟩,⟨(R u15 Z530 15),Z1285,Z2230,Z3594⟩,⟨Z694,Z1514,(R Z2511 u51 51),Z3808⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),(R u39 Z1855 39),(R Z2906 u128 128)⟩,⟨⟨(R u72 Z398 72),Z4117,(R u72 Z398 72),(R u72 Z398 72)⟩,(R Z1177 u95 95),(R Z2112 u97 97),Z3417⟩,⟨Z581,(R u82 Z1332 82),Z2294,Z3639⟩,⟨(R u15 Z726 15),(R Z1551 u126 126),(R u115 Z2627 115),Z3850⟩⟩,⟨⟨⟨Z194,Z4027,Z194,Z194⟩,Z1038,(R u34 Z1911 34),Z2958⟩,⟨⟨(R u1 Z426 1),(R Z4138 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,(R u98 Z2157 98),Z3464⟩,⟨(R Z614 u92 92),(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3697⟩,⟨(R u72 Z814 72),(R u34 (R u1 Z1668 1) 34),(R u115 Z2680 115),Z3920⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4049 u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,Z1071,Z1955,(R u63 (R u59 Z3031 59) 63)⟩,⟨(R Z484 u2 2),Z1247,Z2201,Z3525⟩,⟨Z643,Z1490,Z2362,Z3760⟩,⟨(R u18 Z891 18),Z1746,(R Z2750 u125 125),Z3941⟩⟩⟩,⟨⟨⟨⟨Z88,Z3985,Z88,Z88⟩,Z948,(R u98 Z1826 98),(R u127 Z2841 127)⟩,⟨⟨(R u72 Z382 72),Z4076,(R u72 Z382 72),(R u72 Z382 72)⟩,(R u82 Z1120 82),Z2076,Z3325⟩,⟨Z542,(R u18 Z1293 18),(R Z2247 u60 60),Z3613⟩,⟨Z703,Z1520,(R u34 (R u18 Z2551 18) 34),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z982 18),Z1877,(R Z2911 u128 128)⟩,⟨⟨(R u72 Z402 72),(R Z4123 u126 126),(R u72 Z402 72),(R u72 Z402 72)⟩,(R Z1181 u95 95),(R u34 Z2119 34),Z3427⟩,⟨Z590,(R u59 Z1345 59),(R (R Z2300 u47 47) u61 61),Z3649⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1620,(R u115 Z2636 115),Z3857⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4033 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u72 Z1216 72),(R u98 Z2163 98),Z3489⟩,⟨Z618,Z1406,Z2331,Z3725⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1716 34),(R u124 Z2691 124),Z3924⟩⟩,⟨⟨⟨Z282,Z4055,Z282,Z282⟩,(R u18 Z1077 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨Z497,Z1260,Z2209,Z3542⟩,⟨Z653,(R Z1498 u125 125),(R (R Z2379 u112 112) u126 126),Z3764⟩,⟨(R u18 Z898 18),(R Z1770 u51 51),Z2761,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3952 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z906 82),(R (R Z1794 u97 97) u103 103),Z2778⟩,⟨⟨Z293,Z4061,Z293,Z293⟩,(R u18 Z1089 18),(R u39 Z2016 39),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u15 Z513 15),Z1268,(R Z2220 u123 123),Z3561⟩,⟨(R Z666 u79 79),Z1503,Z2450,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3991,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z953 115),(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u72 Z389 72),Z4093,(R u72 Z389 72),(R u72 Z389 72)⟩,Z1135,Z2094,Z3337⟩,⟨Z558,(R u18 Z1303 18),(R u124 Z2259 124),Z3618⟩,⟨Z717,Z1532,(R u98 (R u82 Z2583 82) 98),Z3830⟩⟩,⟨⟨⟨Z149,Z4018,Z149,Z149⟩,(R u82 Z1000 82),(R (R Z1899 u97 97) u103 103),Z2921⟩,⟨⟨(R u1 Z408 1),Z4129,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1189,(R u34 Z2134 34),Z3451⟩,⟨Z596,(R u59 Z1361 59),Z2313,Z3665⟩,⟨(R u15 Z781 15),(R (R Z1653 u92 92) u95 95),(R (R u115 Z2645 115) u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4040,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,(R u98 Z1938 98),(R Z2989 u60 60)⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u72 Z1225 72),(R u59 Z2180 59),Z3498⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),Z2341,Z3738⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),(R u34 Z1802 34),Z2795⟩,⟨⟨(R u15 Z317 15),Z4068,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u82 Z1107 82),Z2028,(R u127 Z3260 127)⟩,⟨(R u15 Z524 15),Z1277,Z2224,Z3582⟩,⟨Z671,Z1510,(R (R Z2460 u47 47) u64 64),Z3801⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u115 Z963 115),Z1850,Z2897⟩,⟨⟨(R u72 Z395 72),Z4114,(R u72 Z395 72),(R u72 Z395 72)⟩,(R (R Z1155 u31 31) u55 55),Z2103,Z3351⟩,⟨Z565,(R u82 Z1322 82),Z2276,Z3633⟩,⟨Z721,(R Z1548 u126 126),(R u115 Z2623 115),Z3847⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4024,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1023,Z1905,Z2946⟩,⟨⟨(R u1 Z421 1),(R Z4134 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1205 u8 8),(R u98 Z2151 98),Z3460⟩,⟨Z606,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2324,Z3684⟩,⟨Z790,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2671 u51 51) u60 60),Z3879⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,(R u98 Z1948 98),(R u124 Z3007 124)⟩,⟨⟨Z459,(R Z4164 u126 126),Z459,Z459⟩,Z1230,Z2197,Z3519⟩,⟨(R u15 Z632 15),Z1478,Z2345,Z3756⟩,⟨(R u18 Z886 18),(R u98 Z1739 98),Z2739,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3982,(R u65 Z29 65),(R u65 Z29 65)⟩,Z922,(R u34 Z1813 34),(R Z2805 u126 126)⟩,⟨⟨(R u72 Z332 72),Z4072,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u82 Z1114 82),Z2064,Z3319⟩,⟨(R u15 Z531 15),Z1286,Z2232,Z3595⟩,⟨Z695,Z1515,(R Z2512 u51 51),Z3809⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),(R u39 Z1866 39),(R Z2907 u128 128)⟩,⟨⟨(R u72 Z399 72),Z4119,(R u72 Z399 72),(R u72 Z399 72)⟩,Z1178,(R Z2114 u97 97),Z3420⟩,⟨Z586,(R u82 Z1334 82),(R (R Z2297 u47 47) u61 61),Z3641⟩,⟨(R u15 Z735 15),(R Z1552 u126 126),(R u115 Z2630 115),Z3852⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4029,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1039,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z429,(R (R Z4140 u112 112) u126 126),Z429,Z429⟩,Z1213,(R u98 Z2158 98),Z3465⟩,⟨(R Z615 u92 92),Z1395,(R Z2328 u125 125),Z3703⟩,⟨Z815,(R u34 (R u1 Z1669 1) 34),(R u124 (R u115 Z2681 115) 124),Z3921⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4050,(R u72 Z276 72),(R u72 Z276 72)⟩,Z1072,(R u39 Z1962 39),(R u63 (R u59 Z3037 59) 63)⟩,⟨Z486,Z1248,Z2203,Z3536⟩,⟨Z650,(R (R Z1495 u95 95) u125 125),Z2364,Z3761⟩,⟨(R u18 Z893 18),(R u39 Z1751 39),(R Z2752 u125 125),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3986,(R u1 Z89 1),(R u1 Z89 1)⟩,Z949,(R u98 Z1827 98),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨(R u72 Z384 72),(R Z4078 u126 126),(R u72 Z384 72),(R u72 Z384 72)⟩,(R u82 Z1121 82),Z2083,Z3327⟩,⟨Z546,(R u18 Z1296 18),(R u124 Z2252 124),Z3614⟩,⟨Z707,Z1525,(R u34 (R u18 Z2557 18) 34),Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z983 18),Z1886,Z2912⟩,⟨⟨(R u72 Z403 72),(R Z4124 u112 112),(R u72 Z403 72),(R u72 Z403 72)⟩,Z1182,(R u34 Z2125 34),Z3434⟩,⟨Z591,(R u59 Z1350 59),(R (R Z2302 u47 47) u61 61),Z3651⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u115 Z2639 115),Z3861⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1048,(R u34 Z1924 34),Z2965⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u72 Z1218 72),Z2166,Z3491⟩,⟨(R u15 Z619 15),Z1411,Z2332,Z3726⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),(R u124 Z2693 124),Z3925⟩⟩,⟨⟨⟨Z283,(R Z4056 u112 112),Z283,Z283⟩,(R u18 Z1081 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨Z498,Z1262,Z2211,Z3543⟩,⟨Z654,(R (R Z1499 u95 95) u125 125),(R (R Z2381 u112 112) u126 126),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 Z1780 115),Z2762,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3953,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z907 82),Z1799,Z2782⟩,⟨⟨(R Z298 u66 66),Z4062,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),(R u39 Z2017 39),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u15 Z517 15),Z1271,(R Z2221 u123 123),Z3572⟩,⟨(R Z667 u79 79),Z1504,(R (R Z2456 u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3995,(R u1 Z101 1),(R u1 Z101 1)⟩,Z960,(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u72 Z392 72),Z4095,(R u72 Z392 72),(R u72 Z392 72)⟩,(R (R Z1151 u31 31) u55 55),Z2096,Z3339⟩,⟨(R Z559 u79 79),(R u18 Z1305 18),(R u124 Z2265 124),Z3619⟩,⟨Z718,Z1534,(R u98 (R u82 Z2586 82) 98),Z3831⟩⟩,⟨⟨⟨Z150,Z4019,Z150,Z150⟩,(R u82 Z1008 82),(R (R Z1900 u97 97) u103 103),Z2922⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,(R u34 Z2137 34),Z3452⟩,⟨Z598,(R Z1362 u31 31),Z2315,Z3670⟩,⟨(R u15 Z783 15),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R u115 Z2646 115) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4041 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,(R u98 Z1942 98),(R Z2991 u60 60)⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1226,(R u59 Z2186 59),Z3500⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),Z2342,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),(R u34 Z1803 34),(R Z2800 u126 126)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4069,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u82 Z1108 82),(R u72 Z2053 72),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z525 15),Z1280,Z2227,Z3589⟩,⟨Z681,Z1512,(R Z2461 u64 64),Z3803⟩⟩,⟨⟨⟨Z113,(R Z3999 u112 112),Z113,Z113⟩,Z964,Z1852,Z2901⟩,⟨⟨(R u72 Z396 72),(R Z4115 u112 112),(R u72 Z396 72),(R u72 Z396 72)⟩,Z1158,Z2106,Z3359⟩,⟨Z568,(R u82 Z1323 82),Z2281,Z3635⟩,⟨Z722,(R Z1549 u126 126),(R u115 Z2624 115),Z3848⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4025 u112 112),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1027,(R u34 Z1906 34),Z2947⟩,⟨⟨(R u1 Z423 1),(R Z4136 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R u98 Z2152 98),Z3462⟩,⟨(R Z612 u92 92),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2325 u125 125),Z3686⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),(R u124 (R u115 Z2678 115) 124),Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,(R u98 Z1949 98),(R Z3016 u126 126)⟩,⟨⟨Z462,(R Z4166 u126 126),Z462,Z462⟩,Z1235,Z2198,Z3521⟩,⟨(R u15 Z633 15),Z1479,Z2348,Z3758⟩,⟨(R u18 Z887 18),(R u98 Z1740 98),(R Z2747 u125 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,Z934,(R u34 Z1814 34),(R u127 Z2834 127)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4074,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u82 Z1115 82),Z2065,Z3321⟩,⟨Z536,Z1288,Z2236,Z3596⟩,⟨Z701,Z1516,(R u115 Z2525 115),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4009,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z974 18),(R u39 Z1867 39),(R Z2909 u128 128)⟩,⟨⟨(R u72 Z400 72),Z4120,(R u72 Z400 72),(R u72 Z400 72)⟩,(R Z1179 u95 95),(R Z2115 u97 97),Z3422⟩,⟨Z587,(R Z1337 u92 92),(R Z2298 u47 47),Z3642⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1606,(R u115 Z2632 115),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1043,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u72 Z1214 72),(R u98 Z2160 98),Z3467⟩,⟨(R Z616 u92 92),Z1399,Z2329,Z3716⟩,⟨(R u72 Z817 72),(R u34 Z1714 34),(R u124 (R u115 Z2682 115) 124),Z3922⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4051,(R u72 Z277 72),(R u72 Z277 72)⟩,Z1074,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨Z489,Z1254,Z2205,Z3538⟩,⟨Z651,(R (R Z1496 u95 95) u125 125),(R (R Z2376 u112 112) u126 126),Z3762⟩,⟨(R u18 Z894 18),(R u39 Z1753 39),Z2753,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3987,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u115 Z950 115),(R u98 Z1828 98),(R u127 Z2847 127)⟩,⟨⟨(R u72 Z386 72),Z4081,(R u72 Z386 72),(R u72 Z386 72)⟩,Z1126,Z2088,Z3328⟩,⟨Z547,(R u18 Z1297 18),Z2253,Z3615⟩,⟨Z711,Z1527,(R u34 (R u18 Z2560 18) 34),Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4015 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z984 18),Z1887,(R u59 Z2914 59)⟩,⟨⟨(R u72 Z404 72),Z4125,(R u72 Z404 72),(R u72 Z404 72)⟩,Z1184,(R u34 Z2128 34),Z3439⟩,⟨Z592,(R u59 Z1351 59),Z2303,Z3654⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),(R (R u115 Z2641 115) u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4035,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1051,(R u98 Z1932 98),Z2971⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u72 Z1222 72),Z2170,Z3493⟩,⟨(R u15 Z620 15),(R Z1418 u60 60),Z2333,Z3729⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1721 34),Z2700,Z3926⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4057,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u18 Z1083 18),Z2011,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨(R Z509 u66 66),Z1264,Z2214,Z3551⟩,⟨Z663,Z1500,(R u127 Z2420 127),Z3767⟩,⟨(R u82 Z901 82),Z1781,Z2767,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3954,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z909 82),(R u34 Z1800 34),Z2783⟩,⟨⟨Z300,(R Z4064 u126 126),Z300,Z300⟩,(R u18 Z1095 18),(R u39 Z2019 39),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u15 Z518 15),Z1273,(R Z2222 u123 123),Z3575⟩,⟨(R Z668 u79 79),Z1507,(R (R Z2458 u47 47) u64 64),Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z961 115),(R u98 Z1839 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u72 Z393 72),Z4097,(R u72 Z393 72),(R u72 Z393 72)⟩,(R (R Z1153 u31 31) u55 55),Z2100,Z3341⟩,⟨(R Z560 u79 79),(R u18 Z1306 18),(R u124 Z2269 124),Z3620⟩,⟨Z719,Z1538,(R u98 (R u82 Z2587 82) 98),Z3832⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4020,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u82 Z1009 82),(R (R Z1901 u97 97) u103 103),(R u59 Z2928 59)⟩,⟨⟨(R u1 Z417 1),(R Z4132 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,(R u98 Z2145 98),Z3456⟩,⟨Z600,Z1381,Z2317,Z3680⟩,⟨(R u15 Z784 15),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2647,Z3877⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4042,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1063,(R u98 Z1943 98),(R u124 Z2994 124)⟩,⟨⟨(R u65 Z452 65),(R Z4161 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u72 Z1227 72),(R u59 Z2190 59),Z3506⟩,⟨(R u15 Z630 15),(R (R Z1471 u31 31) u61 61),Z2343,Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3960 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),(R Z2801 u126 126)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4070 u112 112),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u82 Z1109 82),(R u72 Z2056 72),Z3317⟩,⟨(R u15 Z529 15),Z1282,Z2228,Z3591⟩,⟨Z690,Z1513,Z2488,Z3806⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4000 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u39 Z1854 39),Z2904⟩,⟨⟨(R u72 Z397 72),Z4116,(R u72 Z397 72),(R u72 Z397 72)⟩,(R Z1176 u95 95),Z2109,Z3405⟩,⟨Z575,(R u82 Z1331 82),Z2285,Z3637⟩,⟨Z723,(R Z1550 u126 126),(R u115 Z2626 115),Z3849⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4026,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1032,(R u34 Z1910 34),Z2948⟩,⟨⟨(R u1 Z424 1),(R Z4137 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u72 Z1211 72),(R u98 Z2154 98),Z3463⟩,⟨Z613,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2326 u125 125),Z3688⟩,⟨Z796,(R u34 (R u1 Z1666 1) 34),(R u115 Z2679 115),Z3918⟩⟩,⟨⟨⟨Z244,Z4047,Z244,Z244⟩,Z1070,(R u98 Z1950 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨Z472,Z1236,Z2200,Z3524⟩,⟨(R u15 Z634 15),Z1481,Z2351,Z3759⟩,⟨(R u18 Z890 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2748 u125 125),(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3984,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z941 u51 51),Z1824,(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R u72 Z381 72),Z4075,(R u72 Z381 72),(R u72 Z381 72)⟩,(R u82 Z1119 82),Z2070,Z3323⟩,⟨Z541,(R u18 Z1290 18),Z2241,Z3604⟩,⟨Z702,Z1519,(R Z2539 u97 97),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z981 18),(R u39 Z1868 39),(R Z2910 u128 128)⟩,⟨⟨(R u72 Z401 72),Z4121,(R u72 Z401 72),(R u72 Z401 72)⟩,(R Z1180 u95 95),Z2117,Z3424⟩,⟨Z588,Z1341,(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1617,(R u115 Z2633 115),Z3855⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4031,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1044,(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4145,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,(R u98 Z2161 98),Z3488⟩,⟨(R Z617 u92 92),Z1400,Z2330,Z3719⟩,⟨(R u72 Z820 72),(R u34 Z1715 34),(R u124 Z2690 124),Z3923⟩⟩,⟨⟨⟨Z281,Z4054,Z281,Z281⟩,Z1076,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u124 Z3111 124)⟩,⟨Z491,Z1259,Z2207,Z3540⟩,⟨Z652,(R (R Z1497 u95 95) u125 125),(R (R Z2378 u112 112) u126 126),Z3763⟩,⟨(R u18 Z896 18),(R u39 Z1764 39),Z2755,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3988,(R u1 Z92 1),(R u1 Z92 1)⟩,Z951,(R u98 Z1829 98),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u72 Z387 72),Z4083,(R u72 Z387 72),(R u72 Z387 72)⟩,Z1129,Z2091,Z3333⟩,⟨Z548,(R u18 Z1299 18),(R u124 Z2257 124),Z3616⟩,⟨Z713,Z1528,(R u34 (R u18 Z2561 18) 34),Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4016 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),Z1888,(R u59 Z2915 59)⟩,⟨⟨(R u72 Z405 72),Z4126,(R u72 Z405 72),(R u72 Z405 72)⟩,Z1186,(R u34 Z2131 34),Z3445⟩,⟨Z593,(R u59 Z1356 59),Z2306,Z3661⟩,⟨(R u15 Z778 15),(R (R Z1630 u31 31) u64 64),(R (R u115 Z2642 115) u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1052,(R u98 Z1936 98),Z2972⟩,⟨⟨(R u65 Z446 65),(R Z4151 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1223,(R u59 Z2173 59),Z3495⟩,⟨(R u15 Z621 15),Z1447,Z2335,Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1724 34),Z2710,Z3929⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4058,(R u72 Z288 72),(R u72 Z288 72)⟩,(R u18 Z1087 18),(R u39 Z2013 39),(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨(R Z510 u66 66),Z1265,(R Z2217 u123 123),Z3553⟩,⟨Z664,Z1501,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3773⟩,⟨(R u82 Z902 82),(R u115 Z1782 115),Z2768,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
