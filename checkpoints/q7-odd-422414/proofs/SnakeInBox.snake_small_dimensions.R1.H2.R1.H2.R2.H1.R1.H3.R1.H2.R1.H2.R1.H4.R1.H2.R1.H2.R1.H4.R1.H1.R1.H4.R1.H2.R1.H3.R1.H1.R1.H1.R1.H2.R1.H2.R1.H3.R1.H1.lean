import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2457007 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (lf 8265006124671624741008) (lf 13490512009) (lf 59930564976683)) (node (node (lf 43432789794823) (lf 11678236702) (lf 43432789794823) (lf 43432789794823)) (lf 7315234859) (lf 44535523123217) (lf 133605898215603)) (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 1777753) (lf 1139544861982818492)) (node (node (lf 121506572230805) (lf 133056342933606) (lf 121506572230805) (lf 121506572230805)) (lf 95509714816837451367415836) (lf 9298167940976811344028) (lf 3342661))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 1482915) (lf 99740291233316286277107722) (lf 68726792478765)) (node (node (lf 113811198828687) (lf 1425571) (lf 113811198828687) (lf 113811198828687)) (lf 97318524510351) (lf 132505178595473) (lf 9298262528114529304756)) (node (node (lf 84628054252200188107210772) (lf 14630469699) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416606375) (lf 136904298930389) (lf 3424531)) (node (lf 10738720922) (lf 1441187618913452080) (lf 123709823844512) (lf 3178841))) (node (node (node (lf 2885804043) (lf 11678187544) (lf 2885804043) (lf 2885804043)) (lf 15503515783) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 114910844559497) (lf 15704809578) (lf 114910844559497) (lf 114910844559497)) (lf 106114751783085) (lf 14698586323) (lf 136905641238713)) (node (node (lf 50031738724379) (lf 136353267253326) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 121510733439179) (lf 3522847)) (node (lf 35736342732825) (lf 696393) (lf 1941733) (lf 3162467))) (node (node (node (lf 9887797121270329483274) (lf 11678220316) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 58827831877675) (lf 1504246261309030414) (lf 7852679267)) (node (node (lf 5570256915) (lf 1876142) (lf 5570256915) (lf 5570256915)) (lf 7084346957107568115856) (lf 14832804051) (lf 1925307)) (node (node (lf 120407060603019) (lf 133055940280416) (lf 120407060603019) (lf 120407060603019)) (lf 1414162721943142426) (lf 123709890978005) (lf 3391803)) (node (lf 106113677910161) (lf 15503794375) (lf 62129454243913) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 417827) (lf 15638143177) (lf 1630362445917274154)) (node (node (lf 87420906365063) (lf 113260301500446) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 62128917192781) (lf 68727329415221)) (node (node (lf 954862087250813074) (lf 12885450816) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639445) (lf 53332287234073) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 133056611369066) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399599773) (lf 53332555800657) (lf 3424585))) (node (node (node (lf 13745036271623) (lf 9664503824) (lf 13745036271623) (lf 13745036271623)) (lf 1482925) (lf 120410282221707) (lf 110016824881924623227781164)) (node (node (lf 7600842271574514024582) (lf 12886237248) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 96768768688270) (lf 132506252353737) (lf 942183)) (node (node (lf 119309428072601) (lf 16107044931) (lf 119309428072601) (lf 119309428072601)) (lf 1458342) (lf 123709622395033) (lf 3277079)) (node (lf 1318945) (lf 106115557171377) (lf 1859683) (lf 3391835))) (node (node (node (lf 10403029131) (lf 113259898847256) (lf 10403029131) (lf 10403029131)) (lf 7046897705) (lf 14832738507) (lf 1657386792527724592)) (node (node (lf 7674638247921714299016) (lf 16241680498) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 16309248211) (lf 136905574121656)) (node (node (lf 50029859659787) (lf 15369715802) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184565) (lf 990912328639266970) (lf 3260709)) (node (lf 53330676293661) (lf 1876169) (lf 7047274567) (lf 3359079))) (node (node (node (lf 95118293049483) (lf 113260167282716) (lf 95118293049483) (lf 95118293049483)) (lf 102816082665643) (lf 114912858267791) (lf 7718330451)) (node (node (lf 12013707411) (lf 16241770610) (lf 12013707411) (lf 12013707411)) (lf 8855301943827363070096) (lf 16443449557) (lf 68726792364093)) (node (node (lf 120407194820747) (lf 15436914790) (lf 120407194820747) (lf 120407194820747)) (lf 12550758555) (lf 139103053766869) (lf 3350935)) (node (lf 106113677893785) (lf 127007486173319) (lf 108807751456828358694338600) (lf 3506545)))) (node (node (node (node (lf 89070240874630) (lf 3383707) (lf 89070240874630) (lf 89070240874630)) (lf 1466531) (lf 1663051) (lf 15906726059)) (node (node (lf 113810124972175) (lf 15369224222) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 123709085573325) (lf 112434676557187076642734132)) (node (node (lf 1252013892092182534) (lf 15369502784) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12685058227) (lf 16711885013) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 136355548954736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 1585320401323032608) (lf 3408207))) (node (node (node (lf 110511187370119) (lf 131951059927056) (lf 110511187370119) (lf 110511187370119)) (lf 1368103) (lf 1053955576194228362) (lf 139104396091597)) (node (node (lf 82209907429036952849072136) (lf 14630469667) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605713) (lf 8855446076609906966728) (lf 8121131097)) (node (node (lf 972878684850651272) (lf 119860592590926) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524816023593) (lf 1794139) (lf 3391773)) (node (lf 53328528793629) (lf 106115489988768) (lf 1089997568963535010) (lf 3318163))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 14027432077) (lf 132506789224625)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (lf 132503030849681) (lf 1744981) (lf 2072819)) (node (node (lf 85231410240267290920763402) (lf 133055537627226) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 136902151184537) (lf 68725987057755) (lf 3375401)) (node (lf 53330676293649) (lf 125358554317000) (lf 128108608413863) (lf 3359083))) (node (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (lf 129205167055019) (lf 114363102445710) (lf 16443662563)) (node (node (lf 14161436819) (lf 12482797626) (lf 14161436819) (lf 14161436819)) (lf 12550840499) (lf 9003002018649834406036) (lf 1711436585126035516)) (node (node (lf 8043618172539944263818) (lf 16241279077) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738222026797) (lf 139103322218709) (lf 3506497)) (node (lf 123708011454621) (lf 5973286983) (lf 136904835915977) (lf 3309941)))) (node (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 368681) (lf 50033081278475) (lf 1062978719843958954)) (node (node (lf 113811198697611) (lf 133051511095326) (lf 113811198697611) (lf 113811198697611)) (lf 15906349229) (lf 132505178595529) (lf 139104933028053)) (node (node (lf 48929945346057) (lf 133053792796736) (lf 48929945346057) (lf 48929945346057)) (lf 12416622741) (lf 15101272217) (lf 3383707)) (node (node (lf 1288047087694561294) (lf 138555109113976) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 9298023808194401697964) (lf 123709890961569) (lf 3162451))) (node (node (node (lf 900812294652502150) (lf 85772107743256) (lf 900812294652502150) (lf 900812294652502150)) (lf 15503532199) (lf 5436448843) (lf 9298240007368016167116)) (node (node (lf 114909770817679) (lf 1876131) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446953) (lf 1728595) (lf 8120901689)) (node (node (lf 17044376608779) (lf 126457662455886) (lf 17044376608779) (lf 17044376608779)) (lf 16711622837) (lf 1558296054712647706) (lf 3408159)) (node (lf 35736342749201) (lf 680003) (lf 893029) (lf 3473761))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 12416524425) (lf 8707854109071898132620) (lf 132506990543024)) (node (node (lf 1812127763) (lf 13825851470) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 7852466261) (lf 1990891)) (node (node (lf 120407194837147) (lf 15369764960) (lf 120407194837147) (lf 120407194837147)) (lf 32439015923739) (lf 68725718605853) (lf 3162419)) (node (lf 123705863954589) (lf 56630151012359) (lf 1044962122311188646) (lf 3539307))) (node (node (node (lf 17043571204103) (lf 136349911810076) (lf 17043571204103) (lf 17043571204103)) (lf 8633913990596238000266) (lf 62127843434573) (lf 134706483585203)) (node (node (lf 29139004497941) (lf 12483076154) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 1769682) (lf 16980484285)) (node (node (lf 85837127663781805736280084) (lf 16912449637) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 139103322218653) (lf 3195205)) (node (lf 123708011454609) (lf 99135754527527676485877768) (lf 8855486620552901755048) (lf 3309943))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3219847) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8265006124671490523280) (lf 14564335817) (lf 58830516477995)) (node (node (lf 87420906365067) (lf 102265185058846) (lf 87420906365067) (lf 87420906365067)) (lf 4094042157) (lf 62128917192783) (lf 1099011914909499570)) (node (node (lf 99516339658901) (lf 133053390143546) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 66526963769429) (lf 3162371)) (node (node (lf 121508719763613) (lf 136354877866086) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3162439))) (node (node (node (lf 13355835527) (lf 113259361976336) (lf 13355835527) (lf 13355835527)) (lf 1417385) (lf 120410416455883) (lf 68727060930637)) (node (node (lf 6420178585566483398790) (lf 12482723875) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524477583) (lf 132506252353741) (lf 9298276040562678857908)) (node (node (lf 84628054252200188107210760) (lf 15033172035) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12349489318) (lf 123709622493337) (lf 3277077)) (node (lf 87971601793166) (lf 1441187618913452064) (lf 123709823778976) (lf 3211609))) (node (node (node (lf 5033287691) (lf 102264782405656) (lf 5033287691) (lf 5033287691)) (lf 8486285992611741450374) (lf 5436448781) (lf 1974385)) (node (node (lf 114910844690577) (lf 16107044899) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 16309199059) (lf 136905641107641)) (node (node (lf 32437673615379) (lf 138552290541646) (lf 32437673615379) (lf 32437673615379)) (lf 16711622825) (lf 14832853203) (lf 3178789)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 2007269) (lf 3195235))) (node (node (node (lf 86321394720907) (lf 102265050841116) (lf 86321394720907) (lf 86321394720907)) (lf 58827831861259) (lf 1504245711217672206) (lf 7852679251)) (node (node (lf 5570453523) (lf 15436464230) (lf 5570453523) (lf 5570453523)) (lf 8855234388183685070992) (lf 16443416787) (lf 1794235)) (node (node (lf 102815008776339) (lf 136354475212896) (lf 102815008776339) (lf 102815008776339)) (lf 12685107379) (lf 123709890977997) (lf 3506491)) (node (lf 123705863954577) (lf 13490512007) (lf 62129454243881) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (lf 811043) (lf 14564270217) (lf 1630361895557480490)) (node (node (lf 96216999387271) (lf 119857371365406) (lf 96216999387271) (lf 96216999387271)) (lf 12684992683) (lf 62128917192777) (lf 68727597867093)) (node (node (lf 954862087519248530) (lf 113262583201856) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 66526963769369) (lf 3260675)) (node (node (lf 8117414157133615939732) (lf 136355146301546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 53332287299617) (lf 3162443))) (node (node (node (lf 40133852209159) (lf 15369109520) (lf 40133852209159) (lf 40133852209159)) (lf 1876141) (lf 120410416439435) (lf 139104396091627)) (node (node (lf 1187857) (lf 1335363) (lf 1187857) (lf 1187857)) (lf 96768768655502) (lf 123709085524113) (lf 205616728391782)) (node (node (lf 828750302635262088) (lf 16241279043) (lf 828750302635262088) (lf 828750302635262088)) (lf 1515577) (lf 136904298930329) (lf 3375385)) (node (lf 18144022470681) (lf 106115288670369) (lf 106994141352965631956762658) (lf 3473755))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 89464347826477860678582280) (lf 15906480331) (lf 1657386792259289136)) (node (node (lf 7674638256168252850316) (lf 16643981347) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 14698569875) (lf 136905573990584)) (node (node (lf 50031738740763) (lf 126458467762266) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 1810525) (lf 3309861)) (node (lf 35736342700049) (lf 1745101) (lf 13208337187768711561254) (lf 3211625))) (node (node (node (lf 112710479093899) (lf 119857237147676) (lf 112710479093899) (lf 112710479093899)) (lf 96218878664843) (lf 114363102478534) (lf 7718330419)) (node (node (lf 14161191059) (lf 16644423800) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 16443482325) (lf 1711436585663037532)) (node (node (lf 120409073901723) (lf 15705350250) (lf 120409073901723) (lf 120409073901723)) (lf 846779546229620890) (lf 121510733455517) (lf 3375425)) (node (lf 123705863938201) (lf 15503777927) (lf 136905372803303) (lf 3539313)))) (node (node (node (node (lf 1105927) (lf 83572547584016) (lf 1105927) (lf 1105927)) (lf 1859747) (lf 50033081294923) (lf 130307900137643)) (node (node (lf 113811198713999) (lf 126454441230366) (lf 113811198713999) (lf 113811198713999)) (lf 11879686285) (lf 132505178595533) (lf 139104933028083)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 12148170901) (lf 14564368537) (lf 3482023)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 139100905971869) (lf 1585320401054597152) (lf 3457359))) (node (node (node (lf 92919001391241) (lf 133050571571216) (lf 92919001391241) (lf 92919001391241)) (lf 1324080283297005574) (lf 1053962173263995018) (lf 139104396091565)) (node (node (lf 88520417992845) (lf 14631067738) (lf 88520417992845) (lf 88520417992845)) (lf 62126769446957) (lf 8265082710607389065360) (lf 8121131065)) (node (node (lf 972878685320454280) (lf 123159127523406) (lf 972878685320454280) (lf 972878685320454280)) (lf 66524816023577) (lf 51133398212635) (lf 3490077)) (node (lf 18144022437905) (lf 106115221553312) (lf 1089999767986790562) (lf 3375457))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 15906611405) (lf 132506990739664)) (node (node (lf 1543675923) (lf 12483674170) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 5973385299) (lf 2072811)) (node (node (lf 87421711769747) (lf 136354072559706) (lf 87421711769747) (lf 87421711769747)) (lf 9150449853405299277976) (lf 53332555816989) (lf 3162411)) (node (lf 88521357631641) (lf 1630279) (lf 127008828350631) (lf 3391851))) (node (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (lf 129204361715851) (lf 113813011087502) (lf 16443662547)) (node (node (lf 945853788618653843) (lf 113262180548666) (lf 945853788618653843) (lf 945853788618653843)) (lf 12148170899) (lf 14564352199) (lf 16980549853)) (node (node (lf 8043618171440365453450) (lf 16242221170) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 35738222026781) (lf 123709890928797) (lf 3522881)) (node (lf 106113677861009) (lf 7047028807) (lf 136904835915945) (lf 3342709)))) (node (node (node (node (lf 9597689991) (lf 11678122000) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370633250) (lf 58829174300683) (lf 1941613)) (node (node (lf 96217938911367) (lf 136350046027806) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 114912858284177) (lf 139104933028021)) (node (node (lf 48932092846103) (lf 136352327729216) (lf 48932092846103) (lf 48932092846103)) (lf 16443187381) (lf 16711885001) (lf 3326221)) (node (lf 88521357615247) (lf 9298010295745849426076) (lf 123709890896033) (lf 3277139))) (node (node (node (lf 1138699) (lf 86871619387416) (lf 1138699) (lf 1138699)) (lf 11745419399) (lf 6241755211) (lf 9298240007368016167084)) (node (node (lf 114910844559503) (lf 15435874339) (lf 114910844559503) (lf 114910844559503)) (lf 62125695639569) (lf 63228026200147) (lf 66528306077785)) (node (node (lf 32437673631771) (lf 128656685744206) (lf 32437673631771) (lf 32437673631771)) (lf 12953526441) (lf 1558296054712582170) (lf 3440927)) (node (lf 53328528793617) (lf 811075) (lf 958565) (lf 3490145))) (node (node (node (lf 7453250302387237781643) (lf 138548666662936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637881001) (lf 1695823) (lf 132506722107568)) (node (node (lf 3422740499) (lf 14631157850) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 5973385237) (lf 1990875)) (node (node (lf 102814874558611) (lf 126458870415456) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001642) (lf 68725987057749) (lf 3277107)) (node (lf 88521357598865) (lf 12027736542807803314182) (lf 127558852591782) (lf 3244397))) (node (node (node (lf 43431850270727) (lf 138548935098396) (lf 43431850270727) (lf 43431850270727)) (lf 1417261) (lf 44535523155985) (lf 16309313747)) (node (node (lf 46731190542357) (lf 15369453626) (lf 46731190542357) (lf 46731190542357)) (lf 16308986035) (lf 14497235142) (lf 139104664527069)) (node (node (lf 85837127663781805736280076) (lf 16913309820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 139103053717661) (lf 3227973)) (node (lf 7084274890716363292816) (lf 14027399367) (lf 9150634525732254580904) (lf 3342711))))) (node (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (lf 319523) (lf 15638077641) (lf 1630362445917470794)) (node (node (lf 96216999387275) (lf 105563719991326) (lf 96216999387275) (lf 96216999387275)) (lf 3288702989) (lf 53331750412305) (lf 2007157)) (node (node (lf 117108525703317) (lf 136351925076026) (lf 117108525703317) (lf 117108525703317)) (lf 3557187605) (lf 53332287332377) (lf 3187075)) (node (node (lf 121506572181645) (lf 138553901154406) (lf 121506572181645) (lf 121506572181645)) (lf 106115557187757) (lf 9298154428528259072156) (lf 3211591))) (node (node (node (lf 13356032135) (lf 119856431841296) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 129206509478091) (lf 68727060930605)) (node (node (lf 7600770206283894702214) (lf 12483584058) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96218744414351) (lf 123709085556881) (lf 991347)) (node (node (lf 119307280490633) (lf 15435874371) (lf 119307280490633) (lf 119307280490633)) (lf 1507506) (lf 136903762026649) (lf 3162391)) (node (lf 10738720910) (lf 1441187618913386528) (lf 123709555343520) (lf 3277145))) (node (node (node (lf 5033385995) (lf 105563317338136) (lf 5033385995) (lf 5033385995)) (lf 3825606697) (lf 7315628109) (lf 1657386792527921232)) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 14295916691) (lf 136904835801273)) (node (node (lf 50029859659795) (lf 123159932829786) (lf 50029859659795) (lf 50029859659795)) (lf 16711622809) (lf 121510733439131) (lf 3195173)) (node (lf 35736342732817) (lf 1679561) (lf 1892455) (lf 3309923))) (node (node (node (lf 95117487743115) (lf 105563585773596) (lf 95117487743115) (lf 95117487743115)) (lf 10994520700901422022666) (lf 114912858300615) (lf 7852679219)) (node (node (lf 82814444134824463330082835) (lf 15704899690) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827497320592) (lf 14295916693) (lf 1135040162709586106)) (node (node (lf 120407194820755) (lf 138553498501216) (lf 120407194820755) (lf 120407194820755)) (lf 12550824107) (lf 139103322218715) (lf 3522875)) (node (lf 123708011454623) (lf 15503843527) (lf 66528037642313) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (lf 1368227) (lf 15638012041) (lf 15906726115)) (node (node (lf 113809185431687) (lf 123155906297886) (lf 113809185431687) (lf 113809185431687)) (lf 11611234445) (lf 62127843385361) (lf 68727597867061)) (node (node (lf 17044108140563) (lf 119859653066816) (lf 17044108140563) (lf 17044108140563)) (lf 7852236853) (lf 12691900403601361141784) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 138554169589866) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 1585320401323098192) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 126453501706256) (lf 40133852274697) (lf 40133852274697)) (lf 1876149) (lf 129206509461643) (lf 132507057873101)) (node (node (lf 44531361898509) (lf 13825064995) (lf 44531361898509) (lf 44531361898509)) (lf 96218677297294) (lf 132505178546321) (lf 2039929)) (node (node (lf 972865490711117960) (lf 16643981379) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737953542169) (lf 136903761928345) (lf 3522841)) (node (lf 18144022470673) (lf 106115490054320) (lf 133606435250403) (lf 3490139))) (node (node (node (lf 13624254603) (lf 123155503644696) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 14832771277) (lf 132507057856721)) (node (node (lf 7674638256168252850312) (lf 16644333688) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 16309182611) (lf 1121530463204868280)) (node (node (lf 50031738707987) (lf 128657491050586) (lf 50031738707987) (lf 50031738707987)) (lf 106115288604825) (lf 53332555817045) (lf 3326245)) (node (lf 53328528744465) (lf 1876173) (lf 128108608643271) (lf 3309929))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 129204361732267) (lf 936862535504150670) (lf 7718199347)) (node (node (lf 12013756563) (lf 16912859260) (lf 12013756563) (lf 12013756563)) (lf 63225878437907) (lf 14832803989) (lf 1711436585663037500)) (node (node (lf 8043492070650799079562) (lf 16107044965) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1548349) (lf 139103053766861) (lf 3408193)) (node (lf 106113677893777) (lf 1035941177416278150) (lf 132506789404873) (lf 3391859)))) (node (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 368675) (lf 58829979623499) (lf 15772442827)) (node (node (lf 96217938911371) (lf 128653464518686) (lf 96217938911371) (lf 96217938911371)) (lf 15906250925) (lf 114912858316945) (lf 136905641320661)) (node (node (lf 13745439023113) (lf 128655746220096) (lf 13745439023113) (lf 13745439023113)) (lf 16443154611) (lf 15101272265) (lf 3514795)) (node (node (lf 1288047087694594070) (lf 136355683172466) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 139100905906333) (lf 12986944727638820388896) (lf 3490127))) (node (node (node (lf 110511187435657) (lf 136349106503696) (lf 110511187435657) (lf 110511187435657)) (lf 11745435815) (lf 1053962173398212746) (lf 132507057627309)) (node (node (lf 114908697059465) (lf 15033172003) (lf 114908697059465) (lf 114908697059465)) (lf 62125695672337) (lf 8855378520966094717072) (lf 8121032793)) (node (node (lf 1269787) (lf 13825253454) (lf 1269787) (lf 1269787)) (lf 12953526453) (lf 50033349713947) (lf 3522845)) (node (lf 35736342749209) (lf 581699) (lf 827491) (lf 3408225))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 14832738445) (lf 132506990739632)) (node (node (lf 3422724115) (lf 12886327360) (lf 3422724115) (lf 3422724115)) (lf 132504104607917) (lf 6241820755) (lf 2072795)) (node (node (lf 87421711769739) (lf 138553095848026) (lf 87421711769739) (lf 87421711769739)) (lf 1531963) (lf 68725718605909) (lf 3244331)) (node (lf 88521357631633) (lf 56630151028807) (lf 127558852821190) (lf 3457387))) (node (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 8633913991695816810658) (lf 1712209) (lf 16443662515)) (node (node (lf 15944596496403) (lf 119859250413626) (lf 15944596496403) (lf 15944596496403)) (lf 16308936883) (lf 14497235142) (lf 16980549821)) (node (node (lf 8043618172539877081226) (lf 16643981413) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723839311931) (lf 139103322218701) (lf 3547567)) (node (lf 123705863905425) (lf 5973352521) (lf 136905372803273) (lf 3211639)))) (node (node (node (node (lf 11208302727) (lf 102264245534736) (lf 11208302727) (lf 11208302727)) (lf 1384611) (lf 58829979607051) (lf 68727060930667)) (node (node (lf 113810124955783) (lf 138549069316126) (lf 113810124955783) (lf 113810124955783)) (lf 8707709976289488486540) (lf 132506252353743) (lf 136905641074869)) (node (node (lf 48932092846101) (lf 138551351017536) (lf 48932092846101) (lf 48932092846101)) (lf 12685058197) (lf 14564270233) (lf 3457297)) (node (lf 87971601793166) (lf 1581121) (lf 123709622460577) (lf 3293523))) (node (node (node (lf 1006739467) (lf 10200834072) (lf 1006739467) (lf 1006739467)) (lf 15503581351) (lf 7315497035) (lf 8855504637150434525356)) (node (node (lf 97316510998665) (lf 15436374118) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446929) (lf 63228026183699) (lf 13872496542763149099064)) (node (node (lf 50029859676187) (lf 131955220676686) (lf 50029859676187) (lf 50029859676187)) (lf 12953526425) (lf 12765561280206010400794) (lf 3473695)) (node (lf 53330676293663) (lf 630851) (lf 1876195) (lf 3514795))) (node (node (node (lf 15944059559947) (lf 86871887822876) (lf 15944059559947) (lf 15944059559947)) (lf 15637749897) (lf 1504246261309063238) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 15033811040) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 7852433429) (lf 1990843)) (node (node (lf 120407060603027) (lf 128657893703776) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001626) (lf 68725987057741) (lf 3309875)) (node (lf 106113677910169) (lf 13893181639) (lf 127008761233574) (lf 3342701))) (node (node (node (lf 43432789811215) (lf 10603487262) (lf 43432789811215) (lf 43432789811215)) (lf 3288703019) (lf 53331750412361) (lf 16309313715)) (node (node (lf 10182981059645284720658) (lf 126456320278586) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16308920467) (lf 1769670) (lf 139104664527037)) (node (node (lf 85837127663781805736230924) (lf 128658296356966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311917) (lf 139103053652125) (lf 3260741)) (node (lf 8264866511433774596240) (lf 14564270279) (lf 9150666052578913616040) (lf 3424633))))) (node (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 352291) (lf 14027399305) (lf 1630362445917470762)) (node (node (lf 113809185431691) (lf 10603749406) (lf 113809185431691) (lf 113809185431691)) (lf 7315365933) (lf 62127843434513) (lf 68727329415253)) (node (node (lf 810733705035423890) (lf 138550948364346) (lf 810733705035423890) (lf 810733705035423890)) (lf 4094107701) (lf 66526963769417) (lf 3195139)) (node (node (lf 6936696433977169445004) (lf 131957099724906) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 1843297) (lf 3342663))) (node (node (node (lf 891803995215036551) (lf 123154966773776) (lf 891803995215036551) (lf 891803995215036551)) (lf 1876137) (lf 113813212455051) (lf 110016824868412175078228012)) (node (node (lf 7600842263877932630150) (lf 12885426211) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96768768688294) (lf 132505178579089) (lf 991335)) (node (node (lf 119309428007061) (lf 15704342595) (lf 119309428007061) (lf 119309428007061)) (lf 1507494) (lf 136904298930377) (lf 3211543)) (node (lf 10671571086) (lf 1441187618644951072) (lf 1013430876934635680) (lf 3359067))) (node (node (node (lf 9597722763) (lf 10201096216) (lf 9597722763) (lf 9597722763)) (lf 7046832169) (lf 14027432139) (lf 1657386792527921200)) (node (node (lf 7674566190327676371080) (lf 16241279011) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 133604958691475) (lf 136905574121688)) (node (node (lf 32437673615371) (lf 14630559834) (lf 32437673615371) (lf 32437673615371)) (lf 106115288703129) (lf 14698569931) (lf 3227941)) (node (lf 53328528777233) (lf 1745097) (lf 7047274595) (lf 3342691))) (node (node (node (lf 112709673787531) (lf 10469531676) (lf 112709673787531) (lf 112709673787531)) (lf 10994736873683535806474) (lf 114912858300559) (lf 64329148424243)) (node (node (lf 10403094675) (lf 16107552880) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 14832836821) (lf 2072701)) (node (node (lf 102815008776331) (lf 15435874405) (lf 102815008776331) (lf 102815008776331)) (lf 12550824091) (lf 123709890977949) (lf 3326269)) (node (lf 88521223381137) (lf 13893165191) (lf 62129453998121) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (lf 1400995) (lf 8560262142083443769480) (lf 130307900334251)) (node (node (lf 96217938927759) (lf 10604027934) (lf 96217938927759) (lf 96217938927759)) (lf 15906218155) (lf 62128917192721) (lf 112434528969722038816768052)) (node (node (lf 17044108140551) (lf 123158187999296) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 15101272277) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 133057014022256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 1585320401323098144) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 128652524994576) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682631073954) (lf 981897982156300426) (lf 132507057873069)) (node (node (lf 44533509398541) (lf 13825761358) (lf 44533509398541) (lf 44533509398541)) (lf 1450033) (lf 132506252353681) (lf 8121131113)) (node (node (lf 972878685320454292) (lf 16912449603) (lf 972878685320454292) (lf 972878685320454292)) (lf 35737953443865) (lf 9150593986187708924056) (lf 3244315)) (node (lf 35736342749213) (lf 106115490054304) (lf 1053968771944571042) (lf 3539291))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 15906513101) (lf 132507057856689)) (node (node (lf 7674638256168252833928) (lf 16912449571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 1089990970819895442) (lf 136904768684216)) (node (node (lf 50031738707979) (lf 131956025983066) (lf 50031738707979) (lf 50031738707979)) (lf 136902151184553) (lf 53332555817037) (lf 3309863)) (node (lf 53330676293657) (lf 1876181) (lf 128108608643239) (lf 3342697))) (node (node (node (lf 112710479126669) (lf 15369207836) (lf 112710479126669) (lf 112710479126669)) (lf 102816082649227) (lf 114363102478478) (lf 13651113095330339110962)) (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (lf 11289920812058490978322) (lf 16443416725) (lf 1711436585662906428)) (node (node (lf 8043618172539944263826) (lf 16108003440) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35738222026805) (lf 121510733389981) (lf 3473729)) (node (lf 123705863938193) (lf 1646665) (lf 132506789404841) (lf 3228021)))) (node (node (node (node (lf 4764852231) (lf 86871082516496) (lf 4764852231) (lf 4764852231)) (lf 434211) (lf 58829979639883) (lf 15772442795)) (node (node (lf 113810124955787) (lf 131951999451166) (lf 113810124955787) (lf 113810124955787)) (lf 12684992653) (lf 123709085573321) (lf 136905641320629)) (node (node (lf 31337759301641) (lf 131954281152576) (lf 31337759301641) (lf 31337759301641)) (lf 12685090997) (lf 16711950553) (lf 3547567)) (node (node (lf 1288047087694594062) (lf 138554706460786) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 7084401006900703232156) (lf 123709890961617) (lf 3539279))) (node (node (node (lf 900812294115631238) (lf 138548129792016) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338443943) (lf 1679437) (lf 139104127393965)) (node (node (lf 97317584773263) (lf 15033720928) (lf 97317584773263) (lf 97317584773263)) (lf 35737416572945) (lf 8855446076609772716176) (lf 8121032761)) (node (node (lf 17044376608787) (lf 15369617486) (lf 17044376608787) (lf 17044376608787)) (lf 12416622745) (lf 1558296054712647754) (lf 3359007)) (node (lf 53328528793625) (lf 614467) (lf 860261) (lf 3440993))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 15637815465) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 5570207763) (lf 1425475) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 7852433491) (lf 2072763)) (node (node (lf 102815008792731) (lf 15033213024) (lf 102815008792731) (lf 102815008792731)) (lf 33539064422427) (lf 68725718605901) (lf 3211569)) (node (lf 106113677910173) (lf 43435608825863) (lf 127558852821158) (lf 3506539))) (node (node (node (lf 43431850270731) (lf 133051376877596) (lf 43431850270731) (lf 43431850270731)) (lf 8633859947400709554314) (lf 53331750412365) (lf 134706483716307)) (node (node (lf 29138736029715) (lf 123157785346106) (lf 29138736029715) (lf 29138736029715)) (lf 102816485367955) (lf 14497235142) (lf 16980484317)) (node (node (lf 1286173) (lf 16644874360) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 123709890863261) (lf 3178821)) (node (lf 123708011454617) (lf 7047159881) (lf 136905372803241) (lf 3252619)))) (node (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 99740291179273090748661770) (lf 68726792478797)) (node (node (lf 113811198697607) (lf 1425443) (lf 113811198697607) (lf 113811198697607)) (lf 97318524510375) (lf 123709085573265) (lf 9150688575524852891828)) (node (node (lf 48932092846089) (lf 13825065027) (lf 48932092846089) (lf 48932092846089)) (lf 16443220149) (lf 16711884953) (lf 3522833)) (node (lf 87971601793166) (lf 35738221944865) (lf 123709823844560) (lf 3342675))) (node (node (node (lf 1812062219) (lf 10939990040) (lf 1812062219) (lf 1812062219)) (lf 127005338427527) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 114908697043081) (lf 15704342563) (lf 114908697043081) (lf 114908697043081)) (lf 11216124826914660876304) (lf 12470512450370236071954) (lf 136905641238745)) (node (node (lf 50029725442067) (lf 133054732320846) (lf 50029725442067) (lf 50029725442067)) (lf 16711688377) (lf 1558295504352788506) (lf 3490079)) (node (lf 18143888220177) (lf 696387) (lf 1908965) (lf 3539297))) (node (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (lf 1400875) (lf 1504246261309063182) (lf 1990771)) (node (node (lf 3422773267) (lf 1425509) (lf 3422773267) (lf 3422773267)) (lf 132504104607889) (lf 14564368595) (lf 1925339)) (node (node (lf 102814874558603) (lf 131956428636256) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272302936090) (lf 68725987057693) (lf 3359035)) (node (lf 123705863954585) (lf 127007486189767) (lf 1908841) (lf 3285391))) (node (node (node (lf 43432789794827) (lf 10940039198) (lf 43432789794827) (lf 43432789794827)) (lf 3020251149) (lf 62127843434569) (lf 16309182643)) (node (node (lf 86321931657363) (lf 128655343566906) (lf 86321931657363) (lf 86321931657363)) (lf 8929061900174174208146) (lf 1720518) (lf 139104664395965)) (node (node (lf 121506840682651) (lf 131956831289446) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311901) (lf 9298167940976811344076) (lf 3293509)) (node (lf 8265006124671624773784) (lf 15638012103) (lf 1925227) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23524cdc4c909e9 0x11724cec81b057a 0x100c1e8499f8906 0x11cc1fd846e9343) (w 0x1f2640887c89347 0x1dac4d2c8110e6d 0x26a62858850934f 0xe924d5c8110ed5)) (q (w 0x142c42a49ad934e 0x6524d7c99112be 0x24140de89b18296 0x11ba4d9c9531136) (w 0x1dca4dac093092a 0x26de1d387738e2e 0x26a64c189a912b5 0x1cfc1d387150ee1))) (q (q (w 0x1ff63ff87fc9373 0x17524ddc14b11ed 0x14741e849bd8b5a 0x27060de8592937f) (w 0x270e4a5814b11f9 0x1d7a4e2c9a50f65 0x123c416475f9022 0x123c40b49c792fe)) (q (w 0x1ec43a549c9912e 0xf0c4e5c21b0efe 0x273e1278324939b 0x17f24e8c32b0649) (w 0x111c4d049d384a6 0x1f824ebc47113ab 0x126c1e849d99022 0x1c5c3a0449b892a)))) (q (q (q (w 0x1dec3fb87da8e83 0xab2313c3c30c4e 0x154c43a49db84e2 0xdcc43a49dd929e) (w 0x123c0e6859293bf 0x278e0a5819693c3 0x275c23949e5837a 0x6f40dc882693af)) (q (w 0x27a61f2894a93cf 0x1d624f5c1e30349 0x86c17787431002 0xffc2e885fa8eb3) (w 0x27be213846a93db 0xdd41d049f18926 0x1a8e18d86a293e7 0x27d634683770dd9))) (q (q (w 0x27de32d844f0ca9 0x13f24fcc01d0071 0xf424fdc3fb0806 0x27f61fd83ed0926) (w 0x27524ffc75f0ed5 0x8f42eb49d589be 0x280e28f86ce9403 0x28161d289a70331)) (q (w 0x281e40388090f69 0x2202504c49d0b49 0x2540084a0b8342 0x2012506c8d111da) (w 0x1ef43dd4a0f8e32 0x1644509c7711423 0x1e4a50bc3a5142b 0xb6c1d947938fce))))) (q (q (q (q (w 0x286e25485a49433 0x16423cac7bd0f29 0x20243b64a1d938a 0x20443d34a1f900e) (w 0x1d8a511c7b31443 0x20243b04a258e2a 0x1eb2513c7390ec3 0x22cc0084a25944a)) (q (w 0x28a651088049167 0x42515c8d10021 0x22dc00848a99152 0x22964528010916f) (w 0x86c39187df0e91 0xf9423540fd81fa 0x15d42b883d08e47 0x26fe28989be8ae3))) (q (q (w 0x28b646d80a11261 0x28be49980a111b9 0x5be0b8800b02dd 0x420b8c49107a1) (w 0x1cda45cc3d11172 0xb041d8473793b2 0x28ce11e83289463 0x201a51ac56d07a1)) (q (w 0x1c5439f4a379012 0x28e628f86ca8e7f 0x164251dc253045d 0x8ba38ac7150f76) (w 0x2841544a3d8582 0x29063bb83c2947f 0x23464bd88d1045d 0x1c4610d87110e99)))) (q (q (q (w 0x1d361e183091395 0x1b2a4e5c0950345 0xb1c51e4a438d26 0x170c34b8a3a947b) (w 0x28ee10686cb0d9e 0x13e2522ca130749 0x8441944a478996 0x9c41534a49841a)) (q (w 0x293631886529497 0x59c527c095034d 0x294e05081a694a3 0x295648d86a51231) (w 0x1e3a52bc2cf0759 0x5940d04a0f941e 0x296e408878e94b3 0x297e2308a5d8f66))) (q (q (w 0x167a530c8090f51 0x17d42b883d10946 0x298e36586cf0d32 0x1cf2349c6930d8d) (w 0x299e2308a658f26 0xe44534c2d50761 0x834108832294d7 0x11ac02980a294db)) (q (w 0xc441914a6f88e2 0x158c0b7805a94e3 0x29c451e4a738892 0x176a51eca6d047a) (w 0x8f41564a6d847a 0xdd41b9887a94e3 0x23f41b9887094eb 0x21dc1b9890294ef)))))) (q (q (q (q (q (w 0x21841bf88ec94f3 0x29f64dc819894f7 0x4253fc8a10021 0x6040854a499492) (w 0x420c0c0e709da 0xc4c08548af915e 0x2a0e13782a89503 0xb144fb4a858132)) (q (w 0x15f41ca818e950f 0x2a2e26284f89513 0x8341214a8d8a26 0x195420285fa8487) (w 0xb1c1554a8f8cb2 0x4ec4384a91846a 0x1b22549c8fd1126 0xc9254ac5bf0b86))) (q (q (w 0x102432d4a9785f2 0x111c25b4a998806 0x2a6e23884730806 0x251254ec7130fc9) (w 0x2a7e43689650ab2 0x19062e0844f0c81 0x2a861e383cb096d 0x10ca551c8110fa1)) (q (w 0x113c31f4aa5888e 0x89c12d865b0caa 0x74e0e981a0954f 0xe8a170c25505c1) (w 0x54c0d04aa9943e 0x103e12d840e9557 0xe8a556c5c10c7d 0x27fc1ae4aaf8ed6)))) (q (q (q (w 0x20043814ab18746 0x1fb640487ec9567 0xa55ac2af0cb1 0x1822381c7050e06) (w 0x28dc3f147058fa2 0x1c1638c87048fa3 0xe9255bc165116d 0xa2413c4ab993fe)) (q (w 0x27fe4ff835e9577 0x2af616d839b0759 0xf4255fc223044a 0x1c5c3b24ac18932) (w 0x1d961bc886a8e2f 0x16c610985bd0b61 0x692561c75f1009 0x27643c74ac5813a))) (q (q (w 0x1f94389876e8f1f 0x15a62b48a348e27 0x1f523f2c4e90d3d 0xa4415449d98fce) (w 0x9341544a358516 0x1f4e40487d2958f 0x1ddc3ccc8010f31 0x1e2e400878a9593)) (q (w 0x29fa565c49d0b3d 0x1bc2566c09d0142 0xbac1924acf8c3a 0xf7428783d095a3) (w 0xfb2569c4ff09f2 0x13fc27c8ad587fa 0x2b661ee84fc95af 0x18743244adb8a2a))))) (q (q (q (q (w 0x273e4e7824295bb 0xf4256fc3e508e5 0x158c1e84ae187ba 0x2b961bc886495c7) (w 0xf42573c02509fd 0x27ec27c8ae989ce 0x2842374aeb889a 0x2bbe1ee846a95db)) (q (w 0xba2578c0550551 0x275427e4af38452 0x196412b85fa93ab 0x14541e84af58ca6) (w 0xf9c27f4af78a1e 0x2bee0ec85a295f3 0x2ad257ec52707a1 0x88c1a94ab58c36))) (q (q (w 0x2c0627083d095ff 0x1b1c367831b0d41 0x2b8e2b08ae29607 0xb96173822305c9) (w 0xb9e2ef86850d8d 0x17e2582c5df0d9d 0x2c1e36386cb04b6 0x5c2584c2730559)) (q (w 0x59453f4171892e 0x2c3605084729617 0x424e7c9cf0651 0xc5c1d8483f907e) (w 0x20143784b0f8766 0x2acc3bb47198e32 0xa43bbc3c30006 0x48c07d80f5005a)))) (q (q (q (w 0x1682014c1bf0242 0x42016c4f909c2 0x12a41e840fb843a 0x1b1c2e18b028247) (w 0x2ace04181a2843b 0x1682588c2fb0651 0xd72589c5a5089a 0x16f42d74b158e2e)) (q (w 0x2916522858e8b5f 0x16062c083cb0b05 0x1fa22c1c48f0b25 0x26fc27e4b178f7a) (w 0x1b1c12d86ca9633 0x13fc1fe84f89637 0x113422a80c8963b 0x2c8616682a8963f))) (q (q (w 0x1ce2591c9c50b1d 0x12942d14b259012 0x10643bb4b2783f2 0x289c1af4b298826) (w 0x2cae28b84f8944f 0x12d2596c37f0745 0xf1c2cf85a103de 0x114c31f4b2f8796)) (q (w 0x1c6638c87a68c7f 0x1632598c2db0ca9 0x2cce241845f14ba 0xe259ac61d0c09) (w 0x96400fc01f0802 0x2ce62f5865a966f 0x1ea259dc1e9075d 0x14ec4d88b25964a))))))) (q (q (q (q (q (q (w 0x148c1e84b3d8296 0x148457e4b3f8a52 0x48e251812295fb 0x2d0620b813d0a75) (w 0x196c32982950c7d 0x1f543f387aa9687 0xf423eac60b0a6e 0x2d1654c86550c6a)) (q (w 0x2d1e36f86d9099d 0x2d260cb89c50b25 0x6525a5c07d090a 0x6b441c4b4d8276) (w 0xf9427f4b4f9026 0x2d4e2a8853a96a3 0x11ba563cac70559 0x163a5aac057009e))) (q (q (w 0x2d6629c8b579446 0x6925adc99d074d 0x2c5c3dd4b5d83b6 0x178424586448f77) (w 0x20c0ed819c962f 0x164c52e845c833b 0x2d86241864496bf 0x23ac5b1c6a711c5)) (q (w 0x8e42f785d696cb 0x2da623e859296cf 0xf0a5b5c48311cd 0x25c0d347818f02) (w 0x2dbe50f86f096db 0x11bc3d984750b21 0x2dce32686c696e3 0x2cb25bac1f50b49)))) (q (q (q (w 0x2de63df8b778ee6 0xd725bdc37910c1 0x1eec2c64b7d86f2 0x201c3784b7f8c8a) (w 0x1e3c32248079012 0x1b3a5c0c483133e 0xc9a5c1c5df0a02 0x1b3a5c2c3ed004a)) (q (w 0x145c5834b878686 0x2e2e28b859e9713 0x2e3643081d91101 0x17cc5c7c2390bad) (w 0x2e4e51185909723 0x2e56229844f0b3d 0xf425cbc255064d 0x93c3674b998986))) (q (q (w 0xf0a5cdc5f30bae 0x1f44375477b8ef6 0x1ad43588b9d8c8a 0xfa61f485dc973f) (w 0x274e2ea89d30bb9 0x1b1a5d0c5eb0d8d 0xcfc1934ba389c6 0x16425d3c8d5174b)) (q (w 0x1b0c1924ba98f66 0x2eb601780c69757 0x2ebe0f28a7b11a9 0x2ec62cf85a50aee) (w 0x11342d081d9175d 0x94c2fc4baf9762 0x1bba5d9c6cf1763 0x7bc40d4bb58d0a))))) (q (q (q (q (w 0x2ee60a5853a976f 0x11d42438bb70b4d 0x1dfe3bf83c2976f 0x425ddc1e51625) (w 0x5540d281530112 0x282c44088611036 0x6a40de81c903a2 0x29742c848a19142)) (q (w 0x12140dd807d08be 0x2b2656483c2977b 0x206a52fca5f0b25 0x6f40dd88d505be) (w 0x1eb63de87ac977f 0x13e24d5c9ab0f4d 0x2de42c74bc18a1e 0x2f0e1f284f496f3))) (q (q (w 0x194a5e2cac30ddd 0x7e440d4bc78bd6 0x29ec03e8bc991aa 0x201439c86ef032e) (w 0x1e9c3d488111012 0x23b4430813d0a72 0x1f40cb47a78352 0x20461e984608f53)) (q (w 0x299e03e8a67032d 0x27e25e5c33f0d95 0x3a4540425184a2 0x16be10985ae93f3) (w 0x1a7a17fc21105fd 0x170c350469f8b86 0x16ce10985b28d43 0x9e213ac20f04e9)))) (q (q (q (w 0x83c13b4279841e 0x27b62df89ec84ef 0x18f2351c5c30d45 0x16fc2fc463d8b82) (w 0x17f62df85fc8bf3 0x18ea31cc5c10c71 0x16fc2fd463b8b82 0x2a0604b8acc8bf7)) (q (w 0x2aea3f2c5c30fc9 0x81c1334abb841e 0xf6e1da83da84cf 0x107a210c3b70841) (w 0x16dc2f4441f876e 0x1a462dd86908bd3 0xbba347c5bb0d1d 0x81411942ef8412))) (q (q (w 0x8ce2dc8628840b 0x99225fc3b9097d 0x82c2d54265840e 0x16ae0398a888417) (w 0x1d62314c0951611 0xea451e42098412 0x28f62b98b2e8eb3 0x2ca2539c57714e5)) (q (w 0x2a545314a89876e 0x1c36386800294c7 0xa387c70f0005 0x1c2400147078e0e) (w 0xe38580028e13 0x86a072c72101c9 0x1d1410d470b8e86 0x1d0e3a3821a8e43)))))) (q (q (q (q (q (w 0x86a3a2c7490435 0x1d44125421b8e96 0x1d1e3bc83c28497 0xfe21e1c77d0785) (w 0x1fd435543f98f12 0x1d2e3fc86aa8e93 0x1cc2355c7fb0d55 0x1ffc07247319012)) (q (w 0xfe63ff83f881cb 0x1cca38ec7e70e39 0x1dd438f47338f7a 0x1cb63ba872c8e3f) (w 0x1f0239ac7750e69 0x20043c147519002 0x1c9640087248eeb 0x1f0a3a9c8010ea5))) (q (q (w 0x200c3c647799006 0x1c1e40187068efb 0x1d1a390c8030e41 0x1fdc3f747479006) (w 0x1c263fb87088f07 0x1dea3a1c7f70e85 0x1f7c001477b8fee 0x1d163ef87448007)) (q (w 0x1e721e1c7df0785 0x1ec438647898f62 0x1dfe3d8877e8e1b 0x1d9a38dc7690e35) (w 0x1da438747678ed2 0x83610680108e1f 0x42110c2210021 0x83c00842138426)))) (q (q (q (w 0x8461088010841f 0x4210fc21f0021 0x21fc00847699156 0x1e7645e80108f1b) (w 0x423d8c8c90021 0x217c00847bd918a 0x1f0e46680108f83 0x423efc8c10021)) (q (w 0x2411740119032 0x36006822e8013 0x82a007c00f045d 0x16ca105c5b50776) (w 0x94c4f6422f8b7a 0x16d622a8a728b67 0x2e623f3c1bb1695 0x29843c847ef91c2))) (q (q (w 0x88c2fd865a8feb 0x2df23fbcaad052a 0x2f041e847f98282 0x8423f7c7ef11c2) (w 0xe8a3fdc00d0012 0x2ae446a47ff86e6 0xabc1d587f906f2 0x114c2bb865910c2)) (q (w 0x1b2c0d484a30b3e 0x145c4708b13160e 0x1b7417588ed11a6 0x1fbc2d786830da2) (w 0x20065b286d911b6 0xd7c29e86010de1 0x1db43af8a21146e 0x50446a83a50ed6))))) (q (q (q (q (w 0x234c15783ab06f2 0x218447686dd0cb2 0x152c22985770ae2 0x1b2c0d484a30b3e) (w 0x1fbc4708b13160e 0x145c25c86d911ca 0x14f646d8b651002 0x1d72400c4530cb1)) (q (w 0x1d7617784bf0f12 0x152c2bb8b7b0ddd 0x20265958b649007 0x182240cc007139d) (w 0x1c4c324485f86ae 0x22ae1ba887f874a 0x1b6c29e86731011 0x202653281968a7b))) (q (q (w 0x1f409e88bd88c6 0x7e40f8881b10c2 0x4d40d148c18352 0x232629d88c580ea) (w 0x11ac466c0530865 0xa5455649ed88e2 0x1922532c6530cb6 0x29ce23a849f133a)) (q (w 0x13e255cc37d0e21 0x2c262738acd89c2 0x5043788a290a75 0x692594c3790ab2) (w 0x1f5c3ca845f00ea 0x2d2e34a8ba0965f 0xec25b2c4c309f1 0x1c4c1d24b7b871e)))) (q (q (q (w 0x130c5e14b7d86ea 0x2f362ac8b409733 0x121c5e7ca9d0c91 0x1bc440d899d1016) (w 0x1b9c5dd8baf03c6 0x16a44e94baf9626 0x2a8c22e860507a6 0x267432487e114b6)) (q (w 0x2f225e8c475094a 0x65c378807d06fe 0x1ebc5108741100a 0x2ebc440813d1682) (w 0x152c58981a90c3a 0x2d025d7c57710c2 0x218453d85590e32 0x2edc43047198dce))) (q (q (w 0x2ede2d48b349683 0x1f1e105870f0f8d 0x15dc25281ef0b45 0x2ede4ec8bb69793) (w 0x1c66440871911a9 0x104420b872311b1 0x2f5615783a497a7 0x29fa5ebc2450411)) (q (w 0x2f66006800f0012 0x1f4404c80908bd 0x2f76003817297b7 0x2f7e03e84871011) (w 0x1b644728bd30a79 0x2f8e3f7844d17c3 0xca410482310495 0xa40bc80db022a)))))))) (q (q (q (q (q (q (q (w 0x1acc28c8841037e 0x98c175868d1036 0x200c2ef82af05be 0x2d0c32c835f06ba) (w 0x1cb439a8717100a 0x18743d78a2111ce 0x2f8c594853b0c42 0x227c46b88df11c2)) (q (w 0x1b6447284370cbe 0x1134229854b11d6 0x15dc43083790282 0x1b4447686dd11a6) (w 0xa63f78b130a02 0x27ca08ac44d17a5 0x196440182af0d66 0x28844738773100a))) (q (q (w 0x2ca429d861d0f5e 0x114c2a588eb022a 0x15dc4308141089a 0x1d043d488d8822b) (w 0x2f4c29d87af0e46 0x7940fc88811036 0x45446a80290352 0x15dc22688610282)) (q (w 0x1fbc29e854b0892 0x1b4447686d911ca 0x2f7a014c6dd11a6 0x8c4e941158366) (w 0x2cd40aa85a9014e 0x8c659781a50342 0x220408ac14b0229 0x2c4c28c88410462)))) (q (q (q (w 0x2f44594886103e2 0x239c46c861d082e 0x129425184911036 0x1fbc29e88e108ea) (w 0x1b4447686d911ca 0x2f84118c6dd11a6 0xd741d58ad08497 0x1ebc47387170cb2)) (q (w 0x2ca429d861b0c3a 0x21840a5855906f2 0x1cb60f281f11102 0x22040018079032d) (w 0x2f240ec879b1036 0x15640718861097e 0x14ec29f82630aaa 0x227c46b835f06ba))) (q (q (w 0x5045c640798352 0x1d7c51080790296 0xccc1d1876b134a 0x210439688d506ea) (w 0x168c0d4824b0a32 0x23ac01482310b3e 0x1fbc36c88e50cbe 0x1b7446986d111da)) (q (w 0x1e617e83248053 0x1fbc01485171625 0x220408a88408463 0x218411881d903d6) (w 0x236430e84171652 0x128c248881b11ce 0x23b436c88e5094a 0x1fbc36886dd11a6))))) (q (q (q (q (w 0x92e2f58b428463 0x2392396c2eb13a1 0x1874594480397a6 0x15dc125886111ce) (w 0x2e2c47688e511c2 0x234c01482311006 0x14f436c86d10dba 0x1b6c46d40298fde)) (q (w 0x13fa014c0290463 0x14845a5453d87d6 0x200e1b683b08fdf 0xf6423049d1855e) (w 0x12f4544407b80f6 0x2cbe1e9845c9513 0x11725c6ca290a71 0x187420b86eb141e))) (q (q (w 0x2f4635288ea941f 0x2f8e0148be191d2 0x238a5f2c61b0cb1 0x2fa65d08be78d52) (w 0xde40a08b8d0ddd 0x1fe43338538971b 0x269c1d14beb8dde 0x1e3c22e4bed832a)) (q (w 0x7e438c4bef8c8a 0x2c241e8471983c6 0x841064bf191c2 0x1f363bf87cc97e7) (w 0x6925fac0890349 0x4ec3d44bf783be 0x79440d88611102 0x2fe60d481f903e2)))) (q (q (q (w 0xb8a5c6c5591719 0x2fee1d983af0522 0x1912585c1691615 0x2f143fc4bfd8c3a) (w 0x2f162ac866d0cc6 0x19943d787170ff1 0x1e9e5e287a70a72 0x12d451e861d0e31)) (q (w 0x2fc42cf88d911ce 0x2f8c47083d10a42 0x2ffe25c84f88e33 0xdfc37087a711a5) (w 0x220446a8559027a 0x78c0fc886111ca 0x23a425a8a3d0e32 0x16842cf88d90052))) (q (q (w 0x2fc447083d10a42 0x1b2a38cc6e717c6 0x138c27c47a78d0a 0x1aa44718ba11803) (w 0x148401488e90e32 0x1c665f188e107a2 0x28841ae866d0a7d 0xdcc1d1876b0ebe)) (q (w 0x218444088d5027a 0x12d451e81e303f2 0x167c0d4802911d2 0x1b5c4698bf10b42) (w 0x236436988e5082e 0x23b434c86cb0656 0x23841e885210e32 0x23b434c8be917c6)))))) (q (q (q (q (q (w 0x148401488e90e32 0x1c665f188e107a2 0x15642ef86851739 0xcfc43086cf0d96) (w 0xcfc3d34be983e2 0x21841bc8bc5171a 0x2e8c5e147a783e2 0x1aa432588e30bbe)) (q (w 0xdd41d2876f153a 0x14843d388d5133a 0x5045f54ba38352 0x2e8c4734beb8ab2) (w 0x300e2718bc29747 0x1aa419588e30d96 0x29cc3f58773074e 0x18745f488d5133a))) (q (q (w 0x2e8c46986e111ca 0x239c24f84750352 0x1c4c3254a738a42 0x23544ce8ba3874e) (w 0x1b1c19585df067e 0x29cc47686990d96 0x1c64565849f11ce 0x16840d4802911d2)) (q (w 0x14845f8859f08ea 0x1c665f188e107a2 0x13e2539c6650dd9 0xf442908be98982) (w 0x1c6446d8be311c2 0x4f42ac85388e33 0x133c078881897c7 0x2fc615783b09033)))) (q (q (q (w 0x6440c680e70211 0x301e1e984fe980b 0x12fa604c02309fd 0x1e1c3cf83db0782) (w 0x5c01f80e10e1e 0x1e1e4cf85370a76 0x302e30282810465 0x29125ecc8e117b1)) (q (w 0x2b2425f4c0d8392 0x303e00b83da9593 0xf42608ca110b19 0x1e5a2bdc57b0afa) (w 0x1c443ee457d8ee6 0x304e16b8bd88fbb 0x23a260ac1cf0745 0x23ac47686d10d4a))) (q (q (w 0xf4c25c84f4982f 0x17b42ea4c198a6e 0x12e429c4c1b87c2 0x175260fc135183b) (w 0x1b444764c2187c2 0x187436c88e49847 0x23a44758c17173e 0x2e7e473848317a2)) (q (w 0x1952612c0e1097d 0x1f12613c659080a 0x38410584bf0f12 0x2a8c5a985370c0a) (w 0x1e2637588051442 0x1b6447284171846 0x1772614c8e90c36 0x2352615c3eb0482))))) (q (q (q (q (w 0x30b615782df074e 0x30965a98c250a6d 0x303e22f8c0f08b9 0x121432c8c2d1035) (w 0x1e4c60784750b16 0x30943d787ab0ee6 0x1d1c1e187850f36 0x235c46f87890c3e)) (q (w 0x1b644728c17082e 0x1a9c35c86b11852 0x2f4447485030a0e 0x2cca281cb9f11d6) (w 0x1b6447284170f0e 0x1a9c3d98a5b1442 0x227c46b84830b1a 0x140c5e888e911d6))) (q (q (w 0x187e16f865a8b17 0xf44375863111d9 0x186c47084d109ae 0x5c07087c68f0f) (w 0x14ec29b8605007e 0x2884551845d08be 0x105c2c687b314b6 0x234c0a58a0a8f13)) (q (w 0x28442c781a90dba 0x3845648787101a 0x237c29d8537026a 0x1baa3c3c8e911ae) (w 0x1f1460b877f0d16 0x276440286050416 0x237c3c387ab1442 0x1b6447288eb11ae)))) (q (q (q (w 0x29923c3c61b11d2 0x1e1c1e285ed0da2 0x1e2423a847d08ee 0x140c44f88d70c36) (w 0x238c36c88e5082e 0x162c47388eb0d4e 0x303a3c3cbd111d2 0x1e6c3c284bf0782)) (q (w 0x5c07080030e0e 0x117c29d8537007e 0x1ecc52d8a2108ba 0x2efc50540178b1a) (w 0xfe2c781a90cb2 0xcac1e0c2f50649 0x17bc16b86bd17b2 0x23ac32986590bbe))) (q (q (w 0x135c01f87b70ffa 0x14dc09a80e11592 0x105c46b88df0a76 0xfe47486d911ca) (w 0x196416f88a111a9 0x1ecc510803e8d7b 0x121440d86bd0b1e 0x5c23a847d08ee)) (q (w 0x1b6447284170f0e 0x162c47386a711c6 0x23ac44f88d70a06 0x308a01fcbd111d2) (w 0x2f44474803f0aa2 0x140e0b08a7e807f 0x162e0f682df0765 0x118422e80430841))))))) (q (q (q (q (q (q (w 0x108638887ce8087 0x163a35eca070b1d 0x1e1e1d187859426 0x23ac35286db11d1) (w 0x2f6201fc03f11b6 0x27e40984789862a 0x17741ff85d68f8b 0x1ff61b98c0c8f8f)) (q (w 0xc924fcc3eb09f9 0x48c2d14a1381da 0x2efe42f853a973f 0x188e23c86230c89) (w 0x30365cf850f0b41 0x167c25484a30e31 0x305e1f084fc981f 0x145447586a711c6))) (q (q (w 0xfc46e8be10052 0xf142f68a64807f 0x2f865ff85388bdb 0x16423f9c7110fe5) (w 0xcac1d14c238abe 0x15bc2b583d0984b 0x30a61ff8b028adf 0x30b62a2853d1615)) (q (w 0x236a505c1a91415 0x1f342f44c2f8dbe 0x117c3c786488f9b 0x30ce19f83ac9863) (w 0x30d658184f30a91 0x194c53283cb0896 0x30de11785eb0baa 0x12cc02983cb1869)))) (q (q (q (w 0x6840d380b9014e 0x945858c3707f6 0x23842f585d70baa 0x30d6117803f08b6) (w 0x75446a899d1155 0x281c37848ab83ae 0x157c1bc85911873 0x56445581a09877)) (q (w 0x120c30e8c3b10c2 0x239446e8c3511ce 0x2f9c37188d311da 0x30bc44088db11d2) (w 0x2c2c0108ba69157 0xfc0d081a51142 0x236c45581a91102 0xc3c17f48ab91ba))) (q (q (w 0x904585c329064e 0x30d636a88da974f 0x92c47348ab9156 0x238423a8483187b) (w 0x30ec2b78860987f 0x106c2f4826507de 0x2cd430387cf0eaa 0x1a2433087110e86)) (q (w 0x1bac37882470506 0x238430e86450c92 0x1ecc551889f11be 0x1ed451b87b9153a) (w 0x2baa141c54b0b22 0x282a3e7c24b0a86 0x1f3c4738283185a 0x1ab447085c5187e))))) (q (q (q (q (w 0x23b44728881007e 0x146c27e47cf97ce 0x30b601f8aeb87c2 0x2f9a620c32b074d) (w 0x22ac3e78569185a 0x237447488e1185e 0x1d440847cf91b6 0x12ca408c1a709fa)) (q (w 0x195432982551826 0x304e2fa83d09157 0x30b628d851107a1 0x3082621c5f10ba9) (w 0x1dcc6204c218be2 0x14b429283d09883 0x14b61a883b28a4b 0x2e84622c4eb1605))) (q (q (w 0x11344d04c478bd6 0x17d458149a189ce 0x18b43294c49878e 0x31362f88b029897) (w 0x6c4430856b0ade 0x9545ec456b91c2 0x31461a886ce989f 0x17ac5f4cbe91605)) (q (w 0x2c408c819898a7 0x2104157881b00fa 0xebc59d83ad03da 0x1bb41b6837511aa) (w 0x1d0401f86cb0d0a 0x1f8c51b87eb0e3e 0x2cee1ba83a28fc7 0x1f8c195833f11aa)))) (q (q (q (w 0x1f8e01f87eb0ee6 0x19241fb82470f99 0x1b8c46987e30c8a 0x157c2ad855d10c2) (w 0x235c46f85910b26 0x23b424185c50d5a 0x174419347cd807e 0x1b3c62ac4fd0fc7)) (q (w 0x6dc4208c57868a 0x19142ef8be898b3 0x31643e687b9153a 0x238462988e70906) (w 0x314c473861d007e 0x1f3601f88ed11c2 0x21840aec15d0a05 0x163c23a855f186e))) (q (q (w 0x140e47688e10b26 0xc925f4c3750749 0x1e2616a86c90f12 0x1dcc5f488d5067e) (w 0x234c15785030f7e 0x6dc5c886e313ee 0x30b428f83eb1082 0x23b447085eb0baa)) (q (w 0x8bc3e68501007e 0x147c420450391ca 0x152261bc03f036e 0xfac5af841102ba) (w 0x21842ea83d309e6 0x234c3228c3b0bbe 0x164c3dc86e3153a 0x239c241861d186e)))))) (q (q (q (q (q (w 0x8bc3e685010a06 0x23a45f388ed11ca 0x30bc3e788dd11b6 0x1b220aec8db0daa) (w 0x239a281c69b0672 0x30fc629856b0506 0xfc35688e10b8a 0x2f9c47688e511d2)) (q (w 0xa0c61e456b91d2 0x30fc28f8841036e 0x239401f86ad0b8a 0x2f9c47089a111da) (w 0x305a141c8e90ad6 0x15b435488e3185a 0x30bc0ae82830ad2 0x236c474803f11c2))) (q (q (w 0x2c0a0aec7cf11ba 0x2fa2141c3c7080a 0x2fe42b4c8d5133a 0x19143f587730e82) (w 0xf2c2528b030bbe 0x1b8c14188d30e32 0x11d461788e50c3a 0x303c2cf81a911ce)) (q (w 0x57401f88e10b42 0x23a22b5c8ed11b6 0x1c6462688e30d52 0x236c2b585610ac6) (w 0x15ae470803f02ba 0x996385875304c9 0x145c46d86d50ad5 0x20420aec03f02ba)))) (q (q (q (w 0x267a2b5c4f9183e 0x14d42b6c4f507a6 0xbe4194470b8972 0x1bac17386448ea7) (w 0x1ed451b87b9153a 0x1f3619c86ca85cf 0x2f623e7c31f0d41 0x22ac306862f1736)) (q (w 0x2c0c367869d0796 0x183647085eb1742 0x15ae52d8a210ad5 0x694077804f14fd) (w 0x1ecc2c881a91416 0x22044fc84f90ad6 0x2f822b5c15d0aa2 0x16443d98be19442))) (q (q (w 0x120c2b5814b18b2 0x116c60b860d11ce 0x5744768551007e 0x2f9c37088d311ba) (w 0x17cc5c3456b91d2 0x2fe634c86c68c1b 0x1b3a2b5c6d30ad5 0x18ac2fb865504aa)) (q (w 0x30de0198132983f 0x30f61e383cb0e31 0x2cac1f68007168d 0x2d1e1ff8c3d0bd6) (w 0x2204469814b14cd 0x12940ec881b0dc2 0x15642cf886108ea 0x30fe58981a90a96))))) (q (q (q (q (w 0x314e22384491715 0x2f141af8a250a71 0x78c4308881027a 0x121c5c5881b0aee) (w 0x23a40ae803f08ea 0x2df65be864a98b3 0x7c58f80510151 0x12940f181f51716)) (q (w 0x31645be82af133a 0x97c3d388d506ea 0x30fc370861911a6 0x23a42f983eb0b9a) (w 0x6a41e985df11da 0x116c5a388e71626 0xffc38c8b9518a6 0x2384581815d09fa))) (q (q (w 0x1e9e2b5803f187a 0x2c7e2fc82250d41 0xffc5a387a71712 0x116c4708b0309fa) (w 0x15ae2b58c3d007e 0x15aa3d3cb5b11a9 0x2a8c59a456b8da6 0x2e743f08661168f)) (q (w 0x239c241861d0c8a 0x177c35488e30bd6 0x239420b88e9007e 0x1c525adc15d0aa2) (w 0x1bac32d880d08ea 0x18e630d8639052a 0x120c30e82e70b21 0x73c31c88ab11ce)))) (q (q (q (w 0xcfc5ec884111aa 0x1a1434e860d068a 0x1b3c47183c70796 0x23843548b030d8e) (w 0x2394474803f08b6 0x23b45ad815d0aa2 0x2f6231cc56b11ba 0x13f238ac393072a)) (q (w 0x186c5c088ab87a6 0x2d6e47388e5082e 0x2d6c38086c118a9 0x152c2a988610e2a) (w 0x238c2f985eb0bbe 0x14da5adc8e90d52 0x30fe3c88a6117fe 0x1c2e29d870b0a6d))) (q (q (w 0x2d6c61f88ab133d 0x1aa447185eb11ce 0x15ac472841711d2 0xfc31c88dd02ba) (w 0x175423a8b2e96b7 0x3ac2d54b2f8ca6 0xf4427c84cf01de 0x1a6c3068bd91842)) (q (w 0x1aa436388e30d32 0x23a4470855310c2 0x15ac117815d0a62 0x2d6c01f863911ba) (w 0x18dc61f8b2e98b3 0xf4434d860d17b2 0x316e47086c70d32 0x1ecc385ca210e15))))))))) (q (q (q (q (q (q (q (q (w 0x239c2418591187e 0x210446a81cf18b6 0x1b3c6108345067e 0x15ac4728417045e) (w 0xfc31c88dd02ba 0x23a45f38c5916b6 0x152c2ac8b408c73 0xf4c23a8bee9683)) (q (w 0x18745d784fd1716 0x1c642ef85eb11ce 0x105c4708c4d1606 0xfc0ae856b11ca) (w 0x2f9c4768639187a 0x23044404b5b91d2 0x1f84325899d03ca 0x12941e9845d14b6))) (q (q (w 0x2e2c2d084fd08ea 0x17c447387190ae2 0x105c47085df0bd6 0x18e40ae856b11ca) (w 0x1e5a460c03f16b6 0x11744ce8baf936e 0x6a423a84a511ce 0xf4c5898b8b181e)) (q (w 0x13f438c857111aa 0x1b3c1958c21067e 0x105c11788e11182 0x18e40ae856b11ca) (w 0x23a45f38b5b007e 0x18e625d8a888ad7 0x14dc22e84b9180d 0x16343d98a2114b6)))) (q (q (q (w 0x13fa544c4831183 0x3c426747e38fc6 0x1f8e29883250fc6 0x1f8a5adc5cf064d) (w 0xfc288815d0d8a 0x12e427f4c0f8ad6 0x23062a888c0987f 0xce446982f10649)) (q (w 0xb745ec8a4506ea 0x140432d82d7055e 0x210430f88d5039e 0x1214473881b0a3e) (w 0x2302626c4750906 0x179c1fc48c18a02 0x1dec3a1802b07ae 0xddc13387550e12))) (q (q (w 0x1bac37783610c4a 0x12ec25e866d0a6a 0x227c46b88df0cc6 0x2912015c419082e) (w 0x23544ce826786ea 0x68450581d703aa 0x5040a588611102 0x10dc0158539026a)) (q (w 0x147c42088e1185a 0x1c5c3db803f11d2 0x28dc3d98a210f7e 0x5742a8858d0f6a) (w 0xc92015c56b0a02 0x2cc43c443f9862a 0x7345f488d5067e 0x194c15784a71036))))) (q (q (q (q (w 0xac473862d0caa 0x1efc3b986e111a6 0x105c47285010b1a 0x303c2a88c4d1182) (w 0x2384616851f1082 0xae0ae856b007e 0x1d440d81a9018d 0x94422f89e10b26)) (q (w 0x1fa42ee8a5b1422 0x2e0432283d30fc2 0x1c0430d8457089e 0x152c2a988610e2a) (w 0x120c369822f1512 0x1afc2f585f311ce 0x23b4280815d0bbe 0x238461688dd0056))) (q (q (w 0xfc28f88410a36 0x1b4c47644198ad6 0x54c08444bb8056 0x6dc0c681911102) (w 0x1c545af80730352 0x17545c883d317b2 0x154c43085031082 0x238461685010a96)) (q (w 0x2cba29ac51f0a22 0x1ecc4738a5b0c62 0x140429a858d1512 0x239a29ac8e1185a) (w 0x14d423a8483149a 0x57420c84bb045e 0x30b446e802b11da 0x1066470803f0ad6)))) (q (q (q (w 0x2d6a25dca230a75 0x1b4c47245358d8a 0x23b40ae8419082e 0x23a45f388dd0056) (w 0x5760918c4a8057 0xfc2b585170055 0x1f3220cc6d90057 0xb5c40d456b8d2e)) (q (w 0x179e23a84850cb2 0x2daa312caa90ddd 0x235c47180170bd6 0x18745bf4743913e) (w 0x11723c4c4830eab 0x16343d98a5b180e 0xbd45ec86350bce 0x19fc19247b78d06))) (q (q (w 0x16bc3dbc5010f6e 0x238461687430b8a 0x1b1420b802b0cbe 0x1e2447385f70d7e) (w 0x239428085510bbe 0x31043644743807e 0x2f642c786970f7e 0xabc16b82dd039e)) (q (w 0x206c30f865b11aa 0x11d4241848511ce 0x197c44f88d7002e 0x1eca00bc03f0056) (w 0x1e242c685c7168e 0x73c133461f8906 0x2f6434b87b68f13 0x235416a82db067e)))))) (q (q (q (q (q (w 0x27dc46982af0f12 0x2384616802b0dba 0x154401f851f1082 0x5c30f88e70a02) (w 0x154401f851f1082 0x197230fc4170a02 0x16bc30f478985ae 0x147c42080170b8a)) (q (w 0x14044728417007e 0x17b200bc7430aa2 0x5c476461f8806 0xaa00bc8dd0832) (w 0x1c2a00bc0170da2 0x187432287e114b6 0x1c2e2a884170906 0x23542f381cf0b21))) (q (q (w 0xcfc31a87b51082 0x1b2c1e88a61068a 0x12e433984c30a6e 0x15ac5ec88e109f2) (w 0x1c2c47385f70bea 0x239420b803f0056 0x234a2f3c5df0aa2 0x73c31283750dba)) (q (w 0xd1419f884111aa 0x1b1c36786850656 0x179c2a8803f0056 0xac00b86d111da) (w 0xaa00bc41911ba 0x5c46d85e78db6 0x1c2e50887d6802f 0x2ff23a1ca110b25)))) (q (q (q (w 0x18bc62747b78906 0x206a44fc6530cb6 0x7bc4408841022a 0x161420b81d903d6) (w 0x16942cf88d311ca 0xa41e286dd0db2 0x266c46d41158a62 0x149c20281148a63)) (q (w 0x5c01f8c3d0052 0xffc29385310056 0xfc01580170052 0x23061c283ac8a63) (w 0x17545ce85c911c5 0x23941fd861d141e 0x30f436c8671022a 0x14c4363868511da))) (q (q (w 0x5c01580290a4e 0x16b46104115807e 0x45608a88da8ce3 0x278646a8a7b0c49) (w 0x278208ac5e70229 0x16940d481ef03f2 0x45423a84871036 0xcac363868511da)) (q (w 0xa429385310d9e 0x45601f802b002e 0x14c60d481f10f4d 0x1b3c34b889f14c9) (w 0x179e09185f50d8e 0x30f4470811511ce 0xac0148527078a 0x2e2a08ac03f002e))))) (q (q (q (q (w 0x5c0158029080a 0x12ac29847a7807e 0x2f3a298c59f0b42 0x12ac0f8876f133a) (w 0x18742cf85a10a62 0x1b3c195841911ca 0xfc2938b410f4e 0xa42ac88610a96)) (q (w 0x23b446d802b002e 0x23842f34115822a 0xa429383c5187a 0x239c36d81148833) (w 0xfc00b802b0832 0x220200bc02b0da2 0x14443f1402b83ae 0x1b1447486a911c6))) (q (q (w 0x4561bc8bea807f 0x218404881d50345 0x4d40a581411102 0x149e208846a8833) (w 0x29fa01fc03f185d 0x9045a8832501e2 0x238c1f289ef0bba 0x8bc47485318d52)) (q (w 0x239a2f3c01711b2 0x179c23a84930eaa 0x5c46c88e1185a 0x1b142ef88ed0a02) (w 0xfe46e803f11ca 0x10942f3c72317cd 0x2fea3aac8e1185a 0x278c430833f0056)))) (q (q (q (w 0x234c03a81150ad2 0x176c37084730472 0x28dc35488e307ca 0x1dcc3a087171442) (w 0x1efc3d987b5039a 0x12542c688e71036 0x21043aa84750926 0x2384616851f084a)) (q (w 0xae00b88d90a02 0x23a22b4c62d07a1 0x1752015cc2f0056 0x2440d2475587ca) (w 0x6dc0e688811036 0x1d545f347a78352 0x68a3f1c01711b2 0x218440d81590122))) (q (q (w 0x6dc0e181cd1102 0x1f8c474489f8352 0xfc476802b045e 0x19b45ac402b91ba) (w 0x2184469814106ba 0x1c540e686d70e2e 0x1c0440d87bf06da 0x268424a844f0b1a)) (q (w 0x1b4c117853108ea 0x236435488e30be6 0xac28088dd002e 0x21044708c2d11d2) (w 0xfe35f86c50a3e 0x1d54336c6d3045d 0x1f8e47486a911c6 0xac00b88d9007e))))))) (q (q (q (q (q (q (w 0x13f2015c02b186a 0x2786471803f87ca 0x1b2a4f7c8e90d52 0x1c843ab4a0b8d3a) (w 0xf9c27e42bf857e 0xf1c34c8b068e43 0x283e27183d08eaf 0x2936046808714fd)) (q (w 0x107e520878b083d 0x90e2fb85eb0485 0x23623c5c69907a1 0xae015801713de) (w 0x11ba53dc7bb0c91 0x13045a84a8980a2 0x1c8c204842307a2 0x3ca554c8e1007e))) (q (q (w 0x30fc29b41018202 0x1c42597c46b0822 0x2f425a0c2b30572 0x822015c8e90056) (w 0x1b640154b478606 0x177c157864696b7 0x235419f86c9075a 0x187436e88d306ea)) (q (w 0x1ee454e88eb06da 0x28dc37586850de2 0x2dae472861d0f6a 0x218419f81ed075d) (w 0x234c1ba837911aa 0x23b25c0c36d0dba 0xcfc1d74b6b96d6 0x1dfc3f8868e973b)))) (q (q (q (w 0x95c34b8bd88fe3 0x314436583af0522 0x235428f83510766 0x23643d388a11082) (w 0x163c0d488eb002e 0xac46e8b5b16d6 0xd4601586d111ce 0x2f4a5adc44915d1)) (q (w 0x1abc5df8b7f08ea 0x2a8c51b86eb0de2 0x18743d987b51442 0x1eac5db89d296d7) (w 0xfc5e98b2f0a3a 0x16343d384751082 0x23841f28b6b0b1e 0x1ab4473801711b2))) (q (q (w 0x234c46d88e516c6 0x23b436e86db0db2 0x1b4446e802b06a2 0x2e0440d43518056) (w 0xb9c51b848f0de2 0x1b64472861d0f6a 0xc9c1488a3a965f 0x23541a2852d075e)) (q (w 0x6a43d388a11082 0x1bc45f088048a5b 0x123c40d8b810832 0x5c46c852d0b22) (w 0x1b6c46d86dd11a6 0x2cbc36c88e50c3a 0x23b4475850111ce 0x14b63f9868e8833))))) (q (q (q (q (w 0xc3618684d90fe1 0x2374015841906a1 0x1366216846e8833 0x1baa347c4cd09f1) (w 0x1062186c6f1061a 0x278220cc02b0da2 0x1fce00b88d90d4e 0xd4620c83510a02)) (q (w 0x1c8c20cc44b0ca5 0x2202450c4930bd6 0x11bc03a809713c6 0x2eac34149e1884e) (w 0xf9c53f8a3b85fa 0x149c29b4b2f89fe 0x278459784b909e6 0x1b6c36c88db0b5e))) (q (q (w 0x1b7446988e1185a 0x1ecc3a08a211142 0x124c3d3858f0f7e 0x238428f8c2d1082) (w 0xac46e801711b2 0x1094235452786a2 0x22862498ac08f4f 0xf4424c85f514c9)) (q (w 0x6ec59189e293c3 0x21c04b881b1102 0x1b6c23788db00ea 0x124c3908a7f084e) (w 0x234c36c8b6513c2 0x2374470868f0dba 0x236401583510a4e 0x12645774527802e)))) (q (q (q (w 0x38c30083609583 0x134c1fa8ac9061a 0x1ecc29c853b0b22 0x26943b08a61146e) (w 0x6ec0a589e30e72 0x21c04b881b1102 0x1b6c23788db00ea 0x234c4f08427086e)) (q (w 0x1a3c36e8b6514fe 0x197c46b88df11c2 0x23b447586d911ca 0x5c46c85010e42) (w 0x124c5b289e09037 0x236447086d91036 0x149c28088eb002e 0xd44475802b11ba))) (q (q (w 0x206e12a865a8a4f 0x149e01586d10a4d 0x19ec53f80210bb9 0x275c4f88b51099a) (w 0x2d8c1e588e107ca 0x149c00b88d906a2 0x233423848d38056 0x2d8c466c3e50e46)) (q (w 0xac36d86d911a6 0x234e293801711b2 0x5c46c8b5116c5 0x124c24c83d10986) (w 0xd4401588e111a6 0xae293801711b2 0x1fda1a8c3dd13d9 0x106453247f78896)))))) (q (q (q (q (q (w 0x1fde3fb8af48833 0xae293802b0fe5 0x164a293c4491601 0x2aa423a86450f76) (w 0x13f23f9c7550bbe 0x23741f287f30a02 0x1aa4471801711b2 0x1b7c47288e70c3a)) (q (w 0x2374015855111b6 0x238c2f587548fe7 0x236435286a911d6 0x1b7c11787f3002e) (w 0x2374015855111b6 0xf423f9c8ed11d2 0x234e24984990982 0xfa2131c2630c15))) (q (q (w 0x1b6c3f943e98482 0x2374476855111b6 0x113c29847f38056 0x1b4c38a822f0e02) (w 0x30b436286bf0be6 0x23ac47189ef0fc6 0x23a447086a50d52 0x1c5626f84ce8a63)) (q (w 0x23623f1c0ef16a1 0x14c62a580170a62 0x236c2a988610fe6 0x274a46fc8dd0056) (w 0x2f62472c5d50812 0x1b5446f49d38636 0xf7c62148df8fe6 0x1fcc36888de87bf)))) (q (q (q (w 0x237e3dd864a8fe7 0x1a94475851f007d 0x1fcc44f884111d2 0xac476855111b6) (w 0x2f9c00b88d911ba 0x154411847f391d2 0x23b43f988dd0056 0x154c43085310463)) (q (w 0xae46e802b11b6 0x1b5401586d10461 0x2f2457b402b8462 0x236461e81710b4a) (w 0xac0f788e1002e 0xf7426684f48463 0xac28b8bd08a63 0x23a428a80288fe7))) (q (q (w 0x5c42cf802b0fe6 0x5c46c802b187a 0x2bdc2d2486191c2 0x236461e8171113f) (w 0x21842bb88e1002e 0x1c8453748db8056 0x236c2cc81d907ba 0x5c443085770e32)) (q (w 0x5c46c802b187a 0x179a118c23111c2 0x167c11885850892 0x238461e81710fe6) (w 0x179e015801711b2 0x13d2430ca2506bd 0x5c41ee846b0a82 0x238400b88d9187a))))) (q (q (q (q (w 0x167c01585630e32 0x238461e81710fe6 0xac2f3801711b2 0x179e28a859e8a83) (w 0x236461e81710b0a 0xf1411888e1002e 0xac2a088e90052 0x8c62a088e90db6)) (q (w 0x15c22a0c7f311d1 0x5c42a0859f15b2 0x238400b88d9187a 0x8c4368802b0462) (w 0xae34d86ca802f 0x194a118c7950fad 0x2bf22a0c3d108a6 0x30e42c747198922))) (q (q (w 0x236e27486a08fe7 0x29ec2c148dd8d92 0x95c2fe48e1891e 0x50429c48ed8812) (w 0x99e2a8826693df 0x136c18480d701f9 0x14e41228285023a 0xe8c1d2817b02f2)) (q (w 0x1ecc3b987351442 0x1d3207ec3730f7e 0x914142844309b6 0x13f208ec17b02f2) (w 0x157c5bc42858a32 0x136e52d84608613 0x2fa23a6c3730749 0x1bc24f8c551142a)))) (q (q (q (w 0x97c1544a6f86f2 0x13f426f89d694f7 0x2fa253fcaf907ce 0x1c4c56e4aa996de) (w 0x142c199878695df 0x50c0a3870e9603 0xe8c18586ee9647 0x27fc5f44b2f86f6)) (q (w 0x43c2864b6386ea 0x15dc2b983d096d7 0x1ff25bfc59f16f3 0xcb41d147fd8aa6) (w 0xb3c1534b8186de 0x2ede04582aa9757 0x16325dfc2d10551 0xaa225dc14b0976))) (q (q (w 0x2642394bcf858a 0x2f4e071820897a3 0x2aee1558abb0559 0x576290815d15f9) (w 0x175a5f0c2d10555 0x288c29b4be7846e 0x117a5fdc58f17d7 0xd341d94c0f94ba)) (q (w 0xeba61ac2d9185f 0x2dea61ec38b068e 0xe2c1d74b7b85a6 0x6340738190987f) (w 0x1aee35d86ea81cf 0x694620c02309f9 0x312e0f083b29887 0x65a11bc237054d)))))))) (q (q (q (q (q (q (q (w 0x2342384c4d827a 0x3114363408d87ce 0x2c0c58f8b06988b 0x88c1628a8e963f) (w 0x314622384b2989f 0x13f24ffc9ff0749 0x2a942384c598e2a 0xd141d58202954b)) (q (w 0xab402a8aba98b7 0x27564ea847098bb 0x2be61f38af9161a 0x2fa2586c4cb15ad) (w 0xc9a62fc2bd15de 0x8341564c61847a 0x28457c4c63841e 0x31960e7884a95f3))) (q (q (w 0x319e1b981c50749 0x177255bc169156d 0xf841e84c6987ca 0x31b662c84fe98d7) (w 0x165656e87bb0b29 0x12da637ca9512ed 0x1d544b44c71889a 0x2d423aac5bd0b7e)) (q (w 0x27561f28adf13aa 0x176a639c42708dd 0xffc27e45db87ca 0x1f3a63bc40918eb) (w 0x8c56a46ff8dfe 0x17723e7c4ff09f2 0x13e256ac0210046 0x139c27c4c7981e2)))) (q (q (q (w 0x27ec1a84c7b898a 0xffc2384351878a 0x175a63ec49914ca 0x2a642b44c7f8bd6) (w 0x320614e800c8ad3 0x5e2641c4eb0d95 0x194a07ac13f01ea 0x121c325413f8bea)) (q (w 0x321e1388016990b 0x207a607cc0f0b25 0x322648788850376 0x1ec2645c55f0b1d) (w 0x32364b9800d0012 0x323e16382c10011 0x324616382c10ff5 0x23ec00680091149))) (q (q (w 0x325604d81a49927 0xa9a64bc7f508bd 0x34004820f041a 0xa9c0278bf29933) (w 0x3c6494bf38552 0x32660078c989927 0x15162a284e1099d 0x2244004800d0f19)) (q (w 0x32763c7845e9937 0x326e448800f1935 0x24006800f1151 0x26c4544c9f9222) (w 0x196c2278aac9943 0x26c1104ca38caa 0x2546504ca5812a 0x9ac04d820e9943))))) (q (q (q (q (w 0x329e16282a70556 0x22a2654cca111a9 0x175a655c16302ce 0x93c1534cad8b5a) (w 0x76c5fa4caf84aa 0xc6018812c9963 0x2aea659c0ed0651 0x24f265ac2ad04da)) (q (w 0x21ea65bc485091e 0x22da65cc5510aa6 0x32ee47b816702c6 0x5ca65ec53d0f9d) (w 0x145c1a94cbf8992 0x8f40534cc18406 0x142c4254cc38f9e 0x31dc2fd4cc592a6))) (q (q (w 0x3326091865a998f 0x10c4665c5490dc9 0x23dc2a988628863 0x18ae3158654999b) (w 0x117a667c41708b9 0x133456b4cd1882e 0x33560b181a099a7 0x26c04780950021)) (q (w 0x2b9c0128c5899af 0x336e04d81a699b3 0x2266ec23b0651 0xf4266fc349069e) (w 0x2245244ce1898a 0x15bc0c740898106 0x13f401181a699c7 0x339e05381a699cb)))) (q (q (q (w 0x32e4435855f12a9 0x31b636e8c6c9973 0x33a62d08b130b09 0x318a1b4c3690559) (w 0xf1c2c24a819502 0x32e454f4585878a 0x32e61a783b2953f 0x2382675c61d1129)) (q (w 0xaaa676c50b039a 0x175a677cad5047e 0x33c637086dd045e 0x33ce25284ab07a1) (w 0x33d616582c51935 0x33de30c86d90b61 0x1b2436584091761 0x13a41e38bb299f3))) (q (q (w 0x12ca5d9ccf90d42 0xa7c1914cfb8796 0x33f62418590853f 0x32bc155805104f1) (w 0x93e12a824f0446 0x33fe16b82dd1935 0x17b2680c0350259 0x1952681c3c70246)) (q (w 0x1aa444c4d058bd6 0x34262fb8b869a0f 0x2684685c5f71035 0x1bec3294d0d9122) (w 0x34244d08d0d0d92 0x220237dc5f71122 0x48c2cf4d0d99ea 0x220612788809a1f)))))) (q (q (q (q (q (w 0x326c3e6c69b0f99 0x1b446834d119a12 0x344e3188c2c9a0f 0x341e2f58d071125) (w 0x326a68ac3170d91 0x1bee68385030df6 0x1b2268bcd0d0cb5 0x18c41e886991102)) (q (w 0x224468686550c56 0x1b5c64d8d170806 0x1c02315cd071a22 0x344c440c69b1a2a) (w 0x344468386fb0c56 0x105c445462b9122 0x341e20b853a8df7 0x26da688c4ad07a1))) (q (q (w 0x13ac67449b7855e 0x1c1f64d138b42 0x17f268ac4cf09fa 0x345e362825b0812) (w 0x26f268cc5511115 0x5d24dec40907fa 0x24c2374d1b80ae 0x24c51a4d1d893e)) (q (w 0x15ec1ca87009a3f 0x348e01284fc9a43 0x2a3a692c4050bf9 0x1b3a693c22b0532) (w 0xcec1d94d29867e 0x32ce65981a09a57 0x19e4696c0f105fd 0xf2c25a4679862a)))) (q (q (q (w 0x3114581859f078e 0x34c620b898c9a5f 0xeb2699c3150645 0xa9a69ac2c10722) (w 0x123c6114d3780a2 0x7cc0f4881710ba 0x34dc1554c238352 0xf1459f8a1a9a6f)) (q (w 0xb6c16a8c9a9a73 0x34f636c88989a77 0x13a42b44d3f8d4a 0x15a63678ca30d92) (w 0x350612b82530555 0x69c0b381631491 0x31f61e28c7c9a87 0x1f7a6a2c5f71945))) (q (q (w 0x25ac66f800d001e 0x1b3a66fc34f0692 0x22326a3c4f507fe 0x279e4f3881703a2) (w 0xb8a6a4c69d07a1 0x285a171c12319e6 0x1bfa50bc3730392 0x3bc2a246ff89d6)) (q (w 0x18fe2e0863e8a8b 0x29325d8c5bf1761 0x279c6444a4d8126 0x30f60f48c3c93cf) (w 0x1fea644c1f31869 0x9b45e747fb801e 0x31261e48c489a97 0x2b226a3c51b1a8d))))) (q (q (q (q (w 0xf3c3ab4ac98772 0x2e9e0038ba68eaf 0x107a3f8c5bb0fe1 0x2a5467c441f876e) (w 0x34861158d2099f3 0x2d126a2c2231a89 0x4a46604b458456 0x330e0108cc29983)) (q (w 0x31b26a6c51b15b1 0x8ac6274c6d8dc6 0x2f161bc8bc4989f 0x308a580c1cf1601) (w 0x50407e4c2383ba 0x353e147863c81fb 0x35464b281b110f5 0x2c2a649c8fb1925))) (q (q (w 0xdfc3124d538476 0x355e14389cc9aab 0x2f625eec00517b9 0x28442c74d599932) (w 0xcd41c683ac9ab7 0x9e26afcc991abb 0x184c02c8d61851e 0xa9c69b8d608c27)) (q (w 0xcec19a8c989ac3 0x35961e28aac9ac7 0x2b5a6b3c4171651 0x170432a4d698972) (w 0xfb427e4d6b8b7e 0x35966b285fa9adb 0x1ed46b7ca37159d 0x35ce11e8cf89ae3)))) (q (q (q (w 0x32846bac2fd0651 0x327c135821e9aef 0xc9a6bcc2f505fa 0x70c4324d739ae6) (w 0x35f602a8bf29af7 0x17f26bfc617045d 0x6826c0c5d70f8e 0x5540d14d839426)) (q (w 0x138425a859e9b0b 0x17a26c3c3c70796 0x75c61f44218842 0xc9c11d820c9b13) (w 0x363618f86c89b17 0x363e41384871265 0x1e324f5c08f13d5 0x1b226c8c09f0132))) (q (q (w 0x3c6314d9387f2 0xb1c647800d1b2b 0x3c3ce4d978582 0xb1c1608c8f001a) (w 0x3400787c2991f 0xcfc6ccc9770012 0x366e12a82c1066a 0x36766c58a1314a5)) (q (w 0x14fa6cfc6d90b5d 0x105c3054da1882e 0x194c22b8a649b47 0x369e2a8891c9b4b) (w 0x7f26d4c26d054d 0x3226d5c4a1093a 0x15dc57b4dad8126 0x36c62ac88709b5f))))))) (q (q (q (q (q (q (w 0x365e16680a51b2d 0x24006800f0425 0xbc43fd4db38b7a 0x36de007820c9b6b) (w 0x1a82460c2c11181 0x121c49f4db989c6 0x15644a94dbb9066 0xb1c1d64dbd90f2)) (q (w 0x13ac58f434f869e 0x370626484f89b7f 0x4de09c81370e1d 0x1c3a09ccd7119f9) (w 0x2ed43654d71821e 0x2b3c3e88adc976b 0xe1c178836a8fa3 0x37160ad836a9b87))) (q (q (w 0x2ba26e3cb410f01 0x2ba627c84ff07fa 0x1b3a6e4c021064d 0x370a6e5c4050806) (w 0x308c4464dc382be 0x35966b28ca29847 0x23762fb88dd1a51 0x236e36488db0d9d)) (q (w 0x21026e6cc010d41 0x243ef4dcf812a 0x37464b5800f001a 0x374e0078009041d) (w 0x3c0068009115d 0x4ec4354dd5926e 0x37660cb89e31baf 0x2f626edca57002d)))) (q (q (q (w 0x24106820f1756 0x1ab4637800f001a 0xe366ed838d0722 0x17dc36486fd1661) (w 0x25121c6c38d1bb6 0x375a1c8c933082e 0x105c59e46fd8296 0x2eae12f82a6967b)) (q (w 0x274a1c6c33f0719 0x195438082cf05aa 0x2445b49d39662 0x5a598c00d001e) (w 0x1a944b14bd9859e 0x17046b180169baf 0x5040a5885c9ac7 0x377635289529bb7))) (q (q (w 0x274c3198bd91ac5 0x1be637c865493a7 0x6dc4134d638752 0x340084ddf8366) (w 0x2cc64ac8b309bc3 0x3400780090f39 0x2f6432a4de392d2 0x274e6b189d30dee)) (q (w 0x1be64e986f90759 0x1be24e9c00f1919 0x10244cd46f997b2 0x100c4cd4c8d87fe) (w 0x7841d84d6387f6 0x379e27486a29bcb 0x2d620380b5006d 0x37a62e185bf0d8d))))) (q (q (q (q (w 0x320602880471901 0x344e2d086f31a25 0x2efa5b7cb6f13e5 0x8a457f4deb811e) (w 0x2186430853a95ff 0x632395c9a50e55 0x156c3bf4ded8a96 0x2ae61bd8ab89bdf)) (q (w 0x37c62ae855b0f01 0x37ba283c50716d1 0xfdc2c94b698aba 0x36026f7c48b0c8a) (w 0x16326a0c5d71a82 0x2da437546bb8d76 0x37d62088bb89be7 0x1bb26fbc5011381))) (q (q (w 0x23c0d14df98d66 0x189e22286269bf7 0x2a0a6fec2730551 0x15442c84dff810a) (w 0x380e04c82a89c03 0x2aea702c70f1be1 0x8ec1554e07813e 0x5545594e09813e)) (q (w 0x203435c8d5a9567 0x1e1a6adc6ef0c4a 0x1ac66ad86b30d62 0x1ace043842b08dd) (w 0x1b223c3c1470e05 0x14ac3654d5b8bd6 0x1bc455a83a49c17 0x34141478ca2956b)))) (q (q (q (w 0x383e25786589c1b 0x38461d189ab1771 0x33ca709c49f0b49 0x38562d285a10ae6) (w 0x294a70bcbc9167e 0xabc1544e19826a 0x1bc4300853a9c37 0x2c8612f8b209c3b)) (q (w 0x29ea70fc7ef0245 0x29ee0cb835f00ea 0x3802710c7410e2e 0xd246c44e01891e) (w 0x38962488b3e9c47 0x34c00a83f50eed 0x1bbc221803d09ba 0x65c0ca858f0b22))) (q (q (w 0x2844402817b02f2 0x1d8c3af87330e7e 0xde409d855f06ba 0xc441878a56807b) (w 0x1034203865a81a7 0x13762448dc68887 0x27ba3bbc1710b3d 0x4ec1ae4e278aa6)) (q (w 0x33262fa8cc89c53 0x38ae5cf85210b41 0x285a716c48f0c91 0x148c6794e2f8aa6) (w 0x11ba718c5a10b46 0x30ba638c9a318e2 0x1d043d44c2f83ba 0x2a6422983d09c67)))))) (q (q (q (q (q (w 0x50c3c34e358cb2 0x38de57e8a1a8f0f 0x168c2d2857715f9 0x38ee34c88a09c73) (w 0x168271ac4e71c69 0x38741af4e3d8ae2 0x390620b8bb89c7f 0x390e3a387a30a19)) (q (w 0x196432d86351825 0x34462538d109827 0x37c5a34e459826 0x32a06fc35f06b6) (w 0x177c5004e4780da 0x33e418a8bb29c93 0x3936568835c9c97 0x52c1d2876b0ebe))) (q (q (w 0x394611a83269c9f 0x394e69b8279054d 0x1a6c2fc84090d95 0x96c5c74e558a06) (w 0x1f763ee8232971f 0x318235bc6b70c8d 0xc0c5e94e578656 0x396657e85a097a7)) (q (w 0x1952718c1f51c61 0xcfc19245698ad2 0x26642a889529cb7 0x397e13480169cbb) (w 0x5a730c2ab002d 0xab400b4e63854e 0x399e04c8ac69ccb 0x1bba734c04b031d)))) (q (q (q (w 0xa446824e6b8aa2 0x29c400b4e6d8532 0x39c604f82ac9cdf 0x32dc41184831061) (w 0x1bfe37f86ca996f 0x196a739c2550555 0x39d625085f705ba 0x9a473bc2c30551)) (q (w 0xb2411a82aa9cf3 0x39f65cb82aa9cf7 0x346e94e7f846a 0x3a0608581309ba7) (w 0x1c1e08887070e4d 0xc8a393c97313a5 0x2400689d3841a 0x3a1620b88bc9d07))) (q (q (w 0x3a1e67e87bb16c1 0x237e24188df19f9 0x264a68ccd191139 0x253a744c87506fe) (w 0x3132745c875027a 0x5044344e8d8e82 0x8e41934e8f9262 0x3a4e19583269d23)) (q (w 0x391a74ac5eb0d9d 0x1b40c64e4785ae 0x240078de09d2f 0x391e2508e469bc3) (w 0x6226a4cd490d95 0x1a643654e9980de 0x3a5e1ca8e969d37 0x3a7622c80e71a35))))) (q (q (q (q (w 0x3a0a74fc1030255 0x8444e94e838ff6 0x3a8600283ec93a7 0x30da751c6a5127d) (w 0xcdc1e04c378682 0x3a9e03180c69d4b 0x54274ece9d0319 0x20520a8c7090e5e)) (q (w 0x14e2384c1c903a2 0x1b2a31cc53b0c72 0x24f2397c34b0d2e 0x1f02754c93b0c3a) (w 0x3aae0068009001e 0x3ab644d86a71125 0x1ef20cec1550339 0x3abe0068009001e))) (q (q (w 0x251c45889211399 0xe6414b81889d63 0x3ace0d88864852f 0x2f1a75ac55310c9) (w 0x107429f4eb78c62 0xa246e9441d8292 0x3aee74687ae9d73 0x3af62a98a1d1899)) (q (w 0x3afe0d881bb1029 0x2f606080bd08b1 0x2f326a8cd511139 0x3c7414ebb9d76) (w 0x1f163e283249d07 0x2b3a760c6a912f9 0x6dc4224ec3900a 0x73c41d4ec5837a)))) (q (q (q (w 0x244594ec7837a 0x3aba764c00f001a 0x142c4a04eaf92de 0x25247644ecb9092) (w 0x3b364158de09d93 0x3b3e42d850b1331 0x3aba768c55f10f1 0x2662769c2d305be)) (q (w 0xa6c0644ed19da2 0x36ae6d586588537 0x32e616c81ed1971 0x16447658483135d) (w 0x20ea765c5870b1e 0x204a76ac1bb039a 0x3b5676a8817036e 0x250a50cc33b1431))) (q (q (w 0x70c43a4ed79d52 0x3aa43784ed990aa 0x13b40844edb9286 0x246276ec187031a) (w 0x32da76fc9130d52 0x1fea770c2d305aa 0x13a427c4ee398de 0x13fc0128ad69dcb)) (q (w 0x52c4aa4ee7864e 0x1a9c4c84ee9920e 0x3bae2c98583138e 0x33144d78e011069) (w 0x44c2c38ecf0a16 0x239647284fc935f 0x2dea662c44d0afd 0x1a9c4824b7b83da)))))))))) (q (q (q (q (w 0x102c27e4ecf91fa 0x322205c039166e 0x2924205808700ca 0x1a94353898080cb) (w 0x3bbe35489949ddb 0x20d2778c1610a91 0x20ca779c8330d4a 0x10c277ac93f090a)) (q (w 0x1522218c22f18d2 0x331c32d86e508ca 0x1fec16a843115ae 0x14bc27383cf0796) (w 0x3c427f84f907fa 0xca4003800b01da 0xf443c44319616 0x24b446589751332))) (q (q (w 0x1a944c74465920a 0xf943aa88e49def 0x2c2c1208a4891cb 0x23962e288e48483) (w 0x3bbe7768eef1305 0x3a4277bcef71321 0x89446e4ef98676 0x1a944c848dd8676)) (q (w 0x3a8e75189409df7 0x263c77ec6a912fd 0x3c06354893e9dff 0x246db4f039272) (w 0xff42974db7801a 0x275a782c4f909fe 0x333447a49d787ca 0x196422589ec999b)))) (q (q (w 0x3782783c3e50e46 0x6ec75f882b187a 0x2a545d983269bc3 0x3afe2478adc9767) (w 0x8e611c82570bad 0x2642755c86f1d55 0x25a2716c8351c5a 0x88c55e4f098d4e)) (q (w 0x3c2e567894e957b 0x2b52786c0890349 0x1a9c4a94f0f8cfa 0x25c4ea4f119296) (w 0x3c4e353898a812f 0x13c05387e31491 0xfc7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,174),(15,109412682498185),(20,133605763907758),(21,1139547609419415733),(22,123709555384480),(24,7969898751338826858631),(30,20771215915279992755492794126762762269),(31,15503917263),(33,827043686533867342118183862342),(50,34564126807286782246260623858254094470),(60,16308961427),(61,12322888955985366491143),(68,87420973490319),(70,114363102011527),(75,1040456872140988555),(90,941344690694856838),(94,71334740848004539675189385),(105,1085473625216540847),(111,6368958896100940945220405467365416),(114,127242468005662085500534803),(115,8117414157133615882380),(122,703177750965524787600633831443),(125,92918531571846),(126,58654213782778251633642296189116481565),(128,7859258829188887683219),(138,940939013525403965817992208413),(142,212523165492200682788326650029407069528578917757329434),(145,1085492869623087313),(155,123615100178952994481725446),(156,309519165923789313519502458912),(159,1121528814205796553),(168,1338782645162543749576811622776838),(174,75264524660127665212891353),(183,981886983952629915),(184,1026944424327389391),(192,121508115734677),(206,716158662683533451),(233,87421711761561),(258,161630893957126),(260,34458075442046894512341010),(261,194621209362531),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(269,14905419600110310195234),(270,9298280542513307254996),(271,95117554827398),(272,99515601338502),(279,16242262243),(280,2974031),(281,13429788193594314162220),(283,1040428282691272873),(284,127008761061545),(288,1089998115900113034),(289,9187564044322335940742),(293,623997044324487282064988283088),(295,1053944579802652841),(296,109962371203209),(305,13355924648406880313355),(306,247605539200120032794440384522),(307,309514329630174497402702397472),(314,1053944579064430763),(315,1053937981860438154),(316,1053944578930204810),(321,76171514204266814009647305),(322,15101116569),(331,41875144472763757057525538908229812372),(333,71636529450430093679771784),(335,828760199850746027),(351,277328793864097631546246447120),(368,7084382987553988771984),(369,564568667813847565138505597096),(370,1080969475564880016),(371,874060931337305936670510252112),(375,1378164161628233746),(383,1089973376486105234),(388,37782510927659966457446429),(390,517249969341432039186687935647780430217282),(423,1121502422705234089),(424,128657491878089),(436,842269348727054478),(454,139104932995265),(456,8265123242997524987979),(480,16308961461),(481,14794739153262386675778),(493,1468229558448218118),(495,1121523315976560841),(500,127008761307271),(508,16443179189),(517,833258300241944710),(519,65289669010057027776749704),(524,9298244509318241714379),(526,12765628834200420605963),(527,262473514573395310948597170186),(528,2434149150677748454006948261855266),(536,2810231495336879599421086730613969561333317784),(545,132504641470601),(562,5111781294600513032167596247744543),(589,1026937277300465809),(605,240188176272918691969226989599),(607,1522279351851835410),(620,1058460275534053515),(621,1860030631871299598),(622,153824247165813226898073070772647151149090),(641,139104932921525),(643,12987052816778052313120),(658,1121521666105114777),(659,1026942225236975816),(662,2434178864865468816020628893401122),(664,1094493470600011923),(666,1121524415823896793),(670,15503868039),(672,72846340947973834312122568),(674,133055739748507),(692,623997044324478273213512941740),(693,136905506881717),(694,100953275877079429279244362),(695,1026942225773822109),(696,1139536065151606984),(701,1139536064882999453),(702,2744641),(704,1135030266232520860),(705,12987016787981636993041),(706,1135028616763613340),(709,1085473625417687185),(714,2535581007247682056356713288040480),(725,9334975834338937225364),(727,15705358563),(728,16242229475),(729,136355079839911),(730,557139818393957665187208216715),(749,127558852665510),(755,123709823779017),(756,13282196222757367775272),(758,9298244509318174605513),(764,1080992019110232232),(765,1117020816129196200),(766,1117024664621220008),(774,136904701575337),(777,130305752514731),(783,9298244509318174679241),(785,13577366650333038239821),(786,37783211921949166198521888),(787,2515288693821595332952751874785324),(788,1058442130840871051),(789,9335174030106943537182),(796,57491443542417847953778846112267059206),(797,1135039063399415980),(798,1080994218401956012),(799,1135037413930541228),(800,1135039063399211180),(822,16980525283),(824,1121529913650503881),(828,134704335896755),(839,16309223571),(840,13724936103172250435636),(841,1139547611231748312),(847,1117027414004367540),(848,1135041812513849524),(849,1135043461982617785),(853,224308426063974),(856,37783396411922745173442592),(857,986402681496150155),(859,13577348635934797013040),(861,7708187196958688130282974519984208),(862,1715924790516842528),(892,139104396050625),(893,8043492043707663343646),(894,981870484633411611),(895,9187568541327712297144),(897,14351864145614343323654),(898,1860046026913169450),(899,19948530510337430280814598),(900,702640713217089569),(901,2974049),(902,14942159955973048975366),(903,15089733908562725388294),(904,15089887040847405711394),(905,3023169),(906,1089990971155439762),(907,3547451),(908,9187505493132019638479),(909,3350797),(910,3481873),(911,3547409),(912,14497210503),(913,127007553347786),(914,3186967),(915,1089970077414260850),(917,2351385),(918,466995),(919,1121529912375025817),(920,3416349),(921,3514653),(922,3547421),(923,3023135),(927,3514655),(928,3547423),(929,1932097572362125344),(930,14794739135668052885538),(931,14499591248083033849922),(932,215512333041766),(933,222109402808422),(934,11806208973588706623517),(936,3187043),(937,12550717587),(938,15369625702),(939,9335174029561080512725),(940,8523422688884410425519),(942,4206235996807699521554),(943,3383611),(944,3416379),(946,8043483046404751335483),(947,3350845),(948,80273610948675),(953,3547457),(954,3187015),(955,8412728728488490205391),(956,3219811),(957,14647165200672710262850),(958,3219787),(959,14942313105852063088706),(960,15052993570294320398402),(961,3252597),(962,1445708812874612768),(963,117570471193471488694116358),(964,8892393620597372199057),(965,9335174032309725266120),(966,711649014735487006),(967,3023183),(969,3481935),(970,3514703),(972,3187027),(974,1035908187906162790),(979,1058460275534569670),(980,10551893412126692425745),(982,3514715),(984,1089951383434608754),(987,111225787599529900205940815),(989,3023201),(990,1080944184179867760),(992,702641815480746012),(993,1116972981198831736),(994,7969948304129068834952),(995,127008761258150),(996,3383655),(998,139104932790453),(999,126457931743375),(1000,37783101309053563100954672),(1001,3416427),(1002,32342381650910976496189482),(1006,2515296122368525333366585419956258),(1007,1053922586415644778),(1009,8523179473610791313542),(1010,1117027414004408500),(1011,3579064710499651502097),(1014,3416435),(1015,9187573055923462873301),(1016,297140974714950986839901093940),(1017,37782916796576830268604448),(1018,2842959),(1019,5111781311226121239412233716981960),(1020,11585118278274758623261),(1021,1026919683100868776),(1022,29319808829428677921341469),(1023,11806208973589243494429),(1024,1085489020191482032),(1025,106114684551229),(1027,1878069771338743868),(1028,24181431311140196295327758),(1032,12323397906179002335311),(1036,8929260079450714431662),(1037,1085495067505270953),(1055,684627416971264024),(1071,109411771653769707727052827),(1072,27808651491857247890653210),(1087,34156139261156903793066016),(1088,9335174027362191507637),(1103,1026944424058912928),(1104,1085492868750647503),(1106,837749804301860922),(1108,864771402066083904),(1109,1769543),(1111,927821796849270862),(1113,981864992377716826),(1115,1008886590141939808),(1116,7822338331537795268742),(1118,23879015370781403396653070),(1120,869297544769167533),(1122,87971600752655),(1124,104577987070891935062900751),(1126,8634116677870720508108),(1128,1135006073687965820),(1129,8892357584653729276111),(1133,9298280542513306992820),(1134,9298280542513911046313),(1135,34155991763780352463994912),(1136,34156139337730741036646417),(1138,1117024664487215311),(1142,1117024664621359281),(1229,133605361385670),(1230,864786795631353905),(1231,12322934001327489499206),(1232,125359158403281),(1233,113813011112078),(1234,3383583),(1235,2629919),(1236,9150621011629736509529),(1237,2842945),(1238,1292568831210160160),(1239,58491143595847221706868827276099977241),(1240,10551947470165694996502),(1241,5801383230797183359292692140400662),(1242,932357836364963985),(1243,1950155949793017888),(1244,1292568830941724704),(1245,8264979067335235330075),(1246,1094503917571219657),(1247,125358889861273),(1248,12986944725439260139551),(1249,8486484160886587252763),(1250,2892063),(1251,8855473062466563088465),(1252,8855148803293056737310),(1253,788217906391629963),(1254,2028448957264014187371642338213922),(1255,126455783997574),(1256,106113609998385),(1257,101164868780166),(1258,127008895525006),(1259,8523422702080093708430),(1260,3481963),(1261,1058448728514674830),(1262,8855419025868775497821),(1263,8855139778499468304443),(1264,623997044324487280414646984908),(1265,10551947470165694996494),(1266,86441775180659589822799886),(1267,1008911880251637793),(1268,981898531575742554),(1269,123706803478673),(1270,8634058125577939419334),(1271,12765561280206010277917),(1272,309514329630138468605683433504),(1273,11806479192865622130736),(1274,14020088512500382261301),(1275,132506722082992),(1276,15503917191),(1277,1712329),(1278,72846267160992591470190726),(1279,19647258443765338347929626),(1280,127558852821167),(1281,136904768422041),(1282,19647258394216945615552526),(1283,3121505),(1284,1085491219751624864),(1285,1121515068766748853),(1286,9297875165764312416380),(1287,1103507267192979656),(1288,3514721),(1289,12349300883),(1290,1445708812874547232),(1291,29319845686888028321480733),(1292,132504104542368),(1293,1085491219751575712),(1294,1292586425543950368),(1295,3121473),(1296,3383643),(1297,2892123),(1298,2842939),(1299,1292566082363932698),(1300,3121499),(1301,1134987379708313724),(1302,981872139538481230),(1303,1008893737302753358),(1304,869298093920985248),(1305,15503605935),(1306,103915594293390),(1307,3416445),(1308,136905573728409),(1309,9187573047676186017939),(1310,8855450584058294812829),(1311,932341891634380959),(1312,14315123807345938333762),(1313,1139547611231617208),(1314,29319845722916825407553568),(1315,14698610835),(1316,9799024774),(1317,1058448728581857446),(1318,113809252556943),(1319,96217939001483),(1320,102816082550923),(1321,113811198828698),(1322,136355683762240),(1323,1085473625686343855),(1324,120407261962387),(1325,3383631),(1326,2892111),(1327,29319698112943135964528654),(1328,3416411),(1329,9335174030110500782264),(1330,9298244509318241714380),(1331,24181431293125797785845777),(1332,1085473625686253728),(1333,1139543209829310624),(1334,127558852591791),(1335,14020088505352482938909),(1336,127005338452110),(1337,14020088509201847386163),(1338,1134992872366907451),(1339,8486340029205837258813),(1340,8929061886975671803965),(1341,6369384770448288444354576615989274),(1342,19647110820264355939139598),(1343,125358218264711),(1344,7637740263871517638790),(1345,842269899086741643),(1346,932347939015483531),(1347,1085495067303862445),(1348,936862535503929483),(1349,14497259667),(1350,14295441555),(1351,74962293209726508034556072),(1352,106114617516174),(1353,8486340030308973068315),(1354,16711983288),(1355,12550865043),(1356,132505715417264),(1357,72543814295617704243101838),(1358,3481969),(1359,1135030266030686301),(1360,1080987070167130256),(1361,3383659),(1362,70730204160228680669446282),(1363,76171219020309195453202601),(1364,309517654212968340240143351840),(1365,87971601817747),(1366,1135037413930401964),(1367,1855518784631537696),(1368,19647258443769736931311642),(1369,720663362090967179),(1370,7708108003858232444792497196466208),(1371,8265127720761850642528),(1372,123617277192009961460531234),(1373,8633913992245169733770),(1374,623994624701744423106663227548),(1375,76171218835662161023672476),(1376,132505044336841),(1377,3121467),(1378,113810192195719),(1379,96218677321870),(1380,34458075586179676921987090),(1381,1085491220020134095),(1382,14832828629),(1383,14020088508102268911676),(1384,1507379),(1385,1026944424193155276),(1386,127008760782983),(1387,126457931743366),(1388,14497210569),(1389,15101190345),(1390,13577366650333239574576),(1391,127007486197902),(1392,1026937277166223559),(1393,1026944424931451080),(1394,7084252354570109820987),(1395,14094229639),(1396,125359158345932),(1397,16711999689),(1398,936862535503962271),(1399,11843372707404541722672),(1400,792729752087675019),(1401,8855301946026721869968),(1402,74962293209726508034818248),(1403,125359426838732),(1404,1026934526239301767),(1405,1013430876397363357),(1406,1121521666642092236),(1407,1116998273120706712),(1408,4464548965583463874585),(1409,76171514204269013838266580),(1410,136903694680169),(1411,75264635363109006095352008),(1412,1810645),(1413,133053390569618),(1414,1035948324644085894),(1415,106115020226720),(1416,16308986022),(1417,123709555318944),(1418,1950091627960090650),(1419,13577312604388663763017),(1420,125358017396889),(1421,136905573990569),(1422,1720521),(1423,5111783787408652626005325860470984),(1424,869290945081884715),(1425,123615100291544634567647238),(1426,2842911),(1427,1013430876196315281),(1428,4612172457219889520669),(1429,16711950546),(1430,11806479192865420607517),(1431,114859759342597481028821024),(1432,1008905284121591904),(1433,34155733486843123370377230),(1434,13356005721448725102666),(1435,109413823348873),(1436,1121528813870252208),(1437,11806479192865622130720),(1438,264946977058585753522872246294),(1439,1026944424662892697),(1440,123616834470152191827386402),(1441,76171219020335037466517712),(1442,8892375597952793968813),(1443,34458075464564892649193490),(1444,29319698112917294823981070),(1445,9187573055923462799573),(1446,10551803340134145040406),(1447,5756068777307792465944),(1448,15503868111),(1449,12765709902292852490266),(1450,114363102093451),(1451,1562802403186245664),(1452,29319845736440270149648410),(1453,1026942225639629000),(1454,87421443252366),(1455,29319698112943136233275424),(1456,13577312604388730871887),(1457,37781330205425513064038426),(1458,16309223637),(1459,132506655146153),(1460,122408351372412926619615298),(1461,851739018086828855079337123847),(1462,113810125045899),(1463,309517654212968340240143417392),(1464,124526997282158517313830944),(1465,9187577559523492823249),(1466,1013428677374058641),(1467,15975443353523779272733),(1468,1026944424931295389),(1469,106114483200145),(1470,309519165813032273038830600224),(1471,8412728726288929980573),(1472,11806208973589042167833),(1473,136901546549337),(1474,1035941177416278200),(1475,136904768684201),(1476,75264635363109006095425736),(1477,136904298954960),(1478,4612208486017445355549),(1479,127008761127081),(1480,136904701657257),(1481,1562802403186180128),(1482,130307229155533),(1483,11879653542),(1484,1094501717541298383),(1485,1121523315976634537),(1486,136902151209120),(1487,8892357587952868163744),(1488,1121530463808970968),(1489,34155991687204313848217632),(1490,16711688358),(1491,133056410632327),(1492,1855536378965262368),(1493,96768768655403),(1494,62870046267194771252543623),(1495,1508741613055508512),(1496,1080992019110232231),(1497,76171514204273412018733236),(1498,114857140314817161924935740),(1499,792729752825897095),(1500,12765561280205473407007),(1501,1013428677173059743),(1502,3579082724901046706193),(1503,1085463728873414798),(1504,15101239506),(1505,127008090243279),(1506,4612203982417885093917),(1507,1121528814205984976),(1508,123708816728209),(1509,136905573990593),(1510,104576695564619044209549341),(1511,1085463729074946190),(1512,932356186829086859),(1513,34458075581661781965504552),(1514,1441249191900184608),(1515,282280554205720108030715330578),(1516,16174817457),(1517,24181431311140196295327761),(1518,981886983818403975),(1519,34155069322960886986653713),(1520,1085463728604979342),(1521,12765709898993713274909),(1522,132505111232621),(1523,1044962122311000233),(1524,11806479192865622065184),(1525,1589821252104241226),(1526,19647258430245742634549270),(1527,34156139369251542462447686),(1528,106115489857585),(1529,792729753094414482),(1530,87971601719431),(1531,123705729687694),(1532,1139547610493419733),(1533,29319845736440270149992480),(1534,13577366650333239771216),(1535,1769555),(1536,16443441365),(1537,1103508916796039375),(1538,544757697290793403921059741836),(1539,1720391),(1540,14094033031),(1541,7383693401798483610300883088785451),(1542,1085492869623152800),(1543,29319698112943136232964110),(1544,1932097572630626384),(1545,75264524628591471362441389),(1546,11806353092076122865689),(1547,15503917257),(1548,12766119727110164136007),(1549,132506655146185),(1550,1558361475721682970),(1551,9335174030111171870889),(1552,136904701657289),(1553,7139962835959599199243041569120286),(1554,1441253589946695712),(1555,132506990485680),(1556,623997044361353740367232049351),(1557,15503999111),(1558,136904500256972),(1559,869291496448450713),(1560,34156139261164601313984526),(1561,136902151209136),(1562,869287647553724561),(1563,972870438983245969),(1564,1589839395187032124),(1565,37782916796570231252451357),(1566,106115020071065),(1567,869295895300276381),(1568,14496686215),(1569,118757994520711),(1570,76171514204269013838307544),(1571,623997044361412295409798979800),(1572,9298280542513911234761),(1573,869295894964723857),(1574,10551947455322220896270),(1575,9150670557827942441133),(1576,8265082710607321956496),(1577,136904298832075),(1578,128108608553144),(1579,136904701575321),(1580,1089990970752680082),(1581,75263897245618936652988560),(1582,8633913992245169840270),(1583,309519165923712737481087778833),(1584,15503655087),(1585,788210208669253766),(1586,8043465016613079097377),(1587,11806208973588706598929),(1588,127008761307302),(1589,1040456872476901575),(1590,13289087122),(1591,15369437304),(1592,72543814313632103021019278),(1593,936862535705018507),(1594,15638134985),(1595,1908937),(1596,14496981139),(1597,14832803987),(1598,9298244509316563935374),(1599,1121528813870399654),(1600,584376614251204040031361687691),(1601,1121517817747382456),(1602,13577312602188029493265),(1603,15772115115),(1604,106114214731921),(1605,12987070831177165439005),(1606,133606300934345),(1607,69521647212432485109850214),(1608,68915892971992665942253714),(1609,837768498281513018),(1610,96218006151303),(1611,1562793056464879630),(1612,8412526042313250930856),(1613,810742502202261534),(1614,1661872248267030542),(1615,864790096045736000),(1616,7084337941660231131200),(1617,9298244509318241452204),(1618,815247750492995727),(1619,8892118868581690892434),(1620,864778549428609088),(1621,7084391984856363483200),(1622,1094503917638443174),(1623,101716571013289),(1624,87421443252359),(1625,91270203826323),(1626,6862977020473640075402),(1627,1080977169931051089),(1628,1121502421430018193),(1629,8264857502583775559738),(1630,115462546514055),(1631,73450028905343130795131018),(1632,537324012315302589081849135248),(1633,7748560344300135768202),(1634,9298167940976811344081),(1635,136355080093864),(1636,75264524628598618456662192),(1637,623994928445985477490598428826),(1638,8265123232005697019962),(1639,12322906976431257542726),(1640,12322906976431257542670),(1641,1094501167113855110),(1642,102815075917971),(1643,788217355763310608),(1644,1089990967799464071),(1645,96217939001479),(1646,11946811527),(1647,9187532497135450030186),(1648,1026936727209050259),(1649,564566853982301698837080866956),(1650,118757927370887),(1651,62266099893248066233385094),(1652,76170628652458287555674268),(1653,8633787863964255625246),(1654,36574175493945280184918033),(1655,1040455770549117063),(1656,127558852501670),(1657,1026944424327389329),(1658,8892141388779454971934),(1659,1062978720112394410),(1660,9187577558973266985127),(1661,8265100726655300206736),(1662,12987016787981905813536),(1663,8892141388778314014750),(1664,7969898751338826858641),(1665,76171219020334487710736585),(1666,1121528814205984944),(1667,12765628834750780792858),(1668,136905372663977),(1669,1121528812326559913),(1670,1085466478122352670),(1671,8892357587952868196564),(1672,1085492868750647441),(1673,9039918025895102906524),(1674,599232500292505204447992463560),(1675,131957033476281),(1676,9298140884736309698590),(1677,8043694749126906568850),(1678,1013423729169260689),(1679,932349038459986065),(1680,9335151509361906786461),(1681,14496882823),(1682,1117024664621293736),(1683,74962293182682366792278184),(1684,136904768684225),(1685,106114684625056),(1686,1089987120784113843),(1687,41875732786451682386022610691887317136),(1688,9298212923638247186507),(1689,134702523916454),(1690,1139516820946280621),(1691,96768768655499),(1692,8892357587951592669337),(1693,8892199937224012447774),(1694,129203220398110),(1695,129203220455454),(1696,74962256293718159898493070),(1697,102815008669830),(1698,9298280541963685331113),(1699,136903292166328),(1700,75264044959197960802336949),(1701,1085496714558021774),(1702,16711803081),(1703,1080994218401956011),(1704,9298167906338033598497),(1705,1089973376150290567),(1706,37783211921949165929889821),(1707,18112759891526742782501747786997104674),(1708,1026919682899542184),(1709,1121530463808970936),(1710,139101174407344),(1711,76472970675214403706912936),(1712,8744810635517526139046),(1713,133605361328329),(1714,5111781311226231937892171847663784),(1715,37782916841612276182507549),(1716,126457662718035),(1717,16175112368),(1718,1035946675377078406),(1719,15385147569556775731260),(1720,1012654900665982928595003260938),(1721,1121530463741477039),(1722,16308813971),(1723,73449327879534231757643840),(1724,601696894136758918143689146432),(1725,7084252339176946802713),(1726,792729752087707787),(1727,16242204843),(1728,9150666051479267508390),(1729,101165808476307),(1730,720663362090942603),(1731,72543851184605551442641040),(1732,869295895300268189),(1733,101166815002762),(1734,1121523863249158325),(1735,8265069165717538734161),(1736,7637740263321761865758),(1737,136904768422069),(1738,564555066033151200969620537478),(1739,4624899479266078854838976766886022),(1740,1116991675178483832),(1741,869296444787777656),(1742,932346289680801930),(1743,16309338339),(1744,12765628834200420999194),(1745,13355924648408021327914),(1746,9298244509318241714317),(1747,9298023757610624966720),(1748,1058442681200779430),(1749,596758433196655324194147631256),(1750,62871780364736984255660168),(1751,1026944424931434653),(1752,8486204904174586142811),(1753,124806650757288),(1754,1026923531391565992),(1755,1026919682631073959),(1756,1135041812513841332),(1757,8929151952371149840465),(1758,9150566931049000927325),(1759,41875732793879927379801613684080050376),(1760,16309248216),(1761,842272647530389643),(1762,6936818042713054355603),(1763,18777373889419200718953653516160606242),(1764,12349202567),(1765,136903225057464),(1766,1135041812513882292),(1767,716155913233326104),(1768,1053941280395296874),(1769,1026919682631098536),(1770,927840490828922958),(1771,136354475171936),(1772,86446239585456102966550542),(1773,711654509138894875),(1774,136354072518746),(1775,1008885483583037465),(1776,477896845173195353846318374943),(1777,1035926881885814886),(1778,869298093987979409),(1779,1135043461982658745),(1780,16711983320),(1781,1085463728873529489),(1782,6936696433977169379421),(1783,111234162421339913628229664),(1784,123315045737123898500644930),(1785,8215316761691995404733564278341698),(1786,12766061180315008196639),(1787,12987485162342346924063),(1788,14020088512500382269497),(1789,788217906391629969),(1790,1058442681200525451),(1791,842269899086766219),(1792,106390084321065885076029457),(1793,932341891634380939),(1794,20771215915288153484462596383238602758),(1795,70729798237268071574225031),(1796,113811266068615),(1797,1121530462734844057),(1798,623997044324487282614945054891),(1799,1085497267669303441),(1800,1866207010990629628061817726304287),(1801,1013428677307007121),(1802,8412728726285708402833),(1803,8412728695499181465745),(1804,113811198828571),(1805,96218677100593),(1806,7708172341677700124820318760296474),(1807,75264598474125008059506897),(1808,1072109273213833035960054702106),(1809,1121502422235340957),(1810,8412728726838752960665),(1811,12765583798204147130397),(1812,11584825526706189361181),(1813,9187564041576979857568),(1814,911198831169941729039459557424),(1815,29319808793399880902377501),(1816,1026944424863801489),(1817,15975236169797300600849),(1818,8892357585753643548848),(1819,75264524628598617919791264),(1820,9187505493131415257245),(1821,76473745672688417816322255),(1822,9335079445721628868768),(1823,63145348290970494991996903881989120026),(1824,104576031414278396255363103),(1825,297135835857880420980431011864),(1826,75264524628591469214933137),(1827,72845418363038630533013646),(1828,127008761045097),(1829,5111783787408652626005323712716967),(1830,1414231442091106330),(1831,455589439917763151975300726815),(1832,12349464745),(1833,8633913992795529773222),(1834,76473745650164369412497576),(1835,15503581241),(1836,9187505493132220924064),(1837,16711688370),(1838,9298276025712023183453),(1839,12550774955),(1840,11812520078),(1841,11812552870),(1842,11409866894),(1843,932341341543014539),(1844,66497856824778177679360139),(1845,14020088509750865256508),(1846,1121528813870096557),(1847,15503540366),(1848,932341341542989959),(1849,833262149673730190),(1850,1121528812259319953),(1851,788225053955334286),(1852,842269349196734606),(1853,96218610016398),(1854,96218610188430),(1855,11745435790),(1856,534854176828936406932898594952),(1857,1026921882191233192),(1858,264946674384368444856428871694),(1859,34156139369260889183739936),(1860,9298239962829606625341),(1861,8855419025868774957083),(1862,15975290212992829071374),(1863,8043708243427744768027),(1864,15503655081),(1865,1359929),(1866,1121528813870317752),(1867,76472675437228434505547921),(1868,66498483964537087903039633),(1869,1139547609419653304),(1870,321263112565330333312722423503567937839244),(1871,6789217058629136621704),(1872,1035941177416278155),(1873,136355683876942),(1874,16308936857),(1875,62870046285209169762017416),(1876,8855491110951476633678),(1877,810742502202245148),(1878,136354878177310),(1879,1080962878159519856),(1880,539769061058762446553242501160),(1881,7084252339176946802719),(1882,7084252339178893434944),(1883,9335174030110903369933),(1884,1026919682966642856),(1885,309517351944682983435171766286),(1886,29319808793381737081315342),(1887,111225787599529899735777297),(1888,128658296430698),(1889,15200680128819680215100),(1890,864774697848676383),(1891,711652310518341665),(1892,981883686357368922),(1893,871584749913088801011032358944),(1894,810742502202146832),(1895,136354878406714),(1896,9298275991627162722397),(1897,7121253957702868148336),(1898,711652313672720417),(1899,9298240005716868702286),(1900,8855139800492855271457),(1901,940910601039015841510602686524),(1902,465519862336850895076083253388),(1903,133056343572544),(1904,7600927850414807457873),(1905,6789212565475876470904),(1906,16443416786),(1907,126457931743416),(1908,9298140900131283918875),(1909,7140022271288908865569117855547409),(1910,16242229369),(1911,16644980966),(1912,8117553796212875042955),(1913,136355683368976),(1914,8929151952371149709393),(1915,136355684155504),(1916,15503728809),(1917,136355548913776),(1918,131956831314032),(1919,133057014972528),(1920,133054732230734),(1921,133056343687246),(1922,1117015867118993560),(1923,72846414748459278496555184),(1924,15436914809),(1925,940906973449409311594649436220),(1926,87971601727633),(1927,1094501715057696903),(1928,136354878668890),(1929,136355146186855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457007,get4 s2457007 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457007 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31406584070071 0x29a61c78a689e2b 0x1f8e0d087e30349 0x364200dc01b0169) (w 0xb6476940b58142 0x340e1e48d029b23 0x2aca647c969191d 0xce46c94ab383aa)) (q (w 0x23761c688dc9b27 0xa0a547cd6b151d 0x16dc21042838792 0x16de26f8d868843) (w 0x3322132c20704c9 0x16e43134cc9878e 0x361e0f38e168c4f 0xf22dcc5b90fb9))) (q (q (w 0x8ac609403d8362 0x304e1158e448fbb 0x15a270bca951c95 0xf2469c45699ad6) (w 0xa0e20182829a73 0x38d25b7c37516dd 0xb5c6094e359ad6 0xc260e483089827)) (q (w 0x117a722c1b11d79 0xf1c67d4e4b890a 0x5ac66c8d4299f7 0x8c62c4cd98336) (w 0xa3c6e94c599812 0x3b4e31986589d7b 0x3b9a695c2d91a55 0x2922696c3251a5a)))) (q (q (q (w 0x6940278d831b92 0x18744ae4d838342 0x3c660a0887a9e2f 0x20ea78dc1b31029) (w 0x6ac43d4b4f969e 0x6ac43a4f1d913a 0xb4c6cc4f1f912e 0x34ac1d783b1066a)) (q (w 0xe141c187269e43 0xe161c58d988707 0x33cc59fcb3f0b49 0x38c671885610ac6) (w 0x3c6e5a781ab1e35 0x148e2d08523173d 0x252a5cfc3111cb5 0x292a72dc8710282))) (q (q (w 0xbe41084a4b846a 0x3c9611e8d809e47 0x2a3a793cc61002d 0x3b443f94a8f9aca) (w 0xda3f9c9631332 0xcd41d744438886 0x3c942de8db30eb2 0x308a3acc2c1058e)) (q (w 0x163a611c1f703ba 0xb344014d658aa2 0x3ca635389849007 0xebc16382c10709) (w 0xe3c51843858766 0x2afc6938a8e9463 0x394a693c2cf14ae 0x94e6518a8f04a6))))) (q (q (q (q (w 0xca2653cd75194d 0x3c3e11e82ab1e1e 0xe3c1294f2b859e 0x5c1678a571a4e) (w 0x2152693c6d90dba 0x3c7442d4f1f9e3e 0x3cbe2db84ce9e5b 0x2732798c6dd1ddd)) (q (w 0x39324e6c5e30bc2 0x1b6c4a54f338276 0x3cde53785591e6b 0x21444168ced12b5) (w 0x33b60f481ed03e2 0x323a79ccc8f002d 0x323e35380170782 0x1b6c4ad85511295))) (q (q (w 0x3cdc567887103e2 0x2a4c7264f3b8c3a 0x26a279ec8fd03ca 0x30ec64589c703e6) (w 0x23f44388f3d12b6 0x160c4ad41f38352 0x7b40f889a9105a 0x1c5c50881f303d2)) (q (w 0xdb479d880f101a 0x323c1d983ad0352 0x261447e897d0c3a 0x7ce7778f310d4e) (w 0x7cc647c6a712fd 0xcd43538f3883e7 0x281c6454f3983e6 0x37cc10d4f3b9e6e)))) (q (q (q (w 0x19144fa86af0bca 0x1ee43da8a9d146e 0x271c77582b50576 0x21c467681ed105a) (w 0x22ec4ad89a91e76 0x6a43538967124a 0x203c71088e2856b 0x224c54983791e6e)) (q (w 0xad40f881e510e2 0x187435388fd0352 0x26a40e18f3a856b 0x344a2f2c85112b6) (w 0x12e434186a309d2 0x13a63fc89ef05d6 0x179436d894b0ab2 0x203c40287171442))) (q (q (w 0x378c1c788711e6e 0x25f430e82b50762 0x3ce4353898511fa 0xcd47778f310b5e) (w 0x323c0f9833b067a 0x29bc36d8dbc83e7 0xe1400b42b590f2 0x179636d8952870b)) (q (w 0x6a40f889631c02 0x36645bd88351332 0xd7a351c3350676 0x376c471c2a904be) (w 0xb340f0809312a6 0x3b2c24788350db6 0x26447688c3b11d6 0x24144cc887906f2)))))) (q (q (q (q (q (w 0x3ccc44d49a98352 0xde44d4896303ca 0x26a6482899910f2 0x308c175846512c5) (w 0x6a44d4832503ee 0x3d2232c9911332 0x36f44a98859037e 0x3a9413088350412)) (q (w 0xb342f183010db6 0x191c1cd835f06ba 0xabc148813b11d6 0x360c1d783b31136) (w 0xde44ba865f08ca 0x203c38b873510f2 0x2034508880b153a 0x26444c5861d056a))) (q (q (w 0x192232c999120a 0x11d441a868f011a 0x30ec24785011d96 0x26444b187f31da2) (w 0xcf44cc887906f2 0x6a419a833b1b32 0x29ec47540658756 0x1940f2889b0276)) (q (w 0x262c30e81a90756 0x266443c83791322 0x347c7904065920a 0x123c4758ecb106a) (w 0x266476881c31876 0x23642c88791322 0x1b6c6de84e912a5 0x3664032808d12c6)))) (q (q (q (w 0x119419a833d0676 0x1d0438b8a211422 0xad44078805101a 0x262c30e890510f2) (w 0x26ba032c9991322 0x23843f486db1422 0x266430e82af15ba 0x2364c88835091e)) (q (w 0xad656785510bc9 0xe3c1c58e511b31 0x2164475808d075a 0x7c40f681e912c6) (w 0x1dfa046c3850352 0x1054375853909ae 0x2cd410d85510296 0xaec2e3837712a6))) (q (q (w 0x2c5c32282b50db6 0x2a8c54e8a371c5a 0x1ee43da848f1442 0x1a8c4b1889b0f66) (w 0x24b446581f103ae 0x26444c5861d12ea 0x2dec41a827b1332 0x86e19a833b1b32)) (q (w 0x86c1d88d9b002d 0xcd419d8d99071e 0x24144c58065011a 0x16bc77781f31306) (w 0xa8423740659e62 0x1b64777408d99ee 0xeb2032c06503e7 0x5a10dc38f0582))))) (q (q (q (q (w 0xcec63042b59462 0x31821c2cf250577 0xde471443ab8756 0x105633e8328875b) (w 0x12946798af70059 0x1c65f8c08805b 0x379c3414465809e 0x1a3c17e84ff0ba6)) (q (w 0x119452484cd1966 0x11960d081a5009e 0x129627e8b1318d5 0x185c15383ab0eb1) (w 0x8f415d8f25045e 0x3c9420a801700ca 0x19400b823d0576 0xeae2808bfe80cb))) (q (q (w 0xeca20ac335187d 0xcec55e44e9867a 0xcec72845d3844a 0x130c77286828bc7) (w 0x331c32d89fb07a2 0x313c31a8d610642 0x349c2d782530676 0x35ac77786d90dba)) (q (w 0x94e0328017059e 0x2b5405281e50861 0x2d4219dcd7f18d2 0x83c0528431899a) (w 0x2e419d8f2b194e 0x9b414586590762 0xcf464c8ebd04d2 0x34dc15d8c61066a)))) (q (q (q (w 0x94c11e82a70556 0x19400b82cf1ad6 0x21740df881680cb 0x3bba129cf1b169e) (w 0xcd603282bb8da2 0xcee4ad86a712c5 0x341a322cc8f1321 0x5042a98cfd1446)) (q (w 0x1b4411783848d47 0x19419a86d3002e 0x1d6667d8f04870b 0x29419481e501e2) (w 0x87c19e80b908d2 0xc9c5358ed30046 0x32642ee8d370556 0x5c167823d1aba))) (q (q (w 0x1be477c822f0b7e 0xcd436983850da2 0x27144f1406580ca 0x8d469b43359c02) (w 0x1fa60428dfc870b 0x1fce154828d1e29 0x23867628ec71109 0x335a4d4c1cd103d)) (q (w 0x210a4d7cca103a2 0x6824e2c8ef039e 0xa5432049f583aa 0x2641548cf708de) (w 0x3cd2320c273085a 0xdd45808a318aa2 0x1a9c4c2891310a2 0x3cc477780651d9e))))))) (q (q (q (q (q (q (w 0x29ee0478b5c94d7 0x1af62a886bd1cd5 0x2af619480f11615 0x1ac25a7c6a71225) (w 0x3b3c1ba86a71462 0x2d7653d88929463 0x7440de86a7105a 0x308c5188f289847)) (q (w 0x3cc47778017169e 0x1ef2518c06514d6 0x23c1014a6b9566 0x136604384d89847) (w 0x4aa4d4c9a91089 0x3a61fc0ff03ce 0x15ec74b818b0726 0x313e07f8033006a))) (q (q (w 0x2212647c1a90349 0x140427c4ca19d66 0x32fe0b28a48994f 0x14ec29c84d7083d) (w 0x13440898f04883f 0x1e7c39484bf0222 0x5406e870f0006 0x12e43a089b113c6)) (q (w 0x161c2c78b590f7e 0x3ad448644d18296 0x28c43688eec96b3 0x7240de885c9463) (w 0x6f44444ca19942 0x6f44494cc79216 0x36844854ced9226 0x1e32689c915121a)))) (q (q (q (w 0x238a68fc8a9037a 0x28c447548e38e2e 0x24b446584d09a4f 0x134644d8953120a) (w 0xf44510842716e1 0x12e426183dd0a72 0x134428084f909fa 0x226c0a5803b12ee)) (q (w 0x2732268c953120a 0xe94325837106de 0x1b444cc49cd953a 0x69c268855116e3) (w 0x3bbc7988d270132 0x28c44a989830d52 0x288460e8ad69abb 0x262a60eccfd0f66))) (q (q (w 0x104420b805b04e6 0x2b5c03184b90a7e 0x1f9c3d988351442 0x1cf26ccc9410b26) (w 0x27364d2876b139a 0x366e2848b811b8d 0x32c6e3c3fb07d9 0x366c42c81e709fa)) (q (w 0xabc15e883500c6 0x232c4d2876b139a 0x120c4c18975125a 0x14326cdc5011282) (w 0x1e043d1870f021a 0x13f41f683ef0e8e 0x366c4d989e30102 0x24b44658d990a02))))) (q (q (q (q (w 0xec032891b12ea 0x21e42a6854f0906 0x25040a58c1d0aa6 0x349c527889b1aba) (w 0x254c4c88f31120a 0xaf44e647a39462 0x1d404289e3106a 0x30742a7854d0f46)) (q (w 0x35744a084830296 0x25d449688cb12a6 0x19448d89831322 0x293c44d8f31120a) (w 0x3bbc36d8a311a4e 0xc6409383528f47 0x1a3c19480f3046a 0x3ce17e84cd00f2))) (q (q (w 0x349c3d187c31dde 0x2502093ca3100ca 0xabc50b47a3983a 0x250457684750552) (w 0x55443c88eb0d46 0x13c02b80651236 0x1e8a4d9c90500aa 0x13c4c589b309a2)) (q (w 0x3cc44a986a91dde 0x260c4c88127026a 0x1e8e77786d91462 0x26623fac7f5199d) (w 0x254c3d185510576 0x1b6c77742bb9462 0x1b446f342bb8576 0x3bbc6cf87a38d06)))) (q (q (q (w 0x3bc07684f9064a 0x28c409382bb0f86 0x2aac55987c2824f 0x6f443c88351136) (w 0x49c0d481c903a2 0x49e0328a311236 0x133c1e384df1ad9 0x137e02c8a888577)) (q (w 0x5a4d9c085177d 0x1a9c4a549cd84de 0xaee15d8ad69513 0x30762a883750d61) (w 0x2bd21c2c2cb0709 0x11ac1e283cd0896 0x3cc52449ed93da 0x8d41534d5d9dde))) (q (q (w 0x234c2374d6d8596 0x3666078832491a7 0x1c02469c09911a5 0x26dc3df4d9b8726) (w 0x32fe0b48cbe936f 0x10ba3d1c7a30649 0x73c4094d9f88ce 0x6f464f4de783a2)) (q (w 0x33fe2c389e719fe 0x207a6f9c1c90f81 0x71e3848865038e 0x1c2644881bd1221) (w 0x28c43e18a4f1a4d 0x2c6ae8d269bfb 0x1aca6fec0651bfa 0x26426846b38942)))))) (q (q (q (q (q (w 0x134632f889b037a 0x97c3d489b31069 0x105c3d788610e82 0x262a710c14b1a0e) (w 0x13444a08e210db2 0x226c0de89530aa2 0x2414368899906ea 0x49c51880651236)) (q (w 0x349c77786dd0db6 0x13466fe8a310f86 0x1d8c1d1872d06b9 0x1946ae472d8ee2) (w 0x134669384d10016 0x2122693c23b1c0d 0xd9c1944d5d836a 0x31660038c5886cf))) (q (q (w 0x2e226fec05308e1 0x130c5694e078d2a 0x2b4a710c49102e2 0x37a2569cadb19c2) (w 0x16fc20c4ce18a2e 0xd143e247f78fee 0x16fc2e086528f8b 0x38b631f86589c53)) (q (w 0x13f433f85d10651 0x1542a44e9789f2 0x2e3c7484eb39576 0x2eae1578baa9d23) (w 0xf42382c25f0e09 0x3ad628b851512ee 0x233639184491199 0x317a6dfcdbf160d)))) (q (q (q (w 0x7144094ecb890e 0x3b4e2a281a09da3 0x3b960e081cb1029 0x2152768ced11071) (w 0x1f42775c8310396 0xf8c27b47d1857a 0x35be6b7876c9ddb 0x4277cc37f159d)) (q (w 0x31ac4cd4f058396 0xcac342862498d7 0x241a78ac6cf0d8e 0x218c47f89011df2) (w 0x3c6e28c85a09df3 0x3c8627084eb0d05 0x3cae0b181670f79 0x13842758bc31711))) (q (q (w 0x2072799c5171bd2 0x274456e4f35857a 0x3ce64b783d09e6f 0x422389c7130741) (w 0x39bc1f64f3b81d6 0x13340b9800500aa 0x66c2c284f909fa 0x1b7436885a503b2)) (q (w 0x33a463d81729e7b 0x3cfe01188b899d3 0xabc7a0c2a9002d 0x3b467728ed09e87) (w 0x3b9642181c110c5 0x13f27a2c04f0349 0x54c0d289fb1e7e 0x11342cd8ce90ae6))))) (q (q (q (q (w 0x1fd63fa8d0699d3 0x26344a18d0712a9 0x1b447a28ce89e7f 0x33a679e859b0dba) (w 0xfec363867309e9 0x318c00b4f3d880a 0x1a3c6728a489e8b 0x3c644aa4ce599d2)) (q (w 0x161452780289e33 0xa4c17440298da2 0xd7c3af8aae9e8f 0x3c2e785894c955f) (w 0xa66728ce90051 0x298479f85391e15 0x272c00b4f49946e 0x339401481d91e97))) (q (q (w 0x358432c402999d2 0x1e6c122874499cb 0x2fa4597827d0b76 0xe8c37784d7097e) (w 0x33a655d80168e8b 0x24746b0c61d1acd 0x219448689151216 0x358444b4d67922e)) (q (w 0x222c444889510ba 0x81c07187449e9b 0x29d41af8f4906ba 0x26943b58a370ec2) (w 0x3d3437e8dd90e72 0x3d2429c8764840f 0x34dc00b476594c2 0x19fc2d983289e9f)))) (q (q (q (w 0xca27a8c4f909fa 0x13e4524867f1a46 0x29d455a4f538d1e 0x26943b58739146e) (w 0x19fc51983ec956b 0x1427c84fd002e 0x161636885851ea6 0x3d560dc81af1029)) (q (w 0x214c4248d611095 0x35867a681ab1e3e 0x225c40b8ecb1109 0x14e278fc889112a) (w 0x2f7c41b4f578296 0x20da7acc1a903de 0x33cc22f8f5b80fa 0x1e4c7ac85a508ea))) (q (q (w 0x105c0a5853b0f56 0x26344a189551326 0x24e27acc97b113a 0x2de27aec9410d4e) (w 0x166c7148b4318ee 0x1f464b8d069ebf 0x25ac415814b082e 0x12bc4a489371122)) (q (w 0x16927b0c4750246 0x15cc2a58f611ebe 0x20ac76589109ebf 0x2dfc79c893712d6) (w 0xaf41998b6e9ec3 0x208c4a0890b1092 0x2b3a5b7cea9127a 0x20bc418881f06ea)))))))) (q (q (q (q (q (q (q (w 0x28843a088050f52 0x13e425c8f570f5e 0x3b2c4864f638296 0x3d8c4a68825129e) (w 0x31dc3634f6396de 0x3d847b184f90ce6 0x7c40f581ef1e3e 0x15cc2a581a90b36)) (q (w 0xa42c28f5f0aee 0x2de278fc6d10db2 0x12d27b0c89113f6 0xdd476144b593f6) (w 0x19468389111442 0x37a44b5896f0296 0x12d46798949126e 0x152c78f85a51ec2))) (q (q (w 0x16147af85770ae6 0x3d6436886d90052 0x1b64368854b1ebe 0x3c7e2c285730052) (w 0x340c5a185f51d9d 0x23ec5bc85730246 0x121c64e8adc9eb3 0x23bc40e82bd00fa)) (q (w 0x3b3a64ec1f103de 0x3cf427a867b0baa 0x32742d2840507f6 0x2de420b8f591202) (w 0x23d447988ff120e 0x161478f88fb1106 0x1b7436c86d10052 0x20bc24289f08053)))) (q (q (q (w 0xfb22c2c95d122a 0x17560d384fd1882 0x118a33dccfb1989 0x232652d8a211192) (w 0xca40aa8d230419 0x29ec00b4c9d8baa 0xdd45808849198b 0x2c06499890b1282)) (q (w 0x38b653482df1c59 0x2b362268acd0afd 0x296c5108c19199d 0x1a3c5154c19882e) (w 0x5a78fcab31886 0x3d663ee8f3d858a 0x15ac27c800d09c2 0x2d0c7a98f510bee))) (q (q (w 0x1b44014867b1c52 0x377c446467b8db2 0x2cc26efced5109a 0x377c61e8d3b1bc2) (w 0x331c4994d3b85b6 0x25740de8914998f 0x37860de890c9bbf 0x1fd276ac2d1002d)) (q (w 0x138460947f58296 0x17dc2b584f9001a 0x38a45a18f531ea2 0x2b3433d86d90da2) (w 0x22e233dc0290da2 0x309c3fd844d1e42 0x3c0048db3001a 0x18fc651825b1c5a))))) (q (q (q (q (w 0x162c0f68d6b161e 0x1b6436882df16f6 0x209c6c78c5e959b 0x2ea2587c90f12be) (w 0x2c3c65b8ba99832 0x20bc15e85849947 0x16166518915130e 0x253c4868cb718bd)) (q (w 0x16144a2894d104a 0x242c0e888228b0b 0x363c3e84ca39266 0x257c4ae882706ea) (w 0x2b3c41847d1921e 0x2672716c37503a2 0x22a456e81551396 0x1f844028e2d122e))) (q (q (w 0x744486499d8352 0x30644ce49cb904a 0x20ba4cec1a91886 0x272c4ce891503a2) (w 0x267665187d1196e 0xdd44e5cc191d85 0x22a445b87df0906 0x2acc45788b30f7a)) (q (w 0x26760d48c43133a 0x74c2c286c716dd 0x32740aa8ab31d2e 0xca41e28d23041a) (w 0x138433f86730afe 0x152c347899d09f2 0x1b4433d85810db2 0x36c10445858052)))) (q (q (q (w 0x91415982098606 0x2fa41d189b106ba 0x203c3b987410e2e 0x242c0a583751db6) (w 0x222449a893d1262 0x2ee45148ace8607 0x25741c8888d06ea 0x2676487895f128a)) (q (w 0xdd45b7c7ad0e59 0x38b60a58c9d9772 0x2ea42418897122e 0xdd461c4e97882e) (w 0x253c4868cfd0c3a 0x2ffc7a44c399d2e 0x52c1ba8cfd0f6a 0x22544a68915130e))) (q (q (w 0x1b4432f83031872 0x272a61cc6d9133a 0xdd40de88970906 0xddc2e484209397) (w 0x2b3c13e824707e6 0x2b743db86090d76 0x2a744ec87b3100a 0x18743d58a210fea)) (q (w 0x245c4538bb90906 0x91e20b89cb110a 0x22521bbcde11115 0xddc12383f39bbe) (w 0x16144ce8c39198e 0xa433d86d90a96 0x20dc78f889c848f 0x2ea40d481d1037a)))))) (q (q (q (q (q (w 0x25544c9891d0906 0x91c4b2898d1286 0xa42c086d90a96 0x3d2a123c67b0da2) (w 0x1aee457858582aa 0x32da3dbc585116d 0x192453c48314d6 0x2ea44a7861d05ce)) (q (w 0x16143ef42e78b22 0x1edc45382e70fbf 0x1a3c0eb8c430d76 0x12e47ab48af8db2) (w 0x16443d984f91442 0x10546958dd49397 0x272c65b8b7b03da 0x105649988891262))) (q (q (w 0x182403a8b21002d 0x1d044ec882713c6 0x52c3d787ab17be 0xe44446861d1772) (w 0x29ae4af894512ba 0x5c22a82cd0195 0x13844f1857f00ea 0x2ee43d784f90e82)) (q (w 0x120c65b889703da 0x152c5d4841708ea 0x120c1734b218b02 0xb9e2a58b21129e) (w 0x25344c384831395 0x105453582e7112a 0x160436c854b115e 0x310c35d42e78da2)))) (q (q (q (w 0xd3409944158d1e 0x2dec6ea88af8066 0x6ec4248823187a 0x24cc20a8889036e) (w 0x16143de44158352 0x274456749cb8352 0x1f84402864913a3 0x16144594b218c3a)) (q (w 0x1f7c6218b211832 0x310c3db88a71396 0x1ede36c81a90d1e 0x2b3c6c78803002d) (w 0x2ee451088051642 0x25144ae8391111a 0x364427447df92be 0x6ec42a8831187a))) (q (q (w 0x13a60d48897036e 0x13a42418c191641 0x30d476448038352 0x212c4128c3d16f6) (w 0x200c44581b70376 0x22bc6e848038352 0x214c4178c3d16f6 0x200c44a81b70376)) (q (w 0x6a420a87b70fbe 0x160436c854b05ce 0x28346c242e78da2 0x1b443478c431456) (w 0x2dec61a88d0882b 0x6ec42d8837187a 0x6a420a889d036e 0x25544c984831752))))) (q (q (q (q (w 0xb9c4b2898d1286 0x1b642a5867b048e 0x91e36880290b02 0x2b74567839f11dd) (w 0x6a43f088051642 0x24042418ba91832 0x23cc47f89070cf6 0xa412388f711ea)) (q (w 0x1b7436c86d10a96 0x288451b8e1c8053 0x2abc59d876b0eda 0x21245bc83331d1e) (w 0x146428a83751282 0x24dc498890b0a2e 0x152c499893b1286 0x117c4628d06848f))) (q (q (w 0xb9e20b8a5b1442 0x105657a84651b05 0x2d0c71a8b790c9e 0x14542cc84659c52) (w 0x1b6436885970a2e 0x209a33dc0290dba 0x333c464848103aa 0x2b243cd800307ae)) (q (w 0x53c0a684d7097e 0x28dc68385370dde 0x1dac3b68a5b1442 0xdd471a82af17d2) (w 0x22d44878437089a 0x15fc4b289571246 0x152c20b867b0b02 0xa412384e70cbe)))) (q (q (q (w 0x10520a6c6d10db2 0x166457b8b7908a6 0x53e2cb85170a2a 0x1b740a689451292) (w 0x53a0a6c6d10052 0x1b64368895d12d6 0x536014814d0dba 0x1ea400b82d1103d)) (q (w 0x376c1578be9110a 0x21ec3a6891c829f 0x1ebc3b98741029e 0x53e1578ddb1a0e) (w 0x1ea400b82d11049 0x255448686fd156a 0xb4441743d79116 0x245455a87a9002e))) (q (q (w 0x376c0a78895131a 0x38a471a8b7907ae 0x53e2a585970a2a 0x1ebc157877317d1) (w 0x22342268bb91c6a 0x25144ae890f0722 0x5340a7857f12ca 0xa412384e70a96)) (q (w 0x341a0a6c6d10db2 0x28840a7c1a1026a 0x19ee09a81a087af 0xdd433d8b6f1a0d) (w 0x1e6e04780168e9b 0x1d362a5874d1acd 0x1bc43dbca1f1675 0x213c30e833306ea))))))) (q (q (q (q (q (q (w 0x2de479c8eb51222 0x139c2a5874d0aee 0x1d362cc85150a32 0x3c641d189ab1a0d) (w 0x216c5bc8a750666 0x1d344bd891d1332 0x145428c85170a96 0x21ac3db8a6e8e9b)) (q (w 0x212c5bc861d0666 0x25544a7890d12a6 0x152c3a687b79292 0x1d3628a85190a2e) (w 0x1d941ae80f50eb9 0x1dac3b6875f0e62 0x2cec0a0868d0d16 0xdd419988730c4a))) (q (q (w 0x24544c5885316f2 0x1d344b5898d129a 0x152c28b85190a2a 0x1b6401486d10cbe) (w 0x2cec1958d8281eb 0xdd4567880f0ee6 0x2c3c487895f03aa 0x3d42c0896512ba)) (q (w 0x1b6401482470a96 0x327207ac14d0da2 0x105c6b38f4d1bb6 0x224471689108d17) (w 0x105c2a5868b16f2 0x29d41998e108d17 0x266442d889d16f2 0x105c345897b123a)))) (q (q (q (w 0x1a2e2a587b70a96 0x16d4079801d1491 0x20bc12f82ad018e 0x1d403e8aaf002e) (w 0x81c199845502de 0x2bdc5bc86fd06ea 0x263448a898b10a6 0x1664345896b112a)) (q (w 0x165c28b85190a2a 0x1b64368865f0a96 0x259200ec0290dba 0x3d400e80f3933a) (w 0x1b442a58247029a 0x21a200ec0290db2 0x14545bc88490382 0x24cc49b890b0a32))) (q (q (w 0x5360e0887281eb 0x165c28b851508c9 0xa436e86d90da2 0x3cf459842078352) (w 0x360a123c52f1d4a 0x38d412b82470d8a 0x25641e2844d1686 0x1b6436882070afe)) (q (w 0xa400e81a909ce 0x2b3c4f58eea840f 0x341c5108805002e 0x91e1ba81a90cf6) (w 0x91c42581c110d5 0x89c1a98d82848f 0x152c1238b79045a 0x145c28a85190352))))) (q (q (q (q (w 0x2de40e0887a848f 0x1464123897b10b6 0x24445bc42478a2a 0x2de40a644659ace) (w 0x1194123896b10a6 0x5a0a6c5190a2a 0x288468381351bf6 0x1f441ba8acf100a)) (q (w 0x25144ae890f12be 0x152c103814d12ca 0x3d40d486d90da2 0x21aa07ac029003a) (w 0x22120a6c88b035e 0x6ae43288450356 0x38d45bc8ed504a5 0x165c28c85151c52))) (q (q (w 0x113476a8e34840f 0x139c103857f13ce 0x91e0da8838840f 0x19ee7968d611e9a) (w 0x2de444881b5109d 0x146428a84650cf6 0x7407a820701e6 0xa436c86d10a96)) (q (w 0x5041bc8860803b 0x2f6471a40f3882e 0x81e014859701eb 0x362461e86c50a5d) (w 0x2d0c71a82db1662 0x75c53483c5089a 0x81c2c0857f12b2 0xa427386d90da2)))) (q (q (q (w 0x145c03242db803a 0xdb41668de488cb 0x2c845678d8f002e 0x75c0a78a21100a) (w 0x2514499895d12be 0xb6c232858112ca 0xa436c86d10a96 0x81c00e414f803a)) (q (w 0x209c71987ae840f 0x22345668bb90296 0x2514499895d0722 0x1b442a582070b02) (w 0x81e0a7801d0db2 0x11944b28a6b1265 0x1b64368854b040e 0x81e0a7801d0052))) (q (q (w 0x38d45bc82df04a5 0x165c28c85151c52 0x113469d8e3484a7 0x16042bf8acd14d2) (w 0x6a427386d104a6 0x11943ef896484a7 0x53c10381a904a6 0x1b64368854b003a)) (q (w 0x147c580401d8052 0x99c65181cf1092 0x14044a189311216 0x53e15786d10b0e) (w 0x3b9a103c1d30a5d 0x12e4103824b0d8a 0x105c6838537026a 0x28845f4890d122a)))))) (q (q (q (q (q (w 0x163c3df87b30ee6 0xf142c085010a96 0x15fc22683cd1686 0x5a129c4e70b0e) (w 0x6940d08153135e 0x319448642db8352 0x160416d825285bf 0x147c42d42538b0e)) (q (w 0x16e4198832f1332 0xe9c79f83570c12 0xdbc3b98a211546 0x29143df87b306e2) (w 0x233c4c685010b1e 0x32c45558a2a8663 0x73c41b885b1566 0x105c19881a903a2))) (q (q (w 0x94c4c68955123a 0x190c71a82af029e 0x10dc2c086d90a96 0x139c2c3857f089a) (w 0x53e368801d0052 0x32c40d081530d75 0x6a465181cf1092 0x3b6c4068a110b1e)) (q (w 0x161c4a1890b06ea 0x245c241859484a7 0x1884296435784ce 0x914461896d09ae) (w 0x2cec5678e6b0de2 0x217a1b7c375165e 0xdbc48b8acf0c3a 0x341c20b853706ae)))) (q (q (q (w 0x2a8c51087bf0ee6 0x163c3da8a370f66 0x24341ba8f0a86af 0x4d4356820686df) (w 0x28842c38d0706ae 0x135e280858f0f66 0x20bc04781d50195 0x99c15e82af002e)) (q (w 0xdbc26b8915130e 0x14042c787b5146e 0x14b6608880c89af 0x165e4a7836f0906) (w 0x69a16dc2db09ad 0x1d43d982e702fe 0x105c2418b330b1a 0xb6c4c689551326))) (q (q (w 0x197c2a5814f04a6 0xf142c085010db2 0x161c2bf8455089a 0x1b4400e802909ce) (w 0x242c6638266829f 0x5fe2c389431262 0x243448a8e411109 0x1ecc3b98a2117d2)) (q (w 0x33fa129c58f0f7e 0x279c47082d71d4a 0x95c2c386d904a6 0x1b4428082af02fe) (w 0x105c0de833084a7 0x26344aa891d113a 0x38d4157817f04a6 0x1b642a586431686))))) (q (q (q (q (w 0x113421b83cd0a02 0xa427385870afe 0x5fe0a786d1003a 0x94e4a18cc70605) (w 0xd5c5dc8c1d1109 0x163c3d98a21082e 0xd7c06e874485af 0x52c4d88f5706ea)) (q (w 0xb5c44a88bf122a 0x1d0438b8a21146e 0x1efc3d987b50ee6 0x14b456742d78b1e) (w 0xdd40de88970906 0xc0e24184ba85b7 0x105c16d8917110a 0x161c2cb82d707e6))) (q (q (w 0x227420b830285af 0xb6e4c689551326 0x53c0bf825305ae 0x1b64368865f0a96) (w 0x742c380290a02 0x15fc22680f4829f 0x1b442c384e702ff 0x37541a4894084a7)) (q (w 0x16543238ee10d5e 0xebc1d88255055e 0x28dc76d86eb06da 0x163c3dc87b5153a) (w 0x24ec49e89431d52 0x388c65c8dd485af 0x21240e6882316f6 0x152c16b80650a3e)))) (q (q (q (w 0x1652181c1d70a02 0x3c2c241836d17e2 0xcc60eb83d7129e 0x1b241b686850d79) (w 0xad466f4349875e 0x237c2ef80650692 0x14ba1a4c98703ae 0xec41c7833d19be)) (q (w 0x25341a482af0766 0x1ecc3da8a370662 0x75c2c385010b1e 0x36446178eae8663) (w 0x3aba1a4cb7b187a 0xd242978e231972 0x161c2418cb716f6 0x253c79b8f0a8693))) (q (q (w 0x37421abc1d707ae 0x7344178b7b1972 0x19428f8e2310a6 0x2a743d9833106ae) (w 0x16343da8a370f72 0x25520e6c5010692 0x1ecc0e6898d07ae 0x94c18183490b1a)) (q (w 0x140436c854b03ae 0x161c2bf83c50b02 0xa427386d1003a 0x161c0bf41cd829e) (w 0xa427386d1003a 0xabc619417f829e 0x14bc54e864904a7 0x7b40f487b9196e))))))))) (q (q (q (q (q (q (q (q (w 0x152c16b858f0306 0x15fc1e285810a02 0x250c75484e70b0e 0xb6406741e9927a) (w 0x2dec61e8dd50066 0x6ec0db88231092 0x160444481e90352 0x161c2bf8455089a)) (q (w 0x390444b41e989ce 0x94c56e42d7929e 0x2a740c181ed196e 0x120c79b41838f72) (w 0x19416b8acf0306 0x1ee454e87b31442 0x14042c787b5146e 0x7b406541838a96))) (q (q (w 0x1d441781ed859a 0x52c4f187a9002e 0x1d040c18895129a 0x14042a5858f0f7e) (w 0x28dc4e88adc8307 0x16343dc87b5153a 0x94e0d484e90906 0x6dc429851f00c9)) (q (w 0x152c0c18253112a 0x5fc0f482db0a02 0x113422a814f039a 0x742c385810afe) (w 0x140436c86d10a96 0x105200ec02909ce 0x145c2cc89a10da2 0x2bdc229851516f2)))) (q (q (q (w 0x203a0a7c6dd11f6 0xccc0a78ef916ee 0x24144218ee510c6 0x145c28c851516f2) (w 0x241c47d86d90a96 0x5420a7c6dd0da2 0x1214725807b00ee 0x1dc4fa881c80ef)) (q (w 0x384103824b11fa 0x296c510853b026a 0x152c2c78bfb0f66 0x23c445184e70a02) (w 0x53c47b8193082e 0x1b64368817711fe 0x1de36e88fb1342 0x67465881531149))) (q (q (w 0x27140e8881d0342 0x3cd203dc8ef0352 0xf5c241859503aa 0x163c03b87b31202) (w 0x15fc47b83c500f6 0x14042a5814f0b02 0x23fc47a802909ce 0x241c47788f30db2)) (q (w 0x1de36e86d1003a 0xccc5e689ab074d 0x24144218ee510c6 0x23ec28b851916f2) (w 0x13fc2d9832680f7 0x3841258ee681c3 0x12e43b983a70656 0x6f42c78bfb0f7e))))) (q (q (q (q (w 0x1024157807b11ee 0x14042a58b431c6a 0x105c01488fb1342 0x23cc36c88ff11ea) (w 0x220c368890711de 0x1ee36e8077003a 0x218c77c8a291799 0xaa2070c90711fe)) (q (w 0x1d43d982af0e0a 0x2ccc67e8595002e 0x36bc47b81bd0906 0x1ec480861d01c2) (w 0x152c47780771106 0x241c47d80290a02 0x23fc47a84170da2 0x1b7400e88f30db2))) (q (q (w 0x23ec4d080f480ef 0x2c82070c6dd00f7 0x23dc0eb848305ce 0x38448084650b02) (w 0x1b4448388f50a96 0x38636c86dd11fe 0x1b74014807b00ed 0x7b440e407b803a)) (q (w 0x2ccc03a807d002e 0x16042bf88f708aa 0x220c03d890108ca 0x268420b807701c2) (w 0x23ec47a88f311fe 0xa428084e7003a 0x1b7436c86d10a96 0xa634b8ba0803b)))) (q (q (q (w 0x379c42681cb104d 0x1ee5928d0680ef 0x5c168823d19c9 0x3d61bb894481c3) (w 0x1ea20a7c32b1675 0x2ed20a8c485143a 0x1134400417f8656 0x676353895a8307)) (q (w 0x5a0e6cb4f1235 0x7b63e381e9847a 0xc92103c2bd1059 0x37a45834253868a) (w 0x2b3c5148d0685b7 0xc0e675889685cf 0xcc63b585c909b5 0x2ee21a4cc411759))) (q (q (w 0x5a1abc1bd1726 0x337400b43af949e 0x322461e88d08763 0x91a204cb7b07af) (w 0x3c244bb4247835e 0x114e78b895e882b 0x253a22ac09b002d 0x261a232c9310906)) (q (w 0x105c59a42d785ae 0x6f45ab8bb88977 0xdcc353887889af 0x3c4c4be44db94ee) (w 0x14b62558b7489d3 0x13f2297c3e31631 0x16062ea81731d42 0x243c43681af1119)))))) (q (q (q (q (q (w 0x6f419d458d9942 0x4b22cacead039a 0xd5426d459781fe 0x1dc4d4890e89b7) (w 0x16ce28a85708b33 0x163c2dcca110e59 0x19ee4ef89168c43 0x91c41d81c110b9)) (q (w 0x13845e041ab8356 0x21ec0d7891c848f 0x92e714824a8d17 0x65a346c23f176d) (w 0x14642d2407b80f6 0x1af6559883e8d77 0x2b72382c483130d 0x28443f08cfd073e))) (q (q (w 0xe7e24187d71546 0x8fe1f5823f0bb9 0x118c23084170e09 0x225425d88968e0b) (w 0x114c4b24745913a 0x1d360dc87a888a7 0x5a16dc4eb05b5 0x78c2d244eb996a)) (q (w 0x21740e288168ebb 0x258c0de889a8ecb 0x1bee37d88948f6f 0x1f460d08c23034d) (w 0x1f7e20b8c970a6d 0x1d92400cc251485 0x3b4c27c47659eaa 0x13e45848d149007)))) (q (q (q (w 0x36bc60b485f803a 0xbac558486196f2 0x8f463083290656 0x229e12a872690e7) (w 0x311c457cae310bd 0x25cc28b8b8b1892 0x1c041c98726917f 0x230e58d8b731a42)) (q (w 0x27ba462c0751e81 0x1bfc2cf48c9944a 0x24de03e81988dff 0x157c4a886d5132d) (w 0x9a414e496d8aa6 0x25ee36b8996853b 0x12924cec8ab08c1 0x26a62d084a589c2))) (q (q (w 0x2e8474a831b1b71 0x274603181889397 0x16842d289fb0ae1 0x25cc43049df92e6) (w 0x14142848780941b 0x258428b875c943b 0x24fc23a8dbb0906 0x28964e584f88ebb)) (q (w 0x5741178a0111d1 0x5762f58973144a 0x2f1a512c4a31d6d 0x1a6439381230c66) (w 0x289457e8ba11a12 0x25cc2f5815d0a06 0x2e2c09f857082bb 0xce4393863312e6))))) (q (q (q (q (w 0x4fe28b8d0914c6 0x230c36b858103f5 0x2cac34c86d5098a 0x12bc25481230b36) (w 0x298c1a2813f093a 0x145c4b9838d13be 0x269c59d413f82ba 0x99430444a993c6)) (q (w 0x1074374837b056e 0x29843e983a3074e 0x117c3cb87910ee6 0x1f425484170fbe) (w 0x994370898884cb 0x25c403e84a91206 0x160466c836684cb 0x99444c81d90baa))) (q (q (w 0xcac19c872704f6 0x2f2c36581a91232 0x13142718c0d12a2 0x20cc12384b90982) (w 0x12bc0918b2b127e 0x34244b98475093a 0x145c09f8c49132e 0x2bb440c424782ba)) (q (w 0x99627c852709c2 0x11bc3d780751d19 0x13e425c852717c6 0x21dc4a882651132) (w 0x16945bf8ae30352 0x312412388bf1716 0x57428b813f132e 0x974740413f92e6)))) (q (q (q (w 0x280c2fc84e3044a 0x2c56d84f91c16 0x31040fd80a3068a 0x15d458f40a38a2e) (w 0x2e2c5698c7b1a9a 0x25cc043849f0f62 0x57628b8c41027e 0xcfc123cbb1064d)) (q (w 0x15945c5425d9a52 0x28c6a6825c84cb 0x1bcc5c540a38a2e 0xf2c2488b89163e) (w 0x2643d88ad31a9a 0x4fc4b9815d0146 0x145c01f85171882 0x28c4b989d48147))) (q (q (w 0x5c46008b888147 0x145c09f8973092e 0x36fa12ec0a302bb 0x35341b3c9730ae2) (w 0x28c12e85171716 0x35345bf40a3827e 0x2e8a12ec51712e6 0x1b2c363832b0bbe)) (q (w 0x5c40ae8bc309c6 0x20cc15e825d08ea 0x28c0f881ef1232 0x4fc4c789730352) (w 0x3ccc0b840a38a2e 0x28c2d085a5092e 0x28e09f89730a2e 0x393a0aec32b1e4d))))))) (q (q (q (q (q (q (w 0x1b5c4a8890314f2 0x5741d1425d8daa 0x28043368d2e86f7 0x395c5d145038a2e) (w 0x25cc6dd85030bbe 0x5c051813f131e 0x1ec463c83288aeb 0xce439345819a6e)) (q (w 0xabc2ba8c610586 0x145c4fc860d0b02 0x1b2a2bac017047a 0x3182374c3391a66) (w 0x6d442b87df868a 0x15d644c80170aea 0x23a448c833f18c1 0x17e22bac5751033))) (q (q (w 0xcfc37f8dcb0bc6 0x150c5c545e39a52 0x178c1a785f9080a 0x36642678d29027e) (w 0x145c5e584e3067e 0x15d428b84f911d2 0x1b3c6e58246869f 0x178e63a8366848f)) (q (w 0x4fc36782471716 0x178a123c5750a2e 0x178e09f85750a2e 0x178c36386f31889) (w 0x2e8a2f1c51712e6 0x1f415e83a70662 0x2e242718cf31066 0x2e2c23a89fb1656)))) (q (q (q (w 0xd1442b81b50bc6 0xd3c48c82470656 0x28c49f85751302 0x4fc4c789731132) (w 0x133c0b58b0a8147 0x17541f680ef004a 0x27ec5c484e302e2 0x13e427e813f12e6)) (q (w 0x2eba123c5170146 0x1b3c15e88110656 0x24644198dbb127e 0x7940f18adb18ee) (w 0x16941b385450352 0x145c27c82471716 0x91e051813f131e 0x177c2e88e931745))) (q (q (w 0xcc428188e88663 0x1d7448c8833057a 0xf940d481e503c6 0x145c27e84f91352) (w 0x28c09f898f12e6 0x8f447440a3848e 0x32bc6bf8a00827f 0xc9c777825b002e)) (q (w 0x200c2d042478146 0x3bba198c1df0a32 0xd4a09fc0a3027e 0xca4193830f048e) (w 0x28c0328331027e 0x32cc11e87e2848f 0x292c1174331800e 0x2bfc6da8255171e))))) (q (q (q (q (w 0x5c11e8c610652 0x28c0328eef12e6 0xb142fe8cf0869f 0x160419b83410e4e) (w 0x14644fc823d18c2 0x28c777828507c2 0xd9e1a788e9066f 0x1ea4281c73f0e59)) (q (w 0x29e41f2813b127e 0x3bbc0f5828510ee 0x28c03289190372 0x151648182471132) (w 0x2d441a980a51ce5 0x2af418780070016 0x8f463083291616 0x1941238eef11d2))) (q (q (w 0xd9c2a285758146 0x13e21b3c0a31de6 0x129628c85a1094a 0xd9c252834f0ae9) (w 0xd3e0518eef12e6 0x3bbc11e83371579 0x23a4051851909f2 0x2cb44bd8a78866f)) (q (w 0x240a1b3c8770746 0x313409d89510dc6 0xd9c3b589a5032e 0x91c44c81b510ee) (w 0x265403289190666 0x28342d142478146 0x28c1a78eef03de 0x91e19b8857048e)))) (q (q (q (w 0x143c6208581002d 0x1d41238cf30176 0x2ee09f834f12e6 0x9cc12082f30651) (w 0x3604393822f13b6 0x29c415582d10586 0x4fc05d80171cf6 0x28e1a780a31dde)) (q (w 0x1c9a05dcc2d1a91 0xce41a28b370536 0x13e427e84e30d96 0x19644b98c2d07a2) (w 0x4fe32d85f70bea 0x1b2c128831504a5 0xc9a120c3390dd2 0xce4120851f04a2))) (q (q (w 0x115c31a80c90e4e 0x17dc2fa8659027e 0x63c0ff413f8cb6 0x9461798324848f) (w 0xc9c1218085041a 0x1b146098dc90e4e 0x90e32d85f70a22 0xa6e19c83f90d95)) (q (w 0x91a19bcdcd0d95 0x2c2427c84e5068a 0x2a2c04487b1009e 0x18cc14c8c33066e) (w 0x310414d87270fba 0x17dc09f80b30486 0x22605186590cb6 0x21dc37a86f3031d)))))) (q (q (q (q (q (w 0x3ac72286c71606 0x13e44a88c7701de 0x120c5238a8b07da 0x24fc3d8823d09fa) (w 0x24c04285811132 0x1d40598c41011e 0x2ce051896112e6 0x2cdc393828d0191)) (q (w 0x13e46cc8339068a 0x1b3a09fc7b109fa 0xce41208243881a 0x9ac02587270192) (w 0xaa41558d23027e 0x2244c780b31cf6 0x2ce2698ac88113 0x1f842c884450c91))) (q (q (w 0x283a064c4890f66 0x4fe36786cb0bea 0x153c29b84390b21 0x1a6c13d87268483) (w 0x2ae43658711132e 0xe94195832d065e 0x91e4638971074e 0xa6e23b854f0b21)) (q (w 0x1e043d282470a19 0x140449589710786 0x4fc27c43378d5a 0xe9c1958337086e) (w 0x1c0a19bc50112e6 0xf0c52087a516d6 0x26244a8841d0482 0x24ac4b886e10dc6)))) (q (q (q (w 0x22640518961118e 0x90628084f90972 0x25cc39088d30f61 0x31241f6434f948e) (w 0x151c1a7823d0476 0x2af44f289510daa 0x13e427e82411206 0x66406c86ad0a02)) (q (w 0x28c4b081bd032e 0x288450882419132 0xcdc3b58771134a 0x22640518961037a) (w 0x2b4401e4337802e 0x240c393821b10ee 0x295c4cb8383063e 0x24641c6833f1796))) (q (q (w 0x231c4958971066e 0x226428080a312c2 0x2af46534337802e 0x1c9c16282a704d2) (w 0x8f41938329061e 0xcde00b83371dde 0x123c15382c31065 0x1c9c0de8ba304da)) (q (w 0xca419e830f1232 0x1ad41178857064e 0x3c9411e850b0d72 0x28c4b08eef132a) (w 0x2c219ec98f1132 0x1b414e434f891e 0x4dc48188770712 0x111452087810f0e))))) (q (q (q (q (w 0x25c42c886490c36 0x28c4b088c71256 0x39e448141378586 0x24fc52080930f0e) (w 0x20cc09b84830912 0x1c745088197069e 0x43c08c89a5153a 0x215c3b5876f0ee2)) (q (w 0xd141d38a7d0e4e 0x24ac4b8832b0672 0x28c4b081bd118e 0xf742fc86ce8233) (w 0x24c3a584710b8a 0x120c244893f0efe 0x263c495897108ea 0x4de05189610d5a))) (q (q (w 0x2a740648d570c91 0x1cf44d2832d065e 0x6f40cc8a7d140a 0x46c5828ba2853b) (w 0x231c4958971053a 0x28c4b081bd0a02 0xcdc4c7833d0232 0x20ca14ec899002e)) (q (w 0x258414e848f026e 0xcf408c85010146 0x226400b8337131e 0xf4427186cc826f) (w 0x13e427e83dd0bf2 0x44400c8461127e 0x296c0cc819701b2 0x10dc24480c9134a)))) (q (q (q (w 0x1e9463087250786 0x46409b850d0f42 0x24ac4b88973037a 0x226428080a312c2) (w 0xcdc19e86ad131e 0x34d43934019802e 0x31841928e17062a 0x32619f8017064e)) (q (w 0x206428d85f90d92 0x36648c833f0c86 0x5c19382350191 0x24645e58643067e) (w 0x32472880d88193 0x32648c8017067e 0x32406cc0651231 0x46606983248193))) (q (q (w 0x2f2c28888a11a59 0x1ed451b86ef0d0a 0x19644b684750b22 0x1c9c10d829910ee) (w 0xdb41c181a90232 0x30cc63083b3132e 0x36419f838d11ba 0x5c064898f059e)) (q (w 0x28c4b089731232 0x144423487dc8193 0x366477384f909fe 0x4de37182ba81b3) (w 0x36410682ff150a 0x8d4393823b064a 0x21da06ccc610552 0x1f9c100813b030e)))))))) (q (q (q (q (q (w 0x240c36585010a3e 0xc446da83150626 0x2264419893f064a 0x32944d98099008e) (w 0x25844b9820d17e6 0x8d4064839d0146 0x36411482a90476 0x188206cc0d904a2)) (q (w 0x21dc53c896d0276 0x14046168183031e 0xc4418a83130d96 0x3240de890312e6) (w 0x226419280a312c2 0x9bc0258055034e 0xa9411d8251041a 0xf44cb404b81b2))) (q (q (w 0x1afc0c7870110ee 0x69c44c84f91342 0x366407680e905d6 0x1954481820d064a) (w 0xa34145826b0cb2 0x12c3938ebd04d2 0x8d411d80d9054a 0x231c495897112e6)) (q (w 0xf619380a312c2 0xbfc025c31519f1 0xc94193803d01b3 0xa76541800b18c2) (w 0x26406c800b026d 0xc9401e800b053a 0x366193823b18c2 0x834179803d1765)))) (q (q (q (w 0x3184192823b01b2 0x16ac12e4137864e 0x13e44198c2d057a 0xf44c789730126) (w 0x28c4b080c9037a 0x1c9c6cc80e901da 0x8ec06c820d05e6 0x4dc1938235064a)) (q (w 0x2a5c19282f31a5a 0xc9c11d80d9041a 0x36b4419413798c2 0x25842c9858308ea) (w 0x338c4a8425d8146 0xd841ad814b14f2 0x7c12e87bf0e2e 0x13fc280851f0a36))) (q (q (w 0x97c1468d2d09f2 0x1c9c09b82a9146a 0x3b417980e91206 0x3641068a971b32) (w 0x28c4b08973037a 0x8d401e898f0192 0xc9417583270476 0x2bc4529401f98c2)) (q (w 0x293a01ecd9d0142 0x36643d882bb197e 0x7c44c803d15ae 0x7e63083270476) (w 0x2d5443b84751c5d 0x1ec44a882bb02aa 0x69c4818a13197e 0x318411d82a31a86))))) (q (q (q (q (w 0x3240518961064e 0x2ea01ec01f055e 0x2ee4b984271a9a 0x265c035857b0321) (w 0x25cc1d28be914f2 0x11ba06cc9030192 0x28442c98ef50176 0x30b410080d90ee2)) (q (w 0x194436585010a3e 0xc4418987b10bea 0x36d41288d93062a 0x25cc16882c50e4e) (w 0x22640de82af073a 0x28c4b080c9007a 0xa8c11d8235064a 0xc9a05dc01f064e))) (q (q (w 0x2ec1928c610096 0x192c5c185928097 0x1dbc3b88a9d1422 0xbfc36b8e1681b3) (w 0xc9c02583250016 0x15ea09bcc610176 0x265c28f81310486 0x61c5f4818f0402)) (q (w 0x3b4074890314f2 0xe9409b820d152e 0xa4c419848f01b2 0x12c39382c30522) (w 0x8d411d80bb131e 0x22640de8327064a 0x25cc00f82af007a 0x3241ce80a312c2)))) (q (q (q (w 0x25cc61684f8803f 0xf600f8321157a 0x2262025c6c509f1 0x1d7c1ae813b0fa2) (w 0x21dc53c8c150ed6 0x3b4074803d0b56 0x28c4b082eb05fe 0x1c9c19580c9073a)) (q (w 0xd1442b83430672 0x27f201ec903003e 0x195436284fd1516 0x2ee16286330cb2) (w 0x389a06ccc770bf1 0x376c43b8a7916de 0xfb41e88a530b56 0xd0c19c872712e6))) (q (q (w 0x25841a28857039e 0x8f448180c90146 0x20ca09bc01f0476 0x1dcc0448247057a) (w 0x153c3cb818b143a 0x2ea4667887716be 0x24fc24186a3082e 0x1bcc09b89fb07ba)) (q (w 0x12e407780eb0d8e 0x13f43ab84f907a6 0x215c0e7892b12e2 0x3240518961068a) (w 0x1b4c4c4898f1206 0x2ec06c86d512a2 0x25cc19c87270476 0x22600f8343047a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,174),(12,40212554708530628719909357587079233550),(13,114910240563337),(14,133605495619790),(15,1121529360471679090),(20,9187573055923462799541),(21,1139547609419415733),(22,1026944424125661329),(24,7969898751338826858631),(30,76473745659147379075833970),(31,15503917263),(33,827043686533867342118183862342),(37,136904835743929),(50,2031809),(59,1008889889078911009),(60,16308961427),(61,264946977058585738679398121486),(68,344407132454236501538531264002435946012786),(70,584378731421040985658298343599),(75,1040456872140988555),(81,16242188402),(89,34458075608697675058839570),(90,932341339932188702),(93,42041886283445894329248154587357143174),(94,71334740848004539675189385),(100,16241279040),(105,1085473625216540847),(108,131957033582760),(111,6368958896100940945220405467365416),(112,8892384612848361750673),(114,127242468005662085500534803),(115,8117414157133615882380),(121,309517351981630540618521722909),(122,8265123235304366096417),(125,92918531571846),(126,58654213782778251633642296189116481565),(128,7859258829188887683219),(138,940939013525403965817992208413),(140,1085473625417883823),(142,212523165492200682788326650029407069528578917757329434),(145,1085492869623087313),(147,1117024664419352673),(156,309519165923789313519502458912),(159,75264524628593670587252920),(166,8043492070646436339745),(167,11806749441829015871520),(168,29319845682366284873023505),(174,1892409),(183,981886983952629915),(184,1026944424327389391),(191,114857140314784724117061689),(192,121508115734677),(193,132505983885488),(206,126458870571104),(213,864778000343957537),(227,864776900026572833),(230,136354878455872),(233,87421711761561),(244,1892519),(246,15503999177),(249,16644923622),(258,161630893957126),(259,8486150854381987700785),(260,34458075464564892649193495),(261,194621209362531),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(269,869295894897729693),(270,9298280542513307254996),(271,95117554827398),(272,99515601338502),(279,16242262243),(280,2974031),(281,13429788193594314162220),(283,1040428282691272873),(284,127008761061545),(287,127008761045127),(288,263429279248577453147314780460139848581212867729563662),(293,76171514199766513923891408),(295,1053944579802652841),(296,12349513875),(297,16711565465),(302,479157785970448446006981328074242767126560),(305,13355924648406880313355),(306,1139547610023682256),(307,309514329630174497402702397472),(314,1053944579064430763),(315,1053937981860438154),(316,1053944578930204810),(321,1135044011537080521),(322,15101116569),(331,41875144472763757057525538908229812372),(333,12986944727088460570656),(335,828760199850746027),(346,106114483224733),(349,8929260079450311245958),(351,277328793864097631546246447120),(363,7018308004812538888719964559761467),(365,75264487744115471537578184),(367,8043645190835213647905),(368,7084382987553988771984),(369,564568667813847565138505597096),(370,1080969475564880016),(371,309519165923766794971609792538),(375,1378164161628233746),(383,1089973376486105234),(385,8855491084563197567006),(388,4612122915974116999197),(390,517249969341432039186687935647780430217282),(408,1040419485524320400),(410,2535581004225145997741678519263246),(413,136354878718048),(420,65289668825384701358342279),(424,128657491878089),(427,240188176272882659873069162527),(435,96722994495926227794591776),(436,842269348727054478),(439,7707909931336695836263705259753531),(443,8043645194133748531233),(445,1441278878714134560),(450,132502896582795),(454,139104932995265),(456,8265123242997524987979),(463,7362824205291480153206371719323709),(469,729171),(470,11585118260681968443421),(471,10671571083),(472,1458311),(480,16308961461),(491,76169447853639547732762748),(493,1468229558448218118),(495,1121523315976560841),(500,127008761307271),(505,8634085138376321482785),(516,9298028294199628144764),(517,833258300241944710),(519,65289669010057027776749704),(522,16644882661),(524,9298244509318241714379),(527,470970237928200221631537325737655631298570),(528,297137347494716228791800496162),(536,133606166618259),(545,8892123369431062618246),(553,9298240005718076661856),(554,10671480967),(562,8855419053355559501905),(589,1026937277300465809),(596,309512515282083774287235506190),(602,1080978823360118928),(605,109412398870107956041179215),(607,1522279351851835410),(616,1117019161760940129),(619,240188176272918688670088126495),(620,1058460275534078091),(621,9150620974240502358075),(622,153824247165813226898073070772647151149090),(623,114363102224523),(628,136355147202666),(629,837764649587949706),(641,10588723865274370228250),(643,12987052816778052313120),(657,8892357587952867737753),(658,1121521666105114777),(659,1026942225236975816),(662,1013428676904296593),(663,1026932878716641415),(664,1094493470600011923),(666,1121524415823896793),(670,15503868039),(672,72846340947973834312122568),(692,76171514199765411257778348),(693,136905506881717),(694,100953275877079429279244362),(695,1026942225773822109),(696,1139536065151606984),(701,1139536064882999453),(702,2744641),(705,12987016787981636993041),(706,87971601817739),(709,1085473625417687185),(710,1008911880251736097),(714,9150621011632421322785),(715,7969714102104837218440),(716,1008911879848984609),(725,9334975834338937225364),(727,15705358563),(728,16242229475),(729,1139536065151607001),(730,557139818393957665187208216715),(731,8855450582408893153424),(732,13023694083004031041562),(745,9298244486775166017692),(749,127558852665510),(754,136355750281306),(755,123709823779017),(756,13282196222757367775272),(758,9298244509318174605513),(764,1080992019110232232),(765,1117020816129196200),(766,1117024664621220008),(774,136904701575337),(777,130305752514731),(783,9298244509318174679241),(784,240188176162134633739417026586),(785,13577366650333038239821),(786,37783211921949166198521888),(787,307042076882487431396084695084),(788,1058442130840871051),(789,9335174030106943537182),(796,57491443542417847953778846112267059206),(797,1135039063399415980),(798,1080994218401956012),(799,1135037413930541228),(800,76171182131349388753494155),(802,136355549855856),(822,16980525283),(824,1121529913650503881),(828,134704335896755),(829,8855301932278463569979),(837,9298023790048297885727),(838,1040428282691068039),(839,16309223571),(840,13724936103172250435636),(841,1139547611231748312),(847,1117027414004367540),(848,1135041812513849524),(849,279806791223248854758038175773),(853,224308426063974),(856,37783396411922745173442592),(857,1085487920612253835),(859,13577348635934797013040),(861,123709018079385),(862,48060594291948071934803992),(884,136903694655654),(892,139104396050625),(893,8634058098081557733406),(894,981870484633411611),(897,14351864145614343323654),(898,827016490425324027076103684110),(899,19948530510337430280814598),(900,1031429878388105249),(901,2974049),(902,14942159955973048975366),(903,15089733908562725388294),(904,15089887040847405711394),(905,1661864000654606384),(906,1089990971155439762),(907,3547451),(908,9187505493132019638479),(909,3350797),(911,3547409),(912,14497210503),(913,127007553347786),(915,1089970077414260850),(917,2351385),(918,15790705694060463783962),(919,1121529912375025817),(920,3416349),(921,3514653),(922,3547421),(923,3023135),(928,3547423),(929,1932097572362125344),(930,7342856270845887489854323978526750),(931,14499591248083033849922),(932,215512333041766),(933,222109402808422),(934,10551893430268634284049),(936,3187043),(937,12550717587),(938,15369625702),(939,9335174029561080512725),(940,74961665903322865249484944),(943,3383611),(944,3416379),(946,711654512695713825),(947,3350845),(948,80273610948675),(953,3547457),(954,3187015),(955,8412728728488490205391),(956,3219811),(957,14647165200672710262850),(958,3219787),(960,15052993570294320398402),(961,3252597),(962,1445708812874612768),(963,117570471193471488694116358),(964,8892393620597372199057),(965,9335174032309725266120),(966,711649014735487006),(967,3023183),(969,3481935),(970,3514703),(972,3187027),(973,10671497359),(974,1035908187906162790),(977,9150679559528766914738),(979,1058460275534569670),(980,10551893412126692425745),(982,3514715),(984,1089951383434608754),(987,9150593953745940783137),(989,3023201),(990,1080944184179867760),(992,702641815480746012),(993,1116972981198831736),(994,9187451442785571512456),(995,127008761258150),(996,3383655),(998,139104932790453),(999,126457931743375),(1000,67706930236360894685855896),(1001,3416427),(1002,32342381650910976496189482),(1006,9187564032779745624237),(1007,136904701239449),(1010,1117027414004408500),(1011,3579064710499651502097),(1012,1058442681200550027),(1014,3416435),(1015,9187573055923462873301),(1016,297140974714950986839901093940),(1017,3570137421548684402711922130141318),(1018,264946977058590268120166260767),(1019,623996742093032377856596467912),(1020,11585118278274758623261),(1021,1026919683100868776),(1022,29319808829428677921341469),(1023,11806208973589243494429),(1024,792358098888307043399165771808),(1027,1878069771338743868),(1028,24181431311140196295327758),(1032,12323397906179002335311),(1037,1085495067505270953),(1055,684627416971264024),(1071,8486497689285307252936),(1072,1040456873349456029),(1081,69821922735937598269947930),(1087,34156139261156903793066016),(1088,9335174027362191507637),(1103,1026944424058912928),(1104,1085492868750647503),(1106,837749804301860922),(1107,8929057396574412701810),(1108,864771402066083904),(1109,1769543),(1111,69521647356570215791575240),(1113,981864992377716826),(1115,1008886590141939808),(1116,7822338331537795268742),(1118,23879015370781403396653070),(1120,869297544769167533),(1122,11812552719),(1124,11621863147636018077725),(1126,8634116679520659046607),(1128,1135006073687965820),(1133,9298280542513306992820),(1134,1121529364297031849),(1135,34155991763780352463994912),(1136,864778000075071521),(1137,130872714015405558066536474),(1138,1117024664487215311),(1142,1117024664621359281),(1179,10551893412126692392977),(1206,1089933788496764957),(1229,133605361385670),(1230,1504321028166901774),(1231,12322934001327489499206),(1232,125359158403281),(1233,113813011112078),(1234,3383583),(1235,2629919),(1237,2842945),(1238,1292568831210160160),(1239,58034896418080613427060769),(1240,10551947470165694996502),(1241,1085463728873414795),(1242,932357836364963985),(1243,1589867979603378208),(1244,1292568830941724704),(1245,8264979067335235330075),(1246,1094503917571219657),(1247,125358889861273),(1248,12986944725439260139551),(1249,8486484160886587252763),(1250,7084387477404552478753),(1251,8855473062466563088465),(1252,8855148803293056737310),(1253,76171514204273961841918163),(1254,12550758539),(1255,126455783997574),(1256,66496823744058005491163275),(1257,101164868780166),(1258,127008895525006),(1259,8523422702080093708430),(1260,3481963),(1261,1058448728514674830),(1262,8855419025868775497821),(1264,623997044324487280414646984908),(1265,10551947470165694996494),(1267,1008911880251637793),(1268,981898531575742554),(1269,123706803478673),(1270,614091105900292572028834799814),(1271,12765561280206010277917),(1272,309514329630138468605683433504),(1273,11806479192865622130736),(1274,87421711761553),(1275,132506722082992),(1276,15503917191),(1277,1712329),(1278,72846267160992591470190726),(1279,19647258443765338347929626),(1280,127558852821167),(1283,3121505),(1284,1085491219751624864),(1285,1121515068766748853),(1288,3514721),(1289,12349300883),(1290,1445708812874547232),(1291,29319845686888028321480733),(1292,132504104542368),(1293,1085491219751575712),(1294,123314123386405014953541657),(1295,3121473),(1296,3383643),(1297,2892123),(1299,1292566082363932698),(1301,1134987379708313724),(1302,981872139538481230),(1303,1008893737302753358),(1304,136354877874273),(1305,15503605935),(1306,103915594293390),(1307,3416445),(1308,136905573728409),(1309,9187573047676186017939),(1310,8855450584058294812829),(1311,932341891634380959),(1312,14315123807345938333762),(1313,1139547611231617208),(1314,29319845722916825407553568),(1315,14698610835),(1316,9799024774),(1318,113809252556943),(1319,96217939001483),(1320,102816082550923),(1321,113811198828698),(1322,136355683762240),(1323,1085473625686343855),(1324,120407261962387),(1325,3383631),(1326,2892111),(1327,29319698112943135964528654),(1328,3416411),(1330,9298244509318241714380),(1331,24181431293125797785845777),(1334,127558852591791),(1336,127005338452110),(1337,14020088509201847386163),(1338,1134992872366907451),(1339,8486340029205837258813),(1340,8929061886975671803965),(1341,96217938993297),(1343,125358218264711),(1344,7637740263871517638790),(1346,932347939015483531),(1347,1085495067303862445),(1348,126458467917914),(1349,14497259667),(1350,14295441555),(1351,623996742093032377854448730280),(1352,106114617516174),(1353,8486340030308973068315),(1354,16711983288),(1355,12550865043),(1356,132505715417264),(1357,72543814295617704243101838),(1358,3481969),(1359,1135030266030686301),(1360,1080987070167130256),(1361,3383659),(1362,70730204160228680669446282),(1363,76171219020309195453202601),(1364,309517654212968340240143351840),(1365,87971601817747),(1366,1135037413930401964),(1371,8265127720761850642528),(1373,8633913992245169733770),(1374,133055068455078),(1375,76171218835662161023672476),(1376,132505044336841),(1377,3121467),(1378,113810192195719),(1379,96218677321870),(1380,34458075586179676921987090),(1381,1085491220020134095),(1383,14020088508102268911676),(1386,127008760782983),(1387,126457931743366),(1388,14497210569),(1389,15101190345),(1390,13577366650333239574576),(1391,127007486197902),(1392,1026937277166223559),(1393,1026944424931451080),(1394,7084252354570109820987),(1395,14094229639),(1396,125359158345932),(1397,16711999689),(1399,11843372707404541722672),(1401,8855301946026721869968),(1402,74962293209726508034818248),(1403,125359426838732),(1404,1026934526239301767),(1405,1013430876397363357),(1406,1121521666642092236),(1413,133053390569618),(1414,1035948324644085894),(1416,16308986022),(1417,123709555318944),(1418,1950091627960090650),(1419,13577312604388663763017),(1422,1720521),(1423,5111783787408652626005325860470984),(1425,123615100291544634567647238),(1426,2842911),(1427,1013430876196315281),(1428,4612172457219889520669),(1429,16711950546),(1430,11806479192865420607517),(1431,114859759342597481028821024),(1432,1008905284121591904),(1434,13356005721448725102666),(1436,1121528813870252208),(1437,11806479192865622130720),(1438,264946977058585753522872246294),(1439,8412728721890614706329),(1440,123616834470152191827386402),(1441,76171219020335037466517712),(1442,8892375597952793968813),(1443,34458075464564892649193490),(1444,29319698112917294823981070),(1445,9187573055923462799573),(1446,10551803340134145040406),(1448,15503868111),(1449,12765709902292852490266),(1450,114363102093451),(1452,8043645193034236928064),(1453,1026942225639629000),(1454,8486290487963554725918),(1455,29319698112943136233275424),(1456,13577312604388730871887),(1457,37781330205425513064038426),(1458,16309223637),(1459,132506655146153),(1460,122408351372412926619615298),(1462,113810125045899),(1463,12802333154119516422170),(1464,136355750314104),(1465,9187577559523492823249),(1467,15975443353523779272733),(1468,1026944424931295389),(1470,309519165813032273038830600224),(1471,8412728726288929980573),(1472,11806208973589042167833),(1474,1035941177416278200),(1475,136904768684201),(1476,75264635363109006095425736),(1477,136904298954960),(1478,4612208486017445355549),(1479,127008761127081),(1480,136904701657257),(1481,1562802403186180128),(1482,130307229155533),(1483,11879653542),(1484,1094501717541298383),(1485,1121523315976634537),(1486,136902151209120),(1487,136902151217333),(1488,1121530463808970968),(1489,34155991687204313848217632),(1490,16711688358),(1491,133056410632327),(1493,96218407903275),(1496,1080992019110232231),(1501,1013428677173059743),(1502,3579082724901046706193),(1503,1085463728873414798),(1505,127008090243279),(1506,4612203982417885093917),(1507,1121528814205984976),(1508,123708816728209),(1509,136905573990593),(1510,104576695564619044209549341),(1511,1085463729074946190),(1512,932356186829086859),(1513,34458075581661781965504552),(1514,1441249191900184608),(1515,282280554205720108030715330578),(1517,24181431311140196295327761),(1518,981886983818403975),(1520,1085463728604979342),(1522,132505111232621),(1523,1044962122311000233),(1524,11806479192865622065184),(1525,1589821252104241226),(1526,19647258430245742634549270),(1527,34156139369251542462447686),(1530,87971601719431),(1531,123705729687694),(1532,1139547610493419733),(1534,13577366650333239771216),(1535,1769555),(1537,1103508916796039375),(1538,544757697290793403921059741836),(1539,1720391),(1540,14094033031),(1541,7383693401798483610300883088785451),(1542,1085492869623152800),(1543,29319698112943136232964110),(1545,1121528812594897041),(1546,11806353092076122865689),(1547,15503917257),(1549,132506655146185),(1550,37783396411922195417620512),(1551,9335174030111171870889),(1552,136904701657289),(1555,132506990485680),(1556,623997044361353740367232049351),(1557,15503999111),(1558,136904500256972),(1560,34156139261164601313984526),(1561,136902151209136),(1562,869287647553724561),(1563,972870438983245969),(1565,37782916796570231252451357),(1567,6789108968389117878408),(1568,14496686215),(1570,76171514204269013838307544),(1571,623997044361412295409798979800),(1572,9298280542513911234761),(1573,869295894964723857),(1575,5132014178744612506526785484234889),(1576,8265082710607321956496),(1577,136904298832075),(1578,128108608553144),(1579,136904701575321),(1580,133055537864839),(1581,75263897245618936652988560),(1582,8633913992245169840270),(1583,309519165923712737481087778833),(1584,15503655087),(1585,788210208669253766),(1587,11806208973588706598929),(1588,127008761307302),(1589,73450766964291902237212876),(1590,13289087122),(1591,15369437304),(1592,72543814313632103021019278),(1593,936862535705018507),(1594,15638134985),(1596,14496981139),(1598,9298244509316563935374),(1599,1121528813870399654),(1600,584376614251204040031361687691),(1601,1121517817747382456),(1602,13577312602188029493265),(1603,15772115115),(1605,12987070831177165439005),(1606,133606300934345),(1607,10671472673),(1608,68915892971992665942253714),(1609,837768498281513018),(1610,96218006151303),(1612,8412526042313250930856),(1613,810742502202261534),(1615,864790096045736000),(1619,1720409),(1620,864778549428609088),(1621,7084391984856363483200),(1622,1094503917638443174),(1625,91270203826323),(1626,6862977020473640075402),(1627,1080977169931051089),(1629,8264857502583775559738),(1630,115462546514055),(1631,120407194820742),(1632,537324012315302589081849135248),(1633,7748560344300135768202),(1634,10671562897),(1635,8265069192108837552161),(1636,9187564041576979701936),(1637,623994928445985477490598428826),(1638,8265123232005697019962),(1639,12322906976431257542726),(1640,12322906976431257542670),(1641,1094501167113855110),(1642,102815075917971),(1643,788217355763310608),(1645,96217939001479),(1646,11946811527),(1648,16711983329),(1650,72846414644858892733243558),(1651,62266099893248066233385094),(1652,1053944578527314058),(1654,8486367051903113371681),(1655,1040455770549117063),(1656,127558852501670),(1657,1026944424327389329),(1658,8892141388779454971934),(1659,1062978720112394410),(1661,1008923428546789520),(1662,12987016787981905813536),(1664,7969898751338826858641),(1665,9298244509318174744777),(1666,1121528814205984944),(1667,12765628834750780792858),(1668,136905372663977),(1669,1121528812326559913),(1670,1085466478122352670),(1671,8892357587952868196564),(1672,1085492868750647441),(1673,856725237389638869256136818714),(1674,599232500292505204447992463560),(1675,131957033476281),(1676,9298140884736309698590),(1677,8043694749126906568850),(1678,1013423729169260689),(1679,58034269170230913495998497),(1680,9335151509361906786461),(1682,1117024664621293736),(1683,8634008573885262413959),(1687,41875732786451682386022610691887317136),(1688,9298212923638247186507),(1689,134702523916454),(1690,1139516820946280621),(1691,96768768655499),(1692,1085491218744606873),(1694,129203220398110),(1695,129203220455454),(1696,74962256293718159898493070),(1698,9298280541963685331113),(1699,136903292166328),(1701,1085496714558021774),(1702,16711803081),(1703,1080994218401956011),(1704,9298167906338033598497),(1705,1089973376150290567),(1706,37783211921949165929889821),(1708,1026919682899542184),(1709,1121530463808970936),(1710,7600743148397011410975),(1711,76472970675214403706912936),(1713,133605361328329),(1714,12987070831177367224352),(1716,126457662718035),(1717,16175112368),(1718,132502896591017),(1719,11843372707404541820988),(1720,1012654900665982928595003260938),(1721,1121530463741477039),(1722,16308813971),(1723,73449327879534231757643840),(1724,601696894136758918143689146432),(1725,7084252339176946802713),(1726,792729752087707787),(1727,16242204843),(1728,9150666051479267508390),(1731,1026944420635943057),(1733,101166815002762),(1734,1121523863249158325),(1735,8265069165717538734161),(1737,16712007861),(1738,564555066033151200969620537478),(1739,4624899479266078854838976766886022),(1740,14161477779),(1741,9335151509363249029277),(1742,932346289680801930),(1743,8043721780623295242378),(1744,12765628834200420999194),(1745,13355924648408021327914),(1746,9298244509318241714317),(1747,9298023757610624966720),(1748,1058442681200779430),(1749,596758433196655324194147631256),(1750,62871780364736984255660168),(1751,1026944424931434653),(1752,8486204904174586142811),(1753,124806650757288),(1754,1026923531391565992),(1755,1026919682631073959),(1758,9150566931049000927325),(1759,5111783787408652626005326196048072),(1760,16309248216),(1761,842272647530389643),(1762,6936818042713054355603),(1763,1035942827086372998),(1764,12349202567),(1767,716155913233326104),(1769,1026919682631098536),(1770,927840490828922958),(1771,136354475171936),(1772,86446239585456102966550542),(1773,711654509138894875),(1774,136354072518746),(1777,1035926881885814886),(1780,16711983320),(1781,1085463728873529489),(1782,6936696433977169379421),(1783,111234162421339913628229664),(1784,123315045737123898500644930),(1785,47153494035810483368894497),(1786,12766061180315008196639),(1787,12987485162342346924063),(1788,14020088512500382269497),(1789,788217906391629969),(1790,936862535571259531),(1791,842269899086766219),(1792,106390084321065885076029457),(1793,932341891634380939),(1794,20771215915288153484462596383238602758),(1795,616567590663134074276434059464),(1796,113811266068615),(1797,1121530462734844057),(1798,623997044324487282614945054891),(1799,1085497267669303441),(1801,1013428677307007121),(1802,8412728726285708402833),(1803,623997044361407791257462661287),(1804,113811198828571),(1805,96218677100593),(1807,75264598474125008059506897),(1808,1094500068877803727),(1810,8412728726838752960665),(1811,12765583798204147130397),(1812,16175112400),(1813,9187564041576979857568),(1816,8412728727934975811729),(1819,75264524628598617919791264),(1820,9187505493131415257245),(1821,76473745672688417816322255),(1822,9335079445721628868768),(1823,63145348290970494991996903881989120026),(1825,297135835857880420980431011864),(1826,3579078221848289452046),(1827,72845418363038630533013646),(1828,127008761045097),(1829,12322861933837510909966),(1830,1414231442091106330),(1831,455589439917763151975300726815),(1832,12349464745),(1833,8633913992795529773222),(1834,76473745650164369412497576),(1835,15503581241),(1836,9187505493132220924064),(1837,8486484144393913065499),(1838,9298276025712023183453),(1839,12550774955),(1840,11812520078),(1841,11812552870),(1842,11409866894),(1843,932341341543014539),(1844,66497856824778177679360139),(1845,14020088509750865256508),(1846,1121528813870096557),(1847,15503540366),(1848,932341341542989959),(1850,1121528812259319953),(1851,788225053955334286),(1852,842269349196734606),(1853,96218610016398),(1854,96218610188430),(1855,11745435790),(1857,1026921882191233192),(1858,264946674384368444856428871694),(1859,34156139369260889183739936),(1860,9298239962829606625341),(1861,8855419025868774957083),(1863,8043708243427744768027),(1864,15503999145),(1866,1121528813870317752),(1868,66498483964537087903039633),(1869,1139547609419653304),(1870,321263112565330333312722423503567937839244),(1871,6789217058629136621704),(1873,136355683876942),(1874,16308936857),(1875,62870046285209169762017416),(1876,8855491110951476633678),(1877,810742502202245148),(1878,136354878177310),(1879,1080962878159519856),(1880,539769061058762446553242501160),(1881,38884381549102805915778324874065657998),(1883,9335174030110903369933),(1884,1026919682966642856),(1885,309517351944682983435171766286),(1886,1067478468093370536),(1887,111225787599529899735777297),(1888,128658296430698),(1890,864774697848676383),(1891,711652310518341665),(1892,981883686357368922),(1893,309519165923708233881460408337),(1894,810742502202146832),(1895,136354878406714),(1896,702645114417717281),(1898,16174686353),(1899,9298240005716868702286),(1900,8855139800492855271457),(1901,940910601039015841510602686524),(1902,465519862336850895076083253388),(1903,133056343572544),(1905,6789212565475876470904),(1908,9298140900131283918875),(1910,118761350307975),(1911,16644980966),(1912,8117553796212875042955),(1914,8929151952371149709393),(1915,136355684155504),(1917,136355548913776),(1918,131956831314032),(1919,133057014972528),(1920,133054732230734),(1921,133056343687246),(1922,44131105699797613446176793),(1923,72846414748459278496555184),(1926,87971601727633),(1927,1094501714856632455),(1928,136354878668890),(1930,616564265231213465769741877280),(1933,123709823385753),(1934,9297870667660967288857),(1937,102816350814342),(1938,9150666051479267565736),(1939,1892536),(1940,138553901154425),(1941,8855279415932480438384),(1943,599235522865317664702025842832),(1944,16644882619),(1945,75264487721597473199349960),(1949,954879131560116373),(1950,16174686381),(1952,11812552846),(1953,11409670193),(1954,80273879416966),(1955,8855301943827094438029),(1959,11812520075),(1963,12765561280206010277919),(1964,1121528812595183789),(1965,9297807599670978142223),(1966,136354878570574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457007 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c041b3854b0f09 0x140428d86c31a42 0xce4393832b0112 0xd1442b81cf0686) (w 0x3240518961003e 0x18dc6168088826f 0xd0c19c8727026e 0x63a044c973003e)) (q (w 0x13e443b80ef01d6 0x1644280854b12da 0x1dc42478a110b26 0xb0c14983a71066) (w 0x73c1958089055e 0x28c4b0834510ae 0x8ec05d898f0192 0xd0c19c8727047a))) (q (q (w 0x8ec1068973003e 0x36201ec03d0652 0x140423a86c70cb2 0x25b42c785910dea) (w 0x21dc14c8291039e 0xd0c19c8727072a 0xdb460a87711422 0x7c195834510ae)) (q (w 0x8f406480a312c2 0xa4414582a7007a 0xd0c19c8727007a 0x21da01ec6d7003e) (w 0x3bd41008e451dba 0x258403a8085008e 0xce4064839d0146 0x2264005801f068a)))) (q (q (q (w 0x13e43ab84ce8113 0x123c50885930a02 0xe9c4c788330ee2 0xaa415782c50586) (w 0xce4393832b14e2 0xd1442b81cf0686 0x3240518961003e 0x25404440bb8daa)) (q (w 0x254405d8099009e 0xf4135800b0daa 0x7c1a183390e4e 0x2ee09d81968113) (w 0x28d403a80951132 0x305443b876b134a 0x240c044836d072a 0x1c9c195803d0dae))) (q (q (w 0x215c0e783430672 0x28c4b0801f068a 0x69c00c403d8192 0x4d403080af015a) (w 0x1c6c07c817902fa 0x16442208a1d0fe2 0x1cc451b8a110de2 0x1414312876d0ee2)) (q (w 0xc242af8b2d0a12 0x73c495897106fe 0x18606480a312c2 0x2262478bcf131d) (w 0x25840448e771065 0xce4393826b0146 0x30a2056c01f0686 0x10ac27e83ed078e))))) (q (q (q (q (w 0x15444a8816100b6 0x25cc2c985910a02 0x3240518961039e 0x18443b8069000a) (w 0x265c01d826b14e2 0xd1442b827b007a 0xce439386ad0656 0x186056801f0686)) (q (w 0x1dcc034ce1b074d 0x73c19580610f7e 0x28c4b0834510ae 0xce4393826b0192) (w 0x3b72030c01f0686 0x2cb41d1887706da 0x28c4b08857039e 0x142470240ad8192))) (q (q (w 0x164c2c8810d021e 0x1dc44d28a11126e 0x3bd444c80ad0ed6 0x2544198201127e) (w 0x21404c804f008e 0x25c4005803b00c2 0xcac1ce88c71256 0xd1442b81cf0672)) (q (w 0x3240518961003e 0x1c3a023c03d132e 0x14246f88061821a 0x16440cb8199008a) (w 0x3bd444c845f0b26 0x27c04d808b127e 0x231c49589710026 0x3240518961039e)))) (q (q (q (w 0x1dac52d89a500ea 0x263a056c7711422 0x141400c8241057a 0x32405189610a12) (w 0x7c1a288570686 0x28443b58a21134a 0x144454540198ee2 0x11d44c782c50fba)) (q (w 0x226400c89c10b06 0x73c1a183390e4e 0x258400f834510ae 0x284403a80c90146) (w 0x6641987b10ee2 0x3bd42c985011021 0x73c00c8a53127e 0x258400f834510ae))) (q (q (w 0x1dac52d80c90146 0x1c3a057c7711422 0x164422f8df1008a 0x263c5f2830c808b) (w 0x11d42c4848308ee 0x24ac4b88509008a 0x215c0e786ad118e 0x28c4b0801f068a)) (q (w 0x11601e89970192 0x1d2c4a885c51619 0x163c23e8b690aa2 0x66408780451382) (w 0xb0c49f8899032e 0x24ac4b88093011e 0xd0c19c87270d5a 0x3240518961039e)))))) (q (q (q (q (q (w 0x1dac52d89a500ea 0x1dc4508876d146e 0x265c05687b101a2 0x7c1a28857007a) (w 0x2a7c2c84045808e 0x2840a981651dea 0x1ec40228019015e 0x73c3b88a11015a)) (q (w 0x258400f834510ae 0xf44cb80c90146 0xbe46e24019808e 0x1ec401082a6808b) (w 0x240c1b68269008a 0x2cec1d182af10ee 0xcac00c83a7165a 0x73c1a183390e4e))) (q (q (w 0x258400f834510ae 0xf44cb80c90146 0x3bd45774019808e 0xb1416183a7131e) (w 0xaa47388989055e 0x1c9c195826913b6 0x215c0e783430672 0x28c4b0801f068a)) (q (w 0x6401e89970192 0xbfc19440ad8476 0x1ec411d801f0672 0x11e02387b1015a) (w 0x2b744a886df1311 0xb0c41980891c02 0xce439382a9055e 0xd1442b81cf0686)))) (q (q (q (w 0x3240518961003e 0x2a7400c803d132e 0x1a43b88a110ede 0x1c9c1958bcf131e) (w 0x215c0e783430672 0x28c4b0801f068a 0x263a034c0190192 0x1444362825d168a)) (q (w 0x2c34523840b0a02 0x69c44c814b12a2 0xbac09a8329047a 0x1d7c508835b06be) (w 0xdd459d876b0ee2 0xa24134828d1206 0x11c003806904be 0xcac01e89970032))) (q (q (w 0x73c1a183390e4e 0x258400f834510ae 0x394200cc0c90146 0x3184777401f84aa) (w 0x1ad43a1403d8032 0x123c1d38ba30ee2 0xb0c4c7883303a2 0x9541878727058a)) (q (w 0xabc01e832b0652 0x3240518961054e 0x64777823d132a 0x11e14488a6807b) (w 0x1a60c7857b132d 0x3b43e38a7906ea 0x2c2c117835b01d2 0x9b4146828b1206))))) (q (q (q (q (w 0x97c064897304d2 0x8f419482eb007a 0x263a044c0191dde 0x24fc23a84830cae) (w 0x142c30783e50b26 0x96c42b822f14da 0x2243938341171e 0x1dac3b8875f1422)) (q (w 0x11c4ca80a312c2 0x8f41938329061e 0x22601e80191dde 0xc9c01e8d7f171d) (w 0x2b600c8eef047a 0x3a407687c700d1 0x2c2c53c822f1676 0x9a4136828d1206))) (q (q (w 0xe8c1b680ad0e4e 0xf406489730112 0xc9c194830f0656 0x1a600c8eef047a) (w 0x74444c808f1065 0x11c1558069037a 0x25841938329061e 0x3bbc11e80c90146)) (q (w 0x356a00cc03d0032 0x23a201ec3391a66 0x132c5a840198032 0x1a634c8ba0808f) (w 0x2265e382951671 0x1082051c62f1a09 0x268406740ad8492 0x2545e740af825a)))) (q (q (q (w 0x16840c0812c8193 0x3ae0438ea681a3 0x297a07cc00b1af9 0x7740d041378906) (w 0x6062238d9e82fb 0x39e2120c5510a6d 0x2641084243810a 0x6cc42242479ce2)) (q (w 0x97655284728493 0x112146c78f08c1 0x297472540458712 0x177214ec4850b22) (w 0xda40d34309847a 0xc4638584ba861b 0x5a189c2cb002d 0x2c9429f4337979e))) (q (q (w 0xd3e03e8830867b 0x36521b0c0a1002d 0x352c1b3c00d0012 0xe0e09a853886d3) (w 0x16a1e1ca53002d 0x10ac5aa84df0132 0x102e04c801687f3 0x10362ee83d308c5)) (q (w 0x25fc63086c51401 0x10de5008016883b 0x38f221cc6c1064d 0x97c46244419436) (w 0x115e2fa865a888b 0x1a4c5cd8c1f045d 0x1a6460944698bee 0x278a244c6331a42))))))) (q (q (q (q (q (q (w 0x117a252c14b067a 0x152c3c9859f08ea 0x105c0cb807b0e7a 0x13965b9870089a7) (w 0x18cc68282c511b1 0x2e8434d84691baa 0x18c41ef88b88a1b 0x36cc007800d0012)) (q (w 0x14344508089178e 0x1a423485c30d36 0x1aa46f143df9742 0x1a6c286c72708d3) (w 0x1b3c36386331a16 0x356229cc6930ca6 0x17dc71486330c9e 0x1aa439345458a72))) (q (q (w 0x17dc6f186d10a8f 0x151432c8f3d0a72 0x258229cc3df0f9a 0x16442a2c95b0d52) (w 0x3b7a2bac7711422 0x1b442ba85818746 0x128424e89e708ea 0x160e1b683df0a72)) (q (w 0xe5a2c4c3950a19 0x3a6c45045d18dae 0x290c2c485d10456 0xf7c29c85830656) (w 0x23dc3ff886c8b07 0x1aa453b4589921e 0x23f22e8cedf14f2 0x17442c045d58d52)))) (q (q (q (w 0x1b5c36585750656 0x8ac45086d10d32 0x128424e89e708ea 0x151c1b988008aeb) (w 0x1efc3b986d71926 0x378c5988eab0b22 0x279c23a8575193e 0x13922a3c4a1093a)) (q (w 0x1264450857b0d32 0x14e42c185471bd2 0x151e3e68d0907be 0x273a2bac5c31c75) (w 0x1d41758721179e 0x26943af8dd906ba 0xe8c5ac45818dfa 0xdb42c045838b12))) (q (q (w 0x154c44545818516 0x1dac2c0885d111a 0x14341ca8ccd0b06 0x342436a86d10dae) (w 0xdb4250849d13ce 0x139436583170656 0xf7c2a3854b0aea 0x80c0d244e58a72)) (q (w 0x14360508c991a42 0x5a2a3c0071615 0x126424e84a10a1a 0x19445b98d091bd2) (w 0x1b2c1a283390d8e 0x126629c84e50aea 0x126449c86d11e01 0xb0400b43df87be))))) (q (q (q (q (w 0x14e61368e768a1b 0xdea2bac1af10d1 0x34dc05245818ee6 0x19622c1ca91046a) (w 0x2de429144a18942 0x105c5de45239a72 0x17462f7865a8b13 0x42a2f1c0ff0311)) (q (w 0xc5c6c6410b89da 0x1896247859089db 0x164a296c5290a59 0x154c29d46578906) (w 0x1ad615e8ebe8d33 0x3262291c1eb0a45 0x48235cc389070e 0x37406b81950e56))) (q (q (w 0x11e43c04121897e 0x50434c447988fe 0x11c41fe8b5a88ff 0x145c45743fd88de) (w 0x1b7477f46999716 0x1bc619386bf847a 0x3bfa37ac33f00c9 0x1dac20b8a5b081a)) (q (w 0xe9c4c3822f129e 0x245c0dc86e10dc6 0xabc648893d1062 0xa9c03a8099010a) (w 0x2c588896f055a 0xbc452888970656 0x1afc13786f10652 0x1afc5888ef6881b)))) (q (q (q (w 0x3bfc56a8a708dff 0x3abc1348b11045e 0xbc437886ff0686 0x1afc20682f90f7a) (w 0x103635f83290dc2 0x34dc156808505d1 0x5360a6890c8d7f 0x127c04983fd1c25)) (q (w 0x1bc600b849f0b46 0x1bfe4a7814b1201 0x10ca385cec5121d 0x249a219c6d50da6) (w 0x1c6e1db83bb0c0a 0x340238ec6a90031 0x28f4258472583ce 0x60602981808e4f))) (q (q (w 0x1ea2395c15b030d 0x1fea39fc2bd135a 0x35b41538743858a 0x6d4385474b85e2) (w 0x1c2e470884d111a 0x1d761d28a1f1cd5 0x2de45e481ef1cb1 0x1e1620688e68eff)) (q (w 0x1c660b887190ead 0x224a3d0c26f0e95 0x138c26747a58e3a 0x1f8e2908e9a8f63) (w 0x2562400cd191119 0x363c4af47098e12 0x105c4044803996e 0x16262a885889033)))))) (q (q (q (q (q (w 0x1ab419f8c6f1d05 0x215e0f18f0c9067 0x5a43bc26d002d 0x387c04448a78586) (w 0x121c23048b98456 0x230e5198016917f 0x231619c86971ab5 0xeca1e0c3390781)) (q (w 0x1b3a0fcc1f9059a 0x30c5aa42cd95fa 0x8d46da48c781f2 0x230619383251182) (w 0x3b8c69a86751c2d 0x35cc6308235062a 0xcfc3568327064a 0x8d4729431580ca))) (q (q (w 0x111c23846759932 0xc5400b444788e6 0x2e7c16a8dd4862b 0xcfc50c8b9d0766) (w 0x3d5c3338e6a85ab 0x298451b835d0ccf 0x278c0a587390ec2 0x142420f48d38aa2)) (q (w 0x322c735805d00be 0x1eb4508880502f6 0x39343b1875f0e66 0x208c42488691d1e) (w 0x24d462581dd03ae 0x17649885510352 0x234c03a811906d1 0x24fc498805d1112)))) (q (q (q (w 0x35ac2ff86d90dbe 0xe344a1833f1266 0x30cc1b682d50352 0x391202ec2cf00ca) (w 0x21a432c807508ea 0x326410d8299146a 0x35ac49886e50782 0x174619838d1266)) (q (w 0xb3c032833f11e6 0x3c0a02ec315002e 0xcfc630805d0db6 0x32202ec01700ca) (w 0x1e464c8d8b0516 0x1744448f030782 0xcfc6308c331ad6 0xc540328017059e))) (q (q (w 0x88c2fb856880bb 0x19419f838d00ba 0x17618a8017059e 0x30cc18f85171795) (w 0xc540328017059e 0x1a54372405f80ba 0x2f2c09f8cf70a92 0x128c2cd80f900a6)) (q (w 0x196405281230b3a 0x326414c828b146a 0x174c5d2823b00be 0x31840fc81f103ca) (w 0xcfc1c682d51866 0x5c1678d6b00ca 0x357a02ec05d062a 0x1bd408c405f9a6a))))) (q (q (q (q (w 0x1b9434a88a083bb 0x1a84277813083f3 0x14945e581f90db6 0x110c249846719ee) (w 0x24c04f86591b56 0xa2c51a8299147e 0x1940ee8c990436 0x318452b8d6b00be)) (q (w 0x17e16786f50766 0x19d436c88dd00c9 0x35ac02f82250446 0xc5400b805d059e) (w 0x2a54460801680bb 0x17402fc065067e 0x4c60128b1080bb 0x2c420eec23b002d))) (q (q (w 0x357444441f98042 0xc7e4e6820e85ab 0x110e1e88a991a1d 0x336a233c5f70cb5) (w 0x30b424c416b82d6 0x22c00b449988b6 0x149604f801689df 0x207a2b4c5c11d79)) (q (w 0x1d944328885035a 0xf7e1c683de8ba7 0x27d2350c3c91991 0x1c58646f582a6) (w 0x32613580c88ecb 0x3cca079c55901e5 0xf142974869878e 0x14862908bf88a5f)))) (q (q (q (w 0x2d0a0fac1f50de1 0x38a457a46f19c52 0x23666f48c449183 0x1f12470c3c71c0d) (w 0x6ec0a847c58a3e 0x1c9e1e3872682a3 0x1fca473cde9163d 0x37a46df47f38446)) (q (w 0x240e362832491d3 0x186220fc5bb083d 0x14c67b86550b9e 0x9b4153862f179e) (w 0x1ab451845bb858a 0x14be1e4852e8b9f 0x39521e7c3cf11c1 0xf2c39348e18672))) (q (q (w 0x1fce16187f28e4f 0x22163c2c70b05 0x5a1a3c34d068e 0x19dc27a434d8592) (w 0x160e0f885a089eb 0x37b233bc6a51135 0x246629f8537026a 0x2272419c83300c9)) (q (w 0x187461d492b9eb6 0xe440a58bda927f 0x1c724a8c45b128a 0x129c62849618db6) (w 0x16ec32c8619085e 0x20cc2fa862f04da 0xe3402e845b11b6 0x1b642d888dd0dbe)))))))) (q (q (q (q (q (q (q (w 0x5c18a82cf18c2 0x332a217c065067e 0x16c61068d9905fa 0x6c67d87c503f9) (w 0x28d414c86590172 0x17422d82230436 0x5c16783b314ae 0x7f618a8065067e)) (q (w 0x295c1c681190735 0x19419f805f002e 0x20ca10dc1fd062a 0x86c2c5838b058e) (w 0x295c02e845b1b92 0x19419f8315002e 0x4646e9421b83fa 0x86c1548a910233))) (q (q (w 0xb3c3568c6f03fa 0x19419f8315002e 0xaa451a811883fb 0x2afc52b86ad18de) (w 0xb3c1d981fd03ae 0xcfc1c6805f002e 0x16c208cc31500ca 0x309c62884b30306)) (q (w 0x20cc21782990cb2 0x254192832701a6 0x2afc08c8dc90336 0xecc0fe81e103ae) (w 0x17c00b82cf14ae 0xe3419f805d08b6 0x4fa02fc065062a 0x145c34c8b2b0946)))) (q (q (q (w 0x116c16786a118c2 0xc543568c6f00ba 0x5c032833f00be 0x17e4a8882680bb) (w 0xa9c11d8e6d15ad 0x2922032c2910516 0xbf433f80650132 0xa9c11d86551206)) (q (w 0xa6400b828b179e 0x19cc27c40658522 0xc92032c0650d96 0x124c05240d386c6) (w 0x8ac63c8c2d094e 0x8ec14c8659179e 0x5c148828b054e 0x8a419282ff0016))) (q (q (w 0x330a08cc06501a6 0xa9c08c8deb14a6 0xa4400b828b179e 0xbfc0768d990016) (w 0x19419280d30452 0x34e4e288f680cb 0x5d40b780490321 0x5be14b818a8233)) (q (w 0x66e5f38257046d 0x22120ebce79002d 0x222c441889d13e2 0x7f60a58da083c3) (w 0x5d210dc24d172d 0x105c2524237809e 0x2554483898d0517 0x23da14bc943113a))))) (q (q (q (q (w 0x2234499895d00be 0x1c00580a480bf 0x5c13482ac858f 0x34c44aa42cf80ea) (w 0x6a40c6858c862b 0x3d7474284e8867f 0x1edc48d439b8296 0xad60d482b48767)) (q (w 0x8c6302823108bd 0x221444b82bd102d 0x165a0f0c1e1085f 0x15444a1458b937e) (w 0x18161a58a388b63 0x1b2e59689ab1799 0x29d4431837f120d 0x46608c818a8f6f))) (q (q (w 0x24320c5c5b11261 0xb2c3a145b19b4e 0x91e12382ac8e87 0x192c32384831dad) (w 0x20ce1ba8aa88f8b 0x22a22f3c5e71181 0x1502460c16902ca 0x209a2a0c4e71342)) (q (w 0x71c436890f038a 0x245c241890a838f 0xb6e27382da91b7 0x119a273c4831201) (w 0x9cc35f44678596 0x4761fa811c84e7 0xf744508dfd1581 0x38e4255877e8d7f)))) (q (q (q (w 0x2a7435b83a08957 0x1ade407880b0ee6 0x1caa405cd3f1135 0x12bc393472b81fe) (w 0x227c57b849f19e6 0x94c0fd47279792 0x240e354889291bb 0x22641e08d0d0cb1)) (q (w 0x1bc45c5496d9206 0x138457449718c9e 0x326c5c586350fba 0xf044b689711a8a) (w 0x224448188990da2 0x33d4151803c9207 0x18ac20c846f002e 0x240c59c85eb0112))) (q (q (w 0x18ac31f8b8a8833 0x1bc2315cbc70112 0x1a62378c6530dee 0x18ac5c586f10bea) (w 0x1b9220cc8910832 0x28ec347462b803a 0x133421885af0f46 0x5a378c68f05fa)) (q (w 0x10c44eb80b5816a 0x224428b850f1d5a 0x11c42248ae08def 0x240e448817108de) (w 0x25b636c86f10169 0x2f0a434c8691205 0x11c424b89a10a4e 0x21a475683e515be)))))) (q (q (q (q (q (w 0x221224bc96d1122 0x1a1402e81a91aaa 0x1b3c363889f0656 0x3234635885d1d5a) (w 0x159c44e85151ac6 0x159457185630ac2 0x152c4488497003a 0x15045c38c9a892f)) (q (w 0x125c46285eb1172 0x150462345619122 0xd1462a45418bd6 0x220c37088948acb) (w 0x288451b8115159e 0xdec3b5876d0ebe 0x145c46c85650356 0x158444c8541112e))) (q (q (w 0xdfc571888b0a96 0x2de442e805d110a 0x4564488571113a 0x226400e86f7007d) (w 0x224457181150cee 0x149c0b88722822b 0xd14705452789c2 0x145c50488ae8a83)) (q (w 0x1bde08a87a48ac3 0x15842cd84190db2 0x4547568891022a 0x18f208ac6f7092e) (w 0xe5a20cc6d3172a 0xc5c36b82e90efe 0x16fc36087010752 0x2eec6cb439784ae)))) (q (q (q (w 0x33cc0b882e305d2 0x95c2df8009001a 0xac3f183d11716 0x17ac2df8571072e) (w 0x3454595402b8be2 0x8f421c8a0085c7 0x12441e2822f05c6 0xb9411483cb0d3e)) (q (w 0x1c042d086d50186 0xa54369859f0da2 0x3492171c50d0522 0x8ac11184050f16) (w 0x8ac4fd83d0872f 0xea42908eee8753 0xe5c02e82e51402 0x1b4c117870105c6))) (q (q (w 0x167c2d080c30da2 0x30e79e8291052a 0x30c1158c750ae1 0xb8c37986c685c7) (w 0x305c77742e38186 0x30c171822b0ae2 0xc6409640c38da2 0x21400b42e58266)) (q (w 0x4f46ed8862872f 0x1e721d4c6fd11ea 0x14c22c44058d52 0x125e0dc873e8873) (w 0x143644b81af10e9 0x30c2290c7130c91 0x14046b24561882e 0xb5616a890a8b37))))) (q (q (q (q (w 0xe8c2c8811d0b1d 0x1cc43b587b3074a 0x4761b98739134a 0x9fc06a830517ad) (w 0x5ec0bc83a3074a 0x7206ac7350ee6 0x334c777417b8db6 0xc160038cd284ff)) (q (w 0x20b231ec65f1891 0x1a7e41a86a71466 0x7040e385411025 0x207c0bb882901aa) (w 0xbac34286650d3e 0x1c5c40287f90dde 0x341c00b87af1442 0xdfc2ac80f30282))) (q (q (w 0x2ce206ac05d103e 0x28ca079cd05089e 0x2e3c6c0417785fa 0x130c28984f88a83) (w 0xe9c4f980d28d0b 0x21340e4884481a7 0x704436469f9072 0x1bce5bc8afa8ddf)) (q (w 0x5a37bcb5516d9 0x8f476f46fd854a 0x32a2380c6dd002e 0x1c060d387010ea6) (w 0x225a389c4c91811 0x1cc648b88310372 0x244440f85230491 0x204c41585228493)))) (q (q (q (w 0x92612481b50372 0x16c2216c42d17a1 0x1c2a2d8c6db0da2 0x1cd602e81a9158a) (w 0x21c239fc14b0a7d 0x36d23bfc98506fe 0x16fc193832904b6 0x2cec4d389b08f17)) (q (w 0x1f8e0038d528f4b 0x29fa414c5170e41 0x26da42ece290a4a 0x35ac39a85930656) (w 0x147c4888959152a 0x1743908501185a 0x217424984751052 0x9c06084708b27))) (q (q (w 0xaac39083e71536 0x164c414809f0476 0x22844f64027802e 0x11c670480168183) (w 0x5c2c9c0051a4d 0x9a416282a68e6b 0xb42d248298476 0x6bc437485d9bd2)) (q (w 0xb408a8911035f 0x6a429685a50b42 0x16340d585190ba6 0x24440d78890822b) (w 0x14b602e8114835f 0x174a434c093002d 0x6bc0d5858d03ea 0x19c26f805a83eb))))))) (q (q (q (q (q (q (w 0x19e0438b55084e 0x2bca437c095002d 0x38942d04891844a 0x2e2c40148998b46) (w 0x13d460d490388ea 0x19c453283d107f6 0x2d2c5d0869307a2 0x17ac6b580f3185a)) (q (w 0x36dc6d98c7e89eb 0x111e22383d08ce3 0xfc46689bd16b5 0x11ae00e83e508d6) (w 0x11ac45089a11731 0x145c2d248cd803a 0x25c6205846e92db 0x3d624b9c467002d))) (q (q (w 0x1b3a4bdc3cb0926 0x2d922fbc5f71036 0xaf441b481b8a22 0x260659d83a71326) (w 0x209a4c4cc5f1025 0x111a4c7c80318be 0x2052223c3e50eaa 0x3a06ac82501aa)) (q (w 0x29c21c5c38b071e 0x764555438f84de 0x68e0ec81a2902b 0x6824cbc1e31bf5) (w 0x1e3c64241df83be 0x2b24071835c8f1f 0xf542ab85550ec2 0xe6c03d84a50e72)))) (q (q (q (w 0x7460681a913c6 0x38e0a5845b082e 0xe6e37880990f85 0x258c1d98e5d00f5) (w 0x1c9a4d3c9531136 0x20d46de872783de 0x38c4c8849705ce 0x254c0a58375134e)) (q (w 0x1b4436d89051332 0x25dc4ba889b0dba 0x262c4c1805d1236 0x26541cd894100ea) (w 0x25418287c281c7 0x38e4ca839b01c6 0x12e44a981b90515 0x226c41a89051282))) (q (q (w 0x7e404f8cbd0e26 0x1d4071809b0116 0x262c4ca805d1236 0x8ec5888aba81c7) (w 0x38c154428b800a 0xe9412f88eb055e 0x26943b0876b06be 0x38e02e891b0e72)) (q (w 0x12e426481fd12a5 0xa2c3968ad70f5a 0x226c48d8941002e 0xe6e03a898b00ba) (w 0xabc02a8e0311d5 0x1c4e02e891b074a 0x258c7108c7315ed 0x1d7c3b5871309a2))))) (q (q (q (q (w 0x13e403a897706ba 0x260c17587a29307 0xd4c19247a389f2 0xd7c12f88eb1cce) (w 0xc045c0876b0ebe 0x1d6c08882ef0226 0xbac06d80030e52 0x17448d892d1196)) (q (w 0x13cc3bb40038076 0x3884208854b08da 0x130c4b1853f1eae 0x254c3d184d10972) (w 0x1eb43b587130db6 0xc1ae87630ebe 0x197c44d89770f86 0x23aa001c01500ea))) (q (q (w 0xe6c37880030516 0x38c0cb819500ea 0x3bbc44d85af0cbe 0x246c1ba8b708007) (w 0x52c2f240e380ba 0x44407180028223 0x38dc57140039136 0x28ca071ce2b0ac6)) (q (w 0x16412e4111861e 0x18450e425d88e6 0xa2e2f58e0c80c3 0x2d4a177c23d0ea5) (w 0x12a2180cbe91356 0x12443d3439b80fa 0x106401585fc88db 0x23b2015c0c3182e)))) (q (q (q (w 0x2cfa015c02b0a2e 0x32ac38040c383ee 0x96c6bc41f780ba 0x17463082a719de) (w 0x345c63c425b847a 0x8a4162832705fe 0x14c32786188833 0x1fec179822104e6)) (q (w 0x2444500823f0832 0x7c519823d00ba 0x14e53886e10db2 0x1fec139c2f31615) (w 0x1b64519823d1222 0x13ea20cc05d0dc2 0x243a239c5cd1a2e 0x29542808517026e))) (q (q (w 0xcc41e984f90352 0x11cc052890b14da 0x1c00580f116a2 0xb0c19382ff122e) (w 0x14c20c8229058a 0x28cc11e8a7100ea 0x1b8436c801f00ba 0x14c1398eb880a7)) (q (w 0x8f402e8911003e 0x14e36c8a330dc2 0x9b43fd834314a9 0x14c63082a7061e) (w 0x8f44888a330db2 0x2952029c05d11aa 0x9e410f80f10096 0x28040288ad518c2)))))) (q (q (q (q (q (w 0x17446a8053045e 0x2aec0058b0a8097 0x2354029823d0096 0x2354519836500ba) (w 0x1e3c45f404b80ba 0x8a4634890a8453 0x1d0c1618917103e 0x3184519830f193e)) (q (w 0xa9c0cd8075055e 0x177c1e9804b14e2 0x24441178a010612 0x17402988d5047a) (w 0x26437888a88097 0x14c02e88d5013e 0x1746bb419b8096 0x1d0c33e825a84e7))) (q (q (w 0x12c4888a33061e 0x28ca12dc05d11aa 0xb14006833185ea 0x8c05283851a6e) (w 0x9cc488825b14da 0x66c46a823d0096 0x17446a8c6100ba 0x34dc78788a8814b)) (q (w 0x17402588d5047a 0x33444cd890c84b7 0x8a43f083d314b6 0x121c2ef8d17190a) (w 0x2472114c81f122e 0x296c3f08add0da2 0x8a453683d3117e 0x12c0298915055e)))) (q (q (q (w 0x29448b848711aa 0x17440f819b1216 0x12c13982c704b6 0x1740cd88d5047a) (w 0x66e36d890c814b 0x66a052c0a51e4d 0x22fc3c887d31b46 0xf94485419b87a6)) (q (w 0x95c2d48a6d0336 0x245448b82e90472 0x97c40f804b00a6 0x2941558a710512) (w 0x66e02e88d5047a 0xb2c114c331193d 0xaac53882890336 0x2354025823d014a))) (q (q (w 0x1d473e40a580ba 0xaac1448229047a 0x8f4052807514e2 0x296025805d11aa) (w 0xb2464f83310095 0x29402e88d50586 0x1a346ba88a88337 0x12c052819b1a6e)) (q (w 0x29602e88d5047a 0x21420cdc2a3002d 0x109439182298d4e 0x145c42c884f15ee) (w 0x164c41f42399092 0x8a442c425b802e 0x3c1a144c51704e7 0x8bc4728c690336))))) (q (q (q (q (w 0x108c4eb85170cbe 0x143c0b882890e46 0xcc64278af71092 0x212436e843104b5) (w 0x1c8c21383310032 0x21240b88af70512 0x5c411c850f109e 0x8e6287884f1092)) (q (w 0x1b6412dc6a50031 0xcc628b88590513 0x96a20cc25b10b1 0x11ce28b88590dba) (w 0x1a94268c6db0031 0x158e28b885909f7 0x145c42c86d104b5 0x179639388128b9b))) (q (q (w 0x20e441d807d1d75 0x2c9c0f881e51026 0x1dcc5ea41e58352 0x14ec30d87af0cb2) (w 0xdd42ac8b290282 0x179472b839a8a77 0x14ec41c86f31076 0x6a40f28845002e)) (q (w 0x210c57b8515181a 0x158c425841708e6 0x216c19888530472 0x213c28781230b9a) (w 0x794235825a83cb 0x2164287884f0246 0x14820f2c5630a2e 0xdd415e86b71bf2)))) (q (q (q (w 0x1c9c4098487014a 0x215430e8b291072 0x105c2e6885b03ca 0x11cc42185631096) (w 0x214c28b8859109e 0x216411482390662 0x2d9468741e58a2e 0x14c435f883e8453)) (q (w 0x213c114871c8473 0x312212dc85103ca 0x213c12d88af02f6 0x312212dc27303ca) (w 0x8e642783c70472 0x20fa198c0991081 0x314c23783310d1e 0x794390823907a2))) (q (q (w 0x9cc427825b093a 0x8e42708b2a8473 0x9cc0f2825b1596 0x216211cc8510e3a) (w 0x64623825b8d4a 0x13f41f08ae308d6 0x79411c884f0b3e 0x10644e58b2a8663)) (q (w 0x48c5b281e50472 0x8e60f2884f0662 0x1c7442843318da2 0x96a239c3310833) (w 0x305c2b88d0f00d2 0x11cc0f28239109e 0x20fa11cc3310032 0x3cba12dc2ef13f2))))))))) (q (q (q (q (q (q (q (q (w 0x20fc57c816b0262 0x13e427e8239109e 0x4c64f58a5103ca 0x2144098868f0e39) (w 0x21040f28a5104b6 0x180436988528263 0x216c2cf847510fe 0x14fc4f7854b0ab2)) (q (w 0xdcc3b589ff1442 0x212c41c82bd18ce 0x55440981a90972 0x69427c813502d2) (w 0x210c42281a710ae 0x8e442a800b0262 0x20420b5cdcf03ca 0x20e4633876b14b6))) (q (q (w 0x204c42481d9090e 0x5c4cb8a530342 0x211411c885503ca 0x215415e81311086) (w 0x210212dc8450472 0x96e12d881313d6 0x5cc4fc8dc10831 0x76427c80ef107e)) (q (w 0x794098816b034a 0x3bc41f413184b6 0x96c0988c4109f2 0x1682098c1e502d6) (w 0x213c0d481ab10c2 0x1c1a0b5c13103ca 0xd7c00a804105da 0x2d3405d83ad002b)))) (q (q (q (w 0x300c69740418276 0x2df42ef821d0d8e 0x204c2cf82bd08ea 0x10441c872710c2) (w 0xdec3b589a50ebe 0x211c41e885b06ea 0x8e442a81e5109e 0x2164098883b108a)) (q (w 0x1aa4428816b0d4a 0x280442040418032 0x215415e864b0bbe 0xe9a12dc8450472) (w 0x5763f5877302ba 0xaf423a822f04b6 0x15e4409859f0da6 0x8e442a884f0e4e))) (q (q (w 0x96e0f2816b108a 0x2d3405d801506b9 0xdec3b589a50ebe 0x96c41c83730276) (w 0x1aa4428816b0082 0x20ec4228847107a 0x5642180190262 0x213c0d581b90bc9)) (q (w 0x106098883b108a 0xf44571844d08d5 0x152c78a8b650be2 0x1b6c42540bb86ea) (w 0x2124409839b02d7 0x1a54195877719e6 0x20ec42786c70d9e 0x210c00a80410262))))) (q (q (q (q (w 0x96e0f2859f108a 0x2df467982bd1025 0x11d412d85df16ca 0x1b4442d80bb0b3e) (w 0x1044218845109e 0x79411c8855002a 0x18742d688528177 0xabc12b86471e4a)) (q (w 0x20fc3b78d37153a 0xdd4347837b047a 0x95e2ef8855108a 0x95c12dc6d110b5) (w 0x54020823913f2 0x2ee05d81e51086 0x5aa12bc6d10029 0x2a8c42988490976))) (q (q (w 0x1dac65685db0b52 0xdd41bd823d1402 0x211405d825710b6 0x215400a80411086) (w 0x9cc05dc8410472 0xdd40bf8b3a82d7 0x1ddc2a5825b02ff 0x1dac402816b079e)) (q (w 0x211411c81e5109e 0x2ec02080151086 0x212c6fa846e82d7 0x1a3c41f86db0132) (w 0x1ddc0b8854b0e42 0x4c441d884f079e 0x79411c80151086 0x5ac51080170176)))) (q (q (q (w 0x11d4679898882d7 0x5ec368859f10b6 0xf3c0b586d910a6 0x211442786a710b2) (w 0x8e442a80411086 0x5405d885103ca 0x2f0a020c6dd002b 0x1b8442940bb8a4e)) (q (w 0x2ec42482e702d7 0x21540f2884f182e 0x212c2a580150472 0x2ee020885b0832) (w 0x2b8c38e8c1710a1 0x79442780410176 0x28dc567816a8177 0x152c42a837b0eda))) (q (q (w 0x159c0d5841910b6 0x5409888450472 0x1a9410e885882d7 0x2de42b984fd07fe) (w 0x5ac425813d1072 0x20ec0f2884f0032 0x2ee02080bb0262 0x20e402088610831)) (q (w 0x213c42d80bb06fe 0x2ee00a86d7108a 0x2b72098c6d70029 0x5a09ec2bd02ba) (w 0x2e4545883f071e 0x214c09e881319e6 0x1c7442889f90dc2 0x168423a81a90082)))))) (q (q (q (q (q (w 0x54422884f0b3e 0x4c442d823910aa 0x191a00ac1e50176 0x1dbc3768a9d0d5e) (w 0x2672020c3a50d6e 0x113425a40bb80fa 0x4f602e80148263 0x5762a6854f1481)) (q (w 0x3b1c5fa8aab0d79 0x21341ce869f0352 0x174422416b80ee 0x1f44a0423982d6) (w 0x48c71c4257906a 0x16cc606425b8ae6 0x1b7400c42738882 0xe3e3e781a68663))) (q (q (w 0x11ba1d6c67909f1 0xffc0604419893a 0x62060c5fb078e 0x29c477743ff8da2) (w 0x11ae04c84418dba 0x27c11e87530f85 0x11ac36e84411dde 0x337413f87c28883)) (q (w 0x8ba13fceef05f6 0x1f0c11f82fb8dc2 0x9fc36e823d0ea6 0xbec6c0423f8882) (w 0x25dc3d0823d0436 0x8f41538a33047a 0x86e798823f0dba 0x28cc777423f84e2)))) (q (q (q (w 0x26c3e182f90dba 0x2143e14271812a 0xa84677408b8116 0x86c777826f041e) (w 0x83a11fc23f045e 0x8fc10d826f03f2 0x7e613880ab058e 0x86c107c2a50ea5)) (q (w 0x22e0fc88350116 0x11020fcc3050031 0x26404f87c3041e 0x6a4718408b8116) (w 0x6be0d585d3035e 0xa604480290ce1 0x244a107c5751215 0x5ac422421b814a))) (q (q (w 0x9be3f98016847f 0x9c640b81b51025 0x9c40e581b91075 0x52c1ba835c84e3) (w 0xa861ba835e84ff 0x234a17dc2c51b51 0x1b54320430586ea 0x6c60d8893e8883)) (q (w 0x11ae215856f1de1 0x70c0d88b5d0471 0x25f42358871127e 0x1b5447e89850882) (w 0x11d424d84c10dc6 0x34744ad846f1346 0x25fc215808712d2 0x620d8c0170d66))))) (q (q (q (q (w 0x197c17f41c38992 0xbd617a80188473 0x6217fc6970031 0x1b6400c44418d06) (w 0x12d62d6801888e7 0x62117c65f045d 0x19f400c44c98d02 0x133e32f84ce8a2b)) (q (w 0x62261c4c30031 0x133400c44c7898e 0x148633f8018899b 0x1b92293c6730031) (w 0x1a5400c45318cbe 0xbf617e80188ac7 0x1f922bac65f14a9 0x197c10e45ad8cbe))) (q (q (w 0x16ce5a58018843b 0x622e6c7ef0031 0x197c5d3407980f2 0xa0e32f82828bcb) (w 0x622fdc68f0031 0x197c585456b8ad6 0x193e32f88e68c33 0x62339c65f11b1)) (q (w 0x197c777467d9d4a 0x1a0632f8f028cff 0x3b7a341c65f1d45 0xf3c00c468f8cbe) (w 0x1a5632f8c58879f 0x6234bc65f1579 0x197c15d469f9c42 0x7600e80188577)))) (q (q (q (w 0x19b2359c65f11d1 0x197c4e5466d8cbe 0x151e32f85468d6f 0x6235ec65f1a29) (w 0x197c2a246938d26 0x1afe46280188a8b 0x1c52368c8b90031 0x197c3d846d98cbe)) (q (w 0xf061e080188db7 0x62218c4310031 0x1bc400c417b82f6 0x1b9646680188dbb) (w 0x622d8c5b10031 0x197c3f140038006 0x1a1634280188de3 0x620bbc1770031))) (q (q (w 0x206c00c44f589ea 0x1c1e6ba80188e03 0x62025c65f0095 0xa400c42298452) (w 0x6639780188053 0xeb232fc67b1201 0xd1451c82530a3e 0x31842a28078875b)) (q (w 0x19ee04d8095116e 0xd0c19c8cb5001d 0x1c4e00583270ea6 0x1aa429c86dd03f1) (w 0x6940d381530406 0xce4007895b00ba 0x8d40d38a13068a 0x1c4e4ac8713047a))))))) (q (q (q (q (q (q (w 0x1c564ad86a903f1 0x32ec13480450fa1 0x116003805d11ee 0x257c4c0857d117d) (w 0x30b41e985ab150e 0x13e427f87d10d8a 0x28cc07680f101d2 0x28bc05080750e2a)) (q (w 0x243c03b832b104e 0xce4007804500ba 0x19ec1a289590686 0x2752022c713011e) (w 0x9463640778142 0x133a047c007061a 0x26c04740e98b6e 0x9a61118aa6811f))) (q (q (w 0x58c0b3808f1491 0xc3628086cc82c7 0x105c35c8db10a6d 0x252c4b489851442) (w 0x1aa476086810ed6 0xdac36b836d0746 0xe3c15182a50972 0x1b8411a87650656)) (q (w 0xbbc17c87530662 0x294c0d48a9703ee 0x23c5248cd5034e 0x38fa047ca5102c6) (w 0x58e0a0855906f2 0x7de16482c30019 0x293a151c8c90ff1 0x238c3df42c982aa)))) (q (q (q (w 0xdb6522858f055e 0xde666d8a4f0419 0x55407c87b717a9 0x16ae02a8e68871f) (w 0x19841ad8ac30dd9 0x29cc1ad45b78cd6 0x1f645518717100a 0x26141ba85b70c0e)) (q (w 0x244c37186d511fa 0xaea1adc6a900ba 0x16de13c80050016 0x154429b86630dd5) (w 0xf14227869912b6 0x16dc36b8aad130a 0x1f5c55187ad100a 0xd6c4a584170c12))) (q (q (w 0xa3c2e086a90cfe 0x186c12f86110d02 0x16de35e84f886b7 0xd6e308835b1d81) (w 0x9d4005823d0c31 0x27341ad8611051e 0x9dc1b28a328c0f 0x1844303827906b6)) (q (w 0x14b45bb435b851e 0x18240d380a50fb2 0x23cc43184171d9e 0x2d8c0e6460791fe) (w 0xabc0d3852d1bb6 0xc3c31d8a33151e 0x18fc18c85ab0c0e 0xffc1278569062e))))) (q (q (q (q (w 0x9e402a805104ea 0x18441ad8331051e 0x181e02e861b04be 0x1dcc29687ff1239) (w 0x18243ec81a700ba 0x26344a1831510f6 0x97c30d8607120e 0x16ac268805100aa)) (q (w 0x9e41ff863f0632 0x9d41278569062e 0xd6c1988611051e 0xc3c5198a888b57) (w 0x9d412785690b56 0x13441988611051e 0xbd414f460786b6 0xe146308569151e))) (q (q (w 0x18ec198827504f2 0xa7e147861107fe 0xa7a303c35b0c0e 0x181e1ad86070656) (w 0x254c14f832b0b55 0xa7e1ad84d10c0e 0xa7c23383c10ad1 0x9d4556863b089e)) (q (w 0x18441ad833107fe 0xa941944275851e 0x112c237827906ca 0x2ab424984df04ee) (w 0x9de147861104ea 0x9d4309805115bd 0xa3c13b86d704f2 0x1aa443840518c22)))) (q (q (q (w 0x14424c867e853f 0x9e426f864d0df2 0x9dc36b83ff0c62 0x9d414786110b82) (w 0x1b5c26f827880a3 0x1446a7863b089e 0x146308828f04ea 0xffc36b83ad0cfd)) (q (w 0x39c0ba818c84eb 0x1b546ee83fe81cf 0x21ac255882484ef 0xb7c0e081cb128a) (w 0x212c48689490352 0x89611288e084f3 0x22ca147c6a907fd 0xa9669b832918f2))) (q (q (w 0xb0c01588031745 0x345c2ef82a5055e 0x9e42eb83eb13d2 0x9dc19c8ec9068a) (w 0x174486832b1d22 0xffc11785dd129e 0x1b54147894b0da6 0xa3c4a581e9002e)) (q (w 0x7a44a5402b8daa 0xac19386d5051e 0x80c04881a68057 0x34840768cb315ae) (w 0xca430c86970c6e 0xd0c2a383d11bc6 0x1aa44b4805d044a 0x147c28d83ff0dae)))))) (q (q (q (q (q (w 0x24636185110a2e 0x348213bc48b09b9 0x73c0b542798c6e 0x20b420889b482d7) (w 0xaf449c84d7002e 0x21c43fe86a30aa6 0x8941a18de304f2 0x25fc449895b07a2)) (q (w 0xa3c4b4897d11fa 0x1404015839d0e16 0x144428b851f0a36 0x24436b86c30da6) (w 0x1aa402e89128123 0x2461ff8091051f 0xa9664f816b1661 0xc9a048c091064d))) (q (q (w 0x8bc04885d71a2e 0x5a048c6d307fe 0x49406342df93d6 0xe76148839886b7) (w 0x115a225c61d0ac1 0x7bc70a444f85a2 0x122e52d80ba88af 0x1e2226ec5670039)) (q (w 0x32400b44ad895a 0x12242fa84ac8a8f 0x9ac70144898c66 0x21e40a08952895b) (w 0x18c424986588ac3 0x16ae0e786ee8ad3 0x8fc2d58d7b121d 0x175e31480168b57)))) (q (q (q (w 0x16b22eec2d11671 0x26bc45b45ad8d86 0x22a204dc0950136 0xc6c33846079be6) (w 0xb2c1628e951742 0x1edc572891c8597 0x1dcc402817e8c13 0x6e00d80d08c23)) (q (w 0x10da068c08f002d 0x1052309c5bf0b7a 0x13e2309c61319c2 0x280423446298a32) (w 0x8ac11385bf0b7a 0xcc400b8469845a 0x25244b087548c6f 0x20ac25981d113e2))) (q (q (w 0x35ac23a82af05a2 0x16fc1e683c90ca6 0x184c4ac8c9f0b82 0x8b4115822711a2) (w 0x18fe00b863711f6 0xb4425986a90ea9 0xf2400b86531ad6 0x184c2e085bf079a)) (q (w 0x3b321e4c63f07fe 0x74438482a514f6 0x8ac1168227193e 0xffa152c61312b2) (w 0x11ca1e6c01708d2 0xc322e0c01708d2 0x284459d858f0656 0x2b3c407880d0ee6))))) (q (q (q (q (w 0x13444a48551054a 0x25642df85c3082a 0xdd41e4896f0c26 0x89c64f83cd11a2) (w 0x25ac47d822b045a 0x16f450084690b82 0x17431b80170b7e 0x8ae68f88b6844f)) (q (w 0x1642116c9e7010e 0x52c19e42a597d6 0x1694385430d9362 0x13402b8188867b) (w 0x79e0f389d080af 0x23ba1e4c0551cdd 0x241a1e6c6090f6e 0x163220ac955061a))) (q (q (w 0x5a02bc1a900ae 0xcac19144699502 0x2b743dd8e008647 0x16bc22045bd891e) (w 0x133c00e45bf88e6 0x170e11387268b83 0x27f21e8c22707a1 0x89c2b84609844e)) (q (w 0x184e11389be8ae3 0x2bda0b8c22702e1 0x89c0914637844e 0x18fe1138b888247) (w 0x3a330c22715f9 0x89c006400f844e 0x261138008801b 0x30b2331c22713c1)))) (q (q (q (w 0x89c606466b844e 0x1b0e11389a08cf7 0x2dfa2b7c2270add 0x89c2bd46eb844e) (w 0x1bbe1138a7e8af7 0x1fea37cc22713a9 0x89c6794709844e 0x1c5611388a08e27)) (q (w 0x326238ec22716b5 0x89c6da4721844e 0x1ca61138ae88e4f 0x361a397c2271901) (w 0x89c6e94755844e 0x25e11380968eb7 0x1a7a016c2270059 0x89c571469f844e))) (q (q (w 0x1e261138dae8ec7 0xda23c7c22716f1 0x89c6884369844e 0x2be11380ae8f43) (w 0x22ba1b3c22706cd 0x89c09f47a3844e 0x1ae611386b8827f 0xff2291c2270a45)) (q (w 0x89c44f43fd844e 0x1ec61138eb88f4f 0x126a34cc2270d31 0x89c33a449b844e) (w 0x1ede1138db68ceb 0x1c623a5c2270e95 0x89c24c4719844e 0xd1e11383468933)))))))) (q (q (q (q (q (q (w 0x12aa166c2270599 0x89c3a144ab844e 0x1b9611386e48e87 0x1dda338c2270ce1) (w 0x89c1c54777844e 0x1bce11386f28717 0x38a3ddc2271131 0x89c71540e3844e)) (q (w 0x9ce11382728faf 0x110a114c2270451 0x89c0604443844e 0x1f8e11388608183) (w 0x96a014c2270051 0x89c235425b844e 0x30e11380c288d7 0x7da03bc22700ed))) (q (q (w 0x89c62741f7844e 0x115e11384568fcb 0xb2a2c5c2270b15 0x9a45474227844e) (w 0xee41db873e84d3 0x23e04788d68597 0x9061dc83b70481 0xb2c29f8e19110d)) (q (w 0xfa39fc3b9076e 0x11b431b47ef8a2e 0x5040d1886688db 0xb2c29f8887026a) (w 0x24b20d1c3b9076e 0x15445c947f38d4e 0x11d449185990482 0x19c401486d11826)))) (q (q (q (w 0x3a54684892f068a 0x17ac35f85b30d26 0x1666268892100ba 0xa961dc83b70549) (w 0x1544349c3ff125d 0x20840e882a50ff3 0x242409187a11246 0x11d4268892100ba)) (q (w 0x13443fc89208ff7 0xa94342816a8ff3 0x17448485870ff2 0x1b92152c4d11242) (w 0x11cc493458789a2 0x134449083b5199e 0x221c0ec88668dcb 0x298429f82cb0282))) (q (q (w 0x161c2d086e50f22 0x127448f833111e2 0xedc3fd82a51246 0x11d426889210772) (w 0x1b962a886b08b0f 0x17ec5388cd7110d 0x97c46b81bd03a2 0xedc2a887d50d62)) (q (w 0x134449083b90776 0x1f5602e890906ea 0x1e3c0d4853b10cd 0x248c2cf85a51a06) (w 0x249c1ff892f0faa 0xedc19888f108e6 0x1344490805d1212 0x161e2c38599125a))))) (q (q (q (q (w 0x248c43386f3110d 0x28dc12081630596 0x1dac3b6875f1442 0x339419582af0742) (w 0xdd446b823d18c2 0x242419885ed11e2 0x1344490892f00ba 0x248a1d0c473124e)) (q (w 0x11d42c382a50a1e 0xa961ff83a10ff6 0x5fa1d0c6a71249 0xeb4478816b0b36) (w 0x20141d0892d0662 0x1ebc51087730f66 0xffc49782410aa2 0x1344490805d1212))) (q (q (w 0x18420b5c923054a 0x28243d78a210352 0x8a42a5801d0a6e 0x24241dc83b70a2e) (w 0x5ac268892100ba 0x24943f983ff125e 0x5ae19888f1054a 0x221c25281b91041)) (q (w 0x219c1b9872c82ff 0xb2409a81a90f5a 0x242452781a50e7e 0x248419888f100ba) (w 0x1a4a152c91f09a2 0xeec1db8927166a 0x2764239816b1252 0xa9444382cb0f56)))) (q (q (q (w 0x1344490833111e2 0x11cc36e42a591ae 0x1da404c82a48743 0x247c01388d70742) (w 0x29c4216825c854b 0x264353892507ca 0xa94496891f09a2 0xfc492442d91ae)) (q (w 0x248c42386a70a32 0xedc25281bd036a 0x248402e89090772 0x247c19888f109a2) (w 0x273a287c2a5125a 0x2743b482fd0862 0x1d428788870142 0x249204ec42d123e))) (q (q (w 0x24b404e86a70df2 0xa8204ec91f054a 0xffc538892f04be 0x1c5c0a5805d1212) (w 0x248416588d70f5e 0x97e19888f109a2 0x1a9c496801d1715 0x248c23a825f124a)) (q (w 0x1eac3c9899f08ba 0x24841db83b50596 0x116c19888f109a2 0x97e0b58929013a) (w 0x1ebc15e877318cd 0x78c29f88671042 0x69c0d2813503b2 0x17448483b9076e)))))) (q (q (q (q (q (w 0xcc4478816b1252 0x97c44384d11242 0x14fc09a81a683c7 0x248c4cf879114c2) (w 0x24841dc83b7076a 0x5ac494809d09a2 0x5ae0f1825f110e 0x219c09a81d90341)) (q (w 0x221c1dc853f0282 0x118c3c88a610596 0xed404e816b00ea 0x23c42688921076e) (w 0x90434941e38662 0x1e4453081e31246 0x2740b5807508c6 0xedc1da84d11242))) (q (q (w 0x2c408f83a6813b 0x1dcc02e8909057a 0xed423187970e3e 0x1a44337411f876e) (w 0x1f6c5c083590f06 0xa0436b823311e2 0x248429f871b0c16 0xee41de83bb076e)) (q (w 0x27402e8909077e 0x1b4c36a89270dce 0x29843cb8773023e 0x118c3c887ed0fa6) (w 0x235a08fc3b7076a 0x24842658769149e 0x310408f892f0aa2 0xa745af850109f2)))) (q (q (q (w 0x6a40ea8821090a 0x74c0d08075108e 0x47e1db83b5034e 0x2b9c01286d909f9) (w 0x54c30c8769004b 0x2740ac815702aa 0x12142858b5e82af 0x211c1db83b5023e)) (q (w 0x75441081a903a6 0x235a08fc1570342 0x69c08f891f0142 0x3ca08fc92302ae) (w 0x1f4433580a7016e 0x3b427c81a70342 0x364c11c800b01e2 0x47c02e85eb075a))) (q (q (w 0xdea05bc09d0bca 0x2dc494899f0afa 0x247c04788f106e6 0x1aa449283b7076a) (w 0x219c0e486a5125a 0x248c02e8909023e 0x3c43b4408f813a 0x23c0138b51012e)) (q (w 0x1aa43528925125a 0x28cc46b408f813a 0x2de354809c812f 0x23c05b80971249) (w 0x25e3548924811f 0x1b0c39140b7813a 0x2eac32540ed807e 0x296c3e987e10c16))))) (q (q (q (w 0x247c4cf84830f22 0x24b463f83e51252 0xeec1db83b50d4a 0x177c184823d1246) (w 0x2742ff822f1402 0x176a08fc0b711ae 0x55e634803f0a6a 0x2f84410416b847a)) (q (w 0x267c03e80751252 0x24b40b5891f08c6 0xedc1da87970d4a 0x23c4438923013a) (w 0x5ae05b88d7047a 0xe9c38482af1b51 0x3184195830f0686 0x274352892d1466))) (q (q (w 0x24240478887037a 0x235c11e892300ba 0x1dcc08f8927016e 0x2174410408f82d6) (w 0x16843f18867038a 0x6a402e89090a2e 0x1a9449640b7811e 0x2e4410411f813a)) (q (w 0x2e8c15782bd0556 0x11d40d483270656 0x24a4048859f0b42 0x1f1c63f85df0ae2) (w 0x2424369822f1402 0x8f4047809d00ba 0xb991ae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,614088990132209980782552768544),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,123707944271896),(11,174),(12,1121515066619011186),(13,4564077014091612789090506509590671),(14,121510666289266),(15,11879702697),(18,981876537786687603),(19,16711803015),(20,75264524642104469267742834),(21,16980508762),(22,123709085188241),(24,7969898751338826858631),(30,1121528813870031014),(31,15503917263),(32,309521583996838996413585424416),(33,827043686533867342118183862342),(34,9187487451241826639968),(35,127008291545235),(37,15503089728),(40,1941675),(41,15772475456),(43,554663636010172039685301428257),(46,193),(47,38884462676264130927647717288361721888),(48,136129065463146919049809389030130734678022),(50,1121528811051483309),(51,936862535705043083),(52,9335174030110903435477),(59,127007485976735),(60,12349235314),(61,264946977058585738679398121486),(68,1121528813870252205),(69,1116995523670302840),(70,584378731421040985658298343599),(71,1835075),(72,1139547611030298790),(75,15435980867),(77,67706930236360894014677025),(78,933955),(81,9187564045425672847533),(82,1892416),(86,297137347494716231541116469282),(87,547222696003848360892736569480),(89,34458075608697675058839570),(90,113809252540446),(91,136904700354593),(92,139104932913219),(93,12323397862743259471889),(94,71334740848004539675189385),(96,614091105900306089425457766568),(97,1013424279059439769),(100,1085463729074856075),(104,1532063),(105,6490925728341436600939762757861424),(106,539789010548616072404778049552),(108,131957033582760),(111,6368958896100940945220405467365416),(112,8892384612848361750673),(113,1121528813467689120),(114,127242468005662085500534803),(115,4462669911486872350414054800588938),(116,594279228978066643760893263987),(117,62871780292669494613074056),(118,127008425763018),(121,1121528813870227632),(122,8265123235304366096417),(124,96768768565387),(125,92918531571846),(126,58654213782778251633642296189116481565),(128,7859258829188887683219),(133,995394484165582994),(136,127006009630895),(138,105563720744993),(140,4462669911486872350414054800654482),(142,390660774542806199975480254115423709274138),(143,2031683),(144,56162195234510349339464749287590805529),(145,132506252378321),(147,1117024664419352673),(152,1080985420631228560),(155,34155733468823776454246414),(156,309519165923789313519502458912),(158,15100739608),(159,9187564034978970435768),(166,8043645194137707954209),(167,11806749441829015871520),(168,3579082724898160984081),(171,136904701501606),(174,117269494288334069109948482),(177,940939013525403961419945697309),(183,5111711971772808855189187672096916),(184,123709286916303),(187,127005338263666),(189,14832746610),(190,106113543651481),(191,3204977271614366112066949169504270),(192,119860794843279),(193,132505983885488),(197,9298140911124588765262),(205,11879637135),(206,126458870571104),(209,12766160286994601107515),(213,864778000343957537),(215,8302021227051413110817),(216,8486488676033973280870),(225,14698569842),(227,1008911880117420065),(230,136354878455872),(233,87421711761561),(235,102815948218510),(238,1368199),(239,123705729695897),(240,343044507118220237439298888728319677956126),(242,123709621993496),(243,66496713050082214595928203),(244,1892519),(246,15503999177),(249,16644923622),(250,932350686586437665),(251,810745251450986635),(252,126457662824562),(254,104576031409769848825667615),(258,161630893957126),(259,8486150854381987700785),(260,34458075464564892649193495),(261,194621209362531),(262,91819019944070),(263,7600923335263932129311),(264,98416089710726),(265,124804368777350),(269,12885737536),(270,9298280537014675341427),(271,95117554827398),(272,99515601338502),(274,1139547611030405301),(275,9187564043225642967215),(276,1085491220020134002),(277,67706930159792552986853409),(278,554659706595276793534137548833),(279,15705333875),(280,32644945174223510810738702),(283,8043618172539877081231),(287,1008911879848075288),(289,842269349196734603),(291,7637758287067730985106),(292,72846082531392026856136735),(293,76171514199766513923891408),(295,1053944579802652841),(296,12349513875),(297,16711565465),(299,9150512881256066441231),(301,9187564039927443488925),(302,8634058125027579355278),(305,13355924648406880313355),(306,1139547610023682256),(307,309514329630174497402702397472),(308,623996742093032377855052742828),(311,6383294109016499798150),(312,711652313672458273),(313,139104395993248),(314,16980426905),(315,18777373921608059924054163248659177506),(316,9335151492319476555933),(319,94905288935630121780789279),(321,1135044009322422387),(322,15101116569),(324,1925241),(325,76171514199766513923522731),(326,1661872248266997774),(327,15435980864),(331,41875428490876228158385511650449162254),(333,12986944727088460570656),(335,126454307119132),(337,37782326473739374294351901),(346,106114483200033),(349,8486484171884657164403),(351,277328793864097631546246447120),(355,927828394523099279),(356,96217939026059),(358,1121523865665241272),(359,102815948390415),(362,7600923336368410181665),(363,7018308004812538888719964559761467),(365,9187559539076595622088),(367,15100797073),(368,7084382987553988771984),(369,9335174021313803460781),(370,972877036053012616),(371,309519165923766794971609792538),(375,127006143799443),(378,12148170866),(381,1085496714558021798),(382,12013690994),(383,136905640812658),(384,2535541388329872973888874172645402),(385,8855491084563197567006),(386,2535585955985303166299219354181646),(388,127008761233583),(390,27506087995559712257204246),(392,106692315775975040398090319),(393,16174686377),(394,9298212975317508284491),(399,102815814008966),(401,11946737721),(408,1532018),(410,2535581004225145997741678519263246),(411,132502762373262),(413,136354878718048),(414,65289668969503738597408801),(415,554663635604325655665584472097),(419,869296444452053127),(420,65289668825384701358342279),(422,11879653521),(423,8855085735304879136783),(424,128657491878089),(427,240188176272882659873069162527),(429,537328847096122236276697055372),(432,13892837519),(435,810744151738220686),(436,8892389088408227872910),(438,29079742750146929419105613692732178458),(439,7707909931336695836263705259753531),(443,8043645194133748531233),(444,788221754682327186),(445,1441278878714134560),(449,1558330689396105298),(450,132502896582795),(453,869298643206906003),(454,139104932995265),(455,6490995051169842055985286768762912),(456,8265123242997524987979),(459,9731956875),(461,2535526529422292022065112981692433),(462,9298023808194401697969),(463,7362824205291480153206371719323709),(464,13892739186),(468,8043618172539943247899),(469,729171),(470,16711631001),(471,10671571083),(472,1458311),(473,9150593972440189042721),(480,16711590002),(481,13892837530),(484,127003996045451),(486,1135012671697158205),(487,9187559539076864057458),(488,14228750536),(491,76169447853639547732762748),(493,1468229558448218118),(495,1139547611097399374),(500,127008761307271),(505,8634085138376321482785),(508,8080610766818475344011),(510,995414828620832910),(511,2072690),(514,1035908187906162803),(516,9298028294199628144764),(517,13892706443),(518,131953946124400),(519,65289669010057027776749704),(522,5111707018196975146580953457221654),(524,1085491219147604110),(526,75264487726098871252549734),(527,57491484122092335728539755907505143818),(528,297137347494716228791800496162),(535,8855301933380122583070),(536,127007485747314),(537,139101912785034),(539,15571149026),(540,71334740861516985543000203),(544,1099002567986659442),(545,8892344074404670046384),(546,11811512335),(547,8523350638987691802726),(549,309519165923762285324668370958),(551,9187564030580252598417),(553,9298240005718076661856),(554,10671480967),(555,123709554925713),(562,8855419053355559501905),(563,1121528812326477993),(564,932332543839125638),(565,8080619774019407945867),(566,1058469622054510790),(568,13892976775),(569,1925234),(572,123314603015258981840576578),(575,12765583798203610259485),(580,9335174030107010637969),(581,15237983426389368627217),(587,34155069282443883503108113),(588,9335174030109292724416),(589,116562259992721),(592,1085497266461343889),(594,27506087995559712257204238),(596,309512515282083774287235506190),(597,1121520013012082833),(598,932341891634405515),(602,129208120270962),(605,109412398870107956041179215),(607,1522279351851835410),(609,14295916658),(611,117112149532786),(612,124808731189362),(614,14161174642),(615,981901281160478835),(616,1794162),(617,4564076983260720467581598351704078),(619,240188176272918688670088126495),(620,1058460275534078091),(621,9150620974240502358075),(622,1013431426018943090),(623,114363102224523),(626,626472924402976964624937893966),(627,8855274878243026100282),(628,136355147202666),(629,837764649587949706),(630,136904768463029),(631,9731956871),(634,1121528813869990002),(637,1794169),(641,10588723865274370228250),(643,12987052816778052313120),(646,8855148809891133005857),(650,15235178610),(656,14161436786),(657,132506251927705),(658,13892706439),(659,16443400306),(662,10604478497),(663,13490135175),(664,1135035763589070963),(668,1058442131310518414),(669,4888575735318684794046332956573725),(670,15503868039),(672,9150666051479267647654),(674,126458870521952),(675,132502762283147),(688,9150566931048664883227),(689,136905641074802),(690,1121524415823806617),(692,1139543210769096880),(693,136903694655602),(694,100953275877079429279244362),(695,121510733349021),(696,139103322218696),(698,136352327688256),(701,139103053611165),(704,1950185636607000608),(705,1013430876934512797),(706,87971601817739),(708,37782879903088132489469969),(709,7526992244335807979656),(710,1008911880251736097),(713,1053956124741853319),(714,9150621011632421322785),(715,7969714102104837218440),(725,1008911880117485601),(726,1103501218133999731),(727,15705358563),(728,864753807128240192),(729,9187564043225643262066),(730,557139818393957665187208216715),(731,69521278381151396480745587),(732,13023694083004031041562),(733,1085496714558021771),(734,309519165923789312967666040849),(735,1099004767009914994),(736,8154442781860782784658),(737,15100780689),(742,9187564043226247241842),(743,15436030049),(744,1085494517749383337),(745,864778000343892001),(746,126456320385082),(747,129203757637771),(750,9187564043225106079889),(753,66496823744058005826723980),(754,127006076362867),(755,74962293209726507833589968),(756,13282196222757367775272),(763,1121528812863619241),(764,1080992019110232232),(765,14496718962),(766,1117024664621220008),(770,136905573703833),(771,58034195383254618657792033),(772,8892366588004559020166),(774,136904701575337),(777,14564294809),(780,102265722650739),(783,9298244509318174679241),(784,240188176162134633739417026586),(785,13577366650333038239821),(786,12987016787981905428497),(787,307042076882487431396084695084),(788,15101214873),(789,9298212976973084999866),(795,15101272268),(796,57491443542417847953778846112267059206),(797,1135039063399415980),(798,9298280541962477576307),(799,9187577558973267321032),(800,76171182131349388753494155),(802,136355549855856),(807,623997044287575771271648575603),(811,12987016787981637378080),(815,8855301948774091194429),(816,136904298930380),(817,76171514199766512648708300),(819,517286689366230118061172669833153459150879),(821,16711885004),(822,16980402291),(824,9187564043223227007144),(825,9298280537015010918515),(826,8633913994994620162220),(827,136350045986846),(828,134704335896755),(829,132506252443808),(830,12147957874),(831,16644882547),(832,126457662562382),(833,136353267212366),(834,14295441522),(837,9298023790048297885727),(838,1040428282691068039),(839,126456723038272),(842,119856365101171),(843,116010960339059),(844,9187514500330670375112),(847,123709085573234),(848,1121528813467541680),(849,279806791223248854758038175773),(853,224308426063974),(856,37783396411922745173442592),(857,623997044287575774020696080499),(858,111225787599529899735916561),(859,76171514199764863649734771),(860,6973711529761297465501),(861,123709018079385),(862,569518312498392242719450267763),(863,1121528813870030962),(865,14832836817),(869,2535566147130843148933458909454365),(872,9187564043226246914162),(876,981904029939548275),(877,1103501769634365555),(878,128656753188978),(882,37783396411922195417628704),(884,136903694655654),(885,1013428677374443677),(887,13892698247),(888,102266326540403),(890,87421711704209),(891,114363102126219),(893,8634058098081557733406),(894,11476983951),(895,8855419042361449373723),(896,16711852146),(897,14351864145614343323654),(898,827016490425324027076103684110),(899,11141275762),(900,98968060395688),(901,1008911880251703329),(902,14942159955973048975366),(903,15089733908562725388294),(904,15089887040847405711394),(905,123709286916241),(906,132505379938511),(907,3547451),(908,76473745650164372164190415),(910,121510599155912),(911,3547409),(912,810744701695393960),(914,7969898749689559416977),(915,102816351092904),(916,14832779468),(917,56826413324833400894414988),(918,15790705694060463783962),(919,71333560143779537324466315),(920,8855301933380123099169),(921,3514653),(922,128656753508487),(923,3023135),(928,3547423),(929,1085466478256726191),(930,7342856270845887489854323978526750),(931,14499591248083033849922),(932,215512333041766),(933,8892172915076358291622),(934,10551893430268634284049),(936,3187043),(937,12550717587),(938,123705595469969),(939,9335174029561080512725),(940,74961665903322865249484944),(941,98967590625448),(942,309520072249192106574746091552),(943,3383611),(944,3416379),(945,123709890977992),(946,126458535723155),(947,3350845),(948,80273610948675),(953,3547457),(954,3187015),(955,1013430876934668495),(956,3219811),(957,14647165200672710262850),(958,3219787),(959,9298194926832661831741),(960,15052993570294320398402),(962,16107659376),(963,117570471193471488694116358),(964,123709890961565),(965,128105655402662),(966,711649014735487006),(967,123709890822301),(969,3481935),(970,3514703),(972,3187027),(973,10671497359),(974,1035908187906162790),(976,132505379938449),(977,8486515705333084176584),(978,309512515282083774287235506198),(979,123709018439840),(980,10551893412126692425745),(982,3514715),(984,98967926169768),(987,98967590600871),(989,1013430876330262681),(990,1080944184179867760),(992,702641815480746012),(993,1116972981198831736),(994,7464550728467797728579036809797680),(996,3383655),(998,139104932790453),(999,126457931743375),(1000,67706930236360894685855896),(1001,3416427),(1003,1121528813467697312),(1006,9187564032779745624237),(1007,136904701239449),(1009,127008694313117),(1010,626446022704158281875865084041),(1011,3579064710499651502097),(1012,1058442681200550027),(1015,136904701649103),(1016,297140974714950986839901093940),(1018,264946977058590268120166260767),(1019,623996742093032377856596467912),(1024,9298167939323516395550),(1025,1080987069696835665),(1027,1878069771338743868),(1028,24181431311140196295327758),(1029,136355213721630),(1032,12323397906179002335311),(1034,123705729720467),(1036,264946674421302465400494309390),(1044,1085470326278955143),(1049,37782916774043986778521632),(1071,8486497689285307252936),(1076,13892722831),(1079,10671480971),(1081,69821922735937598269947930),(1083,15772000427),(1087,34156139261156903793066016),(1088,9335174027362191507637),(1096,1080969475833340048),(1106,837749804301860922),(1107,11879686289),(1108,864771402066083904),(1109,1769543),(1113,981864992377716826),(1115,1008886590141939808),(1118,23879015370781403396653070),(1120,8080538682834816122944),(1121,1892530),(1123,7637740264971633303691),(1128,1135006073687965820),(1129,2535585955985303143781221217329166),(1133,8855365002463449587776),(1134,75262716622464225555742864),(1135,34155991763780352463994912),(1153,9187559533578030284881),(1164,856711332602670283501880361034),(1173,9297870661063897899023),(1179,10551893412126692392977),(1192,37222805712219426084036016719066816529),(1200,1794151),(1206,136904298856608),(1208,114363102478475),(1209,136905372598441),(1213,1121528812259614893),(1223,326708294806515845435940535640251162910752),(1230,1504321028166901774),(1233,113813011112078),(1234,3383583),(1240,10551947470165694996502),(1241,1085463728873414795),(1242,932357836364963985),(1244,1292568830941724704),(1245,8264979067335235330075),(1248,12986944725439260139551),(1249,8486484160886587252763),(1251,8855473062466563088465),(1252,8855148803293056737310),(1254,12550758539),(1257,101164868780166),(1262,8855419025868775497821),(1265,10551947470165694996494),(1267,1008911880251637793),(1270,614091105900292572028834799814),(1272,309514329630138468605683433504),(1275,132506722082992),(1276,15503917191),(1277,1712329),(1280,127558852821167),(1283,3121505),(1285,1121515068766748853),(1288,3514721),(1290,1445708812874547232),(1291,29319845686888028321480733),(1294,123314123386405014953541657),(1296,3383643),(1297,2892123),(1299,1292566082363932698),(1301,1134987379708313724),(1302,981872139538481230),(1305,15503605935),(1307,3416445),(1312,14315123807345938333762),(1315,14698610835),(1316,9799024774),(1318,113809252556943),(1324,120407261962387),(1325,3383631),(1328,3416411),(1331,24181431293125797785845777),(1334,127558852591791),(1336,127005338452110),(1339,8486340029205837258813),(1346,932347939015483531),(1349,14497259667),(1350,14295441555),(1353,8486340030308973068315),(1358,3481969),(1359,1135030266030686301),(1360,1080987070167130256),(1361,3383659),(1365,87971601817747),(1371,8265127720761850642528),(1373,8633913992245169733770),(1379,96218677321870),(1383,14020088508102268911676),(1387,126457931743366),(1388,14497210569),(1389,15101190345),(1391,127007486197902),(1397,16711999689),(1417,123709555318944),(1418,1950091627960090650),(1419,13577312604388663763017),(1422,1720521),(1425,123615100291544634567647238),(1428,4612172457219889520669),(1429,16711950546),(1431,114859759342597481028821024),(1434,13356005721448725102666),(1436,1121528813870252208),(1437,11806479192865622130720),(1438,264946977058585753522872246294),(1440,123616834470152191827386402),(1443,34458075464564892649193490),(1444,29319698112917294823981070),(1448,15503868111),(1452,8043645193034236928064),(1456,13577312604388730871887),(1457,37781330205425513064038426),(1459,132506655146153),(1463,12802333154119516422170),(1465,9187577559523492823249),(1472,11806208973589042167833),(1474,1035941177416278200),(1477,136904298954960),(1478,4612208486017445355549),(1480,136904701657257),(1482,130307229155533),(1488,1121530463808970968),(1489,34155991687204313848217632),(1496,1080992019110232231),(1503,1085463728873414798),(1506,4612203982417885093917),(1507,1121528814205984976),(1511,1085463729074946190),(1512,932356186829086859),(1513,34458075581661781965504552),(1517,24181431311140196295327761),(1518,981886983818403975),(1520,1085463728604979342),(1524,11806479192865622065184),(1526,19647258430245742634549270),(1527,34156139369251542462447686),(1531,123705729687694),(1534,13577366650333239771216),(1535,1769555),(1538,544757697290793403921059741836),(1539,1720391),(1540,14094033031),(1541,7383693401798483610300883088785451),(1543,29319698112943136232964110),(1545,1121528812594897041),(1547,15503917257),(1549,132506655146185),(1550,37783396411922195417620512),(1552,136904701657289),(1557,15503999111),(1562,869287647553724561),(1563,972870438983245969),(1567,6789108968389117878408),(1568,14496686215),(1577,136904298832075),(1579,136904701575321),(1581,75263897245618936652988560),(1582,8633913992245169840270),(1583,309519165923712737481087778833),(1584,15503655087),(1585,788210208669253766),(1588,127008761307302),(1590,13289087122),(1592,72543814313632103021019278),(1593,936862535705018507),(1594,15638134985),(1598,9298244509316563935374),(1599,1121528813870399654),(1601,1121517817747382456),(1603,15772115115),(1607,10671472673),(1610,96218006151303),(1619,1720409),(1620,864778549428609088),(1625,91270203826323),(1631,120407194820742),(1632,537324012315302589081849135248),(1634,10671562897),(1635,8265069192108837552161),(1639,12322906976431257542726),(1640,12322906976431257542670),(1645,96217939001479),(1646,11946811527),(1651,62266099893248066233385094),(1652,1053944578527314058),(1654,8486367051903113371681),(1656,127558852501670),(1659,1062978720112394410),(1661,1008923428546789520),(1662,12987016787981905813536),(1665,9298244509318174744777),(1668,136905372663977),(1670,1085466478122352670),(1673,856725237389638869256136818714),(1676,9298140884736309698590),(1677,8043694749126906568850),(1678,1013423729169260689),(1691,96768768655499),(1694,129203220398110),(1695,129203220455454),(1696,74962256293718159898493070),(1699,136903292166328),(1702,16711803081),(1704,9298167906338033598497),(1714,12987070831177367224352),(1716,126457662718035),(1718,132502896591017),(1719,11843372707404541820988),(1720,1012654900665982928595003260938),(1733,101166815002762),(1737,16712007861),(1740,14161477779),(1741,9335151509363249029277),(1742,932346289680801930),(1745,13355924648408021327914),(1746,9298244509318241714317),(1750,62871780364736984255660168),(1753,124806650757288),(1758,9150566931049000927325),(1761,842272647530389643),(1763,1035942827086372998),(1770,927840490828922958),(1771,136354475171936),(1774,136354072518746),(1777,1035926881885814886),(1783,111234162421339913628229664),(1784,123315045737123898500644930),(1787,12987485162342346924063),(1791,842269899086766219),(1793,932341891634380939),(1799,1085497267669303441),(1811,12765583798204147130397),(1825,297135835857880420980431011864),(1826,3579078221848289452046),(1827,72845418363038630533013646),(1828,127008761045097),(1829,12322861933837510909966),(1831,455589439917763151975300726815),(1832,12349464745),(1837,8486484144393913065499),(1839,12550774955),(1840,11812520078),(1841,11812552870),(1842,11409866894),(1847,15503540366),(1850,1121528812259319953),(1853,96218610016398),(1855,11745435790),(1859,34156139369260889183739936),(1860,9298239962829606625341),(1861,8855419025868774957083),(1864,15503999145),(1866,1121528813870317752),(1868,66498483964537087903039633),(1870,321263112565330333312722423503567937839244),(1871,6789217058629136621704),(1876,8855491110951476633678),(1878,136354878177310),(1879,1080962878159519856),(1880,539769061058762446553242501160),(1881,38884381549102805915778324874065657998),(1883,9335174030110903369933),(1888,128658296430698),(1893,309519165923708233881460408337),(1894,810742502202146832),(1895,136354878406714),(1896,702645114417717281),(1898,16174686353),(1900,8855139800492855271457),(1901,940910601039015841510602686524),(1902,465519862336850895076083253388),(1908,9298140900131283918875),(1910,118761350307975),(1917,136355548913776),(1918,131956831314032),(1922,44131105699797613446176793),(1926,87971601727633),(1928,136354878668890),(1933,123709823385753),(1934,9297870667660967288857),(1937,102816350814342),(1938,9150666051479267565736),(1939,1892536),(1940,138553901154425),(1941,8855279415932480438384),(1949,954879131560116373),(1950,16174686381),(1952,11812552846),(1953,11409670193),(1954,80273879416966),(1955,8855301943827094438029),(1959,11812520075),(1963,12765561280206010277919),(1964,1121528812595183789),(1966,136354878570574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457007 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae3b980b706f5 0x31fc4948b350fb2 0xeec1db8927045e 0x8f404e805d1212) (w 0x1d40d141e391ae 0x1dac52d8a2108c6 0x31a405b891f06f6 0x17448483b7076a)) (q (w 0x2de46b823d011e 0xedc68e80a102fd 0x23c02e89090772 0x1e5a050c07511ae) (w 0x28448f846302d6 0x185c30a8a7100ea 0x24241db83b5016e 0x1b7c49088d700ba))) (q (q (w 0x2e4497837503c6 0x23c408f805d1212 0x112a04bc09d012e 0x90c15787e31206) (w 0x34dc4948867059e 0x24842f5837f001a 0x78c3b4860d0dd2 0x1b8c4978cf1124e)) (q (w 0x1b843a9851713f2 0x1aa4492823d0dae 0x23c04e805d1212 0x247c04b811f11ae) (w 0x28611e8c68811f 0x235c04e86a9124a 0x27404b86e1045e 0x1aa410d408f811e)))) (q (q (q (w 0x1fc0a48196812f 0x23c0868d70813b 0xcc4370822e816f 0x4363898b8a8173) (w 0x65a08fc7a10cb1 0x103448041499372 0x5fe389859e82d7 0x133427f83dd03f1)) (q (w 0x6ac2e182708347 0x131408041e38e16 0x7545558f0c8203 0x15fc27087288437) (w 0x8e651381948467 0x211440f81b31109 0x27240f0424184e2 0x1c37a8ce683c3))) (q (q (w 0x20da121c1530016 0x6dc0d989650b86 0x1f720d9c89d1e3a 0x33ec10e425f858a) (w 0x177400b42819672 0x165c12c812e853b 0x96607f851903d6 0x5a150c96112fd)) (q (w 0x291c36f822f083a 0xa962e284d11df6 0xe941d1824501bd 0xa8206fc7730e2e) (w 0x94c09342a1854a 0x14a43c742a59466 0x24f466889868597 0x5041758b14859f))))) (q (q (q (q (w 0x5ac15287bf0cbe 0x200c0538591081a 0x257c43a89dd0786 0x74c0d481db034e) (w 0x1c0be81a103be 0x29e150894f0016 0x27740e48ca70c41 0x197c48b88751202)) (q (w 0x18a44af416b80ba 0x3bc795815302d6 0x1c15080a7026a 0x277476c858e814f) (w 0x154450a8b3a82d7 0x5c03b8efc82fb 0x5dc0fc40778742 0x16b413c89928393))) (q (q (w 0x13e40be8eaf0cd6 0x1a5c19583390686 0x3bf4575823d18c2 0x253c12181c91df6) (w 0x17448b83550542 0x764401895f0352 0x5a0e4c07703aa 0x724555417782ee)) (q (w 0x5ac1d58e268393 0x5ae43a894f12be 0x3bf4077887319cd 0x2c00385fb09f2) (w 0x5041aa865f00ee 0x21d402e89170382 0x29c0e4894f10aa 0x3bec0bb40778542)))) (q (q (q (w 0x5ac03b85170c8a 0x197c39687ad1422 0x245c0e0814106aa 0x253c42a887500ba) (w 0xb7c15080a70392 0x1cb43d68a1102d6 0x17448b865f0382 0x5041aa80a710aa)) (q (w 0xa844a781c910ea 0x1dc068890080ef 0x29e16587ba80ef 0x1e242d184910c6d) (w 0x16842b981708283 0x5060a0816b8b4a 0x168c2398475059d 0x1d3439e879309ba))) (q (q (w 0x1bfc2e1883100fa 0x253c0a0893d0662 0x245c03b88970542 0x29c0b5414180ba) (w 0xe6c1d0893c814f 0x1dc44b82a1129e 0x5ac1ff899282d7 0x6a419587851202)) (q (w 0x7bc41881f1122e 0x50617e83250282 0x3bf40b5c873002d 0x17448b81410393) (w 0x29e0f580a683b7 0x240437f837503b5 0x245c1508077112e 0xd4a0edc78500ba)))))) (q (q (q (q (q (w 0x3c4179824f1656 0x17400b8a330da6 0x1b5c0a08efd1e4e 0x3bea0efc1db1326) (w 0x77c0f585a10a56 0x5040ed89930af2 0x21543aa87308283 0x1dc44b8141036a)) (q (w 0x1e9a0a0c05d122e 0x96401b83c5080e 0x145c77d40378b2e 0x1e140e4890083b7) (w 0x143415088971d16 0x245c0a08e8900ee 0x305c77e41c980ba 0x5fc0e4c1c90ae2))) (q (q (w 0x16820bfc1db1516 0x1dc0ed81fb0392 0x76e0bf805d0282 0x167c49e847514cd) (w 0x2a340e483d30eee 0x20c40ed8519050a 0x17448b850d02fe 0x1dc44b81411d16)) (q (w 0x302c6d141418542 0x27405b417f882e 0x5040bb41c9832a 0x17ea0edc14103f2) (w 0x10c40a086450a2e 0x5a0a0c14103b6 0x23c38641db936a 0x7ae047870e83bf)))) (q (q (q (w 0x29020f8c08f0ef5 0x23c3c04243811e 0x9e6047874684b3 0x1fc2142c08f0e05) (w 0x23c59142a5811e 0xb3e0478df08597 0x189a179c08f0f0d 0x23c50e430f811e)) (q (w 0xd660478e4286ab 0x9da1bfc08f08f1 0x23c08e4277811e 0x576047815c823b) (w 0x1ef2030c08f00c1 0x64c1d4408f8132 0xeae0c9852c8753 0x1f5a1c6c38d0931))) (q (q (w 0x127438c425b84b6 0x34dc328846e876b 0x5c11e80991402 0xede21584d1045e) (w 0x174a1dcc3451d29 0x25c2124c9e70492 0x144427c43bb8856 0xeec38a83bd8982)) (q (w 0x1b7c1db84d10cfe 0x20b462f8984876f 0x175477e86a91d82 0xfe432084750d1e) (w 0xedc268801714e2 0x124027805500ba 0x29c435481b08093 0x5c027805509a2))))) (q (q (q (q (w 0x1740b481f50092 0x9ac1748d368093 0x29c411e8d411722 0x7c17441b180ba) (w 0x364c33f401f80ba 0x7c69b86751762 0x3d1c70141f584d6 0x6c40fa805b158e)) (q (w 0x8bc02e842b1346 0xedc00b84d10dbe 0x151202dc0490816 0x13042a482db024e) (w 0xf44268842b000a 0x26d468e89a315be 0x124205805b002e 0x19fa024c3b70856))) (q (q (w 0x8f427984c10c9e 0x2f444d1846b0d2e 0xedc268842b0132 0x12637180170092) (w 0x12202dca85002d 0xad41eb40498daa 0x354441b885b123a 0x22740dd81b7037a)) (q (w 0x1aa44c241b192ca 0x23441a38e9e836f 0x1bc06282d905a6 0x6f441b891d005e) (w 0x6a44b28d510376 0x146458941f5913a 0x14bc1e881f5056b 0x216c34281a91456)))) (q (q (q (w 0x30d41c541f58366 0xff2169c0ff0322 0x1bc169801d089a 0x6ec0de8837123a) (w 0xf4428c89651aa2 0x7d42668b1d09f2 0x216c342889d0352 0x76a0fac4d10366)) (q (w 0x1bc169801d0892 0x6ec0de8837123a 0xf4428c89651aa2 0x6a42668b1d09f2) (w 0x6cc42d8685113a 0x6ec277883683b7 0x28ac620851912ca 0x216c26881f503b6))) (q (q (w 0x216a0edc89d0366 0x6c40d481b3056a 0x7d62048d508363 0x6a40fa802d0185) (w 0x115c4b2402d8362 0xb448e868b037a 0x6cc42d8613113a 0x133c27b402d8362)) (q (w 0x15cc20383fb0b2e 0x160c06185670f1e 0x6ec43d891d12ca 0xb441b81ad0372) (w 0x6c40d9885b0c26 0xb644e81a903b6 0x30e2d784c90a79 0x14840028c091575))))))) (q (q (q (q (q (q (w 0x6b62398cdd0476 0x6c625c81c3052d 0x6ce18a8ee91179 0x30220ddc1ad002d) (w 0x337411d8abb0a42 0x141988473002e 0xf611e803c83b7 0x28c32c818119ed)) (q (w 0x1b7c1b4826d0c5e 0x130c3044181858a 0x1b04354844109fa 0x261432c86550d8a) (w 0x2f3c01081810b5e 0x234416282a70642 0x1f720c0c3390686 0x13e429384c316e6))) (q (q (w 0x26640c086350cd6 0x60616289850d4e 0x195451586c50bf5 0xb140c0805104d6) (w 0x26640ed834311a2 0x12ca0c0c9850d4e 0x6c422187dd1a8e 0x1d40bd87010c6a)) (q (w 0x2f3c4d984ad0e5e 0x9ac162806503c6 0x274c1c2800d0192 0xeb41e0818100f2) (w 0x17448e833103b6 0x1964c286a71332 0x1e60b381550799 0x330459585270d8d)))) (q (q (q (w 0xbac0fb832518b6 0x26641ae80d90782 0x1dac35380650ebe 0x4d464781a5071e) (w 0x1e448e8155120e 0x3e4563898500ba 0x29c40b481670a62 0x11ca064c055012a)) (q (w 0x29c44c280c90d52 0xa0204ac055012a 0x2d1a064c5eb044e 0x2f8207cc24504fa) (w 0x24e00b823d0126 0x11cc19884af01c1 0x1e64090885a81c3 0x90c28085190656))) (q (q (w 0x5c26a84d318c2 0x1ec252848108f6 0x20dc49581b917b6 0x11cc4c6831501c2) (w 0x241c02e891d12f2 0x22741988ee912aa 0x11cc03240e19286 0xe840fc4121802e)) (q (w 0x11cc37086f082ab 0xc9c12a836682cf 0x59c00b417b8556 0x60620d826282cf) (w 0x6d44af875510a9 0x225c2868731037a 0x6f444141b9922e 0x6f448e41db91de))))) (q (q (q (q (w 0x187474341bd913a 0xc1c1fb80ac83eb 0x1ecc1d283a70cae 0x44463042458ed6) (w 0x98e16e85d08223 0x8f453887b10555 0x5c13ec1111cfe 0x2c214bc0750503)) (q (w 0xe02058c3a7022e 0xd540308767042e 0x45e08785510a9e 0xf6c20987750485) (w 0x1ecc52d846108be 0xe8c15981170b22 0x664087811b074e 0x1dcc3a0809d13c6))) (q (q (w 0x120c72285090a0a 0x17a41878b60822f 0x91210bc2b90566 0xe943258649050e) (w 0x2694000876b042e 0x1dd43e5819707b6 0x90c13c85510a66 0x117c668829b0b22)) (q (w 0x1e5c3df87eb08c2 0x120c2848505022e 0x333c18786488003 0xe0208bc7970fd6) (w 0xe9c196811b1362 0x45c3b98741074a 0x192c39b8194822f 0x2dc0f585e9028a)))) (q (q (q (w 0xf6c08b82150432 0x9e43ba87670f96 0x154c2a7815d06aa 0x120c28485050aa2) (w 0x45e000808100fe 0x46e2c88a230c71 0x39607b80e50e75 0x118207bc227002d)) (q (w 0x23ba0a2c70508ca 0x279a10ac90d0296 0xb9210bc2c30582 0x1a941d94219805e) (w 0x2132143c51f044f 0x27ec3c742b5827a 0xb0e2dd80168583 0x5a018c51d0061))) (q (q (w 0x11440624217842e 0x115464740c5819a 0x207c0df8864819b 0x13bc06341bf9da2) (w 0xf8c20742c580de 0x1bc03683d10012 0xb660d4834885a7 0x6a416c85a513cd)) (q (w 0x6a419e80cd00ba 0xcf216cc0cd00ba 0xb6e066805d0352 0x169c3c781850061) (w 0x4b408282d28063 0x279c01782190266 0x6a416c82db0062 0x1632018c0cd00ba)))))) (q (q (q (q (q (w 0x1740d480310b4a 0x33b44ad4031819a 0x76e0ed88f6830b 0x16344f3802f0589) (w 0x1740d485190c26 0x902018c031019a 0xb4e0d582c58b86 0x17401882d98e16)) (q (w 0x1e3c2d04031819a 0x9044f385d30a32 0x101c066805d0352 0x170c0d542db8062) (w 0xb6c01782dd8e16 0xb4a017c0cd00ba 0x1ec216dc0cd00ba 0xaae15582ad04aa))) (q (q (w 0x170477642ad802e 0x5c42d085670f1e 0x4b40188007020a 0xbc0d482db0a32) (w 0xba408585a085d3 0xb6c28c82e5025a 0x42e01780070352 0x4cc12a82170011)) (q (w 0x14bc1e880c50432 0xbc09681051882 0x1744f3858d0e16 0x4b6066810b0352) (w 0x4ac081834d0011 0x279c2c6870b0352 0xc5c12a80088257 0x8c06282910256)))) (q (q (q (w 0x4b4309802f0352 0x33408589e70e16 0x1a9c1d9400980ba 0x42c385812d0a3e) (w 0x1b62011c05d019a 0xdda095c3ff0daa 0x16a41188391082e 0x1d401085fd0bb2)) (q (w 0xe741cc80c50446 0x6241f981030c3a 0x6a4267817508e6 0x100c2c6802f08ea) (w 0x126c66384510a3e 0x279c28987a10372 0x8c0c28005005a 0x1c01886c30256))) (q (q (w 0x4b4309800909fe 0x174066810b0e16 0x4b428f83b309f6 0x334085805d0e16) (w 0x14f2010c3310013 0x1a9c01081850db2 0xecc00380090dc6 0x42c385812d0a3e)) (q (w 0xcc2004c05d019a 0x6141f584ff099e 0xecc00386e30d4e 0x1c2c09685130a3e) (w 0x8602e80cd0216 0x2401084fb01cd 0x147c30983b308a2 0x1c2c2c6812d0d86))))) (q (q (q (q (w 0x1406680310216 0xeca004c05d0352 0x1c2c26886a5075a 0x6f44b2402180ba) (w 0xb60fb80168047 0x79c0c681030739 0x6a478d402f80c6 0x17416280210ace)) (q (w 0x1740d740318042 0x682010c0210062 0x331400a40318352 0x1f040e281c10022) (w 0xc40b481591182 0x6a452c800900ba 0x44662823e8063 0x22dc45481d1039e))) (q (q (w 0x6a452c800900ba 0x1612062c0210062 0x31601080c50352 0x67c0418607116d) (w 0x2402e80c5038e 0x8401881a914b2 0x5643038ab68107 0x2964018808302d2)) (q (w 0x2402e81a90042 0xc624d846e8043 0x1742d58cc5038d 0x2aac04d80168107) (w 0x20c02e81a9034a 0x26e16085a08107 0x6fc09e40c58c6e 0x39e0d487a6819b)))) (q (q (q (w 0x7942c28f051151 0x15dc55585a70a32 0x42e004805d0352 0x17428c81bf03c9) (w 0x33602e80cc8257 0x4ae0d4812b0b49 0x39e095810b01cd 0x14640e9801b17ed)) (q (w 0x88407d81cb002a 0x2402e88a90022 0x6a42c281a91556 0x3bc314401b81ce) (w 0x2fdc0d0804f02e6 0x840d4801b019a 0x6a42d2401b8106 0x6c3cd8c8e8107))) (q (q (w 0x6c2e1852c8037 0x14640d4809a819b 0x6c06682410ba6 0x200429b40cd80ba) (w 0x105c3c88a6103fa 0x178c26740e7999e 0x3ee1e5844d08a2 0x2a2c08281e70455)) (q (w 0x6a407d83d10466 0x1c2c4f3858d0012 0x8dc1e4410b80ba 0x11cc08580ef0456) (w 0x11d437380e707e6 0x331c01080f503b6 0xfec00483ed07a6 0x12e402e801b019a)))))))) (q (q (q (q (q (q (q (w 0x3bc3f240e789e6 0xe4c006410b8b2e 0x298448c812b872a 0xfcc66784170f22) (w 0x42c11580630da6 0x13cc61b80e70046 0x163423a81a90972 0x331c01080f513ce)) (q (w 0x334385800907a6 0x1bb2073c05d0036 0x6e430e8bfd0d5e 0xffc1d9802306ea) (w 0x296c3528a370fc2 0x76c23a8ccf0f22 0xf4c663802101ea 0xecc4f385130f42))) (q (q (w 0x1c2c07384f90a3e 0x8e00d805d019a 0xecc011828907e5 0x1c2c07384f90a3e) (w 0x8e00d805d019a 0x39e07d80ef099d 0x44411e81f71a6d 0x24266822b002e)) (q (w 0x1a9c0c2805d13ce 0x174385851f0766 0x16340d484ff01ce 0x17438586130a26) (w 0x6c06680230042 0x13e2011c02309fa 0xf44226818901de 0x6a42cb8725017e)))) (q (q (q (w 0x2941f640bf81fe 0x1c2c28e80230012 0x13fc00d805d019a 0x1b0c228818901de) (w 0x6a407f80bf0c26 0x3344f3858d0e16 0x49a05fc01b00ba 0x8c3d0890f014a)) (q (w 0x1c2c28f89e70012 0x39e02e801b019a 0x3ee01084cf09f1 0x1e445308bff1a25) (w 0x3ec23983f3199e 0x331c07a847507a6 0x8c4428021042a 0x17400d80cd017e))) (q (q (w 0x2fe07384fd01ce 0x174073c6a90309 0xee42ba40fb8036 0x174385851301f6) (w 0xf2c25886850036 0x1c2c01180bf078e 0x8e00d805d019a 0x279c38586850935)) (q (w 0x1aa402e80230036 0x1254309803f030a 0x6c011870b13ce 0x158c2df40bf80ba) (w 0x90405385d2819b 0x17401180bf093e 0x1aec4f340238036 0x29e02e81a90482))))) (q (q (q (q (w 0x1654041c0230105 0x165205fc05d0036 0x6c02e80bf0a32 0x6c02e80a705ba) (w 0xd1436740a78046 0xd40068e470bf2 0x6a404380eb0066 0x21e4f3858d0e16)) (q (w 0x6404385fb0455 0x1c2c28f8009003a 0x2fe02e81a912da 0x4bc609834b001d) (w 0x3ee28f80ff151a 0x19c331869d0c09 0x3ec11584d9010e 0x35342bd86b31cea))) (q (q (w 0x147c4f3858d0012 0x1740d4896d0e16 0x162c15d4067817e 0x19c42f83c5006a) (w 0x279c2c68009017e 0x6a44b6870b0a3e 0x3bc74c406780ba 0x3fc54684f907a2)) (q (w 0x6a44b680e6810f 0x6c01180a700ba 0x41405e83d0817f 0x340c88d1b052a) (w 0xcc01a839d005e 0x8b403180eb0196 0x163438581a90456 0x68c04340bd93ce)))) (q (q (q (w 0x31c11b802e81cf 0x13f41f68401019e 0x39c11580bd00c6 0x19c05f83ff0032) (w 0x279c2c680210012 0x8c4b6870b0a3e 0x29c02e801b0352 0x32c51980a88033)) (q (w 0x3c40c38317073a 0x6a427c812f01de 0x2c00c80230012 0x2e00d805d01fe) (w 0x2a017c05d044d 0x1124076801d050e 0x1e3c2bd83d100de 0x2a3400d802100ba))) (q (q (w 0x1474392400b8032 0xecc352817680cf 0x2c04385190a3e 0x6c02e81a900ce) (w 0xda005c0ff0032 0x6a400589e70a32 0x45400d800900ba 0x19ca005c01b00ba)) (q (w 0x15ec35283b30aca 0x8401f801d182e 0x6c041858d0032 0xc5c097403780ba) (w 0x32c0198291001a 0x62408c8237018e 0x18c01080230352 0x1634004800b0456)))))) (q (q (q (q (q (w 0x17400d808313ce 0x9540994067806e 0x32a043c033019e 0x341ce82990872) (w 0xf841e880870256 0x6401181a909fa 0x24005822b00c6 0x414081803713ce)) (q (w 0x174041858d00ce 0xa5474e40878036 0xcc01a800d07a2 0xcfc11b80c70196) (w 0x19c0818105010e 0x279c1158063006e 0x1740d480830b1a 0x8c00d80210012))) (q (q (w 0x8dc1ad40358016 0x16340d4833f0322 0x147c017403793ce 0x1c74076801d0a32) (w 0x147400c8023006e 0x2c11580630042 0x14644f3858d0012 0xde02e801b006a)) (q (w 0x2400583970455 0x6c01a851913ce 0x3b5431d406780ba 0x74239805708b2) (w 0x1744f3858d00c6 0x494148812b005e 0x111c06380cb0066 0xf44031803700ce)))) (q (q (q (w 0x147c2c689e70456 0xd428c85130a3a 0x2402e81a90016 0x1714011801b0042) (w 0x17400d82d90032 0x61a00cc3310017 0x13e200dc103070e 0x41437184cf050e)) (q (w 0x1cac115815f030e 0x240d4806d0712 0x279c2c6870b0016 0x62010c01900ba) (w 0x30dc02e870b050e 0x57c00d800d13ce 0x2c02e870b0b1a 0x2ba00cc0210352))) (q (q (w 0x3c0198c3f04aa 0x56c07f801b0312 0x240d480190456 0x279c2c6870b0016) (w 0x40200cc02100ba 0xcc1e8800f05ee 0x162c0ad80ff0e4a 0x18c037822b0c26)) (q (w 0x16344f380210032 0x2402e81a90e16 0x44c16940098016 0x2200cc05d0012) (w 0xeac442401b8b86 0x169200dc05d0036 0x6c2e985190136 0x6a40048019002a))))) (q (q (q (q (w 0x314296401580ba 0x78c28c85a51626 0x54004805d0352 0x22aa004c00b01a2) (w 0xc6c5d0400b8a02 0x16043df40159d2a 0x6e41480168033 0x5a010c3710749)) (q (w 0x362c00b40238222 0xce4dd8944805f 0x95a01ace911e49 0x22f201bc07517c2) (w 0x262c184841707a6 0xc144cc4057845e 0x8f401b80570da6 0x241400b814b08b6))) (q (q (w 0x15d44a989630766 0x2922031c1930d4a 0x19e3468d370e0e 0x23fc2c4881d05a2) (w 0x52c774823d08e6 0x1d45f0406d8066 0x54447f881d00f6 0x241c11e855108e6)) (q (w 0x301c0d9406f91ee 0x116c0c984a90362 0x1d413e407b8656 0x3184239807b0107) (w 0xffc036806f014a 0x1b6004801700c6 0xbf43a18d370421 0x8f40098a330222)))) (q (q (q (w 0xd7406d8bec8027 0x60400982cb050a 0x90c16787510416 0x1d7c5518a110a0e) (w 0x25341d1876b0ee2 0x171463084730656 0xdd44a989471162 0x25542ae855b11ea)) (q (w 0x25541ba86b1002e 0x24344a988f507fe 0x18c036894501ea 0x1a9448240138326) (w 0x8f401b805680c7 0x5c352845b0da6 0x5aa02bc0630296 0x1a942ba899906ea))) (q (q (w 0x2403180570296 0x148c088835280af 0x218a037c24f00db 0x3184195806f0d96) (w 0x241c00b88ff11de 0x4c02b847307fe 0x1ee1ba887280df 0x52c0c980a501c2)) (q (w 0x1bc00b845b07fe 0x1e3a037c01300ae 0x168c2d285790c3e 0x6a4124852d095e) (w 0x64c02b847300de 0x148c42540578026 0x24340c9814d036a 0x1b41d4887280df))))))) (q (q (q (q (q (q (w 0x11cc0378c61049e 0x1a941ff895506ea 0x243447a801312a6 0x1862009c01700ae) (w 0x52c03d4057858e 0xb4411e806680db 0x1be009868280cf 0x8bc03780a1002d)) (q (w 0x1b400b406f8da6 0x15d4482899900f7 0x2592037c06f0d4a 0x1ec4c6408780f6) (w 0x28603783fe8137 0x242c053c07b1285 0x286050801311e6 0x84c04c825d14e1))) (q (q (w 0x5c04cc5930612 0x11cc054c3e50862 0x262037c06f0142 0x377423983e50862) (w 0x1bc00980171262 0x331c291820e80df 0x92204cc19305aa 0x1bc04c81930126)) (q (w 0x19b401a40138026 0x1a944cc406f802e 0x3774037801700da 0x11b2037c01300c6) (w 0x1ba01fc03f07ca 0x1502037c5750012 0x8f46308a330a2a 0x9143254093802e)))) (q (q (q (w 0xa5c40440998906 0x24a050c14b082e 0xd4a009c06f0026 0x150412784c90c52) (w 0x8f463081111466 0x27c047406f802e 0x8f402b827c811f 0x11dc2ae859080af)) (q (w 0x31840a789988127 0x1f8404c409f8daa 0x2be36f80128133 0x26201ac035002d) (w 0x5a010c76b0042 0x12bc2d140998de2 0x2f60d481930492 0x1a9443c813b02d5))) (q (q (w 0x4c03186d5079a 0x15bc11781ec817f 0x89c0578013017e 0x1dcc04f40bf8326) (w 0x152420884630f2e 0x4d41e980370d2e 0x5c4398309047a 0x1a0c01bc99906ea)) (q (w 0x18c11786d50d4a 0x29c402c8aba80c7 0x2bc05f8062813f 0x8bc01a40638026) (w 0x2403180af017f 0x11c3e140638aea 0x4c024822f07d2 0x18c023c6a5015e))))) (q (q (q (q (w 0x19e033801680c7 0x18e03184d10025 0xda062c1c316a1 0x8bc60d87630daa) (w 0xd435289050d06 0x15c00b4037845e 0x2bc01b806280af 0x4c268804b0026)) (q (w 0x2f46818762806f 0x4c11786d5006a 0x134401b8063015e 0x4c26880470026) (w 0xde37881268027 0x288451b866704fd 0xdd43b5876d0ebe 0xde01b8016808f))) (q (q (w 0x3b3a025c0130cfd 0x52c78840638026 0xc9c17a82aa815f 0x2f600b823b19ba) (w 0x4c0c984730005 0xffa063c0630096 0x7ac3cf40cb8096 0x32c79440cf897e)) (q (w 0xa063c013018e 0x12c23940038326 0x2fa406d80f88197 0x1dac13f835f1676) (w 0xdd439c89a50ec2 0x1b940ce40db8296 0x1fdc20c40e186ea 0x170c1cd882c81cf)))) (q (q (q (w 0x14ec15a88710666 0x8a433d85190b3a 0x20b42e1887081d7 0x191430e84971652) (w 0x116c20b801d01d6 0x3ae353894b06ea 0xf9c073840b0f39 0x3b624e89ed07ba)) (q (w 0x3474154805918c5 0x20b400b8a4d0b26 0x187402082af057a 0x3d7436e80ed0c8a) (w 0x252c07086e501d6 0x1b9c27480030d4e 0x4c03180af06ea 0xe02580cb018e))) (q (q (w 0x16624e8c7d01cd 0xe001804b09a1 0x65a025c2d10941 0x2b641e84063823a) (w 0x8d438440af8c26 0x31e192832705ea 0x2400980030399 0x3241708e948007)) (q (w 0x2ce45e3862d0cd6 0x3ba43f340138112 0x3264b28943106e 0x210c03e80b1126d) (w 0x1d0438f8be9103a 0x1ec4a240b18ee6 0x23ca065c9c111ee 0x1efc3b980b117d2)))))) (q (q (q (q (q (w 0x140428f80c90196 0x33ec079821d055e 0x4c23a82830966 0x4e00185eb0da6) (w 0x18b4338866b0029 0x560448bc704c6 0x1e8428886b709f1 0x4c00186d3002a)) (q (w 0x19ac03483d08027 0x220479e87b6802b 0x3adc318844d049a 0x17ac610801501e6) (w 0x8bc298800318fe 0x17dc01440138026 0x2a7c1e68806802b 0xc6406981910eda))) (q (q (w 0xbfc27686c90656 0xa44b986708053 0x369412580890402 0x2f1c30d8b39055e) (w 0x147c2f583ff08e6 0x64c00a85010192 0x13d200ac00307fe 0xa6001801301ee)) (q (w 0x23d4479858911fd 0x1dcc1578be9103a 0x27041e887bf01e6 0xa4280861f0192) (w 0x5423a8cfb00be 0x4c239819307fe 0xa7400140158006 0x14442d94029802a)))) (q (q (q (w 0x4c00a80290f42 0x8bc21b40138006 0x5c11e8090802b 0x8f434b84f88053) (w 0xa6014805f802e 0x2d0425e82ed01c9 0x96403082850392 0x46c08b854f02ba)) (q (w 0x4282807f0102 0x9b43ad40018a12 0xc009802880d3 0x264c03d89008053) (w 0x11c1bd40898906 0x23cc4a1818b06ea 0x22623280890193 0x21e47b80871289))) (q (q (w 0x2d043ef83551085 0x228c47c864b0c46 0x108415c83a68197 0x1ab406583f7015a) (w 0xdec1be88a30b8a 0xa9c19c8068815b 0x2ff415788ff18c2 0x8f42ef85f30c96)) (q (w 0x9f403a813680d3 0x2b40348a6d07a6 0x2a7451b8b2f002e 0x1efc3dc87b50ee6) (w 0x241c48085510b22 0x1ec4c940ad91ea 0x2d22069c94f0197 0x315c42d40838106))))) (q (q (q (q (w 0x233c04185010002 0x1714356806d12f2 0x662036c0170296 0x51c16580b70102) (w 0x315c425835510e6 0x5c28089471162 0x269450889c10126 0xdd41bd876b0ee2)) (q (w 0x2b4069806d12aa 0x1b4064893080db 0xc01480870112 0x139c47940298026) (w 0x32c24180a680db 0x5a041c46500da 0x2d0425a88df1c92 0x28dc25d8b2f11fe))) (q (q (w 0x1ed410587731546 0x16443bc87bf0f66 0x24042a887490d56 0x23e4451890711e6) (w 0x2262e280030d5a 0x250c23980a10135 0x10a044c08900f6 0x9e41f883f717fa)) (q (w 0x24c2ad87490efa 0x2a7450889c10b22 0x1dac3b7877114b6 0x25544a7837506f6) (w 0x22447a89471262 0x171435680870106 0xc009802907fe 0x1644503836e8027)))) (q (q (q (w 0x113c37883ec8053 0x135c280801709fa 0x19a40bf4043882e 0x20e53087d303fa) (w 0x1ce40e483ad10a1 0x7c412c87db0106 0x22ec41680430a9a 0x190c3548ec112ce)) (q (w 0x11dc23e84850296 0x1a6c6cd404388ea 0x39ec5df872100a2 0x21c4244801705a2) (w 0x152c2a9882d00ea 0x105c1ab8bdb1012 0x10c0a586a91d82 0x1b9c36985d50d02))) (q (q (w 0xce412840438006 0x1fa412882208107 0x3944378853106d2 0xabc195882d002e) (w 0x1a045f48b3b02a2 0x234c02380750d52 0x52c0db83750aa2 0x1c82021c0430baa)) (q (w 0x21e16884671826 0x23fc2c4881d0f42 0x1c0400b84730782 0x2261ff890711e6) (w 0x482032c065002d 0x97c766409387fe 0x21e1e0808708ce 0x52c0a8809b802e))))))))) (q (q (q (q (q (q (q (q (w 0x97c6ea40a18aa2 0xf04050801708ce 0x11d42dc85908143 0xdd42a887010142) (w 0x10c044814b0126 0x252a021c0030026 0x10c00980898d52 0x11d424280868127)) (q (w 0x21e3d080868143 0x37dc24540a7904a 0x2fa4058876b0f7e 0x5bc1d440ad8156) (w 0x2e0475840b1826a 0xf54282843b0ed6 0x2d244048151134a 0x424058819714ce))) (q (q (w 0x80405682b1056e 0x28405380ab00fa 0x23d40c983ad1096 0x5c00183c112aa) (w 0x252c00e870103f2 0x4c04983ff1262 0xfb2021c0430006 0x24e27e835907de)) (q (w 0x1b4c0db40a780c2 0x2c62dc8cfc815b 0x2b41ba85511dfa 0x2b634085d50296) (w 0x3265108d6903f9 0x195c28080010125 0x15342a780c90f66 0x22ec241841706ae)))) (q (q (q (w 0x1aa477e8ec112ce 0xc2ea814b0d5a 0x2b400b86f10d02 0x4c04480430026) (w 0x1ecc52d899c8003 0x24e00084728113 0x7d42c885c70621 0x23fc1ff89070aa2)) (q (w 0x23f4479890100da 0x12e43c9856c815b 0x29c4d884150e7a 0x3243d986570a02) (w 0x2040d688cf12f2 0x20242a6854f00fe 0xc544c9848306ae 0xb5a053c14b131a))) (q (q (w 0x2c40a5819316de 0xffc05383750aa2 0x5c056814b0d5a 0x26c4104827e814f) (w 0x1dcc3a087171676 0x20cc40782b90566 0x62c1ba8ea9159e 0x24ec49e89351286)) (q (w 0x24c05680a707fe 0x402180030026 0x14e473d83668127 0x2cec18582a4814f) (w 0x2a743b586ed1bde 0x1ce439e89a5146e 0x2b61ba81990112 0x37c3e486030b95))))) (q (q (q (q (w 0x8145f787eb0fc2 0x1d3c2f083d5162e 0xae417981df0486 0x50c0a3887f0566) (w 0x43c6f783588163 0x296c05680890fc2 0xf640a281370a02 0x140c0ca40898102)) (q (w 0xfbc5c240ad86ea 0x13f44258359068a 0x1fc32b850100c2 0x140c39681971422) (w 0x156c04480b1015a 0xdd4014861d0aba 0x23d435683ff12aa 0x251c2328931129e))) (q (q (w 0x11cc4a6894b1162 0x10c00080930006 0x151423940018026 0x2542014c0010026) (w 0x1c4415f82590902 0x155c2aa82611c9e 0x8e4195832d065e 0x255c45a87a5167a)) (q (w 0x209a021c375128a 0x10c06d87a9010e 0x255c47b83ad109a 0x190c4ae8033128a) (w 0x1c041ff8965002e 0x2f4a021c0031266 0x1d84727827f0572 0xc3439c832b04c2)))) (q (q (q (w 0xdd44d887a50472 0x7f406e80ce80c3 0x278c04e87ad0102 0x155403080db0e5a) (w 0xffc4b2837505ce 0x25144998957116a 0x1514021895f0722 0x23dc019802912ba)) (q (w 0x52000c0130002 0x134436f80030bd6 0xa636f80008027 0xc2403483d30519) (w 0x1522021c0171402 0x1a5c02a81f50a96 0x29c404f8abb0bbe 0x1d400b823d1402))) (q (q (w 0x8bc36a89070086 0x23cc001802911fe 0x4009806d1202 0x52009c00109a2) (w 0xc00085eb0dbe 0x15636a80008087 0x15bc67e83cd0031 0xa8430c40198a96)) (q (w 0x329c09b4061847a 0x29c404f8eb280d3 0x18400c806900ea 0x8f418483d30d2e) (w 0x5c00185f1045e 0xa402a80430002 0x9da00ac029002a 0x2ff43e2855b0d12)))))) (q (q (q (q (q (w 0x2a742ef8edb0dda 0x1db43b78a01146e 0xdd430e837b002e 0x8bc49d86d51286) (w 0x22b449e89350dbe 0x4c0008043002a 0x18a009c00109a2 0x259c45d88711526)) (q (w 0x14408f40158326 0x20b43ce89b305a2 0xa62a18ad68033 0x6340c4831d1e75) (w 0x10a40b0806b0a92 0x542af887080ab 0x2ac100805480c3 0x1e741de801907a2))) (q (q (w 0x18e28d863c80ab 0x15400c807d00c1 0xc1de8193130a 0x1bc41d680290d52) (w 0x1b5403187650baa 0x5c00180010026 0x9ac6c983668033 0x21473d82a901b2)) (q (w 0x317c43f882d055e 0x1b544c283750c3a 0x1b7c7608efd0906 0x1d9435486f10f3a) (w 0x1561a18e508053 0x42ea80290005 0x1a0400b80190026 0x134400040138026)))) (q (q (q (w 0x2d041bf40138026 0x1a1c3448bfd0c8e 0x114c50086ed0bbe 0x22d436f895d045e) (w 0x1db451b893312ae 0xdd41bd876f153a 0x23dc00086d512ca 0x5c009804312be)) (q (w 0x426880130a8a 0x4e09f84f88003 0x2e342ac86650545 0xa61e3821c8033) (w 0x252a021c369002d 0x9ac00b406182c6 0x1ae68e801680d3 0x5a036cd9d002d))) (q (q (w 0x23400b407f9b5a 0x2166b680168103 0x5a043c641002d 0x1f4400b4089870a) (w 0x24e1b38016811b 0x5a04ec6b9002d 0x19d400b40ab918e 0x2c63a58016815b)) (q (w 0x5a064cdff002d 0x1d0c00b40cb848e 0x34e5f08016819f 0x5a06dccdb002d) (w 0x22c00b40dd85de 0x38617d80168117 0x5a072c379002d 0x12b400b40e786da))))) (q (q (q (q (w 0x116022801681d7 0x5a076c2c9002d 0x7c00b40f198ba 0x25604a8016803f) (w 0x5a01ec03d002d 0x325400b40f382f6 0x286050801681eb 0x5a047c08f002d)) (q (w 0x15400b40a7814e 0x27e04f801680ab 0x5a063c0c7002d 0x7433d40178096) (w 0x665e280188097 0x3534335875707a1 0x3e60f784aa81ef 0x124c21280810cb1))) (q (q (w 0xef41e840818c5a 0x167a07dc66b0c7a 0x444140ff8ae2 0xf0a080c05d11de) (w 0x784446410382ca 0x3cf4051410980ba 0x20dc18a8bda8147 0x2274774889d1286)) (q (w 0x43e0ec825a8217 0x11c4275889101e5 0x7540a9846903ba 0xf0c1b081a500ba) (w 0x49c19d40f381da 0x202a088c1f30e6a 0xa02089c05d0006 0x444089811586c2)))) (q (q (q (w 0x2a2089c111017e 0x44c054c473018a 0x21dc7a140c58222 0x11c007807517d2) (w 0xdd42a8808311a6 0x2614449894b0f3a 0x17435488fd1226 0x1b7c01386d300aa)) (q (w 0x151406286d3010e 0xce40538202808f 0x3cc043806d068a 0x11c1b086d3034a) (w 0x1fa023c0c500ba 0x3014100849b114e 0xe41e5857b00e6 0x1746a680f7075a))) (q (q (w 0xe541128055004e 0x20b407e862480db 0x5403a826f01ce 0x7fc53b88710aa6) (w 0x224c4e18de300da 0x244c45d896712b6 0x3bf4354827511fa 0x174112802b0daa)) (q (w 0x560628055004e 0xc423a8c5f1059 0x1444335842308de 0x9c0248f45148e) (w 0x244c47e89850a62 0x271c62f402b80ba 0x256c0158869105a 0x1aa447e8913130a))))))) (q (q (q (q (q (q (w 0x17400a8ec11dfa 0x1fa00ac047018a 0x80c453849b00e2 0x69407983cb0072) (w 0x17407b83ad1a9a 0xd841128093004e 0x40c7a2402b80aa 0x14c4018c3610092)) (q (w 0x11c01380150056 0xae2398015818a 0xabc01685bd1039 0x11e07580ac8073) (w 0x241c47b803911e9 0x21ea01cc8ff1202 0x2ba036ca9f142e 0x6340c78201020a))) (q (q (w 0x13421383570a96 0x13602e84111a36 0x13e45d886790d99 0x94c1a2851f064e) (w 0x1cc1008c0480e7 0x31c455084b708a2 0x1b402689a308de 0x24744aa8837091e)) (q (w 0x16f4486404d80ba 0x2092036c915103e 0x107a03fc94d0d6a 0x20cc567843d07ea) (w 0xc0413389f10eba 0x2a7403f85510296 0x1db43b78a21146e 0x1b45f483750ed6)))) (q (q (q (w 0xec22d805d009a 0x1804419404d8212 0x1bfc2a8830116c6 0x245c4c3894f1326) (w 0x136084805d009a 0x9645f680b70569 0xcac1a2843f0aaa 0x393c43f8833091a)) (q (w 0x2594019882706ea 0x22d44ab894508a6 0xe4026890f12be 0xabc1ce802d0212) (w 0x1b747a2803b008e 0x13441e083ff00ba 0x31400a802b004e 0xce36e88a4805b))) (q (q (w 0x28ac45b83350021 0x21a403a808f1166 0xac01986dd0816 0x21a420584d10212) (w 0x5401383ff005a 0x1cc1014011818a 0x69407983510156 0x1741d081a708d2)) (q (w 0x11cc013803106c2 0x4606280150022 0x39843d883391e4d 0x560f480551cde) (w 0x31400881e902ad 0x2a2c32740118012 0x1014015c5171a9a 0x59c33f86d3010e))))) (q (q (q (q (w 0xc756402d8022 0xb601684728067 0x198421982e3008d 0xed4049846f18a6) (w 0xe60168011044a 0x3d1401dc4cb1655 0x1cd401c85310092 0xe60088055005a)) (q (w 0x145c6a683b501fd 0x1012026c67f0022 0x134298803b0816 0x1cd4008867f0072) (w 0x1740194039805a 0xf4426f85b48067 0x2b6c7a2877702e2 0x1cd428b86dd079e))) (q (q (w 0x440198039005a 0x13619184a88077 0x28ac4548211041a 0x1b7445980b5114a) (w 0x13441ff873500ba 0xec036c40b00ea 0x1bda01dc039005a 0xec1d084690d3e)) (q (w 0xb400887350072 0xfc008402d8012 0x21a47304039805a 0xdd402082af085e) (w 0x2fc1ff889d0606 0xc44d8883112e 0xb405281e900ba 0xb400887ef0072)))) (q (q (q (w 0x1a4035801e8077 0x39946748e61013e 0x7a401c803b06c2 0x46004802d0022) (w 0x7e02e80030ced 0x18c3358a0b07a1 0x19ac54583d0805b 0xce4016403980c6)) (q (w 0xee04086d30086 0x834515804d1165 0xe405a88a90422 0x1742058075004e) (w 0x20436985d50022 0x7c02a803b0dbe 0x20c524403f8022 0x3d642378093084e))) (q (q (w 0x441c685110926 0xe3400840418e6a 0x1b141934043803e 0x15a424986530336) (w 0xfc02080430c62 0x4402e84e500aa 0x1012021c45b003e 0x10c29880490e6a)) (q (w 0x20c007403f807e 0xe41e584931eb2 0x7c0218055007e 0x1041ef403f8022) (w 0x154018803b0a62 0xfc1b0867f004e 0x11a018c01108b6 0x44044800d1e7a)))))) (q (q (q (q (q (w 0xfe36e8f448077 0x3a020c4c70199 0x10438a8f5912e6 0xfa020c3c105fa) (w 0x11cc1e0803b00da 0x10e0188033004e 0x69407680ab0405 0xec1b081a70cfa)) (q (w 0x11cc39a8059007e 0xd8400883ff00ba 0x11a41e0803a807f 0xfc013804108e6) (w 0xc600880310086 0x7e0188115003d 0x31fc33880a3045d 0x4400f803d00aa))) (q (q (w 0xc4054803103d2 0x14c14740118012 0x33f436f8800803f 0x224c1bd87711422) (w 0x223444e83750d52 0x4040008889112e 0x7c369801100ba 0x17404b401f88e6)) (q (w 0x85440c890c8063 0xee02e80111216 0xfe44d80350b9d 0x10dc79386c500bd) (w 0xfc35488930083 0xc4000888d045e 0xfe02e8011003e 0x15440fa85c90fe9)))) (q (q (q (w 0xffc48e84d1121a 0x245446d80a51226 0x23bc48b890b121e 0x4400f805d0002) (w 0x13444004043807e 0xffc44e83750272 0x222444b888d112a 0x1740218883110a)) (q (w 0x7e01f8011003e 0x14041e981370d05 0x1d427c84ff00ee 0x7a414086970c32) (w 0xde00f8011006e 0x1b4c27e802907d9 0xcac6cc80e48053 0x1dcc3968b3b026a))) (q (q (w 0x140432b87bf1422 0x23f44c283750052 0x36434b86810d52 0x154018801115ae) (w 0x7c04c80370da6 0x250c4f88a2c8053 0x398c09b82af11e6 0x13fc43b850107a6)) (q (w 0x1d438486df09f2 0x5446180230d2e 0xc4008802903d2 0x7c01b86d300aa) (w 0x1e6c00a86808053 0x4401484831006 0x8200ac037003e 0xa7c52d821b040e))))) (q (q (q (q (w 0x8635188bb199e 0x1d4010800b181d 0xaec20b80ef034e 0x392005cad71296) (w 0x23f2010c765197e 0x1a043548ec10016 0x3bc0d3879b1006 0x2b5c34b80210576)) (q (w 0x5401b86ad0062 0x10400f80990022 0x2e00a822f006e 0x18640f480210575) (w 0x1dc00ac0110132 0x375a005c01f0016 0x7c0058015008a 0x3b405e8a488017))) (q (q (w 0x4405281f91952 0x2f4460402180ba 0x2c0fc8ca9034e 0x7c02e8011014a) (w 0x1ecc5108e268053 0x2d6456b8cfd0972 0x2194014890d17ba 0x7e465481a70042)) (q (w 0x4448588ef003e 0x86005805d014a 0x2f2014c4550179 0xc60e18ad70f9e) (w 0x292425c8383075d 0x2884014803795ae 0x23d42a88cfd0f66 0x55400888f3120e)))) (q (q (q (w 0xdc67e8930807f 0x2a7c39687ad1422 0xebc0768079026a 0x6ec008805d1492) (w 0x55401883ff007e 0x7c00580210022 0x11544378a488043 0x1060bb803f8502)) (q (w 0x8600f800b0042 0xda021c00b08e5 0x1ecc0178a21000a 0x15440be85910656) (w 0x4d45b7847e805f 0x1e6c10d81a710ea 0x264c1ba802f1006 0xc44a783ff082e))) (q (q (w 0x17448b893d00ee 0x44005801f1202 0xfc0108043130e 0x86010801f00ee) (w 0x2ca4436821b131d 0x11cc4ae84530722 0x257c4a283ff12ca 0x17448788f70062)) (q (w 0x2c010801f0022 0x2c020801e8043 0x99410e400b8042 0x13f426083ed07f6) (w 0x15428b8b2b01b2 0x2c008867f0132 0x3d5c53b8b6e803f 0x8745c5854b0af2)))))))) (q (q (q (q (q (w 0x12e426286bd07f6 0x2cac06c82bb09fa 0x244c00585170022 0x270c4a588fd00ba) (w 0x26400f86a91126 0x2042010c67f00aa 0x3bc39684870f2a 0x2cac72d8a77105a)) (q (w 0x145c00a881505be 0x1aa448988fd1272 0x44005805d003e 0x7e77e80210cfe) (w 0x74086402189a2 0x1f401d402f879e 0x2214485881f122a 0x112a018c01100ba))) (q (q (w 0x207447f82bd00fa 0x4444188f311ea 0x208c62f893a806f 0x52c5b781fc8077) (w 0xdd440b8825105e 0x2254245876a807f 0xfc15e8c5f17d2 0x12e401880370076)) (q (w 0xffc481810b09f2 0x4428b801d005e 0x8400f800b08e6 0xd3c269403f8066) (w 0x253c49e8517005e 0xfc44b89870dfe 0x44005803308e6 0x2922017c021003e)))) (q (q (q (w 0x76440a858501ea 0x29240b980da807f 0x11676580d48087 0xebc02283ff0129) (w 0xfc23984e90086 0x1914767815505be 0x4402e8f5d039a 0x84017801f0016)) (q (w 0x11e06d8a48808b 0xbc010803f0085 0x371c27e402f8016 0x1428b801d1716) (w 0x7c01080450022 0x7e401740058016 0x1600f8011000a 0x226c3528d3f00dd))) (q (q (w 0x1402e80030016 0xdcc2b0816a803f 0x2fc48288790dbe 0xfc00280a50d4a) (w 0x14020800b003e 0x1a5c595401f803e 0x140f4800b003e 0x130c2b184f08043)) (q (w 0x15ac5c581070e26 0x145c00e85fb075a 0x7c26880f90022 0x2092017c00b0042) (w 0x11605280bb00f6 0x2a8c02287451115 0xec1bd876b14b6 0x42c105803706ea))))) (q (q (q (q (w 0x743a489030ef2 0x1ab42e280110a2e 0x7c2688473014a 0x2c002802107fe) (w 0x4c42d0402f805e 0xab201bc51712da 0x134201dc32700ea 0xbc0f481410c32)) (q (w 0x134a022c0050016 0x2444c386e90076 0x1bfc03d89930da6 0x140f48045129e) (w 0x17448b800b003e 0x225c008893d1202 0x84020400b805e 0x16004800b000a))) (q (q (w 0x30aa005c6a500cd 0x34f47a782110186 0x230c02b8d0d058e 0x1400880230502) (w 0x2c002401f83d2 0xc019889b003e 0x174000400380ba 0x7411440018022)) (q (w 0x7e1d680028017 0x54401887a10135 0x13442d880a1042a 0x244c35484730e02) (w 0x4402e890b121e 0x8600080050006 0x13742bc85f50ce5 0x140088b8b0d32)))) (q (w 0x2e54707402f8a2e 0x1b540fd80fb1daa 0x145c002805d01c6 0x134400540318006) (w 0x3ec251802e8017 0xc00286d50062 0x63 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1008908575474712607),(1,16644522142),(2,1966266),(4,33),(5,1085491219751616626),(6,98967590600843),(7,98967590600851),(8,1695930),(9,1121528812863586488),(10,102265252888691),(11,132506990534801),(12,563013181447299101),(13,132503701921927),(14,121510666289266),(15,12483543193),(16,8486511182488109580319),(17,1892533),(18,981876537786687603),(19,16711803015),(20,10671415410),(21,623997044287575776219114922099),(22,76171514199750018095030387),(23,9187514500330670211229),(24,69521536649064930423799923),(26,136355549864162),(27,9187559536326809485456),(28,9298280541961671827571),(30,136905372786869),(31,15100797085),(32,15503450226),(33,8043618173089700003978),(35,87421510369418),(37,8892344073304755404914),(40,1941675),(42,2039977),(44,623996742093032377857737351310),(45,113812004274315),(46,193),(48,63145348291002233390087599847960436765),(49,1135044011469906035),(50,9298244509318106808434),(65,16711590035),(66,16174629033),(68,16174620811),(69,136351992373368),(70,8265006123571978911896),(76,12483354739),(78,851283145722757277),(80,75264524556479993804890191),(82,1892416),(86,1053944579467116716),(88,1085470326547366054),(89,34458075608697675058839570),(92,1859771),(96,614091105900306089425457766568),(99,12349440114),(100,102816149545099),(101,932343540566245522),(103,132503232209073),(104,1532063),(105,132502292406414),(110,15503679635),(111,8782565638935674197615564604915744),(112,132506923147430),(116,594279228978066643760893263987),(118,10671595659),(120,1053944578527420558),(124,136904298438801),(135,1121528813467197597),(144,1135039612684566642),(145,132506252378321),(156,309519165923789313519502458912),(164,19647110820264355939172366),(170,15436243058),(181,8522688529018900447258),(187,15503351922),(190,309514329630138468605683499040),(193,132505983885488),(205,11879637135),(213,864778000343957537),(230,136354878455872),(235,102815948218510),(238,1368199),(244,1892519),(271,95117554827398),(276,1085491220020134002),(279,15705333875),(297,16711565465),(308,623996742093032377855052742828),(312,711652313672458273),(313,139104395993248),(325,76171514199766513923522731),(333,12986944727088460570656),(342,101716906524814),(351,277328793864097631546246447120),(353,132506923147403),(358,1121523865665241272),(393,16174686377),(399,102815814008966),(408,1532018),(411,132502762373262),(413,136354878718048),(422,11879653521),(463,7362824205291480153206371719323709),(470,16711631001),(471,10671571083),(472,1458311),(480,16711590002),(488,14228750536),(511,2072690),(517,13892706443),(539,15571149026),(546,11811512335),(554,10671480967),(569,1925234),(605,109412398870107956041179215),(616,1794162),(617,4564076983260720467581598351704078),(621,9150620974240502358075),(628,136355147202666),(658,13892706439),(674,126458870521952),(675,132502762283147),(688,9150566931048664883227),(708,37782879903088132489469969),(731,69521278381151396480745587),(734,309519165923789312967666040849),(742,9187564043226247241842),(747,129203757637771),(754,127006076362867),(755,74962293209726507833589968),(772,8892366588004559020166),(789,9298212976973084999866),(799,9187577558973267321032),(816,136904298930380),(824,9187564043223227007144),(825,9298280537015010918515),(831,16644882547),(832,126457662562382),(842,119856365101171),(843,116010960339059),(844,9187514500330670375112),(848,1121528813467541680),(863,1121528813870030962),(872,9187564043226246914162),(877,1103501769634365555),(885,1013428677374443677),(887,13892698247),(893,8634058098081557733406),(894,11476983951),(896,16711852146),(901,1008911880251703329),(915,102816351092904),(918,15790705694060463783962),(919,71333560143779537324466315),(921,3514653),(940,74961665903322865249484944),(941,98967590625448),(943,3383611),(959,9298194926832661831741),(962,16107659376),(965,128105655402662),(966,711649014735487006),(973,10671497359),(974,1035908187906162790),(977,8486515705333084176584),(982,3514715),(987,98967590600871),(998,139104932790453),(1003,1121528813467697312),(1025,1080987069696835665),(1049,37782916774043986778521632),(1076,13892722831),(1107,11879686289),(1121,1892530),(1134,75262716622464225555742864),(1206,136904298856608),(1209,136905372598441),(1213,1121528812259614893),(1249,8486484160886587252763),(1254,12550758539),(1257,101164868780166),(1272,309514329630138468605683433504),(1275,132506722082992),(1277,1712329),(1288,3514721),(1296,3383643),(1307,3416445),(1315,14698610835),(1316,9799024774),(1325,3383631),(1349,14497259667),(1359,1135030266030686301),(1365,87971601817747),(1387,126457931743366),(1429,16711950546),(1437,11806479192865622130720),(1459,132506655146153),(1477,136904298954960),(1489,34155991687204313848217632),(1550,37783396411922195417620512),(1590,13289087122),(1593,936862535705018507),(1594,15638134985),(1601,1121517817747382456),(1603,15772115115),(1625,91270203826323),(1662,12987016787981905813536),(1668,136905372663977),(1670,1085466478122352670),(1676,9298140884736309698590),(1694,129203220398110),(1702,16711803081),(1714,12987070831177367224352),(1719,11843372707404541820988),(1740,14161477779),(1753,124806650757288),(1758,9150566931049000927325),(1761,842272647530389643),(1777,1035926881885814886),(1799,1085497267669303441),(1811,12765583798204147130397),(1829,12322861933837510909966),(1839,12550774955),(1840,11812520078),(1841,11812552870),(1842,11409866894),(1847,15503540366),(1888,128658296430698),(1895,136354878406714),(1898,16174686353),(1902,465519862336850895076083253388),(1937,102816350814342),(1939,1892536),(1950,16174686381),(1952,11812552846),(1964,1121528812595183789),(1966,136354878570574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457007 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xce44be82c30019 0x2a2c00984d30f3a 0x20b409184a300fa 0x145c68480f9005e) (w 0x18cc7074013800a 0x1f340fd8de31daa 0x21c400c898504e6 0xc44a589c30026)) (q (w 0x1a04354809911fa 0x342400f801100ba 0x1401080030a2e 0x1400885170016) (w 0x392a005c0210006 0xafc06f8a5b088a 0x1efc3d9832f065a 0x16440be89f104f6))) (q (q (w 0x222c68680ad06ea 0xf040328d190142 0xffc38084d10df6 0x220c32186a908e6) (w 0x174442888f10fa 0x20ec44980111112 0x2c0018005075a 0xffc31582288027)) (q (w 0x14008847309a2 0x4c44686a90a2e 0x2e00588930006 0x36ca009c9f70599) (w 0x7a402a822f01c2 0x29200cc437007a 0x62000c00b0002 0xc00cc0050bd6)))) (q (q (q (w 0x1afc338401f8016 0x173409186d112e6 0x400f8003000a 0xa2c73140018016) (w 0x34f40f48d0d07fe 0x2c000801f0d7e 0x60048003000a 0x291c001c12906a5)) (q (w 0x5479380231966 0x7a436f822f16ce 0x1433f800100ba 0x1e6c0f480d28017) (w 0x197200fc001000a 0xd045b3860f0eb2 0x3c06780850bde 0x292401188c30d2e))) (q (q (w 0x4407085d71e4e 0x7a400085e5000a 0x8c0018cb28043 0x54793869709f2) (w 0x7a4010822f16ce 0x19fc000805d003e 0xdcc0b54003800a 0x19fc01f856110f2)) (q (w 0x17435289051236 0x2400080030016 0x455580148007 0x13f436289f68017) (w 0x3d6430489fb0966 0x1a5c00781a70336 0x20c0a98d99098a 0x64008801515ae))))) (q (q (q (q (w 0x14087809900aa 0x400581d50006 0x7e1d680028017 0x5456b80ef0119) (w 0x2c04c801100ba 0x3d62005c01f0002 0x20c545800f0246 0x15400280150a2e)) (q (w 0x6400580030002 0x2e26880038006 0x292200ac00307fd 0x400180ed0052) (w 0x261460e894a8033 0x55400c401f8d4e 0x11f405940198006 0xa6c2c88d6501ae))) (q (q (w 0x1eb450881791c4e 0x254c2b0872d0e66 0x7c4ba899910f2 0x6426d8015153e) (w 0x3d740e68ecf0676 0xc008805d0016 0x1a9c0308870802b 0x1db46de875f146e)) (q (w 0x2cec41987ad0ed6 0x4d419582af0e5a 0xebc30d80c704d2 0x13a402185e70a8e) (w 0x73476784db02aa 0x16741ff812100ba 0x7402581d90452 0xc00084730022)))) (q (q (q (w 0x2e00280150016 0x2c00080030081 0x774078400b8012 0x11cc524804708aa) (w 0x32008c0030002 0x42006c5470112 0xf04006800302aa 0x14000800b0006)) (q (w 0x540bb8010802b 0xc00083c1001a 0x1b5c000c0050016 0x1617880008007) (w 0x2005c6e10001 0x56c000400d990e 0x561b580008023 0x200cc6e30001))) (q (q (w 0x397c000401d8662 0x864e68000803f 0x2011c3650001 0xd8c000402985f2) (w 0xc602d8000805f 0x2019cc6d0001 0x370c000403b8e4e 0xfe0eb8000807b)) (q (w 0x2020c09d0001 0x2c400040438f0a 0x11e0648000808b 0x2024c78b0001) (w 0x374000401b8036 0x13604580008097 0x2029c31f0001 0x3c8c000405781a2)))))) (q (q (q (q (q (w 0x605c800080b7 0x7202fc5250ddd 0x9473040618cfe 0xea003c0070d2a) (w 0x6c1d880070626 0x1dfc6b783a4800f 0x14c018803d055e 0x9c19c808313a6)) (q (w 0x1744898003130a 0x96434803e8037 0x9441682bd0b79 0x244c2a8801b1bc6) (w 0x1aa4760894b130a 0xc005805500ba 0x1447a0401b8086 0x5e76a8869002e))) (q (q (w 0xce4016849318e5 0x15473283370f6e 0xc9a012c40b0006 0x7c37e875b0672) (w 0x943ce402d80aa 0x25ec6f1403180a6 0xc201ec0830072 0x6c354803d004e)) (q (w 0x184004800300aa 0x14da00dc5450032 0x1ecc25d8a210cd2 0x154409c8cfd073e) (w 0x252c4c28913082e 0xc35486811d82 0x6c00c805d0086 0x60c22c40278016)))) (q (q (q (w 0x3c253863500e2 0x10d43ce80830072 0x16244168ed5008e 0x1c449894b130a) (w 0xc35486811d82 0x2c02a8019004e 0x242a2801b00c2 0x13e2004c057003a)) (q (w 0x27ec2db400f81d2 0x6c271863e8037 0x6e28b89fb09f2 0x1a645c58c750ce5) (w 0x2caa00dc5170036 0xac6a6863f0db6 0x640048003003a 0x1bf402c402780c2))) (q (q (w 0x16c00483290006 0xca2010c05f0042 0xec00180590336 0x214060865b1e7a) (w 0x2424e80190042 0x14c041875a8043 0xae02a805f003e 0x25b4375805b11b9)) (q (w 0x17428b8d4d004a 0xac00b849d00be 0x9c010801d0012 0x229c01d40178016) (w 0x77402d4021869a 0x8601080471cc6 0x7400c80030035 0x6e00b800900c2))))) (q (q (q (q (w 0x1d6c01183390649 0x102011c055003e 0x138c0fd86c70ca2 0x2cac2db87d7095e) (w 0x18c12987a30d32 0x7400b805d0a2e 0x2400c800300aa 0x6c0308023002a)) (q (w 0xf44641859e802b 0x1cbc31a864d0cc2 0x1a847a08013043e 0xec01781dd0642) (w 0x140148045019e 0x18402a8023002a 0xca002c0090036 0x18c59583ed01de))) (q (q (w 0xc00c8017000e 0x14030801b003a 0xd2001c0570012 0xca2000c0030002) (w 0x7c1178b670076 0xc00081e9001a 0x39bc352804c8003 0x600e80030002)) (q (w 0xa4c76e800f0401 0x124010802f0196 0xd1402e804b0652 0x8bc21b80190d8a) (w 0xb400e8e630016 0x7a41938339055a 0x200a002c0030002 0x32c0fd8ba3006e)))) (q (q (q (w 0x6ac02583290042 0x8bc21b85df000a 0x29402e801d0016 0x398c15783450656) (w 0xc9c19c82ad005a 0x10c00181e90002 0x52434a878c800b 0x3e4138400780ea)) (q (w 0x6400880070e16 0xcac052805d003a 0xb473182af068a 0xab4002804f026a) (w 0x7a400083270672 0x640b640078006 0x1402780070096 0x41938339055a))) (q (w 0x19c2002c00303d2 0xb473180051e7a 0x1541938339055a 0x15c001800103d2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h23 h59 h75 h91 h95 h97 h107 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457007 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,Z828,(R u98 Z1829 98),Z2710⟩,⟨⟨Z318,(R Z3963 u23 23),Z318,Z318⟩,(R u18 Z1083 18),Z2018,Z2958⟩,⟨⟨Z489,Z4061,Z489,Z489⟩,Z1288,Z2223,(R Z3229 u128 128)⟩,⟨⟨Z704,Z4155,Z704,Z704⟩,Z1525,Z2378,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z903 82),Z1877,Z2762⟩,⟨⟨Z346,(R Z3982 u23 23),Z346,Z346⟩,Z1158,Z2047,Z3016⟩,⟨⟨Z588,Z4083,Z588,Z588⟩,(R u91 Z1369 91),Z2261,Z3405⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),(R (R Z2484 u111 111) u128 128),Z3725⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3922 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u91 Z963 91),(R u34 Z1917 34),Z2805⟩,⟨⟨Z398,Z4008,Z398,Z398⟩,Z1210,(R u107 Z2091 107),Z3112⟩,⟨⟨Z628,Z4112,Z628,Z628⟩,(R u91 Z1428 91),Z2307,Z3467⟩,⟨Z789,(R u34 Z1720 34),(R u98 (R u82 Z2586 82) 98),Z3765⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3943 u23 23),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1032,(R (R Z1983 u47 47) u55 55),(R u59 Z2914 59)⟩,⟨⟨(R u1 Z424 1),(R Z4027 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1229,(R u98 Z2148 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z653,Z4138,Z653,Z653⟩,(R (R Z1473 u31 31) u61 61),Z2356,Z3591⟩,⟨Z811,(R u107 Z1780 107),Z2653,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z331,Z3969,Z331,Z331⟩,(R u82 Z1103 82),Z2025,Z2972⟩,⟨⟨(R Z509 u66 66),Z4065,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1302 18),Z2241,Z3321⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,Z1534,Z2446,Z3654⟩⟩,⟨⟨⟨Z146,Z3910,Z146,Z146⟩,(R u82 Z910 82),Z1887,Z2779⟩,⟨⟨Z352,Z3988,Z352,Z352⟩,(R (R Z1179 u95 95) u119 119),Z2054,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z610,Z4095,Z610,Z610⟩,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2267,Z3427⟩,⟨Z777,Z1643,Z2488,Z3735⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3928,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z985 18),(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z402,Z4012,Z402,Z402⟩,Z1214,(R u107 Z2102 107),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z633,Z4126,Z633,Z633⟩,Z1433,(R Z2324 u111 111),Z3493⟩,⟨Z793,(R u98 Z1737 98),(R u59 Z2602 59),Z3784⟩⟩,⟨⟨⟨Z281,Z3949,Z281,Z281⟩,Z1051,Z1991,(R u59 Z2926 59)⟩,⟨⟨(R u65 Z440 65),(R Z4031 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1234,(R u98 Z2157 98),Z3197⟩,⟨⟨Z659,Z4142,Z659,Z659⟩,(R u125 Z1493 125),Z2361,Z3613⟩,⟨Z815,Z1791,Z2671,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3881,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z864 65) 82),Z1852,(R u125 Z2735 125)⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,(R u82 Z1113 82),Z2039,Z2991⟩,⟨⟨(R (R Z536 u27 27) u43 43),Z4072,(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R u82 Z1319 82),(R u107 Z2252 107),Z3328⟩,⟨⟨Z723,Z4163,Z723,Z723⟩,Z1541,(R (R Z2459 u47 47) u64 64),Z3682⟩⟩,⟨⟨⟨Z176,Z3914,Z176,Z176⟩,Z917,(R Z1901 u97 97),Z2793⟩,⟨⟨Z378,Z3997,Z378,Z378⟩,Z1196,Z2058,(R u59 Z3074 59)⟩,⟨⟨(R Z615 u75 75),Z4104,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1412,Z2276,Z3452⟩,⟨Z781,(R (R Z1656 u95 95) u128 128),(R Z2538 u97 97),Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),(R u98 Z1944 98),Z2904⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,Z1218,Z2117,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z639,Z4130,Z639,Z639⟩,Z1439,Z2332,Z3508⟩,⟨Z797,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2630,Z3801⟩⟩,⟨⟨⟨Z289,Z3955,Z289,Z289⟩,Z1064,(R (R Z2009 u111 111) u119 119),(R u125 Z2943 125)⟩,⟨⟨(R u65 Z452 65),Z4051,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u91 Z1262 91),Z2166,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z668,Z4147,Z668,Z668⟩,Z1502,Z2367,Z3618⟩,⟨Z819,(R u34 Z1801 34),Z2681,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z890 18),Z1867,(R Z2749 u119 119)⟩,⟨⟨Z342,Z3978,Z342,Z342⟩,(R u82 Z1120 82),Z2043,Z3003⟩,⟨⟨Z574,Z4076,Z574,Z574⟩,(R u82 Z1328 82),(R u107 Z2256 107),Z3341⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4167,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1548,Z2474,Z3697⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3918,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u91 Z952 91),(R u34 Z1906 34),Z2800⟩,⟨⟨Z388,Z4004,Z388,Z388⟩,Z1200,Z2064,(R u59 Z3081 59)⟩,⟨⟨Z620,Z4108,Z620,Z620⟩,(R u91 Z1424 91),(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3761⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1010 82),Z1955,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4022 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,(R u34 Z2131 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z648,Z4134,Z648,Z648⟩,Z1464,Z2339,Z3553⟩,⟨Z807,Z1765,(R Z2644 u123 123),Z3809⟩⟩,⟨⟨⟨Z305,Z3959,Z305,Z305⟩,Z1074,Z2014,Z2948⟩,⟨⟨Z471,Z4057,Z471,Z471⟩,(R u91 Z1273 91),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),(R u125 Z3212 125)⟩,⟨⟨Z694,Z4151,Z694,Z694⟩,Z1510,Z2371,Z3633⟩,⟨Z823,Z1824,Z2696,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3868,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z829,(R u98 Z1836 98),Z2719⟩,⟨⟨Z328,Z3965,Z328,Z328⟩,(R u18 Z1087 18),Z2019,(R Z2962 u123 123)⟩,⟨⟨Z497,Z4062,Z497,Z497⟩,(R u18 Z1290 18),Z2235,Z3317⟩,⟨⟨Z713,Z4156,Z713,Z713⟩,Z1527,Z2379,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3906,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z906 82),Z1880,Z2767⟩,⟨⟨Z347,Z3985,Z347,Z347⟩,Z1161,Z2051,Z3017⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2262,Z3417⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R (R Z2485 u111 111) u128 128),Z3726⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3924,(R u1 Z207 1),(R u1 Z207 1)⟩,Z966,(R u34 Z1918 34),Z2859⟩,⟨⟨Z399,Z4009,Z399,Z399⟩,Z1211,(R u107 Z2093 107),Z3113⟩,⟨⟨Z630,Z4113,Z630,Z630⟩,(R u91 Z1429 91),(R u125 Z2308 125),Z3488⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3767⟩⟩,⟨⟨⟨Z275,Z3945,Z275,Z275⟩,Z1043,(R (R Z1984 u47 47) u55 55),(R u59 Z2915 59)⟩,⟨⟨(R u1 Z426 1),(R Z4028 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1231,(R u98 Z2151 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z656,Z4139,Z656,Z656⟩,(R u125 Z1480 125),Z2357,Z3595⟩,⟨Z812,(R u107 Z1781 107),Z2654,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z332,Z3971,Z332,Z332⟩,(R u82 Z1107 82),Z2028,Z2977⟩,⟨⟨(R Z510 u66 66),Z4067,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),Z2242,Z3323⟩,⟨⟨Z720,Z4160,Z720,Z720⟩,Z1538,Z2453,Z3661⟩⟩,⟨⟨⟨Z150,Z3911,Z150,Z150⟩,(R u82 Z912 82),Z1893,Z2781⟩,⟨⟨Z353,Z3991,Z353,Z353⟩,(R (R Z1180 u95 95) u119 119),Z2055,(R u59 (R (R Z3042 u27 27) u43 43) 59)⟩,⟨⟨(R Z612 u75 75),Z4097,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1394,Z2268,Z3432⟩,⟨Z778,Z1649,Z2512,Z3738⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,Z995,(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z403,Z4013,Z403,Z403⟩,Z1215,(R u107 Z2103 107),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z634,Z4127,Z634,Z634⟩,Z1436,Z2329,Z3495⟩,⟨Z794,(R u98 Z1739 98),(R Z2617 u55 55),Z3794⟩⟩,⟨⟨⟨Z282,Z3951,Z282,Z282⟩,Z1052,(R (R Z2005 u111 111) u119 119),(R u59 Z2927 59)⟩,⟨⟨(R u65 Z441 65),(R Z4032 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z660,Z4144,Z660,Z660⟩,(R Z1494 u95 95),Z2362,Z3614⟩,⟨Z816,(R u107 Z1792 107),Z2678,Z3832⟩⟩⟩,⟨⟨⟨⟨Z88,Z3895,Z88,Z88⟩,(R u82 (R u65 Z866 65) 82),Z1854,Z2736⟩,⟨⟨Z336,Z3975,Z336,Z336⟩,(R u82 Z1114 82),Z2040,Z2992⟩,⟨⟨Z565,Z4073,Z565,Z565⟩,(R u82 Z1322 82),(R u107 Z2253 107),Z3335⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,Z1545,(R (R Z2460 u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨Z184,Z3915,Z184,Z184⟩,(R (R Z938 u23 23) u27 27),(R Z1903 u97 97),Z2794⟩,⟨⟨Z381,Z3998,Z381,Z381⟩,Z1197,Z2059,(R u59 Z3075 59)⟩,⟨⟨(R Z616 u75 75),Z4105,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1413,Z2285,Z3456⟩,⟨Z782,(R (R Z1657 u95 95) u128 128),(R Z2539 u97 97),Z3758⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4018 u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,(R u34 Z2119 34),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z645,Z4131,Z645,Z645⟩,Z1446,Z2333,Z3517⟩,⟨Z804,Z1746,Z2636,Z3803⟩⟩,⟨⟨⟨Z293,Z3956,Z293,Z293⟩,Z1065,(R (R Z2010 u111 111) u119 119),(R u125 Z2944 125)⟩,⟨⟨(R Z455 u75 75),Z4053,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u91 Z1264 91),(R u107 Z2198 107),(R u125 Z3209 125)⟩,⟨⟨Z669,Z4148,Z669,Z669⟩,Z1503,Z2368,Z3619⟩,⟨Z820,(R u34 Z1802 34),Z2682,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3900 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R Z900 u2 2) 18),Z1868,Z2753⟩,⟨⟨Z343,Z3979,Z343,Z343⟩,(R u82 Z1121 82),Z2044,Z3004⟩,⟨⟨Z575,Z4077,Z575,Z575⟩,(R u82 Z1329 82),(R u107 Z2257 107),Z3380⟩,⟨Z752,Z1551,Z2476,Z3703⟩⟩,⟨⟨⟨Z194,Z3919,Z194,Z194⟩,(R u91 Z960 91),(R u34 Z1910 34),Z2801⟩,⟨⟨Z389,Z4005,Z389,Z389⟩,Z1201,Z2070,Z3085⟩,⟨⟨Z621,Z4109,Z621,Z621⟩,(R u91 Z1425 91),(R (R Z2300 u47 47) u61 61),Z3463⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3762⟩⟩,⟨⟨⟨Z244,Z3939,Z244,Z244⟩,(R u82 Z1011 82),Z1958,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4024 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1226,(R u34 Z2132 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z650,Z4135,Z650,Z650⟩,(R (R Z1469 u31 31) u61 61),Z2341,Z3559⟩,⟨Z808,(R Z1770 u43 43),(R (R Z2645 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨Z307,Z3960,Z307,Z307⟩,Z1076,Z2015,(R u125 Z2955 125)⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,(R u91 Z1274 91),(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3220⟩,⟨⟨Z695,Z4152,Z695,Z695⟩,Z1513,Z2374,Z3635⟩,⟨Z824,(R u98 Z1826 98),Z2697,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z329,Z3966,Z329,Z329⟩,(R u18 Z1088 18),Z2020,Z2965⟩,⟨⟨Z498,Z4063,Z498,Z498⟩,(R u18 Z1296 18),Z2236,Z3318⟩,⟨⟨Z715,Z4157,Z715,Z715⟩,Z1528,Z2380,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z907 82),Z1881,Z2768⟩,⟨⟨Z348,Z3986,Z348,Z348⟩,Z1167,Z2052,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z606,Z4091,Z606,Z606⟩,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2265,Z3422⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R (R Z2486 u111 111) u128 128),Z3729⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3925,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z981 18),(R u34 Z1922 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z400,Z4010,Z400,Z400⟩,Z1212,(R u107 Z2094 107),Z3117⟩,⟨⟨Z631,Z4124,Z631,Z631⟩,(R u91 Z1430 91),Z2309,Z3489⟩,⟨Z791,(R u98 Z1735 98),Z2594,Z3773⟩⟩,⟨⟨⟨Z276,Z3946,Z276,Z276⟩,(R Z1044 u23 23),Z1985,(R u59 Z2916 59)⟩,⟨⟨Z429,(R Z4029 u23 23),Z429,Z429⟩,Z1232,(R u98 Z2152 98),(R u125 Z3175 125)⟩,⟨⟨Z657,Z4140,Z657,Z657⟩,(R u125 Z1491 125),Z2358,Z3596⟩,⟨Z813,(R u107 Z1789 107),Z2664,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R u125 Z2731 125)⟩,⟨⟨Z333,Z3972,Z333,Z333⟩,(R u82 Z1108 82),Z2030,Z2978⟩,⟨⟨Z513,Z4069,Z513,Z513⟩,(R u18 Z1306 18),(R Z2247 u43 43),Z3325⟩,⟨⟨Z721,Z4161,Z721,Z721⟩,Z1539,(R (R Z2456 u47 47) u64 64),Z3663⟩⟩,⟨⟨⟨Z159,Z3912,Z159,Z159⟩,(R u82 Z914 82),Z1894,Z2782⟩,⟨⟨Z357,Z3993,Z357,Z357⟩,(R (R Z1181 u95 95) u119 119),Z2056,Z3071⟩,⟨⟨(R Z613 u75 75),Z4099,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1406,Z2269,Z3439⟩,⟨Z779,(R (R Z1654 u95 95) u128 128),Z2525,Z3739⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3931,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),(R u98 Z1942 98),Z2897⟩,⟨⟨Z404,Z4014,Z404,Z404⟩,Z1216,(R u107 Z2106 107),(R Z3121 u123 123)⟩,⟨⟨Z637,Z4128,Z637,Z637⟩,Z1437,Z2330,Z3496⟩,⟨Z795,(R u98 Z1740 98),Z2623,Z3799⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,Z1053,(R Z2007 u119 119),(R u59 Z2928 59)⟩,⟨⟨(R u65 Z449 65),(R Z4033 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1254,(R u98 Z2161 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z666,Z4145,Z666,Z666⟩,Z1500,Z2363,Z3615⟩,⟨Z817,(R Z1795 u97 97),Z2679,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z886 18),Z1860,(R u125 Z2743 125)⟩,⟨⟨Z340,Z3976,Z340,Z340⟩,(R u82 Z1115 82),Z2041,Z2994⟩,⟨⟨Z567,Z4074,Z567,Z567⟩,(R u82 Z1323 82),(R u107 Z2254 107),Z3337⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4165,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1546,(R Z2461 u64 64),Z3686⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,(R u91 Z948 91),(R Z1904 u97 97),Z2795⟩,⟨⟨Z386,Z3999,Z386,Z386⟩,Z1198,Z2060,(R u59 Z3079 59)⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,(R u91 Z1421 91),Z2294,Z3458⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3759⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),(R u98 Z1949 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4019 u23 23),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1223,(R u34 Z2122 34),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z646,Z4132,Z646,Z646⟩,Z1447,Z2335,Z3521⟩,⟨Z805,Z1752,(R (R Z2641 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨Z300,Z3957,Z300,Z300⟩,Z1071,Z2011,(R u125 Z2945 125)⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R u91 Z1265 91),(R (R (R u107 Z2217 107) u111 111) u123 123),(R u125 Z3210 125)⟩,⟨⟨Z670,Z4149,Z670,Z670⟩,Z1504,Z2369,Z3620⟩,⟨Z821,(R u34 Z1810 34),Z2690,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z901 82),Z1872,Z2755⟩,⟨⟨Z344,Z3980,Z344,Z344⟩,Z1126,Z2045,Z3007⟩,⟨⟨Z581,Z4078,Z581,Z581⟩,(R u82 Z1331 82),(R u107 Z2258 107),Z3395⟩,⟨(R (R Z771 u75 75) u95 95),Z1606,Z2479,Z3704⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3920,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u91 Z961 91),(R u34 Z1911 34),Z2802⟩,⟨⟨Z391,Z4006,Z391,Z391⟩,Z1202,Z2083,(R Z3097 u64 64)⟩,⟨⟨Z622,Z4110,Z622,Z622⟩,(R u91 Z1426 91),(R Z2301 u61 61),Z3464⟩,⟨Z787,(R u34 Z1715 34),(R u98 (R u82 Z2577 82) 98),Z3763⟩⟩,⟨⟨⟨Z249,Z3940,Z249,Z249⟩,(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4025 u23 23),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,(R u34 Z2137 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z651,Z4136,Z651,Z651⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3560⟩,⟨Z809,(R u107 Z1777 107),(R (R Z2646 u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨Z309,Z3961,Z309,Z309⟩,(R u18 Z1077 18),Z2016,(R u125 Z2956 125)⟩,⟨⟨(R Z483 u2 2),Z4059,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u91 Z1277 91),(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3221⟩,⟨⟨Z697,Z4153,Z697,Z697⟩,Z1515,Z2375,Z3637⟩,⟨Z825,(R u98 Z1827 98),Z2699,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z330,Z3967,Z330,Z330⟩,(R u18 Z1094 18),Z2021,Z2971⟩,⟨⟨(R Z506 u66 66),Z4064,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u18 Z1299 18),Z2240,Z3319⟩,⟨⟨Z718,Z4158,Z718,Z718⟩,Z1532,Z2435,Z3651⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3909,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u82 Z909 82),Z1882,Z2778⟩,⟨⟨Z349,Z3987,Z349,Z349⟩,(R (R Z1177 u95 95) u119 119),Z2053,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z607,Z4093,Z607,Z607⟩,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2266,Z3424⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R Z2487 u128 128),Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3926,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z983 18),(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z401,Z4011,Z401,Z401⟩,Z1213,Z2100,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z632,Z4125,Z632,Z632⟩,Z1432,(R u125 Z2319 125),Z3491⟩,⟨Z792,(R u98 Z1736 98),(R u59 Z2596 59),Z3774⟩⟩,⟨⟨⟨Z277,Z3947,Z277,Z277⟩,(R Z1046 u23 23),Z1988,Z2922⟩,⟨⟨(R u65 Z437 65),(R Z4030 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1233,(R u98 Z2154 98),Z3177⟩,⟨⟨Z658,Z4141,Z658,Z658⟩,(R u125 Z1492 125),Z2359,Z3604⟩,⟨Z814,(R u107 Z1790 107),Z2666,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z862 65) 82),Z1850,Z2733⟩,⟨⟨Z334,Z3973,Z334,Z334⟩,(R u82 Z1109 82),Z2031,Z2989⟩,⟨⟨Z517,Z4070,Z517,Z517⟩,(R u82 Z1316 82),(R u107 Z2250 107),Z3327⟩,⟨⟨Z722,Z4162,Z722,Z722⟩,Z1540,(R (R Z2458 u47 47) u64 64),Z3680⟩⟩,⟨⟨⟨Z172,Z3913,Z172,Z172⟩,(R u82 (R Z916 u66 66) 82),(R Z1900 u97 97),Z2783⟩,⟨⟨Z369,Z3994,Z369,Z369⟩,Z1182,Z2057,(R u59 Z3073 59)⟩,⟨⟨(R Z614 u75 75),Z4101,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1411,Z2275,Z3445⟩,⟨Z780,(R (R Z1655 u95 95) u128 128),(R Z2537 u97 97),Z3741⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),(R u98 Z1943 98),Z2898⟩,⟨⟨Z405,Z4015,Z405,Z405⟩,Z1217,(R Z2115 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z638,Z4129,Z638,Z638⟩,Z1438,Z2331,Z3505⟩,⟨Z796,(R u98 Z1742 98),Z2624,Z3800⟩⟩,⟨⟨⟨Z288,Z3954,Z288,Z288⟩,Z1063,(R (R Z2008 u111 111) u119 119),(R Z2937 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4050,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1259 u27 27),(R u98 Z2163 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z667,Z4146,Z667,Z667⟩,Z1501,Z2364,Z3617⟩,⟨Z818,Z1799,Z2680,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3897,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z887 18),Z1866,(R u125 Z2744 125)⟩,⟨⟨Z341,Z3977,Z341,Z341⟩,(R u82 Z1119 82),Z2042,Z2995⟩,⟨⟨Z573,Z4075,Z573,Z573⟩,(R u82 Z1325 82),(R u107 Z2255 107),Z3339⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4166,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1547,Z2472,Z3688⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3917,(R Z190 u66 66),(R Z190 u66 66)⟩,Z950,Z1905,Z2799⟩,⟨⟨Z387,Z4000,Z387,Z387⟩,Z1199,Z2063,(R u59 Z3080 59)⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,(R u91 Z1423 91),(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z415 1),(R Z4020 u23 23),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1224,(R u34 Z2125 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z647,Z4133,Z647,Z647⟩,Z1455,Z2337,Z3546⟩,⟨Z806,Z1753,(R (R Z2642 u119 119) u123 123),Z3808⟩⟩,⟨⟨⟨Z304,Z3958,Z304,Z304⟩,Z1072,Z2013,Z2946⟩,⟨⟨Z462,Z4056,Z462,Z462⟩,Z1267,(R (R u107 (R Z2218 u75 75) 107) u111 111),(R u125 Z3211 125)⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1507,Z2370,Z3632⟩,⟨Z822,(R u34 Z1813 34),Z2691,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z902 82),Z1875,Z2761⟩,⟨⟨Z345,(R Z3981 u23 23),Z345,Z345⟩,Z1156,Z2046,Z3015⟩,⟨⟨Z585,Z4079,Z585,Z585⟩,(R u82 Z1332 82),(R u107 Z2259 107),Z3399⟩,⟨(R (R Z772 u75 75) u111 111),Z1620,(R (R Z2482 u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3921,(R u1 Z205 1),(R u1 Z205 1)⟩,Z962,(R u34 Z1916 34),Z2804⟩,⟨⟨Z392,Z4007,Z392,Z392⟩,(R Z1205 u23 23),(R Z2088 u43 43),Z3111⟩,⟨⟨Z625,Z4111,Z625,Z625⟩,(R u91 Z1427 91),(R (R Z2302 u47 47) u61 61),Z3465⟩,⟨Z788,(R u34 Z1716 34),(R u98 (R u82 Z2583 82) 98),Z3764⟩⟩,⟨⟨⟨Z262,Z3942,Z262,Z262⟩,Z1023,(R (R Z1982 u47 47) u55 55),Z2912⟩,⟨⟨(R u1 Z423 1),(R Z4026 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1228,(R u98 Z2145 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z652,Z4137,Z652,Z652⟩,(R (R Z1471 u31 31) u61 61),Z2345,Z3589⟩,⟨Z810,Z1778,Z2647,Z3823⟩⟩,⟨⟨⟨Z315,Z3962,Z315,Z315⟩,(R u18 Z1082 18),Z2017,(R u125 Z2957 125)⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,Z1286,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3222⟩,⟨⟨Z701,Z4154,Z701,Z701⟩,Z1516,Z2376,Z3639⟩,⟨Z826,(R u98 Z1828 98),Z2700,Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
